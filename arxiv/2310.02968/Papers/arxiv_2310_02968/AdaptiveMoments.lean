module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2310_02968.UpperBounds

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fourth-Moment Bounds and Sub-Exponential Tail Domination for Adaptive Estimators

Fourth-moment bounds for `doubleThreshEstF` and `threshEstG`, integrability of adaptive estimator
errors, deterministic main-event norm splitting, and sub-exponential `m` growth domination helpers
supporting Theorems 4 and 8 of `arXiv:2310.02968v3` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 4. Fourth-moment tail bounds and adaptive minimax risk theorems -/

private lemma integral_pow_four_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ X ω ^ 4) P ∧ ∫ ω, X ω ^ 4 ∂P ≤ 24 * ((v : ℝ) + μ ^ 2) ^ 2 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 4 (gaussianReal μ v) :=
    memLp_id_gaussianReal' (μ := μ) (v := v) 4 (by simp)
  have hint_id : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal μ v) := by
    have h := hmem.integrable_norm_pow (by norm_num : 4 ≠ 0)
    have hnorm : ∀ x : ℝ, ‖x‖ ^ 4 = x ^ 4 := fun x ↦ by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    simpa only [hnorm] using h
  refine ⟨hX.integrable_fun_comp hint_id, ?_⟩
  rw [show (fun ω ↦ X ω ^ 4) = (fun x : ℝ ↦ x ^ 4) ∘ X from rfl,
    hX.integral_comp hint_id.aestronglyMeasurable]
  have hsub_int : Integrable (fun x : ℝ ↦ (x - μ) ^ 4) (gaussianReal μ v) := by
    have h1 := hint_id.sub (integrable_const μ)
    have h2 : ∀ x : ℝ, (x - μ) ^ 4 ≤ 8 * (x ^ 4 + μ ^ 4) := fun x ↦ by
      have hsq : ((x - μ) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + μ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x + μ)]) 2
      have hsq2 : (x ^ 2 + μ ^ 2) ^ 2 ≤ 2 * (x ^ 4 + μ ^ 4) := by
        nlinarith [sq_nonneg (x ^ 2 - μ ^ 2)]
      nlinarith
    exact Integrable.mono' ((hint_id.add (integrable_const (μ ^ 4))).const_mul 8)
      (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact h2 x)
  have hpt : ∀ x : ℝ, x ^ 4 ≤ 8 * ((x - μ) ^ 4 + μ ^ 4) := fun x ↦ by
    have hsq : (x ^ 2) ^ 2 ≤ (2 * ((x - μ) ^ 2 + μ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x - 2 * μ)]) 2
    have hsq2 : ((x - μ) ^ 2 + μ ^ 2) ^ 2 ≤ 2 * ((x - μ) ^ 4 + μ ^ 4) := by
      nlinarith [sq_nonneg ((x - μ) ^ 2 - μ ^ 2)]
    nlinarith
  calc ∫ x : ℝ, x ^ 4 ∂gaussianReal μ v
      ≤ ∫ x : ℝ, 8 * ((x - μ) ^ 4 + μ ^ 4) ∂gaussianReal μ v :=
        integral_mono hint_id ((hsub_int.add (integrable_const _)).const_mul 8) hpt
    _ = 8 * ((∫ x : ℝ, (x - μ) ^ 4 ∂gaussianReal μ v) + μ ^ 4) := by
        rw [integral_const_mul, integral_add hsub_int (integrable_const _), integral_const]
        simp
    _ = 8 * (3 * (v : ℝ) ^ 2 + μ ^ 4) := by rw [integral_sub_pow_four_gaussianReal]
    _ ≤ 24 * ((v : ℝ) + μ ^ 2) ^ 2 := by nlinarith [v.coe_nonneg, sq_nonneg μ]

private lemma integral_add_sq_le_sq_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ (f ω + g ω) ^ 2) P ∧
      ∫ ω, (f ω + g ω) ^ 2 ∂P ≤
        (√(∫ ω, f ω ^ 2 ∂P) + √(∫ ω, g ω ^ 2 ∂P)) ^ 2 := by
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P := by
    refine Integrable.mono' ((hf2.add hg2).const_mul (1 / 2 : ℝ)) (hf.mul hg)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 ω) (hg0 ω))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (f ω - g ω)]
  have hsum_int : Integrable (fun ω ↦ (f ω + g ω) ^ 2) P := by
    have heq : (fun ω ↦ (f ω + g ω) ^ 2) =
        fun ω ↦ f ω ^ 2 + 2 * (f ω * g ω) + g ω ^ 2 := by funext ω; ring
    rw [heq]
    exact (hf2.add (hfg_int.const_mul 2)).add hg2
  refine ⟨hsum_int, ?_⟩
  let A : ℝ := √(∫ ω, f ω ^ 2 ∂P)
  let B : ℝ := √(∫ ω, g ω ^ 2 ∂P)
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (f ω))
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg (g ω))
  have hfg_bound : ∫ ω, f ω * g ω ∂P ≤ A * B := by
    by_cases hA0 : A = 0
    · have hf_ae : (fun ω ↦ f ω ^ 2) =ᵐ[P] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hf2]
        nlinarith [hA_sq]
      have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := by
        filter_upwards [hf_ae] with ω hω
        have hf0' : f ω = 0 := sq_eq_zero_iff.mp hω
        simp [hf0']
      rw [integral_congr_ae hfg_ae]
      simp only [Pi.zero_apply, integral_zero, hA0, zero_mul, le_rfl]
    · by_cases hB0 : B = 0
      · have hg_ae : (fun ω ↦ g ω ^ 2) =ᵐ[P] 0 := by
          rw [← integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hg2]
          nlinarith [hB_sq]
        have hfg_ae : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := by
          filter_upwards [hg_ae] with ω hω
          have hg0' : g ω = 0 := sq_eq_zero_iff.mp hω
          simp [hg0']
        rw [integral_congr_ae hfg_ae]
        simp only [Pi.zero_apply, integral_zero, hB0, mul_zero, le_rfl]
      · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
        have hpt : ∀ ω : Ω, 2 * A * B * (f ω * g ω) ≤ B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2 :=
          fun ω ↦ by nlinarith [sq_nonneg (B * f ω - A * g ω)]
        have hint_lhs : Integrable (fun ω ↦ 2 * A * B * (f ω * g ω)) P :=
          hfg_int.const_mul (2 * A * B)
        have hint_rhs : Integrable (fun ω ↦ B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2) P :=
          (hf2.const_mul (B ^ 2)).add (hg2.const_mul (A ^ 2))
        have hmono := integral_mono hint_lhs hint_rhs hpt
        rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
          integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hmono
        have h2AB : 0 < 2 * A * B := by positivity
        nlinarith
  have heq : (fun ω ↦ (f ω + g ω) ^ 2) =
      fun ω ↦ f ω ^ 2 + 2 * (f ω * g ω) + g ω ^ 2 := by funext ω; ring
  have hint_2fg : Integrable (fun ω ↦ 2 * (f ω * g ω)) P := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hfg_int.const_mul 2
  have hint_12 : Integrable (fun ω ↦ f ω ^ 2 + 2 * (f ω * g ω)) P :=
    (hf2.add hint_2fg).congr (Filter.Eventually.of_forall fun ω ↦ Pi.add_apply _ _ ω)
  have hint_eq12 : ∫ ω, f ω ^ 2 + 2 * (f ω * g ω) ∂P =
      (∫ ω, f ω ^ 2 ∂P) + ∫ ω, 2 * (f ω * g ω) ∂P :=
    integral_add hf2 hint_2fg
  have hint_eq123 : ∫ ω, (f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2 ∂P =
      (∫ ω, f ω ^ 2 + 2 * (f ω * g ω) ∂P) + ∫ ω, g ω ^ 2 ∂P :=
    integral_add hint_12 hg2
  rw [heq, hint_eq123, hint_eq12, integral_const_mul]
  calc (∫ ω, f ω ^ 2 ∂P) + 2 * (∫ ω, f ω * g ω ∂P) + ∫ ω, g ω ^ 2 ∂P
      ≤ A ^ 2 + 2 * (A * B) + B ^ 2 := by nlinarith [hA_sq, hB_sq, hfg_bound]
    _ = (A + B) ^ 2 := by ring

private lemma integral_norm_pow_four_le_of_gaussian_coords {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ψ : HilbertBasis ℕ ℝ L2Unit)
    {u : Ω → L2Unit} (hu : AEStronglyMeasurable u P)
    {μ : ℕ → ℝ} {v : ℕ → ℝ≥0}
    (hlaw : ∀ k : ℕ, HasLaw (fun ω ↦ ⟪u ω, ψ k⟫_ℝ) (gaussianReal (μ k) (v k)) P)
    (hsum : Summable (fun k : ℕ ↦ (v k : ℝ) + (μ k) ^ 2)) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 4) P ∧
      ∫ ω, ‖u ω‖ ^ 4 ∂P ≤ 25 * (∑' k : ℕ, ((v k : ℝ) + (μ k) ^ 2)) ^ 2 := by
  let S₂ : ℝ := ∑' k : ℕ, ((v k : ℝ) + (μ k) ^ 2)
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hcoord4 : ∀ k : ℕ, Integrable (fun ω ↦ (⟪u ω, ψ k⟫_ℝ ^ 2) ^ 2) P ∧
      √(∫ ω, (⟪u ω, ψ k⟫_ℝ ^ 2) ^ 2 ∂P) ≤ 5 * ((v k : ℝ) + (μ k) ^ 2) := by
    intro k
    obtain ⟨hint, hval⟩ := integral_pow_four_le_of_hasLaw_gaussianReal (hlaw k)
    have hpow : ∀ ω : Ω, (⟪u ω, ψ k⟫_ℝ ^ 2) ^ 2 = ⟪u ω, ψ k⟫_ℝ ^ 4 := fun ω ↦ by ring
    simp_rw [hpow]
    refine ⟨hint, ?_⟩
    have h1 : ∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 4 ∂P ≤ (5 * ((v k : ℝ) + (μ k) ^ 2)) ^ 2 := by
      nlinarith [hval, sq_nonneg ((v k : ℝ) + (μ k) ^ 2)]
    calc √(∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 4 ∂P)
        ≤ √((5 * ((v k : ℝ) + (μ k) ^ 2)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 5 * ((v k : ℝ) + (μ k) ^ 2) := Real.sqrt_sq (by positivity)
  let F : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, ⟪u ω, ψ k⟫_ℝ ^ 2
  have hF_ind : ∀ N : ℕ, Integrable (fun ω ↦ (F N ω) ^ 2) P ∧
      ∫ ω, (F N ω) ^ 2 ∂P ≤ 25 * S₂ ^ 2 := by
    intro N
    have haux : ∀ M : ℕ, Integrable (fun ω ↦ (F M ω) ^ 2) P ∧
        √(∫ ω, (F M ω) ^ 2 ∂P) ≤ ∑ k ∈ Finset.range M, 5 * ((v k : ℝ) + (μ k) ^ 2) := by
      intro M
      induction M with
      | zero =>
          simp only [F, Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero, Real.sqrt_zero, le_refl, and_true]
          exact integrable_zero _ _ _
      | succ M ih =>
          have hstep : F (M + 1) = fun ω ↦ F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2 := by
            funext ω; exact Finset.sum_range_succ _ M
          rw [hstep]
          have hF_meas : AEStronglyMeasurable (F M) P := by
            have heq : F M = ∑ k ∈ Finset.range M, fun ω ↦ ⟪u ω, ψ k⟫_ℝ ^ 2 := by
              ext ω; simp [F]
            rw [heq]
            exact Finset.aestronglyMeasurable_sum (Finset.range M) fun k _ ↦
              (hlaw k).aemeasurable.aestronglyMeasurable.pow 2
          have hterm_meas : AEStronglyMeasurable (fun ω ↦ ⟪u ω, ψ M⟫_ℝ ^ 2) P :=
            (hlaw M).aemeasurable.aestronglyMeasurable.pow 2
          obtain ⟨hint_s, hval_s⟩ := integral_add_sq_le_sq_sqrt
            (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (fun _ ↦ sq_nonneg _) hF_meas hterm_meas ih.1 (hcoord4 M).1
          refine ⟨hint_s, ?_⟩
          have hsqrt_le : √(∫ ω, (F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P) ≤
              √(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, (⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P) := by
            calc √(∫ ω, (F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P)
                ≤ √((√(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, (⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P)) ^ 2) :=
                  Real.sqrt_le_sqrt hval_s
              _ = √(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, (⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P) :=
                  Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rw [Finset.sum_range_succ]
          linarith [(hcoord4 M).2]
    obtain ⟨hint_N, hsqrt_N⟩ := haux N
    refine ⟨hint_N, ?_⟩
    have hsum_le : (∑ k ∈ Finset.range N, 5 * ((v k : ℝ) + (μ k) ^ 2)) ≤ 5 * S₂ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity) (by norm_num)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_N.trans hsum_le) 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    nlinarith
  have hae_summ : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ ⟪u ω, ψ k⟫_ℝ ^ 2) := by
    filter_upwards with ω
    simpa only [real_inner_comm (u ω) (ψ _), ← sq] using ψ.summable_inner_mul_inner (u ω) (u ω)
  have hae_norm_sq : ∀ᵐ ω ∂P, ‖u ω‖ ^ 2 = ∑' k : ℕ, ⟪u ω, ψ k⟫_ℝ ^ 2 := by
    filter_upwards with ω
    have hparseval := ψ.tsum_inner_mul_inner (u ω) (u ω)
    rw [real_inner_self_eq_norm_sq (u ω)] at hparseval
    rw [← hparseval]
    refine tsum_congr fun k ↦ ?_
    rw [real_inner_comm, ← sq]
  let g_enn : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal ((F N ω) ^ 2)
  have hg_meas : ∀ N : ℕ, AEMeasurable (g_enn N) P := fun N ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hF_ind N).1.aemeasurable
  have hg_mono : ∀ N M : ℕ, N ≤ M → g_enn N ≤ g_enn M := fun N M hNM ω ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ ↦ sq_nonneg _
  have hg_tendsto : ∀ᵐ ω ∂P,
    Tendsto (fun N ↦ g_enn N ω) atTop (𝓝 (ENNReal.ofReal (‖u ω‖ ^ 4))) := by
    filter_upwards [hae_norm_sq, hae_summ] with ω hω hsumm
    have ht1 : Tendsto (fun N ↦ F N ω) atTop (𝓝 (‖u ω‖ ^ 2)) := by
      rw [hω]
      exact hsumm.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N ↦ (F N ω) ^ 2) atTop (𝓝 ((‖u ω‖ ^ 2) ^ 2)) := ht1.pow 2
    have h4 : (‖u ω‖ ^ 2) ^ 2 = ‖u ω‖ ^ 4 := by ring
    rw [h4] at ht2
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht2
  have hlint_mct := lintegral_tendsto_of_tendsto_of_monotone hg_meas
    (Filter.Eventually.of_forall fun ω N M hNM ↦ hg_mono N M hNM ω) hg_tendsto
  have hlint_bound : ∫⁻ ω, ENNReal.ofReal (‖u ω‖ ^ 4) ∂P ≤ ENNReal.ofReal (25 * S₂ ^ 2) := by
    refine le_of_tendsto hlint_mct (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only [g_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_ind N).1 (ae_of_all P fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hF_ind N).2
  have hu4_int : Integrable (fun ω ↦ ‖u ω‖ ^ 4) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hu.norm.pow 4)
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (u ω)) 4)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_bound)
  refine ⟨hu4_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hu4_int (ae_of_all P fun _ ↦ by positivity)]
  exact hlint_bound

/-- Cauchy-Schwarz bound on `∫ ω in s, f ω ^ 2 ∂P` from a fourth-moment bound. -/
theorem setIntegral_sq_le_of_integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (_hX0 : ∀ ω, 0 ≤ X ω)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (hX4 : Integrable (fun ω ↦ X ω ^ 4) P)
    {C₄ : ℝ} (hC₄0 : 0 ≤ C₄) (hC₄ : ∫ ω, X ω ^ 4 ∂P ≤ C₄)
    {S : Set Ω} (hS : MeasurableSet S) :
    ∫ ω in S, X ω ^ 2 ∂P ≤ √(C₄ + 1) * (P.real S) ^ (1 / 2 : ℝ) := by
  by_cases hp0 : P.real S = 0
  · have hP0 : P S = 0 := by
      have hne : P S ≠ ⊤ := measure_ne_top P S
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hp0
      exact hp0.resolve_right hne
    rw [setIntegral_measure_zero _ hP0, hp0, Real.zero_rpow (by norm_num), mul_zero]
  · have hp_pos : 0 < P.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hC_pos : 0 < C₄ + 1 := by linarith
    let t : ℝ := √(P.real S / (C₄ + 1))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hp_pos hC_pos)
    have ht_sq : t ^ 2 = P.real S / (C₄ + 1) := Real.sq_sqrt (div_nonneg hp_pos.le hC_pos.le)
    have hpt : ∀ ω ∈ S, X ω ^ 2 ≤ (t / 2) * X ω ^ 4 + (2 * t)⁻¹ := fun ω _ ↦ by
      have hsq : 0 ≤ (t * X ω ^ 2 - 1) ^ 2 := sq_nonneg _
      have h1 : 2 * t * X ω ^ 2 ≤ t ^ 2 * X ω ^ 4 + 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * t)⁻¹)
      have hl : (2 * t)⁻¹ * (2 * t * X ω ^ 2) = X ω ^ 2 := by field_simp [ht_pos.ne']
      have hr : (2 * t)⁻¹ * (t ^ 2 * X ω ^ 4 + 1) = (t / 2) * X ω ^ 4 + (2 * t)⁻¹ := by
        field_simp [ht_pos.ne']
      linarith
    have hint_rhs : IntegrableOn (fun ω ↦ (t / 2) * X ω ^ 4 + (2 * t)⁻¹) S P :=
      ((hX4.const_mul (t / 2)).add (integrable_const _)).integrableOn
    have hmono := setIntegral_mono_on hX2.integrableOn hint_rhs hS hpt
    have hint1 : IntegrableOn (fun ω ↦ (t / 2) * X ω ^ 4) S P := by
      simpa only [Pi.smul_apply, smul_eq_mul] using (hX4.const_mul (t / 2)).integrableOn
    rw [integral_add hint1 (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real.eq_def] at hmono
    have hset4 : ∫ ω in S, X ω ^ 4 ∂P ≤ C₄ :=
      (setIntegral_le_integral hX4 (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans hC₄
    have hcomb : (t / 2) * (∫ ω in S, X ω ^ 4 ∂P) + (P S).toReal * (2 * t)⁻¹ ≤
        (t / 2) * (C₄ + 1) + (P.real S) * (2 * t)⁻¹ := by
      have : (P S).toReal = P.real S := rfl
      rw [this]
      nlinarith
    have halg : (t / 2) * (C₄ + 1) + (P.real S) * (2 * t)⁻¹ =
        √(C₄ + 1) * (P.real S) ^ (1 / 2 : ℝ) := by
      have hsqrt_eq : (P.real S) ^ (1 / 2 : ℝ) = √(P.real S) := (Real.sqrt_eq_rpow _).symm
      rw [hsqrt_eq]
      have ht_eq : t = √(P.real S) / √(C₄ + 1) := Real.sqrt_div hp_pos.le (C₄ + 1)
      rw [ht_eq]
      have hs1 : √(C₄ + 1) ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      have hs2 : √(P.real S) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hsqC : √(C₄ + 1) ^ 2 = C₄ + 1 := Real.sq_sqrt hC_pos.le
      have hsqP : √(P.real S) ^ 2 = P.real S := Real.sq_sqrt hp_pos.le
      field_simp [hs1, hs2]
      nlinarith
    linarith

private lemma exp_neg_mul_rpow_le_const {p c₀ : ℝ} (hp : 0 < p) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u → Real.exp (-c₀ * u ^ p) ≤ C * u ^ (-2 : ℝ) := by
  let N : ℕ := Nat.ceil (2 / p) + 1
  have hN_ge : 2 / p ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 / p)
    dsimp only [N]
    push_cast
    linarith
  have hNp : 2 ≤ (N : ℝ) * p := by
    have := (div_le_iff₀ hp).mp hN_ge
    linarith
  refine ⟨(N.factorial : ℝ) * (c₀ ^ N)⁻¹, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hx_nn : 0 ≤ c₀ * u ^ p := by positivity
  have hsum_le := Real.sum_le_exp_of_nonneg hx_nn (N + 1)
  have hterm_le : (c₀ * u ^ p) ^ N / (N.factorial : ℝ) ≤ Real.exp (c₀ * u ^ p) := by
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    exact (Finset.single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum_le
  have hexp_inv : Real.exp (-c₀ * u ^ p) ≤ (N.factorial : ℝ) * ((c₀ * u ^ p) ^ N)⁻¹ := by
    rw [show -c₀ * u ^ p = -(c₀ * u ^ p) by ring, Real.exp_neg]
    have hpos_lhs : 0 < (c₀ * u ^ p) ^ N / (N.factorial : ℝ) := by positivity
    calc (Real.exp (c₀ * u ^ p))⁻¹
        ≤ ((c₀ * u ^ p) ^ N / (N.factorial : ℝ))⁻¹ := inv_anti₀ hpos_lhs hterm_le
      _ = (N.factorial : ℝ) * ((c₀ * u ^ p) ^ N)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hpow_u : ((u ^ p) ^ N)⁻¹ ≤ u ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (u ^ p) N, ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  calc Real.exp (-c₀ * u ^ p)
      ≤ (N.factorial : ℝ) * ((c₀ * u ^ p) ^ N)⁻¹ := hexp_inv
    _ = ((N.factorial : ℝ) * (c₀ ^ N)⁻¹) * ((u ^ p) ^ N)⁻¹ := by
        rw [mul_pow, mul_inv]; ring
    _ ≤ ((N.factorial : ℝ) * (c₀ ^ N)⁻¹) * u ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_u (by positivity)

/-- Sub-exponential `m` growth bound showing `(nm) * exp(-c₀ n^(1/(1+2αtilde)))` is dominated by
both `n^(-2αtilde/(1+2αtilde))` and `m⁻¹`. -/
theorem subexp_nm_rate_le {α αtilde c c_m A c₀ : ℝ} (_hα : 0 < α) (hαtilde : 0 < αtilde)
    (hc : 0 < c) (_hc_m : 0 < c_m) (hA : max α αtilde < A) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      (m : ℝ) ≤ c_m * Real.exp (c * (n : ℝ) ^ (1 / (1 + 2 * A))) →
      ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤
        C * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ∧
      ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ (1 / (1 + 2 * αtilde))) ≤
        C * (m : ℝ)⁻¹ := by
  have hAt : αtilde < A := lt_of_le_of_lt (le_max_right α αtilde) hA
  have hA_pos : 0 < A := hαtilde.trans hAt
  let p₁ : ℝ := 1 / (1 + 2 * αtilde)
  let p₂ : ℝ := 1 / (1 + 2 * A)
  have hp₁ : 0 < p₁ := by dsimp [p₁]; positivity
  have hp₂ : 0 < p₂ := by dsimp [p₂]; positivity
  have hp_diff : 0 < p₁ - p₂ :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  let r₀ : ℝ := (4 * c / c₀) ^ (1 / (p₁ - p₂))
  have hr₀_pos : 0 < r₀ := by positivity
  let M₀ : ℝ := 2 * c * (max 1 r₀) ^ p₂
  have hM₀_nn : 0 ≤ M₀ := by positivity
  obtain ⟨C_tail, hC_tail, htail_bound⟩ :=
    exp_neg_mul_rpow_le_const hp₁ (show 0 < c₀ / 2 by linarith)
  let C_base : ℝ := max 1 c_m ^ 2 * Real.exp M₀ * C_tail
  refine ⟨C_base, by positivity, fun {m n} hm hn hm_bound ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hexp_diff_le : 2 * c * (n : ℝ) ^ p₂ - (c₀ / 2) * (n : ℝ) ^ p₁ ≤ M₀ := by
    rcases le_or_gt (n : ℝ) (max 1 r₀) with hn_le | hn_gt
    · have hpow_le : (n : ℝ) ^ p₂ ≤ (max 1 r₀) ^ p₂ :=
        Real.rpow_le_rpow hn_pos.le hn_le hp₂.le
      have hsub_le : 2 * c * (n : ℝ) ^ p₂ - (c₀ / 2) * (n : ℝ) ^ p₁ ≤ 2 * c * (n : ℝ) ^ p₂ := by
        linarith [show 0 ≤ (c₀ / 2) * (n : ℝ) ^ p₁ by positivity]
      exact hsub_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    · have hr₀_lt : r₀ < (n : ℝ) := lt_of_le_of_lt (le_max_right 1 r₀) hn_gt
      have hp_eq : (n : ℝ) ^ p₁ = (n : ℝ) ^ p₂ * (n : ℝ) ^ (p₁ - p₂) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      have hdiff_ge : 4 * c / c₀ ≤ (n : ℝ) ^ (p₁ - p₂) := by
        have hrp := Real.rpow_le_rpow hr₀_pos.le hr₀_lt.le hp_diff.le
        dsimp only [r₀] at hrp
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_diff.ne', Real.rpow_one] at hrp
      have hmul_le : 2 * c * (n : ℝ) ^ p₂ ≤ (c₀ / 2) * (n : ℝ) ^ p₁ := by
        rw [hp_eq]
        calc 2 * c * (n : ℝ) ^ p₂
            = ((c₀ / 2) * (4 * c / c₀)) * (n : ℝ) ^ p₂ := by
                field_simp [hc₀.ne']; ring
          _ ≤ ((c₀ / 2) * (n : ℝ) ^ (p₁ - p₂)) * (n : ℝ) ^ p₂ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiff_ge (by positivity)) (by positivity)
          _ = (c₀ / 2) * ((n : ℝ) ^ p₂ * (n : ℝ) ^ (p₁ - p₂)) := by ring
      linarith
  have hm_sq : (m : ℝ) ^ 2 ≤ max 1 c_m ^ 2 * Real.exp (2 * c * (n : ℝ) ^ p₂) := by
    have hcm_le : c_m ≤ max 1 c_m := le_max_right 1 c_m
    have h1 : (m : ℝ) ≤ max 1 c_m * Real.exp (c * (n : ℝ) ^ p₂) :=
      hm_bound.trans (mul_le_mul_of_nonneg_right hcm_le (Real.exp_nonneg _))
    have hsq := pow_le_pow_left₀ hm_pos.le h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (c * (n : ℝ) ^ p₂) = 2 * c * (n : ℝ) ^ p₂ by ring]
      using hsq
  have hprod_bound : (n : ℝ) * (m : ℝ) ^ 2 * Real.exp (-c₀ * (n : ℝ) ^ p₁) ≤
      C_base * (n : ℝ) ^ (-1 : ℝ) := by
    have hexp_split : Real.exp (2 * c * (n : ℝ) ^ p₂) * Real.exp (-c₀ * (n : ℝ) ^ p₁) =
        Real.exp (2 * c * (n : ℝ) ^ p₂ - (c₀ / 2) * (n : ℝ) ^ p₁) *
          Real.exp (-(c₀ / 2) * (n : ℝ) ^ p₁) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hexp_M₀ : Real.exp (2 * c * (n : ℝ) ^ p₂ - (c₀ / 2) * (n : ℝ) ^ p₁) ≤ Real.exp M₀ :=
      Real.exp_le_exp.mpr hexp_diff_le
    have htail_n := htail_bound (n : ℝ) hn1
    have hn_pow : (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc (n : ℝ) * (m : ℝ) ^ 2 * Real.exp (-c₀ * (n : ℝ) ^ p₁)
        ≤ (n : ℝ) * (max 1 c_m ^ 2 * Real.exp (2 * c * (n : ℝ) ^ p₂)) *
            Real.exp (-c₀ * (n : ℝ) ^ p₁) := by
            gcongr
      _ = max 1 c_m ^ 2 * (n : ℝ) *
            (Real.exp (2 * c * (n : ℝ) ^ p₂) * Real.exp (-c₀ * (n : ℝ) ^ p₁)) := by ring
      _ = max 1 c_m ^ 2 * (n : ℝ) *
            (Real.exp (2 * c * (n : ℝ) ^ p₂ - (c₀ / 2) * (n : ℝ) ^ p₁) *
              Real.exp (-(c₀ / 2) * (n : ℝ) ^ p₁)) := by rw [hexp_split]
      _ ≤ max 1 c_m ^ 2 * (n : ℝ) * (Real.exp M₀ * (C_tail * (n : ℝ) ^ (-2 : ℝ))) := by
            gcongr
      _ = C_base * ((n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by dsimp only [C_base]; ring
      _ = C_base * (n : ℝ) ^ (-1 : ℝ) := by rw [hn_pow]
  refine ⟨?_, ?_⟩
  · have hm_le_msq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hn_rpow_le : (n : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have h12at : 0 < 1 + 2 * αtilde := by linarith
      rw [le_div_iff₀ h12at]
      linarith
    calc ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ p₁)
        = (n : ℝ) * (m : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ p₁) := by rw [hN_cast]
      _ ≤ (n : ℝ) * (m : ℝ) ^ 2 * Real.exp (-c₀ * (n : ℝ) ^ p₁) := by gcongr
      _ ≤ C_base * (n : ℝ) ^ (-1 : ℝ) := hprod_bound
      _ ≤ C_base * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) :=
          mul_le_mul_of_nonneg_left hn_rpow_le (by positivity)
  · have hn_rpow_le1 : (n : ℝ) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have hmul_m : ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ p₁) * (m : ℝ) ≤ C_base := by
      calc ((n * m : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ) ^ p₁) * (m : ℝ)
          = (n : ℝ) * (m : ℝ) ^ 2 * Real.exp (-c₀ * (n : ℝ) ^ p₁) := by rw [hN_cast]; ring
        _ ≤ C_base * (n : ℝ) ^ (-1 : ℝ) := hprod_bound
        _ ≤ C_base * 1 := mul_le_mul_of_nonneg_left hn_rpow_le1 (by positivity)
        _ = C_base := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]
    exact hmul_m

private lemma integral_norm_pow_four_le_of_coord_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (ψ : HilbertBasis ℕ ℝ L2Unit)
    {u : Ω → L2Unit} (hu : AEStronglyMeasurable u P) {B : ℕ → ℝ} (hB0 : ∀ k, 0 ≤ B k)
    (hB_sum : Summable B)
    (hcoord4 : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, ψ k⟫_ℝ ^ 4) P ∧
      √(∫ ω, ⟪u ω, ψ k⟫_ℝ ^ 4 ∂P) ≤ B k) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 4) P ∧
      ∫ ω, ‖u ω‖ ^ 4 ∂P ≤ (∑' k : ℕ, B k) ^ 2 := by
  let S₂ : ℝ := ∑' k : ℕ, B k
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg hB0
  let F : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, ⟪u ω, ψ k⟫_ℝ ^ 2
  have hF_ind : ∀ N : ℕ, Integrable (fun ω ↦ (F N ω) ^ 2) P ∧
      ∫ ω, (F N ω) ^ 2 ∂P ≤ S₂ ^ 2 := by
    intro N
    have haux : ∀ M : ℕ, Integrable (fun ω ↦ (F M ω) ^ 2) P ∧
        √(∫ ω, (F M ω) ^ 2 ∂P) ≤ ∑ k ∈ Finset.range M, B k := by
      intro M
      induction M with
      | zero =>
          simp only [F, Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, integral_zero, Real.sqrt_zero, le_refl, and_true]
          exact integrable_zero _ _ _
      | succ M ih =>
          have hstep : F (M + 1) = fun ω ↦ F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2 := by
            funext ω; exact Finset.sum_range_succ _ M
          rw [hstep]
          have hF_meas : AEStronglyMeasurable (F M) P := by
            have heq : F M = ∑ k ∈ Finset.range M, fun ω ↦ ⟪u ω, ψ k⟫_ℝ ^ 2 := by
              ext ω; simp [F]
            rw [heq]
            exact Finset.aestronglyMeasurable_sum (Finset.range M) fun k _ ↦
              (hu.inner aestronglyMeasurable_const).pow 2
          have hterm_meas : AEStronglyMeasurable (fun ω ↦ ⟪u ω, ψ M⟫_ℝ ^ 2) P :=
            (hu.inner aestronglyMeasurable_const).pow 2
          have hpow : (fun ω ↦ (⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2) = fun ω ↦ ⟪u ω, ψ M⟫_ℝ ^ 4 := by
            funext ω; ring
          obtain ⟨hint_s, hval_s⟩ := integral_add_sq_le_sq_sqrt
            (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (fun _ ↦ sq_nonneg _) hF_meas hterm_meas ih.1 (hpow ▸ (hcoord4 M).1)
          refine ⟨hint_s, ?_⟩
          have hsqrt_le : √(∫ ω, (F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P) ≤
              √(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, ⟪u ω, ψ M⟫_ℝ ^ 4 ∂P) := by
            calc √(∫ ω, (F M ω + ⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P)
                ≤ √((√(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, (⟪u ω, ψ M⟫_ℝ ^ 2) ^ 2 ∂P)) ^ 2) :=
                  Real.sqrt_le_sqrt hval_s
              _ = √(∫ ω, (F M ω) ^ 2 ∂P) + √(∫ ω, ⟪u ω, ψ M⟫_ℝ ^ 4 ∂P) := by
                  rw [hpow]
                  exact Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rw [Finset.sum_range_succ]
          linarith [(hcoord4 M).2]
    obtain ⟨hint_N, hsqrt_N⟩ := haux N
    refine ⟨hint_N, ?_⟩
    have hsum_le : (∑ k ∈ Finset.range N, B k) ≤ S₂ := hB_sum.sum_le_tsum _ fun _ _ ↦ hB0 _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_N.trans hsum_le) 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  have hae_summ : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ ⟪u ω, ψ k⟫_ℝ ^ 2) := by
    filter_upwards with ω
    simpa only [real_inner_comm (u ω) (ψ _), ← sq] using ψ.summable_inner_mul_inner (u ω) (u ω)
  have hae_norm_sq : ∀ᵐ ω ∂P, ‖u ω‖ ^ 2 = ∑' k : ℕ, ⟪u ω, ψ k⟫_ℝ ^ 2 := by
    filter_upwards with ω
    have hparseval := ψ.tsum_inner_mul_inner (u ω) (u ω)
    rw [real_inner_self_eq_norm_sq (u ω)] at hparseval
    rw [← hparseval]
    refine tsum_congr fun k ↦ ?_
    rw [real_inner_comm, ← sq]
  let g_enn : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal ((F N ω) ^ 2)
  have hg_meas : ∀ N : ℕ, AEMeasurable (g_enn N) P := fun N ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hF_ind N).1.aemeasurable
  have hg_mono : ∀ N M : ℕ, N ≤ M → g_enn N ≤ g_enn M := fun N M hNM ω ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ ↦ sq_nonneg _
  have hg_tendsto : ∀ᵐ ω ∂P,
    Tendsto (fun N ↦ g_enn N ω) atTop (𝓝 (ENNReal.ofReal (‖u ω‖ ^ 4))) := by
    filter_upwards [hae_norm_sq, hae_summ] with ω hω hsumm
    have ht1 : Tendsto (fun N ↦ F N ω) atTop (𝓝 (‖u ω‖ ^ 2)) := by
      rw [hω]
      exact hsumm.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N ↦ (F N ω) ^ 2) atTop (𝓝 ((‖u ω‖ ^ 2) ^ 2)) := ht1.pow 2
    have h4 : (‖u ω‖ ^ 2) ^ 2 = ‖u ω‖ ^ 4 := by ring
    rw [h4] at ht2
    exact (ENNReal.continuous_ofReal.tendsto _).comp ht2
  have hlint_mct := lintegral_tendsto_of_tendsto_of_monotone hg_meas
    (Filter.Eventually.of_forall fun ω N M hNM ↦ hg_mono N M hNM ω) hg_tendsto
  have hlint_bound : ∫⁻ ω, ENNReal.ofReal (‖u ω‖ ^ 4) ∂P ≤ ENNReal.ofReal (S₂ ^ 2) := by
    refine le_of_tendsto hlint_mct (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only [g_enn]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_ind N).1 (ae_of_all P fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hF_ind N).2
  have hu4_int : Integrable (fun ω ↦ ‖u ω‖ ^ 4) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hu.norm.pow 4)
      (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (u ω)) 4)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_bound)
  refine ⟨hu4_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hu4_int (ae_of_all P fun _ ↦ by positivity)]
  exact hlint_bound

private lemma sum_fin_split_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ j : Fin m, f j) = f ⟨0, hm⟩ + ∑ j : Fin m, if j.1 = 0 then 0 else f j := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hm⟩)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ if j.1 = 0 then 0 else f j)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [hj0]

private lemma sum_fin_ite_val_eq_zero {m : ℕ} (hm : 0 < m) (a b : ℝ) :
    (∑ j : Fin m, if j.1 = 0 then a else b) = a + ((m - 1 : ℕ) : ℝ) * b := by
  rw [sum_fin_split_zero hm]
  simp only [↓reduceIte]
  congr 1
  have hcard : (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin m ↦ if j.1 = 0 then (0 : ℝ) else if j.1 = 0 then a else b)
    (Finset.mem_univ ⟨0, hm⟩)]
  simp only [↓reduceIte, zero_add]
  have hconst : ∀ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
      (if j.1 = 0 then (0 : ℝ) else if j.1 = 0 then a else b) = b := by
    intro j hj
    have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [hj0]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]

private lemma hasLaw_finset_sum_mul_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → ℝ} (hZ : iIndepFun Z P) {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hlaw : ∀ i, HasLaw (Z i) (gaussianReal (μ i) (v i)) P)
    (s : Finset ι) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z i ω)
      (gaussianReal (∑ i ∈ s, c i * μ i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
  classical
  let Z' : ι → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (Z i)
  have hZ'_meas : ∀ i, Measurable (Z' i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hZ'_ae : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hZ'_ind : iIndepFun Z' P := hZ.congr hZ'_ae
  have hlaw' : ∀ i, HasLaw (Z' i) (gaussianReal (μ i) (v i)) P :=
    fun i ↦ (hlaw i).congr (hZ'_ae i).symm
  have hs' : HasLaw (fun ω ↦ ∑ i ∈ s, c i * Z' i ω)
      (gaussianReal (∑ i ∈ s, c i * μ i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact ⟨aemeasurable_const, by simp⟩
    | @insert i₀ s' hi₀ ih =>
        simp only [Finset.sum_insert hi₀]
        have hdisj : Disjoint ({i₀} : Set ι) (s' : Set ι) :=
          Set.disjoint_singleton_left.mpr (by simpa using hi₀)
        have hind_blk := indep_blockSigma_of_disjoint hZ'_ind hZ'_meas hdisj
        have hm1 : Measurable[blockSigma Z' {i₀}] (fun ω ↦ c i₀ * Z' i₀ ω) :=
          measurable_const.mul (measurable_blockSigma_of_mem (Set.mem_singleton i₀))
        have hm2 : Measurable[blockSigma Z' (s' : Set ι)]
            (fun ω ↦ ∑ i ∈ s', c i * Z' i ω) :=
          Finset.measurable_sum s' fun i hi ↦
            measurable_const.mul (measurable_blockSigma_of_mem hi)
        have hind_fun : IndepFun (fun ω ↦ c i₀ * Z' i₀ ω)
            (fun ω ↦ ∑ i ∈ s', c i * Z' i ω) P := by
          rw [indepFun_iff_measure_inter_preimage_eq_mul]
          intro A B hA hB
          rw [Indep_iff] at hind_blk
          exact hind_blk _ _ (hm1 hA) (hm2 hB)
        have hhead := gaussianReal_const_mul (hlaw' i₀) (c i₀)
        have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_fun hhead ih
        exact ⟨hhead.aemeasurable.add ih.aemeasurable, hmap⟩
  refine hs'.congr ?_
  filter_upwards [ae_ball_iff s.countable_toSet |>.mpr fun i _ ↦ hZ'_ae i] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

private lemma integrable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have heq : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = fun ω ↦ f i ω + ∑ j ∈ s, f j ω := by
        ext ω; exact Finset.sum_insert hi
      rw [heq]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Partition a set integral over `{a ≤ κ < b}` into level sets `{κ = k}`. -/
theorem setIntegral_partition_Ico_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {κ : Ω → ℕ} (hκ : AEMeasurable κ P) {a b : ℕ}
    (hf : Integrable f P) :
    ∫ ω in {ω | a ≤ κ ω ∧ κ ω < b}, f ω ∂P =
      ∑ k ∈ Finset.Ico a b, ∫ ω in {ω | κ ω = k}, f ω ∂P := by
  let κ' : Ω → ℕ := hκ.mk κ
  have hκ'_meas : Measurable κ' := hκ.measurable_mk
  have hκ'_ae : κ =ᵐ[P] κ' := hκ.ae_eq_mk
  have hdisj : PairwiseDisjoint (Finset.Ico a b : Set ℕ) (fun k : ℕ ↦ {ω | κ' ω = k}) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨hi, hj⟩
    exact hij (hi.symm.trans hj)
  have hmeas : ∀ k ∈ Finset.Ico a b, MeasurableSet {ω | κ' ω = k} :=
    fun k _ ↦ hκ'_meas (measurableSet_singleton k)
  have hunion : (⋃ k ∈ Finset.Ico a b, {ω | κ' ω = k}) = {ω | a ≤ κ' ω ∧ κ' ω < b} := by
    ext ω
    simp [Finset.mem_Ico]
  have hset_main : ({ω | a ≤ κ ω ∧ κ ω < b} : Set Ω) =ᵐ[P] {ω | a ≤ κ' ω ∧ κ' ω < b} := by
    filter_upwards [hκ'_ae] with ω hω
    simp only [hω]
  have hset_k : ∀ k : ℕ, ({ω | κ ω = k} : Set Ω) =ᵐ[P] {ω | κ' ω = k} := by
    intro k
    filter_upwards [hκ'_ae] with ω hω
    simp only [hω]
  rw [setIntegral_congr_set hset_main, ← hunion,
    integral_biUnion_finset (Finset.Ico a b) hmeas hdisj fun _ _ ↦ hf.integrableOn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (setIntegral_congr_set (hset_k k)).symm

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma mode_stdGaussian_iIndepFun (M : TwoLevelFreqSetup m Ω P) (k : ℕ) :
    iIndepFun (Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
      (fun (j : Fin m) ω ↦ M.wienerCoord j k ω)) P := by
  let emb : Fin m ⊕ Fin m → (Fin m × ℕ) ⊕ (Fin m × ℕ) :=
    Sum.elim (fun j ↦ Sum.inl (j, k)) (fun j ↦ Sum.inr (j, k))
  have hinj : Function.Injective emb := by
    rintro (j₁ | j₁) (j₂ | j₂) h
    · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj h)).1
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h.symm Sum.inl_ne_inr
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).1
  have hpre := M.h_indep.precomp hinj
  refine hpre.congr ?_
  rintro (j | j)
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_def, emb, Sum.elim_inr]
      exact (M.wienerCoord_def j k ω).symm

private lemma mode_stdGaussian_hasLaw (M : TwoLevelFreqSetup m Ω P) (k : ℕ)
    (a : Fin m ⊕ Fin m) :
    HasLaw (Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
      (fun (j : Fin m) ω ↦ M.wienerCoord j k ω) a) (gaussianReal 0 1) P := by
  rcases a with j | j
  · exact M.hξ_law j k
  · exact M.wienerCoord_hasLaw j k

private lemma rpow_neg_half_sq_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

/-- Fourth-moment integrability and upper bound for `doubleThreshEstF`. -/
theorem doubleThreshEstF_fourth_moment_le (M : TwoLevelFreqSetup m Ω P) {n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (gStar : L2Unit) :
    Integrable
      (fun ω ↦ ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
        M.subjOneFunc gStar ω‖ ^ 4) P ∧
      ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 4 ∂P ≤
        784 * ((k₁ : ℝ) / (n : ℝ) +
          (∑ k ∈ Finset.Ico k₁ k₂,
            ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
              (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) +
          ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))) ^ 2 := by
  have := M.isProbabilityMeasure
  have hm0 : 0 < m := by omega
  have hm1_ne : (((m - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let j₀ : Fin m := ⟨0, hm0⟩
  let u : Ω → L2Unit :=
    fun ω ↦ doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_doubleThreshEstF M.ψ k₁ k₂).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub (M.aestronglyMeasurable_subjOneFunc gStar)
  have hsubj_ae : ∀ k : ℕ, ∀ᵐ ω ∂P,
      ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ = ⟪gStar, M.ψ k⟫_ℝ + √(M.tlam k : ℝ) * M.ξ j₀ k ω := by
    intro k
    filter_upwards [karhunenLoeve_inner_basis_ae M.ψ gStar M.summable_tlam (M.hξ_law j₀) k]
      with ω hω
    rw [M.subjOneFunc_eq_of_pos hm0, M.subjFunc_def]
    exact hω
  let coordVal : ℕ → ℝ := fun k ↦
    if k < k₁ then (n : ℝ)⁻¹
    else if k < k₂ then
      (M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) + (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
    else ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)
  have hcoord4 : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 4) P ∧
      √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P) ≤ 28 * coordVal k := by
    intro k
    by_cases h1 : k < k₁
    · have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
          fun ω ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j₀ k ω := by
        filter_upwards [M.obsMatrix_ae_eq n gStar, hsubj_ae k] with ω hobs hsub
        rw [show ⟪u ω, M.ψ k⟫_ℝ =
          ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
            ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
          inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          subjOneObs_apply_of_pos hm0, hobs j₀ k, hsub]
        ring
      have hlaw := (gaussianReal_const_mul (M.wienerCoord_hasLaw j₀ k)
        ((n : ℝ) ^ (-(1 / 2 : ℝ)))).congr hae
      obtain ⟨hint, hval⟩ := integral_pow_four_le_of_hasLaw_gaussianReal hlaw
      refine ⟨hint, ?_⟩
      have hv_eq : ((NNReal.mk (((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) : ℝ) =
          (n : ℝ)⁻¹ := by
        simp only [mul_one, NNReal.coe_mk]
        exact rpow_neg_half_sq_eq_inv hn
      rw [mul_zero, hv_eq, zero_pow two_ne_zero, add_zero] at hval
      simp only [coordVal, h1, ↓reduceIte]
      have h1' : ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P ≤ (28 * (n : ℝ)⁻¹) ^ 2 := by
        nlinarith [hval, sq_nonneg ((n : ℝ)⁻¹)]
      calc √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P)
          ≤ √((28 * (n : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt h1'
        _ = 28 * (n : ℝ)⁻¹ := Real.sqrt_sq (by positivity)
    · by_cases h2 : k < k₂
      · let Zk := Sum.elim (fun (j : Fin m) ω ↦ M.ξ j k ω)
          (fun (j : Fin m) ω ↦ M.wienerCoord j k ω)
        let ck : Fin m ⊕ Fin m → ℝ :=
          Sum.elim
            (fun j ↦ if j.1 = 0 then -√(M.tlam k : ℝ)
              else ((m - 1 : ℕ) : ℝ)⁻¹ * √(M.tlam k : ℝ))
            (fun j ↦ if j.1 = 0 then 0
              else ((m - 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
        have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
            fun ω ↦ ∑ a : Fin m ⊕ Fin m, ck a * Zk a ω := by
          filter_upwards [M.obsMatrix_ae_eq n gStar, hsubj_ae k] with ω hobs hsub
          rw [show ⟪u ω, M.ψ k⟫_ℝ =
            ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
              ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
            inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h, otherSubjMean_def, hsub,
            Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          have hobs_sum : (∑ j : Fin m, if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k) =
              ((m - 1 : ℕ) : ℝ) * ⟪gStar, M.ψ k⟫_ℝ +
                ∑ j : Fin m, if j.1 = 0 then 0
                  else √(M.tlam k : ℝ) * M.ξ j k ω +
                    ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
            have hterm : ∀ j : Fin m,
                (if j.1 = 0 then 0 else M.obsMatrix n gStar ω j k) =
                  (if j.1 = 0 then 0 else ⟪gStar, M.ψ k⟫_ℝ) +
                    (if j.1 = 0 then 0
                      else √(M.tlam k : ℝ) * M.ξ j k ω +
                        ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω) := by
              intro j
              rw [hobs j k]
              split_ifs <;> ring
            simp_rw [hterm, Finset.sum_add_distrib, sum_fin_ite_val_eq_zero hm0, zero_add]
          have hrhs_split := sum_fin_split_zero hm0
            (fun j : Fin m ↦ ck (Sum.inl j) * Zk (Sum.inl j) ω +
              ck (Sum.inr j) * Zk (Sum.inr j) ω)
          rw [hobs_sum, hrhs_split]
          have hhead : ck (Sum.inl j₀) * Zk (Sum.inl j₀) ω +
              ck (Sum.inr j₀) * Zk (Sum.inr j₀) ω = -√(M.tlam k : ℝ) * M.ξ j₀ k ω := by
            dsimp [ck, Zk, j₀]
            simp
          have htail : (∑ j : Fin m, if j.1 = 0 then 0
              else ck (Sum.inl j) * Zk (Sum.inl j) ω + ck (Sum.inr j) * Zk (Sum.inr j) ω) =
              ((m - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin m, if j.1 = 0 then 0
                else √(M.tlam k : ℝ) * M.ξ j k ω +
                  ((n : ℝ) ^ (-(1 / 2 : ℝ))) * M.wienerCoord j k ω := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [ck, Zk]
            split_ifs <;> ring
          rw [hhead, htail]
          field_simp [hm1_ne]
          ring
        have hlaw0 := (hasLaw_finset_sum_mul_gaussianReal (mode_stdGaussian_iIndepFun M k)
          (mode_stdGaussian_hasLaw M k) Finset.univ ck).congr hae
        obtain ⟨hint, hval⟩ := integral_pow_four_le_of_hasLaw_gaussianReal hlaw0
        refine ⟨hint, ?_⟩
        have hvar_eq : ((∑ a : Fin m ⊕ Fin m, NNReal.mk (ck a ^ 2) (sq_nonneg _) * 1 : ℝ≥0) : ℝ) =
            coordVal k := by
          simp only [coordVal, h1, h2, ↓reduceIte, mul_one, Fintype.sum_sum_type, NNReal.coe_add,
            NNReal.coe_sum]
          have hsq1 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
              (M.tlam k : ℝ) + ((m - 1 : ℕ) : ℝ) *
                (((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.tlam k : ℝ)) := by
            have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inl j) ^ 2) (sq_nonneg _) : ℝ)) =
                fun j : Fin m ↦ if j.1 = 0 then (M.tlam k : ℝ)
                  else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (M.tlam k : ℝ) := by
              ext j; dsimp [ck]
              split_ifs <;> simp [mul_pow, Real.sq_sqrt (M.tlam k).coe_nonneg]
            rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0]
          have hsq2 : (∑ j : Fin m, (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
              ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹) := by
            have hite : (fun j : Fin m ↦ (NNReal.mk (ck (Sum.inr j) ^ 2) (sq_nonneg _) : ℝ)) =
                fun j : Fin m ↦ if j.1 = 0 then 0
                  else ((m - 1 : ℕ) : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹ := by
              ext j; dsimp [ck]
              split_ifs
              · simp
              · rw [NNReal.coe_mk, mul_pow, rpow_neg_half_sq_eq_inv hn]
            rw [Finset.sum_congr rfl fun j _ ↦ congr_fun hite j, sum_fin_ite_val_eq_zero hm0,
              zero_add]
          rw [hsq1, hsq2]
          field_simp [hm1_ne]
        simp only [mul_zero, Finset.sum_const_zero, zero_pow two_ne_zero, add_zero] at hval
        rw [hvar_eq] at hval
        have h1' : ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P ≤ (28 * coordVal k) ^ 2 := by
          nlinarith [hval, show 0 ≤
            coordVal k by simp only [coordVal, h1, h2, ↓reduceIte]; positivity]
        calc √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P)
            ≤ √((28 * coordVal k) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = 28 * coordVal k :=
            Real.sqrt_sq (by simp only [coordVal, h1, h2, ↓reduceIte]; positivity)
      · have hae : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =ᵐ[P]
            fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ) + (-√(M.tlam k : ℝ)) * M.ξ j₀ k ω := by
          filter_upwards [hsubj_ae k] with ω hsub
          rw [show ⟪u ω, M.ψ k⟫_ℝ =
            ⟪doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω), M.ψ k⟫_ℝ -
              ⟪M.subjOneFunc gStar ω, M.ψ k⟫_ℝ from inner_sub_left _ _ _,
            inner_doubleThreshEstF_basis M.ψ k₁ k₂, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2, hsub]
          ring
        have hmul := gaussianReal_const_mul (M.hξ_law j₀ k) (-√(M.tlam k : ℝ))
        have hlaw := (gaussianReal_const_add hmul (-⟪gStar, M.ψ k⟫_ℝ)).congr hae
        obtain ⟨hint, hval⟩ := integral_pow_four_le_of_hasLaw_gaussianReal hlaw
        refine ⟨hint, ?_⟩
        simp only [mul_zero, zero_add, mul_one, NNReal.coe_mk, neg_sq,
          Real.sq_sqrt (M.tlam k).coe_nonneg, coordVal, h1, h2, ↓reduceIte] at hval ⊢
        have hcomm : ⟪gStar, M.ψ k⟫_ℝ = ⟪M.ψ k, gStar⟫_ℝ := real_inner_comm _ _
        rw [hcomm] at hval
        have h1' : ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P ≤
            (28 * (⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ))) ^ 2 := by
          nlinarith [hval, sq_nonneg (⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ))]
        calc √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P)
            ≤ √((28 * (⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1'
          _ = 28 * (⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)) := Real.sqrt_sq (by positivity)
  have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have htail_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2 + (M.tlam k : ℝ)) :=
    hg_sum.add M.summable_tlam
  have hB0 : ∀ k : ℕ, 0 ≤ 28 * coordVal k := fun k ↦ by
    dsimp [coordVal]; split_ifs <;> positivity
  have hB_sum : Summable (fun k : ℕ ↦ 28 * coordVal k) := by
    rw [← summable_nat_add_iff k₂]
    refine ((htail_sum.comp_injective (add_left_injective k₂)).mul_left 28).congr fun k ↦ ?_
    have hnot1 : ¬ (k + k₂ < k₁) := by omega
    have hnot2 : ¬ (k + k₂ < k₂) := by omega
    simp [coordVal, hnot1, hnot2]
  obtain ⟨hu4_int, hu4_val⟩ :=
    integral_norm_pow_four_le_of_coord_bound M.ψ hu hB0 hB_sum hcoord4
  have htsum_eq : (∑' k : ℕ, 28 * coordVal k) =
      28 * ((k₁ : ℝ) / (n : ℝ) +
        (∑ k ∈ Finset.Ico k₁ k₂,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) +
        ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))) := by
    rw [tsum_mul_left,
      ← (hB_sum.of_nonneg_of_le (fun _ ↦ by dsimp [coordVal]; split_ifs <;> positivity)
      (fun k ↦ by linarith [hB0 k])).sum_add_tsum_nat_add k₂,
      ← Finset.sum_range_add_sum_Ico coordVal hk, add_assoc]
    congr 1
    have hp1 : (∑ k ∈ Finset.range k₁, coordVal k) = (k₁ : ℝ) / (n : ℝ) := by
      have h1 : ∀ k ∈ Finset.range k₁, coordVal k = (n : ℝ)⁻¹ := fun k hkr ↦ by
        simp [coordVal, Finset.mem_range.mp hkr]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        div_eq_mul_inv]
    have hp2 : (∑ k ∈ Finset.Ico k₁ k₂, coordVal k) =
        ∑ k ∈ Finset.Ico k₁ k₂,
          ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
            (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)) := by
      refine Finset.sum_congr rfl fun k hkI ↦ ?_
      rcases Finset.mem_Ico.mp hkI with ⟨hk₁k, hkk₂⟩
      have hnot1 : ¬ (k < k₁) := not_lt.mpr hk₁k
      simp [coordVal, hnot1, hkk₂]
    have hp3 : (∑' k : ℕ, coordVal (k + k₂)) =
        ∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ)) := by
      refine tsum_congr fun k ↦ ?_
      have hnot1 : ¬ (k + k₂ < k₁) := by omega
      have hnot2 : ¬ (k + k₂ < k₂) := by omega
      simp [coordVal, hnot1, hnot2]
    rw [hp1, hp2, hp3, add_assoc]
  rw [htsum_eq, mul_pow, show (28 : ℝ) ^ 2 = 784 by norm_num] at hu4_val
  exact ⟨hu4_int, hu4_val⟩

/-- Fourth-moment integrability and upper bound for `threshEstG`. -/
theorem threshEstG_fourth_moment_le (M : TwoLevelFreqSetup m Ω P) {n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (K : ℕ) (gStar : L2Unit) :
    Integrable (fun ω ↦ ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 4) P ∧
      ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 4 ∂P ≤
        625 * ((∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
          ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) ^ 2 := by
  have := M.isProbabilityMeasure
  let u : Ω → L2Unit := fun ω ↦ threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar
  have hu : AEStronglyMeasurable u P :=
    ((stronglyMeasurable_threshEstG M.ψ K).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub aestronglyMeasurable_const
  let coordVal : ℕ → ℝ := fun k ↦
    if k < K then ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) else ⟪M.ψ k, gStar⟫_ℝ ^ 2
  have hcoord4 : ∀ k : ℕ, Integrable (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 4) P ∧
      √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P) ≤ 25 * coordVal k := by
    intro k
    by_cases hk : k < K
    · have heq : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ) =
          fun ω ↦ (-⟪gStar, M.ψ k⟫_ℝ) + allSubjMean (M.obsMatrix n gStar ω) k := by
        ext ω
        dsimp only [u]
        rw [inner_sub_left, inner_threshEstG_basis, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        ring
      have hlaw0 := gaussianReal_const_add (allSubjMean_hasLaw M hm hn gStar k) (-⟪gStar, M.ψ k⟫_ℝ)
      have hlaw : HasLaw (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ)
          (gaussianReal 0 (M.obsVar n k / (m : ℝ≥0))) P := by
        rw [add_neg_cancel] at hlaw0
        exact hlaw0.congr (Filter.Eventually.of_forall (congr_fun heq))
      obtain ⟨hint, hval⟩ := integral_pow_four_le_of_hasLaw_gaussianReal hlaw
      refine ⟨hint, ?_⟩
      simp only [coordVal, hk, ↓reduceIte]
      have hv_eq : ((M.obsVar n k / (m : ℝ≥0) : ℝ≥0) : ℝ) =
          ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := by
        push_cast; simp [M.coe_obsVar]
      rw [hv_eq, zero_pow two_ne_zero, add_zero] at hval
      have h1' : ∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P ≤
          (25 * (((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ))) ^ 2 := by
        nlinarith [hval, sq_nonneg (((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ))]
      calc √(∫ ω, ⟪u ω, M.ψ k⟫_ℝ ^ 4 ∂P)
          ≤ √((25 * (((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1'
        _ = 25 * (((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) := Real.sqrt_sq (by positivity)
    · have heq : (fun ω ↦ ⟪u ω, M.ψ k⟫_ℝ ^ 4) = fun _ ↦ (⟪M.ψ k, gStar⟫_ℝ ^ 2) ^ 2 := by
        ext ω
        dsimp only [u]
        rw [inner_sub_left, inner_threshEstG_basis, ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          zero_sub, real_inner_comm]
        ring
      rw [heq]
      simp only [coordVal, hk, ↓reduceIte]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (sq_nonneg _)]
      nlinarith [sq_nonneg ⟪M.ψ k, gStar⟫_ℝ]
  have htail_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm gStar (M.ψ _), ← sq] using M.ψ.summable_inner_mul_inner gStar gStar
  have hB0 : ∀ k : ℕ, 0 ≤ 25 * coordVal k := fun k ↦ by
    dsimp [coordVal]; split_ifs <;> positivity
  have hB_sum : Summable (fun k : ℕ ↦ 25 * coordVal k) := by
    rw [← summable_nat_add_iff K]
    refine ((htail_sum.comp_injective (add_left_injective K)).mul_left 25).congr fun k ↦ ?_
    have hnot : ¬ (k + K < K) := by omega
    simp [coordVal, hnot]
  obtain ⟨hu4_int, hu4_val⟩ :=
    integral_norm_pow_four_le_of_coord_bound M.ψ hu hB0 hB_sum hcoord4
  have htsum_eq : (∑' k : ℕ, 25 * coordVal k) =
      25 * ((∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
        ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) := by
    rw [tsum_mul_left,
      ← (hB_sum.of_nonneg_of_le (fun _ ↦ by dsimp [coordVal]; split_ifs <;> positivity)
      (fun k ↦ by linarith [hB0 k])).sum_add_tsum_nat_add K]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [coordVal, Finset.mem_range.mp hk]
    · refine tsum_congr fun k ↦ ?_
      have hnot : ¬ (k + K < K) := by omega
      simp [coordVal, hnot]
  rw [htsum_eq, mul_pow, show (25 : ℝ) ^ 2 = 625 by norm_num] at hu4_val
  exact ⟨hu4_int, hu4_val⟩

/-- Second- and fourth-moment integrability for the adaptive subject-specific estimator error. -/
theorem integrable_adaptEstF_sub (M : TwoLevelFreqSetup m Ω P) {n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (τ₁ τ₂ : ℝ) (gStar : L2Unit) :
    Integrable
      (fun ω ↦ ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2) P ∧
    Integrable
      (fun ω ↦ ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 4) P := by
  have := M.isProbabilityMeasure
  let N₁ : ℕ := Nat.sqrt n
  let N₂ : ℕ := Nat.sqrt (n * m)
  let dom : ℕ → Ω → ℝ := fun p ω ↦
    ∑ k₁ ∈ Finset.Ico 1 (N₁ + 1), ∑ k₂ ∈ Finset.Ico 1 (N₂ + 1),
      ‖doubleThreshEstF M.ψ k₁ (max k₁ k₂) (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ p
  have hdom_int : ∀ p : ℕ, p = 2 ∨ p = 4 → Integrable (dom p) P := fun p hp ↦ by
    refine integrable_finset_sum _ fun k₁ _ ↦ integrable_finset_sum _ fun k₂ _ ↦ ?_
    rcases hp with rfl | rfl
    · exact (doubleThreshEstF_mse M hm hn (le_max_left k₁ k₂) gStar).1
    · exact (doubleThreshEstF_fourth_moment_le M hm hn (le_max_left k₁ k₂) gStar).1
  have hpt : ∀ p : ℕ, ∀ ω : Ω,
      ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ p ≤ dom p ω := by
    intro p ω
    have hs₁ := adaptThreshF1_spec hn M.ψ τ₁ (M.obsMatrix n gStar ω)
    have hs₂ := adaptThreshF2_spec (by omega : 1 ≤ m) hn M.ψ τ₂ (M.obsMatrix n gStar ω)
    have hk₁_mem : adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω) ∈ Finset.Ico 1 (N₁ + 1) :=
      Finset.mem_Ico.mpr ⟨hs₁.1, Nat.lt_succ_of_le hs₁.2.1⟩
    have hk₂_mem : adaptThreshF2 M.ψ n τ₂ (M.obsMatrix n gStar ω) ∈ Finset.Ico 1 (N₂ + 1) :=
      Finset.mem_Ico.mpr ⟨hs₂.1, Nat.lt_succ_of_le hs₂.2.1⟩
    have hinner : ‖adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ p ≤
        ∑ k₂ ∈ Finset.Ico 1 (N₂ + 1),
          ‖doubleThreshEstF M.ψ (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω))
            (max (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω)) k₂)
            (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ p := by
      rw [adaptEstF_def]
      exact Finset.single_le_sum
        (f := fun k₂ ↦ ‖doubleThreshEstF M.ψ (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω))
          (max (adaptThreshF1 M.ψ n τ₁ (M.obsMatrix n gStar ω)) k₂)
          (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ p)
        (fun _ _ ↦ by positivity) hk₂_mem
    exact hinner.trans (Finset.single_le_sum
      (f := fun k₁ ↦ ∑ k₂ ∈ Finset.Ico 1 (N₂ + 1),
        ‖doubleThreshEstF M.ψ k₁ (max k₁ k₂) (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ p)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hk₁_mem)
  have hae_meas : AEStronglyMeasurable
      (fun ω ↦ adaptEstF M.ψ n τ₁ τ₂ (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω) P :=
    ((stronglyMeasurable_adaptEstF M.ψ n τ₁ τ₂).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub (M.aestronglyMeasurable_subjOneFunc gStar)
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (hdom_int 2 (Or.inl rfl)) (hae_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt 2 ω
  · refine Integrable.mono' (hdom_int 4 (Or.inr rfl)) (hae_meas.norm.pow 4)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt 4 ω

/-- Second- and fourth-moment integrability for the adaptive population estimator error. -/
theorem integrable_adaptEstG_sub (M : TwoLevelFreqSetup m Ω P) {n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (τ : ℝ) (gStar : L2Unit) :
    Integrable
      (fun ω ↦ ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 2) P ∧
    Integrable
      (fun ω ↦ ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ 4) P := by
  have := M.isProbabilityMeasure
  let N₂ : ℕ := Nat.sqrt (n * m)
  let dom : ℕ → Ω → ℝ := fun p ω ↦
    ∑ K ∈ Finset.Ico 1 (N₂ + 1), ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ p
  have hdom_int : ∀ p : ℕ, p = 2 ∨ p = 4 → Integrable (dom p) P := fun p hp ↦ by
    refine integrable_finset_sum _ fun K _ ↦ ?_
    rcases hp with rfl | rfl
    · exact (threshEstG_mse M hm hn K gStar).1
    · exact (threshEstG_fourth_moment_le M hm hn K gStar).1
  have hpt : ∀ p : ℕ, ∀ ω : Ω,
      ‖adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar‖ ^ p ≤ dom p ω := by
    intro p ω
    have hs := adaptThreshG_spec hm hn M.ψ τ (M.obsMatrix n gStar ω)
    have hK_mem : adaptThreshG M.ψ n τ (M.obsMatrix n gStar ω) ∈ Finset.Ico 1 (N₂ + 1) :=
      Finset.mem_Ico.mpr ⟨hs.1, Nat.lt_succ_of_le hs.2.1⟩
    rw [adaptEstG_def]
    exact Finset.single_le_sum
      (f := fun K ↦ ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ p)
      (fun _ _ ↦ by positivity) hK_mem
  have hae_meas : AEStronglyMeasurable
      (fun ω ↦ adaptEstG M.ψ n τ (M.obsMatrix n gStar ω) - gStar) P :=
    ((stronglyMeasurable_adaptEstG M.ψ n τ).aestronglyMeasurable.comp_aemeasurable
      (M.aemeasurable_obsMatrix n gStar)).sub aestronglyMeasurable_const
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (hdom_int 2 (Or.inl rfl)) (hae_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt 2 ω
  · refine Integrable.mono' (hdom_int 4 (Or.inr rfl)) (hae_meas.norm.pow 4)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt 4 ω

private lemma norm_finset_sum_smul_sq (ψ : HilbertBasis ℕ ℝ L2Unit) (s : Finset ℕ)
    (c : ℕ → ℝ) :
    ‖∑ k ∈ s, c k • ψ k‖ ^ 2 = ∑ k ∈ s, c k ^ 2 := by
  classical
  have hsum : ∑ k ∈ s, c k • ψ k = hilbertSeries ψ (fun k ↦ if k ∈ s then c k else 0) :=
    (hilbertSeries_finset_sum ψ s c).symm
  have hsumm : Summable (fun k : ℕ ↦ (if k ∈ s then c k else 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := s) fun k hk ↦ ?_
    simp [hk]
  rw [hsum, norm_sq_hilbertSeries ψ hsumm, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  · intro k hk
    simp [hk]

/-- Deterministic norm-squared splitting inequality for `doubleThreshEstF` on the main event. -/
theorem norm_doubleThreshEstF_sub_mid_le {m : ℕ} (ψ : HilbertBasis ℕ ℝ L2Unit)
    {k₁ k₂ k₁s k₂s : ℕ} (_hk₁ : 1 ≤ k₁) (hk₁_le : k₁ ≤ k₁s) (hk₂ : 1 ≤ k₂) (hk₂_le : k₂ ≤ k₂s)
    (hk₁s_le : k₁s ≤ k₂s) (Y : Fin m → ℕ → ℝ) :
    ‖doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁s k₂s Y‖ ^ 2 ≤
      2 * ‖doubleThreshEstF ψ k₁ k₂s Y - doubleThreshEstF ψ k₁s k₂s Y‖ ^ 2 +
        2 * ‖doubleThreshEstF ψ 1 k₂ Y - doubleThreshEstF ψ 1 k₂s Y‖ ^ 2 := by
  have h1 : ‖doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁s k₂s Y‖ ^ 2 ≤
      2 * ‖doubleThreshEstF ψ k₁ k₂s Y - doubleThreshEstF ψ k₁s k₂s Y‖ ^ 2 +
        2 * ‖doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁ k₂s Y‖ ^ 2 := by
    have htri := norm_sub_le (doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁ k₂s Y)
      (doubleThreshEstF ψ k₁s k₂s Y - doubleThreshEstF ψ k₁ k₂s Y)
    have hsub : (doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁ k₂s Y) -
        (doubleThreshEstF ψ k₁s k₂s Y - doubleThreshEstF ψ k₁ k₂s Y) =
        doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁s k₂s Y := by abel
    rw [hsub] at htri
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [norm_sub_rev (doubleThreshEstF ψ k₁s k₂s Y) (doubleThreshEstF ψ k₁ k₂s Y)] at hsq
    nlinarith [sq_nonneg (‖doubleThreshEstF ψ k₁ k₂s Y - doubleThreshEstF ψ k₁s k₂s Y‖ -
      ‖doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁ k₂s Y‖)]
  have hmax_le : max k₁ k₂ ≤ k₂s := max_le (hk₁_le.trans hk₁s_le) hk₂_le
  have h2 : ‖doubleThreshEstF ψ k₁ (max k₁ k₂) Y - doubleThreshEstF ψ k₁ k₂s Y‖ ^ 2 ≤
      ‖doubleThreshEstF ψ 1 k₂ Y - doubleThreshEstF ψ 1 k₂s Y‖ ^ 2 := by
    have hsub1 : doubleThreshEstF ψ k₁ k₂s Y - doubleThreshEstF ψ k₁ (max k₁ k₂) Y =
        ∑ i ∈ Finset.Ico (max k₁ k₂) k₂s, otherSubjMean Y i • ψ i := by
      rw [doubleThreshEstF_def, doubleThreshEstF_def,
        ← Finset.sum_Ico_consecutive (fun i ↦ otherSubjMean Y i • ψ i)
          (le_max_left k₁ k₂) hmax_le]
      abel
    have hsub2 : doubleThreshEstF ψ 1 k₂s Y - doubleThreshEstF ψ 1 k₂ Y =
        ∑ i ∈ Finset.Ico k₂ k₂s, otherSubjMean Y i • ψ i := by
      rw [doubleThreshEstF_def, doubleThreshEstF_def,
        ← Finset.sum_Ico_consecutive (fun i ↦ otherSubjMean Y i • ψ i) hk₂ hk₂_le]
      abel
    rw [norm_sub_rev, hsub1, norm_finset_sum_smul_sq,
      norm_sub_rev (doubleThreshEstF ψ 1 k₂ Y), hsub2, norm_finset_sum_smul_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico (le_max_right k₁ k₂) le_rfl) fun _ _ _ ↦ sq_nonneg _
  linarith


end Papers.arxiv_2310_02968
