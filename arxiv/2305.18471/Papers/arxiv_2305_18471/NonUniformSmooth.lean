module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.NonUniformSmoothBase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence of AdaGrad-Norm over Non-Uniformly `(L₀, L₁)`-Smooth Landscapes

Formalization of Section 5 (`Main_Results.tex:400–418`) and Appendix F.1 (`Appendix.tex:447–633`)
of Wang, Zhang, Ma, and Chen (`arXiv:2305.18471v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Stage II Bound & High-Probability Reduction** from `adaGradNorm_l0l1_stage1_sum_le`:
   `adaGradNorm_expected_sqrt_cond_le_of_stage1` and `adaGradNorm_prob_bound_of_stage1`.
2. **Theorem 4 (`thm: adagrad_norm_nonsmooth`, `Main_Results.tex:413–418`)**:
   `adaGradNorm_nonsmooth_convergence`, proved for both `1 / 64 ≤ D₁` (direct Lemma 4 and
   combined error absorption) and `0 < D₁ < 1 / 64` (uniform `a.e.` gradient bound and
   ball chaining).
3. **Joint Intended-Domain Non-Vacuity**: `adaGradNorm_nonsmooth_intended_domain_nonvacuity`
   exhibiting a non-convex, non-globally-`L`-smooth `(L₀, L₁)`-smooth objective (`L₀ = 47, L₁ = 2`)
   with genuine Rademacher stochastic gradients (`D₀ = 2, D₁ = 2`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Section 1: Stage II Conditioner and Probability Bounds -/

section StageTwo

private theorem thm1ConstC3_gt_sqrt {C₁ C₂ D₁ ν₀ : ℝ} (hC₂ : 0 ≤ C₂) (hD₁ : 0 < D₁)
    (hν₀ : 0 < ν₀) (hC₁ : -C₂ * Real.log ν₀ ≤ C₁) : Real.sqrt ν₀ < thm1ConstC3 C₁ C₂ D₁ ν₀ := by
  rw [thm1ConstC3_def]; set x := 4 * C₂ * D₁; set y := Real.sqrt ν₀
  have hy : 0 < y := Real.sqrt_pos.mpr hν₀
  have hlog_ν₀ : Real.log ν₀ = 2 * Real.log y := by
    dsimp only [y]; rw [← Real.sq_sqrt hν₀.le, Real.log_pow]; norm_num
  have h4DC1 : -2 * x * Real.log y ≤ 4 * D₁ * C₁ := (mul_le_mul_of_nonneg_left hC₁
    (by positivity : 0 ≤ 4 * D₁)).trans_eq' (by rw [hlog_ν₀]; dsimp only [x]; ring)
  have hkey : 0 < y - 2 * x * Real.log y + 12 * x * Real.log (x + Real.exp 1) := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ x) with hx0 | hxpos; · simp [← hx0, hy]
    have hlog_e : 1 ≤ Real.log (x + Real.exp 1) :=
      (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))
    have hlog2x : Real.log (2 * x) ≤ 2 * Real.log (x + Real.exp 1) :=
      (Real.log_le_log (by positivity) (by nlinarith [Real.one_lt_exp_iff.mpr one_pos] :
        2 * x ≤ (x + Real.exp 1) ^ 2)).trans_eq (by rw [Real.log_pow]; norm_num)
    have h1 := (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy (by positivity)))
      (by positivity : 0 ≤ 2 * x)).trans_eq (by field_simp [hxpos.ne'] :
        2 * x * (y / (2 * x) - 1) = y - 2 * x)
    have h2 : 2 * x * Real.log y ≤ 4 * x * Real.log (x + Real.exp 1) + (y - 2 * x) := by
      rw [show 2 * x * Real.log y = 2 * x * Real.log (2 * x) + 2 * x * Real.log (y / (2 * x)) by
        rw [Real.log_div hy.ne' (by positivity)]; ring]
      nlinarith [mul_le_mul_of_nonneg_left hlog2x (by positivity : 0 ≤ 2 * x)]
    nlinarith [mul_le_mul_of_nonneg_left hlog_e hxpos.le]
  rw [show 4 * D₁ * C₁ + 48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) + 2 * y =
      y + (y + 4 * D₁ * C₁ + 12 * x * Real.log (x + Real.exp 1)) by dsimp only [x]; ring]
  linarith

private theorem thm1Const_log_nonneg {C₁ C₂ D₁ ν₀ z : ℝ} (hC₂ : 0 ≤ C₂) (hD₁ : 0 < D₁)
    (hν₀ : 0 < ν₀) (hC₁ : -C₂ * Real.log ν₀ ≤ C₁) (hz : thm1ConstC3 C₁ C₂ D₁ ν₀ ≤ z) :
    0 ≤ C₁ + 2 * C₂ * Real.log z := by
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr hν₀)
    ((thm1ConstC3_gt_sqrt hC₂ hD₁ hν₀ hC₁).trans_le hz).le
  have hlog2 : Real.log ν₀ ≤ 2 * Real.log z := by
    rw [← Real.sq_sqrt hν₀.le, Real.log_pow]; push_cast; linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog2 hC₂]

private theorem adaGradNorm_expected_sqrt_cond_le_of_stage1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D₀ D₁ η ν₀ C₁ C₂ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hf_grad : Continuous (gradient f))
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (hν₀ : 0 < ν₀) (hC₂ : 0 ≤ C₂) (T : ℕ)
    (hstage1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
        Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) ∂μ ≤
      C₁ + C₂ * ∫ ω, Real.log (adaGradNormCond ν₀ g T ω) ∂μ) :
    ∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ ≤
      2 * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) + 4 * D₁ * C₁ +
        48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) := by
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
  let A : ℕ → Set Ω := fun t ↦ {ω | D₀ / D₁ < ‖gradient f (w t ω)‖ ^ 2}
  let B : ℕ → Set Ω := fun t ↦ (A t)ᶜ
  have hA_meas : ∀ t, MeasurableSet[gradFiltration g t] (A t) := fun t ↦ measurableSet_lt
    measurable_const ((stronglyMeasurable_grad_adaGradNormIter hf_grad η w₁ ν₀
      hg_meas t).norm.pow 2).measurable
  have hA_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω)) μ :=
    fun t ht ↦ adaGradNorm_l0l1_integrable_div_sqrt_cond hν₀ hg_meas T
      (((hg_meas t (Finset.mem_Icc.mp ht).1).norm.pow_const 2).indicator
        ((gradFiltration g).le t _ (hA_meas t)))
      ((hvar_step t (Finset.mem_Icc.mp ht).1).1.indicator ((gradFiltration g).le t _ (hA_meas t)))
      fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _
  have hA_term : ∀ t ∈ Finset.Icc 1 T,
      (1 / (2 * D₁)) * ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ ≤
        ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ := fun t ht ↦ by
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht; obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t ht1
    let φ : Ω → ℝ := (A t).indicator (fun ω ↦ 1 / Real.sqrt (ν (t - 1) ω))
    have hφ_sm : StronglyMeasurable[gradFiltration g t] φ := (measurable_const.div
      (Real.continuous_sqrt.measurable.comp
        (adaGradNorm_l0l1_stronglyMeasurable_cond_prev ν₀ hg_meas
          ht1).measurable)).stronglyMeasurable.indicator (hA_meas t)
    have hφg2_int : Integrable (fun ω ↦ φ ω * ‖g t ω‖ ^ 2) μ := by
      refine (hg2_int.norm.const_mul (1 / Real.sqrt ν₀)).mono'
        ((hφ_sm.measurable.mono ((gradFiltration g).le t) le_rfl).mul
          ((hg_meas t ht1).norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g t ω‖)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_cases hω : ω ∈ A t
      · dsimp only [φ]
        rw [Set.indicator_of_mem hω, abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hν₀)
          (Real.sqrt_le_sqrt (adaGradNormCond_ge_init ν₀ g (t - 1) ω))
      · dsimp only [φ]; rw [Set.indicator_of_notMem hω, abs_zero]; positivity
    have hle1 : ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ ≤
        ∫ ω, φ ω * ‖g t ω‖ ^ 2 ∂μ := integral_mono (hA_int t ht) hφg2_int fun ω ↦ by
      by_cases hω : ω ∈ A t
      · simp only [Set.indicator_of_mem hω, φ, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _)
          (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))
          (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g (Nat.sub_le_of_le_add (by omega)) ω))
      · simp [Set.indicator_of_notMem hω, φ]
    have hle2 : ∫ ω, φ ω * ‖g t ω‖ ^ 2 ∂μ ≤
        2 * D₁ * ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ := by
      rw [← integral_condExp ((gradFiltration g).le t) (f := fun ω ↦ φ ω * ‖g t ω‖ ^ 2),
        ← integral_const_mul]
      refine integral_mono_ae integrable_condExp
        ((adaGradNorm_l0l1_integrable_sq_grad_div_sqrt_cond hf_grad η ν₀ w₁ hν₀ hg_meas hgrad_bd
          t (t - 1)).const_mul (2 * D₁)) ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ_sm hφg2_int hg2_int, hg2_ce]
        with ω hp hce
      rw [show μ[fun ω ↦ φ ω * ‖g t ω‖ ^ 2 | gradFiltration g t] ω =
        φ ω * μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω from hp]
      refine (mul_le_mul_of_nonneg_left hce
        (Set.indicator_apply_nonneg fun _ ↦ by positivity)).trans ?_
      by_cases hω : ω ∈ A t
      · have hlt : D₀ < D₁ * ‖gradient f (w t ω)‖ ^ 2 := by
          simpa [A, div_lt_iff₀ hD₁, mul_comm] using hω
        have h2 : D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2 ≤ 2 * D₁ * ‖gradient f (w t ω)‖ ^ 2 := by
          linarith
        rw [Set.indicator_of_mem hω]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hω, zero_mul]
        exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)).trans_eq
      (by field_simp [hD₁.ne'])
  have hB_meas : ∀ t, MeasurableSet[gradFiltration g t] (B t) := fun t ↦ (hA_meas t).compl
  let S_small : Ω → ℝ := fun ω ↦
    (∑ t ∈ Finset.Icc 1 T, (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) + ν₀
  have hB_ind_int : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun ω ↦ (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) μ := fun t ht ↦
    (hvar_step t (Finset.mem_Icc.mp ht).1).1.indicator ((gradFiltration g).le t _ (hB_meas t))
  have hS_small_int := (integrable_finsetSum _ hB_ind_int).add (integrable_const ν₀)
  have hS_small_meas : Measurable S_small :=
    (Finset.measurable_sum _ fun t ht ↦ ((hg_meas t (Finset.mem_Icc.mp ht).1).norm.pow_const
      2).indicator ((gradFiltration g).le t _ (hB_meas t))).add measurable_const
  have hS_small_ge : ∀ ω, ν₀ ≤ S_small ω := fun ω ↦ le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)
  have hS_small_le : ∀ ω, S_small ω ≤ ν T ω := fun ω ↦ by
    dsimp only [S_small, ν]; rw [adaGradNormCond_eq_sum, add_comm ν₀]
    exact add_le_add (Finset.sum_le_sum fun t _ ↦ by by_cases hω : ω ∈ B t <;> simp [hω]) le_rfl
  have hS_small_div_int := adaGradNorm_l0l1_integrable_div_sqrt_cond hν₀ hg_meas T
    hS_small_meas hS_small_int fun ω ↦ hν₀.le.trans (hS_small_ge ω)
  have hB_exp : ∫ ω, S_small ω ∂μ ≤ 2 * D₀ * (T : ℝ) + ν₀ := by
    have hsum_int : ∫ ω, S_small ω ∂μ =
        (∑ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ) + ν₀ := by
      dsimp only [S_small]
      rw [integral_add (integrable_finsetSum _ hB_ind_int) (integrable_const ν₀),
        integral_finsetSum _ hB_ind_int, integral_const, probReal_univ, smul_eq_mul, one_mul]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦
        integral_indicator ((gradFiltration g).le t _ (hB_meas t))
    have hterm : ∀ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ ≤ 2 * D₀ := fun t ht ↦ by
      obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t (Finset.mem_Icc.mp ht).1
      rw [← setIntegral_condExp ((gradFiltration g).le t) hg2_int (hB_meas t)]
      calc ∫ ω in B t, μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ω ∂μ
          ≤ ∫ _ in B t, (2 * D₀) ∂μ := by
            refine integral_mono_ae integrable_condExp.integrableOn
              (integrable_const (2 * D₀)).integrableOn ?_
            rw [Filter.EventuallyLE, ae_restrict_iff' ((gradFiltration g).le t _ (hB_meas t))]
            filter_upwards [hg2_ce] with ω hce hωB
            linarith [(le_div_iff₀' hD₁).mp (not_lt.mp hωB : ‖gradient f (w t ω)‖ ^ 2 ≤ D₀ / D₁)]
        _ = (2 * D₀) * μ.real (B t) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * D₀ :=
            (mul_le_mul_of_nonneg_left measureReal_le_one (by linarith)).trans_eq (mul_one _)
    have hsum_le : ∑ t ∈ Finset.Icc 1 T, ∫ ω in B t, ‖g t ω‖ ^ 2 ∂μ ≤ 2 * D₀ * (T : ℝ) :=
      (Finset.sum_le_sum hterm).trans_eq (by simp [Nat.card_Icc]; ring)
    linarith [hsum_int, hsum_le]
  have hB_bound : (1 / (2 * D₁)) * ∫ ω, S_small ω / Real.sqrt (ν T ω) ∂μ ≤
      (1 / (2 * D₁)) * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) := by
    have h1 := integral_mono hS_small_div_int
      (adaGradNorm_l0l1_integrable_sqrt_of_nonneg hS_small_meas hS_small_int
        fun ω ↦ hν₀.le.trans (hS_small_ge ω))
      fun ω ↦ (div_le_div_of_nonneg_left (hν₀.le.trans (hS_small_ge ω))
        (Real.sqrt_pos.mpr (hν₀.trans_le (hS_small_ge ω)))
        (Real.sqrt_le_sqrt (hS_small_le ω))).trans_eq Real.div_sqrt
    exact mul_le_mul_of_nonneg_left (h1.trans ((integral_sqrt_le_sqrt_integral
      (ae_of_all _ fun ω ↦ hν₀.le.trans (hS_small_ge ω)) hS_small_int).trans
      (Real.sqrt_le_sqrt hB_exp))) (by positivity)
  have hsplit_sqrt : ∫ ω, Real.sqrt (ν T ω) ∂μ =
      (∑ t ∈ Finset.Icc 1 T, ∫ ω, (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω / Real.sqrt (ν T ω) ∂μ)
        + ∫ ω, S_small ω / Real.sqrt (ν T ω) ∂μ := by
    rw [← integral_finsetSum _ hA_int, ← integral_add (integrable_finsetSum _ hA_int)
      hS_small_div_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hind : (∑ t ∈ Finset.Icc 1 T, ((A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω +
          (B t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω)) = ∑ t ∈ Finset.Icc 1 T, ‖g t ω‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by by_cases hω : ω ∈ A t <;> simp [B, hω]
    rw [Finset.sum_add_distrib] at hind
    dsimp only; rw [← Finset.sum_div, ← add_div, show (∑ t ∈ Finset.Icc 1 T,
        (A t).indicator (fun ω ↦ ‖g t ω‖ ^ 2) ω) + S_small ω = ν T ω by
      dsimp only [S_small, ν]; rw [adaGradNormCond_eq_sum]; linarith [hind], Real.div_sqrt]
  have hX_le_pre : (1 / (2 * D₁)) * ∫ ω, Real.sqrt (ν T ω) ∂μ ≤
      (1 / (2 * D₁)) * Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) +
        C₁ + C₂ * ∫ ω, Real.log (ν T ω) ∂μ := by
    have hsplit := congrArg ((1 / (2 * D₁)) * ·) hsplit_sqrt
    rw [mul_add, Finset.mul_sum] at hsplit
    linarith [hsplit, Finset.sum_le_sum hA_term, hstage1, hB_bound]
  have hmul := mul_le_mul_of_nonneg_left (hX_le_pre.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (adaGradNorm_l0l1_integral_log_cond_le hν₀ hg_meas
      (fun s hs ↦ (hvar_step s hs).1) T) hC₂))) (by positivity : 0 ≤ 2 * D₁)
  dsimp only [ν] at hmul
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 2 * D₁ ≠ 0), one_mul, mul_add, mul_add,
    ← mul_assoc (2 * D₁), mul_one_div_cancel (by positivity : 2 * D₁ ≠ 0), one_mul] at hmul
  have hX_ineq : ∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ ≤
      (Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) + 2 * D₁ * C₁) +
        (4 * C₂ * D₁) * Real.log (∫ ω, Real.sqrt (adaGradNormCond ν₀ g T ω) ∂μ) := by
    linarith [hmul]
  exact (le_of_le_add_mul_log (by positivity : 0 ≤ 4 * C₂ * D₁)
    (adaGradNorm_l0l1_integral_sqrt_cond_pos hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T)
    hX_ineq).trans_eq (by ring)

private theorem adaGradNorm_prob_bound_of_stage1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D₀ D₁ η ν₀ C₁ C₂ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hf_grad : Continuous (gradient f))
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hgrad_bd : ∀ s, ∃ C, 0 ≤ C ∧ ∀ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g s ω)‖ ≤ C)
    (hν₀ : 0 < ν₀) (hC₂ : 0 ≤ C₂) (hC₁ : -C₂ * Real.log ν₀ ≤ C₁)
    (hstage1 : ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
          Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω) ∂μ ≤
        C₁ + C₂ * ∫ ω, Real.log (adaGradNormCond ν₀ g T ω) ∂μ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ T ≥ 1, ∀ δ > 0,
      1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradNormIter η w₁ ν₀ g t ω) T ≤
        A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / ((T : ℝ) * δ ^ 2) +
        B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) /
          (Real.sqrt (T : ℝ) * δ ^ 2)} := by
  have hg_meas : ∀ s ≥ 1, Measurable (g s) := fun s hs ↦ (isUnbiasedStochasticGrad_iff.mp hg s hs).1
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  let C₃ := thm1ConstC3 C₁ C₂ D₁ ν₀; let K : ℝ := max 3 C₃
  have hC₃_pos := (Real.sqrt_pos.mpr hν₀).trans (thm1ConstC3_gt_sqrt hC₂ hD₁ hν₀ hC₁)
  have hK_ge_sqrt8 : 2 * Real.sqrt 2 ≤ K :=
    (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] : 2 * Real.sqrt 2 ≤ 3).trans
      (le_max_left _ _)
  let M₀ : ℝ := max (C₁ + 2 * C₂ * Real.log K) (2 * C₂)
  have hM₀_nn : 0 ≤ M₀ := le_max_of_le_left
    (thm1Const_log_nonneg hC₂ hD₁ hν₀ hC₁ (le_max_right _ _))
  refine ⟨C₃ * M₀, 2 * Real.sqrt 2 * M₀, by positivity, by positivity, fun T hT δ hδ ↦ ?_⟩
  let w := adaGradNormIter η w₁ ν₀ g; let ν := adaGradNormCond ν₀ g
  let M : ℝ := (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) *
    (C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃))
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
    (thm1Const_log_nonneg hC₂ hD₁ hν₀ hC₁ (le_add_of_nonneg_left (by positivity)))
  have hsq_sum : (∫ ω, Real.sqrt (∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2) ∂μ) ^ 2 ≤ M := by
    let Aset : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2
    let Bset : Ω → ℝ := fun ω ↦ Real.sqrt (ν T ω)
    have hA_int := integrable_finsetSum _ fun t (_ : t ∈ Finset.Icc 1 T) ↦
      integrable_sq_norm_grad_adaGradNormIter (μ := μ) hf_grad η w₁ hν₀ hg_meas t
    have hA_meas : Measurable Aset := Finset.measurable_sum _ fun t _ ↦
      (hf_grad.measurable.comp
        (adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg_meas t)).norm.pow_const 2
    have hcs := sq_integral_sqrt_div_le
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (ae_of_all _ fun ω ↦ Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g T ω)) hA_int
      (integrable_sqrt_adaGradNormCond hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T)
      (adaGradNorm_l0l1_integrable_div_sqrt_cond hν₀ hg_meas T hA_meas hA_int
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hB_le : ∫ ω, Bset ω ∂μ ≤ 2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃ := by
      have h1 := adaGradNorm_expected_sqrt_cond_le_of_stage1 hf_grad hg hvar hgrad_bd hν₀ hC₂ T
        (hstage1 T)
      have h2 : Real.sqrt (2 * D₀ * (T : ℝ) + ν₀) ≤
          Real.sqrt (2 * D₀ * (T : ℝ)) + Real.sqrt ν₀ := by
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hν₀.le]
        linarith [mul_nonneg (Real.sqrt_nonneg (2 * D₀ * (T : ℝ))) (Real.sqrt_nonneg ν₀)]
      dsimp only [C₃]; rw [thm1ConstC3_def]; linarith
    have hB_pos :=
      adaGradNorm_l0l1_integral_sqrt_cond_pos hν₀ hg_meas (fun s hs ↦ (hvar_step s hs).1) T
    have hAB_le : ∫ ω, Aset ω / Bset ω ∂μ ≤
        C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) := by
      have hterm_int : ∀ t ∈ Finset.Icc 1 T,
          Integrable (fun ω ↦ ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω)) μ :=
        fun t _ ↦ adaGradNorm_l0l1_integrable_sq_grad_div_sqrt_cond hf_grad η ν₀ w₁ hν₀ hg_meas
          hgrad_bd t T
      rw [show (fun ω ↦ Aset ω / Bset ω) = fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
          ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω) from funext fun ω ↦ Finset.sum_div _ _ _,
        integral_finsetSum _ hterm_int]
      have hmono_sum : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν T ω) ∂μ ≤
          ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 / Real.sqrt (ν (t - 1) ω) ∂μ :=
        Finset.sum_le_sum fun t ht ↦ integral_mono (hterm_int t ht)
          (adaGradNorm_l0l1_integrable_sq_grad_div_sqrt_cond hf_grad η ν₀ w₁ hν₀ hg_meas
            hgrad_bd t (t - 1))
          fun ω ↦ div_le_div_of_nonneg_left (sq_nonneg _)
            (Real.sqrt_pos.mpr (adaGradNormCond_pos hν₀ g (t - 1) ω))
            (Real.sqrt_le_sqrt (adaGradNormCond_mono ν₀ g
              (Nat.sub_le_of_le_add (by have := (Finset.mem_Icc.mp ht).2; omega)) ω))
      have hlog_jensen := adaGradNorm_l0l1_integral_log_cond_le hν₀ hg_meas
        (fun s hs ↦ (hvar_step s hs).1) T
      linarith [hmono_sum, hstage1 T, mul_le_mul_of_nonneg_left hlog_jensen hC₂,
        mul_le_mul_of_nonneg_left (Real.log_le_log hB_pos hB_le) (by linarith : 0 ≤ 2 * C₂)]
    exact hcs.trans ((mul_le_mul hAB_le hB_le hB_pos.le (thm1Const_log_nonneg hC₂ hD₁ hν₀ hC₁
      (le_add_of_nonneg_left (by positivity)))).trans_eq (mul_comm _ _))
  have hS_int := integrable_finsetSum _ fun t (_ : t ∈ Finset.Icc 1 T) ↦
    integrable_sq_norm_grad_adaGradNormIter (μ := μ) hf_grad η w₁ hν₀ hg_meas t
  have hS_meas : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t ω)‖ ^ 2) :=
    Finset.measurable_sum _ fun t _ ↦
      (hf_grad.measurable.comp
        (adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg_meas t)).norm.pow_const 2
  have hprob := prob_minGradNormSq_le_of_sq_integral_sqrt_le hf_grad hT
    (fun t _ ↦ adaGradNorm_l0l1_measurable_iter η w₁ ν₀ hg_meas t) hM_nn hδ
    (adaGradNorm_l0l1_integrable_sqrt_of_nonneg hS_meas hS_int
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hsq_sum
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have harg_le : 2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃ ≤ K * (1 + Real.sqrt (D₀ * (T : ℝ))) := by
    have hsqrt2 : Real.sqrt (2 * D₀ * (T : ℝ)) = Real.sqrt 2 * Real.sqrt (D₀ * (T : ℝ)) := by
      rw [show 2 * D₀ * (T : ℝ) = 2 * (D₀ * (T : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
    linarith [hsqrt2, mul_le_mul_of_nonneg_right hK_ge_sqrt8 (Real.sqrt_nonneg (D₀ * (T : ℝ))),
      (le_max_right 3 C₃ : C₃ ≤ K)]
  have hlog_le : Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) ≤
      Real.log K + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) :=
    (Real.log_le_log (by positivity) harg_le).trans_eq (Real.log_mul
      (by linarith [le_max_right 3 C₃] : 0 < K).ne'
      (by positivity : 0 < 1 + Real.sqrt (D₀ * (T : ℝ))).ne')
  have hlog_term : C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) ≤
      M₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := by
    have hlog_nn := Real.log_nonneg (by linarith [Real.sqrt_nonneg (D₀ * (T : ℝ))] :
      1 ≤ 1 + Real.sqrt (D₀ * (T : ℝ)))
    calc C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)
        ≤ (C₁ + 2 * C₂ * Real.log K) + (2 * C₂) * Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) := by
          linarith [mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * C₂)]
      _ ≤ M₀ * 1 + M₀ * Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) :=
          add_le_add ((le_max_left _ _).trans_eq (mul_one M₀).symm)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn)
      _ = M₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := (mul_add _ _ _).symm
  have hM_le : M / ((T : ℝ) * δ ^ 2) ≤
      (C₃ * M₀) * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / ((T : ℝ) * δ ^ 2) +
      (2 * Real.sqrt 2 * M₀) * Real.sqrt D₀ *
        (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (Real.sqrt (T : ℝ) * δ ^ 2) := by
    have hsqrt_T : 2 * Real.sqrt (2 * D₀ * (T : ℝ)) *
          (M₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))) / ((T : ℝ) * δ ^ 2) =
        (2 * Real.sqrt 2 * M₀) * Real.sqrt D₀ *
          (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (Real.sqrt (T : ℝ) * δ ^ 2) := by
      rw [show 2 * D₀ * (T : ℝ) = 2 * (D₀ * (T : ℝ)) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul hD₀ (T : ℝ), show (T : ℝ) * δ ^ 2 =
          (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * δ ^ 2 by rw [Real.mul_self_sqrt hTpos.le]]
      field_simp [(Real.sqrt_pos.mpr hTpos).ne', hδ.ne']
    let Z : ℝ := M₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))
    have hM_num : M ≤ C₃ * Z + 2 * Real.sqrt (2 * D₀ * (T : ℝ)) * Z :=
      (mul_le_mul_of_nonneg_left hlog_term (by positivity :
        0 ≤ 2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)).trans_eq (by dsimp only [Z]; ring)
    exact (div_le_div_of_nonneg_right hM_num (by positivity)).trans_eq
      (by rw [add_div]; dsimp only [Z]; rw [hsqrt_T]; ring)
  exact hprob.trans (measureReal_mono fun ω hω ↦ le_trans hω hM_le)

end StageTwo

/-! ## Section 2: Theorem 4 (Convergence over `(L₀, L₁)`-Smooth Landscapes) -/

/-- **Theorem 4 (`thm: adagrad_norm_nonsmooth`, `Main_Results.tex:413–418`)**: high-probability
convergence rate of AdaGrad-Norm for any non-convex, lower-bounded, `(L₀, L₁)`-smooth objective
under unbiased stochastic gradients with affine noise variance when
`η < (1 / L₁) * min (1 / (64 * D₁)) (1 / (8 * √D₁))`. -/
theorem adaGradNorm_nonsmooth_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L₀ L₁ D₀ D₁ η ν₀ : ℝ} {w₁ : EuclideanSpace ℝ (Fin d)}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hlow : IsLowerBoundedBy fStar f) (hf : IsL0L1Smooth L₀ L₁ f)
    (hg : IsUnbiasedStochasticGrad μ f (adaGradNormIter η w₁ ν₀ g) g)
    (hvar : IsAffineNoiseVariance μ D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g)
    (hν₀ : 0 < ν₀) (hη0 : 0 < η)
    (hη : η < (1 / L₁) * min (1 / (64 * D₁)) (1 / (8 * Real.sqrt D₁))) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ T ≥ 1, ∀ δ > 0,
      1 - δ ≤ μ.real {ω | minGradNormSq f (fun t ↦ adaGradNormIter η w₁ ν₀ g t ω) T ≤
        A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / ((T : ℝ) * δ ^ 2) +
        B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) /
          (Real.sqrt (T : ℝ) * δ ^ 2)} := by
  rcases isL0L1Smooth_iff.mp hf with ⟨hL₀, hL₁, _, hf_lip⟩
  rcases isAffineNoiseVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  have hg_unb := isUnbiasedStochasticGrad_iff.mp hg
  have hgrad_bd := fun s ↦ adaGradNorm_l0l1_norm_grad_iter_bound hf η w₁ hν₀ g s
  let w := adaGradNormIter η w₁ ν₀ g
  by_cases hD₁_ge : (1 / 64 : ℝ) ≤ D₁
  · have hη_le_1 : η ≤ (1 / L₁) * (1 / (64 * D₁)) :=
      hη.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    have hη_le_invL₁ : η ≤ 1 / L₁ := hη_le_1.trans (mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity)))
    have hc₁_lin : 4 * η * D₁ * L₁ ≤ 1 / 16 := by
      calc 4 * η * D₁ * L₁ = 4 * D₁ * L₁ * η := by ring
        _ ≤ 4 * D₁ * L₁ * ((1 / L₁) * (1 / (64 * D₁))) := by gcongr
        _ = 1 / 16 := by field_simp [hL₁.ne', hD₁.ne']; norm_num
    have hc₁_sq : 4 * D₁ * L₁ ^ 2 * η ^ 2 ≤ 1 / 16 := by
      have h1 : 8 * Real.sqrt D₁ * L₁ * η ≤ 1 := (mul_le_mul_of_nonneg_left (hη.le.trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) (by positivity)).trans_eq
        (by field_simp [hL₁.ne', (Real.sqrt_pos.mpr hD₁).ne'])
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD₁.le] at hsq; linarith
    obtain ⟨hC₂, hC₁, hst⟩ := adaGradNorm_l0l1_stage1_sum_le hlow hf.continuous
      hf.continuous_gradient hL₀ hL₁.le ((le_div_iff₀ hL₁).mp hη_le_invL₁) hc₁_lin hc₁_sq
      hg hvar hgrad_bd hν₀ hη0
      (fun t ht ↦ ae_of_all _ fun ω ↦ hf.apply_le_add_inner_add_div_norm_sq
        ((adaGradNormIter_step_norm_le η w₁ hν₀ g ht ω).trans (by rwa [abs_of_pos hη0])))
      (fun t ht ↦ ae_of_all _ fun ω ↦ (norm_sub_norm_le _ _).trans ((hf_lip (w t ω) (w (t - 1) ω)
        ((adaGradNorm_l0l1_step_sub_prev_norm_le hν₀ hη0 w₁ g ht ω).trans hη_le_invL₁)).trans_eq
        (by ring)))
    exact adaGradNorm_prob_bound_of_stage1 hf.continuous_gradient hg hvar hgrad_bd hν₀ hC₂ hC₁ hst
  · push Not at hD₁_ge
    have h1_sub : 0 < 1 - D₁ := by linarith
    let B₀ : ℝ := Real.sqrt (D₀ / (1 - D₁))
    let L_eff : ℝ := (2 : ℝ) ^ Nat.ceil (L₁ * η) * (L₀ + L₁ * B₀)
    have hgrad_ae : ∀ t ≥ 1, ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ ≤ B₀ := fun t ht ↦ by
      obtain ⟨hg2_int, hg2_ce⟩ := hvar_step t ht
      filter_upwards [(hg_unb t ht).2.2, hg2_ce,
        sq_norm_condExp_le (m := gradFiltration g t) hg2_int] with ω hce hvarω hjω
      have hsq_le : ‖gradient f (w t ω)‖ ^ 2 ≤ D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2 :=
        (by rw [hce] : ‖gradient f (w t ω)‖ ^ 2 = ‖μ[g t | gradFiltration g t] ω‖ ^ 2).trans_le
          (hjω.trans hvarω)
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ h1_sub).mpr (by linarith))
    have hdesc_ae : ∀ t ≥ 1, ∀ᵐ ω ∂μ, f (w (t + 1) ω) ≤ f (w t ω) +
        ⟪gradient f (w t ω), w (t + 1) ω - w t ω⟫ +
        ((L_eff + 0 * ‖gradient f (w t ω)‖) / 2) * ‖w (t + 1) ω - w t ω‖ ^ 2 := fun t ht ↦ by
      filter_upwards [hgrad_ae t ht] with ω hω
      have hd := hf.apply_le_of_norm_le ((adaGradNormIter_step_norm_le η w₁ hν₀ g ht ω).trans
        (by rw [abs_of_pos hη0]))
      have hc : (2 : ℝ) ^ Nat.ceil (L₁ * η) * (L₀ + L₁ * ‖gradient f (w t ω)‖) ≤ L_eff := by
        dsimp only [L_eff]; gcongr
      dsimp only [w] at hd ⊢
      linarith [hd, mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg ‖adaGradNormIter η w₁ ν₀ g (t + 1) ω - adaGradNormIter η w₁ ν₀ g t ω‖)]
    have hlip_ae : ∀ t ≥ 1, ∀ᵐ ω ∂μ, ‖gradient f (w t ω)‖ - ‖gradient f (w (t - 1) ω)‖ ≤
        (L_eff + 0 * ‖gradient f (w t ω)‖) * ‖w t ω - w (t - 1) ω‖ := fun t ht ↦ by
      filter_upwards [hgrad_ae t ht] with ω hω
      have hlip := hf.norm_gradient_sub_le_of_norm_le (norm_sub_rev (w t ω) (w (t - 1) ω) ▸
        adaGradNorm_l0l1_step_sub_prev_norm_le hν₀ hη0 w₁ g ht ω)
      rw [norm_sub_rev, norm_sub_rev (w (t - 1) ω) (w t ω)] at hlip
      have hc : (2 : ℝ) ^ Nat.ceil (L₁ * η) * (L₀ + L₁ * ‖gradient f (w t ω)‖) ≤ L_eff := by
        dsimp only [L_eff]; gcongr
      simp only [zero_mul, add_zero]
      exact (norm_sub_norm_le _ _).trans
        (hlip.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    obtain ⟨hC₂, hC₁, hst⟩ := adaGradNorm_l0l1_stage1_sum_le hlow hf.continuous
      hf.continuous_gradient (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
      hg hvar hgrad_bd hν₀ hη0 hdesc_ae hlip_ae
    exact adaGradNorm_prob_bound_of_stage1 hf.continuous_gradient hg hvar hgrad_bd hν₀ hC₂ hC₁ hst

/-! ## Section 3: Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nonvacL0L1Obj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((w.ofLp 0) ^ 2 - 1) ^ 2 / 4

private theorem nonvacL0L1Obj_hasGradientAt (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonvacL0L1Obj (WithLp.toLp 2 ![w.ofLp 0 * ((w.ofLp 0) ^ 2 - 1), 0]) w := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * w.ofLp 0) (w.ofLp 0) := by
    simpa using ((hasDerivAt_pow 2 (w.ofLp 0)).sub_const 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 / 4)
      (w.ofLp 0 * ((w.ofLp 0) ^ 2 - 1)) (w.ofLp 0) := by
    have hsq := (h1.pow 2).div_const (4 : ℝ)
    convert hsq using 1; ring
  have hf := h2.comp_hasFDerivAt w (p0.hasFDerivAt (x := w))
  change HasFDerivAt nonvacL0L1Obj ((w.ofLp 0 * ((w.ofLp 0) ^ 2 - 1)) • p0) w at hf
  rw [hasFDerivAt_iff_hasGradientAt] at hf
  convert hf using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext h
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, Fin.sum_univ_two, mul_comm]

private theorem nonvacL0L1Obj_gradient (w : EuclideanSpace ℝ (Fin 2)) :
    gradient nonvacL0L1Obj w = WithLp.toLp 2 ![w.ofLp 0 * ((w.ofLp 0) ^ 2 - 1), 0] :=
  (nonvacL0L1Obj_hasGradientAt w).gradient

private theorem nonvacL0L1Obj_isL0L1Smooth : IsL0L1Smooth 47 2 nonvacL0L1Obj := by
  rw [isL0L1Smooth_iff]
  refine ⟨by norm_num, by norm_num, fun w ↦ (nonvacL0L1Obj_hasGradientAt w).differentiableAt,
    fun u v huv ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ t * (t ^ 2 - 1)
  set x := u.ofLp 0
  set y := v.ofLp 0
  have hxy : |y - x| ≤ 1 / 2 := by
    have hle : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
    rw [abs_sub_comm] at hle
    exact hle.trans huv
  have hfact : φ x - φ y = (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) := by
    dsimp only [φ]; ring
  have hpoly : |x ^ 2 + x * y + y ^ 2 - 1| ≤ 2 * |φ x| + 47 := by
    have hlow : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    rw [abs_le]
    refine ⟨by linarith [abs_nonneg (φ x)], ?_⟩
    have hxy_mul : x * y ≤ |x| * |y| := abs_mul x y ▸ le_abs_self (x * y)
    by_cases hx3 : |x| ≤ 3
    · have hy_abs : |y| ≤ 7 / 2 := by have := abs_sub_abs_le_abs_sub y x; linarith
      have hx2 : x ^ 2 ≤ 9 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
      have hy2 : y ^ 2 ≤ 49 / 4 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      have hmul : |x| * |y| ≤ 21 / 2 := by nlinarith [abs_nonneg x, abs_nonneg y]
      linarith [abs_nonneg (φ x)]
    · push Not at hx3
      have hy_abs : |y| ≤ (7 / 6 : ℝ) * |x| := by have := abs_sub_abs_le_abs_sub y x; linarith
      have hy2 : y ^ 2 ≤ (49 / 36 : ℝ) * x ^ 2 := by
        rw [← sq_abs y, ← sq_abs x]; nlinarith [abs_nonneg y, abs_nonneg x]
      have hmul : |x| * |y| ≤ (7 / 6 : ℝ) * x ^ 2 := by
        rw [← sq_abs x]; nlinarith [abs_nonneg x]
      have hx2 : 9 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
      have hφ_lb : 3 * (x ^ 2 - 1) ≤ |φ x| := by
        have hpos : 0 ≤ x ^ 2 - 1 := by linarith
        calc
          3 * (x ^ 2 - 1) ≤ |x| * (x ^ 2 - 1) := mul_le_mul_of_nonneg_right hx3.le hpos
          _ = |x| * |x ^ 2 - 1| := by rw [abs_of_nonneg hpos]
          _ = |φ x| := (abs_mul x (x ^ 2 - 1)).symm
      linarith
  have hφ_sub : |φ x - φ y| ≤ (2 * |φ x| + 47) * |x - y| := by
    rw [hfact, abs_mul, mul_comm |x - y|]
    exact mul_le_mul_of_nonneg_right hpoly (abs_nonneg _)
  rw [nonvacL0L1Obj_gradient u, nonvacL0L1Obj_gradient v]
  have hgnorm_diff : ‖(WithLp.toLp 2 ![φ x, 0] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![φ y, 0]‖ = |φ x - φ y| := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hgnorm_u : ‖(WithLp.toLp 2 ![φ x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |φ x| := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hdiff_le : |x - y| ≤ ‖u - v‖ := by
    simpa [x, y, Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
  rw [hgnorm_diff, hgnorm_u]
  exact hφ_sub.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))

private noncomputable def rademacherNoiseL0L1 (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if b then (1 : ℝ) else -1) • EuclideanSpace.single 0 1

private noncomputable def rademacherStateL0L1 (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ) :
    ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => fun _ ↦ (w₁, ν₀)
  | 1 => fun _ ↦ (w₁, ν₀)
  | t + 2 => fun ω ↦
      let prev := rademacherStateL0L1 η w₁ ν₀ (t + 1) ω
      let gt := gradient nonvacL0L1Obj prev.1 + rademacherNoiseL0L1 (ω (t + 1))
      let νt := prev.2 + ‖gt‖ ^ 2
      (prev.1 - (η / Real.sqrt νt) • gt, νt)

private noncomputable def rademacherGradL0L1 (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin 2) :=
  gradient nonvacL0L1Obj (rademacherStateL0L1 η w₁ ν₀ t ω).1 + rademacherNoiseL0L1 (ω t)

private theorem rademacher_cond_eq_l0l1 (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) :
    adaGradNormCond ν₀ (rademacherGradL0L1 η w₁ ν₀) t ω =
      (rademacherStateL0L1 η w₁ ν₀ (t + 1) ω).2 := by
  induction t with | zero => simp [adaGradNormCond_zero, rademacherStateL0L1] | succ k ih =>
    rw [adaGradNormCond_succ, ih]; rfl

private theorem rademacher_iter_eq_l0l1 (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ)
    (t : ℕ) (ω : ℕ → Bool) :
    adaGradNormIter η w₁ ν₀ (rademacherGradL0L1 η w₁ ν₀) t ω =
      (rademacherStateL0L1 η w₁ ν₀ t ω).1 := by
  induction t with
  | zero => simp [adaGradNormIter_zero, rademacherStateL0L1]
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp [adaGradNormIter_one, rademacherStateL0L1]
    · rw [adaGradNormIter_succ_of_pos η w₁ ν₀ _ hk ω, ih, rademacher_cond_eq_l0l1]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private theorem coordBefore_mono_l0l1 {s t : ℕ} (hst : s ≤ t) :
    (⨆ i ∈ Finset.Ico 1 s, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) ≤
      ⨆ i ∈ Finset.Ico 1 t, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance :=
  biSup_mono fun _ hx ↦ Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hx).1, (Finset.mem_Ico.mp hx).2.trans_le hst⟩

private theorem measurable_rademacherStateL0L1 (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)) (ν₀ : ℝ) :
    ∀ t : ℕ, @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2) × ℝ)
      (⨆ i ∈ Finset.Ico 1 t, MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance)
      inferInstance (rademacherStateL0L1 η w₁ ν₀ t)
  | 0 => measurable_const
  | 1 => measurable_const
  | t + 2 => by
      let m : MeasurableSpace (ℕ → Bool) := ⨆ i ∈ Finset.Ico 1 (t + 2),
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
      have hprev : @Measurable _ _ m inferInstance (rademacherStateL0L1 η w₁ ν₀ (t + 1)) :=
        (measurable_rademacherStateL0L1 η w₁ ν₀ (t + 1)).mono (coordBefore_mono_l0l1 (by omega))
          le_rfl
      have hle_bit : MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (t + 1)) inferInstance ≤ m :=
        le_iSup₂ (f := fun i (_ : i ∈ Finset.Ico 1 (t + 2)) ↦
          MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance) (t + 1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hnoise : @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2)) m inferInstance
          (fun ω ↦ rademacherNoiseL0L1 (ω (t + 1))) :=
        (Measurable.of_discrete (f := rademacherNoiseL0L1)).comp
          fun _ hA ↦ hle_bit _ ⟨_, hA, rfl⟩
      have hgt := (nonvacL0L1Obj_isL0L1Smooth.continuous_gradient.measurable.comp hprev.fst).add
        hnoise
      have hν := hprev.snd.add (hgt.norm.pow_const 2)
      exact (hprev.fst.sub ((measurable_const.div
        (Real.continuous_sqrt.measurable.comp hν)).smul hgt)).prodMk hν

private theorem norm_add_unit_sq_le_l0l1 {E : Type*} [NormedAddCommGroup E] (u v : E)
    (hv : ‖v‖ = 1) : ‖u + v‖ ^ 2 ≤ 2 + 2 * ‖u‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le u v).trans_eq (by rw [hv])) 2
  nlinarith [sq_nonneg (‖u‖ - 1)]

/-- **Joint Intended-Domain Non-Vacuity Witness (Theorem 4)**: for every valid learning rate and
initial conditioner choice satisfying Theorem 4's threshold at `(L₀, L₁, D₀, D₁) = (47, 2, 2, 2)`,
the quartic `f(w) = (w₀² - 1)² / 4` on `ℝ²` with Rademacher-perturbed stochastic gradients jointly
satisfies non-convexity, non-global-`L`-smoothness, `IsLowerBoundedBy 0 f`, `IsL0L1Smooth 47 2 f`,
`IsUnbiasedStochasticGrad`, `IsAffineNoiseVariance` with `D₀ = 2, D₁ = 2`, and non-degenerate
noise `‖g_t - ∇f(w_t)‖ = 1`. -/
theorem adaGradNorm_nonsmooth_intended_domain_nonvacuity (η ν₀ : ℝ) (_hη0 : 0 < η)
    (hη : η < (1 / 2 : ℝ) * min (1 / (64 * 2)) (1 / (8 * Real.sqrt 2))) (hν₀ : 0 < ν₀)
    (w₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (L₀ L₁ D₀ D₁ : ℝ),
      L₀ = 47 ∧ L₁ = 2 ∧ D₀ = 2 ∧ D₁ = 2 ∧
      IsProbabilityMeasure P ∧ ¬ ConvexOn ℝ Set.univ f ∧
      (¬ ∃ L : ℝ, IsLSmooth L f) ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
      η < (1 / L₁) * min (1 / (64 * D₁)) (1 / (8 * Real.sqrt D₁)) ∧
      IsUnbiasedStochasticGrad P f (adaGradNormIter η w₁ ν₀ g) g ∧
      IsAffineNoiseVariance P D₀ D₁ f (adaGradNormIter η w₁ ν₀ g) g ∧
      ∀ t ≥ 1, ∀ ω, ‖g t ω - gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ = 1 := by
  let μBool : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ ↦ μBool
  let g := rademacherGradL0L1 η w₁ ν₀
  have hnonconv : ¬ ConvexOn ℝ Set.univ nonvacL0L1Obj := fun hconv ↦ by
    have hmid := hconv.2 (Set.mem_univ (WithLp.toLp 2 ![-1, 0]))
      (Set.mem_univ (WithLp.toLp 2 ![1, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [nonvacL0L1Obj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at hmid
    norm_num at hmid
  have hnot_smooth : ¬ ∃ L : ℝ, IsLSmooth L nonvacL0L1Obj := by
    rintro ⟨L, hL⟩
    rcases isLSmooth_iff.mp hL with ⟨hL0, _, hLip⟩
    set n : ℕ := Nat.ceil L + 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(n : ℝ) + 1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(n : ℝ), 0]
    have huv : ‖u - v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [u, v, Fin.sum_univ_two, Real.norm_eq_abs]
    have hgrad_diff : ‖gradient nonvacL0L1Obj u - gradient nonvacL0L1Obj v‖ =
        3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) := by
      rw [nonvacL0L1Obj_gradient u, nonvacL0L1Obj_gradient v, EuclideanSpace.norm_eq]
      simp only [u, v, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, Real.sqrt_sq_eq_abs]
      have hpos : 0 ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - 1) - (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
        nlinarith
      rw [abs_of_nonneg hpos]; ring
    have hle := (hLip u v).trans_eq (by rw [huv, mul_one])
    have hn_gt : L < (n : ℝ) := (Nat.le_ceil L).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith
  have hlow : IsLowerBoundedBy 0 nonvacL0L1Obj := (isLowerBoundedBy_iff).mpr fun w ↦
    div_nonneg (sq_nonneg _) (by norm_num)
  have hg_meas : ∀ s : ℕ, Measurable (g s) := fun s ↦
    (nonvacL0L1Obj_isL0L1Smooth.continuous_gradient.measurable.comp
      ((measurable_rademacherStateL0L1 η w₁ ν₀ s).mono
        (iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le) le_rfl).fst).add
      ((Measurable.of_discrete (f := rademacherNoiseL0L1)).comp (measurable_pi_apply s))
  have hg_eq : ∀ t ω, g t ω = gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω) +
      rademacherNoiseL0L1 (ω t) := fun t ω ↦ by
    dsimp only [g]; rw [rademacher_iter_eq_l0l1]; rfl
  have hnoise_norm : ∀ b : Bool, ‖rademacherNoiseL0L1 b‖ = 1 := fun b ↦ by
    rw [rademacherNoiseL0L1, norm_smul, Real.norm_eq_abs, show ‖(EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin 2))‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp,
      mul_one]; cases b <;> norm_num
  have hnoise_mean : ∫ b, rademacherNoiseL0L1 b ∂μBool = 0 := by
    dsimp only [μBool]; rw [integral_bernoulliMeasure]; simp [rademacherNoiseL0L1]; module
  have hgrad_sm : ∀ t : ℕ, StronglyMeasurable[gradFiltration g t]
      (fun ω ↦ gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω)) := fun t ↦
    stronglyMeasurable_grad_adaGradNormIter nonvacL0L1Obj_isL0L1Smooth.continuous_gradient η w₁ ν₀
      (fun s _ ↦ hg_meas s) t
  have hgrad_int : ∀ t : ℕ, Integrable
      (fun ω ↦ gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω)) P := fun t ↦ by
    obtain ⟨C, hC0, hC⟩ :=
      adaGradNorm_l0l1_norm_grad_iter_bound nonvacL0L1Obj_isL0L1Smooth η w₁ hν₀ g t
    exact (integrable_const C).mono'
      ((hgrad_sm t).mono ((gradFiltration g).le t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using hC ω)
  have hnoise_int : ∀ t : ℕ, Integrable (fun ω ↦ rademacherNoiseL0L1 (ω t)) P := fun t ↦
    (integrable_const (1 : ℝ)).mono' ((Measurable.of_discrete (f := rademacherNoiseL0L1)).comp
      (measurable_pi_apply t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by simp [hnoise_norm])
  have hnoise_ce : ∀ t : ℕ, P[fun ω ↦ rademacherNoiseL0L1 (ω t) | gradFiltration g t] =ᵐ[P] 0 :=
    fun t ↦ by
      let coord : ℕ → MeasurableSpace (ℕ → Bool) := fun i ↦
        MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω i) inferInstance
      have hfil_le : gradFiltration g t ≤ ⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ), coord s := by
        refine (gradFiltration_def g t ▸ inf_le_left).trans (iSup₂_le fun s hs ↦ ?_)
        have hm_s : @Measurable (ℕ → Bool) (EuclideanSpace ℝ (Fin 2))
            (⨆ i ∈ Finset.Ico 1 t, coord i) inferInstance (g s) := by
          have hst := (measurable_rademacherStateL0L1 η w₁ ν₀ s).mono
            (coordBefore_mono_l0l1 (Finset.mem_Ico.mp hs).2.le) le_rfl
          have hle_s : coord s ≤ ⨆ i ∈ Finset.Ico 1 t, coord i :=
            le_iSup₂ (f := fun i (_ : i ∈ Finset.Ico 1 t) ↦ coord i) s hs
          exact (nonvacL0L1Obj_isL0L1Smooth.continuous_gradient.measurable.comp hst.fst).add
            ((Measurable.of_discrete (f := rademacherNoiseL0L1)).comp
              fun _ hA ↦ hle_s _ ⟨_, hA, rfl⟩)
        exact hm_s.comap_le.trans (iSup₂_le fun k hk ↦
          le_iSup₂ (f := fun i (_ : i ≠ t) ↦ coord i) k (Finset.mem_Ico.mp hk).2.ne)
      have hindep : Indep (coord t) (gradFiltration g t) P := by
        have hind : Indep (⨆ s ∈ ({t} : Set ℕ), coord s)
            (⨆ s ∈ ({s : ℕ | s ≠ t} : Set ℕ), coord s) P :=
          indep_iSup_of_disjoint (fun s ↦ (measurable_pi_apply s).comap_le)
            (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μBool) (X := fun _ x ↦ x)
              (fun _ ↦ measurable_id))
            (Set.disjoint_singleton_left.mpr fun (h : t ≠ t) ↦ h rfl)
        rw [iSup_singleton] at hind; exact indep_of_indep_of_le_right hind hfil_le
      have hsm_comap : StronglyMeasurable[coord t] (fun ω ↦ rademacherNoiseL0L1 (ω t)) :=
        ((Measurable.of_discrete (f := rademacherNoiseL0L1)).comp
          (comap_measurable fun ω : ℕ → Bool ↦ ω t)).stronglyMeasurable
      refine (condExp_indep_eq (measurable_pi_apply t).comap_le (Filtration.le _ t)
        hsm_comap hindep).trans ?_
      have hint_eq : ∫ ω, rademacherNoiseL0L1 (ω t) ∂P = 0 := by rw [← integral_map
        (measurable_pi_apply t).aemeasurable (Measurable.of_discrete (f :=
        rademacherNoiseL0L1)).aestronglyMeasurable, Measure.infinitePi_map_eval _ t, hnoise_mean]
      filter_upwards with _; simp only [hint_eq, Pi.zero_apply]
  refine ⟨nonvacL0L1Obj, ℕ → Bool, inferInstance, P, g, 47, 2, 2, 2, rfl, rfl, rfl, rfl,
    inferInstance, hnonconv, hnot_smooth, hlow, nonvacL0L1Obj_isL0L1Smooth, by simpa using hη,
    ?_, ?_, fun t _ ω ↦ ?_⟩
  · rw [isUnbiasedStochasticGrad_iff]; intro t _
    have hgt_eq : g t = fun ω ↦ gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω) +
        rademacherNoiseL0L1 (ω t) := funext (hg_eq t)
    refine ⟨hg_meas t, hgt_eq ▸ (hgrad_int t).add (hnoise_int t), ?_⟩
    filter_upwards [condExp_add (hgrad_int t) (hnoise_int t) (gradFiltration g t), hnoise_ce t]
      with ω ha hn
    rw [hgt_eq]; exact ha.trans (by rw [condExp_of_stronglyMeasurable ((gradFiltration g).le t)
      (hgrad_sm t) (hgrad_int t), Pi.add_apply, hn, Pi.zero_apply, add_zero])
  · rw [isAffineNoiseVariance_iff]; refine ⟨by norm_num, by norm_num, fun t _ ↦ ?_⟩
    obtain ⟨C, _, hC⟩ :=
      adaGradNorm_l0l1_norm_grad_iter_bound nonvacL0L1Obj_isL0L1Smooth η w₁ hν₀ g t
    have hg2_int : Integrable (fun ω ↦ ‖g t ω‖ ^ 2) P :=
      adaGradNorm_l0l1_integrable_of_bound_meas ((hg_meas t).norm.pow_const 2)
        (C := 2 * C ^ 2 + 2) fun ω ↦ by
          rw [abs_of_nonneg (sq_nonneg _), hg_eq t ω]
          have h1 := norm_add_unit_sq_le_l0l1
            (gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω)) (rademacherNoiseL0L1 (ω t))
            (hnoise_norm (ω t))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2; linarith
    have hrhs_sm : StronglyMeasurable[gradFiltration g t] (fun ω ↦ 2 + 2 *
        ‖gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2) := (measurable_const.add
      (measurable_const.mul ((hgrad_sm t).norm.pow 2).measurable)).stronglyMeasurable
    have hrhs_int : Integrable
        (fun ω ↦ 2 + 2 * ‖gradient nonvacL0L1Obj (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2) P :=
      (integrable_const (2 : ℝ)).add ((integrable_sq_norm_grad_adaGradNormIter
        nonvacL0L1Obj_isL0L1Smooth.continuous_gradient η w₁ hν₀ (fun s _ ↦ hg_meas s) t).const_mul
        2)
    refine ⟨hg2_int, (condExp_mono (m := gradFiltration g t) hg2_int hrhs_int (ae_of_all _ fun ω ↦
      by dsimp only; rw [hg_eq t ω]; exact norm_add_unit_sq_le_l0l1 _ _ (hnoise_norm (ω t))))
      |>.trans_eq (EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((gradFiltration g).le t)
        hrhs_sm hrhs_int))⟩
  · rw [hg_eq t ω, add_sub_cancel_left, hnoise_norm]

end NonVacuity

end Papers.arxiv_2305_18471

end
