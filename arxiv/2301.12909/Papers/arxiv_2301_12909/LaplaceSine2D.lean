module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12909.HeatSubordination2D

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Fourier Sine Completeness, Joint Laplace--Sine Multiplier, and 2D Operator Algebra

Formalizes $L^1(0, \pi)$ completeness of the Dirichlet sine eigenbasis, joint Laplace--sine
uniqueness on `(0, T] × (0, π]`, the subexponential strip class `IsSubexpStrip`, the joint
Laplace--sine multiplier formula `realLaplace_sineCoeff_heatSubordOp`, and the 2D operator algebra
`IsStrip2DOp` for Sana and Mandal (`arXiv:2301.12909v1`), under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2301_12909

/-! ### 1. Fourier Sine Completeness and Laplace--Sine Uniqueness on `(0, T] × (0, π]` -/

section LaplaceSineUniqueness

private lemma closed_cutoff_seq_tendsto {F : Set ℝ} (hF : IsClosed F) (hFne : F.Nonempty) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ max (0 : ℝ) (1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist x F))
      atTop (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ F
  · simp only [Metric.infDist_zero_of_mem hx, mul_zero, sub_zero, indicator_of_mem hx,
      max_eq_right zero_le_one, tendsto_const_nhds]
  · rw [indicator_of_notMem hx]
    have hd : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos hFne).mp hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / Metric.infDist x F)]
      with k hk
    have hle : 1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist x F ≤ 0 := by
      have h1 : 1 ≤ (k : ℝ) * Metric.infDist x F := (div_le_iff₀ hd).mp hk
      push_cast; nlinarith
    exact (max_eq_left hle).symm

private lemma ae_zero_of_forall_continuous_bounded_integral_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ)
    (hint0 : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) → ∫ x, f x * g x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun F hF ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · let g : ℕ → ℝ → ℝ := fun k x ↦ max 0 (1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist x F)
    have hg_cont : ∀ k, Continuous (g k) := fun k ↦
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (Metric.continuous_infDist_pt F)))
    have hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x ≤ 1 := fun k x ↦
      ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1
        (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
    have hlim : Tendsto (fun k : ℕ ↦ ∫ x, f x * g k x ∂μ)
        atTop (𝓝 (∫ x, f x * F.indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ hf.aestronglyMeasurable.mul (hg_cont k).aestronglyMeasurable) hf.norm
        (fun k ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ tendsto_const_nhds.mul (closed_cutoff_seq_tendsto hF hFne x))
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg_bd k x).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg_bd k x).2
    have hzero : Tendsto (fun k : ℕ ↦ ∫ x, f x * g k x ∂μ) atTop (𝓝 0) := by
      simp_rw [hint0 _ (hg_cont _) (hg_bd _)]; exact tendsto_const_nhds
    have hind_eq : (∫ x, f x * F.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) = ∫ x in F, f x ∂μ := by
      rw [← integral_indicator hF.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ F <;> simp [hx]
    rw [← hind_eq]
    exact tendsto_nhds_unique hlim hzero

/-- **$L^1(0, \pi)$ completeness of the Dirichlet sine basis `{sin ((n + 1) y)}`**:
if `f` is integrable on `(0, π)` and orthogonal to `sin ((n + 1) y)` for every `n : ℕ`, then
`f = 0` almost everywhere on `(0, π]`. -/
theorem ae_zero_Ioc_pi_of_forall_sine_integral_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 π) volume)
    (hsin : ∀ n : ℕ, ∫ y in Ioc 0 π, f y * Real.sin (((n + 1 : ℕ) : ℝ) * y) = 0) :
    f =ᵐ[volume.restrict (Ioc 0 π)] 0 := by
  have hint_sc : ∀ d m : ℕ, IntegrableOn
      (fun y ↦ f y * (Real.sin (((m + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d)) (Ioc 0 π) volume :=
    fun d m ↦ hf.norm.mono' (hf.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((mul_le_mul (Real.abs_sin_le_one _)
            (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
            (pow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq (one_mul 1)))
  have hpow : ∀ d m : ℕ,
      ∫ y in Ioc 0 π, f y * (Real.sin (((m + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d) = 0 := by
    intro d
    induction d with
    | zero =>
      intro m; simpa only [pow_zero, mul_one] using hsin m
    | succ d ih =>
      intro m
      rcases m with _ | k
      · have heq : (fun y ↦ f y * (Real.sin (((0 + 1 : ℕ) : ℝ) * y) * Real.cos y ^ (d + 1))) =
            fun y ↦ (1 / 2 : ℝ) *
              (f y * (Real.sin (((1 + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d)) := funext fun y ↦ by
          have h2 : (((1 + 1 : ℕ) : ℝ) * y) = 2 * y := by push_cast; ring
          have h1 : (((0 + 1 : ℕ) : ℝ) * y) = y := by push_cast; ring
          rw [h1, h2, Real.sin_two_mul, pow_succ']; ring
        rw [heq, integral_const_mul, ih 1, mul_zero]
      · have heq : (fun y ↦ f y * (Real.sin (((k + 1 + 1 : ℕ) : ℝ) * y) * Real.cos y ^ (d + 1))) =
            fun y ↦ (1 / 2 : ℝ) *
              (f y * (Real.sin (((k + 2 + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d)) +
            (1 / 2 : ℝ) *
              (f y * (Real.sin (((k + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d)) := funext fun y ↦ by
          have hA : (((k + 2 + 1 : ℕ) : ℝ) * y) = (((k + 1 + 1 : ℕ) : ℝ) * y) + y := by
            push_cast; ring
          have hB : (((k + 1 : ℕ) : ℝ) * y) = (((k + 1 + 1 : ℕ) : ℝ) * y) - y := by
            push_cast; ring
          rw [hA, hB, Real.sin_add, Real.sin_sub, pow_succ']; ring
        rw [heq, integral_add ((hint_sc d (k + 2)).const_mul _) ((hint_sc d k).const_mul _),
          integral_const_mul, integral_const_mul, ih (k + 2), ih k, mul_zero, add_zero]
  have hpoly : ∀ P : Polynomial ℝ,
      ∫ y in Ioc 0 π, f y * (Real.sin y * P.eval (Real.cos y)) = 0 := fun P ↦ by
    have heq : (fun y ↦ f y * (Real.sin y * P.eval (Real.cos y))) =
        fun y ↦ ∑ d ∈ Finset.range (P.natDegree + 1),
          P.coeff d * (f y * (Real.sin (((0 + 1 : ℕ) : ℝ) * y) * Real.cos y ^ d)) :=
      funext fun y ↦ by
        have h1 : (((0 + 1 : ℕ) : ℝ) * y) = y := by push_cast; ring
        rw [h1, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, integral_finsetSum _ fun d _ ↦ (hint_sc d 0).const_mul _]
    exact Finset.sum_eq_zero fun d _ ↦ by rw [integral_const_mul, hpow d 0, mul_zero]
  have hf_sin : Integrable (fun y ↦ f y * Real.sin y) (volume.restrict (Ioc 0 π)) :=
    (hint_sc 0 0).congr_fun (fun y _ ↦ by simp) measurableSet_Ioc
  have hae_sin : (fun y ↦ f y * Real.sin y) =ᵐ[volume.restrict (Ioc 0 π)] 0 := by
    refine ae_zero_of_forall_continuous_bounded_integral_zero hf_sin fun g hg hg_bd ↦ ?_
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let M := (∫ y in Ioc 0 π, |f y|) + 1
    have hM_pos : 0 < M :=
      add_pos_of_nonneg_of_pos (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
        one_pos
    let ψ : ℝ → ℝ := fun u ↦ g (Real.arccos u)
    have hψ : Continuous ψ := hg.comp Real.continuous_arccos
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 ψ hψ.continuousOn
      (ε / M) (div_pos hε hM_pos)
    have hint_g : IntegrableOn (fun y ↦ f y * Real.sin y * g y) (Ioc 0 π) volume :=
      hf_sin.norm.mono' (hf_sin.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg_bd y).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hg_bd y).2)
    have hint_P : IntegrableOn (fun y ↦ f y * (Real.sin y * P.eval (Real.cos y)))
        (Ioc 0 π) volume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 π)
        (P.continuous.comp Real.continuous_cos).continuousOn
      exact (hf_sin.norm.const_mul (max C 0)).mono'
        (hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ by
          have hc : ‖P.eval (Real.cos y)‖ ≤ max C 0 :=
            (hC y ⟨hy.1.le, hy.2⟩).trans (le_max_left C 0)
          rw [ show f y * (Real.sin y * P.eval (Real.cos y)) =
            P.eval (Real.cos y) * (f y * Real.sin y) by ring, norm_mul]
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    have hsub : (∫ y in Ioc 0 π, f y * Real.sin y * g y) =
        ∫ y in Ioc 0 π, (f y * Real.sin y * g y - f y * (Real.sin y * P.eval (Real.cos y))) := by
      rw [integral_sub hint_g hint_P, hpoly P, sub_zero]
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : (∫ y in Ioc 0 π,
          ‖f y * Real.sin y * g y - f y * (Real.sin y * P.eval (Real.cos y))‖) ≤
        ∫ y in Ioc 0 π, (ε / M) * |f y| := by
      refine setIntegral_mono_on (hint_g.sub hint_P).norm (hf.abs.const_mul (ε / M))
        measurableSet_Ioc fun y hy ↦ ?_
      have hgy : g y = ψ (Real.cos y) := by
        dsimp [ψ]; rw [Real.arccos_cos hy.1.le hy.2]
      have hcos_mem : Real.cos y ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩
      rw [hgy, show f y * Real.sin y * ψ (Real.cos y) - f y * (Real.sin y * P.eval (Real.cos y)) =
        (ψ (Real.cos y) - P.eval (Real.cos y)) * Real.sin y * f y by ring,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_sub_comm]
      calc |P.eval (Real.cos y) - ψ (Real.cos y)| * |Real.sin y| * |f y|
          ≤ (ε / M) * 1 * |f y| := mul_le_mul_of_nonneg_right
            (mul_le_mul (hP _ hcos_mem).le (Real.abs_sin_le_one y) (abs_nonneg _)
              (div_pos hε hM_pos).le) (abs_nonneg _)
        _ = (ε / M) * |f y| := by ring
    refine hle.trans ?_
    rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    nlinarith [le_of_lt hε]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_sin ⊢
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sin] with y hy hy0
  exact (mul_eq_zero.mp hy0).resolve_right (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'

private lemma ae_zero_Ioc_of_realLaplace_eq_zero {h : ℝ → ℝ} {s₀ T : ℝ} (_hT : 0 < T)
    (hint : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0) volume)
    (hlap : ∀ s ≥ s₀, realLaplace h s = 0) :
    h =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(s₀ * t)) * h t
  have hf_Ioc : Integrable f (volume.restrict (Ioc 0 T)) := hint.mono_set Ioc_subset_Ioi_self
  have hlap_nat : ∀ n : ℕ, ∫ t in Ioi 0, Real.exp (-((s₀ + n) * t)) * h t = 0 := fun n ↦ by
    have h0 := hlap (s₀ + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa only [realLaplace_def, neg_mul] using h0
  have hae_f : f =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf_Ioc fun S hS ↦ ?_
    let F : Set ℝ := S ∩ Icc 0 T
    have hF : IsClosed F := hS.inter isClosed_Icc
    have hset_eq : S ∩ Ioc 0 T = F ∩ Ioi 0 := by
      ext t; simp only [F, mem_inter_iff, mem_Ioc, mem_Icc, mem_Ioi]
      exact ⟨fun ⟨hs, h0, hT⟩ ↦ ⟨⟨hs, h0.le, hT⟩, h0⟩, fun ⟨⟨hs, _, hT⟩, h0⟩ ↦ ⟨hs, h0, hT⟩⟩
    rw [Measure.restrict_restrict hS.measurableSet, hset_eq]
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · simp [hFe]
    · let g : ℕ → ℝ → ℝ := fun k t ↦ max 0 (1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist t F)
      have hg_zero_ge : ∀ k : ℕ, ∀ t ≥ T + 1, g k t = 0 := fun k t ht ↦ by
        have hdist : 1 ≤ Metric.infDist t F := (Metric.le_infDist hFne).mpr fun x hx ↦ by
          rw [Real.dist_eq]
          exact (by linarith [hx.2.2] : 1 ≤ t - x).trans (le_abs_self _)
        have hle : 1 - ((k + 1 : ℕ) : ℝ) * Metric.infDist t F ≤ 0 := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        exact max_eq_left hle
      let c := Real.exp (-(T + 1))
      have hc_pos : 0 < c := Real.exp_pos _
      let ψ : ℕ → ℝ → ℝ := fun k u ↦ g k (-Real.log (max u c))
      have hψ_cont : ∀ k, Continuous (ψ k) := fun k ↦
        (continuous_const.max (continuous_const.sub
          (continuous_const.mul (Metric.continuous_infDist_pt F)))).comp
          ((Continuous.log (continuous_id.max continuous_const) fun u ↦
            (lt_of_lt_of_le hc_pos (le_max_right u c)).ne').neg)
      have hψ_eq : ∀ k : ℕ, ∀ t ∈ Ioi (0 : ℝ), ψ k (Real.exp (-t)) = g k t := fun k t _ ↦ by
        dsimp only [ψ]
        rcases le_or_gt t (T + 1) with ht_le | ht_gt
        · have hge : c ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
          rw [max_eq_left hge, Real.log_exp, neg_neg]
        · have hle : Real.exp (-t) ≤ c := Real.exp_le_exp.mpr (by linarith)
          rw [max_eq_right hle, show c = Real.exp (-(T + 1)) from rfl, Real.log_exp, neg_neg,
            hg_zero_ge k (T + 1) le_rfl, hg_zero_ge k t ht_gt.le]
      have hk_int0 : ∀ k : ℕ, ∫ t in Ioi 0, f t * g k t = 0 := fun k ↦ by
        have h0 := integral_exp_neg_mul_comp_exp_eq_zero_of_continuous (hψ_cont k) hint hlap_nat
        refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans h0
        rw [hψ_eq k t ht]; dsimp [f]; ring
      have hg_bd : ∀ k t, 0 ≤ g k t ∧ g k t ≤ 1 := fun k t ↦
        ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1
          (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
      have hlim : Tendsto (fun k : ℕ ↦ ∫ t in Ioi 0, f t * g k t)
          atTop (𝓝 (∫ t in Ioi 0, f t * F.indicator (fun _ ↦ (1 : ℝ)) t)) := by
        refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
          (fun k ↦ hint.aestronglyMeasurable.mul
            (Continuous.aestronglyMeasurable (by
              dsimp [g]
              exact continuous_const.max (continuous_const.sub
                (continuous_const.mul (Metric.continuous_infDist_pt F))))))
          hint.norm (fun k ↦ ae_of_all _ fun t ↦ ?_)
          (ae_of_all _ fun t ↦ tendsto_const_nhds.mul (closed_cutoff_seq_tendsto hF hFne t))
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg_bd k t).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_bd k t).2
      have hzero : Tendsto (fun k : ℕ ↦ ∫ t in Ioi 0, f t * g k t) atTop (𝓝 0) := by
        simp_rw [hk_int0]; exact tendsto_const_nhds
      have hind_eq : (∫ t in Ioi 0, f t * F.indicator (fun _ ↦ (1 : ℝ)) t) =
          ∫ t in F ∩ Ioi 0, f t := by
        rw [← Measure.restrict_restrict hF.measurableSet, ← integral_indicator hF.measurableSet]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        by_cases ht : t ∈ F <;> simp [ht]
      rw [← hind_eq]
      exact tendsto_nhds_unique hlim hzero
  filter_upwards [hae_f] with t ht
  exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)

/-! ### 2. Subexponential Strip Class `IsSubexpStrip` and Joint Transform Multiplier -/

/-- Causal measurable strip functions on `ℝ × (0, π]` with subexponential growth in `t`. -/
structure IsSubexpStrip (g : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry g)
  zero_of_nonpos : ∀ t ≤ 0, ∀ y, g t y = 0
  subexp_bd : ∀ ε > 0, ∃ C ≥ 0, ∀ t > 0, ∀ y ∈ Ioc 0 π, |g t y| ≤ C * Real.exp (ε * t)

lemma isSubexpStrip_zero : IsSubexpStrip (fun _ _ ↦ 0) :=
  ⟨measurable_const, fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

lemma IsSubexpStrip.const_mul {g : ℝ → ℝ → ℝ} (c : ℝ) (hg : IsSubexpStrip g) :
    IsSubexpStrip (fun t y ↦ c * g t y) :=
  ⟨measurable_const.mul hg.meas, fun t ht y ↦ by rw [hg.zero_of_nonpos t ht y, mul_zero],
    fun ε hε ↦ by
      obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd ε hε
      exact ⟨|c| * C, mul_nonneg (abs_nonneg c) hC_nn, fun t ht y hy ↦ by
        rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC t ht y hy) (abs_nonneg c)⟩⟩

lemma IsSubexpStrip.add {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : IsSubexpStrip g₁) (hg₂ : IsSubexpStrip g₂) :
    IsSubexpStrip (fun t y ↦ g₁ t y + g₂ t y) :=
  ⟨hg₁.meas.add hg₂.meas,
    fun t ht y ↦ by rw [hg₁.zero_of_nonpos t ht y, hg₂.zero_of_nonpos t ht y, add_zero],
    fun ε hε ↦ by
      obtain ⟨C₁, hC₁_nn, hC₁⟩ := hg₁.subexp_bd ε hε
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := hg₂.subexp_bd ε hε
      exact ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t ht y hy ↦
        (abs_add_le _ _).trans ((add_le_add (hC₁ t ht y hy) (hC₂ t ht y hy)).trans_eq (by ring))⟩⟩

lemma IsSubexpStrip.memLp_strip {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (T : ℝ) :
    MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) := by
  rcases le_or_gt T 0 with hT | hT
  · exact memLp_top_of_bound hg.meas.aestronglyMeasurable 0
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
        absurd (hp.1.1.trans_le hp.1.2) (not_lt_of_ge hT))
  · obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd 1 one_pos
    refine memLp_top_of_bound hg.meas.aestronglyMeasurable (C * Real.exp (1 * T))
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
    exact (hC p.1 hp.1.1 p.2 hp.2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hp.1.2])) hC_nn)

lemma IsSubexpStrip.integrableOn_slice {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (t : ℝ) :
    IntegrableOn (g t) (Ioc 0 π) volume := by
  rcases le_or_gt t 0 with ht | ht
  · have hz : EqOn (g t) 0 (Ioc 0 π) := fun y _ ↦ hg.zero_of_nonpos t ht y
    exact integrableOn_zero.congr_fun hz.symm measurableSet_Ioc
  · obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd 1 one_pos
    exact (integrableOn_const (C := C * Real.exp (1 * t)) (hs := measure_Ioc_lt_top.ne)).mono'
      (hg.meas.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hC t ht y hy)

lemma IsSubexpStrip.measurable_sineCoeff {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (n : ℕ) :
    Measurable (sineCoeff g n) := by
  have hF : Measurable fun p : ℝ × ℝ ↦ g p.1 p.2 * Real.sin (((n + 1 : ℕ) : ℝ) * p.2) :=
    hg.meas.mul (Continuous.measurable (by fun_prop))
  have heq : sineCoeff g n = fun t ↦ (2 / π) * ∫ y in Ioc 0 π,
      g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y) := funext fun t ↦ sineCoeff_def g n t
  rw [heq]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

lemma IsSubexpStrip.sineCoeff_of_nonpos {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (n : ℕ)
    {t : ℝ} (ht : t ≤ 0) : sineCoeff g n t = 0 := by
  rw [sineCoeff_def, setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
    rw [hg.zero_of_nonpos t ht y, zero_mul]]
  simp

lemma IsSubexpStrip.abs_sineCoeff_le {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (n : ℕ)
    {t B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ y ∈ Ioc 0 π, |g t y| ≤ B) :
    |sineCoeff g n t| ≤ 2 * B := by
  have hint : IntegrableOn (fun y ↦ g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)) (Ioc 0 π) volume :=
    (hg.integrableOn_slice t).norm.mono'
      ((hg.integrableOn_slice t).aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  rw [sineCoeff_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
  have hle : |∫ y in Ioc 0 π, g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)| ≤ π * B := by
    calc |∫ y in Ioc 0 π, g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)|
        ≤ ∫ y in Ioc 0 π, |g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Ioc 0 π)) (fun y ↦ g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y))
      _ ≤ ∫ _y in Ioc (0 : ℝ) π, B := setIntegral_mono_on hint.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y hy ↦ by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hbd y hy)
      _ = π * B := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  calc (2 / π) * |∫ y in Ioc 0 π, g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)|
      ≤ (2 / π) * (π * B) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * B := by field_simp [Real.pi_ne_zero]

lemma IsSubexpStrip.integrableOn_exp_neg_mul_sineCoeff {g : ℝ → ℝ → ℝ}
    (hg : IsSubexpStrip g) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * sineCoeff g n t) (Ioi 0) volume := by
  obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd (s / 2) (half_pos hs)
  refine (integrableOn_exp_neg_mul_of_exp_bound (C := 2 * C) (by linarith : s / 2 < s)
    (hg.measurable_sineCoeff n).aestronglyMeasurable fun t ht ↦ ?_).congr_fun
    (fun _ _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  simpa only [mul_assoc] using hg.abs_sineCoeff_le n (mul_nonneg hC_nn (Real.exp_pos _).le)
    (fun y hy ↦ hC t ht y hy)

lemma eq_ae_strip_of_realLaplace_sineCoeff_eq {g₁ g₂ : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg₁ : IsSubexpStrip g₁) (hg₂ : IsSubexpStrip g₂)
    (hlap : ∀ s > 0, ∀ n : ℕ, realLaplace (sineCoeff g₁ n) s = realLaplace (sineCoeff g₂ n) s) :
    Function.uncurry g₁ =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry g₂ := by
  let d : ℝ → ℝ → ℝ := fun t y ↦ g₁ t y + (-1 : ℝ) * g₂ t y
  have hd : IsSubexpStrip d := hg₁.add (hg₂.const_mul (-1))
  have hd_sc : ∀ n t, sineCoeff d n t = sineCoeff g₁ n t - sineCoeff g₂ n t := fun n t ↦ by
    have hi₁ : IntegrableOn (fun y ↦ g₁ t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)) (Ioc 0 π) volume :=
      (hg₁.integrableOn_slice t).norm.mono'
        ((hg₁.integrableOn_slice t).aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hi₂ : IntegrableOn (fun y ↦ g₂ t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)) (Ioc 0 π) volume :=
      (hg₂.integrableOn_slice t).norm.mono'
        ((hg₂.integrableOn_slice t).aestronglyMeasurable.mul
          (Continuous.aestronglyMeasurable (by fun_prop)))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    rw [sineCoeff_def, sineCoeff_def, sineCoeff_def, ← mul_sub, ← integral_sub hi₁ hi₂]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by dsimp [d]; ring
  have hd_lap0 : ∀ n : ℕ, ∀ s ≥ (1 : ℝ), realLaplace (sineCoeff d n) s = 0 := fun n s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
    have hi₁ : IntegrableOn (fun t ↦ Real.exp (-s * t) * sineCoeff g₁ n t) (Ioi 0) volume :=
      (hg₁.integrableOn_exp_neg_mul_sineCoeff hs_pos n).congr_fun
        (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
    have hi₂ : IntegrableOn (fun t ↦ Real.exp (-s * t) * sineCoeff g₂ n t) (Ioi 0) volume :=
      (hg₂.integrableOn_exp_neg_mul_sineCoeff hs_pos n).congr_fun
        (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
    rw [realLaplace_def, show (fun t ↦ Real.exp (-s * t) * sineCoeff d n t) =
      fun t ↦ Real.exp (-s * t) * sineCoeff g₁ n t - Real.exp (-s * t) * sineCoeff g₂ n t from
      funext fun t ↦ by rw [hd_sc, mul_sub], integral_sub hi₁ hi₂, ← realLaplace_def,
      ← realLaplace_def, hlap s hs_pos n, sub_self]
  have hae_all : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n : ℕ, sineCoeff d n t = 0 :=
    ae_all_iff.mpr fun n ↦ ae_zero_Ioc_of_realLaplace_eq_zero hT
      (hd.integrableOn_exp_neg_mul_sineCoeff one_pos n) (hd_lap0 n)
  have hae_iter : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ᵐ y ∂volume.restrict (Ioc 0 π), g₁ t y = g₂ t y := by
    filter_upwards [hae_all] with t ht
    have hsin : ∀ n : ℕ, ∫ y in Ioc 0 π, d t y * Real.sin (((n + 1 : ℕ) : ℝ) * y) = 0 := fun n ↦ by
      have h0 := ht n; rw [sineCoeff_def] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    filter_upwards [ae_zero_Ioc_pi_of_forall_sine_integral_zero (hd.integrableOn_slice t) hsin]
      with y hy
    dsimp [d, Pi.zero_apply] at hy; linarith
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hg₁.meas hg₂.meas)).mpr hae_iter

lemma IsSubexpStrip.heatSubordOp {ν lam M_K : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) {K : ℝ → ℝ} (hK_meas : Measurable K) (hK_bd : ∀ τ, |K τ| ≤ M_K)
    {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) :
    IsSubexpStrip (Papers.arxiv_2301_12909.heatSubordOp ν lam K g) := by
  have hMK : 0 ≤ M_K := (abs_nonneg _).trans (hK_bd 0)
  refine ⟨measurable_heatSubordOp hν₀ hν₁ hlam hK_meas hg.meas,
    fun t ht y ↦ heatSubordOp_of_nonpos ν lam K g ht y, fun ε hε ↦ ?_⟩
  let ε₀ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd ε₀ hε₀
  by_cases hν : ν = 1 / 2
  · subst hν
    refine ⟨C * M_K / ε₀, by positivity, fun t ht y _ ↦ ?_⟩
    let g_t : ℝ → ℝ → ℝ := fun r η ↦ if r ∈ Ioc 0 t ∧ η ∈ Ioc 0 π then g r η else 0
    have hgt_meas : Measurable (Function.uncurry g_t) :=
      Measurable.ite ((measurable_fst measurableSet_Ioc).inter
        (measurable_snd measurableSet_Ioc)) hg.meas measurable_const
    have hgt_bd : ∀ r η, |g_t r η| ≤ C * Real.exp (ε₀ * t) := fun r η ↦ by
      dsimp only [g_t]; split_ifs with h
      · exact (hC r h.1.1 η h.2).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [h.1.2])) hC_nn)
      · rw [abs_zero]; positivity
    have heq : Papers.arxiv_2301_12909.heatSubordOp (1 / 2) lam K g t y =
        Papers.arxiv_2301_12909.heatSubordOp (1 / 2) lam K g_t t y := by
      rw [heatSubordOp_half, heatSubordOp_half]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ congrArg (K τ * ·)
        (setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ congrArg _ ?_)
      dsimp only [g_t]
      rcases lt_or_eq_of_le hτ.2 with hlt | rfl
      · exact (ite_eq_left ⟨⟨sub_pos.mpr hlt, (sub_lt_self t hτ.1).le⟩, hη⟩).symm
      · rw [sub_self, hg.zero_of_nonpos 0 le_rfl η, ite_eq_right (fun h ↦ lt_irrefl 0 h.1.1)]
    rw [heq, heatSubordOp_half_eq_hs]
    have hbd := (heatSubord_half_integrable_and_le (t := t) hlam (by positivity) hK_meas
      (integrableOn_const (C := M_K) (hs := measure_Ioc_lt_top.ne)) (fun τ _ ↦ hK_bd τ)
      hgt_meas hgt_bd y).2
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul] at hbd
    have ht_exp : t ≤ Real.exp (ε₀ * t) / ε₀ := by
      rw [le_div_iff₀ hε₀]; linarith [Real.add_one_le_exp (ε₀ * t)]
    calc |∫ τ in Ioc 0 t, K τ * heatSpatial lam g_t (t - τ) y τ|
        ≤ C * Real.exp (ε₀ * t) * (t * M_K) := hbd
      _ ≤ C * Real.exp (ε₀ * t) * ((Real.exp (ε₀ * t) / ε₀) * M_K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_exp hMK) (by positivity)
      _ = (C * M_K / ε₀) * Real.exp (ε * t) := by
          have hexp : Real.exp (ε₀ * t) * Real.exp (ε₀ * t) = Real.exp (ε * t) := by
            rw [← Real.exp_add]; congr 1; dsimp [ε₀]; ring
          calc C * Real.exp (ε₀ * t) * (Real.exp (ε₀ * t) / ε₀ * M_K)
              = (C * M_K / ε₀) * (Real.exp (ε₀ * t) * Real.exp (ε₀ * t)) := by ring
            _ = (C * M_K / ε₀) * Real.exp (ε * t) := by rw [hexp]
  · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
    have hP_nn := stableSubDensityParamConst_nonneg ν hν₀
    let K_C := C * M_K * stableSubDensityParamConst ν / (2 * ν) * (1 + 1 / ε₀)
    refine ⟨K_C, by positivity, fun t ht y _ ↦ ?_⟩
    let g_t : ℝ → ℝ → ℝ := fun r η ↦ if r ∈ Ioc 0 t ∧ η ∈ Ioc 0 π then g r η else 0
    have hgt_meas : Measurable (Function.uncurry g_t) :=
      Measurable.ite ((measurable_fst measurableSet_Ioc).inter
        (measurable_snd measurableSet_Ioc)) hg.meas measurable_const
    have hgt_bd : ∀ r η, |g_t r η| ≤ C * Real.exp (ε₀ * t) := fun r η ↦ by
      dsimp only [g_t]; split_ifs with h
      · exact (hC r h.1.1 η h.2).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [h.1.2])) hC_nn)
      · rw [abs_zero]; positivity
    have heq : Papers.arxiv_2301_12909.heatSubordOp ν lam K g t y =
        Papers.arxiv_2301_12909.heatSubordOp ν lam K g_t t y := by
      rw [heatSubordOp_of_ne_half hν, heatSubordOp_of_ne_half hν]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ hτ₁ ↦
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ congrArg _
          (setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ congrArg _ ?_)
      dsimp only [g_t]
      rcases lt_or_eq_of_le hτ₁.2 with hlt | rfl
      · exact (ite_eq_left ⟨⟨sub_pos.mpr hlt, (sub_lt_self t hτ₁.1).le⟩, hη⟩).symm
      · rw [sub_self, hg.zero_of_nonpos 0 le_rfl η, ite_eq_right (fun h ↦ lt_irrefl 0 h.1.1)]
    rw [heq, heatSubordOp_ne_half_eq_hs hν]
    have hint_t := heatSubord_tau1_integrable hν₀ hν_lt hlam ht.le (by positivity) hMK hK_meas
      (fun τ _ ↦ hK_bd τ) hgt_meas hgt_bd y
    have hdom_int := (integrableOn_rpow_sub_one_Ioc (by linarith : 0 < 2 * ν) ht.le).const_mul
      (C * Real.exp (ε₀ * t) * M_K * stableSubDensityParamConst ν)
    have hval_rpow : ∫ τ₁ in Ioc 0 t, τ₁ ^ (2 * ν - 1) = t ^ (2 * ν) / (2 * ν) := by
      rw [← intervalIntegral.integral_of_le ht.le,
        integral_rpow (Or.inl (by linarith : -1 < 2 * ν - 1)),
        show 2 * ν - 1 + 1 = 2 * ν by ring, Real.zero_rpow (by linarith), sub_zero]
    have ht_pow_le : t ^ (2 * ν) ≤ (1 + 1 / ε₀) * Real.exp (ε₀ * t) := by
      have h1 : t ^ (2 * ν) ≤ 1 + t := by
        rcases le_or_gt t 1 with ht1 | ht1
        · exact (Real.rpow_le_one ht.le ht1 (by linarith)).trans (by linarith)
        · exact ((Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : 2 * ν ≤ 1)).trans_eq
            (Real.rpow_one t)).trans (by linarith)
      have hexp1 : (1 : ℝ) ≤ Real.exp (ε₀ * t) :=
        Real.one_le_exp (by positivity)
      have hexp2 : t ≤ (1 / ε₀) * Real.exp (ε₀ * t) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hε₀]; linarith [Real.add_one_le_exp (ε₀ * t)]
      linarith
    calc |∫ τ₁ in Ioc 0 t, ∫ τ in Ioi 0,
            stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g_t (t - τ₁) y τ|
        ≤ ∫ τ₁ in Ioc 0 t, |∫ τ in Ioi 0,
            stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g_t (t - τ₁) y τ| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (Ioc 0 t)) (fun τ₁ ↦ ∫ τ in Ioi 0,
              stableSubDensity (4 * ν) τ τ₁ * K τ * heatSpatial lam g_t (t - τ₁) y τ)
      _ ≤ ∫ τ₁ in Ioc 0 t,
            (C * Real.exp (ε₀ * t) * M_K * stableSubDensityParamConst ν) * τ₁ ^ (2 * ν - 1) :=
          setIntegral_mono_on hint_t.norm hdom_int measurableSet_Ioc fun τ₁ hτ₁ ↦ by
            have hle := (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 (by positivity)
              hK_meas measurable_const (fun _ ↦ ⟨hMK, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - τ₁)
              hgt_meas (fun η _ ↦ hgt_bd _ η) y).2
            rw [integral_mul_const, (integrableOn_stableSubDensity_param hν₀ hν_lt hτ₁.1).2] at hle
            exact hle.trans_eq (by ring)
      _ = (C * Real.exp (ε₀ * t) * M_K * stableSubDensityParamConst ν) *
            (t ^ (2 * ν) / (2 * ν)) := by rw [integral_const_mul, hval_rpow]
      _ ≤ (C * Real.exp (ε₀ * t) * M_K * stableSubDensityParamConst ν) *
            (((1 + 1 / ε₀) * Real.exp (ε₀ * t)) / (2 * ν)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right ht_pow_le (by linarith)) (by positivity)
      _ = K_C * Real.exp (ε * t) := by
          have hexp : Real.exp (ε₀ * t) * Real.exp (ε₀ * t) = Real.exp (ε * t) := by
            rw [← Real.exp_add]; congr 1; dsimp [ε₀]; ring
          dsimp [K_C]
          calc C * Real.exp (ε₀ * t) * M_K * stableSubDensityParamConst ν *
                ((1 + 1 / ε₀) * Real.exp (ε₀ * t) / (2 * ν))
              = C * M_K * stableSubDensityParamConst ν / (2 * ν) * (1 + 1 / ε₀) *
                  (Real.exp (ε₀ * t) * Real.exp (ε₀ * t)) := by ring
            _ = _ := by rw [hexp]

private lemma sineCoeff_heatSpatial {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (r : ℝ) (n : ℕ) :
    (2 / π) * (∫ y in Ioc 0 π, heatSpatial lam g r y τ * Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
      Real.exp (-(lam * ((n + 1 : ℕ) : ℝ) ^ 2) * τ) * sineCoeff g n r := by
  rcases le_or_gt r 0 with hr | hr
  · have hz : ∀ y, heatSpatial lam g r y τ = 0 := fun y ↦ by
      rw [heatSpatial_def, ite_eq_left hτ]
      exact setIntegral_eq_zero_of_forall_eq_zero fun η _ ↦ by
        rw [hg.zero_of_nonpos r hr η, mul_zero]
    simp_rw [hz, zero_mul, integral_zero, mul_zero, hg.sineCoeff_of_nonpos n hr, mul_zero]
  · obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd 1 one_pos
    let M_H := (2 / π) * ∑' k : ℕ, Real.exp (-(lam * τ) * ((k + 1 : ℕ) : ℝ) ^ 2)
    let F : ℝ × ℝ → ℝ := fun p ↦
      dirichletSineHeatKernel (lam * τ) p.1 p.2 * g r p.2 * Real.sin (((n + 1 : ℕ) : ℝ) * p.1)
    have hH_meas : Measurable fun p : ℝ × ℝ ↦ dirichletSineHeatKernel (lam * τ) p.1 p.2 := by
      rw [show (fun p : ℝ × ℝ ↦ dirichletSineHeatKernel (lam * τ) p.1 p.2) =
        (fun p : ℝ × ℝ × ℝ ↦
          if 0 < p.1 then dirichletSineHeatKernel (lam * p.1) p.2.1 p.2.2 else 0) ∘
          (fun p : ℝ × ℝ ↦ (τ, p)) from funext fun p ↦ by simp [hτ]]
      exact (measurable_dirichletSineHeatKernel_pos hlam).comp
        ((measurable_const (a := τ)).prodMk measurable_id)
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 π))) :=
      ((hH_meas.mul (hg.meas.comp ((measurable_const (a := r)).prodMk measurable_snd))).mul
        (Continuous.measurable (by fun_prop))).aestronglyMeasurable
    have hF_int : Integrable F
        ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 π))) := by
      have hm_ne : volume (Ioc 0 π ×ˢ Ioc 0 π) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hF_meas ⊢
      refine (integrableOn_const (C := M_H * (C * Real.exp (1 * r)))
        (hs := hm_ne)).mono' hF_meas
        (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_)
      simp only [Real.norm_eq_abs, F, abs_mul]
      calc |dirichletSineHeatKernel (lam * τ) p.1 p.2| * |g r p.2| *
              |Real.sin (((n + 1 : ℕ) : ℝ) * p.1)|
          ≤ M_H * (C * Real.exp (1 * r)) * 1 := mul_le_mul
            (mul_le_mul (abs_dirichletSineHeatKernel_le (mul_pos hlam hτ) p.1 p.2)
              (hC r hr p.2 hp.2) (abs_nonneg _)
              ((abs_nonneg _).trans (abs_dirichletSineHeatKernel_le (mul_pos hlam hτ) p.1 p.2)))
            (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg
              ((abs_nonneg _).trans (abs_dirichletSineHeatKernel_le (mul_pos hlam hτ) p.1 p.2))
              (by positivity))
        _ = M_H * (C * Real.exp (1 * r)) := mul_one _
    have hlhs : (∫ y in Ioc 0 π, heatSpatial lam g r y τ * Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
        ∫ y in Ioc 0 π, ∫ η in Ioc 0 π, F (y, η) :=
      setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        rw [heatSpatial_def, ite_eq_left hτ, ← integral_mul_const]
    rw [hlhs, integral_integral_swap hF_int]
    have hrhs : (∫ η in Ioc 0 π, ∫ y in Ioc 0 π, F (y, η)) =
        Real.exp (-(lam * ((n + 1 : ℕ) : ℝ) ^ 2) * τ) *
          ∫ η in Ioc 0 π, g r η * Real.sin (((n + 1 : ℕ) : ℝ) * η) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun η _ ↦ ?_
      have hpull : (∫ y in Ioc 0 π, F (y, η)) =
          g r η * ∫ y in Ioc 0 π,
            dirichletSineHeatKernel (lam * τ) η y * Real.sin (((n + 1 : ℕ) : ℝ) * y) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
          dsimp [F]; rw [dirichletSineHeatKernel_symm]; ring
      rw [hpull, dirichletSineHeatKernel_mul_sin (mul_pos hlam hτ) η n,
        show -(lam * τ) * ((n + 1 : ℕ) : ℝ) ^ 2 = -(lam * ((n + 1 : ℕ) : ℝ) ^ 2) * τ by ring]
      ring
    rw [hrhs, sineCoeff_def]; ring

lemma realLaplace_sineCoeff_heatSubordOp {ν lam M_K s : ℝ} (hν₀ : 0 < ν)
    (hν₁ : ν ≤ 1 / 2) (hlam : 0 < lam) (hs : 0 < s) {K : ℝ → ℝ}
    (hK_meas : Measurable K) (hK_bd : ∀ τ, |K τ| ≤ M_K) (hK_zero : ∀ τ ≤ 0, K τ = 0)
    (hK_lap : ∀ u > 0, IntegrableOn (fun τ ↦ Real.exp (-(u * τ)) * K τ) (Ioi 0) volume)
    {g : ℝ → ℝ → ℝ} (hg : IsSubexpStrip g) (n : ℕ) :
    realLaplace (sineCoeff (Papers.arxiv_2301_12909.heatSubordOp ν lam K g) n) s =
      realLaplace K (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2) *
        realLaplace (sineCoeff g n) s := by
  have hMK : 0 ≤ M_K := (abs_nonneg _).trans (hK_bd 0)
  let μn : ℝ := lam * ((n + 1 : ℕ) : ℝ) ^ 2
  have hμn_pos : 0 < μn := by positivity
  let K_eff : ℝ → ℝ := fun u ↦ if ν = 1 / 2 then K u * Real.exp (-μn * u)
    else if 0 < u then ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ u * (K τ * Real.exp (-μn * τ))
    else 0
  have hKeff_zero : ∀ u ≤ 0, K_eff u = 0 := fun u hu ↦ by
    dsimp only [K_eff]
    split_ifs with hν hu_pos
    · rw [hK_zero u hu, zero_mul]
    · exact absurd (hu_pos.trans_le hu) (lt_irrefl 0)
    · rfl
  have hconv_eq : sineCoeff (Papers.arxiv_2301_12909.heatSubordOp ν lam K g) n =
      TauCeti.causalConv K_eff (sineCoeff g n) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [(hg.heatSubordOp hν₀ hν₁ hlam hK_meas hK_bd).sineCoeff_of_nonpos n ht,
        causalConv_of_nonpos (fun u hu ↦ hg.sineCoeff_of_nonpos n hu) ht]
    · obtain ⟨C, hC_nn, hC⟩ := hg.subexp_bd 1 one_pos
      let M_g := C * Real.exp (1 * t)
      have hMg_nn : 0 ≤ M_g := by positivity
      let g_t : ℝ → ℝ → ℝ := fun r η ↦ if r ∈ Ioc 0 t ∧ η ∈ Ioc 0 π then g r η else 0
      have hgt_sub : IsSubexpStrip g_t :=
        ⟨Measurable.ite ((measurable_fst measurableSet_Ioc).inter
            (measurable_snd measurableSet_Ioc)) hg.meas measurable_const,
          fun r hr η ↦ ite_eq_right fun h ↦ absurd (h.1.1.trans_le hr) (lt_irrefl 0),
          fun ε hε ↦ ⟨M_g, hMg_nn, fun r hr η _ ↦ by
            dsimp only [g_t]; split_ifs with h
            · exact ((hC r h.1.1 η h.2).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h.1.2]))
                  hC_nn)).trans (le_mul_of_one_le_right hMg_nn (Real.one_le_exp (by positivity)))
            · rw [abs_zero]; positivity⟩⟩
      have hgt_bd : ∀ r η, |g_t r η| ≤ M_g := fun r η ↦ by
        dsimp only [g_t]; split_ifs with h
        · exact (hC r h.1.1 η h.2).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h.1.2])) hC_nn)
        · simpa only [abs_zero] using hMg_nn
      have hsc_gt : ∀ u ∈ Ioc 0 t, sineCoeff g_t n (t - u) = sineCoeff g n (t - u) :=
        fun u hu ↦ by
          rcases lt_or_eq_of_le hu.2 with hlt | rfl
          · rw [sineCoeff_def, sineCoeff_def]
            congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
            dsimp [g_t]; rw [ite_eq_left ⟨⟨sub_pos.mpr hlt, (sub_lt_self t hu.1).le⟩, hη⟩]
          · rw [sub_self, hgt_sub.sineCoeff_of_nonpos n le_rfl, hg.sineCoeff_of_nonpos n le_rfl]
      have hsub_gt : ∀ y ∈ Ioc 0 π, Papers.arxiv_2301_12909.heatSubordOp ν lam K g t y =
          Papers.arxiv_2301_12909.heatSubordOp ν lam K g_t t y := fun y _ ↦ by
        by_cases hν : ν = 1 / 2
        · subst hν; rw [heatSubordOp_half, heatSubordOp_half]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ congrArg (K τ * ·)
            (setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ congrArg _ ?_)
          dsimp [g_t]
          rcases lt_or_eq_of_le hτ.2 with hlt | rfl
          · exact (ite_eq_left ⟨⟨sub_pos.mpr hlt, (sub_lt_self t hτ.1).le⟩, hη⟩).symm
          · rw [sub_self, hg.zero_of_nonpos 0 le_rfl η, ite_eq_right (fun h ↦ lt_irrefl 0 h.1.1)]
        · rw [heatSubordOp_of_ne_half hν, heatSubordOp_of_ne_half hν]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ hτ₁ ↦
            setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ congrArg _
              (setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ congrArg _ ?_)
          dsimp [g_t]
          rcases lt_or_eq_of_le hτ₁.2 with hlt | rfl
          · exact (ite_eq_left ⟨⟨sub_pos.mpr hlt, (sub_lt_self t hτ₁.1).le⟩, hη⟩).symm
          · rw [sub_self, hg.zero_of_nonpos 0 le_rfl η, ite_eq_right (fun h ↦ lt_irrefl 0 h.1.1)]
      have hcc_eq : TauCeti.causalConv K_eff (sineCoeff g n) t =
          ∫ u in Ioc 0 t, K_eff u * sineCoeff g_t n (t - u) := by
        rw [TauCeti.causalConv_comm_real, TauCeti.causalConv_def,
          intervalIntegral.integral_of_le ht.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          rw [smul_eq_mul, mul_comm, hsc_gt u hu]
      rw [sineCoeff_def, setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [hsub_gt y hy], hcc_eq]
      by_cases hν : ν = 1 / 2
      · have hν_eq := hν; subst hν
        let G : ℝ × ℝ → ℝ := fun p ↦
          K p.2 * heatSpatial lam g_t (t - p.2) p.1 p.2 * Real.sin (((n + 1 : ℕ) : ℝ) * p.1)
        have hG_meas : AEStronglyMeasurable G
            ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 t))) :=
          (((hK_meas.comp measurable_snd).mul
            ((stronglyMeasurable_heatSpatial hlam hgt_sub.meas).measurable.comp
              ((((measurable_const (a := t)).sub measurable_snd).prodMk measurable_fst).prodMk
                measurable_snd))).mul
            (Continuous.measurable (by fun_prop))).aestronglyMeasurable
        have hG_int : Integrable G
            ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 t))) := by
          have hm_ne : volume (Ioc 0 π ×ˢ Ioc 0 t) ≠ ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hG_meas ⊢
          refine (integrableOn_const (C := M_K * M_g) (hs := hm_ne)).mono' hG_meas
            (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ ↦ ?_)
          simp only [Real.norm_eq_abs, G, abs_mul]
          calc |K p.2| * |heatSpatial lam g_t (t - p.2) p.1 p.2| *
                |Real.sin (((n + 1 : ℕ) : ℝ) * p.1)|
              ≤ M_K * M_g * 1 := mul_le_mul (mul_le_mul (hK_bd p.2)
                (abs_heatSpatial_le hlam hMg_nn _ hgt_sub.meas (fun η _ ↦ hgt_bd _ η) p.1 p.2)
                (abs_nonneg _) hMK) (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg hMK hMg_nn)
            _ = M_K * M_g := mul_one _
        have hl : (∫ y in Ioc 0 π,
              Papers.arxiv_2301_12909.heatSubordOp (1 / 2) lam K g_t t y *
                Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
            ∫ y in Ioc 0 π, ∫ τ in Ioc 0 t, G (y, τ) :=
          setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
            rw [heatSubordOp_half_eq_hs, ← integral_mul_const]
        rw [hl, integral_integral_swap hG_int, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        have hp : (2 / π) * (∫ y in Ioc 0 π, G (y, τ)) =
            K τ * ((2 / π) * ∫ y in Ioc 0 π,
              heatSpatial lam g_t (t - τ) y τ * Real.sin (((n + 1 : ℕ) : ℝ) * y)) := by
          dsimp [G]; simp_rw [mul_assoc (K τ), integral_const_mul]; ring
        rw [hp, sineCoeff_heatSpatial hlam hτ.1 hgt_sub (t - τ) n]
        dsimp [K_eff]; rw [ite_eq_left rfl]; ring
      · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
        let H_in : ℝ × ℝ → ℝ := fun p ↦ ∫ τ in Ioi 0,
          stableSubDensity (4 * ν) τ p.2 * K τ * heatSpatial lam g_t (t - p.2) p.1 τ
        have hHin_meas : Measurable H_in := by
          have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦
              stableSubDensity (4 * ν) q.2 q.1.2 * K q.2 *
                heatSpatial lam g_t (t - q.1.2) q.1.1 q.2 :=
            (((measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
              (hK_meas.comp measurable_snd)).mul
              ((stronglyMeasurable_heatSpatial hlam hgt_sub.meas).measurable.comp
                ((((measurable_const (a := t)).sub (measurable_snd.comp measurable_fst)).prodMk
                  (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
          exact (hm.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ioi 0))).measurable
        let G : ℝ × ℝ → ℝ := fun p ↦ H_in p * Real.sin (((n + 1 : ℕ) : ℝ) * p.1)
        have hG_m : Measurable G := hHin_meas.mul
          (Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Real.sin (((n + 1 : ℕ) : ℝ) * p.1)))
        have hG_int : Integrable G
            ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioc 0 t))) := by
          rw [integrable_prod_iff hG_m.aestronglyMeasurable]
          have hdom : IntegrableOn
              (fun τ₁ ↦ (M_g * M_K * stableSubDensityParamConst ν) * τ₁ ^ (2 * ν - 1))
              (Ioc 0 t) volume :=
            (integrableOn_rpow_sub_one_Ioc (by linarith : 0 < 2 * ν) ht.le).const_mul
              (M_g * M_K * stableSubDensityParamConst ν)
          refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ hdom.mono'
            (hG_m.comp ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_), ?_⟩
          · have hle := (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 hMg_nn hK_meas
              measurable_const (fun _ ↦ ⟨hMK, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - τ₁)
              hgt_sub.meas (fun η _ ↦ hgt_bd _ η) y).2
            rw [integral_mul_const, (integrableOn_stableSubDensity_param hν₀ hν_lt hτ₁.1).2] at hle
            simp only [Real.norm_eq_abs, G, H_in, abs_mul]
            exact ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
              hle).trans_eq (by ring)
          · refine (integrableOn_const (C := ∫ τ₁ in Ioc 0 t,
                (M_g * M_K * stableSubDensityParamConst ν) * τ₁ ^ (2 * ν - 1))
              (hs := measure_Ioc_lt_top.ne)).mono'
              (hG_m.norm.stronglyMeasurable.integral_prod_right'
                (ν := volume.restrict (Ioc 0 t))).aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_)
            have hnn : 0 ≤ ∫ τ₁ in Ioc 0 t, ‖G (y, τ₁)‖ :=
              setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
            rw [Real.norm_of_nonneg hnn]
            refine setIntegral_mono_on ?_ hdom measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_
            · refine (show IntegrableOn (fun u ↦ G (y, u)) (Ioc 0 t) volume from hdom.mono'
                (hG_m.comp ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)).norm
              have hle := (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hu.1 hMg_nn hK_meas
                measurable_const (fun _ ↦ ⟨hMK, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - u)
                hgt_sub.meas (fun η _ ↦ hgt_bd _ η) y).2
              rw [integral_mul_const,
                (integrableOn_stableSubDensity_param hν₀ hν_lt hu.1).2] at hle
              simp only [Real.norm_eq_abs, G, H_in, abs_mul]
              exact ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
                hle).trans_eq (by ring)
            · have hle := (heatSubord_tau_integrable_and_le hν₀ hν_lt hlam hτ₁.1 hMg_nn hK_meas
                measurable_const (fun _ ↦ ⟨hMK, le_rfl⟩) (fun τ _ ↦ hK_bd τ) (t - τ₁)
                hgt_sub.meas (fun η _ ↦ hgt_bd _ η) y).2
              rw [integral_mul_const,
                (integrableOn_stableSubDensity_param hν₀ hν_lt hτ₁.1).2] at hle
              simp only [Real.norm_eq_abs, G, H_in, abs_mul]
              exact ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
                hle).trans_eq (by ring)
        have hl : (∫ y in Ioc 0 π,
              Papers.arxiv_2301_12909.heatSubordOp ν lam K g_t t y *
                Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
            ∫ y in Ioc 0 π, ∫ τ₁ in Ioc 0 t, G (y, τ₁) :=
          setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
            rw [heatSubordOp_ne_half_eq_hs hν, ← integral_mul_const]
        rw [hl, integral_integral_swap hG_int, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ₁ hτ₁ ↦ ?_
        let Q : ℝ × ℝ → ℝ := fun q ↦
          stableSubDensity (4 * ν) q.2 τ₁ * K q.2 *
            heatSpatial lam g_t (t - τ₁) q.1 q.2 * Real.sin (((n + 1 : ℕ) : ℝ) * q.1)
        have hQ_m : Measurable Q :=
          ((((measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
            (measurable_snd.prodMk (measurable_const (a := τ₁)))).mul
            (hK_meas.comp measurable_snd)).mul
            ((stronglyMeasurable_heatSpatial hlam hgt_sub.meas).measurable.comp
              (((measurable_const (a := t - τ₁)).prodMk measurable_fst).prodMk
                measurable_snd))).mul
            (Continuous.measurable (by fun_prop : Continuous fun q : ℝ × ℝ ↦
              Real.sin (((n + 1 : ℕ) : ℝ) * q.1)))
        have hQ_meas : AEStronglyMeasurable Q
            ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioi 0))) :=
          hQ_m.aestronglyMeasurable
        have hQ_int : Integrable Q
            ((volume.restrict (Ioc 0 π)).prod (volume.restrict (Ioi 0))) := by
          rw [integrable_prod_iff hQ_meas]
          have hsd_int : IntegrableOn
              (fun τ ↦ (M_K * M_g) * stableSubDensity (4 * ν) τ τ₁) (Ioi 0) volume :=
            (integrableOn_stableSubDensity_param hν₀ hν_lt hτ₁.1).1.const_mul (M_K * M_g)
          refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ hsd_int.mono'
            (hQ_m.comp ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_), ?_⟩
          · simp only [Real.norm_eq_abs, Q, abs_mul, abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
            calc stableSubDensity (4 * ν) τ τ₁ * |K τ| *
                  |heatSpatial lam g_t (t - τ₁) y τ| * |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
                ≤ stableSubDensity (4 * ν) τ τ₁ * M_K * M_g * 1 :=
                  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd τ)
                    (stableSubDensity_nonneg _ _ _))
                    (abs_heatSpatial_le hlam hMg_nn _ hgt_sub.meas (fun η _ ↦ hgt_bd _ η) y τ)
                    (abs_nonneg _) (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK))
                    (Real.abs_sin_le_one _) (abs_nonneg _)
                    (mul_nonneg (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK) hMg_nn)
              _ = M_K * M_g * stableSubDensity (4 * ν) τ τ₁ := by ring
          · refine (integrableOn_const
              (C := ∫ τ in Ioi 0, (M_K * M_g) * stableSubDensity (4 * ν) τ τ₁)
              (hs := measure_Ioc_lt_top.ne)).mono'
              (hQ_meas.norm.integral_prod_right')
              (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_)
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)]
            refine setIntegral_mono_on ?_ hsd_int measurableSet_Ioi fun τ _ ↦ ?_
            · refine (show IntegrableOn (fun u ↦ Q (y, u)) (Ioi 0) volume from hsd_int.mono'
                (hQ_m.comp ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)).norm
              simp only [Real.norm_eq_abs, Q, abs_mul,
                abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
              calc stableSubDensity (4 * ν) u τ₁ * |K u| *
                    |heatSpatial lam g_t (t - τ₁) y u| * |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
                  ≤ stableSubDensity (4 * ν) u τ₁ * M_K * M_g * 1 :=
                    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd u)
                      (stableSubDensity_nonneg _ _ _))
                      (abs_heatSpatial_le hlam hMg_nn _ hgt_sub.meas
                        (fun η _ ↦ hgt_bd _ η) y u)
                      (abs_nonneg _) (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK))
                      (Real.abs_sin_le_one _) (abs_nonneg _)
                      (mul_nonneg (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK) hMg_nn)
                _ = M_K * M_g * stableSubDensity (4 * ν) u τ₁ := by ring
            · simp only [Real.norm_eq_abs, Q, abs_mul,
                abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
              calc stableSubDensity (4 * ν) τ τ₁ * |K τ| *
                    |heatSpatial lam g_t (t - τ₁) y τ| * |Real.sin (((n + 1 : ℕ) : ℝ) * y)|
                  ≤ stableSubDensity (4 * ν) τ τ₁ * M_K * M_g * 1 :=
                    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hK_bd τ)
                      (stableSubDensity_nonneg _ _ _))
                      (abs_heatSpatial_le hlam hMg_nn _ hgt_sub.meas (fun η _ ↦ hgt_bd _ η) y τ)
                      (abs_nonneg _) (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK))
                      (Real.abs_sin_le_one _) (abs_nonneg _)
                      (mul_nonneg (mul_nonneg (stableSubDensity_nonneg _ _ _) hMK) hMg_nn)
                _ = M_K * M_g * stableSubDensity (4 * ν) τ τ₁ := by ring
        have hp1 : (∫ y in Ioc 0 π, G (y, τ₁)) = ∫ y in Ioc 0 π, ∫ τ in Ioi 0, Q (y, τ) :=
          setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
            dsimp [G, H_in, Q]; rw [← integral_mul_const]
        rw [hp1, integral_integral_swap hQ_int, ← integral_const_mul]
        have hp2 : (∫ τ in Ioi 0, (2 / π) * ∫ y in Ioc 0 π, Q (y, τ)) =
            (∫ τ in Ioi 0, stableSubDensity (4 * ν) τ τ₁ * (K τ * Real.exp (-μn * τ))) *
              sineCoeff g_t n (t - τ₁) := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
          have hpull : (2 / π) * (∫ y in Ioc 0 π, Q (y, τ)) =
              (stableSubDensity (4 * ν) τ τ₁ * K τ) *
                ((2 / π) * ∫ y in Ioc 0 π,
                  heatSpatial lam g_t (t - τ₁) y τ * Real.sin (((n + 1 : ℕ) : ℝ) * y)) := by
            dsimp [Q]; simp_rw [mul_assoc (stableSubDensity (4 * ν) τ τ₁ * K τ),
              integral_const_mul]; ring
          rw [hpull, sineCoeff_heatSpatial hlam hτ hgt_sub (t - τ₁) n]; ring
        rw [hp2]; dsimp [K_eff]; rw [ite_eq_right hν, ite_eq_left hτ₁.1]
  have hKeff_lap : IntegrableOn (fun u ↦ Real.exp (-(s * u)) * K_eff u) (Ioi 0) volume ∧
      realLaplace K_eff s = realLaplace K (s ^ (2 * ν) + μn) := by
    by_cases hν : ν = 1 / 2
    · subst hν
      have h1 : s ^ (2 * (1 / 2 : ℝ)) = s := by norm_num
      have heq : EqOn (fun u ↦ Real.exp (-(s * u)) * K_eff u)
          (fun u ↦ Real.exp (-((s + μn) * u)) * K u) (Ioi 0) := fun u _ ↦ by
        dsimp [K_eff]; rw [ite_eq_left rfl, mul_left_comm, ← Real.exp_add, mul_comm (K u)]
        congr 2; ring
      refine ⟨(hK_lap (s + μn) (by positivity)).congr_fun heq.symm measurableSet_Ioi, ?_⟩
      rw [h1, realLaplace_def, realLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have h2 := heq hu; simpa only [neg_mul] using h2
    · have hν_lt : ν < 1 / 2 := lt_of_le_of_ne hν₁ hν
      have hton := tonelli_laplace_stableSubDensity_param hν₀ hν_lt hs
        (K := fun τ ↦ K τ * Real.exp (-μn * τ))
        (hK_meas.mul (Continuous.measurable
          (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-μn * τ)))) (M := M_K) fun τ hτ ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ]))).trans (hK_bd τ)
      have heq : ∀ u ∈ Ioi (0 : ℝ), K_eff u =
          ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ u * (K τ * Real.exp (-μn * τ)) :=
        fun u hu ↦ by dsimp [K_eff]; rw [ite_eq_right hν, ite_eq_left (mem_Ioi.mp hu)]
      refine ⟨hton.1.congr_fun (fun u hu ↦ by dsimp only; rw [← heq u hu]) measurableSet_Ioi, ?_⟩
      rw [realLaplace_def, show (∫ u in Ioi 0, Real.exp (-s * u) * K_eff u) =
        ∫ u in Ioi 0, Real.exp (-(s * u)) *
          ∫ τ in Ioi 0, stableSubDensity (4 * ν) τ u * (K τ * Real.exp (-μn * τ)) from
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [heq u hu, neg_mul],
        hton.2, realLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        rw [← mul_assoc, mul_right_comm _ (K τ), ← Real.exp_add]; congr 2; ring
  rw [hconv_eq, (realLaplace_causalConv_of_causal hKeff_zero hKeff_lap.1
    (fun u hu ↦ hg.sineCoeff_of_nonpos n hu) (hg.integrableOn_exp_neg_mul_sineCoeff hs n)).2,
    hKeff_lap.2]

end LaplaceSineUniqueness

/-! ### 3. 2D Operator Algebra `IsStrip2DOp` and Shifted Transfer Operators -/

section Strip2DOpAlgebra

/-- Compositional specification for a causal 2D strip operator `Op` with 1D profile kernel `K_eq`
and `L^∞((0, T] × (0, π])` operator norm bound `B_fn T`. -/
structure IsStrip2DOp (ν lam : ℝ) (Op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (K_eq : ℝ → ℝ) (B_fn : ℝ → ℝ) : Prop where
  ker_zero : ∀ τ ≤ 0, K_eq τ = 0
  ker_lap_int : ∀ u > 0, IntegrableOn (fun τ ↦ Real.exp (-(u * τ)) * K_eq τ) (Ioi 0) volume
  bound_nonneg : ∀ {T : ℝ}, 0 < T → 0 ≤ B_fn T
  memLp_bound : ∀ {T : ℝ} {g : ℝ → ℝ → ℝ}, 0 < T →
    MemLp (Function.uncurry g) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) →
    MemLp (Function.uncurry (Op g)) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) ∧
      linftyStripNorm T (Op g) ≤ B_fn T * linftyStripNorm T g
  congr_ae : ∀ {T : ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}, 0 < T →
    MemLp (Function.uncurry g₁) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) →
    MemLp (Function.uncurry g₂) ⊤ (volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)) →
    Function.uncurry g₁ =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry g₂ →
    Function.uncurry (Op g₁) =ᵐ[volume.restrict (Ioc 0 T ×ˢ Ioc 0 π)] Function.uncurry (Op g₂)
  subexp : ∀ {g : ℝ → ℝ → ℝ}, IsSubexpStrip g → IsSubexpStrip (Op g)
  laplace_eq : ∀ {g : ℝ → ℝ → ℝ} {s : ℝ}, IsSubexpStrip g → 0 < s → ∀ n : ℕ,
    realLaplace (sineCoeff (Op g) n) s =
      realLaplace K_eq (s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2) *
        realLaplace (sineCoeff g n) s

lemma isStrip2DOp_zero (ν lam : ℝ) :
    IsStrip2DOp ν lam (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ ↦ le_rfl,
    fun _ _ ↦ ⟨MemLp.zero, by
      rw [zero_mul]
      exact (linftyStripNorm_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by simp)).trans le_rfl⟩,
    fun _ _ _ _ ↦ Filter.EventuallyEq.rfl, fun _ ↦ isSubexpStrip_zero,
    fun _ _ n ↦ by
      have hz : sineCoeff (fun _ _ : ℝ ↦ (0 : ℝ)) n = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [sineCoeff_def]
      simp [hz, realLaplace_def]⟩

lemma IsStrip2DOp.mono_bound {ν lam : ℝ} {Op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {K_eq B₁ B₂ : ℝ → ℝ} (h : IsStrip2DOp ν lam Op K_eq B₁)
    (hle : ∀ {T : ℝ}, 0 < T → B₁ T ≤ B₂ T) :
    IsStrip2DOp ν lam Op K_eq B₂ :=
  ⟨h.ker_zero, h.ker_lap_int, fun hT ↦ (h.bound_nonneg hT).trans (hle hT),
    fun hT hg ↦ ⟨(h.memLp_bound hT hg).1,
      (h.memLp_bound hT hg).2.trans
        (mul_le_mul_of_nonneg_right (hle hT) (linftyStripNorm_nonneg _ _))⟩,
    h.congr_ae, h.subexp, h.laplace_eq⟩

lemma IsStrip2DOp.const_mul {ν lam : ℝ} {Op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {K_eq B_fn : ℝ → ℝ} (c : ℝ) (h : IsStrip2DOp ν lam Op K_eq B_fn) :
    IsStrip2DOp ν lam (fun g t y ↦ c * Op g t y) (fun τ ↦ c * K_eq τ) (fun T ↦ |c| * B_fn T) :=
  ⟨fun τ hτ ↦ by rw [h.ker_zero τ hτ, mul_zero],
    fun u hu ↦ by
      have hc : IntegrableOn (fun τ ↦ c * (Real.exp (-(u * τ)) * K_eq τ)) (Ioi 0) volume :=
        (h.ker_lap_int u hu).const_mul c
      exact hc.congr_fun (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi,
    fun hT ↦ mul_nonneg (abs_nonneg c) (h.bound_nonneg hT),
    fun {T} {g} hT hg ↦ ⟨by
      have heq : Function.uncurry (fun t y ↦ c * Op g t y) = c • Function.uncurry (Op g) := rfl
      rw [heq]; exact (h.memLp_bound hT hg).1.const_smul c,
      by rw [linftyStripNorm_const_mul, mul_assoc]
         exact mul_le_mul_of_nonneg_left (h.memLp_bound hT hg).2 (abs_nonneg c)⟩,
    fun hT hg₁ hg₂ hae ↦ (h.congr_ae hT hg₁ hg₂ hae).mono fun p hp ↦
      congrArg (c * ·) hp,
    fun hg ↦ (h.subexp hg).const_mul c,
    fun {g} {s} hg hs n ↦ by
      have hsc : sineCoeff (fun t y ↦ c * Op g t y) n = fun t ↦ c * sineCoeff (Op g) n t :=
        funext fun t ↦ by
          rw [sineCoeff_def, sineCoeff_def, show (fun y ↦ c * Op g t y *
            Real.sin (((n + 1 : ℕ) : ℝ) * y)) =
            fun y ↦ c * (Op g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y)) from
            funext fun _ ↦ by ring, integral_const_mul]; ring
      have hlap_c : ∀ (f : ℝ → ℝ) (u : ℝ),
          realLaplace (fun t ↦ c * f t) u = c * realLaplace f u := fun f u ↦ by
        rw [realLaplace_def, realLaplace_def, show (fun t ↦ Real.exp (-u * t) * (c * f t)) =
          fun t ↦ c * (Real.exp (-u * t) * f t) from funext fun _ ↦ by ring, integral_const_mul]
      rw [hsc, hlap_c, hlap_c, h.laplace_eq hg hs n]; ring⟩

lemma IsStrip2DOp.add {ν lam : ℝ} (hlam : 0 < lam)
    {Op₁ Op₂ : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {K₁ K₂ B₁ B₂ : ℝ → ℝ}
    (h₁ : IsStrip2DOp ν lam Op₁ K₁ B₁) (h₂ : IsStrip2DOp ν lam Op₂ K₂ B₂) :
    IsStrip2DOp ν lam (fun g t y ↦ Op₁ g t y + Op₂ g t y)
      (fun τ ↦ K₁ τ + K₂ τ) (fun T ↦ B₁ T + B₂ T) :=
  ⟨fun τ hτ ↦ by rw [h₁.ker_zero τ hτ, h₂.ker_zero τ hτ, add_zero],
    fun u hu ↦ by
      have ha : IntegrableOn
          (fun τ ↦ Real.exp (-(u * τ)) * K₁ τ + Real.exp (-(u * τ)) * K₂ τ) (Ioi 0) volume :=
        (h₁.ker_lap_int u hu).add (h₂.ker_lap_int u hu)
      exact ha.congr_fun (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi,
    fun hT ↦ add_nonneg (h₁.bound_nonneg hT) (h₂.bound_nonneg hT),
    fun {T} {g} hT hg ↦ ⟨by
      have heq : Function.uncurry (fun t y ↦ Op₁ g t y + Op₂ g t y) =
          Function.uncurry (Op₁ g) + Function.uncurry (Op₂ g) := rfl
      rw [heq]; exact (h₁.memLp_bound hT hg).1.add (h₂.memLp_bound hT hg).1,
      (linftyStripNorm_add_le (h₁.memLp_bound hT hg).1 (h₂.memLp_bound hT hg).1).trans
        ((add_le_add (h₁.memLp_bound hT hg).2 (h₂.memLp_bound hT hg).2).trans_eq
          (add_mul _ _ _).symm)⟩,
    fun hT hg₁ hg₂ hae ↦ (h₁.congr_ae hT hg₁ hg₂ hae).add (h₂.congr_ae hT hg₁ hg₂ hae),
    fun hg ↦ (h₁.subexp hg).add (h₂.subexp hg),
    fun {g} {s} hg hs n ↦ by
      let u := s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2
      have hu : 0 < u := by positivity
      have hsc : sineCoeff (fun t y ↦ Op₁ g t y + Op₂ g t y) n =
          fun t ↦ sineCoeff (Op₁ g) n t + sineCoeff (Op₂ g) n t := funext fun t ↦ by
        have hsin_c : Continuous fun y : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * y) := by fun_prop
        have hi₁ : IntegrableOn (fun y ↦ Op₁ g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y))
            (Ioc 0 π) volume :=
          ((h₁.subexp hg).integrableOn_slice t).norm.mono'
            (((h₁.subexp hg).integrableOn_slice t).aestronglyMeasurable.mul
              hsin_c.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        have hi₂ : IntegrableOn (fun y ↦ Op₂ g t y * Real.sin (((n + 1 : ℕ) : ℝ) * y))
            (Ioc 0 π) volume :=
          ((h₂.subexp hg).integrableOn_slice t).norm.mono'
            (((h₂.subexp hg).integrableOn_slice t).aestronglyMeasurable.mul
              hsin_c.aestronglyMeasurable)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        rw [sineCoeff_def, sineCoeff_def, sineCoeff_def, ← mul_add, ← integral_add hi₁ hi₂]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      have hsc_int₁ : IntegrableOn (fun t ↦ Real.exp (-s * t) * sineCoeff (Op₁ g) n t)
          (Ioi 0) volume :=
        ((h₁.subexp hg).integrableOn_exp_neg_mul_sineCoeff hs n).congr_fun
          (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
      have hsc_int₂ : IntegrableOn (fun t ↦ Real.exp (-s * t) * sineCoeff (Op₂ g) n t)
          (Ioi 0) volume :=
        ((h₂.subexp hg).integrableOn_exp_neg_mul_sineCoeff hs n).congr_fun
          (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
      have hK_int₁ : IntegrableOn (fun τ ↦ Real.exp (-u * τ) * K₁ τ) (Ioi 0) volume :=
        (h₁.ker_lap_int u hu).congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
      have hK_int₂ : IntegrableOn (fun τ ↦ Real.exp (-u * τ) * K₂ τ) (Ioi 0) volume :=
        (h₂.ker_lap_int u hu).congr_fun (fun _ _ ↦ by dsimp only; rw [← neg_mul]) measurableSet_Ioi
      have hlap_sc : realLaplace (fun t ↦ sineCoeff (Op₁ g) n t + sineCoeff (Op₂ g) n t) s =
          realLaplace (sineCoeff (Op₁ g) n) s + realLaplace (sineCoeff (Op₂ g) n) s := by
        rw [realLaplace_def, show (fun t ↦ Real.exp (-s * t) *
          (sineCoeff (Op₁ g) n t + sineCoeff (Op₂ g) n t)) =
          fun t ↦ Real.exp (-s * t) * sineCoeff (Op₁ g) n t +
            Real.exp (-s * t) * sineCoeff (Op₂ g) n t from funext fun _ ↦ mul_add _ _ _,
          integral_add hsc_int₁ hsc_int₂, ← realLaplace_def, ← realLaplace_def]
      have hlap_K : realLaplace (fun τ ↦ K₁ τ + K₂ τ) u = realLaplace K₁ u + realLaplace K₂ u := by
        rw [realLaplace_def, show (fun τ ↦ Real.exp (-u * τ) * (K₁ τ + K₂ τ)) =
          fun τ ↦ Real.exp (-u * τ) * K₁ τ + Real.exp (-u * τ) * K₂ τ from
          funext fun _ ↦ mul_add _ _ _, integral_add hK_int₁ hK_int₂, ← realLaplace_def,
          ← realLaplace_def]
      rw [hsc, hlap_sc, h₁.laplace_eq hg hs n, h₂.laplace_eq hg hs n]
      dsimp only [u] at hlap_K; rw [hlap_K]; ring⟩

lemma IsStrip2DOp.sub {ν lam : ℝ} (hlam : 0 < lam)
    {Op₁ Op₂ : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {K₁ K₂ B₁ B₂ : ℝ → ℝ}
    (h₁ : IsStrip2DOp ν lam Op₁ K₁ B₁) (h₂ : IsStrip2DOp ν lam Op₂ K₂ B₂) :
    IsStrip2DOp ν lam (fun g t y ↦ Op₁ g t y - Op₂ g t y)
      (fun τ ↦ K₁ τ - K₂ τ) (fun T ↦ B₁ T + B₂ T) := by
  have hcomb := (h₁.add hlam (h₂.const_mul (-1))).mono_bound fun {T} _ ↦ by
    rw [abs_neg, abs_one, one_mul]
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hcomb

lemma IsStrip2DOp.comp {ν lam : ℝ} (_hlam : 0 < lam)
    {Op₁ Op₂ : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {K₁ K₂ B₁ B₂ : ℝ → ℝ}
    (h₁ : IsStrip2DOp ν lam Op₁ K₁ B₁) (h₂ : IsStrip2DOp ν lam Op₂ K₂ B₂) :
    IsStrip2DOp ν lam (fun g ↦ Op₁ (Op₂ g)) (TauCeti.causalConv K₁ K₂)
      (fun T ↦ B₁ T * B₂ T) :=
  ⟨fun _ hτ ↦ causalConv_of_nonpos h₂.ker_zero hτ,
    fun u hu ↦ (realLaplace_causalConv_of_causal h₁.ker_zero (h₁.ker_lap_int u hu)
      h₂.ker_zero (h₂.ker_lap_int u hu)).1,
    fun hT ↦ mul_nonneg (h₁.bound_nonneg hT) (h₂.bound_nonneg hT),
    fun hT hg ↦ by
      have hm₂ := h₂.memLp_bound hT hg
      have hm₁ := h₁.memLp_bound hT hm₂.1
      exact ⟨hm₁.1, hm₁.2.trans ((mul_le_mul_of_nonneg_left hm₂.2 (h₁.bound_nonneg hT)).trans_eq
        (mul_assoc _ _ _).symm)⟩,
    fun hT hg₁ hg₂ hae ↦ h₁.congr_ae hT (h₂.memLp_bound hT hg₁).1
      (h₂.memLp_bound hT hg₂).1 (h₂.congr_ae hT hg₁ hg₂ hae),
    fun hg ↦ h₁.subexp (h₂.subexp hg),
    fun {g} {s} hg hs n ↦ by
      have hu : 0 < s ^ (2 * ν) + lam * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [h₁.laplace_eq (h₂.subexp hg) hs n, h₂.laplace_eq hg hs n,
        (realLaplace_causalConv_of_causal h₁.ker_zero (h₁.ker_lap_int _ hu)
          h₂.ker_zero (h₂.ker_lap_int _ hu)).2, mul_assoc]⟩

lemma isStrip2DOp_stretchedExpGeom {ν lam a b σ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) (hσ : |σ| ≤ 1) :
    IsStrip2DOp ν lam (heatGKernelOp ν lam a (2 * b) σ)
      (stretchedExpGeomKernel (1 / 2) a (2 * b) σ)
      (fun T ↦ (1 + fracLT ν T / (2 * b)) *
        Real.exp (-fracLambda ν * (a / T ^ ν) ^ (1 / (1 - ν)))) := by
  have hop_eq : heatGKernelOp ν lam a (2 * b) σ =
      heatSubordOp ν lam (stretchedExpGeomKernel (1 / 2) a (2 * b) σ) :=
    funext fun g ↦ funext₂ fun t y ↦ heatGKernelOp_def ν lam a (2 * b) σ g t y
  have h2b : 0 < 2 * b := by positivity
  obtain ⟨M, _, hM⟩ :=
    stretchedExpGeomKernel_bounded (α := 1 / 2) (by norm_num) (by norm_num) ha h2b hσ
  have hKc :=
    continuous_stretchedExpGeomKernel (α := 1 / 2) (by norm_num) (by norm_num) ha h2b hσ
  have hzero : ∀ τ ≤ 0, stretchedExpGeomKernel (1 / 2) a (2 * b) σ τ = 0 :=
    fun _ hτ ↦ stretchedExpGeomKernel_of_nonpos (by norm_num) (by norm_num) hτ
  have hlap_int : ∀ u > 0, IntegrableOn
      (fun τ ↦ Real.exp (-(u * τ)) * stretchedExpGeomKernel (1 / 2) a (2 * b) σ τ)
      (Ioi 0) volume :=
    fun _ hu ↦ integrableOn_exp_neg_mul_stretchedExpGeomKernel (by norm_num) (by norm_num)
      ha h2b hσ hu
  refine ⟨hzero, hlap_int, fun hT ↦ mul_nonneg (add_nonneg zero_le_one
      (div_nonneg (fracLT_nonneg hν₀ (by linarith) hT.le) h2b.le)) (Real.exp_pos _).le,
    fun hT hg ↦ ⟨hop_eq ▸ memLp_heatSubordOp hν₀ hν₁ hlam hT hKc.measurable hM hg,
      lemma_3_general hν₀ hν₁ hlam ha h2b hσ hT hg⟩,
    fun _ _ _ hae ↦ by
      rw [hop_eq]
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
        heatSubordOp_congr_ae ν lam _ hae hp.1 p.2,
    fun hg ↦ hop_eq ▸ hg.heatSubordOp hν₀ hν₁ hlam hKc.measurable hM,
    fun hg hs n ↦ by
      rw [hop_eq]
      exact realLaplace_sineCoeff_heatSubordOp hν₀ hν₁ hlam hs hKc.measurable hM
        hzero hlap_int hg n⟩

lemma isStrip2DOp_heatExpOp {ν lam l : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 2)
    (hlam : 0 < lam) (hl : 0 < l) :
    IsStrip2DOp ν lam (heatExpOp ν lam l) (stableSubDensity 1 l)
      (fun T ↦ Real.exp (-fracLambda ν * (l / T ^ ν) ^ (1 / (1 - ν)))) := by
  have hop_eq : heatExpOp ν lam l = heatSubordOp ν lam (stableSubDensity 1 l) :=
    funext fun g ↦ funext₂ fun t y ↦ heatExpOp_def ν lam l g t y
  obtain ⟨M, _, hM⟩ := stableSubDensity_bounded one_pos (by norm_num) hl
  have hzero : ∀ τ ≤ 0, stableSubDensity 1 l τ = 0 :=
    fun _ hτ ↦ stableSubDensity_of_nonpos_right one_pos (by norm_num) l hτ
  have hlap_int : ∀ u > 0, IntegrableOn
      (fun τ ↦ Real.exp (-(u * τ)) * stableSubDensity 1 l τ) (Ioi 0) volume := fun u hu ↦
    (integrableOn_stableSubDensity 1 l).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (measurable_stableSubDensity 1 l).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
        have hnn := stableSubDensity_nonneg 1 l τ
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
        exact mul_le_of_le_one_left hnn
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le (mem_Ioi.mp hτ).le))))
  refine ⟨hzero, hlap_int, fun _ ↦ (Real.exp_pos _).le,
    fun hT hg ↦ ⟨hop_eq ▸
      memLp_heatSubordOp hν₀ hν₁ hlam hT (measurable_stableSubDensity 1 l) hM hg,
      heatExpOp_le hν₀ hν₁ hlam hl hT hg⟩,
    fun _ _ _ hae ↦ by
      rw [hop_eq]
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
        heatSubordOp_congr_ae ν lam _ hae hp.1 p.2,
    fun hg ↦ hop_eq ▸ hg.heatSubordOp hν₀ hν₁ hlam (measurable_stableSubDensity 1 l) hM,
    fun hg hs n ↦ by
      rw [hop_eq]
      exact realLaplace_sineCoeff_heatSubordOp hν₀ hν₁ hlam hs
        (measurable_stableSubDensity 1 l) hM hzero hlap_int hg n⟩

end Strip2DOpAlgebra

end Papers.arxiv_2301_12909

end
