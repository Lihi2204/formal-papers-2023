module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Papers.arxiv_2303_12522.WeakLimitLift
public import Papers.arxiv_2303_12522.WeakMomentum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Weak / Strong-Regularity Solution Existence (`arXiv:2303.12522`)

This module formalizes Section 4.2, Theorem 4.4 (Eqs. (26), (32)) and
Remark 4.5 of Bies and Cieślak (`arXiv:2303.12522`), constructing a global-in-time solution
`IsWeakSolution1D` from any subsequence extracted by `exists_weak_compactness_subseq_of_approx`
and deriving uniform Sobolev and `L^\infty` bounds for arbitrary weak solutions.

## Main declarations

* `Papers.«arxiv-2303.12522».weak_solution_of_compactness_limits_1d`: passes to the limit in the
  momentum and entropy equations on any subsequence from `exists_weak_compactness_subseq_of_approx`
  to obtain `IsWeakSolution1D`, uniform `[0, T]` norm bounds `≤ C`, and `θ =ᵐ θ_raw`.
* `Papers.«arxiv-2303.12522».exists_weak_solution_1d`: global-in-time existence of weak/strong
  solutions (Theorem 4.4, Eqs. (26), (32)).
* `Papers.«arxiv-2303.12522».weak_solution_uniform_sobolev_bounds`,
  `Papers.«arxiv-2303.12522».weak_solution_linfty_bounds`, and
  `Papers.«arxiv-2303.12522».exists_weak_solution_linfty_bounds_uniform`: pointwise-in-time
  Sobolev bounds and `L^\infty` exponential bounds on `u`, `u_t`, and `θ` for any
  `IsWeakSolution1D` (Remark 4.5).

## Source correspondence

* `main.tex`:
  * Section 4.2, Theorem 4.4 (Eqs. (26), (32)) and Remark 4.5.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_we (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo_wl {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma entropy_hlhs_lim {a b T : ℝ} (hab : a < b) (φ : ℕ → ℕ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hθn_cont : ∀ n, ContinuousOn (θ_n n) (Icc 0 T))
    (hθnt_mem : ∀ n, MemLp (θ_nt n) 2 (volume.restrict (Ioo 0 T)))
    {θ_raw θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hθ_grad_mem : MemLp (fun t ↦ W1p.gradient (θ t)) 2 (volume.restrict (Ioo 0 T)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ)))
    (hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw)
    {ψ : ℝ → ℝ} {vψ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hvψ_val : (W1p.value vψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ψ)
    (hvψ_grad' : (W1p.gradient vψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv ψ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        (⟪θ_nt (φ k) t, S.indicator (fun _ ↦ W1p.value vψ) t⟫_ℝ +
          ⟪W1p.gradient (θ_n (φ k) t), S.indicator (fun _ ↦ W1p.gradient vψ) t⟫_ℝ)) atTop
      (𝓝 (∫ t in Ioo 0 T, S.indicator (fun t ↦
        (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
          (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x)) t)) := by
  have := isFiniteMeasure_Ioo_we 0 T
  let gradL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradientL
  have h1 := hθt_ws (S.indicator (fun _ ↦ W1p.value vψ))
    (memLp_indicator_const_Ioo_wl S hS (W1p.value vψ))
  let g_adj : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := gradL.adjoint (W1p.gradient vψ)
  let ψ_g : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ S.indicator (fun _ ↦ g_adj) t
  have h_pt : ∀ (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : ℝ),
      ⟪w, ψ_g t⟫_ℝ = ⟪W1p.gradient w, S.indicator (fun _ ↦ W1p.gradient vψ) t⟫_ℝ := fun w t ↦ by
    dsimp only [ψ_g]
    by_cases ht : t ∈ S
    · have hl : S.indicator (fun _ ↦ g_adj) t = g_adj := Set.indicator_of_mem ht _
      have hr : S.indicator (fun _ ↦ W1p.gradient vψ) t = W1p.gradient vψ :=
        Set.indicator_of_mem ht _
      rw [hl, hr]; dsimp only [g_adj]
      rw [gradL.adjoint_inner_right w (W1p.gradient vψ), W1p.gradientL_apply]
    · have hl : S.indicator (fun _ ↦ g_adj) t = 0 := Set.indicator_of_notMem ht _
      have hr : S.indicator (fun _ ↦ W1p.gradient vψ) t = 0 := Set.indicator_of_notMem ht _
      rw [hl, hr, inner_zero_right, inner_zero_right]
  have h2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p.gradient (θ_n (φ k) t), S.indicator (fun _ ↦ W1p.gradient vψ) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ⟪W1p.gradient (θ t), S.indicator (fun _ ↦ W1p.gradient vψ) t⟫_ℝ)) := by
    refine (hθ_ws ψ_g (integrable_indicator_const_Ioo_wl S hS g_adj)).congr'
      (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
    · exact integral_congr_ae (.of_forall fun t ↦ h_pt (θ_n (φ k) t) t)
    · refine integral_congr_ae (hθ_ae.mono fun t ht ↦ ?_)
      dsimp only
      exact (congrArg (fun v ↦ ⟪v, ψ_g t⟫_ℝ) ht.symm).trans (h_pt (θ t) t)
  have hgrad_θ_k : ∀ k, MemLp (fun t ↦ W1p.gradient (θ_n (φ k) t)) 2
      (volume.restrict (Ioo 0 T)) := fun k ↦
    ((gradL.continuous.comp_continuousOn (hθn_cont (φ k))).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2).ae_eq
      (.of_forall fun _ ↦ W1p.gradientL_apply _)
  refine (h1.add h2).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · have hi1 := (hθnt_mem (φ k)).integrable_inner (𝕜 := ℝ)
      (memLp_indicator_const_Ioo_wl S hS (W1p.value vψ))
    have hi2 := (hgrad_θ_k k).integrable_inner (𝕜 := ℝ)
      (memLp_indicator_const_Ioo_wl S hS (W1p.gradient vψ))
    exact (integral_add hi1 hi2).symm
  · have hi1 := hθt_mem.integrable_inner (𝕜 := ℝ)
      (memLp_indicator_const_Ioo_wl S hS (W1p.value vψ))
    have hi2 := hθ_grad_mem.integrable_inner (𝕜 := ℝ)
      (memLp_indicator_const_Ioo_wl S hS (W1p.gradient vψ))
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases hts : t ∈ S
    · have h1s : S.indicator (fun _ ↦ W1p.value vψ) t = W1p.value vψ :=
        Set.indicator_of_mem hts _
      have h2s : S.indicator (fun _ ↦ W1p.gradient vψ) t = W1p.gradient vψ :=
        Set.indicator_of_mem hts _
      have h3s : S.indicator (fun t ↦ (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
          (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x)) t =
          (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
            (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x) :=
        Set.indicator_of_mem hts _
      rw [h1s, h2s, h3s, inner_lp_eq_intervalIntegral_wl hab.le,
        inner_lp_eq_intervalIntegral_wl hab.le]
      simp_rw [intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
      congr 1
      · exact integral_congr_ae (hvψ_val.mono fun x hx ↦ by dsimp only; rw [hx])
      · exact integral_congr_ae (hvψ_grad'.mono fun x hx ↦ by dsimp only; rw [hx])
    · have h1s : S.indicator (fun _ ↦ W1p.value vψ) t = 0 := Set.indicator_of_notMem hts _
      have h2s : S.indicator (fun _ ↦ W1p.gradient vψ) t = 0 := Set.indicator_of_notMem hts _
      have h3s : S.indicator (fun t ↦ (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
          (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x)) t = 0 :=
        Set.indicator_of_notMem hts _
      rw [h1s, h2s, h3s, inner_zero_right, inner_zero_right, add_zero]

private lemma entropy_hrhs_lim {a b T μ C : ℝ} (hab : a < b) (hT : 0 < T) (hC_nn : 0 ≤ C)
    (φ : ℕ → ℕ)
    (ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hut_seq_cont : ∀ k, Continuous (ut_seq k))
    (hut_seq_bd : ∀ k, ∀ t ∈ Icc 0 T, ‖ut_seq k t‖ ≤ C)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (hθn_cont : ∀ n, ContinuousOn (θ_n n) (Icc 0 T))
    (hθn_bd : ∀ n, ∀ t ∈ Icc 0 T, ‖θ_n n t‖ ≤ C)
    {u_t_raw u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_raw θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
          ⟪(ut_seq k t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hθ_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0))
    (hut_ae : u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw)
    (hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        μ * ⟪W1p.gradient (ut_seq k t).1,
          S.indicator (fun t ↦ mulContCLM (a := a) (b := b) ψ hψ
            (W1p.value (θ_n (φ k) t))) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, S.indicator (fun t ↦
        μ * ∫ x in a..b,
          (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x) t)) := by
  have := isFiniteMeasure_Ioo_we a b
  have := isFiniteMeasure_Ioo_we 0 T
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  let gradL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradientL
  let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  let Mψ : ℝ := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose
  have hMψ_nn : 0 ≤ Mψ := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ).choose_spec.1
  let mul_ψ := mulContCLM (a := a) (b := b) ψ hψ
  have hmul_op : ‖mul_ψ‖ ≤ Mψ := mulContCLM_opNorm_le ψ hψ
  let g_raw : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ mul_ψ (W1p.value (θ_raw t))
  have hg_raw_mem : MemLp g_raw 2 (volume.restrict (Ioo 0 T)) :=
    ((mul_ψ.comp valL).comp_memLp' (MemLp.of_bound hθ_raw.1 C hθ_raw.2)).ae_eq
      (.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, g_raw, valL]
        rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply])
  let g_k : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    fun k t ↦ mul_ψ (W1p.value (θ_n (φ k) t))
  let grad_ut_k : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    fun k t ↦ W1p.gradient (ut_seq k t).1
  have hg_k_mem : ∀ k, MemLp (g_k k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    (((mul_ψ.comp valL).continuous.comp_continuousOn
      (hθn_cont (φ k))).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2).ae_eq (.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, g_k, valL]
        rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply])
  have hgrad_ut_mem : ∀ k, MemLp (grad_ut_k k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    ((gradL.comp subL).comp_memLp' ((hut_seq_cont k).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)).ae_eq
      (.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, grad_ut_k, gradL, subL]
        rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply]; rfl)
  let I_k : ℕ → ℝ := fun k ↦ ∫ t in Ioo 0 T, ⟪grad_ut_k k t, S.indicator (g_k k) t⟫_ℝ
  let J_k : ℕ → ℝ := fun k ↦ ∫ t in Ioo 0 T, ⟪grad_ut_k k t, S.indicator g_raw t⟫_ℝ
  let I_lim : ℝ := ∫ t in Ioo 0 T, ⟪W1p.gradient (u_t_raw t).1, S.indicator g_raw t⟫_ℝ
  have hJ_lim : Tendsto J_k atTop (𝓝 I_lim) := by
    let ψ_u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ gradL.adjoint (S.indicator g_raw t)
    have hψ_u_int : Integrable ψ_u (volume.restrict (Ioo 0 T)) :=
      gradL.adjoint.integrable_comp ((hg_raw_mem.integrable one_le_two).indicator hS)
    refine (hut_ws ψ_u hψ_u_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
      (congrArg 𝓝 ?_)
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [ψ_u, grad_ut_k]
      rw [gradL.adjoint_inner_right (ut_seq k t).1 (S.indicator g_raw t), W1p.gradientL_apply]
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [ψ_u]
      rw [gradL.adjoint_inner_right (u_t_raw t).1 (S.indicator g_raw t), W1p.gradientL_apply]
  have hIJ_zero : Tendsto (fun k ↦ I_k k - J_k k) atTop (𝓝 0) := by
    let d_k : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
      fun k t ↦ W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)
    have hd_meas : ∀ k, AEStronglyMeasurable (d_k k) (volume.restrict (Ioo 0 T)) := fun k ↦
      ((valL.continuous.comp_continuousOn (hθn_cont (φ k))).aestronglyMeasurable
        measurableSet_Icc |>.mono_set Ioo_subset_Icc_self).congr
        (.of_forall fun _ ↦ W1p.valueL_apply _) |>.sub
        ((valL.continuous.comp_aestronglyMeasurable hθ_raw.1).congr
          (.of_forall fun _ ↦ W1p.valueL_apply _))
    have hd_sq_int : ∀ k, Integrable (fun t ↦ ‖d_k k t‖ ^ 2) (volume.restrict (Ioo 0 T)) :=
        fun k ↦ by
      refine (integrableOn_const (C := (2 * C) ^ 2) (by simp)).mono'
        ((hd_meas k).norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ_raw.2] with t ht htθ
      have hn1 : ‖W1p.value (θ_n (φ k) t)‖ ≤ C :=
        (W1p.norm_value_le _).trans (hθn_bd (φ k) t (Ioo_subset_Icc_self ht))
      have hn2 : ‖W1p.value (θ_raw t)‖ ≤ C := (W1p.norm_value_le _).trans htθ
      have hle : ‖d_k k t‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hd_L1 := tendsto_integral_norm_zero_of_sq hT hd_meas hd_sq_int hθ_L2
    have hub_zero : Tendsto (fun k ↦ (C * Mψ) * ∫ t in Ioo 0 T, ‖d_k k t‖) atTop (𝓝 0) := by
      simpa using hd_L1.const_mul (C * Mψ)
    refine squeeze_zero_norm (fun k ↦ ?_) hub_zero
    have hiI : Integrable (fun t ↦ ⟪grad_ut_k k t, S.indicator (g_k k) t⟫_ℝ)
        (volume.restrict (Ioo 0 T)) :=
      (hgrad_ut_mem k).integrable_inner ((hg_k_mem k).indicator hS.nullMeasurableSet)
    have hiJ : Integrable (fun t ↦ ⟪grad_ut_k k t, S.indicator g_raw t⟫_ℝ)
        (volume.restrict (Ioo 0 T)) :=
      (hgrad_ut_mem k).integrable_inner (hg_raw_mem.indicator hS.nullMeasurableSet)
    have hsub_eq : I_k k - J_k k =
        ∫ t in Ioo 0 T, ⟪grad_ut_k k t, S.indicator (g_k k) t - S.indicator g_raw t⟫_ℝ := by
      dsimp only [I_k, J_k]
      rw [← integral_sub hiI hiJ]
      exact integral_congr_ae (.of_forall fun t ↦ (inner_sub_right _ _ _).symm)
    rw [hsub_eq]
    have hd_norm_int : Integrable (fun t ↦ (C * Mψ) * ‖d_k k t‖)
        (volume.restrict (Ioo 0 T)) := by
      refine (integrableOn_const (C := (C * Mψ) * (2 * C)) (by simp)).mono'
        ((hd_meas k).norm.const_mul (C * Mψ)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hθ_raw.2] with t ht htθ
      have hn1 : ‖W1p.value (θ_n (φ k) t)‖ ≤ C :=
        (W1p.norm_value_le _).trans (hθn_bd (φ k) t (Ioo_subset_Icc_self ht))
      have hn2 : ‖W1p.value (θ_raw t)‖ ≤ C := (W1p.norm_value_le _).trans htθ
      have hle : ‖d_k k t‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC_nn hMψ_nn) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg hC_nn hMψ_nn)
    have hint_abs : Integrable
        (fun t ↦ ‖⟪grad_ut_k k t, S.indicator (g_k k) t - S.indicator g_raw t⟫_ℝ‖)
        (volume.restrict (Ioo 0 T)) :=
      (hiI.sub hiJ).norm.congr (.of_forall fun _ ↦ by
        dsimp only [Pi.sub_apply]; rw [← inner_sub_right])
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hint_abs hd_norm_int ?_).trans_eq
      (MeasureTheory.integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    have h1 : |⟪grad_ut_k k t, S.indicator (g_k k) t - S.indicator g_raw t⟫_ℝ| ≤
        ‖grad_ut_k k t‖ * ‖S.indicator (g_k k) t - S.indicator g_raw t‖ :=
      abs_real_inner_le_norm _ _
    have h2 : ‖grad_ut_k k t‖ ≤ C :=
      (W1p.norm_gradient_le _).trans (hut_seq_bd k t (Ioo_subset_Icc_self ht))
    have h3 : ‖S.indicator (g_k k) t - S.indicator g_raw t‖ ≤ Mψ * ‖d_k k t‖ := by
      by_cases hts : t ∈ S
      · have hga : S.indicator (g_k k) t = g_k k t := Set.indicator_of_mem hts _
        have hgb : S.indicator g_raw t = g_raw t := Set.indicator_of_mem hts _
        rw [hga, hgb]
        have hdiff : g_k k t - g_raw t = mul_ψ (d_k k t) := by
          dsimp only [g_k, g_raw, d_k]; rw [← map_sub]
        rw [hdiff]
        exact (mul_ψ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_op (norm_nonneg _))
      · have hga : S.indicator (g_k k) t = 0 := Set.indicator_of_notMem hts _
        have hgb : S.indicator g_raw t = 0 := Set.indicator_of_notMem hts _
        rw [hga, hgb, sub_self, norm_zero]
        exact mul_nonneg hMψ_nn (norm_nonneg _)
    calc |⟪grad_ut_k k t, S.indicator (g_k k) t - S.indicator g_raw t⟫_ℝ|
        ≤ ‖grad_ut_k k t‖ * ‖S.indicator (g_k k) t - S.indicator g_raw t‖ := h1
      _ ≤ C * (Mψ * ‖d_k k t‖) := mul_le_mul h2 h3 (norm_nonneg _) hC_nn
      _ = (C * Mψ) * ‖d_k k t‖ := by ring
  have hI_lim : Tendsto I_k atTop (𝓝 I_lim) := by
    simpa only [sub_add_cancel, zero_add] using hIJ_zero.add hJ_lim
  refine (hI_lim.const_mul μ).congr' (Eventually.of_forall fun k ↦
    (MeasureTheory.integral_const_mul μ _).symm) |>.trans_eq (congrArg 𝓝 ?_)
  rw [← MeasureTheory.integral_const_mul]
  refine integral_congr_ae ((hut_ae.and hθ_ae).mono fun t ⟨htu, htθ⟩ ↦ ?_)
  dsimp only
  by_cases hts : t ∈ S
  · have h1s : S.indicator g_raw t = g_raw t := Set.indicator_of_mem hts _
    have h2s : S.indicator (fun t ↦ μ * ∫ x in a..b,
        (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x) t =
        μ * ∫ x in a..b,
          (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x :=
      Set.indicator_of_mem hts _
    rw [h1s, h2s, ← htu, inner_lp_eq_intervalIntegral_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le, htθ]
    congr 1
    refine integral_congr_ae
      ((coeFn_mulContCLM (a := a) (b := b) ψ hψ (W1p.value (θ_raw t))).mono fun x hx ↦ ?_)
    dsimp only [g_raw, mul_ψ] at hx ⊢
    rw [hx]; ring
  · have h1s : S.indicator g_raw t = 0 := Set.indicator_of_notMem hts _
    have h2s : S.indicator (fun t ↦ μ * ∫ x in a..b,
        (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x) t = 0 :=
      Set.indicator_of_notMem hts _
    rw [h1s, h2s, inner_zero_right, mul_zero]

private lemma weak_solution_entropy_eq {a b T μ C : ℝ} (hab : a < b) (hT : 0 < T) (hC_nn : 0 ≤ C)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hbd : ∀ n, ∀ t ∈ Icc 0 T,
      ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
      ‖θ_n n t‖ ≤ C)
    {u_t_raw u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_raw θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ)))
    (hθ_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0))
    (hut_ae : u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw)
    (hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ⊤ ψ → ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
        (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x) =
        μ * ∫ x in a..b,
          (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x := by
  classical
  have := isFiniteMeasure_Ioo_we a b
  have := isFiniteMeasure_Ioo_we 0 T
  intro ψ hψ
  obtain ⟨vψ, hvψ_val, hvψ_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) isOpen_univ
      (hψ.of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc Ioo_subset_Icc_self
      (subset_univ _)
  have hvψ_grad' : (W1p.gradient vψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv ψ :=
    hvψ_grad.mono fun x hx ↦ by rw [hx, gradient_eq_deriv']
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  let gradL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradientL
  let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
  let Mψ : ℝ := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ.continuous).choose
  have hMψ_nn : 0 ≤ Mψ := (mulContCLM_norm_bound (a := a) (b := b) ψ hψ.continuous).choose_spec.1
  let mul_ψ := mulContCLM (a := a) (b := b) ψ hψ.continuous
  have hmul_op : ‖mul_ψ‖ ≤ Mψ := mulContCLM_opNorm_le ψ hψ.continuous
  let lhs_f : ℝ → ℝ := fun t ↦
    (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
      (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x)
  let rhs_f : ℝ → ℝ := fun t ↦
    μ * ∫ x in a..b, (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x
  have hθ_grad_raw : MemLp (fun t ↦ W1p.gradient (θ_raw t)) 2 (volume.restrict (Ioo 0 T)) :=
    (gradL.comp_memLp' (MemLp.of_bound hθ_raw.1 C hθ_raw.2)).ae_eq
      (.of_forall fun _ ↦ W1p.gradientL_apply _)
  have hθ_grad_mem : MemLp (fun t ↦ W1p.gradient (θ t)) 2 (volume.restrict (Ioo 0 T)) :=
    hθ_grad_raw.ae_eq (hθ_ae.symm.mono fun t ht ↦ by rw [ht])
  have hlhs_int : Integrable lhs_f (volume.restrict (Ioo 0 T)) := by
    have hi1 : Integrable (fun t ↦ ⟪θ_t t, W1p.value vψ⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
      hθt_mem.integrable_inner (memLp_const (W1p.value vψ))
    have hi2 : Integrable (fun t ↦ ⟪W1p.gradient (θ t), W1p.gradient vψ⟫_ℝ)
        (volume.restrict (Ioo 0 T)) :=
      hθ_grad_mem.integrable_inner (memLp_const (W1p.gradient vψ))
    refine (hi1.add hi2).congr (.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply, lhs_f]
    rw [inner_lp_eq_intervalIntegral_wl hab.le, inner_lp_eq_intervalIntegral_wl hab.le]
    simp_rw [intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
    congr 1
    · exact integral_congr_ae (hvψ_val.mono fun x hx ↦ by dsimp only; rw [hx])
    · exact integral_congr_ae (hvψ_grad'.mono fun x hx ↦ by dsimp only; rw [hx])
  let g_raw : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun t ↦ mul_ψ (W1p.value (θ_raw t))
  have hg_raw_mem : MemLp g_raw 2 (volume.restrict (Ioo 0 T)) :=
    ((mul_ψ.comp valL).comp_memLp' (MemLp.of_bound hθ_raw.1 C hθ_raw.2)).ae_eq
      (.of_forall fun _ ↦ by
        dsimp only [Function.comp_def, g_raw, valL]
        rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply])
  have hut_raw_int : Integrable (fun t ↦ (u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2))
      (volume.restrict (Ioo 0 T)) :=
    (MemLp.of_bound (subL.continuous.comp_aestronglyMeasurable hu_t_raw.1) C
      hu_t_raw.2).integrable one_le_two
  have hut_grad_raw : Integrable (fun t ↦ W1p.gradient (u_t_raw t).1)
      (volume.restrict (Ioo 0 T)) :=
    (gradL.integrable_comp hut_raw_int).congr (.of_forall fun _ ↦ W1p.gradientL_apply _)
  have hrhs_int : Integrable rhs_f (volume.restrict (Ioo 0 T)) := by
    have hi_in : Integrable (fun t ↦ μ * ⟪W1p.gradient (u_t_raw t).1, g_raw t⟫_ℝ)
        (volume.restrict (Ioo 0 T)) := by
      refine (hut_grad_raw.norm.const_mul (|μ| * (Mψ * C))).mono'
        (aestronglyMeasurable_const.mul
          (hut_grad_raw.aestronglyMeasurable.inner hg_raw_mem.aestronglyMeasurable)) ?_
      filter_upwards [hθ_raw.2] with t htθ
      have hg_bd : ‖g_raw t‖ ≤ Mψ * C := by
        have h1 : ‖g_raw t‖ ≤ ‖mul_ψ‖ * ‖W1p.value (θ_raw t)‖ := mul_ψ.le_opNorm _
        exact h1.trans (mul_le_mul hmul_op ((W1p.norm_value_le _).trans htθ) (norm_nonneg _)
          hMψ_nn)
      rw [Real.norm_eq_abs, abs_mul]
      calc |μ| * |⟪W1p.gradient (u_t_raw t).1, g_raw t⟫_ℝ|
          ≤ |μ| * (‖W1p.gradient (u_t_raw t).1‖ * ‖g_raw t‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ |μ| * (‖W1p.gradient (u_t_raw t).1‖ * (Mψ * C)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg_bd (norm_nonneg _)) (abs_nonneg _)
        _ = |μ| * (Mψ * C) * ‖W1p.gradient (u_t_raw t).1‖ := by ring
    refine hi_in.congr ?_
    filter_upwards [hut_ae, hθ_ae] with t htu htθ
    dsimp only [rhs_f, g_raw]
    rw [← htu, inner_lp_eq_intervalIntegral_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
      intervalIntegral_eq_setIntegral_Ioo_wl hab.le, htθ]
    congr 1
    refine integral_congr_ae
      ((coeFn_mulContCLM (a := a) (b := b) ψ hψ.continuous (W1p.value (θ_raw t))).mono
        fun x hx ↦ ?_)
    dsimp only [mul_ψ] at hx ⊢; rw [hx]; ring
  refine Integrable.ae_eq_of_forall_setIntegral_eq lhs_f rhs_f hlhs_int hrhs_int fun S hS _ ↦ ?_
  rw [← MeasureTheory.integral_indicator hS, ← MeasureTheory.integral_indicator hS]
  let ut_seq : ℕ → ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun k t ↦
    intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun s ↦ c (φ k) s j) t)
  have hut_seq_cont : ∀ k, Continuous (ut_seq k) := fun k ↦ by
    have hc1 : Continuous (fun t (j : Fin (ord (φ k))) ↦ deriv (fun s ↦ c (φ k) s j) t) :=
      continuous_pi fun j ↦ (coeff_contDiff_deriv (happrox (φ k)).1 j).continuous
    dsimp only [ut_seq]; simp_rw [intervalSineGalerkinW1p0_def]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp hc1).smul continuous_const
  have hlhs_k := entropy_hlhs_lim hab φ θ_n θ_nt (fun n ↦ (happrox n).2.2.2.1)
    (fun n ↦ (happrox n).2.2.2.2.2.1) hθt_mem hθ_grad_mem hθ_ws hθt_ws hθ_ae hvψ_val hvψ_grad' hS
  have hrhs_k := entropy_hrhs_lim (μ := μ) hab hT hC_nn φ ut_seq hut_seq_cont
    (fun k t ht ↦ (hbd (φ k) t ht).1) θ_n (fun n ↦ (happrox n).2.2.2.1)
    (fun n t ht ↦ (hbd n t ht).2) hθ_raw hut_ws hθ_L2 hut_ae hθ_ae hψ.continuous hS
  have hev_int : ∀ k,
      (∫ t in Ioo 0 T,
        (⟪θ_nt (φ k) t, S.indicator (fun _ ↦ W1p.value vψ) t⟫_ℝ +
          ⟪W1p.gradient (θ_n (φ k) t), S.indicator (fun _ ↦ W1p.gradient vψ) t⟫_ℝ)) =
      ∫ t in Ioo 0 T, μ * ⟪W1p.gradient (ut_seq k t).1,
        S.indicator (fun t ↦ mul_ψ (W1p.value (θ_n (φ k) t))) t⟫_ℝ := fun k ↦ by
    refine integral_congr_ae ((happrox (φ k)).2.2.2.2.2.2.2.mono fun t ht ↦ ?_)
    dsimp only
    by_cases hts : t ∈ S
    · have h1s : S.indicator (fun _ ↦ W1p.value vψ) t = W1p.value vψ :=
        Set.indicator_of_mem hts _
      have h2s : S.indicator (fun _ ↦ W1p.gradient vψ) t = W1p.gradient vψ :=
        Set.indicator_of_mem hts _
      have h3s : S.indicator (fun t ↦ mul_ψ (W1p.value (θ_n (φ k) t))) t =
          mul_ψ (W1p.value (θ_n (φ k) t)) :=
        Set.indicator_of_mem hts _
      rw [h1s, h2s, h3s]
      have htv := ht vψ
      rw [inner_lp_eq_intervalIntegral_wl hab.le, inner_lp_eq_intervalIntegral_wl hab.le,
        htv, inner_lp_eq_intervalIntegral_wl hab.le,
        intervalIntegral_eq_setIntegral_Ioo_wl hab.le,
        intervalIntegral_eq_setIntegral_Ioo_wl hab.le]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [gradient_intervalSineGalerkinW1p0_ae hab
          (fun j ↦ deriv (fun s ↦ c (φ k) s j) t),
        coeFn_mulContCLM (a := a) (b := b) ψ hψ.continuous (W1p.value (θ_n (φ k) t)),
        hvψ_val] with x hgx hmx hvx
      dsimp only [ut_seq, mul_ψ] at hgx hmx ⊢
      rw [hgx, hmx, hvx]; ring
    · have h1s : S.indicator (fun _ ↦ W1p.value vψ) t = 0 := Set.indicator_of_notMem hts _
      have h2s : S.indicator (fun _ ↦ W1p.gradient vψ) t = 0 := Set.indicator_of_notMem hts _
      have h3s : S.indicator (fun t ↦ mul_ψ (W1p.value (θ_n (φ k) t))) t = 0 :=
        Set.indicator_of_notMem hts _
      rw [h1s, h2s, h3s, inner_zero_right, inner_zero_right, inner_zero_right, add_zero, mul_zero]
  exact tendsto_nhds_unique (hlhs_k.congr hev_int) hrhs_k

private lemma weak_solution_of_compactness_limits_1d_ae {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀)
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    {C : ℝ}
    (hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2)
    {u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hu_tt : AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C)
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ)))
    (hθ_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ C ∧ ‖u_t t‖ ≤ C ∧ ‖θ t‖ ≤ C) ∧
      u =ᵐ[volume.restrict (Ioo 0 T)] u_raw ∧
      u_t =ᵐ[volume.restrict (Ioo 0 T)] u_t_raw ∧
      θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw := by
  classical
  have := isFiniteMeasure_Ioo_we a b
  have := isFiniteMeasure_Ioo_we 0 T
  obtain ⟨u, u_t, θ, hu_mem, hut_mem, hθ_mem, hu_ftc, hut_ftc, hθ_ftc, hu_h10, hu_cont, hu_zero,
      hut_cont, hut_zero, hθ_cont, hθ_zero, hnorms, hu_ae, hut_ae, hθ_ae⟩ :=
    lift_weak_limits_of_compactness_1d hab hT hdata ord φ hord c θ_n θ_nt happrox hbd
      hu_raw hu_t_raw hu_tt hθ_raw hθt_mem hz_ws hut_ws hutt_ws hθ_ws hθt_ws
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hnorms 0 (left_mem_Icc.2 hT.le)).1
  have hutt_mem : MemLp u_tt ⊤ (volume.restrict (Ioo 0 T)) := MemLp.of_bound hu_tt.1 C hu_tt.2
  have hmom_pt : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt t : ℝ → ℝ) x - Wkp.iteratedGradient 1 (u t) x 1 =
        μ * (W1p.gradient (θ t) : ℝ → ℝ) x :=
    weak_solution_momentum_eq hab ord φ hord c θ_n θ_nt happrox
      (fun n t ht ↦ ⟨(hbd n).1 t ht |>.2.2.1, (hbd n).1 t ht |>.2.2.2.1⟩)
      hu_raw hu_tt hθ_raw hz_ws hutt_ws hθ_ws hu_ae hθ_ae
  have hent_pde : ∀ ψ : ℝ → ℝ, ContDiff ℝ ⊤ ψ → ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫ x in a..b, (θ_t t : ℝ → ℝ) x * ψ x) +
        (∫ x in a..b, (W1p.gradient (θ t) : ℝ → ℝ) x * deriv ψ x) =
        μ * ∫ x in a..b,
          (W1p.value (θ t) : ℝ → ℝ) x * (W1p.gradient (u_t t).1 : ℝ → ℝ) x * ψ x :=
    weak_solution_entropy_eq hab hT hC_nn ord φ c θ_n θ_nt happrox
      (fun n t ht ↦ ⟨(hbd n).1 t ht |>.2.1, (hbd n).1 t ht |>.2.2.2.2⟩)
      hu_t_raw hθ_raw hθt_mem hut_ws hθ_ws hθt_ws hθ_L2 hut_ae hθ_ae
  exact ⟨u, u_t, θ, ⟨hdata, hu_mem, hut_mem, hutt_mem, hθ_mem, hθt_mem, hu_ftc, hut_ftc, hθ_ftc,
    hmom_pt, hent_pde, hu_h10, hu_cont, hu_zero, hut_cont, hut_zero, hθ_cont, hθ_zero⟩,
    hnorms, hu_ae, hut_ae, hθ_ae⟩

/-- Construct a global `IsWeakSolution1D` solution `(u, u_t, θ)` from any subsequence extracted
by `exists_weak_compactness_subseq_of_approx` (Section 4.2, Theorem 4.4 (Eqs. (26), (32))).
Also returns uniform `[0, T]` norm bounds `≤ C` and `θ =ᵐ θ_raw`. -/
theorem weak_solution_of_compactness_limits_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀)
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    {C : ℝ}
    (hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2)
    {u_raw : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t_raw : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_raw : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_t_raw : AEStronglyMeasurable u_t_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t_raw t‖ ≤ C)
    (hu_tt : AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C)
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hθt_mem : MemLp θ_t 2 (volume.restrict (Ioo 0 T)))
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hut_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪(intervalSineGalerkinW1p0 hab
            (fun j ↦ deriv (fun s ↦ c (φ k) s j) t) :
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T,
          ⟪(u_t_raw t : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      MemLp ψ 2 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_nt (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_t t, ψ t⟫_ℝ)))
    (hθ_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
      ‖W1p.value (θ_n (φ k) t) - W1p.value (θ_raw t)‖ ^ 2) atTop (𝓝 0)) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ C ∧ ‖u_t t‖ ≤ C ∧ ‖θ t‖ ≤ C) ∧
      θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw := by
  obtain ⟨u, u_t, θ, hsol, hnorms, _, _, hθ_ae⟩ :=
    weak_solution_of_compactness_limits_1d_ae hab hT hdata ord φ hord c θ_n θ_nt happrox hbd
      hu_raw hu_t_raw hu_tt hθ_raw hθt_mem hz_ws hut_ws hutt_ws hθ_ws hθt_ws hθ_L2
  exact ⟨u, u_t, θ, hsol, hnorms, hθ_ae⟩

/-- **Theorem 4.4 (Eqs. (26), (32)): Global-in-time existence of weak /
strong-regularity solutions.** For any `T > 0`, `μ : ℝ`, and regular strictly positive initial data
`(u₀, v₀, θ₀)`, there exists a solution `(u, u_t, u_tt, θ, θ_t)` in the sense of
`IsWeakSolution1D`. -/
theorem exists_weak_solution_1d {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
      (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
      (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t := by
  obtain ⟨C, hC_nn, hC_bd⟩ := uniform_bounds_approx_1d (μ := μ) hab hT hdata
  let ord : ℕ → ℕ := fun n ↦ n + 1
  have hex : ∀ n : ℕ, ∃ (c : ℝ → Fin (ord n) → ℝ)
      (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ c θ_n θ_nt := fun n ↦ by
    obtain ⟨c, θ_n, θ_nt, _, _, hapx, _⟩ := exists_approx_solution_1d hab hT hdata (ord n)
    exact ⟨c, θ_n, θ_nt, hapx⟩
  choose c θ_n θ_nt happrox using hex
  have hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2 := fun n ↦
    ⟨fun t ht ↦
      let h := (hC_bd (happrox n)).1 t ht
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
     (hC_bd (happrox n)).2⟩
  obtain ⟨φ, u_raw, u_t_raw, u_tt, θ_raw, θ_t, hφ, hu_raw, hu_t_raw, hu_tt, hθ_raw, hθt_pair,
      hz_ws, hut_ws, hutt_ws, hθ_ws, hθt_ws, hθ_L2⟩ :=
    exists_weak_compactness_subseq_of_approx hab hT ord c θ_n θ_nt happrox hC_nn hbd
  have hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ.tendsto_atTop
  obtain ⟨u, u_t, θ, hsol, _⟩ := weak_solution_of_compactness_limits_1d hab hT hdata ord φ hord
    c θ_n θ_nt happrox hbd hu_raw hu_t_raw hu_tt hθ_raw hθt_pair.1
    hz_ws hut_ws hutt_ws hθ_ws hθt_ws hθ_L2
  exact ⟨u, u_t, u_tt, θ, θ_t, hsol⟩

/-- **Pointwise-in-time uniform Sobolev bounds on `[0, T]`** for any `IsWeakSolution1D`:
because `Wkp.firstOrder 1 ∘ u`, `W1p.value ∘ u_t`, and `W1p.value ∘ θ` are continuous on `[0, T]`,
the `L^∞(0, T)` bounds lift to every `t ∈ [0, T]`. -/
theorem weak_solution_uniform_sobolev_bounds {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C ∧ ‖u_t t‖ ≤ C ∧ ‖θ t‖ ≤ C := by
  have := isFiniteMeasure_Ioo_we 0 T
  rcases hsol with ⟨_, hu_mem, hut_mem, _, hθ_mem, _, _, _, _, _, _, _, hu_cont, _,
    hut_cont, _, hθ_cont, _⟩
  let Cu : ℝ := lpNorm u ⊤ (volume.restrict (Ioo 0 T))
  let Cut : ℝ := lpNorm u_t ⊤ (volume.restrict (Ioo 0 T))
  let Cθ : ℝ := lpNorm θ ⊤ (volume.restrict (Ioo 0 T))
  let C : ℝ := max Cu (max Cut Cθ)
  have hCu_nn : 0 ≤ Cu := lpNorm_nonneg
  have hC_nn : 0 ≤ C := hCu_nn.trans (le_max_left _ _)
  have hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u t‖ ≤ Cu := ae_le_lpNorm_exponent_top hu_mem
  have hut_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_t t‖ ≤ Cut := ae_le_lpNorm_exponent_top hut_mem
  have hθ_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ t‖ ≤ Cθ := ae_le_lpNorm_exponent_top hθ_mem
  have : CompleteSpace (h2Range a b) := (isClosed_h2Range a b).completeSpace_coe
  let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.valueL
  let val0L : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p0.valueL
  let z : ℝ → h2Range a b := fun t ↦ h2Equiv a b (u t)
  have hz_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖z t‖ ≤ Cu :=
    hu_bdd.mono fun t ht ↦ by simpa only [z, (h2Equiv a b).norm_map] using ht
  have hz_ae : (fun t ↦ h2FirstOrderL a b (z t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Wkp.firstOrder 1 (u t) :=
    .of_forall fun t ↦ h2FirstOrderL_coe_apply a b (u t)
  have hut_ae : (fun t ↦ val0L (u_t t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ W1p.value (u_t t).1 :=
    .of_forall fun t ↦ W1p0.valueL_apply _
  have hθ_ae : (fun t ↦ valL (θ t)) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ W1p.value (θ t) :=
    .of_forall fun t ↦ W1p.valueL_apply _
  refine ⟨C, hC_nn, fun t ht ↦ ?_⟩
  obtain ⟨vz, hvz_bd, hvz_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae hT
    (h2FirstOrderL a b) hu_cont hz_bdd hz_ae t ht
  obtain ⟨vt, hvt_bd, hvt_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae hT
    val0L hut_cont hut_bdd hut_ae t ht
  obtain ⟨vθ, hvθ_bd, hvθ_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae hT
    valL hθ_cont hθ_bdd hθ_ae t ht
  have hu_eq : (h2Equiv a b).symm vz = u t := Wkp.ext_lowerOrder 1 <| by
    rw [← Wkp.firstOrder_one, ← Wkp.firstOrder_one, firstOrder_h2Equiv_symm_eq, hvz_eq]
  have hut_eq : vt = u_t t :=
    Subtype.ext (W1p.ext_value ((W1p0.valueL_apply vt).symm.trans hvt_eq))
  have hθ_eq : vθ = θ t := W1p.ext_value ((W1p.valueL_apply vθ).symm.trans hvθ_eq)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hu_eq, (h2Equiv a b).symm.norm_map]
    exact hvz_bd.trans (le_max_left _ _)
  · rw [← hut_eq]
    exact hvt_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← hθ_eq]
    exact hvθ_bd.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Remark 4.5:** Every weak solution `(u, u_t, θ)` satisfies `L^\infty((a, b))` exponential
bounds `‖u(t, ·)‖_{L^\infty}, ‖u_t(t, ·)‖_{L^\infty}, ‖θ(t, ·)‖_{L^\infty} ≤ C₁ exp(C₂ t)` for
all `t ∈ [0, T]` and `x ∈ [a, b]`. -/
theorem weak_solution_linfty_bounds {a b T μ : ℝ} (hab : a < b) (hT : 0 < T)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
      |W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 (u t)) x| ≤ C₁ * Real.exp (C₂ * t) ∧
      |W1p.intervalRepresentativeL hab (u_t t).1 x| ≤ C₁ * Real.exp (C₂ * t) ∧
      |W1p.intervalRepresentativeL hab (θ t) x| ≤ C₁ * Real.exp (C₂ * t) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := weak_solution_uniform_sobolev_bounds hab hT hsol
  refine ⟨sobolevIntervalConst (b - a) * C, 0,
    mul_nonneg (sobolevIntervalConst_nonneg _) hC_nn, le_rfl, fun t ht x ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  obtain ⟨hu_bd, hut_bd, hθ_bd⟩ := hC_bd t ht
  have hfo_bd : ‖Wkp.firstOrder 1 (u t)‖ ≤ C := by
    have h1 : ‖Wkp.firstOrder 1 (u t)‖ ^ 2 ≤ ‖u t‖ ^ 2 := by
      have hv : W1p.value (Wkp.firstOrder 1 (u t)) =
          Wkp.lowerOrder 0 (Wkp.lowerOrder 1 (u t)) := by
        rw [Wkp.value_firstOrder, Wkp.lowerOrder_zero (Wkp.lowerOrder 1 (u t)),
          Wkp.value_lowerOrder_one (u t)]
      have hg : W1p.gradient (Wkp.firstOrder 1 (u t)) =
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u t)) := by
        rw [Wkp.firstOrder_one, Wkp.iteratedGradient_zero]
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv, hg,
        ← Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 _,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (u t)]
      linarith [sq_nonneg ‖Wkp.iteratedGradient 1 (u t)‖]
    exact (le_of_sq_le_sq h1 (norm_nonneg _)).trans hu_bd
  refine ⟨?_, ?_, ?_⟩
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      (mul_le_mul_of_nonneg_left hfo_bd (sobolevIntervalConst_nonneg _))
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      (mul_le_mul_of_nonneg_left hut_bd (sobolevIntervalConst_nonneg _))
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      (mul_le_mul_of_nonneg_left hθ_bd (sobolevIntervalConst_nonneg _))

private lemma ae_norm_le_on_Ioo_of_weak_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T t₀ M : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (hM : 0 ≤ M)
    {f_seq : ℕ → ℝ → H} {f : ℝ → H}
    (hfseq_cont : ∀ k, ContinuousOn (f_seq k) (Icc 0 T))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_int : Integrable f (volume.restrict (Ioo 0 T)))
    (hseq_bd : ∀ k, ∀ s ∈ Icc 0 t₀, ‖f_seq k s‖ ≤ M)
    (hws : ∀ ψ : ℝ → H, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ s in Ioo 0 T, ⟪f_seq k s, ψ s⟫_ℝ) atTop
        (𝓝 (∫ s in Ioo 0 T, ⟪f s, ψ s⟫_ℝ))) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 t₀), ‖f s‖ ≤ M := by
  let μ := volume.restrict (Ioo 0 T)
  have : IsFiniteMeasure μ := isFiniteMeasure_Ioo_we 0 T
  let g : ℝ → H := hf_meas.mk f
  have hg_meas : StronglyMeasurable g := hf_meas.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf_meas.ae_eq_mk
  let S : Set ℝ := Ioo 0 t₀ ∩ {s | M < ‖g s‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const hg_meas.norm.measurable)
  have hS_sub : S ⊆ Ioo 0 t₀ := Set.inter_subset_left
  let ψ : ℝ → H := S.indicator (fun s ↦ ‖g s‖⁻¹ • g s)
  have hψ_ae : AEStronglyMeasurable ψ μ :=
    ((hg_meas.norm.measurable.inv.stronglyMeasurable.smul hg_meas).indicator
      hS_meas).aestronglyMeasurable
  have hψ_norm : ∀ s, ‖ψ s‖ ≤ 1 := fun s ↦ by
    dsimp only [ψ]
    by_cases hs : s ∈ S
    · have hpos : 0 < ‖g s‖ := lt_of_le_of_lt hM hs.2
      rw [Set.indicator_of_mem hs, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    · rw [Set.indicator_of_notMem hs, norm_zero]; exact zero_le_one
  have hψ_int : Integrable ψ μ :=
    Integrable.of_bound hψ_ae 1 (.of_forall hψ_norm)
  have hseq_le : ∀ k, ∫ s in Ioo 0 T, ⟪f_seq k s, ψ s⟫_ℝ ≤ (μ S).toReal * M := fun k ↦ by
    obtain ⟨C_k, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfseq_cont k)
    have hfk_meas : AEStronglyMeasurable (f_seq k) μ :=
      ((hfseq_cont k).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hi : Integrable (fun s ↦ ⟪f_seq k s, ψ s⟫_ℝ) μ := by
      refine Integrable.of_bound (hfk_meas.inner hψ_ae) C_k ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hψ_norm s) |>.trans
          (hCk s (Ioo_subset_Icc_self hs)))
    have hi_rhs : Integrable (S.indicator (fun _ ↦ M)) μ :=
      (integrable_const M).indicator hS_meas
    have hmono : ∫ s in Ioo 0 T, ⟪f_seq k s, ψ s⟫_ℝ ≤
        ∫ s in Ioo 0 T, S.indicator (fun _ ↦ M) s := by
      refine integral_mono hi hi_rhs fun s ↦ ?_
      by_cases hs : s ∈ S
      · have hs_icc : s ∈ Icc 0 t₀ := Ioo_subset_Icc_self (hS_sub hs)
        rw [Set.indicator_of_mem hs]
        exact (real_inner_le_norm _ _).trans
          ((mul_le_mul (hseq_bd k s hs_icc) (hψ_norm s) (norm_nonneg _) hM).trans_eq (mul_one M))
      · have hψ0 : ψ s = 0 := Set.indicator_of_notMem hs _
        rw [hψ0, inner_zero_right, Set.indicator_of_notMem hs]
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
      Measure.real_def]
  have hlim_le : ∫ s in Ioo 0 T, ⟪f s, ψ s⟫_ℝ ≤ (μ S).toReal * M :=
    le_of_tendsto (hws ψ hψ_int) (.of_forall hseq_le)
  have hfψ_int : Integrable (fun s ↦ ⟪f s, ψ s⟫_ℝ) μ := by
    refine hf_int.norm.mono' (hf_meas.inner hψ_ae) (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hψ_norm s))
  have hdiff_int : Integrable (S.indicator (fun s ↦ ‖g s‖ - M)) μ := by
    have heq : (fun s ↦ S.indicator (fun s ↦ ‖g s‖ - M) s) =ᵐ[μ]
        (fun s ↦ ⟪f s, ψ s⟫_ℝ - S.indicator (fun _ ↦ M) s) := by
      filter_upwards [hfg] with s hs
      by_cases hmem : s ∈ S
      · have hpos : 0 < ‖g s‖ := lt_of_le_of_lt hM hmem.2
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hs]
        dsimp only [ψ]
        rw [Set.indicator_of_mem hmem, inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      · simp [ψ, hmem]
    exact (hfψ_int.sub ((integrable_const M).indicator hS_meas)).congr heq.symm
  have hdiff_nn : 0 ≤ᵐ[μ] S.indicator (fun s ↦ ‖g s‖ - M) := .of_forall fun s ↦ by
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs]; exact sub_nonneg.mpr hs.2.le
    · simp [Set.indicator_of_notMem hs]
  have hdiff_le : ∫ s in Ioo 0 T, S.indicator (fun s ↦ ‖g s‖ - M) s ≤ 0 := by
    have heq : ∫ s in Ioo 0 T, S.indicator (fun s ↦ ‖g s‖ - M) s =
        (∫ s in Ioo 0 T, ⟪f s, ψ s⟫_ℝ) - (μ S).toReal * M := by
      have hcon : (fun s ↦ S.indicator (fun s ↦ ‖g s‖ - M) s) =ᵐ[μ]
          (fun s ↦ ⟪f s, ψ s⟫_ℝ - S.indicator (fun _ ↦ M) s) := by
        filter_upwards [hfg] with s hs
        by_cases hmem : s ∈ S
        · have hpos : 0 < ‖g s‖ := lt_of_le_of_lt hM hmem.2
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hs]
          dsimp only [ψ]
          rw [Set.indicator_of_mem hmem, inner_smul_right, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        · simp [ψ, hmem]
      rw [integral_congr_ae hcon,
        integral_sub hfψ_int ((integrable_const M).indicator hS_meas),
        MeasureTheory.integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        Measure.real_def]
    linarith
  have hdiff_zero : ∫ s in Ioo 0 T, S.indicator (fun s ↦ ‖g s‖ - M) s = 0 :=
    le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn)
  have hae_zero : S.indicator (fun s ↦ ‖g s‖ - M) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hae_sub : ∀ᵐ s ∂volume.restrict (Ioo 0 t₀), ‖g s‖ ≤ M := by
    have h0 := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₀.2) hae_zero
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with s hs_z hs_oo
    by_contra hlt
    push Not at hlt
    have hsS : s ∈ S := ⟨hs_oo, hlt⟩
    rw [Set.indicator_of_mem hsS, Pi.zero_apply] at hs_z
    linarith
  have hfg_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₀.2) hfg
  filter_upwards [hae_sub, hfg_sub] with s h1 h2
  rwa [h2]

private lemma norm_firstOrder_one_le_we {a b : ℝ}
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ‖Wkp.firstOrder 1 u‖ ≤ ‖u‖ := by
  have h1 : ‖Wkp.firstOrder 1 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hv : W1p.value (Wkp.firstOrder 1 u) =
        Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) := by
      rw [Wkp.value_firstOrder, Wkp.lowerOrder_zero (Wkp.lowerOrder 1 u),
        Wkp.value_lowerOrder_one u]
    have hg : W1p.gradient (Wkp.firstOrder 1 u) =
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
      rw [Wkp.firstOrder_one, Wkp.iteratedGradient_zero]
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv, hg,
      ← Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 _,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u]
    linarith [sq_nonneg ‖Wkp.iteratedGradient 1 u‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- **Remark 4.5 (`T`-independent exponential `L^\infty` bounds):** For fixed regular positive
initial data `(u₀, v₀, θ₀)`, there exist constants `C₁, C₂ ≥ 0` independent of `T > 0` such that
for every `T > 0` there exists a weak solution `(u, u_t, u_tt, θ, θ_t)` on `[0, T]` satisfying the
`L^\infty((a, b))` exponential bounds
`‖u(t, ·)‖_{L^\infty}, ‖u_t(t, ·)‖_{L^\infty}, ‖θ(t, ·)‖_{L^\infty} ≤ C₁ exp(C₂ t)` for all
`t ∈ [0, T]` and `x ∈ [a, b]`. -/
theorem exists_weak_solution_linfty_bounds_uniform {a b μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hdata : IsInitialDataRegular1D a b hab u₀ θ₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {T : ℝ}, 0 < T →
        ∃ (u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
          (u_t : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
          (u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
          (θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
          (θ_t : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
          IsWeakSolution1D a b T μ hab u₀ v₀ θ₀ u u_t u_tt θ θ_t ∧
          ∀ t ∈ Icc 0 T, ∀ x : Icc a b,
            |W1p.intervalRepresentativeL hab (Wkp.firstOrder 1 (u t)) x| ≤ C₁ * Real.exp (C₂ * t) ∧
            |W1p.intervalRepresentativeL hab (u_t t).1 x| ≤ C₁ * Real.exp (C₂ * t) ∧
            |W1p.intervalRepresentativeL hab (θ t) x| ≤ C₁ * Real.exp (C₂ * t) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, hB_bd⟩ :=
    uniform_pointwise_exp_bounds_approx_1d (v₀ := v₀) (μ := μ) hab hdata
  let D₁ : ℝ := max B₁ (max ‖Wkp.firstOrder 1 u₀‖ (max ‖v₀‖ ‖θ₀‖))
  have hD₁_nn : 0 ≤ D₁ := hB₁.trans (le_max_left _ _)
  let C₁ : ℝ := sobolevIntervalConst (b - a) * D₁
  refine ⟨C₁, B₂, mul_nonneg (sobolevIntervalConst_nonneg _) hD₁_nn, hB₂, fun {T} hT ↦ ?_⟩
  have := isFiniteMeasure_Ioo_we a b
  have := isFiniteMeasure_Ioo_we 0 T
  obtain ⟨C, hC_nn, hC_bd⟩ := uniform_bounds_approx_1d (μ := μ) hab hT hdata
  let ord : ℕ → ℕ := fun n ↦ n + 1
  have hex : ∀ n : ℕ, ∃ (c : ℝ → Fin (ord n) → ℝ)
      (θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ c θ_n θ_nt := fun n ↦ by
    obtain ⟨c, θ_n, θ_nt, _, _, hapx, _⟩ := exists_approx_solution_1d hab hT hdata (ord n)
    exact ⟨c, θ_n, θ_nt, hapx⟩
  choose c θ_n θ_nt happrox using hex
  have hbd : ∀ n,
      (∀ t ∈ Icc 0 T,
        ‖intervalSineGalerkinW1p0 hab (c n t)‖ ≤ C ∧
        ‖intervalSineGalerkinW1p0 hab (fun k ↦ deriv (fun s ↦ c n s k) t)‖ ≤ C ∧
        ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
        ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C ∧
        ‖θ_n n t‖ ≤ C) ∧
      ∫ s in Ioo 0 T, ‖θ_nt n s‖ ^ 2 ≤ C ^ 2 := fun n ↦
    ⟨fun t ht ↦
      let h := (hC_bd (happrox n)).1 t ht
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
     (hC_bd (happrox n)).2⟩
  obtain ⟨φ, u_raw, u_t_raw, u_tt, θ_raw, θ_t, hφ, hu_raw, hu_t_raw, hu_tt, hθ_raw, hθt_pair,
      hz_ws, hut_ws, hutt_ws, hθ_ws, hθt_ws, hθ_L2⟩ :=
    exists_weak_compactness_subseq_of_approx hab hT ord c θ_n θ_nt happrox hC_nn hbd
  have hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ.tendsto_atTop
  obtain ⟨u, u_t, θ, hsol, _, hu_ae, hut_ae, hθ_ae⟩ :=
    weak_solution_of_compactness_limits_1d_ae hab hT hdata ord φ hord c θ_n θ_nt happrox hbd
      hu_raw hu_t_raw hu_tt hθ_raw hθt_pair.1 hz_ws hut_ws hutt_ws hθ_ws hθt_ws hθ_L2
  refine ⟨u, u_t, u_tt, θ, θ_t, hsol, fun t ht x ↦ ?_⟩
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hu_cont, hu_zero,
    hut_cont, hut_zero, hθ_cont, hθ_zero⟩
  have hnorms_t : ‖Wkp.firstOrder 1 (u t)‖ ≤ D₁ * Real.exp (B₂ * t) ∧
      ‖u_t t‖ ≤ D₁ * Real.exp (B₂ * t) ∧
      ‖θ t‖ ≤ D₁ * Real.exp (B₂ * t) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hu_zero, hut_zero, hθ_zero, mul_zero, Real.exp_zero, mul_one]
      exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    · have ht₀ : t ∈ Ioc 0 T := ⟨ht_pos, ht.2⟩
      let M : ℝ := B₁ * Real.exp (B₂ * t)
      have hM_nn : 0 ≤ M := by positivity
      have hexp_mono : ∀ s ∈ Icc 0 t, B₁ * Real.exp (B₂ * s) ≤ M := fun s hs ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hB₂)) hB₁
      have hM_le : M ≤ D₁ * Real.exp (B₂ * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      let foL : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ]
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.firstOrderL 1
      let subL : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
          W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
        (w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2).subtypeL
      let valL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.valueL
      let val0L : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ]
          Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p0.valueL
      have hu_raw_fo_int : Integrable (fun s ↦ Wkp.firstOrder 1 (u_raw s))
          (volume.restrict (Ioo 0 T)) := by
        refine (MemLp.of_bound
          ((foL.continuous.comp_aestronglyMeasurable hu_raw.1).congr
            (.of_forall fun _ ↦ Wkp.firstOrderL_apply 1 _)) C ?_).integrable one_le_two
        filter_upwards [hu_raw.2] with s hs
        exact (norm_firstOrder_one_le_we (u_raw s)).trans hs
      have hu_raw_fo_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          Integrable ψ (volume.restrict (Ioo 0 T)) →
          Tendsto (fun k ↦ ∫ s in Ioo 0 T,
            ⟪Wkp.firstOrder 1 (intervalSineGalerkinWkpTwo hab (c (φ k) s)), ψ s⟫_ℝ) atTop
            (𝓝 (∫ s in Ioo 0 T, ⟪Wkp.firstOrder 1 (u_raw s), ψ s⟫_ℝ)) := fun ψ hψ ↦ by
        refine (hz_ws (fun s ↦ h2InlL a b (ψ s))
          ((h2InlL a b).integrable_comp hψ)).congr' (Eventually.of_forall fun k ↦ ?_)
            |>.trans_eq (congrArg 𝓝 ?_)
        · refine integral_congr_ae (.of_forall fun s ↦ ?_)
          dsimp only
          rw [toH2Hilb_apply, h2InlL_apply, WithLp.prod_inner_apply, inner_zero_right, add_zero]
        · refine integral_congr_ae (.of_forall fun s ↦ ?_)
          dsimp only
          rw [toH2Hilb_apply, h2InlL_apply, WithLp.prod_inner_apply, inner_zero_right, add_zero]
      have hu_seq_cont : ∀ k, ContinuousOn
          (fun s ↦ Wkp.firstOrder 1 (intervalSineGalerkinWkpTwo hab (c (φ k) s))) (Icc 0 T) := by
        intro k
        have hc : Continuous (fun s ↦ intervalSineGalerkinWkpTwo hab (c (φ k) s)) := by
          simp_rw [intervalSineGalerkinWkpTwo_def]
          exact continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp (happrox (φ k)).1.continuous).smul continuous_const
        exact (foL.continuous.comp hc).continuousOn.congr fun s _ ↦ (Wkp.firstOrderL_apply 1 _).symm
      have hu_fo_bdd : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
          ‖Wkp.firstOrder 1 (u_raw s)‖ ≤ M :=
        ae_norm_le_on_Ioo_of_weak_limit ht₀ hM_nn hu_seq_cont
          ((foL.continuous.comp_aestronglyMeasurable hu_raw.1).congr
            (.of_forall fun _ ↦ Wkp.firstOrderL_apply 1 _))
          hu_raw_fo_int
          (fun k s hs ↦ by
            rw [Wkp.firstOrder_one, lowerOrder_intervalSineGalerkinWkpTwo]
            exact ((hB_bd hT (happrox (φ k)) s ⟨hs.1, hs.2.trans ht.2⟩).1).trans
              (hexp_mono s hs))
          hu_raw_fo_ws
      have hu_t_raw_int : Integrable u_t_raw (volume.restrict (Ioo 0 T)) :=
        (MemLp.of_bound hu_t_raw.1 C hu_t_raw.2).integrable one_le_two
      have hut_raw_ws : ∀ ψ : ℝ → W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          Integrable ψ (volume.restrict (Ioo 0 T)) →
          Tendsto (fun k ↦ ∫ s in Ioo 0 T,
            ⟪intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c (φ k) r j) s), ψ s⟫_ℝ)
            atTop (𝓝 (∫ s in Ioo 0 T, ⟪u_t_raw s, ψ s⟫_ℝ)) := fun ψ hψ ↦
        hut_ws (fun s ↦ (ψ s : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)) (subL.integrable_comp hψ)
      have hut_seq_cont : ∀ k, ContinuousOn
          (fun s ↦ intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c (φ k) r j) s))
          (Icc 0 T) := by
        intro k
        have hc : Continuous
            (fun s ↦ intervalSineGalerkinW1p0 hab (fun j ↦ deriv (fun r ↦ c (φ k) r j) s)) := by
          simp_rw [intervalSineGalerkinW1p0_def]
          exact continuous_finsetSum Finset.univ fun j _ ↦
            (coeff_contDiff_deriv (happrox (φ k)).1 j).continuous.smul continuous_const
        exact hc.continuousOn
      have hut_bdd : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖u_t_raw s‖ ≤ M :=
        ae_norm_le_on_Ioo_of_weak_limit ht₀ hM_nn hut_seq_cont
          hu_t_raw.1 hu_t_raw_int
          (fun k s hs ↦ ((hB_bd hT (happrox (φ k)) s ⟨hs.1, hs.2.trans ht.2⟩).2.1).trans
            (hexp_mono s hs))
          hut_raw_ws
      have hθ_raw_int : Integrable θ_raw (volume.restrict (Ioo 0 T)) :=
        (MemLp.of_bound hθ_raw.1 C hθ_raw.2).integrable one_le_two
      have hθ_bdd : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖θ_raw s‖ ≤ M :=
        ae_norm_le_on_Ioo_of_weak_limit ht₀ hM_nn
          (fun k ↦ (happrox (φ k)).2.2.2.1)
          hθ_raw.1 hθ_raw_int
          (fun k s hs ↦ ((hB_bd hT (happrox (φ k)) s ⟨hs.1, hs.2.trans ht.2⟩).2.2).trans
            (hexp_mono s hs))
          hθ_ws
      have hu_val_cont : ContinuousOn (fun s ↦ W1p.value (Wkp.firstOrder 1 (u s))) (Icc 0 t) :=
        ((valL.continuous.comp_continuousOn hu_cont).mono (Icc_subset_Icc_right ht.2)).congr
          fun s _ ↦ (W1p.valueL_apply _).symm
      have hu_val_ae : (fun s ↦ valL (Wkp.firstOrder 1 (u_raw s))) =ᵐ[volume.restrict (Ioo 0 t)]
          fun s ↦ W1p.value (Wkp.firstOrder 1 (u s)) := by
        have hu_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hu_ae
        filter_upwards [hu_sub] with s hs
        rw [W1p.valueL_apply, hs]
      obtain ⟨v₁, hv₁_bd, hv₁_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae ht_pos
        valL hu_val_cont hu_fo_bdd hu_val_ae t (right_mem_Icc.mpr ht_pos.le)
      have hv₁_is : v₁ = Wkp.firstOrder 1 (u t) :=
        W1p.ext_value ((W1p.valueL_apply v₁).symm.trans hv₁_eq)
      have hut_val_ae : (fun s ↦ val0L (u_t_raw s)) =ᵐ[volume.restrict (Ioo 0 t)]
          fun s ↦ W1p.value (u_t s).1 := by
        have hut_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hut_ae
        filter_upwards [hut_sub] with s hs
        rw [W1p0.valueL_apply, hs]
      obtain ⟨v₂, hv₂_bd, hv₂_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae ht_pos
        val0L (hut_cont.mono (Icc_subset_Icc_right ht.2)) hut_bdd hut_val_ae
        t (right_mem_Icc.mpr ht_pos.le)
      have hv₂_is : v₂ = u_t t :=
        Subtype.ext (W1p.ext_value ((W1p0.valueL_apply v₂).symm.trans hv₂_eq))
      have hθ_val_ae : (fun s ↦ valL (θ_raw s)) =ᵐ[volume.restrict (Ioo 0 t)]
          fun s ↦ W1p.value (θ s) := by
        have hθ_sub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hθ_ae
        filter_upwards [hθ_sub] with s hs
        rw [W1p.valueL_apply, hs]
      obtain ⟨v₃, hv₃_bd, hv₃_eq⟩ := exists_mem_closedBall_clm_eq_of_continuousOn_ae ht_pos
        valL (hθ_cont.mono (Icc_subset_Icc_right ht.2)) hθ_bdd hθ_val_ae
        t (right_mem_Icc.mpr ht_pos.le)
      have hv₃_is : v₃ = θ t := W1p.ext_value ((W1p.valueL_apply v₃).symm.trans hv₃_eq)
      exact ⟨(hv₁_is ▸ hv₁_bd).trans hM_le, (hv₂_is ▸ hv₂_bd).trans hM_le,
        (hv₃_is ▸ hv₃_bd).trans hM_le⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      ((mul_le_mul_of_nonneg_left hnorms_t.1 (sobolevIntervalConst_nonneg _)).trans_eq
        (by dsimp only [C₁]; ring))
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      ((mul_le_mul_of_nonneg_left hnorms_t.2.1 (sobolevIntervalConst_nonneg _)).trans_eq
        (by dsimp only [C₁]; ring))
  · exact (W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab _ x).trans
      ((mul_le_mul_of_nonneg_left hnorms_t.2.2 (sobolevIntervalConst_nonneg _)).trans_eq
        (by dsimp only [C₁]; ring))

end Papers.arxiv_2303_12522
