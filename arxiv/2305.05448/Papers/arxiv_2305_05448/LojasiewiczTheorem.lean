/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticUniform
import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal
import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Łojasiewicz's Gradient-Flow Convergence Theorem

This module formalizes Łojasiewicz's gradient-flow convergence theorem
(`\label{theorem:Lojasiewicz}`, `main.tex:863-865` of *Robust Implicit Regularization via Weight
Normalization*, `arXiv:2305.05448v4`, which `v4` states for gradient descent
$\partial_t \mathbf{x} = -\nabla \mathcal{L}(\mathbf{x})$) for bounded trajectories of
real-analytic potentials on finite-dimensional real inner product spaces, strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All `PaperLib.Analysis.AnalyticOMinimality` dependencies are kept strictly behind private
imports so downstream modules import only the public convergence theorems.

## Main declarations

- `Papers.arxiv_2305_05448.lojasiewicz_convergence_of_analyticOn_open`
- `Papers.arxiv_2305_05448.lojasiewicz_convergence_neg`
- `Papers.arxiv_2305_05448.lojasiewicz_convergence`

## Source correspondence

- `\label{theorem:Lojasiewicz}` (`main.tex:863-865`): `lojasiewicz_convergence_neg` (matching
  `v4`'s $-\nabla \mathcal{L}(\mathbf{x})$), `lojasiewicz_convergence_of_analyticOn_open` (the
  open-domain variant for trajectories remaining in an analyticity domain), and
  `lojasiewicz_convergence` (the $+\nabla \mathcal{L}(\mathbf{x})$ form).

## Formalization notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace

namespace Papers.arxiv_2305_05448

/-! ### Łojasiewicz's Convergence Theorem -/

section Lojasiewicz

private lemma exists_lojasiewicz_gradient_of_analyticAt_open
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf_an : AnalyticOnNhd ℝ f U)
    {x_star : E} (hx_star : x_star ∈ U) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      Metric.ball x_star r ⊆ U ∧
      ∀ x ∈ Metric.ball x_star r, |f x - f x_star| ^ θ ≤ C * ‖gradient f x‖ := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx_star)
    refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, 1, one_pos, r₀, hr₀_pos, hr₀_sub, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x x_star, sub_self, abs_zero, Real.zero_rpow (by norm_num)]
    exact mul_nonneg zero_le_one (norm_nonneg _)
  · let d : ℕ := Module.finrank ℝ E
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
    let f' : EuclideanSpace ℝ (Fin d) → ℝ := f ∘ e.symm
    let U' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' U
    let toLp2 : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
    let U_pi : Set (Fin d → ℝ) :=
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' U'
    have hU'_open : IsOpen U' := hU.preimage e.symm.continuous
    have hU_pi_open : IsOpen U_pi := hU'_open.preimage toLp2.continuous
    let y₀ : EuclideanSpace ℝ (Fin d) := e x_star
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1
      (hU_pi_open.mem_nhds (by simpa [U_pi, U', y₀] using hx_star : WithLp.ofLp y₀ ∈ U_pi))
    let a : Fin d → ℝ := fun i ↦ y₀ i - r₀ / 2
    let b : Fin d → ℝ := fun i ↦ y₀ i + r₀ / 2
    have hBox_sub : Real.compactBox a b ⊆ U_pi := fun z hz ↦ by
      rw [Real.mem_compactBox_iff] at hz
      refine hr₀_sub ((Metric.mem_ball.trans (dist_pi_lt_iff hr₀_pos)).2 fun i ↦ ?_)
      rw [Real.dist_eq, abs_lt]; dsimp [a, b] at hz; constructor <;> linarith [(hz i).1, (hz i).2]
    let L : (Fin d → ℝ) →L[ℝ] E := e.symm.toContinuousLinearMap.comp toLp2
    have hg_an : AnalyticOnNhd ℝ (fun z : Fin d → ℝ ↦ f' (WithLp.toLp 2 z)) U_pi := by
      change AnalyticOnNhd ℝ (f ∘ L) (L ⁻¹' U); exact hf_an.compContinuousLinearMap
    have hg_box := Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      Real.isExpansion_anDivOMinimalStructure_restrictedAnalyticFamily
      (fun i ↦ by dsimp [a, b]; linarith) hU_pi_open hBox_sub hg_an
    let B_pi : Set (Fin d → ℝ) := {z | ∀ i : Fin d, a i < z i ∧ z i < b i}
    let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, a i < y i ∧ y i < b i}
    have hB_pi_def : Real.anDivOMinimalStructure.IsDefinable B_pi := by
      have h_all : ∀ s : Finset (Fin d), Real.anDivOMinimalStructure.IsDefinable
          {z : Fin d → ℝ | ∀ i ∈ s, a i < z i ∧ z i < b i} := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => exact (Real.OMinimalStructure.IsDefinable.univ _ d).of_eq (by ext z; simp)
        | insert i s _ ih =>
          refine (((Real.OMinimalStructure.IsDefinable.const_lt_coord _ (a i) i).inter
            (Real.OMinimalStructure.IsDefinable.coord_lt_const _ i (b i))).inter ih).of_eq
            (by ext z; simp [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, and_assoc])
      exact (h_all Finset.univ).of_eq (by ext z; simp [B_pi])
    have hB_open : IsOpen B := by
      rw [show B = ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | a i < y i ∧ y i < b i} by
        ext y; simp [B]]
      exact isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous).inter
        (isOpen_lt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
          continuous_const)
    have hB_sub_U' : B ⊆ U' := fun y hy ↦
      hBox_sub (Real.mem_compactBox_iff.2 fun i ↦ ⟨(hy i).1.le, (hy i).2.le⟩)
    have hg_B : Real.anDivOMinimalStructure.IsDefinableFun
        ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' B)
        (fun z ↦ f' (WithLp.toLp 2 z)) :=
      hg_box.mono hB_pi_def fun z hz ↦ Real.mem_compactBox_iff.2 fun i ↦ ⟨(hz i).1.le, (hz i).2.le⟩
    have hy₀_B : y₀ ∈ B := fun i ↦ ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    obtain ⟨θ, hθ, -, hloj⟩ := EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isDefinableFun
      Real.isPolynomiallyBounded_anDivOMinimalStructure hB_open
      (fun y hy ↦
        ((hf_an (e.symm y) (hB_sub_U' hy)).differentiableAt).comp y e.symm.differentiableAt)
      hg_B hy₀_B
    obtain ⟨-, C, hC_pos, δ, hδ_pos, hbound⟩ :=
      EuclideanSpace.hasLocalLojasiewiczGradientAt_iff.1 hloj
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.1 (hB_open.mem_nhds hy₀_B)
    let r : ℝ := min δ δ₁
    have hr_sub : Metric.ball x_star r ⊆ U := fun x hx ↦ by
      have hex : e x ∈ Metric.ball y₀ δ₁ := Metric.mem_ball.2
        ((e.dist_map x x_star).trans_lt ((Metric.mem_ball.1 hx).trans_le (min_le_right _ _)))
      simpa [U'] using hB_sub_U' (hδ₁_sub hex)
    refine ⟨θ, hθ, C, hC_pos, r, lt_min hδ_pos hδ₁_pos, hr_sub, fun x hx ↦ ?_⟩
    have hex_δ : e x ∈ Metric.ball y₀ δ := Metric.mem_ball.2
      ((e.dist_map x x_star).trans_lt ((Metric.mem_ball.1 hx).trans_le (min_le_left _ _)))
    have hgrad_norm : ‖gradient f' (e x)‖ = ‖gradient f x‖ := by
      have hgx : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x)) (e.symm (e x)) := by
        simpa only [e.symm_apply_apply] using
          (hf_an x (hr_sub hx)).differentiableAt.hasGradientAt.hasFDerivAt
      have hfd_f' : HasFDerivAt f'
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (e (gradient f x))) (e x) := by
        convert hgx.comp (e x) e.symm.hasFDerivAt using 1
        ext w; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
        calc ⟪e (gradient f x), w⟫_ℝ = ⟪e (gradient f x), e (e.symm w)⟫_ℝ := by simp
          _ = ⟪gradient f x, e.symm w⟫_ℝ := e.inner_map_map _ _
      rw [(hasGradientAt_iff_hasFDerivAt.2 hfd_f').gradient, e.norm_map]
    simpa only [f', y₀, Function.comp_apply, e.symm_apply_apply,
      hgrad_norm] using hbound (e x) hex_δ

/-- Open-domain variant of Łojasiewicz's convergence theorem: if `f : E → ℝ` is globally
continuous and real-analytic on an open set `U`, and a bounded trajectory `x` of
`x' = -gradient f x` remains in `U` with all asymptotic cluster points in `U`, then `x(t)`
converges to a critical point `x_star ∈ U` of `f`. -/
theorem lojasiewicz_convergence_of_analyticOn_open
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf_an : AnalyticOnNhd ℝ f U) (hf_cont : Continuous f)
    {x : ℝ → E} (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ U)
    (hx_bdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ R)
    (hx_cluster : ∀ p : E, MapClusterPt p Filter.atTop x → p ∈ U)
    (hx_flow : ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradient f (x t)) t) :
    ∃ x_star ∈ U, Filter.Tendsto x Filter.atTop (nhds x_star) ∧ gradient f x_star = 0 := by
  obtain ⟨R, hR⟩ := hx_bdd
  have hmem_ball : Metric.closedBall (0 : E) R ∈ Filter.map x Filter.atTop := by
    rw [Filter.mem_map]
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact hR t ht
  obtain ⟨x_star, _, hclus⟩ :=
    (isCompact_closedBall (0 : E) R).exists_clusterPt (le_principal_iff.2 hmem_ball)
  have hx_star_U : x_star ∈ U := hx_cluster x_star hclus
  have hf_grad : ∀ t ∈ Set.Ici (0 : ℝ), HasGradientAt f (gradient f (x t)) (x t) := fun t ht ↦
    (hf_an (x t) (hx_mem t ht)).differentiableAt.hasGradientAt
  have hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hx_flow t ht).continuousAt.continuousWithinAt
  have hgrad_cont_U : ContinuousOn (gradient f) U := by
    have hfun : gradient f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := rfl
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hf_an.fderiv.continuousOn
  have hgrad_cont : ContinuousOn (fun t ↦ gradient f (x t)) (Set.Ici (0 : ℝ)) :=
    hgrad_cont_U.comp hx_cont fun t ht ↦ hx_mem t ht
  have hfx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ f (x τ)) (-‖gradient f (x t)‖ ^ 2) t :=
    fun t ht ↦ by
      refine ((hf_grad t ht).hasFDerivAt.comp_hasDerivAt t (hx_flow t ht)).congr_deriv ?_
      rw [map_neg, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hfx_cont : ContinuousOn (fun t ↦ f (x t)) (Set.Ici (0 : ℝ)) :=
    hf_cont.comp_continuousOn hx_cont
  have hfx_anti : AntitoneOn (fun t ↦ f (x t)) (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) hfx_cont
      (fun t ht ↦ (hfx_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ ↦ neg_nonpos.2 (sq_nonneg _))
  have hfx_ge : ∀ t ≥ (0 : ℝ), f x_star ≤ f (x t) := fun t ht ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, hs_open, hs_t⟩ := ((Filter.frequently_map.1 (hclus.frequently
      (hf_cont.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self _ hε))))).and_eventually
      (Filter.eventually_ge_atTop t)).exists
    linarith [hfx_anti ht (ht.trans hs_t) hs_t, show f x_star - ε < f (x s) from hs_open]
  have hfx_lim : Filter.Tendsto (fun t ↦ f (x t)) Filter.atTop (nhds (f x_star)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT_open, hT0⟩ := ((Filter.frequently_map.1 (hclus.frequently
      (hf_cont.continuousAt.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))))).and_eventually
      (Filter.eventually_ge_atTop (0 : ℝ))).exists
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hfx_ge t (hT0.trans ht)
    have h2 := hfx_anti hT0 (hT0.trans ht) ht
    constructor <;> linarith [show f (x T) < f x_star + ε from hT_open]
  obtain ⟨θ, hθ, C, hC_pos, r, hr_pos, -, hloj⟩ :=
    exists_lojasiewicz_gradient_of_analyticAt_open hU hf_an hx_star_U
  have hconv : Filter.Tendsto x Filter.atTop (nhds x_star) := by
    by_cases hreach : ∃ T ≥ (0 : ℝ), f (x T) = f x_star
    · obtain ⟨T, hT0, hfx_T⟩ := hreach
      have hfx_const : ∀ t ≥ T, f (x t) = f x_star := fun t ht ↦
        le_antisymm (hfx_T ▸ hfx_anti hT0 (hT0.trans ht) ht) (hfx_ge t (hT0.trans ht))
      have hgrad_zero : ∀ t > T, gradient f (x t) = 0 := fun t ht ↦ by
        have hd0 : HasDerivAt (fun τ ↦ f (x τ)) 0 t :=
          (hasDerivAt_const t (f x_star)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hfx_const s hs.le)
        have heq := (hfx_deriv t (hT0.trans ht.le)).unique hd0
        rwa [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at heq
      have hx_const : ∀ t ≥ T, x t = x T := fun t ht ↦ by
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (hx_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hT0)))
          (fun s hs ↦ by simpa [hgrad_zero s hs.1] using hx_flow s (hT0.trans hs.1.le))
          intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at hint
        exact sub_eq_zero.mp hint.symm
      have hxT_eq : x T = x_star := eq_of_dist_eq_zero (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨t, ht_ball, ht_ge⟩ := ((Filter.frequently_map.1 (hclus.frequently
            (Metric.ball_mem_nhds x_star hε))).and_eventually (Filter.eventually_ge_atTop T)).exists
          rw [← hx_const t ht_ge, zero_add]; exact (Metric.mem_ball.1 ht_ball).le) dist_nonneg)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop T] with t ht
      rw [hx_const t ht, hxT_eq]
    · push Not at hreach
      have hfx_gt : ∀ t ≥ (0 : ℝ), f x_star < f (x t) := fun t ht ↦
        lt_of_le_of_ne (hfx_ge t ht) (Ne.symm (hreach t ht))
      let α : ℝ := 1 - θ
      have hα_pos : 0 < α := sub_pos.2 hθ.2
      let K : ℝ := C / α
      have hK_pos : 0 < K := div_pos hC_pos hα_pos
      let g : ℝ → ℝ := fun t ↦ (f (x t) - f x_star) ^ α
      have hg_nn : ∀ t ≥ (0 : ℝ), 0 ≤ g t := fun t ht ↦
        Real.rpow_nonneg (sub_pos.2 (hfx_gt t ht)).le α
      have hg_deriv : ∀ t ≥ (0 : ℝ),
          HasDerivAt g (α * (f (x t) - f x_star) ^ (-θ) * (-‖gradient f (x t)‖ ^ 2)) t :=
        fun t ht ↦ by
          have hrp := ((hfx_deriv t ht).sub_const (f x_star)).rpow_const (p := α)
            (Or.inl (sub_pos.2 (hfx_gt t ht)).ne')
          convert hrp using 1
          rw [show α - 1 = -θ by dsimp only [α]; ring]
          ring
      have hlen_bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          (∀ s ∈ Icc a b, x s ∈ Metric.ball x_star r) → ‖x b - x a‖ ≤ K * (g a - g b) := by
        intro a b ha0 hab hball
        have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
        have hng_cont : ContinuousOn (fun s ↦ -gradient f (x s)) (uIcc a b) := by
          rw [huIcc]; exact (hgrad_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.2 ha0))).neg
        have hFTC_x := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hx_flow s (ha0.trans (huIcc ▸ hs).1)) hng_cont.intervalIntegrable
        let dg : ℝ → ℝ := fun s ↦ -K * (α * (f (x s) - f x_star) ^ (-θ) * (-‖gradient f (x s)‖ ^ 2))
        have hdg_cont : ContinuousOn dg (uIcc a b) := by
          rw [huIcc]
          have hsub_c : ContinuousOn (fun s ↦ f (x s) - f x_star) (Icc a b) :=
            (hfx_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 ha0))).sub
              continuousOn_const
          exact continuousOn_const.mul ((continuousOn_const.mul (hsub_c.rpow_const fun s hs ↦
            Or.inl (sub_pos.2 (hfx_gt s (ha0.trans hs.1))).ne')).mul
            (((hgrad_cont.mono (Set.Icc_subset_Ici_self.trans
              (Set.Ici_subset_Ici.2 ha0))).norm.pow 2).neg))
        have hFTC_g := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ (hg_deriv s (ha0.trans (huIcc ▸ hs).1)).const_mul (-K))
          hdg_cont.intervalIntegrable
        have hmono : (∫ s in a..b, ‖-gradient f (x s)‖) ≤ ∫ s in a..b, dg s := by
          refine intervalIntegral.integral_mono_on hab hng_cont.norm.intervalIntegrable
            hdg_cont.intervalIntegrable fun s hs ↦ ?_
          have hsub_pos : 0 < f (x s) - f x_star := sub_pos.2 (hfx_gt s (ha0.trans hs.1))
          have hloj_s := hloj (x s) (hball s hs); rw [abs_of_pos hsub_pos] at hloj_s
          have hrp_pos : 0 < (f (x s) - f x_star) ^ θ := Real.rpow_pos_of_pos hsub_pos θ
          rw [norm_neg, show dg s = C * (f (x s) - f x_star) ^ (-θ) * ‖gradient f (x s)‖ ^ 2 by
            dsimp only [dg, K]; field_simp [hα_pos.ne'], Real.rpow_neg hsub_pos.le θ]
          have hmul : ‖gradient f (x s)‖ * (f (x s) - f x_star) ^ θ ≤
            C * ‖gradient f (x s)‖ ^ 2 := by
            nlinarith [norm_nonneg (gradient f (x s))]
          calc ‖gradient f (x s)‖
              = (‖gradient f (x s)‖ * (f (x s) - f x_star) ^ θ) *
                  ((f (x s) - f x_star) ^ θ)⁻¹ := by rw [mul_inv_cancel_right₀ hrp_pos.ne']
            _ ≤ (C * ‖gradient f (x s)‖ ^ 2) * ((f (x s) - f x_star) ^ θ)⁻¹ :=
                mul_le_mul_of_nonneg_right hmul (inv_pos.2 hrp_pos).le
            _ = C * ((f (x s) - f x_star) ^ θ)⁻¹ * ‖gradient f (x s)‖ ^ 2 := by ring
        calc ‖x b - x a‖ ≤ ∫ s in a..b, ‖-gradient f (x s)‖ :=
              hFTC_x ▸ intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ s in a..b, dg s := hmono
          _ = K * (g a - g b) := by rw [hFTC_g]; ring
      have hKg_lim : Filter.Tendsto (fun t ↦ K * g t) Filter.atTop (nhds 0) := by
        have hg0 : Filter.Tendsto (fun t ↦ (f (x t) - f x_star) ^ α) Filter.atTop
            (nhds ((0 : ℝ) ^ α)) :=
          (Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp
            (by simpa using hfx_lim.sub_const (f x_star))
        rw [Real.zero_rpow hα_pos.ne'] at hg0
        simpa [g] using tendsto_const_nhds.mul hg0
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hKg_lim (r / 4) (by positivity)
      obtain ⟨t₁, ht₁_ball, ht₁_ge⟩ := ((Filter.frequently_map.1
        (hclus.frequently (Metric.ball_mem_nhds x_star (half_pos hr_pos)))).and_eventually
        (Filter.eventually_ge_atTop (max (0 : ℝ) T₁))).exists
      have ht₁_0 : 0 ≤ t₁ := (le_max_left _ _).trans ht₁_ge
      have hKg_t₁ : K * g t₁ < r / 4 := by
        have h1 := hT₁ t₁ ((le_max_right _ _).trans ht₁_ge)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_pos.le (hg_nn t₁ ht₁_0))] at h1
      have hstay : ∀ t ≥ t₁, x t ∈ Metric.ball x_star r := by
        by_contra hnot
        push Not at hnot
        obtain ⟨t₀, ht₀_ge, ht₀_not⟩ := hnot
        let S : Set ℝ := {s ∈ Set.Ici t₁ | 3 * r / 4 ≤ ‖x s - x_star‖}
        have hS_ne : S.Nonempty := ⟨t₀, ht₀_ge, by
          have : r ≤ ‖x t₀ - x_star‖ := by simpa [Metric.mem_ball, dist_eq_norm] using ht₀_not
          linarith⟩
        have hS_bdd : BddBelow S := ⟨t₁, fun _ h ↦ h.1⟩
        have hS_closed : IsClosed S :=
          (((hx_cont.mono (Set.Ici_subset_Ici.2 ht₁_0)).sub
            continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
        let t₂ : ℝ := sInf S
        have ht₂_mem : t₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have h1 : ‖x t₁ - x_star‖ < r / 2 := by
          simpa [dist_eq_norm] using Metric.mem_ball.1 ht₁_ball
        have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_mem.1 fun heq ↦
          by linarith [show 3 * r / 4 ≤ ‖x t₁ - x_star‖ from heq ▸ ht₂_mem.2]
        have hIco : ∀ s ∈ Ico t₁ t₂, ‖x s - x_star‖ < 3 * r / 4 := fun s hs ↦ by
          by_contra! hle; exact (not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hle⟩)) hs.2
        have hdist_t₂ : ‖x t₂ - x_star‖ ≤ 3 * r / 4 := by
          have hne : (𝓝[Ico t₁ t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1
            (closure_Ico ht₁_lt_t₂.ne ▸ right_mem_Icc.2 ht₁_lt_t₂.le)
          exact le_of_tendsto ((((hx_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.2 ht₁_0))).sub continuousOn_const).norm t₂
            (right_mem_Icc.2 ht₁_lt_t₂.le)).mono_left (nhdsWithin_mono _ Set.Ico_subset_Icc_self))
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco s hs).le)
        have hlen := hlen_bound t₁ t₂ ht₁_0 ht₁_lt_t₂.le fun s hs ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · linarith
          · linarith [hIco s ⟨hs.1, hlt⟩]
        have hsub : K * (g t₁ - g t₂) ≤ K * g t₁ :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (hg_nn t₂ (ht₁_0.trans ht₁_lt_t₂.le))) hK_pos.le
        have htri : ‖x t₂ - x_star‖ ≤ ‖x t₂ - x t₁‖ + ‖x t₁ - x_star‖ := by
          simpa [dist_eq_norm] using dist_triangle (x t₂) (x t₁) x_star
        linarith [ht₂_mem.2]
      have hCauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 hKg_lim (ε / 2) (half_pos hε)
        have hstep : ∀ a b : ℝ, max t₁ T₂ ≤ a → a ≤ b → dist (x a) (x b) < ε := fun a b ha hab ↦ by
          have ha_t₁ : t₁ ≤ a := (le_max_left _ _).trans ha
          have ha_0 : 0 ≤ a := ht₁_0.trans ha_t₁
          have hlen := hlen_bound a b ha_0 hab fun s hs ↦ hstay s (ha_t₁.trans hs.1)
          have hsub : K * (g a - g b) ≤ K * g a :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (hg_nn b (ha_0.trans hab))) hK_pos.le
          have hKg_a : K * g a < ε / 2 := by
            have h1 := hT₂ a ((le_max_right _ _).trans ha)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_pos.le (hg_nn a ha_0))] at h1
          rw [dist_comm, dist_eq_norm]
          exact (hlen.trans hsub).trans_lt (hKg_a.trans (half_lt_self hε))
        refine ⟨max t₁ T₂, fun a ha b hb ↦ ?_⟩
        rcases le_total a b with hab | hba
        · exact hstep a b ha hab
        · rw [dist_comm]; exact hstep b a hb hba
      obtain ⟨y_star, hy_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
      have hy_eq : y_star = x_star := eq_of_dist_eq_zero (le_antisymm
        (le_of_forall_pos_le_add fun ε hε ↦ by
          obtain ⟨t, ht_ball, ht_y⟩ := ((Filter.frequently_map.1 (hclus.frequently
            (Metric.ball_mem_nhds x_star (half_pos hε)))).and_eventually
            (hy_lim.eventually (Metric.ball_mem_nhds y_star (half_pos hε)))).exists
          linarith [Metric.mem_ball.1 ht_y, Metric.mem_ball.1 ht_ball,
            dist_triangle y_star (x t) x_star, dist_comm (x t) y_star]) dist_nonneg)
      exact hy_eq ▸ hy_lim
  refine ⟨x_star, hx_star_U, hconv, ?_⟩
  by_contra hgrad_ne
  let δ : ℝ := ‖gradient f x_star‖ ^ 2 / 2
  have hδ_pos : 0 < δ := half_pos (sq_pos_of_pos (norm_pos_iff.2 hgrad_ne))
  have hgrad_lim : Filter.Tendsto (fun t ↦ ‖gradient f (x t)‖ ^ 2) Filter.atTop
      (nhds (‖gradient f x_star‖ ^ 2)) :=
    (((hgrad_cont_U x_star hx_star_U).continuousAt (hU.mem_nhds hx_star_U)).norm.pow 2).tendsto.comp
      hconv
  obtain ⟨T, hT_bound⟩ := Filter.eventually_atTop.1
    ((hgrad_lim.eventually (Ici_mem_nhds (half_lt_self
      (sq_pos_of_pos (norm_pos_iff.2 hgrad_ne))))).and (Filter.eventually_ge_atTop (0 : ℝ)))
  have hT0 : 0 ≤ T := (hT_bound T le_rfl).2
  let S : ℝ := T + (f (x T) - f x_star + 1) / δ
  have hfx_T : f x_star ≤ f (x T) := hfx_ge T hT0
  have hTS : T ≤ S := by
    have : 0 ≤ (f (x T) - f x_star + 1) / δ := div_nonneg (by linarith) hδ_pos.le
    linarith
  have hderiv_comp : ∀ t ∈ uIcc T S,
      HasDerivAt (fun τ ↦ f (x τ)) (-‖gradient f (x t)‖ ^ 2) t := fun t ht ↦ by
    rw [uIcc_of_le hTS] at ht
    have ht0 : 0 ≤ t := hT0.trans ht.1
    refine ((hf_grad t ht0).hasFDerivAt.comp_hasDerivAt t (hx_flow t ht0)).congr_deriv ?_
    rw [map_neg, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hcont_norm : ContinuousOn (fun t ↦ -‖gradient f (x t)‖ ^ 2) (uIcc T S) := by
    rw [uIcc_of_le hTS]
    exact ((hgrad_cont.mono
      (Set.Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT0))).norm.pow 2).neg
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp hcont_norm.intervalIntegrable
  have hint_le : (∫ t in T..S, (-‖gradient f (x t)‖ ^ 2)) ≤ ∫ _t in T..S, (-δ) := by
    refine intervalIntegral.integral_mono_on hTS hcont_norm.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ ?_
    exact neg_le_neg (hT_bound t ht.1).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hcancel : (S - T) * -δ = -(f (x T) - f x_star + 1) := by
    dsimp only [S]
    field_simp [hδ_pos.ne']
    ring
  rw [hFTC, hcancel] at hint_le
  have hS0 : 0 ≤ S := hT0.trans hTS
  linarith [hfx_ge S hS0]

/-- Global Łojasiewicz gradient-flow convergence theorem (`\label{theorem:Lojasiewicz}`,
Theorem 4 of Bah–Rauhut–Terstiege–Westdickenberg 2021, `main.tex:863-865`) for bounded
solutions of `x'(t) = -gradient f (x t)`. -/
theorem lojasiewicz_convergence_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {x : ℝ → E} (hx_bdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ R)
    (hx_flow : ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradient f (x t)) t) :
    ∃ x_star : E, Filter.Tendsto x Filter.atTop (nhds x_star) ∧ gradient f x_star = 0 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf z trivial).continuousAt
  obtain ⟨x_star, _, hlim, hgrad⟩ := lojasiewicz_convergence_of_analyticOn_open isOpen_univ hf
    hf_cont (fun _ _ ↦ trivial) hx_bdd (fun _ _ ↦ trivial) hx_flow
  exact ⟨x_star, hlim, hgrad⟩

/-- Global Łojasiewicz gradient-flow convergence theorem (gradient-ascent companion to
`\label{theorem:Lojasiewicz}`) for bounded solutions of `x'(t) = gradient f (x t)`. -/
theorem lojasiewicz_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {x : ℝ → E} (hx_bdd : ∃ R : ℝ, ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ R)
    (hx_flow : ∀ t ≥ (0 : ℝ), HasDerivAt x (gradient f (x t)) t) :
    ∃ x_star : E, Filter.Tendsto x Filter.atTop (nhds x_star) ∧ gradient f x_star = 0 := by
  have hgrad_neg : ∀ z : E, gradient (-f) z = -gradient f z := fun z ↦ by
    have hfd : fderiv ℝ (-f) z = -fderiv ℝ f z := fderiv_neg
    simp [gradient, hfd]
  have hx_flow_neg : ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradient (-f) (x t)) t := fun t ht ↦ by
    rw [hgrad_neg, neg_neg]
    exact hx_flow t ht
  obtain ⟨x_star, hlim, hgrad0⟩ := lojasiewicz_convergence_neg hf.neg hx_bdd hx_flow_neg
  rw [hgrad_neg, neg_eq_zero] at hgrad0
  exact ⟨x_star, hlim, hgrad0⟩

end Lojasiewicz

end Papers.arxiv_2305_05448
