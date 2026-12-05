module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v1), https://arxiv.org/abs/2310.12680v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.LossBounds

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Optimization and Training Loss Analysis for Multi-Head Attention

Segment-wise Taylor bounds, local self-bounded weak convexity and generalized local
quasi-convexity (GLQC), gradient-descent descent lemmas, step-wise regret inductions, uniform
iterate-norm bounds, and convergence guarantees for gradient descent on multi-head self-attention
under logistic empirical risk and leave-one-out risk.

## Main declarations

* `exists_taylor_segment_eq`, `taylor_segment_upper_le`, `exists_taylor_segment_lower_ge`:
  Exact second-order Taylor remainder along line segments and induced upper/lower quadratic bounds.
* `glqc_of_selfBounded_weakConvex`, `prop_glqc_empiricalRisk`, `prop_glqc_looEmpiricalRisk`:
  Generalized local quasi-convexity from local self-bounded weak convexity.
* `descent_lemma`, `descent_lemma_loo`: Step-wise gradient-descent decrease under local smoothness.
* `train_step_ineq`, `train_induction`, `train_induction2` (and `_loo` variants):
  Regret inequalities along gradient-descent trajectories.
* `iterate_norm_bound_of_bound`, `iterate_norm_bound` (and `_loo` variants):
  Uniform iterate distance bounds $\|\widetilde{\boldsymbol{\theta}}_k -
  \widetilde{\boldsymbol{\theta}}\| \le 3 B$ under head-count overparameterization.
* `thm_train_of_bound`, `thm_train`, `thm_train_loo_of_bound`, `sum_empiricalRisk_range_le`,
  `sum_looEmpiricalRisk_range_le`, `coro_train_interpol`: Optimization convergence rates,
  trajectory risk sums, and realizability corollaries.

## Source correspondence

* `training_analysis.tex`: Proposition `prop:GLQCapp`, Lemma
  `lem:descent`, Lemma `lem:train_induction`, Lemma `lem:train_induction2`, Lemma
  `lem:iteratenormbound`, Theorem `thm:train appendix`, and Corollary `coro:train interpol`.
* `general_train_gen_results.tex`: Theorem `thm:train`.
* `proof_sketch.tex`: Section `Training analysis`.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace

/-! ### 1. Segment Taylor Expansions and Generalized Local Quasi-Convexity -/

private lemma lineParam_eq_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x₁ : E) (t : ℝ) : (1 - t) • x₀ + t • x₁ = x₀ + t • (x₁ - x₀) := by
  module

private lemma hasDerivAt_lineParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x₁ : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) (x₁ - x₀) t := by
  have h : (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) = fun s : ℝ ↦ x₀ + s • (x₁ - x₀) :=
    funext (lineParam_eq_add_smul x₀ x₁)
  rw [h]
  simpa using (((hasDerivAt_id t).smul_const (x₁ - x₀)).const_add x₀)

private lemma contDiff_lineParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x₁ : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) := by
  have h : (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) = fun s : ℝ ↦ x₀ + s • (x₁ - x₀) :=
    funext (lineParam_eq_add_smul x₀ x₁)
  rw [h]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma deriv_lineComp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x₀ x₁ : E) (t : ℝ) :
    deriv (fun s : ℝ ↦ f ((1 - s) • x₀ + s • x₁)) t =
      ⟪gradient f ((1 - t) • x₀ + t • x₁), x₁ - x₀⟫_ℝ := by
  have hg : HasGradientAt f (gradient f ((1 - t) • x₀ + t • x₁)) ((1 - t) • x₀ + t • x₁) :=
    ((hf.differentiable (by decide)) _).hasGradientAt
  have hfd : HasFDerivAt f
      (InnerProductSpace.toDual ℝ E (gradient f ((1 - t) • x₀ + t • x₁)))
      ((1 - t) • x₀ + t • x₁) :=
    hasGradientAt_iff_hasFDerivAt.mp hg
  have hcomp : HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x₀ + s • x₁))
      ⟪gradient f ((1 - t) • x₀ + t • x₁), x₁ - x₀⟫_ℝ t :=
    (hfd.comp_hasDerivAt t (hasDerivAt_lineParam x₀ x₁ t)).congr_deriv
      InnerProductSpace.toDual_apply_apply
  exact hcomp.deriv

private lemma iteratedDeriv_two_lineComp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x₀ x₁ : E) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ f ((1 - s) • x₀ + s • x₁)) t =
      ⟪TauCeti.hessianOperator f ((1 - t) • x₀ + t • x₁) (x₁ - x₀), x₁ - x₀⟫_ℝ := by
  set γ : ℝ → E := fun s ↦ (1 - s) • x₀ + s • x₁
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_lineParam x₀ x₁
  have hderiv : deriv γ = fun _ ↦ x₁ - x₀ := funext fun s ↦ (hasDerivAt_lineParam x₀ x₁ s).deriv
  have hderiv2 : iteratedDeriv 2 γ t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv, deriv_const]
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := f) (γ := γ) (t := t)
    hf.contDiffAt hγ_cd.contDiffAt
  change iteratedDeriv 2 (f ∘ γ) t = _
  rw [hcomp, hderiv, hderiv2, map_zero, add_zero, TauCeti.inner_hessianOperator_left]

/-- Second-order Lagrange Taylor identity along the line segment $[x_0, x_1]$ in a real Hilbert
space. -/
theorem exists_taylor_segment_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x₀ x₁ : E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      f x₁ = f x₀ + ⟪gradient f x₀, x₁ - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁) (x₁ - x₀), x₁ - x₀⟫_ℝ := by
  set g : ℝ → ℝ := fun s ↦ f ((1 - s) • x₀ + s • x₁)
  have hg_cd : ContDiff ℝ (1 + 1 : ℕ) g := hf.comp (contDiff_lineParam x₀ x₁)
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := (0 : ℝ)) (x := (1 : ℝ))
      (n := 1) zero_ne_one hg_cd.contDiffOn with ⟨α, hα, hrem⟩
  have hα' : α ∈ Set.Ioo (0 : ℝ) 1 := by simpa [Set.uIoo_of_le (zero_le_one' ℝ)] using hα
  have htv : taylorWithinEval g 1 (Set.uIcc (0 : ℝ) 1) 0 1 = g 0 + deriv g 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one,
      Set.uIcc_of_le (zero_le_one' ℝ)]
    have h0 : iteratedDerivWithin 0 g (Set.Icc (0 : ℝ) 1) 0 = g 0 := by
      simp [iteratedDerivWithin_zero]
    have h1 : iteratedDerivWithin 1 g (Set.Icc (0 : ℝ) 1) 0 = deriv g 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        ((hg_cd.of_le (by norm_num)).contDiffAt) (Set.left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_one]
    rw [h0, h1]; norm_num
  have hg0 : g 0 = f x₀ := by simp [g]
  have hg1 : g 1 = f x₁ := by simp [g]
  have hdg0 : deriv g 0 = ⟪gradient f x₀, x₁ - x₀⟫_ℝ := by simpa [g] using deriv_lineComp hf x₀ x₁ 0
  have hd2 : iteratedDeriv 2 g α =
      ⟪TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁) (x₁ - x₀), x₁ - x₀⟫_ℝ :=
    iteratedDeriv_two_lineComp hf x₀ x₁ α
  refine ⟨α, hα', ?_⟩
  rw [htv, hg0, hg1, hdg0, hd2] at hrem
  have hfact : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [sub_zero, one_pow, mul_one, hfact] at hrem
  linarith

/-- Quadratic upper bound along a line segment from a uniform Hessian operator-norm bound. -/
theorem taylor_segment_upper_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ x₁ : E} {L : ℝ}
    (hL : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁)‖ ≤ L) :
    f x₁ ≤ f x₀ + ⟪gradient f x₀, x₁ - x₀⟫_ℝ + (L / 2) * ‖x₁ - x₀‖ ^ 2 := by
  rcases exists_taylor_segment_eq hf x₀ x₁ with ⟨α, hα, heq⟩
  have hα' : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα
  have hcs := real_inner_le_norm
    (TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁) (x₁ - x₀)) (x₁ - x₀)
  have hop := (TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁)).le_opNorm (x₁ - x₀)
  have hmul := mul_le_mul_of_nonneg_right
    (le_trans hop (mul_le_mul_of_nonneg_right (hL α hα') (norm_nonneg _))) (norm_nonneg (x₁ - x₀))
  have hquad : ⟪TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁) (x₁ - x₀), x₁ - x₀⟫_ℝ ≤
      L * ‖x₁ - x₀‖ ^ 2 := le_trans hcs (hmul.trans_eq (by ring))
  linarith

/-- Second-order segment lower bound using the minimum Hessian eigenvalue in finite dimensions. -/
theorem exists_taylor_segment_lower_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x₀ x₁ : E) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      f x₀ + ⟪gradient f x₀, x₁ - x₀⟫_ℝ +
        (1 / 2 : ℝ) * minHessianEigenval f ((1 - α) • x₀ + α • x₁) * ‖x₁ - x₀‖ ^ 2 ≤ f x₁ := by
  rcases exists_taylor_segment_eq hf x₀ x₁ with ⟨α, hα, heq⟩
  have hmin : minHessianEigenval f ((1 - α) • x₀ + α • x₁) * ‖x₁ - x₀‖ ^ 2 ≤
      ⟪TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁) (x₁ - x₀), x₁ - x₀⟫_ℝ := by
    rw [minHessianEigenval_def, real_inner_comm]
    exact ContinuousLinearMap.subspaceMinEigenvalue_mul_norm_sq_le
      (TauCeti.hessianOperator f ((1 - α) • x₀ + α • x₁)) ⊤ Submodule.mem_top
  exact ⟨α, hα, by linarith⟩

/-- Generalized local quasi-convexity (GLQC) for any nonnegative $C^2$ function satisfying local
self-bounded weak convexity along $[x_1, x_2]$ with $2 \kappa \|x_1 - x_2\|^2 \le 1$. -/
theorem glqc_of_selfBounded_weakConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x₁ x₂ : E} {κ : ℝ} (hκ : 0 ≤ κ)
    (hf_nn : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f ((1 - α) • x₁ + α • x₂))
    (hcurve : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      -κ * f ((1 - α) • x₁ + α • x₂) * ‖x₁ - x₂‖ ^ 2 ≤
        ⟪TauCeti.hessianOperator f ((1 - α) • x₁ + α • x₂) (x₁ - x₂), x₁ - x₂⟫_ℝ)
    (hclose : 2 * κ * ‖x₁ - x₂‖ ^ 2 ≤ 1) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - α) • x₁ + α • x₂) ≤ (4 / 3 : ℝ) * max (f x₁) (f x₂) := by
  set g : ℝ → ℝ := fun t ↦ f ((1 - t) • x₁ + t • x₂)
  have hg_cd : ContDiff ℝ 2 g := hf.comp (contDiff_lineParam x₁ x₂)
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      hg_cd.continuous.continuousOn with ⟨t₀, ht₀, hmax⟩
  set M : ℝ := g t₀
  have hM_nn : 0 ≤ M := le_trans (hf_nn 0 (Set.left_mem_Icc.mpr zero_le_one))
    (hmax (Set.left_mem_Icc.mpr zero_le_one))
  set c : ℝ := (1 / 2 : ℝ) * κ * ‖x₁ - x₂‖ ^ 2 * M
  have hc_nn : 0 ≤ c := by positivity
  set h : ℝ → ℝ := fun t ↦ g t + c * (t - 1 / 2) ^ 2
  have hquad_cd : ContDiff ℝ 2 (fun t : ℝ ↦ c * (t - 1 / 2) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hh_cd : ContDiff ℝ 2 h := hg_cd.add hquad_cd
  have hquad_d2 : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ c * (s - 1 / 2) ^ 2)) t = 2 * c := fun t ↦ by
    have hd1 : deriv (fun s : ℝ ↦ c * (s - 1 / 2) ^ 2) = fun s : ℝ ↦ 2 * c * (s - 1 / 2) := by
      ext s
      exact (((hasDerivAt_id s).sub_const (1 / 2)).pow 2 |>.const_mul c).deriv.trans
        (by simp only [id_eq]; ring)
    rw [hd1]
    exact (((hasDerivAt_id t).sub_const (1 / 2)).const_mul (2 * c)).congr_deriv (by ring) |>.deriv
  have hh_d2_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (deriv^[2] h) t := by
    intro t ht
    change 0 ≤ deriv (deriv h) t
    have hderiv_add : deriv h = deriv g + deriv (fun u : ℝ ↦ c * (u - 1 / 2) ^ 2) :=
      funext fun s ↦ deriv_add ((hg_cd.differentiable (by decide)) s)
        ((hquad_cd.differentiable (by decide)) s)
    have hd1_g : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg_cd).2.2
    have hd1_q : ContDiff ℝ 1 (deriv (fun u : ℝ ↦ c * (u - 1 / 2) ^ 2)) :=
      (contDiff_succ_iff_deriv.mp hquad_cd).2.2
    rw [hderiv_add, deriv_add ((hd1_g.differentiable (by decide)) t)
      ((hd1_q.differentiable (by decide)) t), hquad_d2 t]
    have hg_d2 : deriv (deriv g) t =
        ⟪TauCeti.hessianOperator f ((1 - t) • x₁ + t • x₂) (x₁ - x₂), x₁ - x₂⟫_ℝ := by
      have hid := iteratedDeriv_two_lineComp hf x₁ x₂ t
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hid
      change deriv (deriv g) t = _
      rw [hid, show x₂ - x₁ = -(x₁ - x₂) by abel, map_neg, inner_neg_left, inner_neg_right,
        neg_neg]
    have hcurv_t := hcurve t ht
    rw [hg_d2]
    have hc2 : 2 * c = κ * ‖x₁ - x₂‖ ^ 2 * M := by dsimp only [c]; ring
    have hdiff_nn : 0 ≤ κ * ‖x₁ - x₂‖ ^ 2 * (M - g t) :=
      mul_nonneg (mul_nonneg hκ (sq_nonneg _)) (sub_nonneg.mpr (hmax ht))
    change -κ * g t * ‖x₁ - x₂‖ ^ 2 ≤ _ at hcurv_t
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) h :=
    convexOn_of_deriv2_nonneg' (convex_Icc 0 1) (hh_cd.differentiable (by decide)).differentiableOn
      ((((contDiff_succ_iff_deriv (n := 1)).mp hh_cd).2.2).differentiable
        (by decide)).differentiableOn hh_d2_nn
  have hM_le : M ≤ max (f x₁) (f x₂) + (1 / 8 : ℝ) * κ * ‖x₁ - x₂‖ ^ 2 * M := by
    have hpt := hconv.le_max_of_mem_Icc (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) ht₀
    have h0_eq : h 0 = f x₁ + (1 / 8 : ℝ) * κ * ‖x₁ - x₂‖ ^ 2 * M := by
      simp only [h, g, c, sub_zero, one_smul, zero_smul, add_zero]; ring
    have h1_eq : h 1 = f x₂ + (1 / 8 : ℝ) * κ * ‖x₁ - x₂‖ ^ 2 * M := by
      simp only [h, g, c, sub_self, zero_smul, one_smul, zero_add]; ring
    rw [h0_eq, h1_eq, max_add_add_right] at hpt
    have hsq : 0 ≤ c * (t₀ - 1 / 2) ^ 2 := mul_nonneg hc_nn (sq_nonneg _)
    dsimp only [M, h] at hpt ⊢; linarith
  have hshrink : (1 / 8 : ℝ) * κ * ‖x₁ - x₂‖ ^ 2 * M ≤ (1 / 16 : ℝ) * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM_nn
  intro α hα
  exact le_trans (hmax hα) (by linarith)

/-- GLQC from a minimum Hessian eigenvalue bound in finite-dimensional Hilbert spaces. -/
theorem glqc_of_minHessianEigenval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x₁ x₂ : E} {κ : ℝ} (hκ : 0 ≤ κ)
    (hf_nn : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f ((1 - α) • x₁ + α • x₂))
    (hmin : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      -κ * f ((1 - α) • x₁ + α • x₂) ≤ minHessianEigenval f ((1 - α) • x₁ + α • x₂))
    (hclose : 2 * κ * ‖x₁ - x₂‖ ^ 2 ≤ 1) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      f ((1 - α) • x₁ + α • x₂) ≤ (4 / 3 : ℝ) * max (f x₁) (f x₂) := by
  refine glqc_of_selfBounded_weakConvex hf hκ hf_nn (fun α hα ↦ ?_) hclose
  have hsub := ContinuousLinearMap.subspaceMinEigenvalue_mul_norm_sq_le
    (TauCeti.hessianOperator f ((1 - α) • x₁ + α • x₂)) (⊤ : Submodule ℝ E) (u := x₁ - x₂)
    Submodule.mem_top
  rw [← minHessianEigenval_def, real_inner_comm] at hsub
  have hmul := mul_le_mul_of_nonneg_right (hmin α hα) (sq_nonneg ‖x₁ - x₂‖)
  linarith

private lemma generic_glqc {H T d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ₁ θ₂ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2 ≤ Real.sqrt H) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, f ((1 - α) • θ₁ + α • θ₂) ≤ (4 / 3 : ℝ) * max (f θ₁) (f θ₂) := by
  by_cases hHz : H = 0
  · subst hHz
    have heq : θ₁ = θ₂ := Subsingleton.elim _ _; subst heq
    intro α _
    rw [show (1 - α) • θ₁ + α • θ₁ = θ₁ by rw [← add_smul, sub_add_cancel, one_smul], max_self]
    linarith [hf_nn θ₁]
  · have hHpos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHz))
    set κ : ℝ := (Real.sqrt H)⁻¹ * max (beta3 R θ₁) (beta3 R θ₂)
    have hκ : 0 ≤ κ := mul_nonneg (by positivity) (le_max_of_le_left (beta3_nonneg hR0 θ₁))
    have hclose : 2 * κ * ‖θ₁ - θ₂‖ ^ 2 ≤ 1 := by
      dsimp only [κ]
      rw [show 2 * ((Real.sqrt H)⁻¹ * max (beta3 R θ₁) (beta3 R θ₂)) * ‖θ₁ - θ₂‖ ^ 2 =
          (2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2) / Real.sqrt H by ring]
      exact (div_le_one hHpos).mpr hH
    refine glqc_of_minHessianEigenval hf_cd hκ (fun α _ ↦ hf_nn _) (fun α hα ↦ ?_) hclose
    have hge := hf_min ((1 - α) • θ₁ + α • θ₂)
    have hseg := beta3_convex_combo_le hR0 θ₁ θ₂ hα.1 hα.2
    have hL := hf_nn ((1 - α) • θ₁ + α • θ₂)
    have hmul : (Real.sqrt H)⁻¹ * beta3 R ((1 - α) • θ₁ + α • θ₂) * f ((1 - α) • θ₁ + α • θ₂) ≤
        κ * f ((1 - α) • θ₁ + α • θ₂) := by dsimp only [κ]; gcongr
    linarith

/-- Generalized local quasi-convexity (GLQC) for `empiricalRisk`. -/
theorem prop_glqc_empiricalRisk {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ₁ θ₂ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2 ≤ Real.sqrt H) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      empiricalRisk S ((1 - α) • θ₁ + α • θ₂) ≤
        (4 / 3 : ℝ) * max (empiricalRisk S θ₁) (empiricalRisk S θ₂) :=
  generic_glqc (by linarith [(isBoundedSampleSet_iff.mp hS).1]) (contDiff_empiricalRisk S)
    (empiricalRisk_nonneg S) (minHessianEigenval_empiricalRisk_ge_beta3 hS) hH

/-- Symmetric $\alpha \theta_1 + (1 - \alpha)\theta_2$ parameterization of GLQC for
`empiricalRisk`. -/
theorem prop_glqc_empiricalRisk' {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ₁ θ₂ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2 ≤ Real.sqrt H) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      empiricalRisk S (α • θ₁ + (1 - α) • θ₂) ≤
        (4 / 3 : ℝ) * max (empiricalRisk S θ₁) (empiricalRisk S θ₂) := by
  intro α hα
  rw [add_comm]
  rw [max_comm (beta3 R θ₁) (beta3 R θ₂), norm_sub_rev] at hH
  simpa [max_comm] using prop_glqc_empiricalRisk hS hH α hα

/-- Generalized local quasi-convexity (GLQC) for `looEmpiricalRisk`. -/
theorem prop_glqc_looEmpiricalRisk {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) {θ₁ θ₂ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2 ≤ Real.sqrt H) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      looEmpiricalRisk S i ((1 - α) • θ₁ + α • θ₂) ≤
        (4 / 3 : ℝ) * max (looEmpiricalRisk S i θ₁) (looEmpiricalRisk S i θ₂) :=
  generic_glqc (by linarith [(isBoundedSampleSet_iff.mp hS).1]) (contDiff_looEmpiricalRisk S i)
    (looEmpiricalRisk_nonneg S i) (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) hH

/-- Symmetric $\alpha \theta_1 + (1 - \alpha)\theta_2$ parameterization of GLQC for
`looEmpiricalRisk`. -/
theorem prop_glqc_looEmpiricalRisk' {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (i : Fin n) {θ₁ θ₂ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ₁) (beta3 R θ₂) * ‖θ₁ - θ₂‖ ^ 2 ≤ Real.sqrt H) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1,
      looEmpiricalRisk S i (α • θ₁ + (1 - α) • θ₂) ≤
        (4 / 3 : ℝ) * max (looEmpiricalRisk S i θ₁) (looEmpiricalRisk S i θ₂) := by
  intro α hα
  rw [add_comm]
  rw [max_comm (beta3 R θ₁) (beta3 R θ₂), norm_sub_rev] at hH
  simpa [max_comm] using prop_glqc_looEmpiricalRisk hS i hH α hα

/-! ### 2. Descent Lemma and Step-Wise Regret Induction -/

/-- General descent lemma for any $C^2$ objective whose Hessian norm is bounded by $L$ on the
gradient-descent segment $[x, x - \eta \nabla f(x)]$ with $\eta L \le 1$. -/
theorem descent_lemma_of_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) {η L : ℝ}
    (hη : 0 ≤ η) (hηL : η * L ≤ 1)
    (hL : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖TauCeti.hessianOperator f ((1 - α) • x + α • (x - η • gradient f x))‖ ≤ L) :
    f (x - η • gradient f x) ≤ f x - (η / 2) * ‖gradient f x‖ ^ 2 := by
  have ht := taylor_segment_upper_le hf hL
  have hdiff : (x - η • gradient f x) - x = -(η • gradient f x) := by abel
  have hinner : ⟪gradient f x, (x - η • gradient f x) - x⟫_ℝ = -η * ‖gradient f x‖ ^ 2 := by
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : ‖(x - η • gradient f x) - x‖ ^ 2 = η ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη, mul_pow]
  rw [hinner, hnorm] at ht
  have hnonneg : 0 ≤ (η / 2) * (1 - η * L) * ‖gradient f x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hηL)) (sq_nonneg _)
  linarith

/-- One-step descent lemma for `empiricalRisk` at an arbitrary parameter vector. -/
theorem descent_lemma_step {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 ≤ η)
    (hstep : η * max (beta2 R θ) (beta2 R (θ - η • gradient (empiricalRisk S) θ)) ≤ 1) :
    empiricalRisk S (θ - η • gradient (empiricalRisk S) θ) ≤
      empiricalRisk S θ - (η / 2) * ‖gradient (empiricalRisk S) θ‖ ^ 2 := by
  have hR0 : 0 ≤ R := by linarith [(isBoundedSampleSet_iff.mp hS).1]
  refine descent_lemma_of_contDiff (contDiff_empiricalRisk S) θ hη hstep fun α hα ↦ ?_
  exact le_trans (norm_hessianOperator_empiricalRisk_le_beta2 hS _)
    (beta2_convex_combo_le hR0 θ _ hα.1 hα.2)

/-- Step-wise descent lemma for `gdIterate` on `empiricalRisk`. -/
theorem descent_lemma {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (η : ℝ) (hη : 0 ≤ η) (θ₀ : MultiHeadSpace H T d) (k : ℕ)
    (hstep : η * max (beta2 R (gdIterate S η θ₀ k)) (beta2 R (gdIterate S η θ₀ (k + 1))) ≤ 1) :
    empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2 := by
  rw [gdIterate_succ]
  exact descent_lemma_step hS (gdIterate S η θ₀ k) hη (by simpa [gdIterate_succ] using hstep)

/-- One-step descent lemma for `looEmpiricalRisk` at an arbitrary parameter vector. -/
theorem descent_lemma_loo_step {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    (θ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 ≤ η)
    (hstep : η * max (beta2 R θ) (beta2 R (θ - η • gradient (looEmpiricalRisk S i) θ)) ≤ 1) :
    looEmpiricalRisk S i (θ - η • gradient (looEmpiricalRisk S i) θ) ≤
      looEmpiricalRisk S i θ - (η / 2) * ‖gradient (looEmpiricalRisk S i) θ‖ ^ 2 := by
  have hR0 : 0 ≤ R := by linarith [(isBoundedSampleSet_iff.mp hS).1]
  refine descent_lemma_of_contDiff (contDiff_looEmpiricalRisk S i) θ hη hstep fun α hα ↦ ?_
  exact le_trans (norm_hessianOperator_looEmpiricalRisk_le_beta2 hS i _)
    (beta2_convex_combo_le hR0 θ _ hα.1 hα.2)

/-- Step-wise descent lemma for `looGdIterate` on `looEmpiricalRisk`. -/
theorem descent_lemma_loo {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    (η : ℝ) (hη : 0 ≤ η) (θ₀ : MultiHeadSpace H T d) (k : ℕ)
    (hstep : η * max (beta2 R (looGdIterate S i η θ₀ k))
      (beta2 R (looGdIterate S i η θ₀ (k + 1))) ≤ 1) :
    looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2 := by
  rw [looGdIterate_succ]
  exact descent_lemma_loo_step hS i (looGdIterate S i η θ₀ k) hη
    (by simpa [looGdIterate_succ] using hstep)

/-- Single-step regret inequality for a $C^2$ objective from step-wise descent and a segment-wise
lower bound on `minHessianEigenval`. -/
theorem train_step_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {θ θk : E} {η τ : ℝ} (hη : 0 < η)
    (hdesc : f (θk - η • gradient f θk) ≤ f θk - (η / 2) * ‖gradient f θk‖ ^ 2)
    (hτ : ∀ α ∈ Set.Icc (0 : ℝ) 1, -τ ≤ minHessianEigenval f (α • θk + (1 - α) • θ)) :
    f (θk - η • gradient f θk) ≤
      f θ + (‖θ - θk‖ ^ 2 - ‖θ - (θk - η • gradient f θk)‖ ^ 2) / (2 * η) +
        (1 / 2 : ℝ) * τ * ‖θ - θk‖ ^ 2 := by
  rcases exists_taylor_segment_lower_ge hf θk θ with ⟨α, hα, hlow⟩
  have h1α : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2.le, by linarith [hα.1]⟩
  have hmin : -τ ≤ minHessianEigenval f ((1 - α) • θk + α • θ) := by
    simpa [sub_sub_cancel] using hτ (1 - α) h1α
  have hlow' :
      f θk + ⟪gradient f θk, θ - θk⟫_ℝ - (1 / 2 : ℝ) * τ * ‖θ - θk‖ ^ 2 ≤ f θ := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg ‖θ - θk‖)
    linarith
  have hnorm_next :
      ‖θ - (θk - η • gradient f θk)‖ ^ 2 =
        ‖θ - θk‖ ^ 2 + 2 * η * ⟪gradient f θk, θ - θk⟫_ℝ + η ^ 2 * ‖gradient f θk‖ ^ 2 := by
    rw [show θ - (θk - η • gradient f θk) = (θ - θk) + η • gradient f θk by abel,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, real_inner_comm]
    ring
  have hsq_id :
      -⟪gradient f θk, θ - θk⟫_ℝ - (η / 2) * ‖gradient f θk‖ ^ 2 =
        (‖θ - θk‖ ^ 2 - ‖θ - (θk - η • gradient f θk)‖ ^ 2) / (2 * η) := by
    rw [hnorm_next]; field_simp [hη.ne']; ring
  linarith

private lemma segment_sup_bddAbove {H T d : ℕ} {f : MultiHeadSpace H T d → ℝ}
    (hf : ContDiff ℝ 2 f) (θ₁ θ₂ : MultiHeadSpace H T d) :
    BddAbove ((fun α : ℝ ↦ f (α • θ₁ + (1 - α) • θ₂)) '' Set.Icc 0 1) := by
  have hcont : Continuous (fun α : ℝ ↦ f (α • θ₁ + (1 - α) • θ₂)) :=
    hf.continuous.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  exact (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove

private lemma generic_train_step_ineq {H T d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ θk : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η)
    (hdesc : f (θk - η • gradient f θk) ≤ f θk - (η / 2) * ‖gradient f θk‖ ^ 2) :
    f (θk - η • gradient f θk) ≤
      f θ + (‖θ - θk‖ ^ 2 - ‖θ - (θk - η • gradient f θk)‖ ^ 2) / (2 * η) +
        (1 / 2 : ℝ) *
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R θk) *
            sSup ((fun α : ℝ ↦ f (α • θk + (1 - α) • θ)) '' Set.Icc 0 1)) *
          ‖θ - θk‖ ^ 2 := by
  set M_k : ℝ := sSup ((fun α : ℝ ↦ f (α • θk + (1 - α) • θ)) '' Set.Icc 0 1)
  set τ_k : ℝ := (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R θk) * M_k
  have hτ : ∀ α ∈ Set.Icc (0 : ℝ) 1, -τ_k ≤ minHessianEigenval f (α • θk + (1 - α) • θ) := by
    intro α hα
    have hge := hf_min (α • θk + (1 - α) • θ)
    have hb3 : beta3 R (α • θk + (1 - α) • θ) ≤ max (beta3 R θ) (beta3 R θk) := by
      simpa [max_comm] using beta3_convex_combo_le' hR0 θk θ hα.1 hα.2
    have hL_le : f (α • θk + (1 - α) • θ) ≤ M_k :=
      le_csSup (segment_sup_bddAbove hf_cd θk θ) ⟨α, hα, rfl⟩
    have hL_nn : 0 ≤ f (α • θk + (1 - α) • θ) := hf_nn _
    have h3_nn : 0 ≤ beta3 R (α • θk + (1 - α) • θ) := beta3_nonneg hR0 _
    have hmax_nn : 0 ≤ (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R θk) :=
      mul_nonneg (by positivity) (le_max_of_le_left (beta3_nonneg hR0 θ))
    have hmul : (Real.sqrt H)⁻¹ * beta3 R (α • θk + (1 - α) • θ) * f (α • θk + (1 - α) • θ) ≤
        τ_k := by dsimp only [τ_k]; gcongr
    linarith
  exact train_step_ineq hf_cd hη hdesc hτ

/-- Single-step regret inequality for `empiricalRisk` along `gdIterate`. -/
theorem train_step_ineq_empiricalRisk {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) (k : ℕ)
    (hdesc : empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2) :
    empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S θ +
        (‖θ - gdIterate S η θ₀ k‖ ^ 2 - ‖θ - gdIterate S η θ₀ (k + 1)‖ ^ 2) / (2 * η) +
        (1 / 2 : ℝ) *
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (gdIterate S η θ₀ k)) *
            sSup ((fun α : ℝ ↦ empiricalRisk S (α • gdIterate S η θ₀ k + (1 - α) • θ)) ''
              Set.Icc 0 1)) *
          ‖θ - gdIterate S η θ₀ k‖ ^ 2 := by
  rw [gdIterate_succ] at hdesc ⊢
  exact generic_train_step_ineq (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_empiricalRisk S) (empiricalRisk_nonneg S)
    (minHessianEigenval_empiricalRisk_ge_beta3 hS) hη hdesc

/-- Single-step regret inequality for `looEmpiricalRisk` along `looGdIterate`. -/
theorem train_step_ineq_loo {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) (k : ℕ)
    (hdesc : looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2) :
    looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i θ +
        (‖θ - looGdIterate S i η θ₀ k‖ ^ 2 - ‖θ - looGdIterate S i η θ₀ (k + 1)‖ ^ 2) / (2 * η) +
        (1 / 2 : ℝ) *
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (looGdIterate S i η θ₀ k)) *
            sSup ((fun α : ℝ ↦ looEmpiricalRisk S i
              (α • looGdIterate S i η θ₀ k + (1 - α) • θ)) '' Set.Icc 0 1)) *
          ‖θ - looGdIterate S i η θ₀ k‖ ^ 2 := by
  rw [looGdIterate_succ] at hdesc ⊢
  exact generic_train_step_ineq (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_looEmpiricalRisk S i) (looEmpiricalRisk_nonneg S i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) hη hdesc

private lemma sum_Icc_one_eq_sum_range_succ (K : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

private lemma sum_range_shift_le (K : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.range K, f k ≤ f 0 + ∑ k ∈ Finset.range K, f (k + 1) := by
  have hid : ∑ k ∈ Finset.range K, f k + f K = f 0 + ∑ k ∈ Finset.range K, f (k + 1) := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
  linarith [hf K]

private lemma generic_train_induction {H T d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    {seq : ℕ → MultiHeadSpace H T d} (hseq0 : seq 0 = θ₀)
    (hseq_succ : ∀ k, seq (k + 1) = seq k - η • gradient f (seq k))
    (hdesc : ∀ k < K, f (seq (k + 1)) ≤ f (seq k) - (η / 2) * ‖gradient f (seq k)‖ ^ 2) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤
      f θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) +
        (2 * (K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
            sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) *
          ‖θ - seq k‖ ^ 2 := by
  have hsum : ∑ k ∈ Finset.range K, f (seq (k + 1)) ≤
      (K : ℝ) * f θ + ‖θ - θ₀‖ ^ 2 / (2 * η) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
            sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) *
          ‖θ - seq k‖ ^ 2 := by
    have hstep_sum : ∑ k ∈ Finset.range K, f (seq (k + 1)) ≤
        ∑ k ∈ Finset.range K, (f θ + (‖θ - seq k‖ ^ 2 - ‖θ - seq (k + 1)‖ ^ 2) / (2 * η) +
          (1 / 2 : ℝ) * ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
            sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) *
            ‖θ - seq k‖ ^ 2) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hdk := hdesc k (Finset.mem_range.mp hk)
        rw [hseq_succ k] at hdk ⊢
        exact generic_train_step_ineq hR0 hf_cd hf_nn hf_min hη hdk
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, Finset.sum_range_sub' (fun k ↦ ‖θ - seq k‖ ^ 2) K, hseq0] at hstep_sum
    simp_rw [mul_assoc] at hstep_sum
    rw [← Finset.mul_sum] at hstep_sum
    simp_rw [← mul_assoc] at hstep_sum
    have hsub : (‖θ - θ₀‖ ^ 2 - ‖θ - seq K‖ ^ 2) / (2 * η) ≤ ‖θ - θ₀‖ ^ 2 / (2 * η) := by
      gcongr; linarith [sq_nonneg ‖θ - seq K‖]
    linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [sum_Icc_one_eq_sum_range_succ]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)
  have hrhs : (K : ℝ)⁻¹ * ((K : ℝ) * f θ + ‖θ - θ₀‖ ^ 2 / (2 * η) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
        ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
          sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) * ‖θ - seq k‖ ^ 2) =
      f θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) +
        (2 * (K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
            sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) * ‖θ - seq k‖ ^ 2 := by
    field_simp [hKpos.ne', hη.ne']
  linarith

/-- Regret induction bound for `empiricalRisk` before applying GLQC. -/
theorem train_induction {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    (hdesc : ∀ k < K, empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
      empiricalRisk S θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) +
        (2 * (K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (gdIterate S η θ₀ k)) *
            sSup ((fun α : ℝ ↦ empiricalRisk S (α • gdIterate S η θ₀ k + (1 - α) • θ)) ''
              Set.Icc 0 1)) *
          ‖θ - gdIterate S η θ₀ k‖ ^ 2 :=
  generic_train_induction (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_empiricalRisk S) (empiricalRisk_nonneg S)
    (minHessianEigenval_empiricalRisk_ge_beta3 hS) θ θ₀ hη hK (gdIterate_zero S η θ₀)
    (gdIterate_succ S η θ₀) hdesc

/-- Regret induction bound for `looEmpiricalRisk` before applying GLQC. -/
theorem train_induction_loo {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    (hdesc : ∀ k < K, looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
      looEmpiricalRisk S i θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) +
        (2 * (K : ℝ))⁻¹ * ∑ k ∈ Finset.range K,
          ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (looGdIterate S i η θ₀ k)) *
            sSup ((fun α : ℝ ↦ looEmpiricalRisk S i
              (α • looGdIterate S i η θ₀ k + (1 - α) • θ)) '' Set.Icc 0 1)) *
          ‖θ - looGdIterate S i η θ₀ k‖ ^ 2 :=
  generic_train_induction (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_looEmpiricalRisk S i) (looEmpiricalRisk_nonneg S i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) θ θ₀ hη hK (looGdIterate_zero S i η θ₀)
    (looGdIterate_succ S i η θ₀) hdesc

private lemma generic_tau_term_le {H T d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ ψ : MultiHeadSpace H T d}
    (hH : 2 * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2 ≤ Real.sqrt H) :
    (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R ψ) *
        sSup ((fun α : ℝ ↦ f (α • ψ + (1 - α) • θ)) '' Set.Icc 0 1) * ‖θ - ψ‖ ^ 2 ≤
      (2 / 3 : ℝ) * (f ψ + f θ) := by
  set Msup := sSup ((fun α : ℝ ↦ f (α • ψ + (1 - α) • θ)) '' Set.Icc 0 1)
  have hglqc : Msup ≤ (4 / 3 : ℝ) * max (f θ) (f ψ) := by
    refine csSup_le ⟨f θ, ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    have hH' : 2 * max (beta3 R ψ) (beta3 R θ) * ‖ψ - θ‖ ^ 2 ≤ Real.sqrt H := by
      simpa [max_comm, norm_sub_rev] using hH
    have hg := generic_glqc hR0 hf_cd hf_nn hf_min hH' (1 - α)
      ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩
    have hpt : (1 - (1 - α)) • ψ + (1 - α) • θ = α • ψ + (1 - α) • θ := by
      simp [sub_sub_cancel]
    rw [hpt, max_comm] at hg; exact hg
  have hM0 : 0 ≤ Msup := le_trans (hf_nn θ)
    (le_csSup (segment_sup_bddAbove hf_cd ψ θ) ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩)
  by_cases hHz : H = 0
  · subst hHz; simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul]
    linarith [hf_nn θ, hf_nn ψ]
  · have hHpos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHz))
    have hcoeff : (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2 ≤ 1 / 2 := by
      rw [show (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2 =
          (2 * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2) / (2 * Real.sqrt H) by
        field_simp [hHpos.ne']]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hmax : max (f θ) (f ψ) ≤ f ψ + f θ :=
      max_le (by linarith [hf_nn ψ]) (by linarith [hf_nn θ])
    have hM_le : Msup ≤ (4 / 3 : ℝ) * (f ψ + f θ) := le_trans hglqc (by gcongr)
    calc (Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R ψ) * Msup * ‖θ - ψ‖ ^ 2
        = ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2) * Msup := by ring
      _ ≤ (1 / 2 : ℝ) * ((4 / 3 : ℝ) * (f ψ + f θ)) := mul_le_mul hcoeff hM_le hM0 (by norm_num)
      _ = (2 / 3 : ℝ) * (f ψ + f θ) := by ring

private lemma generic_train_induction2 {H T d : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    {seq : ℕ → MultiHeadSpace H T d} (hseq0 : seq 0 = θ₀)
    (hseq_succ : ∀ k, seq (k + 1) = seq k - η • gradient f (seq k))
    (hdesc : ∀ k < K, f (seq (k + 1)) ≤ f (seq k) - (η / 2) * ‖gradient f (seq k)‖ ^ 2)
    (hH : ∀ k < K, 2 * max (beta3 R θ) (beta3 R (seq k)) * ‖θ - seq k‖ ^ 2 ≤ Real.sqrt H) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤
      2 * f θ + 3 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) + f θ₀ / (2 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hind := generic_train_induction hR0 hf_cd hf_nn hf_min θ θ₀ hη hK hseq0 hseq_succ hdesc
  have htau_sum : ∑ k ∈ Finset.range K,
      ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
        sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) * ‖θ - seq k‖ ^ 2 ≤
      (2 / 3 : ℝ) * (f θ₀ + ∑ k ∈ Finset.range K, f (seq (k + 1)) + (K : ℝ) * f θ) := by
    have h1 : ∑ k ∈ Finset.range K,
        ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq k)) *
          sSup ((fun α : ℝ ↦ f (α • seq k + (1 - α) • θ)) '' Set.Icc 0 1)) * ‖θ - seq k‖ ^ 2 ≤
        (2 / 3 : ℝ) * ∑ k ∈ Finset.range K, (f (seq k) + f θ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        generic_tau_term_le hR0 hf_cd hf_nn hf_min (hH k (Finset.mem_range.mp hk))
    have h2 : ∑ k ∈ Finset.range K, (f (seq k) + f θ) ≤
        f θ₀ + ∑ k ∈ Finset.range K, f (seq (k + 1)) + (K : ℝ) * f θ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hsh := sum_range_shift_le K (f := fun k ↦ f (seq k)) (fun k ↦ hf_nn _)
      rw [hseq0] at hsh; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [sum_Icc_one_eq_sum_range_succ] at hind ⊢
  have hmul := mul_le_mul_of_nonneg_left htau_sum (by positivity : 0 ≤ (2 * (K : ℝ))⁻¹)
  have hsim : (2 * (K : ℝ))⁻¹ * ((2 / 3 : ℝ) *
        (f θ₀ + ∑ k ∈ Finset.range K, f (seq (k + 1)) + (K : ℝ) * f θ)) =
      (3 : ℝ)⁻¹ * f θ + (3 * (K : ℝ))⁻¹ * f θ₀ +
        (3 : ℝ)⁻¹ * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (seq (k + 1))) := by
    field_simp [hKpos.ne']; ring
  have h23 : (2 / 3 : ℝ) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (seq (k + 1))) ≤
      (4 / 3 : ℝ) * f θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) + (3 * (K : ℝ))⁻¹ * f θ₀ := by
    linarith
  have hfinal := mul_le_mul_of_nonneg_left h23 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hrhs : (3 / 2 : ℝ) * ((4 / 3 : ℝ) * f θ + ‖θ - θ₀‖ ^ 2 / (2 * η * (K : ℝ)) +
      (3 * (K : ℝ))⁻¹ * f θ₀) =
      2 * f θ + 3 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) + f θ₀ / (2 * (K : ℝ)) := by
    field_simp [hKpos.ne', hη.ne']; ring
  linarith

/-- Explicit regret bound for `empiricalRisk` after applying GLQC along `[θ, θ_k]`. -/
theorem train_induction2 {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    (hdesc : ∀ k < K, empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2)
    (hH : ∀ k < K, 2 * max (beta3 R θ) (beta3 R (gdIterate S η θ₀ k)) *
      ‖θ - gdIterate S η θ₀ k‖ ^ 2 ≤ Real.sqrt H) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
      2 * empiricalRisk S θ + 3 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) +
        empiricalRisk S θ₀ / (2 * (K : ℝ)) :=
  generic_train_induction2 (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_empiricalRisk S) (empiricalRisk_nonneg S)
    (minHessianEigenval_empiricalRisk_ge_beta3 hS) θ θ₀ hη hK (gdIterate_zero S η θ₀)
    (gdIterate_succ S η θ₀) hdesc hH

/-- Explicit regret bound for `looEmpiricalRisk` after applying GLQC along `[θ, θ_k^{\neg i}]`. -/
theorem train_induction2_loo {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    (θ θ₀ : MultiHeadSpace H T d) {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    (hdesc : ∀ k < K, looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2)
    (hH : ∀ k < K, 2 * max (beta3 R θ) (beta3 R (looGdIterate S i η θ₀ k)) *
      ‖θ - looGdIterate S i η θ₀ k‖ ^ 2 ≤ Real.sqrt H) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
      2 * looEmpiricalRisk S i θ + 3 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) +
        looEmpiricalRisk S i θ₀ / (2 * (K : ℝ)) :=
  generic_train_induction2 (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_looEmpiricalRisk S i) (looEmpiricalRisk_nonneg S i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) θ θ₀ hη hK (looGdIterate_zero S i η θ₀)
    (looGdIterate_succ S i η θ₀) hdesc hH

/-! ### 3. Iterates-Norm Bound -/

private lemma beta3_le_of_dist_le {H T d : ℕ} {R B G : ℝ} (hR : 0 ≤ R)
    {θ ψ : MultiHeadSpace H T d} (hdist : ‖ψ - θ‖ ≤ 3 * B) (hG : maxHeadNorm θ ≤ G) :
    beta3 R ψ ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) := by
  have hm : maxHeadNorm ψ ≤ 3 * B + G := by
    have htri : maxHeadNorm ψ ≤ maxHeadNorm (ψ - θ) + maxHeadNorm θ := by
      simpa [sub_add_cancel] using maxHeadNorm_add_le (ψ - θ) θ
    linarith [maxHeadNorm_le_norm (ψ - θ)]
  rw [beta3_def]; gcongr

private lemma hhead_cond_of_dist_le {H T d : ℕ} {R B G : ℝ} (hR : 0 ≤ R)
    {θ₀ θ ψ : MultiHeadSpace H T d} (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hdist : ‖ψ - θ‖ ≤ 3 * B)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H) :
    2 * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2 ≤ Real.sqrt H := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg θ) hG
  set M_b3 : ℝ := 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
    (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1)
  have hb3_θ : beta3 R θ ≤ M_b3 := by rw [beta3_def]; dsimp only [M_b3]; gcongr; linarith
  have hmax_le : max (beta3 R θ) (beta3 R ψ) ≤ M_b3 :=
    max_le hb3_θ (beta3_le_of_dist_le hR hdist hG)
  have hsq : ‖θ - ψ‖ ^ 2 ≤ 9 * B ^ 2 := by
    have hrev : ‖θ - ψ‖ ≤ 3 * B := by simpa [norm_sub_rev] using hdist
    exact (pow_le_pow_left₀ (norm_nonneg _) hrev 2).trans_eq (by ring)
  have hmul : 2 * max (beta3 R θ) (beta3 R ψ) * ‖θ - ψ‖ ^ 2 ≤ 2 * M_b3 * (9 * B ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) hsq (sq_nonneg _) (by positivity)
  have hid : 2 * M_b3 * (9 * B ^ 2) =
      36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 := by dsimp only [M_b3]; ring
  linarith

private lemma generic_iterate_norm_bound {H T d : ℕ} {R B G : ℝ} (hR0 : 0 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) {K : ℕ}
    {seq : ℕ → MultiHeadSpace H T d} (hseq0 : seq 0 = θ₀)
    (hseq_succ : ∀ k, seq (k + 1) = seq k - η • gradient f (seq k))
    (hdesc : ∀ k < K, f (seq (k + 1)) ≤ f (seq k) - (η / 2) * ‖gradient f (seq k)‖ ^ 2)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hB_loss : η * (K : ℝ) * f θ ≤ B ^ 2) (hB_init : η * f θ₀ ≤ B ^ 2)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H) :
    ∀ k ≤ K, ‖seq k - θ‖ ≤ 3 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | k'
      · rw [hseq0, norm_sub_rev]; linarith
      · set k := k' + 1
        have hstep_ineq : ∀ j < k,
            ‖seq (j + 1) - θ‖ ^ 2 - ‖seq j - θ‖ ^ 2 ≤
              (8 / 3 : ℝ) * η * f θ +
                ((2 / 3 : ℝ) * η * f (seq j) - (2 / 3 : ℝ) * η * f (seq (j + 1))) := by
          intro j hj
          have hjK : j < K := lt_of_lt_of_le hj hk
          have hj_bound : ‖seq j - θ‖ ≤ 3 * B := ih j hj (le_of_lt hjK)
          have hst : f (seq (j + 1)) ≤ f θ +
              (‖θ - seq j‖ ^ 2 - ‖θ - seq (j + 1)‖ ^ 2) / (2 * η) +
              (1 / 2 : ℝ) * ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq j)) *
                sSup ((fun α : ℝ ↦ f (α • seq j + (1 - α) • θ)) '' Set.Icc 0 1)) *
                ‖θ - seq j‖ ^ 2 := by
            have hdj := hdesc j hjK
            rw [hseq_succ j] at hdj ⊢
            exact generic_train_step_ineq hR0 hf_cd hf_nn hf_min hη hdj
          have htau := generic_tau_term_le hR0 hf_cd hf_nn hf_min
            (hhead_cond_of_dist_le hR0 hB hG hj_bound hH)
          have hm := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ 2 * η)
          have hsimp1 : 2 * η * (f θ + (‖θ - seq j‖ ^ 2 - ‖θ - seq (j + 1)‖ ^ 2) / (2 * η) +
              (1 / 2 : ℝ) * ((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq j)) *
                sSup ((fun α : ℝ ↦ f (α • seq j + (1 - α) • θ)) '' Set.Icc 0 1)) *
                ‖θ - seq j‖ ^ 2) =
              2 * η * f θ + (‖θ - seq j‖ ^ 2 - ‖θ - seq (j + 1)‖ ^ 2) +
                η * (((Real.sqrt H)⁻¹ * max (beta3 R θ) (beta3 R (seq j)) *
                  sSup ((fun α : ℝ ↦ f (α • seq j + (1 - α) • θ)) '' Set.Icc 0 1)) *
                  ‖θ - seq j‖ ^ 2) := by field_simp [hη.ne']
          have hmul_tau := mul_le_mul_of_nonneg_left htau hη.le
          have hLnext_nn : 0 ≤ (4 / 3 : ℝ) * η * f (seq (j + 1)) :=
            mul_nonneg (mul_nonneg (by norm_num) hη.le) (hf_nn _)
          rw [norm_sub_rev (seq (j + 1)) θ, norm_sub_rev (seq j) θ]
          linarith
        have hsum := Finset.sum_le_sum fun j hj ↦ hstep_ineq j (Finset.mem_range.mp hj)
        rw [Finset.sum_range_sub (fun j ↦ ‖seq j - θ‖ ^ 2) k,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_range_sub' (fun j ↦ (2 / 3 : ℝ) * η * f (seq j)) k, hseq0] at hsum
        have hLk_nn : 0 ≤ (2 / 3 : ℝ) * η * f (seq k) :=
          mul_nonneg (mul_nonneg (by norm_num) hη.le) (hf_nn _)
        have hA0 : ‖θ₀ - θ‖ ^ 2 ≤ B ^ 2 := by
          rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) hB 2
        have hk_le : (k : ℝ) * (η * f θ) ≤ (K : ℝ) * (η * f θ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg hη.le (hf_nn θ))
        have hK_mul : (K : ℝ) * (η * f θ) = η * (K : ℝ) * f θ := by ring
        have h83 : (k : ℝ) * ((8 / 3 : ℝ) * η * f θ) ≤ (8 / 3 : ℝ) * B ^ 2 := by
          rw [show (k : ℝ) * ((8 / 3 : ℝ) * η * f θ) = (8 / 3 : ℝ) * ((k : ℝ) * (η * f θ)) by ring]
          linarith
        have hAsq : ‖seq k - θ‖ ^ 2 ≤ (3 * B) ^ 2 := by linarith [sq_nonneg B]
        nlinarith [norm_nonneg (seq k - θ)]

/-- Radius-parameterized iterates-norm bound for `empiricalRisk` under `‖θ - θ₀‖ ≤ B` and
`maxHeadNorm θ ≤ G`. -/
theorem iterate_norm_bound_of_bound {n H T d : ℕ} {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) {K : ℕ}
    (hdesc : ∀ k < K, empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hB_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2)
    (hB_init : η * empiricalRisk S θ₀ ≤ B ^ 2)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H) :
    ∀ k ≤ K, ‖gdIterate S η θ₀ k - θ‖ ≤ 3 * B :=
  generic_iterate_norm_bound (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_empiricalRisk S) (empiricalRisk_nonneg S)
    (minHessianEigenval_empiricalRisk_ge_beta3 hS) hη (gdIterate_zero S η θ₀)
    (gdIterate_succ S η θ₀) hdesc hB hG hB_loss hB_init hH

/-- Exact iterates-norm bound for `empiricalRisk`. -/
theorem iterate_norm_bound {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) {K : ℕ}
    (hdesc : ∀ k < K, empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
      empiricalRisk S (gdIterate S η θ₀ k) -
        (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2)
    (hB_loss : η * (K : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2)
    (hB_init : η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 ≤
      Real.sqrt H) :
    ∀ k ≤ K, ‖gdIterate S η θ₀ k - θ‖ ≤ 3 * ‖θ - θ₀‖ :=
  iterate_norm_bound_of_bound hS hη hdesc le_rfl le_rfl hB_loss hB_init hH

/-- Radius-parameterized iterates-norm bound for `looEmpiricalRisk` along `looGdIterate`. -/
theorem iterate_norm_bound_loo_of_bound {n H T d : ℕ} {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) {K : ℕ}
    (hdesc : ∀ k < K, looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hB_loss : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2)
    (hB_init : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H) :
    ∀ k ≤ K, ‖looGdIterate S i η θ₀ k - θ‖ ≤ 3 * B :=
  generic_iterate_norm_bound (by linarith [(isBoundedSampleSet_iff.mp hS).1])
    (contDiff_looEmpiricalRisk S i) (looEmpiricalRisk_nonneg S i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) hη (looGdIterate_zero S i η θ₀)
    (looGdIterate_succ S i η θ₀) hdesc hB hG hB_loss hB_init hH

/-- Exact iterates-norm bound for `looEmpiricalRisk` along `looGdIterate`. -/
theorem iterate_norm_bound_loo {n H T d : ℕ} {R : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} (hη : 0 < η) {K : ℕ}
    (hdesc : ∀ k < K, looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
      looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
        (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2)
    (hB_loss : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ ‖θ - θ₀‖ ^ 2)
    (hB_init : η * looEmpiricalRisk S i θ₀ ≤ ‖θ - θ₀‖ ^ 2)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 ≤
      Real.sqrt H) :
    ∀ k ≤ K, ‖looGdIterate S i η θ₀ k - θ‖ ≤ 3 * ‖θ - θ₀‖ :=
  iterate_norm_bound_loo_of_bound hS i hη hdesc le_rfl le_rfl hB_loss hB_init hH

/-! ### 4. Smoothness Envelope Comparisons (`alphaFactor`, `rhoFactor`, `tildeBeta`) -/

/-- Nonnegativity of `alphaFactor`. -/
lemma alphaFactor_nonneg (T d : ℕ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ alphaFactor T d R M := by
  rw [alphaFactor_def]; positivity

/-- Strict positivity of `alphaFactor` when `0 < T`, `0 < d`, `1 ≤ R`, and `0 ≤ M`. -/
lemma alphaFactor_pos {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) : 0 < alphaFactor T d R M := by
  rw [alphaFactor_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hR_pos : 0 < R := by linarith
  positivity

/-- Monotonicity of `alphaFactor` in `M`. -/
lemma alphaFactor_mono (T d : ℕ) {R M₁ M₂ : ℝ} (hR : 0 ≤ R) (hM : M₁ ≤ M₂) :
    alphaFactor T d R M₁ ≤ alphaFactor T d R M₂ := by
  rw [alphaFactor_def, alphaFactor_def]; gcongr

/-- Nonnegativity of `rhoFactor`. -/
lemma rhoFactor_nonneg (H T d : ℕ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ rhoFactor H T d R M := by
  rw [rhoFactor_def]; have ha := alphaFactor_nonneg T d hR hM; positivity

/-- Strict positivity of `rhoFactor` when `0 < T`, `0 < d`, `1 ≤ R`, and `0 ≤ M`. -/
lemma rhoFactor_pos (H : ℕ) {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) : 0 < rhoFactor H T d R M := by
  rw [rhoFactor_def]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hR_pos : 0 < R := by linarith
  have ha := alphaFactor_pos hT hd hR hM
  have hcoeff : 0 < 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H +
      (T : ℝ) * R ^ 2 / 4 := by
    have h1 : 0 ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H := by
      positivity
    have h2 : 0 < (T : ℝ) * R ^ 2 / 4 := by positivity
    linarith
  exact mul_pos hcoeff (sq_pos_of_pos ha)

/-- Monotonicity of `rhoFactor` in `M`. -/
lemma rhoFactor_mono (H T d : ℕ) {R M₁ M₂ : ℝ} (hR : 0 ≤ R) (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    rhoFactor H T d R M₁ ≤ rhoFactor H T d R M₂ := by
  rw [rhoFactor_def, rhoFactor_def]
  have ha₁ := alphaFactor_nonneg T d hR hM₁
  have ha := alphaFactor_mono T d hR hM
  gcongr

private lemma one_le_d_sqrt_d_T_R {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ (d : ℝ) * Real.sqrt d ∧ 1 ≤ Real.sqrt T * R ∧ 1 ≤ Real.sqrt T * R ^ 3 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact ⟨one_le_mul_of_one_le_of_one_le hd1 (Real.one_le_sqrt.mpr hd1),
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hT1) hR,
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hT1) (one_le_pow₀ hR)⟩

private lemma six_le_alphaFactor {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) : 6 ≤ alphaFactor T d R M := by
  obtain ⟨hm1, hm2, _⟩ := one_le_d_sqrt_d_T_R hT hd hR
  have hR0 : 0 ≤ R := by linarith
  have h3d : 3 ≤ 3 * (d : ℝ) * Real.sqrt d * R ^ 2 := by
    linarith [one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ (n := 2) hR)]
  have h2T : 2 ≤ 3 * Real.sqrt T * R ^ 3 * M + 2 * Real.sqrt T * R := by
    have h1 : 0 ≤ 3 * Real.sqrt T * R ^ 3 * M := by positivity
    linarith
  rw [alphaFactor_def]
  linarith [mul_le_mul h3d h2T (by norm_num) (by positivity)]

private lemma beta2_expr_le_rhoFactor {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M N : ℝ}
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hN_le : N ≤ (2 * Real.sqrt T * R ^ 3 + 1) * M + Real.sqrt T * R) :
    (Real.sqrt H)⁻¹ *
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 * (3 * Real.sqrt d * R ^ 2 * N + 1)) +
      (1 / 4 : ℝ) * (Real.sqrt T * R * (2 * R ^ 2 * N + 1)) ^ 2 ≤
      rhoFactor H T d R M := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR0 : 0 ≤ R := by linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  obtain ⟨hm1, hm2, _⟩ := one_le_d_sqrt_d_T_R hT hd hR
  have hN_bound : N ≤ 3 * Real.sqrt T * R ^ 3 * M + Real.sqrt T * R := by
    have hcoef : 2 * Real.sqrt T * R ^ 3 + 1 ≤ 3 * Real.sqrt T * R ^ 3 := by linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hM]
  have hlin1 : 3 * Real.sqrt d * R ^ 2 * N + 1 ≤ alphaFactor T d R M := by
    have h1 : 3 * Real.sqrt d * R ^ 2 * N + 1 ≤
        3 * Real.sqrt d * R ^ 2 * (3 * Real.sqrt T * R ^ 3 * M + Real.sqrt T * R) + 1 := by gcongr
    have h2 : 3 * Real.sqrt d * R ^ 2 * (3 * Real.sqrt T * R ^ 3 * M) ≤
        3 * (d : ℝ) * Real.sqrt d * R ^ 2 * (3 * Real.sqrt T * R ^ 3 * M) := by
      have hmul : 3 * Real.sqrt d * R ^ 2 ≤ 3 * (d : ℝ) * Real.sqrt d * R ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 3 * Real.sqrt d * R ^ 2)]
      exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
    have hbase : 1 ≤ 3 * (d : ℝ) * Real.sqrt d * R ^ 2 * (Real.sqrt T * R) := by
      have h3 : 1 ≤ (d : ℝ) * Real.sqrt d * (R ^ 2 * (Real.sqrt T * R)) :=
        one_le_mul_of_one_le_of_one_le hm1 (one_le_mul_of_one_le_of_one_le hR2 hm2)
      linarith
    have h3 : 3 * Real.sqrt d * R ^ 2 * (Real.sqrt T * R) ≤
        3 * (d : ℝ) * Real.sqrt d * R ^ 2 * (Real.sqrt T * R) := by
      linarith [mul_le_mul_of_nonneg_left hd1
        (by positivity : 0 ≤ 3 * Real.sqrt d * R ^ 2 * (Real.sqrt T * R))]
    rw [alphaFactor_def]; linarith
  have halpha_ge1 : 1 ≤ alphaFactor T d R M := by linarith [six_le_alphaFactor hT hd hR hM]
  have hlin1_sq : 3 * Real.sqrt d * R ^ 2 * N + 1 ≤ alphaFactor T d R M ^ 2 :=
    le_trans hlin1 (by nlinarith [alphaFactor_nonneg T d hR0 hM])
  have hlin2_sq : (2 * R ^ 2 * N + 1) ^ 2 ≤ alphaFactor T d R M ^ 2 := by
    have hsqd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd1
    have hlin2 : 2 * R ^ 2 * N + 1 ≤ 3 * Real.sqrt d * R ^ 2 * N + 1 := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 3 * Real.sqrt d)
        (by positivity : 0 ≤ R ^ 2 * N)]
    exact pow_le_pow_left₀ (by positivity) (le_trans hlin2 hlin1) 2
  have hterm1 : (Real.sqrt H)⁻¹ * (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * N + 1)) ≤
      (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
        alphaFactor T d R M ^ 2 := by
    rw [show (Real.sqrt H)⁻¹ * (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
          (3 * Real.sqrt d * R ^ 2 * N + 1)) =
        (2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H) *
          (3 * Real.sqrt d * R ^ 2 * N + 1) by ring]
    gcongr
  have hterm2 : (1 / 4 : ℝ) * (Real.sqrt T * R * (2 * R ^ 2 * N + 1)) ^ 2 ≤
      ((T : ℝ) * R ^ 2 / 4) * alphaFactor T d R M ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T),
      show (1 / 4 : ℝ) * ((T : ℝ) * R ^ 2 * (2 * R ^ 2 * N + 1) ^ 2) =
        ((T : ℝ) * R ^ 2 / 4) * (2 * R ^ 2 * N + 1) ^ 2 by ring]
    gcongr
  rw [rhoFactor_def]; linarith

/-- Smoothness upper bound `beta2 R ψ ≤ rhoFactor H T d R M` whenever
`maxHeadNorm ψ ≤ (2 √T R^3 + 1) M + √T R` (with `0 < T`, `0 < d`, `1 ≤ R`, `0 ≤ M`). -/
theorem beta2_le_rhoFactor_of_le {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) {ψ : MultiHeadSpace H T d}
    (hψ : maxHeadNorm ψ ≤ (2 * Real.sqrt T * R ^ 3 + 1) * M + Real.sqrt T * R) :
    beta2 R ψ ≤ rhoFactor H T d R M := by
  rw [beta2_def, beta3_def, beta1_def]
  exact beta2_expr_le_rhoFactor hT hd hR hM (maxHeadNorm_nonneg ψ) hψ

/-- Trajectory-uniform gradient bound squared is dominated by `rhoFactor`. -/
theorem tildeBeta1_sq_le_rhoFactor {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R M : ℝ} (hR : 1 ≤ R)
    (hM : 0 ≤ M) :
    (Real.sqrt T * R * (2 * R ^ 2 * M + 1)) ^ 2 ≤ rhoFactor H T d R M := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hm1, _, hm3⟩ := one_le_d_sqrt_d_T_R hT hd hR
  have hmul_T : 1 ≤ (d : ℝ) * Real.sqrt d * Real.sqrt T * R ^ 3 :=
    (one_le_mul_of_one_le_of_one_le hm1 hm3).trans_eq (by ring)
  have h2_le_alpha : 2 * (2 * R ^ 2 * M + 1) ≤ alphaFactor T d R M := by
    rw [alphaFactor_def]
    have ht1 : 4 * R ^ 2 * M ≤ 9 * (d : ℝ) * Real.sqrt d * Real.sqrt T * R ^ 5 * M := by
      have hm := mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 9 * ((d : ℝ) * Real.sqrt d *
        Real.sqrt T * R ^ 3)) (mul_nonneg (sq_nonneg R) hM)
      linarith
    have hid : 3 * (d : ℝ) * Real.sqrt d * R ^ 2 *
          (3 * Real.sqrt T * R ^ 3 * M + 2 * Real.sqrt T * R) =
        9 * (d : ℝ) * Real.sqrt d * Real.sqrt T * R ^ 5 * M +
          6 * (d : ℝ) * Real.sqrt d * Real.sqrt T * R ^ 3 := by ring
    linarith
  have hsq : 4 * (2 * R ^ 2 * M + 1) ^ 2 ≤ alphaFactor T d R M ^ 2 :=
    (show 4 * (2 * R ^ 2 * M + 1) ^ 2 = (2 * (2 * R ^ 2 * M + 1)) ^ 2 by ring) ▸
      pow_le_pow_left₀ (by positivity) h2_le_alpha 2
  have hmul : (Real.sqrt T * R * (2 * R ^ 2 * M + 1)) ^ 2 ≤
      ((T : ℝ) * R ^ 2 / 4) * alphaFactor T d R M ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T),
      show (T : ℝ) * R ^ 2 * (2 * R ^ 2 * M + 1) ^ 2 =
        ((T : ℝ) * R ^ 2 / 4) * (4 * (2 * R ^ 2 * M + 1) ^ 2) by ring]
    gcongr
  rw [rhoFactor_def]
  have h1_nn : 0 ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 / Real.sqrt H *
      alphaFactor T d R M ^ 2 := by positivity
  linarith

/-- Inequality $\tilde{\beta}_1(\theta)^2 \le \rho(\theta)$. -/
theorem tildeBeta1_sq_le_rhoSmooth {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R)
    (θ₀ θ : MultiHeadSpace H T d) :
    tildeBeta1 R θ₀ θ ^ 2 ≤ rhoSmooth R θ₀ θ := by
  rw [tildeBeta1_def, rhoSmooth_def]
  exact tildeBeta1_sq_le_rhoFactor hT hd hR
    (by linarith [norm_nonneg (θ - θ₀), maxHeadNorm_nonneg θ])

/-- Inequality $\tilde{\beta}_2(\theta) \le \rho(\theta)$. -/
theorem tildeBeta2_le_rhoSmooth {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R : ℝ} (hR : 1 ≤ R)
    (θ₀ θ : MultiHeadSpace H T d) :
    tildeBeta2 R θ₀ θ ≤ rhoSmooth R θ₀ θ := by
  rw [tildeBeta2_def, tildeBeta3_def, tildeBeta1_def, rhoSmooth_def]
  set M : ℝ := 3 * ‖θ - θ₀‖ + maxHeadNorm θ
  have hM : 0 ≤ M := by linarith [norm_nonneg (θ - θ₀), maxHeadNorm_nonneg θ]
  refine beta2_expr_le_rhoFactor hT hd hR hM hM ?_
  have hle1 : M ≤ (2 * Real.sqrt T * R ^ 3 + 1) * M :=
    le_mul_of_one_le_left hM (by linarith [show 0 ≤ 2 * Real.sqrt T * R ^ 3 by positivity])
  linarith [show 0 ≤ Real.sqrt T * R by positivity]

/-! ### 5. Main Training Theorems and Realizability Corollary -/

private lemma gdStep_head_bound {H T d : ℕ} {R B G η : ℝ}
    (f : MultiHeadSpace H T d → ℝ) {θ θk : MultiHeadSpace H T d}
    (hR : 1 ≤ R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hG : maxHeadNorm θ ≤ G)
    (hdist : ‖θk - θ‖ ≤ 3 * B) (hgrad : ‖gradient f θk‖ ≤ beta1 R θk) :
    maxHeadNorm θk ≤ (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) + Real.sqrt T * R ∧
      maxHeadNorm (θk - η • gradient f θk) ≤
        (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) + Real.sqrt T * R := by
  have hR0 : 0 ≤ R := by linarith
  have hB0 : 0 ≤ B := by linarith [norm_nonneg (θk - θ)]
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg θ) hG
  have hm_k : maxHeadNorm θk ≤ 3 * B + G := by
    have htri : maxHeadNorm θk ≤ maxHeadNorm (θk - θ) + maxHeadNorm θ := by
      simpa [sub_add_cancel] using maxHeadNorm_add_le (θk - θ) θ
    linarith [maxHeadNorm_le_norm (θk - θ)]
  have hm_k_full :
      maxHeadNorm θk ≤ (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) + Real.sqrt T * R := by
    have h1 : 3 * B + G ≤ (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) :=
      le_mul_of_one_le_left (by positivity)
        (by linarith [show 0 ≤ 2 * Real.sqrt T * R ^ 3 by positivity])
    linarith [show 0 ≤ Real.sqrt T * R by positivity]
  have hnext_dist : ‖(θk - η • gradient f θk) - θ‖ ≤
      (3 * B) + η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) := by
    rw [show (θk - η • gradient f θk) - θ = (θk - θ) - η • gradient f θk by abel]
    have h1 := norm_sub_le (θk - θ) (η • gradient f θk)
    rw [norm_smul, Real.norm_of_nonneg hη0] at h1
    have hgrad' : ‖gradient f θk‖ ≤ Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1) := by
      refine le_trans hgrad ?_; rw [beta1_def]; gcongr
    linarith [mul_le_mul_of_nonneg_left hgrad' hη0]
  have hm_next : maxHeadNorm (θk - η • gradient f θk) ≤
      (2 * Real.sqrt T * R ^ 3 + 1) * (3 * B + G) + Real.sqrt T * R := by
    have htri : maxHeadNorm (θk - η • gradient f θk) ≤
        maxHeadNorm ((θk - η • gradient f θk) - θ) + maxHeadNorm θ := by
      simpa [sub_add_cancel] using maxHeadNorm_add_le ((θk - η • gradient f θk) - θ) θ
    have hle1 : maxHeadNorm (θk - η • gradient f θk) ≤
        3 * B + G + η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) := by
      linarith [maxHeadNorm_le_norm ((θk - η • gradient f θk) - θ)]
    have hle2 : η * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) ≤
        1 * (Real.sqrt T * R * (2 * R ^ 2 * (3 * B + G) + 1)) :=
      mul_le_mul_of_nonneg_right hη1 (by positivity)
    linarith
  exact ⟨hm_k_full, hm_next⟩

private lemma antitone_on_le_of_succ_le {K : ℕ} {f : ℕ → ℝ}
    (hstep : ∀ k < K, f (k + 1) ≤ f k) : ∀ {a b : ℕ}, a ≤ b → b ≤ K → f b ≤ f a := by
  intro a b hab hb
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (hstep b hb) (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hb))

private lemma generic_thm_train {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ} (hR1 : 1 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_grad : ∀ ψ, ‖gradient f ψ‖ ≤ beta1 R ψ)
    (hf_hess : ∀ ψ, ‖TauCeti.hessianOperator f ψ‖ ≤ beta2 R ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    {seq : ℕ → MultiHeadSpace H T d} (hseq0 : seq 0 = θ₀)
    (hseq_succ : ∀ k, seq (k + 1) = seq k - η • gradient f (seq k))
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * f θ ≤ B ^ 2) (hη_init : η * f θ₀ ≤ B ^ 2) :
    (∀ k < K, f (seq (k + 1)) ≤ f (seq k) - (η / 2) * ‖gradient f (seq k)‖ ^ 2) ∧
      (∀ k ≤ K, ‖seq k - θ‖ ≤ 3 * B) ∧
      (∀ k ≤ K, ‖seq k - θ₀‖ ≤ 4 * B) ∧
      (∀ k ≤ K, maxHeadNorm (seq k) ≤ 3 * B + G) ∧
      f (seq K) ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤
        2 * f θ + 3 * B ^ 2 / (4 * η * (K : ℝ)) + f θ₀ / (2 * (K : ℝ)) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤ 2 * f θ + 5 * B ^ 2 / (4 * η * (K : ℝ)) := by
  have hR0 : 0 ≤ R := by linarith
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hG0 : 0 ≤ G := le_trans (maxHeadNorm_nonneg θ) hG
  have hM0 : 0 ≤ 3 * B + G := by positivity
  have hsim : ∀ m ≤ K,
      (∀ j < m, f (seq (j + 1)) ≤ f (seq j) - (η / 2) * ‖gradient f (seq j)‖ ^ 2) ∧
        (∀ j ≤ m, ‖seq j - θ‖ ≤ 3 * B) := by
    intro m
    induction m with
    | zero =>
        intro _; refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun j hj ↦ ?_⟩
        obtain rfl := Nat.eq_zero_of_le_zero hj; rw [hseq0, norm_sub_rev]; linarith
    | succ m ih =>
        intro hmK
        have hm := ih (Nat.le_of_lt hmK)
        have hhead := gdStep_head_bound f hR1 hη_pos.le hη1 hG (hm.2 m le_rfl) (hf_grad (seq m))
        have hb2_m : beta2 R (seq m) ≤ rhoFactor H T d R (3 * B + G) :=
          beta2_le_rhoFactor_of_le hT hd hR1 hM0 hhead.1
        have hb2_next : beta2 R (seq (m + 1)) ≤ rhoFactor H T d R (3 * B + G) := by
          rw [hseq_succ m]; exact beta2_le_rhoFactor_of_le hT hd hR1 hM0 hhead.2
        have hstep_m : η * max (beta2 R (seq m)) (beta2 R (seq (m + 1))) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left (max_le hb2_m hb2_next) hη_pos.le) hη_rho
        have hdesc_m : f (seq (m + 1)) ≤ f (seq m) - (η / 2) * ‖gradient f (seq m)‖ ^ 2 := by
          rw [hseq_succ m]
          refine descent_lemma_of_contDiff hf_cd (seq m) hη_pos.le hstep_m fun α hα ↦ ?_
          rw [← hseq_succ m]; exact le_trans (hf_hess _) (beta2_convex_combo_le hR0 _ _ hα.1 hα.2)
        have hdesc_all : ∀ j < m + 1,
            f (seq (j + 1)) ≤ f (seq j) - (η / 2) * ‖gradient f (seq j)‖ ^ 2 := fun j hj ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hm.1 j hlt
          · exact hdesc_m
        have hloss_m : η * ((m + 1 : ℕ) : ℝ) * f θ ≤ B ^ 2 := by
          have hmK' : ((m + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hmK
          exact le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmK' hη_pos.le) (hf_nn θ)) hη_loss
        exact ⟨hdesc_all, generic_iterate_norm_bound hR0 hf_cd hf_nn hf_min hη_pos hseq0
          hseq_succ hdesc_all hB hG hloss_m hη_init hH⟩
  obtain ⟨hdesc, hdist⟩ := hsim K le_rfl
  have hdist0 : ∀ k ≤ K, ‖seq k - θ₀‖ ≤ 4 * B := fun k hk ↦ by
    have htri : ‖seq k - θ₀‖ ≤ ‖seq k - θ‖ + ‖θ - θ₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (seq k - θ) (θ - θ₀)
    linarith [hdist k hk]
  have hhead : ∀ k ≤ K, maxHeadNorm (seq k) ≤ 3 * B + G := fun k hk ↦ by
    have htri : maxHeadNorm (seq k) ≤ maxHeadNorm (seq k - θ) + maxHeadNorm θ := by
      simpa [sub_add_cancel] using maxHeadNorm_add_le (seq k - θ) θ
    linarith [maxHeadNorm_le_norm (seq k - θ), hdist k hk]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hanti_step : ∀ k < K, f (seq (k + 1)) ≤ f (seq k) := fun k hk ↦ by
    have h0 : 0 ≤ (η / 2) * ‖gradient f (seq k)‖ ^ 2 := by positivity
    linarith [hdesc k hk]
  have hlast_le_avg : f (seq K) ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) := by
    have hcard : ((Finset.Icc 1 K).card : ℝ) = K := by rw [Nat.card_Icc]; simp
    have hle_sum : (K : ℝ) * f (seq K) ≤ ∑ k ∈ Finset.Icc 1 K, f (seq k) := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦
        antitone_on_le_of_succ_le (f := fun j ↦ f (seq j)) hanti_step
          (Finset.mem_Icc.mp hk).2 le_rfl
    exact (le_inv_mul_iff₀ hKpos).mpr hle_sum
  have havg_tight : (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤
      2 * f θ + 3 * B ^ 2 / (4 * η * (K : ℝ)) + f θ₀ / (2 * (K : ℝ)) := by
    have hind2 := generic_train_induction2 hR0 hf_cd hf_nn hf_min θ θ₀ hη_pos hK hseq0
      hseq_succ hdesc fun k hk ↦ hhead_cond_of_dist_le hR0 hB hG (hdist k hk.le) hH
    have hsq : ‖θ - θ₀‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
    have hB_sq : 3 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) ≤ 3 * B ^ 2 / (4 * η * (K : ℝ)) := by gcongr
    linarith
  have havg_main : (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤
      2 * f θ + 5 * B ^ 2 / (4 * η * (K : ℝ)) := by
    have hinit_div : f θ₀ / (2 * (K : ℝ)) ≤ B ^ 2 / (2 * η * (K : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hη_init (by positivity : 0 ≤ (2 * η * (K : ℝ))⁻¹)
      rw [show η * f θ₀ * (2 * η * (K : ℝ))⁻¹ = f θ₀ / (2 * (K : ℝ)) by
          field_simp [hη_pos.ne', hKpos.ne'],
        show B ^ 2 * (2 * η * (K : ℝ))⁻¹ = B ^ 2 / (2 * η * (K : ℝ)) by ring] at hm
      exact hm
    have h54 : 3 * B ^ 2 / (4 * η * (K : ℝ)) + B ^ 2 / (2 * η * (K : ℝ)) =
        5 * B ^ 2 / (4 * η * (K : ℝ)) := by field_simp [hη_pos.ne', hKpos.ne']; ring
    linarith
  exact ⟨hdesc, hdist, hdist0, hhead, hlast_le_avg, havg_tight, havg_main⟩

/-- Radius-parameterized training convergence theorem for `empiricalRisk` under `‖θ - θ₀‖ ≤ B`
and `maxHeadNorm θ ≤ G`. -/
theorem thm_train_of_bound {n H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2)
    (hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2) :
    (∀ k < K, empiricalRisk S (gdIterate S η θ₀ (k + 1)) ≤
        empiricalRisk S (gdIterate S η θ₀ k) -
          (η / 2) * ‖gradient (empiricalRisk S) (gdIterate S η θ₀ k)‖ ^ 2) ∧
      (∀ k ≤ K, ‖gdIterate S η θ₀ k - θ‖ ≤ 3 * B) ∧
      (∀ k ≤ K, ‖gdIterate S η θ₀ k - θ₀‖ ≤ 4 * B) ∧
      (∀ k ≤ K, maxHeadNorm (gdIterate S η θ₀ k) ≤ 3 * B + G) ∧
      empiricalRisk S (gdIterate S η θ₀ K) ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
        2 * empiricalRisk S θ + 3 * B ^ 2 / (4 * η * (K : ℝ)) +
          empiricalRisk S θ₀ / (2 * (K : ℝ)) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
        2 * empiricalRisk S θ + 5 * B ^ 2 / (4 * η * (K : ℝ)) :=
  generic_thm_train hT hd (isBoundedSampleSet_iff.mp hS).1 (contDiff_empiricalRisk S)
    (empiricalRisk_nonneg S) (norm_gradient_empiricalRisk_le_beta1_lipschitz hS)
    (norm_hessianOperator_empiricalRisk_le_beta2 hS) (minHessianEigenval_empiricalRisk_ge_beta3 hS)
    hK (gdIterate_zero S η θ₀) (gdIterate_succ S η θ₀) hB hG hH hη_pos hη1 hη_rho
    hη_loss hη_init

/-- Main training-loss convergence theorem for `empiricalRisk`. -/
theorem thm_train {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * ‖θ - θ₀‖ + maxHeadNorm θ) + 1) * ‖θ - θ₀‖ ^ 2 ≤
      Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoSmooth R θ₀ θ)⁻¹
      (min (‖θ - θ₀‖ ^ 2 / ((K : ℝ) * empiricalRisk S θ))
        (‖θ - θ₀‖ ^ 2 / empiricalRisk S θ₀)))) :
    empiricalRisk S (gdIterate S η θ₀ K) ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
        2 * empiricalRisk S θ + 5 * ‖θ - θ₀‖ ^ 2 / (4 * η * (K : ℝ)) ∧
      ‖gdIterate S η θ₀ K - θ‖ ≤ 3 * ‖θ - θ₀‖ ∧
      ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * ‖θ - θ₀‖ := by
  have hR1 : 1 ≤ R := (isBoundedSampleSet_iff.mp hS).1
  have hrho_pos : 0 < rhoSmooth R θ₀ θ := by
    rw [rhoSmooth_def]
    exact rhoFactor_pos H hT hd hR1 (by linarith [norm_nonneg (θ - θ₀), maxHeadNorm_nonneg θ])
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rest := le_trans hη (min_le_right _ _)
  have hη_rho : η * rhoFactor H T d R (3 * ‖θ - θ₀‖ + maxHeadNorm θ) ≤ 1 := by
    have hle : η ≤ 1 / rhoSmooth R θ₀ θ := by
      rw [one_div]; exact le_trans hη_rest (min_le_left _ _)
    rw [← rhoSmooth_def]; exact (le_div_iff₀ hrho_pos).mp hle
  have hη_rest2 := le_trans hη_rest (min_le_right _ _)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ ‖θ - θ₀‖ ^ 2 := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hKpos (empiricalRisk_pos hn S θ))).mp
      (le_trans hη_rest2 (min_le_left _ _))
  have hη_init : η * empiricalRisk S θ₀ ≤ ‖θ - θ₀‖ ^ 2 :=
    (le_div_iff₀ (empiricalRisk_pos hn S θ₀)).mp (le_trans hη_rest2 (min_le_right _ _))
  have hres := thm_train_of_bound hT hd hS hK le_rfl le_rfl hH hη_pos hη1 hη_rho hη_loss hη_init
  exact ⟨hres.2.2.2.2.1, hres.2.2.2.2.2.2, hres.2.1 K le_rfl, hres.2.2.1 K le_rfl⟩

/-- Radius-parameterized training convergence theorem for `looEmpiricalRisk` along `looGdIterate`.
Accepts the same bounds via `looEmpiricalRisk_le_empiricalRisk`. -/
theorem thm_train_loo_of_bound {n H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2)
    (hη_init : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2) :
    (∀ k < K, looEmpiricalRisk S i (looGdIterate S i η θ₀ (k + 1)) ≤
        looEmpiricalRisk S i (looGdIterate S i η θ₀ k) -
          (η / 2) * ‖gradient (looEmpiricalRisk S i) (looGdIterate S i η θ₀ k)‖ ^ 2) ∧
      (∀ k ≤ K, ‖looGdIterate S i η θ₀ k - θ‖ ≤ 3 * B) ∧
      (∀ k ≤ K, ‖looGdIterate S i η θ₀ k - θ₀‖ ≤ 4 * B) ∧
      (∀ k ≤ K, maxHeadNorm (looGdIterate S i η θ₀ k) ≤ 3 * B + G) ∧
      looEmpiricalRisk S i (looGdIterate S i η θ₀ K) ≤
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
        2 * looEmpiricalRisk S i θ + 3 * B ^ 2 / (4 * η * (K : ℝ)) +
          looEmpiricalRisk S i θ₀ / (2 * (K : ℝ)) ∧
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
        2 * looEmpiricalRisk S i θ + 5 * B ^ 2 / (4 * η * (K : ℝ)) :=
  generic_thm_train hT hd (isBoundedSampleSet_iff.mp hS).1 (contDiff_looEmpiricalRisk S i)
    (looEmpiricalRisk_nonneg S i) (norm_gradient_looEmpiricalRisk_le_beta1_lipschitz hS i)
    (norm_hessianOperator_looEmpiricalRisk_le_beta2 hS i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) hK (looGdIterate_zero S i η θ₀)
    (looGdIterate_succ S i η θ₀) hB hG hH hη_pos hη1 hη_rho hη_loss hη_init

private lemma generic_sum_range_le {H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ} (hR1 : 1 ≤ R)
    {f : MultiHeadSpace H T d → ℝ} (hf_cd : ContDiff ℝ 2 f) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_grad : ∀ ψ, ‖gradient f ψ‖ ≤ beta1 R ψ)
    (hf_hess : ∀ ψ, ‖TauCeti.hessianOperator f ψ‖ ≤ beta2 R ψ)
    (hf_min : ∀ ψ, -(Real.sqrt H)⁻¹ * beta3 R ψ * f ψ ≤ minHessianEigenval f ψ)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    {seq : ℕ → MultiHeadSpace H T d} (hseq0 : seq 0 = θ₀)
    (hseq_succ : ∀ k, seq (k + 1) = seq k - η • gradient f (seq k))
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1) (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * f θ ≤ B ^ 2) (hη_init : η * f θ₀ ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, f (seq k) ≤ 2 * (K : ℝ) * f θ + 5 * B ^ 2 / (4 * η) ∧
      ∑ k ∈ Finset.range K, f (seq k) ≤ 2 * (K : ℝ) * f θ + 9 * B ^ 2 / (4 * η) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hres := generic_thm_train hT hd hR1 hf_cd hf_nn hf_grad hf_hess hf_min hK hseq0 hseq_succ
    hB hG hH hη_pos hη1 hη_rho hη_loss hη_init
  have htight := mul_le_mul_of_nonneg_left hres.2.2.2.2.2.1 hKpos.le
  rw [show (K : ℝ) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K, f (seq k)) =
        ∑ k ∈ Finset.Icc 1 K, f (seq k) by field_simp [hKpos.ne'],
      show (K : ℝ) * (2 * f θ + 3 * B ^ 2 / (4 * η * (K : ℝ)) + f θ₀ / (2 * (K : ℝ))) =
        2 * (K : ℝ) * f θ + 3 * B ^ 2 / (4 * η) + f θ₀ / 2 by
        field_simp [hKpos.ne', hη_pos.ne']] at htight
  have hinit_div : f θ₀ ≤ B ^ 2 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
  have h54 : 3 * B ^ 2 / (4 * η) + (B ^ 2 / η) / 2 = 5 * B ^ 2 / (4 * η) := by
    field_simp [hη_pos.ne']; ring
  have h94 : B ^ 2 / η + 3 * B ^ 2 / (4 * η) + (B ^ 2 / η) / 2 = 9 * B ^ 2 / (4 * η) := by
    field_simp [hη_pos.ne']; ring
  have hsh := sum_range_shift_le K (f := fun k ↦ f (seq k)) (fun k ↦ hf_nn _)
  rw [hseq0, ← sum_Icc_one_eq_sum_range_succ K (fun k ↦ f (seq k))] at hsh
  exact ⟨by linarith, by linarith⟩

/-- Unnormalized sum bounds $\sum_{k=1}^K \widehat{L}(\boldsymbol{\theta}_k)$ and
$\sum_{k=0}^{K-1} \widehat{L}(\boldsymbol{\theta}_k)$ from `thm_train_of_bound`. -/
theorem sum_empiricalRisk_range_le {n H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ B ^ 2)
    (hη_init : η * empiricalRisk S θ₀ ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, empiricalRisk S (gdIterate S η θ₀ k) ≤
        2 * (K : ℝ) * empiricalRisk S θ + 5 * B ^ 2 / (4 * η) ∧
      ∑ k ∈ Finset.range K, empiricalRisk S (gdIterate S η θ₀ k) ≤
        2 * (K : ℝ) * empiricalRisk S θ + 9 * B ^ 2 / (4 * η) :=
  generic_sum_range_le hT hd (isBoundedSampleSet_iff.mp hS).1 (contDiff_empiricalRisk S)
    (empiricalRisk_nonneg S) (norm_gradient_empiricalRisk_le_beta1_lipschitz hS)
    (norm_hessianOperator_empiricalRisk_le_beta2 hS) (minHessianEigenval_empiricalRisk_ge_beta3 hS)
    hK (gdIterate_zero S η θ₀) (gdIterate_succ S η θ₀) hB hG hH hη_pos hη1 hη_rho
    hη_loss hη_init

/-- Unnormalized sum bounds $\sum_{k=1}^K \widehat{L}^{\neg i}(\boldsymbol{\theta}_k^{\neg i})$
and $\sum_{k=0}^{K-1} \widehat{L}^{\neg i}(\boldsymbol{\theta}_k^{\neg i})$ from
`thm_train_loo_of_bound`. -/
theorem sum_looEmpiricalRisk_range_le {n H T d : ℕ} (hT : 0 < T) (hd : 0 < d) {R B G : ℝ}
    {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S) (i : Fin n)
    {θ θ₀ : MultiHeadSpace H T d} {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hB : ‖θ - θ₀‖ ≤ B) (hG : maxHeadNorm θ ≤ G)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * B + G) + 1) * B ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hη_rho : η * rhoFactor H T d R (3 * B + G) ≤ 1)
    (hη_loss : η * (K : ℝ) * looEmpiricalRisk S i θ ≤ B ^ 2)
    (hη_init : η * looEmpiricalRisk S i θ₀ ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
        2 * (K : ℝ) * looEmpiricalRisk S i θ + 5 * B ^ 2 / (4 * η) ∧
      ∑ k ∈ Finset.range K, looEmpiricalRisk S i (looGdIterate S i η θ₀ k) ≤
        2 * (K : ℝ) * looEmpiricalRisk S i θ + 9 * B ^ 2 / (4 * η) :=
  generic_sum_range_le hT hd (isBoundedSampleSet_iff.mp hS).1 (contDiff_looEmpiricalRisk S i)
    (looEmpiricalRisk_nonneg S i) (norm_gradient_looEmpiricalRisk_le_beta1_lipschitz hS i)
    (norm_hessianOperator_looEmpiricalRisk_le_beta2 hS i)
    (minHessianEigenval_looEmpiricalRisk_ge_beta3 hS i) hK (looGdIterate_zero S i η θ₀)
    (looGdIterate_succ S i η θ₀) hB hG hH hη_pos hη1 hη_rho hη_loss hη_init

/-- Training-loss and iterate-norm convergence under near-initialization realizability. -/
theorem coro_train_interpol {n H T d : ℕ} (hn : 0 < n) (hT : 0 < T) (hd : 0 < d)
    {R : ℝ} {S : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ} (hS : IsBoundedSampleSet R S)
    {θ₀ : MultiHeadSpace H T d} {g₀ g : ℝ → ℝ} (hNNR : IsNearInitRealizable S θ₀ g₀ g)
    {η : ℝ} {K : ℕ} (hK : 0 < K)
    (hH : 36 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
      (3 * Real.sqrt d * R ^ 2 * (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))) + 1) *
        g₀ (1 / (K : ℝ)) ^ 2 ≤ Real.sqrt H)
    (hη_pos : 0 < η)
    (hη : η ≤ min 1 (min (rhoFactor H T d R (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))))⁻¹
      (min (g₀ 1 ^ 2) (g₀ 1 ^ 2 / empiricalRisk S θ₀)))) :
    empiricalRisk S (gdIterate S η θ₀ K) ≤
        2 / (K : ℝ) + 5 * g₀ (1 / (K : ℝ)) ^ 2 / (4 * η * (K : ℝ)) ∧
      ‖gdIterate S η θ₀ K - θ₀‖ ≤ 4 * g₀ (1 / (K : ℝ)) := by
  have hS' := isBoundedSampleSet_iff.mp hS
  have hR1 : 1 ≤ R := hS'.1
  have hNNR' := isNearInitRealizable_iff.mp hNNR
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have heps_pos : 0 < 1 / (K : ℝ) := by positivity
  have heps_le : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hK) hKpos.le
  rcases hNNR'.2.2.2 (1 / (K : ℝ)) heps_pos with ⟨θ, hθ_loss, hθ_dist, hθ_head⟩
  have hnn_eps := hNNR'.2.2.1 (1 / (K : ℝ)) heps_pos
  have hnn_one := hNNR'.2.2.1 1 zero_lt_one
  have hg₀_sq : g₀ 1 ^ 2 ≤ g₀ (1 / (K : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnn_one.1 (hNNR'.1 heps_pos zero_lt_one heps_le) 2
  have hη1 : η ≤ 1 := le_trans hη (min_le_left _ _)
  have hη_rest := le_trans hη (min_le_right _ _)
  have hrho_pos : 0 < rhoFactor H T d R (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))) :=
    rhoFactor_pos H hT hd hR1 (by linarith [hnn_eps.1, hnn_eps.2])
  have hη_rho : η * rhoFactor H T d R (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))) ≤ 1 := by
    have hle : η ≤ 1 / rhoFactor H T d R (3 * g₀ (1 / (K : ℝ)) + g (1 / (K : ℝ))) := by
      rw [one_div]; exact le_trans hη_rest (min_le_left _ _)
    exact (le_div_iff₀ hrho_pos).mp hle
  have hη_rest2 := le_trans hη_rest (min_le_right _ _)
  have hη_loss : η * (K : ℝ) * empiricalRisk S θ ≤ g₀ (1 / (K : ℝ)) ^ 2 := by
    have hK_loss : (K : ℝ) * empiricalRisk S θ ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hθ_loss hKpos.le
      rwa [mul_one_div_cancel hKpos.ne'] at hm
    calc η * (K : ℝ) * empiricalRisk S θ = η * ((K : ℝ) * empiricalRisk S θ) := by ring
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hK_loss hη_pos.le
      _ = η := mul_one _
      _ ≤ g₀ 1 ^ 2 := le_trans hη_rest2 (min_le_left _ _)
      _ ≤ g₀ (1 / (K : ℝ)) ^ 2 := hg₀_sq
  have hη_init : η * empiricalRisk S θ₀ ≤ g₀ (1 / (K : ℝ)) ^ 2 :=
    le_trans ((le_div_iff₀ (empiricalRisk_pos hn S θ₀)).mp (le_trans hη_rest2 (min_le_right _ _)))
      hg₀_sq
  have hres := thm_train_of_bound hT hd hS hK hθ_dist hθ_head hH hη_pos hη1 hη_rho hη_loss hη_init
  have hlast_le := le_trans hres.2.2.2.2.1 hres.2.2.2.2.2.2
  have h2_loss : 2 * empiricalRisk S θ ≤ 2 / (K : ℝ) :=
    (mul_le_mul_of_nonneg_left hθ_loss zero_le_two).trans_eq (by ring)
  exact ⟨by linarith, hres.2.2.1 K le_rfl⟩

end Papers.arxiv_2310_12680
