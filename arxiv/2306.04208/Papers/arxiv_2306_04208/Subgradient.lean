module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04208.Traces

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Sufficient Decrease, Subgradient Relative Error, and Cluster-Point Criticality

This module formalizes Remark 3.6(i) on iterate boundedness together with
Lemmas 3.1, 3.2, and 3.3 of Chenzheng Guo and
Jing Zhao (`arXiv:2306.04208v1`).

## Main declarations

- Sufficient decrease and square-summable subproblem steps (`\label{lem31}`, eqs. `(3.9)`–`(3.20)`):
  `realObjectiveL_hat_le`, `realObjectiveL_succ_le_hat_sub_sq`,
  `realObjectiveL_succ_le_hat_and_hat_le`, `realObjectiveL_succ_le_sub_sq`,
  `realObjectiveL_hat_succ_le_sub_sq`, `antitone_realObjectiveL_tiBASAP`,
  `antitone_realObjectiveL_hat_tiBASAP`, `exists_common_limit_realObjectiveL_tiBASAP`,
  `summable_norm_sub_hat_sq_tiBASAP`, `tendsto_norm_sub_hat_zero_tiBASAP`,
  `tiBASAP_sufficient_decrease`, `adaptiveTiBASAP_sufficient_decrease`.
- Coercive iterate boundedness: `isBounded_range_tiBASAP`.
- Explicit subgradient components and relative error bound (`\label{lem32}`, eqs. `(3.25)`,
  `(3.22)`, `(3.26)`): `subgradQx`, `subgradPx`, `subgradPy`,
  `subgradQx_mem_partialSubdiffX_objectiveL`, `subgradPy_mem_partialSubdiffY_objectiveL`,
  `tiBASAP_subgradient_of_decomp`, `tiBASAP_subgradient_relative_error`.
- Cluster-point set compactness, constancy of `L`, criticality, and vanishing distance:
  `tiBASAP_clusterSet_properties`, `tiBASAP_clusterSet_subset_critSet`,
  `adaptiveTiBASAP_clusterSet_subset_critSet`.

## Source correspondence

- `ABPLM.tex`:
  - Remark 3.6(i) (`\label{rem31}`, line 629): `isBounded_range_tiBASAP`.
  - Lemma 3.1 (`\label{lem31}`, eqs. `(3.9)`–`(3.20)`, lines 635–732):
    `realObjectiveL_succ_le_hat_sub_sq`, `realObjectiveL_succ_le_hat_and_hat_le`,
    `realObjectiveL_succ_le_sub_sq`, `realObjectiveL_hat_succ_le_sub_sq`,
    `exists_common_limit_realObjectiveL_tiBASAP`, `summable_norm_sub_hat_sq_tiBASAP`,
    `tendsto_norm_sub_hat_zero_tiBASAP`, `tiBASAP_sufficient_decrease`.
  - Lemma 3.2 (`\label{lem32}`, eqs. `(3.25)`, `(3.22)`, `(3.26)`, lines 735–855):
    `subgradQx`, `subgradPx`, `subgradPy`, `tiBASAP_subgradient_of_decomp`,
    `tiBASAP_subgradient_relative_error`.
  - Lemma 3.3 (`\label{lem34}`, eq. `(3.29)`, lines 863–917):
    `tiBASAP_clusterSet_properties`, `tiBASAP_clusterSet_subset_critSet`.
  - Algorithm 2 (`\label{alg2}`, line 608): `adaptiveTiBASAP_sufficient_decrease`,
    `adaptiveTiBASAP_clusterSet_subset_critSet`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3–4 items).
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Sufficient Decrease and Square-Summable Residuals (Lemma 3.1) -/

section SufficientDecrease

private lemma bregmanDivergence_self_of_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ϕ : H → ℝ} (hdiff : Differentiable ℝ ϕ) (x : H) :
    bregmanDivergence ϕ x x = 0 := by
  rw [bregmanDivergence_eq_sub_inner_gradient (hdiff x) x]
  simp

private lemma sum_range_sub_succ (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u k - u (k + 1)) = u 0 - u N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
  {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
  {t αMax βMax : ℝ} {α β : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
  {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : ℕ → EuclideanSpace ℝ (Fin m)}

/-- Monotone acceptance inequality for the real-valued objective trace:
`realObjectiveL f Q g (x̂_k, ŷ_k) ≤ realObjectiveL f Q g (x_k, y_k)`. -/
theorem realObjectiveL_hat_le
    (hQ_bot : ∀ w, Q w ≠ ⊥)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    realObjectiveL f Q g (jointPair (xHat k) (yHat k)) ≤
      realObjectiveL f Q g (jointPair (x k) (y k)) := by
  obtain ⟨hdom_xy, hdom_hat, _⟩ := htr.mem_effDom hQ_bot k
  have hle := htr.objectiveL_hat_le k
  have hbotL : ∀ z, objectiveL f Q g z ≠ ⊥ := objectiveL_ne_bot hQ_bot
  have hdomL_xy : jointPair (x k) (y k) ∈ effDom (objectiveL f Q g) := by
    rwa [effDom_objectiveL_eq hQ_bot]
  have hdomL_hat : jointPair (xHat k) (yHat k) ∈ effDom (objectiveL f Q g) := by
    rwa [effDom_objectiveL_eq hQ_bot]
  rw [← coe_toReal_of_mem_effDom hbotL hdomL_hat, ← coe_toReal_of_mem_effDom hbotL hdomL_xy,
    EReal.coe_le_coe_iff] at hle
  rwa [realObjectiveL_def, realObjectiveL_def]

/-- One-step sufficient decrease from the extrapolated iterate `(x̂_k, ŷ_k)` to `(x_{k+1}, y_{k+1})`
(eq. `(3.15)` in `\label{lem31}`):
`L(x_{k+1}, y_{k+1}) ≤ L(x̂_k, ŷ_k) - ρ * ‖(x_{k+1} - x̂_k, y_{k+1} - ŷ_k)‖ ^ 2`. -/
theorem realObjectiveL_succ_le_hat_sub_sq
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    realObjectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) ≤
      realObjectiveL f Q g (jointPair (xHat k) (yHat k)) -
        descentModulus Lf Lg θ₁ θ₂ *
          ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  obtain ⟨_, hdom_hat, hdom_mid⟩ := htr.mem_effDom hQ_bot k
  have hdom_next : jointPair (x (k + 1)) (y (k + 1)) ∈ effDom Q :=
    (htr.mem_effDom hQ_bot (k + 1)).1
  have hf_desc : f (x (k + 1)) ≤ f (xHat k) + ⟪gradient f (xHat k), x (k + 1) - xHat k⟫_ℝ +
      (Lf / 2) * ‖x (k + 1) - xHat k‖ ^ 2 := by
    have h := descent_lemma (hA1.contDiff_f.differentiable one_ne_zero) hA1.lip_grad_f
      (x (k + 1)) (xHat k)
    rwa [real_inner_comm (gradient f (xHat k)) (x (k + 1) - xHat k)] at h
  have hx_min : xSubproblemObj f Q ϕ₁ (xHat k) (yHat k) (x (k + 1)) ≤
      xSubproblemObj f Q ϕ₁ (xHat k) (yHat k) (xHat k) :=
    htr.isMin_x k (Set.mem_univ (xHat k))
  rw [xSubproblemObj_def, xSubproblemObj_def, bregmanDivergence_self_of_diff hA1.diff_ϕ₁, add_zero,
    ← coe_toReal_of_mem_effDom hQ_bot hdom_mid, ← coe_toReal_of_mem_effDom hQ_bot hdom_hat,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_min
  have hx_opt : (Q (jointPair (x (k + 1)) (yHat k))).toReal +
      ⟪gradient f (xHat k), x (k + 1) - xHat k⟫_ℝ +
      bregmanDivergence ϕ₁ (x (k + 1)) (xHat k) ≤
      (Q (jointPair (xHat k) (yHat k))).toReal := by
    rw [inner_sub_right]
    linarith
  have hϕ₁_lb := bregmanDivergence_ge_half_theta_norm_sq hA1.strongConvex_ϕ₁
    (Set.mem_univ (x (k + 1))) (Set.mem_univ (xHat k)) (hA1.diff_ϕ₁ (xHat k))
  have hg_desc : g (y (k + 1)) ≤ g (yHat k) + ⟪gradient g (yHat k), y (k + 1) - yHat k⟫_ℝ +
      (Lg / 2) * ‖y (k + 1) - yHat k‖ ^ 2 := by
    have h := descent_lemma (hA1.contDiff_g.differentiable one_ne_zero) hA1.lip_grad_g
      (y (k + 1)) (yHat k)
    rwa [real_inner_comm (gradient g (yHat k)) (y (k + 1) - yHat k)] at h
  have hy_min : ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k) (y (k + 1)) ≤
      ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k) (yHat k) :=
    htr.isMin_y k (Set.mem_univ (yHat k))
  rw [ySubproblemObj_def, ySubproblemObj_def, bregmanDivergence_self_of_diff hA1.diff_ϕ₂, add_zero,
    ← coe_toReal_of_mem_effDom hQ_bot hdom_next, ← coe_toReal_of_mem_effDom hQ_bot hdom_mid,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_min
  have hy_opt : (Q (jointPair (x (k + 1)) (y (k + 1)))).toReal +
      ⟪gradient g (yHat k), y (k + 1) - yHat k⟫_ℝ +
      bregmanDivergence ϕ₂ (y (k + 1)) (yHat k) ≤
      (Q (jointPair (x (k + 1)) (yHat k))).toReal := by
    rw [inner_sub_right]
    linarith
  have hϕ₂_lb := bregmanDivergence_ge_half_theta_norm_sq hA1.strongConvex_ϕ₂
    (Set.mem_univ (y (k + 1))) (Set.mem_univ (yHat k)) (hA1.diff_ϕ₂ (yHat k))
  have hρx : descentModulus Lf Lg θ₁ θ₂ * ‖x (k + 1) - xHat k‖ ^ 2 ≤
      ((θ₁ - Lf) / 2) * ‖x (k + 1) - xHat k‖ ^ 2 := by
    rw [descentModulus_def]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hρy : descentModulus Lf Lg θ₁ θ₂ * ‖y (k + 1) - yHat k‖ ^ 2 ≤
      ((θ₂ - Lg) / 2) * ‖y (k + 1) - yHat k‖ ^ 2 := by
    rw [descentModulus_def]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [realObjectiveL_eq_of_mem_effDom hQ_bot hdom_next,
    realObjectiveL_eq_of_mem_effDom hQ_bot hdom_hat, norm_jointPair_sq]
  simp only [jointPair_fst, jointPair_snd]
  linarith

/-- Sandwich monotonicity `L(x_{k+1}, y_{k+1}) ≤ L(x̂_k, ŷ_k) ≤ L(x_k, y_k)` (eq. `(3.17)` in
`\label{lem31}`). -/
theorem realObjectiveL_succ_le_hat_and_hat_le
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    realObjectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) ≤
        realObjectiveL f Q g (jointPair (xHat k) (yHat k)) ∧
      realObjectiveL f Q g (jointPair (xHat k) (yHat k)) ≤
        realObjectiveL f Q g (jointPair (x k) (y k)) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hdec := realObjectiveL_succ_le_hat_sub_sq hA1 htr k
  have hnn : 0 ≤ descentModulus Lf Lg θ₁ θ₂ *
      ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 :=
    mul_nonneg hA1.descentModulus_pos.le (sq_nonneg _)
  exact ⟨by linarith, realObjectiveL_hat_le hQ_bot htr k⟩

/-- Sufficient decrease of primary iterates `(x_k, y_k)` (first inequality in eq. `(3.9)`). -/
theorem realObjectiveL_succ_le_sub_sq
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    realObjectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) ≤
      realObjectiveL f Q g (jointPair (x k) (y k)) -
        descentModulus Lf Lg θ₁ θ₂ *
          ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  linarith [realObjectiveL_succ_le_hat_sub_sq hA1 htr k, realObjectiveL_hat_le hQ_bot htr k]

/-- Sufficient decrease of extrapolated iterates `(x̂_k, ŷ_k)`
(second inequality in eq. `(3.9)`). -/
theorem realObjectiveL_hat_succ_le_sub_sq
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    realObjectiveL f Q g (jointPair (xHat (k + 1)) (yHat (k + 1))) ≤
      realObjectiveL f Q g (jointPair (xHat k) (yHat k)) -
        descentModulus Lf Lg θ₁ θ₂ *
          ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  linarith [realObjectiveL_hat_le hQ_bot htr (k + 1), realObjectiveL_succ_le_hat_sub_sq hA1 htr k]

/-- Monotonicity (`Antitone`) of `k ↦ realObjectiveL f Q g (jointPair (x k) (y k))`
(`\label{lem31}`(i)). -/
theorem antitone_realObjectiveL_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Antitone (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) :=
  antitone_nat_of_succ_le fun k ↦
    (realObjectiveL_succ_le_hat_and_hat_le hA1 htr k).1.trans
      (realObjectiveL_succ_le_hat_and_hat_le hA1 htr k).2

/-- Monotonicity (`Antitone`) of `k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))`
(`\label{lem31}`(i)). -/
theorem antitone_realObjectiveL_hat_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Antitone (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) :=
  antitone_nat_of_succ_le fun k ↦
    (realObjectiveL_succ_le_hat_and_hat_le hA1 htr (k + 1)).2.trans
      (realObjectiveL_succ_le_hat_and_hat_le hA1 htr k).1

private lemma exists_lower_bound_realObjectiveL_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    ∃ B : ℝ, ∀ k, B ≤ realObjectiveL f Q g (jointPair (x k) (y k)) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ z, objectiveL f Q g z ≠ ⊥ := objectiveL_ne_bot hQ_bot
  obtain ⟨B, hB⟩ := hA1.exists_lower_bound
  refine ⟨B, fun k ↦ ?_⟩
  have hdom : jointPair (x k) (y k) ∈ effDom (objectiveL f Q g) := by
    rw [effDom_objectiveL_eq hQ_bot]
    exact (htr.mem_effDom hQ_bot k).1
  have hle := hB (jointPair (x k) (y k))
  rw [← coe_toReal_of_mem_effDom hbotL hdom, EReal.coe_le_coe_iff] at hle
  rwa [realObjectiveL_def]

/-- Convergence of both `L(x_k, y_k)` and `L(x̂_k, ŷ_k)` to a common finite limit `LStar` from
above (`\label{lem31}`(i)). -/
theorem exists_common_limit_realObjectiveL_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    ∃ LStar : ℝ,
      (∀ k, LStar ≤ realObjectiveL f Q g (jointPair (x k) (y k))) ∧
      Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) atTop (𝓝 LStar) ∧
      Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) atTop (𝓝 LStar) := by
  let u : ℕ → ℝ := fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))
  let uHat : ℕ → ℝ := fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))
  obtain ⟨B, hB⟩ := exists_lower_bound_realObjectiveL_tiBASAP hA1 htr
  have hbdd : BddBelow (Set.range u) := ⟨B, by rintro _ ⟨k, rfl⟩; exact hB k⟩
  have hanti : Antitone u := antitone_realObjectiveL_tiBASAP hA1 htr
  have hu_lim : Tendsto u atTop (𝓝 (⨅ k, u k)) := tendsto_atTop_ciInf hanti hbdd
  have hu_succ : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 (⨅ k, u k)) :=
    (tendsto_add_atTop_iff_nat 1).2 hu_lim
  have huHat_lim : Tendsto uHat atTop (𝓝 (⨅ k, u k)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hu_succ hu_lim
      (fun k ↦ (realObjectiveL_succ_le_hat_and_hat_le hA1 htr k).1)
      (fun k ↦ (realObjectiveL_succ_le_hat_and_hat_le hA1 htr k).2)
  exact ⟨⨅ k, u k, fun k ↦ ciInf_le hbdd k, hu_lim, huHat_lim⟩

/-- Square-summability `∑_k ‖(x_{k+1} - x̂_k, y_{k+1} - ŷ_k)‖ ^ 2 < ∞` (`\label{lem31}`(ii),
eq. `(3.19)`). -/
theorem summable_norm_sub_hat_sq_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Summable (fun k ↦ ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2) := by
  let u : ℕ → ℝ := fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))
  let ρ : ℝ := descentModulus Lf Lg θ₁ θ₂
  have hρ : 0 < ρ := hA1.descentModulus_pos
  obtain ⟨B, hB⟩ := exists_lower_bound_realObjectiveL_tiBASAP hA1 htr
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := (u 0 - B) / ρ) fun N ↦ ?_
  rw [le_div_iff₀ hρ, Finset.sum_mul]
  have hstep : ∀ k ∈ Finset.range N,
      ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 * ρ ≤ u k - u (k + 1) := by
    intro k _
    have hd := realObjectiveL_succ_le_sub_sq hA1 htr k
    dsimp only [u, ρ]
    linarith
  calc ∑ k ∈ Finset.range N, ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2 * ρ
      ≤ ∑ k ∈ Finset.range N, (u k - u (k + 1)) := Finset.sum_le_sum hstep
    _ = u 0 - u N := sum_range_sub_succ u N
    _ ≤ u 0 - B := by linarith [hB N]

/-- Vanishing subproblem step residuals `‖(x_{k+1} - x̂_k, y_{k+1} - ŷ_k)‖ → 0`,
`‖x_{k+1} - x̂_k‖ → 0`, and `‖y_{k+1} - ŷ_k‖ → 0` (`\label{lem31}`(ii), eq. `(3.20)`). -/
theorem tendsto_norm_sub_hat_zero_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Tendsto (fun k ↦ ‖jointPair (x (k + 1)) (y (k + 1)) - jointPair (xHat k) (yHat k)‖)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xHat k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - yHat k‖) atTop (𝓝 0) := by
  have hsq_lim := (summable_norm_sub_hat_sq_tiBASAP hA1 htr).tendsto_atTop_zero
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  have hjoint : Tendsto
      (fun k ↦ ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) atTop (𝓝 0) :=
    hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hjoint' : Tendsto
      (fun k ↦ ‖jointPair (x (k + 1)) (y (k + 1)) - jointPair (xHat k) (yHat k)‖)
      atTop (𝓝 0) :=
    hjoint.congr fun k ↦ by rw [jointPair_sub]
  exact ⟨hjoint',
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_fst_le_jointPair _ _) hjoint,
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_snd_le_jointPair _ _) hjoint⟩

/-- Complete sufficient-decrease and vanishing-residual statement for Algorithm 1
(`\label{lem31}`, eq. `(3.9)`). -/
theorem tiBASAP_sufficient_decrease
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Antitone (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) ∧
      Antitone (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) ∧
      (∃ LStar : ℝ,
        Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) atTop (𝓝 LStar) ∧
        Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) atTop (𝓝 LStar)) ∧
      (∀ k, realObjectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) ≤
        realObjectiveL f Q g (jointPair (x k) (y k)) -
          descentModulus Lf Lg θ₁ θ₂ *
            ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2) ∧
      (∀ k, realObjectiveL f Q g (jointPair (xHat (k + 1)) (yHat (k + 1))) ≤
        realObjectiveL f Q g (jointPair (xHat k) (yHat k)) -
          descentModulus Lf Lg θ₁ θ₂ *
            ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2) ∧
      Summable (fun k ↦ ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xHat k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - yHat k‖) atTop (𝓝 0) := by
  obtain ⟨LStar, _, hlim, hlimHat⟩ := exists_common_limit_realObjectiveL_tiBASAP hA1 htr
  obtain ⟨_, hx_zero, hy_zero⟩ := tendsto_norm_sub_hat_zero_tiBASAP hA1 htr
  exact ⟨antitone_realObjectiveL_tiBASAP hA1 htr, antitone_realObjectiveL_hat_tiBASAP hA1 htr,
    ⟨LStar, hlim, hlimHat⟩, realObjectiveL_succ_le_sub_sq hA1 htr,
    realObjectiveL_hat_succ_le_sub_sq hA1 htr, summable_norm_sub_hat_sq_tiBASAP hA1 htr,
    hx_zero, hy_zero⟩

/-- Sufficient-decrease corollary for Algorithm 2 (Adaptive TiBASAP). -/
theorem adaptiveTiBASAP_sufficient_decrease
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat) :
    Antitone (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) ∧
      Antitone (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) ∧
      (∃ LStar : ℝ,
        Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) atTop (𝓝 LStar) ∧
        Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (xHat k) (yHat k))) atTop (𝓝 LStar)) ∧
      Summable (fun k ↦ ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - xHat k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖y (k + 1) - yHat k‖) atTop (𝓝 0) := by
  have h := tiBASAP_sufficient_decrease hA1 had.isTiBASAPTrace
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### Boundedness of Iterates under Coercivity (Remark 3.6(i)) -/

private lemma isBounded_fst_snd_of_jointPair
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ jointPair (x k) (y k))) :
    Bornology.IsBounded (Set.range x) ∧ Bornology.IsBounded (Set.range y) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hbdd
  refine ⟨Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 R) fun _ ⟨k, hk⟩ ↦ ?_,
    Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 R) fun _ ⟨k, hk⟩ ↦ ?_⟩
  · subst hk; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le_jointPair (x k) (y k)).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self k))
  · subst hk; rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_snd_le_jointPair (x k) (y k)).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self k))

/-- Boundedness of the primary and extrapolated iterate sequences under coercivity of `L` and
monotone objective decrease. -/
theorem isBounded_range_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Bornology.IsBounded (Set.range fun k ↦ jointPair (x k) (y k)) ∧
      Bornology.IsBounded (Set.range fun k ↦ jointPair (xHat k) (yHat k)) ∧
      Bornology.IsBounded (Set.range x) ∧ Bornology.IsBounded (Set.range y) ∧
      Bornology.IsBounded (Set.range xHat) ∧ Bornology.IsBounded (Set.range yHat) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ z, objectiveL f Q g z ≠ ⊥ := objectiveL_ne_bot hQ_bot
  let M : ℝ := realObjectiveL f Q g (jointPair (x 0) (y 0))
  have hsub_bdd := isBounded_sublevel_of_isCoercive hA2.coercive_L M
  have hanti := antitone_realObjectiveL_tiBASAP hA1 htr
  have hrange_xy : (Set.range fun k ↦ jointPair (x k) (y k)) ⊆
      {z | objectiveL f Q g z ≤ (M : EReal)} := by
    rintro _ ⟨k, rfl⟩
    have hdomL : jointPair (x k) (y k) ∈ effDom (objectiveL f Q g) := by
      rw [effDom_objectiveL_eq hQ_bot]; exact (htr.mem_effDom hQ_bot k).1
    rw [Set.mem_ofPred_eq, ← coe_toReal_of_mem_effDom hbotL hdomL, EReal.coe_le_coe_iff,
      ← realObjectiveL_def]
    exact hanti (Nat.zero_le k)
  have hrange_hat : (Set.range fun k ↦ jointPair (xHat k) (yHat k)) ⊆
      {z | objectiveL f Q g z ≤ (M : EReal)} := by
    rintro _ ⟨k, rfl⟩
    have hdomL : jointPair (xHat k) (yHat k) ∈ effDom (objectiveL f Q g) := by
      rw [effDom_objectiveL_eq hQ_bot]; exact (htr.mem_effDom hQ_bot k).2.1
    rw [Set.mem_ofPred_eq, ← coe_toReal_of_mem_effDom hbotL hdomL, EReal.coe_le_coe_iff,
      ← realObjectiveL_def]
    exact (realObjectiveL_hat_le hQ_bot htr k).trans (hanti (Nat.zero_le k))
  have hbdd_xy := hsub_bdd.subset hrange_xy
  have hbdd_hat := hsub_bdd.subset hrange_hat
  obtain ⟨hbdd_x, hbdd_y⟩ := isBounded_fst_snd_of_jointPair hbdd_xy
  obtain ⟨hbdd_xHat, hbdd_yHat⟩ := isBounded_fst_snd_of_jointPair hbdd_hat
  exact ⟨hbdd_xy, hbdd_hat, hbdd_x, hbdd_y, hbdd_xHat, hbdd_yHat⟩

end SufficientDecrease

/-! ### Explicit Subgradient Components and Relative Error Bound (Lemma 3.2) -/

section SubgradientDefs

/-- Intermediate `x`-block subgradient component
`q_x^{k+1} = ∇f(x_{k+1}) - ∇f(x̂_k) - ∇ϕ₁(x_{k+1}) + ∇ϕ₁(x̂_k)`. -/
noncomputable def subgradQx {n : ℕ} (f ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext xHat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient f xNext - gradient f xHat - gradient ϕ₁ xNext + gradient ϕ₁ xHat

theorem subgradQx_def {n : ℕ} (f ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext xHat : EuclideanSpace ℝ (Fin n)) :
    subgradQx f ϕ₁ xNext xHat =
      gradient f xNext - gradient f xHat - gradient ϕ₁ xNext + gradient ϕ₁ xHat := by
  rfl

/-- Coupled `x`-block subgradient component
`p_x^{k+1} = ∇_x q(x_{k+1}, y_{k+1}) - ∇_x q(x_{k+1}, ŷ_k) + q_x^{k+1}` (eq. `(3.25)` in
`\label{lem32}`). -/
noncomputable def subgradPx {n m : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (f ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m))
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  gradient (fun u ↦ q u yNext) xNext - gradient (fun u ↦ q u yHat) xNext +
    subgradQx f ϕ₁ xNext xHat

theorem subgradPx_def {n m : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (f ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yNext : EuclideanSpace ℝ (Fin m))
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    subgradPx q f ϕ₁ xNext yNext xHat yHat =
      gradient (fun u ↦ q u yNext) xNext - gradient (fun u ↦ q u yHat) xNext +
        subgradQx f ϕ₁ xNext xHat := by
  rfl

/-- `y`-block subgradient component
`p_y^{k+1} = ∇g(y_{k+1}) - ∇g(ŷ_k) - ∇ϕ₂(y_{k+1}) + ∇ϕ₂(ŷ_k)` (eq. `(3.22)` in `\label{lem32}`). -/
noncomputable def subgradPy {m : ℕ} (g ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (yNext yHat : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient g yNext - gradient g yHat - gradient ϕ₂ yNext + gradient ϕ₂ yHat

theorem subgradPy_def {m : ℕ} (g ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (yNext yHat : EuclideanSpace ℝ (Fin m)) :
    subgradPy g ϕ₂ yNext yHat =
      gradient g yNext - gradient g yHat - gradient ϕ₂ yNext + gradient ϕ₂ yHat := by
  rfl

end SubgradientDefs

section SubgradientAndCluster

private lemma fermat_bregman_subproblem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → EReal} {G ϕ : H → ℝ} {wNext wHat : H}
    (hF_bot : ∀ u, F u ≠ ⊥) (hdom : wNext ∈ effDom F) (hϕ_cd : ContDiff ℝ 1 ϕ)
    (hmin : IsMinOn (fun u ↦ F u +
      ((⟪gradient G wHat, u⟫_ℝ + bregmanDivergence ϕ u wHat : ℝ) : EReal)) Set.univ wNext) :
    -(gradient G wHat + gradient ϕ wNext - gradient ϕ wHat) ∈
      VariationalAnalysis.innerLimitingSubdiff F wNext := by
  let s : H → ℝ := fun u ↦ ⟪gradient G wHat, u⟫_ℝ + bregmanDivergence ϕ u wHat
  have hϕ_diff : Differentiable ℝ ϕ := hϕ_cd.differentiable one_ne_zero
  have hs_eq : s = fun u ↦ (innerSL ℝ (gradient G wHat - gradient ϕ wHat)) u + ϕ u +
      (⟪gradient ϕ wHat, wHat⟫_ℝ - ϕ wHat) := by
    ext u; dsimp only [s]
    rw [bregmanDivergence_eq_sub_inner_gradient (hϕ_diff wHat) u]
    change ⟪gradient G wHat, u⟫_ℝ + (ϕ u - ϕ wHat - ⟪gradient ϕ wHat, u - wHat⟫_ℝ) =
      ⟪gradient G wHat - gradient ϕ wHat, u⟫_ℝ + ϕ u + (⟪gradient ϕ wHat, wHat⟫_ℝ - ϕ wHat)
    rw [inner_sub_right, inner_sub_left]; ring
  have hs_cd : ContDiff ℝ 1 s := by
    rw [hs_eq]; exact ((innerSL ℝ _).contDiff.add hϕ_cd).add contDiff_const
  have hs_grad : HasGradientAt s (gradient G wHat + gradient ϕ wNext - gradient ϕ wHat) wNext := by
    rw [hasGradientAt_iff_hasFDerivAt, hs_eq]
    have h1 := (innerSL ℝ (gradient G wHat - gradient ϕ wHat)).hasFDerivAt (x := wNext)
    have h2 := (hϕ_diff wNext).hasGradientAt.hasFDerivAt
    convert (h1.add h2).add_const (⟪gradient ϕ wHat, wHat⟫_ℝ - ϕ wHat) using 1
    ext v
    change ⟪gradient G wHat + gradient ϕ wNext - gradient ϕ wHat, v⟫_ℝ =
      ⟪gradient G wHat - gradient ϕ wHat, v⟫_ℝ + ⟪gradient ϕ wNext, v⟫_ℝ
    rw [inner_sub_left, inner_add_left, inner_sub_left]; ring
  have hobj_bot : ∀ u, F u + (s u : EReal) ≠ ⊥ := fun u ↦ by
    cases hFu : F u with
    | bot => exact absurd hFu (hF_bot u)
    | top => simp
    | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hobj_dom : wNext ∈ effDom (fun u ↦ F u + (s u : EReal)) :=
    mem_effDom_iff.2 (EReal.add_ne_top (mem_effDom_iff.1 hdom) (EReal.coe_ne_top _))
  have h0 := fermat_rule_of_isMinOn_univ hobj_bot hobj_dom hmin
  rw [mem_innerLimitingSubdiff_add_contDiff_iff hs_cd, hs_grad.gradient, zero_sub] at h0
  exact h0

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
  {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
  {t αMax βMax : ℝ} {α β : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
  {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : ℕ → EuclideanSpace ℝ (Fin m)}

/-- First-order optimality of the `x`-subproblem yields
`q_x^{k+1} ∈ ∂_x L(x_{k+1}, ŷ_k)` (eq. `(3.23)` in `\label{lem32}`). -/
theorem subgradQx_mem_partialSubdiffX_objectiveL
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    subgradQx f ϕ₁ (x (k + 1)) (xHat k) ∈
      partialSubdiffX (objectiveL f Q g) (x (k + 1)) (yHat k) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hdom : x (k + 1) ∈ effDom (fun u ↦ Q (jointPair u (yHat k))) :=
    mem_effDom_iff.2 (mem_effDom_iff.1 (htr.mem_effDom hQ_bot k).2.2)
  have hmin : IsMinOn (fun u ↦ Q (jointPair u (yHat k)) +
      ((⟪gradient f (xHat k), u⟫_ℝ + bregmanDivergence ϕ₁ u (xHat k) : ℝ) : EReal))
      Set.univ (x (k + 1)) := fun u hu ↦ by
    simpa only [xSubproblemObj_def] using htr.isMin_x k hu
  have h0 := fermat_bregman_subproblem (fun u ↦ hQ_bot (jointPair u (yHat k))) hdom
    hA1.contDiff_ϕ₁ hmin
  rw [mem_partialSubdiffX_objectiveL_iff hA1.contDiff_f, mem_partialSubdiffX_iff, subgradQx_def]
  convert h0 using 1; abel

/-- First-order optimality of the `y`-subproblem yields
`p_y^{k+1} ∈ ∂_y L(x_{k+1}, y_{k+1})` (eq. `(3.24)` in `\label{lem32}`). -/
theorem subgradPy_mem_partialSubdiffY_objectiveL
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    subgradPy g ϕ₂ (y (k + 1)) (yHat k) ∈
      partialSubdiffY (objectiveL f Q g) (x (k + 1)) (y (k + 1)) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hdom : y (k + 1) ∈ effDom (fun v ↦ Q (jointPair (x (k + 1)) v)) :=
    mem_effDom_iff.2 (mem_effDom_iff.1 (htr.mem_effDom hQ_bot (k + 1)).1)
  have hmin : IsMinOn (fun v ↦ Q (jointPair (x (k + 1)) v) +
      ((⟪gradient g (yHat k), v⟫_ℝ + bregmanDivergence ϕ₂ v (yHat k) : ℝ) : EReal))
      Set.univ (y (k + 1)) := fun v hv ↦ by
    simpa only [ySubproblemObj_def] using htr.isMin_y k hv
  have h0 := fermat_bregman_subproblem (fun v ↦ hQ_bot (jointPair (x (k + 1)) v)) hdom
    hA1.contDiff_ϕ₂ hmin
  rw [mem_partialSubdiffY_objectiveL_iff hA1.contDiff_g, mem_partialSubdiffY_iff, subgradPy_def]
  convert h0 using 1; abel

/-- Explicit decomposition version of the subgradient relative error bound (`\label{lem32}`, eqs.
`(3.25)`, `(3.22)`, `(3.26)`): for any decomposition `Q(x, y) = q(x, y) + h(x)` witnessing
`IsRegularCoupledSplitting`, `(p_x^{k+1}, p_y^{k+1}) ∈ ∂L(x_{k+1}, y_{k+1})` and
`‖(p_x^{k+1}, p_y^{k+1})‖ ≤ ϱ * ‖(x_{k+1} - x̂_k, y_{k+1} - ŷ_k)‖` for an explicit `ϱ > 0`. -/
theorem tiBASAP_subgradient_of_decomp
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hh_bot : ∀ u, h u ≠ ⊥) (hQeq : ∀ u v, Q (jointPair u v) = (q u v : EReal) + h u)
    (hq_cd : ∀ v, ContDiff ℝ 1 (fun u ↦ q u v))
    (hq_lip : ∀ (D₁ : Set (EuclideanSpace ℝ (Fin n))) (D₂ : Set (EuclideanSpace ℝ (Fin m))),
      Bornology.IsBounded D₁ → Bornology.IsBounded D₂ →
      (∀ u ∈ D₁, ∀ v ∈ D₂, jointPair u v ∈ effDom Q) →
      ∃ ξ > (0 : ℝ), ∀ u ∈ D₁, ∀ v ∈ D₂, ∀ v' ∈ D₂,
        ‖gradient (fun w ↦ q w v) u - gradient (fun w ↦ q w v') u‖ ≤ ξ * ‖v - v'‖) :
    ∃ ϱ > (0 : ℝ), ∀ k : ℕ,
      let px := subgradPx q f ϕ₁ (x (k + 1)) (y (k + 1)) (xHat k) (yHat k)
      let py := subgradPy g ϕ₂ (y (k + 1)) (yHat k)
      jointPair px py ∈
        VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
          (jointPair (x (k + 1)) (y (k + 1))) ∧
        ‖jointPair px py‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  obtain ⟨_, _, hbdd_x, hbdd_y, _, hbdd_yHat⟩ := isBounded_range_tiBASAP hA1 hA2 htr
  let D₁ : Set (EuclideanSpace ℝ (Fin n)) := Set.range fun k ↦ x (k + 1)
  let D₂ : Set (EuclideanSpace ℝ (Fin m)) := (Set.range fun k ↦ y (k + 1)) ∪ Set.range yHat
  have hD₁_bdd : Bornology.IsBounded D₁ :=
    hbdd_x.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))
  have hD₂_bdd : Bornology.IsBounded D₂ :=
    (hbdd_y.subset (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self (k + 1))).union hbdd_yHat
  have hD_dom : ∀ u ∈ D₁, ∀ v ∈ D₂, jointPair u v ∈ effDom Q := by
    rintro _ ⟨j, rfl⟩ v _
    exact (mem_effDom_Q_iff_fst_of_decomp hh_bot hQeq (x (j + 1)) v).2
      ((mem_effDom_Q_iff_fst_of_decomp hh_bot hQeq (x (j + 1)) (y (j + 1))).1
        (htr.mem_effDom hQ_bot (j + 1)).1)
  obtain ⟨ξ, hξ_pos, hξ_lip⟩ := hq_lip D₁ D₂ hD₁_bdd hD₂_bdd hD_dom
  let R2 : ℝ := max (2 * (Lf + η₁) ^ 2) (2 * ξ ^ 2 + 2 * (Lg + η₂) ^ 2)
  have hR2_pos : 0 < R2 := lt_of_lt_of_le (by positivity) (le_max_right (2 * (Lf + η₁) ^ 2) _)
  let ϱ : ℝ := Real.sqrt R2
  refine ⟨ϱ, Real.sqrt_pos.2 hR2_pos, fun k ↦ ?_⟩
  dsimp only
  let px := subgradPx q f ϕ₁ (x (k + 1)) (y (k + 1)) (xHat k) (yHat k)
  let py := subgradPy g ϕ₂ (y (k + 1)) (yHat k)
  have hqxQ := (mem_partialSubdiffX_objectiveL_iff hA1.contDiff_f).1
    (subgradQx_mem_partialSubdiffX_objectiveL hA1 htr k)
  have hQ_comm : ∀ v, (fun u ↦ Q (jointPair u v)) = fun u ↦ h u + (q u v : EReal) := by
    intro v; ext u; rw [hQeq u v, add_comm]
  rw [mem_partialSubdiffX_iff, hQ_comm (yHat k),
    mem_innerLimitingSubdiff_add_contDiff_iff (hq_cd (yHat k))] at hqxQ
  have hpxQ : px - gradient f (x (k + 1)) ∈ partialSubdiffX Q (x (k + 1)) (y (k + 1)) := by
    rw [mem_partialSubdiffX_iff, hQ_comm (y (k + 1)),
      mem_innerLimitingSubdiff_add_contDiff_iff (hq_cd (y (k + 1)))]
    convert hqxQ using 1; dsimp only [px]; rw [subgradPx_def]; abel
  have hpxL : px ∈ partialSubdiffX (objectiveL f Q g) (x (k + 1)) (y (k + 1)) :=
    (mem_partialSubdiffX_objectiveL_iff hA1.contDiff_f).2 hpxQ
  refine ⟨partialSubdiff_objectiveL_prod_subset hA1.contDiff_f hA1.contDiff_g
    hA2.subdiff_prod_subset (htr.mem_effDom hQ_bot (k + 1)).1 hpxL
    (subgradPy_mem_partialSubdiffY_objectiveL hA1 htr k), ?_⟩
  let dx := x (k + 1) - xHat k
  let dy := y (k + 1) - yHat k
  have hq_diff : ‖gradient (fun w ↦ q w (y (k + 1))) (x (k + 1)) -
      gradient (fun w ↦ q w (yHat k)) (x (k + 1))‖ ≤ ξ * ‖dy‖ :=
    hξ_lip (x (k + 1)) (Set.mem_range_self k) (y (k + 1)) (Or.inl (Set.mem_range_self k))
      (yHat k) (Or.inr (Set.mem_range_self k))
  have hqx_norm : ‖subgradQx f ϕ₁ (x (k + 1)) (xHat k)‖ ≤ (Lf + η₁) * ‖dx‖ := by
    have hrew : subgradQx f ϕ₁ (x (k + 1)) (xHat k) =
        (gradient f (x (k + 1)) - gradient f (xHat k)) -
          (gradient ϕ₁ (x (k + 1)) - gradient ϕ₁ (xHat k)) := by rw [subgradQx_def]; abel
    rw [hrew]
    exact (norm_sub_le _ _).trans ((add_le_add (hA1.lip_grad_f (x (k + 1)) (xHat k))
      (hA1.lip_grad_ϕ₁ (x (k + 1)) (xHat k))).trans_eq (by ring))
  have hpx_norm : ‖px‖ ≤ ξ * ‖dy‖ + (Lf + η₁) * ‖dx‖ := by
    dsimp only [px]; rw [subgradPx_def]; exact (norm_add_le _ _).trans (add_le_add hq_diff hqx_norm)
  have hpy_norm : ‖py‖ ≤ (Lg + η₂) * ‖dy‖ := by
    have hrew : py = (gradient g (y (k + 1)) - gradient g (yHat k)) -
        (gradient ϕ₂ (y (k + 1)) - gradient ϕ₂ (yHat k)) := by
      dsimp only [py]; rw [subgradPy_def]; abel
    rw [hrew]
    exact (norm_sub_le _ _).trans ((add_le_add (hA1.lip_grad_g (y (k + 1)) (yHat k))
      (hA1.lip_grad_ϕ₂ (y (k + 1)) (yHat k))).trans_eq (by ring))
  have hpx_sq : ‖px‖ ^ 2 ≤ 2 * (Lf + η₁) ^ 2 * ‖dx‖ ^ 2 + 2 * ξ ^ 2 * ‖dy‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg px) hpx_norm 2
    nlinarith [sq_nonneg (ξ * ‖dy‖ - (Lf + η₁) * ‖dx‖)]
  have hpy_sq : ‖py‖ ^ 2 ≤ 2 * (Lg + η₂) ^ 2 * ‖dy‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg py) hpy_norm 2
    nlinarith [sq_nonneg ((Lg + η₂) * ‖dy‖)]
  have hjoint_sq : ‖jointPair px py‖ ^ 2 ≤ (ϱ * ‖jointPair dx dy‖) ^ 2 := by
    rw [norm_jointPair_sq, mul_pow, Real.sq_sqrt hR2_pos.le, norm_jointPair_sq]
    nlinarith [le_max_left (2 * (Lf + η₁) ^ 2) (2 * ξ ^ 2 + 2 * (Lg + η₂) ^ 2),
      le_max_right (2 * (Lf + η₁) ^ 2) (2 * ξ ^ 2 + 2 * (Lg + η₂) ^ 2),
      sq_nonneg ‖dx‖, sq_nonneg ‖dy‖]
  nlinarith [norm_nonneg (jointPair px py),
    mul_nonneg (Real.sqrt_pos.2 hR2_pos).le (norm_nonneg (jointPair dx dy))]

/-- Subgradient relative error bound for Algorithm 1 (`\label{lem32}`, eq. `(3.26)`): under
Assumptions 3.1 and 3.2, there exist a coupling `(q, h)` and a constant `ϱ > 0` such that
`(p_x^{k+1}, p_y^{k+1}) ∈ ∂L(x_{k+1}, y_{k+1})` and
`‖(p_x^{k+1}, p_y^{k+1})‖ ≤ ϱ * ‖(x_{k+1} - x̂_k, y_{k+1} - ŷ_k)‖` for all `k ∈ ℕ`. -/
theorem tiBASAP_subgradient_relative_error
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    ∃ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
      (h : EuclideanSpace ℝ (Fin n) → EReal),
      (∀ u v, Q (jointPair u v) = (q u v : EReal) + h u) ∧
      ∃ ϱ > (0 : ℝ), ∀ k : ℕ,
        let px := subgradPx q f ϕ₁ (x (k + 1)) (y (k + 1)) (xHat k) (yHat k)
        let py := subgradPy g ϕ₂ (y (k + 1)) (yHat k)
        jointPair px py ∈
          VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
            (jointPair (x (k + 1)) (y (k + 1))) ∧
          ‖jointPair px py‖ ≤
            ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ := by
  obtain ⟨q, h, hh_bot, hQeq, _, _, hq_cd, hq_lip⟩ := hA2.exists_decomposition
  exact ⟨q, h, hQeq, tiBASAP_subgradient_of_decomp hA1 hA2 htr hh_bot hQeq hq_cd hq_lip⟩

/-! ### Cluster-Point Set Properties and Criticality (Lemma 3.3) -/

/-- Cluster-point set compactness, finite constant objective value, criticality, and vanishing
point-to-set distance for Algorithm 1 (`\label{lem34}`, eq. `(3.29)`). -/
theorem tiBASAP_clusterSet_properties
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    let z := fun k ↦ jointPair (x k) (y k)
    let calL := Optimization.clusterSet z
    (calL.Nonempty ∧ IsCompact calL ∧ calL ⊆ effDom (objectiveL f Q g) ∧
      ∃ LStar : ℝ,
        Tendsto (fun k ↦ realObjectiveL f Q g (z k)) atTop (𝓝 LStar) ∧
        ∀ zHat ∈ calL, objectiveL f Q g zHat = (LStar : EReal) ∧
          realObjectiveL f Q g zHat = LStar) ∧
    calL ⊆ critSet (objectiveL f Q g) ∧
    Tendsto (fun k ↦ Metric.infDist (z k) calL) atTop (𝓝 0) := by
  let z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ jointPair (x k) (y k)
  let ω : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ jointPair (xHat k) (yHat k)
  let calL := Optimization.clusterSet z
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ w, objectiveL f Q g w ≠ ⊥ := objectiveL_ne_bot hQ_bot
  have hmem_Q : ∀ k, z k ∈ effDom Q := fun k ↦ (htr.mem_effDom hQ_bot k).1
  have hbdd := (isBounded_range_tiBASAP hA1 hA2 htr).1
  have hne : calL.Nonempty := Optimization.clusterSet_nonempty_of_isBounded_properSpace hbdd
  have hcomp : IsCompact calL := Optimization.isCompact_clusterSet_of_isBounded_properSpace hbdd
  have hsub_domL : calL ⊆ effDom (objectiveL f Q g) := by
    rw [effDom_objectiveL_eq hQ_bot]
    exact Optimization.clusterSet_subset_of_eventually_mem hA2.isClosed_effDom_Q
      (Eventually.of_forall hmem_Q)
  obtain ⟨LStar, _, hlim_L, _⟩ := exists_common_limit_realObjectiveL_tiBASAP hA1 htr
  have hconst : ∀ zHat ∈ calL,
      objectiveL f Q g zHat = (LStar : EReal) ∧ realObjectiveL f Q g zHat = LStar := by
    intro zHat hzHat
    obtain ⟨φ, hφ, hsubseq⟩ := mem_clusterSet_iff_strictMono_subseq.1 hzHat
    have hreal_sub := (tendsto_realObjectiveL_of_tendsto_mem_effDom hA1 hA2
      (fun j ↦ hmem_Q (φ j)) hsubseq).2
    have heq_real : realObjectiveL f Q g zHat = LStar :=
      tendsto_nhds_unique hreal_sub (hlim_L.comp hφ.tendsto_atTop)
    have heq_ereal : objectiveL f Q g zHat = (LStar : EReal) := by
      rw [← coe_toReal_of_mem_effDom hbotL (hsub_domL hzHat), ← realObjectiveL_def, heq_real]
    exact ⟨heq_ereal, heq_real⟩
  obtain ⟨q, _, _, ϱ, _, hsubgrad⟩ := tiBASAP_subgradient_relative_error hA1 hA2 htr
  let p : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := fun k ↦
    jointPair (subgradPx q f ϕ₁ (x (k + 1)) (y (k + 1)) (xHat k) (yHat k))
      (subgradPy g ϕ₂ (y (k + 1)) (yHat k))
  have hstep_zero := (tendsto_norm_sub_hat_zero_tiBASAP hA1 htr).1
  have hcrit : calL ⊆ critSet (objectiveL f Q g) := by
    intro zHat hzHat
    obtain ⟨φ, hφ, hsubseq⟩ := mem_clusterSet_iff_strictMono_subseq.1 hzHat
    let ψ : ℕ → ℕ := fun j ↦ φ (j + 1) - 1
    have hψ_succ : ∀ j, ψ j + 1 = φ (j + 1) := fun j ↦ by
      have hj1 : 1 ≤ φ (j + 1) := (Nat.succ_pos j).trans_le (hφ.id_le (j + 1))
      dsimp only [ψ]; omega
    have hψ_mono : StrictMono ψ := fun i j hij ↦ by
      have hlt : φ (i + 1) < φ (j + 1) := hφ (Nat.add_lt_add_right hij 1)
      have hi1 : 1 ≤ φ (i + 1) := (Nat.succ_pos i).trans_le (hφ.id_le (i + 1))
      dsimp only [ψ]; omega
    have hu_lim : Tendsto (fun j ↦ z (ψ j + 1)) atTop (𝓝 zHat) :=
      (hsubseq.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
        change z (φ (j + 1)) = z (ψ j + 1); rw [hψ_succ]
    have hf_lim : Tendsto (fun j ↦ (objectiveL f Q g (z (ψ j + 1))).toReal) atTop
        (𝓝 (objectiveL f Q g zHat).toReal) := by
      simpa only [realObjectiveL_def] using
        (tendsto_realObjectiveL_of_tendsto_mem_effDom hA1 hA2
          (fun j ↦ hmem_Q (ψ j + 1)) hu_lim).2
    have hp_norm_zero : Tendsto (fun j ↦ ‖p (ψ j)‖) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun j ↦ ϱ * ‖z (ψ j + 1) - ω (ψ j)‖) atTop (𝓝 0) := by
        simpa [mul_zero] using (hstep_zero.comp hψ_mono.tendsto_atTop).const_mul ϱ
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hrhs
      simpa [p, z, ω, jointPair_sub] using (hsubgrad (ψ j)).2
    rw [mem_critSet_iff]
    exact mem_innerLimitingSubdiff_of_seq_tendsto (hbotL zHat) (hsub_domL hzHat)
      (fun j ↦ (hsubgrad (ψ j)).1) hu_lim hf_lim
      (tendsto_zero_iff_norm_tendsto_zero.2 hp_norm_zero)
  exact ⟨⟨hne, hcomp, hsub_domL, LStar, hlim_L, hconst⟩, hcrit,
    Optimization.tendsto_infDist_clusterSet_zero_of_isBounded_properSpace hbdd⟩

/-- Every cluster point of an Algorithm 1 trajectory is a limiting-critical point of `L`
(`\label{lem34}`(ii)). -/
theorem tiBASAP_clusterSet_subset_critSet
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)) ⊆ critSet (objectiveL f Q g) :=
  (tiBASAP_clusterSet_properties hA1 hA2 htr).2.1

/-- Cluster-point criticality corollary for Algorithm 2 (Adaptive TiBASAP). -/
theorem adaptiveTiBASAP_clusterSet_subset_critSet
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat) :
    Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)) ⊆ critSet (objectiveL f Q g) :=
  tiBASAP_clusterSet_subset_critSet hA1 hA2 had.isTiBASAPTrace

end SubgradientAndCluster

end Papers.arxiv_2306_04208
