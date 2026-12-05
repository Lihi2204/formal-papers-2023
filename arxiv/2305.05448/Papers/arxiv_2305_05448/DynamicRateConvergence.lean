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

public import Papers.arxiv_2305_05448.DynamicReductionAndBregman

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Loss and Trajectory Convergence under Bregman Divergence

This module formalizes loss convergence and Bregman-induced trajectory convergence for both the
unnormalized gradient flow (`\eqref{eq:dxdt}`) and the weight-normalized gradient flow with dynamic
learning rate $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$ (`\ref{lemma:convergence_dynamic_rate}` and
Part 1 of `\ref{theorem:optimality_dynamic_rate}` in `arXiv:2305.05448v4`):

- Loss convergence $\lim_{t \to \infty} \mathcal{L}(\mathbf{x}(t)) = 0$ under
  $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$ (`\ref{lemma:convergence_dynamic_rate}`).
- General Bregman-divergence limit convergence and uniform boundedness for positive flows solving
  $\mathbf{x}'(t) = -c(t) \nabla \mathcal{L}(\mathbf{x}(t))$ with $c(t) \ge 0$ and
  $\mathcal{L}(\mathbf{x}(t)) \to 0$.
- Trajectory convergence and uniform upper bounds for positive unnormalized gradient flows and
  dynamic-rate weight-normalized gradient flows (without threshold assumptions).

## Main declarations

- `Papers.arxiv_2305_05448.convergence_dynamic_rate`
- `Papers.arxiv_2305_05448.bregman_limit_convergence`
- `Papers.arxiv_2305_05448.unnorm_loss_tendsto_zero`
- `Papers.arxiv_2305_05448.unnorm_flow_convergence`
- `Papers.arxiv_2305_05448.optimality_dynamic_rate_convergence`

## Source correspondence

- `\label{lemma:convergence_dynamic_rate}` (`main.tex:939-941`, `1627-1649`):
  `convergence_dynamic_rate`.
- `\label{theorem:L1_equivalence_positive}` (convergence part, `main.tex:397-399`):
  `unnorm_loss_tendsto_zero`, `unnorm_flow_convergence`.
- `\label{theorem:optimality_dynamic_rate}` (Part 1, `main.tex:521-524`):
  `optimality_dynamic_rate_convergence`.

## Formalization notes

- `\label{lemma:convergence_dynamic_rate}` (`main.tex:939-941`): printed statement omits
  $\mathbf{u}(0) > \mathbf{0}$ (and writes $\mathbf{w}(0) \ge \mathbf{0}$ at `main.tex:1631`),
  without which stationary boundary flows give nonzero constant loss; `convergence_dynamic_rate`
  includes `hu0_pos : isPosVec (u 0)`, and `convergence_dynamic_rate_literal_false` /
  `convergence_dynamic_rate_nonneg_literal_false` in `Refutations.lean` refute the literal
  statements.
- `\label{theorem:optimality_dynamic_rate}` Part 2 (`main.tex:521-527`): see
  `WeightedL1Optimality.lean` and `Refutations.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Continuity, Monotonicity, and Bregman Limit Helpers -/

section Helpers

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      have h1 := (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact h1.congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma hasDerivAt_euclidean_apply {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma continuousOn_norm_sq_of_coords {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) s) :
    ContinuousOn (fun t ↦ ‖x t‖ ^ 2) s := by
  have heq : (fun t ↦ ‖x t‖ ^ 2) = (fun t ↦ ∑ i : Fin N, x t i ^ 2) := by
    ext t; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [heq]
  exact continuousOn_finset_sum' Finset.univ _ fun i _ ↦ (hx i).pow 2

private lemma continuousOn_factorizedLoss_of_coords {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) s) :
    ContinuousOn (fun t ↦ factorizedLoss A b L (x t)) s := by
  have heq : (fun t ↦ factorizedLoss A b L (x t)) =
      (fun t ↦ (1 / (2 * (L : ℝ))) *
        ∑ j : Fin M, (∑ i : Fin N, A j i * x t i ^ L - b j) ^ 2) := by
    ext t
    simp [factorizedLoss_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact continuousOn_const.mul (continuousOn_finset_sum' Finset.univ _ fun j _ ↦
    ((continuousOn_finset_sum' Finset.univ _ fun i _ ↦
      continuousOn_const.mul ((hx i).pow L)).sub continuousOn_const).pow 2)

private lemma antitoneOn_of_hasDerivAt_nonpos_Ici {f f' : ℝ → ℝ}
    (hf : ∀ t ≥ (0 : ℝ), HasDerivAt f (f' t) t) (hf' : ∀ t ≥ (0 : ℝ), f' t ≤ 0) :
    AntitoneOn f (Ici (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; exact (hf t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hf t (le_of_lt ht)).deriv]; exact hf' t (le_of_lt ht))

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      have h1 : Tendsto (fun n ↦ f a n + ∑ i ∈ s, f i n) l (nhds (0 + 0)) :=
        (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [add_zero] at h1
      exact h1.congr fun n ↦ (Finset.sum_insert ha).symm

private lemma pos_r_u_dynamic {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0)) :
    (∀ t ≥ (0 : ℝ), 0 < r t) ∧ (∀ t ≥ (0 : ℝ), isPosVec (u t)) := by
  have hηr : ContinuousOn (fun t ↦ r t ^ 2) (Ici (0 : ℝ)) := fun t ht ↦
    (((isWnGradientFlow_def _ _ _ _ _ _ _).mp hflow t ht).1.continuousAt.continuousWithinAt).pow
      2
  have hall : ∀ t ≥ (0 : ℝ), 0 < r t ∧ isPosVec (u t) := fun t ht ↦
    non_negative hL hηr continuousOn_const hflow hr0 hu0_pos ht
  exact ⟨fun t ht ↦ (hall t ht).1, fun t ht ↦ (hall t ht).2⟩

private lemma bregmanTerm_tendsto_atTop_of_tendsto_zero {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {y : ℕ → ℝ} (hy_pos : ∀ k, 0 < y k) (hy_zero : Tendsto y atTop (nhds 0)) :
    Tendsto (fun k ↦ bregmanTerm L a (y k)) atTop atTop := by
  have hy_gt : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy_zero, Eventually.of_forall hy_pos⟩
  by_cases hL2 : L = 2
  · simp only [bregmanTerm_def, hL2, ↓reduceIte]
    have hlog_bot := Real.tendsto_log_nhdsGT_zero.comp hy_gt
    have hneg_log := tendsto_neg_atBot_atTop.comp (hlog_bot.const_mul_atBot ha)
    have hconst : Tendsto (fun k ↦ a * Real.log a - a + y k) atTop
        (nhds (a * Real.log a - a + 0)) :=
      (tendsto_const_nhds.sub tendsto_const_nhds).add hy_zero
    have hsum := hneg_log.atTop_add hconst
    have hrewr : (fun k ↦ (1 / 2 : ℝ) * (a * Real.log a - a * Real.log (y k) - a + y k)) =
        (fun k ↦ (1 / 2 : ℝ) * ((-(a * Real.log (y k))) + (a * Real.log a - a + y k))) := by
      ext k; ring
    rw [hrewr]; exact hsum.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  · have hL3 : 3 ≤ L := by omega
    have hfun : (fun k ↦ bregmanTerm L a (y k)) =
        (fun k ↦ (1 / (2 * ((L : ℝ) - 2))) *
          (((L : ℝ) - 2) * y k ^ ((2 : ℝ) / (L : ℝ)) +
            2 * y k ^ ((2 : ℝ) / (L : ℝ) - 1) * a - (L : ℝ) * a ^ ((2 : ℝ) / (L : ℝ)))) := by
      ext k; exact bregmanTerm_gt_two_eq hL3 a (hy_pos k)
    rw [hfun]
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL3
    have hLsub2_pos : (0 : ℝ) < (L : ℝ) - 2 := by linarith
    set α : ℝ := (2 : ℝ) / (L : ℝ)
    have hα_pos : 0 < α := div_pos two_pos hL_pos
    have h1subα_pos : 0 < 1 - α := by rw [sub_pos, div_lt_one hL_pos]; linarith
    have hy_α : Tendsto (fun k ↦ y k ^ α) atTop (nhds 0) := by
      have hc := Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα_pos))
      have h1 : Tendsto (fun k ↦ y k ^ α) atTop (nhds ((0 : ℝ) ^ α)) := hc.tendsto.comp hy_zero
      rwa [Real.zero_rpow (ne_of_gt hα_pos)] at h1
    have hy_1subα : Tendsto (fun k ↦ y k ^ (1 - α)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ Real.rpow_pos_of_pos (hy_pos k) _⟩
      have hc := Real.continuousAt_rpow_const 0 (1 - α) (Or.inr (le_of_lt h1subα_pos))
      have h1 : Tendsto (fun k ↦ y k ^ (1 - α)) atTop (nhds ((0 : ℝ) ^ (1 - α))) :=
        hc.tendsto.comp hy_zero
      rwa [Real.zero_rpow (ne_of_gt h1subα_pos)] at h1
    have hy_inv : Tendsto (fun k ↦ y k ^ (α - 1)) atTop atTop := by
      have heq : (fun k ↦ y k ^ (α - 1)) = (fun k ↦ (y k ^ (1 - α))⁻¹) := by
        ext k; rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt (hy_pos k))]
      rw [heq]; exact tendsto_inv_nhdsGT_zero.comp hy_1subα
    have hbig : Tendsto (fun k ↦ 2 * y k ^ (α - 1) * a) atTop atTop :=
      (hy_inv.const_mul_atTop two_pos).atTop_mul_const ha
    have hrest : Tendsto (fun k ↦ ((L : ℝ) - 2) * y k ^ α - (L : ℝ) * a ^ α) atTop
        (nhds (((L : ℝ) - 2) * 0 - (L : ℝ) * a ^ α)) :=
      (tendsto_const_nhds.mul hy_α).sub tendsto_const_nhds
    have hinner : Tendsto (fun k ↦ ((L : ℝ) - 2) * y k ^ α +
        2 * y k ^ (α - 1) * a - (L : ℝ) * a ^ α) atTop atTop :=
      (hbig.atTop_add hrest).congr fun k ↦ by ring
    exact hinner.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((L : ℝ) - 2)))

private lemma bregmanTerm_tendsto_zero_of_tendsto {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    {y : ℕ → ℝ} (hy_pos : ∀ k, 0 < y k) (hy_lim : Tendsto y atTop (nhds a)) :
    Tendsto (fun k ↦ bregmanTerm L a (y k)) atTop (nhds 0) := by
  by_cases hL2 : L = 2
  · simp only [bregmanTerm_def, hL2, ↓reduceIte]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, sub_zero, zero_add]; simpa using tendsto_const_nhds.mul hy_lim
    · have hlog : Tendsto (fun k ↦ Real.log (y k)) atTop (nhds (Real.log a)) :=
        (Real.continuousAt_log (ne_of_gt ha_pos)).tendsto.comp hy_lim
      have hcomb :
          Tendsto (fun k ↦ (1 / 2 : ℝ) * (a * Real.log a - a * Real.log (y k) - a + y k))
            atTop (nhds ((1 / 2 : ℝ) * (a * Real.log a - a * Real.log a - a + a))) :=
        tendsto_const_nhds.mul (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog)).sub
          tendsto_const_nhds).add hy_lim)
      simpa using hcomb
  · have hL3 : 3 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    set α : ℝ := (2 : ℝ) / (L : ℝ)
    have hα_pos : 0 < α := div_pos two_pos hL_pos
    have hfun : (fun k ↦ bregmanTerm L a (y k)) =
        (fun k ↦ (1 / (2 * ((L : ℝ) - 2))) *
          (((L : ℝ) - 2) * y k ^ α + 2 * y k ^ (α - 1) * a - (L : ℝ) * a ^ α)) := by
      ext k; exact bregmanTerm_gt_two_eq hL3 a (hy_pos k)
    rw [hfun]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [mul_zero, Real.zero_rpow (ne_of_gt hα_pos), sub_zero]
      have hc := Real.continuousAt_rpow_const 0 α (Or.inr (le_of_lt hα_pos))
      have hlim : Tendsto (fun k ↦ (1 / (2 * ((L : ℝ) - 2))) * (((L : ℝ) - 2) * y k ^ α))
          atTop (nhds ((1 / (2 * ((L : ℝ) - 2))) * (((L : ℝ) - 2) * (0 : ℝ) ^ α))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (hc.tendsto.comp hy_lim))
      simpa [Real.zero_rpow (ne_of_gt hα_pos)] using hlim
    · have hc1 := Real.continuousAt_rpow_const a α (Or.inl (ne_of_gt ha_pos))
      have hc2 := Real.continuousAt_rpow_const a (α - 1) (Or.inl (ne_of_gt ha_pos))
      have hterm1 : Tendsto (fun k ↦ ((L : ℝ) - 2) * y k ^ α) atTop
          (nhds (((L : ℝ) - 2) * a ^ α)) :=
        (tendsto_const_nhds (x := (L : ℝ) - 2)).mul (hc1.tendsto.comp hy_lim)
      have hterm2 : Tendsto (fun k ↦ 2 * y k ^ (α - 1) * a) atTop
          (nhds (2 * a ^ (α - 1) * a)) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hc2.tendsto.comp hy_lim)).mul
          (tendsto_const_nhds (x := a))
      have hlim := (tendsto_const_nhds (x := 1 / (2 * ((L : ℝ) - 2)))).mul
        ((hterm1.add hterm2).sub (tendsto_const_nhds (x := (L : ℝ) * a ^ α)))
      have heval : (1 / (2 * ((L : ℝ) - 2))) *
          (((L : ℝ) - 2) * a ^ α + 2 * a ^ (α - 1) * a - (L : ℝ) * a ^ α) = 0 := by
        have ha_split : a ^ (α - 1) * a = a ^ α := by
          conv_rhs => rw [show α = (α - 1) + 1 by ring]
          rw [Real.rpow_add ha_pos, Real.rpow_one]
        rw [mul_assoc (2 : ℝ), ha_split]; ring
      rwa [heval] at hlim

end Helpers

/-! ### Loss Convergence under Dynamic Learning Rate (`\ref{lemma:convergence_dynamic_rate}`) -/

section ConvergenceDynamicRate

/-- Convergence of the factorized loss $\lim_{t \to \infty} \mathcal{L}(\mathbf{x}(t)) = 0$
under the dynamic learning rate $(\eta_r, \eta_{\mathbf{u}}) = (r^2, 1)$
(`\ref{lemma:convergence_dynamic_rate}`, with repaired initial positivity
$\mathbf{u}(0) > \mathbf{0}$). -/
theorem convergence_dynamic_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0))
    (hb : b ≠ 0) (hS : (nonnegSolSet A b).Nonempty) :
    Tendsto (fun t ↦ factorizedLoss A b L (polarParam (r t) (u t))) atTop (nhds 0) := by
  obtain ⟨hr_pos, hu_pos⟩ := pos_r_u_dynamic hL hflow hr0 hu0_pos
  set x : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ polarParam (r t) (u t)
  set loss : ℝ → ℝ := fun t ↦ factorizedLoss A b L (x t)
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (-(‖x t‖ ^ 2 • gradFactorizedLoss A b L (x t))) t :=
    fun t ht ↦ corollary_dynamic_reduction_dynamic_rate A b L hflow hu0 ht
  have hloss_anti : AntitoneOn loss (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivAt_nonpos_Ici
      (fun t ht ↦ hasDerivAt_factorizedLoss_comp A b (by omega) (hx_deriv t ht))
      (fun t _ ↦ ?_)
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x t‖, sq_nonneg ‖gradFactorizedLoss A b L (x t)‖]
  by_contra hnot_tendsto
  have heps : ∃ ε > 0, ∀ t ≥ (0 : ℝ), ε ≤ loss t := by
    by_contra hall; push Not at hall; apply hnot_tendsto
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨t₀, ht₀, hlt⟩ := hall ε hε
    refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (factorizedLoss_nonneg A b L (x t))]
    exact (hloss_anti ht₀ (ht₀.trans ht) ht).trans_lt hlt
  obtain ⟨ε, hε_pos, hloss_ge⟩ := heps
  obtain ⟨z, hz⟩ := hS
  have hz_mem := mem_nonnegSolSet_iff.mp hz
  have hz_ne : z ≠ 0 := fun hz0 ↦ hb (by rw [← hz_mem.2, hz0, map_zero])
  have hi₀ : ∃ i₀ : Fin N, 0 < z i₀ := by
    by_contra hall0; push Not at hall0; apply hz_ne; ext i
    exact le_antisymm (hall0 i) (isNonnegVec_iff.mp hz_mem.1 i)
  obtain ⟨i₀, hzi₀_pos⟩ := hi₀
  set D : ℝ → ℝ := fun t ↦ specificBregmanDiv L z (hadamardPowNat (x t) L)
  have hD_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt D (-2 * (L : ℝ) * ‖x t‖ ^ 2 * loss t) t :=
    fun t ht ↦ bregman_divergence_non_increasing A b hL hflow hu0 hz ht
      (hr_pos t ht) (hu_pos t ht)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_anti : AntitoneOn D (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivAt_nonpos_Ici hD_deriv (fun t _ ↦ ?_)
    have hloss_nn : 0 ≤ loss t := factorizedLoss_nonneg A b L (x t)
    have hsq_nn : 0 ≤ ‖x t‖ ^ 2 := sq_nonneg _
    have hprod : 0 ≤ 2 * (L : ℝ) * ‖x t‖ ^ 2 * loss t := by positivity
    linarith
  have hxi_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Ici (0 : ℝ)) :=
    fun i t ht ↦ (hasDerivAt_euclidean_apply (hx_deriv t ht) i).continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn (fun t ↦ ‖x t‖ ^ 2) (Ici (0 : ℝ)) :=
    continuousOn_norm_sq_of_coords hxi_cont
  have hloss_cont : ContinuousOn loss (Ici (0 : ℝ)) :=
    continuousOn_factorizedLoss_of_coords A b L hxi_cont
  have hint_bound : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2 ≤ D 0 / (2 * (L : ℝ) * ε) := by
    intro T hT
    have hsub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ hs ↦ hs.1
    have hD_nonneg : 0 ≤ D T := by
      refine specificBregmanDiv_nonneg hL hz_mem.1 (isPosVec_iff.mpr fun i ↦ ?_)
      have hunorm : ‖u T‖ = 1 := (constant_norm hflow hT).trans hu0
      simp only [hadamardPowNat_apply, x, polarParam_apply, hunorm, div_one]
      exact pow_pos (mul_pos (hr_pos T hT) (isPosVec_iff.mp (hu_pos T hT) i)) L
    have hg_cont : ContinuousOn (fun t ↦ -2 * (L : ℝ) * ‖x t‖ ^ 2 * loss t) (Icc 0 T) :=
      ((continuousOn_const.mul (hnorm_cont.mono hsub)).mul (hloss_cont.mono hsub))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hD_deriv s (by rw [uIcc_of_le hT] at hs; exact hs.1))
      (hg_cont.intervalIntegrable_of_Icc hT)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT
      (hg_cont.intervalIntegrable_of_Icc hT)
      (((hnorm_cont.mono hsub).const_mul (-2 * (L : ℝ) * ε)).intervalIntegrable_of_Icc hT)
      fun s hs ↦ by
        have hpos : 0 ≤ 2 * (L : ℝ) * ‖x s‖ ^ 2 := by positivity
        calc -2 * (L : ℝ) * ‖x s‖ ^ 2 * loss s
            = -(2 * (L : ℝ) * ‖x s‖ ^ 2 * loss s) := by ring
          _ ≤ -(2 * (L : ℝ) * ‖x s‖ ^ 2 * ε) :=
              neg_le_neg (mul_le_mul_of_nonneg_left (hloss_ge s hs.1) hpos)
          _ = (-2 * (L : ℝ) * ε) * ‖x s‖ ^ 2 := by ring
    rw [hftc, intervalIntegral.integral_const_mul] at hmono
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsmall : ∀ k : ℕ, ∃ t ≥ (0 : ℝ), ‖x t‖ ^ 2 < 1 / ((k : ℝ) + 1) := by
    intro k; by_contra hall_ge; push Not at hall_ge
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    set M_bd : ℝ := max (D 0 / (2 * (L : ℝ) * ε)) 0 + 1
    set T : ℝ := M_bd / δ
    have hT_pos : 0 < T := div_pos (by positivity) hδ_pos
    have hlow : M_bd ≤ ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) (le_of_lt hT_pos)
        intervalIntegrable_const
        ((hnorm_cont.mono fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) ↦ hs.1).intervalIntegrable_of_Icc
          (le_of_lt hT_pos))
        fun s hs ↦ hall_ge s hs.1
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      have hTδ : T * δ = M_bd := div_mul_cancel₀ M_bd (ne_of_gt hδ_pos)
      linarith
    have hup := hint_bound T (le_of_lt hT_pos)
    have hM_gt : D 0 / (2 * (L : ℝ) * ε) < M_bd := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    linarith
  choose tk htk_nonneg htk_norm using hsmall
  have hy_pos : ∀ k : ℕ, 0 < hadamardPowNat (x (tk k)) L i₀ := by
    intro k
    have hunorm : ‖u (tk k)‖ = 1 := (constant_norm hflow (htk_nonneg k)).trans hu0
    simp only [hadamardPowNat_apply, x, polarParam_apply, hunorm, div_one]
    exact pow_pos (mul_pos (hr_pos (tk k) (htk_nonneg k))
      (isPosVec_iff.mp (hu_pos (tk k) (htk_nonneg k)) i₀)) L
  have hy_zero : Tendsto (fun k ↦ hadamardPowNat (x (tk k)) L i₀) atTop (nhds 0) := by
    have hx_zero : Tendsto (fun k ↦ x (tk k) i₀) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k : ℕ ↦ ‖x (tk k)‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x (tk k)) i₀
      · have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
          have h0 : Tendsto (fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 1)))
              atTop (nhds (Real.sqrt 0)) :=
            (Real.continuous_sqrt.tendsto 0).comp hinv
          rwa [Real.sqrt_zero] at h0
        refine squeeze_zero (g := fun k : ℕ ↦ Real.sqrt (1 / ((k : ℝ) + 1)))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsqrt
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (le_of_lt (htk_norm k))
    simpa [hadamardPowNat_apply, zero_pow (by omega : L ≠ 0)] using hx_zero.pow L
  have hterm_top := bregmanTerm_tendsto_atTop_of_tendsto_zero hL hzi₀_pos hy_pos hy_zero
  have hD_top : Tendsto (fun k ↦ D (tk k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hterm_top
    dsimp only [D]; rw [specificBregmanDiv_eq_sum]
    refine Finset.single_le_sum
      (fun i _ ↦ bregmanTerm_nonneg hL (isNonnegVec_iff.mp hz_mem.1 i) ?_) (Finset.mem_univ i₀)
    have hunorm : ‖u (tk k)‖ = 1 := (constant_norm hflow (htk_nonneg k)).trans hu0
    simp only [hadamardPowNat_apply, x, polarParam_apply, hunorm, div_one]
    exact pow_pos (mul_pos (hr_pos (tk k) (htk_nonneg k))
      (isPosVec_iff.mp (hu_pos (tk k) (htk_nonneg k)) i)) L
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hD_top (D 0 + 1))
  have hle0 : D (tk K) ≤ D 0 := hD_anti (le_rfl : (0 : ℝ) ≤ 0) (htk_nonneg K) (htk_nonneg K)
  have hge1 : D 0 + 1 ≤ D (tk K) := hK K le_rfl
  linarith

end ConvergenceDynamicRate

/-! ### Bregman-Divergence Trajectory Convergence -/

section TrajectoryConvergence

/-- General Bregman-divergence limit convergence and uniform coordinate upper bound for any
positive curve solving $\mathbf{x}'(t) = -c(t) \nabla \mathcal{L}(\mathbf{x}(t))$ with
$c(t) \ge 0$ and $\mathcal{L}(\mathbf{x}(t)) \to 0$. -/
theorem bregman_limit_convergence {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {c : ℝ → ℝ}
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (-(c t • gradFactorizedLoss A b L (x t))) t)
    (hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (x t))
    (hc_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ c t)
    (hloss_zero : Tendsto (fun t ↦ factorizedLoss A b L (x t)) atTop (nhds 0))
    (hS : (nonnegSolSet A b).Nonempty) :
    ∃ xprod_inf ∈ nonnegSolSet A b,
      Tendsto (fun t ↦ hadamardPowNat (x t) L) atTop (nhds xprod_inf) ∧
      (∃ B > 0, ∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i ≤ B) ∧
      ∀ z ∈ nonnegSolSet A b,
        specificBregmanDiv L xprod_inf (hadamardPowNat (x 0) L) ≤
          specificBregmanDiv L z (hadamardPowNat (x 0) L) := by
  set q : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ hadamardPowNat (x t) L
  have hq_pos : ∀ t ≥ (0 : ℝ), isPosVec (q t) :=
    fun t ht ↦ isPosVec_hadamardPowNat (hx_pos t ht) L
  have hD_anti : ∀ z ∈ nonnegSolSet A b,
      AntitoneOn (fun t ↦ specificBregmanDiv L z (q t)) (Ici (0 : ℝ)) := by
    intro z hz
    refine antitoneOn_of_hasDerivAt_nonpos_Ici
      (fun t ht ↦ hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b hL (hx_deriv t ht)
        (hx_pos t ht) hz)
      (fun t ht ↦ ?_)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hloss_nn : 0 ≤ factorizedLoss A b L (x t) := factorizedLoss_nonneg A b L (x t)
    have hc_nn : 0 ≤ c t := hc_nonneg t ht
    have hprod : 0 ≤ 2 * (L : ℝ) * c t * factorizedLoss A b L (x t) := by positivity
    linarith
  obtain ⟨z₀, hz₀⟩ := hS
  have hz₀_mem := mem_nonnegSolSet_iff.mp hz₀
  have hcoord_bdd : ∀ i : Fin N, ∃ B : ℝ, ∀ t ≥ (0 : ℝ), q t i ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := bregmanTerm_upper_bound hL (C := specificBregmanDiv L z₀ (q 0))
      (isNonnegVec_iff.mp hz₀_mem.1 i)
    refine ⟨B, fun t ht ↦ hB (q t i) (isPosVec_iff.mp (hq_pos t ht) i) ?_⟩
    have hterm_le : bregmanTerm L (z₀ i) (q t i) ≤ specificBregmanDiv L z₀ (q t) := by
      rw [specificBregmanDiv_eq_sum]
      exact Finset.single_le_sum
        (fun j _ ↦ bregmanTerm_nonneg hL (isNonnegVec_iff.mp hz₀_mem.1 j)
          (isPosVec_iff.mp (hq_pos t ht) j)) (Finset.mem_univ i)
    exact hterm_le.trans (hD_anti z₀ hz₀ (le_rfl : (0 : ℝ) ≤ 0) ht ht)
  choose B hB using hcoord_bdd
  set R : ℝ := ∑ i : Fin N, max (B i) 0
  have hq_ball : ∀ t ≥ (0 : ℝ), q t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
    intro t ht; rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖q t‖ ≤ ∑ i : Fin N, |q t i| := by
      have hsq : ‖q t‖ ^ 2 ≤ (∑ i : Fin N, |q t i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin N, ‖q t i‖ ^ 2
            = ∑ i : Fin N, |q t i| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ (∑ i : Fin N, |q t i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [norm_nonneg (q t),
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (q t i))]
    refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_of_pos (isPosVec_iff.mp (hq_pos t ht) i)]
    exact (hB i t ht).trans (le_max_left _ _)
  obtain ⟨xprod_inf, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).tendsto_subseq
      fun n : ℕ ↦ hq_ball (n : ℝ) (Nat.cast_nonneg n)
  have hφ_top : Tendsto (fun n : ℕ ↦ (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  have hxprod_mem : xprod_inf ∈ nonnegSolSet A b := by
    rw [mem_nonnegSolSet_iff]
    refine ⟨isNonnegVec_iff.mpr fun i ↦ ?_, ?_⟩
    · have hcoord_lim : Tendsto (fun n ↦ q (φ n : ℝ) i) atTop (nhds (xprod_inf i)) :=
        ((EuclideanSpace.proj i).continuous.tendsto xprod_inf).comp hφ_lim
      exact ge_of_tendsto' hcoord_lim
        fun n ↦ le_of_lt (isPosVec_iff.mp (hq_pos (φ n : ℝ) (Nat.cast_nonneg _)) i)
    · have hres_zero : Tendsto (fun n : ℕ ↦ ‖A.toEuclideanLin (q (φ n : ℝ)) - b‖ ^ 2)
          atTop (nhds 0) := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : Tendsto (fun n : ℕ ↦ 2 * (L : ℝ) * factorizedLoss A b L (x (φ n : ℝ)))
            atTop (nhds 0) := by
          simpa using (hloss_zero.comp hφ_top).const_mul (2 * (L : ℝ))
        refine h1.congr fun n ↦ ?_
        simp only [factorizedLoss_def, q]; field_simp [ne_of_gt hL_pos]
      have hres_lim : Tendsto (fun n : ℕ ↦ ‖A.toEuclideanLin (q (φ n : ℝ)) - b‖ ^ 2)
          atTop (nhds (‖A.toEuclideanLin xprod_inf - b‖ ^ 2)) := by
        have hc : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖A.toEuclideanLin y - b‖ ^ 2) :=
          ((A.toEuclideanLin.continuous_of_finiteDimensional.sub continuous_const).norm.pow 2)
        exact (hc.tendsto xprod_inf).comp hφ_lim
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (tendsto_nhds_unique hres_lim hres_zero)))
  have hxprod_nn : isNonnegVec xprod_inf := (mem_nonnegSolSet_iff.mp hxprod_mem).1
  have hxprod_eq : A.toEuclideanLin xprod_inf = b := (mem_nonnegSolSet_iff.mp hxprod_mem).2
  have hD_inf_subseq : Tendsto (fun n : ℕ ↦ specificBregmanDiv L xprod_inf (q (φ n : ℝ)))
      atTop (nhds 0) := by
    have hfun : (fun n : ℕ ↦ specificBregmanDiv L xprod_inf (q (φ n : ℝ))) =
        (fun n : ℕ ↦ ∑ i : Fin N, bregmanTerm L (xprod_inf i) (q (φ n : ℝ) i)) := by
      ext n; exact specificBregmanDiv_eq_sum L xprod_inf (q (φ n : ℝ))
    rw [hfun]
    exact tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
      bregmanTerm_tendsto_zero_of_tendsto hL (isNonnegVec_iff.mp hxprod_nn i)
        (fun n ↦ isPosVec_iff.mp (hq_pos (φ n : ℝ) (Nat.cast_nonneg _)) i)
        (((EuclideanSpace.proj i).continuous.tendsto xprod_inf).comp hφ_lim)
  have hD_inf_zero : Tendsto (fun t ↦ specificBregmanDiv L xprod_inf (q t)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rw [Metric.tendsto_atTop] at hD_inf_subseq
    obtain ⟨K, hK⟩ := hD_inf_subseq ε hε
    refine ⟨(φ K : ℝ), fun t ht ↦ ?_⟩
    have hnonneg : 0 ≤ specificBregmanDiv L xprod_inf (q t) :=
      specificBregmanDiv_nonneg hL hxprod_nn (hq_pos t ((Nat.cast_nonneg _).trans ht))
    have hleK : specificBregmanDiv L xprod_inf (q t) ≤
        specificBregmanDiv L xprod_inf (q (φ K : ℝ)) :=
      hD_anti xprod_inf hxprod_mem (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ht) ht
    have hK_lt : specificBregmanDiv L xprod_inf (q (φ K : ℝ)) < ε := by
      have h := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (specificBregmanDiv_nonneg hL hxprod_nn (hq_pos (φ K : ℝ) (Nat.cast_nonneg _)))] at h
      exact h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; exact hleK.trans_lt hK_lt
  have hcoord_tendsto : ∀ i : Fin N, Tendsto (fun t ↦ q t i) atTop (nhds (xprod_inf i)) := by
    intro i
    have hterm_zero : Tendsto (fun t ↦ bregmanTerm L (xprod_inf i) (q t i)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hD_inf_zero
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (bregmanTerm_nonneg hL (isNonnegVec_iff.mp hxprod_nn i)
        (isPosVec_iff.mp (hq_pos t ht) i)), specificBregmanDiv_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ bregmanTerm_nonneg hL (isNonnegVec_iff.mp hxprod_nn j)
        (isPosVec_iff.mp (hq_pos t ht) j)) (Finset.mem_univ i)
    by_contra hnot_i; rw [Metric.tendsto_atTop] at hnot_i; push Not at hnot_i
    obtain ⟨δ, hδ_pos, hall_t⟩ := hnot_i
    choose sk hsk_ge hsk_dist using fun k : ℕ ↦ hall_t (max (k : ℝ) 0)
    have hsk_nonneg : ∀ k : ℕ, 0 ≤ sk k := fun k ↦ (le_max_right _ _).trans (hsk_ge k)
    have hsk_top : Tendsto sk atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (le_max_left (k : ℝ) 0).trans (hsk_ge k))
        tendsto_natCast_atTop_atTop
    obtain ⟨y_star, hy_mem, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := B i)).tendsto_subseq
        fun k ↦ ⟨le_of_lt (isPosVec_iff.mp (hq_pos (sk k) (hsk_nonneg k)) i),
          hB i (sk k) (hsk_nonneg k)⟩
    have hψ_top : Tendsto (fun k : ℕ ↦ sk (ψ k)) atTop atTop :=
      hsk_top.comp hψ_mono.tendsto_atTop
    have hy_ne : y_star ≠ xprod_inf i := by
      intro heq
      have hdist_lim : Tendsto (fun k ↦ dist (q (sk (ψ k)) i) (xprod_inf i)) atTop (nhds 0) := by
        simpa [heq] using tendsto_iff_dist_tendsto_zero.mp hψ_lim
      have hge := ge_of_tendsto' hdist_lim fun k ↦ hsk_dist (ψ k)
      linarith
    have hy_pos : 0 < y_star := by
      rcases eq_or_lt_of_le hy_mem.1 with rfl | hy_p
      · exfalso
        have hxi_pos : 0 < xprod_inf i := lt_of_le_of_ne (isNonnegVec_iff.mp hxprod_nn i) hy_ne
        have htop := bregmanTerm_tendsto_atTop_of_tendsto_zero hL hxi_pos
          (fun k ↦ isPosVec_iff.mp (hq_pos (sk (ψ k)) (hsk_nonneg (ψ k))) i) hψ_lim
        exact not_tendsto_atTop_of_tendsto_nhds (hterm_zero.comp hψ_top) htop
      · exact hy_p
    have hterm_y : Tendsto (fun k ↦ bregmanTerm L (xprod_inf i) (q (sk (ψ k)) i))
        atTop (nhds (bregmanTerm L (xprod_inf i) y_star)) := by
      by_cases hL2 : L = 2
      · simp only [bregmanTerm_def, hL2, ↓reduceIte]
        have hlog : Tendsto (fun k ↦ Real.log (q (sk (ψ k)) i)) atTop (nhds (Real.log y_star)) :=
          (Real.continuousAt_log (ne_of_gt hy_pos)).tendsto.comp hψ_lim
        exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          ((((tendsto_const_nhds (x := xprod_inf i * Real.log (xprod_inf i))).sub
            ((tendsto_const_nhds (x := xprod_inf i)).mul hlog)).sub
            (tendsto_const_nhds (x := xprod_inf i))).add hψ_lim)
      · have hL3 : 3 ≤ L := by omega
        set α : ℝ := (2 : ℝ) / (L : ℝ)
        have hfun : (fun k ↦ bregmanTerm L (xprod_inf i) (q (sk (ψ k)) i)) =
            (fun k ↦ (1 / (2 * ((L : ℝ) - 2))) *
              (((L : ℝ) - 2) * q (sk (ψ k)) i ^ α +
                2 * q (sk (ψ k)) i ^ (α - 1) * xprod_inf i - (L : ℝ) * xprod_inf i ^ α)) := by
          ext k; exact bregmanTerm_gt_two_eq hL3 (xprod_inf i)
            (isPosVec_iff.mp (hq_pos (sk (ψ k)) (hsk_nonneg (ψ k))) i)
        rw [hfun, bregmanTerm_gt_two_eq hL3 (xprod_inf i) hy_pos]
        have hc1 := Real.continuousAt_rpow_const y_star α (Or.inl (ne_of_gt hy_pos))
        have hc2 := Real.continuousAt_rpow_const y_star (α - 1) (Or.inl (ne_of_gt hy_pos))
        have hterm1 : Tendsto (fun k ↦ ((L : ℝ) - 2) * q (sk (ψ k)) i ^ α) atTop
            (nhds (((L : ℝ) - 2) * y_star ^ α)) :=
          (tendsto_const_nhds (x := (L : ℝ) - 2)).mul (hc1.tendsto.comp hψ_lim)
        have hterm2 : Tendsto (fun k ↦ 2 * q (sk (ψ k)) i ^ (α - 1) * xprod_inf i) atTop
            (nhds (2 * y_star ^ (α - 1) * xprod_inf i)) :=
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (hc2.tendsto.comp hψ_lim)).mul
            (tendsto_const_nhds (x := xprod_inf i))
        exact (tendsto_const_nhds (x := 1 / (2 * ((L : ℝ) - 2)))).mul
          ((hterm1.add hterm2).sub (tendsto_const_nhds (x := (L : ℝ) * xprod_inf i ^ α)))
    have hterm_y_zero : bregmanTerm L (xprod_inf i) y_star = 0 :=
      tendsto_nhds_unique hterm_y (hterm_zero.comp hψ_top)
    exact hy_ne
      ((bregmanTerm_eq_zero_iff hL (isNonnegVec_iff.mp hxprod_nn i) hy_pos).mp hterm_y_zero).symm
  have hq_tendsto : Tendsto q atTop (nhds xprod_inf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_zero : Tendsto (fun t ↦ ∑ i : Fin N, |q t i - xprod_inf i| ^ 2) atTop (nhds 0) := by
      refine tendsto_finset_sum_zero Finset.univ _ fun i _ ↦ ?_
      have h1 : Tendsto (fun t ↦ q t i - xprod_inf i) atTop (nhds 0) := by
        simpa using (hcoord_tendsto i).sub_const (xprod_inf i)
      simpa using (h1.abs.pow 2)
    have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt (∑ i : Fin N, |q t i - xprod_inf i| ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun t ↦ Real.sqrt (∑ i : Fin N, |q t i - xprod_inf i| ^ 2))
          atTop (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      rwa [Real.sqrt_zero] at h1
    refine hsqrt_zero.congr fun t ↦ ?_
    rw [EuclideanSpace.norm_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
  have hx_ub : ∃ B_x > 0, ∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i ≤ B_x := by
    refine ⟨1 + R, by have : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _; linarith,
      fun t ht i ↦ ?_⟩
    rcases le_or_gt (x t i) 1 with hx_le1 | hx_gt1
    · have : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      linarith
    · have hpow_le : x t i ≤ q t i := by
        simpa [q, hadamardPowNat_apply] using
          pow_le_pow_right₀ (le_of_lt hx_gt1) (by omega : 1 ≤ L)
      have hBi_le : B i ≤ R :=
        (le_max_left (B i) 0).trans
          (Finset.single_le_sum (fun j _ ↦ le_max_right (B j) 0) (Finset.mem_univ i))
      linarith [hB i t ht]
  refine ⟨xprod_inf, hxprod_mem, hq_tendsto, hx_ub, fun z hz ↦ ?_⟩
  have hz_nn : isNonnegVec z := (mem_nonnegSolSet_iff.mp hz).1
  have hz_eq : A.toEuclideanLin z = b := (mem_nonnegSolSet_iff.mp hz).2
  set q₀ : EuclideanSpace ℝ (Fin N) := q 0
  have hv_ker : A.toEuclideanLin (z - xprod_inf) = 0 := by
    rw [map_sub, hz_eq, hxprod_eq, sub_self]
  have hdiff_const : ∀ t ≥ (0 : ℝ),
      specificBregmanDiv L z (q t) - specificBregmanDiv L xprod_inf (q t) =
        specificBregmanDiv L z q₀ - specificBregmanDiv L xprod_inf q₀ := by
    intro t ht
    have hinv := inner_gradSpecificBregmanPotential_const A b hL hx_deriv hx_pos hv_ker ht
    have hsub1 : (z - q t) - (xprod_inf - q t) = z - xprod_inf := by abel
    have hsub0 : (z - q₀) - (xprod_inf - q₀) = z - xprod_inf := by abel
    calc specificBregmanDiv L z (q t) - specificBregmanDiv L xprod_inf (q t)
        = specificBregmanPotential L z - specificBregmanPotential L xprod_inf -
            ⟪gradSpecificBregmanPotential L (q t), z - xprod_inf⟫_ℝ := by
            simp only [specificBregmanDiv_def, bregmanDiv_def, ← hsub1, inner_sub_right]; ring
      _ = specificBregmanPotential L z - specificBregmanPotential L xprod_inf -
            ⟪gradSpecificBregmanPotential L q₀, z - xprod_inf⟫_ℝ := by rw [hinv]
      _ = specificBregmanDiv L z q₀ - specificBregmanDiv L xprod_inf q₀ := by
            simp only [specificBregmanDiv_def, bregmanDiv_def, ← hsub0, inner_sub_right]; ring
  have hdiff_nonneg : ∀ t ≥ (0 : ℝ),
      -(specificBregmanDiv L xprod_inf (q t)) ≤
        specificBregmanDiv L z q₀ - specificBregmanDiv L xprod_inf q₀ := fun t ht ↦ by
    have hz_nneg := specificBregmanDiv_nonneg hL hz_nn (hq_pos t ht)
    linarith [hdiff_const t ht]
  have hlim := hD_inf_zero.neg; rw [neg_zero] at hlim
  have hle := le_of_tendsto' (hlim.comp tendsto_natCast_atTop_atTop)
    fun n : ℕ ↦ hdiff_nonneg (n : ℝ) (Nat.cast_nonneg n)
  linarith

/-- Loss convergence $\lim_{t \to \infty} \mathcal{L}(\mathbf{x}(t)) = 0$ for any positive
unnormalized gradient flow when $S_+$ is nonempty. -/
theorem unnorm_loss_tendsto_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    (hS : (nonnegSolSet A b).Nonempty) {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsUnnormGradientFlow A b L x) (hx0 : isPosVec (x 0)) :
    Tendsto (fun t ↦ factorizedLoss A b L (x t)) atTop (nhds 0) := by
  have hflow' : ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradFactorizedLoss A b L (x t)) t := by
    simpa [isUnnormGradientFlow_def] using hflow
  have hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (x t) :=
    isPosVec_of_isUnnormGradientFlow hL hflow hx0
  have hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (-((1 : ℝ) • gradFactorizedLoss A b L (x t))) t :=
    fun t ht ↦ by simpa using hflow' t ht
  obtain ⟨z, hz⟩ := hS
  have hz_nn : isNonnegVec z := (mem_nonnegSolSet_iff.mp hz).1
  set loss : ℝ → ℝ := fun t ↦ factorizedLoss A b L (x t)
  set D : ℝ → ℝ := fun t ↦ specificBregmanDiv L z (hadamardPowNat (x t) L)
  have hloss_anti : AntitoneOn loss (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivAt_nonpos_Ici
      (fun t ht ↦ hasDerivAt_factorizedLoss_comp A b (by omega) (hflow' t ht))
      (fun t _ ↦ ?_)
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖gradFactorizedLoss A b L (x t)‖]
  have hD_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt D (-2 * (L : ℝ) * loss t) t := fun t ht ↦ by
    simpa using hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b hL (hx_deriv t ht)
      (hx_pos t ht) hz
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxi_cont : ∀ i : Fin N, ContinuousOn (fun t ↦ x t i) (Ici (0 : ℝ)) :=
    fun i t ht ↦ (hasDerivAt_euclidean_apply (hflow' t ht) i).continuousAt.continuousWithinAt
  have hloss_cont : ContinuousOn loss (Ici (0 : ℝ)) :=
    continuousOn_factorizedLoss_of_coords A b L hxi_cont
  have hsub : ∀ T ≥ (0 : ℝ), Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun _ _ _ hs ↦ hs.1
  have hbound : ∀ T > (0 : ℝ), loss T ≤ D 0 / (2 * (L : ℝ) * T) := by
    intro T hT
    have hDT_nonneg : 0 ≤ D T :=
      specificBregmanDiv_nonneg hL hz_nn (isPosVec_hadamardPowNat (hx_pos T (le_of_lt hT)) L)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hD_deriv s (by rw [uIcc_of_le (le_of_lt hT)] at hs; exact hs.1))
      ((continuousOn_const.mul (hloss_cont.mono (hsub T (le_of_lt hT)))).intervalIntegrable_of_Icc
        (le_of_lt hT))
    have hmono := intervalIntegral.integral_mono_on (le_of_lt hT)
      (intervalIntegrable_const (μ := volume))
      ((hloss_cont.mono (hsub T (le_of_lt hT))).intervalIntegrable_of_Icc (le_of_lt hT))
      fun s hs ↦ hloss_anti hs.1 (le_of_lt hT) hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hneg_int : ∫ s in (0 : ℝ)..T, 2 * (L : ℝ) * loss s = D 0 - D T := by
      have heq : (fun s ↦ 2 * (L : ℝ) * loss s) = (fun s ↦ -(-2 * (L : ℝ) * loss s)) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_neg, hftc]; ring
    rw [intervalIntegral.integral_const_mul] at hneg_int
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ D 0 / (2 * (L : ℝ) * t)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (factorizedLoss_nonneg A b L (x t))]
    exact hbound t ht
  · have h1 : Tendsto (fun t : ℝ ↦ (D 0 / (2 * (L : ℝ))) * t⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := D 0 / (2 * (L : ℝ)))).mul tendsto_inv_atTop_zero
    exact h1.congr fun t ↦ by ring

/-- Trajectory convergence, uniform upper bound, and Bregman optimality for positive unnormalized
gradient flow when $S_+$ is nonempty (without weighted $\ell_1$ threshold assumptions). -/
theorem unnorm_flow_convergence {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    (hS : (nonnegSolSet A b).Nonempty) {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsUnnormGradientFlow A b L x) (hx0 : isPosVec (x 0)) :
    ∃ xprod_inf ∈ nonnegSolSet A b,
      Tendsto (fun t ↦ hadamardPowNat (x t) L) atTop (nhds xprod_inf) ∧
      (∃ B > 0, ∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i ≤ B) ∧
      ∀ z ∈ nonnegSolSet A b,
        specificBregmanDiv L xprod_inf (hadamardPowNat (x 0) L) ≤
          specificBregmanDiv L z (hadamardPowNat (x 0) L) := by
  have hflow' : ∀ t ≥ (0 : ℝ), HasDerivAt x (-((1 : ℝ) • gradFactorizedLoss A b L (x t))) t := by
    simpa [isUnnormGradientFlow_def] using hflow
  exact bregman_limit_convergence A b hL hflow'
    (isPosVec_of_isUnnormGradientFlow hL hflow hx0) (fun _ _ ↦ zero_le_one)
    (unnorm_loss_tendsto_zero A b hL hS hflow hx0) hS

/-- Part 1 of `\ref{theorem:optimality_dynamic_rate}`: under $(\eta_r, \eta_{\mathbf{u}}) =
(r^2, 1)$ with $\mathbf{b} \ne 0$ and $S_+ \ne \emptyset$, $\mathbf{x}(t)^{\odot L}$ converges
to a point in $S_+$. -/
theorem optimality_dynamic_rate_convergence {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun t ↦ r t ^ 2) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) (hr0 : 0 < r 0) (hu0_pos : isPosVec (u 0))
    (hb : b ≠ 0) (hS : (nonnegSolSet A b).Nonempty) :
    ∃ xprod_inf ∈ nonnegSolSet A b,
      Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf) := by
  obtain ⟨hr_pos, hu_pos⟩ := pos_r_u_dynamic hL hflow hr0 hu0_pos
  have hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (polarParam (r t) (u t)) := fun t ht ↦
    isPosVec_iff.mpr fun i ↦ by
      have hunorm : ‖u t‖ = 1 := (constant_norm hflow ht).trans hu0
      simp only [polarParam_apply, hunorm, div_one]
      exact mul_pos (hr_pos t ht) (isPosVec_iff.mp (hu_pos t ht) i)
  have hx_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ polarParam (r s) (u s))
        (-(‖polarParam (r t) (u t)‖ ^ 2 •
          gradFactorizedLoss A b L (polarParam (r t) (u t)))) t :=
    fun t ht ↦ corollary_dynamic_reduction_dynamic_rate A b L hflow hu0 ht
  have hloss_zero := convergence_dynamic_rate A b hL hflow hu0 hr0 hu0_pos hb hS
  obtain ⟨xprod_inf, hxprod_mem, hxprod_lim, _⟩ :=
    bregman_limit_convergence A b hL hx_deriv hx_pos (fun _ _ ↦ sq_nonneg _) hloss_zero hS
  exact ⟨xprod_inf, hxprod_mem, hxprod_lim⟩

end TrajectoryConvergence

end Papers.arxiv_2305_05448
