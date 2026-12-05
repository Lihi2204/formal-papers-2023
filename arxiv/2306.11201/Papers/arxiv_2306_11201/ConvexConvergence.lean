/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Mohammad Taha Toghani,
   César A. Uribe, Anastasios Kyrillidis, "Adaptive Federated Learning with Auto-Tuned Clients",
   arXiv:2306.11201 (v1), https://arxiv.org/abs/2306.11201. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11201.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.Convex.Jensen

/-!
# Convex Convergence Analysis for Deterministic DELTA-SGD

This module formalizes the convex convergence analysis of deterministic, single-local-step,
full-participation $\Delta$-SGD (`k = 1`, `p = 1`, `γ = 1`) from Kim, Toghani, Uribe, and
Kyrillidis, *"Adaptive Federated Learning with Auto-Tuned Clients"* (`arXiv:2306.11201v1`), under
standard Lean axioms.

## Main declarations

* `lyapunov_perClient_le`, `lyapunov_perClient_le_next`: per-client Malitsky–Mishchenko
  Lyapunov contraction for `detDeltaPt 1 η₀ θ₀ g x₀`.
* `detServerPt`, `lyapunov_avg_perClient_le`, `lyapunov_shared_iterate_le`: server-averaged
  iterate and distributed Lyapunov contraction, both in the general
  averaged form and under synchronized client iterates.
* `ergodicWeight`, `ergodicWeightSum`, `ergodicPt`: ergodic averaging weights and iterates.
* `telescoping_lyapunov_perClient_le`, `telescoping_lyapunov_avg_le`, `convex_ergodic_jensen_le`:
  telescoping Lyapunov inequalities and Jensen's inequality for the ergodic iterate.
* `detDeltaPt_mem_closedBall_of_lyapunov`, `exists_uniform_lipschitz_on_closedBall`: Lyapunov
  iterate boundedness and compact local Lipschitz extraction in proper spaces.
* `convex_convergence_general`, `convex_convergence_large_init`, `convex_convergence_unit_init`:
  $O(1/t)$ ergodic convergence rates for all `η₀ > 0` via `L_eff = max Lhat (1 / (2 * η₀))` and
  for `1 / (2 * Lhat) ≤ η₀`.
* `convex_repaired_nonvacuity_witness`: concrete two-client heterogeneous quadratic witness
  on `ℝ`.

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{eq:lyapunov}`: `lyapunov_perClient_le`, `lyapunov_avg_perClient_le`,
  `lyapunov_shared_iterate_le`, `lyapunov_shared_iterate_le_of_unique`.
* `\label{thm:convex-result}`, `\label{eq:convex-result}`: `ergodicWeight`, `ergodicWeightSum`,
  `ergodicPt`, `convex_convergence_of_lipschitz`, `convex_convergence_general`,
  `convex_convergence_large_init`, `convex_convergence_unit_init`, `isMinOn_avgObj_of_forall`,
  `avgObj_ergodic_le_of_unique`.

## Formalization Notes

In `\label{eq:lyapunov}`, heterogeneous client step sizes prevent the server cross-term from
cancelling unless client iterates coincide (`lyapunov_shared_iterate_le`) or the distance term is
averaged across clients (`lyapunov_avg_perClient_le`), so telescoping from `t = 1` yields initial
constant `D = m⁻¹ * ∑ i, perClientLyapunovInit ...` (coinciding with `‖x_1 - x^\star‖^2 + ...`
when `m = 1` or `x_1^i = x_1`). In `\label{thm:convex-result}`, the step-size lower bound includes
the growth cap via `min η₀ (1 / (2 * Lhat))`, requiring either `1 / (2 * Lhat) ≤ η₀`
(`convex_convergence_large_init`) or effective constant `L_eff = max Lhat (1 / (2 * η₀))`
(`convex_convergence_general`); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_11201

/-! ### Per-client Malitsky–Mishchenko Lyapunov contraction -/

section PerClientLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-client Malitsky–Mishchenko Lyapunov contraction for deterministic `Δ`-SGD (`γ = 1`) at
step `s + 1` (corresponding to `t ≥ 1`). -/
theorem lyapunov_perClient_le {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (s : ℕ) :
    let x := detDeltaPt 1 η₀ θ₀ g x₀
    let η := detDeltaStep 1 η₀ θ₀ g x₀
    let θ := detDeltaRatio 1 η₀ θ₀ g x₀
    ‖x (s + 2) - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 2) - x (s + 1)‖ ^ 2 +
        2 * η (s + 1) * (1 + θ (s + 1)) * (f (x (s + 1)) - f xStar) ≤
      ‖x (s + 1) - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 1) - x s‖ ^ 2 +
        2 * η (s + 1) * θ (s + 1) * (f (x s) - f xStar) := by
  dsimp only
  set x := detDeltaPt 1 η₀ θ₀ g x₀
  set η := detDeltaStep 1 η₀ θ₀ g x₀
  set θ := detDeltaRatio 1 η₀ θ₀ g x₀
  have hηs_pos : 0 < η s := detDeltaStep_pos zero_lt_one hη₀ hθ₀ g x₀ s
  have hηs1_pos : 0 < η (s + 1) := detDeltaStep_pos zero_lt_one hη₀ hθ₀ g x₀ (s + 1)
  have hθs1_nonneg : 0 ≤ θ (s + 1) := (detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ g x₀ _).2
  have hθs1_eq : θ (s + 1) = η (s + 1) / η s := by
    dsimp only [θ, η]
    rw [detDeltaRatio_succ]
    split_ifs with h0
    · exact absurd h0 hηs_pos.ne'
    · rfl
  have hx_step1 : x (s + 1) = x s - η s • g (x s) := detDeltaPt_succ 1 η₀ θ₀ g x₀ s
  have hx_step2 : x (s + 2) = x (s + 1) - η (s + 1) • g (x (s + 1)) :=
    detDeltaPt_succ 1 η₀ θ₀ g x₀ (s + 1)
  have hdiff2 : x (s + 1) - x (s + 2) = η (s + 1) • g (x (s + 1)) := by
    rw [hx_step2]; abel
  have hdiff1 : x s - x (s + 1) = η s • g (x s) := by
    rw [hx_step1]; abel
  have hnorm_sq : ‖x (s + 2) - xStar‖ ^ 2 =
      ‖x (s + 1) - xStar‖ ^ 2 - 2 * η (s + 1) * ⟪g (x (s + 1)), x (s + 1) - xStar⟫ +
        ‖x (s + 2) - x (s + 1)‖ ^ 2 := by
    have hsplit : x (s + 2) - xStar = (x (s + 1) - xStar) - (x (s + 1) - x (s + 2)) := by abel
    rw [hsplit, norm_sub_sq_real, hdiff2, real_inner_smul_right, real_inner_comm,
      norm_sub_rev (x (s + 2)) (x (s + 1)), ← hdiff2]
    ring
  have hconv_star : f (x (s + 1)) + ⟪g (x (s + 1)), xStar - x (s + 1)⟫ ≤ f xStar :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_grad (x (s + 1))) xStar
  have hinner_star : - ⟪g (x (s + 1)), x (s + 1) - xStar⟫ ≤ f xStar - f (x (s + 1)) := by
    have hneg : xStar - x (s + 1) = -(x (s + 1) - xStar) := by abel
    rw [hneg, inner_neg_right] at hconv_star
    linarith
  have hterm_star : - (2 * η (s + 1) * ⟪g (x (s + 1)), x (s + 1) - xStar⟫) ≤
      2 * η (s + 1) * (f xStar - f (x (s + 1))) := by
    have := mul_le_mul_of_nonneg_left hinner_star (mul_pos two_pos hηs1_pos).le
    linarith
  have hnorm2_split : ‖x (s + 2) - x (s + 1)‖ ^ 2 =
      η (s + 1) * ⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ +
        η (s + 1) * ⟪g (x s), x (s + 1) - x (s + 2)⟫ := by
    calc
      ‖x (s + 2) - x (s + 1)‖ ^ 2 = ‖x (s + 1) - x (s + 2)‖ ^ 2 := by
          rw [norm_sub_rev]
      _ = ⟪x (s + 1) - x (s + 2), x (s + 1) - x (s + 2)⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪η (s + 1) • g (x (s + 1)), x (s + 1) - x (s + 2)⟫ := by rw [hdiff2]
      _ = η (s + 1) * ⟪g (x (s + 1)), x (s + 1) - x (s + 2)⟫ := real_inner_smul_left _ _ _
      _ = η (s + 1) * (⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ +
            ⟪g (x s), x (s + 1) - x (s + 2)⟫) := by
          rw [← inner_add_left, sub_add_cancel]
      _ = _ := by ring
  have hlip_step := two_mul_detDeltaStep_mul_norm_le (η₀ := η₀) (θ₀ := θ₀) zero_le_one g x₀ s
  have hgrad_diff_bound :
      2 * η (s + 1) * ⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ ≤
        (1 / 2 : ℝ) * ‖x (s + 1) - x s‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 2) - x (s + 1)‖ ^ 2 := by
    have hcs : ⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ ≤
        ‖g (x (s + 1)) - g (x s)‖ * ‖x (s + 1) - x (s + 2)‖ := real_inner_le_norm _ _
    have hmul : 2 * η (s + 1) * ⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ ≤
        (2 * η (s + 1) * ‖g (x (s + 1)) - g (x s)‖) * ‖x (s + 1) - x (s + 2)‖ := by
      have := mul_le_mul_of_nonneg_left hcs (mul_pos two_pos hηs1_pos).le
      linarith
    have hprod : (2 * η (s + 1) * ‖g (x (s + 1)) - g (x s)‖) * ‖x (s + 1) - x (s + 2)‖ ≤
        ‖x (s + 1) - x s‖ * ‖x (s + 1) - x (s + 2)‖ := by
      have hlip' : 2 * η (s + 1) * ‖g (x (s + 1)) - g (x s)‖ ≤ ‖x (s + 1) - x s‖ := by
        simpa [one_mul, η, x] using hlip_step
      exact mul_le_mul_of_nonneg_right hlip' (norm_nonneg _)
    have hyoung : ‖x (s + 1) - x s‖ * ‖x (s + 1) - x (s + 2)‖ ≤
        (1 / 2 : ℝ) * ‖x (s + 1) - x s‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 2) - x (s + 1)‖ ^ 2 := by
      rw [norm_sub_rev (x (s + 2)) (x (s + 1))]
      nlinarith [sq_nonneg (‖x (s + 1) - x s‖ - ‖x (s + 1) - x (s + 2)‖)]
    exact hmul.trans (hprod.trans hyoung)
  have hconv_prev : f (x (s + 1)) + ⟪g (x (s + 1)), x s - x (s + 1)⟫ ≤ f (x s) :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_grad (x (s + 1))) (x s)
  have hgrad_prev_bound : 2 * η (s + 1) * ⟪g (x s), x (s + 1) - x (s + 2)⟫ ≤
      2 * η (s + 1) * θ (s + 1) * (f (x s) - f (x (s + 1))) := by
    have hgs : η (s + 1) • g (x s) = θ (s + 1) • (x s - x (s + 1)) := by
      rw [hdiff1, hθs1_eq, smul_smul, div_mul_cancel₀ _ hηs_pos.ne']
    have hinner_eq : 2 * η (s + 1) * ⟪g (x s), x (s + 1) - x (s + 2)⟫ =
        2 * η (s + 1) * θ (s + 1) * ⟪g (x (s + 1)), x s - x (s + 1)⟫ := by
      calc
        2 * η (s + 1) * ⟪g (x s), x (s + 1) - x (s + 2)⟫
          = 2 * ⟪η (s + 1) • g (x s), x (s + 1) - x (s + 2)⟫ := by
              rw [real_inner_smul_left]; ring
        _ = 2 * ⟪θ (s + 1) • (x s - x (s + 1)), η (s + 1) • g (x (s + 1))⟫ := by
              rw [hgs, hdiff2]
        _ = 2 * η (s + 1) * θ (s + 1) * ⟪g (x (s + 1)), x s - x (s + 1)⟫ := by
              rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring
    rw [hinner_eq]
    have hsub : ⟪g (x (s + 1)), x s - x (s + 1)⟫ ≤ f (x s) - f (x (s + 1)) := by linarith
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have hnorm2_bound : ‖x (s + 2) - x (s + 1)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x (s + 1) - x s‖ ^ 2 - (1 / 2 : ℝ) * ‖x (s + 2) - x (s + 1)‖ ^ 2 +
        2 * η (s + 1) * θ (s + 1) * (f (x s) - f (x (s + 1))) := by
    have h2 : 2 * ‖x (s + 2) - x (s + 1)‖ ^ 2 =
        2 * η (s + 1) * ⟪g (x (s + 1)) - g (x s), x (s + 1) - x (s + 2)⟫ +
          2 * η (s + 1) * ⟪g (x s), x (s + 1) - x (s + 2)⟫ := by
      linarith [hnorm2_split]
    linarith [h2, hgrad_diff_bound, hgrad_prev_bound]
  linarith [hnorm_sq, hterm_star, hnorm2_bound]

/-- Growth-cap variant of `lyapunov_perClient_le` when `f xStar ≤ f (x (s + 1))`, replacing
`η (s + 1) * (1 + θ (s + 1))` with `η (s + 2) * θ (s + 2)`. -/
theorem lyapunov_perClient_le_next {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    (x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (s : ℕ)
    {xStar : E} (hmin : f xStar ≤ f (detDeltaPt 1 η₀ θ₀ g x₀ (s + 1))) :
    let x := detDeltaPt 1 η₀ θ₀ g x₀
    let η := detDeltaStep 1 η₀ θ₀ g x₀
    let θ := detDeltaRatio 1 η₀ θ₀ g x₀
    ‖x (s + 2) - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 2) - x (s + 1)‖ ^ 2 +
        2 * η (s + 2) * θ (s + 2) * (f (x (s + 1)) - f xStar) ≤
      ‖x (s + 1) - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x (s + 1) - x s‖ ^ 2 +
        2 * η (s + 1) * θ (s + 1) * (f (x s) - f xStar) := by
  dsimp only
  have hbase := lyapunov_perClient_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ s
  have hcap := detDeltaStep_mul_ratio_le zero_lt_one hη₀ hθ₀ g x₀ (s + 1)
  have hf_nonneg : 0 ≤ f (detDeltaPt 1 η₀ θ₀ g x₀ (s + 1)) - f xStar := sub_nonneg.mpr hmin
  have hmul :
      2 * detDeltaStep 1 η₀ θ₀ g x₀ (s + 2) * detDeltaRatio 1 η₀ θ₀ g x₀ (s + 2) *
          (f (detDeltaPt 1 η₀ θ₀ g x₀ (s + 1)) - f xStar) ≤
        2 * detDeltaStep 1 η₀ θ₀ g x₀ (s + 1) * (1 + detDeltaRatio 1 η₀ θ₀ g x₀ (s + 1)) *
          (f (detDeltaPt 1 η₀ θ₀ g x₀ (s + 1)) - f xStar) := by
    have hcap' :
        2 * detDeltaStep 1 η₀ θ₀ g x₀ (s + 2) * detDeltaRatio 1 η₀ θ₀ g x₀ (s + 2) ≤
          2 * detDeltaStep 1 η₀ θ₀ g x₀ (s + 1) * (1 + detDeltaRatio 1 η₀ θ₀ g x₀ (s + 1)) := by
      linarith [hcap]
    exact mul_le_mul_of_nonneg_right hcap' hf_nonneg
  linarith [hbase, hmul]

end PerClientLyapunov

/-! ### Client-averaged and shared-iterate distributed Lyapunov (`eq:lyapunov`) -/

section DistributedLyapunov

variable {ι E : Type*}

/-- Server-averaged iterate `xBar t = m⁻¹ • ∑ i, x_t^i` for deterministic local iterates. -/
def detServerPt [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] (γ η₀ θ₀ : ℝ) (g : ι → E → E)
    (x₀ : E) (t : ℕ) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, detDeltaPt γ η₀ θ₀ (g i) x₀ t

/-- Definitional unfolding of `detServerPt`. -/
theorem detServerPt_def [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] (γ η₀ θ₀ : ℝ)
    (g : ι → E → E) (x₀ : E) (t : ℕ) :
    detServerPt γ η₀ θ₀ g x₀ t =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, detDeltaPt γ η₀ θ₀ (g i) x₀ t := by
  unfold detServerPt; rfl

/-- Evaluation of `detServerPt`. -/
@[simp, grind =]
theorem detServerPt_apply [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] (γ η₀ θ₀ : ℝ)
    (g : ι → E → E) (x₀ : E) (t : ℕ) :
    detServerPt γ η₀ θ₀ g x₀ t =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, detDeltaPt γ η₀ θ₀ (g i) x₀ t := by
  unfold detServerPt; rfl

private lemma avg_sum_three_eq {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (a i + (1 / 2 : ℝ) * b i + 2 * c i) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i +
        (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, b i +
        2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, c i := by
  have h2m : (Fintype.card ι : ℝ)⁻¹ * (1 / 2 : ℝ) = (2 * (Fintype.card ι : ℝ))⁻¹ := by
    field_simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, mul_add, ← mul_assoc, h2m]
  ring

variable [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma server_sub_sq_le_avg_sub_sq (v : ι → E) (xStar : E) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i - xStar‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖v i - xStar‖ ^ 2 := by
  have hcard0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff : (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, v i - xStar =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (v i - xStar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard0, one_smul]
  rw [hdiff]
  simpa using norm_avg_sq_le_avg_norm_sq (Finset.univ : Finset ι) (fun i ↦ v i - xStar)

/-- Client-averaged Lyapunov contraction without assuming client iterate synchronization. -/
theorem lyapunov_avg_perClient_le {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (s : ℕ) :
    let m : ℝ := Fintype.card ι
    let xBar := detServerPt 1 η₀ θ₀ g x₀
    ‖xBar (s + 2) - xStar‖ ^ 2 + (2 * m)⁻¹ * ∑ i : ι,
        ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2) - detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1)) *
          (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)) - f i xStar) ≤
      m⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) - xStar‖ ^ 2 + (2 * m)⁻¹ * ∑ i : ι,
        ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) - detDeltaPt 1 η₀ θ₀ (g i) x₀ s‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1) *
          (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ s) - f i xStar) := by
  dsimp only
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      ∑ i : ι, (‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2) - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2) -
            detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)‖ ^ 2 +
          2 * (detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
            (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1)) *
            (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)) - f i xStar))) ≤
        ∑ i : ι, (‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) -
            detDeltaPt 1 η₀ θ₀ (g i) x₀ s‖ ^ 2 +
          2 * (detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
            detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1) *
            (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ s) - f i xStar))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := lyapunov_perClient_le (hf_conv i) (hf_grad i) xStar x₀ hη₀ hθ₀ s
    linarith [hi]
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  rw [avg_sum_three_eq, avg_sum_three_eq] at havg
  have hxbar :
      ‖detServerPt 1 η₀ θ₀ g x₀ (s + 2) - xStar‖ ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2) - xStar‖ ^ 2 := by
    rw [detServerPt_apply]
    exact server_sub_sq_le_avg_sub_sq (fun i ↦ detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2)) xStar
  linarith [havg, hxbar]

/-- Shared-iterate distributed Lyapunov inequality, holding whenever all clients share the
iterate `x_t^i = xBar_t` at round `s + 1`. -/
theorem lyapunov_shared_iterate_le {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (s : ℕ)
    (h_sync : ∀ i : ι, detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) = detServerPt 1 η₀ θ₀ g x₀ (s + 1)) :
    let m : ℝ := Fintype.card ι
    ‖detServerPt 1 η₀ θ₀ g x₀ (s + 2) - xStar‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 2) -
          detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1)) *
          (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1)) - f i xStar) ≤
      ‖detServerPt 1 η₀ θ₀ g x₀ (s + 1) - xStar‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) -
          detDeltaPt 1 η₀ θ₀ (g i) x₀ s‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1) *
          (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ s) - f i xStar) := by
  dsimp only
  have hm0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (s + 1) - xStar‖ ^ 2 =
        ‖detServerPt 1 η₀ θ₀ g x₀ (s + 1) - xStar‖ ^ 2 := by
    simp_rw [h_sync, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  simpa only [hrhs] using
    lyapunov_avg_perClient_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ s

omit [Nonempty ι] in
/-- Single-client specialization (`m = 1`) of `lyapunov_shared_iterate_le`, where client
synchronization holds unconditionally. -/
theorem lyapunov_shared_iterate_le_of_unique [Unique ι] {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (s : ℕ) :
    let x := fun i ↦ detDeltaPt 1 η₀ θ₀ (g i) x₀
    let m : ℝ := Fintype.card ι
    ‖detServerPt 1 η₀ θ₀ g x₀ (s + 2) - xStar‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : ι, ‖x i (s + 2) - x i (s + 1)‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1)) * (f i (x i (s + 1)) - f i xStar) ≤
      ‖detServerPt 1 η₀ θ₀ g x₀ (s + 1) - xStar‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : ι, ‖x i (s + 1) - x i s‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, detDeltaStep 1 η₀ θ₀ (g i) x₀ (s + 1) *
          detDeltaRatio 1 η₀ θ₀ (g i) x₀ (s + 1) * (f i (x i s) - f i xStar) := by
  refine lyapunov_shared_iterate_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ s fun i ↦ ?_
  rw [detServerPt_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_smul,
    Finset.univ_unique, Finset.sum_singleton]
  exact congrArg (fun j ↦ detDeltaPt 1 η₀ θ₀ (g j) x₀ (s + 1)) (Subsingleton.elim i default)

end DistributedLyapunov

/-! ### Ergodic weights, telescoping, and Jensen inequality -/

section ErgodicTelescoping

/-- Ergodic weight `α_k = η_k * (1 + θ_k) - η_{k+1} * θ_{k+1}`. -/
def ergodicWeight (η θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  η k * (1 + θ k) - η (k + 1) * θ (k + 1)

/-- Definitional unfolding of `ergodicWeight`. -/
theorem ergodicWeight_def (η θ : ℕ → ℝ) (k : ℕ) :
    ergodicWeight η θ k = η k * (1 + θ k) - η (k + 1) * θ (k + 1) := by
  unfold ergodicWeight; rfl

/-- Evaluation of `ergodicWeight`. -/
@[simp, grind =]
theorem ergodicWeight_apply (η θ : ℕ → ℝ) (k : ℕ) :
    ergodicWeight η θ k = η k * (1 + θ k) - η (k + 1) * θ (k + 1) := by
  unfold ergodicWeight; rfl

/-- Nonnegativity of `ergodicWeight` for deterministic adaptive step sizes. -/
theorem ergodicWeight_nonneg {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {γ η₀ θ₀ : ℝ} (hγ : 0 < γ) (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) (k : ℕ) :
    0 ≤ ergodicWeight (detDeltaStep γ η₀ θ₀ g x₀) (detDeltaRatio γ η₀ θ₀ g x₀) k := by
  rw [ergodicWeight_apply]
  have hle := detDeltaStep_mul_ratio_le hγ hη₀ hθ₀ g x₀ k
  linarith

/-- Total ergodic weight `S_t = η_t * (1 + θ_t) + ∑ k ∈ Finset.Ico 1 t, α_k`. -/
def ergodicWeightSum (η θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k

/-- Definitional unfolding of `ergodicWeightSum`. -/
theorem ergodicWeightSum_def (η θ : ℕ → ℝ) (t : ℕ) :
    ergodicWeightSum η θ t = η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k := by
  unfold ergodicWeightSum; rfl

/-- Evaluation of `ergodicWeightSum`. -/
@[simp, grind =]
theorem ergodicWeightSum_apply (η θ : ℕ → ℝ) (t : ℕ) :
    ergodicWeightSum η θ t = η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k := by
  unfold ergodicWeightSum; rfl

/-- Exact telescoping identity `S_t = ∑ k ∈ Finset.Icc 1 t, η_k + η_1 * θ_1` for `1 ≤ t`. -/
theorem ergodicWeightSum_eq (η θ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ergodicWeightSum η θ t = ∑ k ∈ Finset.Icc 1 t, η k + η 1 * θ 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    simp [ergodicWeightSum_apply]
    ring
  | succ k hk ih =>
    rw [ergodicWeightSum_apply, Finset.sum_Ico_succ_top hk, ergodicWeight_apply]
    have hstep :
        η (k + 1) * (1 + θ (k + 1)) + (∑ j ∈ Finset.Ico 1 k, ergodicWeight η θ j +
            (η k * (1 + θ k) - η (k + 1) * θ (k + 1))) =
          η (k + 1) + ergodicWeightSum η θ k := by
      rw [ergodicWeightSum_apply]
      ring
    rw [hstep, ih]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring

/-- Strict positivity of `ergodicWeightSum` for `1 ≤ t` along deterministic iterates. -/
theorem ergodicWeightSum_pos {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {γ η₀ θ₀ : ℝ} (hγ : 0 < γ) (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀)
    (g : E → E) (x₀ : E) {t : ℕ} (ht : 1 ≤ t) :
    0 < ergodicWeightSum (detDeltaStep γ η₀ θ₀ g x₀) (detDeltaRatio γ η₀ θ₀ g x₀) t := by
  rw [ergodicWeightSum_eq _ _ ht]
  have hη_nonneg : ∀ k ∈ Finset.Icc 1 t, 0 ≤ detDeltaStep γ η₀ θ₀ g x₀ k := fun k _ ↦
    (detDeltaStep_nonneg hγ.le hη₀.le hθ₀ g x₀ k).1
  have hmem : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht, le_rfl⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 t, detDeltaStep γ η₀ θ₀ g x₀ k :=
    Finset.sum_pos' hη_nonneg ⟨t, hmem, detDeltaStep_pos hγ hη₀ hθ₀ g x₀ t⟩
  have hprod_nonneg : 0 ≤ detDeltaStep γ η₀ θ₀ g x₀ 1 * detDeltaRatio γ η₀ θ₀ g x₀ 1 :=
    mul_nonneg (detDeltaStep_pos hγ hη₀ hθ₀ g x₀ 1).le
      (detDeltaStep_nonneg hγ.le hη₀.le hθ₀ g x₀ 1).2
  linarith

/-- Ergodic averaged iterate
`x̃_t = S_t⁻¹ • ((η_t (1 + θ_t)) • x_t + ∑_{k=1}^{t-1} α_k • x_k)`. -/
def ergodicPt {E : Type*} [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (η θ : ℕ → ℝ) (t : ℕ) : E :=
  (ergodicWeightSum η θ t)⁻¹ •
    ((η t * (1 + θ t)) • x t + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k • x k)

/-- Definitional unfolding of `ergodicPt`. -/
theorem ergodicPt_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (η θ : ℕ → ℝ)
    (t : ℕ) :
    ergodicPt x η θ t = (ergodicWeightSum η θ t)⁻¹ •
      ((η t * (1 + θ t)) • x t + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k • x k) := by
  unfold ergodicPt; rfl

/-- Evaluation of `ergodicPt`. -/
@[simp, grind =]
theorem ergodicPt_apply {E : Type*} [AddCommMonoid E] [SMul ℝ E] (x : ℕ → E) (η θ : ℕ → ℝ)
    (t : ℕ) :
    ergodicPt x η θ t = (ergodicWeightSum η θ t)⁻¹ •
      ((η t * (1 + θ t)) • x t + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k • x k) := by
  unfold ergodicPt; rfl

section TelescopingAndJensen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Telescoped per-client Lyapunov inequality for `1 ≤ t`. -/
theorem telescoping_lyapunov_perClient_le {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) {t : ℕ} (ht : 1 ≤ t) :
    let x := detDeltaPt 1 η₀ θ₀ g x₀
    let η := detDeltaStep 1 η₀ θ₀ g x₀
    let θ := detDeltaRatio 1 η₀ θ₀ g x₀
    ‖x (t + 1) - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x (t + 1) - x t‖ ^ 2 +
        2 * (η t * (1 + θ t) * (f (x t) - f xStar) +
          ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * (f (x k) - f xStar)) ≤
      ‖x 1 - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖x 1 - x₀‖ ^ 2 +
        2 * η 1 * θ 1 * (f x₀ - f xStar) := by
  dsimp only
  induction t, ht using Nat.le_induction with
  | base =>
    have h0 := lyapunov_perClient_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ 0
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, detDeltaPt_zero] at h0 ⊢
    linarith
  | succ k hk ih =>
    have hstep := lyapunov_perClient_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ k
    rw [Finset.sum_Ico_succ_top hk, ergodicWeight_apply]
    linarith [ih, hstep]

/-- Telescoped multi-client averaged Lyapunov inequality for `1 ≤ t`. -/
theorem telescoping_lyapunov_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    (xStar x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) {t : ℕ} (ht : 1 ≤ t) :
    let m : ℝ := Fintype.card ι
    ‖detServerPt 1 η₀ θ₀ g x₀ (t + 1) - xStar‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1) -
          detDeltaPt 1 η₀ θ₀ (g i) x₀ t‖ ^ 2 +
        2 * m⁻¹ * ∑ i : ι, (detDeltaStep 1 η₀ θ₀ (g i) x₀ t *
            (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ t) *
            (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ t) - f i xStar) +
          ∑ k ∈ Finset.Ico 1 t,
            ergodicWeight (detDeltaStep 1 η₀ θ₀ (g i) x₀)
              (detDeltaRatio 1 η₀ θ₀ (g i) x₀) k *
              (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k) - f i xStar)) ≤
      m⁻¹ * ∑ i : ι, (‖detDeltaPt 1 η₀ θ₀ (g i) x₀ 1 - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ 1 - x₀‖ ^ 2 +
        2 * detDeltaStep 1 η₀ θ₀ (g i) x₀ 1 * detDeltaRatio 1 η₀ θ₀ (g i) x₀ 1 *
          (f i x₀ - f i xStar)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      ∑ i : ι, (‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1) - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1) -
            detDeltaPt 1 η₀ θ₀ (g i) x₀ t‖ ^ 2 +
          2 * (detDeltaStep 1 η₀ θ₀ (g i) x₀ t *
              (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ t) *
              (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ t) - f i xStar) +
            ∑ k ∈ Finset.Ico 1 t,
              ergodicWeight (detDeltaStep 1 η₀ θ₀ (g i) x₀)
                (detDeltaRatio 1 η₀ θ₀ (g i) x₀) k *
                (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k) - f i xStar))) ≤
        ∑ i : ι, (‖detDeltaPt 1 η₀ θ₀ (g i) x₀ 1 - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ 1 - x₀‖ ^ 2 +
          2 * detDeltaStep 1 η₀ θ₀ (g i) x₀ 1 * detDeltaRatio 1 η₀ θ₀ (g i) x₀ 1 *
            (f i x₀ - f i xStar)) :=
    Finset.sum_le_sum fun i _ ↦
      telescoping_lyapunov_perClient_le (hf_conv i) (hf_grad i) xStar x₀ hη₀ hθ₀ ht
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
  rw [avg_sum_three_eq] at havg
  have hxbar :
      ‖detServerPt 1 η₀ θ₀ g x₀ (t + 1) - xStar‖ ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1) - xStar‖ ^ 2 := by
    rw [detServerPt_apply]
    exact server_sub_sq_le_avg_sub_sq (fun i ↦ detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1)) xStar
  linarith [havg, hxbar]

/-- Jensen's inequality for the ergodic iterate `ergodicPt`. -/
theorem convex_ergodic_jensen_le {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x : ℕ → E) (η θ : ℕ → ℝ) (xStar : E) {t : ℕ}
    (hηt : 0 ≤ η t * (1 + θ t))
    (hα : ∀ k ∈ Finset.Ico 1 t, 0 ≤ ergodicWeight η θ k)
    (hS : 0 < ergodicWeightSum η θ t) :
    ergodicWeightSum η θ t * (f (ergodicPt x η θ t) - f xStar) ≤
      η t * (1 + θ t) * (f (x t) - f xStar) +
        ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * (f (x k) - f xStar) := by
  set S := ergodicWeightSum η θ t
  let v : ℝ := (η t * (1 + θ t)) / S
  let w : ℕ → ℝ := fun k ↦ ergodicWeight η θ k / S
  have hpt : ergodicPt x η θ t = v • x t + ∑ k ∈ Finset.Ico 1 t, w k • x k := by
    rw [ergodicPt_apply, smul_add, Finset.smul_sum]
    congr 1
    · rw [smul_smul]; congr 1; simp only [v, S, div_eq_inv_mul]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; congr 1; simp only [w, S, div_eq_inv_mul]
  have hw_nonneg : ∀ k ∈ Finset.Ico 1 t, 0 ≤ w k := fun k hk ↦
    div_nonneg (hα k hk) hS.le
  have hv_nonneg : 0 ≤ v := div_nonneg hηt hS.le
  have hsum_one : v + ∑ k ∈ Finset.Ico 1 t, w k = 1 := by
    simp only [v, w, ← Finset.sum_div, ← add_div]
    have hS_eq : η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k = S :=
      (ergodicWeightSum_apply η θ t).symm
    rw [hS_eq, div_self hS.ne']
  have hjensen := hf.map_add_sum_le (p := x) (q := x t) hw_nonneg hsum_one
    (fun _ _ ↦ Set.mem_univ _) hv_nonneg (Set.mem_univ _)
  rw [← hpt] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hS.le
  simp only [smul_eq_mul, mul_add, Finset.mul_sum] at hmul
  have hcancel1 : S * (v * f (x t)) = η t * (1 + θ t) * f (x t) := by
    dsimp only [v]; field_simp [hS.ne']
  have hcancel2 : ∑ k ∈ Finset.Ico 1 t, S * (w k * f (x k)) =
      ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * f (x k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [w]; field_simp [hS.ne']
  rw [hcancel1, hcancel2] at hmul
  have hS_sub : S * f xStar =
      η t * (1 + θ t) * f xStar + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * f xStar := by
    have hS_eq : S = η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k :=
      ergodicWeightSum_apply η θ t
    calc
      S * f xStar = (η t * (1 + θ t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k) * f xStar := by
          rw [hS_eq]
      _ = η t * (1 + θ t) * f xStar +
            (∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k) * f xStar := add_mul _ _ _
      _ = η t * (1 + θ t) * f xStar +
            ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * f xStar := by rw [Finset.sum_mul]
  have hrhs_eq :
      η t * (1 + θ t) * (f (x t) - f xStar) +
          ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * (f (x k) - f xStar) =
        η t * (1 + θ t) * f (x t) + ∑ k ∈ Finset.Ico 1 t, ergodicWeight η θ k * f (x k) -
          S * f xStar := by
    rw [hS_sub]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hrhs_eq, mul_sub]
  linarith

end TelescopingAndJensen

end ErgodicTelescoping

/-! ### Boundedness, compact Lipschitz extraction, and convex convergence -/

section ConvergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial per-client Lyapunov constant
`‖x_1 - xStar‖^2 + (1/2)‖x_1 - x₀‖^2 + 2 η_1 θ_1 (f x₀ - f xStar)`. -/
def perClientLyapunovInit (f : E → ℝ) (g : E → E) (x₀ xStar : E) (η₀ θ₀ : ℝ) : ℝ :=
  ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - xStar‖ ^ 2 +
    (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - x₀‖ ^ 2 +
    2 * detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 * (f x₀ - f xStar)

/-- Definitional unfolding of `perClientLyapunovInit`. -/
theorem perClientLyapunovInit_def (f : E → ℝ) (g : E → E) (x₀ xStar : E) (η₀ θ₀ : ℝ) :
    perClientLyapunovInit f g x₀ xStar η₀ θ₀ =
      ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - x₀‖ ^ 2 +
        2 * detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 * (f x₀ - f xStar) := by
  unfold perClientLyapunovInit; rfl

/-- Evaluation of `perClientLyapunovInit`. -/
@[simp, grind =]
theorem perClientLyapunovInit_apply (f : E → ℝ) (g : E → E) (x₀ xStar : E) (η₀ θ₀ : ℝ) :
    perClientLyapunovInit f g x₀ xStar η₀ θ₀ =
      ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - x₀‖ ^ 2 +
        2 * detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 * (f x₀ - f xStar) := by
  unfold perClientLyapunovInit; rfl

/-- All deterministic iterates `k ≥ 1` stay within `√(perClientLyapunovInit ...)` of `xStar`. -/
theorem detDeltaPt_norm_sub_le_of_lyapunov {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖detDeltaPt 1 η₀ θ₀ g x₀ k - xStar‖ ≤
      Real.sqrt (perClientLyapunovInit f g x₀ xStar η₀ θ₀) := by
  have hsq :
      ‖detDeltaPt 1 η₀ θ₀ g x₀ k - xStar‖ ^ 2 ≤ perClientLyapunovInit f g x₀ xStar η₀ θ₀ := by
    rw [perClientLyapunovInit_apply]
    rcases hk.eq_or_lt with rfl | hk_gt
    · have hf0 : 0 ≤ f x₀ - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ x₀))
      have hη1 : 0 ≤ detDeltaStep 1 η₀ θ₀ g x₀ 1 :=
        (detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ g x₀ 1).1
      have hθ1 : 0 ≤ detDeltaRatio 1 η₀ θ₀ g x₀ 1 :=
        (detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ g x₀ 1).2
      have hnonneg1 : 0 ≤ (1 / 2 : ℝ) * ‖detDeltaPt 1 η₀ θ₀ g x₀ 1 - x₀‖ ^ 2 := by positivity
      have hnonneg2 : 0 ≤ 2 * detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 *
          (f x₀ - f xStar) := by positivity
      linarith
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have ht : 1 ≤ t := by omega
      have htele := telescoping_lyapunov_perClient_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ ht
      have hf_nonneg : ∀ y : E, 0 ≤ f y - f xStar := fun y ↦
        sub_nonneg.mpr (hmin (Set.mem_univ y))
      have hηt : 0 ≤ detDeltaStep 1 η₀ θ₀ g x₀ t :=
        (detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ g x₀ t).1
      have hθt : 0 ≤ detDeltaRatio 1 η₀ θ₀ g x₀ t :=
        (detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ g x₀ t).2
      have hterm1 : 0 ≤ detDeltaStep 1 η₀ θ₀ g x₀ t * (1 + detDeltaRatio 1 η₀ θ₀ g x₀ t) *
          (f (detDeltaPt 1 η₀ θ₀ g x₀ t) - f xStar) :=
        mul_nonneg (mul_nonneg hηt (by linarith)) (hf_nonneg _)
      have hterm2 : 0 ≤ ∑ j ∈ Finset.Ico 1 t,
          ergodicWeight (detDeltaStep 1 η₀ θ₀ g x₀) (detDeltaRatio 1 η₀ θ₀ g x₀) j *
            (f (detDeltaPt 1 η₀ θ₀ g x₀ j) - f xStar) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (ergodicWeight_nonneg zero_lt_one hη₀ hθ₀ g x₀ j) (hf_nonneg _)
      have hnorm2 : 0 ≤ (1 / 2 : ℝ) *
          ‖detDeltaPt 1 η₀ θ₀ g x₀ (t + 1) - detDeltaPt 1 η₀ θ₀ g x₀ t‖ ^ 2 := by positivity
      linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Every deterministic iterate `k : ℕ` belongs to `closedBall xStar (max ‖x₀ - xStar‖ √D)`. -/
theorem detDeltaPt_mem_closedBall_of_lyapunov {f : E → ℝ} {g : E → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_grad : ∀ y : E, HasFDerivAt f (innerSL ℝ (g y)) y)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar)
    (x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (k : ℕ) :
    detDeltaPt 1 η₀ θ₀ g x₀ k ∈
      Metric.closedBall xStar
        (max ‖x₀ - xStar‖ (Real.sqrt (perClientLyapunovInit f g x₀ xStar η₀ θ₀))) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [detDeltaPt_zero]
    exact le_max_left _ _
  · exact (detDeltaPt_norm_sub_le_of_lyapunov hf_conv hf_grad hmin x₀ hη₀ hθ₀ hk).trans
      (le_max_right _ _)

omit [InnerProductSpace ℝ E] in
/-- In a proper normed group, locally Lipschitz client gradients yield a uniform positive
Lipschitz constant on any closed ball `Metric.closedBall xStar R`. -/
theorem exists_uniform_lipschitz_on_closedBall [ProperSpace E]
    {ι : Type*} [Finite ι] [Nonempty ι] {g : ι → E → E}
    (hlip : ∀ i : ι, LocallyLipschitz (g i)) (xStar : E) (R : ℝ) :
    ∃ Lhat : ℝ, 0 < Lhat ∧ ∀ i : ι, ∀ x ∈ Metric.closedBall xStar R,
      ∀ y ∈ Metric.closedBall xStar R, ‖g i x - g i y‖ ≤ Lhat * ‖x - y‖ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hK : IsCompact (Metric.closedBall xStar R) := isCompact_closedBall xStar R
  have hL_each : ∀ i : ι, ∃ L : NNReal, LipschitzOnWith L (g i) (Metric.closedBall xStar R) :=
    fun i ↦ (hlip i).locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  choose L hL using hL_each
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ (L i : ℝ))
  refine ⟨max Lmax 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i x hx y hy ↦ ?_⟩
  have hdist : ‖g i x - g i y‖ ≤ (L i : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using (hL i).dist_le_mul x hx y hy
  have hle : (L i : ℝ) ≤ max Lmax 1 :=
    (Finset.le_sup' (fun j : ι ↦ (L j : ℝ)) (Finset.mem_univ i)).trans (le_max_left _ _)
  exact hdist.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Lower bound on `ergodicWeightSum` when `1 / (2 * L_eff) ≤ η k`. -/
theorem ergodicWeightSum_ge_of_lipschitz {g : E → E} (x₀ : E) {η₀ θ₀ Lhat : ℝ}
    (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (hLhat : 0 < Lhat)
    (hlip : ∀ k : ℕ, ‖g (detDeltaPt 1 η₀ θ₀ g x₀ (k + 1)) - g (detDeltaPt 1 η₀ θ₀ g x₀ k)‖ ≤
      Lhat * ‖detDeltaPt 1 η₀ θ₀ g x₀ (k + 1) - detDeltaPt 1 η₀ θ₀ g x₀ k‖)
    {t : ℕ} (ht : 1 ≤ t) :
    let L_eff := max Lhat (1 / (2 * η₀))
    (2 * L_eff * η₀ * t + 1) / (4 * L_eff ^ 2 * η₀) ≤
      ergodicWeightSum (detDeltaStep 1 η₀ θ₀ g x₀) (detDeltaRatio 1 η₀ θ₀ g x₀) t := by
  dsimp only
  set L_eff := max Lhat (1 / (2 * η₀))
  have hLeff_pos : 0 < L_eff := lt_of_lt_of_le hLhat (le_max_left _ _)
  have hstep_min : ∀ k : ℕ, 1 / (2 * L_eff) ≤ detDeltaStep 1 η₀ θ₀ g x₀ k := fun k ↦ by
    have hmin_eq : min η₀ (1 / (2 * Lhat)) = 1 / (2 * L_eff) := by
      rcases le_total Lhat (1 / (2 * η₀)) with h | h
      · have hmax : L_eff = 1 / (2 * η₀) := max_eq_right h
        have hle_min : η₀ ≤ 1 / (2 * Lhat) := by
          rw [le_div_iff₀ (mul_pos two_pos hLhat)]
          have hmul := mul_le_mul_of_nonneg_right h (mul_pos two_pos hη₀).le
          have h1 : 1 / (2 * η₀) * (2 * η₀) = 1 := by field_simp [hη₀.ne']
          linarith [hmul, h1]
        rw [min_eq_left hle_min, hmax]
        field_simp [hη₀.ne']
      · have hmax : L_eff = Lhat := max_eq_left h
        have hle_min : 1 / (2 * Lhat) ≤ η₀ := by
          rw [div_le_iff₀ (mul_pos two_pos hLhat)]
          have hmul := mul_le_mul_of_nonneg_right h (mul_pos two_pos hη₀).le
          have h1 : 1 / (2 * η₀) * (2 * η₀) = 1 := by field_simp [hη₀.ne']
          linarith [hmul, h1]
        rw [min_eq_right hle_min, hmax]
    rw [← hmin_eq]
    exact min_div_le_detDeltaStep_of_lipschitz zero_le_one hη₀.le hθ₀ hLhat g x₀
      (k := k) (fun j _ ↦ hlip j)
  rw [ergodicWeightSum_eq _ _ ht]
  have hsum_ge : (t : ℝ) / (2 * L_eff) ≤
      ∑ k ∈ Finset.Icc 1 t, detDeltaStep 1 η₀ θ₀ g x₀ k := by
    calc
      (t : ℝ) / (2 * L_eff) = ∑ _k ∈ Finset.Icc 1 t, (1 / (2 * L_eff)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((t + 1 - 1 : ℕ) : ℝ) = (t : ℝ) := by simp
          rw [hcard, mul_one_div]
      _ ≤ ∑ k ∈ Finset.Icc 1 t, detDeltaStep 1 η₀ θ₀ g x₀ k :=
          Finset.sum_le_sum fun k _ ↦ hstep_min k
  have hη1_θ1 : detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 =
      (detDeltaStep 1 η₀ θ₀ g x₀ 1) ^ 2 / η₀ := by
    rw [detDeltaRatio_succ, detDeltaStep_zero]
    split_ifs with h0
    · exact absurd h0 hη₀.ne'
    · ring
  have hterm_ge : 1 / (4 * L_eff ^ 2 * η₀) ≤
      detDeltaStep 1 η₀ θ₀ g x₀ 1 * detDeltaRatio 1 η₀ θ₀ g x₀ 1 := by
    rw [hη1_θ1]
    have hsq : (1 / (2 * L_eff)) ^ 2 ≤ (detDeltaStep 1 η₀ θ₀ g x₀ 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hstep_min 1) 2
    have hdiv := div_le_div_of_nonneg_right hsq hη₀.le
    calc
      1 / (4 * L_eff ^ 2 * η₀) = (1 / (2 * L_eff)) ^ 2 / η₀ := by
          field_simp [hLeff_pos.ne', hη₀.ne']
          ring
      _ ≤ (detDeltaStep 1 η₀ θ₀ g x₀ 1) ^ 2 / η₀ := hdiv
  have halg : (2 * L_eff * η₀ * t + 1) / (4 * L_eff ^ 2 * η₀) =
      (t : ℝ) / (2 * L_eff) + 1 / (4 * L_eff ^ 2 * η₀) := by
    field_simp [hLeff_pos.ne', hη₀.ne']
    ring
  rw [halg]
  exact add_le_add hsum_ge hterm_ge

/-- Core parameterized `O(1/t)` convex convergence rate given any uniform positive Lipschitz
constant `Lhat` along all client iterate pairs. -/
theorem convex_convergence_of_lipschitz {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar)
    (x₀ : E) {η₀ θ₀ Lhat : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (hLhat : 0 < Lhat)
    (hlip : ∀ i : ι, ∀ k : ℕ,
      ‖g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1)) - g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k)‖ ≤
        Lhat * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1) - detDeltaPt 1 η₀ θ₀ (g i) x₀ k‖)
    {t : ℕ} (ht : 1 ≤ t) :
    let m : ℝ := Fintype.card ι
    let D : ℝ := m⁻¹ * ∑ i : ι, perClientLyapunovInit (f i) (g i) x₀ xStar η₀ θ₀
    let L_eff : ℝ := max Lhat (1 / (2 * η₀))
    m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
        (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar) ≤
      2 * D * L_eff ^ 2 * η₀ / (2 * L_eff * η₀ * t + 1) := by
  dsimp only
  set m : ℝ := (Fintype.card ι : ℝ)
  set D : ℝ := m⁻¹ * ∑ i : ι, perClientLyapunovInit (f i) (g i) x₀ xStar η₀ θ₀
  set L_eff : ℝ := max Lhat (1 / (2 * η₀))
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hLeff_pos : 0 < L_eff := lt_of_lt_of_le hLhat (le_max_left _ _)
  have hclient : ∀ i : ι,
      (2 * L_eff * η₀ * t + 1) / (4 * L_eff ^ 2 * η₀) *
          (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
            (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar) ≤
        detDeltaStep 1 η₀ θ₀ (g i) x₀ t * (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ t) *
            (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ t) - f i xStar) +
          ∑ k ∈ Finset.Ico 1 t,
            ergodicWeight (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) k *
              (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k) - f i xStar) := fun i ↦ by
    have hS_ge := ergodicWeightSum_ge_of_lipschitz x₀ hη₀ hθ₀ hLhat (hlip i) ht
    have hf_nonneg : 0 ≤ f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
        (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar :=
      sub_nonneg.mpr (hmin i (Set.mem_univ _))
    have hmul := mul_le_mul_of_nonneg_right hS_ge hf_nonneg
    have hηt_nonneg : 0 ≤ detDeltaStep 1 η₀ θ₀ (g i) x₀ t *
        (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ t) := by
      have hnn := detDeltaStep_nonneg zero_le_one hη₀.le hθ₀ (g i) x₀ t
      exact mul_nonneg hnn.1 (by linarith [hnn.2])
    have hjensen := convex_ergodic_jensen_le (hf_conv i)
      (detDeltaPt 1 η₀ θ₀ (g i) x₀) (detDeltaStep 1 η₀ θ₀ (g i) x₀)
      (detDeltaRatio 1 η₀ θ₀ (g i) x₀) xStar hηt_nonneg
      (fun k _ ↦ ergodicWeight_nonneg zero_lt_one hη₀ hθ₀ (g i) x₀ k)
      (ergodicWeightSum_pos zero_lt_one hη₀ hθ₀ (g i) x₀ ht)
    exact hmul.trans hjensen
  have hsum_client := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ hclient i
  rw [← Finset.mul_sum] at hsum_client
  have htele := telescoping_lyapunov_avg_le hf_conv hf_grad xStar x₀ hη₀ hθ₀ ht
  have hnorm_bar_nonneg : 0 ≤ ‖detServerPt 1 η₀ θ₀ g x₀ (t + 1) - xStar‖ ^ 2 := sq_nonneg _
  have hnorm_step_nonneg : 0 ≤ (2 * m)⁻¹ * ∑ i : ι,
      ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (t + 1) - detDeltaPt 1 η₀ θ₀ (g i) x₀ t‖ ^ 2 := by
    positivity
  have htele_sum :
      2 * m⁻¹ * ∑ i : ι, (detDeltaStep 1 η₀ θ₀ (g i) x₀ t *
          (1 + detDeltaRatio 1 η₀ θ₀ (g i) x₀ t) *
          (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ t) - f i xStar) +
          ∑ k ∈ Finset.Ico 1 t,
            ergodicWeight (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) k *
              (f i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k) - f i xStar)) ≤ D := by
    simpa only [D, perClientLyapunovInit_apply] using
      (le_add_of_nonneg_left (add_nonneg hnorm_bar_nonneg hnorm_step_nonneg)).trans htele
  have hcombined :
      ((2 * L_eff * η₀ * t + 1) / (2 * L_eff ^ 2 * η₀)) *
        (m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
          (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar)) ≤
        D := by
    have hmul := (mul_le_mul_of_nonneg_left hsum_client (by positivity : 0 ≤ 2 * m⁻¹)).trans
      htele_sum
    have hrew :
        2 * m⁻¹ * ((2 * L_eff * η₀ * t + 1) / (4 * L_eff ^ 2 * η₀) *
            ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
              (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) -
              f i xStar)) =
          ((2 * L_eff * η₀ * t + 1) / (2 * L_eff ^ 2 * η₀)) *
            (m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
              (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) -
              f i xStar)) := by
      field_simp [hLeff_pos.ne', hη₀.ne', hm_pos.ne']
      ring
    rwa [← hrew]
  have hden_pos : 0 < (2 * L_eff * η₀ * t + 1) / (2 * L_eff ^ 2 * η₀) := by positivity
  calc
    m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
        (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar)
      ≤ D / ((2 * L_eff * η₀ * t + 1) / (2 * L_eff ^ 2 * η₀)) :=
        (le_div_iff₀' hden_pos).mpr hcombined
    _ = 2 * D * L_eff ^ 2 * η₀ / (2 * L_eff * η₀ * t + 1) := by
        field_simp [hLeff_pos.ne', hη₀.ne']

/-- General convex `O(1/t)` convergence theorem in proper spaces (`ℝ^d`) for all `η₀ > 0` and
`θ₀ ≥ 0`, with effective smoothness `L_eff = max Lhat (1 / (2 * η₀))`. -/
theorem convex_convergence_general [ProperSpace E] {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    (hlip : ∀ i : ι, LocallyLipschitz (g i))
    {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar)
    (x₀ : E) {η₀ θ₀ : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) :
    ∃ Lhat : ℝ, 0 < Lhat ∧ ∀ {t : ℕ}, 1 ≤ t →
      let m : ℝ := Fintype.card ι
      let D : ℝ := m⁻¹ * ∑ i : ι, perClientLyapunovInit (f i) (g i) x₀ xStar η₀ θ₀
      let L_eff : ℝ := max Lhat (1 / (2 * η₀))
      m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
          (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar) ≤
        2 * D * L_eff ^ 2 * η₀ / (2 * L_eff * η₀ * t + 1) := by
  let rad : ι → ℝ := fun i ↦
    max ‖x₀ - xStar‖ (Real.sqrt (perClientLyapunovInit (f i) (g i) x₀ xStar η₀ θ₀))
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty rad
  obtain ⟨Lhat, hLhat, hLball⟩ := exists_uniform_lipschitz_on_closedBall hlip xStar R
  refine ⟨Lhat, hLhat, fun {t} ht ↦ ?_⟩
  refine convex_convergence_of_lipschitz hf_conv hf_grad hmin x₀ hη₀ hθ₀ hLhat (fun i k ↦ ?_) ht
  have hmem : ∀ j : ℕ, detDeltaPt 1 η₀ θ₀ (g i) x₀ j ∈ Metric.closedBall xStar R := fun j ↦ by
    have hmem_i :=
      detDeltaPt_mem_closedBall_of_lyapunov (hf_conv i) (hf_grad i) (hmin i) x₀ hη₀ hθ₀ j
    have hle : rad i ≤ R := Finset.le_sup' rad (Finset.mem_univ i)
    exact Metric.closedBall_subset_closedBall hle hmem_i
  exact hLball i _ (hmem (k + 1)) _ (hmem k)

/-- Exact-rate `O(1/t)` ergodic convergence theorem whenever `1 / (2 * Lhat) ≤ η₀`. -/
theorem convex_convergence_large_init {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar)
    (x₀ : E) {η₀ θ₀ Lhat : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (hLhat : 0 < Lhat)
    (hηL : 1 / (2 * Lhat) ≤ η₀)
    (hlip : ∀ i : ι, ∀ k : ℕ,
      ‖g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1)) - g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k)‖ ≤
        Lhat * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1) - detDeltaPt 1 η₀ θ₀ (g i) x₀ k‖)
    {t : ℕ} (ht : 1 ≤ t) :
    let m : ℝ := Fintype.card ι
    let D : ℝ := m⁻¹ * ∑ i : ι, perClientLyapunovInit (f i) (g i) x₀ xStar η₀ θ₀
    m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i) x₀)
        (detDeltaStep 1 η₀ θ₀ (g i) x₀) (detDeltaRatio 1 η₀ θ₀ (g i) x₀) t) - f i xStar) ≤
      2 * D * Lhat ^ 2 * η₀ / (2 * Lhat * η₀ * t + 1) := by
  have hLeff : max Lhat (1 / (2 * η₀)) = Lhat := by
    refine max_eq_left ?_
    rw [div_le_iff₀ (mul_pos two_pos hη₀)]
    have hmul := mul_le_mul_of_nonneg_right hηL (mul_pos two_pos hLhat).le
    have h1 : 1 / (2 * Lhat) * (2 * Lhat) = 1 := by field_simp [hLhat.ne']
    linarith [hmul, h1]
  simpa only [hLeff] using
    convex_convergence_of_lipschitz hf_conv hf_grad hmin x₀ hη₀ hθ₀ hLhat hlip ht

/-- Specialization of `convex_convergence_large_init` to unit initial step size `η₀ = 1`
satisfying `1 / (2 * Lhat) ≤ 1`. -/
theorem convex_convergence_unit_init {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar)
    (x₀ : E) {θ₀ Lhat : ℝ} (hθ₀ : 0 ≤ θ₀) (hLhat : 0 < Lhat)
    (hηL : 1 / (2 * Lhat) ≤ 1)
    (hlip : ∀ i : ι, ∀ k : ℕ,
      ‖g i (detDeltaPt 1 1 θ₀ (g i) x₀ (k + 1)) - g i (detDeltaPt 1 1 θ₀ (g i) x₀ k)‖ ≤
        Lhat * ‖detDeltaPt 1 1 θ₀ (g i) x₀ (k + 1) - detDeltaPt 1 1 θ₀ (g i) x₀ k‖)
    {t : ℕ} (ht : 1 ≤ t) :
    let m : ℝ := Fintype.card ι
    let D : ℝ := m⁻¹ * ∑ i : ι, perClientLyapunovInit (f i) (g i) x₀ xStar 1 θ₀
    m⁻¹ * ∑ i : ι, (f i (ergodicPt (detDeltaPt 1 1 θ₀ (g i) x₀)
        (detDeltaStep 1 1 θ₀ (g i) x₀) (detDeltaRatio 1 1 θ₀ (g i) x₀) t) - f i xStar) ≤
      2 * D * Lhat ^ 2 / (2 * Lhat * t + 1) := by
  simpa only [mul_one] using
    convex_convergence_large_init hf_conv hf_grad hmin x₀ one_pos hθ₀ hLhat hηL hlip ht

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Common client minimizer `xStar` is also a global minimizer of `avgObj f`. -/
theorem isMinOn_avgObj_of_forall {ι : Type*} [Fintype ι]
    {f : ι → E → ℝ} {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar) :
    IsMinOn (avgObj f) Set.univ xStar := fun x _ ↦ by
  simp only [avgObj_apply]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hmin i (Set.mem_univ x))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Single-client specialization (`m = 1`) giving convergence directly in `avgObj f`. -/
theorem avgObj_ergodic_le_of_unique {ι : Type*} [Fintype ι] [Unique ι]
    {f : ι → E → ℝ} {g : ι → E → E}
    (hf_conv : ∀ i : ι, ConvexOn ℝ Set.univ (f i))
    (hf_grad : ∀ i : ι, ∀ y : E, HasFDerivAt (f i) (innerSL ℝ (g i y)) y)
    {xStar : E} (hmin : ∀ i : ι, IsMinOn (f i) Set.univ xStar)
    (x₀ : E) {η₀ θ₀ Lhat : ℝ} (hη₀ : 0 < η₀) (hθ₀ : 0 ≤ θ₀) (hLhat : 0 < Lhat)
    (hηL : 1 / (2 * Lhat) ≤ η₀)
    (hlip : ∀ i : ι, ∀ k : ℕ,
      ‖g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1)) - g i (detDeltaPt 1 η₀ θ₀ (g i) x₀ k)‖ ≤
        Lhat * ‖detDeltaPt 1 η₀ θ₀ (g i) x₀ (k + 1) - detDeltaPt 1 η₀ θ₀ (g i) x₀ k‖)
    {t : ℕ} (ht : 1 ≤ t) :
    let i₀ : ι := default
    let D : ℝ := perClientLyapunovInit (f i₀) (g i₀) x₀ xStar η₀ θ₀
    avgObj f (ergodicPt (detDeltaPt 1 η₀ θ₀ (g i₀) x₀)
        (detDeltaStep 1 η₀ θ₀ (g i₀) x₀) (detDeltaRatio 1 η₀ θ₀ (g i₀) x₀) t) -
        avgObj f xStar ≤
      2 * D * Lhat ^ 2 * η₀ / (2 * Lhat * η₀ * t + 1) := by
  have hres := convex_convergence_large_init hf_conv hf_grad hmin x₀ hη₀ hθ₀ hLhat hηL hlip ht
  simpa only [avgObj_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton] using hres

end ConvergenceTheorem

/-! ### Joint intended-domain non-vacuity witness -/

section NonvacuityWitness

private lemma convexOn_const_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * (c * x ^ 2) + b * (c * y ^ 2) - c * (a * x + b * y) ^ 2 =
      c * a * b * (x - y) ^ 2 := by
    calc
      a * (c * x ^ 2) + b * (c * y ^ 2) - c * (a * x + b * y) ^ 2
        = a * 1 * (c * x ^ 2) + b * 1 * (c * y ^ 2) - c * (a * x + b * y) ^ 2 := by ring
      _ = a * (a + b) * (c * x ^ 2) + b * (a + b) * (c * y ^ 2) -
            c * (a * x + b * y) ^ 2 := by rw [← hab]
      _ = c * a * b * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ c * a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma hasFDerivAt_const_mul_sq (c y : ℝ) :
    HasFDerivAt (fun x : ℝ ↦ c * x ^ 2) (innerSL ℝ (2 * c * y)) y := by
  have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt y
  simp only [id_eq] at hhalf
  have hsmul := hhalf.const_mul (2 * c)
  have hfun : (fun x : ℝ ↦ (2 * c) * (‖x‖ ^ 2 / 2)) = fun x : ℝ ↦ c * x ^ 2 := by
    ext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hmap : (2 * c) • innerSL ℝ y = innerSL ℝ (2 * c * y) := by
    rw [← map_smul, smul_eq_mul]
  rwa [hfun, hmap] at hsmul

/-- Joint non-vacuity witness on `ℝ` with `m = 2` heterogeneous convex quadratics
`f₀(x) = x^2` and `f₁(x) = 4 x^2`, common minimizer `xStar = 0`, `x₀ = 3`, `η₀ = 1`, `θ₀ = 1`:
all hypotheses of `convex_convergence_general`, `convex_convergence_large_init`, and
`convex_convergence_unit_init` hold simultaneously. -/
theorem convex_repaired_nonvacuity_witness :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then x ^ 2 else 4 * x ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then 2 * x else 8 * x
    f 0 1 ≠ f 1 1 ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      (∀ i : Fin 2, ∀ y : ℝ, HasFDerivAt (f i) (innerSL ℝ (g i y)) y) ∧
      (∀ i : Fin 2, LocallyLipschitz (g i)) ∧
      (∀ i : Fin 2, IsMinOn (f i) Set.univ (0 : ℝ)) ∧
      ((1 : ℝ) / (2 * 8) ≤ 1) ∧
      (∃ Lhat : ℝ, 0 < Lhat ∧ ∀ {t : ℕ}, 1 ≤ t →
        let D : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2, perClientLyapunovInit (f i) (g i) 3 0 1 1
        let L_eff : ℝ := max Lhat (1 / (2 * (1 : ℝ)))
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, (f i (ergodicPt (detDeltaPt 1 1 1 (g i) (3 : ℝ))
            (detDeltaStep 1 1 1 (g i) 3) (detDeltaRatio 1 1 1 (g i) 3) t) - f i 0) ≤
          2 * D * L_eff ^ 2 * 1 / (2 * L_eff * 1 * t + 1)) ∧
      (∀ {t : ℕ}, 1 ≤ t →
        let D : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2, perClientLyapunovInit (f i) (g i) 3 0 1 1
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, (f i (ergodicPt (detDeltaPt 1 1 1 (g i) (3 : ℝ))
            (detDeltaStep 1 1 1 (g i) 3) (detDeltaRatio 1 1 1 (g i) 3) t) - f i 0) ≤
          2 * D * 8 ^ 2 / (2 * 8 * t + 1)) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then x ^ 2 else 4 * x ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i.val = 0 then 2 * x else 8 * x
  have hf0 : f 0 = fun x : ℝ ↦ 1 * x ^ 2 := by ext x; simp [f]
  have hf1 : f 1 = fun x : ℝ ↦ 4 * x ^ 2 := by ext x; simp [f]
  have hg0 : g 0 = fun x : ℝ ↦ 2 * x := by ext x; simp [g]
  have hg1 : g 1 = fun x : ℝ ↦ 8 * x := by ext x; simp [g]
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := Fin.forall_fin_two.mpr
    ⟨by rw [hf0]; exact convexOn_const_mul_sq zero_le_one,
     by rw [hf1]; exact convexOn_const_mul_sq (by norm_num)⟩
  have hgrad : ∀ i : Fin 2, ∀ y : ℝ, HasFDerivAt (f i) (innerSL ℝ (g i y)) y :=
    Fin.forall_fin_two.mpr
      ⟨fun y ↦ by rw [hf0, hg0]; simpa using hasFDerivAt_const_mul_sq 1 y,
       fun y ↦ by rw [hf1, hg1]; convert hasFDerivAt_const_mul_sq 4 y using 2; ring⟩
  have hlip : ∀ i : Fin 2, LocallyLipschitz (g i) := Fin.forall_fin_two.mpr
    ⟨(LipschitzWith.of_dist_le_mul (K := 8) fun x y ↦ by
        rw [hg0]
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
          NNReal.coe_ofNat]
        linarith [abs_nonneg (x - y)]).locallyLipschitz,
     (LipschitzWith.of_dist_le_mul (K := 8) fun x y ↦ by
        rw [hg1]
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          NNReal.coe_ofNat]
        exact le_rfl).locallyLipschitz⟩
  have hmin : ∀ i : Fin 2, IsMinOn (f i) Set.univ (0 : ℝ) := Fin.forall_fin_two.mpr
    ⟨fun x _ ↦ by change f 0 0 ≤ f 0 x; rw [hf0]; linarith [sq_nonneg x],
     fun x _ ↦ by change f 1 0 ≤ f 1 x; rw [hf1]; linarith [sq_nonneg x]⟩
  have hlip_traj : ∀ i : Fin 2, ∀ k : ℕ,
      ‖g i (detDeltaPt 1 1 1 (g i) 3 (k + 1)) - g i (detDeltaPt 1 1 1 (g i) 3 k)‖ ≤
        8 * ‖detDeltaPt 1 1 1 (g i) 3 (k + 1) - detDeltaPt 1 1 1 (g i) 3 k‖ :=
    Fin.forall_fin_two.mpr
      ⟨fun k ↦ by
        rw [hg0]
        simp only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg (detDeltaPt 1 1 1 (fun x : ℝ ↦ 2 * x) 3 (k + 1) -
          detDeltaPt 1 1 1 (fun x : ℝ ↦ 2 * x) 3 k)],
       fun k ↦ by
        rw [hg1]
        simp only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        exact le_rfl⟩
  refine ⟨by norm_num [f], hconv, hgrad, hlip, hmin, by norm_num, ?_, fun {t} ht ↦ ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      convex_convergence_general hconv hgrad hlip hmin (3 : ℝ) one_pos zero_le_one
  · have hres := convex_convergence_unit_init hconv hgrad hmin (3 : ℝ) zero_le_one
      (by norm_num : (0 : ℝ) < 8) (by norm_num) hlip_traj ht
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hres

end NonvacuityWitness

end Papers.arxiv_2306_11201
