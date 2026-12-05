module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02072.WellDefinedness

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Subgradient Boundedness, Dual-Solution Stopping, and Dual Monotonicity

This module formalizes Propositions 4.3 and 4.4 and Theorem 4.1 from Section 4.1 of
Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in Infinite
Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms.

## Main declarations

* Boundedness of $\{\sigma(z_k)\}$ and $\{z_k\}$ along DSG runs (Proposition 4.3):
  `dsg_cone_margin_ge_of_isDSGRun`, `sigma_toReal_le_of_isDSGRun`,
  `isBounded_z_and_sigma_of_coercive`, `isBounded_sigma_and_z_of_condCoercive`.
* Finite stopping at dual solutions for exact DSG (Proposition 4.4):
  `eq_zero_or_next_eq_zero_of_mem_dualSolSet`, `exactDSGTrace_stops_of_mem_dualSolSet`.
* Monotonicity and strict increase of the dual objective along DSG (Theorem 4.1):
  `dualFun_le_of_isDSGStep`, `dualFun_mono_of_isDSGRun`,
  `dualFun_lt_of_isDSGStep_of_attainment`, `dualFun_strictMono_of_isDSGRun_coercive`,
  `dualFun_strictMono_of_isDSGRun_condCoercive`.

## Source correspondence

* `main.tex`, `\label{sigma_k bounded}` (Proposition 4.3):
  `dsg_cone_margin_ge_of_isDSGRun`, `sigma_toReal_le_of_isDSGRun`,
  `isBounded_z_and_sigma_of_coercive`, `isBounded_sigma_and_z_of_condCoercive`.
* `main.tex`, `\label{prop:dualsol}` (Proposition 4.4):
  `eq_zero_or_next_eq_zero_of_mem_dualSolSet`, `exactDSGTrace_stops_of_mem_dualSolSet`.
* `main.tex`, `\label{increase}` (Theorem 4.1):
  `dualFun_le_of_isDSGStep`, `dualFun_mono_of_isDSGRun`,
  `dualFun_strictMono_of_isDSGRun_coercive`, `dualFun_strictMono_of_isDSGRun_condCoercive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace

private lemma ereal_ne_bot_of_nonneg {x : EReal} (hx : 0 ≤ x) : x ≠ ⊥ :=
  (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hx)).ne'

/-! ### 1. Proposition 4.3: boundedness of $\{\sigma(z_k)\}$ and $\{z_k\}$ -/

section BoundednessSigmaAndZ

/-- Strict cone-margin estimate $c_k - c_0 - \|y_k - y_0\| \ge \alpha_0 s_0 \sigma(z_0)$ for every
$k \ge 1$ along an infinite DSG run (`\eqref{ee7}` in Proposition 4.3). -/
theorem dsg_cone_margin_ge_of_isDSGRun {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) {k : ℕ} (hk : 1 ≤ k) :
    αseq 0 * s 0 * (σ (z 0)).toReal ≤ c k - c 0 - ‖y k - y 0‖ := by
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, _, hs, hsteps⟩
  have hpack : ∀ j < k, 0 < αseq (0 + j) + 1 ∧ 0 < s (0 + j) ∧
      IsDSGStep A σ (z (0 + j)) (αseq (0 + j)) (s (0 + j))
        (y (0 + j)) (c (0 + j)) (y (0 + j + 1)) (c (0 + j + 1)) := fun j _ ↦
    ⟨by linarith [(hα (0 + j)).1], hs (0 + j), hsteps (0 + j)⟩
  have hy_le := norm_y_sub_le_sum_of_steps hA0 hσ_nn 0 k hpack
  have hc_eq := c_sub_eq_sum_of_steps (A := A) hσ_nn (y := y) 0 k hpack
  simp only [zero_add] at hy_le hc_eq
  have hsplit : ∑ j ∈ Finset.range k, (αseq j + 1) * s j * (σ (z j)).toReal =
      ∑ j ∈ Finset.range k, s j * (σ (z j)).toReal +
        ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have ha0_le : αseq 0 * s 0 * (σ (z 0)).toReal ≤
      ∑ j ∈ Finset.range k, αseq j * s j * (σ (z j)).toReal :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (hα j).1.le (hs j).le)
      (EReal.toReal_nonneg (hσ_nn (z j)))) (Finset.mem_range.mpr hk)
  linarith

/-- Quantitative upper bound $\sigma(z_k) \le \frac{M_P - q(y_0, c_0) + \tilde r}{\alpha_0 s_0
\sigma(z_0)}$ for all $k \ge 1$ along an infinite DSG run. -/
theorem sigma_toReal_le_of_isDSGRun {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax rtilde : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) (hr_le : ∀ k, r k ≤ rtilde)
    {k : ℕ} (hk : 1 ≤ k) :
    (σ (z k)).toReal ≤
      ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
        (αseq 0 * s 0 * (σ (z 0)).toReal) := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨_, hq0_bot, _, hα, _, _, hmem, hzne, hs, _⟩
  have hmp_top : primalValue φ ≠ ⊤ := (primalValue_lt_top hφ).ne
  have hq0_le_mp : dualFun f A σ (y 0) (c 0) ≤ primalValue φ :=
    dualFun_le_primalValue hparam hA0 hσ0 (y 0) (c 0)
  have hmp_bot : primalValue φ ≠ ⊥ := (hq0_bot.trans_le hq0_le_mp).ne'
  have hq0_top : dualFun f A σ (y 0) (c 0) ≠ ⊤ :=
    (lt_of_le_of_lt hq0_le_mp (lt_top_iff_ne_top.mpr hmp_top)).ne
  have hsz0_pos : 0 < (σ (z 0)).toReal := EReal.coe_pos.mp (by
    rw [EReal.coe_toReal (hσ_top 0) (ereal_ne_bot_of_nonneg (hσ_nn _))]
    exact (isZeroUniqueMinimizer_iff.mp hσ).2 (z 0) (hzne 0))
  let a₀ : ℝ := αseq 0 * s 0 * (σ (z 0)).toReal
  have ha₀_pos : 0 < a₀ := mul_pos (mul_pos (hα 0).1 (hs 0)) hsz0_pos
  have hsub := dualFun_le_add_subgrad (hmem k) (hf_bot (x k, z k)) (hσ_nn (z k)) (hσ_top k)
    (y 0) (c 0)
  have hqk_le_mp : dualFun f A σ (y k) (c k) ≤ ((primalValue φ).toReal : EReal) :=
    (dualFun_le_primalValue hparam hA0 hσ0 (y k) (c k)).trans
      (EReal.coe_toReal hmp_top hmp_bot).symm.le
  have hreal_ineq : (dualFun f A σ (y 0) (c 0)).toReal ≤ (primalValue φ).toReal +
      (-inner ℝ (A (z k)) (y 0 - y k) + (c 0 - c k) * (σ (z k)).toReal) + r k := by
    refine EReal.coe_le_coe_iff.mp ?_
    rw [EReal.coe_toReal hq0_top hq0_bot.ne', EReal.coe_add, EReal.coe_add]
    exact hsub.trans (add_le_add_left (add_le_add_left hqk_le_mp _) _)
  have hcs : -inner ℝ (A (z k)) (y 0 - y k) ≤ (σ (z k)).toReal * ‖y k - y 0‖ := by
    have h1 : -inner ℝ (A (z k)) (y 0 - y k) = inner ℝ (A (z k)) (y k - y 0) := by
      rw [← inner_neg_right, neg_sub]
    have hAz : ‖A (z k)‖ ≤ (σ (z k)).toReal := EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn _))]
      exact isNormBoundedBy_iff.mp hA0 (z k))
    exact h1.trans_le ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hAz (norm_nonneg _)))
  have hmargin := dsg_cone_margin_ge_of_isDSGRun hA0 hσ_nn hrun hk
  have hsz_nn : 0 ≤ (σ (z k)).toReal := EReal.toReal_nonneg (hσ_nn (z k))
  have hprod : a₀ * (σ (z k)).toReal ≤ (c k - c 0 - ‖y k - y 0‖) * (σ (z k)).toReal :=
    mul_le_mul_of_nonneg_right hmargin hsz_nn
  refine (le_div_iff₀ ha₀_pos).mpr ?_
  have hrk := hr_le k
  linarith

private lemma isBounded_z_and_sigma_of_isDSGStopAt {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} {A : H → H} {σ : H → EReal}
    (hσ0 : σ 0 = 0) (hσ_nn : ∀ w, 0 ≤ σ w)
    {ε αmax : ℝ} {kbar : ℕ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hstop : IsDSGStopAt f A σ ε αmax kbar x z y c r αseq s) :
    (∀ k, σ (z k) ≠ ⊤) ∧ IsBounded (range fun k ↦ (σ (z k)).toReal) ∧ IsBounded (range z) := by
  rcases isDSGStopAt_iff.mp hstop with ⟨_, _, _, _, hα, _, _, _, hpre, _, _, htail⟩
  have htop : ∀ k, σ (z k) ≠ ⊤ := fun k ↦ by
    by_cases hk : k < kbar
    · exact ((isDSGStep_iff_real (by linarith [(hα k).1]) (hpre k hk).2.1
        (hσ_nn (z k))).mp (hpre k hk).2.2).1
    · rw [(htail k (le_of_not_gt hk)).2.1, hσ0]; exact EReal.coe_ne_top 0
  have hsub_z : range z ⊆ image z (Finset.range (kbar + 1)) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ kbar
    · exact mem_image_of_mem z (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · refine ⟨kbar, Finset.mem_range.mpr (Nat.lt_succ_self kbar), ?_⟩
      rw [(htail k (le_of_not_ge hk)).2.1, (htail kbar le_rfl).2.1]
  have hsub_s : range (fun k ↦ (σ (z k)).toReal) ⊆
      image (fun k ↦ (σ (z k)).toReal) (Finset.range (kbar + 1)) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ kbar
    · exact mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · refine ⟨kbar, Finset.mem_range.mpr (Nat.lt_succ_self kbar), ?_⟩
      dsimp only; rw [(htail k (le_of_not_ge hk)).2.1, (htail kbar le_rfl).2.1]
  exact ⟨htop, ((Finset.finite_toSet _).image _).isBounded.subset hsub_s,
    ((Finset.finite_toSet _).image _).isBounded.subset hsub_z⟩

/-- **Boundedness of $\{z_k\}$ and $\{\sigma(z_k)\}$ under coercive $\sigma$ (Proposition
4.3(a)).** Assume `(A_0)` holds, $\sigma$ satisfies `IsAugmentingCoercive σ`, and $r_k \le \tilde r$
along a DSG trace (in particular when $z_0 \neq 0$, $y_0 = \hat y$, and $c_0 > \hat c$ as in
Proposition 4.2(i)). Then $\sigma(z_k) < +\infty$ for all $k$, and both $\{\sigma(z_k)\}$ and
$\{z_k\}$ are bounded. -/
theorem isBounded_z_and_sigma_of_coercive {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsAugmentingCoercive σ)
    {ε αmax rtilde : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (htrace : IsDSGTrace f A σ ε αmax x z y c r αseq s) (hr_le : ∀ k, r k ≤ rtilde) :
    (∀ k, σ (z k) ≠ ⊤) ∧ IsBounded (range fun k ↦ (σ (z k)).toReal) ∧ IsBounded (range z) := by
  rcases isAugmentingCoercive_iff.mp hσ with ⟨_, _, hcoerc, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ_zero.nonneg
  rcases isDSGTrace_iff.mp htrace with ⟨_, hrun⟩ | ⟨kbar, hstop⟩
  · obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ_zero hrun
    let B : ℝ := max (σ (z 0)).toReal
      (((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
        (αseq 0 * s 0 * (σ (z 0)).toReal))
    have hle_B : ∀ k, (σ (z k)).toReal ≤ B := fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_max_left _ _
      · exact (sigma_toReal_le_of_isDSGRun hparam hφ hf_bot hA0 hσ_zero hrun hr_le hk).trans
          (le_max_right _ _)
    have hbdd_s : IsBounded (range fun k ↦ (σ (z k)).toReal) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨|B|, fun v hv ↦ ?_⟩
      rcases hv with ⟨k, rfl⟩
      have hnn : 0 ≤ (σ (z k)).toReal := EReal.toReal_nonneg (hσ_nn (z k))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (hle_B k).trans (le_abs_self B)
    have hsub : range z ⊆ sublevelSet σ B := by
      rintro _ ⟨k, rfl⟩
      rw [mem_sublevelSet_iff, ← EReal.coe_toReal (hσ_top k) (ereal_ne_bot_of_nonneg (hσ_nn _))]
      exact EReal.coe_le_coe_iff.mpr (hle_B k)
    exact ⟨hσ_top, hbdd_s, (isCoercive_iff_forall_sublevelSet_isBounded.mp hcoerc B).subset hsub⟩
  · exact isBounded_z_and_sigma_of_isDSGStopAt hσ0 hσ_nn hstop

/-- **Boundedness of $\{\sigma(z_k)\}$ and $\{z_k\}$ under conditionally coercive $\sigma$
(Proposition 4.3(b)).** Assume `(A_0)` holds, $\sigma$ satisfies `IsAugmentingCondCoercive σ Kσ`,
$z_0 \neq 0$, and $r_k \le \tilde r$ along a DSG trace (in particular when $(y_0, c_0)$ is chosen
as in Proposition 4.2(ii)). Then $\{\sigma(z_k)\}$ is bounded, and if furthermore
$\alpha_0 s_0 > \frac{M_P - q(y_0, c_0) + \tilde r}{K_\sigma \sigma(z_0)}$ (`\eqref{eq:K}`), then
$\{z_k\}$ is also bounded. -/
theorem isBounded_sigma_and_z_of_condCoercive {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal} {Kσ : ℝ}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsAugmentingCondCoercive σ Kσ)
    {ε αmax rtilde : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (htrace : IsDSGTrace f A σ ε αmax x z y c r αseq s)
    (hz0 : z 0 ≠ 0) (hr_le : ∀ k, r k ≤ rtilde) :
    (∀ k, σ (z k) ≠ ⊤) ∧ IsBounded (range fun k ↦ (σ (z k)).toReal) ∧
      (((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
          (Kσ * (σ (z 0)).toReal) < αseq 0 * s 0 → IsBounded (range z)) := by
  rcases isAugmentingCondCoercive_iff.mp hσ with ⟨_, _, hKσ, hcond, hσ_zero⟩
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ_zero).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ_zero.nonneg
  rcases isDSGTrace_iff.mp htrace with ⟨_, hrun⟩ | ⟨kbar, hstop⟩
  · obtain ⟨_, hσ_top, _⟩ := c_mono_and_pos_of_isDSGRun hσ_zero hrun
    rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, _, hs, _⟩
    let b : ℝ := ((primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde) /
      (αseq 0 * s 0 * (σ (z 0)).toReal)
    let B : ℝ := max (σ (z 0)).toReal b
    have hle_b : ∀ k ≥ 1, (σ (z k)).toReal ≤ b := fun k hk ↦
      sigma_toReal_le_of_isDSGRun hparam hφ hf_bot hA0 hσ_zero hrun hr_le hk
    have hbdd_s : IsBounded (range fun k ↦ (σ (z k)).toReal) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨|B|, fun v hv ↦ ?_⟩
      rcases hv with ⟨k, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (EReal.toReal_nonneg (hσ_nn (z k)))]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact (le_max_left _ _).trans (le_abs_self B)
      · exact ((hle_b k hk).trans (le_max_right _ _)).trans (le_abs_self B)
    refine ⟨hσ_top, hbdd_s, fun hK_step ↦ ?_⟩
    have hsz0_pos : 0 < (σ (z 0)).toReal := EReal.coe_pos.mp (by
      rw [EReal.coe_toReal (hσ_top 0) (ereal_ne_bot_of_nonneg (hσ_nn _))]
      exact (isZeroUniqueMinimizer_iff.mp hσ_zero).2 (z 0) hz0)
    have ha0_pos : 0 < αseq 0 * s 0 * (σ (z 0)).toReal :=
      mul_pos (mul_pos (hα 0).1 (hs 0)) hsz0_pos
    have hnum_lt : (primalValue φ).toReal - (dualFun f A σ (y 0) (c 0)).toReal + rtilde <
        Kσ * (αseq 0 * s 0 * (σ (z 0)).toReal) := by
      have h1 := (div_lt_iff₀ (mul_pos hKσ hsz0_pos)).mp hK_step
      linarith [show αseq 0 * s 0 * (Kσ * (σ (z 0)).toReal) =
        Kσ * (αseq 0 * s 0 * (σ (z 0)).toReal) by ring]
    have hb_lt : b < Kσ := (div_lt_iff₀ ha0_pos).mpr hnum_lt
    have htail_sub : range (fun k : ℕ ↦ z (k + 1)) ⊆ sublevelSet σ Kσ := by
      rintro _ ⟨k, rfl⟩
      rw [mem_sublevelSet_iff, ← EReal.coe_toReal (hσ_top (k + 1))
        (ereal_ne_bot_of_nonneg (hσ_nn _))]
      exact EReal.coe_le_coe_iff.mpr ((hle_b (k + 1) (Nat.succ_pos k)).trans hb_lt.le)
    have hrange_eq : range z ⊆ insert (z 0) (range fun k : ℕ ↦ z (k + 1)) := by
      rintro _ ⟨k, rfl⟩
      rcases k with _ | k
      · exact mem_insert (z 0) _
      · exact mem_insert_of_mem _ (mem_range_self k)
    exact ((hcond.subset htail_sub).insert (z 0)).subset hrange_eq
  · obtain ⟨htop, hbdd_s, hbdd_z⟩ := isBounded_z_and_sigma_of_isDSGStopAt hσ0 hσ_nn hstop
    exact ⟨htop, hbdd_s, fun _ ↦ hbdd_z⟩

end BoundednessSigmaAndZ

/-! ### 2. Proposition 4.4: stopping of exact DSG at dual solutions -/

section DualSolStopping

/-- **Single-step dual-solution stopping property (Proposition 4.4).** Under `(A_0)` and exact
minimization ($r_k = 0$), if $(y_k, c_k) \in S(D)$ has finite dual value $q(y_k, c_k) < +\infty$,
then either $z_k = 0$ or $z_{k+1} = 0$. -/
theorem eq_zero_or_next_eq_zero_of_mem_dualSolSet {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {yk ynext zk znext : H} {ck cnext αk sk : ℝ} {xnext : X}
    (hsol : (yk, ck) ∈ dualSolSet (dualFun f A σ)) (hq_top : dualFun f A σ yk ck ≠ ⊤)
    (hα : 0 < αk) (hs : 0 < sk)
    (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext)
    (hnext : (xnext, znext) ∈ exactLagMinimizerSet f A σ ynext cnext) :
    zk = 0 ∨ znext = 0 := by
  by_cases hzk : zk = 0
  · exact Or.inl hzk
  refine Or.inr ?_
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  rcases mem_dualSolSet_iff.mp hsol with ⟨hck, hqk_eq_md⟩
  dsimp only at hck hqk_eq_md
  rcases (isDSGStep_iff_real (by linarith) hs (hσ_nn zk)).mp hstep with ⟨htop_k, hy, hc⟩
  have hsz0_pos : 0 < (σ zk).toReal := EReal.coe_pos.mp (by
    rw [EReal.coe_toReal htop_k (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact (isZeroUniqueMinimizer_iff.mp hσ).2 zk hzk)
  have hcnext_pos : 0 < cnext := by
    rw [hc]; exact add_pos_of_nonneg_of_pos hck (mul_pos (mul_pos (by linarith) hs) hsz0_pos)
  have hqnext_le_qk : dualFun f A σ ynext cnext ≤ dualFun f A σ yk ck :=
    hqk_eq_md ▸ le_dualValue (dualFun f A σ) ynext hcnext_pos.le
  have hqnext_top : dualFun f A σ ynext cnext ≠ ⊤ :=
    (lt_of_le_of_lt hqnext_le_qk (lt_top_iff_ne_top.mpr hq_top)).ne
  have hmem0 : (xnext, znext) ∈ approxLagMinimizerSet f A σ 0 ynext cnext := by
    rwa [← exactLagMinimizerSet_eq_approxLagMinimizerSet_zero]
  obtain ⟨htop_next, hf_top⟩ := sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos hmem0
    (hf_bot (xnext, znext)) (hσ_nn znext) hcnext_pos hqnext_top
  lift f (xnext, znext) to ℝ using ⟨hf_top, hf_bot (xnext, znext)⟩ with fx hfx
  let sz0 : ℝ := (σ zk).toReal
  let sz1 : ℝ := (σ znext).toReal
  have hσ1_coe : (sz1 : EReal) = σ znext :=
    EReal.coe_toReal htop_next (ereal_ne_bot_of_nonneg (hσ_nn znext))
  have hqnext_val : dualFun f A σ ynext cnext =
      ((fx - inner ℝ (A znext) ynext + cnext * sz1 : ℝ) : EReal) := by
    rw [← mem_exactLagMinimizerSet_iff.mp hnext, augLagTerm_apply, ← hfx, ← hσ1_coe,
      ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_add]
  have hqk_bot : dualFun f A σ yk ck ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le (hqnext_val ▸ hqnext_le_qk)).ne'
  lift dualFun f A σ yk ck to ℝ using ⟨hq_top, hqk_bot⟩ with qk hqk
  have hle1 : fx - inner ℝ (A znext) ynext + cnext * sz1 ≤ qk :=
    EReal.coe_le_coe_iff.mp (hqnext_val ▸ hqk ▸ hqnext_le_qk)
  have hle2 : qk ≤ fx - inner ℝ (A znext) yk + ck * sz1 := EReal.coe_le_coe_iff.mp (by
    have h := dualFun_le_augLagTerm f A σ xnext yk ck znext
    rwa [← hqk, augLagTerm_apply, ← hfx, ← hσ1_coe, ← EReal.coe_mul, ← EReal.coe_sub,
      ← EReal.coe_add] at h)
  have hAz0 : ‖A zk‖ ≤ sz0 := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal htop_k (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact isNormBoundedBy_iff.mp hA0 zk)
  have hAz1 : ‖A znext‖ ≤ sz1 := EReal.coe_le_coe_iff.mp
    (hσ1_coe ▸ isNormBoundedBy_iff.mp hA0 znext)
  have hcs : -inner ℝ (A znext) (A zk) ≤ sz1 * sz0 := by
    calc -inner ℝ (A znext) (A zk) = inner ℝ (A znext) (-A zk) := (inner_neg_right _ _).symm
      _ ≤ ‖A znext‖ * ‖-A zk‖ := real_inner_le_norm _ _
      _ = ‖A znext‖ * ‖A zk‖ := by rw [norm_neg]
      _ ≤ sz1 * sz0 := mul_le_mul hAz1 hAz0 (norm_nonneg _) (EReal.toReal_nonneg (hσ_nn znext))
  have hexpand : fx - inner ℝ (A znext) ynext + cnext * sz1 =
      (fx - inner ℝ (A znext) yk + ck * sz1) +
        sk * (inner ℝ (A znext) (A zk) + sz0 * sz1) + αk * sk * sz0 * sz1 := by
    rw [hy, hc, inner_sub_right, inner_smul_right]; ring
  have hnonneg_mid : 0 ≤ sk * (inner ℝ (A znext) (A zk) + sz0 * sz1) :=
    mul_nonneg hs.le (by linarith)
  have hprod_nonpos : αk * sk * sz0 * sz1 ≤ 0 := by linarith
  have hpos_coeff : 0 < αk * sk * sz0 := mul_pos (mul_pos hα hs) hsz0_pos
  have hsz1_nn : 0 ≤ sz1 := EReal.toReal_nonneg (hσ_nn znext)
  have hsz1_zero : sz1 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hprod_nonpos hpos_coeff) hsz1_nn
  have hσ1_zero : σ znext = 0 := by rw [← hσ1_coe, hsz1_zero, EReal.coe_zero]
  by_contra hz1
  exact lt_irrefl (0 : EReal) (hσ1_zero ▸ (isZeroUniqueMinimizer_iff.mp hσ).2 znext hz1)

/-- **Trace-level dual-solution stopping theorem (Proposition 4.4).** Along an exact DSG trace
under `(A_0)` with proper $\varphi$, if $(y_k, c_k) \in S(D)$, then $z_k = 0 \vee z_{k+1} = 0$ and
the algorithm stops at an iteration $\bar k \le k + 1$. -/
theorem exactDSGTrace_stops_of_mem_dualSolSet {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f) (hφ : IsProper φ)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c αseq s : ℕ → ℝ}
    (htrace : IsExactDSGTrace f A σ αmax x z y c αseq s)
    {k : ℕ} (hsol : (y k, c k) ∈ dualSolSet (dualFun f A σ)) :
    (z k = 0 ∨ z (k + 1) = 0) ∧
      ∃ kbar ≤ k + 1, (∀ j < kbar, z j ≠ 0 ∧ 0 < s j ∧
          IsDSGStep A σ (z j) (αseq j) (s j) (y j) (c j) (y (j + 1)) (c (j + 1))) ∧
        z kbar = 0 ∧ (∀ j ≥ kbar, x j = x kbar ∧ z j = 0 ∧ y j = y kbar ∧ c j = c kbar) := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  have hqk_top : dualFun f A σ (y k) (c k) ≠ ⊤ :=
    (lt_of_le_of_lt (dualFun_le_primalValue hparam hA0 hσ0 (y k) (c k)) (primalValue_lt_top hφ)).ne
  rcases isExactDSGTrace_iff.mp htrace with ⟨_, _, _, hα, hmem, hbranch⟩
  rcases hbranch with hinf | ⟨kbar, hpre, hzkbar, htail⟩
  · have hor := eq_zero_or_next_eq_zero_of_mem_dualSolSet hf_bot hA0 hσ hsol hqk_top (hα k).1
      (hinf k).2.1 (hinf k).2.2 (hmem (k + 1))
    rcases hor with h0 | h1
    · exact False.elim ((hinf k).1 h0)
    · exact False.elim ((hinf (k + 1)).1 h1)
  · by_cases hk : k < kbar
    · have hor := eq_zero_or_next_eq_zero_of_mem_dualSolSet hf_bot hA0 hσ hsol hqk_top (hα k).1
        (hpre k hk).2.1 (hpre k hk).2.2 (hmem (k + 1))
      have hkbar_le : kbar ≤ k + 1 := by
        by_contra hgt
        have hlt1 : k + 1 < kbar := lt_of_not_ge hgt
        rcases hor with h0 | h1
        · exact (hpre k hk).1 h0
        · exact (hpre (k + 1) hlt1).1 h1
      exact ⟨hor, kbar, hkbar_le, hpre, hzkbar, htail⟩
    · have hle : kbar ≤ k := le_of_not_gt hk
      exact ⟨Or.inl (htail k hle).2.1, kbar, hle.trans (Nat.le_succ k), hpre, hzkbar, htail⟩

end DualSolStopping

/-! ### 3. Theorem 4.1: monotonicity and strict increase of the dual objective -/

section DualObjectiveIncrease

/-- One-step monotonicity $q(y_k, c_k) \le q(y_k, c_k + \alpha_k s_k \sigma(z_k)) \le
q(y_{k+1}, c_{k+1})$ along any Step-2 update (`\eqref{ee9}` in Theorem 4.1). -/
theorem dualFun_le_of_isDSGStep {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ_nn : ∀ w, 0 ≤ σ w)
    {yk ynext zk : H} {ck cnext αk sk : ℝ}
    (hck : 0 ≤ ck) (hα : 0 ≤ αk) (hs : 0 < sk)
    (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext) :
    dualFun f A σ yk ck ≤ dualFun f A σ yk (ck + αk * sk * (σ zk).toReal) ∧
      dualFun f A σ yk (ck + αk * sk * (σ zk).toReal) ≤ dualFun f A σ ynext cnext := by
  rcases (isDSGStep_iff_real (by linarith) hs (hσ_nn zk)).mp hstep with ⟨htop_k, hy, hc⟩
  let sz_k : ℝ := (σ zk).toReal
  have hszk_nn : 0 ≤ sz_k := EReal.toReal_nonneg (hσ_nn zk)
  have h1 : dualFun f A σ yk ck ≤ dualFun f A σ yk (ck + αk * sk * sz_k) :=
    dualFun_mono_right f A hσ_nn yk (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hα hs.le)
      hszk_nn))
  refine ⟨h1, ?_⟩
  rw [dualFun_eq_iInf_prod, dualFun_eq_iInf_prod]
  refine le_iInf fun ⟨x, z⟩ ↦ (iInf_le _ (x, z)).trans ?_
  by_cases hszk_zero : sz_k = 0
  · have hAzk : A zk = 0 := norm_le_zero_iff.mp (EReal.coe_nonpos.mp (by
      have hcoe : (sz_k : EReal) = σ zk :=
        EReal.coe_toReal htop_k (ereal_ne_bot_of_nonneg (hσ_nn zk))
      have hle := isNormBoundedBy_iff.mp hA0 zk
      rwa [← hcoe, hszk_zero, EReal.coe_zero] at hle))
    have hy_eq : ynext = yk := by rw [hy, hAzk, smul_zero, sub_zero]
    have hc_eq : cnext = ck + αk * sk * sz_k := by
      rw [hc]; change ck + (αk + 1) * sk * sz_k = ck + αk * sk * sz_k; rw [hszk_zero]; ring
    rw [hy_eq, hc_eq]
  have hszk_pos : 0 < sz_k := lt_of_le_of_ne hszk_nn (Ne.symm hszk_zero)
  have hcnext_pos : 0 < cnext := by
    rw [hc]; exact add_pos_of_nonneg_of_pos hck (mul_pos (mul_pos (by linarith) hs) hszk_pos)
  by_cases hfx_top : f (x, z) = ⊤
  · rw [augLagTerm_apply f A σ x ynext cnext z, hfx_top, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (ereal_ne_bot_of_nonneg
        (EReal.mul_nonneg (EReal.coe_nonneg.mpr hcnext_pos.le) (hσ_nn z)))]
    exact le_top
  by_cases hσz_top : σ z = ⊤
  · rw [augLagTerm_apply f A σ x ynext cnext z, hσz_top, EReal.coe_mul_top_of_pos hcnext_pos,
      sub_eq_add_neg, ← EReal.coe_neg, EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.mpr ⟨hf_bot (x, z), EReal.coe_ne_bot _⟩)]
    exact le_top
  lift f (x, z) to ℝ using ⟨hfx_top, hf_bot (x, z)⟩ with fx hfx
  lift σ z to ℝ using ⟨hσz_top, ereal_ne_bot_of_nonneg (hσ_nn z)⟩ with sz hsz
  have hsz_nn : 0 ≤ sz := EReal.coe_nonneg.mp (hsz ▸ hσ_nn z)
  have hAz_k : ‖A zk‖ ≤ sz_k := EReal.coe_le_coe_iff.mp (by
    rw [EReal.coe_toReal htop_k (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact isNormBoundedBy_iff.mp hA0 zk)
  have hAz : ‖A z‖ ≤ sz := EReal.coe_le_coe_iff.mp (hsz ▸ isNormBoundedBy_iff.mp hA0 z)
  have hcs : -inner ℝ (A z) (A zk) ≤ sz * sz_k := by
    calc -inner ℝ (A z) (A zk) = inner ℝ (A z) (-A zk) := (inner_neg_right _ _).symm
      _ ≤ ‖A z‖ * ‖-A zk‖ := real_inner_le_norm _ _
      _ = ‖A z‖ * ‖A zk‖ := by rw [norm_neg]
      _ ≤ sz * sz_k := mul_le_mul hAz hAz_k (norm_nonneg _) hsz_nn
  change augLagTerm f A σ x yk (ck + αk * sk * sz_k) z ≤ augLagTerm f A σ x ynext cnext z
  rw [augLagTerm_apply, augLagTerm_apply, ← hfx, ← hsz, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    hy, hc, inner_sub_right, inner_smul_right]
  have hprod : 0 ≤ sk * (inner ℝ (A z) (A zk) + sz * sz_k) := mul_nonneg hs.le (by linarith)
  linarith

/-- Unconditional monotonicity $q(y_k, c_k) \le q(y_m, c_m)$ ($k \le m$) and lower finiteness
$q(y_k, c_k) > -\infty$ along any infinite DSG run. -/
theorem dualFun_mono_of_isDSGRun {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s) :
    Monotone (fun k ↦ dualFun f A σ (y k) (c k)) ∧ ∀ k, ⊥ < dualFun f A σ (y k) (c k) := by
  obtain ⟨hc_mono, _, _⟩ := c_mono_and_pos_of_isDSGRun hσ hrun
  rcases isDSGRun_iff.mp hrun with ⟨hc0, hq0, _, hα, _, _, _, _, hs, hsteps⟩
  have hmono : Monotone (fun k ↦ dualFun f A σ (y k) (c k)) := monotone_nat_of_le_succ fun k ↦ by
    have hle := dualFun_le_of_isDSGStep hf_bot hA0 hσ.nonneg (hc0.trans (hc_mono (Nat.zero_le k)))
      (hα k).1.le (hs k) (hsteps k)
    exact hle.1.trans hle.2
  exact ⟨hmono, fun k ↦ hq0.trans_le (hmono (Nat.zero_le k))⟩

/-- Single-step strict increase $q(y_k, c_k) < q(y_{k+1}, c_{k+1})$ when $(y_k, c_k) \notin S(D)$,
strong duality $M_P = M_D$ holds, and $q(y_k, c_k + \alpha_k s_k \sigma(z_k))$ is attained. -/
theorem dualFun_lt_of_isDSGStep_of_attainment {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hf_bot : ∀ p, f p ≠ ⊥) {A : H → H} {σ : H → EReal}
    (hA0 : IsNormBoundedBy A σ) (hσ : IsZeroUniqueMinimizer σ)
    (hstrong : primalValue φ = dualValue (dualFun f A σ))
    {yk ynext zk : H} {ck cnext αk sk : ℝ}
    (hck : 0 ≤ ck) (hqk_bot : ⊥ < dualFun f A σ yk ck) (hqk_top : dualFun f A σ yk ck ≠ ⊤)
    (hnotsol : (yk, ck) ∉ dualSolSet (dualFun f A σ))
    (hzk : zk ≠ 0) (hα : 0 < αk) (hs : 0 < sk)
    (hstep : IsDSGStep A σ zk αk sk yk ck ynext cnext)
    (hatt : ∃ p : X × H, p ∈ exactLagMinimizerSet f A σ yk (ck + αk * sk * (σ zk).toReal) ∧
      dualFun f A σ yk (ck + αk * sk * (σ zk).toReal) ≠ ⊤) :
    dualFun f A σ yk ck < dualFun f A σ ynext cnext := by
  have hσ0 : σ 0 = 0 := (isZeroUniqueMinimizer_iff.mp hσ).1
  have hσ_nn : ∀ w, 0 ≤ σ w := hσ.nonneg
  obtain ⟨⟨xt, zt⟩, hmem_xt, hqmid_top⟩ := hatt
  obtain ⟨_, hmid_le_next⟩ := dualFun_le_of_isDSGStep hf_bot hA0 hσ_nn hck hα.le hs hstep
  rcases (isDSGStep_iff_real (by linarith) hs (hσ_nn zk)).mp hstep with ⟨htop_k, _, _⟩
  have hszk_pos : 0 < (σ zk).toReal := EReal.coe_pos.mp (by
    rw [EReal.coe_toReal htop_k (ereal_ne_bot_of_nonneg (hσ_nn zk))]
    exact (isZeroUniqueMinimizer_iff.mp hσ).2 zk hzk)
  let cmid : ℝ := ck + αk * sk * (σ zk).toReal
  have hcmid_pos : 0 < cmid := add_pos_of_nonneg_of_pos hck (mul_pos (mul_pos hα hs) hszk_pos)
  refine lt_of_lt_of_le ?_ hmid_le_next
  by_cases hzt : zt = 0
  · have hqmid_eq : dualFun f A σ yk cmid = φ xt := by
      rw [← mem_exactLagMinimizerSet_iff.mp hmem_xt, hzt, augLagTerm_apply, hA0.map_zero hσ0,
        inner_zero_left, EReal.coe_zero, sub_zero, hσ0, mul_zero, add_zero, hparam.apply_zero]
    have hlt_md : dualFun f A σ yk ck < dualValue (dualFun f A σ) := lt_of_le_of_ne
      (le_dualValue (dualFun f A σ) yk hck) fun heq ↦ hnotsol (mem_dualSolSet_iff.mpr ⟨hck, heq⟩)
    exact hlt_md.trans_le (hstrong ▸ hqmid_eq ▸ primalValue_le φ xt)
  · have hmem0 : (xt, zt) ∈ approxLagMinimizerSet f A σ 0 yk cmid := by
      rwa [← exactLagMinimizerSet_eq_approxLagMinimizerSet_zero]
    obtain ⟨htop_t, hft_top⟩ := sigma_ne_top_of_mem_approxLagMinimizerSet_of_pos hmem0
      (hf_bot (xt, zt)) (hσ_nn zt) hcmid_pos hqmid_top
    have hszt_pos : 0 < (σ zt).toReal := EReal.coe_pos.mp (by
      rw [EReal.coe_toReal htop_t (ereal_ne_bot_of_nonneg (hσ_nn zt))]
      exact (isZeroUniqueMinimizer_iff.mp hσ).2 zt hzt)
    lift f (xt, zt) to ℝ using ⟨hft_top, hf_bot (xt, zt)⟩ with fxt hfxt
    lift dualFun f A σ yk ck to ℝ using ⟨hqk_top, hqk_bot.ne'⟩ with qk hqk
    have hσt_coe : ((σ zt).toReal : EReal) = σ zt :=
      EReal.coe_toReal htop_t (ereal_ne_bot_of_nonneg (hσ_nn zt))
    have hqk_le : qk ≤ fxt - inner ℝ (A zt) yk + ck * (σ zt).toReal := EReal.coe_le_coe_iff.mp (by
      have h := dualFun_le_augLagTerm f A σ xt yk ck zt
      rwa [← hqk, augLagTerm_apply, ← hfxt, ← hσt_coe, ← EReal.coe_mul, ← EReal.coe_sub,
        ← EReal.coe_add] at h)
    have hqmid_val : dualFun f A σ yk cmid =
        ((fxt - inner ℝ (A zt) yk + cmid * (σ zt).toReal : ℝ) : EReal) := by
      rw [← mem_exactLagMinimizerSet_iff.mp hmem_xt, augLagTerm_apply f A σ xt yk cmid zt, ← hfxt]
      conv_rhs => rw [EReal.coe_add, EReal.coe_sub, EReal.coe_mul, hσt_coe]
    rw [hqmid_val, EReal.coe_lt_coe_iff]
    have hprod_pos : 0 < αk * sk * (σ zk).toReal * (σ zt).toReal :=
      mul_pos (mul_pos (mul_pos hα hs) hszk_pos) hszt_pos
    change qk < fxt - inner ℝ (A zt) yk + (ck + αk * sk * (σ zk).toReal) * (σ zt).toReal
    linarith

/-- **Strict increase of the dual objective along infinite DSG under coercive $\sigma$ (Theorem
4.1).** When $(y_0, c_0) \in T$ (e.g. $y_0 = \hat y$, $c_0 > \hat c$) and $(y_k, c_k) \notin S(D)$,
$q(y_k, c_k) < q(y_{k+1}, c_{k+1})$. -/
theorem dualFun_strictMono_of_isDSGRun_coercive {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCoercive σ) {yhat : H} {chat : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat)
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq s : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq s)
    (hinit : (y 0, c 0) ∈ dualConeRegion yhat chat)
    {k : ℕ} (hnotsol : (y k, c k) ∉ dualSolSet (dualFun f A σ)) :
    dualFun f A σ (y k) (c k) < dualFun f A σ (y (k + 1)) (c (k + 1)) := by
  have hσ_zero : IsZeroUniqueMinimizer σ := (isAugmentingCoercive_iff.mp hσ).2.2.2
  have hf_bot : ∀ p, f p ≠ ⊥ := (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, hzne, hs, hsteps⟩
  have hmem_T : ∀ j, (y j, c j) ∈ dualConeRegion yhat chat := fun j ↦ by
    induction j with
    | zero => exact hinit
    | succ m ih =>
      exact dualConeRegion_step_invariant hA0 hσ_zero.nonneg ih (hα m).1.le (hs m) (hsteps m)
  obtain ⟨_, hh_bot, hh_top⟩ := primalSolSet_nonempty_and_primalValue_finite hH0 hH1
  have hs_mp : primalValue φ ≤ ((primalValue φ).toReal : EReal) :=
    (EReal.coe_toReal hh_top hh_bot).symm.le
  obtain ⟨_, _, _, _, hqk_bot, hqk_top⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_coercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat hqhat
      hs_mp (hmem_T k)
  let cmid : ℝ := c k + αseq k * s k * (σ (z k)).toReal
  have hmid_T : (y k, cmid) ∈ dualConeRegion yhat chat := by
    rcases mem_dualConeRegion_iff.mp (hmem_T k) with ⟨hck, hlt⟩
    dsimp only at hck hlt
    have hnn : 0 ≤ αseq k * s k * (σ (z k)).toReal :=
      mul_nonneg (mul_nonneg (hα k).1.le (hs k).le) (EReal.toReal_nonneg (hσ_zero.nonneg _))
    exact mem_dualConeRegion_iff.mpr ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  obtain ⟨_, xt, zt, hq_eq, _, hqmid_top⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_coercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat hqhat
      hs_mp hmid_T
  have hstrong := strongDuality hparam hH0 hH2 hA0 hA1
    (hσ.isAugmentingCondCoercive zero_lt_one) hchat hqhat
  exact dualFun_lt_of_isDSGStep_of_attainment hparam hf_bot hA0 hσ_zero hstrong
    (mem_dualConeRegion_iff.mp (hmem_T k)).1 (bot_lt_iff_ne_bot.mpr hqk_bot) hqk_top hnotsol
    (hzne k) (hα k).1 (hs k) (hsteps k) ⟨(xt, zt), mem_exactLagMinimizerSet_iff.mpr hq_eq.symm,
      hqmid_top⟩

/-- **Strict increase of the dual objective along infinite DSG under conditionally coercive
$\sigma$ (Theorem 4.1).** When $(y_0, c_0) \in \tilde T(s)$ ($s \ge M_P$) and $(y_k, c_k) \notin
S(D)$, $q(y_k, c_k) < q(y_{k+1}, c_{k+1})$. -/
theorem dualFun_strictMono_of_isDSGRun_condCoercive {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    (hH0 : IsProperWeakLsc φ) (hH1 : IsLevelWeaklyCompact φ) (hH2 : IsProperWeakLevelCompact f)
    {A : H → H} {σ : H → EReal} {Kσ : ℝ} (hA0 : IsNormBoundedBy A σ) (hA1 : IsInnerWeakUsc A)
    (hσ : IsAugmentingCondCoercive σ Kσ) {yhat : H} {chat s : ℝ} (hchat : 0 ≤ chat)
    (hqhat : ⊥ < dualFun f A σ yhat chat) (hs_val : primalValue φ ≤ (s : EReal))
    {αmax : ℝ} {x : ℕ → X} {z y : ℕ → H} {c r αseq step : ℕ → ℝ}
    (hrun : IsDSGRun f A σ αmax x z y c r αseq step)
    (hinit : (y 0, c 0) ∈ condDualConeRegion f A σ Kσ yhat chat s)
    {k : ℕ} (hnotsol : (y k, c k) ∉ dualSolSet (dualFun f A σ)) :
    dualFun f A σ (y k) (c k) < dualFun f A σ (y (k + 1)) (c (k + 1)) := by
  have hσ_zero : IsZeroUniqueMinimizer σ := (isAugmentingCondCoercive_iff.mp hσ).2.2.2.2
  have hf_bot : ∀ p, f p ≠ ⊥ := (isProperWeakLevelCompact_iff.mp hH2).1.ne_bot
  rcases isDSGRun_iff.mp hrun with ⟨_, _, _, hα, _, _, _, hzne, hstep_pos, hsteps⟩
  have hmem_T : ∀ j, (y j, c j) ∈ condDualConeRegion f A σ Kσ yhat chat s := fun j ↦ by
    induction j with
    | zero => exact hinit
    | succ m ih =>
      exact condDualConeRegion_step_invariant hA0 hσ_zero.nonneg ih (hα m).1.le (hstep_pos m)
        (hsteps m)
  obtain ⟨_, _, _, _, hqk_bot, hqk_top⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat
      hqhat hs_val (hmem_T k)
  let cmid : ℝ := c k + αseq k * step k * (σ (z k)).toReal
  have hmid_T : (y k, cmid) ∈ condDualConeRegion f A σ Kσ yhat chat s := by
    rcases mem_condDualConeRegion_iff.mp (hmem_T k) with ⟨hck, hlt⟩
    dsimp only at hck hlt
    have hnn : 0 ≤ αseq k * step k * (σ (z k)).toReal :=
      mul_nonneg (mul_nonneg (hα k).1.le (hstep_pos k).le) (EReal.toReal_nonneg (hσ_zero.nonneg _))
    exact mem_condDualConeRegion_iff.mpr ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  obtain ⟨_, xt, zt, hq_eq, _, hqmid_top⟩ :=
    isWeaklyCompact_sublevelSet_augLagPhi_of_condCoercive hparam hH0 hH1 hH2 hA0 hA1 hσ hchat
      hqhat hs_val hmid_T
  have hstrong := strongDuality hparam hH0 hH2 hA0 hA1 hσ hchat hqhat
  exact dualFun_lt_of_isDSGStep_of_attainment hparam hf_bot hA0 hσ_zero hstrong
    (mem_condDualConeRegion_iff.mp (hmem_T k)).1 (bot_lt_iff_ne_bot.mpr hqk_bot) hqk_top hnotsol
    (hzne k) (hα k).1 (hstep_pos k) (hsteps k)
    ⟨(xt, zt), mem_exactLagMinimizerSet_iff.mpr hq_eq.symm, hqmid_top⟩

end DualObjectiveIncrease

end Papers.arxiv_2302_02072
