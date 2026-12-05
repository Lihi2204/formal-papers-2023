module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.Merging
public import Papers.arxiv_2307_01361.QuadrupleDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2307_01361.InnerProductSymm
import Papers.arxiv_2307_01361.MainTheorems
import Papers.arxiv_2307_01361.PowerQuadruple

/-!
# Corollaries, Special Cases, and Summary of Quadruple Constants

This module formalizes Section 5 of Christof Schötz, *Quadruple Inequalities: Between
Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`), deriving symmetric and two-sided forms of the
main metric quadruple inequality, eight right-hand-side upper bounds for transformations in
$\mathcal{S}_0$, specializations to triples of points, intervals on the real line, and vectors in
real inner product spaces (generalizing the parallelogram law), and exact values and sharp
enclosing intervals for the six supremal quadruple constants $L_\alpha$, $K_\alpha$, $J_\alpha$,
$L_{\mathcal{S}_0}$, $K_{\mathcal{S}_0}$, and $J_{\mathcal{S}_0}$.

## Main declarations

* Symmetries of the quadruple inequality:
  `quadruple_le_two_mul_min_of_isConvexConcaveDeriv`,
  `abs_quadruple_le_two_mul_min_of_isConvexConcaveDeriv`.
* Derivative-to-value inequality and right-hand-side bounds:
  `IsZeroConvexConcaveDeriv.mul_derivWithin_le_two_mul`,
  `quadruple_le_two_mul_min_derivWithin_max`,
  `quadruple_le_two_mul_rpow_derivWithin`,
  `quadruple_le_two_mul_convex_derivWithin`,
  `quadruple_le_two_mul_sqrt_derivWithin`,
  `quadruple_le_add_mul_derivWithin_half`,
  `quadruple_le_four_mul_apply_sqrt`,
  `quadruple_le_four_mul_apply_half_add`,
  `quadruple_le_two_mul_add_two_mul`.
* Special cases — three points, real line, and inner product spaces:
  `three_point_quadruple_le`, `three_point_rpow_quadruple_le`,
  `IsZeroConvexConcaveDeriv.add_three_quadruple_le`,
  `IsZeroConvexConcaveDeriv.add_three_quadruple_le_add`,
  `rpow_add_three_quadruple_le`, `rpow_add_three_quadruple_le_add`,
  `apply_norm_sub_apply_norm_le`, `norm_rpow_sub_norm_rpow_le`,
  `apply_norm_add_add_apply_norm_sub_le`,
  `norm_add_rpow_add_norm_sub_rpow_le`.
* Positive cosq distance configurations and supremal quadruple constants:
  `cosqPosDistSet`, `cosqPosDistSet_def`, `mem_cosqPosDistSet_iff`,
  `mem_cosqPosDistSet_of_metricSpace`, `cosqPosDistSet_nonempty`,
  `powerQuadrupleConstL`, `powerQuadrupleConstL_def`,
  `powerQuadrupleConstK`, `powerQuadrupleConstK_def`,
  `powerQuadrupleConstJ`, `powerQuadrupleConstJ_def`,
  `classQuadrupleConstL`, `classQuadrupleConstL_def`,
  `classQuadrupleConstL_eq_sSup_zeroConvexConcaveDerivSet`,
  `classQuadrupleConstK`, `classQuadrupleConstK_def`,
  `classQuadrupleConstK_eq_sSup_zeroConvexConcaveDerivSet`,
  `classQuadrupleConstJ`, `classQuadrupleConstJ_def`,
  `classQuadrupleConstJ_eq_sSup_zeroConvexConcaveDerivSet`.
* Evaluation and bounds for quadruple constants:
  `powerQuadrupleConstL_eq_of_mem_Icc`,
  `powerQuadrupleConstL_eq_top_of_lt_one`,
  `powerQuadrupleConstL_eq_top_of_two_lt`,
  `powerQuadrupleConstK_eq_two_of_le_one`,
  `powerQuadrupleConstK_mem_Icc`,
  `powerQuadrupleConstK_eq_top_of_two_lt`,
  `powerQuadrupleConstJ_eq_one_of_le_one`,
  `powerQuadrupleConstJ_mem_Icc`,
  `powerQuadrupleConstJ_eq_top_of_two_lt`,
  `classQuadrupleConstL_eq_two`,
  `classQuadrupleConstK_mem_Icc`,
  `classQuadrupleConstJ_mem_Icc`,
  `inv_log_two_mem_Icc`, `inv_log_two_mul_two_rpow`,
  `mul_two_rpow_one_sub_mem_Icc`, `isGreatest_mul_two_rpow_one_sub`.

## Source correspondence

* Section 5.1 (`implications.tex:38–53`, diagonal-swap and two-sided symmetries):
  `quadruple_le_two_mul_min_of_isConvexConcaveDeriv`,
  `abs_quadruple_le_two_mul_min_of_isConvexConcaveDeriv`.
* `\label{cor:rhsbound}` (i)–(viii) and `\eqref{eq:xdtrantran}` (`implications.tex:59–128`):
  `IsZeroConvexConcaveDeriv.mul_derivWithin_le_two_mul`,
  `quadruple_le_two_mul_min_derivWithin_max` (part `\ref{cor:rhsbound:min}`),
  `quadruple_le_two_mul_rpow_derivWithin` (part `\ref{cor:rhsbound:geo}`),
  `quadruple_le_two_mul_convex_derivWithin` (part `\ref{cor:rhsbound:ari}`),
  `quadruple_le_two_mul_sqrt_derivWithin` (part `\ref{cor:rhsbound:sqrt}`),
  `quadruple_le_add_mul_derivWithin_half` (part `\ref{cor:rhsbound:avg}`),
  `quadruple_le_four_mul_apply_sqrt` (part `\ref{cor:rhsbound:tran}`),
  `quadruple_le_four_mul_apply_half_add` (part `\ref{cor:rhsbound:sum}`),
  `quadruple_le_two_mul_add_two_mul` (part `\ref{cor:rhsbound:transum}`).
* Three-point corollaries `\eqref{cor:three:tran}`–`\eqref{cor:three:pow}`
  (`implications.tex:137–162`):
  `three_point_quadruple_le`, `three_point_rpow_quadruple_le`.
* Real-line corollaries `\eqref{eq:real:quad}`–`\eqref{eq:real:powsymm}`
  (`implications.tex:164–192`):
  `IsZeroConvexConcaveDeriv.add_three_quadruple_le`,
  `IsZeroConvexConcaveDeriv.add_three_quadruple_le_add`,
  `rpow_add_three_quadruple_le`, `rpow_add_three_quadruple_le_add`.
* `\label{cor:ip}` (i)–(iv) (`implications.tex:194–234`):
  `apply_norm_sub_apply_norm_le` (`\ref{cor:ip:a:tran}`),
  `norm_rpow_sub_norm_rpow_le` (`\ref{cor:ip:a:pow}`),
  `apply_norm_add_add_apply_norm_sub_le` (`\ref{cor:ip:b:tran}`),
  `norm_add_rpow_add_norm_sub_rpow_le` (`\ref{cor:ip:b:pow}`).
* Definitions of $A$, $L_\alpha$, $K_\alpha$, $J_\alpha$, $L_{\mathcal{S}_0}$,
  $K_{\mathcal{S}_0}$, $J_{\mathcal{S}_0}$ (`implications.tex:242–268`):
  `cosqPosDistSet`, `powerQuadrupleConstL`, `powerQuadrupleConstK`,
  `powerQuadrupleConstJ`, `classQuadrupleConstL`, `classQuadrupleConstK`,
  `classQuadrupleConstJ`, together with
  `classQuadrupleConstL_eq_sSup_zeroConvexConcaveDerivSet`,
  `classQuadrupleConstK_eq_sSup_zeroConvexConcaveDerivSet`,
  `classQuadrupleConstJ_eq_sSup_zeroConvexConcaveDerivSet`.
* `\label{prp:summary}` (i)–(vi) (`implications.tex:270–359`):
  `powerQuadrupleConstL_eq_of_mem_Icc`,
  `powerQuadrupleConstL_eq_top_of_lt_one`,
  `powerQuadrupleConstL_eq_top_of_two_lt`,
  `powerQuadrupleConstK_eq_two_of_le_one`, `powerQuadrupleConstK_mem_Icc`,
  `powerQuadrupleConstK_eq_top_of_two_lt`,
  `powerQuadrupleConstJ_eq_one_of_le_one`, `powerQuadrupleConstJ_mem_Icc`,
  `powerQuadrupleConstJ_eq_top_of_two_lt`,
  `classQuadrupleConstL_eq_two`, `classQuadrupleConstK_mem_Icc`,
  `classQuadrupleConstJ_mem_Icc`.
* Remark on $\alpha 2^{1 - \alpha}$ (`implications.tex:361–363`):
  `inv_log_two_mem_Icc`, `inv_log_two_mul_two_rpow`,
  `mul_two_rpow_one_sub_mem_Icc`, `isGreatest_mul_two_rpow_one_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Section 5.1: Symmetries -/

/-- Diagonal-symmetrized metric quadruple inequality: for any pseudometric space $Q$, function
$\tau \in \mathcal{S}$, and points $y, z, q, p \in Q$ satisfying
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le 2\, d(q, p)\, d(y, z)$, one has
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2 \min(d(q, p)\, \tau'(d(y, z)),\, d(y, z)\, \tau'(d(q, p)))$, where $\tau'$ denotes
`derivWithin τ (Set.Ici 0)`. -/
theorem quadruple_le_two_mul_min_of_isConvexConcaveDeriv {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * min (dist q p * derivWithin τ (Set.Ici 0) (dist y z))
        (dist y z * derivWithin τ (Set.Ici 0) (dist q p)) := by
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ ?_
  · rw [← mul_assoc]
    exact quadruple_le_two_mul_of_isConvexConcaveDeriv hτ y z q p hcosq
  · have hcosq_swap : dist q y ^ 2 - dist q z ^ 2 - dist p y ^ 2 + dist p z ^ 2 ≤
        2 * dist y z * dist q p := by
      rw [dist_comm q y, dist_comm q z, dist_comm p y, dist_comm p z]
      linarith
    have hswap := quadruple_le_two_mul_of_isConvexConcaveDeriv hτ q p y z hcosq_swap
    rw [dist_comm q y, dist_comm q z, dist_comm p y, dist_comm p z] at hswap
    linarith

/-- Two-sided diagonal-symmetrized metric quadruple inequality: for any pseudometric space $Q$,
function $\tau \in \mathcal{S}$, and points $y, z, q, p \in Q$ satisfying
$|d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2| \le 2\, d(q, p)\, d(y, z)$, one has
$|\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p))| \le
2 \min(d(q, p)\, \tau'(d(y, z)),\, d(y, z)\, \tau'(d(q, p)))$. -/
theorem abs_quadruple_le_two_mul_min_of_isConvexConcaveDeriv {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (y z q p : Q)
    (habs : |dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2| ≤
      2 * dist q p * dist y z) :
    |τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p)| ≤
      2 * min (dist q p * derivWithin τ (Set.Ici 0) (dist y z))
        (dist y z * derivWithin τ (Set.Ici 0) (dist q p)) := by
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  refine abs_le.mpr ⟨?_, quadruple_le_two_mul_min_of_isConvexConcaveDeriv hτ y z q p hhigh⟩
  have hcosq_zy : dist z q ^ 2 - dist z p ^ 2 - dist y q ^ 2 + dist y p ^ 2 ≤
      2 * dist q p * dist z y := by
    rw [dist_comm z y]
    linarith
  have hzy := quadruple_le_two_mul_min_of_isConvexConcaveDeriv hτ z y q p hcosq_zy
  rw [dist_comm z y] at hzy
  linarith

/-! ### Section 5.2: Bounds for the Right-Hand Side -/

/-- For $\tau \in \mathcal{S}_0$ and $x \ge 0$, the right-extended derivative satisfies
$x \tau'(x) \le 2 \tau(x)$. -/
theorem IsZeroConvexConcaveDeriv.mul_derivWithin_le_two_mul {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {x : ℝ} (hx : 0 ≤ x) :
    x * derivWithin τ (Set.Ici 0) x ≤ 2 * τ x := by
  have hb := hτ.isConvexConcaveDeriv.half_sub_mul_add_derivWithin_le_sub le_rfl hx
  have hd0 : 0 ≤ derivWithin τ (Set.Ici 0) 0 := hτ.isConvexConcaveDeriv.derivWithin_nonneg le_rfl
  rw [sub_zero, hτ.map_zero, sub_zero] at hb
  nlinarith

private lemma min_mul_derivWithin_max_le_rpow_ordered {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : β ∈ Set.Icc 0 1) :
    a * derivWithin τ (Set.Ici 0) b ≤
      a ^ β * b ^ (1 - β) * derivWithin τ (Set.Ici 0) (a ^ (1 - β) * b ^ β) := by
  have hb : 0 < b := ha.trans_le hab
  let c : ℝ := (a / b) ^ (1 - β)
  have hc0 : 0 ≤ c := Real.rpow_nonneg (div_nonneg ha.le hb.le) _
  have hc1 : c ≤ 1 :=
    Real.rpow_le_one (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab) (sub_nonneg.mpr hβ.2)
  have hsc := hτ.mul_derivWithin_le_derivWithin_mul_of_le_one hc0 hc1 hb.le
  have hcb : c * b = a ^ (1 - β) * b ^ β := by
    have hb_div : b / b ^ (1 - β) = b ^ β := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hb _).ne', ← Real.rpow_add hb,
        show β + (1 - β) = 1 by ring, Real.rpow_one]
    dsimp only [c]
    rw [Real.div_rpow ha.le hb.le, div_mul_eq_mul_div, mul_div_assoc, hb_div]
  have hac : a ^ β * b ^ (1 - β) * c = a := by
    dsimp only [c]
    rw [Real.div_rpow ha.le hb.le]
    have hb_ne : b ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    calc a ^ β * b ^ (1 - β) * (a ^ (1 - β) / b ^ (1 - β))
        = a ^ β * a ^ (1 - β) * (b ^ (1 - β) / b ^ (1 - β)) := by ring
      _ = a ^ (β + (1 - β)) * 1 := by rw [← Real.rpow_add ha, div_self hb_ne]
      _ = a := by rw [add_sub_cancel, Real.rpow_one, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hsc
    (mul_nonneg (Real.rpow_nonneg ha.le β) (Real.rpow_nonneg hb.le (1 - β)))
  rwa [← mul_assoc, hac, hcb] at hmul

private lemma min_mul_derivWithin_max_le_rpow {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ)
    {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : β ∈ Set.Icc 0 1) :
    min a b * derivWithin τ (Set.Ici 0) (max a b) ≤
      a ^ β * b ^ (1 - β) * derivWithin τ (Set.Ici 0) (a ^ (1 - β) * b ^ β) := by
  have hrhs_nn : 0 ≤ a ^ β * b ^ (1 - β) * derivWithin τ (Set.Ici 0) (a ^ (1 - β) * b ^ β) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
      (hτ.derivWithin_nonneg (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))
  rcases ha.eq_or_lt with rfl | ha_pos
  · rwa [min_eq_left hb, zero_mul]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rwa [min_eq_right ha, zero_mul]
    · rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_right hab]
        exact min_mul_derivWithin_max_le_rpow_ordered hτ ha_pos hab hβ
      · rw [min_eq_right hba, max_eq_left hba]
        have hβ' : 1 - β ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hβ.2, sub_le_self 1 hβ.1⟩
        have h := min_mul_derivWithin_max_le_rpow_ordered hτ hb_pos hba hβ'
        rw [sub_sub_cancel, mul_comm (b ^ (1 - β)) (a ^ β),
          mul_comm (b ^ β) (a ^ (1 - β))] at h
        exact h

/-- Right-hand-side bound (i): for any pseudometric space $Q$, transformation
$\tau \in \mathcal{S}_0$, and points $y, z, q, p \in Q$ satisfying
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le 2\, d(q, p)\, d(y, z)$,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2 \min(d(q, p), d(y, z))\, \tau'(\max(d(q, p), d(y, z)))$. -/
theorem quadruple_le_two_mul_min_derivWithin_max {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * min (dist q p) (dist y z) *
        derivWithin τ (Set.Ici 0) (max (dist q p) (dist y z)) := by
  have hsym := quadruple_le_two_mul_min_of_isConvexConcaveDeriv hτ.isConvexConcaveDeriv y z q p
    hcosq
  rcases le_total (dist q p) (dist y z) with hle | hge
  · rw [min_eq_left hle, max_eq_right hle, mul_assoc]
    exact hsym.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
  · rw [min_eq_right hge, max_eq_left hge, mul_assoc]
    exact hsym.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)

/-- Right-hand-side bound (ii) (weighted geometric mean): for any pseudometric space $Q$,
$\tau \in \mathcal{S}_0$, $\beta \in [0, 1]$, and $y, z, q, p \in Q$ satisfying the four-point
cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2\, d(q, p)^\beta\, d(y, z)^{1 - \beta}\, \tau'(d(q, p)^{1 - \beta}\, d(y, z)^\beta)$. -/
theorem quadruple_le_two_mul_rpow_derivWithin {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * dist q p ^ β * dist y z ^ (1 - β) *
        derivWithin τ (Set.Ici 0) (dist q p ^ (1 - β) * dist y z ^ β) := by
  have h1 := quadruple_le_two_mul_min_derivWithin_max hτ y z q p hcosq
  have h2 := min_mul_derivWithin_max_le_rpow hτ.isConvexConcaveDeriv
    (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := y) (y := z)) hβ
  linarith

/-- Right-hand-side bound (iii) (weighted arithmetic mean): for any pseudometric space $Q$,
$\tau \in \mathcal{S}_0$, $\beta \in [0, 1]$, and $y, z, q, p \in Q$ satisfying the four-point
cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2 (\beta\, d(q, p) + (1 - \beta)\, d(y, z))\, \tau'((1 - \beta)\, d(q, p) + \beta\, d(y, z))$. -/
theorem quadruple_le_two_mul_convex_derivWithin {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) {β : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * (β * dist q p + (1 - β) * dist y z) *
        derivWithin τ (Set.Ici 0) ((1 - β) * dist q p + β * dist y z) := by
  have hgeo := quadruple_le_two_mul_rpow_derivWithin hτ hβ y z q p hcosq
  have ham1 := Real.geom_mean_le_arith_mean2_weighted hβ.1 (sub_nonneg.mpr hβ.2)
    (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := y) (y := z)) (add_sub_cancel β 1)
  have ham2 := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ.2) hβ.1
    (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := y) (y := z)) (sub_add_cancel 1 β)
  have harg_nn : 0 ≤ dist q p ^ (1 - β) * dist y z ^ β :=
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have hd_mono := hτ.isConvexConcaveDeriv.monotoneOn_derivWithin harg_nn
    (harg_nn.trans ham2) ham2
  have hprod := mul_le_mul ham1 hd_mono
    (hτ.isConvexConcaveDeriv.derivWithin_nonneg harg_nn)
    (add_nonneg (mul_nonneg hβ.1 dist_nonneg) (mul_nonneg (sub_nonneg.mpr hβ.2) dist_nonneg))
  linarith

/-- Right-hand-side bound (iv) (geometric mean): for any pseudometric space $Q$,
$\tau \in \mathcal{S}_0$, and $y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2 \sqrt{d(q, p)\, d(y, z)}\, \tau'(\sqrt{d(q, p)\, d(y, z)})$. -/
theorem quadruple_le_two_mul_sqrt_derivWithin {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * √(dist q p * dist y z) * derivWithin τ (Set.Ici 0) √(dist q p * dist y z) := by
  have h := quadruple_le_two_mul_rpow_derivWithin hτ
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1) y z q p hcosq
  have hsq : dist q p ^ (1 / 2 : ℝ) * dist y z ^ (1 / 2 : ℝ) = √(dist q p * dist y z) := by
    rw [← Real.mul_rpow dist_nonneg dist_nonneg, ← Real.sqrt_eq_rpow]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc 2, hsq] at h
  exact h

/-- Right-hand-side bound (v) (arithmetic mean): for any pseudometric space $Q$,
$\tau \in \mathcal{S}_0$, and $y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
(d(q, p) + d(y, z))\, \tau'((d(q, p) + d(y, z)) / 2)$. -/
theorem quadruple_le_add_mul_derivWithin_half {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      (dist q p + dist y z) * derivWithin τ (Set.Ici 0) ((dist q p + dist y z) / 2) := by
  have h := quadruple_le_two_mul_convex_derivWithin hτ
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1) y z q p hcosq
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show 2 * (1 / 2 * dist q p + 1 / 2 * dist y z) = dist q p + dist y z by ring,
    show 1 / 2 * dist q p + 1 / 2 * dist y z = (dist q p + dist y z) / 2 by ring] at h
  exact h

/-- Right-hand-side bound (vi): for any pseudometric space $Q$, $\tau \in \mathcal{S}_0$, and
$y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
4 \tau(\sqrt{d(q, p)\, d(y, z)})$. -/
theorem quadruple_le_four_mul_apply_sqrt {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      4 * τ √(dist q p * dist y z) := by
  have h1 := quadruple_le_two_mul_sqrt_derivWithin hτ y z q p hcosq
  have h2 := hτ.mul_derivWithin_le_two_mul (Real.sqrt_nonneg (dist q p * dist y z))
  linarith

/-- Right-hand-side bound (vii): for any pseudometric space $Q$, $\tau \in \mathcal{S}_0$, and
$y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
4 \tau((d(q, p) + d(y, z)) / 2)$. -/
theorem quadruple_le_four_mul_apply_half_add {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      4 * τ ((dist q p + dist y z) / 2) := by
  have h1 := quadruple_le_add_mul_derivWithin_half hτ y z q p hcosq
  have h2 := hτ.mul_derivWithin_le_two_mul
    (div_nonneg (add_nonneg (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := y) (y := z)))
      zero_le_two)
  linarith

/-- Right-hand-side bound (viii): for any pseudometric space $Q$, $\tau \in \mathcal{S}_0$, and
$y, z, q, p \in Q$ satisfying the four-point cosq condition,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
2 \tau(d(q, p)) + 2 \tau(d(y, z))$. -/
theorem quadruple_le_two_mul_add_two_mul {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * τ (dist q p) + 2 * τ (dist y z) := by
  have h1 := quadruple_le_four_mul_apply_half_add hτ y z q p hcosq
  have hconv := hτ.isConvexConcaveDeriv.convexOn.2
    (dist_nonneg (x := q) (y := p)) (dist_nonneg (x := y) (y := z))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [show 1 / 2 * dist q p + 1 / 2 * dist y z = (dist q p + dist y z) / 2 by ring] at hconv
  linarith

/-! ### Section 5.3: Corollaries for Special Cases -/

private lemma three_point_cosq {Q : Type*} [PseudoMetricSpace Q] (y q p : Q) :
    dist y q ^ 2 - dist y p ^ 2 - dist q q ^ 2 + dist q p ^ 2 ≤
      2 * dist q p * dist y q := by
  have ht1 : dist y q ≤ dist y p + dist q p := by
    simpa only [dist_comm p q] using dist_triangle y p q
  have ht2 : dist q p ≤ dist y q + dist y p := by
    simpa only [dist_comm q y] using dist_triangle q y p
  rw [dist_self]
  nlinarith [dist_nonneg (x := y) (y := p)]

/-- Three-point metric inequality: for any pseudometric space $Q$, $\tau \in \mathcal{S}_0$, and
points $y, q, p \in Q$,
$\tau(d(y, q)) - \tau(d(y, p)) + \tau(d(q, p)) \le 2\, d(q, p)\, \tau'(d(y, q))$. -/
theorem three_point_quadruple_le {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y q p : Q) :
    τ (dist y q) - τ (dist y p) + τ (dist q p) ≤
      2 * dist q p * derivWithin τ (Set.Ici 0) (dist y q) := by
  have h := quadruple_le_two_mul_of_isConvexConcaveDeriv hτ.isConvexConcaveDeriv y q q p
    (three_point_cosq y q p)
  rw [dist_self, hτ.map_zero, sub_zero] at h
  exact h

/-- Three-point power metric inequality: for any pseudometric space $Q$, $\alpha \in [1, 2]$, and
points $y, q, p \in Q$,
$d(y, q)^\alpha - d(y, p)^\alpha + d(q, p)^\alpha \le
\alpha 2^{2 - \alpha}\, d(q, p)\, d(y, q)^{\alpha - 1}$. -/
theorem three_point_rpow_quadruple_le {Q : Type*} [PseudoMetricSpace Q]
    {α : ℝ} (hα : α ∈ Set.Icc 1 2) (y q p : Q) :
    dist y q ^ α - dist y p ^ α + dist q p ^ α ≤
      α * 2 ^ (2 - α) * dist q p * dist y q ^ (α - 1) := by
  have h := rpow_quadruple_le hα y q q p (three_point_cosq y q p)
  rw [dist_self, Real.zero_rpow (zero_lt_one.trans_le hα.1).ne', sub_zero] at h
  exact h

private lemma add_three_dists {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    dist (0 : ℝ) (a + b + c) = a + b + c ∧
      dist (0 : ℝ) (a + b) = a + b ∧
      dist a (a + b + c) = b + c ∧
      dist a (a + b) = b ∧
      dist (a + b + c) (a + b) = c ∧
      dist (0 : ℝ) a = a := by
  simp only [Real.dist_eq, zero_sub, abs_neg]
  exact ⟨abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    by rw [show a - (a + b + c) = -(b + c) by ring, abs_neg, abs_of_nonneg (by positivity)],
    by rw [show a - (a + b) = -b by ring, abs_neg, abs_of_nonneg hb],
    by rw [show a + b + c - (a + b) = c by ring, abs_of_nonneg hc],
    abs_of_nonneg ha⟩

/-- Real-line quadruple inequality: for $\tau \in \mathcal{S}_0$ and $a, b, c \ge 0$,
$\tau(a + b + c) - \tau(a + b) - \tau(b + c) + \tau(b) \le 2 c \tau'(a)$. -/
theorem IsZeroConvexConcaveDeriv.add_three_quadruple_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    τ (a + b + c) - τ (a + b) - τ (b + c) + τ b ≤
      2 * c * derivWithin τ (Set.Ici 0) a := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := add_three_dists ha hb hc
  have h := quadruple_le_two_mul_of_isConvexConcaveDeriv hτ.isConvexConcaveDeriv
    (0 : ℝ) a (a + b + c) (a + b) (by rw [hd0, hd1, hd2, hd3, hd4, hd5]; linarith)
  rwa [hd0, hd1, hd2, hd3, hd4, hd5] at h

/-- Symmetric real-line quadruple inequality: for $\tau \in \mathcal{S}_0$ and $a, b, c \ge 0$,
$\tau(a + b + c) - \tau(a + b) - \tau(b + c) + \tau(b) \le \tau(c) + \tau(a)$. -/
theorem IsZeroConvexConcaveDeriv.add_three_quadruple_le_add {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    τ (a + b + c) - τ (a + b) - τ (b + c) + τ b ≤ τ c + τ a := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := add_three_dists ha hb hc
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 0]
  have hv : ∀ s t : ℝ, dist (v s) (v t) = dist s t := fun s t ↦ by
    change dist (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[t, 0] = dist s t
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have h := quadruple_le_add_of_innerProductSpace hτ
    (v 0) (v a) (v (a + b + c)) (v (a + b))
  rwa [hv, hv, hv, hv, hv, hv, hd0, hd1, hd2, hd3, hd4, hd5] at h

/-- Real-line power quadruple inequality: for $\alpha \in [1, 2]$ and $a, b, c \ge 0$,
$(a + b + c)^\alpha - (a + b)^\alpha - (b + c)^\alpha + b^\alpha \le
\alpha 2^{2 - \alpha} c a^{\alpha - 1}$. -/
theorem rpow_add_three_quadruple_le {α a b c : ℝ} (hα : α ∈ Set.Icc 1 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ α - (a + b) ^ α - (b + c) ^ α + b ^ α ≤
      α * 2 ^ (2 - α) * c * a ^ (α - 1) := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := add_three_dists ha hb hc
  have h := rpow_quadruple_le hα (0 : ℝ) a (a + b + c) (a + b)
    (by rw [hd0, hd1, hd2, hd3, hd4, hd5]; linarith)
  rwa [hd0, hd1, hd2, hd3, hd4, hd5] at h

/-- Symmetric real-line power quadruple inequality: for $\alpha \in [1, 2]$ and $a, b, c \ge 0$,
$(a + b + c)^\alpha - (a + b)^\alpha - (b + c)^\alpha + b^\alpha \le c^\alpha + a^\alpha$. -/
theorem rpow_add_three_quadruple_le_add {α a b c : ℝ} (hα : α ∈ Set.Icc 1 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ α - (a + b) ^ α - (b + c) ^ α + b ^ α ≤ c ^ α + a ^ α :=
  (isZeroConvexConcaveDeriv_rpow hα).add_three_quadruple_le_add ha hb hc

/-- Norm difference bound in a real inner product space: for $\tau \in \mathcal{S}_0$ and
$u, v \in V$, $\tau(\|u\|) - \tau(\|v\|) \le \|u - v\|\, \tau'(\|u + v\|)$. -/
theorem apply_norm_sub_apply_norm_le {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (u v : V) :
    τ ‖u‖ - τ ‖v‖ ≤ ‖u - v‖ * derivWithin τ (Set.Ici 0) ‖u + v‖ := by
  have h := (isCosqQuadruple_of_innerProductSpace (0 : V) (u + v) u v).quadruple_le_two_mul
    hτ.isConvexConcaveDeriv
  simp only [dist_eq_norm, zero_sub, norm_neg, add_sub_cancel_left, add_sub_cancel_right] at h
  linarith

/-- Power norm difference bound in a real inner product space: for $\alpha \in [1, 2]$ and
$u, v \in V$,
$\|u\|^\alpha - \|v\|^\alpha \le \alpha 2^{1 - \alpha} \|u - v\| \|u + v\|^{\alpha - 1}$. -/
theorem norm_rpow_sub_norm_rpow_le {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α : ℝ} (hα : α ∈ Set.Icc 1 2) (u v : V) :
    ‖u‖ ^ α - ‖v‖ ^ α ≤ α * 2 ^ (1 - α) * ‖u - v‖ * ‖u + v‖ ^ (α - 1) := by
  have h := (isCosqQuadruple_of_innerProductSpace (0 : V) (u + v) u v).rpow_quadruple_le hα
  simp only [dist_eq_norm, zero_sub, norm_neg, add_sub_cancel_left, add_sub_cancel_right] at h
  have h2 : (2 : ℝ) ^ (2 - α) = 2 * (2 : ℝ) ^ (1 - α) := by
    rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [h2] at h
  linarith

/-- Generalized parallelogram inequality in a real inner product space: for
$\tau \in \mathcal{S}_0$ and $u, v \in V$,
$\tau(\|u + v\|) + \tau(\|u - v\|) \le 2 \tau(\|u\|) + 2 \tau(\|v\|)$. -/
theorem apply_norm_add_add_apply_norm_sub_le {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (u v : V) :
    τ ‖u + v‖ + τ ‖u - v‖ ≤ 2 * τ ‖u‖ + 2 * τ ‖v‖ := by
  have h := hτ.norm_sub_quadruple_le_add (0 : V) v (u + v) u
  simp only [zero_sub, norm_neg, show v - (u + v) = -u by abel, norm_sub_rev v u,
    add_sub_cancel_left] at h
  linarith

/-- Power parallelogram inequality in a real inner product space: for $\alpha \in [1, 2]$ and
$u, v \in V$, $\|u + v\|^\alpha + \|u - v\|^\alpha \le 2 \|u\|^\alpha + 2 \|v\|^\alpha$. -/
theorem norm_add_rpow_add_norm_sub_rpow_le {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α : ℝ} (hα : α ∈ Set.Icc 1 2) (u v : V) :
    ‖u + v‖ ^ α + ‖u - v‖ ^ α ≤ 2 * ‖u‖ ^ α + 2 * ‖v‖ ^ α :=
  apply_norm_add_add_apply_norm_sub_le (isZeroConvexConcaveDeriv_rpow hα) u v

/-! ### Section 5.4: Quadruple Constants and Remark -/

/-- The set $A \subset (0, \infty)^6$ of strictly positive six-distance vectors
$(d(y, q), d(y, p), d(z, q), d(z, p), d(q, p), d(y, z))$ realized by four points $y, z, q, p$ in a
metric space satisfying `IsCosqQuadruple y z q p`. -/
def cosqPosDistSet : Set (Fin 6 → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
    x 0 = dist y q ∧ x 1 = dist y p ∧ x 2 = dist z q ∧ x 3 = dist z p ∧
    x 4 = dist q p ∧ x 5 = dist y z ∧ IsCosqQuadruple y z q p}

theorem cosqPosDistSet_def :
    cosqPosDistSet =
      {x | (∀ i, 0 < x i) ∧ ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
        x 0 = dist y q ∧ x 1 = dist y p ∧ x 2 = dist z q ∧ x 3 = dist z p ∧
        x 4 = dist q p ∧ x 5 = dist y z ∧ IsCosqQuadruple y z q p} := by
  rfl

@[simp, grind =]
theorem mem_cosqPosDistSet_iff {x : Fin 6 → ℝ} :
    x ∈ cosqPosDistSet ↔
      (∀ i, 0 < x i) ∧ ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
        x 0 = dist y q ∧ x 1 = dist y p ∧ x 2 = dist z q ∧ x 3 = dist z p ∧
        x 4 = dist q p ∧ x 5 = dist y z ∧ IsCosqQuadruple y z q p :=
  Iff.rfl

/-- Any four pairwise distinct points satisfying `IsCosqQuadruple` in an arbitrary metric space
(in any universe) induce a distance vector in `cosqPosDistSet`. -/
theorem mem_cosqPosDistSet_of_metricSpace {Q : Type*} [MetricSpace Q] {y z q p : Q}
    (hyz : y ≠ z) (hyq : y ≠ q) (hyp : y ≠ p) (hzq : z ≠ q) (hzp : z ≠ p) (hqp : q ≠ p)
    (hcosq : IsCosqQuadruple y z q p) :
    ![dist y q, dist y p, dist z q, dist z p, dist q p, dist y z] ∈ cosqPosDistSet := by
  let f : Fin 4 → Q := ![y, z, q, p]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  let ms : MetricSpace (Fin 4) := MetricSpace.induced f hinj inferInstance
  refine ⟨fun i ↦ ?_, Fin 4, ms, 0, 1, 2, 3, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · fin_cases i <;> exact dist_pos.mpr (by assumption)
  · rw [@isCosqQuadruple_iff (Fin 4) ms.toPseudoMetricSpace]
    exact isCosqQuadruple_iff.mp hcosq

private lemma collinear_eps_mem_cosqPosDistSet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ![1, ε, ε, 1, 1 - ε, 1 + ε] ∈ cosqPosDistSet := by
  have hm := mem_cosqPosDistSet_of_metricSpace (Q := ℝ)
    (y := 0) (z := 1 + ε) (q := 1) (p := ε)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  · have hd0 : dist (0 : ℝ) 1 = 1 := by simp
    have hd1 : dist (0 : ℝ) ε = ε := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hε0]
    have hd2 : dist (1 + ε) 1 = ε := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
    have hd3 : dist (1 + ε) ε = 1 := by simp
    have hd4 : dist (1 : ℝ) ε = 1 - ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hd5 : dist (0 : ℝ) (1 + ε) = 1 + ε := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
    rwa [hd0, hd1, hd2, hd3, hd4, hd5] at hm
  · rw [isCosqQuadruple_iff]
    simp only [Real.dist_eq, zero_sub, abs_neg, add_sub_cancel_left, add_sub_cancel_right]
    rw [abs_one, abs_of_pos hε0, abs_of_pos (by linarith : 0 < 1 - ε),
      abs_of_pos (by linarith : 0 < 1 + ε)]
    linarith

/-- The set `cosqPosDistSet` is nonempty. -/
theorem cosqPosDistSet_nonempty : cosqPosDistSet.Nonempty :=
  ⟨![1, 1 / 2, 1 / 2, 1, 1 - 1 / 2, 1 + 1 / 2],
    collinear_eps_mem_cosqPosDistSet (by norm_num) (by norm_num)⟩

/-- Supremal asymmetric power quadruple constant
$L_\alpha = \sup_{x \in A} (x_0^\alpha - x_1^\alpha - x_2^\alpha + x_3^\alpha) /
(x_4 x_5^{\alpha - 1})$ valued in `EReal`. -/
noncomputable def powerQuadrupleConstL (α : ℝ) : EReal :=
  sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) / (x 4 * x 5 ^ (α - 1)) : ℝ) : EReal) |
    x ∈ cosqPosDistSet}

theorem powerQuadrupleConstL_def (α : ℝ) :
    powerQuadrupleConstL α =
      sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) / (x 4 * x 5 ^ (α - 1)) : ℝ) : EReal) |
        x ∈ cosqPosDistSet} := by
  rfl

/-- Supremal geometric-mean power quadruple constant
$K_\alpha = \sup_{x \in A} (x_0^\alpha - x_1^\alpha - x_2^\alpha + x_3^\alpha) /
(x_4^{\alpha / 2} x_5^{\alpha / 2})$ valued in `EReal`. -/
noncomputable def powerQuadrupleConstK (α : ℝ) : EReal :=
  sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) /
    (x 4 ^ (α / 2) * x 5 ^ (α / 2)) : ℝ) : EReal) | x ∈ cosqPosDistSet}

theorem powerQuadrupleConstK_def (α : ℝ) :
    powerQuadrupleConstK α =
      sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) /
        (x 4 ^ (α / 2) * x 5 ^ (α / 2)) : ℝ) : EReal) | x ∈ cosqPosDistSet} := by
  rfl

/-- Supremal symmetric-sum power quadruple constant
$J_\alpha = \sup_{x \in A} (x_0^\alpha - x_1^\alpha - x_2^\alpha + x_3^\alpha) /
(x_4^\alpha + x_5^\alpha)$ valued in `EReal`. -/
noncomputable def powerQuadrupleConstJ (α : ℝ) : EReal :=
  sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) / (x 4 ^ α + x 5 ^ α) : ℝ) : EReal) |
    x ∈ cosqPosDistSet}

theorem powerQuadrupleConstJ_def (α : ℝ) :
    powerQuadrupleConstJ α =
      sSup {(((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) / (x 4 ^ α + x 5 ^ α) : ℝ) : EReal) |
        x ∈ cosqPosDistSet} := by
  rfl

/-- Supremal asymmetric quadruple constant $L_{\mathcal{S}_0}$ over nonzero transformations
$\tau \in \mathcal{S}_0$ and $x \in A$, where `x 4 * deriv τ (x 5) > 0` holds unconditionally. -/
noncomputable def classQuadrupleConstL : EReal :=
  sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
    ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
    r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
      (x 4 * deriv τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}}

theorem classQuadrupleConstL_def :
    classQuadrupleConstL =
      sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
        ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          (x 4 * deriv τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rfl

/-- Supremal geometric-mean quadruple constant $K_{\mathcal{S}_0}$ over nonzero transformations
$\tau \in \mathcal{S}_0$ and $x \in A$, where `τ √(x 4 * x 5) > 0` holds unconditionally. -/
noncomputable def classQuadrupleConstK : EReal :=
  sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
    ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
    r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
      τ √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet}}

theorem classQuadrupleConstK_def :
    classQuadrupleConstK =
      sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
        ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          τ √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rfl

/-- Supremal symmetric-sum quadruple constant $J_{\mathcal{S}_0}$ over nonzero transformations
$\tau \in \mathcal{S}_0$ and $x \in A$, where `τ (x 4) + τ (x 5) > 0` holds unconditionally. -/
noncomputable def classQuadrupleConstJ : EReal :=
  sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
    ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
    r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
      (τ (x 4) + τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}}

theorem classQuadrupleConstJ_def :
    classQuadrupleConstJ =
      sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
        ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          (τ (x 4) + τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rfl

/-! #### Evaluation of $L_\alpha$, $K_\alpha$, and $J_\alpha$ -/

private lemma ereal_eq_top_of_forall_le {u : EReal} (h : ∀ M : ℝ, (M : EReal) ≤ u) : u = ⊤ := by
  induction u with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe 0))
  | coe r => exact absurd (h (r + 1)) (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  | top => rfl

private lemma vec6_le_powerQuadrupleConstL (α : ℝ) {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hx : ![a₀, a₁, a₂, a₃, a₄, a₅] ∈ cosqPosDistSet) :
    (((a₀ ^ α - a₁ ^ α - a₂ ^ α + a₃ ^ α) / (a₄ * a₅ ^ (α - 1)) : ℝ) : EReal) ≤
      powerQuadrupleConstL α := by
  rw [powerQuadrupleConstL_def]
  exact le_sSup ⟨![a₀, a₁, a₂, a₃, a₄, a₅], hx, rfl⟩

private lemma vec6_le_powerQuadrupleConstK (α : ℝ) {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hx : ![a₀, a₁, a₂, a₃, a₄, a₅] ∈ cosqPosDistSet) :
    (((a₀ ^ α - a₁ ^ α - a₂ ^ α + a₃ ^ α) / (a₄ ^ (α / 2) * a₅ ^ (α / 2)) : ℝ) : EReal) ≤
      powerQuadrupleConstK α := by
  rw [powerQuadrupleConstK_def]
  exact le_sSup ⟨![a₀, a₁, a₂, a₃, a₄, a₅], hx, rfl⟩

private lemma vec6_le_powerQuadrupleConstJ (α : ℝ) {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hx : ![a₀, a₁, a₂, a₃, a₄, a₅] ∈ cosqPosDistSet) :
    (((a₀ ^ α - a₁ ^ α - a₂ ^ α + a₃ ^ α) / (a₄ ^ α + a₅ ^ α) : ℝ) : EReal) ≤
      powerQuadrupleConstJ α := by
  rw [powerQuadrupleConstJ_def]
  exact le_sSup ⟨![a₀, a₁, a₂, a₃, a₄, a₅], hx, rfl⟩

private lemma isQuadrupleTransformationWith_rpow_of_powerQuadrupleConstL_le {α M : ℝ}
    (hα : 0 < α) (hle : powerQuadrupleConstL α ≤ (M : EReal)) :
    IsQuadrupleTransformationWith (fun t : ℝ ↦ t ^ α) (max 0 (M / α)) := by
  rw [isQuadrupleTransformationWith_iff]
  refine ⟨fun t (ht : 0 < t) ↦
    (Real.differentiableAt_rpow_const_of_ne α ht.ne').differentiableWithinAt,
    le_max_left 0 (M / α), fun Q _ y z q p hinj hcosq ↦ ?_⟩
  have hne : ∀ (i j : Fin 4), i ≠ j → ![y, z, q, p] i ≠ ![y, z, q, p] j :=
    fun i j hij h ↦ hij (hinj h)
  have hyz : y ≠ z := hne 0 1 (by decide)
  have hyq : y ≠ q := hne 0 2 (by decide)
  have hyp : y ≠ p := hne 0 3 (by decide)
  have hzq : z ≠ q := hne 1 2 (by decide)
  have hzp : z ≠ p := hne 1 3 (by decide)
  have hqp : q ≠ p := hne 2 3 (by decide)
  have hx := mem_cosqPosDistSet_of_metricSpace hyz hyq hyp hzq hzp hqp
    (isCosqQuadruple_iff.mpr hcosq)
  have hx_real : (dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α) /
      (dist q p * dist y z ^ (α - 1)) ≤ M :=
    EReal.coe_le_coe_iff.mp ((vec6_le_powerQuadrupleConstL α hx).trans hle)
  have hden_pos : 0 < dist q p * dist y z ^ (α - 1) :=
    mul_pos (dist_pos.mpr hqp) (Real.rpow_pos_of_pos (dist_pos.mpr hyz) _)
  have hmul := (div_le_iff₀ hden_pos).mp hx_real
  have hd : deriv (fun t : ℝ ↦ t ^ α) (dist y z) = α * dist y z ^ (α - 1) :=
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl (dist_pos.mpr hyz).ne')).deriv
  rw [hd]
  have hprod : (M / α) * dist q p * (α * dist y z ^ (α - 1)) ≤
      max 0 (M / α) * dist q p * (α * dist y z ^ (α - 1)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 0 (M / α)) dist_nonneg)
      (mul_nonneg hα.le (Real.rpow_nonneg dist_nonneg _))
  have hid : M * (dist q p * dist y z ^ (α - 1)) =
      (M / α) * dist q p * (α * dist y z ^ (α - 1)) := by field_simp [hα.ne']
  linarith

private lemma powerQuadrupleConstL_ne_bot (α : ℝ) : powerQuadrupleConstL α ≠ ⊥ := by
  obtain ⟨x, hx⟩ := cosqPosDistSet_nonempty
  have hle : (((x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α) /
      (x 4 * x 5 ^ (α - 1)) : ℝ) : EReal) ≤ powerQuadrupleConstL α := by
    rw [powerQuadrupleConstL_def]
    exact le_sSup ⟨x, hx, rfl⟩
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'

/-- For every $\alpha \in [1, 2]$, $L_\alpha = \alpha 2^{2 - \alpha}$. -/
theorem powerQuadrupleConstL_eq_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    powerQuadrupleConstL α = ((α * 2 ^ (2 - α) : ℝ) : EReal) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have hub : powerQuadrupleConstL α ≤ ((α * 2 ^ (2 - α) : ℝ) : EReal) := by
    rw [powerQuadrupleConstL_def]
    refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx_pos, Q, ms, y, z, q, p, hd0, hd1, hd2, hd3, hd4, hd5, hcosq⟩ :=
      mem_cosqPosDistSet_iff.mp hx
    rw [EReal.coe_le_coe_iff, div_le_iff₀ (mul_pos (hx_pos 4) (Real.rpow_pos_of_pos (hx_pos 5) _))]
    rw [hd0, hd1, hd2, hd3, hd4, hd5, ← mul_assoc]
    exact @IsCosqQuadruple.rpow_quadruple_le Q ms.toPseudoMetricSpace y z q p hcosq α hα
  refine le_antisymm hub ?_
  have hne_top : powerQuadrupleConstL α ≠ ⊤ :=
    (lt_of_le_of_lt hub (EReal.coe_lt_top _)).ne
  set M : ℝ := (powerQuadrupleConstL α).toReal
  have hcoe : (M : EReal) = powerQuadrupleConstL α :=
    EReal.coe_toReal hne_top (powerQuadrupleConstL_ne_bot α)
  have htr := isQuadrupleTransformationWith_rpow_of_powerQuadrupleConstL_le hα_pos hcoe.ge
  have hqc : (2 : ℝ) ^ (2 - α) ≤ max 0 (M / α) := by
    rw [← quadrupleConstant_rpow hα]
    exact quadrupleConstant_le htr
  have h2_pos : (0 : ℝ) < 2 ^ (2 - α) := Real.rpow_pos_of_pos two_pos _
  have hmax_eq : max 0 (M / α) = M / α := by
    rcases le_total 0 (M / α) with h | h
    · exact max_eq_right h
    · exfalso; rw [max_eq_left h] at hqc; linarith
  rw [hmax_eq, le_div_iff₀ hα_pos, mul_comm] at hqc
  rw [← hcoe, EReal.coe_le_coe_iff]
  exact hqc

/-- For $0 < \alpha < 1$, $L_\alpha = \infty$. -/
theorem powerQuadrupleConstL_eq_top_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    powerQuadrupleConstL α = ⊤ := by
  by_contra hne_top
  set M : ℝ := (powerQuadrupleConstL α).toReal
  have hcoe : (M : EReal) = powerQuadrupleConstL α :=
    EReal.coe_toReal hne_top (powerQuadrupleConstL_ne_bot α)
  exact not_isQuadrupleTransformation_rpow_of_lt_one hα0 hα1
    ⟨max 0 (M / α), isQuadrupleTransformationWith_rpow_of_powerQuadrupleConstL_le hα0 hcoe.ge⟩

/-- For $\alpha > 2$, $L_\alpha = \infty$. -/
theorem powerQuadrupleConstL_eq_top_of_two_lt {α : ℝ} (hα : 2 < α) :
    powerQuadrupleConstL α = ⊤ := by
  by_contra hne_top
  have hα0 : 0 < α := by linarith
  set M : ℝ := (powerQuadrupleConstL α).toReal
  have hcoe : (M : EReal) = powerQuadrupleConstL α :=
    EReal.coe_toReal hne_top (powerQuadrupleConstL_ne_bot α)
  exact not_isQuadrupleTransformation_rpow_of_two_lt hα
    ⟨max 0 (M / α), isQuadrupleTransformationWith_rpow_of_powerQuadrupleConstL_le hα0 hcoe.ge⟩

private lemma tendsto_inv_add_two : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

private lemma two_le_powerQuadrupleConstK {α : ℝ} (hα : 0 < α) :
    (2 : EReal) ≤ powerQuadrupleConstK α := by
  let ε : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε1 : ∀ n, ε n < 1 := fun n ↦ by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hseq_le : ∀ n : ℕ, ((2 - 2 * (ε n) ^ α : ℝ) : EReal) ≤ powerQuadrupleConstK α := by
    intro n
    have hmem := vec6_le_powerQuadrupleConstK α (collinear_eps_mem_cosqPosDistSet (hε0 n) (hε1 n))
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hmem
    rw [Real.one_rpow]
    have hden_pos : 0 < (1 - ε n) ^ (α / 2) * (1 + ε n) ^ (α / 2) :=
      mul_pos (Real.rpow_pos_of_pos (by linarith [hε1 n]) _)
        (Real.rpow_pos_of_pos (by linarith [hε0 n]) _)
    have hden_le : (1 - ε n) ^ (α / 2) * (1 + ε n) ^ (α / 2) ≤ 1 := by
      rw [← Real.mul_rpow (by linarith [hε1 n]) (by linarith [hε0 n])]
      exact Real.rpow_le_one (by nlinarith [hε0 n, hε1 n]) (by nlinarith [hε0 n]) (by positivity)
    have hnum_nn : 0 ≤ 2 - 2 * (ε n) ^ α := by
      have : (ε n) ^ α ≤ 1 := Real.rpow_le_one (hε0 n).le (hε1 n).le hα.le
      linarith
    rw [le_div_iff₀ hden_pos]
    calc (2 - 2 * (ε n) ^ α) * ((1 - ε n) ^ (α / 2) * (1 + ε n) ^ (α / 2))
        ≤ (2 - 2 * (ε n) ^ α) * 1 := mul_le_mul_of_nonneg_left hden_le hnum_nn
      _ = 1 - (ε n) ^ α - (ε n) ^ α + 1 := by ring
  have htend_rpow : Tendsto (fun n ↦ (ε n) ^ α) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using
      ((Real.continuous_rpow_const hα.le).tendsto 0).comp tendsto_inv_add_two
  have htend_num : Tendsto (fun n ↦ (2 - 2 * (ε n) ^ α : ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul htend_rpow)
  have h2_coe : ((2 : ℝ) : EReal) = 2 := by norm_cast
  have htend_ereal :
      Tendsto (fun n ↦ ((2 - 2 * (ε n) ^ α : ℝ) : EReal)) atTop (𝓝 (2 : EReal)) := by
    rw [← h2_coe]
    exact EReal.tendsto_coe.mpr htend_num
  exact le_of_tendsto htend_ereal (Eventually.of_forall hseq_le)

private lemma one_le_powerQuadrupleConstJ {α : ℝ} (hα : 0 < α) :
    (1 : EReal) ≤ powerQuadrupleConstJ α := by
  let ε : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ)
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε1 : ∀ n, ε n < 1 := fun n ↦ by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hseq_le : ∀ n : ℕ,
      (((2 - 2 * (ε n) ^ α) / ((1 - ε n) ^ α + (1 + ε n) ^ α) : ℝ) : EReal) ≤
        powerQuadrupleConstJ α := by
    intro n
    have hmem := vec6_le_powerQuadrupleConstJ α (collinear_eps_mem_cosqPosDistSet (hε0 n) (hε1 n))
    refine (EReal.coe_le_coe_iff.mpr ?_).trans hmem
    rw [Real.one_rpow]
    exact le_of_eq (by ring)
  have hc_rpow : Continuous fun t : ℝ ↦ t ^ α := Real.continuous_rpow_const hα.le
  have ht0 : Tendsto ε atTop (𝓝 0) := tendsto_inv_add_two
  have htend_num : Tendsto (fun n ↦ 2 - 2 * (ε n) ^ α) atTop (𝓝 2) := by
    have htr : Tendsto (fun n ↦ (ε n) ^ α) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using (hc_rpow.tendsto 0).comp ht0
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul htr)
  have htend_den : Tendsto (fun n ↦ (1 - ε n) ^ α + (1 + ε n) ^ α) atTop (𝓝 2) := by
    have hsub : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
    have hadd : Tendsto (fun n ↦ 1 + ε n) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ht0
    have ht1 : Tendsto (fun n ↦ (1 - ε n) ^ α) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using (hc_rpow.tendsto 1).comp hsub
    have ht2 : Tendsto (fun n ↦ (1 + ε n) ^ α) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.one_rpow] using (hc_rpow.tendsto 1).comp hadd
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using ht1.add ht2
  have htend_quot : Tendsto
      (fun n ↦ (2 - 2 * (ε n) ^ α) / ((1 - ε n) ^ α + (1 + ε n) ^ α)) atTop (𝓝 1) := by
    have hq := htend_num.div htend_den two_ne_zero
    rwa [div_self (two_ne_zero (α := ℝ))] at hq
  have h1_coe : ((1 : ℝ) : EReal) = 1 := by norm_cast
  have htend_ereal : Tendsto
      (fun n ↦ (((2 - 2 * (ε n) ^ α) / ((1 - ε n) ^ α + (1 + ε n) ^ α) : ℝ) : EReal))
      atTop (𝓝 (1 : EReal)) := by
    rw [← h1_coe]
    exact EReal.tendsto_coe.mpr htend_quot
  exact le_of_tendsto htend_ereal (Eventually.of_forall hseq_le)

private lemma rpow_quadruple_le_two_mul_min_of_le_one {Q : Type*} [PseudoMetricSpace Q]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (y z q p : Q) :
    dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α ≤
      2 * min (dist q p ^ α) (dist y z ^ α) := by
  have hconc := Real.concaveOn_rpow hα0.le hα1
  have hf0 : (0 : ℝ) ≤ (0 : ℝ) ^ α := (Real.zero_rpow hα0.ne').ge
  have hsubadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ α ≤ u ^ α + v ^ α :=
    fun u v hu hv ↦ apply_add_le_of_concaveOn hconc hf0 hu hv
  rw [mul_min_of_nonneg _ _ zero_le_two]
  refine le_min ?_ ?_
  · have ht1 : dist y q ^ α ≤ dist y p ^ α + dist q p ^ α := by
      have hd : dist y q ≤ dist y p + dist q p := by
        simpa only [dist_comm p q] using dist_triangle y p q
      exact (Real.rpow_le_rpow dist_nonneg hd hα0.le).trans (hsubadd _ _ dist_nonneg dist_nonneg)
    have ht2 : dist z p ^ α ≤ dist z q ^ α + dist q p ^ α :=
      (Real.rpow_le_rpow dist_nonneg (dist_triangle z q p) hα0.le).trans
        (hsubadd _ _ dist_nonneg dist_nonneg)
    linarith
  · have ht1 : dist y q ^ α ≤ dist y z ^ α + dist z q ^ α :=
      (Real.rpow_le_rpow dist_nonneg (dist_triangle y z q) hα0.le).trans
        (hsubadd _ _ dist_nonneg dist_nonneg)
    have ht2 : dist z p ^ α ≤ dist y z ^ α + dist y p ^ α := by
      have hd : dist z p ≤ dist y z + dist y p := by
        simpa only [dist_comm z y] using dist_triangle z y p
      exact (Real.rpow_le_rpow dist_nonneg hd hα0.le).trans (hsubadd _ _ dist_nonneg dist_nonneg)
    linarith

/-- For every $\alpha \in (0, 1]$, $K_\alpha = 2$. -/
theorem powerQuadrupleConstK_eq_two_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    powerQuadrupleConstK α = 2 := by
  refine le_antisymm ?_ (two_le_powerQuadrupleConstK hα0)
  rw [powerQuadrupleConstK_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_pos, Q, ms, y, z, q, p, hd0, hd1, hd2, hd3, hd4, hd5, _⟩ :=
    mem_cosqPosDistSet_iff.mp hx
  have h2_coe : (2 : EReal) = ((2 : ℝ) : EReal) := by norm_cast
  rw [h2_coe, EReal.coe_le_coe_iff,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (hx_pos 4) _) (Real.rpow_pos_of_pos (hx_pos 5) _))]
  have hmin := @rpow_quadruple_le_two_mul_min_of_le_one Q ms.toPseudoMetricSpace α hα0 hα1 y z q p
  rw [← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5] at hmin
  have hsq4 : (x 4 ^ (α / 2)) ^ 2 = x 4 ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hx_pos 4).le, show (α / 2) * 2 = α by ring]
  have hsq5 : (x 5 ^ (α / 2)) ^ 2 = x 5 ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hx_pos 5).le, show (α / 2) * 2 = α by ring]
  have hmin_le : min (x 4 ^ α) (x 5 ^ α) ≤ x 4 ^ (α / 2) * x 5 ^ (α / 2) := by
    rw [← hsq4, ← hsq5]
    rcases le_total (x 4 ^ (α / 2)) (x 5 ^ (α / 2)) with h | h
    · exact (min_le_left _ _).trans (by nlinarith [Real.rpow_pos_of_pos (hx_pos 4) (α / 2)])
    · exact (min_le_right _ _).trans (by nlinarith [Real.rpow_pos_of_pos (hx_pos 5) (α / 2)])
  linarith

/-- For every $\alpha \in (0, 1]$, $J_\alpha = 1$. -/
theorem powerQuadrupleConstJ_eq_one_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    powerQuadrupleConstJ α = 1 := by
  refine le_antisymm ?_ (one_le_powerQuadrupleConstJ hα0)
  rw [powerQuadrupleConstJ_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_pos, Q, ms, y, z, q, p, hd0, hd1, hd2, hd3, hd4, hd5, _⟩ :=
    mem_cosqPosDistSet_iff.mp hx
  have h1_coe : (1 : EReal) = ((1 : ℝ) : EReal) := by norm_cast
  rw [h1_coe, EReal.coe_le_coe_iff,
    div_le_iff₀ (add_pos (Real.rpow_pos_of_pos (hx_pos 4) _) (Real.rpow_pos_of_pos (hx_pos 5) _))]
  have hmin := @rpow_quadruple_le_two_mul_min_of_le_one Q ms.toPseudoMetricSpace α hα0 hα1 y z q p
  rw [← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5] at hmin
  linarith [min_le_left (x 4 ^ α) (x 5 ^ α), min_le_right (x 4 ^ α) (x 5 ^ α)]

private lemma rpow_quadruple_le_geom_of_mem_Icc {x : Fin 6 → ℝ} (hx : x ∈ cosqPosDistSet)
    {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    x 0 ^ α - x 1 ^ α - x 2 ^ α + x 3 ^ α ≤
      α * 2 ^ (2 - α) * (x 4 ^ (α / 2) * x 5 ^ (α / 2)) := by
  obtain ⟨hx_pos, Q, ms, y, z, q, p, hd0, hd1, hd2, hd3, hd4, hd5, hcosq⟩ :=
    mem_cosqPosDistSet_iff.mp hx
  have h_ord : ∀ u v : ℝ, 0 < u → u ≤ v → u * v ^ (α - 1) ≤ u ^ (α / 2) * v ^ (α / 2) := by
    intro u v hu huv
    have hv : 0 < v := hu.trans_le huv
    have hu_split : u ^ (α / 2) * u ^ (1 - α / 2) = u := by
      rw [← Real.rpow_add hu, show α / 2 + (1 - α / 2) = 1 by ring, Real.rpow_one]
    have hv_pow : u ^ (1 - α / 2) ≤ v ^ (1 - α / 2) :=
      Real.rpow_le_rpow hu.le huv (by linarith [hα.2])
    calc u * v ^ (α - 1)
        = (u ^ (α / 2) * u ^ (1 - α / 2)) * v ^ (α - 1) := by rw [hu_split]
      _ = u ^ (α / 2) * (u ^ (1 - α / 2) * v ^ (α - 1)) := by ring
      _ ≤ u ^ (α / 2) * (v ^ (1 - α / 2) * v ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hv_pow (Real.rpow_nonneg hv.le _))
            (Real.rpow_nonneg hu.le _)
      _ = u ^ (α / 2) * v ^ (α / 2) := by
          rw [← Real.rpow_add hv, show 1 - α / 2 + (α - 1) = α / 2 by ring]
  have hK_nn : 0 ≤ α * 2 ^ (2 - α) := mul_nonneg (zero_le_one.trans hα.1) (by positivity)
  rcases le_total (x 4) (x 5) with hle | hge
  · have h1 := @IsCosqQuadruple.rpow_quadruple_le Q ms.toPseudoMetricSpace y z q p hcosq α hα
    rw [← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5, mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h_ord _ _ (hx_pos 4) hle) hK_nn)
  · have hcosq_swap : @IsCosqQuadruple Q ms.toPseudoMetricSpace q p y z := by
      let _ : MetricSpace Q := ms
      rw [isCosqQuadruple_iff] at hcosq ⊢
      rw [dist_comm q y, dist_comm q z, dist_comm p y, dist_comm p z]
      linarith
    have h1 := @IsCosqQuadruple.rpow_quadruple_le Q ms.toPseudoMetricSpace q p y z hcosq_swap α hα
    let _ : MetricSpace Q := ms
    rw [dist_comm q y, dist_comm q z, dist_comm p y, dist_comm p z,
      ← hd0, ← hd1, ← hd2, ← hd3, ← hd4, ← hd5] at h1
    have h2 := mul_le_mul_of_nonneg_left (h_ord _ _ (hx_pos 5) hge) hK_nn
    rw [mul_comm (x 5 ^ (α / 2)) (x 4 ^ (α / 2))] at h2
    linarith

/-- For every $\alpha \in [1, 2]$, $K_\alpha \in [2, \alpha 2^{2 - \alpha}]$. -/
theorem powerQuadrupleConstK_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    powerQuadrupleConstK α ∈ Set.Icc (2 : EReal) ((α * 2 ^ (2 - α) : ℝ) : EReal) := by
  refine ⟨two_le_powerQuadrupleConstK (zero_lt_one.trans_le hα.1), ?_⟩
  rw [powerQuadrupleConstK_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_pos := (mem_cosqPosDistSet_iff.mp hx).1
  rw [EReal.coe_le_coe_iff,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (hx_pos 4) _) (Real.rpow_pos_of_pos (hx_pos 5) _))]
  exact rpow_quadruple_le_geom_of_mem_Icc hx hα

/-- For every $\alpha \in [1, 2]$, $J_\alpha \in [1, \alpha 2^{1 - \alpha}]$. -/
theorem powerQuadrupleConstJ_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    powerQuadrupleConstJ α ∈ Set.Icc (1 : EReal) ((α * 2 ^ (1 - α) : ℝ) : EReal) := by
  refine ⟨one_le_powerQuadrupleConstJ (zero_lt_one.trans_le hα.1), ?_⟩
  rw [powerQuadrupleConstJ_def]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_pos := (mem_cosqPosDistSet_iff.mp hx).1
  rw [EReal.coe_le_coe_iff,
    div_le_iff₀ (add_pos (Real.rpow_pos_of_pos (hx_pos 4) _) (Real.rpow_pos_of_pos (hx_pos 5) _))]
  have hgeom := rpow_quadruple_le_geom_of_mem_Icc hx hα
  have hsq4 : (x 4 ^ (α / 2)) ^ 2 = x 4 ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hx_pos 4).le, show (α / 2) * 2 = α by ring]
  have hsq5 : (x 5 ^ (α / 2)) ^ 2 = x 5 ^ α := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hx_pos 5).le, show (α / 2) * 2 = α by ring]
  have ham : 2 * (x 4 ^ (α / 2) * x 5 ^ (α / 2)) ≤ x 4 ^ α + x 5 ^ α := by
    rw [← hsq4, ← hsq5]
    nlinarith [sq_nonneg (x 4 ^ (α / 2) - x 5 ^ (α / 2))]
  have h2pow : (2 : ℝ) ^ (2 - α) = 2 * (2 : ℝ) ^ (1 - α) := by
    rw [show (2 - α : ℝ) = 1 + (1 - α) by ring, Real.rpow_add two_pos, Real.rpow_one]
  rw [h2pow] at hgeom
  have hK_nn : 0 ≤ α * 2 ^ (1 - α) := mul_nonneg (zero_le_one.trans hα.1) (by positivity)
  nlinarith

private lemma rect_eps_mem_cosqPosDistSet {ε : ℝ} (hε : 0 < ε) :
    ![√(1 + ε ^ 2), 1, 1, √(1 + ε ^ 2), ε, ε] ∈ cosqPosDistSet := by
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[0, ε]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, ε]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hdist (a₁ a₂ b₁ b₂ : ℝ) :
      dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
        √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have hd0 : dist y q = √(1 + ε ^ 2) := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, ε] = √(1 + ε ^ 2)
    rw [hdist]; congr 1; ring
  have hd1 : dist y p = 1 := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1
    rw [hdist]; simp
  have hd2 : dist z q = 1 := by
    change dist (!₂[0, ε] : EuclideanSpace ℝ (Fin 2)) !₂[1, ε] = 1
    rw [hdist]; simp
  have hd3 : dist z p = √(1 + ε ^ 2) := by
    change dist (!₂[0, ε] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = √(1 + ε ^ 2)
    rw [hdist]; congr 1; ring
  have hd4 : dist q p = ε := by
    change dist (!₂[1, ε] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = ε
    rw [hdist]; simp [hε.le]
  have hd5 : dist y z = ε := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, ε] = ε
    rw [hdist]; simp [hε.le]
  have hne {u v : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist u v) : u ≠ v :=
    fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl 0 hd
  have hm := mem_cosqPosDistSet_of_metricSpace
    (hne (by rw [hd5]; exact hε))
    (hne (by rw [hd0]; exact Real.sqrt_pos.mpr (by positivity)))
    (hne (by rw [hd1]; exact zero_lt_one))
    (hne (by rw [hd2]; exact zero_lt_one))
    (hne (by rw [hd3]; exact Real.sqrt_pos.mpr (by positivity)))
    (hne (by rw [hd4]; exact hε))
    (isCosqQuadruple_of_innerProductSpace y z q p)
  rwa [hd0, hd1, hd2, hd3, hd4, hd5] at hm

private lemma exists_rect_eps_rpow_ge {α : ℝ} (hα : 2 < α) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ M * ε ^ α ≤ ε ^ 2 ∧
      2 * ε ^ 2 ≤ √(1 + ε ^ 2) ^ α - (1 : ℝ) ^ α - (1 : ℝ) ^ α + √(1 + ε ^ 2) ^ α := by
  set N : ℝ := max M 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := α - 2
  have hδ : 0 < δ := sub_pos.mpr hα
  set ε : ℝ := N ^ (-(1 / δ))
  have hε : 0 < ε := Real.rpow_pos_of_pos hN_pos _
  have hεN : ε ^ (2 - α) = N := by
    dsimp only [ε]
    rw [← Real.rpow_mul hN_pos.le, show -(1 / δ) * (2 - α) = 1 by
      have : 2 - α = -δ := by dsimp [δ]; ring
      rw [this]; field_simp [hδ.ne'], Real.rpow_one]
  have hM_le : M * ε ^ α ≤ ε ^ 2 := by
    calc M * ε ^ α ≤ N * ε ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.rpow_nonneg hε.le _)
      _ = ε ^ (2 - α) * ε ^ α := by rw [hεN]
      _ = ε ^ 2 := by rw [← Real.rpow_add hε, show 2 - α + α = 2 by ring, Real.rpow_two]
  have hsq : √(1 + ε ^ 2) ^ α = (1 + ε ^ 2) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * α = α / 2 by ring]
  have hge : 1 + ε ^ 2 ≤ (1 + ε ^ 2) ^ (α / 2) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ε))
        (show (1 : ℝ) ≤ α / 2 by linarith)
  exact ⟨ε, hε, hM_le, by rw [hsq, Real.one_rpow]; linarith⟩

/-- For $\alpha > 2$, $K_\alpha = \infty$. -/
theorem powerQuadrupleConstK_eq_top_of_two_lt {α : ℝ} (hα : 2 < α) :
    powerQuadrupleConstK α = ⊤ := by
  refine ereal_eq_top_of_forall_le fun M ↦ ?_
  obtain ⟨ε, hε, hM_le, hnum⟩ := exists_rect_eps_rpow_ge hα M
  refine (EReal.coe_le_coe_iff.mpr ?_).trans
    (vec6_le_powerQuadrupleConstK α (rect_eps_mem_cosqPosDistSet hε))
  rw [← Real.rpow_add hε, add_halves, le_div_iff₀ (Real.rpow_pos_of_pos hε α)]
  linarith [sq_nonneg ε]

/-- For $\alpha > 2$, $J_\alpha = \infty$. -/
theorem powerQuadrupleConstJ_eq_top_of_two_lt {α : ℝ} (hα : 2 < α) :
    powerQuadrupleConstJ α = ⊤ := by
  refine ereal_eq_top_of_forall_le fun M ↦ ?_
  obtain ⟨ε, hε, hM_le, hnum⟩ := exists_rect_eps_rpow_ge hα M
  refine (EReal.coe_le_coe_iff.mpr ?_).trans
    (vec6_le_powerQuadrupleConstJ α (rect_eps_mem_cosqPosDistSet hε))
  rw [show ε ^ α + ε ^ α = 2 * ε ^ α by ring,
    le_div_iff₀ (mul_pos zero_lt_two (Real.rpow_pos_of_pos hε α))]
  linarith

/-! #### Evaluation and bounds for $L_{\mathcal{S}_0}$, $K_{\mathcal{S}_0}$, and
$J_{\mathcal{S}_0}$ -/

private lemma not_eqOn_zero_id : ¬ Set.EqOn (fun t : ℝ ↦ t) 0 (Set.Ici 0) :=
  fun h ↦ one_ne_zero (h (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one))

private lemma classQuadrupleConst_sSup_le (den : (ℝ → ℝ) → (Fin 6 → ℝ) → ℝ) {B : ℝ}
    (hden : ∀ (τ : ℝ → ℝ) (x : Fin 6 → ℝ), IsZeroConvexConcaveDeriv τ →
      ¬ Set.EqOn τ 0 (Set.Ici 0) → (∀ i, 0 < x i) → 0 < den τ x)
    (hbnd : ∀ (Q : Type) [PseudoMetricSpace Q] (τ : ℝ → ℝ),
      IsZeroConvexConcaveDeriv τ → ∀ y z q p : Q, IsCosqQuadruple y z q p →
      (∀ i, 0 < (![dist y q, dist y p, dist z q, dist z p, dist q p, dist y z] : Fin 6 → ℝ) i) →
      τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
        B * den τ ![dist y q, dist y p, dist z q, dist z p, dist q p, dist y z]) :
    sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
      ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
      r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
        den τ x : ℝ) : EReal) | x ∈ cosqPosDistSet}} ≤ ((B : ℝ) : EReal) := by
  refine sSup_le ?_
  rintro _ ⟨τ, hτ, hne, rfl⟩
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_pos, Q, ms, y, z, q, p, hd0, hd1, hd2, hd3, hd4, hd5, hcosq⟩ :=
    mem_cosqPosDistSet_iff.mp hx
  have hx_eq : x = ![dist y q, dist y p, dist z q, dist z p, dist q p, dist y z] := by
    ext i; fin_cases i <;> assumption
  rw [EReal.coe_le_coe_iff, div_le_iff₀ (hden τ x hτ hne hx_pos), hx_eq]
  exact @hbnd Q ms.toPseudoMetricSpace τ hτ y z q p hcosq (hx_eq ▸ hx_pos)

private lemma sSup_nonzero_eq_sSup_zeroConvexConcaveDerivSet (F : (ℝ → ℝ) → EReal)
    (hF0 : ∀ τ : ℝ → ℝ, Set.EqOn τ 0 (Set.Ici 0) → F τ = 0)
    (hFid : (0 : EReal) ≤ F (fun t ↦ t)) :
    sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
        ¬ Set.EqOn τ 0 (Set.Ici 0) ∧ r = F τ} =
      sSup {r : EReal | ∃ τ ∈ zeroConvexConcaveDerivSet, r = F τ} := by
  refine le_antisymm (sSup_le_sSup ?_) (sSup_le ?_)
  · rintro _ ⟨τ, hτ, _, rfl⟩
    exact ⟨τ, mem_zeroConvexConcaveDerivSet_iff.mpr hτ, rfl⟩
  · rintro _ ⟨τ, hτ_mem, rfl⟩
    have hτ := mem_zeroConvexConcaveDerivSet_iff.mp hτ_mem
    by_cases h0 : Set.EqOn τ 0 (Set.Ici 0)
    · rw [hF0 τ h0]
      exact hFid.trans (le_sSup ⟨fun t ↦ t,
        isZeroSmoothConvexConcaveDeriv_id.isZeroConvexConcaveDeriv, not_eqOn_zero_id, rfl⟩)
    · exact le_sSup ⟨τ, hτ, h0, rfl⟩

/-- Exact value $L_{\mathcal{S}_0} = 2$. -/
theorem classQuadrupleConstL_eq_two : classQuadrupleConstL = 2 := by
  refine le_antisymm ?_ ?_
  · rw [classQuadrupleConstL_def, show (2 : EReal) = ((2 : ℝ) : EReal) by norm_cast]
    refine classQuadrupleConst_sSup_le (fun τ x ↦ x 4 * deriv τ (x 5))
      (fun τ x hτ hne hx ↦ mul_pos (hx 4) (hτ.pos_and_deriv_pos_of_not_eqOn_zero hne (hx 5)).2)
      fun Q _ τ hτ y z q p hcosq hx ↦ ?_
    change τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * (dist q p * deriv τ (dist y z))
    rw [← mul_assoc, ← hτ.isConvexConcaveDeriv.derivWithin_eq_deriv (show 0 < dist y z from hx 5)]
    exact hcosq.quadruple_le_two_mul hτ.isConvexConcaveDeriv
  · rw [classQuadrupleConstL_def]
    have hid_mem : sSup {((((x 0 - x 1 - x 2 + x 3) /
        (x 4 * deriv (fun t : ℝ ↦ t) (x 5)) : ℝ) : EReal)) | x ∈ cosqPosDistSet} ≤
        sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
          ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
          r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
            (x 4 * deriv τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} :=
      le_sSup ⟨fun t ↦ t, isZeroSmoothConvexConcaveDeriv_id.isZeroConvexConcaveDeriv,
        not_eqOn_zero_id, rfl⟩
    have heq_set : {((((x 0 - x 1 - x 2 + x 3) /
        (x 4 * deriv (fun t : ℝ ↦ t) (x 5)) : ℝ) : EReal)) | x ∈ cosqPosDistSet} =
        {(((x 0 ^ (1 : ℝ) - x 1 ^ (1 : ℝ) - x 2 ^ (1 : ℝ) + x 3 ^ (1 : ℝ)) /
          (x 4 * x 5 ^ ((1 : ℝ) - 1)) : ℝ) : EReal) | x ∈ cosqPosDistSet} := by
      ext u
      simp only [Set.mem_ofPred_eq, deriv_id'', Real.rpow_one, sub_self, Real.rpow_zero]
    rw [heq_set, ← powerQuadrupleConstL_def,
      powerQuadrupleConstL_eq_of_mem_Icc ⟨le_rfl, one_le_two⟩] at hid_mem
    have hval : (((1 : ℝ) * 2 ^ ((2 : ℝ) - 1) : ℝ) : EReal) = 2 := by norm_num; norm_cast
    rwa [hval] at hid_mem

/-- Enclosing interval $K_{\mathcal{S}_0} \in [2, 4]$. -/
theorem classQuadrupleConstK_mem_Icc : classQuadrupleConstK ∈ Set.Icc (2 : EReal) 4 := by
  refine ⟨?_, ?_⟩
  · rw [classQuadrupleConstK_def]
    have hid_mem : sSup {(((x 0 - x 1 - x 2 + x 3) /
        √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet} ≤
        sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
          ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
          r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
            τ √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet}} :=
      le_sSup ⟨fun t ↦ t, isZeroSmoothConvexConcaveDeriv_id.isZeroConvexConcaveDeriv,
        not_eqOn_zero_id, rfl⟩
    have heq_set : {(((x 0 - x 1 - x 2 + x 3) /
        √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet} =
        {(((x 0 ^ (1 : ℝ) - x 1 ^ (1 : ℝ) - x 2 ^ (1 : ℝ) + x 3 ^ (1 : ℝ)) /
          (x 4 ^ ((1 : ℝ) / 2) * x 5 ^ ((1 : ℝ) / 2)) : ℝ) : EReal) | x ∈ cosqPosDistSet} := by
      ext u
      refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      · have hx_pos := (mem_cosqPosDistSet_iff.mp hx).1
        rw [Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (hx_pos 4).le]
    rw [heq_set, ← powerQuadrupleConstK_def,
      powerQuadrupleConstK_eq_two_of_le_one zero_lt_one le_rfl] at hid_mem
    exact hid_mem
  · rw [classQuadrupleConstK_def, show (4 : EReal) = ((4 : ℝ) : EReal) by norm_cast]
    refine classQuadrupleConst_sSup_le (fun τ x ↦ τ √(x 4 * x 5))
      (fun τ x hτ hne hx ↦ (hτ.pos_and_deriv_pos_of_not_eqOn_zero hne
        (Real.sqrt_pos.mpr (mul_pos (hx 4) (hx 5)))).1)
      fun Q _ τ hτ y z q p hcosq _ ↦
        quadruple_le_four_mul_apply_sqrt hτ y z q p (isCosqQuadruple_iff.mp hcosq)

/-- Enclosing interval $J_{\mathcal{S}_0} \in [1, 2]$. -/
theorem classQuadrupleConstJ_mem_Icc : classQuadrupleConstJ ∈ Set.Icc (1 : EReal) 2 := by
  refine ⟨?_, ?_⟩
  · rw [classQuadrupleConstJ_def]
    have hid_mem : sSup {(((x 0 - x 1 - x 2 + x 3) /
        (x 4 + x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet} ≤
        sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
          ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
          r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
            (τ (x 4) + τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} :=
      le_sSup ⟨fun t ↦ t, isZeroSmoothConvexConcaveDeriv_id.isZeroConvexConcaveDeriv,
        not_eqOn_zero_id, rfl⟩
    have heq_set : {(((x 0 - x 1 - x 2 + x 3) /
        (x 4 + x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet} =
        {(((x 0 ^ (1 : ℝ) - x 1 ^ (1 : ℝ) - x 2 ^ (1 : ℝ) + x 3 ^ (1 : ℝ)) /
          (x 4 ^ (1 : ℝ) + x 5 ^ (1 : ℝ)) : ℝ) : EReal) | x ∈ cosqPosDistSet} := by
      ext u
      simp only [Set.mem_ofPred_eq, Real.rpow_one]
    rw [heq_set, ← powerQuadrupleConstJ_def,
      powerQuadrupleConstJ_eq_one_of_le_one zero_lt_one le_rfl] at hid_mem
    exact hid_mem
  · rw [classQuadrupleConstJ_def, show (2 : EReal) = ((2 : ℝ) : EReal) by norm_cast]
    refine classQuadrupleConst_sSup_le (fun τ x ↦ τ (x 4) + τ (x 5))
      (fun τ x hτ hne hx ↦ add_pos (hτ.pos_and_deriv_pos_of_not_eqOn_zero hne (hx 4)).1
        (hτ.pos_and_deriv_pos_of_not_eqOn_zero hne (hx 5)).1)
      fun Q _ τ hτ y z q p hcosq _ ↦ ?_
    change τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * (τ (dist q p) + τ (dist y z))
    linarith [quadruple_le_two_mul_add_two_mul hτ y z q p (isCosqQuadruple_iff.mp hcosq)]

private lemma sSup_eq_zero_of_eqOn_zero {τ : ℝ → ℝ} (h0 : Set.EqOn τ 0 (Set.Ici 0))
    (den : (Fin 6 → ℝ) → ℝ) :
    sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) / den x : ℝ) : EReal) |
      x ∈ cosqPosDistSet} = 0 := by
  obtain ⟨x₀, hx₀⟩ := cosqPosDistSet_nonempty
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx_pos := (mem_cosqPosDistSet_iff.mp hx).1
    have hnum : τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3) = 0 := by
      rw [h0 (hx_pos 0).le, h0 (hx_pos 1).le, h0 (hx_pos 2).le, h0 (hx_pos 3).le]; simp
    rw [hnum, zero_div]
    exact le_rfl
  · refine le_sSup ⟨x₀, hx₀, ?_⟩
    have hx_pos := (mem_cosqPosDistSet_iff.mp hx₀).1
    have hnum : τ (x₀ 0) - τ (x₀ 1) - τ (x₀ 2) + τ (x₀ 3) = 0 := by
      rw [h0 (hx_pos 0).le, h0 (hx_pos 1).le, h0 (hx_pos 2).le, h0 (hx_pos 3).le]; simp
    rw [hnum, zero_div, EReal.coe_zero]

private lemma classQuadrupleConst_eq_sSup_all (den : (ℝ → ℝ) → (Fin 6 → ℝ) → ℝ)
    (hden_nn : 0 ≤ den (fun t ↦ t) ![1, 1 / 2, 1 / 2, 1, 1 - 1 / 2, 1 + 1 / 2]) :
    sSup {r : EReal | ∃ τ : ℝ → ℝ, IsZeroConvexConcaveDeriv τ ∧
        ¬ Set.EqOn τ 0 (Set.Ici 0) ∧
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          den τ x : ℝ) : EReal) | x ∈ cosqPosDistSet}} =
      sSup {r : EReal | ∃ τ ∈ zeroConvexConcaveDerivSet,
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          den τ x : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  refine sSup_nonzero_eq_sSup_zeroConvexConcaveDerivSet _
    (fun τ h0 ↦ sSup_eq_zero_of_eqOn_zero h0 _) ?_
  have hmem := collinear_eps_mem_cosqPosDistSet (ε := 1 / 2) (by norm_num) (by norm_num)
  refine (EReal.coe_nonneg.mpr ?_).trans
    (le_sSup ⟨![1, 1 / 2, 1 / 2, 1, 1 - 1 / 2, 1 + 1 / 2], hmem, rfl⟩)
  exact div_nonneg (by change (0 : ℝ) ≤ 1 - 1 / 2 - 1 / 2 + 1; norm_num) hden_nn

/-- Taking the supremum in $L_{\mathcal{S}_0}$ over all $\tau \in \mathcal{S}_0$ (including
$\tau \equiv 0$, where $0 / 0 = 0$) agrees with `classQuadrupleConstL`. -/
theorem classQuadrupleConstL_eq_sSup_zeroConvexConcaveDerivSet :
    classQuadrupleConstL =
      sSup {r : EReal | ∃ τ ∈ zeroConvexConcaveDerivSet,
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          (x 4 * deriv τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rw [classQuadrupleConstL_def]
  exact classQuadrupleConst_eq_sSup_all _
    (by change (0 : ℝ) ≤ (1 - 1 / 2) * deriv (fun t : ℝ ↦ t) (1 + 1 / 2); norm_num [deriv_id''])

/-- Taking the supremum in $K_{\mathcal{S}_0}$ over all $\tau \in \mathcal{S}_0$ agrees with
`classQuadrupleConstK`. -/
theorem classQuadrupleConstK_eq_sSup_zeroConvexConcaveDerivSet :
    classQuadrupleConstK =
      sSup {r : EReal | ∃ τ ∈ zeroConvexConcaveDerivSet,
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          τ √(x 4 * x 5) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rw [classQuadrupleConstK_def]
  exact classQuadrupleConst_eq_sSup_all _ (Real.sqrt_nonneg _)

/-- Taking the supremum in $J_{\mathcal{S}_0}$ over all $\tau \in \mathcal{S}_0$ agrees with
`classQuadrupleConstJ`. -/
theorem classQuadrupleConstJ_eq_sSup_zeroConvexConcaveDerivSet :
    classQuadrupleConstJ =
      sSup {r : EReal | ∃ τ ∈ zeroConvexConcaveDerivSet,
        r = sSup {(((τ (x 0) - τ (x 1) - τ (x 2) + τ (x 3)) /
          (τ (x 4) + τ (x 5)) : ℝ) : EReal) | x ∈ cosqPosDistSet}} := by
  rw [classQuadrupleConstJ_def]
  exact classQuadrupleConst_eq_sSup_all _ (by change (0 : ℝ) ≤ (1 - 1 / 2) + (1 + 1 / 2); norm_num)

/-! #### Remark on $\alpha 2^{1 - \alpha}$ for $\alpha \in [1, 2]$ -/

/-- The maximizer $(\ln 2)^{-1}$ of $\alpha \mapsto \alpha 2^{1 - \alpha}$ lies in $[1, 2]$. -/
theorem inv_log_two_mem_Icc : (Real.log 2)⁻¹ ∈ Set.Icc (1 : ℝ) 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [Real.log_exp] using Real.log_le_log two_pos h2e
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have hp := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hp
      linarith
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2)) h2
  refine ⟨?_, ?_⟩
  · rw [le_inv_comm₀ zero_lt_one hlog_pos, inv_one]
    exact hlog_le
  · rw [inv_le_comm₀ hlog_pos zero_lt_two]
    linarith

/-- Evaluating $\alpha 2^{1 - \alpha}$ at $\alpha = (\ln 2)^{-1}$ yields $\frac{2}{e \ln 2}$. -/
theorem inv_log_two_mul_two_rpow :
    (Real.log 2)⁻¹ * (2 : ℝ) ^ (1 - (Real.log 2)⁻¹) = 2 / (Real.exp 1 * Real.log 2) := by
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpow : (2 : ℝ) ^ (1 - (Real.log 2)⁻¹) = 2 / Real.exp 1 := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos,
      mul_inv_cancel₀ hlog_ne]
  rw [hpow]
  field_simp [hlog_ne, (Real.exp_pos 1).ne']

/-- For every $\alpha \in [1, 2]$, $\alpha 2^{1 - \alpha} \in [1, \frac{2}{e \ln 2}]$. -/
theorem mul_two_rpow_one_sub_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    α * (2 : ℝ) ^ (1 - α) ∈ Set.Icc 1 (2 / (Real.exp 1 * Real.log 2)) := by
  refine ⟨?_, ?_⟩
  · have ham := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hα.1)
      zero_le_one zero_le_two (by ring)
    rw [Real.one_rpow, one_mul, show (2 - α) * 1 + (α - 1) * 2 = α by ring] at ham
    have hmul := mul_le_mul_of_nonneg_right ham (Real.rpow_pos_of_pos two_pos (1 - α)).le
    rwa [← Real.rpow_add two_pos, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero] at hmul
  · have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp := Real.add_one_le_exp (α * Real.log 2 - 1)
    have hprod := mul_le_mul_of_nonneg_right
      (show α * Real.log 2 ≤ Real.exp (α * Real.log 2 - 1) by linarith)
      (Real.exp_pos (1 - α * Real.log 2)).le
    rw [← Real.exp_add, show α * Real.log 2 - 1 + (1 - α * Real.log 2) = 0 by ring,
      Real.exp_zero, show 1 - α * Real.log 2 = 1 + Real.log 2 * (-α) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos two_pos (-α)] at hprod
    have h2pow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
      rw [show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hlog_pos), h2pow]
    linarith

/-- On $[1, 2]$, the maximum of $\alpha \mapsto \alpha 2^{1 - \alpha}$ is $\frac{2}{e \ln 2}$
(attained at $\alpha = (\ln 2)^{-1} \in [1, 2]$). -/
theorem isGreatest_mul_two_rpow_one_sub :
    IsGreatest ((fun α : ℝ ↦ α * (2 : ℝ) ^ (1 - α)) '' Set.Icc 1 2)
      (2 / (Real.exp 1 * Real.log 2)) := by
  refine ⟨⟨(Real.log 2)⁻¹, inv_log_two_mem_Icc, inv_log_two_mul_two_rpow⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact (mul_two_rpow_one_sub_mem_Icc hα).2

end Papers.arxiv_2307_01361
