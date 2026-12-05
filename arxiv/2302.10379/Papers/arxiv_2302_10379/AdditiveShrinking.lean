module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2302_10379.Defs

import Papers.arxiv_2302_10379.AdditiveCover
import Papers.arxiv_2302_10379.CantorFrostman

/-!
# Hausdorff Dimension of Simultaneous Exponentially Shrinking Diophantine Sets

This module combines the iterated covering upper bound from `AdditiveCover` with the
coordinate-product tail Cantor–Frostman lower bound from `CantorFrostman` to establish the exact
Hausdorff dimension formulas for the simultaneous exponentially shrinking Diophantine set
$\Lambda_d^{\boldsymbol{\theta}}(\tau)$ in *An exponentially shrinking problem* by Mumtaz Hussain
and Junjie Shi (`arXiv:2302.10379v1`):

1. **Homogeneous open-neighborhood and full-cube Hausdorff dimension**: for every dimension
   $d \in \mathbb{N}$, approximation exponent $\tau > 0$, coordinate threshold $\varepsilon > 0$,
   and positive denominator sequence $(q_j)_{j \ge 1}$ with
   $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
   $$\dim_H\bigl(\Lambda_d^{\mathbf{0}}(\tau) \cap (-\infty, \varepsilon)^d\bigr)
     = \dim_H\bigl(\Lambda_d^{\mathbf{0}}(\tau)\bigr)
     = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1},$$
   specializing to $\mathrm{cumLogRatioLiminf}(q)$ whenever $\mathrm{cumLogRatio}(q)$ converges.
2. **Inhomogeneous Hausdorff dimension under rapid step growth**: when $\theta_i \in [0, 1)$,
   $q_1 \ge 4$, $q_1^\tau > 2$, and $4 q_j^{\tau + 1} \le q_{j+1}$ for every $j \ge 1$ (guaranteeing
   that stage-one shifted-rational intervals stay inside $(0, 1)$ and branch at every subsequent
   stage),
   $$\dim_H\bigl(\Lambda_d^{\boldsymbol{\theta}}(\tau)\bigr)
     = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1},$$
   again specializing to $\mathrm{cumLogRatioLiminf}(q)$ whenever $\mathrm{cumLogRatio}(q)$
   converges.

## Main declarations

- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_inter_Iio`: Hausdorff dimension of the
  homogeneous exponentially shrinking set intersected with $(-\infty, \varepsilon)^d$.
- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero`: unconditional Hausdorff dimension of the
  homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$.
- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_eq_liminf_of_tendsto`: homogeneous Hausdorff
  dimension in terms of `Papers.arxiv_2302_10379.cumLogRatioLiminf` when
  `Papers.arxiv_2302_10379.cumLogRatio` converges.
- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth`: Hausdorff dimension of the
  inhomogeneous exponentially shrinking set $\Lambda_d^{\boldsymbol{\theta}}(\tau)$ under rapid
  step growth.
- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_eq_liminf_of_growth_of_tendsto`: convergent-ratio
  companion to `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth` in terms of
  `Papers.arxiv_2302_10379.cumLogRatioLiminf`.

## Source correspondence

- `main.tex` (, , lines 514--519):
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_inter_Iio`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_eq_liminf_of_tendsto`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_eq_liminf_of_growth_of_tendsto`.

## Formalization Notes

Two distinct corrections apply to  (`main.tex`,
lines 514--519):

1. **Cumulative growth exponent (`\limsup` vs `\liminf`)**: equation  defines
   $\alpha = \liminf_{j \to \infty} (\sum_{i=1}^{j-1} \log q_i) / \log q_j$, whereas both the
   covering upper bound (Section 2.1, line 680) and the Cantor–Frostman lower bound (Section 2.2,
   lines 736 and 766) take $\liminf_{j \to \infty} (1 - \tau r_j) = 1 - \tau \limsup_{j \to \infty}
   r_j$. Consequently, the unconditional dimension formula involves
   `Papers.arxiv_2302_10379.cumLogRatioLimsup`, coinciding with
   `Papers.arxiv_2302_10379.cumLogRatioLiminf` whenever `Papers.arxiv_2302_10379.cumLogRatio`
   converges.
2. **Inhomogeneous early-stage emptiness**: for general $\boldsymbol{\theta} \ne \mathbf{0}$,
   asymptotic super-exponential growth $h > \tau + 1$ alone allows finitely many early denominators
   (for instance $q_1 = q_2$ or insufficiently separated initial terms) to render
   $\Lambda_d^{\boldsymbol{\theta}}(\tau)$ empty (`dimH = 0`). In the homogeneous case
   $\boldsymbol{\theta} = \mathbf{0}$, choosing points inside a sufficiently small
   right-neighborhood $(0, b)^d$ of the origin satisfies all finite initial stages automatically,
   so no extra initial growth condition is needed; in the inhomogeneous case, explicit initial and
   step-growth bounds
   ($q_1 \ge 4$, $q_1^\tau > 2$, $\theta_i \in [0, 1)$, and $4 q_j^{\tau + 1} \le q_{j+1}$ for
   $j \ge 1$) prevent early-stage emptiness and yield the full Hausdorff dimension formula.
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

section Helpers

private lemma exists_tail_cutoff_zero {q : ℕ → ℕ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    ∃ k : ℕ, 1 ≤ q k ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → q j ≤ q k) ∧
      2 < (q (k + 1) : ℝ) ^ τ ∧
      (∀ j : ℕ, k + 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ)) ∧
      16 * (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ) ∧
      (1 / 2 : ℝ) * (q k : ℝ) ^ (-(τ + 1)) < min 1 ε := by
  have hh1 : (1 : EReal) < logGrowthLiminf q := by
    have hlt : (1 : EReal) < ((τ + 1 : ℝ) : EReal) := by
      exact_mod_cast (show (1 : ℝ) < τ + 1 by linarith)
    exact hlt.trans hh
  have hq_tend := tendsto_nat_atTop_of_one_lt_logGrowthLiminf hq hh1
  have hqR_tend : Filter.Tendsto (fun j : ℕ ↦ (q j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hq_tend
  obtain ⟨γ, hγ, hev_γ⟩ :=
    eventually_rpow_lt_of_lt_logGrowthLiminf hq (by linarith : 1 < τ + 1) hh
  have hδ : 0 < γ - (τ + 1) := by linarith
  have hev_16 : ∀ᶠ j : ℕ in Filter.atTop, (16 : ℝ) ≤ (q j : ℝ) ^ (γ - (τ + 1)) :=
    ((tendsto_rpow_atTop hδ).comp hqR_tend).eventually_ge_atTop 16
  have hev_τ : ∀ᶠ j : ℕ in Filter.atTop, (2 : ℝ) < (q j : ℝ) ^ τ :=
    ((tendsto_rpow_atTop hτ).comp hqR_tend).eventually_gt_atTop 2
  have hev_tail : ∀ᶠ j : ℕ in Filter.atTop,
      2 < (q j : ℝ) ^ τ ∧ 16 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) := by
    filter_upwards [hev_γ, hev_16, hev_τ] with j ⟨hqj2, hlt⟩ h16 h2τ
    have hqj_pos : (0 : ℝ) < q j := by positivity
    refine ⟨h2τ, ?_⟩
    calc 16 * (q j : ℝ) ^ (τ + 1)
        ≤ (q j : ℝ) ^ (γ - (τ + 1)) * (q j : ℝ) ^ (τ + 1) :=
          mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hqj_pos.le _)
      _ = (q j : ℝ) ^ γ := by rw [← Real.rpow_add hqj_pos, sub_add_cancel]
      _ ≤ (q (j + 1) : ℝ) := hlt.le
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_tail
  let N₀ : ℕ := max 1 M₀
  have hN₀_1 : 1 ≤ N₀ := le_max_left 1 M₀
  have htail : ∀ j : ℕ, N₀ ≤ j →
      2 < (q j : ℝ) ^ τ ∧ 16 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) :=
    fun j hj ↦ hM₀ j ((le_max_right 1 M₀).trans hj)
  have hstep4 : ∀ j : ℕ, N₀ ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) := by
    intro j hj
    have h16 := (htail j hj).2
    have hnonneg : 0 ≤ (q j : ℝ) ^ (τ + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hmono_tail : ∀ {m n : ℕ}, N₀ ≤ m → m ≤ n → q m ≤ q n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hmn ih =>
      exact ih.trans
        (two_le_and_two_lt_rpow_of_tail_step hτ (htail N₀ le_rfl).1 hstep4 (hm.trans hmn)).2.2.le
  let M : ℕ := (Finset.Ico 1 N₀).sup q
  obtain ⟨N₁, hN₀N₁, hMN₁⟩ :=
    ((Filter.eventually_ge_atTop N₀).and (hq_tend.eventually_ge_atTop M)).exists
  have hsmall_tend : Filter.Tendsto
      (fun j : ℕ ↦ (1 / 2 : ℝ) * (q j : ℝ) ^ (-(τ + 1))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < τ + 1)).comp hqR_tend).const_mul (1 / 2)
  obtain ⟨k, hkN₁, hk_small⟩ := ((Filter.eventually_ge_atTop N₁).and
    (hsmall_tend.eventually (gt_mem_nhds (lt_min zero_lt_one hε)))).exists
  have hkN₀ : N₀ ≤ k := hN₀N₁.trans hkN₁
  refine ⟨k, hq k (hN₀_1.trans hkN₀), fun j hj1 hjk ↦ ?_,
    (htail (k + 1) (by omega)).1, fun j hj ↦ hstep4 j (by omega),
    (htail k hkN₀).2, hk_small⟩
  rcases lt_or_ge j N₀ with hj_lt | hj_ge
  · exact (Finset.le_sup (f := q) (Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩)).trans
      (hMN₁.trans (hmono_tail hN₀N₁ hkN₁))
  · exact hmono_tail hj_ge hjk

private lemma distInt_mul_lt_of_lt_half_rpow {a b : ℕ} {τ y : ℝ}
    (hτ : 0 < τ) (ha : 1 ≤ a) (hab : a ≤ b) (hy_pos : 0 < y)
    (hy_lt : y < (1 / 2 : ℝ) * (b : ℝ) ^ (-(τ + 1))) :
    Real.distInt ((a : ℝ) * y) < (a : ℝ) ^ (-τ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hrpow_le : (b : ℝ) ^ (-(τ + 1)) ≤ (a : ℝ) ^ (-(τ + 1)) :=
    Real.rpow_le_rpow_of_nonpos ha_pos (by exact_mod_cast hab) (by linarith)
  have hmul_eq : (a : ℝ) * ((1 / 2 : ℝ) * (a : ℝ) ^ (-(τ + 1))) =
      (1 / 2 : ℝ) * (a : ℝ) ^ (-τ) := by
    have hpow : (a : ℝ) ^ (-(τ + 1)) * (a : ℝ) = (a : ℝ) ^ (-τ) := by
      rw [← Real.rpow_add_one ha_pos.ne']
      congr 1
      ring
    calc (a : ℝ) * ((1 / 2 : ℝ) * (a : ℝ) ^ (-(τ + 1)))
        = (1 / 2 : ℝ) * ((a : ℝ) ^ (-(τ + 1)) * (a : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (a : ℝ) ^ (-τ) := by rw [hpow]
  have hrpow_pos : 0 < (a : ℝ) ^ (-τ) := Real.rpow_pos_of_pos ha_pos (-τ)
  calc Real.distInt ((a : ℝ) * y)
      ≤ |(a : ℝ) * y - (0 : ℤ)| := Real.distInt_le_abs_sub_int _ 0
    _ = (a : ℝ) * y := by
        rw [Int.cast_zero, sub_zero, abs_of_pos (mul_pos ha_pos hy_pos)]
    _ < (a : ℝ) * ((1 / 2 : ℝ) * (b : ℝ) ^ (-(τ + 1))) := mul_lt_mul_of_pos_left hy_lt ha_pos
    _ ≤ (a : ℝ) * ((1 / 2 : ℝ) * (a : ℝ) ^ (-(τ + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)) ha_pos.le
    _ = (1 / 2 : ℝ) * (a : ℝ) ^ (-τ) := hmul_eq
    _ < (a : ℝ) ^ (-τ) := by linarith

private lemma stage_one_box_mem_and_distInt {m : ℕ} {ϑ τ y : ℝ}
    (hm : 4 ≤ m) (hmτ : 2 < (m : ℝ) ^ τ) (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (((1 : ℝ) + ϑ) / (m : ℝ) - (m : ℝ) ^ (-(τ + 1)))
      (((1 : ℝ) + ϑ) / (m : ℝ) + (m : ℝ) ^ (-(τ + 1)))) :
    y ∈ Set.Ico (0 : ℝ) 1 ∧ Real.distInt ((m : ℝ) * y - ϑ) < (m : ℝ) ^ (-τ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmul_pow : (m : ℝ) * (m : ℝ) ^ (-(τ + 1)) = (m : ℝ) ^ (-τ) := by
    rw [mul_comm, ← Real.rpow_add_one hm_pos.ne']
    congr 1
    ring
  have hneg_lt_half : (m : ℝ) ^ (-τ) < 1 / 2 := by
    rw [Real.rpow_neg hm_pos.le, one_div]
    exact inv_strictAnti₀ two_pos hmτ
  have ha_pos : 0 < ((1 : ℝ) + ϑ) / (m : ℝ) - (m : ℝ) ^ (-(τ + 1)) := by
    have hmul : 0 < (m : ℝ) * (((1 : ℝ) + ϑ) / (m : ℝ) - (m : ℝ) ^ (-(τ + 1))) := by
      have halg : (m : ℝ) * (((1 : ℝ) + ϑ) / (m : ℝ) - (m : ℝ) ^ (-(τ + 1))) =
          1 + ϑ - (m : ℝ) ^ (-τ) := by
        rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne', hmul_pow]
      rw [halg]
      linarith [hϑ.1]
    exact (mul_pos_iff_of_pos_left hm_pos).mp hmul
  have hb_lt_one : ((1 : ℝ) + ϑ) / (m : ℝ) + (m : ℝ) ^ (-(τ + 1)) < 1 := by
    have hmul : (m : ℝ) * (((1 : ℝ) + ϑ) / (m : ℝ) + (m : ℝ) ^ (-(τ + 1))) <
        (m : ℝ) * 1 := by
      have halg : (m : ℝ) * (((1 : ℝ) + ϑ) / (m : ℝ) + (m : ℝ) ^ (-(τ + 1))) =
          1 + ϑ + (m : ℝ) ^ (-τ) := by
        rw [mul_add, mul_div_cancel₀ _ hm_pos.ne', hmul_pow]
      rw [halg]
      linarith [hϑ.2]
    exact lt_of_mul_lt_mul_left hmul hm_pos.le
  have habs : |y - ((1 : ℝ) + ϑ) / (m : ℝ)| < (m : ℝ) ^ (-(τ + 1)) :=
    abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub_eq : (m : ℝ) * y - ϑ - (1 : ℤ) =
      (m : ℝ) * (y - ((1 : ℝ) + ϑ) / (m : ℝ)) := by
    rw [Int.cast_one]
    field_simp [hm_pos.ne']
    ring
  refine ⟨⟨(ha_pos.trans hy.1).le, hy.2.trans hb_lt_one⟩, ?_⟩
  calc Real.distInt ((m : ℝ) * y - ϑ)
      ≤ |(m : ℝ) * y - ϑ - (1 : ℤ)| := Real.distInt_le_abs_sub_int _ 1
    _ = (m : ℝ) * |y - ((1 : ℝ) + ϑ) / (m : ℝ)| := by
        rw [hsub_eq, abs_mul, abs_of_pos hm_pos]
    _ < (m : ℝ) * (m : ℝ) ^ (-(τ + 1)) := mul_lt_mul_of_pos_left habs hm_pos
    _ = (m : ℝ) ^ (-τ) := hmul_pow

end Helpers

/-- For every dimension $d \in \mathbb{N}$, exponent $\tau > 0$, coordinate bound $\varepsilon > 0$,
and positive integer sequence $(q_j)_{j \ge 1}$ with $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the
homogeneous exponentially shrinking set restricted to $(-\infty, \varepsilon)^d$ has Hausdorff
dimension
$$\dim_H\bigl(\{x \in \Lambda_d^{\mathbf{0}}(\tau) : \forall i, \, x_i < \varepsilon\}\bigr)
  = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_zero_inter_Iio
    (d : ℕ) {q : ℕ → ℕ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    dimH {x : EuclideanSpace ℝ (Fin d) |
      x ∈ expShrinkingSet d q 0 τ ∧ ∀ i : Fin d, x i < ε} =
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) := by
  refine le_antisymm
    (le_trans (dimH_mono fun _ hx ↦ hx.1) (dimH_expShrinkingSet_le d 0 hτ hq hh)) ?_
  obtain ⟨k, hqk, hdom, hqk1τ, hstep4, h16, hk_small⟩ :=
    exists_tail_cutoff_zero hτ hε hq hh
  have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr hqk
  let b₀ : ℝ := (1 / 2 : ℝ) * (q k : ℝ) ^ (-(τ + 1))
  have hb₀_lt_one : b₀ < 1 := (lt_min_iff.mp hk_small).1
  have hb₀_lt_ε : b₀ < ε := (lt_min_iff.mp hk_small).2
  have hab : ∀ _ : Fin d, 8 ≤ (b₀ - 0) * (q (k + 1) : ℝ) := by
    intro _
    have hb₀_nonneg : 0 ≤ b₀ :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hqk_pos.le _)
    calc (8 : ℝ)
        = 8 * ((q k : ℝ) ^ (-(τ + 1)) * (q k : ℝ) ^ (τ + 1)) := by
          rw [← Real.rpow_add hqk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = b₀ * (16 * (q k : ℝ) ^ (τ + 1)) := by dsimp [b₀]; ring
      _ ≤ b₀ * (q (k + 1) : ℝ) := mul_le_mul_of_nonneg_left h16 hb₀_nonneg
      _ = (b₀ - 0) * (q (k + 1) : ℝ) := by rw [sub_zero]
  refine le_dimH_of_tail_box_subset (θ := 0) (N := k + 1)
    (a := fun _ ↦ 0) (b := fun _ ↦ b₀)
    hq hτ hh (Nat.succ_pos k) hqk1τ hstep4 hab ?_
  intro x ⟨hx_box, hx_tail⟩
  refine ⟨mem_expShrinkingSet.mpr ⟨mem_unitHalfOpenCube.mpr fun i ↦
    ⟨(hx_box i).1.le, (hx_box i).2.trans hb₀_lt_one⟩, fun j hj1 i ↦ ?_⟩,
    fun i ↦ (hx_box i).2.trans hb₀_lt_ε⟩
  rcases le_or_gt (k + 1) j with hkj | hjk
  · exact hx_tail j hkj i
  · have hzero : (q j : ℝ) * x i - (0 : EuclideanSpace ℝ (Fin d)) i = (q j : ℝ) * x i := by simp
    rw [hzero]
    exact distInt_mul_lt_of_lt_half_rpow hτ (hq j hj1) (hdom j hj1 (by omega))
      (hx_box i).1 (hx_box i).2

/-- For every dimension $d \in \mathbb{N}$, exponent $\tau > 0$, and positive integer sequence
$(q_j)_{j \ge 1}$ with $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the homogeneous exponentially
shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ satisfies
$$\dim_H\bigl(\Lambda_d^{\mathbf{0}}(\tau)\bigr)
  = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_zero
    (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    dimH (expShrinkingSet d q 0 τ) =
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) := by
  refine le_antisymm (dimH_expShrinkingSet_le d 0 hτ hq hh) ?_
  rw [← dimH_expShrinkingSet_zero_inter_Iio d hτ zero_lt_one hq hh]
  exact dimH_mono fun _ hx ↦ hx.1

/-- When `Papers.arxiv_2302_10379.cumLogRatio` converges to $a \in \mathbb{R}$, the Hausdorff
dimension of the homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ (for
$\tau > 0$, $q_j \ge 1$ for $j \ge 1$, and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$) is given in
terms of `Papers.arxiv_2302_10379.cumLogRatioLiminf`:
$$\dim_H\bigl(\Lambda_d^{\mathbf{0}}(\tau)\bigr)
  = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLiminf}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_zero_eq_liminf_of_tendsto
    (d : ℕ) {q : ℕ → ℕ} {τ a : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (ha : Filter.Tendsto (cumLogRatio q) Filter.atTop (nhds a)) :
    dimH (expShrinkingSet d q 0 τ) =
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLiminf q) / (τ + 1)) := by
  obtain ⟨hliminf, hlimsup⟩ := cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto ha
  rw [dimH_expShrinkingSet_zero d hτ hq hh, hlimsup, hliminf]

/-- For every dimension $d \in \mathbb{N}$, shift vector $\boldsymbol{\theta} \in [0, 1)^d$,
exponent $\tau > 0$, and denominator sequence $(q_j)_{j \ge 1}$ satisfying $q_1 \ge 4$,
$q_1^\tau > 2$, $4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge 1$, and
$\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the inhomogeneous exponentially shrinking set
$\Lambda_d^{\boldsymbol{\theta}}(\tau)$ has Hausdorff dimension
$$\dim_H\bigl(\Lambda_d^{\boldsymbol{\theta}}(\tau)\bigr)
  = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_of_growth
    (d : ℕ) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    dimH (expShrinkingSet d q θ τ) =
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) := by
  have hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := one_le_of_growth_step hτ hq1τ hstep
  refine le_antisymm (dimH_expShrinkingSet_le d θ hτ hq hh) ?_
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (by omega)
  let a : Fin d → ℝ := fun i ↦ ((1 : ℝ) + θ i) / (q 1 : ℝ) - (q 1 : ℝ) ^ (-(τ + 1))
  let b : Fin d → ℝ := fun i ↦ ((1 : ℝ) + θ i) / (q 1 : ℝ) + (q 1 : ℝ) ^ (-(τ + 1))
  have hq2τ : 2 < (q 2 : ℝ) ^ τ :=
    (two_le_and_two_lt_rpow_of_tail_step hτ hq1τ hstep (by omega : 1 ≤ 2)).2.1
  have hab : ∀ i : Fin d, 8 ≤ (b i - a i) * (q 2 : ℝ) := by
    intro i
    have hdiff : b i - a i = 2 * (q 1 : ℝ) ^ (-(τ + 1)) := by dsimp [a, b]; ring
    have hw_nonneg : 0 ≤ 2 * (q 1 : ℝ) ^ (-(τ + 1)) :=
      mul_nonneg two_pos.le (Real.rpow_nonneg hq1_pos.le _)
    rw [hdiff]
    calc (8 : ℝ)
        = 8 * ((q 1 : ℝ) ^ (-(τ + 1)) * (q 1 : ℝ) ^ (τ + 1)) := by
          rw [← Real.rpow_add hq1_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = (2 * (q 1 : ℝ) ^ (-(τ + 1))) * (4 * (q 1 : ℝ) ^ (τ + 1)) := by ring
      _ ≤ (2 * (q 1 : ℝ) ^ (-(τ + 1))) * (q 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (hstep 1 le_rfl) hw_nonneg
  refine le_dimH_of_tail_box_subset (θ := θ) (N := 2) (a := a) (b := b)
    hq hτ hh (by omega) hq2τ (fun j hj ↦ hstep j (by omega)) hab ?_
  intro x ⟨hx_box, hx_tail⟩
  have hstage1 : ∀ i : Fin d,
      x i ∈ Set.Ico (0 : ℝ) 1 ∧ Real.distInt ((q 1 : ℝ) * x i - θ i) < (q 1 : ℝ) ^ (-τ) :=
    fun i ↦ stage_one_box_mem_and_distInt hq1 hq1τ (hθ i) (hx_box i)
  refine mem_expShrinkingSet.mpr ⟨mem_unitHalfOpenCube.mpr fun i ↦ (hstage1 i).1, fun j hj1 i ↦ ?_⟩
  rcases le_or_gt 2 j with hj2 | hj_lt
  · exact hx_tail j hj2 i
  · obtain rfl : j = 1 := by omega
    exact (hstage1 i).2

/-- Convergent-ratio companion to `Papers.arxiv_2302_10379.dimH_expShrinkingSet_of_growth`: when
`Papers.arxiv_2302_10379.cumLogRatio` converges to $a \in \mathbb{R}$, under $q_1 \ge 4$,
$q_1^\tau > 2$, $\theta_i \in [0, 1)$, $\tau > 0$, $4 q_j^{\tau + 1} \le q_{j+1}$ for $j \ge 1$,
and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
$$\dim_H\bigl(\Lambda_d^{\boldsymbol{\theta}}(\tau)\bigr)
  = \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLiminf}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_eq_liminf_of_growth_of_tendsto
    (d : ℕ) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ a : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ))
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (ha : Filter.Tendsto (cumLogRatio q) Filter.atTop (nhds a)) :
    dimH (expShrinkingSet d q θ τ) =
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLiminf q) / (τ + 1)) := by
  obtain ⟨hliminf, hlimsup⟩ := cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto ha
  rw [dimH_expShrinkingSet_of_growth d θ hq1 hq1τ hθ hτ hstep hh, hlimsup, hliminf]

end Papers.arxiv_2302_10379
