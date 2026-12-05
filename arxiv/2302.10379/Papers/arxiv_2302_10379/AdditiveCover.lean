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

import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Iterated Additive Covering Upper Bound for Exponentially Shrinking Sets

This module formalizes the subsequence attainment calculus for
`Papers.arxiv_2302_10379.cumLogRatioLimsup` and the iterated covering Hausdorff dimension upper
bound for the simultaneous inhomogeneous exponentially shrinking Diophantine set
$\Lambda_d^{\boldsymbol{\theta}}(\tau)$ in Section 2.1 of *An exponentially shrinking problem*
by Mumtaz Hussain and Junjie Shi (`arXiv:2302.10379v1`):

1. **Two-sided subsequence attainment near the cumulative logarithmic limsup**: whenever
   $q_j \ge 1$ for $j \ge 1$ and $1 < \mathrm{logGrowthLiminf}(q)$, the cumulative logarithmic
   ratio $\mathrm{cumLogRatio}(q, j)$ visits every open $\delta$-neighborhood of
   $\mathrm{cumLogRatioLimsup}(q)$ infinitely often
   (`Papers.arxiv_2302_10379.frequently_gt_sub_cumLogRatioLimsup`).
2. **Unconditional Hausdorff dimension upper bound**: for every dimension $d \in \mathbb{N}$, shift
   vector $\boldsymbol{\theta} \in \mathbb{R}^d$, approximation exponent $\tau > 0$, and positive
   denominator sequence $(q_j)_{j \ge 1}$ with $\tau + 1 < \mathrm{logGrowthLiminf}(q)$,
   iteratively covering the finite-horizon intersections by Euclidean cubes of half-width
   $q_j^{-(\tau + 1)}$ yields
   $$\dim_H(\Lambda_d^{\boldsymbol{\theta}}(\tau)) \le
     \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}$$
   (`Papers.arxiv_2302_10379.dimH_expShrinkingSet_le`).

## Main declarations

- `Papers.arxiv_2302_10379.frequently_gt_sub_cumLogRatioLimsup`: two-sided boundedness-guarded
  subsequence attainment of `Papers.arxiv_2302_10379.cumLogRatio` within $\delta$ of
  `Papers.arxiv_2302_10379.cumLogRatioLimsup`.
- `Papers.arxiv_2302_10379.dimH_expShrinkingSet_le`: unconditional Hausdorff dimension upper
  bound for `Papers.arxiv_2302_10379.expShrinkingSet`.

## Source correspondence

- `main.tex` (, , Section 2.1,
  lines 635--682): `Papers.arxiv_2302_10379.frequently_gt_sub_cumLogRatioLimsup`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_le`.

## Formalization Notes

In `main.tex` ( and Section 2.1, lines 679--681),
equation  defines $\alpha = \liminf_{j \to \infty} (\sum_{i=1}^{j-1} \log q_i) /
\log q_j$, and line 680 commutes $\liminf_{j \to \infty}$ past the negative coefficient
$-(\tau - \epsilon)$ without flipping $\liminf$ to $\limsup$. Because
$\liminf_{j \to \infty} (1 - \tau r_j) = 1 - \tau \limsup_{j \to \infty} r_j$, evaluating the
covering cost along indices where $r_j = \mathrm{cumLogRatio}(q, j)$ approaches
$\mathrm{cumLogRatioLimsup}(q)$ yields the sharp unconditional upper bound involving
`Papers.arxiv_2302_10379.cumLogRatioLimsup`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2302_10379

/-- Whenever $q_j \ge 1$ for all $j \ge 1$ and $1 < \mathrm{logGrowthLiminf}(q)$, for every
$\delta > 0$ there are infinitely many indices $j \in \mathbb{N}$ at which
$\mathrm{cumLogRatio}(q, j)$ lies strictly within $\delta$ of
$\mathrm{cumLogRatioLimsup}(q)$. -/
theorem frequently_gt_sub_cumLogRatioLimsup
    {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ j : ℕ in Filter.atTop,
      cumLogRatioLimsup q - δ < cumLogRatio q j ∧
        cumLogRatio q j < cumLogRatioLimsup q + δ := by
  have hlt₁ : cumLogRatioLimsup q - δ < Filter.limsup (cumLogRatio q) Filter.atTop := by
    rw [← cumLogRatioLimsup_def]
    linarith
  have hlt₂ : Filter.limsup (cumLogRatio q) Filter.atTop < cumLogRatioLimsup q + δ := by
    rw [← cumLogRatioLimsup_def]
    linarith
  exact (Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_le_cumLogRatio hq) hlt₁).and_eventually
    (Filter.eventually_lt_of_limsup_lt hlt₂ (isBoundedUnder_le_cumLogRatio hq hh))

section IteratedAdditiveCover

open Filter
open scoped Topology

private noncomputable def halfWidth (q : ℕ → ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (q k : ℝ) ^ (-(τ + 1))

private noncomputable def ratCenter (q : ℕ → ℕ) (ϑ : ℝ) (k : ℕ) (p : ℤ) : ℝ :=
  ((p : ℝ) + ϑ) / (q k : ℝ)

private lemma halfWidth_mul_natCast (q : ℕ → ℕ) {k : ℕ} (hqk : 1 ≤ q k) (τ : ℝ) :
    halfWidth q τ k * (q k : ℝ) = (q k : ℝ) ^ (-τ) := by
  have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr hqk
  dsimp [halfWidth]
  rw [← Real.rpow_add_one hqk_pos.ne']
  congr 1
  ring

private lemma exists_int_abs_sub_ratCenter_lt {q : ℕ → ℕ} {k : ℕ} (hqk : 1 ≤ q k)
    (ϑ τ y : ℝ) (h : Real.distInt ((q k : ℝ) * y - ϑ) < (q k : ℝ) ^ (-τ)) :
    ∃ p : ℤ, |y - ratCenter q ϑ k p| < halfWidth q τ k := by
  have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr hqk
  obtain ⟨p, hp⟩ := distInt_lt_iff.mp h
  refine ⟨p, ?_⟩
  have hsub : y - ratCenter q ϑ k p = ((q k : ℝ) * y - ϑ - (p : ℝ)) / (q k : ℝ) := by
    dsimp [ratCenter]
    field_simp [hqk_pos.ne']
    ring
  have hrhs : (q k : ℝ) ^ (-τ) / (q k : ℝ) = halfWidth q τ k := by
    rw [div_eq_iff hqk_pos.ne', halfWidth_mul_natCast q hqk τ]
  rw [hsub, abs_div, abs_of_pos hqk_pos, ← hrhs]
  exact div_lt_div_of_pos_right hp hqk_pos

private noncomputable def coverFinset1D (q : ℕ → ℕ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (ϑ τ : ℝ) {N : ℕ} (hN : 1 ≤ N) : ℕ → Finset ℤ
  | 0 =>
    (finite_shiftedRatSet (hq N hN) ϑ (-halfWidth q τ N) (1 + halfWidth q τ N)).toFinset
  | m + 1 =>
    let k : ℕ := N + m
    let δ : ℝ := halfWidth q τ k + halfWidth q τ (k + 1)
    (coverFinset1D q hq ϑ τ hN m).biUnion fun p ↦
      (finite_shiftedRatSet (hq (k + 1) (by omega)) ϑ
        (ratCenter q ϑ k p - δ) (ratCenter q ϑ k p + δ)).toFinset

private lemma exists_mem_coverFinset1D {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (ϑ τ : ℝ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (hdist : ∀ k : ℕ, N ≤ k → k ≤ N + m →
      Real.distInt ((q k : ℝ) * y - ϑ) < (q k : ℝ) ^ (-τ)) :
    ∃ p ∈ coverFinset1D q hq ϑ τ hN m,
      |y - ratCenter q ϑ (N + m) p| < halfWidth q τ (N + m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero] at hdist ⊢
    obtain ⟨p, hp⟩ := exists_int_abs_sub_ratCenter_lt (hq N hN) ϑ τ y (hdist N le_rfl le_rfl)
    refine ⟨p, ?_, hp⟩
    dsimp [coverFinset1D]
    rw [Set.Finite.mem_toFinset, mem_shiftedRatSet]
    have habs := abs_lt.mp hp
    change ratCenter q ϑ N p ∈ Set.Ioo _ _
    exact ⟨by linarith [hy.1, habs.2], by linarith [hy.2, habs.1]⟩
  | succ m ih =>
    obtain ⟨p₀, hp₀_mem, hp₀_dist⟩ := ih fun k hk₁ hk₂ ↦ hdist k hk₁ (by omega)
    let k : ℕ := N + m
    have hk_eq : N + (m + 1) = k + 1 := by omega
    rw [hk_eq]
    obtain ⟨p₁, hp₁_dist⟩ := exists_int_abs_sub_ratCenter_lt (hq (k + 1) (by omega)) ϑ τ y
      (hdist (k + 1) (by omega) (by omega))
    refine ⟨p₁, ?_, hp₁_dist⟩
    dsimp [coverFinset1D]
    rw [Finset.mem_biUnion]
    refine ⟨p₀, hp₀_mem, ?_⟩
    rw [Set.Finite.mem_toFinset, mem_shiftedRatSet]
    have h₀ := abs_lt.mp hp₀_dist
    have h₁ := abs_lt.mp hp₁_dist
    change ratCenter q ϑ (k + 1) p₁ ∈ Set.Ioo _ _
    exact ⟨by linarith, by linarith⟩

private lemma card_shiftedRat_step_le {q : ℕ → ℕ} {k : ℕ} (hqk : 1 ≤ q k)
    (hqk1 : 1 ≤ q (k + 1)) (ϑ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hstep : (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ)) (c : ℝ) :
    let δ : ℝ := halfWidth q τ k + halfWidth q τ (k + 1)
    ((finite_shiftedRatSet hqk1 ϑ (c - δ) (c + δ)).toFinset.card : ℝ) ≤
      6 * halfWidth q τ k * (q (k + 1) : ℝ) := by
  intro δ
  have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr hqk
  have hqk1_pos : (0 : ℝ) < q (k + 1) := Nat.cast_pos.mpr hqk1
  have hδ_nonneg : 0 ≤ δ :=
    add_nonneg (Real.rpow_nonneg hqk_pos.le _) (Real.rpow_nonneg hqk1_pos.le _)
  have hfin := finite_shiftedRatSet hqk1 ϑ (c - δ) (c + δ)
  have hcard_eq : (hfin.toFinset.card : ℝ) =
      ((shiftedRatSet ϑ (q (k + 1)) (c - δ) (c + δ)).ncard : ℝ) :=
    by exact_mod_cast (Set.ncard_eq_toFinset_card _ hfin).symm
  have hncard := ncard_shiftedRatSet_le_add_two hqk1 ϑ (by linarith : c - δ ≤ c + δ)
  have hrk1 : halfWidth q τ (k + 1) * (q (k + 1) : ℝ) ≤ 1 := by
    rw [halfWidth_mul_natCast q hqk1 τ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hqk1) (by linarith)
  have h1_le : 1 ≤ halfWidth q τ k * (q (k + 1) : ℝ) := by
    have hcancel : halfWidth q τ k * (q k : ℝ) ^ (τ + 1) = 1 := by
      dsimp [halfWidth]
      rw [← Real.rpow_add hqk_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = halfWidth q τ k * (q k : ℝ) ^ (τ + 1) := hcancel.symm
      _ ≤ halfWidth q τ k * (q (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hqk_pos.le _)
  rw [hcard_eq]
  calc ((shiftedRatSet ϑ (q (k + 1)) (c - δ) (c + δ)).ncard : ℝ)
      ≤ (c + δ - (c - δ)) * (q (k + 1) : ℝ) + 2 := hncard
    _ = 2 * (halfWidth q τ k * (q (k + 1) : ℝ)) +
          2 * (halfWidth q τ (k + 1) * (q (k + 1) : ℝ)) + 2 := by
        dsimp [δ]
        ring
    _ ≤ 2 * (halfWidth q τ k * (q (k + 1) : ℝ)) + 2 * 1 + 2 := by linarith
    _ ≤ 6 * halfWidth q τ k * (q (k + 1) : ℝ) := by linarith

private lemma card_coverFinset1D_le {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (ϑ : ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ k : ℕ, N ≤ k → (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ)) (m : ℕ) :
    ((coverFinset1D q hq ϑ τ hN m).card : ℝ) ≤
      (6 : ℝ) ^ (m + 1) * (q (N + m) : ℝ) * ∏ k ∈ Finset.Ico N (N + m), (q k : ℝ) ^ (-τ) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, pow_one, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hqN : 1 ≤ q N := hq N hN
    have hqN_pos : (0 : ℝ) < q N := Nat.cast_pos.mpr hqN
    have hrN_nonneg : 0 ≤ halfWidth q τ N := Real.rpow_nonneg hqN_pos.le _
    let hfin := finite_shiftedRatSet hqN ϑ (-halfWidth q τ N) (1 + halfWidth q τ N)
    have hcard_eq : ((coverFinset1D q hq ϑ τ hN 0).card : ℝ) =
        ((shiftedRatSet ϑ (q N) (-halfWidth q τ N) (1 + halfWidth q τ N)).ncard : ℝ) := by
      dsimp [coverFinset1D]
      exact_mod_cast (Set.ncard_eq_toFinset_card _ hfin).symm
    have hncard := ncard_shiftedRatSet_le_add_two hqN ϑ
      (by linarith : -halfWidth q τ N ≤ 1 + halfWidth q τ N)
    have hrN_mul : halfWidth q τ N * (q N : ℝ) ≤ 1 := by
      rw [halfWidth_mul_natCast q hqN τ]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hqN) (by linarith)
    have hqN_ge : (1 : ℝ) ≤ (q N : ℝ) := by exact_mod_cast hqN
    rw [hcard_eq]
    calc ((shiftedRatSet ϑ (q N) (-halfWidth q τ N) (1 + halfWidth q τ N)).ncard : ℝ)
        ≤ (1 + halfWidth q τ N - -halfWidth q τ N) * (q N : ℝ) + 2 := hncard
      _ = (q N : ℝ) + 2 * (halfWidth q τ N * (q N : ℝ)) + 2 := by ring
      _ ≤ 6 * (q N : ℝ) := by linarith
  | succ m ih =>
    let k : ℕ := N + m
    have hk_ge : N ≤ k := Nat.le_add_right N m
    have hqk : 1 ≤ q k := hq k (by omega)
    have hqk1 : 1 ≤ q (k + 1) := hq (k + 1) (by omega)
    let δ : ℝ := halfWidth q τ k + halfWidth q τ (k + 1)
    let C : ℤ → Finset ℤ := fun p ↦
      (finite_shiftedRatSet hqk1 ϑ (ratCenter q ϑ k p - δ) (ratCenter q ϑ k p + δ)).toFinset
    have hbi : ((coverFinset1D q hq ϑ τ hN (m + 1)).card : ℝ) ≤
        ∑ p ∈ coverFinset1D q hq ϑ τ hN m, ((C p).card : ℝ) := by
      dsimp [coverFinset1D]
      exact_mod_cast Finset.card_biUnion_le
    have hchild : ∀ p : ℤ, ((C p).card : ℝ) ≤ 6 * halfWidth q τ k * (q (k + 1) : ℝ) :=
      fun p ↦ card_shiftedRat_step_le hqk hqk1 ϑ hτ (hstep k hk_ge) (ratCenter q ϑ k p)
    have hfactor_nonneg : 0 ≤ 6 * halfWidth q τ k * (q (k + 1) : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Nat.cast_nonneg _)
    have hk_eq : N + (m + 1) = k + 1 := by omega
    rw [hk_eq, Finset.prod_Ico_succ_top hk_ge]
    calc ((coverFinset1D q hq ϑ τ hN (m + 1)).card : ℝ)
        ≤ ∑ p ∈ coverFinset1D q hq ϑ τ hN m, ((C p).card : ℝ) := hbi
      _ ≤ ∑ _ ∈ coverFinset1D q hq ϑ τ hN m, (6 * halfWidth q τ k * (q (k + 1) : ℝ)) :=
          Finset.sum_le_sum fun p _ ↦ hchild p
      _ = ((coverFinset1D q hq ϑ τ hN m).card : ℝ) * (6 * halfWidth q τ k * (q (k + 1) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((6 : ℝ) ^ (m + 1) * (q k : ℝ) * ∏ i ∈ Finset.Ico N k, (q i : ℝ) ^ (-τ)) *
            (6 * halfWidth q τ k * (q (k + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right ih hfactor_nonneg
      _ = (6 : ℝ) ^ (m + 1 + 1) * (q (k + 1) : ℝ) *
            ((∏ i ∈ Finset.Ico N k, (q i : ℝ) ^ (-τ)) * (halfWidth q τ k * (q k : ℝ))) := by
          rw [pow_succ]
          ring
      _ = (6 : ℝ) ^ (m + 1 + 1) * (q (k + 1) : ℝ) *
            ((∏ i ∈ Finset.Ico N k, (q i : ℝ) ^ (-τ)) * (q k : ℝ) ^ (-τ)) := by
          rw [halfWidth_mul_natCast q hqk τ]

private lemma card_coverFinset1D_sub_le {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (ϑ : ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ k : ℕ, N ≤ k → (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ)) {j : ℕ} (hj : N ≤ j) :
    ((coverFinset1D q hq ϑ τ hN (j - N)).card : ℝ) ≤
      (∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ) * (6 : ℝ) ^ j * (q j : ℝ) *
        ∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ) := by
  have hbase := card_coverFinset1D_le hq ϑ hτ hN hstep (j - N)
  rw [Nat.add_sub_of_le hj] at hbase
  have hpow : (6 : ℝ) ^ (j - N + 1) ≤ (6 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod_split : (∏ k ∈ Finset.Ico N j, (q k : ℝ) ^ (-τ)) =
      (∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ) * ∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ) := by
    rw [← Finset.prod_Ico_consecutive _ hN hj, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hone : (∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ * (q k : ℝ) ^ (-τ)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hqk_pos : (0 : ℝ) < q k := Nat.cast_pos.mpr (hq k (Finset.mem_Ico.mp hk).1)
      rw [← Real.rpow_add hqk_pos, add_neg_cancel, Real.rpow_zero]
    rw [hone, one_mul]
  have htail_nonneg : 0 ≤ (q j : ℝ) * ∏ k ∈ Finset.Ico N j, (q k : ℝ) ^ (-τ) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ((coverFinset1D q hq ϑ τ hN (j - N)).card : ℝ)
      ≤ (6 : ℝ) ^ (j - N + 1) * ((q j : ℝ) * ∏ k ∈ Finset.Ico N j, (q k : ℝ) ^ (-τ)) := by
        simpa only [mul_assoc] using hbase
    _ ≤ (6 : ℝ) ^ j * ((q j : ℝ) * ∏ k ∈ Finset.Ico N j, (q k : ℝ) ^ (-τ)) :=
        mul_le_mul_of_nonneg_right hpow htail_nonneg
    _ = (∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ) * (6 : ℝ) ^ j * (q j : ℝ) *
          ∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ) := by
        rw [hprod_split]
        ring

private noncomputable def stageIndexFinset (d : ℕ) (q : ℕ → ℕ)
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ coverFinset1D q hq (θ i) τ hN (j - N)

private def stageCube {d : ℕ} (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (j : ℕ) (p : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - ratCenter q (θ i) j (p i)| < halfWidth q τ j}

private lemma expShrinkingSet_subset_iUnion_stageCube {d : ℕ} {q : ℕ → ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj : N ≤ j) :
    expShrinkingSet d q θ τ ⊆
      ⋃ idx : stageIndexFinset d q hq θ τ hN j, stageCube q θ τ j idx.1 := by
  intro x hx
  rw [mem_expShrinkingSet] at hx
  have hex : ∀ i : Fin d, ∃ p ∈ coverFinset1D q hq (θ i) τ hN (j - N),
      |x i - ratCenter q (θ i) j p| < halfWidth q τ j := by
    intro i
    have h1 := exists_mem_coverFinset1D hq (θ i) τ hN (j - N) (hx.1 i)
      fun k hk₁ _ ↦ hx.2 k (hN.trans hk₁) i
    simpa only [Nat.add_sub_of_le hj] using h1
  choose p hp_mem hp_dist using hex
  exact Set.mem_iUnion.mpr ⟨⟨p, Fintype.mem_piFinset.mpr hp_mem⟩, hp_dist⟩

private lemma ediam_stageCube_le {d : ℕ} (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (j : ℕ) (p : Fin d → ℤ) :
    Metric.ediam (stageCube q θ τ j p) ≤ ENNReal.ofReal (2 * Real.sqrt d * halfWidth q τ j) := by
  let r : ℝ := halfWidth q τ j
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine Metric.ediam_le fun x hx z hz ↦ ?_
  rw [edist_dist]
  have hcoord : ∀ i : Fin d, dist (x i) (z i) ^ 2 ≤ (2 * r) ^ 2 := by
    intro i
    have hxi := abs_lt.mp (hx i)
    have hzi := abs_lt.mp (hz i)
    have habs : |x i - z i| ≤ 2 * r := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hdist : dist x z ≤ 2 * Real.sqrt d * r := by
    rw [EuclideanSpace.dist_eq]
    calc Real.sqrt (∑ i : Fin d, dist (x i) (z i) ^ 2)
        ≤ Real.sqrt (∑ _ : Fin d, (2 * r) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
      _ = Real.sqrt ((d : ℝ) * (2 * r) ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = Real.sqrt d * (2 * r) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      _ = 2 * Real.sqrt d * r := by ring
  exact ENNReal.ofReal_le_ofReal hdist

private lemma tsum_ediam_stageCube_rpow_le_exp {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (θ : EuclideanSpace ℝ (Fin d)) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ k : ℕ, N ≤ k → (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ))
    {j : ℕ} (hj : N ≤ j) (hqj2 : 2 ≤ q j) :
    let cN : ℝ := ∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ
    (∑' idx : stageIndexFinset d q hq θ τ hN j, Metric.ediam (stageCube q θ τ j idx.1) ^ s) ≤
      ENNReal.ofReal (cN ^ d * (2 * Real.sqrt d) ^ s * Real.exp (Real.log (q j) *
        ((d : ℝ) * Real.log 6 * ((j : ℝ) / Real.log (q j)) +
          (d : ℝ) * (1 - τ * cumLogRatio q j) - (τ + 1) * s))) := by
  intro cN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hqj_pos : (0 : ℝ) < q j := by positivity
  have hlogj_pos : 0 < Real.log (q j) :=
    Real.log_pos (by exact_mod_cast (show 1 < q j by omega))
  let B₁ : ℝ := cN * (6 : ℝ) ^ j * (q j : ℝ) * ∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ)
  have hcard : (Fintype.card (stageIndexFinset d q hq θ τ hN j) : ℝ) ≤ B₁ ^ d := by
    rw [Fintype.card_coe]
    have hprod : (((stageIndexFinset d q hq θ τ hN j).card : ℕ) : ℝ) =
        ∏ i : Fin d, ((coverFinset1D q hq (θ i) τ hN (j - N)).card : ℝ) := by
      dsimp [stageIndexFinset]
      rw [Fintype.card_piFinset, Nat.cast_prod]
    rw [hprod]
    calc (∏ i : Fin d, ((coverFinset1D q hq (θ i) τ hN (j - N)).card : ℝ))
        ≤ ∏ _ : Fin d, B₁ := by
          gcongr with i
          exact card_coverFinset1D_sub_le hq (θ i) hτ hN hstep hj
      _ = B₁ ^ d := by rw [Finset.prod_const, Finset.card_fin]
  let w : ℝ := 2 * Real.sqrt d * halfWidth q τ j
  have hw_pos : 0 < w := mul_pos (by positivity) (Real.rpow_pos_of_pos hqj_pos _)
  have hterm : ∀ idx : stageIndexFinset d q hq θ τ hN j,
      Metric.ediam (stageCube q θ τ j idx.1) ^ s ≤ ENNReal.ofReal (w ^ s) := by
    intro idx
    calc Metric.ediam (stageCube q θ τ j idx.1) ^ s
        ≤ ENNReal.ofReal w ^ s := ENNReal.rpow_le_rpow (ediam_stageCube_le q θ τ j idx.1) hs
      _ = ENNReal.ofReal (w ^ s) := ENNReal.ofReal_rpow_of_nonneg hw_pos.le hs
  have hexp_six : ((6 : ℝ) ^ j) ^ d = Real.exp ((d : ℝ) * (j : ℝ) * Real.log 6) := by
    have h6 : (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
    conv_lhs => rw [h6, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hexp_qj : (q j : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log (q j)) := by
    conv_lhs => rw [← Real.exp_log hqj_pos, ← Real.exp_nat_mul]
  have hexp_prod : (∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ)) ^ d =
      Real.exp (-(d : ℝ) * τ * cumLogRatio q j * Real.log (q j)) := by
    have hsum_eq : (∑ k ∈ Finset.Ico 1 j, Real.log (q k)) = cumLogRatio q j * Real.log (q j) := by
      rw [cumLogRatio_def, div_mul_cancel₀ _ hlogj_pos.ne']
    have hinner : (∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ)) =
        Real.exp ((-τ) * ∑ k ∈ Finset.Ico 1 j, Real.log (q k)) := by
      have hcongr : (∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ)) =
          ∏ k ∈ Finset.Ico 1 j, Real.exp (Real.log (q k) * (-τ)) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        exact Real.rpow_def_of_pos (Nat.cast_pos.mpr (hq k (Finset.mem_Ico.mp hk).1)) (-τ)
      rw [hcongr, ← Real.exp_sum, ← Finset.sum_mul, mul_comm]
    rw [hinner, ← Real.exp_nat_mul, hsum_eq]
    congr 1
    ring
  have hexp_w : w ^ s = (2 * Real.sqrt d) ^ s * Real.exp (Real.log (q j) * (-(τ + 1) * s)) := by
    dsimp [w, halfWidth]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hqj_pos.le _),
      ← Real.rpow_mul hqj_pos.le, Real.rpow_def_of_pos hqj_pos]
  have hcombine : B₁ ^ d * w ^ s =
      cN ^ d * (2 * Real.sqrt d) ^ s * Real.exp (Real.log (q j) *
        ((d : ℝ) * Real.log 6 * ((j : ℝ) / Real.log (q j)) +
          (d : ℝ) * (1 - τ * cumLogRatio q j) - (τ + 1) * s)) := by
    have hB_pow : B₁ ^ d = cN ^ d * (((6 : ℝ) ^ j) ^ d *
        ((q j : ℝ) ^ d * (∏ k ∈ Finset.Ico 1 j, (q k : ℝ) ^ (-τ)) ^ d)) := by
      dsimp [B₁]
      ring
    rw [hB_pow, hexp_six, hexp_qj, hexp_prod, hexp_w,
      show cN ^ d * (Real.exp ((d : ℝ) * (j : ℝ) * Real.log 6) *
        (Real.exp ((d : ℝ) * Real.log (q j)) *
          Real.exp (-(d : ℝ) * τ * cumLogRatio q j * Real.log (q j)))) *
        ((2 * Real.sqrt d) ^ s * Real.exp (Real.log (q j) * (-(τ + 1) * s))) =
        cN ^ d * (2 * Real.sqrt d) ^ s *
          (Real.exp ((d : ℝ) * (j : ℝ) * Real.log 6) *
            Real.exp ((d : ℝ) * Real.log (q j)) *
            Real.exp (-(d : ℝ) * τ * cumLogRatio q j * Real.log (q j)) *
            Real.exp (Real.log (q j) * (-(τ + 1) * s))) by ring]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hlogj_pos.ne']
    ring
  rw [tsum_fintype]
  calc (∑ idx : stageIndexFinset d q hq θ τ hN j, Metric.ediam (stageCube q θ τ j idx.1) ^ s)
      ≤ ∑ _ : stageIndexFinset d q hq θ τ hN j, ENNReal.ofReal (w ^ s) :=
        Finset.sum_le_sum fun idx _ ↦ hterm idx
    _ = ENNReal.ofReal ((Fintype.card (stageIndexFinset d q hq θ τ hN j) : ℝ) * w ^ s) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (B₁ ^ d * w ^ s) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hw_pos.le _))
    _ = _ := by rw [hcombine]

private lemma dimH_expShrinkingSet_le_of_lt {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) {τ s : ℝ} (hτ : 0 < τ)
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q)
    (hs : (d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1) < s) :
    dimH (expShrinkingSet d q θ τ) ≤ ENNReal.ofReal s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hh1 : (1 : EReal) < logGrowthLiminf q := by
    have hlt : (1 : EReal) < ((τ + 1 : ℝ) : EReal) := by
      exact_mod_cast (show (1 : ℝ) < τ + 1 by linarith)
    exact hlt.trans hh
  have hs₀_pos : 0 < (d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1) :=
    div_pos (mul_pos hd_pos (pos_one_sub_mul_cumLogRatioLimsup hτ hq hh)) (by linarith)
  have hs_nonneg : 0 ≤ s := (hs₀_pos.trans hs).le
  obtain ⟨γ, hγ, hev_step⟩ :=
    eventually_rpow_lt_of_lt_logGrowthLiminf hq (by linarith : 1 < τ + 1) hh
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_step
  let N : ℕ := max 1 M₀
  have hN : 1 ≤ N := le_max_left 1 M₀
  have hstep : ∀ k : ℕ, N ≤ k → (q k : ℝ) ^ (τ + 1) ≤ (q (k + 1) : ℝ) := by
    intro k hk
    obtain ⟨hqk2, hk_lt⟩ := hM₀ k ((le_max_right 1 M₀).trans hk)
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q k by omega))
      hγ.le).trans hk_lt.le
  let η : ℝ := (τ + 1) * s - (d : ℝ) * (1 - τ * cumLogRatioLimsup q)
  have hη_pos : 0 < η := by
    have hlt : (d : ℝ) * (1 - τ * cumLogRatioLimsup q) < s * (τ + 1) :=
      (div_lt_iff₀ (by linarith)).mp hs
    dsimp [η]
    linarith
  let δ : ℝ := η / (3 * (d : ℝ) * τ)
  have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
  have hfreq := (frequently_gt_sub_cumLogRatioLimsup hq hh1 hδ_pos).mono fun _ h ↦ h.1
  have hdiv_tend : Tendsto (fun j : ℕ ↦ (d : ℝ) * Real.log 6 * ((j : ℝ) / Real.log (q j)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_div_log_atTop_zero hq hh1).const_mul ((d : ℝ) * Real.log 6)
  have hq_tend := tendsto_nat_atTop_of_one_lt_logGrowthLiminf hq hh1
  have hex_j : ∀ n : ℕ, ∃ j : ℕ, cumLogRatioLimsup q - δ < cumLogRatio q j ∧
      N ≤ j ∧ n + 2 ≤ q j ∧
      (d : ℝ) * Real.log 6 * ((j : ℝ) / Real.log (q j)) < η / 3 := fun n ↦
    (hfreq.and_eventually ((eventually_ge_atTop N).and
      ((hq_tend.eventually_ge_atTop (n + 2)).and
        (hdiv_tend.eventually (gt_mem_nhds (by linarith)))))).exists
  choose j hj_lim hj_N hj_q hj_div using hex_j
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.sqrt d / ((n : ℝ) + 2))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt d / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  let K : ℝ := (∏ k ∈ Finset.Ico 1 N, (q k : ℝ) ^ τ) ^ d * (2 * Real.sqrt d) ^ s
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs_nonneg hr_tend
    (fun n (idx : stageIndexFinset d q hq θ τ hN (j n)) ↦ stageCube q θ τ (j n) idx.1)
    (M := ENNReal.ofReal K) ENNReal.ofReal_ne_top
    (fun n idx ↦ ?_) (fun n ↦ expShrinkingSet_subset_iUnion_stageCube hq θ τ hN (hj_N n))
    (fun n ↦ ?_)
  · refine (ediam_stageCube_le q θ τ (j n) idx.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_ge : (1 : ℝ) ≤ (q (j n) : ℝ) := by
      exact_mod_cast (show 1 ≤ q (j n) by have := hj_q n; omega)
    have hrpow_le : halfWidth q τ (j n) ≤ (q (j n) : ℝ)⁻¹ := by
      dsimp [halfWidth]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge (by linarith)
    have hqn_ge : (n : ℝ) + 2 ≤ (q (j n) : ℝ) := by exact_mod_cast hj_q n
    calc 2 * Real.sqrt d * halfWidth q τ (j n)
        ≤ 2 * Real.sqrt d * (q (j n) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = 2 * Real.sqrt d / (q (j n) : ℝ) := (div_eq_mul_inv _ _).symm
      _ ≤ 2 * Real.sqrt d / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hqn_ge
  · have hqj2 : 2 ≤ q (j n) := by have := hj_q n; omega
    refine (tsum_ediam_stageCube_rpow_le_exp hd hq θ hτ hs_nonneg hN hstep (hj_N n) hqj2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hK_nonneg : 0 ≤ K := mul_nonneg
      (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) d)
      (Real.rpow_nonneg (by positivity) _)
    have hlog_pos : 0 < Real.log (q (j n)) :=
      Real.log_pos (by exact_mod_cast (show 1 < q (j n) by omega))
    have hcum : (d : ℝ) * (1 - τ * cumLogRatio q (j n)) <
        (d : ℝ) * (1 - τ * cumLogRatioLimsup q) + η / 3 := by
      have hmul : (d : ℝ) * τ * (cumLogRatioLimsup q - δ) <
          (d : ℝ) * τ * cumLogRatio q (j n) :=
        mul_lt_mul_of_pos_left (hj_lim n) (by positivity)
      have hδ_cancel : (d : ℝ) * τ * δ = η / 3 := by
        dsimp [δ]
        field_simp [hd_pos.ne', hτ.ne']
      linarith
    have hparen_neg : (d : ℝ) * Real.log 6 * ((j n : ℝ) / Real.log (q (j n))) +
        (d : ℝ) * (1 - τ * cumLogRatio q (j n)) - (τ + 1) * s < 0 := by
      have hdiv := hj_div n
      dsimp [η] at hcum hdiv
      linarith
    have hexp_le : Real.exp (Real.log (q (j n)) *
        ((d : ℝ) * Real.log 6 * ((j n : ℝ) / Real.log (q (j n))) +
          (d : ℝ) * (1 - τ * cumLogRatio q (j n)) - (τ + 1) * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlog_pos.le hparen_neg.le)
    calc K * Real.exp (Real.log (q (j n)) *
          ((d : ℝ) * Real.log 6 * ((j n : ℝ) / Real.log (q (j n))) +
            (d : ℝ) * (1 - τ * cumLogRatio q (j n)) - (τ + 1) * s))
        ≤ K * 1 := mul_le_mul_of_nonneg_left hexp_le hK_nonneg
      _ = K := mul_one K

end IteratedAdditiveCover

/-- For every dimension $d \in \mathbb{N}$, shift vector $\boldsymbol{\theta} \in \mathbb{R}^d$,
exponent $\tau > 0$, and positive integer sequence $(q_j)_{j \ge 1}$ satisfying
$\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the simultaneous inhomogeneous exponentially shrinking
set $\Lambda_d^{\boldsymbol{\theta}}(\tau)$ satisfies
$$\dim_H(\Lambda_d^{\boldsymbol{\theta}}(\tau)) \le
  \frac{d(1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q))}{\tau + 1}.$$ -/
theorem dimH_expShrinkingSet_le
    (d : ℕ) {q : ℕ → ℕ} (θ : EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    dimH (expShrinkingSet d q θ τ) ≤
      ENNReal.ofReal ((d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.Subsingleton.dimH_zero (Set.subsingleton_of_subsingleton)]
    exact zero_le
  · let s₀ : ℝ := (d : ℝ) * (1 - τ * cumLogRatioLimsup q) / (τ + 1)
    let sSeq : ℕ → ℝ := fun n ↦ s₀ + 1 / ((n : ℝ) + 1)
    have hsSeq_tend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (sSeq n)) Filter.atTop
        (nhds (ENNReal.ofReal s₀)) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hreal : Filter.Tendsto sSeq Filter.atTop (nhds s₀) := by
        simpa only [add_zero] using tendsto_const_nhds.add hdiv
      exact ENNReal.tendsto_ofReal hreal
    refine ge_of_tendsto hsSeq_tend (Filter.Eventually.of_forall fun n ↦
      dimH_expShrinkingSet_le_of_lt hd θ hτ hq hh ?_)
    dsimp [sSeq]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end Papers.arxiv_2302_10379
