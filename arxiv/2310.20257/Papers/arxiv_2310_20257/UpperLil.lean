module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2310_20257.Construction
public import Papers.arxiv_2310_20257.DyadicMaximal
public import Papers.arxiv_2310_20257.TrigPoly

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Erdős–Gál Upper Law of the Iterated Logarithm for Lacunary Cosine and Dyadic Cosine Sums

This module proves the sharp `1 / √2` almost-everywhere upper law of the iterated logarithm for
general Hadamard lacunary cosine sums and deduces the `(d : ℝ) / √2` almost-everywhere upper bound
for the dyadic cosine polynomial `dyadicCosinePoly d`, supporting Section 1 and Section 4 of
Christoph Aistleitner, Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law of
the iterated logarithm for lacunary systems* (`arXiv:2310.20257`,
`LiL_Lacunary.tex`), under standard Lean axioms.

## Proof architecture

1. **General Erdős–Gál upper LIL**: For any integer sequence `a : ℕ → ℕ` with `0 < a k` and
   `q * (a k : ℝ) ≤ (a (k + 1) : ℝ)` (`1 < q`, `k ≥ 1`), and any precision `δ > 0`, we interpolate
   partial sums along the geometric grid `M_m = ⌊(1 + θ) ^ m⌋₊`. Grid endpoint tails are bounded
   by the `(1 - η)` Riesz-product Chernoff bound `exists_lacunaryCosSum_chernoff`, and intra-block
   fluctuations on `(M_m, M_{m + 1}]` are bounded by the dyadic-tree chaining maximal inequality
   `exists_lacunaryCosSum_maximal_tail`. Both tail series converge by comparison with `p`-series,
   and the first Borel–Cantelli lemma (`MeasureTheory.ae_eventually_notMem`) together with a
   countable intersection over rational precisions `1 / (n + 1)` yields the simultaneous a.e.
   eventual bound, `EReal` `limsup` bound, `ℝ` `IsBoundedUnder` guard, and `ℝ` `limsup` bound on
   both `unitInterval` and `Set.Icc (0 : ℝ) 1`.
2. **Dyadic cosine polynomial deduction**: Since each scaled sequence `k ↦ 2 ^ j * a k` (`j < d`)
   remains positive and `q`-lacunary, applying the Erdős–Gál upper LIL to each harmonic mode and
   summing via the triangle inequality yields the sharp `(d : ℝ) / √2` upper LIL for
   `dyadicCosinePoly d`, specialized to `nSeq R ε` and along the block-endpoint subsequence
   `blockEnd R (i - 1)`.

## Main declarations

* `Papers.«arxiv-2310.20257».ae_eventually_abs_lacunaryCosSum_le`,
  `Papers.«arxiv-2310.20257».ae_limsup_ereal_abs_lacunaryCosSum_le`,
  `Papers.«arxiv-2310.20257».ae_isBoundedUnder_abs_lacunaryCosSum`,
  `Papers.«arxiv-2310.20257».ae_limsup_real_abs_lacunaryCosSum_le` (and `ae_restrict_Icc_*`
  counterparts): sharp `1 / √2` Erdős–Gál upper LIL for arbitrary `q`-lacunary cosine sums.
* `Papers.«arxiv-2310.20257».ae_eventually_abs_sum_dyadicCosinePoly_le`,
  `Papers.«arxiv-2310.20257».ae_limsup_ereal_abs_sum_dyadicCosinePoly_le`,
  `Papers.«arxiv-2310.20257».ae_isBoundedUnder_abs_sum_dyadicCosinePoly`,
  `Papers.«arxiv-2310.20257».ae_limsup_real_abs_sum_dyadicCosinePoly_le` (and `ae_restrict_Icc_*`
  counterparts): `(d : ℝ) / √2` upper LIL for `dyadicCosinePoly d` on any `q`-lacunary sequence.
* `Papers.«arxiv-2310.20257».ae_eventually_abs_sum_nSeq_dyadicCosinePoly_le`,
  `Papers.«arxiv-2310.20257».ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_le`,
  `Papers.«arxiv-2310.20257».ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly`,
  `Papers.«arxiv-2310.20257».ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le`,
  `Papers.«arxiv-2310.20257».ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le`:
  specialization to `nSeq R ε` (`2 ≤ R`, `0 ≤ ε`) and `blockEnd R (i - 1)`, plus concrete active
  witness `Papers.«arxiv-2310.20257».exists_upperLil_witness_half`.

## Source correspondence

* `LiL_Lacunary.tex`:
  - Section 1 (`\label{erd-gal}` upper bound):
    `Papers.«arxiv-2310.20257».ae_eventually_abs_lacunaryCosSum_le`,
    `Papers.«arxiv-2310.20257».ae_limsup_ereal_abs_lacunaryCosSum_le`,
    `Papers.«arxiv-2310.20257».ae_isBoundedUnder_abs_lacunaryCosSum`,
    `Papers.«arxiv-2310.20257».ae_limsup_real_abs_lacunaryCosSum_le`.
  - Section 4 (`\label{erd-gal-2}` and cumulative block-prefix bound at `N(i - 1)`):
    `Papers.«arxiv-2310.20257».ae_eventually_abs_sum_dyadicCosinePoly_le`,
    `Papers.«arxiv-2310.20257».ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_le`,
    `Papers.«arxiv-2310.20257».ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le`,
    `Papers.«arxiv-2310.20257».ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2310_20257

/-! ### 1. Measure-Carrier Equivalence, Filter Limsup Bridges, and Analytic Helpers -/

private lemma ae_unitInterval_iff_ae_restrict_Icc {P : ℝ → Prop} :
    (∀ᵐ x : unitInterval ∂volume, P (x : ℝ)) ↔
      ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), P x := by
  rw [ae_iff, ae_iff, unitInterval.volume_apply, Measure.restrict_apply' measurableSet_Icc]
  have heq : Subtype.val '' {x : unitInterval | ¬P (x : ℝ)} =
      {x : ℝ | ¬P x} ∩ Set.Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨hyP, hyI⟩
      exact ⟨⟨y, hyI⟩, hyP, rfl⟩
  rw [heq]

private lemma isBoundedUnder_of_forall_pos_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, u N ≤ c + δ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
  ⟨c + 1, by simpa using h 1 one_pos⟩

private lemma limsup_real_le_of_forall_pos_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (hu_nn : ∀ N : ℕ, 0 ≤ u N)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, u N ≤ c + δ) :
    Filter.limsup u Filter.atTop ≤ c := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hu_nn
  exact le_of_forall_pos_le_add fun δ hδ ↦ Filter.limsup_le_of_le hcobdd (h δ hδ)

private lemma limsup_ereal_le_of_forall_pos_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, u N ≤ c + δ) :
    Filter.limsup (fun N : ℕ ↦ (u N : EReal)) Filter.atTop ≤ (c : EReal) := by
  set L : EReal := Filter.limsup (fun N : ℕ ↦ (u N : EReal)) Filter.atTop
  have hL_le : ∀ δ : ℝ, 0 < δ → L ≤ ((c + δ : ℝ) : EReal) := fun δ hδ ↦
    Filter.limsup_le_of_le (h := (h δ hδ).mono fun _ hN ↦ EReal.coe_le_coe_iff.mpr hN)
  by_cases hbot : L = ⊥
  · rw [hbot]
    exact bot_le
  · have htop : L ≠ ⊤ :=
      (lt_of_le_of_lt (hL_le 1 one_pos) (EReal.coe_lt_top (c + 1))).ne
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hδ' := hL_le δ hδ
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hδ'
    exact hδ'

private lemma ae_forall_pos_eventually_le_of_forall_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℕ → ℝ} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂μ, ∀ᶠ N : ℕ in Filter.atTop, u x N ≤ c + δ) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, u x N ≤ c + δ := by
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, ∀ᶠ N : ℕ in Filter.atTop, u x N ≤ c + 1 / ((n : ℝ) + 1) :=
    ae_all_iff.mpr fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with x hx δ hδ
  let n : ℕ := ⌊1 / δ⌋₊
  have hn_gt : 1 / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
  have hinv_lt : 1 / ((n : ℝ) + 1) < δ := (one_div_lt (by positivity) hδ).mpr hn_gt
  exact (hx n).mono fun N hN ↦ hN.trans (by linarith)

private lemma ae_restrict_Icc_eventually_notMem_of_summable (S : ℕ → Set ℝ) {B : ℕ → ℝ}
    (hB_nn : ∀ m, 0 ≤ B m) (hB_sum : Summable B)
    (hev : ∀ᶠ m : ℕ in Filter.atTop, S m ⊆ Set.Icc (0 : ℝ) 1 ∧ volume.real (S m) ≤ B m) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ᶠ m : ℕ in Filter.atTop, x ∉ S m := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let S' : ℕ → Set ℝ := fun m ↦ if m₀ ≤ m then S m else ∅
  have hIcc_ne_top : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hterm : ∀ m : ℕ, μ (S' m) ≤ ENNReal.ofReal (B m) := by
    intro m
    dsimp only [S']
    split_ifs with hm
    · obtain ⟨hsub, hmeas⟩ := hm₀ m hm
      have hfin : volume (S m) ≠ ⊤ := measure_ne_top_of_subset hsub hIcc_ne_top
      have hμ_eq : μ (S m) = volume (S m) := by
        rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
      rw [hμ_eq, ← ENNReal.ofReal_toReal hfin, ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hmeas
    · simp
  have htsum_lt : (∑' m : ℕ, μ (S' m)) < ⊤ :=
    lt_of_le_of_lt (tsum_le_tsum hterm)
      (by rw [← ENNReal.ofReal_tsum_of_nonneg hB_nn hB_sum]; exact ENNReal.ofReal_lt_top)
  filter_upwards [ae_eventually_notMem htsum_lt.ne] with x hx
  filter_upwards [hx, Filter.eventually_ge_atTop m₀] with m hm_not hm_ge
  simp only [S', ite_eq_left_iff.mpr fun h ↦ (h hm_ge).elim] at hm_not
  exact hm_not

private lemma one_lt_log_and_log_log_of_ge {x : ℝ} (hx : 21 ≤ x) :
    1 < Real.log x ∧ 1 < Real.log (Real.log x) := by
  have he_lt_11_4 : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_lt_3 : Real.exp 1 < 3 := lt_trans he_lt_11_4 (by norm_num)
  have hexp3_lt : Real.exp 3 < 21 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
    rw [hpow]
    exact lt_trans (pow_lt_pow_left₀ he_lt_11_4 (Real.exp_pos 1).le (by decide)) (by norm_num)
  have hexp_exp_lt : Real.exp (Real.exp 1) < x :=
    lt_of_lt_of_le (lt_trans (Real.exp_lt_exp.mpr he_lt_3) hexp3_lt) hx
  have he_lt_log : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp_exp_lt
  have he_gt1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact ⟨lt_trans he_gt1 he_lt_log,
    (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) he_lt_log)).mpr he_lt_log⟩

private lemma sqrt_mul_log_log_le_mul_self {B c x : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hx21 : 21 ≤ x) (hx_large : (2 * B / c) ^ 4 ≤ x) :
    B * Real.sqrt (x * Real.log (Real.log x)) ≤ c * x := by
  obtain ⟨hlog_gt1, hll_gt1⟩ := one_lt_log_and_log_log_of_ge hx21
  set w : ℝ := Real.sqrt (Real.sqrt x)
  have hx_pos : 0 < x := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hw4 : w ^ 4 = x := by
    have hw2 : w ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    calc
      w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hw2]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_x : Real.log x ≤ 4 * w := by
    rw [← hw4, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hw_pos]
  have hll_le : Real.log (Real.log x) ≤ 4 * w ^ 2 := by
    have h1 : Real.log (Real.log x) ≤ Real.log x - 1 :=
      Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hlog_gt1)
    nlinarith [sq_nonneg (w - 1)]
  have hsqrt_le : Real.sqrt (x * Real.log (Real.log x)) ≤ 2 * w ^ 3 := by
    have hprod : x * Real.log (Real.log x) ≤ (2 * w ^ 3) ^ 2 := by
      calc
        x * Real.log (Real.log x) ≤ w ^ 4 * (4 * w ^ 2) := by
          rw [hw4]
          exact mul_le_mul_of_nonneg_left hll_le hx_pos.le
        _ = (2 * w ^ 3) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have h2B_le_cw : 2 * B ≤ c * w := by
    have hdiv_le_w : 2 * B / c ≤ w := by
      by_contra hgt
      push Not at hgt
      linarith [pow_lt_pow_left₀ hgt hw_pos.le (by decide : 4 ≠ 0)]
    linarith [(div_le_iff₀ hc).mp hdiv_le_w]
  calc
    B * Real.sqrt (x * Real.log (Real.log x))
      ≤ B * (2 * w ^ 3) := mul_le_mul_of_nonneg_left hsqrt_le hB
    _ = (2 * B) * w ^ 3 := by ring
    _ ≤ (c * w) * w ^ 3 := mul_le_mul_of_nonneg_right h2B_le_cw (by positivity)
    _ = c * w ^ 4 := by ring
    _ = c * x := by rw [hw4]

private lemma sqrt_mul_log_log_mono {x y : ℝ} (hx : 21 ≤ x) (hxy : x ≤ y) :
    Real.sqrt (x * Real.log (Real.log x)) ≤ Real.sqrt (y * Real.log (Real.log y)) := by
  obtain ⟨hlog_x_gt1, hll_x⟩ := one_lt_log_and_log_log_of_ge hx
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log (lt_trans zero_lt_one hlog_x_gt1) hlog_le
  exact Real.sqrt_le_sqrt (mul_le_mul hxy hll_le (by linarith) (by linarith))

private lemma one_add_div_eight_le_pow (u : ℕ) : (1 : ℝ) + (u : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 9 / 8)
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    linarith

private lemma one_add_div_three_le_pow (u : ℕ) : (1 : ℝ) + (u : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 4 / 3)
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    linarith

private lemma one_add_sq_div_twenty_four_le_pow_three_halves (u : ℕ) :
    (1 : ℝ) + (u : ℝ) ^ 2 / 24 ≤ (3 / 2 : ℝ) ^ u := by
  have hprod : ((1 : ℝ) + (u : ℝ) / 8) * ((1 : ℝ) + (u : ℝ) / 3) ≤ (3 / 2 : ℝ) ^ u := by
    calc
      ((1 : ℝ) + (u : ℝ) / 8) * ((1 : ℝ) + (u : ℝ) / 3)
        ≤ (9 / 8 : ℝ) ^ u * (4 / 3 : ℝ) ^ u :=
          mul_le_mul (one_add_div_eight_le_pow u) (one_add_div_three_le_pow u)
            (by positivity) (by positivity)
      _ = ((9 / 8 : ℝ) * (4 / 3 : ℝ)) ^ u := (mul_pow _ _ u).symm
      _ = (3 / 2 : ℝ) ^ u := by norm_num
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  nlinarith

/-! ### 2. Geometric-Grid Tail Estimates and Core Erdős–Gál Upper LIL -/

private lemma tendsto_floor_pow_real_atTop {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun m : ℕ ↦ ((⌊β ^ m⌋₊ : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun K ↦ ?_
  obtain ⟨m₀, _, hm₀⟩ := exists_pow_gt_of_one_lt hβ (max K 1 + 1)
  refine ⟨m₀ + 1, fun m hm ↦ ?_⟩
  have hpow : max K 1 + 1 < β ^ m := lt_of_lt_of_le hm₀ (pow_le_pow_right₀ hβ.le hm)
  linarith [Nat.lt_floor_add_one (β ^ m), le_max_left K 1]

private lemma eventually_log_geom_grid_ge {β : ℝ} (hβ : 1 < β) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (Real.log β / 2) * (m : ℝ) ≤ Real.log ((⌊β ^ m⌋₊ : ℕ) : ℝ) := by
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have htend := tendsto_floor_pow_real_atTop hβ
  filter_upwards [htend.eventually (Filter.eventually_ge_atTop 2),
    Filter.eventually_ge_atTop (⌈2 * Real.log 2 / Real.log β⌉₊ + 1)] with m hm2 hm_large
  have hpow_ge2 : 2 ≤ β ^ m := hm2.trans (Nat.floor_le (by positivity))
  have hhalf : β ^ m / 2 ≤ ((⌊β ^ m⌋₊ : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one (β ^ m)]
  have hlog_half : (m : ℝ) * Real.log β - Real.log 2 ≤ Real.log ((⌊β ^ m⌋₊ : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hhalf
    rwa [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at h1
  have hdiv : 2 * Real.log 2 / Real.log β ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hm_large))
  have hm_log : 2 * Real.log 2 ≤ (m : ℝ) * Real.log β := (div_le_iff₀ hlogβ).mp hdiv
  linarith

private lemma geom_grid_step_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) {m : ℕ}
    (hm : 2 / θ ≤ ((⌊(1 + θ) ^ m⌋₊ : ℕ) : ℝ)) :
    let M_m := ⌊(1 + θ) ^ m⌋₊
    let M_succ := ⌊(1 + θ) ^ (m + 1)⌋₊
    let L_m := M_succ - M_m
    let r_m := Nat.log 2 L_m + 1
    M_m ≤ M_succ ∧
    1 ≤ L_m ∧
    L_m < 2 ^ r_m ∧
    (θ / 2) * (M_m : ℝ) ≤ (2 : ℝ) ^ r_m ∧
    (2 : ℝ) ^ r_m ≤ 4 * θ * (M_m : ℝ) := by
  intro M_m M_succ L_m r_m
  have hβ_ge1 : 1 ≤ 1 + θ := by linarith
  have hM_mono : M_m ≤ M_succ :=
    Nat.floor_mono (pow_le_pow_right₀ hβ_ge1 (Nat.le_succ m))
  have hθM_ge2 : 2 ≤ θ * (M_m : ℝ) := by
    have := (div_le_iff₀ hθ0).mp hm
    linarith
  have hpow_ge : (M_m : ℝ) ≤ (1 + θ) ^ m := Nat.floor_le (by positivity)
  have hpow_lt : (1 + θ) ^ m < (M_m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsucc_gt : (1 + θ) ^ (m + 1) - 1 < (M_succ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((1 + θ) ^ (m + 1))]
  have hsucc_le : (M_succ : ℝ) ≤ (1 + θ) ^ (m + 1) := Nat.floor_le (by positivity)
  have hL_cast : (L_m : ℝ) = (M_succ : ℝ) - (M_m : ℝ) := Nat.cast_sub hM_mono
  have hL_lo : (θ / 2) * (M_m : ℝ) ≤ (L_m : ℝ) := by
    have hexp : (1 + θ) ^ (m + 1) = (1 + θ) * (1 + θ) ^ m := pow_succ' (1 + θ) m
    have h1 : (M_m : ℝ) + θ * (M_m : ℝ) ≤ (1 + θ) ^ (m + 1) := by rw [hexp]; nlinarith
    linarith
  have hL_hi : (L_m : ℝ) ≤ 2 * θ * (M_m : ℝ) := by
    have hexp : (1 + θ) ^ (m + 1) = (1 + θ) * (1 + θ) ^ m := pow_succ' (1 + θ) m
    have h1 : (1 + θ) ^ (m + 1) < (M_m : ℝ) + θ * (M_m : ℝ) + (1 + θ) := by rw [hexp]; nlinarith
    linarith
  have hL1_real : (1 : ℝ) ≤ (L_m : ℝ) := by linarith
  have hL1 : 1 ≤ L_m := by exact_mod_cast hL1_real
  have hL_lt_2r : L_m < 2 ^ r_m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L_m
  have h2r_le_2L : 2 ^ r_m ≤ 2 * L_m := by
    dsimp [r_m]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hL_le_2r_real : (L_m : ℝ) ≤ (2 : ℝ) ^ r_m := by exact_mod_cast hL_lt_2r.le
  have h2r_le_2L_real : (2 : ℝ) ^ r_m ≤ 2 * (L_m : ℝ) := by exact_mod_cast h2r_le_2L
  exact ⟨hM_mono, hL1, hL_lt_2r, hL_lo.trans hL_le_2r_real, by linarith⟩

private lemma max_tail_upper_thresh_of_large_u {θ δ₀ c₂ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4)
    (hδ₀ : 0 < δ₀) (hc₂ : 0 < c₂) {M_m r_m : ℕ} (hM21 : 21 ≤ (M_m : ℝ))
    (h2r_lo : (θ / 2) * (M_m : ℝ) ≤ (2 : ℝ) ^ r_m)
    (hu_large : max 2 (⌈48 * ((δ₀ / 2) ^ 2 * (8 / θ) *
        max (Real.log (8 / θ)) (Real.log 8)) / c₂ ^ 2⌉₊ + 1) ≤ r_m / 3) :
    (δ₀ / 2) * Real.sqrt ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ))) ≤
      c₂ * (4 / 3 : ℝ) ^ (r_m - r_m / 3) * (2 : ℝ) ^ (r_m / 3) := by
  obtain ⟨hlog_gt1, hll_gt1⟩ := one_lt_log_and_log_log_of_ge hM21
  set u : ℕ := r_m / 3
  have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu_large
  have h2r_hi_u : (2 : ℝ) ^ r_m ≤ 4 * (8 : ℝ) ^ u := by
    have hrm_le : r_m ≤ 3 * u + 2 := by omega
    calc
      (2 : ℝ) ^ r_m ≤ (2 : ℝ) ^ (3 * u + 2) := pow_le_pow_right₀ (by norm_num) hrm_le
      _ = ((2 : ℝ) ^ 3) ^ u * (2 : ℝ) ^ 2 := by rw [pow_add, pow_mul]
      _ = 4 * (8 : ℝ) ^ u := by norm_num; ring
  have hM_le_8u : (M_m : ℝ) ≤ (8 / θ) * (8 : ℝ) ^ u := by
    have h1 : (θ / 2) * (M_m : ℝ) ≤ 4 * (8 : ℝ) ^ u := h2r_lo.trans h2r_hi_u
    exact ((le_div_iff₀' (by positivity)).mpr h1).trans_eq (by ring)
  have h8θ_gt1 : 1 < 8 / θ := by rw [one_lt_div hθ0]; linarith
  have hlog_M : Real.log (M_m : ℝ) ≤ Real.log (8 / θ) + (u : ℝ) * Real.log 8 := by
    have h1 := Real.log_le_log (by linarith : (0 : ℝ) < M_m) hM_le_8u
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have hll_le_log : Real.log (Real.log (M_m : ℝ)) ≤ Real.log (M_m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hlog_gt1)]
  set C_log : ℝ := max (Real.log (8 / θ)) (Real.log 8)
  have hC_log_pos : 0 < C_log := lt_of_lt_of_le (Real.log_pos h8θ_gt1) (le_max_left _ _)
  have hll_bound : Real.log (Real.log (M_m : ℝ)) ≤ C_log * (1 + (u : ℝ)) := by
    have h1 : Real.log (8 / θ) ≤ C_log := le_max_left _ _
    have h2 : Real.log 8 ≤ C_log := le_max_right _ _
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    nlinarith
  set K_c : ℝ := (δ₀ / 2) ^ 2 * (8 / θ) * C_log
  have hlhs_sq : ((δ₀ / 2) * Real.sqrt ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ)))) ^ 2 ≤
      K_c * (1 + (u : ℝ)) * (8 : ℝ) ^ u := by
    have hll_nn : 0 ≤ Real.log (Real.log (M_m : ℝ)) := le_of_lt (lt_trans zero_lt_one hll_gt1)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      (δ₀ / 2) ^ 2 * ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ)))
        ≤ (δ₀ / 2) ^ 2 * (((8 / θ) * (8 : ℝ) ^ u) * (C_log * (1 + (u : ℝ)))) := by gcongr
      _ = K_c * (1 + (u : ℝ)) * (8 : ℝ) ^ u := by dsimp [K_c]; ring
  have hu_coef : 48 * K_c / c₂ ^ 2 ≤ (u : ℝ) := by
    have hnat : ⌈48 * K_c / c₂ ^ 2⌉₊ + 1 ≤ u := le_trans (le_max_right _ _) hu_large
    have hcast : ((⌈48 * K_c / c₂ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith [Nat.le_ceil (48 * K_c / c₂ ^ 2)]
  have hquad_dom : K_c * (1 + (u : ℝ)) ≤ c₂ ^ 2 * ((1 : ℝ) + (u : ℝ) ^ 2 / 24) := by
    have hK_nn : 0 ≤ K_c := by positivity
    have hmul := (div_le_iff₀ (sq_pos_of_pos hc₂)).mp hu_coef
    have hu2_real : (2 : ℝ) ≤ (u : ℝ) := Nat.ofNat_le_cast.mpr hu2
    nlinarith
  have hrhs_ge_32_9 : (32 / 9 : ℝ) ^ u ≤ (4 / 3 : ℝ) ^ (r_m - u) * (2 : ℝ) ^ u := by
    have h2u_le : 2 * u ≤ r_m - u := by omega
    calc
      (32 / 9 : ℝ) ^ u = ((4 / 3 : ℝ) ^ 2) ^ u * (2 : ℝ) ^ u := by rw [← mul_pow]; norm_num
      _ = (4 / 3 : ℝ) ^ (2 * u) * (2 : ℝ) ^ u := by rw [pow_mul]
      _ ≤ (4 / 3 : ℝ) ^ (r_m - u) * (2 : ℝ) ^ u := by gcongr; norm_num
  have h12_le : (8 : ℝ) ^ u * ((1 : ℝ) + (u : ℝ) ^ 2 / 24) ≤ ((32 / 9 : ℝ) ^ u) ^ 2 := by
    calc
      (8 : ℝ) ^ u * ((1 : ℝ) + (u : ℝ) ^ 2 / 24)
        ≤ (8 : ℝ) ^ u * (3 / 2 : ℝ) ^ u :=
          mul_le_mul_of_nonneg_left (one_add_sq_div_twenty_four_le_pow_three_halves u)
            (by positivity)
      _ = (12 : ℝ) ^ u := by rw [← mul_pow]; norm_num
      _ ≤ (1024 / 81 : ℝ) ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
      _ = ((32 / 9 : ℝ) ^ u) ^ 2 := by rw [← pow_mul, mul_comm u 2, pow_mul]; norm_num
  have hsq_le : ((δ₀ / 2) * Real.sqrt ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ)))) ^ 2 ≤
      (c₂ * (32 / 9 : ℝ) ^ u) ^ 2 := by
    calc
      ((δ₀ / 2) * Real.sqrt ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ)))) ^ 2
        ≤ K_c * (1 + (u : ℝ)) * (8 : ℝ) ^ u := hlhs_sq
      _ ≤ (c₂ ^ 2 * ((1 : ℝ) + (u : ℝ) ^ 2 / 24)) * (8 : ℝ) ^ u :=
          mul_le_mul_of_nonneg_right hquad_dom (by positivity)
      _ = c₂ ^ 2 * ((8 : ℝ) ^ u * ((1 : ℝ) + (u : ℝ) ^ 2 / 24)) := by ring
      _ ≤ c₂ ^ 2 * ((32 / 9 : ℝ) ^ u) ^ 2 := mul_le_mul_of_nonneg_left h12_le (by positivity)
      _ = (c₂ * (32 / 9 : ℝ) ^ u) ^ 2 := by ring
  have hle_32_9 : (δ₀ / 2) * Real.sqrt ((M_m : ℝ) * Real.log (Real.log (M_m : ℝ))) ≤
      c₂ * (32 / 9 : ℝ) ^ u := by
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
  exact hle_32_9.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhs_ge_32_9 hc₂.le)

private lemma geom_grid_end_tail_le {a : ℕ → ℕ} {δ₀ η p c₁ κ : ℝ} {m M : ℕ}
    (hδ₀ : 0 < δ₀) (hp_pos : 0 < p) (hp_exp : p ≤ (1 - η) * (1 + δ₀ / 2) ^ 2)
    (hc₁ : 0 < c₁) (hκ : 0 < κ) (hm1 : 1 ≤ m)
    (hM21 : 21 ≤ (M : ℝ)) (hM_c₁ : (2 * (1 + δ₀ / 2) / c₁) ^ 4 ≤ (M : ℝ))
    (hlog_ge : κ * (m : ℝ) ≤ Real.log (M : ℝ))
    (hchern_M : ∀ {lam : ℝ}, 0 < lam → lam ≤ c₁ * (M : ℝ) →
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          lam ≤ |∑ k ∈ Finset.Ioc 0 (0 + M), Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ≤
        4 * Real.exp (-(1 - η) * lam ^ 2 / (M : ℝ))) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        (1 + δ₀ / 2) * Real.sqrt ((M : ℝ) * Real.log (Real.log (M : ℝ))) ≤
          |∑ k ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (a k : ℝ) * x)|} ≤
      (4 * (κ ^ p)⁻¹) * ((m : ℝ) ^ p)⁻¹ := by
  obtain ⟨_, hll_gt1⟩ := one_lt_log_and_log_log_of_ge hM21
  let lam : ℝ := (1 + δ₀ / 2) * Real.sqrt ((M : ℝ) * Real.log (Real.log (M : ℝ)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlam_pos : 0 < lam := mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith))
  have hlam_hi : lam ≤ c₁ * (M : ℝ) :=
    sqrt_mul_log_log_le_mul_self (by positivity) hc₁ hM21 hM_c₁
  have hfin : Finset.Icc 1 M = Finset.Ioc 0 (0 + M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hfin]
  refine (hchern_M hlam_pos hlam_hi).trans ?_
  have hexp_le : -(1 - η) * lam ^ 2 / (M : ℝ) ≤ -p * Real.log (Real.log (M : ℝ)) := by
    have hsq : lam ^ 2 / (M : ℝ) = (1 + δ₀ / 2) ^ 2 * Real.log (Real.log (M : ℝ)) := by
      dsimp [lam]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [show -(1 - η) * lam ^ 2 / (M : ℝ) = -(1 - η) * (lam ^ 2 / (M : ℝ)) by ring, hsq]
    nlinarith
  have hκm_pos : 0 < κ * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  have hlog_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hκm_pos hlog_ge
  have hrpow_eq : Real.exp (-p * Real.log (Real.log (M : ℝ))) = ((Real.log (M : ℝ)) ^ p)⁻¹ := by
    rw [mul_comm (-p), ← Real.rpow_def_of_pos hlog_pos, Real.rpow_neg hlog_pos.le]
  have hrpow_le : ((Real.log (M : ℝ)) ^ p)⁻¹ ≤ (κ ^ p)⁻¹ * ((m : ℝ) ^ p)⁻¹ := by
    have hpow_le : (κ * (m : ℝ)) ^ p ≤ (Real.log (M : ℝ)) ^ p :=
      Real.rpow_le_rpow hκm_pos.le hlog_ge hp_pos.le
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hκm_pos p) hpow_le
    rwa [Real.mul_rpow hκ.le (Nat.cast_nonneg m), mul_inv] at hinv
  calc
    4 * Real.exp (-(1 - η) * lam ^ 2 / (M : ℝ))
      ≤ 4 * Real.exp (-p * Real.log (Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = 4 * ((Real.log (M : ℝ)) ^ p)⁻¹ := by rw [hrpow_eq]
    _ ≤ 4 * ((κ ^ p)⁻¹ * ((m : ℝ) ^ p)⁻¹) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    _ = (4 * (κ ^ p)⁻¹) * ((m : ℝ) ^ p)⁻¹ := by ring

private lemma geom_grid_inc_tail_le {a : ℕ → ℕ} {δ₀ θ c₂ κ : ℝ} {N₂ m M r : ℕ}
    (hδ₀ : 0 < δ₀) (hθ0 : 0 < θ) (hθ_le : θ ≤ 1 / 4) (hθ_4096 : 4096 * θ ≤ (δ₀ / 2) ^ 2)
    (hc₂ : 0 < c₂) (hκ : 0 < κ) (hm1 : 1 ≤ m) (hM21 : 21 ≤ (M : ℝ))
    (h2r_lo : (θ / 2) * (M : ℝ) ≤ (2 : ℝ) ^ r)
    (h2r_hi : (2 : ℝ) ^ r ≤ 4 * θ * (M : ℝ))
    (hM_N₂ : (8 / θ) * (N₂ : ℝ) ^ 3 ≤ (M : ℝ))
    (hM_lo : (8 / θ) * (256 * θ / δ₀ ^ 2 + 1) ^ 3 ≤ (M : ℝ))
    (hM_ureq : (8 / θ) * (8 : ℝ) ^ (max 2 (⌈48 * ((δ₀ / 2) ^ 2 * (8 / θ) *
        max (Real.log (8 / θ)) (Real.log 8)) / c₂ ^ 2⌉₊ + 1)) ≤ (M : ℝ))
    (hlog_ge : κ * (m : ℝ) ≤ Real.log (M : ℝ))
    (hmax_M : ∀ s₀ : ℕ, s₀ ≤ r → ∀ {lam : ℝ}, N₂ ≤ 2 ^ s₀ →
      4 * (2 : ℝ) ^ s₀ ≤ lam → lam ≤ c₂ * (4 / 3 : ℝ) ^ (r - s₀) * (2 : ℝ) ^ s₀ →
      1024 * (2 : ℝ) ^ r ≤ lam ^ 2 →
      volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
          ∃ k ≤ 2 ^ r,
            lam ≤ |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
        140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r))) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        ∃ k ≤ 2 ^ r,
          (δ₀ / 2) * Real.sqrt ((M : ℝ) * Real.log (Real.log (M : ℝ))) ≤
            |∑ i ∈ Finset.Ioc M (M + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|} ≤
      (140 * (κ ^ (2 : ℝ))⁻¹) * ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
  obtain ⟨_, hll_gt1⟩ := one_lt_log_and_log_log_of_ge hM21
  let u : ℕ := r / 3
  let lam : ℝ := (δ₀ / 2) * Real.sqrt ((M : ℝ) * Real.log (Real.log (M : ℝ)))
  have hlam_sq_eq : lam ^ 2 = (δ₀ / 2) ^ 2 * ((M : ℝ) * Real.log (Real.log (M : ℝ))) := by
    dsimp [lam]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hs₀_le : u ≤ r := Nat.div_le_self r 3
  have h8u_lo : (θ / 8) * (M : ℝ) ≤ (8 : ℝ) ^ u := by
    have hrm_le : r ≤ 3 * u + 2 := by omega
    have h2r_u : (2 : ℝ) ^ r ≤ 4 * (8 : ℝ) ^ u := by
      calc
        (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (3 * u + 2) := pow_le_pow_right₀ (by norm_num) hrm_le
        _ = ((2 : ℝ) ^ 3) ^ u * (2 : ℝ) ^ 2 := by rw [pow_add, pow_mul]
        _ = 4 * (8 : ℝ) ^ u := by norm_num; ring
    linarith
  have h8u_hi : (8 : ℝ) ^ u ≤ 4 * θ * (M : ℝ) := by
    have h3u_le : 3 * u ≤ r := Nat.mul_div_le r 3
    calc
      (8 : ℝ) ^ u = ((2 : ℝ) ^ 3) ^ u := by norm_num
      _ = (2 : ℝ) ^ (3 * u) := (pow_mul 2 3 u).symm
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) h3u_le
      _ ≤ 4 * θ * (M : ℝ) := h2r_hi
  have hN₂_le : N₂ ≤ 2 ^ u := by
    have hcube : (N₂ : ℝ) ^ 3 ≤ ((2 : ℝ) ^ u) ^ 3 := by
      have h1 : (N₂ : ℝ) ^ 3 ≤ (θ / 8) * (M : ℝ) := by
        have := mul_le_mul_of_nonneg_left hM_N₂ (by positivity : 0 ≤ θ / 8)
        rwa [← mul_assoc, show (θ / 8) * (8 / θ) = 1 by field_simp, one_mul] at this
      exact (h1.trans h8u_lo).trans_eq (by rw [← pow_mul, mul_comm u 3, pow_mul]; norm_num)
    by_contra hgt
    push Not at hgt
    have hgt_r : (2 : ℝ) ^ u < (N₂ : ℝ) := by exact_mod_cast hgt
    linarith [pow_lt_pow_left₀ hgt_r (by positivity) (by decide : 3 ≠ 0)]
  have hlam_lo : 4 * (2 : ℝ) ^ u ≤ lam := by
    have h2u_ge : 256 * θ / δ₀ ^ 2 ≤ (2 : ℝ) ^ u := by
      have h1 : (256 * θ / δ₀ ^ 2 + 1) ^ 3 ≤ ((2 : ℝ) ^ u) ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hM_lo (by positivity : 0 ≤ θ / 8)
        rw [← mul_assoc, show (θ / 8) * (8 / θ) = 1 by field_simp, one_mul] at hmul
        exact (hmul.trans h8u_lo).trans_eq (by rw [← pow_mul, mul_comm u 3, pow_mul]; norm_num)
      by_contra hlt
      push Not at hlt
      have hlt1 : (2 : ℝ) ^ u < 256 * θ / δ₀ ^ 2 + 1 := by linarith
      linarith [pow_lt_pow_left₀ hlt1 (by positivity) (by decide : 3 ≠ 0)]
    have hsq_le : (4 * (2 : ℝ) ^ u) ^ 2 ≤ lam ^ 2 := by
      have hcoef := (div_le_iff₀ (sq_pos_of_pos hδ₀)).mp h2u_ge
      have h8u_split : (8 : ℝ) ^ u = (2 : ℝ) ^ u * ((2 : ℝ) ^ u) ^ 2 := by
        rw [← pow_succ', ← pow_mul, mul_comm u 3, pow_mul]; norm_num
      have hMm_ge : (2 : ℝ) ^ u * ((2 : ℝ) ^ u) ^ 2 ≤ 4 * θ * (M : ℝ) := h8u_split ▸ h8u_hi
      have h16_le : 16 * ((2 : ℝ) ^ u) ^ 2 ≤ (δ₀ / 2) ^ 2 * (M : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hMm_ge (by positivity : 0 ≤ δ₀ ^ 2 / (16 * θ))
        have hcancel : (δ₀ ^ 2 / (16 * θ)) * (4 * θ * (M : ℝ)) =
            (δ₀ / 2) ^ 2 * (M : ℝ) := by field_simp; ring
        rw [hcancel] at hmul
        have hdiv16 : 16 ≤ (δ₀ ^ 2 / (16 * θ)) * (2 : ℝ) ^ u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have hlhs : 16 * ((2 : ℝ) ^ u) ^ 2 ≤
            (δ₀ ^ 2 / (16 * θ)) * ((2 : ℝ) ^ u * ((2 : ℝ) ^ u) ^ 2) := by
          nlinarith [show 0 ≤ ((2 : ℝ) ^ u) ^ 2 by positivity]
        exact hlhs.trans hmul
      rw [hlam_sq_eq]
      calc
        (4 * (2 : ℝ) ^ u) ^ 2 = 16 * ((2 : ℝ) ^ u) ^ 2 := by ring
        _ ≤ (δ₀ / 2) ^ 2 * (M : ℝ) := h16_le
        _ ≤ (δ₀ / 2) ^ 2 * ((M : ℝ) * Real.log (Real.log (M : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_right (by positivity) hll_gt1.le) (by positivity)
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hlam_nn] at this
  have hu_ge_req : max 2 (⌈48 * ((δ₀ / 2) ^ 2 * (8 / θ) *
      max (Real.log (8 / θ)) (Real.log 8)) / c₂ ^ 2⌉₊ + 1) ≤ u := by
    have h8_le : (8 : ℝ) ^ (max 2 (⌈48 * ((δ₀ / 2) ^ 2 * (8 / θ) *
        max (Real.log (8 / θ)) (Real.log 8)) / c₂ ^ 2⌉₊ + 1)) ≤ (8 : ℝ) ^ u := by
      have hmul := mul_le_mul_of_nonneg_left hM_ureq (by positivity : 0 ≤ θ / 8)
      rw [← mul_assoc, show (θ / 8) * (8 / θ) = 1 by field_simp, one_mul] at hmul
      exact hmul.trans h8u_lo
    by_contra hlt
    push Not at hlt
    linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 8) hlt]
  have hlam_hi : lam ≤ c₂ * (4 / 3 : ℝ) ^ (r - u) * (2 : ℝ) ^ u :=
    max_tail_upper_thresh_of_large_u hθ0 hθ_le hδ₀ hc₂ hM21 h2r_lo hu_ge_req
  have hlam_sq : 1024 * (2 : ℝ) ^ r ≤ lam ^ 2 := by
    rw [hlam_sq_eq]
    calc
      1024 * (2 : ℝ) ^ r ≤ 4096 * θ * (M : ℝ) := by linarith
      _ ≤ (δ₀ / 2) ^ 2 * (M : ℝ) := mul_le_mul_of_nonneg_right hθ_4096 (by positivity)
      _ ≤ (δ₀ / 2) ^ 2 * ((M : ℝ) * Real.log (Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (by positivity) hll_gt1.le) (by positivity)
  refine (hmax_M u hs₀_le hN₂_le hlam_lo hlam_hi hlam_sq).trans ?_
  have hexp_le : -lam ^ 2 / (512 * (2 : ℝ) ^ r) ≤ -(2 : ℝ) * Real.log (Real.log (M : ℝ)) := by
    have hdiv_ge : (2 : ℝ) * Real.log (Real.log (M : ℝ)) ≤ lam ^ 2 / (512 * (2 : ℝ) ^ r) := by
      rw [le_div_iff₀ (by positivity), hlam_sq_eq]
      have h1 : 512 * (2 : ℝ) ^ r ≤ 2048 * θ * (M : ℝ) := by linarith
      have h2 : 4096 * θ * (M : ℝ) ≤ (δ₀ / 2) ^ 2 * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hθ_4096 (by positivity)
      nlinarith
    linarith [show -lam ^ 2 / (512 * (2 : ℝ) ^ r) = -(lam ^ 2 / (512 * (2 : ℝ) ^ r)) by ring]
  have hκm_pos : 0 < κ * (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  have hlog_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hκm_pos hlog_ge
  have hrpow_eq : Real.exp (-(2 : ℝ) * Real.log (Real.log (M : ℝ))) =
      ((Real.log (M : ℝ)) ^ (2 : ℝ))⁻¹ := by
    rw [mul_comm (-(2 : ℝ)), ← Real.rpow_def_of_pos hlog_pos, Real.rpow_neg hlog_pos.le]
  have hrpow_le : ((Real.log (M : ℝ)) ^ (2 : ℝ))⁻¹ ≤
      (κ ^ (2 : ℝ))⁻¹ * ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
    have hpow_le : (κ * (m : ℝ)) ^ (2 : ℝ) ≤ (Real.log (M : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow hκm_pos.le hlog_ge (by norm_num)
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hκm_pos 2) hpow_le
    rwa [Real.mul_rpow hκ.le (Nat.cast_nonneg m), mul_inv] at hinv
  calc
    140 * Real.exp (-lam ^ 2 / (512 * (2 : ℝ) ^ r))
      ≤ 140 * Real.exp (-(2 : ℝ) * Real.log (Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = 140 * ((Real.log (M : ℝ)) ^ (2 : ℝ))⁻¹ := by rw [hrpow_eq]
    _ ≤ 140 * ((κ ^ (2 : ℝ))⁻¹ * ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
    _ = (140 * (κ ^ (2 : ℝ))⁻¹) * ((m : ℝ) ^ (2 : ℝ))⁻¹ := by ring

private lemma ae_restrict_Icc_eventually_lacunaryCosSum_le_of_pos {a : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * x)| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        1 / Real.sqrt 2 + δ := by
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  let η : ℝ := min (1 / 4) (δ₀ / (4 * (1 + δ₀ / 2) ^ 2))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p : ℝ := 1 + δ₀ / 2
  have hp_gt1 : 1 < p := by dsimp [p]; linarith
  have hp_le_exp : p ≤ (1 - η) * (1 + δ₀ / 2) ^ 2 := by
    have hη_le : η * (1 + δ₀ / 2) ^ 2 ≤ δ₀ / 4 := by
      have h1 : η ≤ δ₀ / (4 * (1 + δ₀ / 2) ^ 2) := min_le_right _ _
      calc
        η * (1 + δ₀ / 2) ^ 2 ≤ (δ₀ / (4 * (1 + δ₀ / 2) ^ 2)) * (1 + δ₀ / 2) ^ 2 := by gcongr
        _ = δ₀ / 4 := by field_simp
    dsimp [p]; nlinarith [sq_nonneg δ₀]
  obtain ⟨N₁, c₁, _, hc₁_pos, hchern⟩ := exists_lacunaryCosSum_chernoff hq hη0 hη_lt
  obtain ⟨N₂, c₂, _, hc₂_pos, hmax⟩ := exists_lacunaryCosSum_maximal_tail hq
  let θ : ℝ := min (1 / 4) ((δ₀ / 2) ^ 2 / 4096)
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le : θ ≤ 1 / 4 := min_le_left _ _
  have hθ_4096 : 4096 * θ ≤ (δ₀ / 2) ^ 2 := by
    linarith [min_le_right (1 / 4) ((δ₀ / 2) ^ 2 / 4096)]
  let β : ℝ := 1 + θ
  have hβ_gt1 : 1 < β := by dsimp [β]; linarith
  let κ : ℝ := Real.log β / 2
  have hκ_pos : 0 < κ := by
    have := Real.log_pos hβ_gt1
    dsimp [κ]; positivity
  let M_grid : ℕ → ℕ := fun m ↦ ⌊β ^ m⌋₊
  have hM_mono_all : Monotone M_grid := fun m₁ m₂ hm ↦
    Nat.floor_mono (pow_le_pow_right₀ hβ_gt1.le hm)
  have htend_real : Filter.Tendsto (fun m : ℕ ↦ (M_grid m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_floor_pow_real_atTop hβ_gt1
  have hev_log := eventually_log_geom_grid_ge hβ_gt1
  let r_grid : ℕ → ℕ := fun m ↦ Nat.log 2 (M_grid (m + 1) - M_grid m) + 1
  let lam_end : ℕ → ℝ := fun m ↦
    (1 + δ₀ / 2) * Real.sqrt ((M_grid m : ℝ) * Real.log (Real.log (M_grid m : ℝ)))
  let lam_inc : ℕ → ℝ := fun m ↦
    (δ₀ / 2) * Real.sqrt ((M_grid m : ℝ) * Real.log (Real.log (M_grid m : ℝ)))
  let E_end : ℕ → Set ℝ := fun m ↦
    {x ∈ Set.Icc (0 : ℝ) 1 |
      lam_end m ≤ |∑ k ∈ Finset.Icc 1 (M_grid m), Real.cos (2 * Real.pi * (a k : ℝ) * x)|}
  let E_inc : ℕ → Set ℝ := fun m ↦
    {x ∈ Set.Icc (0 : ℝ) 1 |
      ∃ k ≤ 2 ^ r_grid m,
        lam_inc m ≤
          |∑ i ∈ Finset.Ioc (M_grid m) (M_grid m + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)|}
  have hev_end : ∀ᶠ m : ℕ in Filter.atTop,
      E_end m ⊆ Set.Icc (0 : ℝ) 1 ∧
        volume.real (E_end m) ≤ (4 * (κ ^ p)⁻¹) * ((m : ℝ) ^ p)⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      htend_real.eventually (Filter.eventually_ge_atTop (N₁ : ℝ)),
      htend_real.eventually (Filter.eventually_ge_atTop 21),
      htend_real.eventually (Filter.eventually_ge_atTop ((2 * (1 + δ₀ / 2) / c₁) ^ 4)),
      hev_log] with m hm1 hN₁_r h21 hc₁_r hlog_m
    have hN₁ : N₁ ≤ M_grid m := by exact_mod_cast hN₁_r
    exact ⟨fun _ hx ↦ hx.1, geom_grid_end_tail_le hδ₀_pos (lt_trans zero_lt_one hp_gt1)
      hp_le_exp hc₁_pos hκ_pos hm1 h21 hc₁_r hlog_m
      (fun hlo hhi ↦ hchern a hpos hstep 0 (M_grid m) hN₁ hlo hhi)⟩
  let u_req : ℕ := max 2 (⌈48 * ((δ₀ / 2) ^ 2 * (8 / θ) *
      max (Real.log (8 / θ)) (Real.log 8)) / c₂ ^ 2⌉₊ + 1)
  have hev_inc : ∀ᶠ m : ℕ in Filter.atTop,
      E_inc m ⊆ Set.Icc (0 : ℝ) 1 ∧
        volume.real (E_inc m) ≤ (140 * (κ ^ (2 : ℝ))⁻¹) * ((m : ℝ) ^ (2 : ℝ))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      htend_real.eventually (Filter.eventually_ge_atTop 21),
      htend_real.eventually (Filter.eventually_ge_atTop (2 / θ)),
      htend_real.eventually (Filter.eventually_ge_atTop ((8 / θ) * (N₂ : ℝ) ^ 3)),
      htend_real.eventually (Filter.eventually_ge_atTop ((8 / θ) * (256 * θ / δ₀ ^ 2 + 1) ^ 3)),
      htend_real.eventually (Filter.eventually_ge_atTop ((8 / θ) * (8 : ℝ) ^ u_req)),
      hev_log] with m hm1 h21 h2θ hN₂_r hlo_r hureq_r hlog_m
    obtain ⟨_, _, _, h2r_lo, h2r_hi⟩ := geom_grid_step_bounds hθ0 hθ_le h2θ
    exact ⟨fun _ hx ↦ hx.1, geom_grid_inc_tail_le hδ₀_pos hθ0 hθ_le hθ_4096 hc₂_pos hκ_pos
      hm1 h21 h2r_lo h2r_hi hN₂_r hlo_r hureq_r hlog_m
      (fun s₀ hs₀ _ h1 h2 h3 h4 ↦ hmax a hpos hstep (M_grid m) (r_grid m) s₀ hs₀ h1 h2 h3 h4)⟩
  have hae_end := ae_restrict_Icc_eventually_notMem_of_summable E_end
    (fun _ ↦ by positivity)
    ((Real.summable_nat_rpow_inv.mpr hp_gt1).mul_left (4 * (κ ^ p)⁻¹)) hev_end
  have hae_inc := ae_restrict_Icc_eventually_notMem_of_summable E_inc
    (fun _ ↦ by positivity)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left
      (140 * (κ ^ (2 : ℝ))⁻¹))
    hev_inc
  obtain ⟨m_grid, hm_grid⟩ := Filter.eventually_atTop.mp
    ((htend_real.eventually (Filter.eventually_ge_atTop 21)).and
      (htend_real.eventually (Filter.eventually_ge_atTop (2 / θ))))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_end, hae_inc] with x hxI hx_end hx_inc
  obtain ⟨m_ev, hm_ev⟩ := Filter.eventually_atTop.mp (hx_end.and hx_inc)
  let m_good : ℕ := max m_grid m_ev
  refine Filter.eventually_atTop.mpr ⟨M_grid m_good, fun N hN ↦ ?_⟩
  have hex_gt : ∃ m : ℕ, N < M_grid m := by
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
      (htend_real.eventually (Filter.eventually_ge_atTop ((N : ℝ) + 1)))
    exact ⟨m₁, by exact_mod_cast (by linarith [hm₁ m₁ le_rfl] : (N : ℝ) < (M_grid m₁ : ℝ))⟩
  let m' : ℕ := Nat.find hex_gt
  have hm'_spec : N < M_grid m' := Nat.find_spec hex_gt
  have hm_good_lt : m_good < m' := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (le_trans (hM_mono_all hle) hN) hm'_spec
  let m : ℕ := m' - 1
  have hm_ge_good : m_good ≤ m := by omega
  have hMm_le_N : M_grid m ≤ N := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex_gt (by omega : m < m') hlt
  have hN_lt_succ : N < M_grid (m + 1) := by simpa [show m + 1 = m' by omega] using hm'_spec
  obtain ⟨hMm_21, hMm_2θ⟩ := hm_grid m (le_trans (le_max_left _ _) hm_ge_good)
  obtain ⟨hnot_end, hnot_inc⟩ := hm_ev m (le_trans (le_max_right _ _) hm_ge_good)
  obtain ⟨_, _, hL_lt_2r, _, _⟩ := geom_grid_step_bounds hθ0 hθ_le hMm_2θ
  let k : ℕ := N - M_grid m
  have hk_le_2r : k ≤ 2 ^ r_grid m :=
    le_of_lt (lt_trans (by omega : k < M_grid (m + 1) - M_grid m) hL_lt_2r)
  have habs_end : |∑ j ∈ Finset.Icc 1 (M_grid m), Real.cos (2 * Real.pi * (a j : ℝ) * x)| <
      lam_end m := by
    by_contra hge; push Not at hge; exact hnot_end ⟨hxI, hge⟩
  have habs_inc : |∑ i ∈ Finset.Ioc (M_grid m) (M_grid m + k),
      Real.cos (2 * Real.pi * (a i : ℝ) * x)| < lam_inc m := by
    by_contra hge; push Not at hge; exact hnot_inc ⟨hxI, k, hk_le_2r, hge⟩
  have hsum_split : ∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a j : ℝ) * x) =
      (∑ j ∈ Finset.Icc 1 (M_grid m), Real.cos (2 * Real.pi * (a j : ℝ) * x)) +
      (∑ i ∈ Finset.Ioc (M_grid m) (M_grid m + k), Real.cos (2 * Real.pi * (a i : ℝ) * x)) := by
    have hMm_ge1 : 1 ≤ M_grid m := by
      have : (1 : ℝ) ≤ (M_grid m : ℝ) := by linarith
      exact_mod_cast this
    have hunion : Finset.Icc 1 N =
        Finset.Icc 1 (M_grid m) ∪ Finset.Ioc (M_grid m) (M_grid m + k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M_grid m)) (Finset.Ioc (M_grid m) (M_grid m + k)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have := Finset.mem_Icc.mp hj1; have := Finset.mem_Ioc.mp hj2; omega
    rw [hunion, Finset.sum_union hdisj]
  have habs_N : |∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a j : ℝ) * x)| ≤
      (1 + δ₀) * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    have htri : |∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a j : ℝ) * x)| ≤
        lam_end m + lam_inc m := by
      rw [hsum_split]; exact (abs_add_le _ _).trans (by linarith)
    have hsum_lam : lam_end m + lam_inc m =
        (1 + δ₀) * Real.sqrt ((M_grid m : ℝ) * Real.log (Real.log (M_grid m : ℝ))) := by
      dsimp [lam_end, lam_inc]; ring
    have hmono_sqrt := sqrt_mul_log_log_mono hMm_21 (Nat.cast_le.mpr hMm_le_N)
    exact (htri.trans_eq hsum_lam).trans (mul_le_mul_of_nonneg_left hmono_sqrt (by positivity))
  have hN_21 : 21 ≤ (N : ℝ) := hMm_21.trans (Nat.cast_le.mpr hMm_le_N)
  obtain ⟨_, hllN_gt1⟩ := one_lt_log_and_log_log_of_ge hN_21
  have hsqrtN_pos : 0 < Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hdenom_eq : Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) =
      Real.sqrt 2 * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_ge1 : 1 ≤ Real.sqrt 2 := by simp
  have hδ₀_div_le : δ₀ / Real.sqrt 2 ≤ δ := (div_le_self hδ₀_pos.le hsqrt2_ge1).trans hδ₀_le
  rw [hdenom_eq]
  calc
    |∑ j ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a j : ℝ) * x)| /
        (Real.sqrt 2 * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))))
      ≤ ((1 + δ₀) * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ)))) /
          (Real.sqrt 2 * Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
        div_le_div_of_nonneg_right habs_N (by positivity)
    _ = 1 / Real.sqrt 2 + δ₀ / Real.sqrt 2 := by
        have hne : Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) ≠ 0 := hsqrtN_pos.ne'
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp
    _ ≤ 1 / Real.sqrt 2 + δ := by linarith

/-! ### 3. Exported Erdős–Gál Upper LIL for General Hadamard Lacunary Cosine Sums -/

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`[0, 1]` restricted-volume eventual form)**:
for any positive `q`-lacunary integer sequence `a : ℕ → ℕ` (`1 < q`), for
`volume.restrict (Set.Icc 0 1)`-almost every `x : ℝ`, and every `δ > 0`, eventually as `N → ∞`,
`|∑_{k=1}^N cos(2π a_k x)| / √(2 N log log N) ≤ 1 / √2 + δ`. -/
theorem ae_restrict_Icc_eventually_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * x)| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        1 / Real.sqrt 2 + δ :=
  ae_forall_pos_eventually_le_of_forall_pos fun _ hδ ↦
    ae_restrict_Icc_eventually_lacunaryCosSum_le_of_pos hq hpos hstep hδ

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`unitInterval` eventual form)**: for any
positive `q`-lacunary integer sequence `a : ℕ → ℕ` (`1 < q`), for `volume`-almost every
`x : unitInterval`, and every `δ > 0`, eventually as `N → ∞`,
`|∑_{k=1}^N cos(2π a_k x)| / √(2 N log log N) ≤ 1 / √2 + δ`. -/
theorem ae_eventually_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * (x : ℝ))| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        1 / Real.sqrt 2 + δ :=
  ae_unitInterval_iff_ae_restrict_Icc.mpr
    (ae_restrict_Icc_eventually_abs_lacunaryCosSum_le hq hpos hstep)

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`unitInterval` `EReal` `limsup` form)**:
for any positive `q`-lacunary integer sequence `a : ℕ → ℕ` (`1 < q`), the `EReal`-valued `limsup`
of `|∑_{k=1}^N cos(2π a_k x)| / √(2 N log log N)` is at most `1 / √2` almost everywhere on
`unitInterval`. -/
theorem ae_limsup_ereal_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ ((1 / Real.sqrt 2 : ℝ) : EReal) := by
  filter_upwards [ae_eventually_abs_lacunaryCosSum_le hq hpos hstep] with x hx
  exact limsup_ereal_le_of_forall_pos_eventually_le hx

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`[0, 1]` `EReal` `limsup` form)**. -/
theorem ae_restrict_Icc_limsup_ereal_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ ((1 / Real.sqrt 2 : ℝ) : EReal) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp (ae_limsup_ereal_abs_lacunaryCosSum_le hq hpos hstep)

/-- **Almost-everywhere eventual upper-boundedness (`unitInterval`)** of the normalized lacunary
cosine partial sums in `ℝ`, guarding the conditionally complete `ℝ` `Filter.limsup`. -/
theorem ae_isBoundedUnder_abs_lacunaryCosSum {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  filter_upwards [ae_eventually_abs_lacunaryCosSum_le hq hpos hstep] with x hx
  exact isBoundedUnder_of_forall_pos_eventually_le hx

/-- **Almost-everywhere eventual upper-boundedness (`Set.Icc 0 1`)** of the normalized lacunary
cosine partial sums in `ℝ`. -/
theorem ae_restrict_Icc_isBoundedUnder_abs_lacunaryCosSum {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp (ae_isBoundedUnder_abs_lacunaryCosSum hq hpos hstep)

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`unitInterval` `ℝ` `limsup` form)**: paired
with `ae_isBoundedUnder_abs_lacunaryCosSum`, for almost every `x : unitInterval`, the real
`Filter.limsup` of `|∑_{k=1}^N cos(2π a_k x)| / √(2 N log log N)` is at most `1 / √2`. -/
theorem ae_limsup_real_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ 1 / Real.sqrt 2 := by
  filter_upwards [ae_eventually_abs_lacunaryCosSum_le hq hpos hstep] with x hx
  exact limsup_real_le_of_forall_pos_eventually_le (fun _ ↦ by positivity) hx

/-- **Erdős–Gál Upper Law of the Iterated Logarithm (`[0, 1]` `ℝ` `limsup` form)**. -/
theorem ae_restrict_Icc_limsup_real_abs_lacunaryCosSum_le {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ 1 / Real.sqrt 2 :=
  ae_unitInterval_iff_ae_restrict_Icc.mp (ae_limsup_real_abs_lacunaryCosSum_le hq hpos hstep)

/-! ### 4. Upper LIL for `dyadicCosinePoly d` on General Hadamard Lacunary Sequences -/

private lemma abs_sum_dyadicCosinePoly_le_sum_modes (d N : ℕ) (a : ℕ → ℕ) (x : ℝ) :
    |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x)| ≤
      ∑ j ∈ Finset.range d,
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * x)| := by
  have heq : ∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x) =
      ∑ j ∈ Finset.range d,
        ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * x) := by
    simp_rw [dyadicCosinePoly_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; ring
  rw [heq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **Almost-everywhere eventual upper LIL for `dyadicCosinePoly d` (`unitInterval`)**: for any
degree `d : ℕ` and any positive `q`-lacunary integer sequence `a : ℕ → ℕ` (`1 < q`), for almost
every `x : unitInterval` and every `δ > 0`, eventually as `N → ∞`,
`|∑_{k=1}^N dyadicCosinePoly d (a_k x)| / √(2 N log log N) ≤ d / √2 + δ`. -/
theorem ae_eventually_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * (x : ℝ))| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ := by
  rcases eq_or_ne d 0 with rfl | hd0
  · refine Filter.Eventually.of_forall fun x δ hδ ↦ Filter.Eventually.of_forall fun N ↦ ?_
    simp [hδ.le]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hmodes : ∀ᵐ x : unitInterval ∂volume, ∀ j : ℕ, ∀ δ' : ℝ, 0 < δ' →
        ∀ᶠ N : ℕ in Filter.atTop,
          |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
            1 / Real.sqrt 2 + δ' := by
      refine ae_all_iff.mpr fun j ↦ ae_eventually_abs_lacunaryCosSum_le hq ?_ ?_
      · intro k hk; exact Nat.mul_pos (by positivity) (hpos k hk)
      · intro k hk
        push_cast
        calc
          q * ((2 : ℝ) ^ j * (a k : ℝ)) = (2 : ℝ) ^ j * (q * (a k : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ j * (a (k + 1) : ℝ) :=
              mul_le_mul_of_nonneg_left (hstep k hk) (by positivity)
    filter_upwards [hmodes] with x hx δ hδ
    have hfin : ∀ᶠ N : ℕ in Filter.atTop, ∀ j ∈ Finset.range d,
        |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
          1 / Real.sqrt 2 + δ / (d : ℝ) :=
      Filter.eventually_all_finset (Finset.range d) |>.mpr fun j _ ↦
        hx j (δ / (d : ℝ)) (by positivity)
    filter_upwards [hfin] with N hN
    set D_N : ℝ := Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))
    calc
      |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * (x : ℝ))| / D_N
        ≤ (∑ j ∈ Finset.range d,
            |∑ k ∈ Finset.Icc 1 N,
              Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * (x : ℝ))|) / D_N :=
          div_le_div_of_nonneg_right (abs_sum_dyadicCosinePoly_le_sum_modes d N a (x : ℝ))
            (Real.sqrt_nonneg _)
      _ = ∑ j ∈ Finset.range d,
            (|∑ k ∈ Finset.Icc 1 N,
              Real.cos (2 * Real.pi * ((2 ^ j * a k : ℕ) : ℝ) * (x : ℝ))| / D_N) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _j ∈ Finset.range d, (1 / Real.sqrt 2 + δ / (d : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ hN j hj
      _ = (d : ℝ) * (1 / Real.sqrt 2 + δ / (d : ℝ)) := by simp [mul_add]
      _ = (d : ℝ) / Real.sqrt 2 + δ := by
          rw [mul_add, mul_one_div, mul_div_cancel₀ _ hd_real.ne']

/-- **Almost-everywhere eventual upper LIL for `dyadicCosinePoly d` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_eventually_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x)| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_eventually_abs_sum_dyadicCosinePoly_le d hq hpos hstep)

/-- **`EReal` `limsup` upper LIL for `dyadicCosinePoly d` (`unitInterval`)**: almost everywhere on
`unitInterval`, the `EReal` `limsup` of normalized `dyadicCosinePoly d` lacunary sums is at most
`d / √2`. -/
theorem ae_limsup_ereal_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ (((d : ℝ) / Real.sqrt 2 : ℝ) : EReal) := by
  filter_upwards [ae_eventually_abs_sum_dyadicCosinePoly_le d hq hpos hstep] with x hx
  exact limsup_ereal_le_of_forall_pos_eventually_le hx

/-- **`EReal` `limsup` upper LIL for `dyadicCosinePoly d` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_limsup_ereal_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ (((d : ℝ) / Real.sqrt 2 : ℝ) : EReal) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_limsup_ereal_abs_sum_dyadicCosinePoly_le d hq hpos hstep)

/-- **Almost-everywhere eventual upper-boundedness (`unitInterval`)** of normalized
`dyadicCosinePoly d` lacunary sums in `ℝ`. -/
theorem ae_isBoundedUnder_abs_sum_dyadicCosinePoly (d : ℕ) {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  filter_upwards [ae_eventually_abs_sum_dyadicCosinePoly_le d hq hpos hstep] with x hx
  exact isBoundedUnder_of_forall_pos_eventually_le hx

/-- **Almost-everywhere eventual upper-boundedness (`Set.Icc 0 1`)** of normalized
`dyadicCosinePoly d` lacunary sums in `ℝ`. -/
theorem ae_restrict_Icc_isBoundedUnder_abs_sum_dyadicCosinePoly (d : ℕ) {a : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_isBoundedUnder_abs_sum_dyadicCosinePoly d hq hpos hstep)

/-- **Real `Filter.limsup` upper LIL for `dyadicCosinePoly d` (`unitInterval`)**: paired with
`ae_isBoundedUnder_abs_sum_dyadicCosinePoly`, almost everywhere on `unitInterval`, the real
`Filter.limsup` of `|∑_{k=1}^N dyadicCosinePoly d (a_k x)| / √(2 N log log N)` is at most
`d / √2`. -/
theorem ae_limsup_real_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ} (hq : 1 < q)
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 := by
  filter_upwards [ae_eventually_abs_sum_dyadicCosinePoly_le d hq hpos hstep] with x hx
  exact limsup_real_le_of_forall_pos_eventually_le (fun _ ↦ by positivity) hx

/-- **Real `Filter.limsup` upper LIL for `dyadicCosinePoly d` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_limsup_real_abs_sum_dyadicCosinePoly_le (d : ℕ) {a : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k)
    (hstep : ∀ k ≥ 1, q * (a k : ℝ) ≤ (a (k + 1) : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((a k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_limsup_real_abs_sum_dyadicCosinePoly_le d hq hpos hstep)

/-! ### 5. Specialization to `nSeq R ε`, Block-Prefix Subsequence, and Active Witness -/

/-- **Eventual upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`unitInterval`)** for `2 ≤ R`
and `0 ≤ ε`, via `(3 / 2)`-lacunarity of `nSeq R ε`. -/
theorem ae_eventually_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ :=
  ae_eventually_abs_sum_dyadicCosinePoly_le d (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)

/-- **Eventual upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_eventually_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)| /
        Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_eventually_abs_sum_nSeq_dyadicCosinePoly_le d hR hε0)

/-- **`EReal` `limsup` upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`unitInterval`)**. -/
theorem ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ (((d : ℝ) / Real.sqrt 2 : ℝ) : EReal) :=
  ae_limsup_ereal_abs_sum_dyadicCosinePoly_le d (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)

/-- **`EReal` `limsup` upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ (((d : ℝ) / Real.sqrt 2 : ℝ) : EReal) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_le d hR hε0)

/-- **Almost-everywhere eventual upper-boundedness (`unitInterval`)** of normalized
`dyadicCosinePoly d` partial sums along `nSeq R ε`. -/
theorem ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
  ae_isBoundedUnder_abs_sum_dyadicCosinePoly d (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)

/-- **Almost-everywhere eventual upper-boundedness (`Set.Icc 0 1`)** of normalized
`dyadicCosinePoly d` partial sums along `nSeq R ε`. -/
theorem ae_restrict_Icc_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly d hR hε0)

/-- **Real `Filter.limsup` upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`unitInterval`)**,
guarded by `ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly`. -/
theorem ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 :=
  ae_limsup_real_abs_sum_dyadicCosinePoly_le d (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)

/-- **Real `Filter.limsup` upper LIL for `dyadicCosinePoly d` along `nSeq R ε` (`Set.Icc 0 1`)**.
-/
theorem ae_restrict_Icc_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Filter.limsup (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
        Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le d hR hε0)

private lemma tendsto_blockEnd_pred_atTop {R : ℕ} (hR : 2 ≤ R) :
    Filter.Tendsto (fun i : ℕ ↦ blockEnd R (i - 1)) Filter.atTop Filter.atTop := by
  have hsmono : StrictMono (blockEnd R) := strictMono_blockEnd (le_trans (by decide : 1 ≤ 2) hR)
  exact Filter.tendsto_atTop_atTop.mpr fun m ↦
    ⟨m + 1, fun i hi ↦ le_trans (by omega : m ≤ i - 1) (hsmono.id_le (i - 1))⟩

/-- **Subsequence eventual upper LIL along `blockEnd R (i - 1)` (`unitInterval`)**: for `2 ≤ R`
and `0 ≤ ε`, for almost every `x : unitInterval` and every `δ > 0`, eventually as `i → ∞`,
`|∑_{k=1}^{blockEnd R (i - 1)} dyadicCosinePoly d (nSeq R ε k * x)|` divided by
`√(2 * blockEnd R (i - 1) * log log (blockEnd R (i - 1)))` is at most `d / √2 + δ`. -/
theorem ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
          dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
        Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
          Real.log (Real.log (blockEnd R (i - 1) : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ := by
  have htend := tendsto_blockEnd_pred_atTop hR
  filter_upwards [ae_eventually_abs_sum_nSeq_dyadicCosinePoly_le d hR hε0] with x hx δ hδ
  exact htend.eventually (hx δ hδ)

/-- **Subsequence eventual upper LIL along `blockEnd R (i - 1)` (`Set.Icc 0 1`)**. -/
theorem ae_restrict_Icc_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le (d : ℕ) {R : ℕ}
    (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in Filter.atTop,
      |∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
          dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)| /
        Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
          Real.log (Real.log (blockEnd R (i - 1) : ℝ))) ≤
        (d : ℝ) / Real.sqrt 2 + δ :=
  ae_unitInterval_iff_ae_restrict_Icc.mp
    (ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε0)

/-- **`EReal` `limsup` upper LIL along `blockEnd R (i - 1)` (`unitInterval`)**. -/
theorem ae_limsup_ereal_abs_sum_blockEnd_pred_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun i : ℕ ↦
        ((|∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
            dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
            Real.log (Real.log (blockEnd R (i - 1) : ℝ))) : ℝ) : EReal))
        Filter.atTop ≤ (((d : ℝ) / Real.sqrt 2 : ℝ) : EReal) := by
  filter_upwards [ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε0] with x hx
  exact limsup_ereal_le_of_forall_pos_eventually_le hx

/-- **Almost-everywhere eventual upper-boundedness along `blockEnd R (i - 1)` (`unitInterval`)**
in `ℝ`. -/
theorem ae_isBoundedUnder_abs_sum_blockEnd_pred_dyadicCosinePoly (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun i : ℕ ↦
        |∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
            dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
            Real.log (Real.log (blockEnd R (i - 1) : ℝ)))) := by
  filter_upwards [ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε0] with x hx
  exact isBoundedUnder_of_forall_pos_eventually_le hx

/-- **Real `Filter.limsup` upper LIL along `blockEnd R (i - 1)` (`unitInterval`)**. -/
theorem ae_limsup_real_abs_sum_blockEnd_pred_dyadicCosinePoly_le (d : ℕ) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) :
    ∀ᵐ x : unitInterval ∂volume,
      Filter.limsup (fun i : ℕ ↦
        |∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
            dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
            Real.log (Real.log (blockEnd R (i - 1) : ℝ))))
        Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 := by
  filter_upwards [ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε0] with x hx
  exact limsup_real_le_of_forall_pos_eventually_le (fun _ ↦ by positivity) hx

/-- **Concrete active witness** at `ε = 1 / 2`, `R = chooseR (1 / 2)`, and
`d = chooseD (1 / 2) 1`, exhibiting a point `x : unitInterval` where the Erdős–Gál upper LIL on
`nSeq R ε` and the `dyadicCosinePoly d` full-sequence and `blockEnd R (i - 1)` upper LIL bounds
hold simultaneously with finite bounded real `limsup`. -/
theorem exists_upperLil_witness_half :
    let ε : ℝ := 1 / 2
    let R : ℕ := chooseR ε
    let d : ℕ := chooseD ε 1
    2 ≤ R ∧ 1 ≤ d ∧
      ∃ x : unitInterval,
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
          Filter.atTop ≤ 1 / Real.sqrt 2 ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))))
          Filter.atTop ≤ (d : ℝ) / Real.sqrt 2 ∧
        (∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in Filter.atTop,
          |∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
              dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) *
              Real.log (Real.log (blockEnd R (i - 1) : ℝ))) ≤
            (d : ℝ) / Real.sqrt 2 + δ) := by
  intro ε R d
  have hε0 : 0 ≤ ε := by norm_num [ε]
  have hR : 2 ≤ R := two_le_chooseR ε
  have hd : 1 ≤ d := one_le_chooseD ε 1
  have hae1 := ae_isBoundedUnder_abs_lacunaryCosSum (a := nSeq R ε) (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)
  have hae2 := ae_limsup_real_abs_lacunaryCosSum_le (a := nSeq R ε) (q := 3 / 2) (by norm_num)
    (fun _ hk ↦ nSeq_pos R ε hk) (fun _ hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk)
  have hae3 := ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly d hR hε0
  have hae4 := ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_le d hR hε0
  have hae5 := ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε0
  have hae_joint := hae1.and (hae2.and (hae3.and (hae4.and hae5)))
  have : Filter.NeBot (ae (volume : Measure unitInterval)) :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero volume)
  exact ⟨hR, hd, hae_joint.exists⟩

end Papers.arxiv_2310_20257
