module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.VerticalLineRcBounds

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Theta-Series Moment and Derivative Estimates on Region $\mathcal{R}_c$

This module formalizes the Section 4.2 theta-series moment and derivative estimates used in
$\mathcal{R}_c = \{(\alpha, y) \in \mathbb{R}^2 : \alpha \ge \frac{6}{5},\;
y \ge \frac{5}{6}\alpha\}$ under standard Lean axioms:

1. Second- and fourth-moment bounds `lemma413_first`, `lemma413_repaired`, and the
   counterexample `lemma413_second_counterexample` at $(6/5, 1)$ when the Fourier factor of $2$
   is omitted in $\epsilon_{c,3}$.
2. First- and second-derivative theta-sum lower bounds `lemma414`.
3. The $n = 0$ lower bound `lemma415` for $y/\alpha > \frac{3}{2\pi}$ and sharp alternating bounds
   `lemma416` on $\vartheta(y/\alpha; \frac{1}{2})$ and its first two $X$-derivatives.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Alternating-Series and Symmetric Theta-Series Helpers -/

private lemma tsum_int_even_split {f : ℤ → ℝ} (hf : Summable f)
    (heven : ∀ n : ℤ, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hf,
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f (k : ℤ))]
  simp only [two_smul, two_mul]

private lemma alternating_tsum_nonneg {a : ℕ → ℝ} (ha : Summable a) (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : ∀ n, a (n + 1) ≤ a n) :
    0 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * a n := by
  have hs : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * a n := by
    refine Summable.of_norm_bounded ha fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (ha_nn n)]
  have hpart : ∀ m : ℕ, 0 ≤ ∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * a i := by
    intro m
    induction m with
    | zero => simp
    | succ m hm =>
        have hstep : ∑ i ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ i * a i =
            (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * a i) +
              (a (2 * m) - a (2 * m + 1)) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ]
          have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
          have hod : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev]; norm_num
          rw [hev, hod]; ring
        rw [hstep]; linarith [ha_anti (2 * m)]
  exact ge_of_tendsto
    (hs.hasSum.tendsto_sum_nat.comp (strictMono_mul_left_of_pos zero_lt_two).tendsto_atTop)
    (Eventually.of_forall hpart)

private lemma alternating_tsum_le_zero {a : ℕ → ℝ} (ha : Summable a) (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : ∀ n, a (n + 1) ≤ a n) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * a n) ≤ a 0 := by
  have hs : Summable fun n : ℕ ↦ (-1 : ℝ) ^ n * a n := by
    refine Summable.of_norm_bounded ha fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (ha_nn n)]
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h1 : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * a (n + 1)) =
      -∑' n : ℕ, (-1 : ℝ) ^ n * a (n + 1) := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ by rw [pow_succ]; ring
  have htail := alternating_tsum_nonneg ((summable_nat_add_iff 1).mpr ha)
    (fun n ↦ ha_nn (n + 1)) (fun n ↦ ha_anti (n + 1))
  rw [h1]; simp only [pow_zero, one_mul]; linarith

private lemma cos_two_pi_mul_half_nat (k : ℕ) :
    Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) = (-1 : ℝ) ^ (k + 1) := by
  rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring,
    Real.cos_nat_mul_pi]

private lemma jacobiTheta₂Cos_half_le_alternating_aux {X : ℝ} (hX : 0 < X) :
    Real.jacobiTheta₂Cos X (1 / 2) ≤
      1 - 2 * Real.exp (-Real.pi * X) + 2 * Real.exp (-4 * Real.pi * X) := by
  rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX (1 / 2)]
  let a : ℕ → ℝ := fun k ↦ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)
  have ha_sum : Summable a := summable_exp_neg_pi_sq_mul hX
  have ha_anti : ∀ k : ℕ, a (k + 1) ≤ a k := fun k ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 1 + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have hc : 0 ≤ Real.pi * X := by positivity
    nlinarith
  have hs_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * a k := by
    refine Summable.of_norm_bounded ha_sum fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _)]
  have hts : (∑' k : ℕ, a k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ))) =
      -(∑' k : ℕ, (-1 : ℝ) ^ k * a k) := by
    rw [← tsum_neg]; exact tsum_congr fun k ↦ by rw [cos_two_pi_mul_half_nat k, pow_succ]; ring
  rw [hts, ← hs_alt.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have htail := alternating_tsum_nonneg ((summable_nat_add_iff 2).mpr ha_sum)
    (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ha_anti (k + 2))
  have htail_eq : (∑' i : ℕ, (-1 : ℝ) ^ (i + 2) * a (i + 2)) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * a (i + 2) :=
    tsum_congr fun i ↦ by rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  have ha0 : a 0 = Real.exp (-Real.pi * X) := by simp only [a]; congr 1; norm_num
  have ha1 : a 1 = Real.exp (-4 * Real.pi * X) := by
    simp only [a]; congr 1; push_cast; ring
  rw [pow_zero, one_mul, pow_one, neg_one_mul, htail_eq, ha0, ha1]
  linarith

private lemma jacobiTheta₂Cos_bounds_of_pos {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) ≤
        Real.jacobiTheta₂Cos X Y ∧
      Real.jacobiTheta₂Cos X Y ≤
        1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
  rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX Y]
  have hs := Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 0 hX Y
  simp only [pow_zero, one_mul] at hs
  have hdom := summable_exp_neg_pi_sq_mul hX
  have hub : (∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y)) ≤
      ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) :=
    hs.tsum_le_tsum (fun k ↦
      mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hdom
  have hlb : -(∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)) ≤
      ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y) := by
    rw [← tsum_neg]; refine hdom.neg.tsum_le_tsum (fun k ↦ ?_) hs
    have hc : -1 ≤ Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y) := Real.neg_one_le_cos _
    nlinarith [Real.exp_pos (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)]
  exact ⟨by linarith, by linarith⟩

private lemma tsum_int_pow_exp_theta_peel_one (m : ℕ) (hm : 1 ≤ m) {α y : ℝ} (hα : 0 < α)
    (hy : 0 < y) :
    (∑' n : ℤ, (n : ℝ) ^ (2 * m) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2)) =
      2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) +
        2 * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (2 * m) *
          Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) := by
  have hX : 0 < y / α := div_pos hy hα
  let C : ℝ := 1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))
  have hdom : Summable fun n : ℤ ↦
      |(n : ℝ)| ^ (2 * m) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int (2 * m) (mul_pos hα hy)).mul_right
      C).congr fun n ↦ by
        rw [show -Real.pi * (n : ℝ) ^ 2 * (α * y) = -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
  have hs : Summable fun n : ℤ ↦ (n : ℝ) ^ (2 * m) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2) := by
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.jacobiTheta₂Cos_pos hX _)]
    exact mul_le_mul_of_nonneg_left (jacobiTheta₂Cos_bounds_of_pos hX _).2 (by positivity)
  have hev : ∀ n : ℤ,
      ((-n : ℤ) : ℝ) ^ (2 * m) * Real.exp (-α * Real.pi * y * ((-n : ℤ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) (((-n : ℤ) : ℝ) / 2) =
      (n : ℝ) ^ (2 * m) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2) := fun n ↦ by
    push_cast
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.jacobiTheta₂Cos_neg_right, neg_sq,
      pow_mul, neg_sq, ← pow_mul]
  rw [tsum_int_even_split hs hev, Int.cast_zero, zero_pow (by omega), zero_mul, zero_mul,
    zero_add]
  have hdom_nat : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (2 * m) * Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) * C :=
    ((Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat (2 * m) (mul_pos hα hy) 0).mul_right
      C).congr fun n ↦ by
        simp only [mul_zero, Real.cos_zero, mul_one]
        rw [show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (α * y) =
          -α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
  have hs_nat : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℤ) : ℝ) ^ (2 * m) *
      Real.exp (-α * Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (y / α) ((((n + 1 : ℕ) : ℤ) : ℝ) / 2) := by
    refine Summable.of_norm_bounded hdom_nat fun n ↦ ?_
    simp only [Int.cast_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
      abs_of_pos (Real.jacobiTheta₂Cos_pos hX _)]
    exact mul_le_mul_of_nonneg_left (jacobiTheta₂Cos_bounds_of_pos hX _).2 (by positivity)
  rw [← hs_nat.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0_eq : (((0 + 1 : ℕ) : ℤ) : ℝ) ^ (2 * m) *
      Real.exp (-α * Real.pi * y * (((0 + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (y / α) ((((0 + 1 : ℕ) : ℤ) : ℝ) / 2) =
      Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) := by norm_num
  have htail_eq : (∑' i : ℕ, (((i + 1 + 1 : ℕ) : ℤ) : ℝ) ^ (2 * m) *
        Real.exp (-α * Real.pi * y * (((i + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((((i + 1 + 1 : ℕ) : ℤ) : ℝ) / 2)) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (2 * m) *
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) :=
    tsum_congr fun n ↦ by simp only [Int.cast_natCast, Nat.add_assoc]
  rw [h0_eq, htail_eq]; ring

/-! ### 2. Moment Estimates (`lemma413_*`) and Derivative Bounds (`lemma414`--`lemma416`) -/

/-- Valid first inequality of the second-moment theta estimate on `regionRc` with `epsC1`. -/
theorem lemma413_first {α y : ℝ} (h : (α, y) ∈ regionRc) :
    2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) * (1 - epsC1 α y) ≤
      ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2) := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, hyα, _⟩
  rw [tsum_int_pow_exp_theta_peel_one 1 le_rfl hα_pos hy_pos]
  have htail_nn : 0 ≤ 2 * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (2 * 1) *
      Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) :=
    mul_nonneg zero_le_two (tsum_nonneg fun n ↦
      mul_nonneg (by positivity) (Real.jacobiTheta₂Cos_nonneg (div_pos hy_pos hα_pos) _))
  have hth_nn : 0 ≤ 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) :=
    mul_nonneg (by positivity) (Real.jacobiTheta₂Cos_nonneg (div_pos hy_pos hα_pos) _)
  have h1 : 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
      (1 - epsC1 α y) ≤ 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) :=
    mul_le_of_le_one_right hth_nn (sub_le_self 1 (epsC1_nonneg hyα))
  linarith

/-- Repaired second- and fourth-moment theta estimates on `regionRc` with `epsC1_repaired` and
`epsC3_repaired`. -/
theorem lemma413_repaired {α y : ℝ} (h : (α, y) ∈ regionRc) :
    2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
        (1 - epsC1_repaired α y) ≤
      ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2) ∧
    ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) / 2) ≤
      2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
        (1 + epsC3_repaired α y) := by
  rcases regionRc_bounds h with ⟨hα_pos, hy_pos, hyα, _⟩
  have hX : 0 < y / α := div_pos hy_pos hα_pos
  have hth_nn : 0 ≤ 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) :=
    mul_nonneg (by positivity) (Real.jacobiTheta₂Cos_nonneg hX _)
  constructor
  · rw [tsum_int_pow_exp_theta_peel_one 1 le_rfl hα_pos hy_pos]
    have htail_nn : 0 ≤ 2 * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (2 * 1) *
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) :=
      mul_nonneg zero_le_two (tsum_nonneg fun n ↦
        mul_nonneg (by positivity) (Real.jacobiTheta₂Cos_nonneg hX _))
    have h1 : 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
        (1 - epsC1_repaired α y) ≤
        2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) :=
      mul_le_of_le_one_right hth_nn (sub_le_self 1 (epsC1_repaired_nonneg hyα))
    linarith
  · rw [tsum_int_pow_exp_theta_peel_one 2 (by norm_num) hα_pos hy_pos]
    have hs0 := exp_sq_sum_lt_of_le hyα
    have hden_pos : 0 < 1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
      by linarith
    have hhalf_lb := (jacobiTheta₂Cos_bounds_of_pos hX (1 / 2)).1
    have hsum_t4 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) :=
      (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 4 (mul_pos hα_pos hy_pos)).congr
        fun n ↦ by congr 2; ring
    let C : ℝ := Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
      ((1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
        (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))))
    have hterm_le : ∀ n : ℕ,
        ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) ≤
          C * (((n + 2 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) := fun n ↦ by
      have hth_ub : Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) ≤
          ((1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
            (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)))) *
            Real.jacobiTheta₂Cos (y / α) (1 / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        exact mul_le_mul (jacobiTheta₂Cos_bounds_of_pos hX _).2 hhalf_lb hden_pos.le
          (by have : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) :=
                tsum_nonneg fun _ ↦ (Real.exp_pos _).le; linarith)
      have hexp_eq : Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) =
          Real.exp (-α * Real.pi * y) *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2)
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
              (((1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) /
                (1 - 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)))) *
                Real.jacobiTheta₂Cos (y / α) (1 / 2)) :=
            mul_le_mul_of_nonneg_left hth_ub (by positivity)
        _ = C * (((n + 2 : ℕ) : ℝ) ^ 4 *
              Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
            dsimp only [C]; rw [hexp_eq]; ring
    have hs_lhs : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) (((n + 2 : ℕ) : ℝ) / 2) := by
      refine Summable.of_norm_bounded (hsum_t4.mul_left C) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Real.jacobiTheta₂Cos_nonneg hX _))]
      exact hterm_le n
    have htsum_le := hs_lhs.tsum_le_tsum hterm_le (hsum_t4.mul_left C)
    rw [tsum_mul_left] at htsum_le
    have hmain_eq : 2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) +
        2 * (C * ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 *
          Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) =
        2 * Real.exp (-α * Real.pi * y) * Real.jacobiTheta₂Cos (y / α) (1 / 2) *
          (1 + epsC3_repaired α y) := by
      rw [epsC3_repaired_apply]; dsimp only [C]; ring
    rw [show 2 * 2 = 4 by rfl, ← hmain_eq]
    linarith

/-- Witness at `(6 / 5, 1) ∈ regionRc` showing the literal `epsC3` fourth-moment upper bound
fails without the factor of `2` in the theta ratio. -/
theorem lemma413_second_counterexample :
    ∃ p ∈ regionRc,
      2 * Real.exp (-p.1 * Real.pi * p.2) * Real.jacobiTheta₂Cos (p.2 / p.1) (1 / 2) *
          (1 + epsC3 p.1 p.2) <
        ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-p.1 * Real.pi * p.2 * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (p.2 / p.1) ((n : ℝ) / 2) := by
  refine ⟨(6 / 5, 1), (mem_regionRc_iff (6 / 5, 1)).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  have hyα : (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 := by norm_num
  have hX : (0 : ℝ) < 5 / 6 := by norm_num
  rw [tsum_int_pow_exp_theta_peel_one 2 (by norm_num) (by norm_num) one_pos]
  simp only [mul_one, hyα, show 2 * 2 = 4 by rfl]
  have hs_nat : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 4 *
      Real.exp (-(6 / 5 : ℝ) * Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (5 / 6) (((n + 2 : ℕ) : ℝ) / 2) := by
    have hsum_t4 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) :=
      (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 4
        (by norm_num : (0 : ℝ) < 6 / 5)).congr fun n ↦ by congr 2; ring
    let M : ℝ := 1 + 2 * (0.07299 : ℝ)
    refine Summable.of_norm_bounded (hsum_t4.mul_left M) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.jacobiTheta₂Cos_nonneg hX _))]
    have hexp : Real.exp (-(6 / 5 : ℝ) * Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hth := (jacobiTheta₂Cos_bounds_of_pos hX (((n + 2 : ℕ) : ℝ) / 2)).2.trans (by
      have := exp_sq_sum_lt_of_le (le_rfl : (5 / 6 : ℝ) ≤ 5 / 6); change _ ≤ M; dsimp [M]; linarith)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hth
      (Real.jacobiTheta₂Cos_nonneg hX _) (by positivity)).trans_eq (by ring)
  have hpeel0 := hs_nat.sum_le_tsum (Finset.range 1) (fun n _ ↦
    mul_nonneg (by positivity) (Real.jacobiTheta₂Cos_nonneg hX _))
  rw [Finset.sum_range_one] at hpeel0
  have hterm0 : (2 : ℝ) ^ 4 * Real.exp (-(6 / 5 : ℝ) * Real.pi * (2 : ℝ) ^ 2) *
      Real.jacobiTheta₂Cos (5 / 6) 1 ≤
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-(6 / 5 : ℝ) * Real.pi * ((n + 2 : ℕ) : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (5 / 6) (((n + 2 : ℕ) : ℝ) / 2) :=
    (le_of_eq (by norm_num)).trans hpeel0
  have hth1 : (1.14588 : ℝ) < Real.jacobiTheta₂Cos (5 / 6) 1 := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, Real.jacobiTheta₂Cos_add_one,
      Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hX 0]
    have h0 := (summable_exp_neg_pi_sq_mul hX).sum_le_tsum (Finset.range 1)
      (fun _ _ ↦ (Real.exp_pos _).le)
    rw [Finset.sum_range_one] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at *
    have h56 := exp_neg_pi_five_sixths_gt
    have h0' : Real.exp (-Real.pi * (5 / 6 : ℝ)) ≤
        ∑' n : ℕ, Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (5 / 6)) :=
      (le_of_eq (by norm_num)).trans h0
    linarith
  have hth_half_ub : Real.jacobiTheta₂Cos (5 / 6) (1 / 2) < 0.8542 := by
    have halt := jacobiTheta₂Cos_half_le_alternating_aux hX
    rw [show Real.exp (-4 * Real.pi * (5 / 6 : ℝ)) = Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 4 by
      rw [← Real.exp_nat_mul]; congr 1; ring] at halt
    have h4_lt : Real.exp (-Real.pi * (5 / 6 : ℝ)) ^ 4 < (0.07296 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ exp_neg_pi_five_sixths_lt (Real.exp_pos _).le (by norm_num)
    linarith [exp_neg_pi_five_sixths_gt]
  have heps_lt : epsC3 (6 / 5) 1 < 0.000228 := by
    rw [epsC3_apply, hyα, mul_one]
    have hs0 := exp_sq_sum_lt_of_le (le_rfl : (5 / 6 : ℝ) ≤ 5 / 6)
    have hs0_nn : 0 ≤ ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6)) :=
      tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hratio_le : (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6))) /
        (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6))) ≤
        (1 + 0.07299) / (1 - 0.07299) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    have hratio : (1 + ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6))) /
        (1 - ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (5 / 6))) < 1.158 :=
      hratio_le.trans_lt (by norm_num)
    have h65 : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) <
        (2 : ℝ) ^ 4 * 1.22606e-5 :=
      (tsum_congr fun n ↦ by congr 2; ring).trans_lt (thetaPowTail_six_fifths_lt 4 (by norm_num))
    have hprod := mul_lt_mul' hratio.le h65 (tsum_nonneg fun _ ↦ by positivity) (by norm_num)
    exact hprod.trans (by norm_num : (1.158 : ℝ) * ((2 : ℝ) ^ 4 * 1.22606e-5) < 0.000228)
  have hexp_eq : Real.exp (-(6 / 5 : ℝ) * Real.pi * (2 : ℝ) ^ 2) =
      Real.exp (-(6 / 5 : ℝ) * Real.pi) * Real.exp (-Real.pi * (18 / 5 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h18_5 : (0.15183 : ℝ) ^ 6 < Real.exp (-Real.pi * (18 / 5 : ℝ)) := by
    rw [show Real.exp (-Real.pi * (18 / 5 : ℝ)) = Real.exp (-Real.pi * (3 / 5 : ℝ)) ^ 6 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact pow_lt_pow_left₀ exp_neg_pi_three_fifths_gt (by norm_num) (by norm_num)
  have hcomp : Real.jacobiTheta₂Cos (5 / 6) (1 / 2) * epsC3 (6 / 5) 1 <
      (2 : ℝ) ^ 4 * Real.exp (-Real.pi * (18 / 5 : ℝ)) * Real.jacobiTheta₂Cos (5 / 6) 1 := by
    have h1 : Real.jacobiTheta₂Cos (5 / 6) (1 / 2) * epsC3 (6 / 5) 1 < 0.8542 * 0.000228 :=
      mul_lt_mul'' hth_half_ub heps_lt (Real.jacobiTheta₂Cos_nonneg hX _)
        (epsC3_nonneg (by norm_num))
    have h2 : (2 : ℝ) ^ 4 * (0.15183 : ℝ) ^ 6 * 1.14588 <
        (2 : ℝ) ^ 4 * Real.exp (-Real.pi * (18 / 5 : ℝ)) * Real.jacobiTheta₂Cos (5 / 6) 1 :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left h18_5 (by norm_num)) hth1 (by positivity) (by norm_num)
    exact h1.trans ((by norm_num : (0.8542 : ℝ) * 0.000228 <
      (2 : ℝ) ^ 4 * (0.15183 : ℝ) ^ 6 * 1.14588).trans h2)
  have hscale := mul_lt_mul_of_pos_left hcomp (by positivity :
    0 < 2 * Real.exp (-(6 / 5 : ℝ) * Real.pi))
  have hmain : 2 * Real.exp (-(6 / 5 : ℝ) * Real.pi) * Real.jacobiTheta₂Cos (5 / 6) (1 / 2) *
        (1 + epsC3 (6 / 5) 1) <
      2 * Real.exp (-(6 / 5 : ℝ) * Real.pi) * Real.jacobiTheta₂Cos (5 / 6) (1 / 2) +
        2 * ((2 : ℝ) ^ 4 * Real.exp (-(6 / 5 : ℝ) * Real.pi * (2 : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (5 / 6) 1) := by
    rw [hexp_eq]; linarith
  exact hmain.trans_le (by linarith)

private lemma alternating_pow_half_sum_bounds (m : ℕ) (hm : m ≤ 4) {X : ℝ} (hX : 5 / 6 ≤ X) :
    Real.exp (-Real.pi * X) * (1 - (2 : ℝ) ^ m * Real.exp (-3 * Real.pi * X)) ≤
        -(∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ))) ∧
      -(∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ))) ≤
        Real.exp (-Real.pi * X) := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let b : ℕ → ℝ := fun k ↦
    ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X)
  have hb_sum : Summable b := by
    simpa [b] using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat m hXp 0
  have hb_anti : ∀ k : ℕ, b (k + 1) ≤ b k := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hpow : ((k + 2 : ℕ) : ℝ) ^ m ≤ 16 * ((k + 1 : ℕ) : ℝ) ^ m := by
      rw [← div_le_iff₀ (by positivity), ← div_pow]
      have hdiv : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hdiv m).trans
        ((pow_le_pow_right₀ (by norm_num) hm).trans (by norm_num))
    have hexp : Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * X) ≤
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) * Real.exp (-Real.pi * (5 / 2 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
      have h1 : 5 / 2 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * X := by nlinarith
      rw [show (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X + -Real.pi * (5 / 2 : ℝ)) -
          -Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * X =
        Real.pi * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * X - 5 / 2) by push_cast; ring]
      exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h1)
    have h16e : 16 * Real.exp (-Real.pi * (5 / 2 : ℝ)) ≤ 1 := by
      linarith [exp_neg_five_pi_div_two_lt]
    calc b (k + 1) ≤ (16 * ((k + 1 : ℕ) : ℝ) ^ m) *
          (Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) * Real.exp (-Real.pi * (5 / 2 : ℝ))) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = (16 * Real.exp (-Real.pi * (5 / 2 : ℝ))) * b k := by simp only [b]; ring
      _ ≤ 1 * b k := mul_le_mul_of_nonneg_right h16e (by positivity)
      _ = b k := one_mul _
  have hts : -(∑' k : ℕ, b k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ))) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * b k := by
    rw [← tsum_neg]; exact tsum_congr fun k ↦ by rw [cos_two_pi_mul_half_nat k, pow_succ]; ring
  have hs_alt : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * b k := by
    refine Summable.of_norm_bounded hb_sum fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have hb0 : b 0 = Real.exp (-Real.pi * X) := by simp only [b]; norm_num
  have hb1 : b 1 = (2 : ℝ) ^ m * Real.exp (-4 * Real.pi * X) := by
    simp only [b]
    rw [show ((1 + 1 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
      show -Real.pi * (2 : ℝ) ^ 2 * X = -4 * Real.pi * X by ring]
  have hpeel : (∑' k : ℕ, (-1 : ℝ) ^ k * b k) = b 0 - ∑' k : ℕ, (-1 : ℝ) ^ k * b (k + 1) := by
    rw [← hs_alt.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, one_mul, sub_eq_add_neg,
      ← tsum_neg]
    exact congrArg (b 0 + ·) (tsum_congr fun k ↦ by rw [pow_succ]; ring)
  have htail_le := alternating_tsum_le_zero ((summable_nat_add_iff 1).mpr hb_sum)
    (fun k ↦ by dsimp [b]; positivity) (fun k ↦ hb_anti (k + 1))
  have h_le : b 0 ≤ Real.exp (-Real.pi * X) := hb0.le
  have hlb : Real.exp (-Real.pi * X) * (1 - (2 : ℝ) ^ m * Real.exp (-3 * Real.pi * X)) ≤
      b 0 - b 1 := by
    rw [hb0, hb1, show Real.exp (-4 * Real.pi * X) =
      Real.exp (-Real.pi * X) * Real.exp (-3 * Real.pi * X) by rw [← Real.exp_add]; congr 1; ring]
    ring_nf; rfl
  rw [show (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ))) = _ from rfl, hts]
  exact ⟨hlb.trans (by linarith [hpeel]),
    (alternating_tsum_le_zero hb_sum (fun k ↦ by dsimp [b]; positivity) hb_anti).trans h_le⟩

private lemma deriv_fst_jacobiTheta₂Cos_half_ge {X : ℝ} (hX : 5 / 6 ≤ X) :
    2 * Real.pi * Real.exp (-Real.pi * X) * (1 - 4 * Real.exp (-3 * Real.pi * X)) ≤
      deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) X := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  rw [Real.deriv_jacobiTheta₂Cos_left hXp (1 / 2)]
  have hb := (alternating_pow_half_sum_bounds 2 (by norm_num) hX).1
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi)
  refine hmul.trans_eq' ?_ |>.trans_eq ?_
  · norm_num; ring
  · ring

private lemma deriv2_fst_jacobiTheta₂Cos_half_bounds {X : ℝ} (hX : 5 / 6 ≤ X) :
    -2 * Real.pi ^ 2 * Real.exp (-Real.pi * X) ≤
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) X ∧
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) X ≤
        -2 * Real.pi ^ 2 * Real.exp (-Real.pi * X) * (1 - 16 * Real.exp (-3 * Real.pi * X)) := by
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  rw [Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat hXp (1 / 2)]
  have hb := alternating_pow_half_sum_bounds 4 le_rfl hX
  have hpi2 : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hb.2 hpi2
  have h2 := mul_le_mul_of_nonneg_left hb.1 hpi2
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at h2
  exact ⟨by linarith, by linarith⟩

private lemma abs_tsum_pow_cos_le_tail (m : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    |∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * Y)| ≤
      Real.exp (-Real.pi * X) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m *
          Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * X) := by
  have hs := Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat m hX Y
  have hdom : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m *
      Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) := by
    simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat m hX 0
  have h1 := (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) hdom)
  refine h1.trans_eq ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [show Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * X) =
        Real.exp (-Real.pi * X) * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * X) by
      rw [← Real.exp_add]; congr 1; ring]
    ring

private lemma tsum_exp_mul_even_ge {α y r : ℝ} (hα : 0 < α) (hy : 0 < y)
    {f : ℝ → ℝ} (heven : ∀ Y, f (-Y) = f Y) (hbound : ∀ Y, |f Y| ≤ r * |f (1 / 2)|) :
    f 0 + 2 * Real.exp (-α * Real.pi * y) *
        (f (1 / 2) - r * |f (1 / 2)| *
          ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))) ≤
      ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f ((n : ℝ) / 2) := by
  let C : ℝ := r * |f (1 / 2)|
  have hs_int : Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f ((n : ℝ) / 2) := by
    have hdom : Summable fun n : ℤ ↦ Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C :=
      ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 0 (mul_pos hα hy)).mul_right
        C).congr fun n ↦ by
          simp only [pow_zero, one_mul,
            show -Real.pi * (n : ℝ) ^ 2 * (α * y) = -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.exp_pos _).le
  have hev : ∀ n : ℤ,
      Real.exp (-α * Real.pi * y * ((-n : ℤ) : ℝ) ^ 2) * f (((-n : ℤ) : ℝ) / 2) =
        Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f ((n : ℝ) / 2) := fun n ↦ by
    push_cast; rw [neg_sq, show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, heven]
  rw [tsum_int_even_split hs_int hev]
  simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul, zero_div]
  have hdom_nat : Summable fun n : ℕ ↦
      Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) * C :=
    ((Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 0 (mul_pos hα hy) 0).mul_right
      C).congr fun n ↦ by
        simp only [pow_zero, one_mul, mul_zero, Real.cos_zero, mul_one]
        rw [show -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (α * y) =
          -α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2 by ring]
  have hs_nat : Summable fun n : ℕ ↦
      Real.exp (-α * Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
        f ((((n + 1 : ℕ) : ℤ) : ℝ) / 2) := by
    refine Summable.of_norm_bounded hdom_nat fun n ↦ ?_
    simp only [Int.cast_natCast, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbound _) (Real.exp_pos _).le
  rw [← hs_nat.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0_eq : Real.exp (-α * Real.pi * y * (((0 + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
      f ((((0 + 1 : ℕ) : ℤ) : ℝ) / 2) = Real.exp (-α * Real.pi * y) * f (1 / 2) := by norm_num
  have htail_eq : (∑' i : ℕ, Real.exp (-α * Real.pi * y * (((i + 1 + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
        f ((((i + 1 + 1 : ℕ) : ℤ) : ℝ) / 2)) =
      ∑' n : ℕ, Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) * f (((n + 2 : ℕ) : ℝ) / 2) :=
    tsum_congr fun n ↦ by simp only [Int.cast_natCast, Nat.add_assoc]
  rw [h0_eq, htail_eq]
  have hsum_t0 : Summable fun n : ℕ ↦
      Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) :=
    (Real.summable_add_two_pow_mul_exp_neg_pi_mul_sub_one 0 (mul_pos hα hy)).congr fun n ↦ by
      simp only [pow_zero, one_mul]; congr 1; ring
  have hs_rhs : Summable fun n : ℕ ↦
      Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) * f (((n + 2 : ℕ) : ℝ) / 2) := by
    refine Summable.of_norm_bounded (hsum_t0.mul_left (Real.exp (-α * Real.pi * y) * C)) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      show Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) =
        Real.exp (-α * Real.pi * y) *
          Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) by
        rw [← Real.exp_add]; congr 1; ring]
    calc Real.exp (-α * Real.pi * y) *
          Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) *
          |f (((n + 2 : ℕ) : ℝ) / 2)|
      _ ≤ Real.exp (-α * Real.pi * y) *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) * C :=
          mul_le_mul_of_nonneg_left (hbound _) (by positivity)
      _ = Real.exp (-α * Real.pi * y) * C *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) := by ring
  have hterm_ge : ∀ n : ℕ,
      -Real.exp (-α * Real.pi * y) * C *
          Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) * f (((n + 2 : ℕ) : ℝ) / 2) :=
    fun n ↦ by
      rw [show Real.exp (-α * Real.pi * y * ((n + 2 : ℕ) : ℝ) ^ 2) =
          Real.exp (-α * Real.pi * y) *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) by
        rw [← Real.exp_add]; congr 1; ring]
      calc -Real.exp (-α * Real.pi * y) * C *
            Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1))
        _ = Real.exp (-α * Real.pi * y) *
              Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) * (-C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hbound _)) (by positivity)
  have htsum_ge := (hsum_t0.mul_left (-Real.exp (-α * Real.pi * y) * C)).tsum_le_tsum
    hterm_ge hs_rhs
  rw [tsum_mul_left] at htsum_ge
  linarith

/-- First- and second-derivative theta-sum lower bounds for `5 / 6 ≤ y / α` (`0 < α`, `0 < y`). -/
theorem lemma414 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (hyα : 5 / 6 ≤ y / α) :
    deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) +
        2 * Real.exp (-α * Real.pi * y) *
          deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) (y / α) * (1 - epsC2 α y) ≤
      ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) / 2)) (y / α) ∧
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u 0) t) (y / α) +
        2 * Real.exp (-α * Real.pi * y) *
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) *
          (1 + epsC4 α y) ≤
      ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) / 2)) t)
          (y / α) := by
  have hX : 0 < y / α := div_pos hy hα
  have hexp3 : Real.exp (-3 * Real.pi * (y / α)) ≤ Real.exp (-Real.pi * (5 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  constructor
  · let f : ℝ → ℝ := fun Y ↦ deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t Y) (y / α)
    have hden2 : 0 < 1 - 4 * Real.exp (-3 * Real.pi * (y / α)) := by
      linarith [hexp3, exp_neg_five_pi_div_two_lt]
    have hd1_lb := deriv_fst_jacobiTheta₂Cos_half_ge hyα
    have hd1_pos : 0 < f (1 / 2) := lt_of_lt_of_le (by positivity) hd1_lb
    let r : ℝ := (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
      (1 - 4 * Real.exp (-3 * Real.pi * (y / α)))
    have hbound : ∀ Y, |f Y| ≤ r * |f (1 / 2)| := fun Y ↦ by
      rw [abs_of_pos hd1_pos, show r * f (1 / 2) = _ from rfl, div_mul_eq_mul_div,
        le_div_iff₀ hden2]
      have habs : |f Y| ≤ 2 * Real.pi * Real.exp (-Real.pi * (y / α)) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α)) := by
        dsimp only [f]
        rw [Real.deriv_jacobiTheta₂Cos_left hX Y, abs_mul, abs_mul, abs_neg,
          abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        exact (mul_le_mul_of_nonneg_left (abs_tsum_pow_cos_le_tail 2 hX Y) (by positivity)).trans_eq
          (by ring)
      calc |f Y| * (1 - 4 * Real.exp (-3 * Real.pi * (y / α)))
        _ ≤ (2 * Real.pi * Real.exp (-Real.pi * (y / α)) *
              ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 *
                Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) *
              (1 - 4 * Real.exp (-3 * Real.pi * (y / α))) :=
            mul_le_mul_of_nonneg_right habs hden2.le
        _ = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) *
              (2 * Real.pi * Real.exp (-Real.pi * (y / α)) *
                (1 - 4 * Real.exp (-3 * Real.pi * (y / α)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd1_lb (tsum_nonneg fun _ ↦ by positivity)
    have hmain := tsum_exp_mul_even_ge hα hy
      (fun Y ↦ congrArg (fun g : ℝ → ℝ ↦ deriv g (y / α))
        (funext fun t ↦ Real.jacobiTheta₂Cos_neg_right t Y)) hbound
    rw [abs_of_pos hd1_pos] at hmain
    have heq : f (1 / 2) - r * f (1 / 2) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) =
        f (1 / 2) * (1 - epsC2 α y) := by rw [epsC2_apply]; dsimp only [r]; ring
    rw [heq] at hmain
    exact hmain.trans_eq' (by ring)
  · let f : ℝ → ℝ := fun Y ↦
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u Y) t) (y / α)
    have hden4 : 0 < 1 - 16 * Real.exp (-3 * Real.pi * (y / α)) := by
      linarith [hexp3, exp_neg_five_pi_div_two_lt]
    have hd2_ub := (deriv2_fst_jacobiTheta₂Cos_half_bounds hyα).2
    have hneg_pos : 0 < -f (1 / 2) := by
      have : 0 < 2 * Real.pi ^ 2 * Real.exp (-Real.pi * (y / α)) *
          (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) := by positivity
      dsimp only [f]; linarith
    let r : ℝ := (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) /
      (1 - 16 * Real.exp (-3 * Real.pi * (y / α)))
    have hbound : ∀ Y, |f Y| ≤ r * |f (1 / 2)| := fun Y ↦ by
      rw [abs_of_neg (by linarith : f (1 / 2) < 0), show r * -f (1 / 2) = _ from rfl,
        div_mul_eq_mul_div, le_div_iff₀ hden4]
      have habs : |f Y| ≤ 2 * Real.pi ^ 2 * Real.exp (-Real.pi * (y / α)) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α)) := by
        dsimp only [f]
        rw [Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat hX Y, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2)]
        exact (mul_le_mul_of_nonneg_left (abs_tsum_pow_cos_le_tail 4 hX Y) (by positivity)).trans_eq
          (by ring)
      calc |f Y| * (1 - 16 * Real.exp (-3 * Real.pi * (y / α)))
        _ ≤ (2 * Real.pi ^ 2 * Real.exp (-Real.pi * (y / α)) *
              ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
                Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) *
              (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) :=
            mul_le_mul_of_nonneg_right habs hden4.le
        _ = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
              Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 - 1) * (y / α))) *
              (2 * Real.pi ^ 2 * Real.exp (-Real.pi * (y / α)) *
                (1 - 16 * Real.exp (-3 * Real.pi * (y / α)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp only [f]; linarith)
            (tsum_nonneg fun _ ↦ by positivity)
    have hmain := tsum_exp_mul_even_ge hα hy
      (fun Y ↦ congrArg (fun g : ℝ → ℝ ↦ deriv g (y / α)) (funext fun t ↦
        congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext fun u ↦ Real.jacobiTheta₂Cos_neg_right u Y)))
      hbound
    rw [abs_of_neg (by linarith : f (1 / 2) < 0)] at hmain
    have heq : f (1 / 2) - r * -f (1 / 2) *
        ∑' n : ℕ, Real.exp (-Real.pi * α * y * (((n + 2 : ℕ) : ℝ) ^ 2 - 1)) =
        f (1 / 2) * (1 + epsC4 α y) := by rw [epsC4_apply]; dsimp only [r]; ring
    rw [heq] at hmain
    exact hmain.trans_eq' (by ring)

/-- Lower bound for the $n = 0$ theta-derivative term when $y / \alpha > 3 / (2\pi)$. -/
theorem lemma415 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (hyα : 3 / (2 * Real.pi) < y / α) :
    2 * Real.pi * Real.sqrt y * (Real.pi * y / α - 3 / 2) * Real.exp (-Real.pi * y / α) ≤
      (3 / 2) * Real.sqrt y * deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (y / α) +
        y ^ (3 / 2 : ℝ) / α *
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u 0) t) (y / α) := by
  have hX : 0 < y / α := div_pos hy hα
  rw [Real.deriv_jacobiTheta₂Cos_left hX 0,
    Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat hX 0]
  have hy_rpow : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs2 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) := by
    simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 2 hX 0
  have hs4 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 4 *
      Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)) := by
    simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat 4 hX 0
  simp only [mul_zero, Real.cos_zero, mul_one]
  have hts_eq :
      (3 / 2) * Real.sqrt y *
          (-2 * Real.pi * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
        y ^ (3 / 2 : ℝ) / α *
          (2 * Real.pi ^ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) =
        ∑' k : ℕ, (-3 * Real.pi * Real.sqrt y * (((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
          2 * Real.pi ^ 2 * (y * Real.sqrt y / α) * (((k + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)))) := by
    rw [hy_rpow, (hs2.mul_left (-3 * Real.pi * Real.sqrt y)).tsum_add
      (hs4.mul_left (2 * Real.pi ^ 2 * (y * Real.sqrt y / α))), tsum_mul_left, tsum_mul_left]
    ring
  have hsum_comb : Summable fun k : ℕ ↦
      (-3 * Real.pi * Real.sqrt y * (((k + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
        2 * Real.pi ^ 2 * (y * Real.sqrt y / α) * (((k + 1 : ℕ) : ℝ) ^ 4 *
          Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * (y / α)))) :=
    (hs2.mul_left _).add (hs4.mul_left _)
  rw [hts_eq, ← hsum_comb.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0_eq :
      -3 * Real.pi * Real.sqrt y * (((0 + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
        2 * Real.pi ^ 2 * (y * Real.sqrt y / α) * (((0 + 1 : ℕ) : ℝ) ^ 4 *
          Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * (y / α))) =
      2 * Real.pi * Real.sqrt y * (Real.pi * y / α - 3 / 2) * Real.exp (-Real.pi * y / α) := by
    norm_num; rw [show -(Real.pi * (y / α)) = -Real.pi * y / α by ring]; ring
  have hpiy : 3 / 2 < Real.pi * (y / α) := by
    have hmul := (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hyα
    linarith
  have htail_nn : 0 ≤ ∑' k : ℕ,
      (-3 * Real.pi * Real.sqrt y * (((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
        2 * Real.pi ^ 2 * (y * Real.sqrt y / α) * (((k + 1 + 1 : ℕ) : ℝ) ^ 4 *
          Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α)))) := by
    refine tsum_nonneg fun k ↦ ?_
    have hk2 : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
    have hfac : 0 ≤ Real.pi * (y / α) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 3 / 2 := by nlinarith
    rw [show -3 * Real.pi * Real.sqrt y * (((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
            Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α))) +
          2 * Real.pi ^ 2 * (y * Real.sqrt y / α) * (((k + 1 + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α))) =
        2 * Real.pi * Real.sqrt y * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α)) *
          (Real.pi * (y / α) * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) by
      field_simp [hα.ne']; ring]
    positivity
  linarith

/-- Sharp bounds on `jacobiTheta₂Cos (y / α) (1 / 2)` and its first two $X$-derivatives when
$5 / 6 \le y / \alpha$. -/
theorem lemma416 {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (hyα : 5 / 6 ≤ y / α) :
    Real.jacobiTheta₂Cos (y / α) (1 / 2) ≤ 1 ∧
      Real.jacobiTheta₂Cos (y / α) (1 / 2) ≤
        1 - 2 * Real.exp (-Real.pi * y / α) + 2 * Real.exp (-4 * Real.pi * y / α) ∧
      |deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α)| ≤
        2 * Real.pi ^ 2 * Real.exp (-Real.pi * y / α) ∧
      0 ≤ deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) (y / α) := by
  have hX : 0 < y / α := div_pos hy hα
  have halt := jacobiTheta₂Cos_half_le_alternating_aux hX
  have h24 : 2 * Real.exp (-4 * Real.pi * (y / α)) ≤ 2 * Real.exp (-Real.pi * (y / α)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) zero_le_two
  have hd2 := deriv2_fst_jacobiTheta₂Cos_half_bounds hyα
  have hexp3 : Real.exp (-3 * Real.pi * (y / α)) ≤ Real.exp (-Real.pi * (5 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hd2_nonpos : deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦
      Real.jacobiTheta₂Cos u (1 / 2)) t) (y / α) ≤ 0 := by
    have : 0 ≤ 2 * Real.pi ^ 2 * Real.exp (-Real.pi * (y / α)) *
        (1 - 16 * Real.exp (-3 * Real.pi * (y / α))) := by
      have : 0 ≤ 1 - 16 * Real.exp (-3 * Real.pi * (y / α)) := by
        linarith [hexp3, exp_neg_five_pi_div_two_lt]
      positivity
    linarith [hd2.2]
  have hd1 := deriv_fst_jacobiTheta₂Cos_half_ge hyα
  have hd1_nn : 0 ≤ deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t (1 / 2)) (y / α) := by
    have : 0 ≤ 2 * Real.pi * Real.exp (-Real.pi * (y / α)) *
        (1 - 4 * Real.exp (-3 * Real.pi * (y / α))) := by
      have : 0 ≤ 1 - 4 * Real.exp (-3 * Real.pi * (y / α)) := by
        linarith [hexp3, exp_neg_five_pi_div_two_lt]
      positivity
    linarith
  refine ⟨by linarith, ?_, ?_, hd1_nn⟩
  · simpa only [show -Real.pi * (y / α) = -Real.pi * y / α by ring,
      show -4 * Real.pi * (y / α) = -4 * Real.pi * y / α by ring] using halt
  · rw [abs_of_nonpos hd2_nonpos, show -Real.pi * y / α = -Real.pi * (y / α) by ring]
    linarith [hd2.1]

end Papers.arxiv_2302_05042

end
