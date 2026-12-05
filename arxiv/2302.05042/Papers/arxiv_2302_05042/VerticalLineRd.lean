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

public import Papers.arxiv_2302_05042.VerticalLineRdSums

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vertical-Line Monotonicity of $\mathcal{W}_{1/(2\pi)}$ in Region $\mathcal{R}_d$

This module formalizes the remaining Section 4.3 vertical-line monotonicity estimates for
$\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ in the parameter subregion
$\mathcal{R}_d = \{(\alpha, y) : \alpha \ge \frac{6}{5},\;
\frac{\sqrt{3}}{2} \le y \le \frac{5}{6}\alpha\}$ from `arXiv:2302.05042v1` under standard Lean
axioms, building on `VerticalLineRdSums`:

1. Repaired explicit upper bounds `lemma425_repaired` and `lemma426_repaired` for `S_d3` and
   `S_d4` valid throughout `regionRd`.
2. The corrected lower-bound function `lowerBoundLd`, the repaired lower bound
   `lemma421_repaired`, positivity `lemma422_repaired`, strict positivity `lemmaw1` of
   $(\partial_{yy} + \frac{2}{y}\partial_y)\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ on
   `regionRd`, and vertical monotonicity `lemmaw2` ($\partial_y \mathcal{W}_{1/(2\pi)} \ge 0$ on
   `regionRd`, strictly positive for $y > \sqrt{3}/2$ via `lemmaw2_strict`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Repaired Upper Bounds for $S_{d,3}$ and $S_{d,4}$ on $\mathcal{R}_d$ -/

private lemma lemma425_R0 {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    2 * (∑' k : ℕ, rdA 0 ((k + 2 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y)) ≤
      0.00025 * ((2 / y ^ 4) * Real.exp (-Real.pi * α / y)) := by
  obtain ⟨_, _, _, hαy, _, _, hy_pos⟩ := regionRd_bounds hRd
  let C : ℝ := (2 / y ^ 4) * Real.exp (-Real.pi * α / y)
  have hC_pos : 0 < C := by positivity
  have hrewrite : (∑' k : ℕ, rdA 0 ((k + 2 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y)) =
      (1 / y ^ 4 * Real.exp (-Real.pi * α / y)) * Real.jacobiThetaNu (α / y) := by
    rw [Real.jacobiThetaNu_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hA0 : rdA 0 ((k + 2 : ℕ) : ℤ) y = ((k + 2 : ℕ) : ℝ) ^ 4 / y ^ 4 := by
      simp only [rdA_apply, Int.cast_zero, Int.cast_natCast]; push_cast; simp; ring
    have hQ0 : Real.exp (-Real.pi * α * rdQ 0 ((k + 2 : ℕ) : ℤ) y) =
        Real.exp (-Real.pi * α / y) *
          Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * (α / y)) := by
      rw [← Real.exp_add]; congr 1
      simp only [rdQ_apply, Int.cast_zero, Int.cast_natCast]
      push_cast; field_simp [hy_pos.ne']; ring
    rw [hA0, hQ0]; ring
  have hnu := (Real.jacobiThetaNu_anti (by norm_num) hαy).trans jacobiThetaNu_six_fifths_lt.le
  rw [hrewrite, show 2 * ((1 / y ^ 4 * Real.exp (-Real.pi * α / y)) * Real.jacobiThetaNu (α / y)) =
    Real.jacobiThetaNu (α / y) * C by dsimp [C]; ring]
  exact mul_le_mul_of_nonneg_right hnu hC_pos.le

private lemma lemma425_R1 {α y : ℝ} (hRd : (α, y) ∈ regionRd)
    (hf_row : Summable fun m : ℤ ↦ rdA 1 m y * Real.exp (-Real.pi * α * rdQ 1 m y)) :
    4 * (∑' k : ℕ, rdA 1 ((k + 1 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) ≤
      0.0022 * ((2 / y ^ 4) * Real.exp (-Real.pi * α / y)) := by
  obtain ⟨hα, _, _, hαy, _, _, hy_pos⟩ := regionRd_bounds hRd
  let C : ℝ := (2 / y ^ 4) * Real.exp (-Real.pi * α / y)
  have hC_pos : 0 < C := by positivity
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 3 / 2) ^ 2
  let a : ℕ → ℝ := fun k ↦
    2 * (0.025 + 0.039 * (u k - 3 / 4) ^ 2) * Real.exp (-Real.pi * (6 / 5 : ℝ) * (u k - 1))
  have hstep : ∀ k : ℕ, a (k + 1) ≤ (1 / 100 : ℝ) * a k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hquad : u (k + 1) - 3 / 4 ≤ (11 / 3 : ℝ) * (u k - 3 / 4) := by
      dsimp [u]; push_cast; nlinarith
    have hsq : (u (k + 1) - 3 / 4) ^ 2 ≤ (121 / 9 : ℝ) * (u k - 3 / 4) ^ 2 := by
      have hpos : 0 ≤ u (k + 1) - 3 / 4 := by dsimp [u]; push_cast; nlinarith
      exact (pow_le_pow_left₀ hpos hquad 2).trans_eq (by ring)
    have hdiff : (4 : ℝ) ≤ (6 / 5 : ℝ) * (u (k + 1) - u k) := by dsimp [u]; push_cast; linarith
    have h4 : Real.exp (-Real.pi * (6 / 5 : ℝ) * (u (k + 1) - u k)) ≤ (0.044 : ℝ) ^ 4 :=
      (exp_neg_pi_mul_nat_lt 4 hdiff).trans_eq' (by congr 1; ring)
    have hexp_d : Real.exp (-Real.pi * (6 / 5 : ℝ) * (u (k + 1) - 1)) ≤
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (u k - 1)) * (0.044 : ℝ) ^ 4 := by
      rw [show -Real.pi * (6 / 5 : ℝ) * (u (k + 1) - 1) =
        (-Real.pi * (6 / 5 : ℝ) * (u k - 1)) + (-Real.pi * (6 / 5 : ℝ) * (u (k + 1) - u k))
        by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    calc a (k + 1)
      _ ≤ 2 * ((121 / 9 : ℝ) * (0.025 + 0.039 * (u k - 3 / 4) ^ 2)) *
            (Real.exp (-Real.pi * (6 / 5 : ℝ) * (u k - 1)) * (0.044 : ℝ) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hexp_d
            (Real.exp_pos _).le (by positivity)
      _ = ((121 / 9 : ℝ) * (0.044 : ℝ) ^ 4) * a k := by dsimp [a]; ring
      _ ≤ (1 / 100 : ℝ) * a k :=
          mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [a]; positivity)
  have hgeom := Real.summable_and_tsum_le_geom (a := a) (fun _ ↦ by dsimp [a]; positivity)
    (by norm_num) (by norm_num : (1 / 100 : ℝ) < 1) hstep
  have hterm : ∀ k : ℕ, 2 * (rdA 1 ((k + 1 : ℕ) : ℤ) y *
      Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) ≤ C * (a k / 2) := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hu_ge : 9 / 4 ≤ u k := by dsimp [u]; nlinarith
    have hy4 := y_pow_four_mul_exp_neg_le hα hy_pos.le
    have hαy_mul : 1.0392 ≤ α * y := (regionRd_bounds hRd).2.2.2.2.1
    have hey : Real.exp (-Real.pi * α * y) ≤ 0.039 :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans
        (Real.exp_neg_pi_mul_lt_of_bound 1.039 0.039 6 (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])).le
    have heu : Real.exp (-Real.pi * (α / y) * (u k - 1)) ≤
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (u k - 1)) := by
      rw [Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hαy (by linarith : 0 ≤ u k - 1)) Real.pi_pos.le
      linarith
    have hA : rdA 1 ((k + 1 : ℕ) : ℤ) y = (y ^ 2 - u k) ^ 2 / y ^ 4 := by
      simp only [rdA_apply, u]; push_cast; field_simp [hy_pos.ne']; ring
    have hE : Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y) =
        Real.exp (-Real.pi * α / y) * Real.exp (-Real.pi * α * y) *
          Real.exp (-Real.pi * (α / y) * (u k - 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [rdQ_apply, u]; push_cast; field_simp [hy_pos.ne']; ring
    have hsq_le : (y ^ 2 - u k) ^ 2 ≤ y ^ 4 + (u k - 3 / 4) ^ 2 := by
      have hnn : 0 ≤ (2 * y ^ 2 - 3 / 2) * u k + 9 / 16 := by nlinarith
      linarith
    have hsplit_e : (y ^ 2 - u k) ^ 2 * Real.exp (-Real.pi * α * y) ≤
        0.025 + 0.039 * (u k - 3 / 4) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos (-Real.pi * α * y)).le
      have h2 := mul_le_mul_of_nonneg_left hey (sq_nonneg (u k - 3 / 4))
      linarith
    have hid_c : 2 * (rdA 1 ((k + 1 : ℕ) : ℤ) y *
          Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) =
        C * ((y ^ 2 - u k) ^ 2 * Real.exp (-Real.pi * α * y) *
          Real.exp (-Real.pi * (α / y) * (u k - 1))) := by
      rw [hA, hE]; dsimp [C]; field_simp [hy_pos.ne']
    rw [hid_c]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hsplit_e heu (Real.exp_pos _).le (by positivity)) hC_pos.le).trans_eq
      (by dsimp [a]; ring)
  have ha0 : a 0 < 2 * (0.025 + 0.039 * (9 / 4 : ℝ)) * 0.0095 := by
    have h15 : Real.exp (-Real.pi * (3 / 2 : ℝ)) < 0.0095 :=
      Real.exp_neg_pi_mul_lt_of_bound (3 / 2) 0.0095 6 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show a 0 = 2 * (0.025 + 0.039 * (9 / 4 : ℝ)) * Real.exp (-Real.pi * (3 / 2 : ℝ)) by
      dsimp [a, u]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h15 (by norm_num)
  have hsum_a : ∑' k : ℕ, a k ≤ 0.0022 :=
    hgeom.2.trans ((div_le_div_of_nonneg_right ha0.le (by norm_num)).trans (by norm_num))
  have hsum_le : ∑' k : ℕ, 2 * (rdA 1 ((k + 1 : ℕ) : ℤ) y *
      Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) ≤ ∑' k : ℕ, C * (a k / 2) :=
    ((summable_int_add hf_row 1).mul_left 2).tsum_le_tsum hterm ((hgeom.1.div_const 2).mul_left C)
  calc 4 * (∑' k : ℕ, rdA 1 ((k + 1 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y))
    _ = 2 * (∑' k : ℕ, 2 * (rdA 1 ((k + 1 : ℕ) : ℤ) y *
          Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y))) := by rw [tsum_mul_left]; ring
    _ ≤ 2 * (∑' k : ℕ, C * (a k / 2)) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = C * ∑' k : ℕ, a k := by rw [tsum_mul_left, tsum_div_const]; ring
    _ ≤ 0.0022 * C := (mul_le_mul_of_nonneg_left hsum_a hC_pos.le).trans_eq (mul_comm _ _)

private lemma lemma425_R2 {α y : ℝ} (hRd : (α, y) ∈ regionRd)
    (hf_row : ∀ n : ℤ, Summable fun m : ℤ ↦ rdA n m y * Real.exp (-Real.pi * α * rdQ n m y))
    (hf_col : Summable fun n : ℤ ↦ ∑' m : ℤ, rdA n m y * Real.exp (-Real.pi * α * rdQ n m y)) :
    2 * (∑' k : ℕ, ∑' m : ℤ, rdA ((k + 2 : ℕ) : ℤ) m y *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤
      0.0025 * ((2 / y ^ 4) * Real.exp (-Real.pi * α / y)) := by
  obtain ⟨hα, hy_lo, _, _, _, hy2, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  let C : ℝ := (2 / y ^ 4) * Real.exp (-Real.pi * α / y)
  have hC_pos : 0 < C := by positivity
  have h83_exp := regionRd_exp_83_le hRd
  have hy4_83 := y_pow_four_mul_exp_neg_eight_thirds_le hα hy_lo
  have hexp_inv : Real.exp (-Real.pi * α * (y + 1 / (4 * y))) ≤ Real.exp (-Real.pi * α / y) := by
    rw [Real.exp_le_exp]
    have h1 : 1 / y ≤ y + 1 / (4 * y) := by
      rw [← sub_nonneg, show y + 1 / (4 * y) - 1 / y = (4 * y ^ 2 - 3) / (4 * y) by
        field_simp [hy_pos.ne']; ring]
      exact div_nonneg (by linarith) (by positivity)
    have h2 : Real.pi * α * (1 / y) ≤ Real.pi * α * (y + 1 / (4 * y)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [mul_one_div] at h2
    linarith [show -Real.pi * α / y = -(Real.pi * α / y) by ring]
  have hrow_pt : ∀ (k : ℕ) (m : ℤ),
      rdA ((k + 2 : ℕ) : ℤ) m y * Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
        ((C / 2) * (0.00011 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)))) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ 2) := by
    intro k m
    let n : ℝ := ((k + 2 : ℕ) : ℝ); let x : ℝ := (m : ℝ) + n / 2
    have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hn4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
    have hn16 : 16 ≤ n ^ 4 := by nlinarith
    have hA : rdA ((k + 2 : ℕ) : ℤ) m y ≤ (n ^ 4 * y ^ 4 + x ^ 4) / y ^ 4 := by
      have h0 : rdA ((k + 2 : ℕ) : ℤ) m y = (n ^ 2 * y ^ 2 - x ^ 2) ^ 2 / y ^ 4 := by
        simp only [rdA_apply, Int.cast_natCast, n, x]; field_simp [hy_pos.ne']
      have h2 : (n ^ 2 * y ^ 2 - x ^ 2) ^ 2 ≤ n ^ 4 * y ^ 4 + x ^ 4 := by
        nlinarith [mul_nonneg (show 0 ≤ n ^ 2 * y ^ 2 by positivity) (sq_nonneg x)]
      exact h0.le.trans (div_le_div_of_nonneg_right h2 (by positivity))
    have hE_split : Real.exp (-Real.pi * (6 / 5 : ℝ) * x ^ 2) =
        Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE : Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
        Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          Real.exp (-Real.pi * (6 / 5 : ℝ) * x ^ 2) := by
      simpa only [n, x] using rd_exp_ge_two_le hRd (k + 2) m
    have hk_tail := regionRd_exp_k2_tail_le hRd k
    have hE2 : Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
        Real.exp (-Real.pi * α / y) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          (0.044 : ℝ) ^ (5 * k) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by
      have hexp_mul :
          Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
              Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
              Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
              (Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) *
                Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) ≤
            Real.exp (-Real.pi * α / y) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
              (0.044 : ℝ) ^ (5 * k) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) *
              Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by
        have h1 :
            Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
                Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) ≤
              Real.exp (-Real.pi * α / y) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) :=
          mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos _).le
        have h2 := mul_le_mul h1 hk_tail (Real.exp_pos _).le (by positivity)
        exact (mul_le_mul_of_nonneg_right h2
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)
      rw [hE_split] at hE
      exact hE.trans hexp_mul
    have hpoly : n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) +
        Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) * (x ^ 4 *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) ≤ 0.00011 * n ^ 4 := by
      have hx4 := x_pow4_mul_exp_neg_three_fifths_le x
      have h1 : n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) ≤ n ^ 4 * 0.0001 :=
        mul_le_mul_of_nonneg_left hy4_83 (by positivity)
      have h2 := mul_le_mul h83_exp hx4 (by positivity) (by positivity)
      linarith
    have hex1 : Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
    have hid : ((n ^ 4 * y ^ 4 + x ^ 4) / y ^ 4) *
        (Real.exp (-Real.pi * α / y) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          (0.044 : ℝ) ^ (5 * k) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) =
        (C / 2) * (0.044 : ℝ) ^ (5 * k) *
          (n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) *
              Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) +
            Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
              (x ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2))) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by
      dsimp [C]; field_simp [hy_pos.ne']
    have hmul_c : n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) *
        Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤
        n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) :=
      mul_le_of_le_one_right (by positivity) hex1
    have hstep1 := mul_le_mul hA hE2 (Real.exp_pos _).le (by positivity)
    rw [hid] at hstep1
    have hstep2 :
        (C / 2) * (0.044 : ℝ) ^ (5 * k) *
          (n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) *
              Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) +
            Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
              (x ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2))) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤
        (C / 2) * (0.044 : ℝ) ^ (5 * k) *
          (n ^ 4 * (y ^ 4 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y)) +
            Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
              (x ^ 4 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2))) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (add_le_add hmul_c le_rfl)
          (by positivity))
        (Real.exp_pos (-Real.pi * (3 / 5 : ℝ) * x ^ 2)).le
    have hstep3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ (C / 2) * (0.044 : ℝ) ^ (5 * k)))
      (Real.exp_pos (-Real.pi * (3 / 5 : ℝ) * x ^ 2)).le
    exact (hstep1.trans hstep2).trans (hstep3.trans_eq (by dsimp [n, x]; ring))
  have hk_bd : ∀ k : ℕ, (∑' m : ℤ, rdA ((k + 2 : ℕ) : ℤ) m y *
      Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤
      (C / 2) * (0.00015 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k))) := fun k ↦ by
    let ck : ℝ := (C / 2) * (0.00011 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)))
    have hts := (hf_row ((k + 2 : ℕ) : ℤ)).tsum_le_tsum (hrow_pt k)
      ((summable_shift_three_fifths_exp (((k + 2 : ℕ) : ℝ) / 2)).mul_left ck)
    rw [tsum_mul_left] at hts
    have h1 := hts.trans (mul_le_mul_of_nonneg_left
      (tsum_shift_three_fifths_exp_le (((k + 2 : ℕ) : ℝ) / 2)) (by positivity))
    exact h1.trans (by
      change ck * 1.35 ≤ (C / 2) * (0.00015 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)))
      dsimp [ck]; nlinarith [show 0 ≤ (C / 2) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)) by positivity])
  obtain ⟨hk_sum, hk_le⟩ := tsum_nat_k2_pow4_exp_le
  have hts := (summable_int_add hf_col 2).tsum_le_tsum hk_bd
    ((hk_sum.mul_left 0.00015).mul_left (C / 2))
  rw [tsum_mul_left, tsum_mul_left] at hts
  have hsum_eq : (∑' k : ℕ, ∑' m : ℤ, rdA ((k + 2 : ℕ) : ℤ) m y *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤
      (C / 2) * (0.00015 * 16.002) :=
    hts.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_le (by norm_num))
      (by positivity))
  have hnum : (2 * (0.00015 * 16.002 / 2) : ℝ) ≤ 0.0025 := by norm_num
  calc 2 * (∑' k : ℕ, ∑' m : ℤ, rdA ((k + 2 : ℕ) : ℤ) m y *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y))
    _ ≤ 2 * ((C / 2) * (0.00015 * 16.002)) := mul_le_mul_of_nonneg_left hsum_eq (by norm_num)
    _ = (2 * (0.00015 * 16.002 / 2)) * C := by ring
    _ ≤ 0.0025 * C := mul_le_mul_of_nonneg_right hnum hC_pos.le

/-- Repaired upper bound for `S_d3` valid throughout `regionRd`. -/
theorem lemma425_repaired {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    S_d3 α y ≤
      (1 + 0.005) * (2 / y ^ 4) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
  obtain ⟨hα, _, _, _, _, _, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  let f : ℤ × ℤ → ℝ := fun p ↦ rdA p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have hf_sum := summable_S_d3_term hα_pos hy_pos
  obtain ⟨hf_row, hf_col⟩ :=
    (summable_prod_of_nonneg (fun p ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le)).mp hf_sum
  have hsplit := tsum_prod_symm_split (f := f)
    (fun p ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le) hf_sum
    (fun n m ↦ by
      dsimp [f]; simp only [rdA_apply, rdQ_apply]; push_cast
      congr 2 <;> [ring_nf; (congr 1; ring_nf)])
    (fun m ↦ by
      dsimp [f]; simp only [rdA_apply, rdQ_apply]; push_cast
      congr 2 <;> [ring_nf; (congr 1; ring_nf)])
    (fun k ↦ by
      dsimp [f]; simp only [rdA_apply, rdQ_apply]; push_cast
      rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring])
    (by simp [f, rdA_apply])
  let C : ℝ := (2 / y ^ 4) * Real.exp (-Real.pi * α / y)
  have hC_pos : 0 < C := by positivity
  have hf01 : 2 * f (0, 1) = C := by dsimp [f, C]; simp only [rdA_apply, rdQ_apply]; ring_nf
  have hf10 : 4 * f (1, 0) =
      4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
    dsimp [f]; simp only [rdA_apply, rdQ_apply]; ring_nf
  have hR0 := lemma425_R0 hRd; have hR1 := lemma425_R1 hRd (hf_row 1)
  have hR2 := lemma425_R2 hRd hf_row hf_col
  rw [S_d3_apply]; simp only [← rdA_apply, ← rdQ_apply]
  change ∑' p : ℤ × ℤ, f p ≤ _; rw [hsplit, hf01, hf10]
  have hC_rhs : (1 + 0.005) * (2 / y ^ 4) * Real.exp (-Real.pi * α / y) = (1 + 0.005) * C := by
    dsimp [C]; ring
  rw [hC_rhs]
  change _ ≤ 0.00025 * C at hR0
  change _ ≤ 0.0022 * C at hR1
  change _ ≤ 0.0025 * C at hR2
  dsimp only [f]
  linarith [hR0, hR1, hR2, hC_pos]

private lemma lemma426_R1 {α y : ℝ} (hRd : (α, y) ∈ regionRd)
    (hf_row : Summable fun m : ℤ ↦
      (1 : ℝ) ^ 2 * rdQ 1 m y * Real.exp (-Real.pi * α * rdQ 1 m y)) :
    4 * (∑' k : ℕ, (1 : ℝ) ^ 2 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) ≤
      0.0017 * (4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) := by
  obtain ⟨hα, _, _, hαy, _, hy2, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  let D : ℝ := 4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))
  have hD_pos : 0 < D := by positivity
  let c : ℕ → ℝ := fun k ↦
    ((k : ℝ) ^ 2 + 3 * k + 3) * Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * k))
  have hstep : ∀ k : ℕ, c (k + 1) ≤ (1 / 100 : ℝ) * c k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hp : ((k + 1 : ℕ) : ℝ) ^ 2 + 3 * ((k + 1 : ℕ) : ℝ) + 3 ≤
        3 * ((k : ℝ) ^ 2 + 3 * k + 3) := by push_cast; nlinarith
    have he : Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * ((k + 1 : ℕ) : ℝ))) ≤
        Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * k)) *
          Real.exp (-Real.pi * (18 / 5 : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; push_cast; nlinarith [Real.pi_pos]
    have h36 : Real.exp (-Real.pi * (18 / 5 : ℝ)) ≤ 0.000013 :=
      (Real.exp_neg_pi_mul_lt_of_bound (18 / 5) 0.000013 10 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])).le
    calc c (k + 1)
      _ ≤ (3 * ((k : ℝ) ^ 2 + 3 * k + 3)) *
            (Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * k)) *
              Real.exp (-Real.pi * (18 / 5 : ℝ))) :=
          mul_le_mul hp he (Real.exp_pos _).le (by positivity)
      _ = (3 * Real.exp (-Real.pi * (18 / 5 : ℝ))) * c k := by dsimp [c]; ring
      _ ≤ (3 * 0.000013) * c k := by gcongr
      _ ≤ (1 / 100 : ℝ) * c k :=
          mul_le_mul_of_nonneg_right (by norm_num) (by dsimp [c]; positivity)
  have hgeom := Real.summable_and_tsum_le_geom (a := c) (fun _ ↦ by dsimp [c]; positivity)
    (by norm_num) (by norm_num : (1 / 100 : ℝ) < 1) hstep
  have hc0 : c 0 < 3 * 0.00055 := by
    have h24 : Real.exp (-Real.pi * (12 / 5 : ℝ)) < 0.00055 :=
      Real.exp_neg_pi_mul_lt_of_bound (12 / 5) 0.00055 10 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show c 0 = 3 * Real.exp (-Real.pi * (12 / 5 : ℝ)) by dsimp [c]; norm_num; ring_nf]
    exact mul_lt_mul_of_pos_left h24 (by norm_num)
  have hsum_c : ∑' k : ℕ, c k ≤ 0.0017 :=
    hgeom.2.trans ((div_le_div_of_nonneg_right hc0.le (by norm_num)).trans (by norm_num))
  have hterm : ∀ k : ℕ, 4 * ((1 : ℝ) ^ 2 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
      Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) ≤ D * c k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hq_le : rdQ 1 ((k + 1 : ℕ) : ℤ) y ≤
        ((k : ℝ) ^ 2 + 3 * k + 3) * (y + 1 / (4 * y)) := by
      rw [rdQ_apply]; push_cast
      rw [← sub_nonneg, show ((k : ℝ) ^ 2 + 3 * k + 3) * (y + 1 / (4 * y)) -
        (y * 1 ^ 2 + (((k : ℝ) + 1) + 1 / 2) ^ 2 / y) =
        ((k : ℝ) ^ 2 + 3 * k + 2) * (y ^ 2 - 3 / 4) / y by field_simp [hy_pos.ne']; ring]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hy_pos.le
    have he_le : Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y) ≤
        Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
          Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * k)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : (y + 1 / (4 * y)) + (2 + 3 * (k : ℝ)) / y ≤ rdQ 1 ((k + 1 : ℕ) : ℤ) y := by
        rw [rdQ_apply]; push_cast
        have hdiff : y * 1 ^ 2 + (((k : ℝ) + 1) + 1 / 2) ^ 2 / y -
            ((y + 1 / (4 * y)) + (2 + 3 * (k : ℝ)) / y) = (k : ℝ) ^ 2 / y := by
          field_simp [hy_pos.ne']; ring
        linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 2 / y by positivity]
      have h2 : (6 / 5 : ℝ) * (2 + 3 * (k : ℝ)) ≤ α * ((2 + 3 * (k : ℝ)) / y) := by
        rw [mul_div_assoc', ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hαy (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg Real.pi_pos.le hα_pos.le)
      have h4 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      linarith
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 4))
      he_le (Real.exp_pos _).le (by positivity)
    calc 4 * ((1 : ℝ) ^ 2 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
          Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y))
      _ = 4 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
            Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y) := by ring
      _ ≤ 4 * (((k : ℝ) ^ 2 + 3 * k + 3) * (y + 1 / (4 * y))) *
            (Real.exp (-Real.pi * α * (y + 1 / (4 * y))) *
              Real.exp (-Real.pi * (6 / 5 : ℝ) * (2 + 3 * k))) := hmul
      _ = D * c k := by dsimp [D, c]; ring
  calc 4 * (∑' k : ℕ, (1 : ℝ) ^ 2 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
        Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y))
    _ = ∑' k : ℕ, 4 * ((1 : ℝ) ^ 2 * rdQ 1 ((k + 1 : ℕ) : ℤ) y *
          Real.exp (-Real.pi * α * rdQ 1 ((k + 1 : ℕ) : ℤ) y)) := tsum_mul_left.symm
    _ ≤ ∑' k : ℕ, D * c k :=
        ((summable_int_add hf_row 1).mul_left 4).tsum_le_tsum hterm (hgeom.1.mul_left D)
    _ = D * ∑' k : ℕ, c k := tsum_mul_left
    _ ≤ 0.0017 * D := (mul_le_mul_of_nonneg_left hsum_c hD_pos.le).trans_eq (mul_comm _ _)

private lemma lemma426_R2 {α y : ℝ} (hRd : (α, y) ∈ regionRd)
    (hf_row : ∀ n : ℤ, Summable fun m : ℤ ↦
      (n : ℝ) ^ 2 * rdQ n m y * Real.exp (-Real.pi * α * rdQ n m y))
    (hf_col : Summable fun n : ℤ ↦
      ∑' m : ℤ, (n : ℝ) ^ 2 * rdQ n m y * Real.exp (-Real.pi * α * rdQ n m y)) :
    2 * (∑' k : ℕ, ∑' m : ℤ, ((k + 2 : ℕ) : ℝ) ^ 2 * rdQ ((k + 2 : ℕ) : ℤ) m y *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤
      0.003 * (4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) := by
  obtain ⟨_, _, _, _, _, hy2, hy_pos⟩ := regionRd_bounds hRd
  let D : ℝ := 4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))
  have hD_pos : 0 < D := by positivity
  have h83_exp := regionRd_exp_83_le hRd
  have hrow_pt : ∀ (k : ℕ) (m : ℤ),
      ((k + 2 : ℕ) : ℝ) ^ 2 * rdQ ((k + 2 : ℕ) : ℤ) m y *
          Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
        ((D / 4) * (0.00017 * 1.45 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)))) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + ((k + 2 : ℕ) : ℝ) / 2) ^ 2) := by
    intro k m
    let n : ℝ := ((k + 2 : ℕ) : ℝ); let x : ℝ := (m : ℝ) + n / 2
    have hn4 : 4 ≤ n ^ 2 := by
      have : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hq : rdQ ((k + 2 : ℕ) : ℤ) m y ≤ (n ^ 2 + x ^ 2) * (y + 1 / (4 * y)) := by
      have h0 : rdQ ((k + 2 : ℕ) : ℤ) m y = y * n ^ 2 + x ^ 2 / y := by
        simp only [rdQ_apply, Int.cast_natCast, n, x]
      have h1 : (n ^ 2 + x ^ 2) * (y + 1 / (4 * y)) - (y * n ^ 2 + x ^ 2 / y) =
          (n ^ 2 / 4 + (y ^ 2 - 3 / 4) * x ^ 2) / y := by field_simp [hy_pos.ne']; ring
      have h2 : 0 ≤ (n ^ 2 / 4 + (y ^ 2 - 3 / 4) * x ^ 2) / y :=
        div_nonneg (add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg x))) hy_pos.le
      linarith
    have hE_split : Real.exp (-Real.pi * (6 / 5 : ℝ) * x ^ 2) =
        Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE : Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y) ≤
        Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          Real.exp (-Real.pi * (6 / 5 : ℝ) * x ^ 2) := by
      simpa only [n, x] using rd_exp_ge_two_le hRd (k + 2) m
    have hk_tail := regionRd_exp_k2_tail_le hRd k
    have hx2 := x_sq_mul_exp_neg_three_fifths_le x
    have hpoly : n ^ 2 + x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ 1.45 * n ^ 2 := by
      nlinarith
    have hex1 : Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
    have hid : n ^ 2 * ((n ^ 2 + x ^ 2) * (y + 1 / (4 * y))) *
        (Real.exp (-Real.pi * α * (y + 1 / (4 * y))) * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          (Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) *
            Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2))) =
        (D / 4) * n ^ 2 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          ((n ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) +
              x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) *
            Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) := by dsimp [D]; ring
    have hmul_c : n ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) ≤ n ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg n) hex1
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg n)) hE
      (Real.exp_pos _).le (by positivity)
    rw [hE_split, hid] at hstep1
    have hstep2 :
        (D / 4) * n ^ 2 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          ((n ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2) +
              x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) *
            Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) ≤
        (D / 4) * n ^ 2 * Real.exp (-(8 / 3 : ℝ) * Real.pi * α * y) *
          Real.exp (-Real.pi * α * ((n ^ 2 - 4) * y)) *
          ((n ^ 2 + x ^ 2 * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) *
            Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) := by gcongr
    exact (hstep1.trans hstep2).trans (by
      calc _ ≤ (D / 4) * n ^ 2 * 0.00017 * (0.044 : ℝ) ^ (5 * k) *
            ((1.45 * n ^ 2) * Real.exp (-Real.pi * (3 / 5 : ℝ) * x ^ 2)) := by gcongr
        _ = _ := by dsimp [n, x]; ring)
  have hk_bd : ∀ k : ℕ, (∑' m : ℤ, (((k + 2 : ℕ) : ℤ) : ℝ) ^ 2 *
      rdQ ((k + 2 : ℕ) : ℤ) m y * Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤
      (D / 4) * (0.00034 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k))) := fun k ↦ by
    let ck : ℝ := (D / 4) * (0.00017 * 1.45 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)))
    have hts := ((hf_row ((k + 2 : ℕ) : ℤ)).congr fun m ↦ by
        simp only [Int.cast_natCast]).tsum_le_tsum
      (hrow_pt k) ((summable_shift_three_fifths_exp (((k + 2 : ℕ) : ℝ) / 2)).mul_left ck)
    rw [tsum_mul_left] at hts
    have h1 := hts.trans (mul_le_mul_of_nonneg_left
      (tsum_shift_three_fifths_exp_le (((k + 2 : ℕ) : ℝ) / 2)) (by positivity))
    have h2 : ck * 1.35 ≤
        (D / 4) * (0.00034 * (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k))) := by
      dsimp [ck]; nlinarith [show 0 ≤ (D / 4) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * (0.044 : ℝ) ^ (5 * k)) by positivity]
    simpa only [Int.cast_natCast] using h1.trans h2
  obtain ⟨hk_sum, hk_le⟩ := tsum_nat_k2_pow4_exp_le
  have hts := (summable_int_add hf_col 2).tsum_le_tsum hk_bd
    ((hk_sum.mul_left 0.00034).mul_left (D / 4))
  rw [tsum_mul_left, tsum_mul_left] at hts
  have hsum_eq : (∑' k : ℕ, ∑' m : ℤ, ((k + 2 : ℕ) : ℝ) ^ 2 * rdQ ((k + 2 : ℕ) : ℤ) m y *
      Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y)) ≤ (D / 4) * (0.00034 * 16.002) := by
    simpa only [Int.cast_natCast] using
      hts.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_le (by norm_num))
        (by positivity))
  have hnum : (2 * (0.00034 * 16.002 / 4) : ℝ) ≤ 0.003 := by norm_num
  calc 2 * (∑' k : ℕ, ∑' m : ℤ, ((k + 2 : ℕ) : ℝ) ^ 2 * rdQ ((k + 2 : ℕ) : ℤ) m y *
        Real.exp (-Real.pi * α * rdQ ((k + 2 : ℕ) : ℤ) m y))
    _ ≤ 2 * ((D / 4) * (0.00034 * 16.002)) := mul_le_mul_of_nonneg_left hsum_eq (by norm_num)
    _ = (2 * (0.00034 * 16.002 / 4)) * D := by ring
    _ ≤ 0.003 * D := mul_le_mul_of_nonneg_right hnum hD_pos.le

/-- Repaired upper bound for `S_d4` valid throughout `regionRd`. -/
theorem lemma426_repaired {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    S_d4 α y ≤
      4 * (1 + 0.005) * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y))) := by
  obtain ⟨hα, _, _, _, _, _, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  let f : ℤ × ℤ → ℝ := fun p ↦
    (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 y * Real.exp (-Real.pi * α * rdQ p.1 p.2 y)
  have hf_sum := summable_S_d4_term hα_pos hy_pos
  obtain ⟨hf_row, hf_col⟩ := (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy_pos)) (Real.exp_pos _).le)).mp hf_sum
  have hsplit := tsum_prod_symm_split (f := f)
    (fun p ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ hy_pos)) (Real.exp_pos _).le)
    hf_sum
    (fun n m ↦ by
      dsimp [f]; simp only [rdQ_apply]; push_cast
      congr 2 <;> [ring_nf; ring_nf; (congr 1; ring_nf)])
    (fun m ↦ by simp [f])
    (fun k ↦ by
      dsimp [f]; simp only [rdQ_apply]; push_cast
      rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring])
    (by simp [f])
  have hf01 : f (0, 1) = 0 := by simp [f]
  have hf0k : (∑' k : ℕ, f (0, ((k + 2 : ℕ) : ℤ))) = 0 := by simp [f]
  let D : ℝ := 4 * (y + 1 / (4 * y)) * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))
  have hD_pos : 0 < D := by positivity
  have hf10 : 4 * f (1, 0) = D := by dsimp [f, D]; simp only [rdQ_apply]; ring_nf
  have hR1 : 4 * (∑' k : ℕ, f (1, ((k + 1 : ℕ) : ℤ))) ≤ 0.0017 * D := by
    simpa [f, D] using lemma426_R1 hRd (by simpa [f] using hf_row 1)
  have hR2 : 2 * (∑' k : ℕ, ∑' m : ℤ, f (((k + 2 : ℕ) : ℤ), m)) ≤ 0.003 * D := by
    simpa [f, D] using lemma426_R2 hRd hf_row hf_col
  rw [S_d4_apply]; simp only [← rdQ_apply]
  change ∑' p : ℤ × ℤ, f p ≤ _; rw [hsplit, hf01, hf0k, hf10]
  have hD_rhs : 4 * (1 + 0.005) * (y + 1 / (4 * y)) *
      Real.exp (-Real.pi * α * (y + 1 / (4 * y))) = (1 + 0.005) * D := by dsimp [D]; ring
  rw [hD_rhs]; linarith

/-! ### 2. Repaired Lower-Bound Function $\mathcal{L}_d$ and Positivity on $\mathcal{R}_d$ -/

/-- Corrected lower-bound function $\mathcal{L}_d(\alpha; y)$ controlling
$(\partial_{yy} + \frac{2}{y}\partial_y)\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$
in region $\mathcal{R}_d$. -/
def lowerBoundLd (α y : ℝ) : ℝ :=
  2 * Real.pi * α / y - 5 * (1 + 0.005) +
    (4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
      12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
      8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y))) *
    Real.exp (-Real.pi * α * (y - 3 / (4 * y)))

/-- Unapplied definitional unfolding of `lowerBoundLd`. -/
lemma lowerBoundLd_def :
    lowerBoundLd = fun α y ↦
      2 * Real.pi * α / y - 5 * (1 + 0.005) +
        (4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
          12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
          8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y))) *
        Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by rfl

/-- Applied definitional unfolding of `lowerBoundLd`. -/
@[simp] theorem lowerBoundLd_apply (α y : ℝ) :
    lowerBoundLd α y =
      2 * Real.pi * α / y - 5 * (1 + 0.005) +
        (4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
          12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
          8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y))) *
        Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by rfl

/-- Repaired lower bound for $(\partial_{yy} + \frac{2}{y}\partial_y)
\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ throughout `regionRd`. -/
theorem lemma421_repaired {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    Real.pi * α / y ^ 4 * Real.exp (-Real.pi * α / y) * lowerBoundLd α y ≤
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
        (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨hα, _, _, _, _, _, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  have h1 := lemma423 hα_pos hy_pos; have h2 := lemma424 hα_pos hy_pos
  have h3 := lemma425_repaired hRd; have h4 := lemma426_repaired hRd
  rw [lemma420 hα_pos hy_pos]
  have he : Real.exp (-Real.pi * α * (y + 1 / (4 * y))) =
      Real.exp (-Real.pi * α / y) * Real.exp (-Real.pi * α * (y - 3 / (4 * y))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
  have hcomb :
      (Real.pi * α) ^ 2 * ((2 / y ^ 5) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * (y + 1 / (4 * y)) *
          Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) +
      (3 / y) * (4 * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) -
      (5 / 2) * Real.pi * α * ((1 + 0.005) * (2 / y ^ 4) * Real.exp (-Real.pi * α / y) +
        4 * (1 - 1 / (4 * y ^ 2)) ^ 2 * Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) -
      (2 * Real.pi * α / y) * (4 * (1 + 0.005) * (y + 1 / (4 * y)) *
        Real.exp (-Real.pi * α * (y + 1 / (4 * y)))) ≤
      (Real.pi * α) ^ 2 * S_d1 α y + (3 / y) * S_d2 α y -
        (5 / 2) * Real.pi * α * S_d3 α y - (2 * Real.pi * α / y) * S_d4 α y :=
    by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.pi * α)),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 / y by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ (5 / 2) * Real.pi * α by positivity),
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Real.pi * α / y by positivity)]
  refine le_trans (le_of_eq ?_) hcomb
  rw [lowerBoundLd_apply, he]; field_simp [Real.pi_ne_zero, hα_pos.ne', hy_pos.ne']; ring

private lemma lowerBoundLd_alpha_diff {α y : ℝ} (hα : 6 / 5 ≤ α) (hy_pos : 0 < y) (hy1 : y < 1) :
    (2 * Real.pi * (6 / 5 : ℝ) / y - 5 * (1 + 0.005) +
      (4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
        12 * y ^ 3 / (Real.pi * (6 / 5 : ℝ)) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
        8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) ≤
    (2 * Real.pi * α / y - 5 * (1 + 0.005) +
      (4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
        12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
        8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) := by
  have hα_pos : 0 < α := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsub : 0 ≤ α - 6 / 5 := sub_nonneg.mpr hα
  have h_diff : 6.283 ≤ 2 * Real.pi / y := (le_div_iff₀ hy_pos).mpr (by nlinarith)
  have h_neg : 12 * y ^ 3 / (Real.pi * α * (6 / 5)) ≤ 3 := by
    have hy3 : y ^ 3 ≤ 1 := by nlinarith [show y ^ 2 ≤ 1 by nlinarith]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_prod : 12 * y ^ 3 * (α - 6 / 5) / (Real.pi * α * (6 / 5)) ≤
      2 * Real.pi * (α - 6 / 5) / y := by
    have h1 := mul_le_mul_of_nonneg_right (h_neg.trans (by linarith : 3 ≤ 2 * Real.pi / y)) hsub
    linarith [show 12 * y ^ 3 * (α - 6 / 5) / (Real.pi * α * (6 / 5)) =
      (12 * y ^ 3 / (Real.pi * α * (6 / 5))) * (α - 6 / 5) by ring,
      show (2 * Real.pi / y) * (α - 6 / 5) = 2 * Real.pi * (α - 6 / 5) / y by ring]
  have hp : 0 ≤ 4 * Real.pi * (α - 6 / 5) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) := by
    positivity
  have hid :
      (2 * Real.pi * α / y - 5 * (1 + 0.005) +
        (4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
          12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
          8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) -
      (2 * Real.pi * (6 / 5 : ℝ) / y - 5 * (1 + 0.005) +
        (4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
          12 * y ^ 3 / (Real.pi * (6 / 5 : ℝ)) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
          8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) =
      2 * Real.pi * (α - 6 / 5) / y +
        4 * Real.pi * (α - 6 / 5) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) -
        12 * y ^ 3 * (α - 6 / 5) / (Real.pi * α * (6 / 5)) := by
    field_simp [Real.pi_ne_zero, hα_pos.ne', hy_pos.ne']; ring
  linarith

/-- Positivity of the repaired lower-bound function `lowerBoundLd` throughout `regionRd`. -/
theorem lemma422_repaired {α y : ℝ} (hRd : (α, y) ∈ regionRd) : 0 < lowerBoundLd α y := by
  obtain ⟨hα, _, _, hαy, _, hy2, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hL0 : 2.514 ≤ 2 * Real.pi * α / y - 5 * (1 + 0.005) := by
    have h1 : 3.1415 * (6 / 5 : ℝ) ≤ Real.pi * (α / y) :=
      mul_le_mul hpi_lo.le hαy (by norm_num) (by positivity)
    rw [show 2 * Real.pi * α / y - 5 * (1 + 0.005) = 2 * (Real.pi * (α / y)) - 5.025 by ring]
    linarith
  have hy_sub_nn : 0 ≤ y - 3 / (4 * y) := by
    have h1 : y - 3 / (4 * y) = (4 * y ^ 2 - 3) / (4 * y) := by field_simp [hy_pos.ne']
    exact h1 ▸ div_nonneg (by linarith) (by positivity)
  let B : ℝ := 4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
    12 * y ^ 3 / (Real.pi * α) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
    8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y))
  let E : ℝ := Real.exp (-Real.pi * α * (y - 3 / (4 * y)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hmul : 0 ≤ Real.pi * α * (y - 3 / (4 * y)) := by positivity
    linarith)
  rw [lowerBoundLd_apply]; change 0 < 2 * Real.pi * α / y - 5 * (1 + 0.005) + B * E
  rcases le_or_gt (1 : ℝ) y with hy1 | hy1
  · have hE_03 : E < 0.395 := by
      have h1 : Real.exp (-Real.pi * α * (y - 3 / (4 * y))) ≤
          Real.exp (-Real.pi * (3 / 10 : ℝ)) := by
        rw [Real.exp_le_exp]
        have hmul : (6 / 5 * y) * (y - 3 / (4 * y)) ≤ α * (y - 3 / (4 * y)) :=
          mul_le_mul_of_nonneg_right (by linarith) hy_sub_nn
        have hpoly : 3 / 10 ≤ (6 / 5 * y) * (y - 3 / (4 * y)) := by
          rw [show (6 / 5 * y) * (y - 3 / (4 * y)) = (6 / 5) * (y ^ 2 - 3 / 4) by
            field_simp [hy_pos.ne']]
          nlinarith [show (1 : ℝ) ≤ y ^ 2 by nlinarith]
        nlinarith [Real.pi_pos]
      exact h1.trans_lt (Real.exp_neg_pi_mul_lt_of_bound (3 / 10) 0.395 4 (by norm_num)
        (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    have hB_ge : -6 < B := by
      have h4piα : 15.0792 * y ≤ 4 * Real.pi * α := by nlinarith
      let u : ℝ := y - 1
      have hu : 0 ≤ u := sub_nonneg.mpr hy1
      have hPa : 0 < 15.0792 * y * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) -
          10 * y * (y ^ 2 - 1 / 4) ^ 2 - 8.04 * y ^ 3 * (y ^ 2 + 1 / 4) + 6 * y := by
        rw [show y = 1 + u by dsimp [u]; ring]
        rw [show 15.0792 * (1 + u) * ((1 + u) ^ 2 - 1 / 4) ^ 2 * ((1 + u) ^ 2 + 1 / 4) -
            10 * (1 + u) * ((1 + u) ^ 2 - 1 / 4) ^ 2 -
            8.04 * (1 + u) ^ 3 * ((1 + u) ^ 2 + 1 / 4) + 6 * (1 + u) =
          18849 / 1250 * u ^ 7 + 131943 / 1250 * u ^ 6 + 1474267 / 5000 * u ^ 5 +
            418723 / 1000 * u ^ 4 + 6234431 / 20000 * u ^ 3 +
            2094157 / 20000 * u ^ 2 + 660693 / 80000 * u + 14841 / 16000 by ring]
        positivity
      have hyB : 0 < y * (B + 6) := by
        have hid : y * (B + 6) =
            4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) +
              12 * y ^ 4 / (Real.pi * α) - 10 * y * (y ^ 2 - 1 / 4) ^ 2 -
              8.04 * y ^ 3 * (y ^ 2 + 1 / 4) + 6 * y := by
          dsimp [B]; field_simp [hy_pos.ne']; ring
        have hp : 0 ≤ (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) := by positivity
        have hpos_rhs : 15.0792 * y * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) ≤
            4 * Real.pi * α * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) :=
          (mul_le_mul_of_nonneg_right h4piα hp).trans_eq' (by ring) |>.trans_eq (by ring)
        have hpos_t2 : 0 ≤ 12 * y ^ 4 / (Real.pi * α) := by positivity
        linarith
      nlinarith
    rcases le_or_gt 0 B with hB0 | hB0
    · nlinarith [mul_nonneg hB0 hE_pos.le]
    · nlinarith [mul_lt_mul_of_neg_left hE_03 hB0]
  · rcases le_or_gt 0 B with hB0 | hB0
    · nlinarith [mul_nonneg hB0 hE_pos.le]
    · have h_step1 : 2 * Real.pi * α / y - 5 * (1 + 0.005) + B ≤
          2 * Real.pi * α / y - 5 * (1 + 0.005) + B * E := by
        nlinarith [mul_le_mul_of_nonpos_left hE_le hB0.le]
      have h_mono := lowerBoundLd_alpha_diff hα hy_pos hy1
      let u : ℝ := y - 1
      have hu_le : u ≤ 0 := sub_nonpos.mpr hy1.le
      have hPb : 0 < 7.539 - 5.025 * y + 15.079 * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) +
          3.183 * y ^ 4 - 10 * y * (y ^ 2 - 1 / 4) ^ 2 - 8.04 * y ^ 3 * (y ^ 2 + 1 / 4) := by
        rw [show y = 1 + u by dsimp [u]; ring]
        rw [show 7.539 - 5.025 * (1 + u) +
            15.079 * ((1 + u) ^ 2 - 1 / 4) ^ 2 * ((1 + u) ^ 2 + 1 / 4) +
            3.183 * (1 + u) ^ 4 - 10 * (1 + u) * ((1 + u) ^ 2 - 1 / 4) ^ 2 -
            8.04 * (1 + u) ^ 3 * ((1 + u) ^ 2 + 1 / 4) =
          15079 / 1000 * u ^ 6 + 36217 / 500 * u ^ 5 + 541593 / 4000 * u ^ 4 +
            121823 / 1000 * u ^ 3 + 804673 / 16000 * u ^ 2 - 5103 / 8000 * u +
            39963 / 64000 by ring]
        have hsqrt : (1.732 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]; exact Real.sqrt_le_sqrt (by norm_num)
        have hu_ge : -0.14 ≤ u := by
          dsimp [u]; linarith [(mem_regionRd_iff (α, y)).mp hRd |>.2.1]
        have hu4 : 0 ≤ u ^ 4 * (15079 / 1000 * u ^ 2 + 36217 / 500 * u + 541593 / 4000) :=
          mul_nonneg ((pow_nonneg (sq_nonneg u) 2).trans_eq (by ring))
            (by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 15079 / 1000) (sq_nonneg u)])
        have hu2 : 0 ≤ u ^ 2 * (121823 / 1000 * u + 804673 / 16000) :=
          mul_nonneg (sq_nonneg u) (by linarith)
        have hu1 : 0 ≤ -(5103 / 8000 : ℝ) * u :=
          mul_nonneg_of_nonpos_of_nonpos (by norm_num) hu_le
        linarith
      have hy_val : 0 < y * (2 * Real.pi * (6 / 5 : ℝ) / y - 5 * (1 + 0.005) +
          (4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
            12 * y ^ 3 / (Real.pi * (6 / 5 : ℝ)) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
            8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) := by
        have hid : y * (2 * Real.pi * (6 / 5 : ℝ) / y - 5 * (1 + 0.005) +
              (4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y + 1 / (4 * y)) +
                12 * y ^ 3 / (Real.pi * (6 / 5 : ℝ)) - 10 * (y ^ 2 - 1 / 4) ^ 2 -
                8 * (1 + 0.005) * y ^ 3 * (y + 1 / (4 * y)))) =
            2 * Real.pi * (6 / 5 : ℝ) - 5.025 * y +
              4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) +
              12 / (Real.pi * (6 / 5 : ℝ)) * y ^ 4 - 10 * y * (y ^ 2 - 1 / 4) ^ 2 -
              8.04 * y ^ 3 * (y ^ 2 + 1 / 4) := by field_simp [Real.pi_ne_zero, hy_pos.ne']; ring
        have hc3 : 3.183 ≤ 12 / (Real.pi * (6 / 5 : ℝ)) := by
          have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
          rw [le_div_iff₀ (by positivity)]; linarith
        have hpos1 : 15.079 * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) ≤
            4 * Real.pi * (6 / 5 : ℝ) * (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4) :=
          (mul_le_mul_of_nonneg_right (by linarith : (15.079 : ℝ) ≤ 4 * Real.pi * (6 / 5 : ℝ))
            (by positivity : 0 ≤ (y ^ 2 - 1 / 4) ^ 2 * (y ^ 2 + 1 / 4))).trans_eq'
            (by ring) |>.trans_eq (by ring)
        have hpos2 : 3.183 * y ^ 4 ≤ 12 / (Real.pi * (6 / 5 : ℝ)) * y ^ 4 :=
          mul_le_mul_of_nonneg_right hc3 (pow_nonneg hy_pos.le 4)
        have hconst : (7.539 : ℝ) ≤ 2 * Real.pi * (6 / 5 : ℝ) := by linarith
        rw [hid]; linarith
      exact (lt_of_lt_of_le (pos_of_mul_pos_right hy_val hy_pos.le) h_mono).trans_le h_step1

/-! ### 3. Vertical Second-Order Positivity and Monotonicity on $\mathcal{R}_d$ -/

/-- Strict positivity of $(\partial_{yy} + \frac{2}{y}\partial_y)
\mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ throughout `regionRd`. -/
theorem lemmaw1 {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    0 < deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) y +
      (2 / y) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
        (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨hα, _, _, _, _, _, hy_pos⟩ := regionRd_bounds hRd
  exact (mul_pos (by positivity : 0 < Real.pi * α / y ^ 4 * Real.exp (-Real.pi * α / y))
    (lemma422_repaired hRd)).trans_le (lemma421_repaired hRd)

/-- Strict vertical monotonicity
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) > 0$
for $(\alpha, y) \in \mathcal{R}_d$ with $y > \frac{\sqrt{3}}{2}$. -/
theorem lemmaw2_strict {α y : ℝ} (hRd : (α, y) ∈ regionRd) (hy_gt : Real.sqrt 3 / 2 < y) :
    0 < deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨hα, _, hy_hi, _, _, _, hy_pos⟩ := regionRd_bounds hRd
  have hα_pos : 0 < α := by linarith
  let φ : ℝ → ℝ := fun u ↦ W (1 / (2 * Real.pi)) α
    (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * deriv φ t
  have h_hasDeriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (t ^ 2 * (deriv (deriv φ) t + (2 / t) * deriv φ t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
      (hasDerivAt_deriv_W_half_im hα_pos ht).differentiableAt.hasDerivAt
    refine (h1.fun_mul h2).congr_deriv ?_; field_simp [ht.ne']; ring
  have hcont : ContinuousOn g (Icc (Real.sqrt 3 / 2) y) := fun t ht ↦
    (h_hasDeriv t (lt_of_lt_of_le (by positivity) ht.1)).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ t ∈ interior (Icc (Real.sqrt 3 / 2) y), 0 < deriv g t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    rw [(h_hasDeriv t ht_pos).deriv]
    exact mul_pos (sq_pos_of_pos ht_pos)
      (lemmaw1 ((mem_regionRd_iff (α, t)).mpr ⟨hα, ht.1.le, ht.2.le.trans hy_hi⟩))
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont hderiv_pos)
    ⟨le_rfl, hy_gt.le⟩ ⟨hy_gt.le, le_rfl⟩ hy_gt
  have hzero : g (Real.sqrt 3 / 2) = 0 := by
    dsimp [g, φ]; rw [deriv_W_im_hexagonalPoint hα_pos (1 / (2 * Real.pi)), mul_zero]
  rw [hzero] at hlt
  exact pos_of_mul_pos_right hlt (sq_nonneg y)

/-- Vertical monotonicity $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y) \ge 0$
throughout `regionRd`. -/
theorem lemmaw2 {α y : ℝ} (hRd : (α, y) ∈ regionRd) :
    0 ≤ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) α
      (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) y := by
  obtain ⟨hα, hy_lo, _, _, _, _, _⟩ := regionRd_bounds hRd
  rcases eq_or_lt_of_le hy_lo with hy_eq | hy_gt
  · rw [← hy_eq, deriv_W_im_hexagonalPoint (by linarith) (1 / (2 * Real.pi))]
  · exact (lemmaw2_strict hRd hy_gt).le

end Papers.arxiv_2302_05042

end
