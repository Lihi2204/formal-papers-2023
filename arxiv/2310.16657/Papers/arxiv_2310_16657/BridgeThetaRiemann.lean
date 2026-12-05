module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.BridgeThetaKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Logic.Function.Basic

/-!
# Riemann-Sum Convergence for the Jacobi Theta Derivative Kernel

This module establishes second-derivative Lipschitz estimates, global boundedness on `(0, 1]`,
exponential tail decay on `[1, ∞)`, and the uniform Riemann-sum convergence
`abs_riemann_thetaOddNegDeriv_sub_le` for `thetaOddNegDeriv`, used in `BridgeAsymptotics` to
derive equation `(3.1)` of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan,
*The asymptotic behavior of rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- `Papers.arxiv_2310_16657.abs_thetaOddNegDeriv_le_tail`: exponential tail bound for
  `thetaOddNegDeriv x` when `1 ≤ x`.
- `Papers.arxiv_2310_16657.abs_riemann_thetaOddNegDeriv_sub_le`: Riemann-sum approximation of
  `√(2 * π) / 4` by `thetaOddNegDeriv ((m - 2 * r + 2) / √m) * (2 / √m)`.
- `Papers.arxiv_2310_16657.abs_thetaOddNegDeriv_le_of_le_one`: uniform bound for
  `thetaOddNegDeriv x` on `(0, 1]`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, equation `(3.1)` (lines 387–392): analytic theta-kernel
  second-derivative bounds and uniform Riemann-sum convergence supporting
  `tendsto_mul_prob_eventC1`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2310_16657

/-! ### Second-derivative bounds and Riemann-sum convergence -/

section ThetaRiemannConvergence

private noncomputable def thetaOddSecondDeriv (t : ℝ) : ℝ :=
  -(Real.sqrt (2 * Real.pi) / 2) *
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
      (-3 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 4 +
        Real.pi ^ 4 * ((n : ℝ) + 1) ^ 4 / t ^ 6) *
      Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))

private lemma hasDerivAt_thetaOddNegDeriv {x : ℝ} (hx : 0 < x) (hx2 : x < 2) :
    HasDerivAt thetaOddNegDeriv (thetaOddSecondDeriv x) x := by
  let g' : ℕ → ℝ → ℝ :=
    fun n t ↦ (-1 : ℝ) ^ (n + 1) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 3) *
      Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))
  let g'' : ℕ → ℝ → ℝ :=
    fun n t ↦ (-1 : ℝ) ^ (n + 1) *
      (-3 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / t ^ 4 +
        Real.pi ^ 4 * ((n : ℝ) + 1) ^ 4 / t ^ 6) *
      Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2))
  have hderiv_g' : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (x / 2) 2 → HasDerivAt (g' n) (g'' n t) t := by
    intro n t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    set A : ℝ := Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2
    have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have h1 := (hpow3.fun_inv (pow_ne_zero 3 ht0)).const_mul A
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 := ((hpow2.fun_inv (pow_ne_zero 2 ht0)).const_mul (-A / 2)).exp
    have heq : g' n = fun s : ℝ ↦
        (-1 : ℝ) ^ (n + 1) * ((A * (s ^ 3)⁻¹) * Real.exp (-A / 2 * (s ^ 2)⁻¹)) := by
      ext s; dsimp only [g', A]; ring
    rw [heq]; convert (h1.fun_mul h2).const_mul ((-1 : ℝ) ^ (n + 1)) using 1
    dsimp only [g'', A]; field_simp [ht0]
  set C₀ : ℝ := 1000 * 512 / ((x / 2) ^ 6 * Real.pi ^ 4)
  set q₀ : ℝ := Real.exp (-Real.pi ^ 2 / 16)
  let u : ℕ → ℝ := fun n ↦ C₀ * q₀ ^ (n + 1)
  have hq₀_lt : q₀ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by norm_num))
  have hu : Summable u :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hq₀_lt).comp_injective
      (add_left_injective 1)).mul_left C₀
  have hdom : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (x / 2) 2 → ‖g'' n t‖ ≤ u n := by
    intro n t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    let m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpoly : |-3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6| ≤
        1000 * m ^ 4 / (x / 2) ^ 6 := by
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos.le]
      have hpi4 : Real.pi ^ 4 ≤ 256 := by nlinarith [sq_nonneg Real.pi]
      have hm24 : m ^ 2 ≤ m ^ 4 := by
        calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
          _ ≤ m ^ 2 * m ^ 2 := by gcongr; nlinarith
          _ = m ^ 4 := by ring
      have hx2_le1 : x / 2 ≤ 1 := by linarith
      have hx46 : (x / 2) ^ 6 ≤ (x / 2) ^ 4 := by
        calc (x / 2) ^ 6 = (x / 2) ^ 4 * (x / 2) ^ 2 := by ring
          _ ≤ (x / 2) ^ 4 * 1 := by gcongr; nlinarith [show 0 ≤ x / 2 by positivity]
          _ = (x / 2) ^ 4 := mul_one _
      have h1 : 3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 ≤ 48 * m ^ 4 / (x / 2) ^ 6 := by
        have h4 : (x / 2) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by positivity) ht.1.le 4
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 3 * Real.pi ^ 2 * m ^ 2 * (x / 2) ^ 6 ≤ (3 * 16) * m ^ 4 * t ^ 4 := by
              gcongr; exact hx46.trans h4
          _ = 48 * m ^ 4 * t ^ 4 := by ring
      have h2 : Real.pi ^ 4 * m ^ 4 / t ^ 6 ≤ 256 * m ^ 4 / (x / 2) ^ 6 := by
        have ht6 : (x / 2) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by positivity) ht.1.le 6
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; gcongr
      rw [show -3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6 =
          -(3 * Real.pi ^ 2 * m ^ 2 / t ^ 4) + Real.pi ^ 4 * m ^ 4 / t ^ 6 by ring, abs_le]
      have hsum : 48 * m ^ 4 / (x / 2) ^ 6 + 256 * m ^ 4 / (x / 2) ^ 6 ≤
          1000 * m ^ 4 / (x / 2) ^ 6 := by
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith [show 0 ≤ m ^ 4 by positivity]
      constructor <;> linarith [show 0 ≤ 3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 by positivity,
        show 0 ≤ Real.pi ^ 4 * m ^ 4 / t ^ 6 by positivity]
    have hexp_half : m ^ 4 * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2)) ≤
        (512 / Real.pi ^ 4) * q₀ ^ (n + 1) := by
      set y : ℝ := Real.pi ^ 2 * m ^ 2 / 16
      have hy2 : y ^ 2 / 2 ≤ Real.exp y := by
        have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ y by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hsum3
        linarith [show 0 ≤ y by positivity]
      have hm4_le : m ^ 4 ≤ (512 / Real.pi ^ 4) * Real.exp y := by
        rw [show m ^ 4 = (512 / Real.pi ^ 4) * (y ^ 2 / 2) by
          dsimp only [y]; field_simp [pow_ne_zero 4 Real.pi_ne_zero]; ring]; gcongr
      have harg_le : -Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2) + y ≤
          ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / 16) := by
        have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.2.le]
        have hdiv : Real.pi ^ 2 * m ^ 2 / 8 ≤ Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have hn : ((n + 1 : ℕ) : ℝ) ≤ m ^ 2 := by
          dsimp only [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hc_nn : 0 ≤ Real.pi ^ 2 / 16 := by positivity
        have hstep1 : -Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2) + y ≤ -(Real.pi ^ 2 / 16) * m ^ 2 := by
          dsimp only [y]; linarith [show -Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2) =
            -(Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2)) by ring]
        nlinarith [show -(Real.pi ^ 2 / 16) * ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / 16) by ring]
      calc m ^ 4 * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2))
          ≤ ((512 / Real.pi ^ 4) * Real.exp y) * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2)) := by
            gcongr
        _ = (512 / Real.pi ^ 4) * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2) + y) := by
            rw [mul_assoc, ← Real.exp_add, add_comm]
        _ ≤ (512 / Real.pi ^ 4) * q₀ ^ (n + 1) := by
            dsimp only [q₀]; rw [← Real.exp_nat_mul]; gcongr
    dsimp only [g'', u, C₀]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _)]
    calc |-3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6| *
          Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2))
        ≤ (1000 * m ^ 4 / (x / 2) ^ 6) * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2)) := by gcongr
      _ = (1000 / (x / 2) ^ 6) * (m ^ 4 * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2))) := by ring
      _ ≤ (1000 / (x / 2) ^ 6) * ((512 / Real.pi ^ 4) * q₀ ^ (n + 1)) := by gcongr
      _ = 1000 * 512 / ((x / 2) ^ 6 * Real.pi ^ 4) * q₀ ^ (n + 1) := by ring
  have hg'1 : Summable fun n : ℕ ↦ g' n 1 := by
    have hq1_lt : Real.exp (-Real.pi ^ 2 / 4) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by norm_num))
    have hgeom : Summable fun n : ℕ ↦
        (16 * Real.pi ^ 2) * (Real.exp (-Real.pi ^ 2 / 4)) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hq1_lt).comp_injective
        (add_left_injective 1)).mul_left (16 * Real.pi ^ 2)
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    dsimp only [g']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    let m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm2_exp : m ^ 2 ≤ 16 * Real.exp (Real.pi ^ 2 * m ^ 2 / 4) := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [Real.add_one_le_exp (Real.pi ^ 2 * m ^ 2 / 4), sq_nonneg m]
    have hn : ((n + 1 : ℕ) : ℝ) ≤ m ^ 2 := by
      dsimp only [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc : 0 ≤ Real.pi ^ 2 / 4 := by positivity
    calc Real.pi ^ 2 * m ^ 2 / 1 ^ 3 * Real.exp (-Real.pi ^ 2 * m ^ 2 / (2 * 1 ^ 2))
        = Real.pi ^ 2 * (m ^ 2 * Real.exp (-Real.pi ^ 2 * m ^ 2 / 2)) := by ring
      _ ≤ Real.pi ^ 2 * ((16 * Real.exp (Real.pi ^ 2 * m ^ 2 / 4)) *
            Real.exp (-Real.pi ^ 2 * m ^ 2 / 2)) := by gcongr
      _ = (16 * Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 / 4) * m ^ 2) := by
          rw [mul_assoc (16 : ℝ), ← Real.exp_add]; ring_nf
      _ ≤ (16 * Real.pi ^ 2) * (Real.exp (-Real.pi ^ 2 / 4)) ^ (n + 1) := by
          gcongr; rw [← Real.exp_nat_mul, Real.exp_le_exp]
          nlinarith [show ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / 4) =
            -(Real.pi ^ 2 / 4) * ((n + 1 : ℕ) : ℝ) by ring]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (x / 2) 2).isPreconnected hderiv_g' hdom
    (⟨by linarith, by norm_num⟩ : (1 : ℝ) ∈ Set.Ioo (x / 2) 2) hg'1
    (⟨by linarith, hx2⟩ : x ∈ Set.Ioo (x / 2) 2)
  have hev : thetaOddNegDeriv =ᶠ[nhds x]
      fun s : ℝ ↦ -(Real.sqrt (2 * Real.pi) / 2) * ∑' n : ℕ, g' n s := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hx2⟩ : x ∈ Set.Ioo (x / 2) 2)] with s hs
    exact thetaOddNegDeriv_eq_jacobi_sum (by linarith [hs.1])
  exact (htsum.const_mul (-(Real.sqrt (2 * Real.pi) / 2))).congr_of_eventuallyEq hev

private lemma abs_thetaOddSecondDeriv_le_of_le_one {t : ℝ} (ht_pos : 0 < t) (ht_le1 : t ≤ 1) :
    |thetaOddSecondDeriv t| ≤ 6144 := by
  let g'' : ℕ → ℝ → ℝ :=
    fun n s ↦ (-1 : ℝ) ^ (n + 1) *
      (-3 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / s ^ 4 +
        Real.pi ^ 4 * ((n : ℝ) + 1) ^ 4 / s ^ 6) *
      Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * s ^ 2))
  set r1 : ℝ := Real.exp (-Real.pi ^ 2 / 4)
  have hr1_pos : 0 < r1 := Real.exp_pos _
  have hr1_le : r1 ≤ 1 / 8 := by
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs; linarith
    have hexp9 : (8 : ℝ) ≤ Real.exp (9 / 4 : ℝ) := by
      have hpow4 : (8 : ℝ) ^ 4 ≤ Real.exp (9 / 4 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (9 / 4 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]; linarith [pow_le_pow_left₀ (by norm_num) he1 9]
      have hsq : (8 : ℝ) ^ 2 ≤ Real.exp (9 / 4 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (9 / 4 : ℝ) ^ 2 - 8 ^ 2)]
      nlinarith [sq_nonneg (Real.exp (9 / 4 : ℝ) - 8), Real.exp_pos (9 / 4 : ℝ)]
    calc r1 ≤ Real.exp (-9 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (9 / 4 : ℝ))⁻¹ := by
          rw [show (-9 / 4 : ℝ) = -(9 / 4 : ℝ) by ring, Real.exp_neg]
      _ ≤ 1 / 8 := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hgeom : Summable fun n : ℕ ↦ 128 * r1 ^ (n + 1) :=
    ((summable_geometric_of_lt_one hr1_pos.le (by linarith)).comp_injective
      (add_left_injective 1)).mul_left 128
  have hterm : ∀ n : ℕ, ‖g'' n t‖ ≤ 128 * r1 ^ (n + 1) := by
    intro n
    let m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let w : ℝ := Real.pi ^ 2 * m ^ 2 / (2 * t ^ 2)
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hw_ge4 : 4 ≤ w := by dsimp only [w]; rw [le_div_iff₀ (by positivity)]; nlinarith
    have hpoly_w : |-3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6| ≤ w ^ 3 := by
      have h1 : 3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 = 12 * w ^ 2 / (Real.pi ^ 2 * m ^ 2) := by
        dsimp only [w]; field_simp [Real.pi_ne_zero, (by linarith : m ≠ 0), ht_pos.ne']; norm_num
      have h2 : Real.pi ^ 4 * m ^ 4 / t ^ 6 = 8 * w ^ 3 / (Real.pi ^ 2 * m ^ 2) := by
        dsimp only [w]; field_simp [Real.pi_ne_zero, (by linarith : m ≠ 0), ht_pos.ne']; norm_num
      have hden9 : (9 : ℝ) ≤ Real.pi ^ 2 * m ^ 2 := by nlinarith
      have h1_le : 12 * w ^ 2 / (Real.pi ^ 2 * m ^ 2) ≤ w ^ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg w, show 0 ≤ w ^ 3 by positivity]
      have h2_le : 8 * w ^ 3 / (Real.pi ^ 2 * m ^ 2) ≤ w ^ 3 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [show 0 ≤ w ^ 3 by positivity]
      rw [show -3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6 =
          -(3 * Real.pi ^ 2 * m ^ 2 / t ^ 4) + Real.pi ^ 4 * m ^ 4 / t ^ 6 by ring, h1, h2, abs_le]
      constructor <;> linarith [show 0 ≤ 12 * w ^ 2 / (Real.pi ^ 2 * m ^ 2) by positivity,
        show 0 ≤ 8 * w ^ 3 / (Real.pi ^ 2 * m ^ 2) by positivity]
    have hw3_exp : w ^ 3 ≤ 128 * Real.exp (w / 2) := by
      have hsum4 := Real.sum_le_exp_of_nonneg (show 0 ≤ w / 2 by linarith) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum4
      norm_num at hsum4
      have h4 : (w / 2) ^ 4 / 24 ≤ Real.exp (w / 2) := by
        linarith [show 0 ≤ (w / 2) ^ 2 / 2 by positivity, show 0 ≤ (w / 2) ^ 3 / 6 by positivity]
      nlinarith [sq_nonneg w]
    have hexp_r1 : Real.exp (-w / 2) ≤ r1 ^ (n + 1) := by
      dsimp only [r1]; rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hn : ((n + 1 : ℕ) : ℝ) ≤ m ^ 2 := by
        dsimp only [m]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hw_half : Real.pi ^ 2 * m ^ 2 / 4 ≤ w / 2 := by
        dsimp only [w]; rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have hc : 0 ≤ Real.pi ^ 2 / 4 := by positivity
      calc -w / 2 ≤ -(Real.pi ^ 2 / 4) * m ^ 2 := by linarith
        _ ≤ -(Real.pi ^ 2 / 4) * ((n + 1 : ℕ) : ℝ) := by nlinarith
        _ = ((n + 1 : ℕ) : ℝ) * (-Real.pi ^ 2 / 4) := by ring
    dsimp only [g'']; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, show Real.exp (-Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2 / (2 * t ^ 2)) = Real.exp (-w) by
        dsimp only [w, m]; ring, abs_of_pos (Real.exp_pos _)]
    calc |-3 * Real.pi ^ 2 * m ^ 2 / t ^ 4 + Real.pi ^ 4 * m ^ 4 / t ^ 6| * Real.exp (-w)
        ≤ (128 * Real.exp (w / 2)) * Real.exp (-w) := by gcongr; linarith
      _ = 128 * Real.exp (-w / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 128 * r1 ^ (n + 1) := by gcongr
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hinv : (1 - r1)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv_nn : 0 ≤ (1 - r1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hsum_le : |∑' n : ℕ, g'' n t| ≤ 32 := by
    calc |∑' n : ℕ, g'' n t| ≤ ∑' n : ℕ, ‖g'' n t‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, 128 * r1 ^ (n + 1) := hnorm_sum.tsum_le_tsum hterm hgeom
      _ = 128 * r1 * (1 - r1)⁻¹ := by
          simp_rw [pow_succ', ← mul_assoc]
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr1_pos.le (by linarith)]
      _ ≤ 128 * (1 / 8) * 2 := by gcongr
      _ = 32 := by norm_num
  have h2pi : Real.sqrt (2 * Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_lt_four]⟩
  dsimp only [thetaOddSecondDeriv]; rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  nlinarith [abs_nonneg (∑' n : ℕ, g'' n t)]

private lemma abs_thetaOddNegDeriv_sub_le_of_le_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b ≤ 1) : |thetaOddNegDeriv b - thetaOddNegDeriv a| ≤ 6144 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope thetaOddNegDeriv thetaOddSecondDeriv hlt
    (fun t ht ↦ (hasDerivAt_thetaOddNegDeriv
      (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_thetaOddNegDeriv (by linarith [ht.1]) (by linarith [ht.2]))
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hη_eq
  rw [show thetaOddNegDeriv b - thetaOddNegDeriv a = thetaOddSecondDeriv η * (b - a) by linarith,
    abs_mul, abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_mul_of_nonneg_right
    (abs_thetaOddSecondDeriv_le_of_le_one (by linarith [hη_mem.1]) (hη_mem.2.le.trans hb1))
    (sub_pos.mpr hlt).le

private lemma abs_thetaOdd_step_sub_le_of_le_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    |(thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a)| ≤ 6144 * (b - a) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope thetaOdd
    (fun t ↦ -thetaOddNegDeriv t) hlt
    (fun t ht ↦ (hasDerivAt_thetaOdd (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht ↦ hasDerivAt_thetaOdd (by linarith [ht.1]))
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_eq
  have hlip := abs_thetaOddNegDeriv_sub_le_of_le_one ha hξ_mem.1.le (hξ_mem.2.le.trans hb1)
  rw [show (thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a) =
      -(thetaOddNegDeriv ξ - thetaOddNegDeriv a) * (b - a) by linarith,
    abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hlt)]
  calc |thetaOddNegDeriv ξ - thetaOddNegDeriv a| * (b - a)
      ≤ (6144 * (ξ - a)) * (b - a) := by gcongr
    _ ≤ (6144 * (b - a)) * (b - a) := by gcongr; exact hξ_mem.2.le
    _ = 6144 * (b - a) ^ 2 := by ring

private lemma abs_thetaOdd_step_sub_le_all {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |(thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a)| ≤ 6144 * (b - a) ^ 2 := by
  by_cases hb1 : b ≤ 1
  · exact abs_thetaOdd_step_sub_le_of_le_one ha hab hb1
  · by_cases ha1 : 1 ≤ a
    · exact abs_thetaOdd_step_sub_le ha1 hab
    · push Not at hb1 ha1
      have h1 := abs_thetaOdd_step_sub_le_of_le_one ha ha1.le le_rfl
      have h2 := abs_thetaOdd_step_sub_le le_rfl hb1.le
      have hlip := abs_thetaOddNegDeriv_sub_le_of_le_one ha ha1.le le_rfl
      have hsplit : (thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a) =
          ((thetaOdd b - thetaOdd 1) + thetaOddNegDeriv 1 * (b - 1)) +
            ((thetaOdd 1 - thetaOdd a) + thetaOddNegDeriv a * (1 - a)) -
            (thetaOddNegDeriv 1 - thetaOddNegDeriv a) * (b - 1) := by ring
      have hb1_nn : 0 ≤ b - 1 := by linarith
      calc |(thetaOdd b - thetaOdd a) + thetaOddNegDeriv a * (b - a)|
          ≤ |((thetaOdd b - thetaOdd 1) + thetaOddNegDeriv 1 * (b - 1)) +
              ((thetaOdd 1 - thetaOdd a) + thetaOddNegDeriv a * (1 - a))| +
              |(thetaOddNegDeriv 1 - thetaOddNegDeriv a) * (b - 1)| := by
            rw [hsplit]; exact abs_sub _ _
        _ ≤ |(thetaOdd b - thetaOdd 1) + thetaOddNegDeriv 1 * (b - 1)| +
              |(thetaOdd 1 - thetaOdd a) + thetaOddNegDeriv a * (1 - a)| +
              |thetaOddNegDeriv 1 - thetaOddNegDeriv a| * (b - 1) := by
            rw [abs_mul, abs_of_nonneg hb1_nn]
            linarith [abs_add_le
              ((thetaOdd b - thetaOdd 1) + thetaOddNegDeriv 1 * (b - 1))
              ((thetaOdd 1 - thetaOdd a) + thetaOddNegDeriv a * (1 - a))]
        _ ≤ 6144 * (b - 1) ^ 2 + 6144 * (1 - a) ^ 2 + (6144 * (1 - a)) * (b - 1) := by gcongr
        _ ≤ 6144 * (b - a) ^ 2 := by nlinarith

/-- Exponential tail bound for `thetaOddNegDeriv x` when `1 ≤ x`. -/
theorem abs_thetaOddNegDeriv_le_tail {x : ℝ} (hx1 : 1 ≤ x) :
    |thetaOddNegDeriv x| ≤ 20 * Real.exp (-x ^ 2 / 4) := by
  have hx : 0 < x := by linarith
  set q : ℝ := Real.exp (-x ^ 2 / 4)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 4 / 5 := by
    have hexp : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    calc q ≤ Real.exp (-1 / 4 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (Real.exp (1 / 4 : ℝ))⁻¹ := by
          rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg]
      _ ≤ 4 / 5 := by rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hgeom : Summable fun j : ℕ ↦ 4 * q ^ (j + 1) :=
    ((summable_geometric_of_lt_one hq_pos.le (by linarith)).comp_injective
      (add_left_injective 1)).mul_left 4
  have hterm : ∀ j : ℕ,
      ‖(((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)‖ ≤
        4 * q ^ (j + 1) := fun j ↦ by
    set u : ℝ := (2 * (j : ℝ) + 1) * x
    have hpoly : |u ^ 2 - 1| ≤ 4 * Real.exp (u ^ 2 / 4) := by
      rw [abs_le]; constructor <;> nlinarith [Real.add_one_le_exp (u ^ 2 / 4), sq_nonneg u]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |u ^ 2 - 1| * Real.exp (-u ^ 2 / 2)
        ≤ (4 * Real.exp (u ^ 2 / 4)) * Real.exp (-u ^ 2 / 2) := by gcongr
      _ = 4 * Real.exp (-u ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * q ^ (j + 1) := by
          dsimp only [q]; gcongr; rw [← Real.exp_nat_mul, Real.exp_le_exp]
          have hj : ((j + 1 : ℕ) : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hx2 : 0 ≤ x ^ 2 / 4 := by positivity
          nlinarith [show -u ^ 2 / 4 = -(x ^ 2 / 4) * (2 * (j : ℝ) + 1) ^ 2 by dsimp only [u]; ring,
            show ((j + 1 : ℕ) : ℝ) * (-x ^ 2 / 4) = -(x ^ 2 / 4) * ((j + 1 : ℕ) : ℝ) by ring]
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hinv5 : (1 - q)⁻¹ ≤ 5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [thetaOddNegDeriv_def]
  calc |∑' j : ℕ,
        (((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)|
      ≤ ∑' j : ℕ,
          ‖(((2 * (j : ℝ) + 1) * x) ^ 2 - 1) * Real.exp (-((2 * (j : ℝ) + 1) * x) ^ 2 / 2)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, 4 * q ^ (j + 1) := hnorm_sum.tsum_le_tsum hterm hgeom
    _ = 4 * q * (1 - q)⁻¹ := by
        simp_rw [pow_succ', ← mul_assoc]
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith)]
    _ ≤ 4 * q * 5 := by gcongr
    _ = 20 * Real.exp (-x ^ 2 / 4) := by dsimp only [q]; ring

/-- Uniform Riemann-sum convergence of `thetaOddNegDeriv` to `√(2 * π) / 4`. -/
theorem abs_riemann_thetaOddNegDeriv_sub_le {m : ℕ} (hm : 16 ≤ m) {M : ℝ} (hM2 : 2 ≤ M)
    (hMm : M + 2 ≤ Real.sqrt (m : ℝ)) :
    |(∑ r ∈ Finset.Iic (m / 2),
        thetaOddNegDeriv (((m - 2 * r + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (2 / Real.sqrt (m : ℝ))) -
      Real.sqrt (2 * Real.pi) / 4| ≤
    24576 * (M + 1) / Real.sqrt (m : ℝ) +
      4 * Real.exp (-Real.pi ^ 2 * (m : ℝ) / 18) + 90 * Real.exp (-M ^ 2 / 4) := by
  let K := m / 2
  have h2K1 : 2 * K ≤ m := Nat.mul_div_le m 2
  have h2K2 : m ≤ 2 * K + 1 := by dsimp only [K]; omega
  set s : ℝ := Real.sqrt (m : ℝ)
  set h : ℝ := 2 / s
  have hs_ge4 : 4 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hm)
  have hs_pos : 0 < s := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_le_half : h ≤ 1 / 2 := by
    dsimp only [h]; rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
  let x : ℕ → ℝ := fun r ↦ ((m - 2 * r + 2 : ℕ) : ℝ) / s
  have hx_eq : ∀ r ≤ K, x r = ((m : ℝ) - 2 * (r : ℝ) + 2) / s := fun r hr ↦ by
    dsimp only [x]; rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * r ≤ m), Nat.cast_mul]
    push_cast; ring
  have hx_pred : ∀ r, 1 ≤ r → r ≤ K → x (r - 1) = x r + h := fun r hr1 hrK ↦ by
    rw [hx_eq (r - 1) (by omega), hx_eq r hrK, Nat.cast_sub hr1, Nat.cast_one]
    dsimp only [h]; ring
  have hxK_pos : 0 < x K := by
    rw [hx_eq K le_rfl]
    have : 2 * (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2K1
    positivity
  have hxK_le : x K ≤ 3 / s := by
    rw [hx_eq K le_rfl]; have : (m : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast h2K2
    exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hxK_le1 : x K ≤ 1 := le_trans hxK_le ((div_le_one hs_pos).mpr (by linarith))
  have hx0_gt : M < x 0 := by
    rw [hx_eq 0 (Nat.zero_le K), Nat.cast_zero, mul_zero, sub_zero]
    have hsm : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have hs_le : s ≤ ((m : ℝ) + 2) / s := by rw [le_div_iff₀ hs_pos]; nlinarith
    linarith
  let Sle : Finset ℕ := (Finset.Iic K).filter fun r ↦ x r ≤ M
  have hK_mem : K ∈ Sle := mem_filter.mpr ⟨mem_Iic.mpr le_rfl, by linarith⟩
  let r₀ : ℕ := Sle.min' ⟨K, hK_mem⟩
  have hr₀_mem := Sle.min'_mem ⟨K, hK_mem⟩
  have hr₀_leK : r₀ ≤ K := mem_Iic.mp (mem_filter.mp hr₀_mem).1
  have hxr₀_leM : x r₀ ≤ M := (mem_filter.mp hr₀_mem).2
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0; have heq0 : r₀ = 0 := by omega
    rw [heq0] at hxr₀_leM; linarith
  have hxr₀_gt : M < x r₀ + h := by
    rw [← hx_pred r₀ hr₀_pos hr₀_leK]
    by_contra hle; push Not at hle
    have := Sle.min'_le (r₀ - 1) (mem_filter.mpr ⟨mem_Iic.mpr (by omega), hle⟩); omega
  have hsplit_sum :
      (∑ r ∈ Finset.Iic K, thetaOddNegDeriv (x r) * h) =
        (∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h) +
          (∑ r ∈ Finset.Icc r₀ K, thetaOddNegDeriv (x r) * h) := by
    have hset : Finset.Iic K = Finset.range r₀ ∪ Finset.Icc r₀ K := by
      ext r; simp only [mem_Iic, mem_union, mem_range, mem_Icc]; omega
    rw [hset, sum_union (disjoint_left.mpr fun r h1 h2 ↦ by
      rw [mem_range] at h1; rw [mem_Icc] at h2; omega)]
  have htel :
      (∑ r ∈ Finset.Icc r₀ K, (thetaOdd (x r + h) - thetaOdd (x r))) =
        thetaOdd (x r₀ + h) - thetaOdd (x K) := by
    have htel_aux : ∀ d : ℕ, r₀ + d ≤ K →
        (∑ r ∈ Finset.Icc r₀ (r₀ + d), (thetaOdd (x r + h) - thetaOdd (x r))) =
          thetaOdd (x r₀ + h) - thetaOdd (x (r₀ + d)) := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hIcc : Finset.Icc r₀ (r₀ + (d + 1)) =
            insert (r₀ + d + 1) (Finset.Icc r₀ (r₀ + d)) := by
          ext r; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih (by omega)]
        have hstep := hx_pred (r₀ + d + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hstep; rw [hstep]; ring
    have h := htel_aux (K - r₀) (by omega); rwa [Nat.add_sub_of_le hr₀_leK] at h
  have hcard_le : ((Finset.Icc r₀ K).card : ℝ) ≤ M * s / 2 + 2 := by
    rw [Nat.card_Icc]
    have hdiff : ((K - r₀ : ℕ) : ℝ) * (2 / s) ≤ M := by
      have hx_diff : x r₀ = x K + ((K - r₀ : ℕ) : ℝ) * (2 / s) := by
        rw [hx_eq r₀ hr₀_leK, hx_eq K le_rfl, Nat.cast_sub hr₀_leK]; ring
      linarith
    rw [mul_div_assoc', div_le_iff₀ hs_pos] at hdiff
    have hcast : ((K + 1 - r₀ : ℕ) : ℝ) = ((K - r₀ : ℕ) : ℝ) + 1 := by
      rw [show K + 1 - r₀ = (K - r₀) + 1 by omega, Nat.cast_add, Nat.cast_one]
    linarith
  have herr_mid :
      |(thetaOdd (x r₀ + h) - thetaOdd (x K)) +
          ∑ r ∈ Finset.Icc r₀ K, thetaOddNegDeriv (x r) * h| ≤ 24576 * (M + 1) / s := by
    rw [← htel, ← sum_add_distrib]
    have hstep : ∀ r ∈ Finset.Icc r₀ K,
        |(thetaOdd (x r + h) - thetaOdd (x r)) + thetaOddNegDeriv (x r) * h| ≤ 24576 / (m : ℝ) := by
      intro r hr; rw [mem_Icc] at hr
      have hxr_pos : 0 < x r := by
        rw [hx_eq r hr.2]; have : 2 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ m)
        positivity
      have hst := abs_thetaOdd_step_sub_le_all hxr_pos (le_add_of_nonneg_right hh_pos.le)
      rw [add_sub_cancel_left] at hst
      calc |(thetaOdd (x r + h) - thetaOdd (x r)) + thetaOddNegDeriv (x r) * h|
          ≤ 6144 * h ^ 2 := hst
        _ = 24576 / (m : ℝ) := by
            dsimp only [h]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    calc |∑ r ∈ Finset.Icc r₀ K,
            ((thetaOdd (x r + h) - thetaOdd (x r)) + thetaOddNegDeriv (x r) * h)|
        ≤ ∑ r ∈ Finset.Icc r₀ K,
            |(thetaOdd (x r + h) - thetaOdd (x r)) + thetaOddNegDeriv (x r) * h| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc r₀ K, 24576 / (m : ℝ) := sum_le_sum hstep
      _ = ((Finset.Icc r₀ K).card : ℝ) * (24576 / (m : ℝ)) := by simp
      _ ≤ (M * s / 2 + 2) * (24576 / (m : ℝ)) := by gcongr
      _ ≤ 24576 * (M + 1) / s := by
          rw [show (m : ℝ) = s ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg m)).symm,
            mul_div_assoc', div_le_div_iff₀ (by positivity) hs_pos]; nlinarith
  have htop_bound : |thetaOdd (x r₀ + h)| ≤ 6 * Real.exp (-M ^ 2 / 4) := by
    rw [abs_of_nonneg (thetaOdd_nonneg (by linarith))]
    have hM1_exp : M + 1 ≤ 2 * Real.exp (M ^ 2 / 4) := by
      nlinarith [Real.add_one_le_exp (M ^ 2 / 4), sq_nonneg (M - 2)]
    calc thetaOdd (x r₀ + h)
        ≤ 3 * (x r₀ + h) * Real.exp (-(x r₀ + h) ^ 2 / 2) := thetaOdd_le_tail (by linarith)
      _ ≤ 3 * (M + 1) * Real.exp (-M ^ 2 / 2) := by gcongr; nlinarith
      _ ≤ 3 * (2 * Real.exp (M ^ 2 / 4)) * Real.exp (-M ^ 2 / 2) := by gcongr
      _ = 6 * Real.exp (-M ^ 2 / 4) := by
          rw [show 3 * (2 * Real.exp (M ^ 2 / 4)) * Real.exp (-M ^ 2 / 2) =
              6 * (Real.exp (M ^ 2 / 4) * Real.exp (-M ^ 2 / 2)) by ring, ← Real.exp_add]
          congr 2; ring
  have hbot_bound :
      |thetaOdd (x K) - Real.sqrt (2 * Real.pi) / 4| ≤
        4 * Real.exp (-Real.pi ^ 2 * (m : ℝ) / 18) := by
    refine (abs_thetaOdd_sub_le hxK_pos hxK_le1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hsq : (x K) ^ 2 ≤ 9 / (m : ℝ) := by
      calc (x K) ^ 2 ≤ (3 / s) ^ 2 := by gcongr
        _ = 9 / (m : ℝ) := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; norm_num
    rw [show -Real.pi ^ 2 / (2 * (x K) ^ 2) = -(Real.pi ^ 2 / (2 * (x K) ^ 2)) by ring,
      show -Real.pi ^ 2 * (m : ℝ) / 18 = -(Real.pi ^ 2 * (m : ℝ) / 18) by ring,
      neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : Real.pi ^ 2 * (m : ℝ) * (2 * (x K) ^ 2) ≤
        Real.pi ^ 2 * (m : ℝ) * (18 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [show 18 / (m : ℝ) = 2 * (9 / (m : ℝ)) by ring])
        (by positivity)
    have hrhs : Real.pi ^ 2 * (m : ℝ) * (18 / (m : ℝ)) = Real.pi ^ 2 * 18 := by
      field_simp [(by positivity : (m : ℝ) ≠ 0)]
    linarith
  have htail_bound :
      |∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h| ≤ 80 * Real.exp (-M ^ 2 / 4) := by
    have hreindex :
        (∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h) =
          ∑ k ∈ Finset.range r₀, thetaOddNegDeriv (x (r₀ - 1 - k)) * h := by
      refine sum_bij (fun r _ ↦ r₀ - 1 - r) (fun _ hr ↦ ?_) (fun _ ha _ hb hab ↦ ?_)
        (fun k hk ↦ ?_) (fun _ hr ↦ ?_)
      · rw [mem_range] at hr ⊢; omega
      · rw [mem_range] at ha hb; omega
      · rw [mem_range] at hk
        exact ⟨r₀ - 1 - k, mem_range.mpr (by have := hr₀_pos; omega), by have := hr₀_pos; omega⟩
      · rw [mem_range] at hr
        exact congrArg (fun k ↦ thetaOddNegDeriv (x k) * h) (by have := hr₀_pos; omega)
    rw [hreindex]
    set q : ℝ := Real.exp (-h / 2)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 1 - h / 4 := by
      have hexp : h / 2 + 1 ≤ Real.exp (h / 2) := Real.add_one_le_exp (h / 2)
      rw [show q = (Real.exp (h / 2))⁻¹ by
        dsimp only [q]; rw [show (-h / 2 : ℝ) = -(h / 2) by ring, Real.exp_neg]]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by nlinarith)
    have hgeom : Summable fun k : ℕ ↦ q ^ k :=
      summable_geometric_of_lt_one hq_pos.le (by linarith)
    have hterm_k : ∀ k ∈ Finset.range r₀,
        |thetaOddNegDeriv (x (r₀ - 1 - k)) * h| ≤ 20 * Real.exp (-M ^ 2 / 4) * h * q ^ k := by
      intro k hk; rw [mem_range] at hk
      have hxk_ge : M + (k : ℝ) * h ≤ x (r₀ - 1 - k) := by
        have hstep_k : x (r₀ - 1 - k) = x (r₀ - 1) + (k : ℝ) * h := by
          rw [hx_eq (r₀ - 1 - k) (le_trans (Nat.sub_le (r₀ - 1) k)
              (le_trans (Nat.sub_le r₀ 1) hr₀_leK)),
            hx_eq (r₀ - 1) (le_trans (Nat.sub_le r₀ 1) hr₀_leK),
            Nat.cast_sub (by omega : k ≤ r₀ - 1)]
          dsimp only [h]; ring
        rw [hstep_k, hx_pred r₀ hr₀_pos hr₀_leK]; linarith
      rw [abs_mul, abs_of_pos hh_pos]
      calc |thetaOddNegDeriv (x (r₀ - 1 - k))| * h
          ≤ (20 * Real.exp (-(x (r₀ - 1 - k)) ^ 2 / 4)) * h := by
            gcongr
            exact abs_thetaOddNegDeriv_le_tail (by linarith [show 0 ≤ (k : ℝ) * h by positivity])
        _ ≤ 20 * (Real.exp (-M ^ 2 / 4) * q ^ k) * h := by
            gcongr; dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
            have hkh_nn : 0 ≤ (k : ℝ) * h := by positivity
            have h1 : (M + (k : ℝ) * h) ^ 2 ≤ (x (r₀ - 1 - k)) ^ 2 := by gcongr
            nlinarith [sq_nonneg ((k : ℝ) * h)]
        _ = 20 * Real.exp (-M ^ 2 / 4) * h * q ^ k := by ring
    have hinv4 : (1 - q)⁻¹ ≤ 4 / h :=
      inv_le_of_inv_le₀ (by positivity) (by rw [inv_div]; linarith)
    have hinv4_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
    calc |∑ k ∈ Finset.range r₀, thetaOddNegDeriv (x (r₀ - 1 - k)) * h|
        ≤ ∑ k ∈ Finset.range r₀, |thetaOddNegDeriv (x (r₀ - 1 - k)) * h| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range r₀, 20 * Real.exp (-M ^ 2 / 4) * h * q ^ k := sum_le_sum hterm_k
      _ = 20 * Real.exp (-M ^ 2 / 4) * h * ∑ k ∈ Finset.range r₀, q ^ k := by rw [← mul_sum]
      _ ≤ 20 * Real.exp (-M ^ 2 / 4) * h * (1 - q)⁻¹ := by
          gcongr; exact (hgeom.sum_le_tsum (range r₀) (fun _ _ ↦ by positivity)).trans_eq
            (tsum_geometric_of_lt_one hq_pos.le (by linarith))
      _ ≤ 20 * Real.exp (-M ^ 2 / 4) * h * (4 / h) := by gcongr
      _ = 80 * Real.exp (-M ^ 2 / 4) := by field_simp [hh_pos.ne']; ring
  rw [show (∑ r ∈ Finset.Iic K, thetaOddNegDeriv (x r) * h) - Real.sqrt (2 * Real.pi) / 4 =
      (((thetaOdd (x r₀ + h) - thetaOdd (x K)) +
          ∑ r ∈ Finset.Icc r₀ K, thetaOddNegDeriv (x r) * h) - thetaOdd (x r₀ + h)) +
        ((thetaOdd (x K) - Real.sqrt (2 * Real.pi) / 4) +
          ∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h) by rw [hsplit_sum]; ring]
  have h1 := abs_add_le
    (((thetaOdd (x r₀ + h) - thetaOdd (x K)) +
        ∑ r ∈ Finset.Icc r₀ K, thetaOddNegDeriv (x r) * h) - thetaOdd (x r₀ + h))
    ((thetaOdd (x K) - Real.sqrt (2 * Real.pi) / 4) +
      ∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h)
  have h2 := abs_sub
    ((thetaOdd (x r₀ + h) - thetaOdd (x K)) +
        ∑ r ∈ Finset.Icc r₀ K, thetaOddNegDeriv (x r) * h) (thetaOdd (x r₀ + h))
  have h3 := abs_add_le
    (thetaOdd (x K) - Real.sqrt (2 * Real.pi) / 4)
    (∑ r ∈ Finset.range r₀, thetaOddNegDeriv (x r) * h)
  linarith [Real.exp_pos (-M ^ 2 / 4)]

/-- Uniform bound for `thetaOddNegDeriv x` on `(0, 1]`. -/
theorem abs_thetaOddNegDeriv_le_of_le_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |thetaOddNegDeriv x| ≤ 6164 := by
  have h1 := abs_thetaOddNegDeriv_sub_le_of_le_one hx hx1 le_rfl
  have h2 : |thetaOddNegDeriv 1| ≤ 20 :=
    (abs_thetaOddNegDeriv_le_tail le_rfl).trans
      (by nlinarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 ^ 2 / 4 : ℝ) ≤ 0)])
  have htri := abs_sub_le (thetaOddNegDeriv x) (thetaOddNegDeriv 1) 0
  rw [abs_sub_comm (thetaOddNegDeriv x) (thetaOddNegDeriv 1)] at htri
  simp only [sub_zero] at htri; linarith

end ThetaRiemannConvergence

end Papers.arxiv_2310_16657
