module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Lasjaunias, Jean-Paul Tran, "A note
   on the equality $\pi^2/6= \sum_{n\geq 1} 1/n^2$", arXiv:2312.02245 (v1),
   https://arxiv.org/abs/2312.02245v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_02245/README.md.
-/

public import Papers.arxiv_2312_02245.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Maclaurin Expansions of $\arcsin(x)$ and $(\arcsin(x))^2$ (`arXiv:2312.02245v1`)

This module proves Equations `(1)` and `(2)` of Alain Lasjaunias and Jean-Paul Tran,
*A note on the equality $\pi^2/6 = \sum_{n=1}^{\infty} 1/n^2$* (`arXiv:2312.02245v1`),
namely the odd Maclaurin expansion of $\arcsin(x)$ on $(-1, 1)$ via term-by-term integration of
$(1 - x^2)^{-1/2}$, and the Cauchy-product Maclaurin expansion of $f(x) = (\arcsin(x))^2$ on
$(-1, 1)$, along with the exact evaluation $f(1/2) = \pi^2 / 36$.

## Main declarations

* `Papers.arxiv_2312_02245.hasSum_arcsin`: Equation `(1)`,
  $\arcsin(x) = \sum_{n=0}^{\infty} u_n x^{2n+1}$ for $x \in (-1, 1)$.
* `Papers.arxiv_2312_02245.hasSum_f_succ`: Equation `(2)`,
  $f(x) = \sum_{n=0}^{\infty} v_{n+1} x^{2n+2}$ for $x \in (-1, 1)$.
* `Papers.arxiv_2312_02245.hasSum_f`: shifted form
  $f(x) = \sum_{n=0}^{\infty} v_n x^{2n}$ for $x \in (-1, 1)$.
* `Papers.arxiv_2312_02245.arcsin_half` and `Papers.arxiv_2312_02245.f_half`:
  $\arcsin(1/2) = \pi / 6$ and $f(1/2) = \pi^2 / 36$.

## Source correspondence

* `main.tex` (lines 33–36 and 44):
  - Equation `(1)`: `hasSum_arcsin`.
  - Equation `(2)`: `hasSum_f_succ`, `hasSum_f`.
  - Line 44 ($\arcsin(1/2) = \pi / 6$, $f(1/2) = \pi^2 / 36$): `arcsin_half`, `f_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2312_02245

/-- Special value $\arcsin(1/2) = \pi / 6$. -/
theorem arcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  have h1 : -(Real.pi / 2) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have h2 : Real.pi / 6 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← Real.sin_pi_div_six, Real.arcsin_sin h1 h2]

/-- Special value $f(1/2) = \pi^2 / 36$. -/
theorem f_half : f (1 / 2) = Real.pi ^ 2 / 36 := by
  rw [f_def, arcsin_half]
  ring

private lemma hasDerivAt_u_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u n * s ^ (2 * n + 1)) (Real.centralBinomHalf n * t ^ (2 * n)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
    simpa using hasDerivAt_pow (2 * n + 1) t
  have hmul := hpow.const_mul (u n)
  convert hmul using 1
  rw [u_eq_centralBinomHalf_div]
  push_cast
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma inv_sqrt_one_sub_sq_eq_rpow {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    1 / Real.sqrt (1 - t ^ 2) = (1 - t ^ 2) ^ (-1 / 2 : ℝ) := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  congr 1
  norm_num

/-- Equation `(1)`: Maclaurin series expansion
`HasSum (fun n ↦ u n * x ^ (2 * n + 1)) (Real.arcsin x)` for `x ∈ Set.Ioo (-1) 1`. -/
theorem hasSum_arcsin {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ u n * x ^ (2 * n + 1)) (Real.arcsin x) := by
  have habs : |x| < 1 := abs_lt.mpr hx
  set r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hr2_lt_one : r ^ 2 < 1 := by nlinarith
  have hsum_bound : Summable (fun n : ℕ ↦ (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) hr2_lt_one
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hderiv_tsum : ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, u n * s ^ (2 * n + 1))
        (∑' n : ℕ, Real.centralBinomHalf n * t ^ (2 * n)) t := by
    intro t ht
    refine hasDerivAt_tsum_of_isPreconnected hsum_bound isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n s _ ↦ hasDerivAt_u_term n s) ?_ h0_mem (by simp) ht
    intro n s hs
    rw [Real.norm_eq_abs, abs_mul, Real.abs_centralBinomHalf, abs_pow, pow_mul]
    have hs_le : |s| ≤ r := le_of_lt (abs_lt.mpr hs)
    have hpow_le : (|s| ^ 2) ^ n ≤ (r ^ 2) ^ n :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hs_le 2) n
    calc
      Real.centralBinomHalf n * (|s| ^ 2) ^ n
        ≤ 1 * (r ^ 2) ^ n :=
          mul_le_mul (Real.centralBinomHalf_le_one n) hpow_le
            (pow_nonneg (sq_nonneg _) n) zero_le_one
      _ = (r ^ 2) ^ n := one_mul _
  have hderiv_diff : ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s : ℝ ↦ (∑' n : ℕ, u n * s ^ (2 * n + 1)) - Real.arcsin s) 0 t := by
    intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2_abs : |t ^ 2| < 1 := by
      rw [abs_pow]
      have : |t| < 1 := abs_lt.mpr ht1
      nlinarith [abs_nonneg t]
    have hseries :
        (∑' n : ℕ, Real.centralBinomHalf n * t ^ (2 * n)) = 1 / Real.sqrt (1 - t ^ 2) := by
      have hs := (Real.hasSum_centralBinomHalf_mul_pow ht2_abs).tsum_eq
      rw [inv_sqrt_one_sub_sq_eq_rpow ht1, ← hs]
      congr 1 with n
      rw [pow_mul]
    have harcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
      Real.hasDerivAt_arcsin (by linarith [ht1.1]) (by linarith [ht1.2])
    simpa [Pi.sub_def, hseries] using (hderiv_tsum t ht).sub harcsin
  have hconst : (∑' n : ℕ, u n * x ^ (2 * n + 1)) - Real.arcsin x =
      (∑' n : ℕ, u n * (0 : ℝ) ^ (2 * n + 1)) - Real.arcsin 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
      (fun t ht ↦ (hderiv_diff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv_diff t ht).deriv)
      (abs_lt.mp hx_lt_r) h0_mem
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, Real.arcsin_zero, sub_self,
    sub_eq_zero] at hconst
  have hsummable_x : Summable (fun n : ℕ ↦ u n * x ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ r * (r ^ 2) ^ n) (hsum_bound.mul_left r) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (u_pos n), abs_pow, pow_add, pow_one, pow_mul]
    have hx_le : |x| ≤ r := hx_lt_r.le
    have hpow_le : (|x| ^ 2) ^ n ≤ (r ^ 2) ^ n :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hx_le 2) n
    calc
      u n * ((|x| ^ 2) ^ n * |x|)
        ≤ 1 * ((r ^ 2) ^ n * r) := by
          refine mul_le_mul (u_le_one n) ?_ (by positivity) zero_le_one
          exact mul_le_mul hpow_le hx_le (abs_nonneg x) (pow_nonneg (sq_nonneg r) n)
      _ = r * (r ^ 2) ^ n := by ring
  rw [← hconst]
  exact hsummable_x.hasSum

private lemma antidiagonal_term_eq (n i : ℕ) (hi : i ≤ n) (x : ℝ) :
    (u i * x ^ (2 * i + 1)) * (u (n - i) * x ^ (2 * (n - i) + 1)) =
      u i * u (n - i) * x ^ (2 * (n + 1)) := by
  have hexp : (2 * i + 1) + (2 * (n - i) + 1) = 2 * (n + 1) := by omega
  calc
    (u i * x ^ (2 * i + 1)) * (u (n - i) * x ^ (2 * (n - i) + 1))
      = (u i * u (n - i)) * (x ^ (2 * i + 1) * x ^ (2 * (n - i) + 1)) := by ring
    _ = (u i * u (n - i)) * x ^ ((2 * i + 1) + (2 * (n - i) + 1)) := by rw [← pow_add]
    _ = u i * u (n - i) * x ^ (2 * (n + 1)) := by rw [hexp]

/-- Equation `(2)` (shifted index): Cauchy-product Maclaurin series
`HasSum (fun n ↦ v (n + 1) * x ^ (2 * (n + 1))) (f x)` for `x ∈ Set.Ioo (-1) 1`. -/
theorem hasSum_f_succ {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ v (n + 1) * x ^ (2 * (n + 1))) (f x) := by
  let a : ℕ → ℝ := fun n ↦ u n * x ^ (2 * n + 1)
  have habs : |x| < 1 := abs_lt.mpr hx
  have hx2_lt_one : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have ha_hasSum : HasSum a (Real.arcsin x) := hasSum_arcsin hx
  have hnorm_summable : Summable (fun n : ℕ ↦ ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
      (summable_geometric_of_lt_one (sq_nonneg |x|) hx2_lt_one)
    intro n
    dsimp [a]
    rw [abs_mul, abs_of_pos (u_pos n), abs_pow, pow_add, pow_one, pow_mul]
    calc
      u n * ((|x| ^ 2) ^ n * |x|) ≤ 1 * ((|x| ^ 2) ^ n * 1) := by
        refine mul_le_mul (u_le_one n) ?_ (by positivity) zero_le_one
        exact mul_le_mul_of_nonneg_left habs.le (pow_nonneg (sq_nonneg _) n)
      _ = (|x| ^ 2) ^ n := by ring
  have hsummable_anti : Summable (fun n : ℕ ↦ ∑ kl ∈ antidiagonal n, a kl.1 * a kl.2) :=
    summable_sum_mul_antidiagonal_of_summable_norm'
      hnorm_summable ha_hasSum.summable hnorm_summable ha_hasSum.summable
  have htsum_eq : (∑' n : ℕ, ∑ kl ∈ antidiagonal n, a kl.1 * a kl.2) = f x := by
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_summable hnorm_summable,
      ha_hasSum.tsum_eq, ← sq, ← f_def]
  have hanti : HasSum (fun n : ℕ ↦ ∑ kl ∈ antidiagonal n, a kl.1 * a kl.2) (f x) := by
    rw [← htsum_eq]
    exact hsummable_anti.hasSum
  refine hanti.congr_fun fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, v_succ, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  exact (antidiagonal_term_eq n i (Nat.lt_succ_iff.mp (mem_range.mp hi)) x).symm

/-- Equation `(2)`: Maclaurin series `HasSum (fun n ↦ v n * x ^ (2 * n)) (f x)` for
`x ∈ Set.Ioo (-1) 1`. -/
theorem hasSum_f {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ v n * x ^ (2 * n)) (f x) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ ↦ v n * x ^ (2 * n)) 1).mp
    (by simpa using hasSum_f_succ hx)
  simpa using h

end Papers.arxiv_2312_02245

end
