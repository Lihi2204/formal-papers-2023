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

public import Papers.arxiv_2312_02245.DifferentialEquation
public import Papers.arxiv_2312_02245.SeriesExpansion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Series Evaluation $\pi^2/6 = \sum_{n=1}^{\infty} 3/[n^2 \binom{2n}{n}]$ (`arXiv:2312.02245v1`)

This module completes the main results of Alain Lasjaunias and Jean-Paul Tran,
*A note on the equality $\pi^2/6 = \sum_{n=1}^{\infty} 1/n^2$* (`arXiv:2312.02245v1`):

1. Term-by-term differentiation of $f(x) = \sum_{n=1}^{\infty} v_n x^{2n}$ on $(-1, 1)$ and
   coefficient identification in $(1 - x^2) f''(x) = 2 + x f'(x)$ yield Equation `(5)`:
   $v_1 = 1$ and $(2n+2)(2n+1) v_{n+1} = 4n^2 v_n$ for $n \ge 1$.
2. Telescoping the recurrence yields Equation `(6)`:
   $v_{n+1} = \prod_{i=1}^n w_i = \frac{2^{2n+1}(n!)^2}{(2n+2)!}$ for $n \ge 0$, equivalently
   $v_n = \frac{2^{2n-1}}{n^2 \binom{2n}{n}}$ for $n \ge 1$.
3. Evaluating $f(1/2) = \pi^2 / 36$ establishes the convergence of Stirling's accelerated series
   $(II)$ to $\pi^2 / 6$, matching Euler's series $(I)$:
   $$\frac{\pi^2}{6} = \sum_{n=1}^{\infty} \frac{3}{n^2 \binom{2n}{n}}
     = \sum_{n=1}^{\infty} \frac{1}{n^2}.$$
4. Combining Equations `(1)`, `(2)`, and `(6)` establishes the central binomial convolution
   identity for all $n \ge 0$:
   $$(n+1)(2n+1)\binom{2n}{n}
     \sum_{i=0}^n \frac{\binom{2i}{i}\binom{2n-2i}{n-i}}{(2i+1)(2n-2i+1)} = 2^{4n}.$$

## Main declarations

* `Papers.arxiv_2312_02245.v_one_eq` and `Papers.arxiv_2312_02245.v_recurrence`:
  Equation `(5)`, $v_1 = 1$ and $(2n+2)(2n+1)v_{n+1} = 4n^2 v_n$ for $n \ge 1$.
* `Papers.arxiv_2312_02245.v_eq_prod_w`, `Papers.arxiv_2312_02245.v_closed_form`, and
  `Papers.arxiv_2312_02245.v_succ_eq_centralBinom`: Equation `(6)`.
* `Papers.arxiv_2312_02245.hasSum_series_II`, `Papers.arxiv_2312_02245.tsum_series_II`, and
  `Papers.arxiv_2312_02245.stirling_euler_series_eq`: evaluation of series `(II)` to $\pi^2 / 6$
  and equality with series `(I)`.
* `Papers.arxiv_2312_02245.combinatorial_centralBinom_identity`: central binomial convolution
  identity for all $n \ge 0$.

## Source correspondence

* `main.tex` (lines 41–47):
  - Equation `(5)`: `v_one_eq`, `v_recurrence`.
  - Equation `(6)`: `v_eq_prod_w`, `v_closed_form`, `v_succ_eq_centralBinom`.
  - Line 45 ($\pi^2/6 = \sum_{n=1}^\infty 3/[n^2 \binom{2n}{n}]$):
    `hasSum_series_II`, `tsum_series_II`, `stirling_euler_series_eq`.
  - Line 47 (convolution identity): `combinatorial_centralBinom_identity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Topology

namespace Papers.arxiv_2312_02245

private lemma centralBinom_mul_factorial_sq (n : ℕ) :
    Nat.centralBinom n * (n ! ^ 2) = (2 * n)! := by
  rw [Nat.centralBinom_eq_two_mul_choose, sq, ← mul_assoc]
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  have hsub : 2 * n - n = n := by omega
  rwa [hsub] at h

private lemma hasDerivAt_v_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v (n + 1) * s ^ (2 * (n + 1)))
      ((2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * t ^ (2 * n + 1)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * (n + 1)))
      (((2 * (n + 1) : ℕ) : ℝ) * t ^ (2 * (n + 1) - 1)) t := by
    simpa using hasDerivAt_pow (2 * (n + 1)) t
  have hmul := hpow.const_mul (v (n + 1))
  convert hmul using 1
  have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hexp]
  push_cast
  ring

private lemma hasDerivAt_v_deriv_term (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * s ^ (2 * n + 1))
      ((2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * t ^ (2 * n)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 * n + 1))
      (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
    simpa using hasDerivAt_pow (2 * n + 1) t
  have hmul := hpow.const_mul (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1))
  convert hmul using 1
  push_cast
  ring

private lemma summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hs := summable_pow_mul_geometric_of_norm_lt_one d hnorm
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
    ((hs.comp_injective (add_left_injective 1)).mul_left ((2 : ℝ) ^ d))
  intro k
  dsimp [Function.comp_def]
  have hk : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    (((k + 1 : ℕ) : ℝ) + 1) ^ d * r ^ (k + 1)
      ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ d * r ^ (k + 1) := by gcongr
    _ = (2 : ℝ) ^ d * (((k + 1 : ℕ) : ℝ) ^ d * r ^ (k + 1)) := by rw [mul_pow]; ring

private lemma deriv_f_eq_tsum {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv f x = ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * n + 1) := by
  have habs : |x| < 1 := abs_lt.mpr hx
  set r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hr2_lt_one : r ^ 2 < 1 := by nlinarith
  have hbound_sum : Summable (fun n : ℕ ↦ 2 * (((n + 1 : ℝ) ^ 2) * (r ^ 2) ^ n)) :=
    (summable_poly_mul_geom (sq_nonneg r) hr2_lt_one 2).mul_left 2
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hderiv : ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, v (n + 1) * s ^ (2 * (n + 1)))
        (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * t ^ (2 * n + 1)) t := by
    intro t ht
    refine hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n s _ ↦ hasDerivAt_v_term n s) ?_ h0_mem (by simp) ht
    intro n s hs
    have hs_le : |s| ≤ r := le_of_lt (abs_lt.mpr hs)
    have hv0 : 0 ≤ v (n + 1) := v_nonneg (n + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, pow_add, pow_one,
      pow_mul]
    have hv_le : v (n + 1) ≤ (n : ℝ) + 1 := by simpa using v_le_natCast (n + 1)
    have hpow_le : (|s| ^ 2) ^ n ≤ (r ^ 2) ^ n :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hs_le 2) n
    have hs1 : |s| ≤ 1 := hs_le.trans hr_lt_one.le
    calc
      2 * ((n + 1 : ℕ) : ℝ) * v (n + 1) * ((|s| ^ 2) ^ n * |s|)
        ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((r ^ 2) ^ n * 1) := by
          push_cast
          gcongr
      _ = 2 * (((n + 1 : ℝ) ^ 2) * (r ^ 2) ^ n) := by ring
  have heq : EqOn f (fun s : ℝ ↦ ∑' n : ℕ, v (n + 1) * s ^ (2 * (n + 1))) (Ioo (-r) r) := by
    intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hasSum_f_succ ht1).tsum_eq.symm
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hx_lt_r
  have hderiv_f :=
    (hderiv x hx_mem).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_mem))
  exact hderiv_f.deriv

private lemma deriv_deriv_f_eq_tsum {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv f) x =
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * n) := by
  have habs : |x| < 1 := abs_lt.mpr hx
  set r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hr2_lt_one : r ^ 2 < 1 := by nlinarith
  have hbound_sum : Summable (fun n : ℕ ↦ 4 * (((n + 1 : ℝ) ^ 3) * (r ^ 2) ^ n)) :=
    (summable_poly_mul_geom (sq_nonneg r) hr2_lt_one 3).mul_left 4
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hderiv : ∀ t ∈ Ioo (-r) r,
      HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * s ^ (2 * n + 1))
        (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * t ^ (2 * n)) t := by
    intro t ht
    refine hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo
      (convex_Ioo (-r) r).isPreconnected
      (fun n s _ ↦ hasDerivAt_v_deriv_term n s) ?_ h0_mem (by simp) ht
    intro n s hs
    have hs_le : |s| ≤ r := le_of_lt (abs_lt.mpr hs)
    have hv0 : 0 ≤ v (n + 1) := v_nonneg (n + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, pow_mul]
    have hv_le : v (n + 1) ≤ (n : ℝ) + 1 := by simpa using v_le_natCast (n + 1)
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hpow_le : (|s| ^ 2) ^ n ≤ (r ^ 2) ^ n :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hs_le 2) n
    calc
      2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1) * (|s| ^ 2) ^ n
        ≤ 2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) * (r ^ 2) ^ n := by
          push_cast
          gcongr
      _ = 4 * (((n + 1 : ℝ) ^ 3) * (r ^ 2) ^ n) := by ring
  have heq : EqOn (deriv f)
      (fun s : ℝ ↦ ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * s ^ (2 * n + 1))
      (Ioo (-r) r) := by
    intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact deriv_f_eq_tsum ht1
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp hx_lt_r
  have hderiv2 :=
    (hderiv x hx_mem).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_mem))
  exact hderiv2.deriv

private def odeCoeff : ℕ → ℝ
  | 0 => 2 * v 1 - 2
  | n + 1 =>
      (2 * (n + 1 : ℝ) + 2) * (2 * (n + 1 : ℝ) + 1) * v (n + 2) -
        4 * (n + 1 : ℝ) ^ 2 * v (n + 1)

private lemma summable_odeCoeff {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ odeCoeff n * x ^ (2 * n)) := by
  have habs : |x| < 1 := abs_lt.mpr hx
  have hx2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  rw [← summable_nat_add_iff 1]
  have hs3 : Summable (fun n : ℕ ↦ 16 * (((n + 2 : ℝ) ^ 3) * (|x| ^ 2) ^ (n + 1))) := by
    refine (((summable_poly_mul_geom (sq_nonneg |x|) hx2 3).mul_left 16).comp_injective
      (add_left_injective 1)).congr fun n ↦ ?_
    dsimp [Function.comp_def]
    push_cast
    ring
  refine Summable.of_norm_bounded hs3 ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_mul]
  have hv1 : 0 ≤ v (n + 1) := v_nonneg (n + 1)
  have hv2 : 0 ≤ v (n + 2) := v_nonneg (n + 2)
  have hv1_le : v (n + 1) ≤ (n : ℝ) + 2 :=
    (v_le_natCast (n + 1)).trans (by push_cast; linarith)
  have hv2_le : v (n + 2) ≤ (n : ℝ) + 2 := by simpa using v_le_natCast (n + 2)
  have h1 : 2 * (n + 1 : ℝ) + 2 ≤ 2 * ((n : ℝ) + 2) := by linarith
  have h2 : 2 * (n + 1 : ℝ) + 1 ≤ 2 * ((n : ℝ) + 2) := by linarith
  have h3 : (n + 1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have habs_coeff : |odeCoeff (n + 1)| ≤ 16 * ((n + 2 : ℝ) ^ 3) := by
    dsimp [odeCoeff]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have ha : (2 * (n + 1 : ℝ) + 2) * (2 * (n + 1 : ℝ) + 1) * v (n + 2) ≤
        4 * ((n + 2 : ℝ) ^ 3) := by
      calc
        (2 * (n + 1 : ℝ) + 2) * (2 * (n + 1 : ℝ) + 1) * v (n + 2)
          ≤ (2 * ((n : ℝ) + 2)) * (2 * ((n : ℝ) + 2)) * ((n : ℝ) + 2) := by gcongr
        _ = 4 * ((n + 2 : ℝ) ^ 3) := by ring
    have hb : 4 * (n + 1 : ℝ) ^ 2 * v (n + 1) ≤ 4 * ((n + 2 : ℝ) ^ 3) := by
      calc
        4 * (n + 1 : ℝ) ^ 2 * v (n + 1)
          ≤ 4 * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) := by gcongr
        _ = 4 * ((n + 2 : ℝ) ^ 3) := by ring
    have hpos3 : 0 ≤ ((n : ℝ) + 2) ^ 3 := by positivity
    linarith
  calc
    |odeCoeff (n + 1)| * (|x| ^ 2) ^ (n + 1)
      ≤ (16 * ((n + 2 : ℝ) ^ 3)) * (|x| ^ 2) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right habs_coeff (pow_nonneg (sq_nonneg _) _)
    _ = 16 * (((n + 2 : ℝ) ^ 3) * (|x| ^ 2) ^ (n + 1)) := by ring

private lemma tsum_odeCoeff_eq_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∑' n : ℕ, odeCoeff n * x ^ (2 * n)) = 0 := by
  have habs : |x| < 1 := abs_lt.mpr hx
  have hx2 : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have hs_d1 : Summable (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * n + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_poly_mul_geom (sq_nonneg |x|) hx2 2).mul_left 2) ?_
    intro n
    have hv0 : 0 ≤ v (n + 1) := v_nonneg (n + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, pow_add, pow_one,
      pow_mul]
    have hv_le : v (n + 1) ≤ (n : ℝ) + 1 := by simpa using v_le_natCast (n + 1)
    calc
      2 * ((n + 1 : ℕ) : ℝ) * v (n + 1) * ((|x| ^ 2) ^ n * |x|)
        ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((|x| ^ 2) ^ n * 1) := by
          push_cast
          gcongr
      _ = 2 * (((n + 1 : ℝ) ^ 2) * (|x| ^ 2) ^ n) := by ring
  have hs_d2 : Summable
      (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * n)) := by
    refine Summable.of_norm_bounded
      ((summable_poly_mul_geom (sq_nonneg |x|) hx2 3).mul_left 4) ?_
    intro n
    have hv0 : 0 ≤ v (n + 1) := v_nonneg (n + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, pow_mul]
    have hv_le : v (n + 1) ≤ (n : ℝ) + 1 := by simpa using v_le_natCast (n + 1)
    have h2n1 : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    calc
      2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1) * (|x| ^ 2) ^ n
        ≤ 2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) * (|x| ^ 2) ^ n := by
          push_cast
          gcongr
      _ = 4 * (((n + 1 : ℝ) ^ 3) * (|x| ^ 2) ^ n) := by ring
  have hs_d2_shift : Summable
      (fun n : ℕ ↦ (2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * v (n + 2)) *
        x ^ (2 * (n + 1))) :=
    (summable_nat_add_iff 1).mpr hs_d2
  have hs_x2_d2 : Summable
      (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) *
        x ^ (2 * (n + 1))) := by
    convert hs_d2.mul_left (x ^ 2) using 1
    ext n
    rw [pow_mul', pow_succ]
    ring
  have hs_x_d1 : Summable
      (fun n : ℕ ↦ (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * (n + 1))) := by
    convert hs_d1.mul_left x using 1
    ext n
    have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hode := ode_f hx
  rw [deriv_deriv_f_eq_tsum hx, deriv_f_eq_tsum hx] at hode
  have hsplit := hs_d2.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, mul_one, mul_zero, pow_zero] at hsplit
  have h1 : (∑' n : ℕ, odeCoeff n * x ^ (2 * n)) =
      odeCoeff 0 + ∑' n : ℕ, odeCoeff (n + 1) * x ^ (2 * (n + 1)) := by
    simpa using (summable_odeCoeff hx).tsum_eq_zero_add
  have htail : (∑' n : ℕ, odeCoeff (n + 1) * x ^ (2 * (n + 1))) =
      (∑' n : ℕ, (2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * v (n + 2)) *
        x ^ (2 * (n + 1))) -
      (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) *
        x ^ (2 * (n + 1))) -
      (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * (n + 1))) := by
    have hs12 : Summable (fun n : ℕ ↦
        (2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * v (n + 2)) * x ^ (2 * (n + 1)) -
        (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * (n + 1))) :=
      hs_d2_shift.sub hs_x2_d2
    have heq_sub : (fun n : ℕ ↦ odeCoeff (n + 1) * x ^ (2 * (n + 1))) =
        fun n : ℕ ↦
          ((2 * ((n + 2 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) * v (n + 2)) * x ^ (2 * (n + 1)) -
            (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * (n + 1))) -
          (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * (n + 1)) := by
      ext n
      dsimp [odeCoeff]
      push_cast
      ring
    rw [heq_sub, hs12.tsum_sub hs_x_d1, hs_d2_shift.tsum_sub hs_x2_d2]
  have hx2_mul : x ^ 2 *
      (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * n)) =
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + 1) * v (n + 1)) * x ^ (2 * (n + 1)) := by
    rw [← tsum_mul_left]
    congr 1 with n
    rw [pow_mul', pow_succ]
    ring
  have hx_mul : x * (∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * n + 1)) =
      ∑' n : ℕ, (2 * ((n + 1 : ℕ) : ℝ) * v (n + 1)) * x ^ (2 * (n + 1)) := by
    rw [← tsum_mul_left]
    congr 1 with n
    have hexp : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [h1, htail]
  dsimp [odeCoeff]
  linarith [hode, hsplit, hx2_mul, hx_mul]

private lemma odeCoeff_eq_zero (m : ℕ) : odeCoeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hsum_tail : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 →
        (∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k)) = 0 := by
      intro x hx hx0
      have h0 := tsum_odeCoeff_eq_zero hx
      have hsplit := (summable_odeCoeff hx).sum_add_tsum_nat_add m
      have hfin : ∑ i ∈ range m, odeCoeff i * x ^ (2 * i) = 0 :=
        sum_eq_zero fun i hi ↦ by rw [ih i (mem_range.mp hi), zero_mul]
      rw [h0, hfin, zero_add] at hsplit
      have hpow : x ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0
      have hfactor : (∑' i : ℕ, odeCoeff (i + m) * x ^ (2 * (i + m))) =
          x ^ (2 * m) * ∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k) := by
        rw [← tsum_mul_left]
        congr 1 with k
        rw [add_comm k m, mul_add, pow_add]
        ring
      rw [hfactor] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left hpow
    have hcont : ContinuousOn (fun x : ℝ ↦ ∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k))
        (Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine continuousOn_tsum (u := fun k : ℕ ↦ |odeCoeff (m + k)| * (1 / 4 : ℝ) ^ k)
        (fun k ↦ (continuous_const.mul (continuous_pow (2 * k))).continuousOn) ?_ ?_
      · have hs := (summable_odeCoeff (x := 1 / 2) ⟨by norm_num, by norm_num⟩).norm
        have hs_shift := (summable_nat_add_iff m).mpr hs
        have hmul := hs_shift.mul_left ((4 : ℝ) ^ m)
        refine hmul.congr fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          add_comm k m, mul_add, pow_add, pow_mul, pow_mul,
          show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
        have h4 : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          (4 : ℝ) ^ m * (|odeCoeff (m + k)| * ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ k))
            = ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) * (|odeCoeff (m + k)| * (1 / 4 : ℝ) ^ k) := by ring
          _ = |odeCoeff (m + k)| * (1 / 4 : ℝ) ^ k := by rw [h4, one_mul]
      · intro k x hx
        rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_mul]
        have hx1 : -(1 / 2 : ℝ) ≤ x := by linarith [hx.1]
        have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨hx1, hx.2⟩
        have hsq : |x| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hsq k) (abs_nonneg _)
    have hnhds : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k))
        (𝓝[≠] (0 : ℝ)) (𝓝 (∑' k : ℕ, odeCoeff (m + k) * (0 : ℝ) ^ (2 * k))) :=
      (hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : (fun x : ℝ ↦ ∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k)) =ᶠ[𝓝[≠] (0 : ℝ)] 0 := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards
        [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)]
        with x hx hx0
      exact hsum_tail x hx hx0
    have hlim0 : Tendsto (fun x : ℝ ↦ ∑' k : ℕ, odeCoeff (m + k) * x ^ (2 * k))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hev.symm
    have h0_eq : (∑' k : ℕ, odeCoeff (m + k) * (0 : ℝ) ^ (2 * k)) = 0 :=
      tendsto_nhds_unique hnhds hlim0
    have hsingle : (∑' k : ℕ, odeCoeff (m + k) * (0 : ℝ) ^ (2 * k)) = odeCoeff m := by
      rw [tsum_eq_single 0]
      · simp
      · intro b hb0
        simp [hb0]
    linarith

/-- Equation `(5)` (initial condition): $v_1 = 1$. -/
theorem v_one_eq : v 1 = 1 := by
  have h := odeCoeff_eq_zero 0
  dsimp [odeCoeff] at h
  linarith

/-- Equation `(5)` (recurrence): $(2n+2)(2n+1) v_{n+1} = 4n^2 v_n$ for all $n \ge 1$. -/
theorem v_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * v (n + 1) = 4 * (n : ℝ) ^ 2 * v n := by
  cases n with
  | zero => omega
  | succ k =>
    have h := odeCoeff_eq_zero (k + 1)
    dsimp [odeCoeff] at h
    push_cast at h ⊢
    linarith

/-- Equation `(6)` (product form): $v_{n+1} = \prod_{i=1}^n w_i$ for all $n \ge 0$. -/
theorem v_eq_prod_w (n : ℕ) : v (n + 1) = ∏ i ∈ Finset.Icc 1 n, w i := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, prod_insert hnotmem, ← ih, w_def]
    have hrec := v_recurrence (Nat.succ_pos k)
    have hden : (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]
    simpa [Nat.add_assoc] using hrec

/-- Equation `(6)` (factorial closed form):
$v_{n+1} = \frac{2^{2n+1} (n!)^2}{(2n+2)!}$ for all $n \ge 0$. -/
theorem v_closed_form (n : ℕ) :
    v (n + 1) = (2 : ℝ) ^ (2 * n + 1) * ((n ! : ℝ) ^ 2) / (((2 * n + 2)! : ℝ)) := by
  induction n with
  | zero =>
    norm_num [v_one_eq, Nat.factorial]
  | succ k ih =>
    have hrec := v_recurrence (Nat.succ_pos k)
    have hden : (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hv : v (k + 2) =
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * v (k + 1) /
          ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1)) := by
      rw [eq_div_iff hden, mul_comm]
      simpa [Nat.add_assoc] using hrec
    rw [hv, ih]
    have hfac1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((2 * (k + 1) + 2)! : ℝ) =
        (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * (((2 * k + 2)! : ℝ)) := by
      have heq : 2 * (k + 1) + 2 = ((2 * k + 2) + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * (2 : ℝ) ^ (2 * k + 1) := by
      have heq : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
      rw [heq, pow_add]
      norm_num
    rw [hfac1, hfac2, hpow]
    have hne_fac : (((2 * k + 2)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne1 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    push_cast
    field_simp [hne_fac, hne1, hne2]
    ring

/-- Central binomial form of Equation `(6)`:
$v_{n+1} = \frac{2^{2n+1}}{(n+1)^2 \binom{2(n+1)}{n+1}}$ for all $n \ge 0$. -/
theorem v_succ_eq_centralBinom (n : ℕ) :
    v (n + 1) = (2 : ℝ) ^ (2 * n + 1) / (((n + 1 : ℝ) ^ 2) * (Nat.centralBinom (n + 1) : ℝ)) := by
  rw [v_closed_form]
  have hcb := centralBinom_mul_factorial_sq (n + 1)
  have hcb_r : (Nat.centralBinom (n + 1) : ℝ) * (((n + 1)! : ℝ) ^ 2) = (((2 * (n + 1))! : ℝ)) := by
    exact_mod_cast hcb
  have hfac1 : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h2n2 : (((2 * n + 2)! : ℝ)) = (((2 * (n + 1))! : ℝ)) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]
  have hne_cb : (Nat.centralBinom (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (n + 1))
  have hne_n1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h2n2, ← hcb_r, hfac1]
  field_simp [hne_cb, hne_n1, hne_fac]

/-- Main series evaluation `(II)`:
$$\frac{\pi^2}{6} = \sum_{n=1}^{\infty} \frac{3}{n^2 \binom{2n}{n}}$$
stated in `HasSum` form over $n = m + 1$ ($m \ge 0$). -/
theorem hasSum_series_II :
    HasSum (fun m : ℕ ↦ 3 / (((m + 1 : ℝ) ^ 2) * (Nat.centralBinom (m + 1) : ℝ)))
      (Real.pi ^ 2 / 6) := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf := (hasSum_f_succ hx).mul_left 6
  have hval : 6 * f (1 / 2) = Real.pi ^ 2 / 6 := by
    rw [f_half]
    ring
  rw [hval] at hf
  refine hf.congr_fun fun m ↦ ?_
  rw [v_succ_eq_centralBinom]
  have hne_cb : (Nat.centralBinom (m + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (m + 1))
  have hne_m1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (1 / 2 : ℝ) ^ (2 * (m + 1)) = ((2 : ℝ) ^ (2 * m + 1) * 2)⁻¹ := by
    have hexp : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hexp, pow_add, pow_one, one_div, inv_pow, mul_inv]
  rw [hpow]
  field_simp [hne_cb, hne_m1]
  ring

/-- Main series evaluation `(II)` in `tsum` form:
$$\sum_{m=0}^{\infty} \frac{3}{(m+1)^2 \binom{2(m+1)}{m+1}} = \frac{\pi^2}{6}.$$ -/
theorem tsum_series_II :
    (∑' m : ℕ, 3 / (((m + 1 : ℝ) ^ 2) * (Nat.centralBinom (m + 1) : ℝ))) = Real.pi ^ 2 / 6 :=
  hasSum_series_II.tsum_eq

/-- Stirling–Euler identity equating series `(I)` and series `(II)`:
$$\sum_{n=1}^{\infty} \frac{1}{n^2} = \sum_{n=1}^{\infty} \frac{3}{n^2 \binom{2n}{n}}.$$ -/
theorem stirling_euler_series_eq :
    (∑' m : ℕ, 1 / ((m + 1 : ℝ) ^ 2)) =
      ∑' m : ℕ, 3 / (((m + 1 : ℝ) ^ 2) * (Nat.centralBinom (m + 1) : ℝ)) := by
  have hz := (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    (by simpa using hasSum_zeta_two)
  have h1 : (∑' m : ℕ, 1 / ((m + 1 : ℝ) ^ 2)) = Real.pi ^ 2 / 6 := by
    simpa [Nat.cast_add, Nat.cast_one] using hz.tsum_eq
  rw [h1, tsum_series_II]

/-- Final central binomial convolution identity (line 47 of `main.tex`):
$$(n+1)(2n+1)\binom{2n}{n}
  \sum_{i=0}^n \frac{\binom{2i}{i}\binom{2n-2i}{n-i}}{(2i+1)(2n-2i+1)} = 2^{4n}$$
for all $n \ge 0$. -/
theorem combinatorial_centralBinom_identity (n : ℕ) :
    ((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) *
      ∑ i ∈ range (n + 1),
        ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
          ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1)) =
      (2 : ℝ) ^ (4 * n) := by
  have hv_conv : v (n + 1) = (2 : ℝ) ^ (-(2 * (n : ℤ))) *
      ∑ i ∈ range (n + 1),
        ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
          ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1)) := by
    rw [v_succ, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [u_def, u_def]
    have hpow : (2 : ℝ) ^ (-(2 * (i : ℤ))) * (2 : ℝ) ^ (-(2 * ((n - i : ℕ) : ℤ))) =
        (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    have hd1 : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 2 * ((n - i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hmul :
        (2 : ℝ) ^ (-(2 * (i : ℤ))) / (2 * (i : ℝ) + 1) * (Nat.centralBinom i : ℝ) *
          ((2 : ℝ) ^ (-(2 * ((n - i : ℕ) : ℤ))) / (2 * ((n - i : ℕ) : ℝ) + 1) *
            (Nat.centralBinom (n - i) : ℝ)) =
        ((2 : ℝ) ^ (-(2 * (i : ℤ))) * (2 : ℝ) ^ (-(2 * ((n - i : ℕ) : ℤ)))) *
          (((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
            ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1))) := by
      field_simp [hd1, hd2]
    rw [hmul, hpow]
  have hv_bin : v (n + 1) = (2 : ℝ) ^ (2 * n) /
      (((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ))) := by
    rw [v_closed_form]
    have hcb := centralBinom_mul_factorial_sq n
    have hcb_r : (Nat.centralBinom n : ℝ) * ((n ! : ℝ) ^ 2) = (((2 * n)! : ℝ)) := by
      exact_mod_cast hcb
    have hfac2 : (((2 * n + 2)! : ℝ)) =
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (((2 * n)! : ℝ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hne_cb : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
    have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hne_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac2, ← hcb_r, pow_succ]
    field_simp [hne_cb, hne1, hne2, hne_fac]
  have heq : (2 : ℝ) ^ (-(2 * (n : ℤ))) *
      ∑ i ∈ range (n + 1),
        ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
          ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1)) =
      (2 : ℝ) ^ (2 * n) /
        (((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ))) :=
    hv_conv.symm.trans hv_bin
  have hden : ((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) ≠ 0 := by
    have hcb : (0 : ℝ) < Nat.centralBinom n := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
    positivity
  have hmul_den :
      ((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) *
        ((2 : ℝ) ^ (-(2 * (n : ℤ))) *
          ∑ i ∈ range (n + 1),
            ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
              ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1))) =
        (2 : ℝ) ^ (2 * n) := by
    rw [heq, mul_div_cancel₀ _ hden]
  have h2pow : (2 : ℝ) ^ (2 * (n : ℤ)) * (2 : ℝ) ^ (-(2 * (n : ℤ))) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
  have h4n : (2 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (2 * (n : ℤ)) * (2 : ℝ) ^ (2 * n) := by
    have heq : (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    rw [heq, zpow_natCast, ← pow_add]
    congr 1
    omega
  calc
    ((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) *
        ∑ i ∈ range (n + 1),
          ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
            ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1))
      = (2 : ℝ) ^ (2 * (n : ℤ)) *
          (((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) *
            ((2 : ℝ) ^ (-(2 * (n : ℤ))) *
              ∑ i ∈ range (n + 1),
                ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
                  ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1)))) := by
        calc
          _ = (((n + 1 : ℝ) * (2 * n + 1 : ℝ) * (Nat.centralBinom n : ℝ)) *
                ∑ i ∈ range (n + 1),
                  ((Nat.centralBinom i : ℝ) * (Nat.centralBinom (n - i) : ℝ)) /
                    ((2 * (i : ℝ) + 1) * (2 * ((n - i : ℕ) : ℝ) + 1))) *
                ((2 : ℝ) ^ (2 * (n : ℤ)) * (2 : ℝ) ^ (-(2 * (n : ℤ)))) := by rw [h2pow, mul_one]
          _ = _ := by ring
    _ = (2 : ℝ) ^ (2 * (n : ℤ)) * (2 : ℝ) ^ (2 * n) := by rw [hmul_den]
    _ = (2 : ℝ) ^ (4 * n) := h4n.symm

end Papers.arxiv_2312_02245

end
