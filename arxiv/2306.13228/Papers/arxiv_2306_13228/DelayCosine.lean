module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Autonomous Delay Cosine and Its First Zero

This module constructs and analyzes the autonomous delay cosine function $r_\Delta$ solving the
initial value problem
$$r_\Delta''(t) + r_\Delta(t - \Delta) = 0 \quad (t \ge 0), \qquad
  r_\Delta(t) = 1 \quad (t \le 0), \qquad r_\Delta'(0) = 0$$
for delay parameter $\Delta \ge 0$, together with its derivative $r_\Delta'$ and its first positive
zero $\vartheta_\Delta$.

## Main declarations

- `delayCosPoly`, `delayCos`, `delayCosDeriv`, `delayFirstZero`: step polynomial, autonomous delay
  cosine $r_\Delta$, its derivative $r_\Delta'$, and its first zero $\vartheta_\Delta$.
- `delayCos_zero_delay`, `delayCos_zero_delay_of_nonneg`, `delayCosDeriv_zero_delay`,
  `delayCosDeriv_zero_delay_of_nonneg`: collapse at $\Delta = 0$ to $\cos(\max(t, 0))$ and
  $-\sin(\max(t, 0))$.
- `delayCos_eq_delayCosPoly`, `delayCos_of_le_delay`, `delayCos_of_Icc_delay_two_mul_delay`,
  `delayCosDeriv_of_le_delay`: step polynomial identities on $[(n - 1)\Delta, n\Delta]$.
- `continuous_delayCos`, `continuous_delayCosDeriv`, `hasDerivAt_delayCos`,
  `hasDerivWithinAt_delayCosDeriv`, `hasDerivAt_delayCosDeriv_of_pos`,
  `absolutelyContinuousOnInterval_delayCos`, `absolutelyContinuousOnInterval_delayCosDeriv`:
  regularity and second-order delay equation.
- `delayFirstZero_nonneg`, `sqrt_two_le_delayFirstZero`, `delayFirstZero_le_pi_div_two`,
  `delayFirstZero_zero`, `delayFirstZero_eq_sqrt_two_of_le`, `delayCos_delayFirstZero`,
  `delayFirstZero_le_of_delayCos_eq_zero`, `le_delayFirstZero_of_forall_ne_zero`,
  `delayCos_pos_of_lt_delayFirstZero`, `delayCos_nonneg_of_le_delayFirstZero`,
  `delayCosDeriv_nonpos_of_le_delayFirstZero`, `delayCosDeriv_neg_of_Ioc_delayFirstZero`,
  `strictAntiOn_delayCos`: bounds, positivity, and strict decrease up to $\vartheta_\Delta$.
- `tendstoUniformlyOn_delayCos_Icc`, `tendstoUniformlyOn_delayCos_cos`,
  `tendstoUniformlyOn_delayCos`, `continuousOn_delayFirstZero`: uniform convergence in $\Delta$ and
  continuity of $\Delta \mapsto \vartheta_\Delta$ on $[0, +\infty)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{Lemma6.42}`, `\label{4.21}`, `\label{10.39}`: autonomous delay cosine $r_\Delta$, step
  polynomial representation, strict decrease on $[0, \vartheta_\Delta]$, lower bound
  $\vartheta_\Delta \ge \sqrt{2}$, uniform convergence $r_\Delta \to \cos$ on $[0, \pi / 2]$ as
  $\Delta \to 0^+$, and continuity of $\Delta \mapsto \vartheta_\Delta$ on $[0, +\infty)$.
- `main.tex:585` (`\vartheta_\Delta = \sqrt{2}` for `\Delta \ge \sqrt{2}`):
  `delayFirstZero_eq_sqrt_two_of_le` and `delayFirstZero_zero`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Set
open scoped Topology

/-! ### Definitions and basic evaluation -/

/-- Step polynomial $\sum_{k=0}^n \frac{(-1)^k}{(2k)!} (t - (k - 1)\Delta)^{2k}$ representing the
autonomous delay cosine on $[(n - 1)\Delta, n\Delta]$ for $n \ge 1$. -/
noncomputable def delayCosPoly (Δ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * (t - ((k : ℝ) - 1) * Δ) ^ (2 * k)

/-- Explicit unfolding formula for `delayCosPoly`. -/
theorem delayCosPoly_def (Δ : ℝ) (n : ℕ) (t : ℝ) :
    delayCosPoly Δ n t =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / ((2 * k).factorial : ℝ)) * (t - ((k : ℝ) - 1) * Δ) ^ (2 * k) := by
  rfl

/-- Degree-$0$ step polynomial `delayCosPoly Δ 0` is identically $1$. -/
@[simp, grind =]
theorem delayCosPoly_zero (Δ t : ℝ) : delayCosPoly Δ 0 t = 1 := by simp [delayCosPoly]

/-- Step recurrence adding the $(n + 1)$-st even degree term to `delayCosPoly`. -/
theorem delayCosPoly_succ (Δ : ℝ) (n : ℕ) (t : ℝ) :
    delayCosPoly Δ (n + 1) t =
      delayCosPoly Δ n t + ((-1 : ℝ) ^ (n + 1) / ((2 * (n + 1)).factorial : ℝ)) *
        (t - (n : ℝ) * Δ) ^ (2 * (n + 1)) := by
  rw [delayCosPoly, Finset.sum_range_succ, ← delayCosPoly]; simp

/-- Autonomous delay cosine $r_\Delta(t)$ solving $r_\Delta''(t) + r_\Delta(t - \Delta) = 0$ for
$t \ge 0$ with history $r_\Delta(t) = 1$ for $t \le 0$ and $r_\Delta'(0) = 0$. -/
noncomputable def delayCos (Δ t : ℝ) : ℝ :=
  1 + ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
    (max (t - (k : ℝ) * Δ) 0) ^ (2 * (k + 1))

/-- Explicit series definition of `delayCos`. -/
theorem delayCos_def (Δ t : ℝ) :
    delayCos Δ t = 1 + ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
      (max (t - (k : ℝ) * Δ) 0) ^ (2 * (k + 1)) := by rfl

/-- Derivative $r_\Delta'(t)$ of the autonomous delay cosine `delayCos`. -/
noncomputable def delayCosDeriv (Δ t : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
    (max (t - (k : ℝ) * Δ) 0) ^ (2 * k + 1)

/-- Explicit series definition of `delayCosDeriv`. -/
theorem delayCosDeriv_def (Δ t : ℝ) :
    delayCosDeriv Δ t = ∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
      (max (t - (k : ℝ) * Δ) 0) ^ (2 * k + 1) := by rfl

/-- First nonnegative zero $\vartheta_\Delta = \inf \{t \ge 0 : r_\Delta(t) = 0\}$ of
`delayCos Δ`. -/
noncomputable def delayFirstZero (Δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ delayCos Δ t = 0}

/-- Explicit set-infimum definition of `delayFirstZero`. -/
theorem delayFirstZero_def (Δ : ℝ) :
    delayFirstZero Δ = sInf {t : ℝ | 0 ≤ t ∧ delayCos Δ t = 0} := by rfl

/-- For $\Delta \ge 0$ and $t \le 0$, the autonomous delay cosine equals $1$. -/
theorem delayCos_of_nonpos {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ≤ 0) : delayCos Δ t = 1 := by
  rw [delayCos, tsum_eq_sum (s := ∅), Finset.sum_empty, add_zero]
  intro k _
  simp [max_eq_right (by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ] : t - (k : ℝ) * Δ ≤ 0)]

/-- At $t = 0$, the autonomous delay cosine equals $1$ for every $\Delta \ge 0$. -/
theorem delayCos_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) : delayCos Δ 0 = 1 :=
  delayCos_of_nonpos hΔ le_rfl

/-- For $\Delta \ge 0$ and $t \le 0$, the derivative `delayCosDeriv` vanishes. -/
theorem delayCosDeriv_of_nonpos {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ≤ 0) : delayCosDeriv Δ t = 0 := by
  rw [delayCosDeriv, tsum_eq_sum (s := ∅), Finset.sum_empty]
  intro k _
  simp [max_eq_right (by linarith [mul_nonneg (Nat.cast_nonneg k) hΔ] : t - (k : ℝ) * Δ ≤ 0)]

/-- At $t = 0$, `delayCosDeriv` vanishes for every $\Delta \ge 0$. -/
theorem delayCosDeriv_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) : delayCosDeriv Δ 0 = 0 :=
  delayCosDeriv_of_nonpos hΔ le_rfl

/-! ### Zero delay and piecewise polynomial representation -/

/-- At $\Delta = 0$, `delayCos 0 t` equals $\cos(\max(t, 0))$. -/
@[simp, grind =]
theorem delayCos_zero_delay (t : ℝ) : delayCos 0 t = Real.cos (max t 0) := by
  have hcos := (hasSum_nat_add_iff' 1).2 (Real.hasSum_cos (max t 0))
  rw [Finset.sum_range_one] at hcos
  have h0 : (-1 : ℝ) ^ 0 * max t 0 ^ (2 * 0) / ((2 * 0).factorial : ℝ) = 1 := by norm_num
  rw [h0] at hcos
  have htsum : (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
      (max t 0) ^ (2 * (k + 1))) = Real.cos (max t 0) - 1 := by
    refine HasSum.tsum_eq ?_; convert hcos using 2 with k; ring
  simp [delayCos, htsum]

/-- At $\Delta = 0$ and $t \ge 0$, `delayCos 0 t` equals $\cos t$. -/
theorem delayCos_zero_delay_of_nonneg {t : ℝ} (ht : 0 ≤ t) : delayCos 0 t = Real.cos t := by
  rw [delayCos_zero_delay, max_eq_left ht]

/-- At $\Delta = 0$, `delayCosDeriv 0 t` equals $-\sin(\max(t, 0))$. -/
@[simp, grind =]
theorem delayCosDeriv_zero_delay (t : ℝ) : delayCosDeriv 0 t = -Real.sin (max t 0) := by
  have hsin := (Real.hasSum_sin (max t 0)).neg
  have htsum : (∑' k : ℕ, ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
      (max t 0) ^ (2 * k + 1)) = -Real.sin (max t 0) := by
    refine HasSum.tsum_eq ?_; convert hsin using 2 with k; rw [pow_succ]; ring
  simpa [delayCosDeriv] using htsum

/-- At $\Delta = 0$ and $t \ge 0$, `delayCosDeriv 0 t` equals $-\sin t$. -/
theorem delayCosDeriv_zero_delay_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    delayCosDeriv 0 t = -Real.sin t := by rw [delayCosDeriv_zero_delay, max_eq_left ht]

private lemma delayCos_eq_sum_range_of_le {Δ t : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ) (ht : t ≤ (N : ℝ) * Δ) :
    delayCos Δ t =
      1 + ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
          (max (t - (k : ℝ) * Δ) 0) ^ (2 * (k + 1)) := by
  rw [delayCos, tsum_eq_sum (s := Finset.range N)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  have hle : t - (k : ℝ) * Δ ≤ 0 := by
    have hmul : (N : ℝ) * Δ ≤ (k : ℝ) * Δ := by gcongr
    linarith
  simp [max_eq_right hle]

private lemma delayCosDeriv_eq_sum_range_of_le {Δ t : ℝ} {N : ℕ} (hΔ : 0 ≤ Δ)
    (ht : t ≤ (N : ℝ) * Δ) :
    delayCosDeriv Δ t =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
          (max (t - (k : ℝ) * Δ) 0) ^ (2 * k + 1) := by
  rw [delayCosDeriv, tsum_eq_sum (s := Finset.range N)]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  have hle : t - (k : ℝ) * Δ ≤ 0 := by
    have hmul : (N : ℝ) * Δ ≤ (k : ℝ) * Δ := by gcongr
    linarith
  simp [max_eq_right hle]

/-- On each delay step $[(n - 1)\Delta, n\Delta]$ ($n \ge 1$, $\Delta > 0$), `delayCos Δ`
coincides with the polynomial `delayCosPoly Δ n`. -/
theorem delayCos_eq_delayCosPoly {Δ t : ℝ} {n : ℕ} (hΔ : 0 < Δ) (hn : 1 ≤ n)
    (ht : t ∈ Icc (((n : ℝ) - 1) * Δ) ((n : ℝ) * Δ)) :
    delayCos Δ t = delayCosPoly Δ n t := by
  rw [delayCos_eq_sum_range_of_le hΔ.le ht.2, delayCosPoly, Finset.sum_range_succ']
  have h0 :
      ((-1 : ℝ) ^ 0 / ((2 * 0).factorial : ℝ)) * (t - ((0 : ℕ) - 1 : ℝ) * Δ) ^ (2 * 0) = 1 := by
    norm_num
  rw [h0, add_comm _ 1]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_nat : k ≤ n - 1 := Nat.le_sub_one_of_lt hk
  have hk_cast : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk_nat
  have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by rwa [Nat.cast_sub hn, Nat.cast_one] at hk_cast
  have hnonneg : 0 ≤ t - (k : ℝ) * Δ := by
    have hmul : (k : ℝ) * Δ ≤ ((n : ℝ) - 1) * Δ := mul_le_mul_of_nonneg_right hk_le hΔ.le
    linarith [ht.1]
  rw [max_eq_left hnonneg]; push_cast; ring

/-- On $[0, \Delta]$, the autonomous delay cosine equals $1 - t^2 / 2$. -/
theorem delayCos_of_le_delay {Δ t : ℝ} (ht0 : 0 ≤ t) (htΔ : t ≤ Δ) :
    delayCos Δ t = 1 - t ^ 2 / 2 := by
  have hΔ : 0 ≤ Δ := ht0.trans htΔ
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have ht : t = 0 := le_antisymm htΔ ht0
    subst ht
    norm_num [delayCos_zero le_rfl]
  · have hmem : t ∈ Icc (((1 : ℕ) - 1 : ℝ) * Δ) ((1 : ℕ) * Δ) := by
      simpa using And.intro ht0 htΔ
    rw [delayCos_eq_delayCosPoly hΔpos le_rfl hmem, delayCosPoly_succ, delayCosPoly_zero]
    norm_num
    ring

/-- On $[\Delta, 2\Delta]$, the autonomous delay cosine equals
$1 - t^2 / 2 + (t - \Delta)^4 / 24$. -/
theorem delayCos_of_Icc_delay_two_mul_delay {Δ t : ℝ} (ht1 : Δ ≤ t) (ht2 : t ≤ 2 * Δ) :
    delayCos Δ t = 1 - t ^ 2 / 2 + (t - Δ) ^ 4 / 24 := by
  have hΔ : 0 ≤ Δ := by linarith
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have ht : t = 0 := by linarith
    subst ht
    norm_num [delayCos_zero le_rfl]
  · have hmem : t ∈ Icc (((2 : ℕ) - 1 : ℝ) * Δ) ((2 : ℕ) * Δ) := by
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    rw [delayCos_eq_delayCosPoly hΔpos (by decide) hmem, delayCosPoly_succ, delayCosPoly_succ,
      delayCosPoly_zero]
    norm_num
    ring

/-- On $[0, \Delta]$, the derivative `delayCosDeriv Δ t` equals $-t$. -/
theorem delayCosDeriv_of_le_delay {Δ t : ℝ} (ht0 : 0 ≤ t) (htΔ : t ≤ Δ) :
    delayCosDeriv Δ t = -t := by
  have hΔ : 0 ≤ Δ := ht0.trans htΔ
  have ht1 : t ≤ ((1 : ℕ) : ℝ) * Δ := by simpa using htΔ
  rw [delayCosDeriv_eq_sum_range_of_le hΔ ht1, Finset.sum_range_one]
  norm_num [max_eq_left ht0]

/-! ### Differentiability, differential equation, and absolute continuity -/

private lemma hasDerivAt_max_sub_zero_pow {c t : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    HasDerivAt (fun s : ℝ ↦ (max (s - c) 0) ^ m) ((m : ℝ) * (max (t - c) 0) ^ (m - 1)) t := by
  have hm1 : m - 1 ≠ 0 := by omega
  rcases lt_trichotomy t c with hlt | hc | hgt
  · have hmax : max (t - c) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, zero_pow hm1, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    have hs0 : max (s - c) 0 = 0 := max_eq_right (by linarith [mem_Iio.1 hs])
    have hm0 : m ≠ 0 := by omega
    simp [hs0, zero_pow hm0]
  · subst hc
    rw [sub_self, max_self, zero_pow hm1, mul_zero, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun s hs ↦ ?_) ?_
      · have hs0 : max (s - t) 0 = 0 := max_eq_right (by linarith [mem_Iic.1 hs])
        have hm0 : m ≠ 0 := by omega
        simp [hs0, zero_pow hm0]
      · have hm0 : m ≠ 0 := by omega
        simp [zero_pow hm0]
    · have hpow : HasDerivWithinAt (fun s : ℝ ↦ (s - t) ^ m)
          ((m : ℝ) * (t - t) ^ (m - 1)) (Ici t) t := by
        simpa using (((hasDerivAt_id t).sub_const t).fun_pow m).hasDerivWithinAt
      rw [sub_self, zero_pow hm1, mul_zero] at hpow
      exact hpow.congr (fun s hs ↦ by simp [max_eq_left (sub_nonneg.2 hs)]) (by simp)
  · have hmax : max (t - c) 0 = t - c := max_eq_left (by linarith)
    rw [hmax]
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - c) ^ m) ((m : ℝ) * (t - c) ^ (m - 1)) t := by
      simpa using ((hasDerivAt_id t).sub_const c).fun_pow m
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    simp [max_eq_left (by linarith [mem_Ioi.1 hs] : 0 ≤ s - c)]

/-- For every $\Delta \ge 0$ and $t \in \mathbb{R}$, `delayCos Δ` is differentiable at $t$ with
derivative `delayCosDeriv Δ t`. -/
theorem hasDerivAt_delayCos {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℝ) :
    HasDerivAt (delayCos Δ) (delayCosDeriv Δ t) t := by
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have hfun : delayCos 0 = fun s ↦ Real.cos (max s 0) := funext delayCos_zero_delay
    rw [hfun, delayCosDeriv_zero_delay]
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · rw [max_eq_right hlt.le, Real.sin_zero, neg_zero]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [max_eq_right (mem_Iio.1 hs).le]
    · rw [max_self, Real.sin_zero, neg_zero, ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · exact (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr
          (fun s hs ↦ by simp [max_eq_right hs]) (by simp)
      · have hcos : HasDerivWithinAt Real.cos 0 (Ici 0) 0 := by
          simpa using (Real.hasDerivAt_cos 0).hasDerivWithinAt
        exact hcos.congr (fun s hs ↦ by simp [max_eq_left hs]) (by simp)
    · rw [max_eq_left hgt.le]
      refine (Real.hasDerivAt_cos t).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [max_eq_left (mem_Ioi.1 hs).le]
  · obtain ⟨N, hN⟩ := exists_nat_gt ((t + 1) / Δ)
    have htN : t < (N : ℝ) * Δ := by
      have h1 : t + 1 < (N : ℝ) * Δ := (div_lt_iff₀ hΔpos).1 hN
      linarith
    rw [delayCosDeriv_eq_sum_range_of_le hΔpos.le htN.le]
    have hsum :
        HasDerivAt
          (fun s : ℝ ↦
            1 + ∑ k ∈ Finset.range N,
              ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
                (max (s - (k : ℝ) * Δ) 0) ^ (2 * (k + 1)))
          (∑ k ∈ Finset.range N,
            ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
              (max (t - (k : ℝ) * Δ) 0) ^ (2 * k + 1)) t := by
      have hterm :
          ∀ k ∈ Finset.range N,
            HasDerivAt
              (fun s : ℝ ↦
                ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
                  (max (s - (k : ℝ) * Δ) 0) ^ (2 * (k + 1)))
              (((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
                (max (t - (k : ℝ) * Δ) 0) ^ (2 * k + 1)) t := by
        intro k _
        have hd := (hasDerivAt_max_sub_zero_pow (c := (k : ℝ) * Δ) (t := t)
          (m := 2 * (k + 1)) (by omega)).const_mul
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ))
        convert hd using 1
        have hfact : (2 * (k + 1)).factorial = (2 * (k + 1)) * (2 * k + 1).factorial := by
          have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [h2, Nat.factorial_succ, ← h2]
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub, hfact]
        push_cast
        have hne : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
        field_simp [hne]
      exact (HasDerivAt.fun_sum hterm).const_add 1
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact delayCos_eq_sum_range_of_le hΔpos.le (mem_Iio.1 hs).le

/-- The autonomous delay cosine `delayCos Δ` is continuous on $\mathbb{R}$ for
$\Delta \ge 0$. -/
theorem continuous_delayCos {Δ : ℝ} (hΔ : 0 ≤ Δ) : Continuous (delayCos Δ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_delayCos hΔ t).continuousAt

/-- The derivative `delayCosDeriv Δ` is continuous on $\mathbb{R}$ for $\Delta \ge 0$. -/
theorem continuous_delayCosDeriv {Δ : ℝ} (hΔ : 0 ≤ Δ) : Continuous (delayCosDeriv Δ) := by
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have hfun : delayCosDeriv 0 = fun s ↦ -Real.sin (max s 0) := funext delayCosDeriv_zero_delay
    rw [hfun]
    fun_prop
  · refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((t + 1) / Δ)
    have htN : t < (N : ℝ) * Δ := by
      have h1 : t + 1 < (N : ℝ) * Δ := (div_lt_iff₀ hΔpos).1 hN
      linarith
    have hcont : Continuous fun s : ℝ ↦
        ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
            (max (s - (k : ℝ) * Δ) 0) ^ (2 * k + 1) := by
      fun_prop
    refine hcont.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact (delayCosDeriv_eq_sum_range_of_le hΔpos.le (mem_Iio.1 hs).le).symm

/-- For $\Delta \ge 0$ and $t \ge 0$, `delayCosDeriv Δ` has right-ray derivative
$-r_\Delta(t - \Delta)$ within $[0, +\infty)$ at $t$. -/
theorem hasDerivWithinAt_delayCosDeriv {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (delayCosDeriv Δ) (-delayCos Δ (t - Δ)) (Ici 0) t := by
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have hfun : delayCosDeriv 0 = fun s ↦ -Real.sin (max s 0) := funext delayCosDeriv_zero_delay
    rw [hfun, delayCos_zero_delay, sub_zero, max_eq_left ht]
    have hsin : HasDerivWithinAt (fun s : ℝ ↦ -Real.sin s) (-Real.cos t) (Ici 0) t :=
      (Real.hasDerivAt_sin t).neg.hasDerivWithinAt
    exact hsin.congr (fun s hs ↦ by simp [max_eq_left hs]) (by simp [max_eq_left ht])
  · obtain ⟨M, hM⟩ := exists_nat_gt ((t + 1) / Δ)
    let N := M + 1
    have htN : t < (N : ℝ) * Δ := by
      have h1 : t + 1 < (M : ℝ) * Δ := (div_lt_iff₀ hΔpos).1 hM
      have hMN : (M : ℝ) * Δ ≤ (N : ℝ) * Δ := by
        dsimp [N]
        push_cast
        linarith
      linarith
    have htM : t - Δ ≤ (M : ℝ) * Δ := by
      dsimp [N] at htN
      push_cast at htN
      linarith
    rw [delayCos_eq_sum_range_of_le hΔpos.le htM]
    have h0 : HasDerivWithinAt (fun s : ℝ ↦ -max s 0) (-1 : ℝ) (Ici 0) t := by
      have hid : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1 : ℝ) (Ici 0) t :=
        (hasDerivAt_id t).neg.hasDerivWithinAt
      exact hid.congr (fun s hs ↦ by simp [max_eq_left hs]) (by simp [max_eq_left ht])
    have htail :
        HasDerivWithinAt
          (fun s : ℝ ↦ ∑ j ∈ Finset.range M,
            ((-1 : ℝ) ^ (j + 2) / ((2 * (j + 1) + 1).factorial : ℝ)) *
              (max (s - ((j + 1 : ℕ) : ℝ) * Δ) 0) ^ (2 * (j + 1) + 1))
          (-(∑ j ∈ Finset.range M,
            ((-1 : ℝ) ^ (j + 1) / ((2 * (j + 1)).factorial : ℝ)) *
              (max (t - Δ - (j : ℝ) * Δ) 0) ^ (2 * (j + 1))))
          (Ici 0) t := by
      rw [← Finset.sum_neg_distrib]
      refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      have hd := ((hasDerivAt_max_sub_zero_pow (c := ((j + 1 : ℕ) : ℝ) * Δ) (t := t)
        (m := 2 * (j + 1) + 1) (by omega)).const_mul
          ((-1 : ℝ) ^ (j + 2) / ((2 * (j + 1) + 1).factorial : ℝ))).hasDerivWithinAt
            (s := Ici 0)
      convert hd using 1
      have hfact : (2 * (j + 1) + 1).factorial =
          (2 * (j + 1) + 1) * (2 * (j + 1)).factorial := Nat.factorial_succ _
      have hsub : t - ((j + 1 : ℕ) : ℝ) * Δ = t - Δ - (j : ℝ) * Δ := by
        push_cast
        ring
      rw [Nat.add_sub_cancel, hfact, hsub, pow_succ (-1 : ℝ) (j + 1)]
      push_cast
      have hne : (2 * ((j : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hcomb :
        HasDerivWithinAt
          (fun s : ℝ ↦ -max s 0 + ∑ j ∈ Finset.range M,
            ((-1 : ℝ) ^ (j + 2) / ((2 * (j + 1) + 1).factorial : ℝ)) *
              (max (s - ((j + 1 : ℕ) : ℝ) * Δ) 0) ^ (2 * (j + 1) + 1))
          (-(1 + ∑ j ∈ Finset.range M,
            ((-1 : ℝ) ^ (j + 1) / ((2 * (j + 1)).factorial : ℝ)) *
              (max (t - Δ - (j : ℝ) * Δ) 0) ^ (2 * (j + 1))))
          (Ici 0) t := by
      convert h0.fun_add htail using 1; ring
    refine hcomb.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_) ?_
    · filter_upwards [Iio_mem_nhds htN] with s hs
      rw [delayCosDeriv_eq_sum_range_of_le hΔpos.le (mem_Iio.1 hs).le]
      dsimp [N]; rw [Finset.sum_range_succ']; norm_num; ring
    · rw [delayCosDeriv_eq_sum_range_of_le hΔpos.le htN.le]
      dsimp [N]; rw [Finset.sum_range_succ']; norm_num; ring

/-- On $(0, +\infty)$, `delayCosDeriv Δ` is differentiable with derivative
$-r_\Delta(t - \Delta)$ for every $\Delta \ge 0$. -/
theorem hasDerivAt_delayCosDeriv_of_pos {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ∈ Ioi 0) :
    HasDerivAt (delayCosDeriv Δ) (-delayCos Δ (t - Δ)) t :=
  (hasDerivWithinAt_delayCosDeriv hΔ (mem_Ioi.1 ht).le).hasDerivAt (Ici_mem_nhds ht)

private lemma absolutelyContinuousOnInterval_max_sub_zero_pow (c : ℝ) (m : ℕ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (max (s - c) 0) ^ m) a b := by
  have hlip_base : LipschitzWith 1 (fun s : ℝ ↦ max (s - c) 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hd := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (x - c) (y - c)
    simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hd
  have hbase : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ max (s - c) 0) a b :=
    hlip_base.lipschitzOnWith.absolutelyContinuousOnInterval
  induction m with
  | zero =>
    have hc : LipschitzWith 0 (fun _ : ℝ ↦ (1 : ℝ)) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
    simpa [pow_zero] using hc.lipschitzOnWith.absolutelyContinuousOnInterval
  | succ m ih => simpa [pow_succ] using ih.fun_mul hbase

/-- For $\Delta \ge 0$, `delayCos Δ` is absolutely continuous on every compact interval
`[[a, b]]`. -/
theorem absolutelyContinuousOnInterval_delayCos {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (delayCos Δ) a b := by
  have hc1 : ContDiff ℝ 1 (delayCos Δ) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_delayCos hΔ t).differentiableAt, ?_⟩
    have hderiv : deriv (delayCos Δ) = delayCosDeriv Δ :=
      funext fun t ↦ (hasDerivAt_delayCos hΔ t).deriv
    rw [hderiv]; exact continuous_delayCosDeriv hΔ
  exact hc1.contDiffOn.absolutelyContinuousOnInterval

/-- For $\Delta \ge 0$, `delayCosDeriv Δ` is absolutely continuous on every compact interval
`[[a, b]]`. -/
theorem absolutelyContinuousOnInterval_delayCosDeriv {Δ : ℝ} (hΔ : 0 ≤ Δ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (delayCosDeriv Δ) a b := by
  rcases hΔ.eq_or_lt with rfl | hΔpos
  · have hlip : LipschitzWith 1 (delayCosDeriv 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [delayCosDeriv_zero_delay, delayCosDeriv_zero_delay, dist_neg_neg]
      have h1 := Real.lipschitzWith_sin.dist_le_mul (max x 0) (max y 0)
      have h2 := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul x y
      simp only [NNReal.coe_one, one_mul] at h1 h2 ⊢
      exact h1.trans h2
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  · obtain ⟨N, hN⟩ := exists_nat_gt (((a ⊔ b) + 1) / Δ)
    have hmaxN : a ⊔ b ≤ (N : ℝ) * Δ := by
      have h1 : (a ⊔ b) + 1 < (N : ℝ) * Δ := (div_lt_iff₀ hΔpos).1 hN
      linarith
    have hac_sum : ∀ M : ℕ, AbsolutelyContinuousOnInterval
        (fun s : ℝ ↦ ∑ k ∈ Finset.range M,
          ((-1 : ℝ) ^ (k + 1) / ((2 * k + 1).factorial : ℝ)) *
            (max (s - (k : ℝ) * Δ) 0) ^ (2 * k + 1)) a b := by
      intro M; induction M with
      | zero =>
        have hc : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) :=
          LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
        simpa using hc.lipschitzOnWith.absolutelyContinuousOnInterval
      | succ M ih =>
        simpa [Finset.sum_range_succ] using ih.fun_add <|
          (absolutelyContinuousOnInterval_max_sub_zero_pow ((M : ℝ) * Δ) (2 * M + 1) a b).const_mul
            ((-1 : ℝ) ^ (M + 1) / ((2 * M + 1).factorial : ℝ))
    exact (hac_sum N).congr fun s hs ↦
      (delayCosDeriv_eq_sum_range_of_le hΔpos.le (hs.2.trans hmaxN)).symm

/-! ### Properties of the first zero $\vartheta_\Delta$ -/

private lemma bddBelow_zeroSet (Δ : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ delayCos Δ t = 0} :=
  ⟨0, fun _ ht ↦ ht.1⟩

private lemma exists_zero_delayCos_Icc_pi_div_two {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ t ∈ Icc 0 (Real.pi / 2), delayCos Δ t = 0 := by
  have hle : ∃ t ∈ Icc 0 (Real.pi / 2), delayCos Δ t ≤ 0 := by
    by_contra! hpos
    have hpos_all : ∀ s : ℝ, s ≤ Real.pi / 2 → 0 < delayCos Δ s := by
      intro s hs
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [delayCos_of_nonpos hΔ hs0]
        exact zero_lt_one
      · exact hpos s ⟨hs0.le, hs⟩
    have hderiv_anti : AntitoneOn (delayCosDeriv Δ) (Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ -delayCos Δ (s - Δ))
        (convex_Icc 0 (Real.pi / 2)) (continuous_delayCosDeriv hΔ).continuousOn
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (hasDerivAt_delayCosDeriv_of_pos hΔ hs.1).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsΔ : s - Δ ≤ Real.pi / 2 := by linarith [hs.2]
        linarith [hpos_all (s - Δ) hsΔ]
    have hderiv_nonpos : ∀ s ∈ Icc 0 (Real.pi / 2), delayCosDeriv Δ s ≤ 0 := by
      intro s hs
      calc
        delayCosDeriv Δ s ≤ delayCosDeriv Δ 0 :=
          hderiv_anti ⟨le_rfl, by positivity⟩ hs hs.1
        _ = 0 := delayCosDeriv_zero hΔ
    have hcos_anti : AntitoneOn (delayCos Δ) (Iic (Real.pi / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := delayCosDeriv Δ)
        (convex_Iic (Real.pi / 2)) (continuous_delayCos hΔ).continuousOn
        (fun s _ ↦ (hasDerivAt_delayCos hΔ s).hasDerivWithinAt) (fun s hs ↦ ?_)
      rw [interior_Iic] at hs
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [delayCosDeriv_of_nonpos hΔ hs0]
      · exact hderiv_nonpos s ⟨hs0.le, hs.le⟩
    let W : ℝ → ℝ := fun s ↦ delayCosDeriv Δ s * Real.cos s + delayCos Δ s * Real.sin s
    have hW_cont : ContinuousOn W (Icc 0 (Real.pi / 2)) := by
      have hW_c : Continuous W :=
        ((continuous_delayCosDeriv hΔ).mul Real.continuous_cos).add
          ((continuous_delayCos hΔ).mul Real.continuous_sin)
      exact hW_c.continuousOn
    have hW_anti : AntitoneOn W (Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ (delayCos Δ s - delayCos Δ (s - Δ)) * Real.cos s)
        (convex_Icc 0 (Real.pi / 2)) hW_cont
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hd1 := (hasDerivAt_delayCosDeriv_of_pos hΔ hs.1).mul (Real.hasDerivAt_cos s)
        have hd2 := (hasDerivAt_delayCos hΔ s).mul (Real.hasDerivAt_sin s)
        have hd := hd1.add hd2
        have hring :
            -delayCos Δ (s - Δ) * Real.cos s + delayCosDeriv Δ s * -Real.sin s +
              (delayCosDeriv Δ s * Real.sin s + delayCos Δ s * Real.cos s) =
            (delayCos Δ s - delayCos Δ (s - Δ)) * Real.cos s := by ring
        rw [hring] at hd; exact hd.hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsub_le : delayCos Δ s - delayCos Δ (s - Δ) ≤ 0 := by
          have h1 : s - Δ ∈ Iic (Real.pi / 2) := by simp; linarith [hs.2]
          have h2 : s ∈ Iic (Real.pi / 2) := by simp [hs.2.le]
          linarith [hcos_anti h1 h2 (by linarith : s - Δ ≤ s)]
        have hcos_pos : 0 ≤ Real.cos s :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).le
        exact mul_nonpos_of_nonpos_of_nonneg hsub_le hcos_pos
    have hW_le : W (Real.pi / 2) ≤ W 0 :=
      hW_anti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    have hW0 : W 0 = 0 := by simp [W, delayCosDeriv_zero hΔ]
    have hWpi : W (Real.pi / 2) = delayCos Δ (Real.pi / 2) := by simp [W]
    exact not_lt_of_ge (by linarith : delayCos Δ (Real.pi / 2) ≤ 0)
      (hpos (Real.pi / 2) ⟨by positivity, le_rfl⟩)
  obtain ⟨t, ht, htle⟩ := hle
  have hmem : (0 : ℝ) ∈ Icc (delayCos Δ t) (delayCos Δ 0) :=
    ⟨htle, by rw [delayCos_zero hΔ]; exact zero_le_one⟩
  obtain ⟨t₀, ht₀, hzero⟩ := intermediate_value_Icc' ht.1 (continuous_delayCos hΔ).continuousOn hmem
  exact ⟨t₀, ⟨ht₀.1, ht₀.2.trans ht.2⟩, hzero⟩

private lemma delayFirstZero_mem_zeroSet {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    delayFirstZero Δ ∈ {t : ℝ | 0 ≤ t ∧ delayCos Δ t = 0} := by
  have hclosed : IsClosed {t : ℝ | 0 ≤ t ∧ delayCos Δ t = 0} :=
    isClosed_Ici.inter (isClosed_eq (continuous_delayCos hΔ) continuous_const)
  obtain ⟨t₀, ht₀, hz⟩ := exists_zero_delayCos_Icc_pi_div_two hΔ
  exact hclosed.csInf_mem ⟨t₀, ht₀.1, hz⟩ (bddBelow_zeroSet Δ)

/-- The first zero $\vartheta_\Delta$ is nonnegative for every $\Delta \ge 0$. -/
theorem delayFirstZero_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ delayFirstZero Δ :=
  (delayFirstZero_mem_zeroSet hΔ).1

/-- The autonomous delay cosine vanishes at its first zero $\vartheta_\Delta$. -/
theorem delayCos_delayFirstZero {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    delayCos Δ (delayFirstZero Δ) = 0 :=
  (delayFirstZero_mem_zeroSet hΔ).2

/-- Every nonnegative zero of `delayCos Δ` is at least `delayFirstZero Δ`. -/
theorem delayFirstZero_le_of_delayCos_eq_zero {Δ t : ℝ} (ht0 : 0 ≤ t) (ht : delayCos Δ t = 0) :
    delayFirstZero Δ ≤ t :=
  csInf_le (bddBelow_zeroSet Δ) ⟨ht0, ht⟩

/-- The first zero $\vartheta_\Delta$ satisfies $\vartheta_\Delta \le \pi / 2$ for every
$\Delta \ge 0$. -/
theorem delayFirstZero_le_pi_div_two {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    delayFirstZero Δ ≤ Real.pi / 2 := by
  obtain ⟨t₀, ht₀, hz⟩ := exists_zero_delayCos_Icc_pi_div_two hΔ
  exact (delayFirstZero_le_of_delayCos_eq_zero ht₀.1 hz).trans ht₀.2

/-- If `delayCos Δ` has no zero on $[0, b)$, then $b \le \vartheta_\Delta$. -/
theorem le_delayFirstZero_of_forall_ne_zero {Δ b : ℝ} (hΔ : 0 ≤ Δ)
    (hb : ∀ t ∈ Ico 0 b, delayCos Δ t ≠ 0) :
    b ≤ delayFirstZero Δ := by
  by_contra hlt
  exact hb (delayFirstZero Δ) ⟨delayFirstZero_nonneg hΔ, lt_of_not_ge hlt⟩
    (delayCos_delayFirstZero hΔ)

/-- For $\Delta \ge 0$ and every $t < \vartheta_\Delta$ (including $t \le 0$), the autonomous delay
cosine is strictly positive. -/
theorem delayCos_pos_of_lt_delayFirstZero {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : t < delayFirstZero Δ) :
    0 < delayCos Δ t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [delayCos_of_nonpos hΔ ht0]
    exact zero_lt_one
  · by_contra! hnonpos
    have hmem : (0 : ℝ) ∈ Icc (delayCos Δ t) (delayCos Δ 0) :=
      ⟨hnonpos, by rw [delayCos_zero hΔ]; exact zero_le_one⟩
    obtain ⟨s, hs, hzs⟩ :=
      intermediate_value_Icc' ht0.le (continuous_delayCos hΔ).continuousOn hmem
    have hle : delayFirstZero Δ ≤ s := delayFirstZero_le_of_delayCos_eq_zero hs.1 hzs
    linarith [hs.2]

/-- For $\Delta \ge 0$ and $t \le \vartheta_\Delta$, the autonomous delay cosine is nonnegative. -/
theorem delayCos_nonneg_of_le_delayFirstZero {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : t ≤ delayFirstZero Δ) :
    0 ≤ delayCos Δ t := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [delayCos_delayFirstZero hΔ]
  · exact (delayCos_pos_of_lt_delayFirstZero hΔ hlt).le

/-- For $\Delta \ge 0$, `delayCosDeriv Δ` is strictly negative on $(0, \vartheta_\Delta]$. -/
theorem delayCosDeriv_neg_of_Ioc_delayFirstZero {Δ t : ℝ} (hΔ : 0 ≤ Δ)
    (ht : t ∈ Ioc 0 (delayFirstZero Δ)) :
    delayCosDeriv Δ t < 0 := by
  have hstrict : StrictAntiOn (delayCosDeriv Δ) (Icc 0 (delayFirstZero Δ)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun s ↦ -delayCos Δ (s - Δ))
      (convex_Icc 0 (delayFirstZero Δ))
      (continuous_delayCosDeriv hΔ).continuousOn (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hasDerivAt_delayCosDeriv_of_pos hΔ hs.1).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hsΔ : s - Δ < delayFirstZero Δ := by linarith [hs.2]
      linarith [delayCos_pos_of_lt_delayFirstZero hΔ hsΔ]
  calc
    delayCosDeriv Δ t < delayCosDeriv Δ 0 :=
      hstrict ⟨le_rfl, delayFirstZero_nonneg hΔ⟩ ⟨ht.1.le, ht.2⟩ ht.1
    _ = 0 := delayCosDeriv_zero hΔ

/-- For $\Delta \ge 0$ and $t \le \vartheta_\Delta$, `delayCosDeriv Δ t` is nonpositive. -/
theorem delayCosDeriv_nonpos_of_le_delayFirstZero {Δ t : ℝ} (hΔ : 0 ≤ Δ)
    (ht : t ≤ delayFirstZero Δ) :
    delayCosDeriv Δ t ≤ 0 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [delayCosDeriv_of_nonpos hΔ ht0]
  · exact (delayCosDeriv_neg_of_Ioc_delayFirstZero hΔ ⟨ht0, ht⟩).le

/-- For $\Delta \ge 0$, `delayCos Δ` is strictly decreasing on $[0, \vartheta_\Delta]$. -/
theorem strictAntiOn_delayCos {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    StrictAntiOn (delayCos Δ) (Icc 0 (delayFirstZero Δ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := delayCosDeriv Δ)
    (convex_Icc 0 (delayFirstZero Δ)) (continuous_delayCos hΔ).continuousOn
    (fun s _ ↦ (hasDerivAt_delayCos hΔ s).hasDerivWithinAt) (fun s hs ↦ ?_)
  rw [interior_Icc] at hs
  exact delayCosDeriv_neg_of_Ioc_delayFirstZero hΔ ⟨hs.1, hs.2.le⟩

/-- The first zero $\vartheta_\Delta$ satisfies $\sqrt{2} \le \vartheta_\Delta$ for every
$\Delta \ge 0$. -/
theorem sqrt_two_le_delayFirstZero {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Real.sqrt 2 ≤ delayFirstZero Δ := by
  have hle_one : ∀ s : ℝ, s ≤ delayFirstZero Δ → delayCos Δ s ≤ 1 := by
    intro s hs
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [delayCos_of_nonpos hΔ hs0]
    · calc
        delayCos Δ s ≤ delayCos Δ 0 :=
          (strictAntiOn_delayCos hΔ).antitoneOn ⟨le_rfl, delayFirstZero_nonneg hΔ⟩
            ⟨hs0.le, hs⟩ hs0.le
        _ = 1 := delayCos_zero hΔ
  have hderiv_lb : ∀ t ∈ Icc 0 (delayFirstZero Δ), 0 ≤ delayCosDeriv Δ t + t := by
    have hmono : MonotoneOn (fun s ↦ delayCosDeriv Δ s + s) (Icc 0 (delayFirstZero Δ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ -delayCos Δ (s - Δ) + 1)
        (convex_Icc 0 (delayFirstZero Δ))
        ((continuous_delayCosDeriv hΔ).add continuous_id).continuousOn
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact ((hasDerivAt_delayCosDeriv_of_pos hΔ hs.1).add (hasDerivAt_id s)).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsΔ : s - Δ ≤ delayFirstZero Δ := by linarith [hs.2]
        linarith [hle_one (s - Δ) hsΔ]
    intro t ht
    have h0 := hmono ⟨le_rfl, delayFirstZero_nonneg hΔ⟩ ht ht.1
    simpa [delayCosDeriv_zero hΔ] using h0
  have hcos_lb : ∀ t ∈ Icc 0 (delayFirstZero Δ), 1 - t ^ 2 / 2 ≤ delayCos Δ t := by
    have hmono : MonotoneOn (fun s ↦ delayCos Δ s - (1 - s ^ 2 / 2))
        (Icc 0 (delayFirstZero Δ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ delayCosDeriv Δ s + s)
        (convex_Icc 0 (delayFirstZero Δ))
        ((continuous_delayCos hΔ).sub (by fun_prop)).continuousOn
        (fun s _ ↦ ?_) (fun s hs ↦ ?_)
      · have hquad : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-s) s := by
          convert (((hasDerivAt_id s).fun_pow 2).div_const 2).const_sub 1 using 1
          · rfl
          · norm_num
        have hd := (hasDerivAt_delayCos hΔ s).fun_sub hquad
        rw [sub_neg_eq_add] at hd; exact hd.hasDerivWithinAt
      · rw [interior_Icc] at hs; exact hderiv_lb s ⟨hs.1.le, hs.2.le⟩
    intro t ht
    have h0 := hmono ⟨le_rfl, delayFirstZero_nonneg hΔ⟩ ht ht.1
    have hz : delayCos Δ 0 - (1 - (0 : ℝ) ^ 2 / 2) = 0 := by norm_num [delayCos_zero hΔ]
    linarith
  have htheta := hcos_lb (delayFirstZero Δ) ⟨delayFirstZero_nonneg hΔ, le_rfl⟩
  rw [delayCos_delayFirstZero hΔ] at htheta
  exact Real.sqrt_le_iff.2 ⟨delayFirstZero_nonneg hΔ, by linarith⟩

/-- At $\Delta = 0$, the first zero $\vartheta_0$ equals $\pi / 2$. -/
@[simp, grind =]
theorem delayFirstZero_zero : delayFirstZero 0 = Real.pi / 2 := by
  refine le_antisymm (delayFirstZero_le_pi_div_two le_rfl) ?_
  by_contra hlt
  have hlt' : delayFirstZero 0 < Real.pi / 2 := lt_of_not_ge hlt
  have h0 : 0 ≤ delayFirstZero 0 := delayFirstZero_nonneg le_rfl
  have hcos0 : Real.cos (delayFirstZero 0) = 0 := by
    have hz := delayCos_delayFirstZero (Δ := 0) le_rfl
    rwa [delayCos_zero_delay_of_nonneg h0] at hz
  have hpos : 0 < Real.cos (delayFirstZero 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt'⟩
  linarith

/-- For $\Delta \ge \sqrt{2}$, the first zero $\vartheta_\Delta$ equals $\sqrt{2}$. -/
theorem delayFirstZero_eq_sqrt_two_of_le {Δ : ℝ} (hΔ : Real.sqrt 2 ≤ Δ) :
    delayFirstZero Δ = Real.sqrt 2 := by
  have hΔ0 : 0 ≤ Δ := (Real.sqrt_nonneg 2).trans hΔ
  refine le_antisymm ?_ (sqrt_two_le_delayFirstZero hΔ0)
  refine delayFirstZero_le_of_delayCos_eq_zero (Real.sqrt_nonneg 2) ?_
  rw [delayCos_of_le_delay (Real.sqrt_nonneg 2) hΔ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ### Uniform convergence and continuity of $\Delta \mapsto \vartheta_\Delta$ -/

private lemma abs_pow_sub_pow_le {u v R : ℝ} (m : ℕ) (hu0 : 0 ≤ u) (huR : u ≤ R) (hv0 : 0 ≤ v)
    (hvR : v ≤ R) :
    |u ^ m - v ^ m| ≤ (m : ℝ) * R ^ (m - 1) * |u - v| := by
  have hR0 : 0 ≤ R := hu0.trans huR
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hdecomp : u ^ (m + 2) - v ^ (m + 2) =
          u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1) := by
        ring
      rw [hdecomp]
      calc
        |u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1)|
            ≤ |u * (u ^ (m + 1) - v ^ (m + 1))| + |(u - v) * v ^ (m + 1)| :=
          abs_add_le _ _
        _ = u * |u ^ (m + 1) - v ^ (m + 1)| + |u - v| * v ^ (m + 1) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (pow_nonneg hv0 _)]
        _ ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * |u - v|) + |u - v| * R ^ (m + 1) := by
          gcongr
          exact ih
        _ = ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * |u - v| := by
          push_cast
          ring

private lemma abs_max_sub_zero_diff_le (t Δ Δ₀ : ℝ) (k : ℕ) :
    |max (t - (k : ℝ) * Δ) 0 - max (t - (k : ℝ) * Δ₀) 0| ≤ (k : ℝ) * |Δ - Δ₀| := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ max x 0) := LipschitzWith.id.max_const 0
  have hd := hlip.dist_le_mul (t - (k : ℝ) * Δ) (t - (k : ℝ) * Δ₀)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
  calc
    |max (t - (k : ℝ) * Δ) 0 - max (t - (k : ℝ) * Δ₀) 0|
        ≤ |(t - (k : ℝ) * Δ) - (t - (k : ℝ) * Δ₀)| := hd
    _ = |-(k : ℝ) * (Δ - Δ₀)| := by ring_nf
    _ = (k : ℝ) * |Δ - Δ₀| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

/-- For $\Delta_0 \ge 0$ and $R \ge 0$, `delayCos Δ` converges uniformly to
`delayCos Δ₀` on $[0, R]$ as $\Delta \to \Delta_0$ within $[0, +\infty)$. -/
theorem tendstoUniformlyOn_delayCos_Icc {Δ₀ R : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hR : 0 ≤ R) :
    TendstoUniformlyOn delayCos (delayCos Δ₀) (𝓝[Ici 0] Δ₀) (Icc 0 R) := by
  let g : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) *
      (max (p.2 - (k : ℝ) * p.1) 0) ^ (2 * (k + 1))
  let M : ℕ → ℝ := fun k ↦ R ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)
  have hM_sum : Summable M :=
    (summable_nat_add_iff 1).2 (Real.hasSum_cosh R).summable
  have hg_le : ∀ k : ℕ, ∀ p ∈ Ici (0 : ℝ) ×ˢ Icc 0 R, ‖g k p‖ ≤ M k := by
    intro k p hp
    rcases hp with ⟨hp1, hp2⟩
    have hmax0 : 0 ≤ max (p.2 - (k : ℝ) * p.1) 0 := le_max_right _ _
    have hmaxR : max (p.2 - (k : ℝ) * p.1) 0 ≤ R := by
      refine max_le ?_ hR
      have hk0 : 0 ≤ (k : ℝ) * p.1 := mul_nonneg (Nat.cast_nonneg k) hp1
      linarith [hp2.2]
    dsimp [g, M]
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hmax0 _), one_div_mul_eq_div]
    gcongr
  have htail := tendstoUniformlyOn_tsum_nat hM_sum hg_le
  rw [Metric.tendstoUniformlyOn_iff] at htail ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail (ε / 3) (by positivity))
  let C : ℝ := ∑ k ∈ Finset.range N,
    ((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * k + 1) * (k : ℝ) / ((2 * (k + 1)).factorial : ℝ)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ by positivity
  have hnhds : Ioo (Δ₀ - (ε / 3) / (C + 1)) (Δ₀ + (ε / 3) / (C + 1)) ∈ 𝓝 Δ₀ :=
    Ioo_mem_nhds (by linarith [div_pos (by positivity : 0 < ε / 3) (by positivity : 0 < C + 1)])
      (by linarith [div_pos (by positivity : 0 < ε / 3) (by positivity : 0 < C + 1)])
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with Δ hΔ_near hΔ_nonneg t ht
  have hΔ_dist : |Δ - Δ₀| < (ε / 3) / (C + 1) :=
    abs_lt.2 ⟨by linarith [hΔ_near.1], by linarith [hΔ_near.2]⟩
  have htail_Δ := hN N le_rfl (Δ, t) ⟨hΔ_nonneg, ht⟩
  have htail_Δ₀ := hN N le_rfl (Δ₀, t) ⟨hΔ₀, ht⟩
  have hfin : |∑ k ∈ Finset.range N, g k (Δ, t) - ∑ k ∈ Finset.range N, g k (Δ₀, t)| < ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range N, (g k (Δ, t) - g k (Δ₀, t))|
          ≤ ∑ k ∈ Finset.range N, |g k (Δ, t) - g k (Δ₀, t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * k + 1) * (k : ℝ) /
            ((2 * (k + 1)).factorial : ℝ)) * |Δ - Δ₀| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have huR : max (t - (k : ℝ) * Δ) 0 ≤ R :=
          max_le (by linarith [ht.2, mul_nonneg (Nat.cast_nonneg k) hΔ_nonneg]) hR
        have hvR : max (t - (k : ℝ) * Δ₀) 0 ≤ R :=
          max_le (by linarith [ht.2, mul_nonneg (Nat.cast_nonneg k) hΔ₀]) hR
        have hpow := abs_pow_sub_pow_le (2 * (k + 1)) (le_max_right _ _) huR (le_max_right _ _) hvR
        have hmax := abs_max_sub_zero_diff_le t Δ Δ₀ k
        have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub] at hpow; dsimp [g]
        rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (Nat.cast_nonneg _), one_div_mul_eq_div]
        have hprod := hpow.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        calc
          |max (t - (k : ℝ) * Δ) 0 ^ (2 * (k + 1)) -
              max (t - (k : ℝ) * Δ₀) 0 ^ (2 * (k + 1))| / ((2 * (k + 1)).factorial : ℝ)
              ≤ (((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * k + 1) * ((k : ℝ) * |Δ - Δ₀|)) /
                  ((2 * (k + 1)).factorial : ℝ) := by gcongr
          _ = (((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * k + 1) * (k : ℝ) /
                ((2 * (k + 1)).factorial : ℝ)) * |Δ - Δ₀| := by ring
      _ = C * |Δ - Δ₀| := by rw [← Finset.sum_mul]
      _ ≤ C * ((ε / 3) / (C + 1)) := by gcongr
      _ < (C + 1) * ((ε / 3) / (C + 1)) := by gcongr; linarith
      _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
  rw [Real.dist_eq] at htail_Δ htail_Δ₀ ⊢
  have hfin' : |∑ k ∈ Finset.range N, g k (Δ₀, t) - ∑ k ∈ Finset.range N, g k (Δ, t)| < ε / 3 := by
    rwa [abs_sub_comm]
  have htail_Δ' : |(∑ k ∈ Finset.range N, g k (Δ, t)) - ∑' k, g k (Δ, t)| < ε / 3 := by
    rwa [abs_sub_comm]
  have h1 : delayCos Δ₀ t - delayCos Δ t =
      ((∑' k, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ₀, t)) +
        ((∑ k ∈ Finset.range N, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ, t)) +
        ((∑ k ∈ Finset.range N, g k (Δ, t)) - ∑' k, g k (Δ, t)) := by
    dsimp [delayCos, g]; ring
  rw [h1]
  calc
    |((∑' k, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ₀, t)) +
        ((∑ k ∈ Finset.range N, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ, t)) +
        ((∑ k ∈ Finset.range N, g k (Δ, t)) - ∑' k, g k (Δ, t))|
        ≤ |(∑' k, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ₀, t)| +
            |(∑ k ∈ Finset.range N, g k (Δ₀, t)) - ∑ k ∈ Finset.range N, g k (Δ, t)| +
            |(∑ k ∈ Finset.range N, g k (Δ, t)) - ∑' k, g k (Δ, t)| := by
      refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add htail_Δ₀ hfin') htail_Δ'
    _ = ε := by ring

/-- As $\Delta \to 0^+$, `delayCos Δ` converges uniformly to `Real.cos` on $[0, \pi / 2]$. -/
theorem tendstoUniformlyOn_delayCos_cos :
    TendstoUniformlyOn delayCos Real.cos (𝓝[Ioi 0] 0) (Icc 0 (Real.pi / 2)) := by
  have h0 := tendstoUniformlyOn_delayCos_Icc (Δ₀ := 0) (R := Real.pi / 2) le_rfl (by positivity)
  have hmono : TendstoUniformlyOn delayCos (delayCos 0) (𝓝[Ioi 0] 0) (Icc 0 (Real.pi / 2)) :=
    fun u hu ↦ (h0 u hu).filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact hmono.congr_right fun t ht ↦ delayCos_zero_delay_of_nonneg ht.1

/-- For $\Delta_0 \ge 0$, `delayCos Δ` converges uniformly to `delayCos Δ₀` on $[0, 2]$ as
$\Delta \to \Delta_0$ within $[0, +\infty)$. -/
theorem tendstoUniformlyOn_delayCos {Δ₀ : ℝ} (hΔ₀ : 0 ≤ Δ₀) :
    TendstoUniformlyOn delayCos (delayCos Δ₀) (𝓝[Ici 0] Δ₀) (Icc 0 2) :=
  tendstoUniformlyOn_delayCos_Icc hΔ₀ (by norm_num)

/-- The first zero $\Delta \mapsto \vartheta_\Delta$ is continuous on $[0, +\infty)$. -/
theorem continuousOn_delayFirstZero : ContinuousOn delayFirstZero (Ici 0) := by
  intro Δ₀ hΔ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set θ₀ := delayFirstZero Δ₀
  have hθ₀_pos : 0 < θ₀ :=
    lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) (sqrt_two_le_delayFirstZero hΔ₀)
  have hθ₀_lt2 : θ₀ < 2 :=
    (delayFirstZero_le_pi_div_two hΔ₀).trans_lt (by linarith [Real.pi_lt_four])
  let δ₁ := min (ε / 2) (θ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  let t₁ := θ₀ - δ₁
  have ht₁_nonneg : 0 ≤ t₁ := by dsimp [t₁, δ₁]; linarith [min_le_right (ε / 2) (θ₀ / 2)]
  have ht₁_lt : t₁ < θ₀ := sub_lt_self θ₀ hδ₁_pos
  have ht₁_gt : θ₀ - ε < t₁ := by dsimp [t₁, δ₁]; linarith [min_le_left (ε / 2) (θ₀ / 2)]
  have hm₁_pos : 0 < delayCos Δ₀ t₁ := delayCos_pos_of_lt_delayFirstZero hΔ₀ ht₁_lt
  have hderiv_neg : delayCosDeriv Δ₀ θ₀ < 0 :=
    delayCosDeriv_neg_of_Ioc_delayFirstZero hΔ₀ ⟨hθ₀_pos, le_rfl⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1
    (continuous_delayCosDeriv hΔ₀).continuousAt (-delayCosDeriv Δ₀ θ₀) (by linarith)
  let δ₂ := min (r / 2) (min ((2 - θ₀) / 2) (ε / 2))
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  let t₂ := θ₀ + δ₂
  have ht₂_gt : θ₀ < t₂ := lt_add_of_pos_right θ₀ hδ₂_pos
  have ht₂_lt2 : t₂ < 2 := by
    have hle : δ₂ ≤ (2 - θ₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [t₂]; linarith
  have ht₂_lt_eps : t₂ < θ₀ + ε := by
    have hle : δ₂ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [t₂]; linarith
  have hanti₂ : StrictAntiOn (delayCos Δ₀) (Icc θ₀ t₂) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := delayCosDeriv Δ₀)
      (convex_Icc θ₀ t₂) (continuous_delayCos hΔ₀).continuousOn
      (fun s _ ↦ (hasDerivAt_delayCos hΔ₀ s).hasDerivWithinAt) (fun s hs ↦ ?_)
    rw [interior_Icc] at hs
    have hdist : dist s θ₀ < r := by
      have hle : δ₂ ≤ r / 2 := min_le_left _ _
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      dsimp [t₂] at hs; linarith [hs.2]
    have hnear := hr hdist; rw [Real.dist_eq] at hnear
    linarith [(abs_lt.1 hnear).2]
  have ht₂_neg : delayCos Δ₀ t₂ < 0 := by
    calc
      delayCos Δ₀ t₂ < delayCos Δ₀ θ₀ := hanti₂ ⟨le_rfl, ht₂_gt.le⟩ ⟨ht₂_gt.le, le_rfl⟩ ht₂_gt
      _ = 0 := delayCos_delayFirstZero hΔ₀
  let η := min (delayCos Δ₀ t₁ / 2) (-delayCos Δ₀ t₂ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
  have hunif := (Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_delayCos hΔ₀)) η hη_pos
  filter_upwards [hunif, self_mem_nhdsWithin] with Δ hΔ_unif hΔ_nonneg
  have hlb : t₁ ≤ delayFirstZero Δ := by
    refine le_delayFirstZero_of_forall_ne_zero hΔ_nonneg fun s hs ↦ ?_
    have hs_mem2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.le.trans (ht₁_lt.le.trans hθ₀_lt2.le)⟩
    have hs_ge : delayCos Δ₀ t₁ ≤ delayCos Δ₀ s :=
      (strictAntiOn_delayCos hΔ₀).antitoneOn ⟨hs.1, hs.2.le.trans ht₁_lt.le⟩
        ⟨ht₁_nonneg, ht₁_lt.le⟩ hs.2.le
    have hdist : |delayCos Δ₀ s - delayCos Δ s| < η := by
      simpa [Real.dist_eq] using hΔ_unif s hs_mem2
    have hη1 : η ≤ delayCos Δ₀ t₁ / 2 := min_le_left _ _
    have hs_pos : 0 < delayCos Δ s := by linarith [(abs_lt.1 hdist).2]
    exact hs_pos.ne'
  have hub : delayFirstZero Δ ≤ t₂ := by
    have ht₂_mem2 : t₂ ∈ Icc (0 : ℝ) 2 := ⟨by linarith, ht₂_lt2.le⟩
    have hdist : |delayCos Δ₀ t₂ - delayCos Δ t₂| < η := by
      simpa [Real.dist_eq] using hΔ_unif t₂ ht₂_mem2
    have hη2 : η ≤ -delayCos Δ₀ t₂ / 2 := min_le_right _ _
    have ht₂_Δ_neg : delayCos Δ t₂ ≤ 0 := by linarith [(abs_lt.1 hdist).1]
    have hmem : (0 : ℝ) ∈ Icc (delayCos Δ t₂) (delayCos Δ 0) :=
      ⟨ht₂_Δ_neg, by rw [delayCos_zero hΔ_nonneg]; exact zero_le_one⟩
    obtain ⟨z, hz, hzz⟩ := intermediate_value_Icc' ht₂_mem2.1
      (continuous_delayCos hΔ_nonneg).continuousOn hmem
    exact (delayFirstZero_le_of_delayCos_eq_zero hz.1 hzz).trans hz.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2306_13228
