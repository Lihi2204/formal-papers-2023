module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, "The $m$th-order Eulerian
   Numbers", arXiv:2312.17153 (v1), https://arxiv.org/abs/2312.17153v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_17153.EulerianNumbers
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# $m$th-Order Eulerian Fractions, Differential Recurrences, and Improper Integrals

This module formalizes Section 3 of Tian-Xiao He, *The $m$th-order Eulerian Numbers*
(`arXiv:2312.17153v1`), under standard Lean axioms:

1. **$m$th-order Eulerian fractions**: `eulerianFraction m n t` defines
   $F_{m; n}(t) = S_{m; n}(t) / (1 - t)^{m(n - 1) + 2}$ and `altEulerianFraction m n t` defines
   $\widehat{F}_{m; n}(t) = t S_{m; n}(t) / (1 - t)^{m n + 1}$, together with boundary values,
   first-order ($m = 1$) reductions, and continuity away from $t = 1$.
2. **Differential recurrences**: `altEulerianFraction_eq_mul` establishes
   $\widehat{F}_{m; n}(t) = \frac{t}{(1 - t)^{m - 1}} F_{m; n}(t)$ for $1 \le m$; away from
   $t = 1$, `deriv_mul_eulerianFraction` proves
   $\frac{d}{dt}\!\left(\frac{t}{(1 - t)^{m - 1}} F_{m; n}(t)\right) = F_{m; n + 1}(t)$ and
   `mul_deriv_altEulerianFraction` proves
   $t \frac{d}{dt} \widehat{F}_{m; n}(t) = (1 - t)^{m - 1} \widehat{F}_{m; n + 1}(t)$, alongside
   specializations to $m = 1$ and $m = 2$ (O'Sullivan and Gessel--Stanley recurrences).
3. **Improper Beta-type integrals on $(-\infty, 0)$**: we prove Lebesgue integrability and exact
   values for $\int_{-\infty}^0 t^p (1 - t)^{-(p + q + 2)}\, dt$ via integration by parts on
   $(-\infty, 0]$, deduce the sharp repaired integral identities for $F_{m; n}$ and
   $\widehat{F}_{m; n}$ under the exact convergence condition $(m - 1)(n - 1) + b + 2 \ge 0$ (and
   the weight-adjusted general-$m$ form under $m n - n + b + 1 \ge 0$), and provide compiling
   counterexamples to the unadjusted general-$m$ statement and the $n + a + b \ge 0$ threshold.

## Main declarations

* `Papers.arxiv_2312_17153.eulerianFraction`,
  `Papers.arxiv_2312_17153.altEulerianFraction`: $m$th-order Eulerian fraction $F_{m; n}(t)$
  and its alternative form $\widehat{F}_{m; n}(t)$.
* `Papers.arxiv_2312_17153.altEulerianFraction_eq_mul`,
  `Papers.arxiv_2312_17153.deriv_mul_eulerianFraction`,
  `Papers.arxiv_2312_17153.mul_deriv_altEulerianFraction`: algebraic link and differential
  recurrences for $F_{m; n}$ and $\widehat{F}_{m; n}$.
* `Papers.arxiv_2312_17153.integrableOn_pow_mul_one_sub_zpow_Iio`,
  `Papers.arxiv_2312_17153.integral_pow_mul_one_sub_zpow_Iio`: improper Beta-type integral on
  $(-\infty, 0)$.
* `Papers.arxiv_2312_17153.integrableOn_eulerianFraction_Iio`,
  `Papers.arxiv_2312_17153.integral_eulerianFraction_Iio`,
  `Papers.arxiv_2312_17153.integrableOn_altEulerianFraction_Iio`,
  `Papers.arxiv_2312_17153.integral_altEulerianFraction_Iio`: sharp repaired improper integral
  identities for $F_{m; n}$ and $\widehat{F}_{m; n}$, with $m = 2$ and weight-adjusted
  corollaries.
* `Papers.arxiv_2312_17153.eulerianFraction_integral_counterexample_m1`,
  `Papers.arxiv_2312_17153.eulerianFraction_integral_counterexample_m3`,
  `Papers.arxiv_2312_17153.not_integrableOn_eulerianFraction_m2_counterexample`: counterexamples
  to the unadjusted $m \ne 2$ formula and the $n + a + b \ge 0$ integrability threshold.

## Source correspondence

- `main.tex` (`arXiv:2312.17153v1`, Section 3):
  - `\label{def:3.1}`, `\label{3.1-2}` (`main.tex:383-401`): `eulerianFraction`,
    `altEulerianFraction`, `eulerianFraction_one_left`, `altEulerianFraction_one_left`.
  - `\label{thm:3.2}`, `\label{3.2-3}` (`main.tex:407-457`):
    `differentiableAt_eulerianFraction`, `differentiableAt_altEulerianFraction`,
    `altEulerianFraction_eq_mul`, `deriv_mul_eulerianFraction`, `mul_deriv_altEulerianFraction`,
    and specializations at $m = 1$ and $m = 2$.
  - `\label{pro:3.3}`, `\label{3.3-2}` (`main.tex:459-492`):
    `integrableOn_eulerianFraction_Iio`, `integral_eulerianFraction_Iio`,
    `integrableOn_altEulerianFraction_Iio`, `integral_altEulerianFraction_Iio`,
    `integral_eulerianFraction_two_Iio`, `integral_altEulerianFraction_two_Iio`,
    `integral_eulerianFraction_weightAdjusted_Iio`,
    `integral_altEulerianFraction_weightAdjusted_Iio`, and counterexamples.

## Formalization Notes

- In `main.tex:420, 455` (`arXiv:2312.17153v1`), the operator $t \frac{d}{dt}$ is misprinted as
  $t \frac{t}{dt}$; moreover, in `main.tex:455`, the $m = 2$ specialization omits the factor
  $(1 - t)^{2 - 1} = 1 - t$ on the right-hand side (`mul_deriv_altEulerianFraction_two_left_ne`).
- In `main.tex:460-489` (`arXiv:2312.17153v1`), the proof step `main.tex:477` replaces the
  defining denominator exponent $m(n - 1) + 2$ of $F_{m; n}(t)$ with $m n$, producing an inaccurate
  right-hand side whenever $m \ne 2$ (`eulerianFraction_integral_counterexample_m1`,
  `eulerianFraction_integral_counterexample_m3`). In addition, the stated condition
  $n + a + b \ge 0$ does not guarantee integrability on $(-\infty, 0)$, even for $m = 2$
  (`not_integrableOn_eulerianFraction_m2_counterexample`); the sharp threshold is
  $(m - 1)(n - 1) + b + 2 \ge 0$.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2312_17153

/-! ### $m$th-order Eulerian fractions and elementary identities -/

/-- The $m$th-order Eulerian fraction
$F_{m; n}(t) = S_{m; n}(t) / (1 - t)^{m(n - 1) + 2}$. -/
noncomputable def eulerianFraction (m n : ℕ) (t : ℝ) : ℝ :=
  (higherEulerianPoly ℝ m n).eval t / (1 - t) ^ (m * (n - 1) + 2)

/-- The alternative $m$th-order Eulerian fraction
$\widehat{F}_{m; n}(t) = t S_{m; n}(t) / (1 - t)^{m n + 1}$. -/
noncomputable def altEulerianFraction (m n : ℕ) (t : ℝ) : ℝ :=
  t * (higherEulerianPoly ℝ m n).eval t / (1 - t) ^ (m * n + 1)

/-- Definitional unfolding of `eulerianFraction`. -/
theorem eulerianFraction_def (m n : ℕ) (t : ℝ) :
    eulerianFraction m n t = (higherEulerianPoly ℝ m n).eval t / (1 - t) ^ (m * (n - 1) + 2) :=
  rfl

/-- Definitional unfolding of `altEulerianFraction`. -/
theorem altEulerianFraction_def (m n : ℕ) (t : ℝ) :
    altEulerianFraction m n t = t * (higherEulerianPoly ℝ m n).eval t / (1 - t) ^ (m * n + 1) :=
  rfl

/-- At $n = 0$, the Eulerian fraction vanishes identically. -/
@[simp, grind =] theorem eulerianFraction_zero_right (m : ℕ) (t : ℝ) :
    eulerianFraction m 0 t = 0 := by
  simp [eulerianFraction]

/-- At $n = 0$, the alternative Eulerian fraction vanishes identically. -/
@[simp, grind =] theorem altEulerianFraction_zero_right (m : ℕ) (t : ℝ) :
    altEulerianFraction m 0 t = 0 := by
  simp [altEulerianFraction]

/-- At $t = 0$ and $1 \le n$, the Eulerian fraction evaluates to $1$. -/
@[simp] theorem eulerianFraction_zero (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    eulerianFraction m n 0 = 1 := by
  rw [eulerianFraction_def, sub_zero, one_pow, div_one, eval_higherEulerianPoly]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp

/-- At $t = 0$, the alternative Eulerian fraction vanishes. -/
@[simp, grind =] theorem altEulerianFraction_zero (m n : ℕ) : altEulerianFraction m n 0 = 0 := by
  simp [altEulerianFraction]

/-- Specialization of `eulerianFraction` at $n = 1$: $F_{m; 1}(t) = (1 - t)^{-2}$. -/
theorem eulerianFraction_one_right (m : ℕ) (t : ℝ) : eulerianFraction m 1 t = 1 / (1 - t) ^ 2 := by
  simp [eulerianFraction]

/-- Specialization of `altEulerianFraction` at $n = 1$:
$\widehat{F}_{m; 1}(t) = t / (1 - t)^{m + 1}$. -/
theorem altEulerianFraction_one_right (m : ℕ) (t : ℝ) :
    altEulerianFraction m 1 t = t / (1 - t) ^ (m + 1) := by
  simp [altEulerianFraction]

/-- Specialization of `eulerianFraction` at $n = 2$ for $1 \le m$:
$F_{m; 2}(t) = (1 + m t) / (1 - t)^{m + 2}$. -/
theorem eulerianFraction_two_right {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    eulerianFraction m 2 t = (1 + (m : ℝ) * t) / (1 - t) ^ (m + 2) := by
  rw [eulerianFraction_def, eval_higherEulerianPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp [higherEulerian_two_one hm, mul_one]

/-- Specialization of `altEulerianFraction` at $n = 2$ for $1 \le m$:
$\widehat{F}_{m; 2}(t) = t (1 + m t) / (1 - t)^{2 m + 1}$. -/
theorem altEulerianFraction_two_right {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    altEulerianFraction m 2 t = t * (1 + (m : ℝ) * t) / (1 - t) ^ (2 * m + 1) := by
  rw [altEulerianFraction_def, eval_higherEulerianPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp [higherEulerian_two_one hm, mul_one, mul_comm m 2]

/-- Classical first-order Eulerian fraction ($m = 1$, $1 \le n$):
$F_{1; n}(t) = S_{1; n}(t) / (1 - t)^{n + 1}$. -/
theorem eulerianFraction_one_left {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    eulerianFraction 1 n t = (higherEulerianPoly ℝ 1 n).eval t / (1 - t) ^ (n + 1) := by
  rw [eulerianFraction_def, one_mul, show n - 1 + 2 = n + 1 by omega]

/-- Classical alternative first-order Eulerian fraction ($m = 1$):
$\widehat{F}_{1; n}(t) = t S_{1; n}(t) / (1 - t)^{n + 1}$. -/
theorem altEulerianFraction_one_left (n : ℕ) (t : ℝ) :
    altEulerianFraction 1 n t = t * (higherEulerianPoly ℝ 1 n).eval t / (1 - t) ^ (n + 1) := by
  rw [altEulerianFraction_def, one_mul]

/-- Bridge from `eulerianFraction 1 n t` to `Polynomial.hirzebruchEulerianPoly ℝ n`. -/
theorem eulerianFraction_one_left_eq_hirzebruch {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    eulerianFraction 1 n t =
      (Polynomial.hirzebruchEulerianPoly ℝ n).eval t / (1 - t) ^ (n + 1) := by
  rw [eulerianFraction_one_left hn, higherEulerianPoly_one_eq_hirzebruchEulerianPoly]

/-- Bridge from `altEulerianFraction 1 n t` to `Polynomial.hirzebruchEulerianPoly ℝ n`. -/
theorem altEulerianFraction_one_left_eq_hirzebruch (n : ℕ) (t : ℝ) :
    altEulerianFraction 1 n t =
      t * (Polynomial.hirzebruchEulerianPoly ℝ n).eval t / (1 - t) ^ (n + 1) := by
  rw [altEulerianFraction_one_left, higherEulerianPoly_one_eq_hirzebruchEulerianPoly]

private lemma hasDerivAt_higherEulerianPoly (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (higherEulerianPoly ℝ m n).eval x)
      ((Polynomial.derivative (higherEulerianPoly ℝ m n)).eval t) t :=
  (higherEulerianPoly ℝ m n).hasDerivAt t

private lemma continuous_higherEulerianPoly (m n : ℕ) :
    Continuous (fun t : ℝ ↦ (higherEulerianPoly ℝ m n).eval t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_higherEulerianPoly m n t).continuousAt

/-- Continuity of `eulerianFraction m n` away from $t = 1$. -/
theorem continuousOn_eulerianFraction (m n : ℕ) :
    ContinuousOn (eulerianFraction m n) {t : ℝ | t ≠ 1} := by
  refine ContinuousOn.div (continuous_higherEulerianPoly m n).continuousOn ?_
    (fun t ht ↦ pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht)))
  exact ((continuous_const.sub continuous_id).pow _).continuousOn

/-- Continuity of `altEulerianFraction m n` away from $t = 1$. -/
theorem continuousOn_altEulerianFraction (m n : ℕ) :
    ContinuousOn (altEulerianFraction m n) {t : ℝ | t ≠ 1} := by
  refine ContinuousOn.div (continuous_id.mul (continuous_higherEulerianPoly m n)).continuousOn ?_
    (fun t ht ↦ pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht)))
  exact ((continuous_const.sub continuous_id).pow _).continuousOn

/-! ### Algebraic relation and differential recurrences -/

private lemma hasDerivAt_one_sub_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ k) (-(k : ℝ) * (1 - t) ^ (k - 1)) t := by
  cases k with
  | zero => simp [hasDerivAt_const]
  | succ k =>
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h := hinner.pow (k + 1)
    refine h.congr_deriv ?_
    simp [Nat.cast_succ]
    ring

/-- Differentiability of `eulerianFraction m n` at every $t \ne 1$. -/
theorem differentiableAt_eulerianFraction (m n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    DifferentiableAt ℝ (eulerianFraction m n) t := by
  unfold eulerianFraction
  refine DifferentiableAt.div (hasDerivAt_higherEulerianPoly m n t).differentiableAt
    (hasDerivAt_one_sub_pow (m * (n - 1) + 2) t).differentiableAt ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr ht.symm)

/-- Explicit derivative formula for `altEulerianFraction m n` at $t \ne 1$ when $1 \le m$ and
$1 \le n$: $\frac{d}{dt} \widehat{F}_{m; n}(t) = F_{m; n + 1}(t)$. -/
theorem hasDerivAt_altEulerianFraction {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ}
    (ht : t ≠ 1) :
    HasDerivAt (altEulerianFraction m n) (eulerianFraction m (n + 1) t) t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hp : HasDerivAt (fun x : ℝ ↦ (higherEulerianPoly ℝ m n).eval x)
      ((Polynomial.derivative (higherEulerianPoly ℝ m n)).eval t) t :=
    hasDerivAt_higherEulerianPoly m n t
  have hnum : HasDerivAt (fun x : ℝ ↦ x * (higherEulerianPoly ℝ m n).eval x)
      (1 * (higherEulerianPoly ℝ m n).eval t +
        t * (Polynomial.derivative (higherEulerianPoly ℝ m n)).eval t) t :=
    (hasDerivAt_id t).mul hp
  have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m * n + 1))
      (-((m * n + 1 : ℕ) : ℝ) * (1 - t) ^ (m * n)) t := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_one_sub_pow (m * n + 1) t
  have hdiv := hnum.div hden (pow_ne_zero _ h1t)
  change HasDerivAt (altEulerianFraction m n) _ t at hdiv
  refine hdiv.congr_deriv ?_
  have hpow0 : (1 - t) ^ (m * n) ≠ 0 := pow_ne_zero _ h1t
  have hden_eq : eulerianFraction m (n + 1) t =
      (higherEulerianPoly ℝ m (n + 1)).eval t / (1 - t) ^ (m * n + 2) := by
    rw [eulerianFraction_def, Nat.add_sub_cancel]
  rw [hden_eq, eval_higherEulerianPoly_succ_derivative ℝ hm hn t]
  set P := (higherEulerianPoly ℝ m n).eval t
  set P' := (Polynomial.derivative (higherEulerianPoly ℝ m n)).eval t
  have h1 : (1 - t) ^ (m * n + 1) = (1 - t) ^ (m * n) * (1 - t) := by rw [pow_succ]
  have h3 : ((1 - t) ^ (m * n + 1)) ^ 2 = (1 - t) ^ (m * n) * (1 - t) ^ (m * n + 2) := by
    calc
      ((1 - t) ^ (m * n + 1)) ^ 2 = (1 - t) ^ ((m * n + 1) * 2) := (pow_mul _ _ _).symm
      _ = (1 - t) ^ (m * n + (m * n + 2)) := by congr 1; ring
      _ = (1 - t) ^ (m * n) * (1 - t) ^ (m * n + 2) := pow_add _ _ _
  rw [h3, h1]
  have hnum_alg :
      (1 * P + t * P') * ((1 - t) ^ (m * n) * (1 - t)) -
        t * P * (-((m * n + 1 : ℕ) : ℝ) * (1 - t) ^ (m * n)) =
        (1 - t) ^ (m * n) * ((1 + ((m * n : ℕ) : ℝ) * t) * P + t * (1 - t) * P') := by
    push_cast; ring
  rw [hnum_alg, mul_div_mul_left _ _ hpow0]

/-- Differentiability of `altEulerianFraction m n` at every $t \ne 1$. -/
theorem differentiableAt_altEulerianFraction (m n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    DifferentiableAt ℝ (altEulerianFraction m n) t := by
  unfold altEulerianFraction
  refine DifferentiableAt.div
    ((differentiableAt_id).mul (hasDerivAt_higherEulerianPoly m n t).differentiableAt)
    (hasDerivAt_one_sub_pow (m * n + 1) t).differentiableAt ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr ht.symm)

/-- Algebraic relation between the two Eulerian fraction forms: for $1 \le m$,
$\widehat{F}_{m; n}(t) = \frac{t}{(1 - t)^{m - 1}} F_{m; n}(t)$ for all $n \in \mathbb{N}$ and
$t \in \mathbb{R}$. -/
theorem altEulerianFraction_eq_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (t : ℝ) :
    altEulerianFraction m n t = t / (1 - t) ^ (m - 1) * eulerianFraction m n t := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [altEulerianFraction_def, eulerianFraction_def, div_mul_div_comm, ← pow_add]
    have hexp : (m - 1) + (m * (n - 1) + 2) = m * n + 1 := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp only [Nat.add_sub_cancel]
      ring
    rw [hexp]

/-- Witness at $(m, n, t) = (0, 1, 2)$ showing that $1 \le m$ cannot be dropped in
`altEulerianFraction_eq_mul`. -/
theorem altEulerianFraction_zero_left_ne_mul :
    altEulerianFraction 0 1 2 ≠
      (2 : ℝ) / (1 - 2) ^ (0 - 1) * eulerianFraction 0 1 2 := by
  rw [altEulerianFraction_one_right, eulerianFraction_one_right]
  norm_num

/-- Derivative of `altEulerianFraction m n` away from $t = 1$ for $1 \le m$ and $1 \le n$:
$\frac{d}{dt} \widehat{F}_{m; n}(t) = F_{m; n + 1}(t)$. -/
theorem deriv_altEulerianFraction {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    deriv (altEulerianFraction m n) t = eulerianFraction m (n + 1) t :=
  (hasDerivAt_altEulerianFraction hm hn ht).deriv

/-- Differential recurrence in $F_{m; n}$ form: for $1 \le m$, $1 \le n$, and $t \ne 1$,
$\frac{d}{dt}\!\left(\frac{t}{(1 - t)^{m - 1}} F_{m; n}(t)\right) = F_{m; n + 1}(t)$. -/
theorem deriv_mul_eulerianFraction {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    deriv (fun x : ℝ ↦ x / (1 - x) ^ (m - 1) * eulerianFraction m n x) t =
      eulerianFraction m (n + 1) t := by
  have hfun : (fun x : ℝ ↦ x / (1 - x) ^ (m - 1) * eulerianFraction m n x) =
      altEulerianFraction m n := by
    ext x
    exact (altEulerianFraction_eq_mul hm n x).symm
  rw [hfun, deriv_altEulerianFraction hm hn ht]

/-- Differential recurrence in $\widehat{F}_{m; n}$ form: for $1 \le m$, $1 \le n$, and $t \ne 1$,
$t \frac{d}{dt} \widehat{F}_{m; n}(t) = (1 - t)^{m - 1} \widehat{F}_{m; n + 1}(t)$. -/
theorem mul_deriv_altEulerianFraction {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    t * deriv (altEulerianFraction m n) t =
      (1 - t) ^ (m - 1) * altEulerianFraction m (n + 1) t := by
  have h1t : (1 - t) ^ (m - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr ht.symm)
  rw [deriv_altEulerianFraction hm hn ht, altEulerianFraction_eq_mul hm (n + 1) t]
  rw [← mul_assoc, mul_div_cancel₀ _ h1t]

/-- First-order ($m = 1$) algebraic relation:
$\widehat{F}_{1; n}(t) = t F_{1; n}(t)$ for all $n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem altEulerianFraction_one_left_eq_mul (n : ℕ) (t : ℝ) :
    altEulerianFraction 1 n t = t * eulerianFraction 1 n t := by
  simpa using altEulerianFraction_eq_mul le_rfl n t

/-- First-order ($m = 1$) differential recurrence for $F_{1; n}$: for $1 \le n$ and $t \ne 1$,
$\frac{d}{dt}(t F_{1; n}(t)) = F_{1; n + 1}(t)$. -/
theorem deriv_mul_eulerianFraction_one_left {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    deriv (fun x : ℝ ↦ x * eulerianFraction 1 n x) t = eulerianFraction 1 (n + 1) t := by
  simpa using deriv_mul_eulerianFraction le_rfl hn ht

/-- First-order ($m = 1$) differential recurrence for $\widehat{F}_{1; n}$: for $1 \le n$ and
$t \ne 1$, $t \frac{d}{dt} \widehat{F}_{1; n}(t) = \widehat{F}_{1; n + 1}(t)$. -/
theorem mul_deriv_altEulerianFraction_one_left {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    t * deriv (altEulerianFraction 1 n) t = altEulerianFraction 1 (n + 1) t := by
  simpa using mul_deriv_altEulerianFraction le_rfl hn ht

/-- Second-order ($m = 2$) algebraic relation:
$\widehat{F}_{2; n}(t) = \frac{t}{1 - t} F_{2; n}(t)$ for all $n \in \mathbb{N}$ and
$t \in \mathbb{R}$. -/
theorem altEulerianFraction_two_left_eq_mul (n : ℕ) (t : ℝ) :
    altEulerianFraction 2 n t = t / (1 - t) * eulerianFraction 2 n t := by
  simpa using altEulerianFraction_eq_mul (m := 2) (by omega) n t

/-- Second-order ($m = 2$) differential recurrence (O'Sullivan): for $1 \le n$ and $t \ne 1$,
$\frac{d}{dt}\!\left(\frac{t}{1 - t} F_{2; n}(t)\right) = F_{2; n + 1}(t)$. -/
theorem deriv_mul_eulerianFraction_two_left {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    deriv (fun x : ℝ ↦ x / (1 - x) * eulerianFraction 2 n x) t = eulerianFraction 2 (n + 1) t := by
  simpa using deriv_mul_eulerianFraction (m := 2) (by omega) hn ht

/-- Second-order ($m = 2$) differential recurrence (Gessel--Stanley): for $1 \le n$ and $t \ne 1$,
$t \frac{d}{dt} \widehat{F}_{2; n}(t) = (1 - t) \widehat{F}_{2; n + 1}(t)$. -/
theorem mul_deriv_altEulerianFraction_two_left {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    t * deriv (altEulerianFraction 2 n) t = (1 - t) * altEulerianFraction 2 (n + 1) t := by
  simpa using mul_deriv_altEulerianFraction (m := 2) (by omega) hn ht

/-- Witness at $(n, t) = (1, -1)$ showing that the $(1 - t)$ factor in
`mul_deriv_altEulerianFraction_two_left` cannot be omitted:
$(-1) \widehat{F}'_{2; 1}(-1) = 1 / 16$, whereas $\widehat{F}_{2; 2}(-1) = 1 / 32 \ne 1 / 16$. -/
theorem mul_deriv_altEulerianFraction_two_left_ne :
    (-1 : ℝ) * deriv (altEulerianFraction 2 1) (-1) = (1 / 16 : ℝ) ∧
      altEulerianFraction 2 2 (-1) = (1 / 32 : ℝ) ∧
      (-1 : ℝ) * deriv (altEulerianFraction 2 1) (-1) ≠ altEulerianFraction 2 2 (-1) := by
  have h2 : altEulerianFraction 2 2 (-1) = (1 / 32 : ℝ) := by
    rw [altEulerianFraction_two_right (by omega : 1 ≤ 2) (-1)]
    norm_num
  have h1 : (-1 : ℝ) * deriv (altEulerianFraction 2 1) (-1) = (1 / 16 : ℝ) := by
    rw [mul_deriv_altEulerianFraction_two_left le_rfl (by norm_num)]
    change (1 - (-1 : ℝ)) * altEulerianFraction 2 2 (-1) = (1 / 16 : ℝ)
    rw [h2]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### Beta-type improper integrals on `(-∞, 0)` -/

private lemma integrableOn_one_sub_neg_two_Iic :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-2 : ℤ)) (Set.Iic 0) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hIoi : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-2 : ℝ)) (Set.Ioi (-0)) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
  refine hIoi.comp_neg_Iio.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
  dsimp only
  have hsub : -t + 1 = 1 - t := by ring
  rw [hsub, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

/-- Integrability of the Beta-type rational function $t^p (1 - t)^{-(p + q + 2)}$ on $(-\infty, 0]$
for all $p, q \in \mathbb{N}$. -/
theorem integrableOn_pow_mul_one_sub_zpow_Iic (p q : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ p * (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2))) (Set.Iic 0) := by
  refine integrableOn_one_sub_neg_two_Iic.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
    refine ContinuousOn.mul (continuous_pow p).continuousOn ?_
    refine ContinuousOn.zpow₀ (Continuous.continuousOn (by fun_prop)) _ (fun t ht ↦ ?_)
    left; dsimp; linarith [Set.mem_Iic.mp ht]
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with t ht
    have ht0 : t ≤ 0 := Set.mem_Iic.mp ht
    have h1t : 1 ≤ 1 - t := by linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have habs_t : |t| ≤ 1 - t := by rw [abs_of_nonpos ht0]; linarith
    have hpow : |t| ^ p ≤ (1 - t) ^ p := pow_le_pow_left₀ (abs_nonneg t) habs_t p
    have hq : (1 : ℝ) ≤ (1 - t) ^ q := one_le_pow₀ h1t
    have hz1 : (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2)) = ((1 - t) ^ (p + q + 2))⁻¹ := by
      rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
    have hz2 : (1 - t) ^ (-2 : ℤ) = ((1 - t) ^ 2)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hpos_zpow : 0 ≤ (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2)) := zpow_nonneg h1t_pos.le _
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hpos_zpow, hz1, hz2,
      ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos h1t_pos _) (pow_pos h1t_pos 2)]
    calc
      |t| ^ p * (1 - t) ^ 2 ≤ (1 - t) ^ p * (1 - t) ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = 1 * ((1 - t) ^ p * (1 - t) ^ 2) := by ring
      _ ≤ (1 - t) ^ q * ((1 - t) ^ p * (1 - t) ^ 2) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg (pow_nonneg h1t_pos.le _) (sq_nonneg _))
      _ = 1 * (1 - t) ^ (p + q + 2) := by
        rw [one_mul, pow_add, pow_add]; ring

/-- Integrability of $t^p (1 - t)^{-(p + q + 2)}$ on $(-\infty, 0)$ for all
$p, q \in \mathbb{N}$. -/
theorem integrableOn_pow_mul_one_sub_zpow_Iio (p q : ℕ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ p * (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2))) (Set.Iio 0) :=
  (integrableOn_pow_mul_one_sub_zpow_Iic p q).mono_set Set.Iio_subset_Iic_self

private lemma hasDerivAt_inv_one_sub_zpow (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt (fun x : ℝ ↦ ((k + 1 : ℝ))⁻¹ * (1 - x) ^ (-((k : ℤ) + 1)))
      ((1 - t) ^ (-((k : ℤ) + 2))) t := by
  have h1t : 1 - t ≠ 0 := by linarith
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hz : HasDerivAt (fun y : ℝ ↦ y ^ (-((k : ℤ) + 1)))
      ((-((k : ℤ) + 1) : ℝ) * (1 - t) ^ (-((k : ℤ) + 1) - 1)) (1 - t) := by
    simpa using hasDerivAt_zpow (-((k : ℤ) + 1)) (1 - t) (Or.inl h1t)
  have hcomp := (hz.comp t hinner).const_mul ((k + 1 : ℝ))⁻¹
  refine hcomp.congr_deriv ?_
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hexp : -((k : ℤ) + 1) - 1 = -((k : ℤ) + 2) := by omega
  rw [hexp]
  push_cast
  field_simp [hk1]

private lemma tendsto_one_sub_zpow_neg_atBot (k : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ (1 - t) ^ (-((k : ℤ) + 1))) Filter.atBot (nhds 0) := by
  have h1t : Filter.Tendsto (fun t : ℝ ↦ 1 - t) Filter.atBot Filter.atTop := by
    have h := Filter.tendsto_atTop_add_const_left Filter.atBot (1 : ℝ)
      Filter.tendsto_neg_atBot_atTop
    exact h.congr (fun t ↦ (sub_eq_add_neg 1 t).symm)
  have hpow : Filter.Tendsto (fun y : ℝ ↦ y ^ (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (Nat.succ_ne_zero k)
  have hinv : Filter.Tendsto (fun t : ℝ ↦ ((1 - t) ^ (k + 1))⁻¹) Filter.atBot (nhds 0) :=
    tendsto_inv_atTop_zero.comp (hpow.comp h1t)
  refine hinv.congr (fun t ↦ ?_)
  rw [zpow_neg, ← zpow_natCast]; push_cast; rfl

/-- Exact improper Beta-type integral on $(-\infty, 0]$: for all $p, q \in \mathbb{N}$,
$\int_{-\infty}^0 t^p (1 - t)^{-(p + q + 2)}\, dt =
\frac{(-1)^p}{(p + q + 1)\binom{p + q}{p}}$. -/
theorem integral_pow_mul_one_sub_zpow_Iic (p q : ℕ) :
    ∫ t in Set.Iic (0 : ℝ), t ^ p * (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2)) =
      (-1 : ℝ) ^ p / (((p + q + 1 : ℕ) : ℝ) * ((p + q).choose p : ℝ)) := by
  induction p with
  | zero =>
    have hderiv : ∀ t ∈ Set.Iic (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ ((q + 1 : ℝ))⁻¹ * (1 - x) ^ (-((q : ℤ) + 1)))
          ((1 - t) ^ (-((q : ℤ) + 2))) t :=
      fun t ht ↦ hasDerivAt_inv_one_sub_zpow q (Set.mem_Iic.mp ht)
    have hfint : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (1 - t) ^ (-((q : ℤ) + 2))) (Set.Iic 0) := by
      simpa using integrableOn_pow_mul_one_sub_zpow_Iic 0 q
    have hbot : Filter.Tendsto
        (fun x : ℝ ↦ ((q + 1 : ℝ))⁻¹ * (1 - x) ^ (-((q : ℤ) + 1))) Filter.atBot (nhds 0) := by
      simpa using (tendsto_one_sub_zpow_neg_atBot q).const_mul ((q + 1 : ℝ))⁻¹
    have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hfint hbot
    simp only [sub_zero, one_zpow, mul_one] at hftc
    have hlhs : ∫ t in Set.Iic (0 : ℝ), t ^ 0 * (1 - t) ^ (-(((0 : ℕ) : ℤ) + (q : ℤ) + 2)) =
        ∫ t in Set.Iic (0 : ℝ), (1 - t) ^ (-((q : ℤ) + 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun t _ ↦ ?_)
      simp
    rw [hlhs, hftc, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_div]
    congr 1
    push_cast
    ring
  | succ p ih =>
    let u : ℝ → ℝ := fun x ↦ x ^ (p + 1)
    let u' : ℝ → ℝ := fun x ↦ ((p + 1 : ℕ) : ℝ) * x ^ p
    let v : ℝ → ℝ := fun x ↦ ((p + q + 2 : ℝ))⁻¹ * (1 - x) ^ (-((p : ℤ) + (q : ℤ) + 2))
    let v' : ℝ → ℝ := fun x ↦ (1 - x) ^ (-((p : ℤ) + (q : ℤ) + 3))
    have hu : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt u (u' x) x := fun x _ ↦ by
      simpa [u, u'] using hasDerivAt_pow (p + 1) x
    have hv : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt v (v' x) x := fun x hx ↦ by
      have hx0 : x ≤ 0 := (Set.mem_Iio.mp hx).le
      have h := hasDerivAt_inv_one_sub_zpow (p + q + 1) hx0
      simpa [v, v', Nat.cast_add, add_assoc, one_add_one_eq_two] using h
    have huv' : MeasureTheory.IntegrableOn (u * v') (Set.Iic 0) := by
      have h := integrableOn_pow_mul_one_sub_zpow_Iic (p + 1) q
      refine MeasureTheory.IntegrableOn.congr_fun h (fun x _ ↦ ?_) measurableSet_Iic
      simp only [Pi.mul_apply, u, v', Nat.cast_add, Nat.cast_one]
      ring_nf
    have hu'v : MeasureTheory.IntegrableOn (u' * v) (Set.Iic 0) := by
      have h := (integrableOn_pow_mul_one_sub_zpow_Iic p q).const_mul
        (((p + 1 : ℕ) : ℝ) * ((p + q + 2 : ℝ))⁻¹)
      refine MeasureTheory.IntegrableOn.congr_fun h (fun x _ ↦ ?_) measurableSet_Iic
      simp only [Pi.mul_apply, u', v]
      ring
    have hzero : Filter.Tendsto (u * v) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
      have hcont : ContinuousAt (u * v) 0 := by
        refine ContinuousAt.mul (continuous_pow (p + 1)).continuousAt ?_
        refine ContinuousAt.mul continuousAt_const ?_
        exact ContinuousAt.zpow₀ (continuous_const.sub continuous_id).continuousAt _
          (Or.inl (by norm_num))
      have hval : (u * v) 0 = 0 := by simp [u, v]
      have hcont' : Filter.Tendsto (u * v) (nhds 0) (nhds 0) := by
        have htend := hcont.tendsto
        rwa [hval] at htend
      exact hcont'.mono_left nhdsWithin_le_nhds
    have hbot : Filter.Tendsto (u * v) Filter.atBot (nhds 0) := by
      have hbound : ∀ᶠ x in Filter.atBot,
          ‖(u * v) x‖ ≤ ((p + q + 2 : ℝ))⁻¹ * (1 - x) ^ (-1 : ℤ) := by
        filter_upwards [Filter.Iic_mem_atBot (0 : ℝ)] with x hx
        have hx0 : x ≤ 0 := Set.mem_Iic.mp hx
        have h1x : 1 ≤ 1 - x := by linarith
        have h1x_pos : 0 < 1 - x := by linarith
        have habs : |x| ≤ 1 - x := by rw [abs_of_nonpos hx0]; linarith
        have hpow : |x| ^ (p + 1) ≤ (1 - x) ^ (p + 1) :=
          pow_le_pow_left₀ (abs_nonneg x) habs (p + 1)
        have hq : (1 : ℝ) ≤ (1 - x) ^ q := one_le_pow₀ h1x
        have hpos_c : (0 : ℝ) ≤ ((p + q + 2 : ℝ))⁻¹ := by positivity
        have hz1 : (1 - x) ^ (-((p : ℤ) + (q : ℤ) + 2)) = ((1 - x) ^ (p + 1 + q + 1))⁻¹ := by
          rw [zpow_neg, ← zpow_natCast]; push_cast; ring_nf
        dsimp only [Pi.mul_apply, u, v]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg hpos_c, abs_of_nonneg (zpow_nonneg h1x_pos.le _), hz1,
          show (1 - x) ^ (-1 : ℤ) = (1 - x)⁻¹ by simp]
        rw [mul_left_comm (|x| ^ (p + 1)) (((p + q + 2 : ℝ))⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ hpos_c
        rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos h1x_pos _), inv_mul_eq_div,
          le_div_iff₀ h1x_pos]
        calc
          |x| ^ (p + 1) * (1 - x) ≤ (1 - x) ^ (p + 1) * (1 - x) :=
            mul_le_mul_of_nonneg_right hpow h1x_pos.le
          _ = 1 * ((1 - x) ^ (p + 1) * (1 - x)) := by ring
          _ ≤ (1 - x) ^ q * ((1 - x) ^ (p + 1) * (1 - x)) :=
            mul_le_mul_of_nonneg_right hq (mul_nonneg (pow_nonneg h1x_pos.le _) h1x_pos.le)
          _ = (1 - x) ^ (p + 1 + q + 1) := by rw [pow_add, pow_add, pow_one]; ring
      have htend : Filter.Tendsto (fun x : ℝ ↦ ((p + q + 2 : ℝ))⁻¹ * (1 - x) ^ (-1 : ℤ))
          Filter.atBot (nhds 0) := by
        simpa using (tendsto_one_sub_zpow_neg_atBot 0).const_mul ((p + q + 2 : ℝ))⁻¹
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
    have hibp := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hbot
    have hlhs : ∫ x in Set.Iic (0 : ℝ), u x * v' x =
        ∫ t in Set.Iic (0 : ℝ), t ^ (p + 1) * (1 - t) ^ (-(((p + 1 : ℕ) : ℤ) + (q : ℤ) + 2)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun x _ ↦ ?_)
      simp only [u, v', Nat.cast_add, Nat.cast_one]
      ring_nf
    have hrhs : ∫ x in Set.Iic (0 : ℝ), u' x * v x =
        (((p + 1 : ℕ) : ℝ) / ((p + q + 2 : ℕ) : ℝ)) *
          ∫ t in Set.Iic (0 : ℝ), t ^ p * (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic (fun x _ ↦ ?_)
      simp only [u', v, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hlhs, hrhs, sub_self, zero_sub, ih] at hibp
    rw [hibp]
    have hchoose : ((p + 1 : ℕ) : ℝ) * ((p + 1 + q).choose (p + 1) : ℝ) =
        ((p + q + 1 : ℕ) : ℝ) * ((p + q).choose p : ℝ) := by
      have hnat : (p + 1) * (p + 1 + q).choose (p + 1) = (p + q + 1) * (p + q).choose p := by
        rw [show p + 1 + q = p + q + 1 by omega, mul_comm (p + 1)]
        exact (Nat.add_one_mul_choose_eq (p + q) p).symm
      exact_mod_cast hnat
    have hchoose_pos : ((p + q).choose p : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p q)).ne'
    have hchoose_succ_pos : ((p + 1 + q).choose (p + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hden1 : ((p + q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((p + q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden3 : ((p + 1 + q + 1 : ℕ) : ℝ) = ((p + q + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hden3, pow_succ]
    field_simp [hden1, hden2, hchoose_pos, hchoose_succ_pos]
    linarith [hchoose]

/-- Exact improper Beta-type integral on $(-\infty, 0)$: for all $p, q \in \mathbb{N}$,
$\int_{-\infty}^0 t^p (1 - t)^{-(p + q + 2)}\, dt =
\frac{(-1)^p}{(p + q + 1)\binom{p + q}{p}}$. -/
theorem integral_pow_mul_one_sub_zpow_Iio (p q : ℕ) :
    ∫ t in Set.Iio (0 : ℝ), t ^ p * (1 - t) ^ (-((p : ℤ) + (q : ℤ) + 2)) =
      (-1 : ℝ) ^ p / (((p + q + 1 : ℕ) : ℝ) * ((p + q).choose p : ℝ)) := by
  rw [← MeasureTheory.integral_Iic_eq_integral_Iio, integral_pow_mul_one_sub_zpow_Iic]

/-! ### Improper integrals of Eulerian fractions and counterexamples -/

private lemma eulerianFraction_integrand_eq_sum {m n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + b + 2) {t : ℝ} (ht : t < 0) :
    t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t =
      ∑ k ∈ Finset.range n, (higherEulerian m n k : ℝ) *
        (t ^ (a + k) * (1 - t) ^ (-(((a + k : ℕ) : ℤ) +
          (((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat : ℤ) + 2))) := by
  have h1t : 1 - t ≠ 0 := by linarith
  rw [eulerianFraction_def, eval_higherEulerianPoly, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hq_nonneg : 0 ≤ (m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ) := by
    have hk_le : (k : ℤ) ≤ (n : ℤ) - 1 := by omega
    nlinarith
  have hq_eq : (((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat : ℤ) =
      (m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ) := Int.toNat_of_nonneg hq_nonneg
  have hexp :
      -(((a + k : ℕ) : ℤ) + (((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat : ℤ) + 2) =
        (-(a : ℤ) - b - 2) + -((m * (n - 1) + 2 : ℕ) : ℤ) := by
    rw [hq_eq]
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    push_cast
    rw [hn1]
    ring
  rw [hexp, zpow_add₀ h1t, zpow_neg, zpow_natCast, pow_add, ← div_eq_mul_inv]
  ring

/-- Integrability of the weighted Eulerian fraction integrand $t^a (1 - t)^{-a - b - 2} F_{m; n}(t)$
on $(-\infty, 0)$ under the sharp condition $(m - 1)(n - 1) + b + 2 \ge 0$. -/
theorem integrableOn_eulerianFraction_Iio {m n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + b + 2) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t)
      (Set.Iio 0) := by
  have hsum : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ∑ k ∈ Finset.range n, (higherEulerian m n k : ℝ) *
        (t ^ (a + k) * (1 - t) ^ (-(((a + k : ℕ) : ℤ) +
          (((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat : ℤ) + 2))))
      (Set.Iio 0) := by
    refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
    exact (integrableOn_pow_mul_one_sub_zpow_Iio (a + k)
      ((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat).const_mul _
  refine hsum.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
  exact (eulerianFraction_integrand_eq_sum hn hb (Set.mem_Iio.mp ht)).symm

/-- Improper integral identity for $F_{m; n}$ on $(-\infty, 0)$: for $n \ge 1$, $a \ge 0$, and
$b \in \mathbb{Z}$ satisfying $(m - 1)(n - 1) + b + 2 \ge 0$,
$\int_{-\infty}^0 t^a (1 - t)^{-a - b - 2} F_{m; n}(t)\, dt =
\frac{(-1)^a}{m(n - 1) + a + b + 3} \sum_{k = 0}^{n - 1} (-1)^k T^{(m)}_{n, k}
\binom{m(n - 1) + a + b + 2}{a + k}^{-1}$. -/
theorem integral_eulerianFraction_Iio {m n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + b + 2) :
    ∫ t in Set.Iio (0 : ℝ), t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t =
      ((-1 : ℝ) ^ a / ((m : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + (b : ℝ) + 3)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian m n k : ℝ) *
            ((((m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2).toNat).choose (a + k) : ℝ)⁻¹ := by
  have hcongr :
      ∫ t in Set.Iio (0 : ℝ), t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t =
        ∫ t in Set.Iio (0 : ℝ), ∑ k ∈ Finset.range n, (higherEulerian m n k : ℝ) *
          (t ^ (a + k) * (1 - t) ^ (-(((a + k : ℕ) : ℤ) +
            (((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat : ℤ) + 2))) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Iio
      (fun t ht ↦ eulerianFraction_integrand_eq_sum hn hb (Set.mem_Iio.mp ht))
  rw [hcongr, MeasureTheory.integral_finsetSum]
  · simp_rw [MeasureTheory.integral_const_mul, integral_pow_mul_one_sub_zpow_Iio]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hq_nonneg : 0 ≤ (m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ) := by
      have hk_le : (k : ℤ) ≤ (n : ℤ) - 1 := by omega
      nlinarith
    have hN_nonneg : 0 ≤ (m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2 := by
      have : (0 : ℤ) ≤ (a : ℤ) + (k : ℤ) := by omega
      linarith
    have hN_eq : a + k + ((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat =
        ((m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2).toNat := by
      omega
    have hN_cast : ((a + k + ((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat + 1 : ℕ) : ℝ) =
        (m : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + (b : ℝ) + 3 := by
      have hZ : ((a + k + ((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat + 1 : ℕ) : ℤ) =
          (m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 3 := by
        omega
      rw [← Int.cast_natCast, hZ]
      push_cast
      ring
    rw [hN_cast, hN_eq, pow_add, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  · intro k _
    exact (integrableOn_pow_mul_one_sub_zpow_Iio (a + k)
      ((m : ℤ) * ((n : ℤ) - 1) + b + 2 - (k : ℤ)).toNat).const_mul _

private lemma altEulerianFraction_integrand_eq {m n a : ℕ} {b : ℤ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t < 0) :
    t ^ ((a : ℤ) - 1) * (1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) * altEulerianFraction m n t =
      t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t := by
  have ht0 : t ≠ 0 := ht.ne
  have h1t : 1 - t ≠ 0 := by linarith
  rw [altEulerianFraction_eq_mul hm n t]
  have hpow_t : t ^ ((a : ℤ) - 1) * t = t ^ a := by
    calc
      t ^ ((a : ℤ) - 1) * t = t ^ ((a : ℤ) - 1) * t ^ (1 : ℤ) := by rw [zpow_one]
      _ = t ^ (((a : ℤ) - 1) + 1) := (zpow_add₀ ht0 _ _).symm
      _ = t ^ (a : ℤ) := by ring_nf
      _ = t ^ a := zpow_natCast t a
  have hpow_1t : (1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) / (1 - t) ^ (m - 1) =
      (1 - t) ^ (-(a : ℤ) - b - 2) := by
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [div_eq_mul_inv, ← zpow_natCast (1 - t) (m - 1), ← zpow_neg, ← zpow_add₀ h1t, hm1]
    congr 1; ring
  calc
    t ^ ((a : ℤ) - 1) * (1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) *
        (t / (1 - t) ^ (m - 1) * eulerianFraction m n t)
      = (t ^ ((a : ℤ) - 1) * t) *
          ((1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) / (1 - t) ^ (m - 1)) *
          eulerianFraction m n t := by ring
    _ = t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction m n t := by
      rw [hpow_t, hpow_1t]

/-- Integrability of the weighted alternative Eulerian fraction integrand
$t^{a - 1} (1 - t)^{m - a - b - 3} \widehat{F}_{m; n}(t)$ on $(-\infty, 0)$ under the sharp
condition $(m - 1)(n - 1) + b + 2 \ge 0$. -/
theorem integrableOn_altEulerianFraction_Iio {m n a : ℕ} {b : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hb : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + b + 2) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ ((a : ℤ) - 1) * (1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) *
        altEulerianFraction m n t)
      (Set.Iio 0) := by
  refine (integrableOn_eulerianFraction_Iio (m := m) (a := a) hn hb).congr_fun
    (fun t ht ↦ ?_) measurableSet_Iio
  exact (altEulerianFraction_integrand_eq hm (Set.mem_Iio.mp ht)).symm

/-- Improper integral identity for $\widehat{F}_{m; n}$ on $(-\infty, 0)$: for integers
$m, n \ge 1$, $a \ge 0$, and $b \in \mathbb{Z}$ satisfying $(m - 1)(n - 1) + b + 2 \ge 0$,
$\int_{-\infty}^0 t^{a - 1} (1 - t)^{m - a - b - 3} \widehat{F}_{m; n}(t)\, dt =
\frac{(-1)^a}{m(n - 1) + a + b + 3} \sum_{k = 0}^{n - 1} (-1)^k T^{(m)}_{n, k}
\binom{m(n - 1) + a + b + 2}{a + k}^{-1}$. -/
theorem integral_altEulerianFraction_Iio {m n a : ℕ} {b : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hb : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + b + 2) :
    ∫ t in Set.Iio (0 : ℝ),
        t ^ ((a : ℤ) - 1) * (1 - t) ^ ((m : ℤ) - (a : ℤ) - b - 3) * altEulerianFraction m n t =
      ((-1 : ℝ) ^ a / ((m : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + (b : ℝ) + 3)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian m n k : ℝ) *
            ((((m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2).toNat).choose (a + k) : ℝ)⁻¹ := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iio
    (fun t ht ↦ altEulerianFraction_integrand_eq hm (Set.mem_Iio.mp ht))]
  exact integral_eulerianFraction_Iio hn hb

/-- Second-order ($m = 2$) specialization of the improper integral identity for $F_{2; n}$:
for $1 \le n$, $a \ge 0$, and $0 \le n + b + 1$, the exact value agrees with the $2n + a + b$
formula. -/
theorem integral_eulerianFraction_two_Iio {n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ (n : ℤ) + b + 1) :
    ∫ t in Set.Iio (0 : ℝ), t ^ a * (1 - t) ^ (-(a : ℤ) - b - 2) * eulerianFraction 2 n t =
      ((-1 : ℝ) ^ a / (2 * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian 2 n k : ℝ) *
            (((2 * (n : ℤ) + (a : ℤ) + b).toNat).choose (a + k) : ℝ)⁻¹ := by
  have hb' : 0 ≤ (((2 : ℕ) : ℤ) - 1) * ((n : ℤ) - 1) + b + 2 := by push_cast; linarith
  have h := integral_eulerianFraction_Iio (m := 2) (a := a) (b := b) hn hb'
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  have hden : (2 : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + (b : ℝ) + 3 =
      2 * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1 := by ring
  have htoNat : ((2 : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2).toNat =
      (2 * (n : ℤ) + (a : ℤ) + b).toNat := by
    congr 1; ring
  rw [hden, htoNat] at h
  exact h

/-- Second-order ($m = 2$) specialization of the improper integral identity for
$\widehat{F}_{2; n}$: for $1 \le n$, $a \ge 0$, and $0 \le n + b + 1$, the exact value agrees
with the $2n + a + b$ formula. -/
theorem integral_altEulerianFraction_two_Iio {n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ (n : ℤ) + b + 1) :
    ∫ t in Set.Iio (0 : ℝ),
        t ^ ((a : ℤ) - 1) * (1 - t) ^ (2 - (a : ℤ) - b - 3) * altEulerianFraction 2 n t =
      ((-1 : ℝ) ^ a / (2 * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian 2 n k : ℝ) *
            (((2 * (n : ℤ) + (a : ℤ) + b).toNat).choose (a + k) : ℝ)⁻¹ := by
  have hb' : 0 ≤ (((2 : ℕ) : ℤ) - 1) * ((n : ℤ) - 1) + b + 2 := by push_cast; linarith
  have h := integral_altEulerianFraction_Iio (m := 2) (a := a) (b := b) (by omega) hn hb'
  simp only [Nat.cast_ofNat] at h
  have hden : (2 : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + (b : ℝ) + 3 =
      2 * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1 := by ring
  have htoNat : ((2 : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + b + 2).toNat =
      (2 * (n : ℤ) + (a : ℤ) + b).toNat := by
    congr 1; ring
  rw [hden, htoNat] at h
  exact h

/-- Integrability of the weight-adjusted general-$m$ integrand
$t^a (1 - t)^{-m - a - b} F_{m; n}(t)$ on $(-\infty, 0)$ under $m n - n + b + 1 \ge 0$. -/
theorem integrableOn_eulerianFraction_weightAdjusted_Iio {m n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ (m : ℤ) * (n : ℤ) - (n : ℤ) + b + 1) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ a * (1 - t) ^ (-(m : ℤ) - (a : ℤ) - b) * eulerianFraction m n t)
      (Set.Iio 0) := by
  have hb' : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + (b + (m : ℤ) - 2) + 2 := by linarith
  have h := integrableOn_eulerianFraction_Iio (m := m) (a := a) (b := b + (m : ℤ) - 2) hn hb'
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
  have hexp : -(a : ℤ) - (b + (m : ℤ) - 2) - 2 = -(m : ℤ) - (a : ℤ) - b := by ring
  rw [hexp]

/-- Weight-adjusted general-$m$ integral identity for $F_{m; n}$ recovering the $m n + a + b$
right-hand side under $m n - n + b + 1 \ge 0$. -/
theorem integral_eulerianFraction_weightAdjusted_Iio {m n a : ℕ} {b : ℤ} (hn : 1 ≤ n)
    (hb : 0 ≤ (m : ℤ) * (n : ℤ) - (n : ℤ) + b + 1) :
    ∫ t in Set.Iio (0 : ℝ), t ^ a * (1 - t) ^ (-(m : ℤ) - (a : ℤ) - b) * eulerianFraction m n t =
      ((-1 : ℝ) ^ a / ((m : ℝ) * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian m n k : ℝ) *
            ((((m : ℤ) * (n : ℤ) + (a : ℤ) + b).toNat).choose (a + k) : ℝ)⁻¹ := by
  have hb' : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + (b + (m : ℤ) - 2) + 2 := by linarith
  have h := integral_eulerianFraction_Iio (m := m) (a := a) (b := b + (m : ℤ) - 2) hn hb'
  have hexp : ∀ t : ℝ, (1 - t) ^ (-(a : ℤ) - (b + (m : ℤ) - 2) - 2) =
      (1 - t) ^ (-(m : ℤ) - (a : ℤ) - b) := fun t ↦ by
    congr 1; ring
  have hden : (m : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + ((b + (m : ℤ) - 2 : ℤ) : ℝ) + 3 =
      (m : ℝ) * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1 := by
    push_cast; ring
  have htoNat : ((m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + (b + (m : ℤ) - 2) + 2).toNat =
      ((m : ℤ) * (n : ℤ) + (a : ℤ) + b).toNat := by
    congr 1; ring
  rw [hden, htoNat] at h
  simp_rw [hexp] at h
  exact h

/-- Integrability of the weight-adjusted general-$m$ integrand
$t^{a - 1} (1 - t)^{-a - b - 1} \widehat{F}_{m; n}(t)$ on $(-\infty, 0)$ under
$m n - n + b + 1 \ge 0$. -/
theorem integrableOn_altEulerianFraction_weightAdjusted_Iio {m n a : ℕ} {b : ℤ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hb : 0 ≤ (m : ℤ) * (n : ℤ) - (n : ℤ) + b + 1) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ ((a : ℤ) - 1) * (1 - t) ^ (-(a : ℤ) - b - 1) * altEulerianFraction m n t)
      (Set.Iio 0) := by
  have hb' : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + (b + (m : ℤ) - 2) + 2 := by linarith
  have h := integrableOn_altEulerianFraction_Iio (a := a) (b := b + (m : ℤ) - 2) hm hn hb'
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
  have hexp : (m : ℤ) - (a : ℤ) - (b + (m : ℤ) - 2) - 3 = -(a : ℤ) - b - 1 := by ring
  rw [hexp]

/-- Weight-adjusted general-$m$ integral identity for $\widehat{F}_{m; n}$ recovering the
$m n + a + b$ right-hand side under $m n - n + b + 1 \ge 0$. -/
theorem integral_altEulerianFraction_weightAdjusted_Iio {m n a : ℕ} {b : ℤ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hb : 0 ≤ (m : ℤ) * (n : ℤ) - (n : ℤ) + b + 1) :
    ∫ t in Set.Iio (0 : ℝ),
        t ^ ((a : ℤ) - 1) * (1 - t) ^ (-(a : ℤ) - b - 1) * altEulerianFraction m n t =
      ((-1 : ℝ) ^ a / ((m : ℝ) * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1)) *
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ k * (higherEulerian m n k : ℝ) *
            ((((m : ℤ) * (n : ℤ) + (a : ℤ) + b).toNat).choose (a + k) : ℝ)⁻¹ := by
  have hb' : 0 ≤ ((m : ℤ) - 1) * ((n : ℤ) - 1) + (b + (m : ℤ) - 2) + 2 := by linarith
  have h := integral_altEulerianFraction_Iio (a := a) (b := b + (m : ℤ) - 2) hm hn hb'
  have hexp : ∀ t : ℝ, (1 - t) ^ ((m : ℤ) - (a : ℤ) - (b + (m : ℤ) - 2) - 3) =
      (1 - t) ^ (-(a : ℤ) - b - 1) := fun t ↦ by
    congr 1; ring
  have hden : (m : ℝ) * ((n : ℝ) - 1) + (a : ℝ) + ((b + (m : ℤ) - 2 : ℤ) : ℝ) + 3 =
      (m : ℝ) * (n : ℝ) + (a : ℝ) + (b : ℝ) + 1 := by
    push_cast; ring
  have htoNat : ((m : ℤ) * ((n : ℤ) - 1) + (a : ℤ) + (b + (m : ℤ) - 2) + 2).toNat =
      ((m : ℤ) * (n : ℤ) + (a : ℤ) + b).toNat := by
    congr 1; ring
  rw [hden, htoNat] at h
  simp_rw [hexp] at h
  exact h

/-! ### Worked benchmarks and source counterexamples -/

/-- Benchmark evaluation at $(m, n, a, b) = (1, 2, 0, 0)$:
$\int_{-\infty}^0 (1 - t)^{-2} F_{1; 2}(t)\, dt = 1 / 6$. -/
theorem eulerianFraction_integral_benchmark_m1_n2 :
    ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 1 2 t = (1 / 6 : ℝ) := by
  have h := integral_eulerianFraction_Iio (m := 1) (n := 2) (a := 0) (b := 0) (by omega)
    (by norm_num)
  have hexp : -((0 : ℕ) : ℤ) - 0 - 2 = -2 := by norm_num
  simp_rw [pow_zero, one_mul, hexp] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [higherEulerian_two_one]

/-- Benchmark evaluation at $(m, n, a, b) = (2, 2, 1, -2)$:
$\int_{-\infty}^0 t (1 - t)^{-1} F_{2; 2}(t)\, dt = 1 / 12$. -/
theorem eulerianFraction_integral_benchmark_m2_n2 :
    ∫ t in Set.Iio (0 : ℝ), t * (1 - t) ^ (-1 : ℤ) * eulerianFraction 2 2 t = (1 / 12 : ℝ) := by
  have h := integral_eulerianFraction_two_Iio (n := 2) (a := 1) (b := -2) (by omega) (by norm_num)
  have hexp : -((1 : ℕ) : ℤ) - (-2 : ℤ) - 2 = -1 := by norm_num
  simp_rw [pow_one, hexp] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [higherEulerian_two_one (by omega : 1 ≤ 2)]

/-- Counterexample at $(m, n, a, b) = (1, 1, 0, 0)$: the integrand $(1 - t)^{-2} F_{1; 1}(t)$
is integrable on $(-\infty, 0)$ with integral $1 / 3$, whereas the unadjusted $m n + a + b$ formula
gives $1 / 2 \ne 1 / 3$. -/
theorem eulerianFraction_integral_counterexample_m1 :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-2 : ℤ) * eulerianFraction 1 1 t)
      (Set.Iio 0) ∧
    ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 1 1 t = (1 / 3 : ℝ) ∧
    ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 1 1 t ≠
      ((-1 : ℝ) ^ 0 / (1 * 1 + 0 + 0 + 1 : ℝ)) *
        ∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * (higherEulerian 1 1 k : ℝ) *
          ((Nat.choose (1 * 1 + 0 + 0) (0 + k) : ℝ))⁻¹ := by
  have hint := integrableOn_eulerianFraction_Iio (m := 1) (n := 1) (a := 0) (b := 0)
    le_rfl (by norm_num)
  have heval := integral_eulerianFraction_Iio (m := 1) (n := 1) (a := 0) (b := 0)
    le_rfl (by norm_num)
  have hexp : -((0 : ℕ) : ℤ) - 0 - 2 = -2 := by norm_num
  simp_rw [pow_zero, one_mul, hexp] at hint heval
  have hval :
      ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 1 1 t = (1 / 3 : ℝ) := by
    rw [heval]; norm_num
  refine ⟨hint, hval, ?_⟩
  rw [hval]
  norm_num

/-- Counterexample at $(m, n, a, b) = (3, 1, 0, 0)$: the integrand $(1 - t)^{-2} F_{3; 1}(t)$
is integrable on $(-\infty, 0)$ with integral $1 / 3$, whereas the unadjusted $m n + a + b$ formula
gives $1 / 4 \ne 1 / 3$. -/
theorem eulerianFraction_integral_counterexample_m3 :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-2 : ℤ) * eulerianFraction 3 1 t)
      (Set.Iio 0) ∧
    ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 3 1 t = (1 / 3 : ℝ) ∧
    ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 3 1 t ≠
      ((-1 : ℝ) ^ 0 / (3 * 1 + 0 + 0 + 1 : ℝ)) *
        ∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * (higherEulerian 3 1 k : ℝ) *
          ((Nat.choose (3 * 1 + 0 + 0) (0 + k) : ℝ))⁻¹ := by
  have hint := integrableOn_eulerianFraction_Iio (m := 3) (n := 1) (a := 0) (b := 0)
    le_rfl (by norm_num)
  have heval := integral_eulerianFraction_Iio (m := 3) (n := 1) (a := 0) (b := 0)
    le_rfl (by norm_num)
  have hexp : -((0 : ℕ) : ℤ) - 0 - 2 = -2 := by norm_num
  simp_rw [pow_zero, one_mul, hexp] at hint heval
  have hval :
      ∫ t in Set.Iio (0 : ℝ), (1 - t) ^ (-2 : ℤ) * eulerianFraction 3 1 t = (1 / 3 : ℝ) := by
    rw [heval]; norm_num
  refine ⟨hint, hval, ?_⟩
  rw [hval]
  norm_num

/-- Counterexample for the alternative fraction at $(m, n, a, b) = (1, 1, 0, 0)$:
$\int_{-\infty}^0 t^{-1} (1 - t)^{-2} \widehat{F}_{1; 1}(t)\, dt = 1 / 3 \ne 1 / 2$. -/
theorem altEulerianFraction_integral_counterexample_m1 :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ (-1 : ℤ) * (1 - t) ^ (-2 : ℤ) * altEulerianFraction 1 1 t) (Set.Iio 0) ∧
    ∫ t in Set.Iio (0 : ℝ), t ^ (-1 : ℤ) * (1 - t) ^ (-2 : ℤ) * altEulerianFraction 1 1 t =
      (1 / 3 : ℝ) ∧
    ∫ t in Set.Iio (0 : ℝ), t ^ (-1 : ℤ) * (1 - t) ^ (-2 : ℤ) * altEulerianFraction 1 1 t ≠
      ((-1 : ℝ) ^ 0 / (1 * 1 + 0 + 0 + 1 : ℝ)) *
        ∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * (higherEulerian 1 1 k : ℝ) *
          ((Nat.choose (1 * 1 + 0 + 0) (0 + k) : ℝ))⁻¹ := by
  have hint := integrableOn_altEulerianFraction_Iio (m := 1) (n := 1) (a := 0) (b := 0)
    le_rfl le_rfl (by norm_num)
  have heval := integral_altEulerianFraction_Iio (m := 1) (n := 1) (a := 0) (b := 0)
    le_rfl le_rfl (by norm_num)
  have hexp1 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
  have hexp2 : ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 0 - 3 = -2 := by norm_num
  simp_rw [hexp1, hexp2] at hint heval
  have hval : ∫ t in Set.Iio (0 : ℝ),
      t ^ (-1 : ℤ) * (1 - t) ^ (-2 : ℤ) * altEulerianFraction 1 1 t = (1 / 3 : ℝ) := by
    rw [heval]; norm_num
  refine ⟨hint, hval, ?_⟩
  rw [hval]
  norm_num

/-- Divergence counterexample at $(m, n, a, b) = (2, 1, 2, -3)$: although $n + a + b = 0 \ge 0$,
the integrand $t^2 (1 - t)^{-1} F_{2; 1}(t) = t^2 (1 - t)^{-3}$ is not integrable on
$(-\infty, 0)$. -/
theorem not_integrableOn_eulerianFraction_m2_counterexample :
    ¬ MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ (-(2 : ℤ) - (-3 : ℤ) - 2) * eulerianFraction 2 1 t)
      (Set.Iio 0) := by
  intro hint
  have hsub : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ (-(2 : ℤ) - (-3 : ℤ) - 2) * eulerianFraction 2 1 t)
      (Set.Iio (-1)) :=
    hint.mono_set (Set.Iio_subset_Iio (by norm_num))
  have hneg : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ 2 / (1 + x) ^ 3) (Set.Ioi 1) := by
    refine hsub.comp_neg_Ioi.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    have h1x_ne : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    rw [eulerianFraction_one_right 2 (-x)]
    have h1x : 1 - -x = 1 + x := by ring
    have hexp : -(2 : ℤ) - (-3 : ℤ) - 2 = -1 := by norm_num
    rw [h1x, hexp, zpow_neg_one]
    field_simp [h1x_ne]
  have hinv : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 1) := by
    refine (hneg.const_mul (8 : ℝ)).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := Set.mem_Ioi.mp hx
    have hx_pos : 0 < x := by linarith
    have h1x_pos : 0 < 1 + x := by linarith
    have h1x_le : 1 + x ≤ 2 * x := by linarith
    have hpow3 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
      have h := pow_le_pow_left₀ h1x_pos.le h1x_le 3
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_eq_one_div,
      mul_div_assoc', div_le_div_iff₀ hx_pos (pow_pos h1x_pos 3)]
    nlinarith [pow_pos hx_pos 2]
  exact not_integrableOn_Ioi_inv hinv

/-- Divergence counterexample for `altEulerianFraction` at $(m, n, a, b) = (2, 1, 2, -3)$:
although $n + a + b = 0 \ge 0$, the integrand
$t (1 - t)^{2 - 2 - (-3) - 3} \widehat{F}_{2; 1}(t) = t \widehat{F}_{2; 1}(t) = t^2 (1 - t)^{-3}$
is not integrable on $(-\infty, 0)$. -/
theorem not_integrableOn_altEulerianFraction_m2_counterexample :
    ¬ MeasureTheory.IntegrableOn
      (fun t : ℝ ↦
        t ^ (((2 : ℕ) : ℤ) - 1) * (1 - t) ^ ((2 : ℤ) - ((2 : ℕ) : ℤ) - (-3 : ℤ) - 3) *
          altEulerianFraction 2 1 t)
      (Set.Iio 0) := by
  intro hint
  have heq : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * (1 - t) ^ (-(2 : ℤ) - (-3 : ℤ) - 2) * eulerianFraction 2 1 t)
      (Set.Iio 0) := by
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    exact altEulerianFraction_integrand_eq (m := 2) (n := 1) (a := 2) (b := -3)
      (by omega) (Set.mem_Iio.mp ht)
  exact not_integrableOn_eulerianFraction_m2_counterexample heq

end Papers.arxiv_2312_17153
