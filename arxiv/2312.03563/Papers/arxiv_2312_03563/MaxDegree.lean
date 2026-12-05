module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Sparse Random Graph Maximum-Degree Concentration (`\eqref{DV}`)

This module establishes the Frieze–Karoński high-probability bounds on the maximum degree
$\Delta(G_{n, c/n})$ of a sparse binomial random graph, the derived power bounds `\eqref{DV}`
($n^{1 - \theta} \le \Delta^\Delta \le n^{1 + \theta}$), and the asymptotic equivalence
$\Delta(G_{n, c/n}) \sim \log n / \log \log n$ in Lean with standard axioms.

## Main declarations

- `friezeKaronskiLower`, `friezeKaronskiUpper`: Frieze–Karoński lower and upper maximum-degree
  envelope $\frac{\log n}{\log \log n}\left(1 \mp \frac{3\log\log\log n}{\log\log n}\right)$.
- `holdsWhp_maxDeg_le_upper`: union-bound upper tail `maxDeg G ≤ friezeKaronskiUpper n` w.h.p.
- `holdsWhp_lower_le_maxDeg`: exact two-vertex degree correlation and Chebyshev second-moment lower
  tail `friezeKaronskiLower n ≤ maxDeg G` w.h.p.
- `holdsWhp_friezeKaronski_maxDeg`: combined Frieze–Karoński maximum-degree concentration.
- `holdsWhp_dv_pow_bounds`: `\eqref{DV}` bounds
  `n ^ (1 - thetaParam n) ≤ (maxDeg G) ^ (maxDeg G) ≤ n ^ (1 + thetaParam n)` w.h.p.
- `holdsWhp_maxDeg_asymp`, `holdsWhp_one_le_maxDeg`: asymptotic equivalence
  $\Delta(G_{n,c/n}) \sim \log n / \log \log n$ and eventual positivity $\Delta \ge 1$ w.h.p.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\eqref{DV}`, lines 327–339),
quoting Theorem 3.4 of Frieze and Karoński (2015).
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Frieze–Karoński Envelope Definitions and Asymptotic Properties -/

/-- Lower Frieze–Karoński envelope
$\frac{\log n}{\log\log n}\left(1 - \frac{3\log\log\log n}{\log\log n}\right)$. -/
noncomputable def friezeKaronskiLower (n : ℕ) : ℝ :=
  (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
    (1 - 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))

/-- Definitional expansion of `friezeKaronskiLower`. -/
theorem friezeKaronskiLower_def (n : ℕ) :
    friezeKaronskiLower n =
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (1 - 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) := by
  rfl

/-- Evaluation of `friezeKaronskiLower` at `n = 0`. -/
@[simp]
theorem friezeKaronskiLower_zero : friezeKaronskiLower 0 = 0 := by
  simp [friezeKaronskiLower_def]

/-- Evaluation of `friezeKaronskiLower` at `n = 1`. -/
@[simp]
theorem friezeKaronskiLower_one : friezeKaronskiLower 1 = 0 := by
  simp [friezeKaronskiLower_def]

/-- Upper Frieze–Karoński envelope
$\frac{\log n}{\log\log n}\left(1 + \frac{3\log\log\log n}{\log\log n}\right)$. -/
noncomputable def friezeKaronskiUpper (n : ℕ) : ℝ :=
  (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
    (1 + 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))

/-- Definitional expansion of `friezeKaronskiUpper`. -/
theorem friezeKaronskiUpper_def (n : ℕ) :
    friezeKaronskiUpper n =
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (1 + 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) := by
  rfl

/-- Evaluation of `friezeKaronskiUpper` at `n = 0`. -/
@[simp]
theorem friezeKaronskiUpper_zero : friezeKaronskiUpper 0 = 0 := by
  simp [friezeKaronskiUpper_def]

/-- Evaluation of `friezeKaronskiUpper` at `n = 1`. -/
@[simp]
theorem friezeKaronskiUpper_one : friezeKaronskiUpper 1 = 0 := by
  simp [friezeKaronskiUpper_def]

private lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
    refine Tendsto.congr' (f₁ := fun x : ℝ ↦ (Real.log x / x)⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [inv_div]
    · refine tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  exact hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_log_log_div_log_log_zero :
    Tendsto (fun n : ℕ ↦
        Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      atTop (nhds 0) := by
  have hdiv : Tendsto (fun n : ℕ ↦ thetaParam n / 4) atTop (nhds (0 / 4)) :=
    tendsto_thetaParam_zero.div_const 4
  rw [zero_div] at hdiv
  exact hdiv.congr fun n ↦ by rw [thetaParam_def]; ring

/-- The lower Frieze–Karoński envelope diverges to `+\infty` as `n \to \infty`. -/
theorem tendsto_friezeKaronskiLower_atTop :
    Tendsto friezeKaronskiLower atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦
      1 - 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))))
      atTop (nhds (1 - 3 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_log_log_log_div_log_log_zero)
  rw [mul_zero, sub_zero] at h1
  exact (tendsto_log_div_log_log_atTop.atTop_mul_pos zero_lt_one h1).congr fun n ↦ by
    rw [friezeKaronskiLower_def, mul_div_assoc]

/-- The upper Frieze–Karoński envelope diverges to `+\infty` as `n \to \infty`. -/
theorem tendsto_friezeKaronskiUpper_atTop :
    Tendsto friezeKaronskiUpper atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦
      1 + 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))))
      atTop (nhds (1 + 3 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_log_log_log_div_log_log_zero)
  rw [mul_zero, add_zero] at h1
  exact (tendsto_log_div_log_log_atTop.atTop_mul_pos zero_lt_one h1).congr fun n ↦ by
    rw [friezeKaronskiUpper_def, mul_div_assoc]

/-- Eventually `0 < friezeKaronskiLower n`. -/
theorem eventually_friezeKaronskiLower_pos :
    ∀ᶠ n : ℕ in atTop, 0 < friezeKaronskiLower n :=
  tendsto_friezeKaronskiLower_atTop.eventually_gt_atTop 0

/-- Eventually `0 < friezeKaronskiUpper n`. -/
theorem eventually_friezeKaronskiUpper_pos :
    ∀ᶠ n : ℕ in atTop, 0 < friezeKaronskiUpper n :=
  tendsto_friezeKaronskiUpper_atTop.eventually_gt_atTop 0

/-- Eventually `friezeKaronskiLower n ≤ friezeKaronskiUpper n`. -/
theorem eventually_friezeKaronskiLower_le_upper :
    ∀ᶠ n : ℕ in atTop, friezeKaronskiLower n ≤ friezeKaronskiUpper n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos,
    eventually_log_log_log_pos] with n hn hll hlll
  rw [friezeKaronskiLower_def, friezeKaronskiUpper_def]
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hpos : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := div_nonneg hL.le hll.le
  have hfrac : 0 ≤ 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) := by
    positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hpos

/-! ### 2. Elementary Factorial, Binomial, and Exponential Bounds -/

private lemma one_add_inv_pow_le_exp {k : ℕ} (hk : 0 < k) :
    (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))
  have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast; field_simp [hkpos.ne']
  rw [heq]
  calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp 1 := by rw [mul_one_div_cancel hkpos.ne']

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [inv_le_one_iff₀, Real.one_le_exp zero_le_one]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hpow : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 :=
        one_add_inv_pow_le_exp (Nat.pos_of_ne_zero hk)
      have hmul : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [pow_succ, mul_comm _ (((k + 1 : ℕ) : ℝ) / Real.exp 1)]
        have heq : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k =
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [← mul_pow]; congr 1; field_simp [hkpos.ne']
        calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k
            = (((k + 1 : ℕ) : ℝ) / Real.exp 1) *
                ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k) := by rw [heq]
          _ ≤ (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
              rw [← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos 1).ne']
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact hmul.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma factorial_le_exp_mul_succ_pow (k : ℕ) :
    (Nat.factorial k : ℝ) ≤ Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.exp (-1 / ((k + 2 : ℕ) : ℝ)) := by
      have hexp := Real.add_one_le_exp (-1 / ((k + 2 : ℕ) : ℝ))
      rwa [show -1 / ((k + 2 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) by
        push_cast; field_simp [hk2.ne']; ring] at hexp
    have hpow : Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2) ≤ 1 := by
      have hle : (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2) ≤ Real.exp (-1) := by
        calc (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2)
            ≤ (Real.exp (-1 / ((k + 2 : ℕ) : ℝ))) ^ (k + 2) :=
              pow_le_pow_left₀ (by positivity) h1 (k + 2)
          _ = Real.exp (-1) := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp [hk2.ne']
      calc Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2)
          ≤ Real.exp 1 * Real.exp (-1) := mul_le_mul_of_nonneg_left hle (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) * (Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (Real.exp 1 * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 2)) *
            (Real.exp 1 * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ (k + 2)) := by
          have hex : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          rw [pow_succ _ (k + 1), div_pow, div_pow, div_pow]
          field_simp [hex, hk2.ne']; ring
      _ ≤ Real.exp 1 * (((k + 2 : ℕ) : ℝ) / Real.exp 1) ^ (k + 2) :=
          mul_le_of_le_one_right (by positivity) hpow

private lemma factorial_le_exp_mul_succ_mul_pow (k : ℕ) :
    (Nat.factorial k : ℝ) ≤ Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hpow : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 :=
      one_add_inv_pow_le_exp (Nat.pos_of_ne_zero hk)
    refine (factorial_le_exp_mul_succ_pow k).trans ?_
    have heq : Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
        ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k) *
          ((k : ℝ) / Real.exp 1) ^ k := by
      rw [pow_succ, div_pow, div_pow, div_pow]
      field_simp [hkpos.ne', (Real.exp_pos 1).ne']
    rw [heq]
    calc ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k) * ((k : ℝ) / Real.exp 1) ^ k
        ≤ ((k + 1 : ℕ) : ℝ) * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k := by gcongr
      _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by ring

private lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hpos1 : 0 < 1 + 2 * x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * x)
  calc Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
        rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    _ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hpos1 hexp
    _ ≤ 1 - x := (inv_le_iff_one_le_mul₀ hpos1).mpr (by linarith)

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
  exact one_sub_ge_exp_neg_two_mul hx0 hx1

private lemma choose_le_pow_div_factorial (m k : ℕ) :
    (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  exact_mod_cast (by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k : m.choose k * Nat.factorial k ≤ m ^ k)

private lemma descFactorial_ge_sub_pow (m k : ℕ) (hkm : k ≤ m) :
    (m - k) ^ k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hfac : m - (k + 1) ≤ m - k := Nat.sub_le_sub_left (Nat.le_succ k) m
    exact Nat.mul_le_mul hfac
      ((Nat.pow_le_pow_left hfac k).trans (ih (Nat.le_of_succ_le hkm)))

/-! ### 3. Union-Bound Upper Tail (`holdsWhp_maxDeg_le_upper`) -/

private lemma geom_half_sum_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have heq : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma binom_real_ge_eq_sum (m k₀ : ℕ) (p : unitInterval) :
    Bin(m, p).real {k : ℕ | k₀ ≤ k} =
      ∑ k ∈ Finset.Icc k₀ m, (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := by
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k₀ ≤ k}),
    integral_binomial]
  simp only [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one,
    mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc, and_comm]

private lemma binom_real_ge_le_two_mul_pow {c : ℝ} (hc : 0 < c) {n k₀ : ℕ}
    (hn : 1 ≤ n) (hk₀ : 1 ≤ k₀) {p : unitInterval} (hp : (p : ℝ) = c / (n : ℝ))
    (hratio : 2 * Real.exp 1 * c ≤ (k₀ : ℝ)) :
    Bin(n - 1, p).real {k : ℕ | k₀ ≤ k} ≤
      2 * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀ := by
  rw [binom_real_ge_eq_sum]
  set a : ℝ := Real.exp 1 * c / (k₀ : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    rw [show a = Real.exp 1 * c / (k₀ : ℝ) from rfl, div_le_iff₀ (Nat.cast_pos.mpr hk₀)]
    linarith
  have hterm : ∀ k ∈ Finset.Icc k₀ (n - 1),
      ((n - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - 1 - k) ≤
        a ^ k₀ * (1 / 2 : ℝ) ^ (k - k₀) := by
    intro k hk
    have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hk₀.trans hk_ge)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hchoose : ((n - 1).choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      (choose_le_pow_div_factorial (n - 1) k).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) k)
          (Nat.cast_nonneg _))
    have h1sub : (1 - (p : ℝ)) ^ (n - 1 - k) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)
    have h1sub_nn : 0 ≤ (1 - (p : ℝ)) ^ (n - 1 - k) :=
      pow_nonneg (sub_nonneg.mpr p.2.2) _
    have hpow_le : ((n - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - 1 - k) ≤
        (Real.exp 1 * c / (k : ℝ)) ^ k := by
      have h1 : ((n - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - 1 - k) ≤
          ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (c / (n : ℝ)) ^ k := by
        calc _ ≤ ((n - 1).choose k : ℝ) * (p : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left h1sub
                (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
          _ = ((n - 1).choose k : ℝ) * (c / (n : ℝ)) ^ k := by rw [mul_one, hp]
          _ ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (c / (n : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hchoose (by positivity)
      have h2 : ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (c / (n : ℝ)) ^ k ≤
          ((n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k) * (c / (n : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_div_exp_le_factorial k))
          (by positivity)
      refine h1.trans (h2.trans_eq ?_)
      rw [div_pow, div_pow, div_pow, mul_pow]
      field_simp [hn_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne']
    have ha_k : (Real.exp 1 * c / (k : ℝ)) ^ k ≤ a ^ k :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hk₀)
          (Nat.cast_le.mpr hk_ge)) k
    rw [show a ^ k = a ^ k₀ * a ^ (k - k₀) by rw [← pow_add, Nat.add_sub_cancel' hk_ge]] at ha_k
    exact hpow_le.trans (ha_k.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha0 ha_half _) (by positivity)))
  calc ∑ k ∈ Finset.Icc k₀ (n - 1),
        ((n - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - 1 - k)
      ≤ ∑ k ∈ Finset.Icc k₀ (n - 1), a ^ k₀ * (1 / 2 : ℝ) ^ (k - k₀) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + n), a ^ k₀ * (1 / 2 : ℝ) ^ (k - k₀) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico]
        exact ⟨hk.1, by omega⟩
    _ = a ^ k₀ * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_left]
        rw [← Finset.mul_sum]
    _ ≤ a ^ k₀ * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le_two n) (by positivity)
    _ = 2 * a ^ k₀ := mul_comm _ _

/-- **Frieze–Karoński Upper Bound**: w.h.p. $\Delta(G_{n, c/n}) \le
\frac{\log n}{\log\log n}\left(1 + \frac{3\log\log\log n}{\log\log n}\right)$. -/
theorem holdsWhp_maxDeg_le_upper {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ (maxDeg G : ℝ) ≤ friezeKaronskiUpper n) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hlog3_le : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.log (n : ℝ))) ≤
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          (2 * Real.log (Real.log (Real.log (n : ℝ))) -
            3 * Real.log (Real.log (Real.log (n : ℝ))) *
              (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) -
            Real.log (Real.exp 1 * c) -
            3 * Real.log (Real.exp 1 * c) *
              (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))) := by
    have hratio := (tendsto_order.mp tendsto_log_log_log_div_log_log_zero).2
      (1 / 6 : ℝ) (by norm_num)
    have hlll_big := tendsto_log_log_log_atTop.eventually_ge_atTop
      (3 * |Real.log (Real.exp 1 * c)| + 2)
    have hLll_big := tendsto_log_div_log_log_atTop.eventually_ge_atTop 1
    filter_upwards [hratio, hlll_big, hLll_big, eventually_log_log_pos,
      eventually_log_log_log_pos] with n hr hlll hLll hll_pos hlll_pos
    set ℓ₃ := Real.log (Real.log (Real.log (n : ℝ)))
    set r := ℓ₃ / Real.log (Real.log (n : ℝ))
    set y := Real.log (Real.exp 1 * c)
    have h1 : |y * r| ≤ |y| * (1 / 6) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hlll_pos.le hll_pos.le)]
      exact mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)
    have hpos3 : -(1 / 2 : ℝ) * |y| ≤ -(3 * (y * r)) := by linarith [le_abs_self (y * r)]
    have hterm2 : 3 * ℓ₃ * r ≤ ℓ₃ / 2 := by nlinarith
    have hinner : ℓ₃ ≤ 2 * ℓ₃ - 3 * ℓ₃ * r - y - 3 * y * r := by
      have : 3 * y * r = 3 * (y * r) := mul_assoc 3 y r
      linarith [le_abs_self y]
    calc ℓ₃ = 1 * ℓ₃ := (one_mul _).symm
      _ ≤ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
          (2 * ℓ₃ - 3 * ℓ₃ * r - y - 3 * y * r) :=
          mul_le_mul hLll hinner hlll_pos.le (by linarith)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ ((maxDeg G : ℝ) ≤ friezeKaronskiUpper n)} ≤
        2 * Real.exp (-Real.log (Real.log (Real.log (n : ℝ)))) := by
    have hU_big := tendsto_friezeKaronskiUpper_atTop.eventually_ge_atTop (2 * Real.exp 1 * c + 1)
    have hratio := (tendsto_order.mp tendsto_log_log_log_div_log_log_zero).2
      (1 / 2 : ℝ) (by norm_num)
    have hll_big := tendsto_log_log_atTop.eventually_ge_atTop (2 * |Real.log (Real.exp 1 * c)| + 2)
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (2 : ℕ),
      eventually_log_log_pos, eventually_log_log_log_pos, hU_big, hratio, hll_big, hlog3_le] with
      n hp hn2 hll hlll hU hrat hll_big hlog_ineq
    set L : ℝ := Real.log (n : ℝ)
    set ℓ : ℝ := Real.log L
    set ℓ₃ : ℝ := Real.log ℓ
    set U : ℝ := friezeKaronskiUpper n
    set k₀ : ℕ := ⌊U⌋₊ + 1
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
    have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU
    have hk₀_pos : 1 ≤ k₀ := Nat.succ_pos _
    have hk₀_gt_U : U < (k₀ : ℝ) := by
      change U < ((⌊U⌋₊ + 1 : ℕ) : ℝ); push_cast; exact Nat.lt_floor_add_one U
    have hcov : {G : SimpleGraph (Fin n) | ¬ ((maxDeg G : ℝ) ≤ U)} ⊆
        ⋃ v ∈ (Finset.univ : Finset (Fin n)), {G : SimpleGraph (Fin n) | k₀ ≤ deg G v} := by
      intro G hG
      rw [Set.mem_ofPred_eq, not_le] at hG
      have hfloor_lt : (⌊U⌋₊ : ℝ) < (maxDeg G : ℝ) := (Nat.floor_le hU_pos.le).trans_lt hG
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
      obtain ⟨v, hv⟩ := exists_deg_eq_maxDeg G
      have hk₀_le : k₀ ≤ maxDeg G := Nat.succ_le_of_lt (Nat.cast_lt.mp hfloor_lt)
      exact Set.mem_biUnion (Finset.mem_univ v) (by simpa [hv] using hk₀_le)
    have hv_prob : ∀ v : Fin n,
        (sparseGnp c n).real {G : SimpleGraph (Fin n) | k₀ ≤ deg G v} ≤
          2 * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀ := fun v ↦ by
      classical
      have hlaw : HasLaw (fun G : SimpleGraph (Fin n) ↦ deg G v)
          Bin(n - 1, sparseProb c n) (sparseGnp c n) := by
        simpa [sparseGnp_def, deg_eq_degree] using
          (SimpleGraph.hasLaw_degree_binomialRandom v (sparseProb c n) :
            HasLaw (fun G : SimpleGraph (Fin n) ↦ G.degree v)
              Bin(Fintype.card (Fin n) - 1, sparseProb c n) G(Fin n, sparseProb c n))
      rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k₀ ≤ k)
        (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k₀ ≤ k})]
      exact binom_real_ge_le_two_mul_pow hc (by omega) hk₀_pos hp (by linarith)
    have hsum_prob :
        (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ ((maxDeg G : ℝ) ≤ U)} ≤
          2 * ((n : ℝ) * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀) := by
      calc (sparseGnp c n).real {G | ¬ ((maxDeg G : ℝ) ≤ U)}
          ≤ (sparseGnp c n).real
              (⋃ v ∈ (Finset.univ : Finset (Fin n)), {G | k₀ ≤ deg G v}) :=
            measureReal_mono hcov (measure_ne_top _ _)
        _ ≤ ∑ v : Fin n, (sparseGnp c n).real {G | k₀ ≤ deg G v} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _v : Fin n, (2 * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀) :=
            Finset.sum_le_sum fun v _ ↦ hv_prob v
        _ = 2 * ((n : ℝ) * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    refine hsum_prob.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hec_pos : 0 < Real.exp 1 * c := by positivity
    have hk₀r_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
    have hlog_U : ℓ - ℓ₃ ≤ Real.log U := by
      have h1 : 1 ≤ 1 + 3 * ℓ₃ / ℓ := by linarith [show 0 ≤ 3 * ℓ₃ / ℓ by positivity]
      dsimp only [U, ℓ₃, ℓ, L]
      rw [friezeKaronskiUpper_def, Real.log_mul (div_pos hL_pos hll).ne' (by positivity),
        Real.log_div hL_pos.ne' hll.ne']
      linarith [Real.log_nonneg h1]
    have hlog_k₀ :
        ℓ - ℓ₃ - Real.log (Real.exp 1 * c) ≤ Real.log ((k₀ : ℝ) / (Real.exp 1 * c)) := by
      rw [Real.log_div hk₀r_pos.ne' hec_pos.ne']
      linarith [Real.log_le_log hU_pos hk₀_gt_U.le]
    have hdiff_nn : 0 ≤ ℓ - ℓ₃ - Real.log (Real.exp 1 * c) := by
      have h1 : ℓ₃ ≤ ℓ / 2 := by linarith [(div_lt_iff₀ hll).mp hrat]
      linarith [le_abs_self (Real.log (Real.exp 1 * c))]
    have hexp_bound : L - (k₀ : ℝ) * Real.log ((k₀ : ℝ) / (Real.exp 1 * c)) ≤ -ℓ₃ := by
      have h1 : U * (ℓ - ℓ₃ - Real.log (Real.exp 1 * c)) ≤
          (k₀ : ℝ) * Real.log ((k₀ : ℝ) / (Real.exp 1 * c)) :=
        mul_le_mul hk₀_gt_U.le hlog_k₀ hdiff_nn hk₀r_pos.le
      have halg : U * (ℓ - ℓ₃ - Real.log (Real.exp 1 * c)) - L =
          (L / ℓ) * (2 * ℓ₃ - 3 * ℓ₃ * (ℓ₃ / ℓ) - Real.log (Real.exp 1 * c) -
            3 * Real.log (Real.exp 1 * c) * (ℓ₃ / ℓ)) := by
        dsimp only [U, ℓ₃, ℓ, L]
        rw [friezeKaronskiUpper_def]
        have hll_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll.ne'
        field_simp [hll_ne]; ring
      linarith
    have hrew : (n : ℝ) * (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀ =
        Real.exp (L - (k₀ : ℝ) * Real.log ((k₀ : ℝ) / (Real.exp 1 * c))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hrpow : (Real.exp 1 * c / (k₀ : ℝ)) ^ k₀ =
          Real.exp (-((k₀ : ℝ) * Real.log ((k₀ : ℝ) / (Real.exp 1 * c)))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hec_pos hk₀r_pos),
          ← inv_div (k₀ : ℝ) (Real.exp 1 * c), Real.log_inv]
        congr 1; ring
      rw [hrpow, ← Real.exp_log hn_pos, ← Real.exp_add, sub_eq_add_neg]
    rw [hrew]
    exact Real.exp_le_exp.mpr hexp_bound
  have hlim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-Real.log (Real.log (Real.log (n : ℝ)))))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-Real.log (Real.log (Real.log (n : ℝ)))))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr tendsto_log_log_log_atTop)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

/-! ### 4. Two-Vertex Correlation and Second-Moment Lower Tail (`holdsWhp_lower_le_maxDeg`) -/

private lemma binomial_real_singleton_succ (m k : ℕ) (p : unitInterval) :
    Bin(m + 1, p).real {k + 1} =
      (1 - (p : ℝ)) * Bin(m, p).real {k + 1} + (p : ℝ) * Bin(m, p).real {k} := by
  rw [binomial_real_singleton, binomial_real_singleton, binomial_real_singleton,
    Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  by_cases hkm : k + 1 ≤ m
  · have hpow : (1 - (p : ℝ)) ^ (m - k) = (1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ)) := by
      rw [← pow_succ, show m - (k + 1) + 1 = m - k by omega]
    rw [hpow, pow_succ]
    ring
  · have hzero : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hzero, Nat.cast_zero, zero_mul, add_zero, mul_zero]
    by_cases hkm' : k ≤ m
    · rw [show m - k = 0 by omega, pow_succ]
      ring
    · have hz2 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hkm')
      simp [hz2]

private lemma binomial_real_singleton_ratio {m k : ℕ} (hkm : k + 1 ≤ m) (p : unitInterval) :
    ((m - k : ℕ) : ℝ) * (p : ℝ) * Bin(m, p).real {k} =
      ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) * Bin(m, p).real {k + 1} := by
  rw [binomial_real_singleton, binomial_real_singleton]
  have hpow : (1 - (p : ℝ)) ^ (m - k) = (1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ)) := by
    rw [← pow_succ, show m - (k + 1) + 1 = m - k by omega]
  have hchoose : ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) := by
    exact_mod_cast (by rw [mul_comm, mul_comm (k + 1), ← Nat.choose_succ_right_eq m k] :
      (m - k) * m.choose k = (k + 1) * m.choose (k + 1))
  rw [hpow, pow_succ (p : ℝ) k]
  calc ((m - k : ℕ) : ℝ) * (p : ℝ) * ((m.choose k : ℝ) * (p : ℝ) ^ k *
        ((1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ))))
      = (((m - k : ℕ) : ℝ) * (m.choose k : ℝ)) * (p : ℝ) ^ k * (p : ℝ) *
          (1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ)) := by ring
    _ = (((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) * (p : ℝ) ^ k * (p : ℝ) *
          (1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ)) := by rw [hchoose]
    _ = _ := by ring

private lemma binomialRandom_real_finset_cylinder {V : Type*} [Countable V] (p : unitInterval)
    {E₁ E₂ : Finset (Sym2 V)} (hD₁ : ∀ e ∈ E₁, ¬e.IsDiag) (hD₂ : ∀ e ∈ E₂, ¬e.IsDiag)
    (hdisj : Disjoint E₁ E₂) :
    (G(V, p)).real {G : SimpleGraph V | (∀ e ∈ E₁, e ∈ G.edgeSet) ∧ ∀ e ∈ E₂, e ∉ G.edgeSet} =
      (p : ℝ) ^ E₁.card * (1 - (p : ℝ)) ^ E₂.card := by
  classical
  let H₁ : SimpleGraph V := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 V))
  let H₂ : SimpleGraph V := SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 V))
  have hE₁ : H₁.edgeSet = (E₁ : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he ↦ hD₁ e (Finset.mem_coe.mp he)).sdiff_eq_left
  have hE₂ : H₂.edgeSet = (E₂ : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he ↦ hD₂ e (Finset.mem_coe.mp he)).sdiff_eq_left
  have hset :
      {G : SimpleGraph V | (∀ e ∈ E₁, e ∈ G.edgeSet) ∧ ∀ e ∈ E₂, e ∉ G.edgeSet} =
        {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← SimpleGraph.edgeSet_subset_edgeSet, hE₁, hE₂,
      Set.subset_def, Set.disjoint_left, Finset.mem_coe]
  rw [hset, binomialRandom_real_le_inter_disjoint p (hE₁ ▸ E₁.finite_toSet)
      (hE₂ ▸ E₂.finite_toSet) (by rw [hE₁, hE₂]; exact Finset.disjoint_coe.mpr hdisj),
    hE₁, hE₂, Set.ncard_coe_finset, Set.ncard_coe_finset]

private lemma binomialRandom_real_deg_eq_and_deg_eq {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) (k : ℕ) (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | deg G u = k + 1 ∧ deg G v = k + 1} =
      (1 - (p : ℝ)) * (Bin(Fintype.card V - 2, p).real {k + 1}) ^ 2 +
        (p : ℝ) * (Bin(Fintype.card V - 2, p).real {k}) ^ 2 := by
  classical
  let U : Finset V := (Finset.univ.erase u).erase v
  have hvU : v ∉ U := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have huU : u ∉ U := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hU_card : U.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]
  let edgeStar : V → Finset V → Finset (Sym2 V) := fun x s ↦ s.image fun w ↦ s(x, w)
  let edgeOpt : Bool → Finset (Sym2 V) := fun b ↦ if b then {s(u, v)} else ∅
  have hinj_star : ∀ x : V, Function.Injective (fun w : V ↦ s(x, w)) := fun x w₁ w₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hdisj_self : ∀ x (s : Finset V), Disjoint (edgeStar x s) (edgeStar x (U \ s)) :=
    fun x s ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨w₂, hw₂, h⟩ := Finset.mem_image.mp h₂
      obtain rfl := hinj_star x h.symm
      exact (Finset.mem_sdiff.mp hw₂).2 hw₁
  have hdisj_uv : ∀ {s t : Finset V}, s ⊆ U → t ⊆ U → Disjoint (edgeStar u s) (edgeStar v t) :=
    fun hs ht ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨_, hw₂, h⟩ := Finset.mem_image.mp h₂
      rcases Sym2.eq_iff.mp h with ⟨hvu, _⟩ | ⟨_, hwu⟩
      · exact huv hvu.symm
      · exact huU (ht (hwu ▸ hw₂))
  have hnot_uv : ∀ {s : Finset V}, s ⊆ U →
      s(u, v) ∉ edgeStar u s ∧ s(u, v) ∉ edgeStar v s := fun hs ↦
    ⟨fun h ↦ by
        obtain ⟨_, hw, h'⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp h' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hvU (hs (h2 ▸ hw))
        · exact huv h1,
      fun h ↦ by
        obtain ⟨_, hw, h'⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huv h1.symm
        · exact huU (hs (h2 ▸ hw))⟩
  let cyl : Bool → Finset V → Finset V → Set (SimpleGraph V) := fun b s t ↦
    {G | (G.Adj u v ↔ b = true) ∧ U.filter (G.Adj u) = s ∧ U.filter (G.Adj v) = t}
  have hcyl_prob : ∀ (b : Bool) {s t : Finset V}, s ⊆ U → t ⊆ U →
      (G(V, p)).real (cyl b s t) =
        (if b then (p : ℝ) else 1 - (p : ℝ)) *
          ((p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (U.card - s.card)) *
          ((p : ℝ) ^ t.card * (1 - (p : ℝ)) ^ (U.card - t.card)) := by
    intro b s t hs ht
    let E (b' : Bool) (a₁ a₂ : Finset V) : Finset (Sym2 V) :=
      edgeOpt b' ∪ edgeStar u a₁ ∪ edgeStar v a₂
    have hD : ∀ b' {a₁ a₂ : Finset V}, a₁ ⊆ U → a₂ ⊆ U → ∀ e ∈ E b' a₁ a₂, ¬e.IsDiag := by
      intro b' a₁ a₂ ha₁ ha₂ e he hdiag
      dsimp only [E] at he
      rw [Finset.mem_union, Finset.mem_union] at he
      rcases he with (he | he) | he
      · cases b'
        · simp [edgeOpt] at he
        · simp only [edgeOpt, ↓reduceIte, Finset.mem_singleton] at he
          exact huv (Sym2.mk_isDiag_iff.mp (he ▸ hdiag))
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        exact huU (ha₁ ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw))
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        exact hvU (ha₂ ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw))
    have hcard : ∀ b' {a₁ a₂ : Finset V}, a₁ ⊆ U → a₂ ⊆ U →
        (E b' a₁ a₂).card = (if b' then 1 else 0) + a₁.card + a₂.card := by
      intro b' a₁ a₂ ha₁ ha₂
      have hd1 : Disjoint (edgeOpt b') (edgeStar u a₁) := by
        cases b' <;> simp [edgeOpt, (hnot_uv ha₁).1]
      have hd2 : Disjoint (edgeOpt b' ∪ edgeStar u a₁) (edgeStar v a₂) :=
        Finset.disjoint_union_left.mpr
          ⟨by cases b' <;> simp [edgeOpt, (hnot_uv ha₂).2], hdisj_uv ha₁ ha₂⟩
      dsimp only [E]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ (hinj_star u),
        Finset.card_image_of_injective _ (hinj_star v)]
      cases b' <;> simp [edgeOpt]
    have hdisj : Disjoint (E b s t) (E (!b) (U \ s) (U \ t)) := by
      have hsc : U \ s ⊆ U := Finset.sdiff_subset
      have htc : U \ t ⊆ U := Finset.sdiff_subset
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩ <;>
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · cases b <;> simp [edgeOpt]
      · cases b <;> simp [edgeOpt, (hnot_uv hsc).1]
      · cases b <;> simp [edgeOpt, (hnot_uv htc).2]
      · cases b <;> simp [edgeOpt, (hnot_uv hs).1]
      · exact hdisj_self u s
      · exact hdisj_uv hs htc
      · cases b <;> simp [edgeOpt, (hnot_uv ht).2]
      · exact (hdisj_uv hsc ht).symm
      · exact hdisj_self v t
    have hset : cyl b s t =
        {G : SimpleGraph V | (∀ e ∈ E b s t, e ∈ G.edgeSet) ∧
          ∀ e ∈ E (!b) (U \ s) (U \ t), e ∉ G.edgeSet} := by
      ext G
      have hev : ∀ (b' : Bool) (a₁ a₂ : Finset V),
          (∀ e ∈ E b' a₁ a₂, e ∈ G.edgeSet) ↔
            ((b' = true → G.Adj u v) ∧ (∀ w ∈ a₁, G.Adj u w) ∧ (∀ w ∈ a₂, G.Adj v w)) := by
        intro b' a₁ a₂
        simp only [E, edgeStar, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h
          refine ⟨fun hb ↦ h s(u, v) (Or.inl (Or.inl (by simp [edgeOpt, hb]))),
            fun w hw ↦ h s(u, w) (Or.inl (Or.inr ⟨w, hw, rfl⟩)),
            fun w hw ↦ h s(v, w) (Or.inr ⟨w, hw, rfl⟩)⟩
        · rintro ⟨h0, h1, h2⟩ e ((he | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
          · cases b'
            · simp [edgeOpt] at he
            · simp only [edgeOpt, ↓reduceIte, Finset.mem_singleton] at he
              rw [he]; exact h0 rfl
          · exact h1 w hw
          · exact h2 w hw
      have hnev : ∀ (b' : Bool) (a₁ a₂ : Finset V),
          (∀ e ∈ E b' a₁ a₂, e ∉ G.edgeSet) ↔
            ((b' = true → ¬G.Adj u v) ∧ (∀ w ∈ a₁, ¬G.Adj u w) ∧
              (∀ w ∈ a₂, ¬G.Adj v w)) := by
        intro b' a₁ a₂
        simp only [E, edgeStar, Finset.mem_union, Finset.mem_image]
        constructor
        · intro h
          refine ⟨fun hb ↦ h s(u, v) (Or.inl (Or.inl (by simp [edgeOpt, hb]))),
            fun w hw ↦ h s(u, w) (Or.inl (Or.inr ⟨w, hw, rfl⟩)),
            fun w hw ↦ h s(v, w) (Or.inr ⟨w, hw, rfl⟩)⟩
        · rintro ⟨h0, h1, h2⟩ e ((he | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
          · cases b'
            · simp [edgeOpt] at he
            · simp only [edgeOpt, ↓reduceIte, Finset.mem_singleton] at he
              rw [he]; exact h0 rfl
          · exact h1 w hw
          · exact h2 w hw
      simp only [Set.mem_ofPred_eq, cyl, hev, hnev, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_sdiff]
      cases b
      · simp only [Bool.false_eq_true, Bool.not_false, iff_false, false_implies, true_implies,
          true_and]
        exact ⟨fun ⟨huv', hu, hv⟩ ↦
            ⟨⟨fun w hw ↦ ((hu w).mpr hw).2, fun w hw ↦ ((hv w).mpr hw).2⟩,
              huv', fun w ⟨hwU, hws⟩ hadj ↦ hws ((hu w).mp ⟨hwU, hadj⟩),
                fun w ⟨hwU, hwt⟩ hadj ↦ hwt ((hv w).mp ⟨hwU, hadj⟩)⟩,
          fun ⟨⟨hu1, hv1⟩, huv', hu2, hv2⟩ ↦
            ⟨huv', fun w ↦ ⟨fun ⟨hwU, hadj⟩ ↦ by_contra fun hws ↦ hu2 w ⟨hwU, hws⟩ hadj,
                fun hws ↦ ⟨hs hws, hu1 w hws⟩⟩,
              fun w ↦ ⟨fun ⟨hwU, hadj⟩ ↦ by_contra fun hwt ↦ hv2 w ⟨hwU, hwt⟩ hadj,
                fun hwt ↦ ⟨ht hwt, hv1 w hwt⟩⟩⟩⟩
      · simp only [Bool.not_true, Bool.false_eq_true, iff_true, true_implies, false_implies,
          true_and]
        exact ⟨fun ⟨huv', hu, hv⟩ ↦
            ⟨⟨huv', fun w hw ↦ ((hu w).mpr hw).2, fun w hw ↦ ((hv w).mpr hw).2⟩,
              fun w ⟨hwU, hws⟩ hadj ↦ hws ((hu w).mp ⟨hwU, hadj⟩),
                fun w ⟨hwU, hwt⟩ hadj ↦ hwt ((hv w).mp ⟨hwU, hadj⟩)⟩,
          fun ⟨⟨huv', hu1, hv1⟩, hu2, hv2⟩ ↦
            ⟨huv', fun w ↦ ⟨fun ⟨hwU, hadj⟩ ↦ by_contra fun hws ↦ hu2 w ⟨hwU, hws⟩ hadj,
                fun hws ↦ ⟨hs hws, hu1 w hws⟩⟩,
              fun w ↦ ⟨fun ⟨hwU, hadj⟩ ↦ by_contra fun hwt ↦ hv2 w ⟨hwU, hwt⟩ hadj,
                fun hwt ↦ ⟨ht hwt, hv1 w hwt⟩⟩⟩⟩
    rw [hset, binomialRandom_real_finset_cylinder p (hD b hs ht)
        (hD (!b) Finset.sdiff_subset Finset.sdiff_subset) hdisj,
      hcard b hs ht, hcard (!b) Finset.sdiff_subset Finset.sdiff_subset,
      Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset ht]
    cases b <;> simp [pow_add] <;> ring
  have hdeg_split : ∀ (G : SimpleGraph V),
      G.degree u = (U.filter (G.Adj u)).card + (if G.Adj u v then 1 else 0) ∧
        G.degree v = (U.filter (G.Adj v)).card + (if G.Adj u v then 1 else 0) := fun G ↦ by
    have hfu : U.filter (G.Adj u) = (G.neighborFinset u).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, U,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨⟨hwv, _⟩, hadj⟩ ↦ ⟨hwv, hadj⟩,
        fun ⟨hwv, hadj⟩ ↦ ⟨⟨hwv, (G.ne_of_adj hadj).symm⟩, hadj⟩⟩
    have hfv : U.filter (G.Adj v) = (G.neighborFinset v).erase u := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, U,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨⟨_, hwu⟩, hadj⟩ ↦ ⟨hwu, hadj⟩,
        fun ⟨hwu, hadj⟩ ↦ ⟨⟨(G.ne_of_adj hadj).symm, hwu⟩, hadj⟩⟩
    rw [hfu, hfv, ← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact ⟨(Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr hadj)).symm,
        (Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr hadj.symm)).symm⟩
    · simp only [hadj, ↓reduceIte, add_zero]
      rw [Finset.erase_eq_self.mpr (by simpa [SimpleGraph.mem_neighborFinset] using hadj),
        Finset.erase_eq_self.mpr (by simpa [SimpleGraph.mem_neighborFinset, G.adj_comm] using hadj)]
      exact ⟨rfl, rfl⟩
  let A (b : Bool) (r : ℕ) : Set (SimpleGraph V) :=
    ⋃ st ∈ U.powersetCard r ×ˢ U.powersetCard r, cyl b st.1 st.2
  have hevent : {G : SimpleGraph V | deg G u = k + 1 ∧ deg G v = k + 1} =
      A false (k + 1) ∪ A true k := by
    ext G
    simp only [Set.mem_ofPred_eq, deg_eq_degree, Set.mem_union, Set.mem_iUnion,
      Finset.mem_product, Finset.mem_powersetCard, cyl, A]
    obtain ⟨hdu, hdv⟩ := hdeg_split G
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, Bool.false_eq_true, iff_false, not_true_eq_false, false_and,
        exists_false, true_and, false_or] at hdu hdv ⊢
      refine ⟨fun ⟨hu, hv⟩ ↦ ⟨(U.filter (G.Adj u), U.filter (G.Adj v)),
          ⟨⟨Finset.filter_subset _ _, ?_⟩, ⟨Finset.filter_subset _ _, ?_⟩⟩, rfl, rfl⟩,
        fun ⟨⟨s, t⟩, ⟨⟨_, hsc⟩, ⟨_, htc⟩⟩, hs_eq, ht_eq⟩ ↦ ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only at hsc htc hs_eq ht_eq
        rw [hs_eq, hsc] at hdu; rw [ht_eq, htc] at hdv; exact ⟨hdu, hdv⟩
    · simp only [hadj, ↓reduceIte, add_zero, Bool.false_eq_true, true_and, iff_true, false_and,
        exists_false, or_false] at hdu hdv ⊢
      refine ⟨fun ⟨hu, hv⟩ ↦ ⟨(U.filter (G.Adj u), U.filter (G.Adj v)),
          ⟨⟨Finset.filter_subset _ _, ?_⟩, ⟨Finset.filter_subset _ _, ?_⟩⟩, rfl, rfl⟩,
        fun ⟨⟨s, t⟩, ⟨⟨_, hsc⟩, ⟨_, htc⟩⟩, hs_eq, ht_eq⟩ ↦ ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only at hsc htc hs_eq ht_eq
        rw [hs_eq, hsc] at hdu; rw [ht_eq, htc] at hdv; exact ⟨hdu, hdv⟩
  have hdisj_A : Disjoint (A false (k + 1)) (A true k) := Set.disjoint_left.mpr fun G h₀ h₁ ↦ by
    simp only [A, Set.mem_iUnion, cyl, Set.mem_ofPred_eq] at h₀ h₁
    obtain ⟨_, _, hb0, _⟩ := h₀
    obtain ⟨_, _, hb1, _⟩ := h₁
    have : (false : Bool) = true := hb0.mp (hb1.mpr trivial)
    cases this
  have hA_prob : ∀ (b : Bool) (r : ℕ),
      (G(V, p)).real (A b r) =
        (if b then (p : ℝ) else 1 - (p : ℝ)) *
          (Bin(Fintype.card V - 2, p).real {r}) ^ 2 := by
    intro b r
    have hdisj_prod :
        Set.PairwiseDisjoint (↑(U.powersetCard r ×ˢ U.powersetCard r) : Set (Finset V × Finset V))
          (fun st ↦ cyl b st.1 st.2) := fun _ _ _ _ hxy ↦
      Set.disjoint_left.mpr fun _ hx hy ↦
        hxy (Prod.ext (hx.2.1.symm.trans hy.2.1) (hx.2.2.symm.trans hy.2.2))
    dsimp only [A]
    rw [measureReal_biUnion_finset hdisj_prod fun _ _ ↦ (Set.toFinite _).measurableSet]
    have hterm : ∀ st ∈ U.powersetCard r ×ˢ U.powersetCard r,
        (G(V, p)).real (cyl b st.1 st.2) =
          (if b then (p : ℝ) else 1 - (p : ℝ)) *
            ((p : ℝ) ^ r * (1 - (p : ℝ)) ^ (Fintype.card V - 2 - r)) ^ 2 := by
      intro st hst
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
      rw [hcyl_prob b (Finset.mem_powersetCard.mp hs).1 (Finset.mem_powersetCard.mp ht).1,
        (Finset.mem_powersetCard.mp hs).2, (Finset.mem_powersetCard.mp ht).2, hU_card]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
      Finset.card_powersetCard, hU_card, nsmul_eq_mul, binomial_real_singleton]
    push_cast; ring
  rw [hevent, measureReal_union hdisj_A (Set.toFinite _).measurableSet (measure_ne_top _ _)
    (measure_ne_top _ _), hA_prob false (k + 1), hA_prob true k]
  simp

private lemma binomialRandom_real_deg_cov {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (k : ℕ) (p : unitInterval) :
    (G(V, p)).real ({G : SimpleGraph V | deg G u = k + 1} ∩
        {G : SimpleGraph V | deg G v = k + 1}) -
      (G(V, p)).real {G : SimpleGraph V | deg G u = k + 1} *
        (G(V, p)).real {G : SimpleGraph V | deg G v = k + 1} =
      (p : ℝ) * (1 - (p : ℝ)) *
        (Bin(Fintype.card V - 2, p).real {k + 1} - Bin(Fintype.card V - 2, p).real {k}) ^ 2 := by
  classical
  have hinter : ({G : SimpleGraph V | deg G u = k + 1} ∩
      {G : SimpleGraph V | deg G v = k + 1}) =
      {G : SimpleGraph V | deg G u = k + 1 ∧ deg G v = k + 1} := by ext G; simp
  have hsingle : ∀ w : V,
      (G(V, p)).real {G : SimpleGraph V | deg G w = k + 1} =
        Bin(Fintype.card V - 1, p).real {k + 1} := fun w ↦ by
    have hlaw : HasLaw (fun G : SimpleGraph V ↦ deg G w) Bin(Fintype.card V - 1, p) G(V, p) := by
      simpa [deg_eq_degree] using SimpleGraph.hasLaw_degree_binomialRandom w p
    exact hlaw.measureReal_eq (measurableSet_singleton (k + 1))
  rw [hinter, binomialRandom_real_deg_eq_and_deg_eq huv k p, hsingle u, hsingle v,
    show Fintype.card V - 1 = (Fintype.card V - 2) + 1 by omega, binomial_real_singleton_succ]
  ring

private lemma lower_tail_binom_point_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let k := ⌈friezeKaronskiLower n⌉₊
      1 ≤ k ∧ (k : ℝ) ≤ 2 * Real.log (n : ℝ) ∧ k + 1 ≤ n - 2 ∧
        (n : ℝ) / 2 ≤ ((n - 1 - k : ℕ) : ℝ) ∧
        Real.exp (-(2 * c + 1)) *
          Real.exp (-(2 * (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 2) / (n : ℝ))) *
          Real.exp (Real.log (Real.log (n : ℝ))) ≤
          (n : ℝ) * ((1 - (sparseProb c n : ℝ)) * Bin(n - 2, sparseProb c n).real {k}) := by
  have hlog_sq_n : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
  have hlog_sq_L :
      Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ))
        atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let C₁ : ℝ := Real.log 2 - Real.log (Real.exp 1 * c)
  have hp_half : ∀ᶠ n : ℕ in atTop, (sparseProb c n : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (⌈2 * c⌉₊ + 1)] with
      n hp hn
    rw [hp, div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]
    have : 2 * c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * c⌉₊ ≤ n))
    linarith
  have hln_lt := (tendsto_order.mp hlog_sq_n).2 (1 / 16 : ℝ) (by norm_num)
  have hlL_lt := (tendsto_order.mp hlog_sq_L).2 (1 / 4 : ℝ) (by norm_num)
  have hrat_lt :=
    (tendsto_order.mp tendsto_log_log_log_div_log_log_zero).2 (1 / 4 : ℝ) (by norm_num)
  have hF_big := tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop (max 1 (Real.exp 1 * c))
  have hll_big := tendsto_log_log_atTop.eventually_ge_atTop (2 * |C₁| + Real.log 4 + 2)
  have hlll_big := tendsto_log_log_log_atTop.eventually_ge_atTop (7 * |C₁| + 2)
  filter_upwards [eventually_sparseProb_coe_eq hc, hp_half, hln_lt, hlL_lt, hrat_lt, hF_big,
    hll_big, hlll_big, eventually_ge_atTop (8 : ℕ), eventually_log_log_pos,
    eventually_log_log_log_pos] with n hp hphalf hln_sq hlL_sq hrat hF hll_big hlll_big hn8 hll hlll
  set L : ℝ := Real.log (n : ℝ)
  set ℓ : ℝ := Real.log L
  set ℓ₃ : ℝ := Real.log ℓ
  set F : ℝ := friezeKaronskiLower n
  set k : ℕ := ⌈F⌉₊
  have hF1 : 1 ≤ F := (le_max_left _ _).trans hF
  have hFec : Real.exp 1 * c ≤ F := (le_max_right _ _).trans hF
  have hk_ge1 : 1 ≤ k := Nat.one_le_cast.mp (hF1.trans (Nat.le_ceil F))
  have hk_ge_F : F ≤ (k : ℝ) := Nat.le_ceil F
  have hk_lt_F1 : (k : ℝ) < F + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hF_le_Lll : F ≤ L / ℓ := by
    dsimp only [F]; rw [friezeKaronskiLower_def]
    exact mul_le_of_le_one_right (div_nonneg hL_pos.le hll.le)
      (by linarith [show 0 ≤ 3 * ℓ₃ / ℓ by positivity])
  have hℓ_ge2 : 2 ≤ ℓ := by linarith [abs_nonneg C₁, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have h1_le_L : (1 : ℝ) ≤ L := by
    have h := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ ℓ)
    rw [Real.exp_log hL_pos] at h
    exact (Real.one_le_exp zero_le_one).trans h
  have hk_le_2L : (k : ℝ) ≤ 2 * L := by
    have h1 : F ≤ L := hF_le_Lll.trans (div_le_self hL_pos.le (by linarith))
    linarith
  have hk_le_n4 : (k : ℝ) ≤ (n : ℝ) / 4 := by
    have hln : L ^ 2 < (1 / 16 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hln_sq
    nlinarith [hL_pos]
  have hn8r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hk_le_n2 : k + 1 ≤ n - 2 := by
    exact Nat.le_sub_of_add_le (Nat.cast_le.mp
      (by push_cast; linarith only [hk_le_n4, hn8r] : ((k + 1 + 2 : ℕ) : ℝ) ≤ (n : ℝ)))
  have hn_half_le : (n : ℝ) / 2 ≤ ((n - 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  refine ⟨hk_ge1, hk_le_2L, hk_le_n2, hn_half_le, ?_⟩
  have hLll_ge_4ll : 4 * ℓ ≤ L / ℓ := by
    have h1 : ℓ ^ 2 < (1 / 4 : ℝ) * L := (div_lt_iff₀ hL_pos).mp hlL_sq
    rw [le_div_iff₀ hll]; nlinarith
  have h1sub_p : Real.exp (-2 * c) ≤ (1 - (sparseProb c n : ℝ)) ^ (n - 1 - k) := by
    have h1 : Real.exp (-2 * c / (n : ℝ)) ≤ 1 - c / (n : ℝ) := by
      have := one_sub_ge_exp_neg_two_mul (div_nonneg hc.le hn_pos.le) (hp ▸ hphalf)
      rwa [show -2 * (c / (n : ℝ)) = -2 * c / (n : ℝ) by ring] at this
    have hpow : Real.exp (-2 * c) ≤ (1 - c / (n : ℝ)) ^ n := by
      calc Real.exp (-2 * c) = (Real.exp (-2 * c / (n : ℝ))) ^ n := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
        _ ≤ (1 - c / (n : ℝ)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    exact hpow.trans (by
      rw [← hp]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr (sparseProb c n).2.2)
        (sub_le_self _ (sparseProb c n).2.1) (by omega))
  have hsub_pow : Real.exp (-(2 * (2 * L) * (2 * L + 2) / (n : ℝ))) ≤
      (((n - 2 - k : ℕ) : ℝ) / (n : ℝ)) ^ k := by
    have h1 : Real.exp (-2 * (((k : ℝ) + 2) / (n : ℝ))) ≤
        ((n - 2 - k : ℕ) : ℝ) / (n : ℝ) := by
      have h1' := one_sub_ge_exp_neg_two_mul (x := ((k : ℝ) + 2) / (n : ℝ)) (by positivity)
        ((div_le_iff₀ hn_pos).mpr (by linarith))
      rwa [show 1 - ((k : ℝ) + 2) / (n : ℝ) = ((n - 2 - k : ℕ) : ℝ) / (n : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
        field_simp [hn_pos.ne']; ring] at h1'
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 k
    rw [← Real.exp_nat_mul] at hpow
    refine (Real.exp_le_exp.mpr ?_).trans hpow
    have hkk : (k : ℝ) * ((k : ℝ) + 2) ≤ (2 * L) * (2 * L + 2) := by gcongr
    have : (k : ℝ) * (2 * (((k : ℝ) + 2) / (n : ℝ))) ≤ 2 * (2 * L) * (2 * L + 2) / (n : ℝ) := by
      calc (k : ℝ) * (2 * (((k : ℝ) + 2) / (n : ℝ))) = 2 * ((k : ℝ) * ((k : ℝ) + 2)) / (n : ℝ) := by
            ring
        _ ≤ 2 * ((2 * L) * (2 * L + 2)) / (n : ℝ) := by gcongr
        _ = 2 * (2 * L) * (2 * L + 2) / (n : ℝ) := by ring
    calc -(2 * (2 * L) * (2 * L + 2) / (n : ℝ))
        ≤ -((k : ℝ) * (2 * (((k : ℝ) + 2) / (n : ℝ)))) := neg_le_neg this
      _ = (k : ℝ) * (-2 * (((k : ℝ) + 2) / (n : ℝ))) := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hec_pos : 0 < Real.exp 1 * c := by positivity
  have hchoose_lb :
      (1 / (Real.exp 1 * ((k + 1 : ℕ) : ℝ))) * (((n - 2 - k : ℕ) : ℝ) / (n : ℝ)) ^ k *
          (Real.exp 1 * c / (k : ℝ)) ^ k ≤
        ((n - 2).choose k : ℝ) * (c / (n : ℝ)) ^ k := by
    have hch_eq : ((n - 2).choose k : ℝ) * (Nat.factorial k : ℝ) =
        ((n - 2).descFactorial k : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
    have hdesc : ((n - 2 - k : ℕ) : ℝ) ^ k ≤ ((n - 2).descFactorial k : ℝ) := by
      exact_mod_cast descFactorial_ge_sub_pow (n - 2) k (by omega)
    have h1 : (((n - 2 - k : ℕ) : ℝ)) ^ k /
          (Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) ≤
        ((n - 2).choose k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (((n - 2 - k : ℕ) : ℝ)) ^ k ≤ ((n - 2).descFactorial k : ℝ) := hdesc
        _ = ((n - 2).choose k : ℝ) * (Nat.factorial k : ℝ) := hch_eq.symm
        _ ≤ ((n - 2).choose k : ℝ) *
              (Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
            mul_le_mul_of_nonneg_left (factorial_le_exp_mul_succ_mul_pow k) (Nat.cast_nonneg _)
    refine (le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (c / (n : ℝ)) ^ k))
    rw [div_pow, div_pow, div_pow, div_pow]
    field_simp [hn_pos.ne', hk_pos.ne', (Real.exp_pos 1).ne']
    ring
  have hlog_exp : ℓ ≤ L - Real.log ((k + 1 : ℕ) : ℝ) -
      (k : ℝ) * Real.log ((k : ℝ) / (Real.exp 1 * c)) := by
    have hlog_k1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log 4 + ℓ := by
      have hle : ((k + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
      have hlog_le := Real.log_le_log (by positivity) hle
      rwa [Real.log_mul (by norm_num) hL_pos.ne'] at hlog_le
    have hlog_k_ub : Real.log ((k : ℝ) / (Real.exp 1 * c)) ≤ ℓ - ℓ₃ + C₁ := by
      have hlog_F : Real.log F ≤ ℓ - ℓ₃ := by
        have := Real.log_le_log (by linarith) hF_le_Lll
        rwa [Real.log_div hL_pos.ne' hll.ne'] at this
      have hlog_2F := Real.log_le_log hk_pos (by linarith : (k : ℝ) ≤ 2 * F)
      rw [Real.log_mul (by norm_num) (by linarith)] at hlog_2F
      rw [Real.log_div hk_pos.ne' hec_pos.ne']
      dsimp only [C₁]; linarith
    have hlog_k_nn : 0 ≤ Real.log ((k : ℝ) / (Real.exp 1 * c)) := by
      rw [Real.log_nonneg_iff (div_pos hk_pos hec_pos), one_le_div hec_pos]; linarith
    have hC_pos : 0 ≤ ℓ - ℓ₃ + C₁ := by
      have : ℓ₃ ≤ ℓ / 4 := by linarith [(div_lt_iff₀ hll).mp hrat]
      linarith [neg_abs_le C₁, abs_nonneg C₁]
    have hprod_ub : (k : ℝ) * Real.log ((k : ℝ) / (Real.exp 1 * c)) ≤
        F * (ℓ - ℓ₃ + C₁) + (ℓ - ℓ₃ + C₁) := by
      have := mul_le_mul hk_lt_F1.le hlog_k_ub hlog_k_nn (by linarith)
      linarith
    have halg : L - F * (ℓ - ℓ₃ + C₁) =
        (L / ℓ) * (4 * ℓ₃ - 3 * ℓ₃ * (ℓ₃ / ℓ) - C₁ + 3 * C₁ * (ℓ₃ / ℓ)) := by
      dsimp only [F, ℓ₃, ℓ, L]; rw [friezeKaronskiLower_def]
      have hll_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll.ne'
      field_simp [hll_ne]; ring
    have hinner3 : 3 * ℓ₃ ≤ 4 * ℓ₃ - 3 * ℓ₃ * (ℓ₃ / ℓ) - C₁ + 3 * C₁ * (ℓ₃ / ℓ) := by
      have h1 : 3 * ℓ₃ * (ℓ₃ / ℓ) ≤ 3 / 4 * ℓ₃ := by
        nlinarith [(div_lt_iff₀ hll).mp hrat]
      have h2 : |C₁ * (ℓ₃ / ℓ)| ≤ |C₁| * (1 / 4) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hlll.le hll.le)]
        exact mul_le_mul_of_nonneg_left hrat.le (abs_nonneg _)
      have h3 : -(1 / 4 : ℝ) * |C₁| ≤ C₁ * (ℓ₃ / ℓ) := by
        linarith [neg_abs_le (C₁ * (ℓ₃ / ℓ))]
      have : 3 * C₁ * (ℓ₃ / ℓ) = 3 * (C₁ * (ℓ₃ / ℓ)) := mul_assoc _ _ _
      linarith only [h1, h3, le_abs_self C₁, hlll_big, this]
    have hbig : 12 * ℓ * ℓ₃ ≤
        (L / ℓ) * (4 * ℓ₃ - 3 * ℓ₃ * (ℓ₃ / ℓ) - C₁ + 3 * C₁ * (ℓ₃ / ℓ)) :=
      calc 12 * ℓ * ℓ₃ = (4 * ℓ) * (3 * ℓ₃) := by ring
        _ ≤ _ := mul_le_mul hLll_ge_4ll hinner3 (by positivity) (by positivity)
    have h12 : ℓ + (ℓ - ℓ₃ + C₁) + (Real.log 4 + ℓ) ≤ 12 * ℓ * ℓ₃ := by
      have h3l : 3 * ℓ + (|C₁| + Real.log 4) ≤ 4 * ℓ := by
        linarith only [hll_big, abs_nonneg C₁]
      have h12' : 4 * ℓ ≤ 12 * ℓ * ℓ₃ := by
        nlinarith only [hlll_big, hll, abs_nonneg C₁]
      linarith only [h3l, h12', le_abs_self C₁, hlll]
    linarith only [hlog_k1, hprod_ub, halg, hbig, h12]
  have hterm_main :
      Real.exp (-1) * Real.exp ℓ ≤
        (n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) * (Real.exp 1 * c / (k : ℝ)) ^ k := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hrpow : (Real.exp 1 * c / (k : ℝ)) ^ k =
        Real.exp (-((k : ℝ) * Real.log ((k : ℝ) / (Real.exp 1 * c)))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hec_pos hk_pos),
        ← inv_div (k : ℝ) (Real.exp 1 * c), Real.log_inv]
      congr 1; ring
    have hrew : (n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) * (Real.exp 1 * c / (k : ℝ)) ^ k =
        Real.exp (-1 + (L - Real.log ((k + 1 : ℕ) : ℝ) -
          (k : ℝ) * Real.log ((k : ℝ) / (Real.exp 1 * c)))) := by
      rw [hrpow]
      have h1 : (n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) =
          Real.exp L * Real.exp (-1) * Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) := by
        rw [Real.exp_log hn_pos, Real.exp_neg, Real.exp_neg, Real.exp_log hk1_pos,
          div_eq_mul_inv, mul_inv]; ring
      rw [h1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hrew, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_exp) (Real.exp_pos _).le
  rw [binomial_real_singleton]
  calc Real.exp (-(2 * c + 1)) * Real.exp (-(2 * (2 * L) * (2 * L + 2) / (n : ℝ))) * Real.exp ℓ
      = Real.exp (-2 * c) * Real.exp (-(2 * (2 * L) * (2 * L + 2) / (n : ℝ))) *
          (Real.exp (-1) * Real.exp ℓ) := by
          simp only [← Real.exp_add]; congr 1; ring
    _ ≤ (1 - (sparseProb c n : ℝ)) ^ (n - 1 - k) * (((n - 2 - k : ℕ) : ℝ) / (n : ℝ)) ^ k *
          ((n : ℝ) / (Real.exp 1 * ((k + 1 : ℕ) : ℝ)) * (Real.exp 1 * c / (k : ℝ)) ^ k) :=
        mul_le_mul (mul_le_mul h1sub_p hsub_pow (Real.exp_pos _).le
            (pow_nonneg (sub_nonneg.mpr (sparseProb c n).2.2) _))
          hterm_main (by positivity)
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr (sparseProb c n).2.2) _) (by positivity))
    _ = (n : ℝ) * (1 - (sparseProb c n : ℝ)) ^ (n - 1 - k) *
          ((1 / (Real.exp 1 * ((k + 1 : ℕ) : ℝ))) * (((n - 2 - k : ℕ) : ℝ) / (n : ℝ)) ^ k *
            (Real.exp 1 * c / (k : ℝ)) ^ k) := by ring
    _ ≤ (n : ℝ) * (1 - (sparseProb c n : ℝ)) ^ (n - 1 - k) *
          (((n - 2).choose k : ℝ) * (c / (n : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hchoose_lb
          (mul_nonneg hn_pos.le (pow_nonneg (sub_nonneg.mpr (sparseProb c n).2.2) _))
    _ = (n : ℝ) * ((1 - (sparseProb c n : ℝ)) *
          (((n - 2).choose k : ℝ) * (sparseProb c n : ℝ) ^ k *
            (1 - (sparseProb c n : ℝ)) ^ (n - 2 - k))) := by
        rw [hp, show n - 1 - k = (n - 2 - k) + 1 by omega, pow_succ]; ring

/-- **Frieze–Karoński Lower Bound**: w.h.p.
$\frac{\log n}{\log\log n}\left(1 - \frac{3\log\log\log n}{\log\log n}\right) \le
\Delta(G_{n, c/n})$. -/
theorem holdsWhp_lower_le_maxDeg {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ friezeKaronskiLower n ≤ (maxDeg G : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hlog_sq_n : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real
          {G : SimpleGraph (Fin n) | ¬ (friezeKaronskiLower n ≤ (maxDeg G : ℝ))} ≤
        Real.exp (2 * c + 1) *
          Real.exp (2 * (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 2) / (n : ℝ)) *
          Real.exp (-Real.log (Real.log (n : ℝ))) +
        2 * (sparseProb c n : ℝ) / (1 - (sparseProb c n : ℝ)) +
        2 * (2 * Real.log (n : ℝ)) ^ 2 / ((n : ℝ) / 2) ^ 2 / (c / (n : ℝ)) := by
    have hp_lt_half : ∀ᶠ n : ℕ in atTop, (sparseProb c n : ℝ) ≤ 1 / 2 := by
      filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (⌈2 * c⌉₊ + 1)] with
        n hp hn
      rw [hp, div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      have : 2 * c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * c⌉₊ ≤ n))
      linarith
    filter_upwards [eventually_sparseProb_coe_eq hc, hp_lt_half, lower_tail_binom_point_bound hc,
      eventually_ge_atTop (8 : ℕ)] with n hp hphalf hpt hn8
    obtain ⟨hk_ge1, hk_le_2L, hk_le_n2, hn_half_le, hnq_lower⟩ := hpt
    set L : ℝ := Real.log (n : ℝ)
    set k : ℕ := ⌈friezeKaronskiLower n⌉₊
    set p_r : ℝ := (sparseProb c n : ℝ)
    set a := Bin(n - 2, sparseProb c n).real {k}
    set b := Bin(n - 2, sparseProb c n).real {k - 1}
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1p_pos : 0 < 1 - p_r := by linarith
    have hp_pos : 0 < p_r := by rw [hp]; positivity
    have ha_pos : 0 < a := by
      dsimp only [a]; rw [binomial_real_singleton]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hp_pos k))
        (pow_pos h1p_pos _)
    have hnq_pos : 0 < (n : ℝ) * ((1 - p_r) * a) := lt_of_lt_of_le (by positivity) hnq_lower
    classical
    let A : Fin n → Set (SimpleGraph (Fin n)) := fun v ↦ {G | deg G v = k}
    let Y : SimpleGraph (Fin n) → ℝ := fun G ↦
      ∑ v : Fin n, (A v).indicator (1 : SimpleGraph (Fin n) → ℝ) G
    have hA_meas : ∀ v ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (A v) := fun _ _ ↦
      (Set.toFinite _).measurableSet
    have hY_Lp : MemLp Y 2 (sparseGnp c n) :=
      memLp_finsetSum Finset.univ fun v hv ↦
        (memLp_const (μ := sparseGnp c n) (p := 2) (1 : ℝ)).indicator
          (hA_meas v hv).nullMeasurableSet
    have hsingle : ∀ v : Fin n,
        (sparseGnp c n).real (A v) = Bin(n - 1, sparseProb c n).real {k} := fun v ↦ by
      have hlaw : HasLaw (fun G : SimpleGraph (Fin n) ↦ deg G v)
          Bin(n - 1, sparseProb c n) (sparseGnp c n) := by
        simpa [sparseGnp_def, deg_eq_degree] using
          (SimpleGraph.hasLaw_degree_binomialRandom v (sparseProb c n) :
            HasLaw (fun G : SimpleGraph (Fin n) ↦ G.degree v)
              Bin(Fintype.card (Fin n) - 1, sparseProb c n) G(Fin n, sparseProb c n))
      exact hlaw.measureReal_eq (measurableSet_singleton k)
    have hEY : ∫ G, Y G ∂sparseGnp c n = (n : ℝ) * Bin(n - 1, sparseProb c n).real {k} := by
      have hsum_int : ∫ G, Y G ∂sparseGnp c n = ∑ v : Fin n, (sparseGnp c n).real (A v) := by
        dsimp only [Y]
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        exact Finset.sum_congr rfl fun v _ ↦ integral_indicator_one (hA_meas v (Finset.mem_univ v))
      rw [hsum_int]
      simp_rw [hsingle, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hEY_ge : (n : ℝ) * ((1 - p_r) * a) ≤ ∫ G, Y G ∂sparseGnp c n := by
      have hq_ge : (1 - p_r) * a ≤ Bin(n - 1, sparseProb c n).real {k} := by
        have hkm : k = (k - 1) + 1 := by omega
        have hn1m : n - 1 = (n - 2) + 1 := by omega
        dsimp only [a, p_r]
        rw [hkm, hn1m, binomial_real_singleton_succ]
        linarith [mul_nonneg (sparseProb c n).2.1
          (measureReal_nonneg : 0 ≤ Bin(n - 2, sparseProb c n).real {k - 1})]
      rw [hEY]
      exact mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg _)
    have hEY_pos : 0 < ∫ G, Y G ∂sparseGnp c n := lt_of_lt_of_le hnq_pos hEY_ge
    have hsub : {G : SimpleGraph (Fin n) | ¬ (friezeKaronskiLower n ≤ (maxDeg G : ℝ))} ⊆
        {G : SimpleGraph (Fin n) | Y G = 0} := by
      intro G hG
      rw [Set.mem_ofPred_eq, not_le] at hG
      have hmax_lt : maxDeg G < k := Nat.cast_lt.mp (hG.trans_le (Nat.le_ceil _))
      dsimp only [Y]; rw [Set.mem_ofPred_eq]
      exact Finset.sum_eq_zero fun v _ ↦ Set.indicator_of_notMem
        (fun hv ↦ by
          have hv' : deg G v = k := hv
          exact (deg_le_maxDeg G v).not_gt (hv' ▸ hmax_lt))
        _
    have hcheb :
        (sparseGnp c n).real
            {G : SimpleGraph (Fin n) | ¬ (friezeKaronskiLower n ≤ (maxDeg G : ℝ))} ≤
          Var[Y; sparseGnp c n] / (∫ G, Y G ∂sparseGnp c n) ^ 2 :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        (measureReal_eq_zero_le_variance_div_sq hY_Lp
          (Eventually.of_forall fun G ↦ Finset.sum_nonneg fun v _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G)
          hEY_pos)
    have hvar_le : Var[Y; sparseGnp c n] ≤
        (∫ G, Y G ∂sparseGnp c n) + (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) := by
      have hvar0 : Var[Y; sparseGnp c n] ≤
          (∑ v : Fin n, (sparseGnp c n).real (A v)) +
            (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ u),
              ((sparseGnp c n).real (A u ∩ A v) -
                (sparseGnp c n).real (A u) * (sparseGnp c n).real (A v))) := by
        have hraw := variance_sum_indicator_one_le (P := sparseGnp c n) Finset.univ hA_meas
        have hlhs : Var[Y; sparseGnp c n] =
            Var[fun ω ↦ ∑ i ∈ Finset.univ, (A i).indicator (1 : SimpleGraph (Fin n) → ℝ) ω;
              sparseGnp c n] := by
          dsimp only [Y]
        rw [hlhs]
        refine hraw.trans_eq ?_
        congr 1
        exact Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
      have hsum_cov :
          (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ u),
            ((sparseGnp c n).real (A u ∩ A v) -
              (sparseGnp c n).real (A u) * (sparseGnp c n).real (A v))) ≤
            (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) := by
        have hcov_nn : 0 ≤ p_r * (1 - p_r) * (a - b) ^ 2 :=
          mul_nonneg (mul_nonneg hp_pos.le h1p_pos.le) (sq_nonneg _)
        have hcov_eq : ∀ u : Fin n, ∀ v ∈ Finset.univ.filter (fun v ↦ v ≠ u),
            (sparseGnp c n).real (A u ∩ A v) -
              (sparseGnp c n).real (A u) * (sparseGnp c n).real (A v) =
              p_r * (1 - p_r) * (a - b) ^ 2 := fun u v hv ↦ by
          have hk1 : k = (k - 1) + 1 := by omega
          have hcov := binomialRandom_real_deg_cov (V := Fin n) (by simpa using (by omega : 2 ≤ n))
            (Finset.mem_filter.mp hv).2.symm (k - 1) (sparseProb c n)
          simpa [A, a, b, p_r, sparseGnp_def, ← hk1] using hcov
        calc ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ u), _
            = ∑ u : Fin n, ∑ _v ∈ Finset.univ.filter (fun v ↦ v ≠ u),
                (p_r * (1 - p_r) * (a - b) ^ 2) :=
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl (hcov_eq u)
          _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (p_r * (1 - p_r) * (a - b) ^ 2) :=
              Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ ↦ hcov_nn
          _ = (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have hsum_mean : ∑ v : Fin n, (sparseGnp c n).real (A v) = ∫ G, Y G ∂sparseGnp c n := by
        simp_rw [hsingle, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hEY]
      rw [hsum_mean] at hvar0
      exact hvar0.trans (add_le_add le_rfl hsum_cov)
    have hterm1 : (∫ G, Y G ∂sparseGnp c n) / (∫ G, Y G ∂sparseGnp c n) ^ 2 ≤
        Real.exp (2 * c + 1) * Real.exp (2 * (2 * L) * (2 * L + 2) / (n : ℝ)) *
          Real.exp (-Real.log (Real.log (n : ℝ))) := by
      rw [sq, div_mul_cancel_left₀ hEY_pos.ne']
      calc (∫ G, Y G ∂sparseGnp c n)⁻¹ ≤ ((n : ℝ) * ((1 - p_r) * a))⁻¹ :=
            inv_anti₀ hnq_pos hEY_ge
        _ ≤ (Real.exp (-(2 * c + 1)) * Real.exp (-(2 * (2 * L) * (2 * L + 2) / (n : ℝ))) *
              Real.exp (Real.log (Real.log (n : ℝ))))⁻¹ :=
            inv_anti₀ (by positivity) hnq_lower
        _ = _ := by
            rw [mul_inv, mul_inv, Real.exp_neg, Real.exp_neg, Real.exp_neg, inv_inv, inv_inv]
    have hterm2 :
        (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) / (∫ G, Y G ∂sparseGnp c n) ^ 2 ≤
          2 * p_r / (1 - p_r) + 2 * (2 * L) ^ 2 / ((n : ℝ) / 2) ^ 2 / (c / (n : ℝ)) := by
      have hsq_le : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
      have hden_pos : 0 < ((n - 1 - k : ℕ) : ℝ) := by linarith
      have hratio_ab : b = (k : ℝ) * (1 - p_r) / (((n - 1 - k : ℕ) : ℝ) * p_r) * a := by
        have hrat_eq := binomial_real_singleton_ratio (m := n - 2) (k := k - 1) (by omega)
          (sparseProb c n)
        rw [show (k - 1) + 1 = k by omega, show n - 2 - (k - 1) = n - 1 - k by omega] at hrat_eq
        calc b = (((n - 1 - k : ℕ) : ℝ) * p_r * b) / (((n - 1 - k : ℕ) : ℝ) * p_r) := by
              field_simp [hden_pos.ne', hp_pos.ne']
          _ = ((k : ℝ) * (1 - p_r) * a) / (((n - 1 - k : ℕ) : ℝ) * p_r) := by rw [hrat_eq]
          _ = _ := by ring
      have h1 : (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) / (∫ G, Y G ∂sparseGnp c n) ^ 2 ≤
          p_r * (1 - p_r) * (2 * a ^ 2 + 2 * b ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) := by
        calc _ ≤ (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (2 * a ^ 2 + 2 * b ^ 2)) /
                ((n : ℝ) * ((1 - p_r) * a)) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hp_pos.le h1p_pos.le))
                  (sq_nonneg _))
                (by positivity) (pow_le_pow_left₀ hnq_pos.le hEY_ge 2)
          _ = _ := by field_simp [hn_pos.ne']
      have ha_part : p_r * (1 - p_r) * (2 * a ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) =
          2 * p_r / (1 - p_r) := by field_simp [h1p_pos.ne', ha_pos.ne']
      have hb_part : p_r * (1 - p_r) * (2 * b ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) ≤
          2 * (2 * L) ^ 2 / ((n : ℝ) / 2) ^ 2 / (c / (n : ℝ)) := by
        have heq_b : p_r * (1 - p_r) * (2 * b ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) =
            2 * (1 - p_r) * (k : ℝ) ^ 2 / ((n - 1 - k : ℕ) : ℝ) ^ 2 / p_r := by
          rw [hratio_ab]; field_simp [h1p_pos.ne', ha_pos.ne', hden_pos.ne', hp_pos.ne']
        rw [heq_b, hp]
        refine div_le_div_of_nonneg_right (div_le_div₀ (by positivity) ?_ (by positivity)
          (pow_le_pow_left₀ (by positivity) hn_half_le 2)) (by positivity)
        calc 2 * (1 - c / (n : ℝ)) * (k : ℝ) ^ 2 ≤ 2 * 1 * (2 * L) ^ 2 := by
              gcongr
              linarith [show 0 ≤ c / (n : ℝ) by positivity]
          _ = 2 * (2 * L) ^ 2 := by ring
      calc _ ≤ p_r * (1 - p_r) * (2 * a ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) +
              p_r * (1 - p_r) * (2 * b ^ 2) / ((1 - p_r) ^ 2 * a ^ 2) :=
            h1.trans_eq (by ring)
        _ ≤ _ := by rw [ha_part]; linarith
    calc (sparseGnp c n).real {G | ¬ (friezeKaronskiLower n ≤ (maxDeg G : ℝ))}
        ≤ Var[Y; sparseGnp c n] / (∫ G, Y G ∂sparseGnp c n) ^ 2 := hcheb
      _ ≤ ((∫ G, Y G ∂sparseGnp c n) + (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2)) /
            (∫ G, Y G ∂sparseGnp c n) ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
      _ = (∫ G, Y G ∂sparseGnp c n) / (∫ G, Y G ∂sparseGnp c n) ^ 2 +
            (n : ℝ) ^ 2 * (p_r * (1 - p_r) * (a - b) ^ 2) / (∫ G, Y G ∂sparseGnp c n) ^ 2 := by
          ring
      _ ≤ _ := (add_le_add hterm1 hterm2).trans_eq (by dsimp only [L, p_r]; ring)
  have hp_zero : Tendsto (fun n : ℕ ↦ (sparseProb c n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr'
      ((eventually_sparseProb_coe_eq hc).mono fun _ h ↦ h.symm)
  have hterm1_lim : Tendsto (fun n : ℕ ↦
      Real.exp (2 * c + 1) *
        Real.exp (2 * (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 2) / (n : ℝ)) *
        Real.exp (-Real.log (Real.log (n : ℝ)))) atTop (nhds 0) := by
    have hexp_mid : Tendsto (fun n : ℕ ↦
        Real.exp (2 * (2 * Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 2) / (n : ℝ)))
        atTop (nhds (Real.exp 0)) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hln : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
          Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
      have h1 := ((tendsto_const_nhds (x := (8 : ℝ))).mul hlog_sq_n).add
        ((tendsto_const_nhds (x := (8 : ℝ))).mul hln)
      rw [mul_zero, add_zero] at h1
      exact h1.congr fun n ↦ by ring
    simpa using ((tendsto_const_nhds.mul hexp_mid).mul
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr tendsto_log_log_atTop)))
  have hterm2_lim :
      Tendsto (fun n : ℕ ↦ 2 * (sparseProb c n : ℝ) / (1 - (sparseProb c n : ℝ)))
        atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hp_zero |>.div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero) (by norm_num)
    simpa [Pi.div_def] using h
  have hterm3_lim :
      Tendsto (fun n : ℕ ↦ 2 * (2 * Real.log (n : ℝ)) ^ 2 / ((n : ℝ) / 2) ^ 2 / (c / (n : ℝ)))
        atTop (nhds 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (32 / c) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
        atTop (nhds ((32 / c) * 0)) := tendsto_const_nhds.mul hlog_sq_n
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne, hc.ne']; ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (by simpa using (hterm1_lim.add hterm2_lim).add hterm3_lim)

/-! ### 5. Combined Bounds, `\eqref{DV}` Power Bounds, and Asymptotics -/

/-- **Combined Frieze–Karoński Maximum-Degree Concentration**: w.h.p.
`friezeKaronskiLower n ≤ maxDeg G ≤ friezeKaronskiUpper n`. -/
theorem holdsWhp_friezeKaronski_maxDeg {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      friezeKaronskiLower n ≤ (maxDeg G : ℝ) ∧ (maxDeg G : ℝ) ≤ friezeKaronskiUpper n) :=
  (holdsWhp_lower_le_maxDeg hc).and (holdsWhp_maxDeg_le_upper hc)

private lemma rpow_self_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x ^ x ≤ y ^ y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hy_pos]
  exact Real.exp_le_exp.mpr
    (mul_le_mul (Real.log_le_log hx_pos hxy) hxy (by linarith) (Real.log_nonneg (hx.trans hxy)))

/-- **Equation `\eqref{DV}`**: w.h.p. $n^{1 - \theta(n)} \le \Delta(G)^{\Delta(G)} \le
n^{1 + \theta(n)}$ where $\theta(n) = \frac{4 \log\log\log n}{\log\log n}$. -/
theorem holdsWhp_dv_pow_bounds {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      (n : ℝ) ^ (1 - thetaParam n) ≤ (maxDeg G : ℝ) ^ (maxDeg G : ℝ) ∧
        (maxDeg G : ℝ) ^ (maxDeg G : ℝ) ≤ (n : ℝ) ^ (1 + thetaParam n)) := by
  refine (holdsWhp_friezeKaronski_maxDeg hc).mono_eventually ?_
  have hF_big := tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 1
  have hratio := (tendsto_order.mp tendsto_log_log_log_div_log_log_zero).2
    (1 / 6 : ℝ) (by norm_num)
  have hlll_big := tendsto_log_log_log_atTop.eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos,
    eventually_log_log_log_pos, hF_big, hratio, hlll_big] with
    n hn2 hll hlll hF1 hrat hlll2 G ⟨hlo, hhi⟩
  set L : ℝ := Real.log (n : ℝ)
  set ℓ : ℝ := Real.log L
  set ℓ₃ : ℝ := Real.log ℓ
  set u : ℝ := ℓ₃ / ℓ
  set F₁ : ℝ := friezeKaronskiLower n
  set F₂ : ℝ := friezeKaronskiUpper n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have hu_pos : 0 < u := div_pos hlll hll
  have hu_le : u ≤ 1 / 6 := hrat.le
  have h1m3u_pos : 0 < 1 - 3 * u := by linarith
  have h1p3u_pos : 0 < 1 + 3 * u := by linarith
  have hlog_lower : (1 - thetaParam n) * L ≤ F₁ * Real.log F₁ := by
    have hlog_1m3u : -6 * u ≤ Real.log (1 - 3 * u) := by
      linarith [log_one_sub_ge_neg_two_mul (x := 3 * u) (by positivity) (by linarith)]
    have hF₁_eq : F₁ = (L / ℓ) * (1 - 3 * u) := by
      dsimp only [F₁, u, ℓ₃, ℓ, L]; rw [friezeKaronskiLower_def]; ring
    have hlog_F₁ : ℓ - ℓ₃ - 6 * u ≤ Real.log F₁ := by
      rw [hF₁_eq, Real.log_mul (div_pos hL_pos hll).ne' h1m3u_pos.ne',
        Real.log_div hL_pos.ne' hll.ne']
      linarith
    have hdiff : F₁ * (ℓ - ℓ₃ - 6 * u) - (1 - thetaParam n) * L =
        (L / ℓ) * (3 * u * (ℓ₃ - 2) + 18 * u ^ 2) := by
      dsimp only [F₁, u, ℓ₃, ℓ, L]
      rw [friezeKaronskiLower_def, thetaParam_def]
      have hll_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll.ne'
      field_simp [hll_ne]; ring
    have : 0 ≤ (L / ℓ) * (3 * u * (ℓ₃ - 2) + 18 * u ^ 2) := by
      have : 0 ≤ ℓ₃ - 2 := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_left hlog_F₁ (by linarith : 0 ≤ F₁)]
  have hlog_upper : F₂ * Real.log F₂ ≤ (1 + thetaParam n) * L := by
    have hlog_1p3u : Real.log (1 + 3 * u) ≤ 3 * u := by
      linarith [Real.log_le_sub_one_of_pos h1p3u_pos]
    have hF₂_eq : F₂ = (L / ℓ) * (1 + 3 * u) := by
      dsimp only [F₂, u, ℓ₃, ℓ, L]; rw [friezeKaronskiUpper_def]; ring
    have hlog_F₂ : Real.log F₂ ≤ ℓ - ℓ₃ + 3 * u := by
      rw [hF₂_eq, Real.log_mul (div_pos hL_pos hll).ne' h1p3u_pos.ne',
        Real.log_div hL_pos.ne' hll.ne']
      linarith
    have hF₂_nn : 0 ≤ F₂ := by dsimp only [F₂]; rw [friezeKaronskiUpper_def]; positivity
    have hdiff : (1 + thetaParam n) * L - F₂ * (ℓ - ℓ₃ + 3 * u) =
        (L / ℓ) * (2 * ℓ₃ + 3 * u * (ℓ₃ - 1 - 3 * u)) := by
      dsimp only [F₂, u, ℓ₃, ℓ, L]
      rw [friezeKaronskiUpper_def, thetaParam_def]
      have hll_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll.ne'
      field_simp [hll_ne]; ring
    have : 0 ≤ (L / ℓ) * (2 * ℓ₃ + 3 * u * (ℓ₃ - 1 - 3 * u)) := by
      have : 0 ≤ ℓ₃ - 1 - 3 * u := by linarith
      positivity
    linarith [mul_le_mul_of_nonneg_left hlog_F₂ hF₂_nn]
  have hF₁_pow : (n : ℝ) ^ (1 - thetaParam n) ≤ F₁ ^ F₁ := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by linarith : 0 < F₁)]
    exact Real.exp_le_exp.mpr (by linarith [hlog_lower])
  have hF₂_pow : F₂ ^ F₂ ≤ (n : ℝ) ^ (1 + thetaParam n) := by
    rw [Real.rpow_def_of_pos (by linarith [hF1, hlo, hhi] : 0 < F₂), Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by linarith [hlog_upper])
  exact ⟨hF₁_pow.trans (rpow_self_mono hF1 hlo),
    (rpow_self_mono (hF1.trans hlo) hhi).trans hF₂_pow⟩

/-- **Asymptotic Equivalence for Maximum Degree**: for every $\varepsilon > 0$, w.h.p.
$|\Delta(G_{n, c/n}) / (\log n / \log\log n) - 1| \le \varepsilon$. -/
theorem holdsWhp_maxDeg_asymp {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HoldsWhp c (fun n G ↦
      |(maxDeg G : ℝ) / (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) - 1| ≤ ε) := by
  refine (holdsWhp_friezeKaronski_maxDeg hc).mono_eventually ?_
  have hrat := (tendsto_order.mp tendsto_log_log_log_div_log_log_zero).2 (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_log_log_pos, hrat] with
    n hn2 hll hlt G ⟨hlo, hhi⟩
  set q : ℝ := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  set r : ℝ := 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))
  have hq : 0 < q := div_pos (Real.log_pos (by exact_mod_cast hn2)) hll
  have hlo' : 1 - r ≤ (maxDeg G : ℝ) / q := by
    rw [le_div_iff₀ hq]
    linarith [show (1 - r) * q = friezeKaronskiLower n by
      rw [friezeKaronskiLower_def]; dsimp only [q, r]; ring]
  have hhi' : (maxDeg G : ℝ) / q ≤ 1 + r := by
    rw [div_le_iff₀ hq]
    linarith [show (1 + r) * q = friezeKaronskiUpper n by
      rw [friezeKaronskiUpper_def]; dsimp only [q, r]; ring]
  have hr_le : r ≤ ε := by dsimp only [r]; rw [mul_div_assoc]; linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Eventual Positivity of Maximum Degree**: w.h.p. $1 \le \Delta(G_{n, c/n})$. -/
theorem holdsWhp_one_le_maxDeg {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun _ G ↦ 1 ≤ maxDeg G) := by
  refine (holdsWhp_lower_le_maxDeg hc).mono_eventually ?_
  filter_upwards [tendsto_friezeKaronskiLower_atTop.eventually_ge_atTop 1] with _n hn G hG
  exact Nat.one_le_cast.mp (hn.trans hG)

end Papers.arxiv_2312_03563
