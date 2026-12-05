module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12600.AlgorithmCore

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential

/-!
# First-Order Global Convergence of the Explicit and Implicit Volterra Methods (§4)

Formalization of the first-order convergence premise of Section 4 of J. S. C. Prentice,
*"Stability analysis of an implicit and explicit numerical method for Volterra integro-differential
equations with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600`), under standard Lean axioms:

1. Discrete Gronwall inequality (`discrete_gronwall_bound`), derived from
   `discrete_gronwall_step_affine_pow`.
2. $O(h)$ global error bounds for the explicit method (`explicitVolterraSeq_firstOrder_error`
   and `explicitVolterraSeq_firstOrder_error_of_isVolterraIntegroDiffSolOn`) and the implicit
   method (`implicitVolterraTrajectory_firstOrder_error`).
3. Concrete non-vacuity witness `firstOrder_convergence_witness`.
-/

public section

namespace Papers.arxiv_2306_12600

open MeasureTheory PaperLib Set
open scoped Nat

/-! ### 1. Discrete Gronwall Inequality and First-Order Convergence (§4) -/

section FirstOrderConvergence

/-- Discrete Gronwall inequality: if `e 0 = 0` and `e (i + 1) ≤ (1 + h * L) * e i + C * h ^ 2`
for all `i < N` with `0 < h`, `0 < L`, `0 ≤ C`, then
`e i ≤ (C / L) * (Real.exp ((i : ℝ) * h * L) - 1) * h` for all `i ≤ N`. -/
theorem discrete_gronwall_bound (e : ℕ → ℝ) (N : ℕ) (h L C : ℝ)
    (hh : 0 < h) (hL : 0 < L) (hC : 0 ≤ C) (he0 : e 0 = 0)
    (hstep : ∀ i, i < N → e (i + 1) ≤ (1 + h * L) * e i + C * h ^ 2) :
    ∀ i, i ≤ N → e i ≤ (C / L) * (Real.exp ((i : ℝ) * h * L) - 1) * h := by
  intro i hi
  have h1L : 0 ≤ 1 + h * L := by positivity
  have hgron := discrete_gronwall_step_affine_pow (E := e) (a := h * L) (b := C * h ^ 2)
    h1L hstep i hi
  rw [he0, mul_zero, zero_add] at hgron
  have hhL_pos : 0 < h * L := mul_pos hh hL
  have hgeom : (∑ j ∈ Finset.range i, (1 + h * L) ^ j) * (h * L) = (1 + h * L) ^ i - 1 := by
    simpa [add_sub_cancel_left] using geom_sum_mul (1 + h * L) i
  have hsum : ∑ j ∈ Finset.range i, (1 + h * L) ^ j = ((1 + h * L) ^ i - 1) / (h * L) :=
    eq_div_of_mul_eq hhL_pos.ne' hgeom
  have hexp : (1 + h * L) ^ i ≤ Real.exp ((i : ℝ) * h * L) := by
    have h1 : 1 + h * L ≤ Real.exp (h * L) := by linarith [Real.add_one_le_exp (h * L)]
    calc (1 + h * L) ^ i
        ≤ Real.exp (h * L) ^ i := pow_le_pow_left₀ h1L h1 i
      _ = Real.exp ((i : ℝ) * (h * L)) := by rw [← Real.exp_nsmul, nsmul_eq_mul]
      _ = Real.exp ((i : ℝ) * h * L) := by ring_nf
  calc e i
      ≤ C * h ^ 2 * ∑ j ∈ Finset.range i, (1 + h * L) ^ j := hgron
    _ = C * h ^ 2 * (((1 + h * L) ^ i - 1) / (h * L)) := by rw [hsum]
    _ = (C / L) * ((1 + h * L) ^ i - 1) * h := by field_simp [hh.ne', hL.ne']
    _ ≤ (C / L) * (Real.exp ((i : ℝ) * h * L) - 1) * h := by gcongr

private noncomputable def runningMaxErr (e : ℕ → ℝ) (i : ℕ) : ℝ :=
  Finset.sup' (Finset.range (i + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ i)⟩ e

private lemma runningMaxErr_zero (e : ℕ → ℝ) : runningMaxErr e 0 = e 0 := by
  simp [runningMaxErr]

private lemma le_runningMaxErr {e : ℕ → ℝ} {j i : ℕ} (hji : j ≤ i) :
    e j ≤ runningMaxErr e i :=
  Finset.le_sup' e (Finset.mem_range.mpr (Nat.lt_succ_of_le hji))

private lemma runningMaxErr_succ_le {e : ℕ → ℝ} {i : ℕ} {B : ℝ}
    (h1 : runningMaxErr e i ≤ B) (h2 : e (i + 1) ≤ B) : runningMaxErr e (i + 1) ≤ B := by
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
  · exact (le_runningMaxErr (Nat.lt_succ_iff.mp hlt)).trans h1
  · exact h2

private lemma nonneg_of_abs_le {x M : ℝ} (h : |x| ≤ M) : 0 ≤ M :=
  (abs_nonneg x).trans h

private lemma abs_five_term_le (a b c d r : ℝ) :
    |a + b + c + d - r| ≤ |a| + |b| + |c| + |d| + |r| := by
  calc |a + b + c + d - r|
      ≤ |a + b + c + d| + |r| := abs_sub _ _
    _ ≤ |a + b + c| + |d| + |r| := by gcongr; exact abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| + |r| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| + |r| := by gcongr; exact abs_add_le _ _

private lemma implicit_step_elim {e_next R θ : ℝ}
    (he0 : 0 ≤ e_next) (hθ0 : 0 ≤ θ) (hθhalf : θ ≤ 1 / 2) (he : e_next ≤ R + θ * e_next) :
    e_next ≤ (1 + 2 * θ) * R := by
  have h1 : (1 - θ) * e_next ≤ R := by linarith
  have h2 : 1 ≤ (1 - θ) * (1 + 2 * θ) := by nlinarith
  nlinarith

private lemma implicit_coeff_bound {h d Lf LK Cloc b E : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (hhd : h ≤ d) (hLf : 0 ≤ Lf) (hLK : 0 ≤ LK) (hCloc : 0 ≤ Cloc)
    (hθhalf : h * Lf + (h ^ 2 / 2) * LK ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb : b ≤ h * (2 * d * LK)) (hE : 0 ≤ E) :
    (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * ((1 + b) * E + (Cloc / 2) * h ^ 2) ≤
      (1 + h * ((2 * Lf + d * LK) + 2 * d * LK + d * (2 * Lf + d * LK) * (2 * d * LK) + 1)) * E +
        Cloc * h ^ 2 := by
  have h2θ : 2 * (h * Lf + (h ^ 2 / 2) * LK) ≤ h * (2 * Lf + d * LK) := by
    rw [show 2 * (h * Lf + (h ^ 2 / 2) * LK) = h * (2 * Lf + h * LK) by ring]
    exact mul_le_mul_of_nonneg_left (by gcongr) hh.le
  have h2θ_le1 : 2 * (h * Lf + (h ^ 2 / 2) * LK) ≤ 1 := by linarith
  have hθ_nn : 0 ≤ h * Lf + (h ^ 2 / 2) * LK := by positivity
  have hA_nn : 0 ≤ 2 * Lf + d * LK := by positivity
  have hB_nn : 0 ≤ 2 * d * LK := by positivity
  have hp1 : (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * (1 + b) ≤
      (1 + h * (2 * Lf + d * LK)) * (1 + h * (2 * d * LK)) := by gcongr
  have hp2 : (1 + h * (2 * Lf + d * LK)) * (1 + h * (2 * d * LK)) ≤
      1 + h * ((2 * Lf + d * LK) + 2 * d * LK + d * (2 * Lf + d * LK) * (2 * d * LK) + 1) := by
    have hAB : h * (2 * Lf + d * LK) * (h * (2 * d * LK)) ≤
        h * (d * (2 * Lf + d * LK) * (2 * d * LK)) := by
      rw [show h * (2 * Lf + d * LK) * (h * (2 * d * LK)) =
        h * (h * (2 * Lf + d * LK) * (2 * d * LK)) by ring]
      gcongr
    have h0h : (0 : ℝ) ≤ h := hh.le
    linarith [show (1 + h * (2 * Lf + d * LK)) * (1 + h * (2 * d * LK)) =
      1 + h * ((2 * Lf + d * LK) + 2 * d * LK) +
        h * (2 * Lf + d * LK) * (h * (2 * d * LK)) by ring]
  have hp12 : (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * (1 + b) ≤
      1 + h * ((2 * Lf + d * LK) + 2 * d * LK + d * (2 * Lf + d * LK) * (2 * d * LK) + 1) :=
    hp1.trans hp2
  have hp3 : (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * ((Cloc / 2) * h ^ 2) ≤ Cloc * h ^ 2 := by
    calc (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * ((Cloc / 2) * h ^ 2)
        ≤ (1 + 1) * ((Cloc / 2) * h ^ 2) := by gcongr
      _ = Cloc * h ^ 2 := by ring
  rw [show (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * ((1 + b) * E + (Cloc / 2) * h ^ 2) =
      ((1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * (1 + b)) * E +
      (1 + 2 * (h * Lf + (h ^ 2 / 2) * LK)) * ((Cloc / 2) * h ^ 2) by ring]
  gcongr

private lemma abs_trapeziumKernelSum_sub_le {K : ℝ → ℝ → ℝ → ℝ} {x₀ h LK : ℝ}
    {m : ℕ} {xEval : ℝ} {y₁ y₂ : ℕ → ℝ}
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    |trapeziumKernelSum K x₀ h m xEval y₁ - trapeziumKernelSum K x₀ h m xEval y₂| ≤
      ∑ j ∈ Finset.range (m + 1), 2 * (LK * |y₁ j - y₂ j|) +
        LK * |y₁ 0 - y₂ 0| + LK * |y₁ m - y₂ m| := by
  simp only [trapeziumKernelSum_def]
  set Δ := fun j ↦ K xEval (y₁ j) (gridNode x₀ h j) - K xEval (y₂ j) (gridNode x₀ h j)
  have hrew : (∑ j ∈ Finset.range (m + 1), 2 * K xEval (y₁ j) (gridNode x₀ h j)) -
      K xEval (y₁ 0) (gridNode x₀ h 0) - K xEval (y₁ m) (gridNode x₀ h m) -
      ((∑ j ∈ Finset.range (m + 1), 2 * K xEval (y₂ j) (gridNode x₀ h j)) -
        K xEval (y₂ 0) (gridNode x₀ h 0) - K xEval (y₂ m) (gridNode x₀ h m)) =
      (∑ j ∈ Finset.range (m + 1), 2 * Δ j) - Δ 0 - Δ m := by
    simp only [Δ, mul_sub, Finset.sum_sub_distrib]; ring
  calc _ = |(∑ j ∈ Finset.range (m + 1), 2 * Δ j) - Δ 0 - Δ m| := congrArg abs hrew
    _ ≤ |(∑ j ∈ Finset.range (m + 1), 2 * Δ j) - Δ 0| + |Δ m| := abs_sub _ _
    _ ≤ |∑ j ∈ Finset.range (m + 1), 2 * Δ j| + |Δ 0| + |Δ m| := by gcongr; exact abs_sub _ _
    _ ≤ ∑ j ∈ Finset.range (m + 1), |2 * Δ j| + |Δ 0| + |Δ m| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (m + 1), 2 * (LK * |y₁ j - y₂ j|) +
          LK * |y₁ 0 - y₂ 0| + LK * |y₁ m - y₂ m| := by
        gcongr with j _
        · rw [abs_mul, abs_of_pos zero_lt_two]; gcongr; exact hKLip _ _ _ _
        · exact hKLip _ _ _ _
        · exact hKLip _ _ _ _

private lemma abs_trapeziumKernelSum_succ_split_le {K : ℝ → ℝ → ℝ → ℝ} {x₀ h LK : ℝ}
    {i : ℕ} {xEval : ℝ} {y₁ y₂ : ℕ → ℝ}
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    |trapeziumKernelSum K x₀ h (i + 1) xEval y₁ - trapeziumKernelSum K x₀ h (i + 1) xEval y₂| ≤
      ∑ j ∈ Finset.range (i + 1), 2 * (LK * |y₁ j - y₂ j|) +
        LK * |y₁ 0 - y₂ 0| + LK * |y₁ (i + 1) - y₂ (i + 1)| := by
  simp only [trapeziumKernelSum_def]
  set Δ := fun j ↦ K xEval (y₁ j) (gridNode x₀ h j) - K xEval (y₂ j) (gridNode x₀ h j)
  have hrew : (∑ j ∈ Finset.range (i + 1 + 1), 2 * K xEval (y₁ j) (gridNode x₀ h j)) -
      K xEval (y₁ 0) (gridNode x₀ h 0) - K xEval (y₁ (i + 1)) (gridNode x₀ h (i + 1)) -
      ((∑ j ∈ Finset.range (i + 1 + 1), 2 * K xEval (y₂ j) (gridNode x₀ h j)) -
        K xEval (y₂ 0) (gridNode x₀ h 0) - K xEval (y₂ (i + 1)) (gridNode x₀ h (i + 1))) =
      (∑ j ∈ Finset.range (i + 1), 2 * Δ j) - Δ 0 + Δ (i + 1) := by
    rw [Finset.sum_range_succ _ (i + 1), Finset.sum_range_succ _ (i + 1)]
    simp only [Δ, mul_sub, Finset.sum_sub_distrib]; ring
  calc _ = |(∑ j ∈ Finset.range (i + 1), 2 * Δ j) - Δ 0 + Δ (i + 1)| := congrArg abs hrew
    _ ≤ |(∑ j ∈ Finset.range (i + 1), 2 * Δ j) - Δ 0| + |Δ (i + 1)| := abs_add_le _ _
    _ ≤ |∑ j ∈ Finset.range (i + 1), 2 * Δ j| + |Δ 0| + |Δ (i + 1)| := by
        gcongr; exact abs_sub _ _
    _ ≤ ∑ j ∈ Finset.range (i + 1), |2 * Δ j| + |Δ 0| + |Δ (i + 1)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (i + 1), 2 * (LK * |y₁ j - y₂ j|) +
          LK * |y₁ 0 - y₂ 0| + LK * |y₁ (i + 1) - y₂ (i + 1)| := by
        gcongr with j _
        · rw [abs_mul, abs_of_pos zero_lt_two]; gcongr; exact hKLip _ _ _ _
        · exact hKLip _ _ _ _
        · exact hKLip _ _ _ _

private lemma taylor_step_forward_bound {y : ℝ → ℝ} {a b dy My2 : ℝ}
    (hab : a < b) (hyC2 : ContDiffOn ℝ 2 y (uIcc a b))
    (hdy : HasDerivWithinAt y dy (uIcc a b) a)
    (hMy2 : ∀ t ∈ uIcc a b, |iteratedDeriv 2 y t| ≤ My2) :
    |y b - (y a + (b - a) * dy)| ≤ My2 * (b - a) ^ 2 / 2 := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab.ne hyC2
  have h1 : iteratedDerivWithin 1 y (uIcc a b) a = dy := by
    rw [iteratedDerivWithin_one]
    exact hdy.derivWithin ((uniqueDiffOn_uIcc hab.ne) a left_mem_uIcc)
  have htaylor : taylorWithinEval y 1 (uIcc a b) a b = y a + (b - a) * dy := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h1]
    norm_num [Nat.factorial]
  rw [htaylor] at hrem
  rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos (sub_pos.mpr hab),
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ)!)]
  have hMy2_nn : 0 ≤ My2 := nonneg_of_abs_le (hMy2 a left_mem_uIcc)
  calc |iteratedDeriv 2 y ξ| * (b - a) ^ 2 / ((2 : ℕ)! : ℝ)
      ≤ My2 * (b - a) ^ 2 / ((2 : ℕ)! : ℝ) := by
          gcongr; exact hMy2 ξ (Ioo_subset_Icc_self hξ)
    _ = My2 * (b - a) ^ 2 / 2 := by norm_num [Nat.factorial]

private lemma taylor_step_backward_bound {y : ℝ → ℝ} {a b dy My2 : ℝ}
    (hab : a < b) (hyC2 : ContDiffOn ℝ 2 y (uIcc b a))
    (hdy : HasDerivAt y dy b)
    (hMy2 : ∀ t ∈ uIcc b a, |iteratedDeriv 2 y t| ≤ My2) :
    |y b - (y a + (b - a) * dy)| ≤ My2 * (b - a) ^ 2 / 2 := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab.ne.symm hyC2
  have h1 : iteratedDerivWithin 1 y (uIcc b a) b = dy := by
    rw [iteratedDerivWithin_one]
    exact hdy.hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc hab.ne.symm) b left_mem_uIcc)
  have htaylor : taylorWithinEval y 1 (uIcc b a) b a = y b - (b - a) * dy := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h1]
    norm_num [Nat.factorial]; ring
  rw [htaylor] at hrem
  rw [show y b - (y a + (b - a) * dy) = -(y a - (y b - (b - a) * dy)) by ring,
    abs_neg, hrem, abs_div, abs_mul, abs_pow,
    show |a - b| = b - a by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hab)],
    abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ)!)]
  have hMy2_nn : 0 ≤ My2 := nonneg_of_abs_le (hMy2 b left_mem_uIcc)
  calc |iteratedDeriv 2 y ξ| * (b - a) ^ 2 / ((2 : ℕ)! : ℝ)
      ≤ My2 * (b - a) ^ 2 / ((2 : ℕ)! : ℝ) := by
          gcongr; exact hMy2 ξ (Ioo_subset_Icc_self hξ)
    _ = My2 * (b - a) ^ 2 / 2 := by norm_num [Nat.factorial]

private lemma quadrature_error_bound_on_grid {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ X h MK2 : ℝ} {y : ℝ → ℝ} {m : ℕ}
    (hh : 0 < h) (hmX : gridNode x₀ h m ≤ X) (hMK2_nn : 0 ≤ MK2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2) :
    |(∫ t in x₀..gridNode x₀ h m, K (gridNode x₀ h m) (y t) t) -
        (h / 2) * trapeziumKernelSum K x₀ h m (gridNode x₀ h m) (fun j ↦ y (gridNode x₀ h j))| ≤
      MK2 * (X - x₀) * h ^ 2 / 12 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hX0 : 0 ≤ X - x₀ := sub_nonneg.mpr (by simpa only [gridNode_zero] using hmX)
    simp only [gridNode_zero, intervalIntegral.integral_same, trapeziumKernelSum_zero,
      mul_zero, sub_self, abs_zero]
    positivity
  · have hxEval_gt : x₀ < gridNode x₀ h m := by
      simpa only [gridNode_zero] using gridNode_strictMono hh hm
    obtain ⟨g', g'', hg, hg', hg'', hM⟩ := hMK2 _ ⟨hxEval_gt, hmX⟩
    have hq := abs_integral_sub_half_mul_trapeziumKernelSum_le
      hh.le hm (fun _ _ ↦ rfl) hg hg' hg'' hM
    refine hq.trans ?_
    have hsub : gridNode x₀ h m - x₀ ≤ X - x₀ := sub_le_sub_right hmX x₀
    gcongr

private lemma explicitVolterra_oneStep_error {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ X Lf LK My2 MK2 h : ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hh : 0 < h) (hi1_le : gridNode x₀ h (i + 1) ≤ X)
    (hX_nn : 0 ≤ X - x₀) (hLf_nn : 0 ≤ Lf) (hLK_nn : 0 ≤ LK) (hMK2_nn : 0 ≤ MK2)
    (hyC2 : ContDiffOn ℝ 2 y (Set.Icc x₀ X))
    (hy0Deriv : HasDerivWithinAt y (f x₀ (y x₀)) (Set.Icc x₀ X) x₀)
    (hsolDeriv : ∀ x, x₀ < x → HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x)
    (hMy2 : ∀ t ∈ Set.Icc x₀ X, |iteratedDeriv 2 y t| ≤ My2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2)
    (hfLip : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    let e := fun j ↦ |explicitVolterraSeq f K x₀ y₀ h j - y (gridNode x₀ h j)|
    e (i + 1) ≤ (1 + h * (Lf + 2 * (X - x₀) * LK + 1)) * runningMaxErr e i +
      (My2 / 2 + MK2 * (X - x₀) ^ 2 / 12) * h ^ 2 := by
  intro e
  set yNum : ℕ → ℝ := explicitVolterraSeq f K x₀ y₀ h
  set yEx : ℕ → ℝ := fun j ↦ y (gridNode x₀ h j)
  have hi_le : gridNode x₀ h i ≤ X := (gridNode_mono hh.le (Nat.le_succ i)).trans hi1_le
  have h0_le_i : x₀ ≤ gridNode x₀ h i := by
    simpa only [gridNode_zero] using gridNode_mono hh.le (Nat.zero_le i)
  have hi_lt_i1 : gridNode x₀ h i < gridNode x₀ h (i + 1) :=
    gridNode_strictMono hh (Nat.lt_succ_self i)
  have hsub_icc : uIcc (gridNode x₀ h i) (gridNode x₀ h (i + 1)) ⊆ Set.Icc x₀ X := by
    rw [uIcc_of_le hi_lt_i1.le]; exact Icc_subset_Icc h0_le_i hi1_le
  have hdy : HasDerivWithinAt y
      (f (gridNode x₀ h i) (yEx i) +
        ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t)
      (uIcc (gridNode x₀ h i) (gridNode x₀ h (i + 1))) (gridNode x₀ h i) := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simpa only [yEx, gridNode_zero, intervalIntegral.integral_same, add_zero] using
        hy0Deriv.mono hsub_icc
    · have hgt : x₀ < gridNode x₀ h i := by
        simpa only [gridNode_zero] using gridNode_strictMono hh hipos
      exact (hsolDeriv _ hgt).hasDerivWithinAt
  have htay_raw := taylor_step_forward_bound hi_lt_i1 (hyC2.mono hsub_icc) hdy
    fun t ht ↦ hMy2 t (hsub_icc ht)
  have htay : |yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h i) (yEx i) +
      ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t))| ≤ My2 * h ^ 2 / 2 := by
    simpa only [yEx, gridNode_succ, add_sub_cancel_left] using htay_raw
  have hquad := quadrature_error_bound_on_grid (K := K) (y := y) hh hi_le hMK2_nn hMK2
  have htrap_bound :
      |trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum -
          trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx| ≤
        ((2 * (i + 1 : ℝ) + 2) * LK) * runningMaxErr e i := by
    refine (abs_trapeziumKernelSum_sub_le (x₀ := x₀) (h := h) (m := i)
      (xEval := gridNode x₀ h i) (y₁ := yNum) (y₂ := yEx) hKLip).trans ?_
    have hsum_le : ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j) ≤
        ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) := by
      calc ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j)
          ≤ ∑ _ ∈ Finset.range (i + 1), 2 * (LK * runningMaxErr e i) :=
            Finset.sum_le_sum fun j hj ↦ by
              gcongr; exact le_runningMaxErr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h0_le : LK * e 0 ≤ LK * runningMaxErr e i := by
      gcongr; exact le_runningMaxErr (Nat.zero_le i)
    have hi_le' : LK * e i ≤ LK * runningMaxErr e i := by
      gcongr; exact le_runningMaxErr le_rfl
    calc ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j) + LK * e 0 + LK * e i
        ≤ ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) +
            LK * runningMaxErr e i + LK * runningMaxErr e i := by linarith
      _ = ((2 * (i + 1 : ℝ) + 2) * LK) * runningMaxErr e i := by push_cast; ring
  have hdecomp : yNum (i + 1) - yEx (i + 1) =
      (yNum i - yEx i) + h * (f (gridNode x₀ h i) (yNum i) - f (gridNode x₀ h i) (yEx i)) +
      (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum -
        trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx) +
      h * ((h / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx -
        ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t) -
      (yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h i) (yEx i) +
        ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t))) := by
    have hs : yNum (i + 1) = yNum i + h * f (gridNode x₀ h i) (yNum i) +
        (h ^ 2 / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum := by
      dsimp only [yNum]; rw [explicitVolterraSeq_succ, explicitVolterraNext_def]
    conv_lhs => rw [hs]
    ring
  have hih_le : ((i + 1 : ℝ)) * h ≤ X - x₀ := by
    have := sub_le_sub_right hi1_le x₀
    rw [gridNode_def, add_sub_cancel_left] at this
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hh_le : h ≤ X - x₀ := by
    nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
  have hE_nn : 0 ≤ runningMaxErr e i :=
    (abs_nonneg (yNum i - yEx i)).trans (le_runningMaxErr (e := e) (j := i) (i := i) le_rfl)
  have htrap_coeff : (h ^ 2 / 2) * ((2 * (i + 1 : ℝ) + 2) * LK) ≤ h * (2 * (X - x₀) * LK) := by
    rw [show (h ^ 2 / 2) * ((2 * (i + 1 : ℝ) + 2) * LK) =
      h * (((i + 1 : ℝ) * h + h) * LK) by ring]
    have h2 : ((i + 1 : ℝ) * h + h) * LK ≤ (2 * (X - x₀)) * LK := by gcongr; linarith
    nlinarith
  have hquad_h : h * (MK2 * (X - x₀) * h ^ 2 / 12) ≤ (MK2 * (X - x₀) ^ 2 / 12) * h ^ 2 := by
    rw [show h * (MK2 * (X - x₀) * h ^ 2 / 12) = (MK2 * (X - x₀) * h / 12) * h ^ 2 by ring]
    have hnum : MK2 * (X - x₀) * h ≤ MK2 * (X - x₀) ^ 2 := by
      calc MK2 * (X - x₀) * h ≤ MK2 * (X - x₀) * (X - x₀) := by gcongr
        _ = MK2 * (X - x₀) ^ 2 := by ring
    nlinarith [sq_nonneg h]
  have h_ei : |yNum i - yEx i| ≤ runningMaxErr e i :=
    le_runningMaxErr (e := e) (j := i) (i := i) le_rfl
  have h_f : |h * (f (gridNode x₀ h i) (yNum i) - f (gridNode x₀ h i) (yEx i))| ≤
      h * (Lf * runningMaxErr e i) := by
    rw [abs_mul, abs_of_pos hh]; gcongr
    exact (hfLip _ _ _).trans (mul_le_mul_of_nonneg_left h_ei hLf_nn)
  have h_tr : |(h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum -
      trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx)| ≤
      h * (2 * (X - x₀) * LK) * runningMaxErr e i := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (h ^ 2 / 2) * |trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum -
          trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx|
        ≤ (h ^ 2 / 2) * (((2 * (i + 1 : ℝ) + 2) * LK) * runningMaxErr e i) := by gcongr
      _ = ((h ^ 2 / 2) * ((2 * (i + 1 : ℝ) + 2) * LK)) * runningMaxErr e i := by ring
      _ ≤ h * (2 * (X - x₀) * LK) * runningMaxErr e i :=
          mul_le_mul_of_nonneg_right htrap_coeff hE_nn
  have h_qu : |h * ((h / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx -
      ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t)| ≤
      h * (MK2 * (X - x₀) * h ^ 2 / 12) := by
    rw [abs_mul, abs_of_pos hh, abs_sub_comm]; gcongr
  have h_comb : runningMaxErr e i + h * (Lf * runningMaxErr e i) +
      h * (2 * (X - x₀) * LK) * runningMaxErr e i ≤
      (1 + h * (Lf + 2 * (X - x₀) * LK + 1)) * runningMaxErr e i := by nlinarith
  have h5 : e (i + 1) ≤ |yNum i - yEx i| +
      |h * (f (gridNode x₀ h i) (yNum i) - f (gridNode x₀ h i) (yEx i))| +
      |(h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yNum -
        trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx)| +
      |h * ((h / 2) * trapeziumKernelSum K x₀ h i (gridNode x₀ h i) yEx -
        ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t)| +
      |yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h i) (yEx i) +
        ∫ t in x₀..gridNode x₀ h i, K (gridNode x₀ h i) (y t) t))| := by
    change |yNum (i + 1) - yEx (i + 1)| ≤ _
    rw [hdecomp]
    exact abs_five_term_le _ _ _ _ _
  linarith

/-- **First-order global error bound for the explicit Volterra Euler–trapezium method (§4)**:
under $C^2$ regularity of $y$ and $t \mapsto K(x, y(t), t)$ on $[x_0, X]$ and uniform Lipschitz
continuity in $y$, the explicit iterates satisfy $|y_i - y(x_i)| \le C h$ uniformly for all
$x_i = x_0 + i h \le X$. -/
theorem explicitVolterraSeq_firstOrder_error (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ X Lf LK My2 MK2 : ℝ) (y : ℝ → ℝ)
    (hX : x₀ < X)
    (hsol : IsFirstOrderVolterraIDESol f K x₀ y₀ y)
    (hyC2 : ContDiffOn ℝ 2 y (Set.Icc x₀ X))
    (hy0Deriv : HasDerivWithinAt y (f x₀ (y x₀)) (Set.Icc x₀ X) x₀)
    (hMy2 : ∀ t ∈ Set.Icc x₀ X, |iteratedDeriv 2 y t| ≤ My2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2)
    (hfLip : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (i : ℕ), 0 < h → gridNode x₀ h i ≤ X →
      |explicitVolterraSeq f K x₀ y₀ h i - y (gridNode x₀ h i)| ≤ C * h := by
  obtain ⟨hy0, _, _, hsolDeriv⟩ := (isFirstOrderVolterraIDESol_iff _ _ _ _ _).mp hsol
  have hLf_nn : 0 ≤ Lf := by simpa using nonneg_of_abs_le (hfLip x₀ 0 1)
  have hLK_nn : 0 ≤ LK := by simpa using nonneg_of_abs_le (hKLip x₀ 0 1 x₀)
  have hMy2_nn : 0 ≤ My2 := nonneg_of_abs_le (hMy2 x₀ (left_mem_Icc.mpr hX.le))
  have hMK2_nn : 0 ≤ MK2 := by
    obtain ⟨_, g'', _, _, _, hM⟩ := hMK2 X ⟨hX, le_rfl⟩
    exact nonneg_of_abs_le (hM x₀ (left_mem_Icc.mpr hX.le))
  have hX_nn : 0 ≤ X - x₀ := sub_nonneg.mpr hX.le
  set L : ℝ := Lf + 2 * (X - x₀) * LK + 1
  set Cloc : ℝ := My2 / 2 + MK2 * (X - x₀) ^ 2 / 12
  have hL_pos : 0 < L := by positivity
  have hCloc_nn : 0 ≤ Cloc := by positivity
  refine ⟨(Cloc / L) * (Real.exp ((X - x₀) * L) - 1), ?_, fun h N hh hNX ↦ ?_⟩
  · have hdiff_nn : 0 ≤ Real.exp ((X - x₀) * L) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity
  · set e : ℕ → ℝ := fun j ↦ |explicitVolterraSeq f K x₀ y₀ h j - y (gridNode x₀ h j)|
    have hE0 : runningMaxErr e 0 = 0 := by rw [runningMaxErr_zero]; simp [e, hy0]
    have hstep : ∀ i, i < N →
        runningMaxErr e (i + 1) ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 := by
      intro i hiN
      have hi1_le : gridNode x₀ h (i + 1) ≤ X :=
        (gridNode_mono hh.le (Nat.succ_le_of_lt hiN)).trans hNX
      have he_succ : e (i + 1) ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 :=
        explicitVolterra_oneStep_error hh hi1_le hX_nn hLf_nn hLK_nn hMK2_nn
          hyC2 hy0Deriv hsolDeriv hMy2 hMK2 hfLip hKLip
      have hE_nn : 0 ≤ runningMaxErr e i :=
        (abs_nonneg _).trans (le_runningMaxErr (e := e) (j := i) (i := i) le_rfl)
      have hEi_le : runningMaxErr e i ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 := by
        have hpos : 0 ≤ h * L * runningMaxErr e i + Cloc * h ^ 2 := by positivity
        linarith
      exact runningMaxErr_succ_le hEi_le he_succ
    have hgron := discrete_gronwall_bound (runningMaxErr e) N h L Cloc
      hh hL_pos hCloc_nn hE0 hstep N le_rfl
    have hNh_le : (N : ℝ) * h ≤ X - x₀ := by
      have := sub_le_sub_right hNX x₀
      rwa [gridNode_def, add_sub_cancel_left] at this
    calc |explicitVolterraSeq f K x₀ y₀ h N - y (gridNode x₀ h N)|
        = e N := rfl
      _ ≤ runningMaxErr e N := le_runningMaxErr le_rfl
      _ ≤ (Cloc / L) * (Real.exp ((N : ℝ) * h * L) - 1) * h := hgron
      _ ≤ (Cloc / L) * (Real.exp ((X - x₀) * L) - 1) * h := by gcongr

/-- Corollary of `explicitVolterraSeq_firstOrder_error` stated directly for
`MeasureTheory.IsVolterraIntegroDiffSolOn` on `[x₀, ∞)`. -/
theorem explicitVolterraSeq_firstOrder_error_of_isVolterraIntegroDiffSolOn
    (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ X Lf LK My2 MK2 : ℝ) (y : ℝ → ℝ)
    (hX : x₀ < X)
    (hsol : MeasureTheory.IsVolterraIntegroDiffSolOn f (fun x t u ↦ K x u t) x₀ y₀
      (Set.Ici x₀) y)
    (hInt : ∀ x, x₀ ≤ x → IntervalIntegrable (fun t ↦ K x (y t) t) MeasureTheory.volume x₀ x)
    (hyC2 : ContDiffOn ℝ 2 y (Set.Icc x₀ X))
    (hMy2 : ∀ t ∈ Set.Icc x₀ X, |iteratedDeriv 2 y t| ≤ My2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2)
    (hfLip : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (i : ℕ), 0 < h → gridNode x₀ h i ≤ X →
      |explicitVolterraSeq f K x₀ y₀ h i - y (gridNode x₀ h i)| ≤ C * h := by
  have hy0Deriv : HasDerivWithinAt y (f x₀ (y x₀)) (Set.Icc x₀ X) x₀ := by
    have hd := hsol.hasDerivWithinAt (Set.mem_Ici.mpr le_rfl)
    rw [intervalIntegral.integral_same, add_zero] at hd
    exact hd.mono Set.Icc_subset_Ici_self
  exact explicitVolterraSeq_firstOrder_error f K x₀ y₀ X Lf LK My2 MK2 y hX
    (isFirstOrderVolterraIDESol_of_isVolterraIntegroDiffSolOn hsol hInt)
    hyC2 hy0Deriv hMy2 hMK2 hfLip hKLip

private lemma implicitVolterra_oneStep_error {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ X Lf LK My2 MK2 h : ℝ} {y : ℝ → ℝ} {yNum : ℕ → ℝ} {i : ℕ}
    (hh : 0 < h) (hcontr : h * Lf + (h ^ 2 / 2) * LK ≤ 1 / 2)
    (htrajStep : IsImplicitVolterraStep f K x₀ h yNum i)
    (hi1_le : gridNode x₀ h (i + 1) ≤ X)
    (hX_nn : 0 ≤ X - x₀) (hLf_nn : 0 ≤ Lf) (hLK_nn : 0 ≤ LK) (hMy2_nn : 0 ≤ My2)
    (hMK2_nn : 0 ≤ MK2)
    (hyC2 : ContDiffOn ℝ 2 y (Set.Icc x₀ X))
    (hsolDeriv : ∀ x, x₀ < x → HasDerivAt y (f x (y x) + ∫ t in x₀..x, K x (y t) t) x)
    (hMy2 : ∀ t ∈ Set.Icc x₀ X, |iteratedDeriv 2 y t| ≤ My2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2)
    (hfLip : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    let e := fun j ↦ |yNum j - y (gridNode x₀ h j)|
    let A := 2 * Lf + (X - x₀) * LK
    let B := 2 * (X - x₀) * LK
    let L := A + B + (X - x₀) * A * B + 1
    let Cloc := My2 + MK2 * (X - x₀) ^ 2 / 6
    e (i + 1) ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 := by
  intro e A B L Cloc
  set yEx : ℕ → ℝ := fun j ↦ y (gridNode x₀ h j)
  set θ : ℝ := h * Lf + (h ^ 2 / 2) * LK
  have hθ_nn : 0 ≤ θ := by positivity
  have h0_le_i : x₀ ≤ gridNode x₀ h i := by
    simpa only [gridNode_zero] using gridNode_mono hh.le (Nat.zero_le i)
  have hi_lt_i1 : gridNode x₀ h i < gridNode x₀ h (i + 1) :=
    gridNode_strictMono hh (Nat.lt_succ_self i)
  have h0_lt_i1 : x₀ < gridNode x₀ h (i + 1) := lt_of_le_of_lt h0_le_i hi_lt_i1
  have hsub_icc : uIcc (gridNode x₀ h (i + 1)) (gridNode x₀ h i) ⊆ Set.Icc x₀ X := by
    rw [uIcc_of_ge hi_lt_i1.le]; exact Icc_subset_Icc h0_le_i hi1_le
  have htay_raw := taylor_step_backward_bound hi_lt_i1 (hyC2.mono hsub_icc)
    (hsolDeriv _ h0_lt_i1) fun t ht ↦ hMy2 t (hsub_icc ht)
  have htay : |yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h (i + 1)) (yEx (i + 1)) +
      ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t))| ≤
      My2 * h ^ 2 / 2 := by
    simpa only [yEx, gridNode_succ, add_sub_cancel_left] using htay_raw
  have hquad := quadrature_error_bound_on_grid (K := K) (y := y) hh hi1_le hMK2_nn hMK2
  have htrap_bound :
      |trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yNum -
          trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx| ≤
        ((2 * (i : ℝ) + 3) * LK) * runningMaxErr e i + LK * e (i + 1) := by
    refine (abs_trapeziumKernelSum_succ_split_le (x₀ := x₀) (h := h) (i := i)
      (xEval := gridNode x₀ h (i + 1)) (y₁ := yNum) (y₂ := yEx) hKLip).trans ?_
    have hsum_le : ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j) ≤
        ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) := by
      calc ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j)
          ≤ ∑ _ ∈ Finset.range (i + 1), 2 * (LK * runningMaxErr e i) :=
            Finset.sum_le_sum fun j hj ↦ by
              gcongr; exact le_runningMaxErr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h0_le : LK * e 0 ≤ LK * runningMaxErr e i := by
      gcongr; exact le_runningMaxErr (Nat.zero_le i)
    calc ∑ j ∈ Finset.range (i + 1), 2 * (LK * e j) + LK * e 0 + LK * e (i + 1)
        ≤ ((i + 1 : ℕ) : ℝ) * (2 * (LK * runningMaxErr e i)) +
            LK * runningMaxErr e i + LK * e (i + 1) := by linarith
      _ = ((2 * (i : ℝ) + 3) * LK) * runningMaxErr e i + LK * e (i + 1) := by push_cast; ring
  have hdecomp : yNum (i + 1) - yEx (i + 1) =
      (yNum i - yEx i) +
      h * (f (gridNode x₀ h (i + 1)) (yNum (i + 1)) - f (gridNode x₀ h (i + 1)) (yEx (i + 1))) +
      (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yNum -
        trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx) +
      h * ((h / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx -
        ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t) -
      (yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h (i + 1)) (yEx (i + 1)) +
        ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t))) := by
    have hstep_i := (isImplicitVolterraStep_iff _ _ _ _ _ _).mp htrajStep
    conv_lhs => rw [hstep_i]
    ring
  have hih_le : ((i + 1 : ℝ)) * h ≤ X - x₀ := by
    have := sub_le_sub_right hi1_le x₀
    rw [gridNode_def, add_sub_cancel_left] at this
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hh_le : h ≤ X - x₀ := by
    nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
  have hE_nn : 0 ≤ runningMaxErr e i :=
    (abs_nonneg (yNum i - yEx i)).trans (le_runningMaxErr (e := e) (j := i) (i := i) le_rfl)
  have hquad_h : h * (MK2 * (X - x₀) * h ^ 2 / 12) ≤ (MK2 * (X - x₀) ^ 2 / 12) * h ^ 2 := by
    rw [show h * (MK2 * (X - x₀) * h ^ 2 / 12) = (MK2 * (X - x₀) * h / 12) * h ^ 2 by ring]
    have hnum : MK2 * (X - x₀) * h ≤ MK2 * (X - x₀) ^ 2 := by
      calc MK2 * (X - x₀) * h ≤ MK2 * (X - x₀) * (X - x₀) := by gcongr
        _ = MK2 * (X - x₀) ^ 2 := by ring
    nlinarith [sq_nonneg h]
  have h_ei : |yNum i - yEx i| ≤ runningMaxErr e i :=
    le_runningMaxErr (e := e) (j := i) (i := i) le_rfl
  have h_f : |h * (f (gridNode x₀ h (i + 1)) (yNum (i + 1)) -
      f (gridNode x₀ h (i + 1)) (yEx (i + 1)))| ≤ h * (Lf * e (i + 1)) := by
    rw [abs_mul, abs_of_pos hh]; gcongr; exact hfLip _ _ _
  have h_tr : |(h ^ 2 / 2) *
      (trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yNum -
        trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx)| ≤
      (h ^ 2 / 2) * (((2 * (i : ℝ) + 3) * LK) * runningMaxErr e i + LK * e (i + 1)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  have h_qu : |h * ((h / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx -
      ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t)| ≤
      h * (MK2 * (X - x₀) * h ^ 2 / 12) := by
    rw [abs_mul, abs_of_pos hh, abs_sub_comm]; gcongr
  have h5 : e (i + 1) ≤ |yNum i - yEx i| +
      |h * (f (gridNode x₀ h (i + 1)) (yNum (i + 1)) - f (gridNode x₀ h (i + 1)) (yEx (i + 1)))| +
      |(h ^ 2 / 2) * (trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yNum -
        trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx)| +
      |h * ((h / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) yEx -
        ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t)| +
      |yEx (i + 1) - (yEx i + h * (f (gridNode x₀ h (i + 1)) (yEx (i + 1)) +
        ∫ t in x₀..gridNode x₀ h (i + 1), K (gridNode x₀ h (i + 1)) (y t) t))| := by
    change |yNum (i + 1) - yEx (i + 1)| ≤ _
    rw [hdecomp]
    exact abs_five_term_le _ _ _ _ _
  set b : ℝ := (h ^ 2 / 2) * ((2 * (i : ℝ) + 3) * LK)
  have hb0 : 0 ≤ b := by positivity
  have hb : b ≤ h * (2 * (X - x₀) * LK) := by
    rw [show b = h * (((i + 1 : ℝ) * h + (1 / 2 : ℝ) * h) * LK) by dsimp [b]; ring]
    have h2 : ((i + 1 : ℝ) * h + (1 / 2 : ℝ) * h) * LK ≤ 2 * (X - x₀) * LK := by
      exact mul_le_mul_of_nonneg_right (by linarith) hLK_nn
    exact mul_le_mul_of_nonneg_left h2 hh.le
  have he_raw : e (i + 1) ≤ ((1 + b) * runningMaxErr e i + (Cloc / 2) * h ^ 2) +
      θ * e (i + 1) := by
    have h1 : (h ^ 2 / 2) * (((2 * (i : ℝ) + 3) * LK) * runningMaxErr e i + LK * e (i + 1)) =
        b * runningMaxErr e i + ((h ^ 2 / 2) * LK) * e (i + 1) := by dsimp [b]; ring
    have h2 : θ * e (i + 1) = h * (Lf * e (i + 1)) + ((h ^ 2 / 2) * LK) * e (i + 1) := by
      dsimp [θ]; ring
    have h3 : (Cloc / 2) * h ^ 2 = My2 * h ^ 2 / 2 + (MK2 * (X - x₀) ^ 2 / 12) * h ^ 2 := by
      dsimp [Cloc]; ring
    calc e (i + 1)
        ≤ _ := h5
      _ ≤ runningMaxErr e i + h * (Lf * e (i + 1)) +
            (h ^ 2 / 2) * (((2 * (i : ℝ) + 3) * LK) * runningMaxErr e i + LK * e (i + 1)) +
            h * (MK2 * (X - x₀) * h ^ 2 / 12) + My2 * h ^ 2 / 2 := by gcongr
      _ ≤ runningMaxErr e i + h * (Lf * e (i + 1)) +
            (b * runningMaxErr e i + ((h ^ 2 / 2) * LK) * e (i + 1)) +
            (MK2 * (X - x₀) ^ 2 / 12) * h ^ 2 + My2 * h ^ 2 / 2 := by rw [h1]; gcongr
      _ = ((1 + b) * runningMaxErr e i + (Cloc / 2) * h ^ 2) + θ * e (i + 1) := by
          rw [h2, h3]; ring
  have hCloc_nn : 0 ≤ Cloc := by positivity
  exact (implicit_step_elim (abs_nonneg _) hθ_nn hcontr he_raw).trans
    (implicit_coeff_bound hh hX_nn hh_le hLf_nn hLK_nn hCloc_nn hcontr hb0 hb hE_nn)

/-- **First-order global error bound for the implicit Volterra Euler–trapezium method (§4)**:
under the same $C^2$ and Lipschitz assumptions on $[x_0, X]$, any implicit trajectory `yNum` with
step size $h > 0$ satisfying the contraction condition $h L_f + \frac{h^2}{2} L_K \le \frac{1}{2}$
obeys $|y_i - y(x_i)| \le C h$ uniformly for all $x_i \le X$. -/
theorem implicitVolterraTrajectory_firstOrder_error (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ y₀ X Lf LK My2 MK2 : ℝ) (y : ℝ → ℝ)
    (hX : x₀ < X)
    (hsol : IsFirstOrderVolterraIDESol f K x₀ y₀ y)
    (hyC2 : ContDiffOn ℝ 2 y (Set.Icc x₀ X))
    (hMy2 : ∀ t ∈ Set.Icc x₀ X, |iteratedDeriv 2 y t| ≤ My2)
    (hMK2 : ∀ x ∈ Set.Ioc x₀ X, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' t) t) ∧
      (∀ t ∈ Set.Icc x₀ x, HasDerivAt g' (g'' t) t) ∧
      IntervalIntegrable g'' MeasureTheory.volume x₀ x ∧
      ∀ t ∈ Set.Icc x₀ x, |g'' t| ≤ MK2)
    (hfLip : ∀ x u v : ℝ, |f x u - f x v| ≤ Lf * |u - v|)
    (hKLip : ∀ x u v t : ℝ, |K x u t - K x v t| ≤ LK * |u - v|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (yNum : ℕ → ℝ) (i : ℕ),
      0 < h → h * Lf + (h ^ 2 / 2) * LK ≤ 1 / 2 →
      IsImplicitVolterraTrajectory f K x₀ y₀ h yNum →
      gridNode x₀ h i ≤ X →
      |yNum i - y (gridNode x₀ h i)| ≤ C * h := by
  obtain ⟨hy0, _, _, hsolDeriv⟩ := (isFirstOrderVolterraIDESol_iff _ _ _ _ _).mp hsol
  have hLf_nn : 0 ≤ Lf := by simpa using nonneg_of_abs_le (hfLip x₀ 0 1)
  have hLK_nn : 0 ≤ LK := by simpa using nonneg_of_abs_le (hKLip x₀ 0 1 x₀)
  have hMy2_nn : 0 ≤ My2 := nonneg_of_abs_le (hMy2 x₀ (left_mem_Icc.mpr hX.le))
  have hMK2_nn : 0 ≤ MK2 := by
    obtain ⟨_, g'', _, _, _, hM⟩ := hMK2 X ⟨hX, le_rfl⟩
    exact nonneg_of_abs_le (hM x₀ (left_mem_Icc.mpr hX.le))
  have hX_nn : 0 ≤ X - x₀ := sub_nonneg.mpr hX.le
  set A : ℝ := 2 * Lf + (X - x₀) * LK
  set B : ℝ := 2 * (X - x₀) * LK
  set L : ℝ := A + B + (X - x₀) * A * B + 1
  set Cloc : ℝ := My2 + MK2 * (X - x₀) ^ 2 / 6
  have hL_pos : 0 < L := by positivity
  have hCloc_nn : 0 ≤ Cloc := by positivity
  refine ⟨(Cloc / L) * (Real.exp ((X - x₀) * L) - 1), ?_,
    fun h yNum N hh hcontr htraj hNX ↦ ?_⟩
  · have hdiff_nn : 0 ≤ Real.exp ((X - x₀) * L) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity
  · obtain ⟨htraj0, htrajStep⟩ := (isImplicitVolterraTrajectory_iff _ _ _ _ _ _).mp htraj
    set e : ℕ → ℝ := fun j ↦ |yNum j - y (gridNode x₀ h j)|
    have hE0 : runningMaxErr e 0 = 0 := by rw [runningMaxErr_zero]; simp [e, htraj0, hy0]
    have hstep : ∀ i, i < N →
        runningMaxErr e (i + 1) ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 := by
      intro i hiN
      have hi1_le : gridNode x₀ h (i + 1) ≤ X :=
        (gridNode_mono hh.le (Nat.succ_le_of_lt hiN)).trans hNX
      have he_succ : e (i + 1) ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 :=
        implicitVolterra_oneStep_error hh hcontr (htrajStep i) hi1_le
          hX_nn hLf_nn hLK_nn hMy2_nn hMK2_nn hyC2 hsolDeriv hMy2 hMK2 hfLip hKLip
      have hE_nn : 0 ≤ runningMaxErr e i :=
        (abs_nonneg _).trans (le_runningMaxErr (e := e) (j := i) (i := i) le_rfl)
      have hEi_le : runningMaxErr e i ≤ (1 + h * L) * runningMaxErr e i + Cloc * h ^ 2 := by
        have hpos : 0 ≤ h * L * runningMaxErr e i + Cloc * h ^ 2 := by positivity
        linarith
      exact runningMaxErr_succ_le hEi_le he_succ
    have hgron := discrete_gronwall_bound (runningMaxErr e) N h L Cloc
      hh hL_pos hCloc_nn hE0 hstep N le_rfl
    have hNh_le : (N : ℝ) * h ≤ X - x₀ := by
      have := sub_le_sub_right hNX x₀
      rwa [gridNode_def, add_sub_cancel_left] at this
    calc |yNum N - y (gridNode x₀ h N)|
        = e N := rfl
      _ ≤ runningMaxErr e N := le_runningMaxErr le_rfl
      _ ≤ (Cloc / L) * (Real.exp ((N : ℝ) * h * L) - 1) * h := hgron
      _ ≤ (Cloc / L) * (Real.exp ((X - x₀) * L) - 1) * h := by gcongr

/-- Concrete non-vacuity witness instantiating `explicitVolterraSeq_firstOrder_error` on
`y(x) = x ^ 2 + 1`, `f(x, u) = x`, `K(x, u, t) = u - t ^ 2` on `[0, 1]`. -/
theorem firstOrder_convergence_witness :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (i : ℕ), 0 < h → gridNode 0 h i ≤ 1 →
      |explicitVolterraSeq (fun x _ ↦ x) (fun _ u t ↦ u - t ^ 2) 0 1 h i -
        ((gridNode 0 h i) ^ 2 + 1)| ≤ C * h := by
  refine explicitVolterraSeq_firstOrder_error
    (fun x _ ↦ x) (fun _ u t ↦ u - t ^ 2) 0 1 1 0 1 2 0 (fun x ↦ x ^ 2 + 1)
    zero_lt_one
    quadraticVolterraWitness_isFirstOrder.1
    ((contDiff_id.pow 2).add contDiff_const).contDiffOn
    ?_ ?_ ?_ ?_ ?_
  · simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ)).hasDerivWithinAt
  · intro t _
    have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2 + 1) t = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun x : ℝ ↦ x ^ 2 + 1) = fun x : ℝ ↦ 2 * x := by
        ext x
        simp [((hasDerivAt_pow 2 x).add_const (1 : ℝ)).deriv]
      rw [hd1]
      simp
    rw [hd2]
    norm_num
  · intro x _
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, fun _ _ ↦ hasDerivAt_const _ _,
      intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
    intro t _
    have hconst : (fun s : ℝ ↦ (s ^ 2 + 1) - s ^ 2) = fun _ ↦ (1 : ℝ) := by ext s; ring
    rw [hconst]
    exact hasDerivAt_const t (1 : ℝ)
  · intro x u v; simp
  · intro x u v t
    rw [show (u - t ^ 2) - (v - t ^ 2) = u - v by ring, one_mul]

end FirstOrderConvergence

end Papers.arxiv_2306_12600
