module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Controlled Functions, Pseudo-Lipschitz Functions, and Euclidean Norm Bridges for AMP

This module formalizes the function-class hierarchy, finite-dimensional $\ell^2$/$\ell^\lambda$ norm
equivalence inequalities, canonical `EuclideanSpace ℝ (Fin t)` bridges, and linear/affine
composition closure from Section I, Section III.A.1, Appendix A, and Appendix G of Dang Qua Nguyen
and Taejoon Kim, *"On the Stability of Approximate Message Passing with Independent Measurement
Ensembles"* (arXiv:2305.08754v4).

## Main declarations

* `vecL2Norm`, `vecLpNorm`, `vecLpSum`, and `vecL2Norm_eq_norm_toLp`: Euclidean norm
  $\|\mathbf{x}\|_2$, $\ell^p$ quasinorm $\|\mathbf{x}\|_p$, coordinate power sum
  $\|\mathbf{x}\|_p^p = \sum_{i=1}^t |x_i|^p$, and identification with `‖WithLp.toLp 2 x‖`.
* `vecL2Norm_rpow_le_vecLpSum`, `vecLpSum_le_card_rpow_mul_vecL2Norm_rpow`,
  `vecLpNorm_le_card_rpow_mul_vecL2Norm`, `rpow_sum_abs_le_card_rpow_mul_vecLpSum`,
  `rpow_abs_sum_le_card_rpow_mul_vecLpSum`: norm equivalences $\|\mathbf{x}\|_2 \le
  \|\mathbf{x}\|_\lambda \le t^{1/\lambda - 1/2} \|\mathbf{x}\|_2$ for $1 \le \lambda \le 2$ and
  $\|\mathbf{x}\|_1^\lambda \le t^{\lambda - 1} \|\mathbf{x}\|_\lambda^\lambda$ for $1 \le \lambda$.
* `IsPseudoLipschitz`, `isPseudoLipschitz_iff_norm_toLp`, `isPseudoLipschitz_iff_euclideanSpace`,
  and `IsPseudoLipschitz.exists_abs_le`: pseudo-Lipschitz functions of order $k > 1$, canonical
  `EuclideanSpace` norm equivalences, and order-$k$ polynomial growth bound.
* `IsControlledFunction`, `isControlledFunction_iff_norm_toLp`,
  `isControlledFunction_iff_euclideanSpace`, `isControlledFunction_exp_vecLpSum`,
  `isControlledFunction_iff_vecLpSum`, `IsPseudoLipschitz.isControlledFunction`, and
  `IsControlledFunction.comp_linearMap`: controlled functions and closure under algebraic
  operations, real powers, and linear/affine maps.
* `exp_vecLpSum_four_counterexample` and `not_forall_vecLpSum_le_card_rpow_inv_sub_half`: concrete
  counterexample at $t = 4$, $\lambda = 3/2$ to the printed exponent $t^{1/\lambda - 1/2}$ in
  Section III.A.1, eq. (2).

## Source correspondence

* Section III.A.1 (`MainResult.tex` lines 25–48) ↔ `vecL2Norm`, `vecLpSum`, `vecLpNorm`,
  `vecL2Norm_eq_norm_toLp`, `IsControlledFunction`, `isControlledFunction_iff_norm_toLp`,
  `vecL2Norm_rpow_le_vecLpSum`, `vecLpSum_le_card_rpow_mul_vecL2Norm_rpow`,
  `vecLpNorm_le_card_rpow_mul_vecL2Norm`, `abs_le_mul_exp_vecLpSum_of_abs_le_mul_exp_vecL2Norm`,
  `mul_exp_vecLpSum_le_mul_exp_card_rpow_mul_vecL2Norm_rpow`, `isControlledFunction_exp_vecLpSum`,
  `isControlledFunction_iff_vecLpSum`, `not_forall_vecLpSum_le_card_rpow_inv_sub_half`.
* Section I (`Intro.tex` lines 69–79) and Appendix A (`Appendix.tex` lines 2–5) ↔
  `IsPseudoLipschitz`, `isPseudoLipschitz_iff_norm_toLp`, `IsPseudoLipschitz.exists_abs_le`,
  `IsPseudoLipschitz.isControlledFunction`.
* Section IV (`Proof2Steps.tex` line 139), Appendix G (`Appendix.tex` lines 74–84), and Appendix H
  (`Appendix.tex` lines 134, 241, 345, 435) ↔ `rpow_sum_abs_le_card_rpow_mul_vecLpSum`,
  `rpow_abs_sum_le_card_rpow_mul_vecLpSum`, `IsControlledFunction.rpow_abs`,
  `IsControlledFunction.sq`, `isControlledFunction_sq_apply`,
  `IsControlledFunction.comp_linearMap`, `IsControlledFunction.comp_euclideanCLM_add`.

## Formalization notes

* In Section III.A.1, eq. (2) (`MainResult.tex` line 45), raising
  $\|\mathbf{x}\|_\lambda \le t^{1/\lambda - 1/2} \|\mathbf{x}\|_2$ to the power $\lambda$ yields
  $\|\mathbf{x}\|_\lambda^\lambda \le t^{1 - \lambda/2} \|\mathbf{x}\|_2^\lambda$, so the second
  inequality in eq. (2) has exponent $t^{1 - \lambda/2}$ rather than $t^{1/\lambda - 1/2}$. At
  $t = 4$, $\lambda = 3/2 \in [1, 2)$, $c_1 = c_2 = 1$, and $\mathbf{x} = (1, 1, 1, 1)$, one has
  $\|\mathbf{x}\|_\lambda^\lambda = 4$ while
  $t^{1/\lambda - 1/2} \|\mathbf{x}\|_2^\lambda = 2^{11/6} < 4$
  (`not_forall_vecLpSum_le_card_rpow_inv_sub_half`). We formalize the sharp repaired bound in
  `vecLpSum_le_card_rpow_mul_vecL2Norm_rpow` and
  `mul_exp_vecLpSum_le_mul_exp_card_rpow_mul_vecL2Norm_rpow`.
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Real
open scoped ENNReal NNReal

/-! ### Part A: Euclidean and $\ell^\lambda$ Norms on `Fin t → ℝ` and `EuclideanSpace` Bridges -/

/-- The Euclidean ($\ell^2$) norm $\|\mathbf{x}\|_2 = \sqrt{\sum_{i=1}^t x_i^2}$ of a vector
`x : Fin t → ℝ`. -/
noncomputable def vecL2Norm {t : ℕ} (x : Fin t → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin t, (x i) ^ 2)

/-- Defining formula for `vecL2Norm`. -/
theorem vecL2Norm_def {t : ℕ} (x : Fin t → ℝ) :
    vecL2Norm x = Real.sqrt (∑ i : Fin t, (x i) ^ 2) := rfl

/-- Exact identification of `vecL2Norm x` with the canonical `EuclideanSpace ℝ (Fin t)` norm
`‖WithLp.toLp 2 x‖`. -/
@[simp]
theorem vecL2Norm_eq_norm_toLp {t : ℕ} (x : Fin t → ℝ) :
    vecL2Norm x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, vecL2Norm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Evaluating `vecL2Norm` on `WithLp.ofLp x` for `x : EuclideanSpace ℝ (Fin t)` yields `‖x‖`. -/
theorem vecL2Norm_ofLp {t : ℕ} (x : EuclideanSpace ℝ (Fin t)) :
    vecL2Norm (WithLp.ofLp x) = ‖x‖ := by simp

/-- The Euclidean norm `vecL2Norm x` is nonnegative. -/
theorem vecL2Norm_nonneg {t : ℕ} (x : Fin t → ℝ) : 0 ≤ vecL2Norm x := Real.sqrt_nonneg _

/-- The square of `vecL2Norm x` is the sum of squares of the coordinates of `x`. -/
@[grind =]
theorem sq_vecL2Norm {t : ℕ} (x : Fin t → ℝ) : (vecL2Norm x) ^ 2 = ∑ i : Fin t, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

/-- The Euclidean norm of the zero vector is `0`. -/
@[grind =]
theorem vecL2Norm_zero {t : ℕ} : vecL2Norm (0 : Fin t → ℝ) = 0 := by simp

/-- The Euclidean norm is invariant under negation. -/
@[grind =]
theorem vecL2Norm_neg {t : ℕ} (x : Fin t → ℝ) : vecL2Norm (-x) = vecL2Norm x := by simp

/-- The Euclidean norm of `x - y` is symmetric in `x` and `y`. -/
theorem vecL2Norm_sub_comm {t : ℕ} (x y : Fin t → ℝ) :
    vecL2Norm (x - y) = vecL2Norm (y - x) := by
  rw [← vecL2Norm_neg (x - y), neg_sub]

/-- Each coordinate of `x` is bounded in absolute value by `vecL2Norm x`. -/
theorem abs_apply_le_vecL2Norm {t : ℕ} (x : Fin t → ℝ) (i : Fin t) :
    |x i| ≤ vecL2Norm x := by
  rw [← Real.sqrt_sq_eq_abs, vecL2Norm]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))

/-- The coordinate power sum $\|\mathbf{x}\|_p^p = \sum_{i=1}^t |x_i|^p$ on `Fin t → ℝ`. -/
noncomputable def vecLpSum {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : ℝ :=
  ∑ i : Fin t, |x i| ^ p

/-- Defining formula for `vecLpSum`. -/
theorem vecLpSum_def {t : ℕ} (p : ℝ) (x : Fin t → ℝ) :
    vecLpSum p x = ∑ i : Fin t, |x i| ^ p := rfl

/-- The coordinate power sum `vecLpSum p x` is nonnegative. -/
@[simp]
theorem vecLpSum_nonneg {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : 0 ≤ vecLpSum p x :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p

/-- For `p > 0`, `vecLpSum p 0 = 0`. -/
@[simp, grind =]
theorem vecLpSum_zero {t : ℕ} {p : ℝ} (hp : 0 < p) : vecLpSum p (0 : Fin t → ℝ) = 0 := by
  simp [vecLpSum, Real.zero_rpow hp.ne']

/-- The coordinate power sum `vecLpSum p` is invariant under negation. -/
@[simp, grind =]
theorem vecLpSum_neg {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : vecLpSum p (-x) = vecLpSum p x := by
  simp [vecLpSum]

/-- Each coordinate power `|x i| ^ p` is bounded by `vecLpSum p x`. -/
theorem rpow_abs_apply_le_vecLpSum {t : ℕ} (p : ℝ) (x : Fin t → ℝ) (i : Fin t) :
    |x i| ^ p ≤ vecLpSum p x :=
  Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p) (Finset.mem_univ i)

/-- At `p = 2`, `vecLpSum 2 x` coincides with `(vecL2Norm x) ^ 2`. -/
@[simp, grind =]
theorem vecLpSum_two_eq_sq_vecL2Norm {t : ℕ} (x : Fin t → ℝ) :
    vecLpSum 2 x = (vecL2Norm x) ^ 2 := by
  rw [sq_vecL2Norm, vecLpSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- The $\ell^p$ quasinorm $\|\mathbf{x}\|_p = (\sum_{i=1}^t |x_i|^p)^{1/p}$ on `Fin t → ℝ`. -/
noncomputable def vecLpNorm {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : ℝ :=
  (∑ i : Fin t, |x i| ^ p) ^ (1 / p)

/-- Defining formula for `vecLpNorm`. -/
theorem vecLpNorm_def {t : ℕ} (p : ℝ) (x : Fin t → ℝ) :
    vecLpNorm p x = (∑ i : Fin t, |x i| ^ p) ^ (1 / p) := rfl

/-- `vecLpNorm p x` is `(vecLpSum p x) ^ (1 / p)`. -/
theorem vecLpNorm_eq_rpow_vecLpSum {t : ℕ} (p : ℝ) (x : Fin t → ℝ) :
    vecLpNorm p x = (vecLpSum p x) ^ (1 / p) := rfl

/-- The $\ell^p$ quasinorm `vecLpNorm p x` is nonnegative. -/
@[simp]
theorem vecLpNorm_nonneg {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : 0 ≤ vecLpNorm p x :=
  Real.rpow_nonneg (vecLpSum_nonneg p x) (1 / p)

/-- For `p > 0`, `(vecLpNorm p x) ^ p = vecLpSum p x`. -/
@[simp, grind =]
theorem rpow_vecLpNorm {t : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin t → ℝ) :
    (vecLpNorm p x) ^ p = vecLpSum p x := by
  rw [vecLpNorm_eq_rpow_vecLpSum, ← Real.rpow_mul (vecLpSum_nonneg p x),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For `p > 0`, `vecLpNorm p 0 = 0`. -/
@[simp, grind =]
theorem vecLpNorm_zero {t : ℕ} {p : ℝ} (hp : 0 < p) : vecLpNorm p (0 : Fin t → ℝ) = 0 := by
  rw [vecLpNorm_eq_rpow_vecLpSum, vecLpSum_zero hp, Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- The $\ell^p$ quasinorm `vecLpNorm p` is invariant under negation. -/
@[simp, grind =]
theorem vecLpNorm_neg {t : ℕ} (p : ℝ) (x : Fin t → ℝ) : vecLpNorm p (-x) = vecLpNorm p x := by
  simp [vecLpNorm]

/-- At `p = 2`, `vecLpNorm 2 x` coincides with `vecL2Norm x`. -/
@[simp, grind =]
theorem vecLpNorm_two_eq_vecL2Norm {t : ℕ} (x : Fin t → ℝ) :
    vecLpNorm 2 x = vecL2Norm x := by
  rw [vecLpNorm_eq_rpow_vecLpSum, vecLpSum_two_eq_sq_vecL2Norm, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (vecL2Norm_nonneg x)]

/-- Minkowski's triangle inequality for `vecLpNorm p` when `1 ≤ p`. -/
theorem vecLpNorm_add_le {t : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Fin t → ℝ) :
    vecLpNorm p (x + y) ≤ vecLpNorm p x + vecLpNorm p y :=
  Real.Lp_add_le Finset.univ x y hp

/-- Triangle inequality for the Euclidean norm `vecL2Norm` on `Fin t → ℝ`. -/
theorem vecL2Norm_add_le {t : ℕ} (x y : Fin t → ℝ) :
    vecL2Norm (x + y) ≤ vecL2Norm x + vecL2Norm y := by
  simpa only [vecLpNorm_two_eq_vecL2Norm] using vecLpNorm_add_le (p := 2) (by norm_num) x y

/-- Subadditivity of `r ↦ r ^ q` for `0 < q ≤ 1` over a finite sum of nonnegative terms. -/
private theorem rpow_sum_le_sum_rpow_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, (f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nonneg : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow ha_nonneg hs_nonneg hq0.le hq1).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- Lower $\ell^\lambda$ power-sum bound: for `1 ≤ lam ≤ 2` and `x : Fin t → ℝ`,
$\|\mathbf{x}\|_2^\lambda \le \|\mathbf{x}\|_\lambda^\lambda$. -/
theorem vecL2Norm_rpow_le_vecLpSum {t : ℕ} {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (x : Fin t → ℝ) :
    (vecL2Norm x) ^ lam ≤ vecLpSum lam x := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin t, (x i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  calc
    (vecL2Norm x) ^ lam = ((∑ i : Fin t, (x i) ^ 2) ^ (1 / 2 : ℝ)) ^ lam := by
      rw [vecL2Norm, Real.sqrt_eq_rpow]
    _ = (∑ i : Fin t, (x i) ^ 2) ^ (lam / 2) := by
      rw [← Real.rpow_mul hsum_nonneg, one_div_mul_eq_div]
    _ ≤ ∑ i : Fin t, ((x i) ^ 2) ^ (lam / 2) :=
      rpow_sum_le_sum_rpow_of_le_one Finset.univ (fun i ↦ (x i) ^ 2)
        (fun i _ ↦ sq_nonneg (x i)) (by linarith) (by linarith)
    _ = vecLpSum lam x := by
      rw [vecLpSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (x i), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg (x i)),
        mul_div_cancel₀ _ two_ne_zero]

/-- Lower $\ell^\lambda$ norm bound: for `1 ≤ lam ≤ 2` and `x : Fin t → ℝ`,
$\|\mathbf{x}\|_2 \le \|\mathbf{x}\|_\lambda$. -/
theorem vecL2Norm_le_vecLpNorm {t : ℕ} {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (x : Fin t → ℝ) :
    vecL2Norm x ≤ vecLpNorm lam x := by
  have hlam_pos : 0 < lam := by linarith
  calc
    vecL2Norm x = ((vecL2Norm x) ^ lam) ^ (1 / lam) := by
      rw [← Real.rpow_mul (vecL2Norm_nonneg x), mul_one_div_cancel hlam_pos.ne', Real.rpow_one]
    _ ≤ (vecLpSum lam x) ^ (1 / lam) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (vecL2Norm_nonneg x) lam)
        (vecL2Norm_rpow_le_vecLpSum hlam1 hlam2 x) (by positivity)
    _ = vecLpNorm lam x := rfl

/-- Upper $\ell^\lambda$ power-sum bound: for `1 ≤ lam ≤ 2` and `x : Fin t → ℝ`,
$\|\mathbf{x}\|_\lambda^\lambda \le t^{1 - \lambda/2} \|\mathbf{x}\|_2^\lambda$. -/
theorem vecLpSum_le_card_rpow_mul_vecL2Norm_rpow {t : ℕ} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (x : Fin t → ℝ) :
    vecLpSum lam x ≤ (t : ℝ) ^ (1 - lam / 2) * (vecL2Norm x) ^ lam := by
  have hlam_pos : 0 < lam := by linarith
  have hp : 1 ≤ 2 / lam := (one_le_div hlam_pos).mpr hlam2
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hp
    (fun _ : Fin t ↦ (1 : ℝ)) (fun i : Fin t ↦ |x i| ^ lam)
    (fun _ ↦ zero_le_one) (fun i ↦ Real.rpow_nonneg (abs_nonneg (x i)) lam)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_div] at hholder
  refine hholder.trans (le_of_eq ?_)
  congr 1
  have hsum_eq : ∑ i : Fin t, (|x i| ^ lam) ^ (2 / lam) = ∑ i : Fin t, (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (x i)), mul_div_cancel₀ _ hlam_pos.ne', Real.rpow_two, sq_abs]
  rw [hsum_eq, vecL2Norm, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)), one_div_mul_eq_div]

/-- Upper $\ell^\lambda$ norm bound: for `1 ≤ lam ≤ 2` and `x : Fin t → ℝ`,
$\|\mathbf{x}\|_\lambda \le t^{1/\lambda - 1/2} \|\mathbf{x}\|_2$. -/
theorem vecLpNorm_le_card_rpow_mul_vecL2Norm {t : ℕ} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2) (x : Fin t → ℝ) :
    vecLpNorm lam x ≤ (t : ℝ) ^ (1 / lam - 1 / 2) * vecL2Norm x := by
  have hlam_pos : 0 < lam := by linarith
  calc
    vecLpNorm lam x = (vecLpSum lam x) ^ (1 / lam) := rfl
    _ ≤ ((t : ℝ) ^ (1 - lam / 2) * (vecL2Norm x) ^ lam) ^ (1 / lam) :=
      Real.rpow_le_rpow (vecLpSum_nonneg lam x)
        (vecLpSum_le_card_rpow_mul_vecL2Norm_rpow hlam1 hlam2 x) (by positivity)
    _ = ((t : ℝ) ^ (1 - lam / 2)) ^ (1 / lam) * ((vecL2Norm x) ^ lam) ^ (1 / lam) :=
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg t) _)
        (Real.rpow_nonneg (vecL2Norm_nonneg x) _)
    _ = (t : ℝ) ^ (1 / lam - 1 / 2) * vecL2Norm x := by
      rw [← Real.rpow_mul (Nat.cast_nonneg t), ← Real.rpow_mul (vecL2Norm_nonneg x),
        mul_one_div_cancel hlam_pos.ne', Real.rpow_one]
      congr 2
      field_simp

/-- Finite-dimensional $\ell^1$–$\ell^\lambda$ power-sum inequality: for `1 ≤ lam` and
`x : Fin t → ℝ`, $\|\mathbf{x}\|_1^\lambda = (\sum_{i=1}^t |x_i|)^\lambda \le
t^{\lambda - 1} \|\mathbf{x}\|_\lambda^\lambda$. -/
theorem rpow_sum_abs_le_card_rpow_mul_vecLpSum {t : ℕ} {lam : ℝ} (hlam1 : 1 ≤ lam)
    (x : Fin t → ℝ) :
    (∑ i : Fin t, |x i|) ^ lam ≤ (t : ℝ) ^ (lam - 1) * vecLpSum lam x := by
  simpa only [Finset.card_univ, Fintype.card_fin, vecLpSum] using
    Real.rpow_sum_le_const_mul_sum_rpow Finset.univ x hlam1

/-- Power-of-sum bound: for `1 ≤ lam` and `x : Fin t → ℝ`,
$|\sum_{i=1}^t x_i|^\lambda \le t^{\lambda - 1} \|\mathbf{x}\|_\lambda^\lambda$. -/
theorem rpow_abs_sum_le_card_rpow_mul_vecLpSum {t : ℕ} {lam : ℝ} (hlam1 : 1 ≤ lam)
    (x : Fin t → ℝ) :
    |∑ i : Fin t, x i| ^ lam ≤ (t : ℝ) ^ (lam - 1) * vecLpSum lam x := by
  refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs x Finset.univ)
    (by linarith)).trans (rpow_sum_abs_le_card_rpow_mul_vecLpSum hlam1 x)

/-! ### Part B: Pseudo-Lipschitz Functions -/

/-- A function `f : (Fin n → ℝ) → ℝ` is pseudo-Lipschitz of order `k` if `1 < k` and there exists
`L > 0` such that $|f(\mathbf{x}) - f(\mathbf{y})| \le
L(1 + \|\mathbf{x}\|_2^{k-1} + \|\mathbf{y}\|_2^{k-1}) \|\mathbf{x} - \mathbf{y}\|_2$ for all
`x, y : Fin n → ℝ`. -/
def IsPseudoLipschitz {n : ℕ} (k : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  1 < k ∧ ∃ L > 0, ∀ x y : Fin n → ℝ,
    |f x - f y| ≤
      L * (1 + (vecL2Norm x) ^ (k - 1) + (vecL2Norm y) ^ (k - 1)) * vecL2Norm (x - y)

/-- Defining formula for `IsPseudoLipschitz`. -/
theorem isPseudoLipschitz_def {n : ℕ} (k : ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsPseudoLipschitz k f =
      (1 < k ∧ ∃ L > 0, ∀ x y : Fin n → ℝ,
        |f x - f y| ≤
          L * (1 + (vecL2Norm x) ^ (k - 1) + (vecL2Norm y) ^ (k - 1)) * vecL2Norm (x - y)) := rfl

/-- Unfolding equivalence for `IsPseudoLipschitz`. -/
@[simp, grind =]
theorem isPseudoLipschitz_iff {n : ℕ} {k : ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsPseudoLipschitz k f ↔
      1 < k ∧ ∃ L > 0, ∀ x y : Fin n → ℝ,
        |f x - f y| ≤
          L * (1 + (vecL2Norm x) ^ (k - 1) + (vecL2Norm y) ^ (k - 1)) * vecL2Norm (x - y) :=
  Iff.rfl

/-- Equivalence of `IsPseudoLipschitz k f` with the pseudo-Lipschitz condition expressed in terms
of the canonical `EuclideanSpace ℝ (Fin n)` norm `‖WithLp.toLp 2 ·‖`. -/
theorem isPseudoLipschitz_iff_norm_toLp {n : ℕ} {k : ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsPseudoLipschitz k f ↔
      1 < k ∧ ∃ L > 0, ∀ x y : Fin n → ℝ,
        |f x - f y| ≤
          L * (1 + ‖WithLp.toLp 2 x‖ ^ (k - 1) + ‖WithLp.toLp 2 y‖ ^ (k - 1)) *
            ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  simp [IsPseudoLipschitz, WithLp.toLp_sub]

/-- Equivalence of `IsPseudoLipschitz k f` with the pseudo-Lipschitz bound quantified directly over
`EuclideanSpace ℝ (Fin n)`. -/
theorem isPseudoLipschitz_iff_euclideanSpace {n : ℕ} {k : ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsPseudoLipschitz k f ↔
      1 < k ∧ ∃ L > 0, ∀ x y : EuclideanSpace ℝ (Fin n),
        |f (WithLp.ofLp x) - f (WithLp.ofLp y)| ≤
          L * (1 + ‖x‖ ^ (k - 1) + ‖y‖ ^ (k - 1)) * ‖x - y‖ := by
  rw [isPseudoLipschitz_iff_norm_toLp]
  refine and_congr_right fun _ ↦ exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x y ↦ by simpa only [WithLp.toLp_ofLp] using h (WithLp.ofLp x) (WithLp.ofLp y),
    fun h x y ↦ by simpa only [WithLp.ofLp_toLp] using h (WithLp.toLp 2 x) (WithLp.toLp 2 y)⟩

/-- Helper bound: for `u ≥ 0` and `0 ≤ p ≤ q`, `u ^ p ≤ 1 + u ^ q`. -/
private theorem rpow_le_one_add_rpow_of_le {u p q : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hpq : p ≤ q) :
    u ^ p ≤ 1 + u ^ q := by
  rcases le_or_gt u 1 with hu1 | hu1
  · linarith [Real.rpow_le_one hu hu1 hp, Real.rpow_nonneg hu q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hu1.le hpq]

/-- Polynomial growth bound for pseudo-Lipschitz functions: if `IsPseudoLipschitz k f`, then there
exists `C > 0` such that `|f x| ≤ C * (1 + (vecL2Norm x) ^ k)` for all `x : Fin n → ℝ`. -/
theorem IsPseudoLipschitz.exists_abs_le {n : ℕ} {k : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsPseudoLipschitz k f) :
    ∃ C > 0, ∀ x : Fin n → ℝ, |f x| ≤ C * (1 + (vecL2Norm x) ^ k) := by
  rcases hf with ⟨hk, L, hL, hlip⟩
  refine ⟨|f 0| + 2 * L, by positivity, fun x ↦ ?_⟩
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have h0 := hlip x 0
  rw [vecL2Norm_zero, Real.zero_rpow hk1.ne', add_zero, sub_zero] at h0
  have hu : 0 ≤ vecL2Norm x := vecL2Norm_nonneg x
  have hmul : (vecL2Norm x) ^ (k - 1) * vecL2Norm x = (vecL2Norm x) ^ k := by
    rw [← Real.rpow_add_one' hu (by linarith), sub_add_cancel]
  have hu_le : vecL2Norm x ≤ 1 + (vecL2Norm x) ^ k := by
    simpa only [Real.rpow_one] using rpow_le_one_add_rpow_of_le hu zero_le_one hk.le
  have hfx : |f x| ≤ |f 0| + |f x - f 0| := by
    simpa only [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)
  have h0' : L * (1 + (vecL2Norm x) ^ (k - 1)) * vecL2Norm x =
      L * vecL2Norm x + L * (vecL2Norm x) ^ k := by
    rw [show L * (1 + (vecL2Norm x) ^ (k - 1)) * vecL2Norm x =
      L * vecL2Norm x + L * ((vecL2Norm x) ^ (k - 1) * vecL2Norm x) by ring, hmul]
  have hpos_k : 0 ≤ (vecL2Norm x) ^ k := Real.rpow_nonneg hu k
  have hpos_f0 : 0 ≤ |f 0| := abs_nonneg (f 0)
  nlinarith

/-! ### Part C: Controlled Functions and Linear/Affine Composition Closure -/

/-- A function `φ : (Fin t → ℝ) → ℝ` is a controlled function if there exist constants `c₁ > 0`,
`c₂ > 0`, and `1 ≤ lam < 2` such that
$|\phi(\mathbf{x})| \le c_1 \exp(c_2 \|\mathbf{x}\|_2^\lambda)$ for all `x : Fin t → ℝ`. -/
def IsControlledFunction {t : ℕ} (φ : (Fin t → ℝ) → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
    ∀ x : Fin t → ℝ, |φ x| ≤ c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam)

/-- Defining formula for `IsControlledFunction`. -/
theorem isControlledFunction_def {t : ℕ} (φ : (Fin t → ℝ) → ℝ) :
    IsControlledFunction φ =
      (∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
        ∀ x : Fin t → ℝ, |φ x| ≤ c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam)) := rfl

/-- Unfolding equivalence for `IsControlledFunction`. -/
@[simp, grind =]
theorem isControlledFunction_iff {t : ℕ} {φ : (Fin t → ℝ) → ℝ} :
    IsControlledFunction φ ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
        ∀ x : Fin t → ℝ, |φ x| ≤ c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam) := Iff.rfl

/-- Equivalence of `IsControlledFunction φ` with sub-Gaussian exponential growth in the canonical
`EuclideanSpace ℝ (Fin t)` norm `‖WithLp.toLp 2 x‖`. -/
theorem isControlledFunction_iff_norm_toLp {t : ℕ} {φ : (Fin t → ℝ) → ℝ} :
    IsControlledFunction φ ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
        ∀ x : Fin t → ℝ, |φ x| ≤ c₁ * Real.exp (c₂ * ‖WithLp.toLp 2 x‖ ^ lam) := by
  simp [IsControlledFunction]

/-- Equivalence of `IsControlledFunction φ` with sub-Gaussian exponential growth quantified directly
over `EuclideanSpace ℝ (Fin t)`. -/
theorem isControlledFunction_iff_euclideanSpace {t : ℕ} {φ : (Fin t → ℝ) → ℝ} :
    IsControlledFunction φ ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
        ∀ x : EuclideanSpace ℝ (Fin t),
          |φ (WithLp.ofLp x)| ≤ c₁ * Real.exp (c₂ * ‖x‖ ^ lam) := by
  rw [isControlledFunction_iff_norm_toLp]
  refine exists_congr fun c₁ ↦ and_congr_right fun _ ↦
    exists_congr fun c₂ ↦ and_congr_right fun _ ↦
    exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x ↦ by simpa only [WithLp.toLp_ofLp] using h (WithLp.ofLp x),
    fun h x ↦ by simpa only [WithLp.ofLp_toLp] using h (WithLp.toLp 2 x)⟩

/-- If $|\phi(\mathbf{x})| \le c_1 \exp(c_2 \|\mathbf{x}\|_2^\lambda)$ with `0 ≤ c₁`, `0 ≤ c₂`,
and `1 ≤ lam ≤ 2`, then $|\phi(\mathbf{x})| \le c_1 \exp(c_2 \|\mathbf{x}\|_\lambda^\lambda)$. -/
theorem abs_le_mul_exp_vecLpSum_of_abs_le_mul_exp_vecL2Norm {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    {c₁ c₂ lam : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    {x : Fin t → ℝ} (hx : |φ x| ≤ c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam)) :
    |φ x| ≤ c₁ * Real.exp (c₂ * vecLpSum lam x) := by
  refine hx.trans ?_
  gcongr
  exact vecL2Norm_rpow_le_vecLpSum hlam1 hlam2 x

/-- For `0 ≤ c₁`, `0 ≤ c₂`, `1 ≤ lam ≤ 2`, and `x : Fin t → ℝ`,
$c_1 \exp(c_2 \|\mathbf{x}\|_\lambda^\lambda) \le
c_1 \exp(c_2 t^{1 - \lambda/2} \|\mathbf{x}\|_2^\lambda)$. -/
theorem mul_exp_vecLpSum_le_mul_exp_card_rpow_mul_vecL2Norm_rpow {t : ℕ}
    {c₁ c₂ lam : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (x : Fin t → ℝ) :
    c₁ * Real.exp (c₂ * vecLpSum lam x) ≤
      c₁ * Real.exp (c₂ * (t : ℝ) ^ (1 - lam / 2) * (vecL2Norm x) ^ lam) := by
  rw [mul_assoc c₂]
  gcongr
  exact vecLpSum_le_card_rpow_mul_vecL2Norm_rpow hlam1 hlam2 x

/-- For `c₁ > 0`, `c₂ > 0`, and `1 ≤ lam < 2`, the coordinate-sum exponential
`x ↦ c₁ * Real.exp (c₂ * vecLpSum lam x)` is a controlled function. -/
theorem isControlledFunction_exp_vecLpSum {t : ℕ} {c₁ c₂ lam : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    IsControlledFunction (fun x : Fin t → ℝ ↦ c₁ * Real.exp (c₂ * vecLpSum lam x)) := by
  let K : ℝ := max 1 ((t : ℝ) ^ (1 - lam / 2))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₁, hc₁, c₂ * K, mul_pos hc₂ hK, lam, hlam1, hlam2, fun x ↦ ?_⟩
  rw [abs_of_pos (mul_pos hc₁ (Real.exp_pos _))]
  refine (mul_exp_vecLpSum_le_mul_exp_card_rpow_mul_vecL2Norm_rpow
    hc₁.le hc₂.le hlam1 hlam2.le x).trans ?_
  gcongr
  · exact Real.rpow_nonneg (vecL2Norm_nonneg x) lam
  · exact le_max_right _ _

/-- Coordinate-sum characterization of controlled functions: `φ` is a controlled function if and
only if there exist `c₁ > 0`, `c₂ > 0`, and `1 ≤ lam < 2` such that
$|\phi(\mathbf{x})| \le c_1 \exp(c_2 \|\mathbf{x}\|_\lambda^\lambda)$ for all `x`. -/
theorem isControlledFunction_iff_vecLpSum {t : ℕ} {φ : (Fin t → ℝ) → ℝ} :
    IsControlledFunction φ ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
        ∀ x : Fin t → ℝ, |φ x| ≤ c₁ * Real.exp (c₂ * vecLpSum lam x) := by
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hφ⟩
    exact ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, fun x ↦
      abs_le_mul_exp_vecLpSum_of_abs_le_mul_exp_vecL2Norm hc₁.le hc₂.le hlam1 hlam2.le (hφ x)⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hφ⟩
    rcases isControlledFunction_exp_vecLpSum (t := t) hc₁ hc₂ hlam1 hlam2 with
      ⟨d₁, hd₁, d₂, hd₂, μ, hμ1, hμ2, hdom⟩
    exact ⟨d₁, hd₁, d₂, hd₂, μ, hμ1, hμ2, fun x ↦ (hφ x).trans ((le_abs_self _).trans (hdom x))⟩

/-- Concrete witness at `t = 4`, `lam = 3 / 2`, `c₁ = 1`, `c₂ = 1`, and `x = fun _ : Fin 4 ↦ 1`
showing that `fun y ↦ c₁ * Real.exp (c₂ * vecLpSum lam y)` is a controlled function while
$c_1 \exp(c_2 t^{1/\lambda - 1/2} \|\mathbf{x}\|_2^\lambda) <
c_1 \exp(c_2 \|\mathbf{x}\|_\lambda^\lambda)$. -/
theorem exp_vecLpSum_four_counterexample :
    (1 ≤ (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) < 2) ∧
      IsControlledFunction
        (fun y : Fin 4 → ℝ ↦ (1 : ℝ) * Real.exp ((1 : ℝ) * vecLpSum (3 / 2 : ℝ) y)) ∧
      (1 : ℝ) * Real.exp ((1 : ℝ) * (4 : ℝ) ^ (1 / (3 / 2 : ℝ) - 1 / 2) *
          (vecL2Norm (fun _ : Fin 4 ↦ (1 : ℝ))) ^ (3 / 2 : ℝ)) <
        (1 : ℝ) * Real.exp ((1 : ℝ) * vecLpSum (3 / 2 : ℝ) (fun _ : Fin 4 ↦ (1 : ℝ))) := by
  refine ⟨⟨by norm_num, by norm_num⟩,
    isControlledFunction_exp_vecLpSum zero_lt_one zero_lt_one (by norm_num) (by norm_num), ?_⟩
  have hlpsum : vecLpSum (3 / 2 : ℝ) (fun _ : Fin 4 ↦ (1 : ℝ)) = 4 := by norm_num [vecLpSum]
  have hl2 : vecL2Norm (fun _ : Fin 4 ↦ (1 : ℝ)) = 2 := by
    rw [vecL2Norm, show (∑ _ : Fin 4, (1 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hrhs_lt : (4 : ℝ) ^ (1 / (3 / 2 : ℝ) - 1 / 2) * (2 : ℝ) ^ (3 / 2 : ℝ) < 4 := by
    have h4 : (4 : ℝ) ^ (1 / (3 / 2 : ℝ) - 1 / 2) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      norm_num
    rw [h4, ← Real.rpow_add two_pos, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  simp only [one_mul, hlpsum, hl2]
  exact Real.exp_lt_exp.mpr hrhs_lt

/-- The unexponentiated factor $t^{1/\lambda - 1/2}$ does not in general dominate
$\|\mathbf{x}\|_\lambda^\lambda$ by $t^{1/\lambda - 1/2} \|\mathbf{x}\|_2^\lambda$ across
`1 ≤ lam < 2`, as witnessed at `t = 4`, `lam = 3 / 2`, `c₁ = c₂ = 1`, and
`x = fun _ : Fin 4 ↦ 1`. -/
theorem not_forall_vecLpSum_le_card_rpow_inv_sub_half :
    ¬ ∀ (t : ℕ) (c₁ c₂ lam : ℝ) (x : Fin t → ℝ),
      0 < c₁ → 0 < c₂ → 1 ≤ lam → lam < 2 →
      IsControlledFunction (fun y : Fin t → ℝ ↦ c₁ * Real.exp (c₂ * vecLpSum lam y)) →
        c₁ * Real.exp (c₂ * vecLpSum lam x) ≤
          c₁ * Real.exp (c₂ * (t : ℝ) ^ (1 / lam - 1 / 2) * (vecL2Norm x) ^ lam) := by
  intro h
  rcases exp_vecLpSum_four_counterexample with ⟨⟨hlam1, hlam2⟩, hctrl, hlt⟩
  exact hlt.not_ge (h 4 1 1 (3 / 2) (fun _ ↦ 1) zero_lt_one zero_lt_one hlam1 hlam2 hctrl)

/-- Elementary polynomial-to-exponential bound: for `u ≥ 0` and `k > 0`,
`1 + u ^ k ≤ (1 + k ^ k) * Real.exp u`. -/
private theorem one_add_rpow_le_mul_exp {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    1 + u ^ k ≤ (1 + k ^ k) * Real.exp u := by
  have hdiv : u / k ≤ Real.exp (u / k) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (u / k))
  have hrpow : (u / k) ^ k ≤ Real.exp u :=
    (Real.rpow_le_rpow (div_nonneg hu hk.le) hdiv hk.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ u hk.ne'])
  have huk : u ^ k ≤ k ^ k * Real.exp u := by
    rw [show u ^ k = k ^ k * (u / k) ^ k by
      rw [← Real.mul_rpow hk.le (div_nonneg hu hk.le), mul_div_cancel₀ u hk.ne']]
    exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hk.le k)
  linarith [Real.one_le_exp hu]

/-- Every pseudo-Lipschitz function of order `k > 1` is a controlled function. -/
theorem IsPseudoLipschitz.isControlledFunction {n : ℕ} {k : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsPseudoLipschitz k f) : IsControlledFunction f := by
  have hk : 0 < k := zero_lt_one.trans hf.1
  rcases hf.exists_abs_le with ⟨C, hC, hbound⟩
  refine ⟨C * (1 + k ^ k), by positivity, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun x ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  exact (hbound x).trans ((mul_le_mul_of_nonneg_left
    (one_add_rpow_le_mul_exp (vecL2Norm_nonneg x) hk) hC.le).trans (by ring_nf; rfl))

/-- Any constant function is a controlled function. -/
theorem isControlledFunction_const {t : ℕ} (c : ℝ) :
    IsControlledFunction (fun _ : Fin t → ℝ ↦ c) := by
  refine ⟨|c| + 1, by positivity, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun x ↦ ?_⟩
  rw [Real.rpow_one, one_mul]
  nlinarith [Real.one_le_exp (vecL2Norm_nonneg x), abs_nonneg c]

/-- Any coordinate projection `x ↦ x i` is a controlled function. -/
theorem isControlledFunction_apply {t : ℕ} (i : Fin t) :
    IsControlledFunction (fun x : Fin t → ℝ ↦ x i) := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun x ↦ ?_⟩
  rw [one_mul, one_mul, Real.rpow_one]
  exact (abs_apply_le_vecL2Norm x i).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

/-- Controlled functions are closed under scalar multiplication. -/
theorem IsControlledFunction.const_mul {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (a : ℝ) :
    IsControlledFunction (fun x ↦ a * φ x) := by
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  refine ⟨(|a| + 1) * c₁, by positivity, c₂, hc₂, lam, hlam1, hlam2, fun x ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (by linarith) (hbound x) (abs_nonneg _) (by positivity)

/-- Controlled functions are closed under negation. -/
theorem IsControlledFunction.neg {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) : IsControlledFunction (fun x ↦ -φ x) := by
  simpa only [neg_one_mul] using hφ.const_mul (-1)

/-- Monotonicity helper lifting a controlled-growth bound to larger exponent and rate. -/
private theorem exp_rpow_lift_le {u c₁ c₂ C₂ lam₁ lam : ℝ} (hu : 0 ≤ u)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hC₂ : c₂ ≤ C₂) (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ ≤ lam) :
    c₁ * Real.exp (c₂ * u ^ lam₁) ≤ c₁ * Real.exp c₂ * Real.exp (C₂ * u ^ lam) := by
  calc
    c₁ * Real.exp (c₂ * u ^ lam₁) ≤ c₁ * Real.exp (c₂ * (1 + u ^ lam)) := by
      gcongr; exact rpow_le_one_add_rpow_of_le hu hlam₁ hlam
    _ = c₁ * Real.exp c₂ * Real.exp (c₂ * u ^ lam) := by rw [mul_add, mul_one, Real.exp_add]; ring
    _ ≤ c₁ * Real.exp c₂ * Real.exp (C₂ * u ^ lam) := by gcongr

/-- Controlled functions are closed under addition. -/
theorem IsControlledFunction.add {t : ℕ} {φ ψ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hψ : IsControlledFunction ψ) :
    IsControlledFunction (fun x ↦ φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam₁, hlam₁1, hlam₁2, hφ⟩
  rcases hψ with ⟨d₁, hd₁, d₂, hd₂, lam₂, hlam₂1, hlam₂2, hψ⟩
  refine ⟨c₁ * Real.exp c₂ + d₁ * Real.exp d₂, by positivity, max c₂ d₂,
    lt_of_lt_of_le hc₂ (le_max_left _ _), max lam₁ lam₂, le_trans hlam₁1 (le_max_left _ _),
    max_lt hlam₁2 hlam₂2, fun x ↦ ?_⟩
  have h1 := (hφ x).trans (exp_rpow_lift_le (vecL2Norm_nonneg x) hc₁.le hc₂.le (le_max_left c₂ d₂)
    (by linarith) (le_max_left lam₁ lam₂))
  have h2 := (hψ x).trans (exp_rpow_lift_le (vecL2Norm_nonneg x) hd₁.le hd₂.le (le_max_right c₂ d₂)
    (by linarith) (le_max_right lam₁ lam₂))
  linarith [abs_add_le (φ x) (ψ x)]

/-- Controlled functions are closed under subtraction. -/
theorem IsControlledFunction.sub {t : ℕ} {φ ψ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hψ : IsControlledFunction ψ) :
    IsControlledFunction (fun x ↦ φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using hφ.add hψ.neg

/-- Controlled functions are closed under pointwise multiplication. -/
theorem IsControlledFunction.mul {t : ℕ} {φ ψ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hψ : IsControlledFunction ψ) :
    IsControlledFunction (fun x ↦ φ x * ψ x) := by
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam₁, hlam₁1, hlam₁2, hφ⟩
  rcases hψ with ⟨d₁, hd₁, d₂, hd₂, lam₂, hlam₂1, hlam₂2, hψ⟩
  let lam := max lam₁ lam₂
  refine ⟨c₁ * d₁ * Real.exp (c₂ + d₂), by positivity, c₂ + d₂, by positivity,
    lam, le_trans hlam₁1 (le_max_left _ _), max_lt hlam₁2 hlam₂2, fun x ↦ ?_⟩
  have hu : 0 ≤ vecL2Norm x := vecL2Norm_nonneg x
  rw [abs_mul]
  calc
    |φ x| * |ψ x| ≤ (c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam₁)) *
        (d₁ * Real.exp (d₂ * (vecL2Norm x) ^ lam₂)) :=
      mul_le_mul (hφ x) (hψ x) (abs_nonneg _) (by positivity)
    _ = c₁ * d₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam₁ + d₂ * (vecL2Norm x) ^ lam₂) := by
      rw [Real.exp_add]; ring
    _ ≤ c₁ * d₁ * Real.exp (c₂ * (1 + (vecL2Norm x) ^ lam) + d₂ * (1 + (vecL2Norm x) ^ lam)) := by
      gcongr
      · exact rpow_le_one_add_rpow_of_le hu (by linarith) (le_max_left _ _)
      · exact rpow_le_one_add_rpow_of_le hu (by linarith) (le_max_right _ _)
    _ = c₁ * d₁ * Real.exp (c₂ + d₂) * Real.exp ((c₂ + d₂) * (vecL2Norm x) ^ lam) := by
      rw [show c₂ * (1 + (vecL2Norm x) ^ lam) + d₂ * (1 + (vecL2Norm x) ^ lam) =
        (c₂ + d₂) + (c₂ + d₂) * (vecL2Norm x) ^ lam by ring, Real.exp_add, ← mul_assoc]

/-- Controlled functions are closed under positive real powers `x ↦ |φ x| ^ p` for `p > 0`. -/
theorem IsControlledFunction.rpow_abs {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) {p : ℝ} (hp : 0 < p) :
    IsControlledFunction (fun x ↦ |φ x| ^ p) := by
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hφ⟩
  refine ⟨c₁ ^ p, Real.rpow_pos_of_pos hc₁ p, p * c₂, mul_pos hp hc₂, lam, hlam1, hlam2,
    fun x ↦ ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc
    |φ x| ^ p ≤ (c₁ * Real.exp (c₂ * (vecL2Norm x) ^ lam)) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (hφ x) hp.le
    _ = c₁ ^ p * Real.exp (p * c₂ * (vecL2Norm x) ^ lam) := by
      rw [Real.mul_rpow hc₁.le (Real.exp_nonneg _), ← Real.exp_mul, mul_comm (c₂ * _), ← mul_assoc]

/-- Controlled functions are closed under squaring `x ↦ (φ x) ^ 2`. -/
theorem IsControlledFunction.sq {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) : IsControlledFunction (fun x ↦ (φ x) ^ 2) := by
  simpa only [_root_.sq] using hφ.mul hφ

/-- Any squared coordinate `x ↦ (x i) ^ 2` is a controlled function. -/
theorem isControlledFunction_sq_apply {t : ℕ} (i : Fin t) :
    IsControlledFunction (fun x : Fin t → ℝ ↦ (x i) ^ 2) := (isControlledFunction_apply i).sq

/-- Any affine-linear form `x ↦ (∑ i, a i * x i) + b` is a controlled function. -/
theorem isControlledFunction_affine {t : ℕ} (a : Fin t → ℝ) (b : ℝ) :
    IsControlledFunction (fun x : Fin t → ℝ ↦ (∑ i : Fin t, a i * x i) + b) := by
  have hsum : ∀ s : Finset (Fin t),
      IsControlledFunction (fun x : Fin t → ℝ ↦ ∑ i ∈ s, a i * x i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using isControlledFunction_const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((isControlledFunction_apply i).const_mul (a i)).add ih
  exact (hsum Finset.univ).add (isControlledFunction_const b)

/-- Controlled functions are closed under precomposition with any linear map
`L : (Fin s → ℝ) →ₗ[ℝ] (Fin t → ℝ)`. -/
theorem IsControlledFunction.comp_linearMap {t s : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (L : (Fin s → ℝ) →ₗ[ℝ] (Fin t → ℝ)) :
    IsControlledFunction (fun x ↦ φ (L x)) := by
  rw [isControlledFunction_iff_norm_toLp] at hφ ⊢
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hφ⟩
  let Le : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin t) :=
    ((WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).symm.toLinearMap.comp
      (L.comp (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).toLinearMap)).toContinuousLinearMap
  let K : ℝ := max 1 ‖Le‖
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₁, hc₁, c₂ * K ^ lam, mul_pos hc₂ (Real.rpow_pos_of_pos hK lam),
    lam, hlam1, hlam2, fun x ↦ ?_⟩
  have hLx : ‖WithLp.toLp 2 (L x)‖ ≤ K * ‖WithLp.toLp 2 x‖ :=
    (Le.le_opNorm (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine (hφ (L x)).trans ?_
  rw [mul_assoc c₂, ← Real.mul_rpow hK.le (norm_nonneg _)]
  gcongr

/-- Controlled functions are closed under right translation `x ↦ φ (x + b)`. -/
theorem IsControlledFunction.comp_add_right {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (b : Fin t → ℝ) :
    IsControlledFunction (fun x ↦ φ (x + b)) := by
  rcases hφ with ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hφ⟩
  let A : ℝ := (2 : ℝ) ^ (lam - 1)
  refine ⟨c₁ * Real.exp (c₂ * A * (vecL2Norm b) ^ lam), by positivity, c₂ * A, by positivity,
    lam, hlam1, hlam2, fun x ↦ ?_⟩
  have h2 := NNReal.rpow_add_le_mul_rpow_add_rpow
    ⟨vecL2Norm x, vecL2Norm_nonneg x⟩ ⟨vecL2Norm b, vecL2Norm_nonneg b⟩ hlam1
  have hrpow : (vecL2Norm (x + b)) ^ lam ≤ A * ((vecL2Norm x) ^ lam + (vecL2Norm b) ^ lam) :=
    (Real.rpow_le_rpow (vecL2Norm_nonneg _) (vecL2Norm_add_le x b) (by linarith)).trans
      (by dsimp [A]; exact_mod_cast h2)
  calc
    |φ (x + b)| ≤ c₁ * Real.exp (c₂ * (A * ((vecL2Norm x) ^ lam + (vecL2Norm b) ^ lam))) :=
      (hφ (x + b)).trans (by gcongr)
    _ = c₁ * Real.exp (c₂ * A * (vecL2Norm b) ^ lam) *
          Real.exp (c₂ * A * (vecL2Norm x) ^ lam) := by
      rw [show c₂ * (A * ((vecL2Norm x) ^ lam + (vecL2Norm b) ^ lam)) =
        c₂ * A * (vecL2Norm b) ^ lam + c₂ * A * (vecL2Norm x) ^ lam by ring,
        Real.exp_add, ← mul_assoc]

/-- Controlled functions are closed under left translation `x ↦ φ (b + x)`. -/
theorem IsControlledFunction.comp_add_left {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (b : Fin t → ℝ) :
    IsControlledFunction (fun x ↦ φ (b + x)) := by
  simpa only [add_comm b] using hφ.comp_add_right b

/-- Controlled functions are closed under precomposition with any affine map `x ↦ L x + b`. -/
theorem IsControlledFunction.comp_linearMap_add_const {t s : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (L : (Fin s → ℝ) →ₗ[ℝ] (Fin t → ℝ)) (b : Fin t → ℝ) :
    IsControlledFunction (fun x ↦ φ (L x + b)) :=
  (hφ.comp_add_right b).comp_linearMap L

/-- Controlled functions are closed under precomposition with `x ↦ M.mulVec x + b` for any matrix
`M : Matrix (Fin t) (Fin s) ℝ` and shift `b : Fin t → ℝ`. -/
theorem IsControlledFunction.comp_mulVec_add {t s : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (M : Matrix (Fin t) (Fin s) ℝ) (b : Fin t → ℝ) :
    IsControlledFunction (fun x ↦ φ (M.mulVec x + b)) :=
  hφ.comp_linearMap_add_const M.mulVecLin b

/-- Controlled functions are closed under precomposition with a continuous linear map and mean
shift `x ↦ WithLp.ofLp (μ + A (WithLp.toLp 2 x))` on `EuclideanSpace`. -/
theorem IsControlledFunction.comp_euclideanCLM_add {t s : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ)
    (A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin t))
    (μ : EuclideanSpace ℝ (Fin t)) :
    IsControlledFunction (fun x : Fin s → ℝ ↦ φ (WithLp.ofLp (μ + A (WithLp.toLp 2 x)))) :=
  (hφ.comp_add_left (WithLp.ofLp μ)).comp_linearMap
    ((WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).toLinearMap.comp
      (A.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).symm.toLinearMap))

end Papers.arxiv_2305_08754
