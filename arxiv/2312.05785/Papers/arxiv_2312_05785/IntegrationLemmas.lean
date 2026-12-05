module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Double-Sum Identities, Linear Recurrences, and Polynomial-Exponential ODE Solvers

This module formalizes the elementary algebraic and ordinary differential equation lemmas used to
solve the hierarchical moment system for germinal-center mutation counts under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Triangular double-sum order-of-summation identities (`sum_swap_le`, `sum_swap_lt_one`,
  `sum_swap_lt_two`), correcting a typographical index shift in the third identity where the
  swapped summand evaluates `f (w + 2) k` rather than `f w k`.
- Closed-form solution of first-order inhomogeneous linear recurrences
  (`linear_recurrence_closed_form`).
- Polynomial-exponential ansatz functions (`polyExpAnsatz`) and exact closed-form solutions for
  damped (`solve_damped_ode_polyExp`) and pure integral (`solve_pure_ode_polyExp`) linear ODEs
  with polynomial-exponential forcing, correcting two index-letter typos in the constant-term
  initial-condition formulas.
- Explicit first-order (`k = 1`) solutions `solS1` and `solM1` for the auxiliary and total
  mutation moment equations, including the `- μ / τ` term in the constant offset of `solM1`.
-/

namespace Papers.arxiv_2312_05785

public section

noncomputable section

/-! ### Triangular Double-Sum Identities -/

/-- Order-of-summation swap over the lower triangle `0 ≤ w ≤ k ≤ m`. -/
theorem sum_swap_le {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → ℕ → α) :
    ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.range (k + 1), f k w =
      ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.Icc k m, f w k := by
  have hL : ∀ k ∈ Finset.range (m + 1),
      ∑ w ∈ Finset.range (k + 1), f k w =
        ∑ w ∈ Finset.range (m + 1), if w ≤ k then f k w else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ ↦ w) ?_ ?_ ?_ ?_
    · intro w hw
      have hwk : w ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hwk.trans hkm)), hwk⟩
    · intro _ _ _ _ h
      exact h
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hwk⟩
      exact ⟨w, Finset.mem_range.mpr (Nat.lt_succ_of_le hwk), rfl⟩
    · intro _ _
      rfl
  have hR : ∀ w ∈ Finset.range (m + 1),
      (∑ k ∈ Finset.range (m + 1), if w ≤ k then f k w else 0) =
        ∑ k ∈ Finset.Icc w m, f k w := by
    intro w _
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkm, hwk⟩
      exact Finset.mem_Icc.mpr ⟨hwk, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm)⟩
    · intro _ _ _ _ h
      exact h
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hwk, hkm⟩
      exact ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hwk⟩, rfl⟩
    · intro _ _
      rfl
  calc
    ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.range (k + 1), f k w
      = ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.range (m + 1),
          if w ≤ k then f k w else 0 :=
        Finset.sum_congr rfl hL
    _ = ∑ w ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          if w ≤ k then f k w else 0 :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.Icc k m, f w k :=
        Finset.sum_congr rfl hR

/-- Order-of-summation swap over the strict lower triangle `0 ≤ w < k ≤ m`. -/
theorem sum_swap_lt_one {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → ℕ → α) :
    ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.range k, f k w =
      ∑ k ∈ Finset.range m, ∑ w ∈ Finset.Icc k (m - 1), f (w + 1) k := by
  rw [Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  cases m with
  | zero =>
    simp
  | succ m' =>
    simpa [Nat.succ_sub_one] using sum_swap_le m' (fun k w ↦ f (k + 1) w)

/-- Order-of-summation swap over the shifted lower triangle `0 ≤ w ≤ k - 2` with `k ≤ m`. -/
theorem sum_swap_lt_two {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → ℕ → α) :
    ∑ k ∈ Finset.range (m + 1), ∑ w ∈ Finset.range (k - 1), f k w =
      ∑ k ∈ Finset.range (m - 1), ∑ w ∈ Finset.Icc k (m - 2), f (w + 2) k := by
  rw [Finset.sum_range_succ']
  simp only [zero_tsub, Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_cancel]
  cases m with
  | zero =>
    simp
  | succ m' =>
    simpa [Nat.succ_sub_one, Nat.sub_sub, add_assoc] using
      sum_swap_lt_one m' (fun k w ↦ f (k + 1) w)

/-! ### Linear Recurrence Closed Form -/

/-- Closed-form solution of a first-order inhomogeneous linear recurrence
`X (a + 1) = A a * X a + B a` for `a ≥ 1`. -/
theorem linear_recurrence_closed_form (X A B : ℕ → ℝ)
    (hrec : ∀ a ≥ 1, X (a + 1) = A a * X a + B a) {a : ℕ} (ha : 1 ≤ a) :
    X a = X 1 * (∏ k ∈ Finset.Icc 1 (a - 1), A k) +
      ∑ k ∈ Finset.Icc 1 (a - 1), B k * (∏ w ∈ Finset.Icc (k + 1) (a - 1), A w) := by
  induction a, ha using Nat.le_induction with
  | base =>
    simp
  | succ a ha ih =>
    have ha_sub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
    have hIcc_top : Finset.Icc 1 a = insert a (Finset.Icc 1 (a - 1)) := by
      rw [← Finset.insert_Icc_sub_one_right_eq_Icc ha]
    have ha_not_mem : a ∉ Finset.Icc 1 (a - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      exact Nat.sub_lt ha Nat.zero_lt_one
    have hprod_top :
        (∏ k ∈ Finset.Icc 1 a, A k) = A a * ∏ k ∈ Finset.Icc 1 (a - 1), A k := by
      rw [hIcc_top, Finset.prod_insert ha_not_mem]
    have hsum_term : ∀ k ∈ Finset.Icc 1 (a - 1),
        A a * (B k * ∏ w ∈ Finset.Icc (k + 1) (a - 1), A w) =
          B k * ∏ w ∈ Finset.Icc (k + 1) a, A w := by
      intro k hk
      have hk_le : k + 1 ≤ a := by
        have hk' : k ≤ a - 1 := (Finset.mem_Icc.mp hk).2
        omega
      have hIcc_k : Finset.Icc (k + 1) a = insert a (Finset.Icc (k + 1) (a - 1)) := by
        rw [← Finset.insert_Icc_sub_one_right_eq_Icc hk_le]
      have ha_not_mem_k : a ∉ Finset.Icc (k + 1) (a - 1) := by
        simp only [Finset.mem_Icc, not_and, not_le]
        intro _
        exact Nat.sub_lt ha Nat.zero_lt_one
      rw [hIcc_k, Finset.prod_insert ha_not_mem_k]
      ring
    have hsum_top :
        (∑ k ∈ Finset.Icc 1 a, B k * ∏ w ∈ Finset.Icc (k + 1) a, A w) =
          B a + A a * ∑ k ∈ Finset.Icc 1 (a - 1),
            B k * ∏ w ∈ Finset.Icc (k + 1) (a - 1), A w := by
      rw [hIcc_top, Finset.sum_insert ha_not_mem, Finset.mul_sum]
      have hself : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hself, Finset.prod_empty, mul_one, Finset.sum_congr rfl hsum_term]
    rw [hrec a ha, ih, ha_sub, hprod_top, hsum_top]
    ring

/-! ### Polynomial-Exponential Basis and Exact ODE Solvers -/

/-- A linear combination of monomials `t ^ k` (`0 ≤ k ≤ m`) and exponentially damped monomials
`t ^ k * exp (-tau * t)` (`0 ≤ k ≤ n`). -/
@[expose] def polyExpAnsatz (q p : ℕ → ℝ) (m n : ℕ) (tau t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), q k * t ^ k +
    ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t)

/-- Unapplied definitional equality for `polyExpAnsatz`. -/
theorem polyExpAnsatz_def (q p : ℕ → ℝ) (m n : ℕ) (tau : ℝ) :
    polyExpAnsatz q p m n tau = fun t ↦
      ∑ k ∈ Finset.range (m + 1), q k * t ^ k +
        ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t) :=
  rfl

/-- Pointwise evaluation of `polyExpAnsatz`. -/
@[grind =]
theorem polyExpAnsatz_apply (q p : ℕ → ℝ) (m n : ℕ) (tau t : ℝ) :
    polyExpAnsatz q p m n tau t =
      ∑ k ∈ Finset.range (m + 1), q k * t ^ k +
        ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t) :=
  rfl

/-- Evaluation of `polyExpAnsatz` at `t = 0`. -/
@[simp]
theorem polyExpAnsatz_zero (q p : ℕ → ℝ) (m n : ℕ) (tau : ℝ) :
    polyExpAnsatz q p m n tau 0 = q 0 + p 0 := by
  rw [polyExpAnsatz_apply, Finset.sum_range_succ', Finset.sum_range_succ']
  simp

private lemma hasDerivAt_poly_term (c : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ k) (c * ((k : ℝ) * t ^ (k - 1))) t :=
  (hasDerivAt_pow k t).const_mul c

private lemma hasDerivAt_exp_neg_mul (tau t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-tau * s)) (-tau * Real.exp (-tau * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -tau * s) (-tau) t := by
    simpa using (hasDerivAt_id t).const_mul (-tau)
  exact ((Real.hasDerivAt_exp (-tau * t)).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_polyExp_term (c tau : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ k * Real.exp (-tau * s))
      (c * ((k : ℝ) * t ^ (k - 1)) * Real.exp (-tau * t) -
        tau * (c * t ^ k * Real.exp (-tau * t))) t := by
  have h := (hasDerivAt_poly_term c k t).mul (hasDerivAt_exp_neg_mul tau t)
  convert h using 1
  ring

/-- Derivative of `polyExpAnsatz q p m n tau` at any `t : ℝ`. -/
theorem hasDerivAt_polyExpAnsatz (q p : ℕ → ℝ) (m n : ℕ) (tau t : ℝ) :
    HasDerivAt (polyExpAnsatz q p m n tau)
      (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q (k + 1) * t ^ k +
        (∑ k ∈ Finset.range n,
          ((k + 1 : ℕ) : ℝ) * p (k + 1) * t ^ k * Real.exp (-tau * t) -
          tau * ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t))) t := by
  rw [polyExpAnsatz_def]
  have hpoly : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range (m + 1), q k * s ^ k)
      (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * q (k + 1) * t ^ k) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1))
      (fun k _ ↦ hasDerivAt_poly_term (q k) k t)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hexp : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1), p k * s ^ k * Real.exp (-tau * s))
      (∑ k ∈ Finset.range n,
        ((k + 1 : ℕ) : ℝ) * p (k + 1) * t ^ k * Real.exp (-tau * t) -
        tau * ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t)) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (fun k _ ↦ hasDerivAt_polyExp_term (p k) tau k t)
    convert hsum using 1
    calc
      (∑ k ∈ Finset.range n,
          ((k + 1 : ℕ) : ℝ) * p (k + 1) * t ^ k * Real.exp (-tau * t)) -
        tau * ∑ k ∈ Finset.range (n + 1), p k * t ^ k * Real.exp (-tau * t)
        = (∑ k ∈ Finset.range (n + 1), p k * ((k : ℝ) * t ^ (k - 1)) * Real.exp (-tau * t)) -
            ∑ k ∈ Finset.range (n + 1), tau * (p k * t ^ k * Real.exp (-tau * t)) := by
            congr 1
            · rw [Finset.sum_range_succ']
              simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
            · rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range (n + 1),
            (p k * ((k : ℝ) * t ^ (k - 1)) * Real.exp (-tau * t) -
              tau * (p k * t ^ k * Real.exp (-tau * t))) := by
            rw [← Finset.sum_sub_distrib]
  exact hpoly.add hexp

/-- Polynomial coefficients solving
`z' + tau * z = ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}`. -/
@[expose] def dampedPolyCoeff (d : ℕ → ℝ) (m : ℕ) (tau : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ Finset.Icc k m,
    d w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) *
      ((-1 : ℝ) ^ (w - k) / tau ^ (w - k + 1))

/-- Definitional equality for `dampedPolyCoeff`. -/
theorem dampedPolyCoeff_def (d : ℕ → ℝ) (m : ℕ) (tau : ℝ) :
    dampedPolyCoeff d m tau = fun k ↦
      ∑ w ∈ Finset.Icc k m,
        d w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) *
          ((-1 : ℝ) ^ (w - k) / tau ^ (w - k + 1)) :=
  rfl

/-- Pointwise evaluation of `dampedPolyCoeff`. -/
@[grind =]
theorem dampedPolyCoeff_apply (d : ℕ → ℝ) (m : ℕ) (tau : ℝ) (k : ℕ) :
    dampedPolyCoeff d m tau k =
      ∑ w ∈ Finset.Icc k m,
        d w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) *
          ((-1 : ℝ) ^ (w - k) / tau ^ (w - k + 1)) :=
  rfl

/-- Exponential-polynomial coefficients solving
`z' + tau * z = ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}` with `z 0 = z0`. -/
@[expose] def dampedExpCoeff (d c : ℕ → ℝ) (m : ℕ) (tau z0 : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then z0 - dampedPolyCoeff d m tau 0 else c (k - 1) / (k : ℝ)

/-- Definitional equality for `dampedExpCoeff`. -/
theorem dampedExpCoeff_def (d c : ℕ → ℝ) (m : ℕ) (tau z0 : ℝ) :
    dampedExpCoeff d c m tau z0 = fun k ↦
      if k = 0 then z0 - dampedPolyCoeff d m tau 0 else c (k - 1) / (k : ℝ) :=
  rfl

/-- Pointwise evaluation of `dampedExpCoeff`. -/
@[grind =]
theorem dampedExpCoeff_apply (d c : ℕ → ℝ) (m : ℕ) (tau z0 : ℝ) (k : ℕ) :
    dampedExpCoeff d c m tau z0 k =
      if k = 0 then z0 - dampedPolyCoeff d m tau 0 else c (k - 1) / (k : ℝ) :=
  rfl

/-- Zeroth exponential-polynomial coefficient for the damped ODE solver. -/
@[simp]
theorem dampedExpCoeff_zero (d c : ℕ → ℝ) (m : ℕ) (tau z0 : ℝ) :
    dampedExpCoeff d c m tau z0 0 = z0 - dampedPolyCoeff d m tau 0 :=
  rfl

/-- Positive-index exponential-polynomial coefficient for the damped ODE solver. -/
@[simp]
theorem dampedExpCoeff_succ (d c : ℕ → ℝ) (m : ℕ) (tau z0 : ℝ) (k : ℕ) :
    dampedExpCoeff d c m tau z0 (k + 1) = c k / ((k + 1 : ℕ) : ℝ) := by
  simp [dampedExpCoeff_apply]

private lemma dampedPolyCoeff_rec_lt (d : ℕ → ℝ) (m : ℕ) {tau : ℝ} (htau : tau ≠ 0)
    {k : ℕ} (hk : k < m) :
    ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) +
      tau * dampedPolyCoeff d m tau k = d k := by
  have hkm : k ≤ m := hk.le
  have hIcc : Finset.Icc k m = insert k (Finset.Icc (k + 1) m) :=
    (Finset.insert_Icc_add_one_left_eq_Icc hkm).symm
  have hk_not_mem : k ∉ Finset.Icc (k + 1) m := by
    simp
  conv_lhs =>
    rhs
    rw [dampedPolyCoeff_apply, hIcc, Finset.sum_insert hk_not_mem, mul_add]
  have hdiag : tau * (d k * ((Nat.factorial k : ℝ) / (Nat.factorial k : ℝ)) *
      ((-1 : ℝ) ^ (k - k) / tau ^ (k - k + 1))) = d k := by
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Nat.sub_self, pow_zero, zero_add, pow_one]
    field_simp [htau, hfk]
  have hoff : ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) +
      tau * ∑ w ∈ Finset.Icc (k + 1) m,
        d w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) *
          ((-1 : ℝ) ^ (w - k) / tau ^ (w - k + 1)) = 0 := by
    rw [dampedPolyCoeff_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hkw : k + 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hsub1 : w - k = (w - (k + 1)) + 1 := by omega
    have hsub2 : w - (k + 1) + 1 = w - k := by omega
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpow_tau : tau ^ (w - k) ≠ 0 := pow_ne_zero _ htau
    have hfact_succ : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact_succ, hsub2, hsub1, pow_succ (-1 : ℝ), pow_succ tau]
    field_simp [htau, hfk, hk1, hpow_tau]
    ring
  linarith

private lemma dampedPolyCoeff_rec_top (d : ℕ → ℝ) (m : ℕ) {tau : ℝ} (htau : tau ≠ 0) :
    tau * dampedPolyCoeff d m tau m = d m := by
  rw [dampedPolyCoeff_apply, Finset.Icc_self, Finset.sum_singleton]
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [Nat.sub_self, pow_zero, zero_add, pow_one]
  field_simp [htau, hfm]

/-- Exact solution of the damped linear ODE
`z' = -tau * z + ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}` with `z 0 = z0` (`tau ≠ 0`). -/
theorem solve_damped_ode_polyExp (d c : ℕ → ℝ) (m n : ℕ) {tau : ℝ} (htau : tau ≠ 0) (z0 : ℝ) :
    let z := polyExpAnsatz (dampedPolyCoeff d m tau) (dampedExpCoeff d c m tau z0) m (n + 1) tau
    z 0 = z0 ∧
      ∀ t : ℝ, HasDerivAt z
        (-tau * z t +
          (∑ k ∈ Finset.range (m + 1), d k * t ^ k +
            ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t))) t := by
  intro z
  refine ⟨?_, ?_⟩
  · dsimp only [z]
    rw [polyExpAnsatz_zero, dampedExpCoeff_zero]
    ring
  · intro t
    convert hasDerivAt_polyExpAnsatz
      (dampedPolyCoeff d m tau) (dampedExpCoeff d c m tau z0) m (n + 1) tau t using 1
    dsimp only [z]
    rw [polyExpAnsatz_apply]
    have hexp_match :
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℝ) * dampedExpCoeff d c m tau z0 (k + 1) * t ^ k * Real.exp (-tau * t)) =
        ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [dampedExpCoeff_succ]
      field_simp [hk1]
    have hpoly_match :
        (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) * t ^ k) +
          tau * ∑ k ∈ Finset.range (m + 1), dampedPolyCoeff d m tau k * t ^ k =
        ∑ k ∈ Finset.range (m + 1), d k * t ^ k := by
      rw [Finset.sum_range_succ (fun k ↦ dampedPolyCoeff d m tau k * t ^ k) m,
        Finset.sum_range_succ (fun k ↦ d k * t ^ k) m,
        mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hrec := dampedPolyCoeff_rec_lt d m htau (Finset.mem_range.mp hk)
        calc
          ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) * t ^ k +
              tau * (dampedPolyCoeff d m tau k * t ^ k)
            = (((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) +
                tau * dampedPolyCoeff d m tau k) * t ^ k := by ring
          _ = d k * t ^ k := by rw [hrec]
      · calc
          tau * (dampedPolyCoeff d m tau m * t ^ m)
            = (tau * dampedPolyCoeff d m tau m) * t ^ m := by ring
          _ = d m * t ^ m := by rw [dampedPolyCoeff_rec_top d m htau]
    calc
      -tau * ((∑ k ∈ Finset.range (m + 1), dampedPolyCoeff d m tau k * t ^ k) +
            ∑ k ∈ Finset.range (n + 1 + 1),
              dampedExpCoeff d c m tau z0 k * t ^ k * Real.exp (-tau * t)) +
          ((∑ k ∈ Finset.range (m + 1), d k * t ^ k) +
            ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t))
        = -tau * ((∑ k ∈ Finset.range (m + 1), dampedPolyCoeff d m tau k * t ^ k) +
            ∑ k ∈ Finset.range (n + 1 + 1),
              dampedExpCoeff d c m tau z0 k * t ^ k * Real.exp (-tau * t)) +
          (((∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) * t ^ k) +
              tau * ∑ k ∈ Finset.range (m + 1), dampedPolyCoeff d m tau k * t ^ k) +
            ∑ k ∈ Finset.range (n + 1),
              ((k + 1 : ℕ) : ℝ) * dampedExpCoeff d c m tau z0 (k + 1) *
                t ^ k * Real.exp (-tau * t)) := by
          rw [← hpoly_match, ← hexp_match]
      _ = (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * dampedPolyCoeff d m tau (k + 1) * t ^ k) +
          ((∑ k ∈ Finset.range (n + 1),
              ((k + 1 : ℕ) : ℝ) * dampedExpCoeff d c m tau z0 (k + 1) *
                t ^ k * Real.exp (-tau * t)) -
            tau * ∑ k ∈ Finset.range (n + 1 + 1),
              dampedExpCoeff d c m tau z0 k * t ^ k * Real.exp (-tau * t)) := by ring

/-- Exponential-polynomial coefficients solving
`z' = ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}`. -/
@[expose] def pureExpCoeff (c : ℕ → ℝ) (n : ℕ) (tau : ℝ) (k : ℕ) : ℝ :=
  -∑ w ∈ Finset.Icc k n,
    c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau ^ (w - k + 1))

/-- Definitional equality for `pureExpCoeff`. -/
theorem pureExpCoeff_def (c : ℕ → ℝ) (n : ℕ) (tau : ℝ) :
    pureExpCoeff c n tau = fun k ↦
      -∑ w ∈ Finset.Icc k n,
        c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau ^ (w - k + 1)) :=
  rfl

/-- Pointwise evaluation of `pureExpCoeff`. -/
@[grind =]
theorem pureExpCoeff_apply (c : ℕ → ℝ) (n : ℕ) (tau : ℝ) (k : ℕ) :
    pureExpCoeff c n tau k =
      -∑ w ∈ Finset.Icc k n,
        c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau ^ (w - k + 1)) :=
  rfl

/-- Polynomial coefficients solving
`z' = ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}` with `z 0 = z0`. -/
@[expose] def purePolyCoeff (d c : ℕ → ℝ) (n : ℕ) (tau z0 : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then z0 - pureExpCoeff c n tau 0 else d (k - 1) / (k : ℝ)

/-- Definitional equality for `purePolyCoeff`. -/
theorem purePolyCoeff_def (d c : ℕ → ℝ) (n : ℕ) (tau z0 : ℝ) :
    purePolyCoeff d c n tau z0 = fun k ↦
      if k = 0 then z0 - pureExpCoeff c n tau 0 else d (k - 1) / (k : ℝ) :=
  rfl

/-- Pointwise evaluation of `purePolyCoeff`. -/
@[grind =]
theorem purePolyCoeff_apply (d c : ℕ → ℝ) (n : ℕ) (tau z0 : ℝ) (k : ℕ) :
    purePolyCoeff d c n tau z0 k =
      if k = 0 then z0 - pureExpCoeff c n tau 0 else d (k - 1) / (k : ℝ) :=
  rfl

/-- Zeroth polynomial coefficient for the pure integral ODE solver. -/
@[simp]
theorem purePolyCoeff_zero (d c : ℕ → ℝ) (n : ℕ) (tau z0 : ℝ) :
    purePolyCoeff d c n tau z0 0 = z0 - pureExpCoeff c n tau 0 :=
  rfl

/-- Positive-index polynomial coefficient for the pure integral ODE solver. -/
@[simp]
theorem purePolyCoeff_succ (d c : ℕ → ℝ) (n : ℕ) (tau z0 : ℝ) (k : ℕ) :
    purePolyCoeff d c n tau z0 (k + 1) = d k / ((k + 1 : ℕ) : ℝ) := by
  simp [purePolyCoeff_apply]

private lemma pureExpCoeff_rec_lt (c : ℕ → ℝ) (n : ℕ) {tau : ℝ} (htau : tau ≠ 0)
    {k : ℕ} (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) -
      tau * pureExpCoeff c n tau k = c k := by
  have hkn : k ≤ n := hk.le
  have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) :=
    (Finset.insert_Icc_add_one_left_eq_Icc hkn).symm
  have hk_not_mem : k ∉ Finset.Icc (k + 1) n := by
    simp
  conv_lhs =>
    rhs
    rw [pureExpCoeff_apply, hIcc, Finset.sum_insert hk_not_mem, neg_add, mul_add]
  have hdiag : -(tau * -(c k * ((Nat.factorial k : ℝ) / (Nat.factorial k : ℝ)) *
      (1 / tau ^ (k - k + 1)))) = c k := by
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Nat.sub_self, zero_add, pow_one]
    field_simp [htau, hfk]
  have hoff : ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) -
      tau * -∑ w ∈ Finset.Icc (k + 1) n,
        c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau ^ (w - k + 1)) = 0 := by
    have h1 : ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) =
        -∑ w ∈ Finset.Icc (k + 1) n,
          ((k + 1 : ℕ) : ℝ) *
            (c w * ((Nat.factorial w : ℝ) / (Nat.factorial (k + 1) : ℝ)) *
              (1 / tau ^ (w - (k + 1) + 1))) := by
      rw [pureExpCoeff_apply, mul_neg, Finset.mul_sum]
    have h2 : tau * -∑ w ∈ Finset.Icc (k + 1) n,
        c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau ^ (w - k + 1)) =
        -∑ w ∈ Finset.Icc (k + 1) n,
          tau * (c w * ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) *
            (1 / tau ^ (w - k + 1))) := by
      rw [mul_neg, Finset.mul_sum]
    rw [h1, h2, sub_neg_eq_add, neg_add_eq_sub, sub_eq_zero]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hkw : k + 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hsub1 : w - k = (w - (k + 1)) + 1 := by omega
    have hsub2 : w - (k + 1) + 1 = w - k := by omega
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hpow_tau : tau ^ (w - k) ≠ 0 := pow_ne_zero _ htau
    have hfact_succ : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact_succ, hsub2, hsub1, pow_succ tau]
    field_simp [htau, hfk, hk1, hpow_tau]
  linarith

private lemma pureExpCoeff_rec_top (c : ℕ → ℝ) (n : ℕ) {tau : ℝ} (htau : tau ≠ 0) :
    -(tau * pureExpCoeff c n tau n) = c n := by
  rw [pureExpCoeff_apply, Finset.Icc_self, Finset.sum_singleton]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Nat.sub_self, zero_add, pow_one]
  field_simp [htau, hfn]

/-- Exact solution of the pure integral linear ODE
`z' = ∑_{k=0}^m d_k t^k + ∑_{k=0}^n c_k t^k e^{-tau t}` with `z 0 = z0` (`tau ≠ 0`). -/
theorem solve_pure_ode_polyExp (d c : ℕ → ℝ) (m n : ℕ) {tau : ℝ} (htau : tau ≠ 0) (z0 : ℝ) :
    let z := polyExpAnsatz (purePolyCoeff d c n tau z0) (pureExpCoeff c n tau) (m + 1) n tau
    z 0 = z0 ∧
      ∀ t : ℝ, HasDerivAt z
        (∑ k ∈ Finset.range (m + 1), d k * t ^ k +
          ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t)) t := by
  intro z
  refine ⟨?_, ?_⟩
  · dsimp only [z]
    rw [polyExpAnsatz_zero, purePolyCoeff_zero]
    ring
  · intro t
    convert hasDerivAt_polyExpAnsatz
      (purePolyCoeff d c n tau z0) (pureExpCoeff c n tau) (m + 1) n tau t using 1
    have hpoly_match :
        (∑ k ∈ Finset.range (m + 1),
          ((k + 1 : ℕ) : ℝ) * purePolyCoeff d c n tau z0 (k + 1) * t ^ k) =
        ∑ k ∈ Finset.range (m + 1), d k * t ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [purePolyCoeff_succ]
      field_simp [hk1]
    have hexp_split :
        tau * ∑ k ∈ Finset.range (n + 1), pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t) =
          (∑ k ∈ Finset.range n, tau * (pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t))) +
            tau * (pureExpCoeff c n tau n * t ^ n * Real.exp (-tau * t)) := by
      rw [Finset.sum_range_succ
        (fun k ↦ pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t)) n,
        mul_add, Finset.mul_sum]
    have hexp_match :
        (∑ k ∈ Finset.range n,
          ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) * t ^ k * Real.exp (-tau * t)) -
        tau * ∑ k ∈ Finset.range (n + 1), pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t) =
        ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t) := by
      have h_main :
          (∑ k ∈ Finset.range n,
            (((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) -
              tau * pureExpCoeff c n tau k) * (t ^ k * Real.exp (-tau * t))) =
          ∑ k ∈ Finset.range n, c k * t ^ k * Real.exp (-tau * t) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [pureExpCoeff_rec_lt c n htau (Finset.mem_range.mp hk), mul_assoc]
      have h_top :
          -(tau * (pureExpCoeff c n tau n * t ^ n * Real.exp (-tau * t))) =
          c n * t ^ n * Real.exp (-tau * t) := by
        calc
          -(tau * (pureExpCoeff c n tau n * t ^ n * Real.exp (-tau * t)))
            = (-(tau * pureExpCoeff c n tau n)) * (t ^ n * Real.exp (-tau * t)) := by ring
          _ = c n * (t ^ n * Real.exp (-tau * t)) := by rw [pureExpCoeff_rec_top c n htau]
          _ = c n * t ^ n * Real.exp (-tau * t) := by rw [mul_assoc]
      calc
        (∑ k ∈ Finset.range n,
            ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) * t ^ k * Real.exp (-tau * t)) -
          tau * ∑ k ∈ Finset.range (n + 1), pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t)
          = ((∑ k ∈ Finset.range n,
              ((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) * t ^ k * Real.exp (-tau * t)) -
            ∑ k ∈ Finset.range n, tau * (pureExpCoeff c n tau k * t ^ k * Real.exp (-tau * t))) -
            tau * (pureExpCoeff c n tau n * t ^ n * Real.exp (-tau * t)) := by
              rw [hexp_split, sub_add_eq_sub_sub]
        _ = (∑ k ∈ Finset.range n,
              (((k + 1 : ℕ) : ℝ) * pureExpCoeff c n tau (k + 1) -
                tau * pureExpCoeff c n tau k) * (t ^ k * Real.exp (-tau * t))) +
            (-(tau * (pureExpCoeff c n tau n * t ^ n * Real.exp (-tau * t)))) := by
              rw [← Finset.sum_sub_distrib, sub_eq_add_neg]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = (∑ k ∈ Finset.range n, c k * t ^ k * Real.exp (-tau * t)) +
              c n * t ^ n * Real.exp (-tau * t) := by
              rw [h_main, h_top]
        _ = ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t) := by
              rw [Finset.sum_range_succ (fun k ↦ c k * t ^ k * Real.exp (-tau * t)) n]
    rw [hpoly_match, hexp_match]

/-! ### Base Case `k = 1` Solutions -/

/-- Closed-form `k = 1` auxiliary moment `S_1(t) = tau * mu * t + thetaS1`. -/
@[expose] def solS1 (tau mu thetaS1 t : ℝ) : ℝ :=
  tau * mu * t + thetaS1

/-- Unapplied definitional equality for `solS1`. -/
theorem solS1_def (tau mu thetaS1 : ℝ) :
    solS1 tau mu thetaS1 = fun t ↦ tau * mu * t + thetaS1 :=
  rfl

/-- Pointwise evaluation of `solS1`. -/
@[grind =]
theorem solS1_apply (tau mu thetaS1 t : ℝ) :
    solS1 tau mu thetaS1 t = tau * mu * t + thetaS1 :=
  rfl

/-- Initial condition `S_1(0) = thetaS1`. -/
@[simp]
theorem solS1_zero (tau mu thetaS1 : ℝ) :
    solS1 tau mu thetaS1 0 = thetaS1 := by
  simp [solS1_apply]

/-- Derivative of `solS1 tau mu thetaS1`. -/
theorem hasDerivAt_solS1 (tau mu thetaS1 t : ℝ) :
    HasDerivAt (solS1 tau mu thetaS1) (tau * mu) t := by
  rw [solS1_def]
  simpa using ((hasDerivAt_id t).const_mul (tau * mu)).add_const thetaS1

/-- Closed-form `k = 1` total mutation moment `M_1(t)`, including the `- mu / tau` constant
offset required by `M_1' + tau * M_1 = S_1 + M_M + tau * M_S`. -/
@[expose] def solM1 (tau mu coeffMM coeffMS thetaS1 thetaM1 t : ℝ) : ℝ :=
  mu * t + (coeffMM + tau * coeffMS + thetaS1 - mu) / tau +
    (thetaM1 - (coeffMM + tau * coeffMS + thetaS1 - mu) / tau) * Real.exp (-tau * t)

/-- Unapplied definitional equality for `solM1`. -/
theorem solM1_def (tau mu coeffMM coeffMS thetaS1 thetaM1 : ℝ) :
    solM1 tau mu coeffMM coeffMS thetaS1 thetaM1 = fun t ↦
      mu * t + (coeffMM + tau * coeffMS + thetaS1 - mu) / tau +
        (thetaM1 - (coeffMM + tau * coeffMS + thetaS1 - mu) / tau) * Real.exp (-tau * t) :=
  rfl

/-- Pointwise evaluation of `solM1`. -/
@[grind =]
theorem solM1_apply (tau mu coeffMM coeffMS thetaS1 thetaM1 t : ℝ) :
    solM1 tau mu coeffMM coeffMS thetaS1 thetaM1 t =
      mu * t + (coeffMM + tau * coeffMS + thetaS1 - mu) / tau +
        (thetaM1 - (coeffMM + tau * coeffMS + thetaS1 - mu) / tau) * Real.exp (-tau * t) :=
  rfl

/-- Initial condition `M_1(0) = thetaM1`. -/
@[simp]
theorem solM1_zero (tau mu coeffMM coeffMS thetaS1 thetaM1 : ℝ) :
    solM1 tau mu coeffMM coeffMS thetaS1 thetaM1 0 = thetaM1 := by
  simp [solM1_apply]

/-- Derivative of `solM1` verifying `M_1'(t) = -tau * M_1(t) + S_1(t) + M_M + tau * M_S`
for `tau ≠ 0`. -/
theorem hasDerivAt_solM1 {tau : ℝ} (htau : tau ≠ 0)
    (mu coeffMM coeffMS thetaS1 thetaM1 t : ℝ) :
    HasDerivAt (solM1 tau mu coeffMM coeffMS thetaS1 thetaM1)
      (-tau * solM1 tau mu coeffMM coeffMS thetaS1 thetaM1 t +
        solS1 tau mu thetaS1 t + coeffMM + tau * coeffMS) t := by
  rw [solM1_def]
  set c := (coeffMM + tau * coeffMS + thetaS1 - mu) / tau
  have hlin : HasDerivAt (fun s : ℝ ↦ mu * s + c) mu t := by
    simpa using ((hasDerivAt_id t).const_mul mu).add_const c
  have hexp : HasDerivAt (fun s : ℝ ↦ (thetaM1 - c) * Real.exp (-tau * s))
      ((thetaM1 - c) * (-tau * Real.exp (-tau * t))) t :=
    (hasDerivAt_exp_neg_mul tau t).const_mul (thetaM1 - c)
  convert hlin.add hexp using 1
  simp only [solS1_apply]
  have hc : tau * c = coeffMM + tau * coeffMS + thetaS1 - mu := by
    dsimp [c]
    field_simp [htau]
  calc
    -tau * (mu * t + c + (thetaM1 - c) * Real.exp (-tau * t)) +
        (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS
      = -tau * (mu * t + (thetaM1 - c) * Real.exp (-tau * t)) - tau * c +
          (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS := by ring
    _ = -tau * (mu * t + (thetaM1 - c) * Real.exp (-tau * t)) -
          (coeffMM + tau * coeffMS + thetaS1 - mu) +
          (tau * mu * t + thetaS1) + coeffMM + tau * coeffMS := by rw [hc]
    _ = mu + (thetaM1 - c) * (-tau * Real.exp (-tau * t)) := by ring

private lemma eq_of_hasDerivAt_damped {tau : ℝ} {f : ℝ → ℝ} {w z : ℝ → ℝ}
    (h0 : w 0 = z 0)
    (hw : ∀ t : ℝ, HasDerivAt w (-tau * w t + f t) t)
    (hz : ∀ t : ℝ, HasDerivAt z (-tau * z t + f t) t) :
    ∀ t : ℝ, w t = z t := by
  intro t
  let u : ℝ → ℝ := fun s ↦ (w s - z s) * Real.exp (tau * s)
  have hu : ∀ s : ℝ, HasDerivAt u 0 s := by
    intro s
    have hdiff : HasDerivAt (fun x ↦ w x - z x) (-tau * (w s - z s)) s := by
      convert (hw s).sub (hz s) using 1
      ring
    have hexp : HasDerivAt (fun x ↦ Real.exp (tau * x)) (tau * Real.exp (tau * s)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ tau * x) tau s := by
        simpa using (hasDerivAt_id s).const_mul tau
      exact ((Real.hasDerivAt_exp (tau * s)).comp s h1).congr_deriv (by ring)
    convert hdiff.mul hexp using 1
    ring
  have hconst : u t = u 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hu s).differentiableAt) (fun s ↦ (hu s).deriv) t 0
  have hu0 : u 0 = 0 := by simp [u, h0]
  rw [hu0] at hconst
  have hexp_ne : Real.exp (tau * t) ≠ 0 := Real.exp_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right hexp_ne)

private lemma eq_of_hasDerivAt_pure {f : ℝ → ℝ} {w z : ℝ → ℝ}
    (h0 : w 0 = z 0) (hw : ∀ t : ℝ, HasDerivAt w (f t) t) (hz : ∀ t : ℝ, HasDerivAt z (f t) t) :
    ∀ t : ℝ, w t = z t := by
  intro t
  have hu : ∀ s : ℝ, HasDerivAt (fun x ↦ w x - z x) 0 s := by
    intro s
    convert (hw s).sub (hz s) using 1
    ring
  have hconst : w t - z t = w 0 - z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hu s).differentiableAt) (fun s ↦ (hu s).deriv) t 0
  linarith [h0]

/-- Uniqueness for the damped linear ODE solved by `solve_damped_ode_polyExp`. -/
theorem solve_damped_ode_polyExp_unique (d c : ℕ → ℝ) (m n : ℕ) {tau : ℝ} (htau : tau ≠ 0)
    (z0 : ℝ) (w : ℝ → ℝ) (hw0 : w 0 = z0)
    (hw : ∀ t : ℝ, HasDerivAt w
      (-tau * w t +
        (∑ k ∈ Finset.range (m + 1), d k * t ^ k +
          ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t))) t) :
    ∀ t : ℝ,
      w t = polyExpAnsatz (dampedPolyCoeff d m tau) (dampedExpCoeff d c m tau z0) m (n + 1) tau t :=
  have hsol := solve_damped_ode_polyExp d c m n htau z0
  eq_of_hasDerivAt_damped (hw0.trans hsol.1.symm) hw hsol.2

/-- Uniqueness for the pure integral linear ODE solved by `solve_pure_ode_polyExp`. -/
theorem solve_pure_ode_polyExp_unique (d c : ℕ → ℝ) (m n : ℕ) {tau : ℝ} (htau : tau ≠ 0)
    (z0 : ℝ) (w : ℝ → ℝ) (hw0 : w 0 = z0)
    (hw : ∀ t : ℝ, HasDerivAt w
      (∑ k ∈ Finset.range (m + 1), d k * t ^ k +
        ∑ k ∈ Finset.range (n + 1), c k * t ^ k * Real.exp (-tau * t)) t) :
    ∀ t : ℝ,
      w t = polyExpAnsatz (purePolyCoeff d c n tau z0) (pureExpCoeff c n tau) (m + 1) n tau t :=
  have hsol := solve_pure_ode_polyExp d c m n htau z0
  eq_of_hasDerivAt_pure (hw0.trans hsol.1.symm) hw hsol.2

/-- Uniqueness of the `k = 1` auxiliary moment ODE solution `solS1`. -/
theorem solS1_unique (tau mu thetaS1 : ℝ) (w : ℝ → ℝ) (hw0 : w 0 = thetaS1)
    (hw : ∀ t : ℝ, HasDerivAt w (tau * mu) t) :
    ∀ t : ℝ, w t = solS1 tau mu thetaS1 t :=
  eq_of_hasDerivAt_pure (hw0.trans (solS1_zero tau mu thetaS1).symm) hw
    (hasDerivAt_solS1 tau mu thetaS1)

/-- Uniqueness of the `k = 1` total moment ODE solution `solM1` (`tau ≠ 0`). -/
theorem solM1_unique {tau : ℝ} (htau : tau ≠ 0) (mu coeffMM coeffMS thetaS1 thetaM1 : ℝ)
    (w : ℝ → ℝ) (hw0 : w 0 = thetaM1)
    (hw : ∀ t : ℝ, HasDerivAt w (-tau * w t + solS1 tau mu thetaS1 t + coeffMM + tau * coeffMS) t) :
    ∀ t : ℝ, w t = solM1 tau mu coeffMM coeffMS thetaS1 thetaM1 t :=
  eq_of_hasDerivAt_damped (tau := tau)
    (f := fun t ↦ solS1 tau mu thetaS1 t + coeffMM + tau * coeffMS)
    (hw0.trans (solM1_zero tau mu coeffMM coeffMS thetaS1 thetaM1).symm)
    (fun t ↦ (hw t).congr_deriv (by ring))
    (fun t ↦ (hasDerivAt_solM1 htau mu coeffMM coeffMS thetaS1 thetaM1 t).congr_deriv (by ring))

end

end

end Papers.arxiv_2312_05785
