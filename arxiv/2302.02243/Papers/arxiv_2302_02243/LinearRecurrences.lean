module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs
public import Papers.arxiv_2302_02243.BinomidTriangle
public import Papers.arxiv_2302_02243.DivisorProducts
public import Papers.arxiv_2302_02243.GcdAndComboSum
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Recurrences and Divisibility Sequences

This module formalizes Subsection 4.4 of Daniel B. Shapiro's preprint
*Divisibility Properties for Integer Sequences* (`arXiv:2302.02243`, lines 1169--1223) under
standard Lean axioms:

1. **Order-2 recurrences with $f(0) = 0$**: every solution is a constant multiple of the Lucas
   sequence $U_{P,Q}$ (`orderTwo_eq_mul_lucasU_of_zero`). Every never-zero Lucas sequence
   $U_{P,Q}$ is ComboSum (`isComboSum_lucasU`), divisor-product, divisible, and binomid at every
   level; when $\gcd(P, Q) = 1$, it is also a GCD sequence (`isGCDSeq_lucasU_of_isCoprime`),
   while $U_{4,2}$ separates coprime from non-coprime parameters (`not_isGCDSeq_lucasU_four_two`).
2. **The $Q = 0$ reduction**: solutions reduce to an order-1 geometric recurrence on $n \ge 2$
   (`orderTwo_zero_right`).
3. **Hall's order-2 divisibility identity**: $f(2n) + Q^n f(0) = V_{P,Q}(n) f(n)$
   (`orderTwo_two_mul_add_pow_mul_zero`), yielding $f(n) \mid Q^n f(0)$ for every divisible
   order-2 solution (`dvd_pow_mul_zero_of_isDivisible`).
4. **Case-1 disproof and sharp repair of Proposition `degenerate`**:
   * `prop_degenerate_counterexample` and `not_prop_degenerate_literal` show that the literal
     statement in `main.tex:1190-1193` fails for $P = 5$, $Q = 6$, $f(n) = 2^n$, $\alpha = 3$,
     $\beta = 2$ (where $Q f(0) = 6 \ne 0$, $f$ is divisible, and $\alpha / \beta = 3/2$ is not
     a root of unity).
   * `isOfFinOrder_ratio_of_orderTwo_isDivisible` proves the sharp repaired theorem under the
     exact non-degeneracy hypothesis $f(1)^2 - P f(1) f(0) + Q f(0)^2 \ne 0$ (ensuring both root
     coefficients in Binet's formula are nonzero), via Hall's bound and the finitely generated
     $S$-unit equation theorem `TauCeti.hasFiniteNondegenerateSolutions_of_fg`.
5. **Order-3 witness**: the triangular-number sequence $T(n) = n(n + 1)/2$ satisfies the order-3
   linear recurrence with characteristic polynomial $(x - 1)^3$
   (`isSolution_orderThree_triangularSeq`, `triangularSeq_orderThree_charPoly`,
   `triangularSeq_openQuestion_two`), is binomid, and is neither divisible nor binomid at level 2.

## Source correspondence

* `main.tex` (`arXiv:2302.02243`, lines 1169--1223):
  * $f(0) = 0$ Lucas-sequence case (`main.tex:1180`, `1049`, `1103`):
    `orderTwo_eq_mul_lucasU_of_zero`, `isComboSum_lucasU`, `isGCDSeq_lucasU_of_isCoprime`,
    `not_isGCDSeq_lucasU_four_two`, `orderTwo_properties_of_zero`.
  * $Q = 0$ reduction (`main.tex:1184-1185`): `orderTwo_zero_right`.
  * Hall's identity and prime-support bound (`main.tex:1196`):
    `orderTwo_two_mul_add_pow_mul_zero`, `dvd_pow_mul_zero_of_isDivisible`.
  * Proposition  (`main.tex:1190-1199`): `prop_degenerate_counterexample`,
    `not_prop_degenerate_literal`, `isOfFinOrder_ratio_of_orderTwo_isDivisible`,
    `exists_pow_eq_one_ratio_of_orderTwo_isDivisible`.
  * Open Question (2) witness (`main.tex:1222`): `isSolution_orderThree_triangularSeq`,
    `triangularSeq_orderThree_charPoly`, `triangularSeq_openQuestion_two`.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Order-2 recurrences with $f(0) = 0$ and Lucas sequences -/

/-- Any order-2 linear recurrence solution $f$ with $f(0) = 0$ is the scalar multiple
$f(n) = f(1) \cdot U_{P,Q}(n)$ of the Lucas sequence $U_{P,Q}$. -/
theorem orderTwo_eq_mul_lucasU_of_zero {P Q : ℤ} {f : ℕ → ℤ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f) (h0 : f 0 = 0) (n : ℕ) :
    f n = f 1 * LucasSequence.lucasU P Q n := by
  have hstep := (LinearRecurrence.isSolution_orderTwo_iff P Q).mp hrec
  induction n using Nat.twoStepInduction with
  | zero => rw [h0, LucasSequence.lucasU_zero, mul_zero]
  | one => rw [LucasSequence.lucasU_one, mul_one]
  | more n ih0 ih1 =>
    rw [hstep n, ih0, ih1, LucasSequence.lucasU_add_two]
    ring

/-- Every never-zero Lucas sequence $U_{P,Q}$ is a ComboSum sequence (for arbitrary integers
$P, Q \in \mathbb{Z}$, without assuming $\gcd(P, Q) = 1$). -/
theorem isComboSum_lucasU {P Q : ℤ} (hU : IsNeverZero (LucasSequence.lucasU P Q)) :
    IsComboSum (LucasSequence.lucasU P Q) := by
  rw [isComboSum_iff_bezout]
  refine ⟨hU, fun m n hm _ ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨LucasSequence.lucasU P Q (n + 1), -Q * LucasSequence.lucasU P Q m', ?_⟩
  have hadd := LucasSequence.lucasU_add_one P Q m' n
  rw [show m' + 1 + n = m' + n + 1 by omega, hadd]
  ring

private lemma isCoprime_lucasU_right {P Q : ℤ} (hcop : IsCoprime P Q) :
    ∀ k : ℕ, IsCoprime (LucasSequence.lucasU P Q (k + 1)) Q
  | 0 => by
    rw [LucasSequence.lucasU_one]
    exact isCoprime_one_left
  | k + 1 => by
    have ih := isCoprime_lucasU_right hcop k
    rw [LucasSequence.lucasU_add_two]
    obtain ⟨u, v, huv⟩ := hcop.mul_left ih
    refine ⟨u, v + u * LucasSequence.lucasU P Q k, ?_⟩
    linear_combination huv

private lemma isCoprime_lucasU_succ {P Q : ℤ} (hcop : IsCoprime P Q) :
    ∀ n : ℕ, IsCoprime (LucasSequence.lucasU P Q n) (LucasSequence.lucasU P Q (n + 1))
  | 0 => by
    rw [LucasSequence.lucasU_zero, LucasSequence.lucasU_one]
    exact isCoprime_one_right
  | n + 1 => by
    have ih := isCoprime_lucasU_succ hcop n
    have hQ := (isCoprime_lucasU_right hcop n).symm
    have hmul : IsCoprime (Q * LucasSequence.lucasU P Q n) (LucasSequence.lucasU P Q (n + 1)) :=
      hQ.mul_left ih
    obtain ⟨u, v, huv⟩ := hmul
    rw [LucasSequence.lucasU_add_two]
    refine ⟨v + u * P, -u, ?_⟩
    linear_combination huv

private lemma int_gcd_add_mul_left (a b c : ℤ) :
    Int.gcd a (c * a + b) = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.gcd_dvd_left a (c * a + b)))) ?_
    have ha : (Int.gcd a (c * a + b) : ℤ) ∣ a := Int.gcd_dvd_left a (c * a + b)
    have hcab : (Int.gcd a (c * a + b) : ℤ) ∣ c * a + b := Int.gcd_dvd_right a (c * a + b)
    have hb : (Int.gcd a (c * a + b) : ℤ) ∣ b := by
      have := Int.dvd_sub hcab (dvd_mul_of_dvd_right ha c)
      simpa using this
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hb)
  · refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Int.gcd_dvd_left a b))) ?_
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hcab : (Int.gcd a b : ℤ) ∣ c * a + b :=
      Int.dvd_add (dvd_mul_of_dvd_right ha c) hb
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hcab)

private lemma int_gcd_mul_left_cancel_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) :
    Int.gcd a (b * c) = Int.gcd a c := by
  have hcop : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
  rw [Int.gcd_def, Int.gcd_def, Int.natAbs_mul, Nat.gcd_comm a.natAbs, Nat.gcd_comm a.natAbs]
  exact hcop.symm.gcd_mul_left_cancel c.natAbs

/-- Strong divisibility identity for Lucas sequences with coprime parameters:
$\gcd(U_{P,Q}(m), U_{P,Q}(n)) = |U_{P,Q}(\gcd(m, n))|$ for all $m, n \in \mathbb{N}$. -/
theorem gcd_lucasU_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) (m n : ℕ) :
    Int.gcd (LucasSequence.lucasU P Q m) (LucasSequence.lucasU P Q n) =
      (LucasSequence.lucasU P Q (Nat.gcd m n)).natAbs := by
  suffices h : ∀ s m n : ℕ, m + n = s →
      Int.gcd (LucasSequence.lucasU P Q m) (LucasSequence.lucasU P Q n) =
        (LucasSequence.lucasU P Q (Nat.gcd m n)).natAbs from h (m + n) m n rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hs
    rcases m with _ | m'
    · simp
    rcases n with _ | n'
    · simp
    by_cases hle : m' + 1 ≤ n' + 1
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, Nat.gcd_self, Int.gcd_self]
      · set k : ℕ := n' - m'
        have hk_pos : 1 ≤ k := by omega
        have hn_eq : n' + 1 = m' + k + 1 := by omega
        have hstep : LucasSequence.lucasU P Q (n' + 1) =
            LucasSequence.lucasU P Q (k + 1) * LucasSequence.lucasU P Q (m' + 1) +
              (-Q * LucasSequence.lucasU P Q m') * LucasSequence.lucasU P Q k := by
          rw [hn_eq, LucasSequence.lucasU_add_one]
          ring
        have hcop_coeff :
            IsCoprime (LucasSequence.lucasU P Q (m' + 1)) (-Q * LucasSequence.lucasU P Q m') := by
          have h1 : IsCoprime (LucasSequence.lucasU P Q (m' + 1)) (-Q) :=
            (isCoprime_lucasU_right hcop m').neg_right
          have h2 : IsCoprime (LucasSequence.lucasU P Q (m' + 1)) (LucasSequence.lucasU P Q m') :=
            (isCoprime_lucasU_succ hcop m').symm
          exact h1.mul_right h2
        rw [hstep, int_gcd_add_mul_left, int_gcd_mul_left_cancel_of_isCoprime hcop_coeff]
        have hlt_sum : (m' + 1) + k < s := by omega
        rw [ih ((m' + 1) + k) hlt_sum (m' + 1) k rfl]
        have hgcd_eq : Nat.gcd (m' + 1) k = Nat.gcd (m' + 1) (n' + 1) := by
          rw [show n' + 1 = k + (m' + 1) by omega, Nat.gcd_add_self_right]
        rw [hgcd_eq]
    · rw [Int.gcd_comm, Nat.gcd_comm]
      have hlt : n' + 1 < m' + 1 := by omega
      set k : ℕ := m' - n'
      have hm_eq : m' + 1 = n' + k + 1 := by omega
      have hstep : LucasSequence.lucasU P Q (m' + 1) =
          LucasSequence.lucasU P Q (k + 1) * LucasSequence.lucasU P Q (n' + 1) +
            (-Q * LucasSequence.lucasU P Q n') * LucasSequence.lucasU P Q k := by
        rw [hm_eq, LucasSequence.lucasU_add_one]
        ring
      have hcop_coeff :
          IsCoprime (LucasSequence.lucasU P Q (n' + 1)) (-Q * LucasSequence.lucasU P Q n') := by
        have h1 : IsCoprime (LucasSequence.lucasU P Q (n' + 1)) (-Q) :=
          (isCoprime_lucasU_right hcop n').neg_right
        have h2 : IsCoprime (LucasSequence.lucasU P Q (n' + 1)) (LucasSequence.lucasU P Q n') :=
          (isCoprime_lucasU_succ hcop n').symm
        exact h1.mul_right h2
      rw [hstep, int_gcd_add_mul_left, int_gcd_mul_left_cancel_of_isCoprime hcop_coeff]
      have hlt_sum : (n' + 1) + k < s := by omega
      rw [ih ((n' + 1) + k) hlt_sum (n' + 1) k rfl]
      have hgcd_eq : Nat.gcd (n' + 1) k = Nat.gcd (n' + 1) (m' + 1) := by
        rw [show m' + 1 = k + (n' + 1) by omega, Nat.gcd_add_self_right]
      rw [hgcd_eq]

/-- Every never-zero Lucas sequence $U_{P,Q}$ with coprime parameters $\gcd(P, Q) = 1$ is a
GCD sequence. -/
theorem isGCDSeq_lucasU_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q)
    (hU : IsNeverZero (LucasSequence.lucasU P Q)) :
    IsGCDSeq (LucasSequence.lucasU P Q) :=
  isGCDSeq_iff_explicit.mpr ⟨hU, fun m n _ _ ↦ gcd_lucasU_of_isCoprime hcop m n⟩

/-- The Lucas sequence $U_{4,2}$ (with non-coprime parameters $P = 4, Q = 2$) is never zero on
$n \ge 1$ yet is not a GCD sequence, since $\gcd(U_2, U_3) = \gcd(4, 14) = 2 \ne 1 = |U_1|$. -/
theorem not_isGCDSeq_lucasU_four_two :
    IsNeverZero (LucasSequence.lucasU 4 2) ∧ ¬ IsGCDSeq (LucasSequence.lucasU 4 2) := by
  have hgrow : ∀ n : ℕ, 0 < LucasSequence.lucasU (4 : ℤ) 2 (n + 1) ∧
      2 * LucasSequence.lucasU (4 : ℤ) 2 n < LucasSequence.lucasU (4 : ℤ) 2 (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [LucasSequence.lucasU_zero, LucasSequence.lucasU_one]
      norm_num
    | succ n ih =>
      rw [LucasSequence.lucasU_add_two]
      omega
  have hnz : IsNeverZero (LucasSequence.lucasU 4 2) := by
    rw [isNeverZero_iff]
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (hgrow k).1.ne'
  refine ⟨hnz, fun hgcd ↦ ?_⟩
  have h23 := (isGCDSeq_iff_explicit.mp hgcd).2 2 3 (by decide) (by decide)
  rw [LucasSequence.lucasU_two, LucasSequence.lucasU_three,
    show Nat.gcd 2 3 = 1 by decide, LucasSequence.lucasU_one] at h23
  norm_num at h23

/-- Nonzero scalar multiples preserve the ComboSum property. -/
theorem IsComboSum.smul {c : ℤ} (hc : c ≠ 0) {f : ℕ → ℤ} (hf : IsComboSum f) :
    IsComboSum (fun n ↦ c * f n) := by
  obtain ⟨hnz, hbez⟩ := isComboSum_iff_bezout.mp hf
  refine isComboSum_iff_bezout.mpr
    ⟨isNeverZero_iff.mpr fun n hn ↦ mul_ne_zero hc (hnz.ne_zero hn), fun m n hm hn ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := hbez m n hm hn
  exact ⟨u, v, by rw [huv]; ring⟩

/-- Nonzero scalar multiples preserve the GCD sequence property. -/
theorem IsGCDSeq.smul {c : ℤ} (hc : c ≠ 0) {f : ℕ → ℤ} (hf : IsGCDSeq f) :
    IsGCDSeq (fun n ↦ c * f n) := by
  obtain ⟨hnz, hgcd⟩ := isGCDSeq_iff_explicit.mp hf
  refine isGCDSeq_iff_explicit.mpr
    ⟨isNeverZero_iff.mpr fun n hn ↦ mul_ne_zero hc (hnz.ne_zero hn), fun m n hm hn ↦ ?_⟩
  rw [Int.gcd_mul_left, hgcd m n hm hn, Int.natAbs_mul]

/-- Summary of structural properties for a never-zero order-2 linear recurrence solution $f$ with
$f(0) = 0$: $f$ is a divisor-product, divisible, ComboSum, and binomid at every level, and is
additionally a GCD sequence whenever $\gcd(P, Q) = 1$. -/
theorem orderTwo_properties_of_zero {P Q : ℤ} {f : ℕ → ℤ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f) (h0 : f 0 = 0)
    (hf : IsNeverZero f) :
    IsDivisorProd f ∧ IsDivisible f ∧ IsComboSum f ∧ IsBinomidAtEveryLevel f ∧
      (IsCoprime P Q → IsGCDSeq f) := by
  have hf_eq : f = fun n ↦ f 1 * LucasSequence.lucasU P Q n :=
    funext (orderTwo_eq_mul_lucasU_of_zero hrec h0)
  have hf1 : f 1 ≠ 0 := hf.ne_zero le_rfl
  have hUnz : IsNeverZero (LucasSequence.lucasU P Q) := by
    rw [isNeverZero_iff]
    intro n hn
    have hne : f n ≠ 0 := hf.ne_zero hn
    rw [orderTwo_eq_mul_lucasU_of_zero hrec h0 n] at hne
    exact right_ne_zero_of_mul hne
  have hdp : IsDivisorProd f := by
    rw [hf_eq]
    exact (isDivisorProd_const hf1).mul (isDivisorProd_lucasU hUnz)
  refine ⟨hdp, hdp.isDivisible, ?_, hdp.isBinomidAtEveryLevel, fun hcop ↦ ?_⟩
  · rw [hf_eq]
    exact (isComboSum_lucasU hUnz).smul hf1
  · rw [hf_eq]
    exact (isGCDSeq_lucasU_of_isCoprime hcop hUnz).smul hf1

/-! ### The $Q = 0$ reduction -/

/-- When $Q = 0$, an order-2 recurrence $f(n + 2) = P f(n + 1) - 0 \cdot f(n)$ for $n \ge 1$
reduces to the geometric sequence $f(n) = f(2) P^{n - 2}$ on $n \ge 2$. -/
theorem orderTwo_zero_right {P : ℤ} {f : ℕ → ℤ}
    (hrec : ∀ n, 1 ≤ n → f (n + 2) = P * f (n + 1) - 0 * f n) :
    ∀ n, 2 ≤ n → f n = f 2 * P ^ (n - 2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep := hrec (k - 1) (by omega)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega, zero_mul, sub_zero] at hstep
    rw [hstep, ih, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
    ring

/-! ### Hall's order-2 divisibility identity -/

private lemma orderTwo_succ_eq_lucasU {P Q : ℤ} {f : ℕ → ℤ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f) (n : ℕ) :
    f (n + 1) =
      f 1 * LucasSequence.lucasU P Q (n + 1) - Q * f 0 * LucasSequence.lucasU P Q n := by
  have hstep := (LinearRecurrence.isSolution_orderTwo_iff P Q).mp hrec
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [LucasSequence.lucasU_one, LucasSequence.lucasU_zero]
    ring
  | one =>
    rw [hstep 0, LucasSequence.lucasU_two, LucasSequence.lucasU_one]
    ring
  | more n ih0 ih1 =>
    rw [hstep (n + 1), ih0, ih1]
    linear_combination -f 1 * LucasSequence.lucasU_add_two P Q (n + 1) +
      Q * f 0 * LucasSequence.lucasU_add_two P Q n

/-- Hall's identity for order-2 linear recurrences:
$f(2n) + Q^n f(0) = V_{P,Q}(n) f(n)$ for every $n \in \mathbb{N}$. -/
theorem orderTwo_two_mul_add_pow_mul_zero {P Q : ℤ} {f : ℕ → ℤ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f) (n : ℕ) :
    f (2 * n) + Q ^ n * f 0 = LucasSequence.lucasV P Q n * f n := by
  rcases n with _ | k
  · rw [mul_zero, pow_zero, one_mul, LucasSequence.lucasV_zero]
    ring
  · have h2k : f (2 * (k + 1)) =
        f 1 * LucasSequence.lucasU P Q (2 * (k + 1)) -
          Q * f 0 * LucasSequence.lucasU P Q (2 * k + 1) := by
      simpa [show (2 * k + 1) + 1 = 2 * (k + 1) by omega] using
        orderTwo_succ_eq_lucasU hrec (2 * k + 1)
    have hk : f (k + 1) =
        f 1 * LucasSequence.lucasU P Q (k + 1) - Q * f 0 * LucasSequence.lucasU P Q k :=
      orderTwo_succ_eq_lucasU hrec k
    have hU2 : LucasSequence.lucasU P Q (2 * (k + 1)) =
        LucasSequence.lucasU P Q (k + 1) * LucasSequence.lucasV P Q (k + 1) :=
      LucasSequence.lucasU_two_mul P Q (k + 1)
    have hUsub : LucasSequence.lucasU P Q (2 * k + 1) - Q ^ k =
        LucasSequence.lucasU P Q k * LucasSequence.lucasV P Q (k + 1) := by
      have h := LucasSequence.lucasU_add_sub_mul_sub P Q (Nat.le_succ k)
      rw [show (k + 1) + k = 2 * k + 1 by omega, show (k + 1) - k = 1 by omega,
        LucasSequence.lucasU_one, mul_one] at h
      exact h
    rw [h2k, hk, hU2]
    linear_combination -Q * f 0 * hUsub

/-- Hall's divisibility bound: if an order-2 linear recurrence solution $f$ is divisible, then
$f(n) \mid Q^n f(0)$ for every $n \ge 1$. -/
theorem dvd_pow_mul_zero_of_isDivisible {P Q : ℤ} {f : ℕ → ℤ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f) (hdiv : IsDivisible f)
    (n : ℕ) (hn : 1 ≤ n) :
    f n ∣ Q ^ n * f 0 := by
  have hdvd : f n ∣ f (2 * n) :=
    (isDivisible_iff.mp hdiv).2 n (2 * n) hn (by omega) ⟨2, by ring⟩
  have hhall := orderTwo_two_mul_add_pow_mul_zero hrec n
  have hsub : Q ^ n * f 0 = LucasSequence.lucasV P Q n * f n - f (2 * n) := by
    linear_combination hhall
  rw [hsub]
  exact Int.dvd_sub (dvd_mul_left (f n) _) hdvd

/-! ### Case-1 disproof and sharp repair for order-2 divisible recurrences -/

/-- Explicit counterexample showing that without initial-value non-degeneracy, a divisible
order-2 recurrence with $Q f(0) \ne 0$ can have a non-torsion root ratio: $P = 5$, $Q = 6$,
$f(n) = 2^n$, $\alpha = 3$, $\beta = 2$ has $\alpha / \beta = 3/2$ of infinite order. -/
theorem prop_degenerate_counterexample :
    (LinearRecurrence.orderTwo (5 : ℤ) 6).IsSolution (fun n ↦ (2 : ℤ) ^ n) ∧
      (∀ n, 1 ≤ n → (2 : ℤ) ^ (n + 2) = 5 * (2 : ℤ) ^ (n + 1) - 6 * (2 : ℤ) ^ n) ∧
      (6 : ℤ) * (2 : ℤ) ^ 0 ≠ 0 ∧
      IsDivisible (fun n ↦ (2 : ℤ) ^ n) ∧
      (Polynomial.X - Polynomial.C (3 : ℂ)) * (Polynomial.X - Polynomial.C (2 : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((5 : ℤ) : ℂ) * Polynomial.X +
          Polynomial.C ((6 : ℤ) : ℂ) ∧
      ¬ IsOfFinOrder ((3 : ℂ) / 2) := by
  have hsol : (LinearRecurrence.orderTwo (5 : ℤ) 6).IsSolution (fun n ↦ (2 : ℤ) ^ n) := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro n
    ring
  refine ⟨hsol, fun n _ ↦ (LinearRecurrence.isSolution_orderTwo_iff (5 : ℤ) 6).mp hsol n,
    by norm_num, ?_, ?_, ?_⟩
  · refine isDivisible_iff.mpr
      ⟨isNeverZero_iff.mpr fun n _ ↦ pow_ne_zero n (by norm_num), fun k n _ hn hkn ↦ ?_⟩
    exact pow_dvd_pow (2 : ℤ) (Nat.le_of_dvd (by omega) hkn)
  · simp only [Int.cast_ofNat]
    rw [show (5 : ℂ) = 3 + 2 by norm_num, show (6 : ℂ) = 3 * 2 by norm_num, map_add, map_mul]
    ring
  · intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))] at hpow
    have hnat : (3 : ℕ) ^ k = (2 : ℕ) ^ k := by
      exact_mod_cast hpow
    have hlt : (2 : ℕ) ^ k < (3 : ℕ) ^ k := Nat.pow_lt_pow_left (by decide) hk.ne'
    omega

/-- Disproof of the literal proposition without initial-value non-degeneracy: it is false that
every divisible order-2 linear recurrence solution with $Q f(0) \ne 0$ has $\alpha / \beta$ a
root of unity. -/
theorem not_prop_degenerate_literal :
    ¬ ∀ (P Q : ℤ) (f : ℕ → ℤ) (α β : ℂ),
        (LinearRecurrence.orderTwo P Q).IsSolution f →
        Q * f 0 ≠ 0 →
        IsDivisible f →
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) =
          Polynomial.X ^ 2 - Polynomial.C (P : ℂ) * Polynomial.X + Polynomial.C (Q : ℂ) →
        IsOfFinOrder (α / β) := by
  intro hall
  obtain ⟨hsol, _, hQ0, hdiv, hpoly, hnot⟩ := prop_degenerate_counterexample
  exact hnot (hall 5 6 (fun n ↦ (2 : ℤ) ^ n) 3 2 hsol hQ0 hdiv hpoly)

private noncomputable def natToComplexUnit (p : ℕ) : ℂˣ :=
  if h : p = 0 then 1 else Units.mk0 (p : ℂ) (Nat.cast_ne_zero.mpr h)

private lemma coe_natToComplexUnit {p : ℕ} (hp : p ≠ 0) :
    ((natToComplexUnit p : ℂˣ) : ℂ) = (p : ℂ) := by
  simp [natToComplexUnit, hp]

private lemma units_mk0_nat_mem_closure {M : ℕ} {S : Finset ℂˣ}
    (hS : ∀ p ∈ M.primeFactors, natToComplexUnit p ∈ S)
    {m : ℕ} (hm : m ≠ 0) (hpf : ∀ p ∈ m.primeFactors, p ∈ M.primeFactors) :
    Units.mk0 (m : ℂ) (Nat.cast_ne_zero.mpr hm) ∈ Subgroup.closure (S : Set ℂˣ) := by
  have hprod_eq :
      Units.mk0 (m : ℂ) (Nat.cast_ne_zero.mpr hm) =
        ∏ p ∈ m.primeFactors, natToComplexUnit p ^ m.factorization p := by
    apply Units.ext
    change (m : ℂ) =
      Units.coeHom ℂ (∏ p ∈ m.primeFactors, natToComplexUnit p ^ m.factorization p)
    rw [map_prod]
    have hcongr :
        ∏ p ∈ m.primeFactors, Units.coeHom ℂ (natToComplexUnit p ^ m.factorization p) =
          ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℂ) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [map_pow, Units.coeHom_apply,
        coe_natToComplexUnit (Nat.prime_of_mem_primeFactors hp).ne_zero, Nat.cast_pow]
    rw [hcongr, ← Nat.cast_prod]
    have hfact := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at hfact
    rw [hfact]
  rw [hprod_eq]
  refine Subgroup.prod_mem _ fun p hp ↦ Subgroup.pow_mem _ ?_ _
  exact Subgroup.subset_closure (Finset.mem_coe.mpr (hS p (hpf p hp)))

private lemma units_mk0_int_mem_closure {M : ℕ} {S : Finset ℂˣ}
    (hneg : Units.mk0 (-1 : ℂ) (by norm_num) ∈ S)
    (hS : ∀ p ∈ M.primeFactors, natToComplexUnit p ∈ S)
    {z : ℤ} (hz : z ≠ 0) (hpf : ∀ p ∈ z.natAbs.primeFactors, p ∈ M.primeFactors) :
    Units.mk0 (z : ℂ) (Int.cast_ne_zero.mpr hz) ∈ Subgroup.closure (S : Set ℂˣ) := by
  have hnat_mem := units_mk0_nat_mem_closure hS (Int.natAbs_ne_zero.mpr hz) hpf
  rcases Int.natAbs_eq z with hpos | hneg_eq
  · have hEq : Units.mk0 (z : ℂ) (Int.cast_ne_zero.mpr hz) =
        Units.mk0 (z.natAbs : ℂ) (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)) := by
      apply Units.ext
      simp only [Units.val_mk0]
      simpa using congrArg (Int.cast (R := ℂ)) hpos
    rw [hEq]
    exact hnat_mem
  · have hEq : Units.mk0 (z : ℂ) (Int.cast_ne_zero.mpr hz) =
        Units.mk0 (-1 : ℂ) (by norm_num) *
          Units.mk0 (z.natAbs : ℂ) (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)) := by
      apply Units.ext
      simp only [Units.val_mk0, Units.val_mul]
      have hz' : (z : ℂ) = -(z.natAbs : ℂ) := by
        simpa using congrArg (Int.cast (R := ℂ)) hneg_eq
      rw [hz']
      ring
    rw [hEq]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Finset.mem_coe.mpr hneg)) hnat_mem

/-- Sharp repaired degeneracy theorem for order-2 divisible linear recurrences: if $f$ satisfies
the order-2 recurrence with roots $\alpha, \beta \in \mathbb{C}$, $Q f(0) \ne 0$, $f$ is
divisible, and the initial values are non-degenerate ($f(1)^2 - P f(1) f(0) + Q f(0)^2 \ne 0$),
then $\alpha / \beta$ is a root of unity. -/
theorem isOfFinOrder_ratio_of_orderTwo_isDivisible
    {P Q : ℤ} {f : ℕ → ℤ} {α β : ℂ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f)
    (hQ0 : Q * f 0 ≠ 0)
    (hdiv : IsDivisible f)
    (hsum : α + β = (P : ℂ))
    (hprod : α * β = (Q : ℂ))
    (hnd : f 1 ^ 2 - P * f 1 * f 0 + Q * f 0 ^ 2 ≠ 0) :
    IsOfFinOrder (α / β) := by
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hQ0
  have hαβ : α * β ≠ 0 := by
    rw [hprod]
    exact Int.cast_ne_zero.mpr hQ
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  by_cases hab : α = β
  · rw [hab, div_self hβ]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩
  · have hfnz : IsNeverZero f := (isDivisible_iff.mp hdiv).1
    let c₁ : ℂ := (f 1 : ℂ) - β * (f 0 : ℂ)
    let c₂ : ℂ := (f 1 : ℂ) - α * (f 0 : ℂ)
    have hc_prod : c₁ * c₂ ≠ 0 := by
      have heq : c₁ * c₂ = ((f 1 ^ 2 - P * f 1 * f 0 + Q * f 0 ^ 2 : ℤ) : ℂ) := by
        dsimp only [c₁, c₂]
        push_cast
        rw [← hsum, ← hprod]
        ring
      rw [heq]
      exact Int.cast_ne_zero.mpr hnd
    have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hc_prod
    have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul hc_prod
    have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hab
    have hrecC : (LinearRecurrence.orderTwo (α + β) (α * β)).IsSolution (fun n ↦ (f n : ℂ)) := by
      rw [LinearRecurrence.isSolution_orderTwo_iff]
      intro n
      have hn := (LinearRecurrence.isSolution_orderTwo_iff P Q).mp hrec n
      rw [hsum, hprod]
      exact_mod_cast hn
    have hbinet : ∀ n : ℕ, (α - β) * (f n : ℂ) = c₁ * α ^ n - c₂ * β ^ n :=
      fun n ↦ LinearRecurrence.sub_mul_eq_of_isSolution_orderTwo hrecC n
    let M : ℕ := (Q * f 0).natAbs
    have hM0 : M ≠ 0 := Int.natAbs_ne_zero.mpr hQ0
    let uNeg : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)
    let uα : ℂˣ := Units.mk0 α hα
    let uβ : ℂˣ := Units.mk0 β hβ
    let S : Finset ℂˣ :=
      insert uNeg (insert uα (insert uβ (M.primeFactors.image natToComplexUnit)))
    let Γ : Subgroup ℂˣ := Subgroup.closure (S : Set ℂˣ)
    have hΓ_fg : Γ.FG := (Subgroup.fg_iff Γ).mpr ⟨(S : Set ℂˣ), rfl, S.finite_toSet⟩
    have hfin_sol := TauCeti.hasFiniteNondegenerateSolutions_of_fg hΓ_fg 2
    let a : Fin 2 → ℂ := ![(α - β) / c₁, c₂ / c₁]
    have ha_ne : ∀ i : Fin 2, a i ≠ 0 := by
      intro i
      fin_cases i
      · exact div_ne_zero hsub_ne hc₁
      · exact div_ne_zero hc₂ hc₁
    have hfin : {x : Fin 2 → Γ |
        TauCeti.IsNondegenerateSolution a (fun i ↦ ((x i : ℂˣ) : ℂ))}.Finite :=
      (TauCeti.hasFiniteNondegenerateSolutions_iff.mp hfin_sol) a ha_ne
    have hneg_mem : uNeg ∈ S := Finset.mem_insert_self _ _
    have huα_mem : uα ∈ Γ :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)))
    have huβ_mem : uβ ∈ Γ :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    have hprime_mem : ∀ p ∈ M.primeFactors, natToComplexUnit p ∈ S := fun p hp ↦
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem natToComplexUnit hp)))
    have hfn_mem : ∀ k : ℕ,
        Units.mk0 (f (k + 1) : ℂ) (Int.cast_ne_zero.mpr (hfnz.ne_zero (by omega))) ∈ Γ := by
      intro k
      refine units_mk0_int_mem_closure hneg_mem hprime_mem (hfnz.ne_zero (by omega)) fun p hp ↦ ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_f : p ∣ (f (k + 1)).natAbs := Nat.dvd_of_mem_primeFactors hp
      have hf_dvd : f (k + 1) ∣ Q ^ (k + 1) * f 0 :=
        dvd_pow_mul_zero_of_isDivisible hrec hdiv (k + 1) (by omega)
      have hp_dvd_rhs : p ∣ Q.natAbs ^ (k + 1) * (f 0).natAbs := by
        have hnat_dvd : (f (k + 1)).natAbs ∣ (Q ^ (k + 1) * f 0).natAbs :=
          Int.natAbs_dvd_natAbs.mpr hf_dvd
        rw [Int.natAbs_mul, Int.natAbs_pow] at hnat_dvd
        exact dvd_trans hp_dvd_f hnat_dvd
      have hp_dvd_M : p ∣ M := by
        dsimp only [M]
        rw [Int.natAbs_mul]
        rcases hprime.dvd_mul.mp hp_dvd_rhs with hQpow | hf0_dvd
        · exact dvd_mul_of_dvd_left (hprime.dvd_of_dvd_pow hQpow) _
        · exact dvd_mul_of_dvd_right hf0_dvd _
      exact Nat.mem_primeFactors.mpr ⟨hprime, hp_dvd_M, hM0⟩
    let x₀ : ℕ → Γ := fun k ↦
      ⟨Units.mk0 (f (k + 1) : ℂ) (Int.cast_ne_zero.mpr (hfnz.ne_zero (by omega))) /
        uα ^ (k + 1),
        Subgroup.div_mem Γ (hfn_mem k) (Subgroup.pow_mem Γ huα_mem (k + 1))⟩
    let x₁ : ℕ → Γ := fun k ↦
      ⟨(uβ / uα) ^ (k + 1),
        Subgroup.pow_mem Γ (Subgroup.div_mem Γ huβ_mem huα_mem) (k + 1)⟩
    let sol : ℕ → Fin 2 → Γ := fun k ↦ ![x₀ k, x₁ k]
    have hsol_mem : ∀ k : ℕ, sol k ∈
        {x : Fin 2 → Γ | TauCeti.IsNondegenerateSolution a (fun i ↦ ((x i : ℂˣ) : ℂ))} := by
      intro k
      change TauCeti.IsNondegenerateSolution a (fun i ↦ ((sol k i : ℂˣ) : ℂ))
      rw [TauCeti.isNondegenerateSolution_fin_two_iff]
      have hx0 : ((sol k 0 : ℂˣ) : ℂ) = (f (k + 1) : ℂ) / α ^ (k + 1) := by
        simp [sol, x₀, uα]
      have hx1 : ((sol k 1 : ℂˣ) : ℂ) = (β / α) ^ (k + 1) := by
        simp [sol, x₁, uα, uβ]
      have ha0 : a 0 = (α - β) / c₁ := rfl
      have ha1 : a 1 = c₂ / c₁ := rfl
      rw [hx0, hx1, ha0, ha1]
      have hαpow : α ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hα
      have hfk_ne : (f (k + 1) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hfnz.ne_zero (by omega))
      refine ⟨?_, mul_ne_zero (div_ne_zero hsub_ne hc₁) (div_ne_zero hfk_ne hαpow),
        mul_ne_zero (div_ne_zero hc₂ hc₁) (pow_ne_zero (k + 1) (div_ne_zero hβ hα))⟩
      rw [div_pow]
      have hkey := hbinet (k + 1)
      field_simp [hc₁, hαpow]
      linear_combination hkey
    have : Finite {x : Fin 2 → Γ |
        TauCeti.IsNondegenerateSolution a (fun i ↦ ((x i : ℂˣ) : ℂ))} := hfin.to_subtype
    obtain ⟨k₁, k₂, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k ↦ (⟨sol k, hsol_mem k⟩ :
        {x : Fin 2 → Γ | TauCeti.IsNondegenerateSolution a (fun i ↦ ((x i : ℂˣ) : ℂ))}))
    have hval1 : (β / α) ^ (k₁ + 1) = (β / α) ^ (k₂ + 1) := by
      have h1 := congrArg (fun t ↦ ((t.1 1 : ℂˣ) : ℂ)) heq
      simpa [sol, x₁, uα, uβ] using h1
    have hpow_one : ∀ {m n : ℕ}, m < n → (β / α) ^ (m + 1) = (β / α) ^ (n + 1) →
        IsOfFinOrder (α / β) := by
      intro m n hlt hmn
      have hba_ne : (β / α) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (div_ne_zero hβ hα)
      have hsplit : (β / α) ^ (m + 1) * 1 = (β / α) ^ (m + 1) * (β / α) ^ (n - m) := by
        rw [mul_one, ← pow_add, show m + 1 + (n - m) = n + 1 by omega]
        exact hmn
      have hba_pow : (β / α) ^ (n - m) = 1 := (mul_left_cancel₀ hba_ne hsplit).symm
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n - m, by omega, ?_⟩
      rw [← inv_div β α, inv_pow, hba_pow, inv_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpow_one hlt hval1
    · exact hpow_one hgt hval1.symm

/-- Explicit positive-exponent form of the repaired degeneracy theorem: under the same hypotheses
there exists $k > 0$ such that $(\alpha / \beta)^k = 1$. -/
theorem exists_pow_eq_one_ratio_of_orderTwo_isDivisible
    {P Q : ℤ} {f : ℕ → ℤ} {α β : ℂ}
    (hrec : (LinearRecurrence.orderTwo P Q).IsSolution f)
    (hQ0 : Q * f 0 ≠ 0)
    (hdiv : IsDivisible f)
    (hsum : α + β = (P : ℂ))
    (hprod : α * β = (Q : ℂ))
    (hnd : f 1 ^ 2 - P * f 1 * f 0 + Q * f 0 ^ 2 ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (α / β) ^ k = 1 :=
  isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_ratio_of_orderTwo_isDivisible hrec hQ0 hdiv hsum hprod hnd)

/-! ### Order-3 linear recurrence witness: triangular numbers -/

/-- The triangular-number sequence $T(n) = n(n + 1)/2$ satisfies the order-3 linear recurrence
$T(n + 3) = 3 T(n + 2) - 3 T(n + 1) + T(n)$ for every $n \in \mathbb{N}$. -/
theorem isSolution_orderThree_triangularSeq (n : ℕ) :
    triangularSeq (n + 3) =
      3 * triangularSeq (n + 2) - 3 * triangularSeq (n + 1) + triangularSeq n := by
  have hmul : ∀ m : ℕ, 2 * triangularSeq m = (m : ℤ) * ((m : ℤ) + 1) := by
    intro m
    rw [triangularSeq_apply]
    have heven : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(k : ℤ) * ((m : ℤ) + 1), ?_⟩
        push_cast [hk]
        ring
      · refine ⟨(m : ℤ) * ((k : ℤ) + 1), ?_⟩
        push_cast [hk]
        ring
    exact Int.mul_ediv_cancel' heven
  have h2 : 2 * triangularSeq (n + 3) =
      2 * (3 * triangularSeq (n + 2) - 3 * triangularSeq (n + 1) + triangularSeq n) := by
    have h0 := hmul n
    have h1 := hmul (n + 1)
    have h2' := hmul (n + 2)
    have h3 := hmul (n + 3)
    push_cast at h0 h1 h2' h3
    linarith
  omega

/-- The triangular-number sequence solves the canonical order-3 `LinearRecurrence ℤ` whose
characteristic polynomial is $(x - 1)^3$. -/
theorem triangularSeq_orderThree_charPoly :
    let E : LinearRecurrence ℤ := ⟨3, ![1, -3, 3]⟩
    E.IsSolution triangularSeq ∧ E.charPoly = (Polynomial.X - 1) ^ 3 := by
  dsimp only
  constructor
  · intro n
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
    have h := isSolution_orderThree_triangularSeq n
    linarith
  · rw [LinearRecurrence.charPoly, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_neg, map_ofNat, one_mul, pow_zero,
      mul_one, pow_one]
    ring

/-- The triangular-number sequence $T$ satisfies the order-3 recurrence with characteristic
polynomial $(x - 1)^3$ and is binomid, yet is neither divisible nor binomid at level 2. -/
theorem triangularSeq_openQuestion_two :
    (∀ n : ℕ, triangularSeq (n + 3) =
      3 * triangularSeq (n + 2) - 3 * triangularSeq (n + 1) + triangularSeq n) ∧
      IsBinomid triangularSeq ∧
      ¬ IsDivisible triangularSeq ∧
      ¬ IsBinomidAtLevel triangularSeq 2 := by
  refine ⟨isSolution_orderThree_triangularSeq, isBinomid_triangularSeq, ?_,
    not_isBinomidAtLevel_two_triangularSeq⟩
  have heq : triangularSeq = fun n : ℕ ↦ (n * (n + 1) / 2 : ℤ) := funext triangularSeq_def
  rw [heq]
  exact not_isDivisible_triangularSeq

end Papers.arxiv_2302_02243
