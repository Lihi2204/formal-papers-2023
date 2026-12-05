module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2307_05866.LucasVajda

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Riccati Maclaurin Series, Eulerian Gamma-Expansion, and Tau-Function Recurrences

Formalization of Sections 8 and 9 of Andrei K. Svinin, *Somos-4 equation and related equations*
(`arXiv:2307.05866`, `main.tex`, lines 866–935):
1. **Triangle $e_{n, j}$ (OEIS A101280) and $\gamma$-expansion**: `eulerianGammaCoeff`, recurrence
   API, positivity/vanishing bounds, rows $n = 1, \dots, 5$, line-891 typo counterexample, and the
   polynomial $\gamma$-expansion identity for `Polynomial.hirzebruchEulerianPoly`.
2. **Formal and analytic Riccati Maclaurin series**: `eulerianGammaPoly`, `riccatiAPowerSeries`,
   `riccatiBPowerSeries`, formal Riccati ODEs, explicit coefficients (`\label{666432}`), and the
   analytic `iteratedDeriv` bridge at $0$.
3. **Maclaurin coefficients $\tau_{n, r}$ and Section 9 Conjecture**: `tauMaclaurinCoeff`,
   `iteratedDeriv` identification for $\tau_n(x) = (T_n - T_{n - 1} B(x)) e^{n x}$ at $0$, order-4
   and order-6 recurrences, unconditional annihilation by $(X^2 - P X + Q)^{r + 1}$ over any
   commutative ring $R$ with `IsUnit Q`, and real-analytic witnesses at $(3, 2, 3, 4)$.

## Main declarations

* `Papers.arxiv_2307_05866.eulerianGammaCoeff`,
  `Papers.arxiv_2307_05866.eulerianGammaCoeff_succ_zero`, `_succ_succ`, `_eq_zero_of_lt`,
  `_pos`, `_rows_one_to_five`, `Papers.arxiv_2307_05866.eulerianGammaCoeff_three_one_printed_ne`,
  `Papers.arxiv_2307_05866.hirzebruchEulerianPoly_eq_sum_eulerianGammaCoeff`,
  `Papers.arxiv_2307_05866.sum_eulerianNumber_mul_X_pow_eq_gamma`.
* `Papers.arxiv_2307_05866.eulerianGammaPoly`, `Papers.arxiv_2307_05866.riccatiAPowerSeries`,
  `Papers.arxiv_2307_05866.coeff_riccatiAPowerSeries_one_to_five`,
  `Papers.arxiv_2307_05866.eulerianGammaPoly_succ_eq_sum`,
  `Papers.arxiv_2307_05866.derivative_riccatiAPowerSeries`,
  `Papers.arxiv_2307_05866.riccatiBPowerSeries`,
  `Papers.arxiv_2307_05866.riccatiBPowerSeries_eq_rescale`,
  `Papers.arxiv_2307_05866.derivative_riccatiBPowerSeries`,
  `Papers.arxiv_2307_05866.coeff_one_riccatiBPowerSeries`–
  `Papers.arxiv_2307_05866.coeff_five_riccatiBPowerSeries`.
* `Papers.arxiv_2307_05866.contDiffAt_infty_of_hasDerivAt_riccati`,
  `Papers.arxiv_2307_05866.iteratedDeriv_riccati_eq_factorial_mul_coeff`,
  `Papers.arxiv_2307_05866.iteratedDeriv_riccati_eq_of_hasDerivAt`,
  `Papers.arxiv_2307_05866.iteratedDeriv_zero_riccati`–
  `Papers.arxiv_2307_05866.iteratedDeriv_five_riccati`.
* `Papers.arxiv_2307_05866.tauMaclaurinCoeff`,
  `Papers.arxiv_2307_05866.tauMaclaurinCoeff_one_of_eq`, `_two_riccati`,
  `Papers.arxiv_2307_05866.iteratedDeriv_volterraTau_zero`, `_riccati_zero`,
  `Papers.arxiv_2307_05866.charPoly`, `Papers.arxiv_2307_05866.shiftApply`,
  `Papers.arxiv_2307_05866.shiftApply_mul`, `_mul_intCast`, `_pow_succ_mul_intCast_eq_zero`,
  `_charPoly_linearSeqT`, `Papers.arxiv_2307_05866.shiftApply_charPoly_pow_tauMaclaurinCoeff`,
  `Papers.arxiv_2307_05866.tauMaclaurinCoeff_charPoly_pow_annihilates`,
  `Papers.arxiv_2307_05866.tauMaclaurinCoeff_order_four`,
  `Papers.arxiv_2307_05866.tauMaclaurinCoeff_order_six`.
* `Papers.arxiv_2307_05866.witnessB`, `Papers.arxiv_2307_05866.witnessB_hasDerivAt`,
  `Papers.arxiv_2307_05866.witnessB_iteratedDeriv_zero_to_two`, `Papers.arxiv_2307_05866.witnessT`,
  `Papers.arxiv_2307_05866.witnessTau_iteratedDeriv`,
  `Papers.arxiv_2307_05866.witnessTau_recurrence_one_two_three`,
  `Papers.arxiv_2307_05866.witnessTau_exponent_sharp`.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 8 (`\label{99999}`, lines 866–905): `\label{666432}` (`riccatiBPowerSeries`,
    `coeff_*_riccatiBPowerSeries`, `iteratedDeriv_riccati_eq_*`, `iteratedDeriv_*_riccati`),
    lines 877–888 (`eulerianGammaPoly`, `riccatiAPowerSeries`, `riccatiBPowerSeries_eq_rescale`,
    `derivative_riccati*`), lines 889–905 (`eulerianGammaCoeff*`,
    `hirzebruchEulerianPoly_eq_sum_eulerianGammaCoeff`, `sum_eulerianNumber_mul_X_pow_eq_gamma`).
  * Section 9 (`\label{10000000}`, lines 908–935): line 914 (`tauMaclaurinCoeff*`,
    `iteratedDeriv_volterraTau_*`), lines 916–924 (`tauMaclaurinCoeff_order_four`, `_six`),
    Conjecture (lines 926–935: `charPoly`, `shiftApply`,
    `shiftApply_charPoly_pow_tauMaclaurinCoeff`, `tauMaclaurinCoeff_charPoly_pow_annihilates`).
-/

@[expose] public section

open scoped Polynomial PowerSeries Topology ContDiff

namespace Papers.arxiv_2307_05866

/-! ### Triangle $e_{n, j}$ (OEIS A101280) and $\gamma$-expansion -/

section GammaTriangle

/-- Number triangle $e_{n, j}$ (OEIS A101280): $e_{0, j} = 0$, $e_{1, 0} = 1$,
$e_{1, j + 1} = 0$, and for $n \ge 2$, $e_{n, 0} = e_{n - 1, 0}$ and
$e_{n, j} = (j + 1) e_{n - 1, j} + (2 n - 4 j) e_{n - 1, j - 1}$. -/
def eulerianGammaCoeff : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | n + 2, 0 => eulerianGammaCoeff (n + 1) 0
  | n + 2, j + 1 => (j + 2) * eulerianGammaCoeff (n + 1) (j + 1) +
      (2 * (n + 2) - 4 * (j + 1)) * eulerianGammaCoeff (n + 1) j

@[simp, grind =] theorem eulerianGammaCoeff_zero_left (j : ℕ) : eulerianGammaCoeff 0 j = 0 := rfl
@[simp, grind =] theorem eulerianGammaCoeff_one_zero : eulerianGammaCoeff 1 0 = 1 := rfl
@[simp, grind =] theorem eulerianGammaCoeff_one_succ (j : ℕ) :
    eulerianGammaCoeff 1 (j + 1) = 0 := rfl

/-- Left-boundary recurrence $e_{n + 1, 0} = e_{n, 0}$ for all $n \ge 1$. -/
theorem eulerianGammaCoeff_succ_zero {n : ℕ} (hn : 1 ≤ n) :
    eulerianGammaCoeff (n + 1) 0 = eulerianGammaCoeff n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

@[simp, grind =]
theorem eulerianGammaCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) : eulerianGammaCoeff n 0 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [eulerianGammaCoeff_succ_zero hk, ih]

/-- Repaired interior recurrence for $e_{n + 1, j + 1}$ when $n \ge 1$. -/
theorem eulerianGammaCoeff_succ_succ {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    eulerianGammaCoeff (n + 1) (j + 1) = (j + 2) * eulerianGammaCoeff n (j + 1) +
      (2 * (n + 1) - 4 * (j + 1)) * eulerianGammaCoeff n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Every entry $e_{n, j}$ with $j > \lfloor (n - 1) / 2 \rfloor$ is zero. -/
theorem eulerianGammaCoeff_eq_zero_of_lt {n j : ℕ} (hj : (n - 1) / 2 < j) :
    eulerianGammaCoeff n j = 0 := by
  induction n generalizing j with
  | zero => exact eulerianGammaCoeff_zero_left j
  | succ n ih =>
    rcases n with _ | m
    · cases j with | zero => omega | succ k => exact eulerianGammaCoeff_one_succ k
    · cases j with | zero => omega | succ k =>
      rw [eulerianGammaCoeff_succ_succ (Nat.succ_pos m), ih (by omega),
        show 2 * (m + 1 + 1) - 4 * (k + 1) = 0 by omega]; simp

/-- Every entry $e_{n, j}$ with $n \ge 1$ and $j \le \lfloor (n - 1) / 2 \rfloor$ is positive. -/
theorem eulerianGammaCoeff_pos {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ (n - 1) / 2) :
    0 < eulerianGammaCoeff n j := by
  induction n, hn using Nat.le_induction generalizing j with
  | base => rw [show j = 0 by omega, eulerianGammaCoeff_one_zero]; exact Nat.one_pos
  | succ k hk ih =>
    cases j with
    | zero => rw [eulerianGammaCoeff_zero_right (Nat.le_succ_of_le hk)]; exact Nat.one_pos
    | succ m =>
      rw [eulerianGammaCoeff_succ_succ hk]
      exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (ih (by omega)))

/-- Explicit entries of `Somos.eulerianGammaCoeff` for rows $n = 1, \dots, 5$. -/
theorem eulerianGammaCoeff_rows_one_to_five :
    eulerianGammaCoeff 1 0 = 1 ∧ eulerianGammaCoeff 2 0 = 1 ∧ eulerianGammaCoeff 2 1 = 0 ∧
      eulerianGammaCoeff 3 0 = 1 ∧ eulerianGammaCoeff 3 1 = 2 ∧ eulerianGammaCoeff 4 0 = 1 ∧
      eulerianGammaCoeff 4 1 = 8 ∧ eulerianGammaCoeff 4 2 = 0 ∧ eulerianGammaCoeff 5 0 = 1 ∧
      eulerianGammaCoeff 5 1 = 22 ∧ eulerianGammaCoeff 5 2 = 16 := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, ?_, ?_, rfl, ?_, ?_⟩ <;> decide

/-- Counterexample showing that replacing $e_{2, 1}$ by $e_{2, 0}$ at $(n, j) = (3, 1)$ gives
$2 e_{2, 0} + 2 e_{2, 0} = 4 \neq 2 = e_{3, 1}$ and $(1 + X)^2 + 4 X \neq A_3(X)$. -/
theorem eulerianGammaCoeff_three_one_printed_ne :
    (1 + 1) * eulerianGammaCoeff 2 0 + (2 * 3 - 4 * 1) * eulerianGammaCoeff 2 0 ≠
        eulerianGammaCoeff 3 1 ∧ (1 + Polynomial.X : ℤ[X]) ^ 2 + Polynomial.C 4 * Polynomial.X ≠
        Polynomial.hirzebruchEulerianPoly ℤ 3 := by
  refine ⟨by decide, fun h ↦ ?_⟩
  have hc := congr_arg (fun p : ℤ[X] ↦ p.coeff 1) h
  rw [Polynomial.hirzebruchEulerianPoly_three] at hc; simp [add_sq, Polynomial.coeff_one] at hc

private lemma X_mul_derivative_X_pow {R : Type*} [CommRing R] (j : ℕ) :
    Polynomial.X * Polynomial.derivative (Polynomial.X ^ j : R[X]) =
      Polynomial.C (j : R) * Polynomial.X ^ j := by
  cases j with
  | zero => simp
  | succ k => rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, Nat.add_sub_cancel]; ring

private lemma gammaBasis_hirzebruch_step {R : Type*} [CommRing R] {n j : ℕ}
    (hn : 1 ≤ n) (hj : 2 * j ≤ n - 1) :
    (1 + Polynomial.C (n : R) * Polynomial.X) *
          (Polynomial.X ^ j * (1 + Polynomial.X) ^ (n - 1 - 2 * j)) +
        Polynomial.X * (1 - Polynomial.X) *
          Polynomial.derivative (Polynomial.X ^ j * (1 + Polynomial.X) ^ (n - 1 - 2 * j)) =
      Polynomial.C ((j + 1 : ℕ) : R) * (Polynomial.X ^ j * (1 + Polynomial.X) ^ (n - 2 * j)) +
        Polynomial.C ((2 * (n + 1) - 4 * (j + 1) : ℕ) : R) *
          (Polynomial.X ^ (j + 1) * (1 + Polynomial.X) ^ (n - 2 * (j + 1))) := by
  set m : ℕ := n - 1 - 2 * j
  have hn_eq : n = m + 2 * j + 1 := by omega
  have h1 : (Polynomial.X * (1 - Polynomial.X) : R[X]) * Polynomial.derivative (Polynomial.X ^ j) =
      (1 - Polynomial.X) * (Polynomial.C (j : R) * Polynomial.X ^ j) := by
    rw [← X_mul_derivative_X_pow]; ring
  rw [show n - 2 * j = m + 1 by omega, show (Polynomial.X * (1 - Polynomial.X) : R[X]) *
      Polynomial.derivative (Polynomial.X ^ j * (1 + Polynomial.X : R[X]) ^ m) =
      (1 - Polynomial.X) * (Polynomial.C (j : R) * Polynomial.X ^ j) * (1 + Polynomial.X) ^ m +
        Polynomial.X * (1 - Polynomial.X) * Polynomial.X ^ j *
          Polynomial.derivative ((1 + Polynomial.X : R[X]) ^ m) by
    rw [Polynomial.derivative_mul, mul_add, ← mul_assoc, h1]; ring]
  rcases m with _ | k
  · rw [show 2 * (n + 1) - 4 * (j + 1) = 0 by omega, Nat.cast_zero, map_zero, zero_mul, add_zero,
      zero_add, pow_zero, pow_one, Polynomial.derivative_one, mul_zero, add_zero, hn_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, map_add,
      map_mul, map_one, map_ofNat, map_zero]; ring
  · rw [show 2 * (n + 1) - 4 * (j + 1) = 2 * (k + 1) by omega, show n - 2 * (j + 1) = k by omega,
      show Polynomial.derivative ((1 + Polynomial.X : R[X]) ^ (k + 1)) =
        Polynomial.C ((k + 1 : ℕ) : R) * (1 + Polynomial.X : R[X]) ^ k by
        rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
          Polynomial.derivative_X, zero_add, mul_one, Nat.add_sub_cancel, Polynomial.C_eq_natCast],
      hn_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul,
      map_one, map_ofNat]; ring

/-- Polynomial $\gamma$-expansion identity for the Hirzebruch--Eulerian polynomial over any
commutative ring $R$ and $n \ge 1$:
`hirzebruchEulerianPoly R n =`
`∑ j ≤ (n - 1) / 2, C (e_{n, j} : R) * X ^ j * (1 + X) ^ (n - 1 - 2 * j)`. -/
theorem hirzebruchEulerianPoly_eq_sum_eulerianGammaCoeff (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.hirzebruchEulerianPoly R n = ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
      Polynomial.C (eulerianGammaCoeff n j : R) *
        (Polynomial.X ^ j * (1 + Polynomial.X) ^ (n - 1 - 2 * j)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Polynomial.hirzebruchEulerianPoly_one]; simp
  | succ k hk ih =>
    let b : ℕ → ℕ → R[X] := fun m j ↦ Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - 1 - 2 * j)
    rw [Polynomial.hirzebruchEulerianPoly_succ R hk, ih, Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hstep :
        (∑ j ∈ Finset.range ((k - 1) / 2 + 1),
            ((1 + Polynomial.C (k : R) * Polynomial.X) *
                (Polynomial.C (eulerianGammaCoeff k j : R) * b k j) +
              Polynomial.X * (1 - Polynomial.X) *
                (Polynomial.C (eulerianGammaCoeff k j : R) * Polynomial.derivative (b k j)))) =
          (∑ j ∈ Finset.range ((k - 1) / 2 + 1),
              Polynomial.C (((j + 1) * eulerianGammaCoeff k j : ℕ) : R) * b (k + 1) j) +
            ∑ j ∈ Finset.range ((k - 1) / 2 + 1),
              Polynomial.C (((2 * (k + 1) - 4 * (j + 1)) * eulerianGammaCoeff k j : ℕ) : R) *
                b (k + 1) (j + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmul := congr_arg (Polynomial.C (eulerianGammaCoeff k j : R) * ·)
        (gammaBasis_hirzebruch_step (R := R) hk
          (show 2 * j ≤ k - 1 by have := Finset.mem_range.mp hj; omega))
      simp only [b, Nat.add_sub_cancel]; simp only [Nat.cast_mul, map_mul] at hmul ⊢
      linear_combination hmul
    have hS1 : (∑ j ∈ Finset.range ((k - 1) / 2 + 1),
          Polynomial.C (((j + 1) * eulerianGammaCoeff k j : ℕ) : R) * b (k + 1) j) =
        ∑ j ∈ Finset.range (k / 2 + 1),
          Polynomial.C (((j + 1) * eulerianGammaCoeff k j : ℕ) : R) * b (k + 1) j :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ by
        rw [eulerianGammaCoeff_eq_zero_of_lt (by have := Finset.mem_range.not.mp hjnot; omega),
          mul_zero, Nat.cast_zero, map_zero, zero_mul]
    have hS2 : (∑ j ∈ Finset.range ((k - 1) / 2 + 1), Polynomial.C
          (((2 * (k + 1) - 4 * (j + 1)) * eulerianGammaCoeff k j : ℕ) : R) * b (k + 1) (j + 1)) =
        ∑ j ∈ Finset.range (k / 2), Polynomial.C
          (((2 * (k + 1) - 4 * (j + 1)) * eulerianGammaCoeff k j : ℕ) : R) * b (k + 1) (j + 1) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, rfl⟩
      · rw [show (k - 1) / 2 + 1 = m by omega, show k / 2 = m by omega]
      · rw [show (2 * m + 1 - 1) / 2 + 1 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
          Finset.sum_range_succ, show 2 * (2 * m + 1 + 1) - 4 * (m + 1) = 0 by omega]; simp
    change _ = ∑ j ∈ Finset.range ((k + 1 - 1) / 2 + 1),
      Polynomial.C (eulerianGammaCoeff (k + 1) j : R) * b (k + 1) j
    rw [hstep, hS1, hS2, Nat.add_sub_cancel, Finset.sum_range_succ',
      Finset.sum_range_succ' _ (k / 2)]
    simp only [Nat.zero_add, Nat.one_mul, eulerianGammaCoeff_succ_zero hk]
    rw [add_right_comm]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eulerianGammaCoeff_succ_succ hk j]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul,
      map_one, map_ofNat]; ring

/-- Explicit Eulerian-number polynomial $\gamma$-expansion over any commutative ring $R$
for $n \ge 1$:
`∑ j < n, C (E(n, j) : R) * X ^ j =`
`∑ j ≤ (n - 1) / 2, C (e_{n, j} : R) * X ^ j * (1 + X) ^ (n - 1 - 2 * j)`. -/
theorem sum_eulerianNumber_mul_X_pow_eq_gamma (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, Polynomial.C (n.eulerianNumber j : R) * Polynomial.X ^ j =
      ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        Polynomial.C (eulerianGammaCoeff n j : R) * Polynomial.X ^ j *
          (1 + Polynomial.X) ^ (n - 1 - 2 * j) := by
  rw [← Polynomial.hirzebruchEulerianPoly_def,
    hirzebruchEulerianPoly_eq_sum_eulerianGammaCoeff R hn]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end GammaTriangle

/-! ### Row polynomials $P_n(q)$ and formal Riccati series for $A(z)$ and $B(x)$ -/

section FormalRiccati

/-- Row generating polynomial $P_n(q) = \sum_{j = 0}^{\lfloor (n - 1) / 2 \rfloor} e_{n, j} q^j$. -/
noncomputable def eulerianGammaPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range ((n - 1) / 2 + 1), Polynomial.C (eulerianGammaCoeff n j : R) * Polynomial.X ^ j

/-- Definitional sum expansion of `Somos.eulerianGammaPoly`. -/
theorem eulerianGammaPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    eulerianGammaPoly R n = ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
      Polynomial.C (eulerianGammaCoeff n j : R) * Polynomial.X ^ j := rfl

@[simp, grind =]
theorem coeff_eulerianGammaPoly (R : Type*) [Semiring R] (n j : ℕ) :
    (eulerianGammaPoly R n).coeff j = (eulerianGammaCoeff n j : R) := by
  rw [eulerianGammaPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [eulerianGammaCoeff_eq_zero_of_lt (by have := Finset.mem_range.not.mp hj; omega),
      Nat.cast_zero]

@[simp, grind =] theorem eulerianGammaPoly_zero (R : Type*) [Semiring R] :
    eulerianGammaPoly R 0 = 0 := by ext j; simp
@[simp, grind =] theorem eulerianGammaPoly_one (R : Type*) [Semiring R] :
    eulerianGammaPoly R 1 = 1 := by rw [eulerianGammaPoly_def]; simp

/-- Value `eulerianGammaPoly R 2 = 1`. -/
theorem eulerianGammaPoly_two (R : Type*) [Semiring R] : eulerianGammaPoly R 2 = 1 := by
  rw [eulerianGammaPoly_def]; simp

/-- Value `eulerianGammaPoly R 3 = 1 + 2 * X`. -/
theorem eulerianGammaPoly_three (R : Type*) [Semiring R] :
    eulerianGammaPoly R 3 = 1 + 2 * Polynomial.X := by
  rw [eulerianGammaPoly_def, show (3 - 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ,
    Finset.sum_range_one, eulerianGammaCoeff_rows_one_to_five.2.2.2.1,
    eulerianGammaCoeff_rows_one_to_five.2.2.2.2.1]; simp [Polynomial.C_ofNat]

/-- Value `eulerianGammaPoly R 4 = 1 + 8 * X`. -/
theorem eulerianGammaPoly_four (R : Type*) [Semiring R] :
    eulerianGammaPoly R 4 = 1 + 8 * Polynomial.X := by
  rw [eulerianGammaPoly_def, show (4 - 1) / 2 + 1 = 2 by rfl, Finset.sum_range_succ,
    Finset.sum_range_one, eulerianGammaCoeff_rows_one_to_five.2.2.2.2.2.1,
    eulerianGammaCoeff_rows_one_to_five.2.2.2.2.2.2.1]; simp [Polynomial.C_ofNat]

/-- Value `eulerianGammaPoly R 5 = 1 + 22 * X + 16 * X ^ 2`. -/
theorem eulerianGammaPoly_five (R : Type*) [Semiring R] :
    eulerianGammaPoly R 5 = 1 + 22 * Polynomial.X + 16 * Polynomial.X ^ 2 := by
  have h := eulerianGammaCoeff_rows_one_to_five
  rw [eulerianGammaPoly_def, show (5 - 1) / 2 + 1 = 3 by rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2]; simp [Polynomial.C_ofNat]

/-- Ring homomorphisms preserve `Somos.eulerianGammaPoly`. -/
theorem map_eulerianGammaPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (eulerianGammaPoly R n).map f = eulerianGammaPoly S n := by ext j; simp

private lemma hirzebruchEulerianPoly_eval_eq_mul_eulerianGammaPoly {R : Type*} [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) {x q : R} (hx : x = (1 + x) ^ 2 * q) :
    (Polynomial.hirzebruchEulerianPoly R n).eval x =
      (1 + x) ^ (n - 1) * (eulerianGammaPoly R n).eval q := by
  rw [congr_arg (Polynomial.eval x) (hirzebruchEulerianPoly_eq_sum_eulerianGammaCoeff R hn),
    Polynomial.eval_finsetSum, eulerianGammaPoly_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : 2 * j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  rw [show x ^ j = ((1 + x) ^ 2 * q) ^ j from congr_arg (· ^ j) hx, mul_pow, ← pow_mul,
    show (eulerianGammaCoeff n j : R) * (((1 + x) ^ (2 * j) * q ^ j) *
        (1 + x) ^ (n - 1 - 2 * j)) =
      (1 + x) ^ (2 * j + (n - 1 - 2 * j)) * ((eulerianGammaCoeff n j : R) * q ^ j) by
      rw [pow_add]; ring,
    show 2 * j + (n - 1 - 2 * j) = n - 1 by omega]

/-- Formal exponential generating power series $A(z) = \sum_{n \ge 1} P_n(q) z^n / n!$. -/
noncomputable def riccatiAPowerSeries {R : Type*} [Field R] (q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (eulerianGammaPoly R n).eval q / (n.factorial : R)

/-- Definitional formula for `Somos.riccatiAPowerSeries`. -/
theorem riccatiAPowerSeries_def {R : Type*} [Field R] (q : R) :
    riccatiAPowerSeries q = PowerSeries.mk fun n ↦
      if n = 0 then 0 else (eulerianGammaPoly R n).eval q / (n.factorial : R) := rfl

@[simp, grind =] theorem coeff_riccatiAPowerSeries {R : Type*} [Field R]
    (q : R) (n : ℕ) : PowerSeries.coeff n (riccatiAPowerSeries q) =
      if n = 0 then 0 else (eulerianGammaPoly R n).eval q / (n.factorial : R) :=
  PowerSeries.coeff_mk _ _

@[simp, grind =] theorem constantCoeff_riccatiAPowerSeries {R : Type*} [Field R]
    (q : R) : PowerSeries.constantCoeff (riccatiAPowerSeries q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_riccatiAPowerSeries, ite_eq_left rfl]

/-- Explicit coefficients of orders $1, \dots, 5$ in `Somos.riccatiAPowerSeries q`. -/
theorem coeff_riccatiAPowerSeries_one_to_five {R : Type*} [Field R] [CharZero R] (q : R) :
    PowerSeries.coeff 1 (riccatiAPowerSeries q) = 1 ∧
      PowerSeries.coeff 2 (riccatiAPowerSeries q) = 1 / 2 ∧
      PowerSeries.coeff 3 (riccatiAPowerSeries q) = (1 + 2 * q) / 6 ∧
      PowerSeries.coeff 4 (riccatiAPowerSeries q) = (1 + 8 * q) / 24 ∧
      PowerSeries.coeff 5 (riccatiAPowerSeries q) = (1 + 22 * q + 16 * q ^ 2) / 120 := by
  refine ⟨by simp [eulerianGammaPoly_one], by simp [eulerianGammaPoly_two], ?_, ?_, ?_⟩
  · rw [coeff_riccatiAPowerSeries, ite_eq_right (by omega), eulerianGammaPoly_three]
    norm_num [Nat.factorial]
  · rw [coeff_riccatiAPowerSeries, ite_eq_right (by omega), eulerianGammaPoly_four]
    norm_num [Nat.factorial]
  · rw [coeff_riccatiAPowerSeries, ite_eq_right (by omega), eulerianGammaPoly_five]
    norm_num [Nat.factorial]

private lemma derivative_C_mul_powerSeries {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.C c * f) = PowerSeries.C c * PowerSeries.derivative f := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]; ring

private lemma derivative_mul_powerSeries {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.derivative (f * g) = f * PowerSeries.derivative g + g * PowerSeries.derivative f :=
  PowerSeries.derivative.leibniz f g

private lemma derivative_rescale_powerSeries {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.rescale c f) =
      PowerSeries.C c * PowerSeries.rescale c (PowerSeries.derivative f) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']; ring

private lemma rescale_C_powerSeries {R : Type*} [CommRing R] (c a : R) :
    PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by ext n; cases n <;> simp

private lemma rescale_injective_of_isUnit {R : Type*} [CommRing R] {c : R} (hc : IsUnit c) :
    Function.Injective (PowerSeries.rescale c : R⟦X⟧ → R⟦X⟧) := fun f g hfg ↦ by
  ext n; exact (hc.pow n).mul_left_cancel
    (by simpa [PowerSeries.coeff_rescale] using congr_arg (PowerSeries.coeff n) hfg)

private lemma coe_poly_eq_eval₂_rat (p : ℚ[X]) :
    (p : ℚ⟦X⟧) = p.eval₂ (algebraMap ℚ ℚ⟦X⟧) PowerSeries.X := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.coe_add, Polynomial.eval₂_add, ihp, ihq]
  | monomial k a =>
    ext r; rw [Polynomial.coe_monomial, Polynomial.eval₂_monomial,
      show algebraMap ℚ ℚ⟦X⟧ a = PowerSeries.C a from rfl, PowerSeries.coeff_monomial,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp_all

private lemma poly_eval₂_q₀_injective :
    let q₀ : ℚ⟦X⟧ := PowerSeries.X * (PowerSeries.invOfUnit (1 + PowerSeries.X) 1) ^ 2
    Function.Injective (fun p : ℚ[X] ↦ p.eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀) := by
  intro q₀ p₁ p₂ hp; rw [← sub_eq_zero]; by_contra hne
  have hex : ∃ k : ℕ, (p₁ - p₂).coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by ext k; simpa using hall k)
  classical
  let d : ℕ := Nat.find hex
  have hd : (p₁ - p₂).coeff d ≠ 0 := Nat.find_spec hex
  have hle : d ≤ (p₁ - p₂).natDegree := by
    by_contra hgt; exact hd (Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hgt))
  have hcoeff := congr_arg (PowerSeries.coeff d) (show (p₁ - p₂).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ = 0
    by dsimp only at hp; rw [Polynomial.eval₂_sub, hp, sub_self])
  rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_eq_single d] at hcoeff
  · rw [show q₀ ^ d = PowerSeries.X ^ d * (PowerSeries.invOfUnit (1 + PowerSeries.X) 1) ^ (2 * d)
        by simp only [q₀, mul_pow, ← pow_mul, mul_comm 2 d],
      show algebraMap ℚ ℚ⟦X⟧ ((p₁ - p₂).coeff d) = PowerSeries.C ((p₁ - p₂).coeff d) from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hcoeff
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_pow, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, one_pow,
      mul_one] at hcoeff
    exact hd hcoeff
  · intro k _ hkd; rcases lt_or_gt_of_ne hkd with hk | hk
    · rw [not_not.mp (Nat.find_min hex hk), map_zero, zero_mul, map_zero]
    · rw [show q₀ ^ k = PowerSeries.X ^ k * (PowerSeries.invOfUnit (1 + PowerSeries.X) 1) ^ (2 * k)
          by simp only [q₀, mul_pow, ← pow_mul, mul_comm 2 k],
        show algebraMap ℚ ℚ⟦X⟧ ((p₁ - p₂).coeff k) = PowerSeries.C ((p₁ - p₂).coeff k) from rfl,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (Nat.not_le_of_gt hk), mul_zero]
  · intro hdnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hdnot

private lemma Ico_one_eq_map_range (n : ℕ) :
    Finset.Ico 1 n = (Finset.range (n - 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩

private lemma inv_factorial_mul_choose {R : Type*} [Field R] [CharZero R] {k n : ℕ} (hkn : k ≤ n) :
    ((k.factorial : R))⁻¹ * (((n - k).factorial : R))⁻¹ * (n.factorial : R) =
      (n.choose k : R) := by
  have h1 : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((n - k).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : (n.choose k : R) * (k.factorial : R) * ((n - k).factorial : R) =
      (n.factorial : R) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  field_simp; rw [← hch]; ring

private lemma eulerian_gf_product_identity :
    let x : ℚ⟦X⟧ := PowerSeries.X
    let E : (ℚ⟦X⟧)⟦X⟧ :=
      PowerSeries.mk fun k ↦ (1 - x) ^ k * PowerSeries.C (1 / (k.factorial : ℚ))
    let G : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun m ↦
      if m = 0 then 0
      else (Polynomial.hirzebruchEulerianPoly ℚ m : ℚ⟦X⟧) * PowerSeries.C (1 / (m.factorial : ℚ))
    (1 - PowerSeries.C x * E) * (1 + PowerSeries.C x * G) = PowerSeries.C (1 - x) := by
  intro x E G; apply PowerSeries.ext; intro m; rcases m with _ | m
  · simp [E, G]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (1 - PowerSeries.C x * E) *
          PowerSeries.coeff j (1 + PowerSeries.C x * G)),
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m)]
    have hterm1 : ∀ k : ℕ, PowerSeries.coeff k (1 - PowerSeries.C x * E) =
        if k = 0 then 1 - x else -x * (1 - x) ^ k * PowerSeries.C (1 / (k.factorial : ℚ)) := by
      intro k; rcases k with _ | k
      · simp [E]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, map_sub, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, E]; ring
    have hterm2 : ∀ k : ℕ, PowerSeries.coeff k (1 + PowerSeries.C x * G) =
        ((1 - x) ^ (k + 1) * PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ k) *
          PowerSeries.C (1 / (k.factorial : ℚ)) := by
      intro k; rcases k with _ | k
      · simp only [pow_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one,
          map_one, mul_one, map_add, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mk, G]
        rw [mul_comm (1 - x), show (PowerSeries.mk fun _ : ℕ ↦ (1 : ℚ) : ℚ⟦X⟧) =
          PowerSeries.mk 1 from rfl, PowerSeries.mk_one_mul_one_sub_eq_one ℚ]; ring
      · rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero k),
          ← mul_assoc, PowerSeries.one_sub_X_pow_mul_sum_pow ℚ (Nat.succ_pos k)]
    simp_rw [hterm1, hterm2]; rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.sub_zero, Nat.succ_ne_zero]
    let S_bin : ℚ⟦X⟧ := ∑ k ∈ Finset.range (m + 1), PowerSeries.mk fun r : ℕ ↦
      (((m + 1).choose (k + 1) : ℕ) : ℚ) * (r : ℚ) ^ (m + 1 - (k + 1))
    have hbin : PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) + S_bin =
        PowerSeries.mk fun r : ℕ ↦ ((r + 1 : ℕ) : ℚ) ^ (m + 1) := by
      ext r; simp only [S_bin, map_add, map_sum, PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one]
      have hadd := add_pow (1 : ℚ) (r : ℚ) (m + 1); rw [Finset.sum_range_succ'] at hadd
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_pow, mul_one,
        one_mul] at hadd
      rw [add_comm (r : ℚ) 1, hadd, add_comm ((r : ℚ) ^ (m + 1))]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    have hvanish : (1 - x) * PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) + -x * S_bin = 0 := by
      rw [show (1 - x) * PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) + -x * S_bin =
        PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) -
          x * (PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) + S_bin) by ring, hbin, sub_eq_zero]
      apply PowerSeries.ext; intro r
      cases r with | zero => simp [x] | succ r => simp [x, PowerSeries.coeff_succ_X_mul]
    have htail : (∑ k ∈ Finset.range (m + 1),
          (-x * (1 - x) ^ (k + 1) * PowerSeries.C (1 / ((k + 1).factorial : ℚ))) *
            (((1 - x) ^ (m + 1 - (k + 1) + 1) *
                PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1 - (k + 1))) *
              PowerSeries.C (1 / ((m + 1 - (k + 1)).factorial : ℚ)))) =
        (1 - x) ^ (m + 2) * PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * (-x * S_bin) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpow : (1 - x) ^ (k + 1) * (1 - x) ^ (m + 1 - (k + 1) + 1) = (1 - x) ^ (m + 2) := by
        rw [← pow_add]; congr 1; have := Finset.mem_range.mp hk; omega
      have hch : (1 / ((k + 1).factorial : ℚ)) * (1 / ((m + 1 - (k + 1)).factorial : ℚ)) =
          (((m + 1).choose (k + 1) : ℕ) : ℚ) * (1 / ((m + 1).factorial : ℚ)) := by
        have h3 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [one_div, one_div, one_div, eq_mul_inv_iff_mul_eq₀ h3]
        exact inv_factorial_mul_choose (R := ℚ) (by have := Finset.mem_range.mp hk; omega)
      rw [show (-x * (1 - x) ^ (k + 1) * PowerSeries.C (1 / ((k + 1).factorial : ℚ))) *
            (((1 - x) ^ (m + 1 - (k + 1) + 1) *
                PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1 - (k + 1))) *
              PowerSeries.C (1 / ((m + 1 - (k + 1)).factorial : ℚ))) =
          ((1 - x) ^ (k + 1) * (1 - x) ^ (m + 1 - (k + 1) + 1)) *
            PowerSeries.C ((1 / ((k + 1).factorial : ℚ)) *
              (1 / ((m + 1 - (k + 1)).factorial : ℚ))) *
            (-x * PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1 - (k + 1))) by
          rw [map_mul]; ring, hpow, hch, map_mul,
        show (1 - x) ^ (m + 2) * (PowerSeries.C (((m + 1).choose (k + 1) : ℕ) : ℚ) *
              PowerSeries.C (1 / ((m + 1).factorial : ℚ))) *
            (-x * PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1 - (k + 1))) =
          (1 - x) ^ (m + 2) * PowerSeries.C (1 / ((m + 1).factorial : ℚ)) *
            (-x * (PowerSeries.C (((m + 1).choose (k + 1) : ℕ) : ℚ) *
              PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1 - (k + 1)))) by ring]
      congr 2; ext r; simp
    rw [htail, show m + 1 + 1 = m + 2 by rfl,
      show (1 - x) ^ (m + 2) * PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * (-x * S_bin) +
          (1 - x) * (((1 - x) ^ (m + 2) * PowerSeries.mk fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) *
            PowerSeries.C (1 / ((m + 1).factorial : ℚ))) =
        (1 - x) ^ (m + 2) * PowerSeries.C (1 / ((m + 1).factorial : ℚ)) *
          ((1 - x) * PowerSeries.mk (fun r : ℕ ↦ (r : ℚ) ^ (m + 1)) + -x * S_bin) by ring,
      hvanish, mul_zero]

private lemma eulerian_G_ode :
    let x : ℚ⟦X⟧ := PowerSeries.X
    let G : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun m ↦
      if m = 0 then 0
      else (Polynomial.hirzebruchEulerianPoly ℚ m : ℚ⟦X⟧) * PowerSeries.C (1 / (m.factorial : ℚ))
    PowerSeries.derivative G = 1 + PowerSeries.C (1 + x) * G + PowerSeries.C x * G ^ 2 := by
  intro x G
  let E : (ℚ⟦X⟧)⟦X⟧ :=
    PowerSeries.mk fun k ↦ (1 - x) ^ k * PowerSeries.C (1 / (k.factorial : ℚ))
  have hUV : (1 - PowerSeries.C x * E) * (1 + PowerSeries.C x * G) = PowerSeries.C (1 - x) :=
    eulerian_gf_product_identity
  have hE_deriv : PowerSeries.derivative E = PowerSeries.C (1 - x) * E := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ, show ((k : ℚ⟦X⟧) + 1) = PowerSeries.C ((k + 1 : ℕ) : ℚ) by
        simp, mul_assoc, mul_assoc ((1 - x) ^ k), ← map_mul]
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show 1 / ((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ) = 1 / (k.factorial : ℚ) by
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp]; ring
  have hprod := congr_arg PowerSeries.derivative hUV
  rw [PowerSeries.derivative_C, derivative_mul_powerSeries,
    show PowerSeries.derivative (1 - PowerSeries.C x * E) =
      PowerSeries.C (1 - x) * ((1 - PowerSeries.C x * E) - 1) by
      rw [map_sub, PowerSeries.derivative_one, zero_sub, derivative_C_mul_powerSeries, hE_deriv]
      ring,
    show PowerSeries.derivative (1 + PowerSeries.C x * G) =
      PowerSeries.C x * PowerSeries.derivative G by
      rw [map_add, PowerSeries.derivative_one, zero_add, derivative_C_mul_powerSeries]] at hprod
  have hU_eq : (1 - PowerSeries.C x * E) * (PowerSeries.C x * PowerSeries.derivative G) =
      (1 - PowerSeries.C x * E) *
        ((1 + PowerSeries.C x * G) * ((1 + PowerSeries.C x * G) - PowerSeries.C (1 - x))) := by
    calc (1 - PowerSeries.C x * E) * (PowerSeries.C x * PowerSeries.derivative G)
        = PowerSeries.C (1 - x) * ((1 + PowerSeries.C x * G) -
            (1 - PowerSeries.C x * E) * (1 + PowerSeries.C x * G)) := by linear_combination hprod
      _ = ((1 - PowerSeries.C x * E) * (1 + PowerSeries.C x * G)) *
            ((1 + PowerSeries.C x * G) - PowerSeries.C (1 - x)) := by rw [hUV]
      _ = _ := by ring
  have hU_ne : (1 - PowerSeries.C x * E) ≠ 0 := fun h0 ↦ by
    have hc := congr_arg PowerSeries.constantCoeff h0
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, E,
      PowerSeries.constantCoeff_mk, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      map_zero] at hc
    have hc1 := congr_arg (PowerSeries.coeff 1) hc; simp [x] at hc1
  have hcx_ne : (PowerSeries.C x : (ℚ⟦X⟧)⟦X⟧) ≠ 0 := fun h0 ↦ by
    have hc1 := congr_arg (PowerSeries.coeff 1) (congr_arg PowerSeries.constantCoeff h0)
    simp [x] at hc1
  exact mul_left_cancel₀ hcx_ne (by
    rw [mul_left_cancel₀ hU_ne hU_eq]; simp only [map_sub, map_add, map_one]; ring)

private lemma eulerianGammaPoly_gf_ode :
    let x : ℚ⟦X⟧ := PowerSeries.X
    let q₀ : ℚ⟦X⟧ := x * (PowerSeries.invOfUnit (1 + x) 1) ^ 2
    let A₀ : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0
      else (eulerianGammaPoly ℚ m).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
        PowerSeries.C (1 / (m.factorial : ℚ))
    PowerSeries.derivative A₀ = 1 + A₀ + PowerSeries.C q₀ * A₀ ^ 2 := by
  intro x q₀ A₀
  let G : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0
    else (Polynomial.hirzebruchEulerianPoly ℚ m : ℚ⟦X⟧) * PowerSeries.C (1 / (m.factorial : ℚ))
  let u : ℚ⟦X⟧ := 1 + x
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u, x])
  have hx_eq : x = u ^ 2 * q₀ := by
    rw [show x = x * (u * PowerSeries.invOfUnit u 1) ^ 2 by
      rw [PowerSeries.mul_invOfUnit u 1 (by simp [u, x]), one_pow, mul_one]]; simp only [q₀]; ring
  have hresc : PowerSeries.rescale u A₀ = PowerSeries.C u * G := by
    apply PowerSeries.ext; intro m; rcases m with _ | m
    · simp [A₀, G]
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (Nat.succ_ne_zero m),
        show (Polynomial.hirzebruchEulerianPoly ℚ (m + 1) : ℚ⟦X⟧) =
          (Polynomial.hirzebruchEulerianPoly ℚ⟦X⟧ (m + 1)).eval x by
          rw [coe_poly_eq_eval₂_rat, ← Polynomial.eval_map, Polynomial.map_hirzebruchEulerianPoly],
        hirzebruchEulerianPoly_eval_eq_mul_eulerianGammaPoly (R := ℚ⟦X⟧) (Nat.succ_pos m) hx_eq,
        show (eulerianGammaPoly ℚ (m + 1)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ =
          (eulerianGammaPoly ℚ⟦X⟧ (m + 1)).eval q₀ by
          rw [← Polynomial.eval_map, map_eulerianGammaPoly],
        show m + 1 - 1 = m by omega, show (1 + x) = u from rfl, pow_succ']; ring
  have h1 := congr_arg PowerSeries.derivative hresc
  rw [derivative_rescale_powerSeries, derivative_C_mul_powerSeries, eulerian_G_ode,
    show PowerSeries.C u * (1 + PowerSeries.C u * G + PowerSeries.C x * G ^ 2) =
      PowerSeries.C u * PowerSeries.rescale u (1 + A₀ + PowerSeries.C q₀ * A₀ ^ 2) by
      simp only [map_add, map_one, map_mul, rescale_C_powerSeries, map_pow, hresc, hx_eq]
      ring] at h1
  exact rescale_injective_of_isUnit hu_unit (mul_left_cancel₀ (fun h0 ↦
    hu_unit.ne_zero (by simpa using congr_arg PowerSeries.constantCoeff h0)) h1)

/-- Polynomial convolution recurrence for `Somos.eulerianGammaPoly` over `ℚ`:
$P_{n + 1}(X) = P_n(X) + X \sum_{k = 1}^{n - 1} \binom{n}{k} P_k(X) P_{n - k}(X)$ for $n \ge 1$. -/
theorem eulerianGammaPoly_succ_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    eulerianGammaPoly ℚ (n + 1) = eulerianGammaPoly ℚ n +
      Polynomial.X * ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℚ) • (eulerianGammaPoly ℚ k * eulerianGammaPoly ℚ (n - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let q₀ : ℚ⟦X⟧ := PowerSeries.X * (PowerSeries.invOfUnit (1 + PowerSeries.X) 1) ^ 2
  let A₀ : (ℚ⟦X⟧)⟦X⟧ := PowerSeries.mk fun k ↦ if k = 0 then 0
    else (eulerianGammaPoly ℚ k).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
      PowerSeries.C (1 / (k.factorial : ℚ))
  have hcoeff_n := congr_arg (PowerSeries.coeff (m + 1)) eulerianGammaPoly_gf_ode
  change PowerSeries.coeff (m + 1) (PowerSeries.derivative A₀) =
    PowerSeries.coeff (m + 1) (1 + A₀ + PowerSeries.C q₀ * A₀ ^ 2) at hcoeff_n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero _),
    map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
    PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_C_mul, sq,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i A₀ * PowerSeries.coeff j A₀)] at hcoeff_n
  have hmul_nf := congr_arg (· * PowerSeries.C ((m + 1).factorial : ℚ)) hcoeff_n
  have hnf : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hL : (eulerianGammaPoly ℚ (m + 2)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
      PowerSeries.C (1 / ((m + 2).factorial : ℚ)) * PowerSeries.C ((m + 2 : ℕ) : ℚ) *
      PowerSeries.C ((m + 1).factorial : ℚ) =
      (eulerianGammaPoly ℚ (m + 2)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ := by
    rw [mul_assoc _ (PowerSeries.C ((m + 2 : ℕ) : ℚ)) _, mul_assoc, ← map_mul, ← map_mul,
      show 1 / ((m + 2).factorial : ℚ) * (((m + 2 : ℕ) : ℚ) * ((m + 1).factorial : ℚ)) = 1 by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp, map_one, mul_one]
  have hsum_rhs :
      (q₀ * ∑ k ∈ Finset.range (m + 2), PowerSeries.coeff k A₀ * PowerSeries.coeff (m + 1 - k) A₀) *
          PowerSeries.C ((m + 1).factorial : ℚ) =
        q₀ * ∑ k ∈ Finset.Ico 1 (m + 1), (algebraMap ℚ ℚ⟦X⟧ ((m + 1).choose k : ℚ)) *
          ((eulerianGammaPoly ℚ k).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
            (eulerianGammaPoly ℚ (m + 1 - k)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [A₀, PowerSeries.coeff_mk, ↓reduceIte, zero_mul, Nat.sub_self, mul_zero, add_zero]
    rw [Ico_one_eq_map_range, Finset.sum_map, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := by have := Finset.mem_range.mp hj; omega
    simp only [Function.Embedding.coeFn_mk, ite_eq_right (Nat.succ_ne_zero j),
      ite_eq_right (show m + 1 - (j + 1) ≠ 0 by omega)]
    rw [show algebraMap ℚ ℚ⟦X⟧ ((m + 1).choose (j + 1) : ℚ) =
        PowerSeries.C ((m + 1).choose (j + 1) : ℚ) from rfl,
      show q₀ * ((eulerianGammaPoly ℚ (j + 1)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
        PowerSeries.C (1 / ((j + 1).factorial : ℚ)) *
        ((eulerianGammaPoly ℚ (m + 1 - (j + 1))).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
          PowerSeries.C (1 / ((m + 1 - (j + 1)).factorial : ℚ)))) *
        PowerSeries.C ((m + 1).factorial : ℚ) =
      q₀ * (PowerSeries.C (((j + 1).factorial : ℚ)⁻¹ * ((m + 1 - (j + 1)).factorial : ℚ)⁻¹ *
          ((m + 1).factorial : ℚ)) * ((eulerianGammaPoly ℚ (j + 1)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
        (eulerianGammaPoly ℚ (m + 1 - (j + 1))).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀)) by
      simp only [one_div, map_mul]; ring,
      inv_factorial_mul_choose (R := ℚ) (show j + 1 ≤ m + 1 by omega)]
  rw [show m + 1 + 1 = m + 2 by rfl,
    show ((↑(m + 1) : ℚ⟦X⟧) + 1) = PowerSeries.C ((m + 2 : ℕ) : ℚ) by
      rw [show (↑(m + 1) : ℚ⟦X⟧) + 1 = ((m + 2 : ℕ) : ℚ⟦X⟧) by push_cast; ring, map_natCast],
    show (m + 1).succ = m + 2 by rfl] at hmul_nf
  change (eulerianGammaPoly ℚ (m + 2)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
      PowerSeries.C (1 / ((m + 2).factorial : ℚ)) * PowerSeries.C ((m + 2 : ℕ) : ℚ) *
      PowerSeries.C ((m + 1).factorial : ℚ) = _ at hmul_nf
  rw [hL, add_mul, show (eulerianGammaPoly ℚ (m + 1)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ *
      PowerSeries.C (1 / ((m + 1).factorial : ℚ)) * PowerSeries.C ((m + 1).factorial : ℚ) =
      (eulerianGammaPoly ℚ (m + 1)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ by
      rw [mul_assoc, ← map_mul, show 1 / ((m + 1).factorial : ℚ) * ((m + 1).factorial : ℚ) = 1 by
        field_simp, map_one, mul_one], hsum_rhs] at hmul_nf
  refine poly_eval₂_q₀_injective ?_
  change (eulerianGammaPoly ℚ (m + 2)).eval₂ (algebraMap ℚ ℚ⟦X⟧) q₀ =
    (eulerianGammaPoly ℚ (m + 1) + Polynomial.X * ∑ k ∈ Finset.Ico 1 (m + 1),
      ((m + 1).choose k : ℚ) • (eulerianGammaPoly ℚ k * eulerianGammaPoly ℚ (m + 1 - k))).eval₂
      (algebraMap ℚ ℚ⟦X⟧) q₀
  rw [hmul_nf, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    ← Polynomial.coe_eval₂RingHom, map_sum]
  congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C]

/-- Formal Riccati ODE for `Somos.riccatiAPowerSeries`: $A'(z) = 1 + A(z) + q A(z)^2$. -/
theorem derivative_riccatiAPowerSeries {R : Type*} [Field R] [CharZero R] (q : R) :
    PowerSeries.derivative (riccatiAPowerSeries q) =
      1 + riccatiAPowerSeries q + PowerSeries.C q * (riccatiAPowerSeries q) ^ 2 := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_riccatiAPowerSeries, ite_eq_right (Nat.succ_ne_zero n),
    map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i (riccatiAPowerSeries q) * PowerSeries.coeff j (riccatiAPowerSeries q))]
  rcases n with _ | n
  · simp [eulerianGammaPoly_one]
  · have hpoly := congr_arg (Polynomial.eval q ∘ Polynomial.map (algebraMap ℚ R))
      (eulerianGammaPoly_succ_eq_sum (Nat.succ_pos n))
    simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_smul, map_eulerianGammaPoly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, Nat.succ_eq_add_one]
      at hpoly
    rw [ite_eq_right (Nat.succ_ne_zero n), coeff_riccatiAPowerSeries,
      ite_eq_right (Nat.succ_ne_zero n),
      show (eulerianGammaPoly R (n + 1 + 1)).eval q / (((n + 1 + 1).factorial : ℕ) : R) *
          (((n + 1 : ℕ) : R) + 1) =
          (eulerianGammaPoly R (n + 2)).eval q / (((n + 1).factorial : ℕ) : R) by
        have hn2 : (n : R) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
        have hnf : (((n + 1).factorial : ℕ) : R) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show n + 1 + 1 = n + 2 by rfl, Nat.factorial_succ]; push_cast; field_simp,
      hpoly, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_riccatiAPowerSeries, ↓reduceIte, zero_mul, mul_zero, add_zero,
      zero_add]
    rw [Ico_one_eq_map_range, Finset.sum_map, Finset.mul_sum, add_div]; congr 1
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    simp only [Function.Embedding.coeFn_mk, ite_eq_right (Nat.succ_ne_zero j),
      ite_eq_right (show n + 1 - (j + 1) ≠ 0 by omega), Polynomial.eval_smul, Polynomial.eval_mul,
      smul_eq_mul, ← div_eq_mul_inv]
    have h3 : (((n + 1).factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [map_natCast, ← inv_factorial_mul_choose (R := R) (show j + 1 ≤ n + 1 by omega)]; field_simp

/-- Formal Maclaurin series for the Riccati solution $B(x)$ with $B(0) = 0$ and
$B'(x) = (P / Q) B(x)(B(x) - P) + P$, given by
$\sum_{n \ge 1} (-1)^{n - 1} P^{2 n - 1} Q^{1 - n} P_n(Q / P^2) X^n / n!$. -/
noncomputable def riccatiBPowerSeries {R : Type*} [Field R] (P Q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else (-1 : R) ^ (n - 1) * P ^ (2 * n - 1) / Q ^ (n - 1) *
      (eulerianGammaPoly R n).eval (Q / P ^ 2) / (n.factorial : R)

/-- Definitional formula for `Somos.riccatiBPowerSeries`. -/
theorem riccatiBPowerSeries_def {R : Type*} [Field R] (P Q : R) :
    riccatiBPowerSeries P Q = PowerSeries.mk fun n ↦ if n = 0 then 0
      else (-1 : R) ^ (n - 1) * P ^ (2 * n - 1) / Q ^ (n - 1) *
        (eulerianGammaPoly R n).eval (Q / P ^ 2) / (n.factorial : R) := rfl

@[simp, grind =] theorem coeff_riccatiBPowerSeries {R : Type*} [Field R]
    (P Q : R) (n : ℕ) : PowerSeries.coeff n (riccatiBPowerSeries P Q) = if n = 0 then 0
      else (-1 : R) ^ (n - 1) * P ^ (2 * n - 1) / Q ^ (n - 1) *
        (eulerianGammaPoly R n).eval (Q / P ^ 2) / (n.factorial : R) := PowerSeries.coeff_mk _ _

@[simp, grind =] theorem constantCoeff_riccatiBPowerSeries {R : Type*} [Field R]
    (P Q : R) : PowerSeries.constantCoeff (riccatiBPowerSeries P Q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_riccatiBPowerSeries, ite_eq_left rfl]

/-- Linear coefficient of `Somos.riccatiBPowerSeries P Q`: `P`. -/
theorem coeff_one_riccatiBPowerSeries {R : Type*} [Field R] (P Q : R) :
    PowerSeries.coeff 1 (riccatiBPowerSeries P Q) = P := by simp [eulerianGammaPoly_one]

/-- Quadratic coefficient of `Somos.riccatiBPowerSeries P Q`: `-(P ^ 3 / Q) / 2`. -/
theorem coeff_two_riccatiBPowerSeries {R : Type*} [Field R] [CharZero R] (P Q : R) :
    PowerSeries.coeff 2 (riccatiBPowerSeries P Q) = -(P ^ 3 / Q) / 2 := by
  rw [coeff_riccatiBPowerSeries, ite_eq_right (by omega), eulerianGammaPoly_two]
  norm_num [Nat.factorial]; ring

private lemma coeff_riccatiBPowerSeries_of_eval {R : Type*} [Field R]
    (P Q : R) (k : ℕ) : PowerSeries.coeff (k + 1) (riccatiBPowerSeries P Q) =
      by classical exact if P = 0 then 0 else (-1 : R) ^ k * P ^ (2 * k + 1) / Q ^ k *
        (eulerianGammaPoly R (k + 1)).eval (Q / P ^ 2) / ((k + 1).factorial : R) := by
  classical
  rw [coeff_riccatiBPowerSeries, ite_eq_right (Nat.succ_ne_zero k)]
  by_cases hP : P = 0
  · subst hP; rw [ite_eq_left rfl, zero_pow (by omega)]; simp
  · rw [ite_eq_right hP, show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

private lemma coeff_riccatiBPowerSeries_succ_eq {R : Type*} [Field R]
    (P Q : R) (k : ℕ) {p : R[X]} (hp : eulerianGammaPoly R (k + 1) = p) {val : R}
    (h0 : P = 0 → val = 0)
    (hne : P ≠ 0 → (-1 : R) ^ k * P ^ (2 * k + 1) / Q ^ k *
      p.eval (Q / P ^ 2) / ((k + 1).factorial : R) = val) :
    PowerSeries.coeff (k + 1) (riccatiBPowerSeries P Q) = val := by
  classical
  rw [coeff_riccatiBPowerSeries_of_eval P Q k, hp]
  by_cases hP : P = 0
  · rw [ite_eq_left hP, h0 hP]
  · rw [ite_eq_right hP]; exact hne hP

/-- Cubic coefficient of `Somos.riccatiBPowerSeries P Q`. -/
theorem coeff_three_riccatiBPowerSeries {R : Type*} [Field R] [CharZero R]
    (P : R) {Q : R} (hQ : Q ≠ 0) :
    PowerSeries.coeff 3 (riccatiBPowerSeries P Q) = P ^ 3 * (P ^ 2 + 2 * Q) / Q ^ 2 / 6 :=
  coeff_riccatiBPowerSeries_succ_eq P Q 2 (eulerianGammaPoly_three R) (fun h ↦ by simp [h])
    fun hP ↦ by simp; norm_num [Nat.factorial]; field_simp

/-- Quartic coefficient of `Somos.riccatiBPowerSeries P Q`. -/
theorem coeff_four_riccatiBPowerSeries {R : Type*} [Field R] [CharZero R]
    (P : R) {Q : R} (hQ : Q ≠ 0) :
    PowerSeries.coeff 4 (riccatiBPowerSeries P Q) = -(P ^ 5 * (P ^ 2 + 8 * Q) / Q ^ 3) / 24 :=
  coeff_riccatiBPowerSeries_succ_eq P Q 3 (eulerianGammaPoly_four R) (fun h ↦ by simp [h])
    fun hP ↦ by simp; norm_num [Nat.factorial]; field_simp

/-- Quintic coefficient of `Somos.riccatiBPowerSeries P Q`. -/
theorem coeff_five_riccatiBPowerSeries {R : Type*} [Field R] [CharZero R]
    (P : R) {Q : R} (hQ : Q ≠ 0) :
    PowerSeries.coeff 5 (riccatiBPowerSeries P Q) =
      P ^ 5 * (P ^ 4 + 22 * P ^ 2 * Q + 16 * Q ^ 2) / Q ^ 4 / 120 :=
  coeff_riccatiBPowerSeries_succ_eq P Q 4 (eulerianGammaPoly_five R) (fun h ↦ by simp [h])
    fun hP ↦ by simp; norm_num [Nat.factorial]; field_simp

/-- Change-of-variables identity `B(x) = -(Q / P) * A(-(P^2 / Q) x)` relating
`Somos.riccatiBPowerSeries` and `Somos.riccatiAPowerSeries` when `P ≠ 0` and `Q ≠ 0`. -/
theorem riccatiBPowerSeries_eq_rescale {R : Type*} [Field R] [CharZero R]
    {P Q : R} (hP : P ≠ 0) (hQ : Q ≠ 0) : riccatiBPowerSeries P Q =
      PowerSeries.C (-(Q / P)) *
        PowerSeries.rescale (-(P ^ 2 / Q)) (riccatiAPowerSeries (Q / P ^ 2)) := by
  ext n; rcases n with _ | n
  · simp only [coeff_riccatiBPowerSeries, ↓reduceIte, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, coeff_riccatiAPowerSeries, mul_zero]
  · rw [coeff_riccatiBPowerSeries, ite_eq_right (Nat.succ_ne_zero n), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_rescale, coeff_riccatiAPowerSeries, ite_eq_right (Nat.succ_ne_zero n),
      show n + 1 - 1 = n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show (-(P ^ 2 / Q)) ^ (n + 1) = (-1 : R) ^ (n + 1) * P ^ (2 * n + 2) / Q ^ (n + 1) by
        rw [neg_pow, div_pow, ← pow_mul]; ring,
      show (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) by rw [pow_succ]; ring]
    have hnf : (((n + 1).factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; ring

private lemma riccatiB_rescale_algebra {R : Type*} [Field R] {P Q : R} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (A : R⟦X⟧) :
    PowerSeries.C (-(Q / P)) *
        (PowerSeries.C (-(P ^ 2 / Q)) * (1 + A + PowerSeries.C (Q / P ^ 2) * A ^ 2)) =
      PowerSeries.C P + PowerSeries.C (-(P ^ 2 / Q)) * (PowerSeries.C (-(Q / P)) * A) +
        PowerSeries.C (P / Q) * (PowerSeries.C (-(Q / P)) * A) ^ 2 := by
  have hc1 : PowerSeries.C (-(Q / P)) * PowerSeries.C (-(P ^ 2 / Q)) = PowerSeries.C P := by
    rw [← map_mul]; congr 1; field_simp
  have hc3 : PowerSeries.C (-(Q / P)) * (PowerSeries.C (-(P ^ 2 / Q)) * PowerSeries.C (Q / P ^ 2)) =
      PowerSeries.C (P / Q) * PowerSeries.C (-(Q / P)) ^ 2 := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]; congr 1; field_simp
  rw [show PowerSeries.C (-(Q / P)) * (PowerSeries.C (-(P ^ 2 / Q)) *
        (1 + A + PowerSeries.C (Q / P ^ 2) * A ^ 2)) =
      PowerSeries.C (-(Q / P)) * PowerSeries.C (-(P ^ 2 / Q)) +
        PowerSeries.C (-(P ^ 2 / Q)) * (PowerSeries.C (-(Q / P)) * A) +
        PowerSeries.C (-(Q / P)) *
          (PowerSeries.C (-(P ^ 2 / Q)) * PowerSeries.C (Q / P ^ 2)) * A ^ 2 by ring,
    hc1, hc3, mul_pow]; ring

/-- Formal Riccati ODE for `Somos.riccatiBPowerSeries`:
$B'(x) = P - (P^2 / Q) B(x) + (P / Q) B(x)^2$ for $Q \ne 0$. -/
theorem derivative_riccatiBPowerSeries {R : Type*} [Field R] [CharZero R]
    (P : R) {Q : R} (hQ : Q ≠ 0) :
    PowerSeries.derivative (riccatiBPowerSeries P Q) =
      PowerSeries.C P + PowerSeries.C (-(P ^ 2 / Q)) * riccatiBPowerSeries P Q +
        PowerSeries.C (P / Q) * (riccatiBPowerSeries P Q) ^ 2 := by
  classical
  by_cases hP : P = 0
  · subst hP
    have hB0 : riccatiBPowerSeries (0 : R) Q = 0 := by
      ext n; cases n with | zero => simp | succ k => simp [Nat.mul_succ]
    simp [hB0]
  · rw [riccatiBPowerSeries_eq_rescale hP hQ, derivative_C_mul_powerSeries,
      derivative_rescale_powerSeries, derivative_riccatiAPowerSeries]
    simp only [map_add, map_one, map_mul, rescale_C_powerSeries, map_pow]
    exact riccatiB_rescale_algebra hP hQ _

end FormalRiccati

/-! ### Analytic `iteratedDeriv` bridge for real Riccati solutions -/

section AnalyticBridge

/-- Any real function solving $B'(x) = (P / Q) B(x)(B(x) - P) + P$ near $0$ is $C^\infty$ at $0$. -/
theorem contDiffAt_infty_of_hasDerivAt_riccati {B : ℝ → ℝ} {P Q : ℝ}
    (hode : ∀ᶠ x in 𝓝 0, HasDerivAt B ((P / Q) * B x * (B x - P) + P) x) :
    ContDiffAt ℝ ∞ B 0 := by
  obtain ⟨U, hU, hU_open, h0U⟩ := eventually_nhds_iff.mp hode
  have hdiffU : DifferentiableOn ℝ B U :=
    fun x hx ↦ (hU x hx).differentiableAt.differentiableWithinAt
  have hderivU : Set.EqOn (deriv B) (fun x ↦ (P / Q) * B x * (B x - P) + P) U :=
    fun x hx ↦ (hU x hx).deriv
  have hcontN : ∀ m : ℕ, ContDiffOn ℝ m B U := by
    intro m; induction m with
    | zero => exact contDiffOn_zero.mpr hdiffU.continuousOn
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen hU_open]
      refine ⟨hdiffU, fun h ↦ absurd h (by simp), ContDiffOn.congr ?_ hderivU⟩
      exact ((contDiffOn_const.mul ih).mul (ih.sub contDiffOn_const)).add contDiffOn_const
  exact (contDiffOn_infty.mpr hcontN).contDiffAt (hU_open.mem_nhds h0U)

/-- General analytic Maclaurin bridge at $0$: for any $C^n$ real Riccati solution $B$ with
$B(0) = 0$ and $Q \ne 0$, `iteratedDeriv k B 0` equals $k!$ times the $k$-th coefficient of
`Somos.riccatiBPowerSeries P Q` for all $k \le n$. -/
theorem iteratedDeriv_riccati_eq_factorial_mul_coeff {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0)
    {n : ℕ} (hcont : ContDiffAt ℝ n B 0) (hB0 : B 0 = 0)
    (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P)
    {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k B 0 = (k.factorial : ℝ) * PowerSeries.coeff k (riccatiBPowerSeries P Q) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · simp [hB0]
    · have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have hcont_m : ContDiffAt ℝ m B 0 :=
        hcont.of_le (by exact_mod_cast (Nat.le_trans (Nat.le_of_lt hm_lt) hk))
      have hrewrite :
          deriv B =ᶠ[𝓝 0] fun x ↦ P + (-(P ^ 2 / Q)) * B x + (P / Q) * (B x * B x) := by
        filter_upwards [hode] with x hx; rw [hx]; ring
      rw [iteratedDeriv_succ', hrewrite.iteratedDeriv_eq m,
        iteratedDeriv_fun_add (contDiffAt_const.add (contDiffAt_const.mul hcont_m))
          (contDiffAt_const.mul (hcont_m.mul hcont_m)),
        iteratedDeriv_fun_add contDiffAt_const (contDiffAt_const.mul hcont_m),
        iteratedDeriv_const, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        show (fun x ↦ B x * B x) = B * B from rfl, iteratedDeriv_mul hcont_m hcont_m,
        ih m hm_lt (Nat.le_trans (Nat.le_of_lt hm_lt) hk),
        show (∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i B 0 * iteratedDeriv (m - i) B 0) =
            (m.factorial : ℝ) * PowerSeries.coeff m ((riccatiBPowerSeries P Q) ^ 2) by
          rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            PowerSeries.coeff i (riccatiBPowerSeries P Q) *
              PowerSeries.coeff j (riccatiBPowerSeries P Q)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [ih i (by omega) (by omega), ih (m - i) (by omega) (by omega),
            show (m.choose i : ℝ) *
                ((i.factorial : ℝ) * PowerSeries.coeff i (riccatiBPowerSeries P Q)) *
                (((m - i).factorial : ℝ) * PowerSeries.coeff (m - i) (riccatiBPowerSeries P Q)) =
              ((m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ)) *
                (PowerSeries.coeff i (riccatiBPowerSeries P Q) *
                  PowerSeries.coeff (m - i) (riccatiBPowerSeries P Q)) by ring,
            show (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) = (m.factorial : ℝ)
              by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him]]
      have hode_coeff := congr_arg (PowerSeries.coeff m) (derivative_riccatiBPowerSeries P hQ)
      rw [PowerSeries.coeff_derivative, map_add, map_add, PowerSeries.coeff_C,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hode_coeff
      have hmul_mf := congr_arg ((m.factorial : ℝ) * ·) hode_coeff
      have hm_eq : (m.factorial : ℝ) * (if m = 0 then P else 0) = if m = 0 then P else 0 := by
        split_ifs with hm0 <;> simp [hm0]
      conv_rhs at hmul_mf => rw [mul_add, mul_add, hm_eq]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; linear_combination -hmul_mf

/-- Maclaurin derivative formula for any `HasDerivAt` Riccati solution near $0$ (`Q ≠ 0`). -/
theorem iteratedDeriv_riccati_eq_of_hasDerivAt {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0)
    (hB0 : B 0 = 0)
    (hode : ∀ᶠ x in 𝓝 0, HasDerivAt B ((P / Q) * B x * (B x - P) + P) x) (k : ℕ) :
    iteratedDeriv k B 0 = (k.factorial : ℝ) * PowerSeries.coeff k (riccatiBPowerSeries P Q) :=
  iteratedDeriv_riccati_eq_factorial_mul_coeff hQ
    ((contDiffAt_infty_of_hasDerivAt_riccati hode).of_le (by simp)) hB0
    (hode.mono fun _ hx ↦ hx.deriv) le_rfl

/-- Explicit $0$-th derivative $B(0) = 0$ for a Riccati solution. -/
theorem iteratedDeriv_zero_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0)
    (hcont : ContDiffAt ℝ 5 B 0) (hB0 : B 0 = 0)
    (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) : iteratedDeriv 0 B 0 = 0 := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide)]; simp

/-- Explicit $1$-st derivative $B'(0) = P$ for a Riccati solution. -/
theorem iteratedDeriv_one_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0) (hcont : ContDiffAt ℝ 5 B 0)
    (hB0 : B 0 = 0) (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv 1 B 0 = P := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide),
    coeff_one_riccatiBPowerSeries]; norm_num

/-- Explicit $2$-nd derivative $B''(0) = -P^3 / Q$ for a Riccati solution. -/
theorem iteratedDeriv_two_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0) (hcont : ContDiffAt ℝ 5 B 0)
    (hB0 : B 0 = 0) (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv 2 B 0 = -(P ^ 3 / Q) := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide),
    coeff_two_riccatiBPowerSeries]; norm_num [Nat.factorial]; ring

/-- Explicit $3$-rd derivative $B'''(0) = P^3 (P^2 + 2 Q) / Q^2$ for a Riccati solution. -/
theorem iteratedDeriv_three_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0) (hcont : ContDiffAt ℝ 5 B 0)
    (hB0 : B 0 = 0) (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv 3 B 0 = P ^ 3 * (P ^ 2 + 2 * Q) / Q ^ 2 := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide),
    coeff_three_riccatiBPowerSeries P hQ]; norm_num [Nat.factorial]; ring

/-- Explicit $4$-th derivative $B^{(4)}(0) = -P^5 (P^2 + 8 Q) / Q^3$ for a Riccati solution. -/
theorem iteratedDeriv_four_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0) (hcont : ContDiffAt ℝ 5 B 0)
    (hB0 : B 0 = 0) (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv 4 B 0 = -(P ^ 5 * (P ^ 2 + 8 * Q) / Q ^ 3) := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide),
    coeff_four_riccatiBPowerSeries P hQ]; norm_num [Nat.factorial]; ring

/-- Explicit $5$-th derivative $B^{(5)}(0) = P^5 (P^4 + 22 P^2 Q + 16 Q^2) / Q^4$. -/
theorem iteratedDeriv_five_riccati {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0) (hcont : ContDiffAt ℝ 5 B 0)
    (hB0 : B 0 = 0) (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv 5 B 0 = P ^ 5 * (P ^ 4 + 22 * P ^ 2 * Q + 16 * Q ^ 2) / Q ^ 4 := by
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (by decide),
    coeff_five_riccatiBPowerSeries P hQ]; norm_num [Nat.factorial]; ring

end AnalyticBridge

/-! ### Maclaurin coefficients $\tau_{n, r}$ and unconditional proof of Section 9 Conjecture -/

section SectionNine

/-- The $r$-th Maclaurin coefficient $\tau_{n, r}$ of $\tau_n(x) = (T_n - T_{n - 1} B(x)) e^{n x}$
over any commutative ring $R$, parametrized by `bCoeff m = B^{(m)}(0)`. -/
def tauMaclaurinCoeff {R : Type*} [CommRing R] (T : ℤ → R) (bCoeff : ℕ → R) (n : ℤ) (r : ℕ) : R :=
  (n : R) ^ r * T n -
    ∑ m ∈ Finset.Icc 1 r, (r.choose m : R) * bCoeff m * (n : R) ^ (r - m) * T (n - 1)

/-- Definitional formula for `Somos.tauMaclaurinCoeff`. -/
theorem tauMaclaurinCoeff_def {R : Type*} [CommRing R] (T : ℤ → R) (bCoeff : ℕ → R)
    (n : ℤ) (r : ℕ) : tauMaclaurinCoeff T bCoeff n r = (n : R) ^ r * T n -
      ∑ m ∈ Finset.Icc 1 r, (r.choose m : R) * bCoeff m * (n : R) ^ (r - m) * T (n - 1) := rfl

@[simp, grind =] theorem tauMaclaurinCoeff_zero {R : Type*} [CommRing R] (T : ℤ → R)
    (bCoeff : ℕ → R) (n : ℤ) : tauMaclaurinCoeff T bCoeff n 0 = T n := by
  simp [tauMaclaurinCoeff_def]

/-- General formula for $\tau_{n, 1} = n T_n - b_1 T_{n - 1}$. -/
theorem tauMaclaurinCoeff_one {R : Type*} [CommRing R] (T : ℤ → R) (bCoeff : ℕ → R) (n : ℤ) :
    tauMaclaurinCoeff T bCoeff n 1 = (n : R) * T n - bCoeff 1 * T (n - 1) := by
  simp [tauMaclaurinCoeff_def]

/-- Explicit formula $\tau_{n, 1} = n T_n - P T_{n - 1}$ when `bCoeff 1 = P`. -/
theorem tauMaclaurinCoeff_one_of_eq {R : Type*} [CommRing R] (T : ℤ → R) (bCoeff : ℕ → R)
    {P : R} (hb1 : bCoeff 1 = P) (n : ℤ) :
    tauMaclaurinCoeff T bCoeff n 1 = (n : R) * T n - P * T (n - 1) := by
  rw [tauMaclaurinCoeff_one, hb1]

/-- General formula for $\tau_{n, 2} = n^2 T_n - (2 b_1 n + b_2) T_{n - 1}$. -/
theorem tauMaclaurinCoeff_two {R : Type*} [CommRing R] (T : ℤ → R) (bCoeff : ℕ → R) (n : ℤ) :
    tauMaclaurinCoeff T bCoeff n 2 =
      (n : R) ^ 2 * T n - (2 * bCoeff 1 * (n : R) + bCoeff 2) * T (n - 1) := by
  rw [tauMaclaurinCoeff_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num; ring

/-- Explicit formula $\tau_{n, 2} = n^2 T_n - (2 P n - P^3 / Q) T_{n - 1}$ when
`bCoeff 1 = P` and `bCoeff 2 = -(P ^ 3 / Q)`. -/
theorem tauMaclaurinCoeff_two_riccati {K : Type*} [Field K] (T : ℤ → K) (bCoeff : ℕ → K)
    {P Q : K} (hb1 : bCoeff 1 = P) (hb2 : bCoeff 2 = -(P ^ 3 / Q)) (n : ℤ) :
    tauMaclaurinCoeff T bCoeff n 2 =
      (n : K) ^ 2 * T n - (2 * P * (n : K) - P ^ 3 / Q) * T (n - 1) := by
  rw [tauMaclaurinCoeff_two, hb1, hb2]; ring

/-- Identification of `Somos.tauMaclaurinCoeff` with `iteratedDeriv r` of
$\tau_n(x) = (T_n - T_{n - 1} B(x)) e^{n x}$ at $x = 0$. -/
theorem iteratedDeriv_volterraTau_zero {B : ℝ → ℝ} (T : ℤ → ℝ) (n : ℤ) {r : ℕ}
    (hcont : ContDiffAt ℝ r B 0) (hB0 : B 0 = 0) :
    iteratedDeriv r (fun x ↦ (T n - T (n - 1) * B x) * Real.exp ((n : ℝ) * x)) 0 =
      tauMaclaurinCoeff T (fun m ↦ iteratedDeriv m B 0) n r := by
  have hf : ContDiffAt ℝ r (fun x ↦ T n - T (n - 1) * B x) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul hcont)
  have hg : ContDiffAt ℝ r (fun x ↦ Real.exp ((n : ℝ) * x)) 0 :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  change iteratedDeriv r ((fun x ↦ T n - T (n - 1) * B x) * fun x ↦ Real.exp ((n : ℝ) * x)) 0 = _
  rw [iteratedDeriv_mul hf hg, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, hB0, mul_zero,
    sub_zero, Nat.sub_zero, iteratedDeriv_exp_const_mul, Real.exp_zero, mul_one]
  rw [add_comm, tauMaclaurinCoeff_def, sub_eq_add_neg]; congr 1
  · ring
  · have hIcc : Finset.Icc 1 r = (Finset.range r).map ⟨(· + 1), Nat.succ_injective⟩ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_map, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [iteratedDeriv_const_sub (Nat.succ_pos j), iteratedDeriv_neg,
      iteratedDeriv_const_mul_field]; ring

/-- Combined Maclaurin identification for a smooth Riccati solution $B$ ($B(0) = 0$, $Q \ne 0$). -/
theorem iteratedDeriv_volterraTau_riccati_zero {B : ℝ → ℝ} {P Q : ℝ} (hQ : Q ≠ 0)
    (T : ℤ → ℝ) (n : ℤ) {r : ℕ} (hcont : ContDiffAt ℝ r B 0) (hB0 : B 0 = 0)
    (hode : ∀ᶠ x in 𝓝 0, deriv B x = (P / Q) * B x * (B x - P) + P) :
    iteratedDeriv r (fun x ↦ (T n - T (n - 1) * B x) * Real.exp ((n : ℝ) * x)) 0 =
      tauMaclaurinCoeff T (fun m ↦ (m.factorial : ℝ) *
        PowerSeries.coeff m (riccatiBPowerSeries P Q)) n r := by
  rw [iteratedDeriv_volterraTau_zero T n hcont hB0, tauMaclaurinCoeff_def, tauMaclaurinCoeff_def]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [iteratedDeriv_riccati_eq_factorial_mul_coeff hQ hcont hB0 hode (Finset.mem_Icc.mp hm).2]

/-- Characteristic polynomial $F(X) = X^2 - P X + Q \in R[X]$ of a second-order linear sequence. -/
noncomputable def charPoly {R : Type*} [CommRing R] (P Q : R) : R[X] :=
  Polynomial.X ^ 2 - Polynomial.C P * Polynomial.X + Polynomial.C Q

/-- Definitional formula for `Somos.charPoly`. -/
theorem charPoly_def {R : Type*} [CommRing R] (P Q : R) :
    charPoly P Q = Polynomial.X ^ 2 - Polynomial.C P * Polynomial.X + Polynomial.C Q := rfl

/-- Degree bound `(charPoly P Q).natDegree ≤ 2` over any commutative ring $R$. -/
theorem natDegree_charPoly_le {R : Type*} [CommRing R] (P Q : R) :
    (charPoly P Q).natDegree ≤ 2 := by
  rw [charPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_
    ((Polynomial.natDegree_C Q).le.trans (by decide)))
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le 2)
    ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))))

/-- Shift operator action on `ℤ → R`: `shiftApply G u n = ∑ j ≤ deg G, G.coeff j * u (n + j)`. -/
noncomputable def shiftApply {R : Type*} [CommRing R] (G : R[X]) (u : ℤ → R) (n : ℤ) : R :=
  ∑ j ∈ Finset.range (G.natDegree + 1), G.coeff j * u (n + j)

/-- Definitional formula for `Somos.shiftApply`. -/
theorem shiftApply_def {R : Type*} [CommRing R] (G : R[X]) (u : ℤ → R) (n : ℤ) :
    shiftApply G u n = ∑ j ∈ Finset.range (G.natDegree + 1), G.coeff j * u (n + j) := rfl

/-- Extending the summation bound of `Somos.shiftApply` to any $N \ge \deg G$. -/
theorem shiftApply_eq_sum_of_natDegree_le {R : Type*} [CommRing R] {G : R[X]} {N : ℕ}
    (hN : G.natDegree ≤ N) (u : ℤ → R) (n : ℤ) :
    shiftApply G u n = ∑ j ∈ Finset.range (N + 1), G.coeff j * u (n + j) := by
  rw [shiftApply_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun j _ hjnot ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (by have := Finset.mem_range.not.mp hjnot; omega), zero_mul]

private lemma shiftApply_add {R : Type*} [CommRing R] (G H : R[X]) (u : ℤ → R) (n : ℤ) :
    shiftApply (G + H) u n = shiftApply G u n + shiftApply H u n := by
  set N := max G.natDegree H.natDegree
  rw [shiftApply_eq_sum_of_natDegree_le (Polynomial.natDegree_add_le G H : (G + H).natDegree ≤ N),
    shiftApply_eq_sum_of_natDegree_le (le_max_left _ _ : G.natDegree ≤ N),
    shiftApply_eq_sum_of_natDegree_le (le_max_right _ _ : H.natDegree ≤ N),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_add, add_mul]

private lemma shiftApply_X_mul {R : Type*} [CommRing R] (G : R[X]) (u : ℤ → R) (n : ℤ) :
    shiftApply (Polynomial.X * G) u n = shiftApply G u (n + 1) := by
  have hdeg : (Polynomial.X * G).natDegree ≤ G.natDegree + 1 := (Polynomial.natDegree_mul_le).trans
    ((Nat.add_le_add_right Polynomial.natDegree_X_le _).trans (by omega))
  rw [shiftApply_eq_sum_of_natDegree_le hdeg, Finset.sum_range_succ', shiftApply_def]
  simp only [Nat.cast_zero, add_zero, Polynomial.coeff_X_mul_zero, zero_mul,
    Polynomial.coeff_X_mul, Nat.cast_add, Nat.cast_one]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show n + ((j : ℤ) + 1) = (n + 1) + j by ring]

/-- Multiplicativity of `shiftApply`: `shiftApply (G * H) u = shiftApply G (shiftApply H u)`. -/
theorem shiftApply_mul {R : Type*} [CommRing R] (G H : R[X]) (u : ℤ → R) :
    shiftApply (G * H) u = shiftApply G (shiftApply H u) := by
  induction G using Polynomial.induction_on' with
  | add p q ihp ihq => ext n; rw [add_mul, shiftApply_add, ihp, ihq, shiftApply_add]
  | monomial k a =>
    induction k generalizing u with
    | zero =>
      ext n; rw [Polynomial.monomial_zero_left,
        shiftApply_eq_sum_of_natDegree_le (Polynomial.natDegree_C_mul_le a H),
        shiftApply_eq_sum_of_natDegree_le (le_of_eq (Polynomial.natDegree_C a)),
        Finset.sum_range_one, Nat.cast_zero, add_zero, Polynomial.coeff_C_zero,
        shiftApply_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]
    | succ k ih =>
      ext n; rw [show Polynomial.monomial (k + 1) a = Polynomial.X * Polynomial.monomial k a by
          ext r; cases r <;> simp, mul_assoc, shiftApply_X_mul, shiftApply_X_mul]
      exact congr_fun (ih u) (n + 1)

/-- Commutator formula of `Somos.shiftApply` with $k \mapsto k u(k)$. -/
theorem shiftApply_mul_intCast {R : Type*} [CommRing R] (G : R[X]) (u : ℤ → R) (n : ℤ) :
    shiftApply G (fun k ↦ (k : R) * u k) n =
      (n : R) * shiftApply G u n + shiftApply (Polynomial.X * Polynomial.derivative G) u n := by
  have hdeg : (Polynomial.X * Polynomial.derivative G).natDegree ≤ G.natDegree := by
    rcases Nat.eq_zero_or_pos G.natDegree with h0 | _
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C, mul_zero,
        Polynomial.natDegree_zero]; omega
    · refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      have h2 : (Polynomial.derivative G).natDegree ≤ G.natDegree - 1 :=
        Polynomial.natDegree_derivative_le G
      omega
  rw [shiftApply_def, shiftApply_def, Finset.mul_sum,
    shiftApply_eq_sum_of_natDegree_le hdeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : (Polynomial.X * Polynomial.derivative G).coeff j = (j : R) * G.coeff j := by
    cases j with | zero => simp | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; simp [Nat.cast_add]; ring
  rw [hcoeff]; push_cast; ring

/-- Degree-raising commutator lemma: if $F^m$ annihilates $u$, then $F^{m + 1}$ annihilates
$k \mapsto k u(k)$ for every polynomial $F \in R[X]$. -/
theorem shiftApply_pow_succ_mul_intCast_eq_zero {R : Type*} [CommRing R] (F : R[X]) (m : ℕ)
    {u : ℤ → R} (hu : shiftApply (F ^ m) u = 0) :
    shiftApply (F ^ (m + 1)) (fun k ↦ (k : R) * u k) = 0 := by
  ext n; change shiftApply (F ^ (m + 1)) (fun k ↦ (k : R) * u k) n = 0
  rw [pow_succ', shiftApply_mul]
  have hinner : shiftApply (F ^ m) (fun k ↦ (k : R) * u k) =
      shiftApply (Polynomial.X * Polynomial.derivative (F ^ m)) u := by
    ext k; rw [shiftApply_mul_intCast, hu, Pi.zero_apply, mul_zero, zero_add]
  rw [hinner, ← shiftApply_mul]
  have hdvd : F ^ m ∣ F * (Polynomial.X * Polynomial.derivative (F ^ m)) := by
    rcases m with _ | k
    · simp
    · rw [Polynomial.derivative_pow_succ]
      refine ⟨Polynomial.C ((k + 1 : ℕ) : R) * (Polynomial.X * Polynomial.derivative F), ?_⟩
      push_cast; ring
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, mul_comm (F ^ m) Q, shiftApply_mul, hu]
  simp only [shiftApply_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma shiftApply_pow_mul_intCast_pow_eq_zero {R : Type*} [CommRing R] (F : R[X])
    {u : ℤ → R} (hu : shiftApply F u = 0) :
    ∀ k : ℕ, shiftApply (F ^ (k + 1)) (fun n ↦ (n : R) ^ k * u n) = 0
  | 0 => by simpa using hu
  | k + 1 => by
    have hstep := shiftApply_pow_succ_mul_intCast_eq_zero F (k + 1)
      (shiftApply_pow_mul_intCast_pow_eq_zero F hu k)
    rwa [show (fun n : ℤ ↦ (n : R) * ((n : R) ^ k * u n)) =
      fun n : ℤ ↦ (n : R) ^ (k + 1) * u n by ext n; rw [pow_succ']; ring] at hstep

private lemma shiftApply_pow_mono_eq_zero {R : Type*} [CommRing R] (F : R[X]) {u : ℤ → R}
    {a b : ℕ} (hab : a ≤ b) (hu : shiftApply (F ^ a) u = 0) : shiftApply (F ^ b) u = 0 := by
  rw [show b = (b - a) + a by omega, pow_add, shiftApply_mul, hu]; ext n; simp [shiftApply_def]

/-- Annihilation of `Somos.linearSeqT` by its characteristic polynomial `Somos.charPoly P Q`. -/
theorem shiftApply_charPoly_linearSeqT {R : Type*} [CommRing R] (P Q t₀ t₁ : R) (hQ : IsUnit Q) :
    shiftApply (charPoly P Q) (linearSeqT P Q t₀ t₁ hQ) = 0 := by
  ext n; change shiftApply (charPoly P Q) (linearSeqT P Q t₀ t₁ hQ) n = 0
  rw [shiftApply_eq_sum_of_natDegree_le (natDegree_charPoly_le P Q), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, charPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.cast_zero, add_zero, Nat.cast_one,
    Nat.cast_ofNat]
  norm_num; linear_combination linearSeqT_add_two P Q t₀ t₁ hQ n

/-- Shift-operator annihilation of Maclaurin coefficients $(\tau_{n, r})_{n \in \mathbb{Z}}$ by
$(X^2 - P X + Q)^{r + 1}$ over any commutative ring $R$ with `IsUnit Q`. -/
theorem shiftApply_charPoly_pow_tauMaclaurinCoeff {R : Type*} [CommRing R] (P Q t₀ t₁ : R)
    (hQ : IsUnit Q) (bCoeff : ℕ → R) (r : ℕ) :
    shiftApply ((charPoly P Q) ^ (r + 1))
      (fun k ↦ tauMaclaurinCoeff (linearSeqT P Q t₀ t₁ hQ) bCoeff k r) = 0 := by
  let T : ℤ → R := linearSeqT P Q t₀ t₁ hQ
  let T1 : ℤ → R := fun k ↦ T (k - 1)
  have hT : shiftApply (charPoly P Q) T = 0 := shiftApply_charPoly_linearSeqT P Q t₀ t₁ hQ
  have hT1 : shiftApply (charPoly P Q) T1 = 0 := by
    ext n; rw [show shiftApply (charPoly P Q) T1 n = shiftApply (charPoly P Q) T (n - 1) by
      simp only [shiftApply_def, T1]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show n + (j : ℤ) - 1 = (n - 1) + j by ring], hT]
    simp only [Pi.zero_apply]
  have hTp : ∀ (u : ℤ → R), shiftApply (charPoly P Q) u = 0 → ∀ k ≤ r,
      shiftApply ((charPoly P Q) ^ (r + 1)) (fun n ↦ (n : R) ^ k * u n) = 0 := fun u hu k hk ↦
    shiftApply_pow_mono_eq_zero (charPoly P Q) (Nat.add_le_add_right hk 1)
      (shiftApply_pow_mul_intCast_pow_eq_zero (charPoly P Q) hu k)
  ext n; simp only [Pi.zero_apply]
  change shiftApply ((charPoly P Q) ^ (r + 1)) (fun k : ℤ ↦ tauMaclaurinCoeff T bCoeff k r) n = 0
  rw [show (fun k : ℤ ↦ tauMaclaurinCoeff T bCoeff k r) = fun k : ℤ ↦ (k : R) ^ r * T k -
      ∑ m ∈ Finset.Icc 1 r, (r.choose m : R) * bCoeff m * ((k : R) ^ (r - m) * T1 k) by
    ext k; simp only [tauMaclaurinCoeff_def, T1]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring,
    show shiftApply ((charPoly P Q) ^ (r + 1)) (fun k ↦ (k : R) ^ r * T k -
        ∑ m ∈ Finset.Icc 1 r, (r.choose m : R) * bCoeff m * ((k : R) ^ (r - m) * T1 k)) n =
      shiftApply ((charPoly P Q) ^ (r + 1)) (fun k ↦ (k : R) ^ r * T k) n -
        ∑ m ∈ Finset.Icc 1 r, (r.choose m : R) * bCoeff m *
          shiftApply ((charPoly P Q) ^ (r + 1)) (fun k ↦ (k : R) ^ (r - m) * T1 k) n by
      simp only [shiftApply_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    congr_fun (hTp T hT r le_rfl) n, Finset.sum_eq_zero fun m hm ↦ by
      rw [congr_fun (hTp T1 hT1 (r - m) (Nat.sub_le r m)) n, Pi.zero_apply, mul_zero]]
  simp only [Pi.zero_apply, sub_zero]

/-- Linear recurrence of order $2 r + 2$ for $(\tau_{n, r})_{n \in \mathbb{Z}}$ over any
commutative ring $R$ with `IsUnit Q`: for all $r \in \mathbb{N}$ and $n \in \mathbb{Z}$,
`∑ j ≤ 2 * r + 2, ((X ^ 2 - C P * X + C Q) ^ (r + 1)).coeff j * τ_{n + j, r} = 0`. -/
theorem tauMaclaurinCoeff_charPoly_pow_annihilates {R : Type*} [CommRing R] (P Q t₀ t₁ : R)
    (hQ : IsUnit Q) (bCoeff : ℕ → R) (r : ℕ) (n : ℤ) :
    ∑ j ∈ Finset.range (2 * r + 3), ((charPoly P Q) ^ (r + 1)).coeff j *
      tauMaclaurinCoeff (linearSeqT P Q t₀ t₁ hQ) bCoeff (n + j) r = 0 := by
  have hdeg : ((charPoly P Q) ^ (r + 1)).natDegree ≤ 2 * r + 2 :=
    (Polynomial.natDegree_pow_le).trans (by have h1 := natDegree_charPoly_le P Q; nlinarith)
  have h0 := congr_fun (shiftApply_charPoly_pow_tauMaclaurinCoeff P Q t₀ t₁ hQ bCoeff r) n
  change shiftApply ((charPoly P Q) ^ (r + 1))
      (fun k ↦ tauMaclaurinCoeff (linearSeqT P Q t₀ t₁ hQ) bCoeff k r) n = 0 at h0
  rwa [shiftApply_eq_sum_of_natDegree_le hdeg] at h0

private lemma coeff_charPoly_sq {R : Type*} [CommRing R] (P Q : R) :
    (charPoly P Q) ^ 2 = Polynomial.X ^ 4 - Polynomial.C (2 * P) * Polynomial.X ^ 3 +
      Polynomial.C (P ^ 2 + 2 * Q) * Polynomial.X ^ 2 -
      Polynomial.C (2 * Q * P) * Polynomial.X + Polynomial.C (Q ^ 2) := by
  rw [charPoly_def, sq]; simp only [map_mul, map_add, map_pow, map_ofNat]; ring

private lemma coeff_charPoly_cube {R : Type*} [CommRing R] (P Q : R) :
    (charPoly P Q) ^ 3 = Polynomial.X ^ 6 - Polynomial.C (3 * P) * Polynomial.X ^ 5 +
      Polynomial.C (3 * (P ^ 2 + Q)) * Polynomial.X ^ 4 -
      Polynomial.C (P * (P ^ 2 + 6 * Q)) * Polynomial.X ^ 3 +
      Polynomial.C (3 * (P ^ 2 + Q) * Q) * Polynomial.X ^ 2 -
      Polynomial.C (3 * P * Q ^ 2) * Polynomial.X + Polynomial.C (Q ^ 3) := by
  rw [charPoly_def, pow_three]; simp only [map_mul, map_add, map_pow, map_ofNat]; ring

/-- Explicit order-4 linear recurrence for $\tau_{n, 1}$ over any commutative ring $R$ with
`IsUnit Q`. -/
theorem tauMaclaurinCoeff_order_four {R : Type*} [CommRing R] (P Q t₀ t₁ : R)
    (hQ : IsUnit Q) (bCoeff : ℕ → R) (n : ℤ) :
    let τ : ℤ → R := fun k ↦ tauMaclaurinCoeff (linearSeqT P Q t₀ t₁ hQ) bCoeff k 1
    τ (n + 4) = 2 * P * τ (n + 3) - (P ^ 2 + 2 * Q) * τ (n + 2) +
      2 * Q * P * τ (n + 1) - Q ^ 2 * τ n := by
  intro τ; have h := tauMaclaurinCoeff_charPoly_pow_annihilates P Q t₀ t₁ hQ bCoeff 1 n
  change ∑ j ∈ Finset.range 5, ((charPoly P Q) ^ 2).coeff j * τ (n + j) = 0 at h
  rw [coeff_charPoly_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.cast_zero,
    add_zero, Nat.cast_one, Nat.cast_ofNat] at h; norm_num at h; linear_combination h

/-- Explicit order-6 linear recurrence for $\tau_{n, 2}$ over any commutative ring $R$ with
`IsUnit Q`. -/
theorem tauMaclaurinCoeff_order_six {R : Type*} [CommRing R] (P Q t₀ t₁ : R)
    (hQ : IsUnit Q) (bCoeff : ℕ → R) (n : ℤ) :
    let τ : ℤ → R := fun k ↦ tauMaclaurinCoeff (linearSeqT P Q t₀ t₁ hQ) bCoeff k 2
    τ (n + 6) = 3 * P * τ (n + 5) - 3 * (P ^ 2 + Q) * τ (n + 4) +
      P * (P ^ 2 + 6 * Q) * τ (n + 3) - 3 * (P ^ 2 + Q) * Q * τ (n + 2) +
      3 * P * Q ^ 2 * τ (n + 1) - Q ^ 3 * τ n := by
  intro τ; have h := tauMaclaurinCoeff_charPoly_pow_annihilates P Q t₀ t₁ hQ bCoeff 2 n
  change ∑ j ∈ Finset.range 7, ((charPoly P Q) ^ 3).coeff j * τ (n + j) = 0 at h
  rw [coeff_charPoly_cube, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.cast_zero,
    add_zero, Nat.cast_one, Nat.cast_ofNat] at h; norm_num at h; linear_combination h

end SectionNine

/-! ### Real-analytic non-vacuity and sharpness witnesses at $(P, Q, t_0, t_1) = (3, 2, 3, 4)$ -/

section Witness

/-- Concrete real-analytic Riccati solution for $(P, Q) = (3, 2)$:
$B(x) = (2 e^{3 x / 2} - 2) / (2 e^{3 x / 2} - 1)$. -/
noncomputable def witnessB (x : ℝ) : ℝ :=
  (2 * Real.exp ((3 / 2 : ℝ) * x) - 2) / (2 * Real.exp ((3 / 2 : ℝ) * x) - 1)

/-- Definitional formula for `Somos.witnessB`. -/
theorem witnessB_def (x : ℝ) :
    witnessB x = (2 * Real.exp ((3 / 2 : ℝ) * x) - 2) / (2 * Real.exp ((3 / 2 : ℝ) * x) - 1) := rfl

@[simp, grind =] theorem witnessB_zero : witnessB 0 = 0 := by simp [witnessB_def]

/-- `Somos.witnessB` has nonvanishing denominator and satisfies $B'(x) = (3/2)B(x)(B(x)-3)+3$
on `{x : ℝ | -1 / 4 < x}`. -/
theorem witnessB_hasDerivAt {x : ℝ} (hx : -1 / 4 < x) :
    2 * Real.exp ((3 / 2 : ℝ) * x) - 1 ≠ 0 ∧
      HasDerivAt witnessB ((3 / 2 : ℝ) * witnessB x * (witnessB x - 3) + 3) x := by
  have hlt : -(3 / 8 : ℝ) < (3 / 2 : ℝ) * x := by linarith
  have hexp_lb : (5 / 8 : ℝ) < Real.exp ((3 / 2 : ℝ) * x) :=
    lt_of_le_of_lt (by have := Real.add_one_le_exp (-(3 / 8 : ℝ)); linarith)
      (Real.exp_lt_exp.mpr hlt)
  have hden : 2 * Real.exp ((3 / 2 : ℝ) * x) - 1 ≠ 0 := by linarith
  refine ⟨hden, ?_⟩
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp ((3 / 2 : ℝ) * t))
      (Real.exp ((3 / 2 : ℝ) * x) * (3 / 2)) x :=
    (Real.hasDerivAt_exp _).comp x (by simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ))
  have hdiv := HasDerivAt.fun_div ((hexp_d.const_mul 2).sub_const 2)
    ((hexp_d.const_mul 2).sub_const 1) hden
  set E : ℝ := Real.exp ((3 / 2 : ℝ) * x)
  exact (show (2 * (E * (3 / 2)) * (2 * E - 1) - (2 * E - 2) * (2 * (E * (3 / 2)))) /
      (2 * E - 1) ^ 2 = (3 / 2 : ℝ) * witnessB x * (witnessB x - 3) + 3 by
    rw [witnessB_def]; change (2 * (E * (3 / 2)) * (2 * E - 1) - (2 * E - 2) *
      (2 * (E * (3 / 2)))) / (2 * E - 1) ^ 2 =
      (3 / 2 : ℝ) * ((2 * E - 2) / (2 * E - 1)) * ((2 * E - 2) / (2 * E - 1) - 3) + 3
    field_simp [show 2 * E - 1 ≠ 0 from hden]; ring) ▸ hdiv

private lemma witnessB_ode_nhds :
    ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt witnessB ((3 / 2 : ℝ) * witnessB x * (witnessB x - 3) + 3) x :=
  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0))
    fun _ hx ↦ (witnessB_hasDerivAt hx).2

/-- Explicit iterated derivatives of `Somos.witnessB` at $0$ up to order $2$. -/
theorem witnessB_iteratedDeriv_zero_to_two : iteratedDeriv 0 witnessB 0 = 0 ∧
    iteratedDeriv 1 witnessB 0 = 3 ∧ iteratedDeriv 2 witnessB 0 = -27 / 2 := by
  have hcont5 : ContDiffAt ℝ 5 witnessB 0 :=
    (contDiffAt_infty_of_hasDerivAt_riccati witnessB_ode_nhds).of_le (by simp)
  have hderiv : ∀ᶠ x in 𝓝 (0 : ℝ),
      deriv witnessB x = (3 / 2 : ℝ) * witnessB x * (witnessB x - 3) + 3 :=
    witnessB_ode_nhds.mono fun _ hx ↦ hx.deriv
  refine ⟨iteratedDeriv_zero_riccati (by norm_num) hcont5 witnessB_zero hderiv,
    iteratedDeriv_one_riccati (by norm_num) hcont5 witnessB_zero hderiv, ?_⟩
  have h2 := iteratedDeriv_two_riccati (P := (3 : ℝ)) (Q := 2) (by norm_num) hcont5
    witnessB_zero hderiv; linarith

/-- Concrete real second-order linear sequence for $(P, Q, t_0, t_1) = (3, 2, 3, 4)$. -/
noncomputable def witnessT : ℤ → ℝ := linearSeqT (3 : ℝ) 2 3 4 (by norm_num : IsUnit (2 : ℝ))

/-- Definitional formula for `Somos.witnessT`. -/
theorem witnessT_def (n : ℤ) :
    witnessT n = linearSeqT (3 : ℝ) 2 3 4 (by norm_num : IsUnit (2 : ℝ)) n := rfl

private lemma witnessT_values : witnessT (-1) = 5 / 2 ∧ witnessT 0 = 3 ∧ witnessT 1 = 4 ∧
    witnessT 2 = 6 ∧ witnessT 3 = 10 ∧ witnessT 4 = 18 := by
  have h0 : witnessT 0 = 3 := linearSeqT_zero 3 2 3 4 (by norm_num)
  have h1 : witnessT 1 = 4 := linearSeqT_one 3 2 3 4 (by norm_num)
  have h2 : witnessT 2 = 6 := by rw [witnessT_def, linearSeqT_two]; norm_num
  have h3 : witnessT 3 = 10 := by rw [witnessT_def, linearSeqT_three]; norm_num
  have h4 : witnessT 4 = 18 := by
    have hr := linearSeqT_add_two (3 : ℝ) 2 3 4 (by norm_num) 2
    change witnessT 4 = 3 * witnessT 3 - 2 * witnessT 2 at hr; rw [hr, h3, h2]; norm_num
  have hm1 : witnessT (-1) = 5 / 2 := by
    have hr := linearSeqT_add_two (3 : ℝ) 2 3 4 (by norm_num) (-1)
    change witnessT 1 = 3 * witnessT 0 - 2 * witnessT (-1) at hr; rw [h1, h0] at hr; linarith
  exact ⟨hm1, h0, h1, h2, h3, h4⟩

/-- Concrete verification of `iteratedDeriv_volterraTau_zero` on `(witnessT, witnessB)`. -/
theorem witnessTau_iteratedDeriv (n : ℤ) (r : ℕ) :
    iteratedDeriv r (fun x ↦ (witnessT n - witnessT (n - 1) * witnessB x) *
        Real.exp ((n : ℝ) * x)) 0 =
      tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) n r :=
  iteratedDeriv_volterraTau_zero witnessT n
    ((contDiffAt_infty_of_hasDerivAt_riccati witnessB_ode_nhds).of_le (by simp)) witnessB_zero

/-- Concrete verification of `(X^2 - 3 X + 2)^{r + 1}` on `(witnessT, witnessB)`, $r = 1, 2, 3$. -/
theorem witnessTau_recurrence_one_two_three (n : ℤ) :
    (∑ j ∈ Finset.range 5, ((charPoly (3 : ℝ) 2) ^ 2).coeff j *
        tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) (n + j) 1 = 0) ∧
      (∑ j ∈ Finset.range 7, ((charPoly (3 : ℝ) 2) ^ 3).coeff j *
        tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) (n + j) 2 = 0) ∧
      (∑ j ∈ Finset.range 9, ((charPoly (3 : ℝ) 2) ^ 4).coeff j *
        tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) (n + j) 3 = 0) :=
  ⟨tauMaclaurinCoeff_charPoly_pow_annihilates 3 2 3 4 (by norm_num) _ 1 n,
    tauMaclaurinCoeff_charPoly_pow_annihilates 3 2 3 4 (by norm_num) _ 2 n,
    tauMaclaurinCoeff_charPoly_pow_annihilates 3 2 3 4 (by norm_num) _ 3 n⟩

/-- Sharpness (negative check): exponent $r$ fails on `(witnessT, witnessB)` at $r = 1$ ($2 \ne 0$)
and $r = 2$ ($12 \ne 0$). -/
theorem witnessTau_exponent_sharp :
    (∑ j ∈ Finset.range 3, ((charPoly (3 : ℝ) 2) ^ 1).coeff j *
        tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) (1 + j) 1 ≠ 0) ∧
      (∑ j ∈ Finset.range 5, ((charPoly (3 : ℝ) 2) ^ 2).coeff j *
        tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) (0 + j) 2 ≠ 0) := by
  obtain ⟨hm1, h0, h1, h2, h3, h4⟩ := witnessT_values
  obtain ⟨_, hb1, hb2⟩ := witnessB_iteratedDeriv_zero_to_two
  have hτ1 : ∀ n : ℤ, tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) n 1 =
      (n : ℝ) * witnessT n - 3 * witnessT (n - 1) := fun n ↦ by rw [tauMaclaurinCoeff_one, hb1]
  have hτ2 : ∀ n : ℤ, tauMaclaurinCoeff witnessT (fun m ↦ iteratedDeriv m witnessB 0) n 2 =
      (n : ℝ) ^ 2 * witnessT n - (6 * (n : ℝ) - 27 / 2) * witnessT (n - 1) := fun n ↦ by
    rw [tauMaclaurinCoeff_two, hb1, hb2]; ring
  constructor
  · rw [pow_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, charPoly_def]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.cast_zero, add_zero, Nat.cast_one,
      Nat.cast_ofNat, hτ1]; norm_num [h0, h1, h2, h3]
  · rw [coeff_charPoly_sq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Nat.cast_zero,
      zero_add, Nat.cast_one, Nat.cast_ofNat, hτ2]; norm_num [hm1, h0, h1, h2, h3, h4]

end Witness

end Papers.arxiv_2307_05866
