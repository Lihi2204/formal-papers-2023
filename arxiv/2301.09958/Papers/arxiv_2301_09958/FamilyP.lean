module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Hu, "Algebraic automatic continued
   fractions in characteristic $2$ II", arXiv:2301.09958 (v1), https://arxiv.org/abs/2301.09958.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2301_09958.AlgebraicDegree
public import Papers.arxiv_2301_09958.LaurentSeriesCF
public import Papers.arxiv_2301_09958.MvLaurentSeries
public import Papers.arxiv_2301_09958.WordFamilies

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Automatic Family $\mathcal{P}$ and Algebraicity of Its Continued Fractions

This module formalizes Section 2 and Theorem 1.1 of Yining Hu, *Algebraic automatic continued
fractions in characteristic $2$ II* (`arXiv:2301.09958v1`), under standard Lean axioms.
Starting from generic characteristic-$2$ matrix recurrences $(m_n, b_n, d_n, l_n, L_n)$ over an
arbitrary commutative ring (and field) of characteristic $2$, we specialize to the multivariate
Laurent series ring $\mathbb{F}_2((A))$, establish the convergence of the period-subsequence
matrices $(m_{kn})_k$, derive the Frobenius equations for the series $H_0$ and $H_j$, and prove
that $\mathrm{CF}(\mathcal{P}(W_0, \varepsilon))$ is algebraic over $\mathbb{F}_2(A)$ of degree
at most $2^n$ whenever $\varepsilon$ has positive period $n$.

## Main declarations

- `Papers.«arxiv-2301.09958».pdRingMat`, `Papers.«arxiv-2301.09958».pdRingB`,
  `Papers.«arxiv-2301.09958».pdRingD`, `Papers.«arxiv-2301.09958».pdRingSmallL`,
  `Papers.«arxiv-2301.09958».pdRingBigL`: generic matrix recurrence, denominator-free expansion
  `pdRingMat_eq_sum_noDiv`, unit-ring expansion `pdRingMat_eq_bigL_smul_add_sum_of_isUnit`, and
  periodicity identities `pdRingSmallL_add_period` and `pdRingBigL_add_period` over any
  commutative ring of characteristic $2$.
- `Papers.«arxiv-2301.09958».pdMat`, `Papers.«arxiv-2301.09958».pdB`,
  `Papers.«arxiv-2301.09958».pdD`, `Papers.«arxiv-2301.09958».pdSmallL`,
  `Papers.«arxiv-2301.09958».pdBigL`: field-level characteristic-$2$ matrix recurrence, with
  `pdMat_eq_bigL_smul_add_sum`, `pdSmallL_add_period`, and `pdBigL_add_period`.
- `Papers.«arxiv-2301.09958».pdSeriesMat`, `Papers.«arxiv-2301.09958».pdSeriesBigL`,
  `Papers.«arxiv-2301.09958».pdSeriesH`,
  `Papers.«arxiv-2301.09958».exists_tendsto_pdSeriesMat_mul_period`: specialization to
  $\mathbb{F}_2((A))$, valuation and unit properties, period-subsequence convergence of
  $m_{kn}$ to $f \cdot (m_0 + \sum_{j=0}^{n-1} H_j b_j)$, and exact Frobenius equations for $H_0$
  and $H_j$.
- `Papers.«arxiv-2301.09958».isAlgebraic_cf_seqP`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_of_mem_familyP`,
  `Papers.«arxiv-2301.09958».isAlgebraic_ringInverse_cf_seqP`,
  `Papers.«arxiv-2301.09958».exists_polynomial_annihilating_cf_seqP`,
  `Papers.«arxiv-2301.09958».isAlgebraic_cf_huPeriodDoubling`: algebraicity of degree at most
  $2^n$ over $\mathbb{F}_2(A)$ for $\mathrm{CF}(\mathcal{P}(W_0, \varepsilon))$ and its
  reciprocal, direct polynomial annihilation over $\mathbb{F}_2[A]$, and specialization to the
  period-doubling sequence $\mathbf{p}$.

## Source correspondence

In `article3.tex` (`arXiv:2301.09958v1`):
- Section 2 (lines 311–335): matrix recurrence `pdMat` / `pdRingMat`, auxiliary matrices `pdB`,
  determinants `pdD`, scalars `pdSmallL` ($l_n$), and products `pdBigL` ($L_n$).
- Lemma 2.1 (`\label{pd2:lem1}`, lines 336–371): `pdMat_eq_bigL_smul_add_sum`, `pdMat_eq_sum_noDiv`.
- Lemma 2.2 (`\label{pd2:lem2}`, lines 374–412): `pdSmallL_add_period`, `pdBigL_add_period`.
- Lemma 2.3 (`\label{pd2:lem3}`, lines 416–441): `exists_tendsto_pdSeriesMat_mul_period`.
- Theorem 1.1 (`\label{thm:pd2}`, lines 262–266, 444–488): `isAlgebraic_cf_seqP`.
-/

public section

open scoped HahnSeries Matrix Polynomial

namespace Papers.arxiv_2301_09958

section RingCore

private lemma add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) (m : ℕ) :
    (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_comm 2, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma periodic_mul {α : Type*} {f : ℕ → α} {n : ℕ} (h : Function.Periodic f n)
    (k : ℕ) : Function.Periodic f (k * n) := by
  intro j
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h (j + k * n), ih]

private lemma periodic_nat_mul_add {α : Type*} {f : ℕ → α} {n : ℕ} (h : Function.Periodic f n)
    (k i : ℕ) : f (k * n + i) = f i := by
  simpa [Nat.add_comm] using (periodic_mul h k) i

private lemma sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k n : ℕ) :
    (∑ t ∈ Finset.range (k * n), f t) =
      ∑ j ∈ Finset.range n, ∑ q ∈ Finset.range k, f (q * n + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_range_succ]

/-- Generic $2 \times 2$ matrix recurrence $m_{n+1} = m_n S(x_n) m_n$ over a ring $R$. -/
def pdRingMat {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) :
    ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => m₀
  | n + 1 => pdRingMat m₀ x n * cfInvStepMat (x n) * pdRingMat m₀ x n

@[simp, grind =] theorem pdRingMat_zero {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) : pdRingMat m₀ x 0 = m₀ := by rfl

@[simp, grind =] theorem pdRingMat_succ {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (n : ℕ) :
    pdRingMat m₀ x (n + 1) = pdRingMat m₀ x n * cfInvStepMat (x n) * pdRingMat m₀ x n := by rfl

/-- Auxiliary matrix $b_n = \begin{pmatrix} 0 & x_n \\ x_n & 1 \end{pmatrix}$ over $R$. -/
def pdRingB {R : Type*} [Zero R] [One R] (x : ℕ → R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, x n], ![x n, 1]]

@[simp, grind =] theorem pdRingB_00 {R : Type*} [Zero R] [One R] (x : ℕ → R) (n : ℕ) :
    pdRingB x n 0 0 = 0 := by rfl
@[simp, grind =] theorem pdRingB_01 {R : Type*} [Zero R] [One R] (x : ℕ → R) (n : ℕ) :
    pdRingB x n 0 1 = x n := by rfl
@[simp, grind =] theorem pdRingB_10 {R : Type*} [Zero R] [One R] (x : ℕ → R) (n : ℕ) :
    pdRingB x n 1 0 = x n := by rfl
@[simp, grind =] theorem pdRingB_11 {R : Type*} [Zero R] [One R] (x : ℕ → R) (n : ℕ) :
    pdRingB x n 1 1 = 1 := by rfl

/-- Determinant $d_n = \det(m_n)$ over a commutative ring $R$. -/
def pdRingD {R : Type*} [CommRing R] (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (n : ℕ) : R :=
  (pdRingMat m₀ x n).det

@[simp, grind =] theorem pdRingD_zero {R : Type*} [CommRing R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) : pdRingD m₀ x 0 = m₀.det := by rfl

@[simp, grind =] theorem pdRingD_succ {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (n : ℕ) :
    pdRingD m₀ x (n + 1) = pdRingD m₀ x n ^ 2 * x n ^ 2 := by
  simp only [pdRingD, pdRingMat_succ, Matrix.det_mul, det_cfInvStepMat, CharTwo.neg_eq]; ring

/-- Scalar sequence $l_n = (m_{n,0,1} + m_{n,1,0}) x_n + m_{n,0,0}$ over a ring $R$. -/
def pdRingSmallL {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (n : ℕ) : R :=
  (pdRingMat m₀ x n 0 1 + pdRingMat m₀ x n 1 0) * x n + pdRingMat m₀ x n 0 0

/-- Cumulative product $L_0 = 1$, $L_{n+1} = L_n \cdot l_n$ over a ring $R$. -/
def pdRingBigL {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => pdRingBigL m₀ x n * pdRingSmallL m₀ x n

@[simp, grind =] theorem pdRingBigL_zero {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) : pdRingBigL m₀ x 0 = 1 := by rfl

@[simp, grind =] theorem pdRingBigL_succ {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (n : ℕ) :
    pdRingBigL m₀ x (n + 1) = pdRingBigL m₀ x n * pdRingSmallL m₀ x n := by rfl

theorem pdRingBigL_eq_prod_range {R : Type*} [CommRing R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (n : ℕ) : pdRingBigL m₀ x n = ∏ i ∈ Finset.range n, pdRingSmallL m₀ x i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pdRingBigL_succ, ih, Finset.prod_range_succ]

private lemma pdRingMat_shift {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R)
    (m k : ℕ) : pdRingMat (pdRingMat m₀ x m) (fun i ↦ x (m + i)) k = pdRingMat m₀ x (m + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pdRingMat_succ, ih, Nat.add_succ, pdRingMat_succ]

private lemma pdRingMat_shift_one {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (k : ℕ) :
    pdRingMat (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) k = pdRingMat m₀ x (k + 1) := by
  have hfn : (fun i ↦ x (i + 1)) = fun i ↦ x (1 + i) :=
    funext fun i ↦ congrArg x (Nat.add_comm i 1)
  rw [hfn, pdRingMat_shift, Nat.add_comm]

private lemma pdRingD_shift_one {R : Type*} [CommRing R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (k : ℕ) :
    pdRingD (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) k = pdRingD m₀ x (k + 1) := by
  simp only [pdRingD, pdRingMat_shift_one]

private lemma pdRingSmallL_shift_one {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (k : ℕ) :
    pdRingSmallL (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) k = pdRingSmallL m₀ x (k + 1) := by
  simp only [pdRingSmallL, pdRingMat_shift_one]

private lemma pdRingBigL_shift_one {R : Type*} [Ring R] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) (k : ℕ) :
    pdRingSmallL m₀ x 0 * pdRingBigL (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) k =
      pdRingBigL m₀ x (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pdRingBigL_succ, ← mul_assoc, ih, pdRingSmallL_shift_one]; rfl

/-- One-step polynomial identity `m₁ = l₀ • m₀ + d₀ • b₀` over a characteristic-$2$ ring. -/
theorem pdRingMat_one {R : Type*} [CommRing R] [CharP R 2] (m₀ : Matrix (Fin 2) (Fin 2) R)
    (x : ℕ → R) :
    pdRingMat m₀ x 1 = pdRingSmallL m₀ x 0 • m₀ + pdRingD m₀ x 0 • pdRingB x 0 := by
  ext i j
  simp only [pdRingMat_succ, pdRingMat_zero, pdRingSmallL, pdRingD_zero, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pdRingB, Matrix.mul_apply, Fin.sum_univ_two,
    cfInvStepMat_00, cfInvStepMat_01, cfInvStepMat_10, cfInvStepMat_11, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  fin_cases i <;> fin_cases j <;>
    { dsimp; rw [← CharTwo.add_eq_zero]; ring_nf
      simp only [CharTwo.two_eq_zero, mul_zero, add_zero] }

/-- Denominator-free matrix expansion over any commutative ring of characteristic $2$:
$m_n = L_n m_0 + \sum_{j=0}^{n-1} d_j (\prod_{i=j+1}^{n-1} l_i) b_j$. -/
theorem pdRingMat_eq_sum_noDiv {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (n : ℕ) :
    pdRingMat m₀ x n =
      pdRingBigL m₀ x n • m₀ +
        ∑ j ∈ Finset.range n,
          (pdRingD m₀ x j * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i) •
            pdRingB x j := by
  induction n generalizing m₀ x with
  | zero => simp
  | succ n ih =>
    let m'₀ := pdRingMat m₀ x 1
    let x' : ℕ → R := fun i ↦ x (i + 1)
    have hstep := ih m'₀ x'
    rw [← pdRingMat_shift_one m₀ x n, hstep]
    conv_lhs =>
      arg 1; arg 2
      rw [show m'₀ = pdRingSmallL m₀ x 0 • m₀ + pdRingD m₀ x 0 • pdRingB x 0 from
        pdRingMat_one m₀ x]
    rw [smul_add, smul_smul, smul_smul,
      mul_comm (pdRingBigL m'₀ x' n) (pdRingSmallL m₀ x 0), pdRingBigL_shift_one m₀ x n]
    have hbig : pdRingBigL m'₀ x' n = ∏ i ∈ Finset.Ico 1 (n + 1), pdRingSmallL m₀ x i := by
      rw [pdRingBigL_eq_prod_range, ← Finset.prod_Ico_add' (fun i ↦ pdRingSmallL m₀ x i) 0 n 1,
        Nat.Ico_zero_eq_range]
      exact Finset.prod_congr rfl fun i _ ↦ pdRingSmallL_shift_one m₀ x i
    have hsum_shift :
        (∑ j ∈ Finset.range n,
          (pdRingD m'₀ x' j * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m'₀ x' i) •
            pdRingB x' j) =
          ∑ j ∈ Finset.range n,
            (pdRingD m₀ x (j + 1) * ∏ i ∈ Finset.Ico (j + 2) (n + 1), pdRingSmallL m₀ x i) •
              pdRingB x (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod : (∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m'₀ x' i) =
          ∏ i ∈ Finset.Ico (j + 2) (n + 1), pdRingSmallL m₀ x i := by
        rw [show j + 2 = (j + 1) + 1 by rfl,
          ← Finset.prod_Ico_add' (fun i ↦ pdRingSmallL m₀ x i) (j + 1) n 1]
        exact Finset.prod_congr rfl fun i _ ↦ pdRingSmallL_shift_one m₀ x i
      rw [pdRingD_shift_one, hprod]; rfl
    rw [hbig, hsum_shift, mul_comm _ (pdRingD m₀ x 0), add_assoc]
    congr 1
    rw [Finset.sum_range_succ'
      (fun j ↦ (pdRingD m₀ x j * ∏ i ∈ Finset.Ico (j + 1) (n + 1), pdRingSmallL m₀ x i) •
        pdRingB x j) n]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [add_comm (∑ j ∈ Finset.range n, _)]

/-- Unit-ring expansion of `pdRingMat m₀ x n` using `Ring.inverse (pdRingBigL m₀ x (j + 1))`. -/
theorem pdRingMat_eq_bigL_smul_add_sum_of_isUnit {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (n : ℕ)
    (hu : ∀ j < n, IsUnit (pdRingSmallL m₀ x j)) :
    pdRingMat m₀ x n =
      pdRingBigL m₀ x n •
        (m₀ + ∑ j ∈ Finset.range n,
          (pdRingD m₀ x j * Ring.inverse (pdRingBigL m₀ x (j + 1))) • pdRingB x j) := by
  have huBig : ∀ k ≤ n, IsUnit (pdRingBigL m₀ x k) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pdRingBigL_succ]; exact (ih (Nat.le_of_succ_le hk)).mul (hu k hk)
  rw [pdRingMat_eq_sum_noDiv, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [smul_smul]; congr 1
  have hsplit : pdRingBigL m₀ x n =
      pdRingBigL m₀ x (j + 1) * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i := by
    rw [pdRingBigL_eq_prod_range, pdRingBigL_eq_prod_range, Finset.prod_range_mul_prod_Ico _ hjn]
  have hcancel := Ring.mul_inverse_cancel _ (huBig (j + 1) hjn)
  rw [hsplit]
  calc
    pdRingD m₀ x j * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i
        = (pdRingBigL m₀ x (j + 1) * Ring.inverse (pdRingBigL m₀ x (j + 1))) *
            (pdRingD m₀ x j * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i) := by
          rw [hcancel, one_mul]
    _ = pdRingBigL m₀ x (j + 1) * (∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i) *
          (pdRingD m₀ x j * Ring.inverse (pdRingBigL m₀ x (j + 1))) := by ring

private def pdSmallLFunctional {R : Type*} [Ring R] (y : R) (M : Matrix (Fin 2) (Fin 2) R) : R :=
  (M 0 1 + M 1 0) * y + M 0 0

private lemma pdSmallLFunctional_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (y : R) (f : ι → Matrix (Fin 2) (Fin 2) R) :
    pdSmallLFunctional y (∑ i ∈ s, f i) = ∑ i ∈ s, pdSmallLFunctional y (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pdSmallLFunctional]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [pdSmallLFunctional, Matrix.add_apply]; ring

private lemma pdRingSmallL_period {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n) :
    pdRingSmallL m₀ x n = pdRingBigL m₀ x n * pdRingSmallL m₀ x 0 := by
  have hxn : x n = x 0 := by simpa using hper 0
  change pdSmallLFunctional (x n) (pdRingMat m₀ x n) =
    pdRingBigL m₀ x n * pdSmallLFunctional (x 0) m₀
  rw [hxn, pdRingMat_eq_sum_noDiv]
  have hadd : ∀ A B : Matrix (Fin 2) (Fin 2) R,
      pdSmallLFunctional (x 0) (A + B) =
        pdSmallLFunctional (x 0) A + pdSmallLFunctional (x 0) B := fun A B ↦ by
    simp only [pdSmallLFunctional, Matrix.add_apply]; ring
  have hsmul : ∀ (c : R) (A : Matrix (Fin 2) (Fin 2) R),
      pdSmallLFunctional (x 0) (c • A) = c * pdSmallLFunctional (x 0) A := fun c A ↦ by
    simp only [pdSmallLFunctional, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hadd, hsmul, pdSmallLFunctional_sum]
  have hsum0 : ∑ j ∈ Finset.range n,
      pdSmallLFunctional (x 0)
        ((pdRingD m₀ x j * ∏ i ∈ Finset.Ico (j + 1) n, pdRingSmallL m₀ x i) •
          pdRingB x j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [hsmul]; simp [pdSmallLFunctional, CharTwo.add_self_eq_zero]
  rw [hsum0, add_zero]

private lemma pdRingBigL_shift_one_period_sq {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n) :
    pdRingBigL (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) n = pdRingBigL m₀ x n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pdRingBigL_eq_prod_range, Finset.prod_range_succ]
    have hprod :
        (∏ i ∈ Finset.range m, pdRingSmallL (pdRingMat m₀ x 1) (fun i ↦ x (i + 1)) i) =
          ∏ i ∈ Finset.range m, pdRingSmallL m₀ x (i + 1) :=
      Finset.prod_congr rfl fun i _ ↦ pdRingSmallL_shift_one m₀ x i
    rw [hprod, pdRingSmallL_shift_one, pdRingSmallL_period m₀ hper]
    have hbig : pdRingBigL m₀ x (m + 1) =
        pdRingSmallL m₀ x 0 * ∏ i ∈ Finset.range m, pdRingSmallL m₀ x (i + 1) := by
      rw [pdRingBigL_eq_prod_range, Finset.prod_range_succ']; ring
    calc
      (∏ i ∈ Finset.range m, pdRingSmallL m₀ x (i + 1)) *
          (pdRingBigL m₀ x (m + 1) * pdRingSmallL m₀ x 0)
          = pdRingBigL m₀ x (m + 1) *
              (pdRingSmallL m₀ x 0 * ∏ i ∈ Finset.range m, pdRingSmallL m₀ x (i + 1)) := by ring
      _ = pdRingBigL m₀ x (m + 1) ^ 2 := by rw [← hbig, sq]

/-- Period-shift identity for `pdRingSmallL` over any commutative ring of characteristic $2$:
$l_{n+j} = L_n^{2^j} l_j$. -/
theorem pdRingSmallL_add_period {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (j : ℕ) : pdRingSmallL m₀ x (n + j) = pdRingBigL m₀ x n ^ (2 ^ j) * pdRingSmallL m₀ x j := by
  induction j generalizing m₀ x with
  | zero => simpa using pdRingSmallL_period m₀ hper
  | succ j ih =>
    let m'₀ := pdRingMat m₀ x 1
    let x' : ℕ → R := fun i ↦ x (i + 1)
    have hper' : Function.Periodic x' n := fun k ↦ by
      dsimp only [x']; rw [Nat.add_right_comm, hper]
    rw [← Nat.add_assoc, ← pdRingSmallL_shift_one m₀ x (n + j), ih m'₀ hper',
      pdRingBigL_shift_one_period_sq m₀ hper, pdRingSmallL_shift_one, ← pow_mul, pow_succ',
      mul_comm 2]

/-- Period-shift identity for `pdRingBigL` over any commutative ring of characteristic $2$:
$L_{n+j} = L_n^{2^j} L_j$. -/
theorem pdRingBigL_add_period {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (j : ℕ) : pdRingBigL m₀ x (n + j) = pdRingBigL m₀ x n ^ (2 ^ j) * pdRingBigL m₀ x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pdRingBigL_succ, ih, pdRingSmallL_add_period m₀ hper j, pdRingBigL_succ]
    have hpow : pdRingBigL m₀ x n ^ (2 ^ j) * pdRingBigL m₀ x n ^ (2 ^ j) =
        pdRingBigL m₀ x n ^ (2 ^ (j + 1)) := by rw [← pow_add, pow_succ', two_mul]
    calc
      pdRingBigL m₀ x n ^ (2 ^ j) * pdRingBigL m₀ x j *
          (pdRingBigL m₀ x n ^ (2 ^ j) * pdRingSmallL m₀ x j)
          = (pdRingBigL m₀ x n ^ (2 ^ j) * pdRingBigL m₀ x n ^ (2 ^ j)) *
              (pdRingBigL m₀ x j * pdRingSmallL m₀ x j) := by ring
      _ = pdRingBigL m₀ x n ^ (2 ^ (j + 1)) * (pdRingBigL m₀ x j * pdRingSmallL m₀ x j) := by
        rw [hpow]

private lemma pdRingBigL_mul_period_add {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (k r : ℕ) :
    pdRingBigL m₀ x (k * n + r) = pdRingBigL m₀ x (k * n) ^ (2 ^ r) * pdRingBigL m₀ x r :=
  pdRingBigL_add_period m₀ (periodic_mul hper k) r

private lemma pdRingBigL_mul_period_add_succ_mul {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (k j : ℕ) :
    pdRingBigL m₀ x (k * n + j + 1) * pdRingBigL m₀ x 1 ^ (2 ^ j) =
      pdRingBigL m₀ x (k * n + 1) ^ (2 ^ j) * pdRingBigL m₀ x (j + 1) := by
  have h1 : pdRingBigL m₀ x (k * n + j + 1) =
      pdRingBigL m₀ x (k * n) ^ (2 ^ (j + 1)) * pdRingBigL m₀ x (j + 1) := by
    rw [Nat.add_assoc]; exact pdRingBigL_mul_period_add m₀ hper k (j + 1)
  have h2 : pdRingBigL m₀ x (k * n + 1) = pdRingBigL m₀ x (k * n) ^ 2 * pdRingBigL m₀ x 1 := by
    simpa using pdRingBigL_mul_period_add m₀ hper k 1
  rw [h1, h2, mul_pow, ← pow_mul, pow_succ', mul_comm 2]; ring

private lemma pdRingBigL_succ_mul_period_succ_mul {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (k : ℕ) :
    pdRingBigL m₀ x ((k + 1) * n + 1) * pdRingBigL m₀ x 1 ^ (2 ^ n) =
      pdRingBigL m₀ x (k * n + 1) ^ (2 ^ n) * pdRingBigL m₀ x (n + 1) := by
  have hkn1 : pdRingBigL m₀ x (k * n + 1) = pdRingBigL m₀ x (k * n) ^ 2 * pdRingBigL m₀ x 1 := by
    simpa using pdRingBigL_mul_period_add m₀ hper k 1
  have hn1 : pdRingBigL m₀ x (n + 1) = pdRingBigL m₀ x n ^ 2 * pdRingBigL m₀ x 1 := by
    simpa using pdRingBigL_add_period m₀ hper 1
  have hsucc : pdRingBigL m₀ x ((k + 1) * n + 1) =
      (pdRingBigL m₀ x (k * n) ^ (2 ^ n) * pdRingBigL m₀ x n) ^ 2 * pdRingBigL m₀ x 1 := by
    have h1 := pdRingBigL_mul_period_add m₀ hper (k + 1) 1
    rw [Nat.succ_mul, pdRingBigL_mul_period_add m₀ hper k n] at h1
    simpa [Nat.succ_mul] using h1
  rw [hsucc, hkn1, hn1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ', mul_comm (2 ^ n) 2]
  ring

private lemma pdRingD_add {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) (x : ℕ → R) (m r : ℕ) :
    pdRingD m₀ x (m + r) =
      pdRingD m₀ x m ^ (2 ^ r) * ∏ i ∈ Finset.range r, x (m + i) ^ (2 ^ (r - i)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, pdRingD_succ, ih, mul_pow, ← pow_mul, ← Finset.prod_pow, mul_assoc,
      show 2 ^ r * 2 = 2 ^ (r + 1) by rw [pow_succ]]
    congr 1
    rw [Finset.prod_range_succ, show r + 1 - r = 1 by omega, pow_one]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i < r := Finset.mem_range.mp hi
    rw [← pow_mul, show r + 1 - i = (r - i) + 1 by omega, pow_succ]

private lemma pdRingD_succ_mul_period {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (k : ℕ) :
    pdRingD m₀ x ((k + 1) * n) =
      pdRingD m₀ x (k * n) ^ (2 ^ n) * ∏ i ∈ Finset.range n, x i ^ (2 ^ (n - i)) := by
  rw [Nat.succ_mul, pdRingD_add]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [periodic_nat_mul_add hper k i])

private lemma pdRingD_mul_period_add_mul_zero {R : Type*} [CommRing R] [CharP R 2]
    (m₀ : Matrix (Fin 2) (Fin 2) R) {x : ℕ → R} {n : ℕ} (hper : Function.Periodic x n)
    (k j : ℕ) :
    pdRingD m₀ x (k * n + j) * pdRingD m₀ x 0 ^ (2 ^ j) =
      pdRingD m₀ x (k * n) ^ (2 ^ j) * pdRingD m₀ x j := by
  have h1 : pdRingD m₀ x (k * n + j) =
      pdRingD m₀ x (k * n) ^ (2 ^ j) * ∏ i ∈ Finset.range j, x i ^ (2 ^ (j - i)) := by
    rw [pdRingD_add]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [periodic_nat_mul_add hper k i])
  have h2 : pdRingD m₀ x j =
      pdRingD m₀ x 0 ^ (2 ^ j) * ∏ i ∈ Finset.range j, x i ^ (2 ^ (j - i)) := by
    simpa using pdRingD_add m₀ x 0 j
  rw [h1, h2]; ring

end RingCore

section FieldCore

variable {K : Type*} [Field K]

/-- Matrix recurrence $m_{n+1} = m_n S(\varepsilon_n^{-1}) m_n$ over a field $K$. -/
def pdMat (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => m₀
  | n + 1 => pdMat m₀ ε n * cfInvStepMat (ε n)⁻¹ * pdMat m₀ ε n

@[simp, grind =] theorem pdMat_zero (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) :
    pdMat m₀ ε 0 = m₀ := by rfl

@[simp, grind =] theorem pdMat_succ (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdMat m₀ ε (n + 1) = pdMat m₀ ε n * cfInvStepMat (ε n)⁻¹ * pdMat m₀ ε n := by rfl

/-- Auxiliary matrix $b_n = \begin{pmatrix} 0 & \varepsilon_n^{-1} \\ \varepsilon_n^{-1} & 1
\end{pmatrix}$ over a field $K$. -/
def pdB (ε : ℕ → K) (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, (ε n)⁻¹], ![(ε n)⁻¹, 1]]

@[simp, grind =] theorem pdB_00 (ε : ℕ → K) (n : ℕ) : pdB ε n 0 0 = 0 := by rfl
@[simp, grind =] theorem pdB_01 (ε : ℕ → K) (n : ℕ) : pdB ε n 0 1 = (ε n)⁻¹ := by rfl
@[simp, grind =] theorem pdB_10 (ε : ℕ → K) (n : ℕ) : pdB ε n 1 0 = (ε n)⁻¹ := by rfl
@[simp, grind =] theorem pdB_11 (ε : ℕ → K) (n : ℕ) : pdB ε n 1 1 = 1 := by rfl

/-- Determinant $d_n = \det(m_n)$ over a field $K$. -/
def pdD (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) : K := (pdMat m₀ ε n).det

@[simp, grind =] theorem pdD_zero (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) :
    pdD m₀ ε 0 = m₀.det := by rfl

/-- Scalar sequence $l_n = (m_{n,0,1} + m_{n,1,0}) / \varepsilon_n + m_{n,0,0}$ over a field $K$. -/
def pdSmallL (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) : K :=
  (pdMat m₀ ε n 0 1 + pdMat m₀ ε n 1 0) / ε n + pdMat m₀ ε n 0 0

/-- Cumulative product $L_0 = 1$, $L_{n+1} = L_n \cdot l_n$ over a field $K$. -/
def pdBigL (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => pdBigL m₀ ε n * pdSmallL m₀ ε n

@[simp, grind =] theorem pdBigL_zero (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) :
    pdBigL m₀ ε 0 = 1 := by rfl

@[simp, grind =] theorem pdBigL_succ (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdBigL m₀ ε (n + 1) = pdBigL m₀ ε n * pdSmallL m₀ ε n := by rfl

private lemma pdMat_eq_pdRingMat (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdMat m₀ ε n = pdRingMat m₀ (fun k ↦ (ε k)⁻¹) n := by
  induction n with | zero => rfl | succ n ih => rw [pdMat_succ, pdRingMat_succ, ih]

private lemma pdB_eq_pdRingB (ε : ℕ → K) (n : ℕ) : pdB ε n = pdRingB (fun k ↦ (ε k)⁻¹) n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pdD_eq_pdRingD (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdD m₀ ε n = pdRingD m₀ (fun k ↦ (ε k)⁻¹) n := by
  simp only [pdD, pdRingD, pdMat_eq_pdRingMat]

private lemma pdSmallL_eq_pdRingSmallL (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdSmallL m₀ ε n = pdRingSmallL m₀ (fun k ↦ (ε k)⁻¹) n := by
  simp only [pdSmallL, pdRingSmallL, pdMat_eq_pdRingMat, div_eq_mul_inv]

private lemma pdBigL_eq_pdRingBigL (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdBigL m₀ ε n = pdRingBigL m₀ (fun k ↦ (ε k)⁻¹) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pdBigL_succ, pdRingBigL_succ, ih, pdSmallL_eq_pdRingSmallL]

variable [CharP K 2]

/-- Step recurrence for `pdD` over a field of characteristic $2$:
$d_{n+1} = d_n^2 / \varepsilon_n^2$. -/
@[simp, grind =] theorem pdD_succ (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdD m₀ ε (n + 1) = pdD m₀ ε n ^ 2 * ((ε n)⁻¹) ^ 2 := by
  rw [pdD_eq_pdRingD, pdRingD_succ, pdD_eq_pdRingD]

/-- Base polynomial identity `pdMat m₀ ε 1 = pdSmallL m₀ ε 0 • m₀ + pdD m₀ ε 0 • pdB ε 0`
in characteristic $2$. -/
theorem pdMat_one (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) :
    pdMat m₀ ε 1 = pdSmallL m₀ ε 0 • m₀ + pdD m₀ ε 0 • pdB ε 0 := by
  rw [pdMat_eq_pdRingMat, pdSmallL_eq_pdRingSmallL, pdD_eq_pdRingD, pdB_eq_pdRingB]
  exact pdRingMat_one m₀ (fun k ↦ (ε k)⁻¹)

/-- Denominator-free matrix expansion over any field of characteristic $2$. -/
theorem pdMat_eq_sum_noDiv (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ) :
    pdMat m₀ ε n =
      pdBigL m₀ ε n • m₀ +
        ∑ j ∈ Finset.range n,
          (pdD m₀ ε j * ∏ i ∈ Finset.Ico (j + 1) n, pdSmallL m₀ ε i) • pdB ε j := by
  simp only [pdMat_eq_pdRingMat, pdBigL_eq_pdRingBigL, pdD_eq_pdRingD, pdSmallL_eq_pdRingSmallL,
    pdB_eq_pdRingB]
  exact pdRingMat_eq_sum_noDiv m₀ (fun k ↦ (ε k)⁻¹) n

/-- Matrix expansion over a characteristic-$2$ field assuming all small factors $l_j$ ($j < n$)
are nonzero: $m_n = L_n (m_0 + \sum_{j=0}^{n-1} (d_j / L_{j+1}) b_j)$. -/
theorem pdMat_eq_bigL_smul_add_sum (m₀ : Matrix (Fin 2) (Fin 2) K) (ε : ℕ → K) (n : ℕ)
    (hL : ∀ j < n, pdSmallL m₀ ε j ≠ 0) :
    pdMat m₀ ε n =
      pdBigL m₀ ε n •
        (m₀ + ∑ j ∈ Finset.range n, (pdD m₀ ε j / pdBigL m₀ ε (j + 1)) • pdB ε j) := by
  have hu : ∀ j < n, IsUnit (pdRingSmallL m₀ (fun k ↦ (ε k)⁻¹) j) := fun j hj ↦ by
    rw [← pdSmallL_eq_pdRingSmallL]; exact (hL j hj).isUnit
  have hring := pdRingMat_eq_bigL_smul_add_sum_of_isUnit m₀ (fun k ↦ (ε k)⁻¹) n hu
  simp only [← pdMat_eq_pdRingMat, ← pdBigL_eq_pdRingBigL, ← pdD_eq_pdRingD, ← pdB_eq_pdRingB,
    Ring.inverse_eq_inv', ← div_eq_mul_inv] at hring
  exact hring

/-- Period-shift identity for `pdSmallL` over a characteristic-$2$ field:
$l_{n+j} = L_n^{2^j} l_j$. -/
theorem pdSmallL_add_period (m₀ : Matrix (Fin 2) (Fin 2) K) {ε : ℕ → K} {n : ℕ}
    (hper : Function.Periodic ε n) (j : ℕ) :
    pdSmallL m₀ ε (n + j) = pdBigL m₀ ε n ^ (2 ^ j) * pdSmallL m₀ ε j := by
  have hper' : Function.Periodic (fun k ↦ (ε k)⁻¹) n := fun k ↦ by dsimp only; rw [hper k]
  simp only [pdSmallL_eq_pdRingSmallL, pdBigL_eq_pdRingBigL]
  exact pdRingSmallL_add_period m₀ hper' j

/-- Period-shift identity for `pdBigL` over a characteristic-$2$ field:
$L_{n+j} = L_n^{2^j} L_j$. -/
theorem pdBigL_add_period (m₀ : Matrix (Fin 2) (Fin 2) K) {ε : ℕ → K} {n : ℕ}
    (hper : Function.Periodic ε n) (j : ℕ) :
    pdBigL m₀ ε (n + j) = pdBigL m₀ ε n ^ (2 ^ j) * pdBigL m₀ ε j := by
  have hper' : Function.Periodic (fun k ↦ (ε k)⁻¹) n := fun k ↦ by dsimp only; rw [hper k]
  simp only [pdBigL_eq_pdRingBigL]
  exact pdRingBigL_add_period m₀ hper' j

end FieldCore

section SeriesSpecialization

variable {A : Type*}

/-- Matrix recurrence $m_{k+1} = m_k S(1/\varepsilon_k) m_k$ in $\mathbb{F}_2((A))$ starting from
`m₀ = wordInvMat W₀`. -/
noncomputable def pdSeriesMat (W₀ : List A) (ε : ℕ → A) :
    ℕ → Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧)
  | 0 => wordInvMat W₀
  | k + 1 => pdSeriesMat W₀ ε k * cfInvStepMat (invVar (ε k)) * pdSeriesMat W₀ ε k

@[simp, grind =] theorem pdSeriesMat_zero (W₀ : List A) (ε : ℕ → A) :
    pdSeriesMat W₀ ε 0 = wordInvMat W₀ := by rfl

@[simp, grind =] theorem pdSeriesMat_succ (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesMat W₀ ε (k + 1) =
      pdSeriesMat W₀ ε k * cfInvStepMat (invVar (ε k)) * pdSeriesMat W₀ ε k := by rfl

/-- Auxiliary matrix $b_k = \begin{pmatrix} 0 & \varepsilon_k^{-1} \\ \varepsilon_k^{-1} & 1
\end{pmatrix}$ in $\mathbb{F}_2((A))$. -/
noncomputable def pdSeriesB (ε : ℕ → A) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
  Matrix.of ![![0, invVar (ε k)], ![invVar (ε k), 1]]

@[simp, grind =] theorem pdSeriesB_00 (ε : ℕ → A) (k : ℕ) : pdSeriesB ε k 0 0 = 0 := by rfl
@[simp, grind =] theorem pdSeriesB_01 (ε : ℕ → A) (k : ℕ) :
    pdSeriesB ε k 0 1 = invVar (ε k) := by rfl
@[simp, grind =] theorem pdSeriesB_10 (ε : ℕ → A) (k : ℕ) :
    pdSeriesB ε k 1 0 = invVar (ε k) := by rfl
@[simp, grind =] theorem pdSeriesB_11 (ε : ℕ → A) (k : ℕ) : pdSeriesB ε k 1 1 = 1 := by rfl

/-- Determinant $d_k = \det(m_k) \in \mathbb{F}_2((A))$. -/
noncomputable def pdSeriesD (W₀ : List A) (ε : ℕ → A) (k : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  (pdSeriesMat W₀ ε k).det

/-- Scalar sequence $l_k = (m_{k,0,1} + m_{k,1,0}) \varepsilon_k^{-1} + m_{k,0,0} \in
\mathbb{F}_2((A))$. -/
noncomputable def pdSeriesSmallL (W₀ : List A) (ε : ℕ → A) (k : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  (pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) * invVar (ε k) + pdSeriesMat W₀ ε k 0 0

/-- Cumulative product $L_0 = 1$, $L_{k+1} = L_k \cdot l_k \in \mathbb{F}_2((A))$. -/
noncomputable def pdSeriesBigL (W₀ : List A) (ε : ℕ → A) : ℕ → (ZMod 2)⟦A →₀ ℤ⟧
  | 0 => 1
  | k + 1 => pdSeriesBigL W₀ ε k * pdSeriesSmallL W₀ ε k

@[simp, grind =] theorem pdSeriesBigL_zero (W₀ : List A) (ε : ℕ → A) :
    pdSeriesBigL W₀ ε 0 = 1 := by rfl

@[simp, grind =] theorem pdSeriesBigL_succ (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesBigL W₀ ε (k + 1) = pdSeriesBigL W₀ ε k * pdSeriesSmallL W₀ ε k := by rfl

/-- Period multiplier $\lambda = \prod_{i=0}^{n-1} (\varepsilon_i^{-1})^{2^{n-i}} \in
\mathbb{F}_2((A))$. -/
noncomputable def pdSeriesLambda (ε : ℕ → A) (n : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  ∏ i ∈ Finset.range n, invVar (ε i) ^ (2 ^ (n - i))

/-- Summand $d_j \cdot L_{j+1}^{-1} \in \mathbb{F}_2((A))$. -/
noncomputable def pdSeriesTerm (W₀ : List A) (ε : ℕ → A) (j : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  pdSeriesD W₀ ε j * Ring.inverse (pdSeriesBigL W₀ ε (j + 1))

/-- Infinite series $H_j = \sum_{k=0}^\infty d_{kn+j} / L_{kn+j+1} \in \mathbb{F}_2((A))$. -/
noncomputable def pdSeriesH (W₀ : List A) (ε : ℕ → A) (n j : ℕ) : (ZMod 2)⟦A →₀ ℤ⟧ :=
  ∑' k : ℕ, pdSeriesTerm W₀ ε (k * n + j)

lemma pdSeriesD_def (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesD W₀ ε k = (pdSeriesMat W₀ ε k).det := by rfl
lemma pdSeriesSmallL_def (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesSmallL W₀ ε k =
      (pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) * invVar (ε k) +
        pdSeriesMat W₀ ε k 0 0 := by rfl
lemma pdSeriesLambda_def (ε : ℕ → A) (n : ℕ) :
    pdSeriesLambda ε n = ∏ i ∈ Finset.range n, invVar (ε i) ^ (2 ^ (n - i)) := by rfl
lemma pdSeriesTerm_def (W₀ : List A) (ε : ℕ → A) (j : ℕ) :
    pdSeriesTerm W₀ ε j = pdSeriesD W₀ ε j * Ring.inverse (pdSeriesBigL W₀ ε (j + 1)) := by rfl
lemma pdSeriesH_def (W₀ : List A) (ε : ℕ → A) (n j : ℕ) :
    pdSeriesH W₀ ε n j = ∑' k : ℕ, pdSeriesTerm W₀ ε (k * n + j) := by rfl

private lemma pdSeriesMat_eq_pdRingMat (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesMat W₀ ε k = pdRingMat (wordInvMat W₀) (fun i ↦ invVar (ε i)) k := by
  induction k with | zero => rfl | succ k ih => rw [pdSeriesMat_succ, pdRingMat_succ, ih]

private lemma pdSeriesB_eq_pdRingB (ε : ℕ → A) (k : ℕ) :
    pdSeriesB ε k = pdRingB (fun i ↦ invVar (ε i)) k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma pdSeriesD_eq_pdRingD (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesD W₀ ε k = pdRingD (wordInvMat W₀) (fun i ↦ invVar (ε i)) k := by
  simp only [pdSeriesD, pdRingD, pdSeriesMat_eq_pdRingMat]

private lemma pdSeriesSmallL_eq_pdRingSmallL (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesSmallL W₀ ε k = pdRingSmallL (wordInvMat W₀) (fun i ↦ invVar (ε i)) k := by
  simp only [pdSeriesSmallL, pdRingSmallL, pdSeriesMat_eq_pdRingMat]

private lemma pdSeriesBigL_eq_pdRingBigL (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesBigL W₀ ε k = pdRingBigL (wordInvMat W₀) (fun i ↦ invVar (ε i)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pdSeriesBigL_succ, pdRingBigL_succ, ih, pdSeriesSmallL_eq_pdRingSmallL]

/-- One-step identity `pdSeriesMat W₀ ε 1 = l₀ • m₀ + d₀ • b₀`. -/
theorem pdSeriesMat_one (W₀ : List A) (ε : ℕ → A) :
    pdSeriesMat W₀ ε 1 =
      pdSeriesSmallL W₀ ε 0 • wordInvMat W₀ + pdSeriesD W₀ ε 0 • pdSeriesB ε 0 := by
  simpa [pdSeriesSmallL_eq_pdRingSmallL, pdSeriesD_eq_pdRingD, pdSeriesB_eq_pdRingB,
    pdSeriesMat_eq_pdRingMat] using pdRingMat_one (wordInvMat W₀) (fun k ↦ invVar (ε k))

/-- Period-shift identity for `pdSeriesBigL`: $L_{n+j} = L_n^{2^j} L_j$. -/
theorem pdSeriesBigL_add_period (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hper : Function.Periodic ε n) (j : ℕ) :
    pdSeriesBigL W₀ ε (n + j) = pdSeriesBigL W₀ ε n ^ (2 ^ j) * pdSeriesBigL W₀ ε j := by
  have hper' : Function.Periodic (fun i ↦ invVar (ε i)) n := fun k ↦ by dsimp only; rw [hper k]
  simpa [pdSeriesBigL_eq_pdRingBigL] using pdRingBigL_add_period (wordInvMat W₀) hper' j

/-- `pdSeriesMat W₀ ε k` equals the word matrix `wordInvMat (wordP W₀ ε k)`. -/
theorem pdSeriesMat_eq_wordInvMat_wordP (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesMat W₀ ε k = wordInvMat (wordP W₀ ε k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pdSeriesMat_succ, ih, wordP_succ, wordInvMat_append, wordInvMat_append,
      wordInvMat_singleton, Matrix.mul_assoc]

/-- Every positive iterate `wordP W₀ ε k` ($k \ge 1$) is nonempty. -/
theorem wordP_ne_nil_of_pos (W₀ : List A) (ε : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    wordP W₀ ε k ≠ [] := by
  cases k with
  | zero => omega
  | succ m => intro h; have hlen := congrArg List.length h; simp [wordP_succ] at hlen

/-- For `k ≥ 1`, `pdSeriesMat W₀ ε k` equals the convergent matrix of `seqP W₀ ε` at index
`(wordP W₀ ε k).length - 1`. -/
theorem pdSeriesMat_eq_cfMat (W₀ : List A) (ε : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    pdSeriesMat W₀ ε k = cfMat (seqP W₀ ε) ((wordP W₀ ε k).length - 1) := by
  have hpos : 1 ≤ (wordP W₀ ε k).length :=
    List.length_pos_iff.mpr (wordP_ne_nil_of_pos W₀ ε hk)
  rw [cfMat_def, Nat.sub_add_cancel hpos, map_range_seqP, pdSeriesMat_eq_wordInvMat_wordP]

/-- All entries of `pdSeriesMat W₀ ε k` belong to $\mathrm{range}(\mathrm{ofMvPowerSeries})$,
its $(0, 0)$ entry is a unit of valuation $0$, and for $k \ge 1$ every off-$(0,0)$ entry has
valuation $\ge 1$. -/
theorem pdSeriesMat_entries_mem_and_seriesVal [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    (∀ i j, pdSeriesMat W₀ ε k i j ∈ Set.range (ofMvPowerSeries (A := A))) ∧
      seriesVal (pdSeriesMat W₀ ε k 0 0) = 0 ∧
      IsUnit (pdSeriesMat W₀ ε k 0 0) ∧
      (1 ≤ k → ∀ i j, (i, j) ≠ ((0 : Fin 2), (0 : Fin 2)) →
        (1 : WithTop ℤ) ≤ seriesVal (pdSeriesMat W₀ ε k i j)) := by
  rw [pdSeriesMat_eq_wordInvMat_wordP]
  rcases wordInvMat_entries_mem_and_seriesVal (wordP W₀ ε k) with ⟨hmem, h00v, h00u, hoff⟩
  exact ⟨hmem, h00v, h00u, fun hk ↦ hoff (wordP_ne_nil_of_pos W₀ ε hk)⟩

/-- For all `k : ℕ`, `pdSeriesSmallL W₀ ε k` lies in `Set.range ofMvPowerSeries`, has
valuation `0`, is a unit, and satisfies `1 ≤ seriesVal (1 + pdSeriesSmallL W₀ ε k)`. -/
theorem pdSeriesSmallL_props [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesSmallL W₀ ε k ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (pdSeriesSmallL W₀ ε k) = 0 ∧
      IsUnit (pdSeriesSmallL W₀ ε k) ∧
      Ring.inverse (pdSeriesSmallL W₀ ε k) ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (pdSeriesSmallL W₀ ε k)) = 0 ∧
      (1 : WithTop ℤ) ≤ seriesVal (1 + pdSeriesSmallL W₀ ε k) := by
  have hm := pdSeriesMat_entries_mem_and_seriesVal W₀ ε k
  rcases hm.1 0 1 with ⟨p01, hp01⟩
  rcases hm.1 1 0 with ⟨p10, hp10⟩
  rcases hm.1 0 0 with ⟨p00, hp00⟩
  have hmem : pdSeriesSmallL W₀ ε k ∈ Set.range (ofMvPowerSeries (A := A)) :=
    ⟨(p01 + p10) * MvPowerSeries.X (ε k) + p00, by
      rw [map_add, map_mul, map_add, ofMvPowerSeries_X, hp01, hp10, hp00]; rfl⟩
  have hge_sum : (0 : WithTop ℤ) ≤ seriesVal (pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) :=
    le_trans (le_min (zero_le_seriesVal_of_mem_range_ofMvPowerSeries (hm.1 0 1))
      (zero_le_seriesVal_of_mem_range_ofMvPowerSeries (hm.1 1 0)))
      (min_seriesVal_le_seriesVal_add _ _)
  have hprod_ge1 : (1 : WithTop ℤ) ≤
      seriesVal ((pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) * invVar (ε k)) := by
    rw [seriesVal_mul, seriesVal_invVar]
    calc (1 : WithTop ℤ) = 0 + 1 := rfl
      _ ≤ seriesVal (pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) + 1 := by gcongr
  have hlt : seriesVal (pdSeriesMat W₀ ε k 0 0) <
      seriesVal ((pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) * invVar (ε k)) := by
    rw [hm.2.1]; exact lt_of_lt_of_le (by decide : (0 : WithTop ℤ) < 1) hprod_ge1
  have hval : seriesVal (pdSeriesSmallL W₀ ε k) = 0 := by
    change seriesVal ((pdSeriesMat W₀ ε k 0 1 + pdSeriesMat W₀ ε k 1 0) * invVar (ε k) +
      pdSeriesMat W₀ ε k 0 0) = 0
    rw [add_comm, seriesVal_add_eq_min_of_ne (ne_of_lt hlt), min_eq_left hlt.le, hm.2.1]
  obtain ⟨hu, hinv_mem, hinv_val, hone_add⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hmem hval
  exact ⟨hmem, hval, hu, hinv_mem, hinv_val, hone_add⟩

/-- For all `k : ℕ`, `pdSeriesBigL W₀ ε k` lies in `Set.range ofMvPowerSeries`, has
valuation `0`, is a unit, and satisfies `1 ≤ seriesVal (1 + pdSeriesBigL W₀ ε k)`. -/
theorem pdSeriesBigL_props [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesBigL W₀ ε k ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (pdSeriesBigL W₀ ε k) = 0 ∧
      IsUnit (pdSeriesBigL W₀ ε k) ∧
      Ring.inverse (pdSeriesBigL W₀ ε k) ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (Ring.inverse (pdSeriesBigL W₀ ε k)) = 0 ∧
      (1 : WithTop ℤ) ≤ seriesVal (1 + pdSeriesBigL W₀ ε k) := by
  have hmem : ∀ m, pdSeriesBigL W₀ ε m ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal (pdSeriesBigL W₀ ε m) = 0 := fun m ↦ by
    induction m with
    | zero => exact ⟨⟨1, map_one _⟩, by simp⟩
    | succ m ih =>
      rcases ih with ⟨⟨pm, hpm⟩, hvm⟩
      have hs := pdSeriesSmallL_props W₀ ε m
      rcases hs.1 with ⟨ps, hps⟩
      exact ⟨⟨pm * ps, by rw [map_mul, hpm, hps, pdSeriesBigL_succ]⟩,
        by rw [pdSeriesBigL_succ, seriesVal_mul, hvm, hs.2.1, add_zero]⟩
  rcases hmem k with ⟨hk_mem, hk_val⟩
  obtain ⟨hu, hinv_mem, hinv_val, hone_add⟩ :=
    isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hk_mem hk_val
  exact ⟨hk_mem, hk_val, hu, hinv_mem, hinv_val, hone_add⟩

/-- Properties of `pdSeriesD W₀ ε j`: membership in `Set.range ofMvPowerSeries`, invertibility,
and exact valuation `2 * (wordP W₀ ε j).length`. -/
theorem pdSeriesD_props [Finite A] (W₀ : List A) (ε : ℕ → A) (j : ℕ) :
    pdSeriesD W₀ ε j ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      IsUnit (pdSeriesD W₀ ε j) ∧
      seriesVal (pdSeriesD W₀ ε j) = ((2 * ((wordP W₀ ε j).length : ℤ) : ℤ) : WithTop ℤ) := by
  rw [pdSeriesD, pdSeriesMat_eq_wordInvMat_wordP]
  have hmem_unit : ∀ w : List A,
      (w.map fun a ↦ invVar a ^ 2).prod ∈ Set.range (ofMvPowerSeries (A := A)) ∧
        IsUnit (w.map fun a ↦ invVar a ^ 2).prod := fun w ↦ by
    induction w with
    | nil => exact ⟨⟨1, map_one _⟩, isUnit_one⟩
    | cons a rest ih =>
      rcases ih with ⟨⟨pr, hpr⟩, hur⟩
      rw [List.map_cons, List.prod_cons]
      exact ⟨⟨MvPowerSeries.X a ^ 2 * pr, by rw [map_mul, map_pow, ofMvPowerSeries_X, hpr]⟩,
        ((isUnit_invVar a).pow 2).mul hur⟩
  rcases hmem_unit (wordP W₀ ε j) with ⟨hmem, hu⟩
  rw [← det_wordInvMat (wordP W₀ ε j)] at hmem hu
  exact ⟨hmem, hu, seriesVal_det_wordInvMat (wordP W₀ ε j)⟩

/-- Exact valuation lower bound `2 * j ≤ seriesVal (pdSeriesD W₀ ε j)`. -/
theorem two_mul_le_seriesVal_pdSeriesD [Finite A] (W₀ : List A) (ε : ℕ → A) (j : ℕ) :
    ((2 * (j : ℤ) : ℤ) : WithTop ℤ) ≤ seriesVal (pdSeriesD W₀ ε j) := by
  rw [(pdSeriesD_props W₀ ε j).2.2, length_wordP, WithTop.coe_le_coe]
  have hpow : j ≤ 2 ^ j - 1 := by
    cases j with | zero => simp | succ j => have := Nat.lt_two_pow_self (n := j + 1); omega
  have hmul : 2 ^ j ≤ 2 ^ j * (W₀.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Expansion of `pdSeriesMat W₀ ε k` into `pdSeriesBigL`, `wordInvMat W₀`, and `pdSeriesB`. -/
theorem pdSeriesMat_eq_bigL_smul_add_sum [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    pdSeriesMat W₀ ε k =
      pdSeriesBigL W₀ ε k •
        (wordInvMat W₀ + ∑ j ∈ Finset.range k, pdSeriesTerm W₀ ε j • pdSeriesB ε j) := by
  have hu : ∀ j < k, IsUnit (pdRingSmallL (wordInvMat W₀) (fun i ↦ invVar (ε i)) j) := fun j _ ↦ by
    rw [← pdSeriesSmallL_eq_pdRingSmallL]; exact (pdSeriesSmallL_props W₀ ε j).2.2.1
  have hring := pdRingMat_eq_bigL_smul_add_sum_of_isUnit (wordInvMat W₀) (fun i ↦ invVar (ε i)) k hu
  simp only [← pdSeriesMat_eq_pdRingMat, ← pdSeriesBigL_eq_pdRingBigL, ← pdSeriesD_eq_pdRingD,
    ← pdSeriesB_eq_pdRingB] at hring
  exact hring

/-- Convergence of the period-subsequence `(pdSeriesBigL W₀ ε (k * n))_k` to a unit
$f \in \mathrm{range}(\mathrm{ofMvPowerSeries})$ of valuation $0$ satisfying
$f^{2^n} L_n = f$. -/
theorem exists_tendsto_pdSeriesBigL_mul_period [Finite A] (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hn : 0 < n) (hper : Function.Periodic ε n) :
    ∃ f ∈ Set.range (ofMvPowerSeries (A := A)),
      seriesVal f = 0 ∧ IsUnit f ∧ f ^ (2 ^ n) * pdSeriesBigL W₀ ε n = f ∧
      Filter.Tendsto (fun k ↦ pdSeriesBigL W₀ ε (k * n)) Filter.atTop (nhds f) := by
  have hper' : Function.Periodic (fun i ↦ invVar (ε i)) n := fun k ↦ by dsimp only; rw [hper k]
  let F : ℕ → (ZMod 2)⟦A →₀ ℤ⟧ := fun k ↦ pdSeriesBigL W₀ ε (k * n)
  have hcauchy : ∀ M : ℤ, ∃ N : ℕ, ∀ k ≥ N, (M : WithTop ℤ) ≤ seriesVal (F (k + 1) - F k) := by
    intro M
    refine ⟨M.toNat, fun k hk ↦ ?_⟩
    have hstep : F (k + 1) - F k =
        (pdSeriesBigL W₀ ε n + 1) ^ (2 ^ (k * n)) * pdSeriesBigL W₀ ε (k * n) := by
      have heq : pdSeriesBigL W₀ ε ((k + 1) * n) =
          pdSeriesBigL W₀ ε n ^ (2 ^ (k * n)) * pdSeriesBigL W₀ ε (k * n) := by
        rw [show (k + 1) * n = n + k * n by ring, pdSeriesBigL_eq_pdRingBigL,
          pdSeriesBigL_eq_pdRingBigL, pdSeriesBigL_eq_pdRingBigL,
          pdRingBigL_add_period (wordInvMat W₀) hper' (k * n)]
      change pdSeriesBigL W₀ ε ((k + 1) * n) - pdSeriesBigL W₀ ε (k * n) = _
      rw [heq, CharTwo.sub_eq_add, add_pow_two_pow, one_pow, add_mul, one_mul]
    rw [hstep, seriesVal_mul, seriesVal_pow, (pdSeriesBigL_props W₀ ε (k * n)).2.1, add_zero]
    have h1 := (pdSeriesBigL_props W₀ ε n).2.2.2.2.2; rw [add_comm] at h1
    have hpow_le : ((2 ^ (k * n) : ℕ) : WithTop ℤ) ≤
        (2 ^ (k * n)) • seriesVal (pdSeriesBigL W₀ ε n + 1) := by
      simpa only [nsmul_one] using nsmul_le_nsmul_right h1 (2 ^ (k * n))
    have hlt : k * n < 2 ^ (k * n) := Nat.lt_two_pow_self
    have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k hn
    have hM_le : (M : WithTop ℤ) ≤ ((2 ^ (k * n) : ℕ) : WithTop ℤ) := by
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; omega
    exact le_trans hM_le hpow_le
  obtain ⟨f, hf_mem, hf_lim⟩ := exists_tendsto_mem_range_ofMvPowerSeries
    (fun k ↦ (pdSeriesBigL_props W₀ ε (k * n)).1) hcauchy
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0
    obtain ⟨N, hN⟩ := (tendsto_iff_seriesVal_sub_tendsto_top.mp hf_lim) 1
    have hval := hN N le_rfl
    rw [sub_zero, (pdSeriesBigL_props W₀ ε (N * n)).2.1] at hval
    exact absurd (WithTop.coe_le_coe.mp hval) (by omega)
  obtain ⟨N₀, hN₀⟩ := (eventually_seriesVal_eq_of_tendsto hf_ne hf_lim).exists_forall_of_atTop
  have hf_val : seriesVal f = 0 :=
    (hN₀ N₀ le_rfl).symm.trans (pdSeriesBigL_props W₀ ε (N₀ * n)).2.1
  have hf_frob : f ^ (2 ^ n) * pdSeriesBigL W₀ ε n = f := by
    have hshift : (fun k ↦ F (k + 1)) = fun k ↦ F k ^ (2 ^ n) * pdSeriesBigL W₀ ε n :=
      funext fun k ↦ by
        simp only [F, pdSeriesBigL_eq_pdRingBigL, Nat.succ_mul]
        exact pdRingBigL_mul_period_add (wordInvMat W₀) hper' k n
    have hlim_lhs : Filter.Tendsto (fun k ↦ F (k + 1)) Filter.atTop (nhds f) :=
      hf_lim.comp (Filter.tendsto_add_atTop_nat 1)
    rw [hshift] at hlim_lhs
    exact (tendsto_nhds_unique hlim_lhs
      ((hf_lim.pow (2 ^ n)).mul (tendsto_const_nhds (x := pdSeriesBigL W₀ ε n)))).symm
  exact ⟨f, hf_mem, hf_val,
    (isUnit_and_seriesVal_of_mem_range_ofMvPowerSeries hf_mem hf_val).1, hf_frob, hf_lim⟩

/-- Summability of `k ↦ pdSeriesTerm W₀ ε (k * n + j)` and membership of `pdSeriesH W₀ ε n j`
in $\mathrm{range}(\mathrm{ofMvPowerSeries})$. -/
theorem summable_pdSeriesTerm_mul_period [Finite A] (W₀ : List A) (ε : ℕ → A) {n : ℕ}
    (hn : 0 < n) (j : ℕ) :
    Summable (fun k ↦ pdSeriesTerm W₀ ε (k * n + j)) ∧
      pdSeriesH W₀ ε n j ∈ Set.range (ofMvPowerSeries (A := A)) := by
  refine summable_and_tsum_mem_range_ofMvPowerSeries (fun k ↦ ?_) (fun M ↦ ⟨M.toNat, fun k hk ↦ ?_⟩)
  · rcases (pdSeriesD_props W₀ ε (k * n + j)).1 with ⟨pd, hpd⟩
    rcases (pdSeriesBigL_props W₀ ε (k * n + j + 1)).2.2.2.1 with ⟨pl, hpl⟩
    exact ⟨pd * pl, by rw [map_mul, hpd, hpl]; rfl⟩
  · rw [pdSeriesTerm, seriesVal_mul,
      (pdSeriesBigL_props W₀ ε (k * n + j + 1)).2.2.2.2.1, add_zero]
    refine le_trans ?_ (two_mul_le_seriesVal_pdSeriesD W₀ ε (k * n + j))
    rw [WithTop.coe_le_coe]
    have hkn : k ≤ k * n + j := le_trans (Nat.le_mul_of_pos_right k hn) (Nat.le_add_right _ j)
    omega

/-- Entrywise convergence of the subsequence $(m_{kn})_k$ to
$M_{\lim} = f \cdot (m_0 + \sum_{j=0}^{n-1} H_j b_j)$ where $f = \lim_k L_{kn}$ satisfies
`seriesVal f = 0` and $f^{2^n} L_n = f$. -/
theorem exists_tendsto_pdSeriesMat_mul_period [Finite A] (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hn : 0 < n) (hper : Function.Periodic ε n) :
    ∃ f : (ZMod 2)⟦A →₀ ℤ⟧,
      f ∈ Set.range (ofMvPowerSeries (A := A)) ∧
      seriesVal f = 0 ∧ IsUnit f ∧ f ^ (2 ^ n) * pdSeriesBigL W₀ ε n = f ∧
      ∃ Mlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧),
        Mlim = f • (wordInvMat W₀ + ∑ j ∈ Finset.range n, pdSeriesH W₀ ε n j • pdSeriesB ε j) ∧
        ∀ i j, Filter.Tendsto (fun k ↦ pdSeriesMat W₀ ε (k * n) i j) Filter.atTop
          (nhds (Mlim i j)) := by
  obtain ⟨f, hf_mem, hf_val, hf_unit, hf_frob, hf_lim⟩ :=
    exists_tendsto_pdSeriesBigL_mul_period W₀ hn hper
  let Mlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
    f • (wordInvMat W₀ + ∑ j ∈ Finset.range n, pdSeriesH W₀ ε n j • pdSeriesB ε j)
  refine ⟨f, hf_mem, hf_val, hf_unit, hf_frob, Mlim, rfl, fun a b ↦ ?_⟩
  have hB_per : ∀ q j, pdSeriesB ε (q * n + j) = pdSeriesB ε j := fun q j ↦ by
    simp only [pdSeriesB_eq_pdRingB, pdRingB, periodic_nat_mul_add hper q j]
  have hmat_entry : ∀ k : ℕ, pdSeriesMat W₀ ε (k * n) a b = pdSeriesBigL W₀ ε (k * n) *
      (wordInvMat W₀ a b + ∑ j ∈ Finset.range n,
        (∑ q ∈ Finset.range k, pdSeriesTerm W₀ ε (q * n + j)) * pdSeriesB ε j a b) := fun k ↦ by
    rw [pdSeriesMat_eq_bigL_smul_add_sum W₀ ε (k * n), Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, smul_eq_mul]
    congr 2
    rw [sum_range_mul (fun t ↦ (pdSeriesTerm W₀ ε t • pdSeriesB ε t) a b) k n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, hB_per]
    rw [Finset.sum_mul]
  have hlim_sum :
      Filter.Tendsto
        (fun k ↦ wordInvMat W₀ a b + ∑ j ∈ Finset.range n,
          (∑ q ∈ Finset.range k, pdSeriesTerm W₀ ε (q * n + j)) * pdSeriesB ε j a b)
        Filter.atTop
        (nhds (wordInvMat W₀ a b +
          ∑ j ∈ Finset.range n, pdSeriesH W₀ ε n j * pdSeriesB ε j a b)) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum (Finset.range n) fun j _ ↦ ?_)
    exact ((summable_pdSeriesTerm_mul_period W₀ ε hn j).1.hasSum.tendsto_sum_nat).mul
      tendsto_const_nhds
  have hMlim_entry : Mlim a b =
      f * (wordInvMat W₀ a b +
        ∑ j ∈ Finset.range n, pdSeriesH W₀ ε n j * pdSeriesB ε j a b) := by
    simp only [Mlim, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hMlim_entry]
  simpa only [hmat_entry] using hf_lim.mul hlim_sum

private lemma eq_of_mul_isUnit_eq {R : Type*} [CommRing R] {a b u : R} (hu : IsUnit u)
    (h : a * u = b * u) : a = b := by
  calc a = a * u * Ring.inverse u := by rw [mul_assoc, Ring.mul_inverse_cancel u hu, mul_one]
    _ = b * u * Ring.inverse u := by rw [h]
    _ = b := by rw [mul_assoc, Ring.mul_inverse_cancel u hu, mul_one]

/-- Exact Frobenius equation for $H_0$:
$H_0^{2^n} (\lambda L_1^{2^n} L_{n+1}^{-1}) + H_0 + d_0 L_1^{-1} = 0$. -/
theorem pdSeriesH_zero_frobenius_eq [Finite A] (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hn : 0 < n) (hper : Function.Periodic ε n) :
    pdSeriesH W₀ ε n 0 ^ (2 ^ n) *
        (pdSeriesLambda ε n * pdSeriesBigL W₀ ε 1 ^ (2 ^ n) *
          Ring.inverse (pdSeriesBigL W₀ ε (n + 1))) +
      pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0 = 0 := by
  have hper' : Function.Periodic (fun i ↦ invVar (ε i)) n := fun k ↦ by dsimp only; rw [hper k]
  let c : (ZMod 2)⟦A →₀ ℤ⟧ :=
    pdSeriesLambda ε n * pdSeriesBigL W₀ ε 1 ^ (2 ^ n) * Ring.inverse (pdSeriesBigL W₀ ε (n + 1))
  have hterm : ∀ k : ℕ,
      pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * c = pdSeriesTerm W₀ ε ((k + 1) * n) := fun k ↦ by
    have hu_kn1 := (pdSeriesBigL_props W₀ ε (k * n + 1)).2.2.1.pow (2 ^ n)
    have hu_k1n1 := (pdSeriesBigL_props W₀ ε ((k + 1) * n + 1)).2.2.1
    have hu_n1 := (pdSeriesBigL_props W₀ ε (n + 1)).2.2.1
    refine eq_of_mul_isUnit_eq (hu_n1.mul (hu_kn1.mul hu_k1n1)) ?_
    have hLkn1 : pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ n) =
        pdSeriesD W₀ ε (k * n) ^ (2 ^ n) := by
      rw [pdSeriesTerm, mul_pow, mul_assoc, ← mul_pow,
        Ring.inverse_mul_cancel _ (pdSeriesBigL_props W₀ ε (k * n + 1)).2.2.1, one_pow, mul_one]
    have hLk1n1 : pdSeriesTerm W₀ ε ((k + 1) * n) * pdSeriesBigL W₀ ε ((k + 1) * n + 1) =
        pdSeriesD W₀ ε ((k + 1) * n) := by
      rw [pdSeriesTerm, mul_assoc, Ring.inverse_mul_cancel _ hu_k1n1, mul_one]
    have hD : pdSeriesD W₀ ε (k * n) ^ (2 ^ n) * pdSeriesLambda ε n =
        pdSeriesD W₀ ε ((k + 1) * n) := by
      simpa only [pdSeriesD_eq_pdRingD, pdSeriesLambda] using
        (pdRingD_succ_mul_period (wordInvMat W₀) hper' k).symm
    have hLcross : pdSeriesBigL W₀ ε ((k + 1) * n + 1) * pdSeriesBigL W₀ ε 1 ^ (2 ^ n) =
        pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ n) * pdSeriesBigL W₀ ε (n + 1) := by
      simpa only [pdSeriesBigL_eq_pdRingBigL] using
        pdRingBigL_succ_mul_period_succ_mul (wordInvMat W₀) hper' k
    calc
      pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * c *
          (pdSeriesBigL W₀ ε (n + 1) *
            (pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ n) * pdSeriesBigL W₀ ε ((k + 1) * n + 1)))
          = (pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ n)) *
              pdSeriesLambda ε n *
              (Ring.inverse (pdSeriesBigL W₀ ε (n + 1)) * pdSeriesBigL W₀ ε (n + 1)) *
              (pdSeriesBigL W₀ ε ((k + 1) * n + 1) * pdSeriesBigL W₀ ε 1 ^ (2 ^ n)) := by
            dsimp only [c]; ring
      _ = pdSeriesTerm W₀ ε ((k + 1) * n) * (pdSeriesBigL W₀ ε (n + 1) *
            (pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ n) * pdSeriesBigL W₀ ε ((k + 1) * n + 1))) := by
            rw [hLkn1, Ring.inverse_mul_cancel _ hu_n1, mul_one, hD, hLcross, ← hLk1n1]; ring
  have hsum0 : Summable fun k ↦ pdSeriesTerm W₀ ε (k * n) := by
    simpa only [Nat.add_zero] using (summable_pdSeriesTerm_mul_period W₀ ε hn 0).1
  have hH0 : pdSeriesH W₀ ε n 0 = ∑' k, pdSeriesTerm W₀ ε (k * n) := by
    simp only [pdSeriesH, Nat.add_zero]
  have hmul_has : HasSum (fun k ↦ pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * c)
      ((∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n)) * c) :=
    (tsum_pow_two_pow hsum0 n).1.hasSum.mul_right c
  have hsum_shift : (∑' k : ℕ, pdSeriesTerm W₀ ε ((k + 1) * n)) =
      pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0 := by
    have hsplit := hsum0.tsum_eq_zero_add
    rw [Nat.zero_mul, ← hH0] at hsplit
    rw [hsplit, add_comm (pdSeriesTerm W₀ ε 0), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have heq_mul : pdSeriesH W₀ ε n 0 ^ (2 ^ n) * c = pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0 := by
    calc pdSeriesH W₀ ε n 0 ^ (2 ^ n) * c
        = (∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n)) * c := by
          rw [hH0, (tsum_pow_two_pow hsum0 n).2]
      _ = ∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ n) * c := hmul_has.tsum_eq.symm
      _ = pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0 := by simp only [hterm, hsum_shift]
  rw [heq_mul]
  calc pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0 + pdSeriesH W₀ ε n 0 + pdSeriesTerm W₀ ε 0
      = (pdSeriesH W₀ ε n 0 + pdSeriesH W₀ ε n 0) +
          (pdSeriesTerm W₀ ε 0 + pdSeriesTerm W₀ ε 0) := by ring
    _ = 0 := by simp only [CharTwo.add_self_eq_zero]

/-- Exact Frobenius relation between $H_j$ and $H_0$:
$H_j = H_0^{2^j} \cdot (d_j d_0^{-2^j} L_1^{2^j} L_{j+1}^{-1})$. -/
theorem pdSeriesH_eq_pow_mul [Finite A] (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hn : 0 < n) (hper : Function.Periodic ε n) (j : ℕ) :
    pdSeriesH W₀ ε n j =
      pdSeriesH W₀ ε n 0 ^ (2 ^ j) *
        (pdSeriesD W₀ ε j * Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ j) *
          pdSeriesBigL W₀ ε 1 ^ (2 ^ j) * Ring.inverse (pdSeriesBigL W₀ ε (j + 1))) := by
  have hper' : Function.Periodic (fun i ↦ invVar (ε i)) n := fun k ↦ by dsimp only; rw [hper k]
  let c : (ZMod 2)⟦A →₀ ℤ⟧ :=
    pdSeriesD W₀ ε j * Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ j) *
      pdSeriesBigL W₀ ε 1 ^ (2 ^ j) * Ring.inverse (pdSeriesBigL W₀ ε (j + 1))
  have hterm : ∀ k : ℕ,
      pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * c = pdSeriesTerm W₀ ε (k * n + j) := fun k ↦ by
    have hu_d0 := (pdSeriesD_props W₀ ε 0).2.1.pow (2 ^ j)
    have hu_Lj1 := (pdSeriesBigL_props W₀ ε (j + 1)).2.2.1
    have hu_Lkn1 := (pdSeriesBigL_props W₀ ε (k * n + 1)).2.2.1.pow (2 ^ j)
    have hu_Lknj1 := (pdSeriesBigL_props W₀ ε (k * n + j + 1)).2.2.1
    refine eq_of_mul_isUnit_eq ((hu_d0.mul hu_Lj1).mul (hu_Lkn1.mul hu_Lknj1)) ?_
    have hLkn1 : pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ j) =
        pdSeriesD W₀ ε (k * n) ^ (2 ^ j) := by
      rw [pdSeriesTerm, mul_pow, mul_assoc, ← mul_pow,
        Ring.inverse_mul_cancel _ (pdSeriesBigL_props W₀ ε (k * n + 1)).2.2.1, one_pow, mul_one]
    have hLknj1 : pdSeriesTerm W₀ ε (k * n + j) * pdSeriesBigL W₀ ε (k * n + j + 1) =
        pdSeriesD W₀ ε (k * n + j) := by
      rw [pdSeriesTerm, mul_assoc, Ring.inverse_mul_cancel _ hu_Lknj1, mul_one]
    have hD : pdSeriesD W₀ ε (k * n + j) * pdSeriesD W₀ ε 0 ^ (2 ^ j) =
        pdSeriesD W₀ ε (k * n) ^ (2 ^ j) * pdSeriesD W₀ ε j := by
      simpa only [pdSeriesD_eq_pdRingD] using
        pdRingD_mul_period_add_mul_zero (wordInvMat W₀) hper' k j
    have hLcross : pdSeriesBigL W₀ ε (k * n + j + 1) * pdSeriesBigL W₀ ε 1 ^ (2 ^ j) =
        pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ j) * pdSeriesBigL W₀ ε (j + 1) := by
      simpa only [pdSeriesBigL_eq_pdRingBigL] using
        pdRingBigL_mul_period_add_succ_mul (wordInvMat W₀) hper' k j
    have hd0_cancel :
        Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ j) * pdSeriesD W₀ ε 0 ^ (2 ^ j) = 1 := by
      rw [← mul_pow, Ring.inverse_mul_cancel _ (pdSeriesD_props W₀ ε 0).2.1, one_pow]
    calc
      pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * c *
          (pdSeriesD W₀ ε 0 ^ (2 ^ j) * pdSeriesBigL W₀ ε (j + 1) *
            (pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ j) * pdSeriesBigL W₀ ε (k * n + j + 1)))
          = (pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ j)) *
              pdSeriesD W₀ ε j *
              (Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ j) * pdSeriesD W₀ ε 0 ^ (2 ^ j)) *
              (Ring.inverse (pdSeriesBigL W₀ ε (j + 1)) * pdSeriesBigL W₀ ε (j + 1)) *
              (pdSeriesBigL W₀ ε (k * n + j + 1) * pdSeriesBigL W₀ ε 1 ^ (2 ^ j)) := by
            dsimp only [c]; ring
      _ = pdSeriesTerm W₀ ε (k * n + j) *
            (pdSeriesD W₀ ε 0 ^ (2 ^ j) * pdSeriesBigL W₀ ε (j + 1) *
              (pdSeriesBigL W₀ ε (k * n + 1) ^ (2 ^ j) * pdSeriesBigL W₀ ε (k * n + j + 1))) := by
            rw [hLkn1, hd0_cancel, Ring.inverse_mul_cancel _ hu_Lj1, mul_one, mul_one, ← hD,
              hLcross, ← hLknj1]; ring
  have hsum0 : Summable fun k ↦ pdSeriesTerm W₀ ε (k * n) := by
    simpa only [Nat.add_zero] using (summable_pdSeriesTerm_mul_period W₀ ε hn 0).1
  have hH0 : pdSeriesH W₀ ε n 0 = ∑' k, pdSeriesTerm W₀ ε (k * n) := by
    simp only [pdSeriesH, Nat.add_zero]
  have hmul_has : HasSum (fun k ↦ pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * c)
      ((∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j)) * c) :=
    (tsum_pow_two_pow hsum0 j).1.hasSum.mul_right c
  calc pdSeriesH W₀ ε n j = ∑' k, pdSeriesTerm W₀ ε (k * n + j) := rfl
    _ = ∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j) * c := by simp only [hterm]
    _ = (∑' k, pdSeriesTerm W₀ ε (k * n) ^ (2 ^ j)) * c := hmul_has.tsum_eq
    _ = pdSeriesH W₀ ε n 0 ^ (2 ^ j) * c := by rw [hH0, (tsum_pow_two_pow hsum0 j).2]

end SeriesSpecialization

section Algebraicity

variable {A : Type*}

private def InRat [Finite A] (x : (ZMod 2)⟦A →₀ ℤ⟧) : Prop :=
  ∃ r : FractionRing (MvPolynomial A (ZMod 2)), ratToSeriesFrac r = toSeriesFrac x

private lemma inRat_zero [Finite A] : InRat (0 : (ZMod 2)⟦A →₀ ℤ⟧) := ⟨0, by simp⟩
private lemma inRat_one [Finite A] : InRat (1 : (ZMod 2)⟦A →₀ ℤ⟧) := ⟨1, by simp⟩

private lemma inRat_add [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x) (hy : InRat y) :
    InRat (x + y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx + ry, by rw [RingHom.map_add, RingHom.map_add, hrx, hry]⟩

private lemma inRat_sub [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x) (hy : InRat y) :
    InRat (x - y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx - ry, by rw [RingHom.map_sub, RingHom.map_sub, hrx, hry]⟩

private lemma inRat_mul [Finite A] {x y : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x) (hy : InRat y) :
    InRat (x * y) := by
  rcases hx with ⟨rx, hrx⟩; rcases hy with ⟨ry, hry⟩
  exact ⟨rx * ry, by rw [RingHom.map_mul, RingHom.map_mul, hrx, hry]⟩

private lemma inRat_pow [Finite A] {x : (ZMod 2)⟦A →₀ ℤ⟧} (hx : InRat x) (m : ℕ) :
    InRat (x ^ m) := by
  rcases hx with ⟨rx, hrx⟩; exact ⟨rx ^ m, by rw [RingHom.map_pow, RingHom.map_pow, hrx]⟩

private lemma inRat_prod [Finite A] {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)⟦A →₀ ℤ⟧)
    (hf : ∀ i ∈ s, InRat (f i)) : InRat (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using inRat_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact inRat_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inRat_ringInverse [Finite A] {x : (ZMod 2)⟦A →₀ ℤ⟧} (hx : IsUnit x)
    (hmem : InRat x) : InRat (Ring.inverse x) := by
  rcases hmem with ⟨r, hr⟩
  refine ⟨r⁻¹, ?_⟩
  rw [map_inv₀, hr]
  exact inv_eq_of_mul_eq_one_right
    (by rw [← RingHom.map_mul, Ring.mul_inverse_cancel x hx, map_one])

private lemma inRat_invVar [Finite A] (a : A) : InRat (invVar a) := by
  let x : FractionRing (MvPolynomial A (ZMod 2)) :=
    algebraMap (MvPolynomial A (ZMod 2)) _ (MvPolynomial.X a)
  refine ⟨x⁻¹, ?_⟩
  rw [map_inv₀, ratToSeriesFrac_algebraMap, ofMvPolynomial_X]
  exact inv_eq_of_mul_eq_one_right (by rw [← RingHom.map_mul, formalVar_mul_invVar, map_one])

private lemma inRat_wordInvMat [Finite A] (w : List A) (i j : Fin 2) :
    InRat (wordInvMat w i j) := by
  induction w generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j
    · change InRat (wordInvMat ([] : List A) 0 0); simpa using inRat_one
    · change InRat (wordInvMat ([] : List A) 0 1); simpa using inRat_zero
    · change InRat (wordInvMat ([] : List A) 1 0); simpa using inRat_zero
    · change InRat (wordInvMat ([] : List A) 1 1); simpa using inRat_one
  | cons a rest ih =>
    fin_cases j
    · change InRat (wordInvMat (a :: rest) i 0)
      have he : wordInvMat (a :: rest) i 0 =
          wordInvMat rest i 0 + wordInvMat rest i 1 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact inRat_add (ih i 0) (inRat_mul (ih i 1) (inRat_invVar a))
    · change InRat (wordInvMat (a :: rest) i 1)
      have he : wordInvMat (a :: rest) i 1 = wordInvMat rest i 0 * invVar a := by
        simp [wordInvMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rw [he]; exact inRat_mul (ih i 0) (inRat_invVar a)

private lemma inRat_pdSeriesMat [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) (i j : Fin 2) :
    InRat (pdSeriesMat W₀ ε k i j) := by
  rw [pdSeriesMat_eq_wordInvMat_wordP]; exact inRat_wordInvMat (wordP W₀ ε k) i j

private lemma inRat_pdSeriesD [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    InRat (pdSeriesD W₀ ε k) := by
  rw [pdSeriesD, Matrix.det_fin_two]
  exact inRat_sub (inRat_mul (inRat_pdSeriesMat W₀ ε k 0 0) (inRat_pdSeriesMat W₀ ε k 1 1))
    (inRat_mul (inRat_pdSeriesMat W₀ ε k 0 1) (inRat_pdSeriesMat W₀ ε k 1 0))

private lemma inRat_pdSeriesSmallL [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    InRat (pdSeriesSmallL W₀ ε k) := by
  rw [pdSeriesSmallL]
  exact inRat_add
    (inRat_mul (inRat_add (inRat_pdSeriesMat W₀ ε k 0 1) (inRat_pdSeriesMat W₀ ε k 1 0))
      (inRat_invVar (ε k)))
    (inRat_pdSeriesMat W₀ ε k 0 0)

private lemma inRat_pdSeriesBigL [Finite A] (W₀ : List A) (ε : ℕ → A) (k : ℕ) :
    InRat (pdSeriesBigL W₀ ε k) := by
  induction k with
  | zero => exact inRat_one
  | succ k ih => rw [pdSeriesBigL_succ]; exact inRat_mul ih (inRat_pdSeriesSmallL W₀ ε k)

private lemma inRat_pdSeriesLambda [Finite A] (ε : ℕ → A) (n : ℕ) :
    InRat (pdSeriesLambda ε n) :=
  inRat_prod _ _ fun i _ ↦ inRat_pow (inRat_invVar (ε i)) (2 ^ (n - i))

private lemma inRat_pdSeriesB [Finite A] (ε : ℕ → A) (k : ℕ) (i j : Fin 2) :
    InRat (pdSeriesB ε k i j) := by
  fin_cases i <;> fin_cases j
  · change InRat (pdSeriesB ε k 0 0); simpa using inRat_zero
  · change InRat (pdSeriesB ε k 0 1); simpa using inRat_invVar (ε k)
  · change InRat (pdSeriesB ε k 1 0); simpa using inRat_invVar (ε k)
  · change InRat (pdSeriesB ε k 1 1); simpa using inRat_one

/-- Main algebraicity theorem for the automatic family $\mathcal{P}$: for any finite alphabet $A$,
initial word $W_0$, and $n$-periodic sequence $\varepsilon : \mathbb{N} \to A$ with $n > 0$,
$\mathrm{CF}(\mathcal{P}(W_0, \varepsilon))$ is algebraic over $\mathbb{F}_2(A)$ of degree at most
$2^n$. -/
theorem isAlgebraic_cf_seqP {A : Type*} [Finite A] (W₀ : List A) {ε : ℕ → A} {n : ℕ}
    (hn : 0 < n) (hε : Function.Periodic ε n) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf (seqP W₀ ε))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqP W₀ ε)))).natDegree ≤ 2 ^ n := by
  obtain ⟨f, _, _, hf_unit, _, Mlim, hMlim_eq, hf_lim⟩ :=
    exists_tendsto_pdSeriesMat_mul_period W₀ hn hε
  let Nlim : Matrix (Fin 2) (Fin 2) ((ZMod 2)⟦A →₀ ℤ⟧) :=
    wordInvMat W₀ + ∑ j ∈ Finset.range n, pdSeriesH W₀ ε n j • pdSeriesB ε j
  have hMN : Mlim = f • Nlim := hMlim_eq
  let ns : ℕ → ℕ := fun k ↦ (wordP W₀ ε ((k + 1) * n)).length - 1
  have hns : Filter.Tendsto ns Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) Filter.tendsto_id
    dsimp only [ns, id_eq]; rw [length_wordP]
    have hpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ 2 ^ ((k + 1) * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right (k + 1) hn)
    have hmul : 2 ^ ((k + 1) * n) ≤ 2 ^ ((k + 1) * n) * (W₀.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hcfMat_eq : ∀ k : ℕ, cfMat (seqP W₀ ε) (ns k) = pdSeriesMat W₀ ε ((k + 1) * n) := fun k ↦
    (pdSeriesMat_eq_cfMat W₀ ε (Nat.mul_pos (Nat.succ_pos k) hn)).symm
  have hlim_sub : ∀ a b,
      Filter.Tendsto (fun k ↦ cfMat (seqP W₀ ε) (ns k) a b) Filter.atTop (nhds (Mlim a b)) :=
    fun a b ↦ by
      simpa only [hcfMat_eq, Function.comp_def] using
        (hf_lim a b).comp (Filter.tendsto_add_atTop_nat 1)
  have hN00 : Nlim 0 0 = wordInvMat W₀ 0 0 := by
    simp only [Nlim, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pdSeriesB_00, mul_zero, Finset.sum_const_zero, add_zero]
  have hM00_ne : Mlim 0 0 ≠ 0 := by
    rw [hMN, Matrix.smul_apply, smul_eq_mul, hN00]
    exact mul_ne_zero hf_unit.ne_zero (isUnit_wordInvMat_00 W₀).ne_zero
  have hM01_ne : Mlim 0 1 ≠ 0 := by
    intro h0
    have hprod_lim :
        Filter.Tendsto (fun k ↦ cfConv (seqP W₀ ε) (ns k) * cfMat (seqP W₀ ε) (ns k) 0 1)
          Filter.atTop (nhds (cf (seqP W₀ ε) * Mlim 0 1)) :=
      ((tendsto_cfConv (seqP W₀ ε)).comp hns).mul (hlim_sub 0 1)
    have hprod_eq : (fun k ↦ cfConv (seqP W₀ ε) (ns k) * cfMat (seqP W₀ ε) (ns k) 0 1) =
        fun k ↦ cfMat (seqP W₀ ε) (ns k) 0 0 := funext fun k ↦ by
      rw [cfConv_eq_cfMat_div, mul_assoc,
        Ring.inverse_mul_cancel _ (isUnit_cfMat_01 (seqP W₀ ε) (ns k)), mul_one]
    rw [hprod_eq] at hprod_lim
    have heq := tendsto_nhds_unique hprod_lim (hlim_sub 0 0)
    rw [h0, mul_zero] at heq; exact hM00_ne heq.symm
  have hN01_ne : Nlim 0 1 ≠ 0 := fun h0 ↦ hM01_ne (by simp [hMN, h0])
  have hcf_ratio :
      toSeriesFrac (cf (seqP W₀ ε)) = toSeriesFrac (Nlim 0 0) / toSeriesFrac (Nlim 0 1) := by
    rw [toSeriesFrac_cf_eq_div_of_tendsto_cfMat (seqP W₀ ε) hns hM01_ne (hlim_sub 0 0)
      (hlim_sub 0 1), hMN, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      RingHom.map_mul, RingHom.map_mul,
      mul_div_mul_left _ _ (mt toSeriesFrac_eq_zero_iff.mp hf_unit.ne_zero)]
  let K := FractionRing (MvPolynomial A (ZMod 2))
  let αs : (ZMod 2)⟦A →₀ ℤ⟧ := pdSeriesLambda ε n * pdSeriesBigL W₀ ε 1 ^ (2 ^ n) *
      Ring.inverse (pdSeriesBigL W₀ ε (n + 1))
  have hαs_unit : IsUnit αs := by
    have hlam : IsUnit (pdSeriesLambda ε n) :=
      IsUnit.prod_iff.mpr fun i _ ↦ (isUnit_invVar (ε i)).pow (2 ^ (n - i))
    rcases (pdSeriesBigL_props W₀ ε (n + 1)).2.2.1 with ⟨u, hu⟩
    have hLn1 : IsUnit (Ring.inverse (pdSeriesBigL W₀ ε (n + 1))) := by
      rw [← hu, Ring.inverse_unit]; exact u⁻¹.isUnit
    exact (hlam.mul ((pdSeriesBigL_props W₀ ε 1).2.2.1.pow (2 ^ n))).mul hLn1
  rcases inRat_mul (inRat_mul (inRat_pdSeriesLambda ε n)
    (inRat_pow (inRat_pdSeriesBigL W₀ ε 1) (2 ^ n)))
    (inRat_ringInverse (pdSeriesBigL_props W₀ ε (n + 1)).2.2.1 (inRat_pdSeriesBigL W₀ ε (n + 1)))
    with ⟨α, hα_eq⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ hαs_unit.ne_zero <|
    toSeriesFrac_injective (by rw [← hα_eq, h0, map_zero, map_zero])
  rcases inRat_mul (inRat_pdSeriesD W₀ ε 0)
    (inRat_ringInverse (pdSeriesBigL_props W₀ ε 1).2.2.1 (inRat_pdSeriesBigL W₀ ε 1))
    with ⟨γ, hγ_eq⟩
  have hfrob :
      algebraMap K _ α * toSeriesFrac (pdSeriesH W₀ ε n 0) ^ (2 ^ n) +
        algebraMap K _ (1 : K) * toSeriesFrac (pdSeriesH W₀ ε n 0) + algebraMap K _ γ = 0 := by
    have hfrob0 := pdSeriesH_zero_frobenius_eq W₀ hn hε
    rw [algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq, algebraMap_ratSeriesFrac_eq,
      hα_eq, hγ_eq, map_one, one_mul, mul_comm (toSeriesFrac αs), ← RingHom.map_pow,
      ← RingHom.map_mul, ← RingHom.map_add, ← RingHom.map_add]
    change toSeriesFrac (pdSeriesH W₀ ε n 0 ^ 2 ^ n * αs + pdSeriesH W₀ ε n 0 +
      pdSeriesTerm W₀ ε 0) = 0
    rw [hfrob0, map_zero]
  rcases inRat_wordInvMat W₀ 0 0 with ⟨w00, hw00⟩
  rcases inRat_wordInvMat W₀ 0 1 with ⟨w01, hw01⟩
  have hc_mem : ∀ j : ℕ, InRat ((pdSeriesD W₀ ε j * Ring.inverse (pdSeriesD W₀ ε 0) ^ (2 ^ j) *
      pdSeriesBigL W₀ ε 1 ^ (2 ^ j) * Ring.inverse (pdSeriesBigL W₀ ε (j + 1))) *
      pdSeriesB ε j 0 1) := fun j ↦
    inRat_mul (inRat_mul (inRat_mul (inRat_mul (inRat_pdSeriesD W₀ ε j)
      (inRat_pow (inRat_ringInverse (pdSeriesD_props W₀ ε 0).2.1 (inRat_pdSeriesD W₀ ε 0))
        (2 ^ j)))
      (inRat_pow (inRat_pdSeriesBigL W₀ ε 1) (2 ^ j)))
      (inRat_ringInverse (pdSeriesBigL_props W₀ ε (j + 1)).2.2.1
        (inRat_pdSeriesBigL W₀ ε (j + 1))))
      (inRat_pdSeriesB ε j 0 1)
  choose c hc_eq using hc_mem
  let P : Polynomial K := Polynomial.C w00
  let Q : Polynomial K :=
    Polynomial.C w01 + ∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ (2 ^ j)
  have hP_eval :
      Polynomial.aeval (toSeriesFrac (pdSeriesH W₀ ε n 0)) P = toSeriesFrac (Nlim 0 0) := by
    dsimp only [P]; rw [Polynomial.aeval_C, algebraMap_ratSeriesFrac_eq, hw00, hN00]
  have hQ_eval :
      Polynomial.aeval (toSeriesFrac (pdSeriesH W₀ ε n 0)) Q = toSeriesFrac (Nlim 0 1) := by
    have htsf_sum : ∀ (s : Finset ℕ) (g : ℕ → (ZMod 2)⟦A →₀ ℤ⟧),
        toSeriesFrac (∑ j ∈ s, g j) = ∑ j ∈ s, toSeriesFrac (g j) := fun s g ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, RingHom.map_zero, Finset.sum_empty]
      | insert a s ha ih => simp only [Finset.sum_insert ha, RingHom.map_add, ih]
    dsimp only [Q, Nlim]
    rw [map_add, Polynomial.aeval_C, algebraMap_ratSeriesFrac_eq, hw01, map_sum,
      Matrix.add_apply, Matrix.sum_apply, RingHom.map_add, htsf_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_ratSeriesFrac_eq,
      hc_eq j, Matrix.smul_apply, smul_eq_mul, pdSeriesH_eq_pow_mul W₀ hn hε j]
    simp only [map_mul, map_pow]
    ring
  obtain ⟨halg, hdeg⟩ :=
    isAlgebraic_and_natDegree_minpoly_div_le_of_frobenius hα_ne hn hfrob P Q
  rw [hP_eval, hQ_eval, ← hcf_ratio] at halg hdeg
  exact ⟨halg, hdeg⟩

/-- Every sequence $u \in \mathcal{P}(A)$ defines an algebraic continued fraction over
$\mathbb{F}_2(A)$. -/
theorem isAlgebraic_cf_of_mem_familyP {A : Type*} [Finite A] {u : ℕ → A} (hu : u ∈ familyP A) :
    ∃ n : ℕ, 0 < n ∧
      IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u)) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf u))).natDegree ≤
        2 ^ n := by
  rw [mem_familyP] at hu
  rcases hu with ⟨W₀, ε, n, hn, hper, rfl⟩
  exact ⟨n, hn, isAlgebraic_cf_seqP W₀ hn hper⟩

/-- Ultimately periodic extension: if `ε` is periodic of period `n > 0` from index `m` onward,
absorbing the preperiodic prefix into `wordP W₀ ε m` shows `cf (seqP W₀ ε)` is algebraic over
$\mathbb{F}_2(A)$ of degree at most $2^n$. -/
theorem isAlgebraic_cf_seqP_of_eventuallyPeriodic {A : Type*} [Finite A] (W₀ : List A)
    {ε : ℕ → A} {m n : ℕ} (hn : 0 < n) (hε : ∀ k ≥ m, ε (k + n) = ε k) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2))) (toSeriesFrac (cf (seqP W₀ ε))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (cf (seqP W₀ ε)))).natDegree ≤ 2 ^ n := by
  have hper' : Function.Periodic (fun k ↦ ε (m + k)) n := fun k ↦ by
    dsimp only; rw [← Nat.add_assoc]; exact hε (m + k) (Nat.le_add_right m k)
  simpa only [seqP_shift W₀ ε m] using isAlgebraic_cf_seqP (wordP W₀ ε m) hn hper'

/-- Reciprocal algebraicity corollary: $\mathrm{CF}(\mathcal{P}(W_0, \varepsilon))^{-1}$ is
algebraic over $\mathbb{F}_2(A)$ of the same degree at most $2^n$. -/
theorem isAlgebraic_ringInverse_cf_seqP {A : Type*} [Finite A] (W₀ : List A) {ε : ℕ → A}
    {n : ℕ} (hn : 0 < n) (hε : Function.Periodic ε n) :
    IsAlgebraic (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (Ring.inverse (cf (seqP W₀ ε)))) ∧
      (minpoly (FractionRing (MvPolynomial A (ZMod 2)))
        (toSeriesFrac (Ring.inverse (cf (seqP W₀ ε))))).natDegree ≤ 2 ^ n := by
  have hcf := isAlgebraic_cf_seqP W₀ hn hε
  have hinv_eq :
      toSeriesFrac (Ring.inverse (cf (seqP W₀ ε))) = (toSeriesFrac (cf (seqP W₀ ε)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [← RingHom.map_mul, Ring.mul_inverse_cancel _ (isUnit_cf (seqP W₀ ε)), map_one])
  obtain ⟨halg_inv, hdeg_eq⟩ := isAlgebraic_and_natDegree_minpoly_inv hcf.1
  rw [← hinv_eq] at halg_inv hdeg_eq
  exact ⟨halg_inv, hdeg_eq.le.trans hcf.2⟩

/-- Direct polynomial-annihilation formulation inside $\mathbb{F}_2((A))$: there exists a
nonzero polynomial $P \in \mathbb{F}_2[A][X]$ of degree $\le 2^n$ annihilating
$\mathrm{CF}(\mathcal{P}(W_0, \varepsilon))$. -/
theorem exists_polynomial_annihilating_cf_seqP {A : Type*} [Finite A] (W₀ : List A)
    {ε : ℕ → A} {n : ℕ} (hn : 0 < n) (hε : Function.Periodic ε n) :
    ∃ P : Polynomial (MvPolynomial A (ZMod 2)),
      P ≠ 0 ∧ P.natDegree ≤ 2 ^ n ∧
        Polynomial.aeval (cf (seqP W₀ ε)) (P.map ofMvPolynomial.toRingHom) = 0 := by
  let R := MvPolynomial A (ZMod 2)
  let K := FractionRing R
  obtain ⟨halg, hdeg⟩ := isAlgebraic_cf_seqP W₀ hn hε
  let q : Polynomial K := minpoly K (toSeriesFrac (cf (seqP W₀ ε)))
  have hq_ne : q ≠ 0 := minpoly.ne_zero halg.isIntegral
  have hq_eval := minpoly.aeval K (toSeriesFrac (cf (seqP W₀ ε)))
  have hfrac : ∀ i : ℕ, ∃ num den : R, den ≠ 0 ∧
      q.coeff i = algebraMap R K num / algebraMap R K den := fun i ↦ by
    obtain ⟨num, den, hden, heq⟩ := IsFractionRing.div_surjective (A := R) (q.coeff i)
    exact ⟨num, den, nonZeroDivisors.ne_zero hden, heq.symm⟩
  choose num den hden hcoeff using hfrac
  let D : R := ∏ i ∈ Finset.range (q.natDegree + 1), den i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i
  let c : ℕ → R := fun i ↦ num i * ∏ j ∈ (Finset.range (q.natDegree + 1)).erase i, den j
  let P : Polynomial R := ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (c i)
  have hci : ∀ i ∈ Finset.range (q.natDegree + 1),
      algebraMap R K (c i) = algebraMap R K D * q.coeff i := fun i hi ↦ by
    have hD_split : D = den i * ∏ j ∈ (Finset.range (q.natDegree + 1)).erase i, den j :=
      (Finset.mul_prod_erase (Finset.range (q.natDegree + 1)) den hi).symm
    have hden_neK : algebraMap R K (den i) ≠ 0 :=
      mt (fun h0 ↦ (IsFractionRing.injective R K) (h0.trans (map_zero _).symm)) (hden i)
    dsimp only [c]
    rw [map_mul, hD_split, map_mul, hcoeff i, mul_right_comm, mul_comm (algebraMap R K (den i)),
      div_mul_cancel₀ _ hden_neK, mul_comm]
  have hP_coeff : ∀ i : ℕ, P.coeff i =
      ∑ b ∈ Finset.range (q.natDegree + 1), (Polynomial.monomial b (c b)).coeff i := fun i ↦ by
    dsimp only [P]; rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
  have hP_map : P.map (algebraMap R K) = Polynomial.C (algebraMap R K D) * q := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hP_coeff i]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hi : i ∈ Finset.range (q.natDegree + 1)
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ ite_eq_right hbi) (fun hni ↦ (hni hi).elim),
        ite_eq_left rfl, hci i hi]
    · have hq0 : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hi; exact hi)
      have hP0 : (∑ b ∈ Finset.range (q.natDegree + 1), if b = i then c b else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right (show b ≠ i from fun h ↦ hi (h ▸ hb))
      rw [hP0, map_zero, hq0, mul_zero]
  have hDK_ne : algebraMap R K D ≠ 0 :=
    mt (fun h0 ↦ (IsFractionRing.injective R K) (h0.trans (map_zero _).symm)) hD_ne
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hmap0 : P.map (algebraMap R K) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hP_map, mul_eq_zero] at hmap0
    exact hmap0.elim (mt Polynomial.C_eq_zero.mp hDK_ne) hq_ne
  have hP_deg : P.natDegree ≤ 2 ^ n := by
    have hdeg_le : P.natDegree ≤ q.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K), hP_map,
        Polynomial.natDegree_C_mul hDK_ne]
    exact hdeg_le.trans hdeg
  have hP_eval : Polynomial.aeval (cf (seqP W₀ ε)) (P.map ofMvPolynomial.toRingHom) = 0 := by
    refine toSeriesFrac_injective ?_
    rw [map_zero, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : (toSeriesFrac (A := A)).comp ofMvPolynomial.toRingHom =
        (ratToSeriesFrac (A := A)).comp (algebraMap R K) :=
      RingHom.ext fun p ↦ (ratToSeriesFrac_algebraMap p).symm
    rw [hcomp, ← Polynomial.eval₂_map, hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have heval_q :
        Polynomial.eval₂ (ratToSeriesFrac (A := A)) (toSeriesFrac (cf (seqP W₀ ε))) q = 0 := by
      have hq' := hq_eval
      rw [Polynomial.aeval_def] at hq'
      have hrat : algebraMap K (FractionRing ((ZMod 2)⟦A →₀ ℤ⟧)) = ratToSeriesFrac (A := A) := by
        ext1 r; exact algebraMap_ratSeriesFrac_eq r
      simpa only [hrat] using hq'
    rw [heval_q, mul_zero]
  exact ⟨P, hP_ne, hP_deg, hP_eval⟩

/-- Non-vacuity benchmark: the continued fraction of the binary period-doubling sequence
`huPeriodDoubling` is algebraic over $\mathbb{F}_2(\mathbb{F}_2)$ of degree at most $4$. -/
theorem isAlgebraic_cf_huPeriodDoubling :
    IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf huPeriodDoubling)) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf huPeriodDoubling))).natDegree ≤ 4 := by
  have hper : Function.Periodic (fun n : ℕ ↦ if n % 2 = 0 then (1 : ZMod 2) else 0) 2 :=
    fun n ↦ by dsimp only; rw [Nat.add_mod_right]
  simpa only [huPeriodDoubling_def, show (2 : ℕ) ^ 2 = 4 by norm_num] using
    isAlgebraic_cf_seqP ([] : List (ZMod 2)) (by decide : 0 < 2) hper

/-- Non-vacuity benchmark for a nonempty initial word `W₀ = [0]` and constant period-$1$
sequence: $\mathrm{CF}(\mathcal{P}([0], 1^\infty))$ is algebraic of degree at most $2$. -/
theorem isAlgebraic_cf_nonempty_wordP_example :
    IsAlgebraic (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf (seqP ([0] : List (ZMod 2)) (fun _ ↦ 1)))) ∧
      (minpoly (FractionRing (MvPolynomial (ZMod 2) (ZMod 2)))
        (toSeriesFrac (cf (seqP ([0] : List (ZMod 2)) (fun _ ↦ 1))))).natDegree ≤ 2 := by
  have hper : Function.Periodic (fun _ : ℕ ↦ (1 : ZMod 2)) 1 := fun _ ↦ rfl
  simpa only [pow_one] using isAlgebraic_cf_seqP ([0] : List (ZMod 2)) (by decide : 0 < 1) hper

end Algebraicity

end Papers.arxiv_2301_09958
