module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v3), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Generalized $(s,t)$-Fibonacci Functions and $(s,t)$-Derivatives

This module formalizes Section 2.1 and the operator definition of Section 2.3 (`sec_pre`) of
Ronald Orozco López, *Deformed Newton's $(s,t)$-Binomial Series and Generating Functions of
Generalized Central Binomial Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v3`),
built on the canonical Lucas recurrence carriers `LinearRecurrence.lucasU` and
`LinearRecurrence.lucasV`.

## Main declarations

- `genFibSeq`, `genLucasSeq`: recursive $(s,t)$-Fibonacci and $(s,t)$-Lucas sequences over any
  commutative ring, expressed via `LinearRecurrence.lucasU s (-t)` and
  `LinearRecurrence.lucasV s (-t)`, together with all eight specializations (integers/constant,
  Fibonacci/Lucas, Pell/Pell–Lucas, Jacobsthal/Jacobsthal–Lucas, $(p,q)$-numbers, Chebyshev
  polynomials, Mersenne numbers, and $(P, -Q)$-Lucas / Fibonacci polynomials), table values for
  $0 \le n \le 6$, and the doubling identity (`eqn_2n`).
- `phi`, `phi'`: the characteristic roots $\varphi_{s,t}, \varphi'_{s,t} \in \mathbb{C}$ of
  $x^2 - sx - t = 0$, together with Binet's formulas.
- `genFib`, `genLucas`: generalized $(s,t)$-Fibonacci and $(s,t)$-Lucas functions
  $\{\alpha\}_{s,t}$ and $\langle \alpha \rangle_{s,t}$ (`def_gff`), half-integer evaluations,
  and the negative-argument reflection formula (`eqn_neg_fibo`).
- `stDeriv`, `stDerivIter`: the $(s,t)$-derivative operator $\mathbf{D}_{s,t}$ and its iterates.

## Source correspondence

- Section 2.1 (`eqn_def_fibo`, specializations 1–8, `tab:my_label`, `eqn_2n`, `def_gff`,
  Example 1, `eqn_neg_fibo`, lines 107–189): `genFibSeq`, `genLucasSeq`, specializations 1–8,
  `genFibSeq_two_mul`, `phi`, `phi'`, `genFib`, `genLucas`, `genFib_half`, `genLucas_half`,
  `genFib_neg`.
- Section 2.3 (lines 254–268): `stDeriv`, `stDerivIter`.
-/

namespace Papers.arxiv_2306_07431

public section

/-! ### Section 2.1: Generalized Fibonacci and Lucas Sequences -/

/-- The generalized $(s,t)$-Fibonacci sequence $\{n\}_{s,t}$ defined via the canonical Lucas
sequence `LinearRecurrence.lucasU s (-t)`: $\{0\}_{s,t} = 0$, $\{1\}_{s,t} = 1$, and
$\{n+2\}_{s,t} = s\{n+1\}_{s,t} + t\{n\}_{s,t}$. -/
def genFibSeq {R : Type*} [CommRing R] (s t : R) : ℕ → R :=
  LinearRecurrence.lucasU s (-t)

/-- The generalized $(s,t)$-Lucas sequence $\langle n \rangle_{s,t}$ defined via the canonical
companion Lucas sequence `LinearRecurrence.lucasV s (-t)`: $\langle 0 \rangle_{s,t} = 2$,
$\langle 1 \rangle_{s,t} = s$, and
$\langle n+2 \rangle_{s,t} = s\langle n+1 \rangle_{s,t} + t\langle n \rangle_{s,t}$. -/
def genLucasSeq {R : Type*} [CommRing R] (s t : R) : ℕ → R :=
  LinearRecurrence.lucasV s (-t)

section RingSequences

variable {R : Type*} [CommRing R] (s t : R)

lemma genFibSeq_def : genFibSeq s t = LinearRecurrence.lucasU s (-t) := by rfl

lemma genLucasSeq_def : genLucasSeq s t = LinearRecurrence.lucasV s (-t) := by rfl

@[simp]
lemma genFibSeq_zero : genFibSeq s t 0 = 0 := by
  simp [genFibSeq_def]

@[simp]
lemma genFibSeq_one : genFibSeq s t 1 = 1 := by
  simp [genFibSeq_def]

@[simp]
lemma genFibSeq_succ_succ (n : ℕ) :
    genFibSeq s t (n + 2) = s * genFibSeq s t (n + 1) + t * genFibSeq s t n := by
  simp [genFibSeq_def, LinearRecurrence.lucasU_add_two]

@[simp]
lemma genLucasSeq_zero : genLucasSeq s t 0 = 2 := by
  simp [genLucasSeq_def]

@[simp]
lemma genLucasSeq_one : genLucasSeq s t 1 = s := by
  simp [genLucasSeq_def]

@[simp]
lemma genLucasSeq_succ_succ (n : ℕ) :
    genLucasSeq s t (n + 2) = s * genLucasSeq s t (n + 1) + t * genLucasSeq s t n := by
  simp [genLucasSeq_def, LinearRecurrence.lucasV_add_two]

/-- Small values of $\{n\}_{s,t}$ for $n = 2, 3, 4, 5, 6$ (Section 2.1 table). -/
lemma genFibSeq_two : genFibSeq s t 2 = s := by simp

lemma genFibSeq_three : genFibSeq s t 3 = s ^ 2 + t := by simp; ring

lemma genFibSeq_four : genFibSeq s t 4 = s * (s ^ 2 + 2 * t) := by simp; ring

lemma genFibSeq_five : genFibSeq s t 5 = s ^ 4 + 3 * s ^ 2 * t + t ^ 2 := by simp; ring

lemma genFibSeq_six : genFibSeq s t 6 = s ^ 5 + 4 * s ^ 3 * t + 3 * s * t ^ 2 := by simp; ring

/-- Small values of $\langle n \rangle_{s,t}$ for $n = 2, 3, 4, 5, 6$ (Section 2.1 table; note
$\langle 6 \rangle_{s,t} = s^6 + 6s^4 t + 9s^2 t^2 + 2t^3$). -/
lemma genLucasSeq_two : genLucasSeq s t 2 = s ^ 2 + 2 * t := by simp; ring

lemma genLucasSeq_three : genLucasSeq s t 3 = s ^ 3 + 3 * s * t := by simp; ring

lemma genLucasSeq_four : genLucasSeq s t 4 = s ^ 4 + 4 * s ^ 2 * t + 2 * t ^ 2 := by simp; ring

lemma genLucasSeq_five : genLucasSeq s t 5 = s ^ 5 + 5 * s ^ 3 * t + 5 * s * t ^ 2 := by simp; ring

lemma genLucasSeq_six :
    genLucasSeq s t 6 = s ^ 6 + 6 * s ^ 4 * t + 9 * s ^ 2 * t ^ 2 + 2 * t ^ 3 := by simp; ring

/-- Doubling identity $\{2n\}_{s,t} = \langle n \rangle_{s,t} \{n\}_{s,t}$ (`eqn_2n`, line 160). -/
theorem genFibSeq_two_mul (n : ℕ) :
    genFibSeq s t (2 * n) = genLucasSeq s t n * genFibSeq s t n := by
  simp only [genFibSeq_def, genLucasSeq_def]
  rw [LinearRecurrence.lucasU_two_mul, mul_comm]

end RingSequences

section Specializations

/-- Specialization 1 (line 119): $\{n\}_{2,-1} = n$ and $\langle n \rangle_{2,-1} = 2$. -/
theorem genFibSeq_two_neg_one (n : ℕ) : genFibSeq (2 : ℤ) (-1) n = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2]
    push_cast
    ring

theorem genLucasSeq_two_neg_one (n : ℕ) : genLucasSeq (2 : ℤ) (-1) n = 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genLucasSeq_succ_succ, ih1, ih2]
    ring

/-- Specialization 2 (line 120): $\{n\}_{1,1} = F_n$ (Fibonacci numbers) and
$\langle n \rangle_{1,1} = L_n$ (Lucas numbers). -/
theorem genFibSeq_one_one (n : ℕ) : genFibSeq (1 : ℤ) 1 n = Nat.fib n := by
  simp [genFibSeq_def]

theorem genLucasSeq_one_one (n : ℕ) : genLucasSeq (1 : ℤ) 1 n = Nat.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genLucasSeq_succ_succ, ih1, ih2, Nat.lucas_add_two]
    push_cast
    ring

/-- Specialization 3 (line 121): Pell numbers $\{n\}_{2,1} = P_n$ and Pell–Lucas numbers
$\langle n \rangle_{2,1} = Q_n$. -/
theorem genFibSeq_two_one (n : ℕ) : genFibSeq (2 : ℤ) 1 n = Nat.pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2, Nat.pell_add_two]
    push_cast
    ring

theorem genLucasSeq_two_one (n : ℕ) : genLucasSeq (2 : ℤ) 1 n = Nat.pellLucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genLucasSeq_succ_succ, ih1, ih2, Nat.pellLucas_add_two]
    push_cast
    ring

/-- Specialization 4 (lines 122–123): Jacobsthal numbers $\{n\}_{1,2} = J_n$ and
Jacobsthal–Lucas numbers $\langle n \rangle_{1,2} = j_n$. -/
theorem genFibSeq_one_two (n : ℕ) : genFibSeq (1 : ℤ) 2 n = Nat.jacobsthal n := by
  rw [genFibSeq_def, Nat.cast_jacobsthal_eq_lucasU]

theorem genLucasSeq_one_two (n : ℕ) : genLucasSeq (1 : ℤ) 2 n = Nat.jacobsthalLucas n := by
  rw [genLucasSeq_def, Nat.cast_jacobsthalLucas_eq_lucasV]

/-- Specialization 5 (lines 124–125): $\{n\}_{p+q, -pq} = \frac{p^n - q^n}{p - q}$ and
$\langle n \rangle_{p+q, -pq} = p^n + q^n$. -/
theorem genFibSeq_pq {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    (p - q) * genFibSeq (p + q) (-p * q) n = p ^ n - q ^ n := by
  rw [genFibSeq_def, show -(-p * q) = p * q by ring]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow p q n

theorem genLucasSeq_pq {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    genLucasSeq (p + q) (-p * q) n = p ^ n + q ^ n := by
  rw [genLucasSeq_def, show -(-p * q) = p * q by ring]
  exact LinearRecurrence.lucasV_eq_add_pow p q n

theorem genLucasSeq_pq_eq_div {K : Type*} [Field K] {p q : K} {n : ℕ}
    (hn : genFibSeq (p + q) (-p * q) n ≠ 0) :
    genLucasSeq (p + q) (-p * q) n =
      genFibSeq (p + q) (-p * q) (2 * n) / genFibSeq (p + q) (-p * q) n := by
  rw [genFibSeq_two_mul, mul_div_cancel_right₀ _ hn]

/-- Specialization 6 (line 126): Chebyshev polynomials of the second kind
$\{n\}_{2t,-1} = U_{n-1}(t)$ and of the first kind $\langle n \rangle_{2t,-1} = 2 T_n(t)$. -/
theorem genFibSeq_chebyshev {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    genFibSeq (2 * t) (-1) n = (Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2]
    have hU := congrArg (Polynomial.eval t)
      (Polynomial.Chebyshev.U_add_two R ((n : ℤ) - 1))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hU
    have h1 : (n : ℤ) - 1 + 2 = ((n + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have h2 : (n : ℤ) - 1 + 1 = ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [h1, h2] at hU
    rw [hU]
    ring

theorem genLucasSeq_chebyshev {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    genLucasSeq (2 * t) (-1) n = 2 * (Polynomial.Chebyshev.T R n).eval t := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genLucasSeq_succ_succ, ih1, ih2]
    have hT := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_add_two R (n : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hT
    push_cast at hT ⊢
    rw [hT]
    ring

/-- Specialization 7 (line 127): Mersenne numbers $\{n\}_{3,-2} = 2^n - 1$ and
$\langle n \rangle_{3,-2} = 2^n + 1$. -/
theorem genFibSeq_three_neg_two (n : ℕ) : genFibSeq (3 : ℤ) (-2) n = 2 ^ n - 1 := by
  have h := genFibSeq_pq (2 : ℤ) 1 n
  simpa using h

theorem genLucasSeq_three_neg_two (n : ℕ) : genLucasSeq (3 : ℤ) (-2) n = 2 ^ n + 1 := by
  have h := genLucasSeq_pq (2 : ℤ) 1 n
  simpa using h

/-- Specialization 8 (line 128): $(P, -Q)$-Fibonacci and $(P, -Q)$-Lucas sequences, $Q = -1$
($P$-Fibonacci / $P$-Lucas evaluation), and Fibonacci / Lucas polynomials at $(s, t) = (X, 1)$. -/
theorem genFibSeq_neg_eq_lucasU {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    genFibSeq P (-Q) n = LinearRecurrence.lucasU P Q n := by
  simp [genFibSeq_def]

theorem genLucasSeq_neg_eq_lucasV {R : Type*} [CommRing R] (P Q : R) (n : ℕ) :
    genLucasSeq P (-Q) n = LinearRecurrence.lucasV P Q n := by
  simp [genLucasSeq_def]

theorem genFibSeq_one_right_eq_eval_fibonacciPoly {R : Type*} [CommRing R] (P : R) (n : ℕ) :
    genFibSeq P 1 n = (Polynomial.fibonacciPoly R n).eval P := by
  rw [genFibSeq_def, Polynomial.eval_fibonacciPoly_eq_lucasU]

theorem genLucasSeq_one_right_eq_eval_lucasPoly {R : Type*} [CommRing R] (P : R) (n : ℕ) :
    genLucasSeq P 1 n = (Polynomial.lucasPoly R n).eval P := by
  rw [genLucasSeq_def, Polynomial.eval_lucasPoly_eq_lucasV]

theorem genFibSeq_X_one (R : Type*) [CommRing R] (n : ℕ) :
    genFibSeq (Polynomial.X : Polynomial R) 1 n = Polynomial.fibonacciPoly R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2, Polynomial.fibonacciPoly_add_two, one_mul]

theorem genLucasSeq_X_one (R : Type*) [CommRing R] (n : ℕ) :
    genLucasSeq (Polynomial.X : Polynomial R) 1 n = Polynomial.lucasPoly R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [genLucasSeq_succ_succ, ih1, ih2, Polynomial.lucasPoly_add_two, one_mul]

end Specializations

/-! ### Characteristic Roots $\varphi_{s,t}, \varphi'_{s,t}$ and Generalized Functions -/

/-- The positive-branch root $\varphi_{s,t} = \frac{s + \sqrt{s^2 + 4t}}{2}$ of
$x^2 - sx - t = 0$ (line 133). -/
noncomputable def phi (s t : ℂ) : ℂ :=
  (s + (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2

/-- The conjugate root $\varphi'_{s,t} = \frac{s - \sqrt{s^2 + 4t}}{2}$ of
$x^2 - sx - t = 0$ (line 137). -/
noncomputable def phi' (s t : ℂ) : ℂ :=
  (s - (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2

lemma phi_def (s t : ℂ) : phi s t = (s + (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2 := by rfl

lemma phi'_def (s t : ℂ) : phi' s t = (s - (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2 := by rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

lemma phi_add_phi' (s t : ℂ) : phi s t + phi' s t = s := by
  simp only [phi_def, phi'_def]
  ring

lemma phi_sub_phi' (s t : ℂ) : phi s t - phi' s t = (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2) := by
  simp only [phi_def, phi'_def]
  ring

lemma phi_mul_phi' (s t : ℂ) : phi s t * phi' s t = -t := by
  simp only [phi_def, phi'_def]
  have h :
      (s + (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2 *
        ((s - (s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) / 2) =
      (s ^ 2 - ((s ^ 2 + 4 * t) ^ ((1 : ℂ) / 2)) ^ 2) / 4 := by ring
  rw [h, cpow_half_sq]
  ring

lemma phi_sq (s t : ℂ) : phi s t ^ 2 = s * phi s t + t := by
  have hsum := phi_add_phi' s t
  have hprod := phi_mul_phi' s t
  linear_combination phi s t * hsum - hprod

lemma phi'_sq (s t : ℂ) : phi' s t ^ 2 = s * phi' s t + t := by
  have hsum := phi_add_phi' s t
  have hprod := phi_mul_phi' s t
  linear_combination phi' s t * hsum - hprod

lemma phi_ne_zero (s : ℂ) {t : ℂ} (ht : t ≠ 0) : phi s t ≠ 0 := by
  intro h
  have hprod := phi_mul_phi' s t
  rw [h, zero_mul] at hprod
  exact ht (neg_eq_zero.mp hprod.symm)

lemma phi'_ne_zero (s : ℂ) {t : ℂ} (ht : t ≠ 0) : phi' s t ≠ 0 := by
  intro h
  have hprod := phi_mul_phi' s t
  rw [h, mul_zero] at hprod
  exact ht (neg_eq_zero.mp hprod.symm)

lemma phi_sub_phi'_ne_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) : phi s t - phi' s t ≠ 0 := by
  rw [phi_sub_phi']
  intro h
  have hsq := cpow_half_sq (s ^ 2 + 4 * t)
  rw [h, zero_pow (by norm_num)] at hsq
  exact hd hsq.symm

lemma phi_two_neg_one : phi 2 (-1) = 1 := by
  simp [phi_def]
  norm_num

lemma phi'_two_neg_one : phi' 2 (-1) = 1 := by
  simp [phi'_def]
  norm_num

/-- Binet's formula for $\{n\}_{s,t}$. -/
theorem genFibSeq_eq_binet (s t : ℂ) (n : ℕ) :
    (phi s t - phi' s t) * genFibSeq s t n = phi s t ^ n - phi' s t ^ n := by
  have h := genFibSeq_pq (phi s t) (phi' s t) n
  have hsum := phi_add_phi' s t
  have hprod : -phi s t * phi' s t = t := by
    have := phi_mul_phi' s t
    linear_combination -this
  rwa [hsum, hprod] at h

/-- Binet's formula for $\langle n \rangle_{s,t}$. -/
theorem genLucasSeq_eq_binet (s t : ℂ) (n : ℕ) :
    genLucasSeq s t n = phi s t ^ n + phi' s t ^ n := by
  have h := genLucasSeq_pq (phi s t) (phi' s t) n
  have hsum := phi_add_phi' s t
  have hprod : -phi s t * phi' s t = t := by
    have := phi_mul_phi' s t
    linear_combination -this
  rwa [hsum, hprod] at h

/-- Generalized $(s,t)$-Fibonacci function $\{\alpha\}_{s,t}$ for $\alpha \in \mathbb{C}$
(`def_gff`, line 166). -/
noncomputable def genFib (s t α : ℂ) : ℂ :=
  (phi s t ^ α - phi' s t ^ α) / (phi s t - phi' s t)

/-- Generalized $(s,t)$-Lucas function $\langle \alpha \rangle_{s,t}$ for $\alpha \in \mathbb{C}$
(`def_gff`, line 170). -/
noncomputable def genLucas (s t α : ℂ) : ℂ :=
  phi s t ^ α + phi' s t ^ α

lemma genFib_def (s t α : ℂ) :
    genFib s t α = (phi s t ^ α - phi' s t ^ α) / (phi s t - phi' s t) := by rfl

lemma genLucas_def (s t α : ℂ) :
    genLucas s t α = phi s t ^ α + phi' s t ^ α := by rfl

@[simp]
lemma genFib_zero (s t : ℂ) : genFib s t 0 = 0 := by
  simp [genFib_def]

@[simp]
lemma genLucas_zero (s t : ℂ) : genLucas s t 0 = 2 := by
  simp [genLucas_def]; ring

lemma genFib_one {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) : genFib s t 1 = 1 := by
  simp only [genFib_def, Complex.cpow_one]
  exact div_self (phi_sub_phi'_ne_zero hd)

@[simp]
lemma genLucas_one (s t : ℂ) : genLucas s t 1 = s := by
  simp only [genLucas_def, Complex.cpow_one, phi_add_phi']

/-- Agreement of $\{\uparrow n\}_{s,t}$ with the recursive sequence $\{n\}_{s,t}$ when
$s^2 + 4t \ne 0$. -/
theorem genFib_natCast {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    genFib s t n = genFibSeq s t n := by
  simp only [genFib_def, Complex.cpow_natCast]
  rw [← genFibSeq_eq_binet]
  exact mul_div_cancel_left₀ _ (phi_sub_phi'_ne_zero hd)

/-- Agreement of $\langle \uparrow n \rangle_{s,t}$ with the recursive sequence
$\langle n \rangle_{s,t}$. -/
theorem genLucas_natCast (s t : ℂ) (n : ℕ) :
    genLucas s t n = genLucasSeq s t n := by
  simp only [genLucas_def, Complex.cpow_natCast, genLucasSeq_eq_binet]

/-- Example 1 (lines 174–183): evaluation of $\{1/2\}_{s,t}$ and $\langle 1/2 \rangle_{s,t}$
for $s^2 + 4t \ne 0$. -/
theorem genLucas_half (s t : ℂ) :
    genLucas s t ((1 : ℂ) / 2) = phi s t ^ ((1 : ℂ) / 2) + phi' s t ^ ((1 : ℂ) / 2) := by
  rw [genLucas_def]

theorem genFib_half {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) :
    genFib s t ((1 : ℂ) / 2) =
      1 / (phi s t ^ ((1 : ℂ) / 2) + phi' s t ^ ((1 : ℂ) / 2)) := by
  have hdiff : phi s t - phi' s t =
      (phi s t ^ ((1 : ℂ) / 2) - phi' s t ^ ((1 : ℂ) / 2)) *
        (phi s t ^ ((1 : ℂ) / 2) + phi' s t ^ ((1 : ℂ) / 2)) := by
    calc
      phi s t - phi' s t = (phi s t ^ ((1 : ℂ) / 2)) ^ 2 - (phi' s t ^ ((1 : ℂ) / 2)) ^ 2 := by
        rw [cpow_half_sq, cpow_half_sq]
      _ = _ := by ring
  have hne : phi s t ^ ((1 : ℂ) / 2) - phi' s t ^ ((1 : ℂ) / 2) ≠ 0 := by
    intro h0
    apply phi_sub_phi'_ne_zero hd
    rw [hdiff, h0, zero_mul]
  rw [genFib_def, hdiff, div_mul_eq_div_div, div_self hne]

/-- Product identity $\{\alpha\}_{s,t} \langle \alpha \rangle_{s,t} = \{2\alpha\}_{s,t}$. -/
theorem genFib_mul_genLucas (s t α : ℂ) :
    genFib s t α * genLucas s t α = genFib s t (2 * α) := by
  simp only [genFib_def, genLucas_def]
  have h1 : (phi s t ^ α - phi' s t ^ α) * (phi s t ^ α + phi' s t ^ α) =
      (phi s t ^ α) ^ 2 - (phi' s t ^ α) ^ 2 := by ring
  rw [div_mul_eq_mul_div, h1, ← Complex.cpow_mul_nat, ← Complex.cpow_mul_nat]
  congr 2 <;> ring_nf

/-- Negative-argument reflection $\{-\alpha\}_{s,t} = -(-t)^{-\alpha}\{\alpha\}_{s,t}$
(`eqn_neg_fibo`, line 186) under principal-branch logarithm additivity
$-\pi < \arg(\varphi_{s,t}) + \arg(\varphi'_{s,t}) \le \pi$. -/
theorem genFib_neg {s t : ℂ} (ht : t ≠ 0)
    (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
      (phi s t).arg + (phi' s t).arg ≤ Real.pi) (α : ℂ) :
    genFib s t (-α) = -((-t) ^ (-α)) * genFib s t α := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hprod := phi_mul_phi' s t
  have hlog : Complex.log (phi s t) + Complex.log (phi' s t) = Complex.log (-t) := by
    rw [← Complex.log_mul hφ hφ' harg, hprod]
  have h1 : phi s t ^ (-α) = (-t) ^ (-α) * phi' s t ^ α := by
    rw [Complex.cpow_def_of_ne_zero hφ, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr ht),
      Complex.cpow_def_of_ne_zero hφ', ← Complex.exp_add]
    congr 1
    have hlog1 : Complex.log (phi s t) = Complex.log (-t) - Complex.log (phi' s t) :=
      eq_sub_of_add_eq hlog
    rw [hlog1]
    ring
  have h2 : phi' s t ^ (-α) = (-t) ^ (-α) * phi s t ^ α := by
    rw [Complex.cpow_def_of_ne_zero hφ', Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr ht),
      Complex.cpow_def_of_ne_zero hφ, ← Complex.exp_add]
    congr 1
    have hlog2 : Complex.log (phi' s t) = Complex.log (-t) - Complex.log (phi s t) :=
      eq_sub_of_add_eq' hlog
    rw [hlog2]
    ring
  simp only [genFib_def, h1, h2]
  ring

/-- Unconditional negative-index reflection for integer exponents (`m : ℤ`) whenever $t \ne 0$. -/
theorem genFib_neg_intCast {s t : ℂ} (ht : t ≠ 0) (m : ℤ) :
    genFib s t (-m : ℤ) = -((-t) ^ (-m : ℤ)) * genFib s t m := by
  have hφ := phi_ne_zero s ht
  have hφ' := phi'_ne_zero s ht
  have hprod := phi_mul_phi' s t
  have h1 : phi s t ^ (-m : ℤ) = (-t) ^ (-m : ℤ) * phi' s t ^ (m : ℤ) := by
    rw [← hprod, mul_zpow, zpow_neg, zpow_neg, mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ hφ'), mul_one]
  have h2 : phi' s t ^ (-m : ℤ) = (-t) ^ (-m : ℤ) * phi s t ^ (m : ℤ) := by
    rw [← hprod, mul_zpow, zpow_neg, zpow_neg, mul_comm (phi s t ^ m)⁻¹, mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero _ hφ), mul_one]
  simp only [genFib_def, Complex.cpow_intCast, h1, h2]
  ring

/-! ### Section 2.3: The $(s,t)$-Derivative Operator $\mathbf{D}_{s,t}$ -/

/-- The $(s,t)$-derivative operator $\mathbf{D}_{s,t}$ (Definition 3, lines 254–268).
When $s^2 + 4t \ne 0$, $(\mathbf{D}_{s,t} f)(x) =
\frac{f(\varphi_{s,t} x) - f(\varphi'_{s,t} x)}{(\varphi_{s,t} - \varphi'_{s,t})x}$ for $x \ne 0$
and $f'(0)$ at $x = 0$; when $s^2 + 4t = 0$, $(\mathbf{D}_{s,t} f)(x) = f'((s/2)x)$. -/
noncomputable def stDeriv (s t : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  if s ^ 2 + 4 * t = 0 then deriv f ((s / 2) * x)
  else if x = 0 then deriv f 0
  else (f (phi s t * x) - f (phi' s t * x)) / ((phi s t - phi' s t) * x)

/-- The $k$-th iterated $(s,t)$-derivative $\mathbf{D}_{s,t}^k f$. -/
noncomputable def stDerivIter (s t : ℂ) : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => stDeriv s t (stDerivIter s t k f)

lemma stDeriv_of_disc_ne_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f : ℂ → ℂ) {x : ℂ}
    (hx : x ≠ 0) :
    stDeriv s t f x = (f (phi s t * x) - f (phi' s t * x)) / ((phi s t - phi' s t) * x) := by
  simp [stDeriv, hd, hx]

lemma stDeriv_at_zero {s t : ℂ} (hd : s ^ 2 + 4 * t ≠ 0) (f : ℂ → ℂ) :
    stDeriv s t f 0 = deriv f 0 := by
  simp [stDeriv, hd]

lemma stDeriv_of_disc_eq_zero {s t : ℂ} (hd : s ^ 2 + 4 * t = 0) (f : ℂ → ℂ) (x : ℂ) :
    stDeriv s t f x = deriv f ((s / 2) * x) := by
  simp [stDeriv, hd]

@[simp]
lemma stDerivIter_zero (s t : ℂ) (f : ℂ → ℂ) : stDerivIter s t 0 f = f := by rfl

@[simp]
lemma stDerivIter_succ (s t : ℂ) (k : ℕ) (f : ℂ → ℂ) :
    stDerivIter s t (k + 1) f = stDeriv s t (stDerivIter s t k f) := by rfl

end

end Papers.arxiv_2306_07431
