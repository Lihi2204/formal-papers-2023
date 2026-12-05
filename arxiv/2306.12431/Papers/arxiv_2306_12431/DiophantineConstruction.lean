module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Brüdern, Olivier Robert, "On the sum
   of two powered numbers", arXiv:2306.12431, https://arxiv.org/abs/2306.12431v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Elementary Diophantine Decomposition with Bounded Squarefree Kernels

This module formalizes the elementary Diophantine construction of Brüdern and Robert
(`arXiv:2306.12431v1`), proving that every natural number $n \ge 4$ admits a binary additive
representation $n = m_1 + m_2$ with $m_1, m_2 \ge 2$ whose squarefree kernels
$k(m_j) = \mathrm{rad}(m_j)$ satisfy
$$\mathrm{rad}(m_j) \le 2\sqrt[4]{27}\,\sqrt{m_j} \qquad (j = 1, 2).$$

With $A = \frac{1}{2}\sqrt[4]{27}$ and $C = 2\sqrt[4]{27} = 4A$, for each integer $n \ge 7$ one
chooses the unique exponents $a = a(n) \ge 1$ and $b = b(n) \ge 1$ satisfying
$$2^a < \frac{\sqrt{n}}{A} \le 2^{a+1}, \qquad 3^b < A\sqrt{n} \le 3^{b+1},$$
sets $U = \lfloor n / 2^a \rfloor - 1$ and $V = n - 2^a U \in [2^a, 2^{a+1})$, solves the coprime
linear Diophantine equation $V = -2^a W + 3^b w$ with $1 \le w \le 2^a$, and defines the summands
$v = 3^b w$ and $u = n - v = 2^a (U - W)$. The squarefree factors $2^a \mid u$ and $3^b \mid v$
absorb enough multiplicity to force $\mathrm{rad}(u) < C\sqrt{u}$ and $\mathrm{rad}(v) < C\sqrt{v}$
for all $n \ge 7$, while $4 \le n \le 6$ is settled directly by $m_1 = 2$ and $m_2 = n - 2$.

## Main declarations

- `auxConst`, `const`: the constants $A = \frac{1}{2}\sqrt[4]{27}$ and $C = 2\sqrt[4]{27}$ with
  their fourth powers and algebraic relations (`auxConst_pow_four`, `const_pow_four`,
  `const_eq_four_mul_auxConst`, `sqrt_twentySeven_div_auxConst`).
- `dyadicExp`, `triadicExp`: the dyadic and triadic exponents $a(n)$ and $b(n)$ with two-sided
  bounds and uniqueness (`two_pow_dyadicExp_lt`, `sqrt_div_auxConst_le_two_pow_dyadicExp_succ`,
  `three_pow_triadicExp_lt`, `auxConst_mul_sqrt_le_three_pow_triadicExp_succ`,
  `eq_dyadicExp_of_bounds`, `eq_triadicExp_of_bounds`).
- `quot`, `rem`, `smallFactor`, `shift`: the shifted Euclidean quotient $U(n)$, remainder $V(n)$,
  and Bézout-reduced Diophantine solution $(w(n), W(n))$ (`two_pow_dyadicExp_mul_quot_add_rem`,
  `rem_eq_diophantine`).
- `firstSummand`, `secondSummand`: the summands $u(n)$ and $v(n)$, their size bounds, and
  squarefree kernel bounds (`two_pow_mul_three_pow_lt_self`,
  `radical_firstSummand_lt_const_mul_sqrt`, `radical_secondSummand_lt_const_mul_sqrt`,
  `radical_firstSummand_le_const_mul_sqrt`, `radical_secondSummand_le_const_mul_sqrt`).
- `exists_add_eq_and_radical_le_mul_sqrt`, `exists_add_eq_and_radical_le_two_mul_rpow_sqrt`,
  `not_exists_two_le_add_eq_of_lt_four`: the binary representation theorem for all $n \ge 4$ and
  sharpness of the threshold $n \ge 4$.
- `not_three_zpow_two_sub_triadicExp_mul_smallFactor_lt_at_eight`,
  `not_three_zpow_two_sub_mul_lt_of_paper_specs_at_eight`,
  `three_zpow_two_sub_triadicExp_mul_smallFactor_le_and_lt`: counterexamples at $n = 8$ and sharp
  repair for the intermediate inequality $3^{2-b} w \le 2^a / 3^{b-2} < 27 / A^2$.

## Source correspondence

- `main.tex` (`arXiv:2306.12431v1`):
  - `\label{A}` (lines 316–318, 370): `const`, `exists_add_eq_and_radical_le_mul_sqrt`,
    `exists_add_eq_and_radical_le_two_mul_rpow_sqrt`, `not_exists_two_le_add_eq_of_lt_four`.
  - `\label{Defa}` (lines 343–345): `auxConst`, `dyadicExp`, `triadicExp`,
    `two_pow_dyadicExp_lt`, `sqrt_div_auxConst_le_two_pow_dyadicExp_succ`,
    `three_pow_triadicExp_lt`, `auxConst_mul_sqrt_le_three_pow_triadicExp_succ`,
    `one_le_dyadicExp`, `one_le_triadicExp`, `eq_dyadicExp_of_bounds`, `eq_triadicExp_of_bounds`.
  - `\label{1}` (lines 346–348): `quot`, `rem`, `quot_nonneg`,
    `two_pow_dyadicExp_mul_quot_add_rem`, `two_pow_dyadicExp_le_rem`,
    `rem_lt_two_pow_dyadicExp_succ`.
  - `\label{2}` (lines 349–351): `smallFactor`, `shift`, `one_le_smallFactor`,
    `smallFactor_le_two_pow`, `rem_eq_diophantine`.
  - `\label{defuv}`, `\label{4}` (lines 352–369): `secondSummand`, `firstSummand`,
    `firstSummand_cast_eq`, `three_pow_le_secondSummand`, `secondSummand_le_mul_pow`,
    `two_pow_mul_three_pow_lt_self`, `firstSummand_add_secondSummand`, `two_pow_le_firstSummand`,
    `two_le_firstSummand`, `two_le_secondSummand`, `sqrt_div_two_mul_auxConst_le_firstSummand`,
    `auxConst_mul_sqrt_div_three_le_secondSummand`, `radical_secondSummand_lt_const_mul_sqrt`,
    `radical_firstSummand_lt_const_mul_sqrt`, `radical_secondSummand_le_const_mul_sqrt`,
    `radical_firstSummand_le_const_mul_sqrt`,
    `not_three_zpow_two_sub_triadicExp_mul_smallFactor_lt_at_eight`,
    `not_three_zpow_two_sub_mul_lt_of_paper_specs_at_eight`,
    `three_zpow_two_sub_triadicExp_mul_smallFactor_le_and_lt`.

## Formalization notes

- `main.tex:359` (`arXiv:2306.12431v1`): the displayed inequality
  $3^{2-b} w < 2^a / 3^{b-2}$ is written strictly, whereas $1 \le w \le 2^a$ only yields the
  non-strict bound $3^{2-b} w \le 2^a / 3^{b-2}$, with equality whenever $2^a \mid n$ (for example
  at $n = 8$, where $a = 1$, $b = 1$, $w = 2$, and $3^{2-b} w = 2^a / 3^{b-2} = 6$, disproved in
  `not_three_zpow_two_sub_triadicExp_mul_smallFactor_lt_at_eight` and for arbitrary choices of
  $(a, b, W, w)$ in `not_three_zpow_two_sub_mul_lt_of_paper_specs_at_eight`). Because the next
  inequality $2^a / 3^{b-2} < 27 / A^2$ remains strict, the sharp bound
  $3^{2-b} w \le 2^a / 3^{b-2} < 27 / A^2$
  (`three_zpow_two_sub_triadicExp_mul_smallFactor_le_and_lt`) still implies
  $\mathrm{rad}(v) < (\sqrt{27}/A)\sqrt{v}$ and leaves the main theorem unchanged.
-/

public section

namespace Papers.arxiv_2306_12431

open UniqueFactorizationMonoid

/-! ### Constants $A = \frac{1}{2}\sqrt[4]{27}$ and $C = 2\sqrt[4]{27}$ -/

/-- The auxiliary constant $A = \frac{1}{2}\sqrt[4]{27}$ governing the dyadic and triadic scales in
Brüdern and Robert's construction. -/
noncomputable def auxConst : ℝ :=
  (1 / 2 : ℝ) * (27 : ℝ) ^ (1 / 4 : ℝ)

/-- The constant $C = 2\sqrt[4]{27}$ in the upper bound $\mathrm{rad}(m_j) \le C\sqrt{m_j}$ for
binary additive representations $n = m_1 + m_2$. -/
noncomputable def const : ℝ :=
  2 * (27 : ℝ) ^ (1 / 4 : ℝ)

/-- Explicit formula for `auxConst`. -/
theorem auxConst_def : auxConst = (1 / 2 : ℝ) * (27 : ℝ) ^ (1 / 4 : ℝ) := by rfl

/-- Explicit formula for `const`. -/
theorem const_def : const = 2 * (27 : ℝ) ^ (1 / 4 : ℝ) := by rfl

/-- Positivity of $A = \frac{1}{2}\sqrt[4]{27}$. -/
theorem auxConst_pos : 0 < auxConst := by
  rw [auxConst_def]; positivity

/-- Positivity of $C = 2\sqrt[4]{27}$. -/
theorem const_pos : 0 < const := by
  rw [const_def]; positivity

private lemma rpow_twentySeven_quarter_pow_four : ((27 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 27 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 27)]
  norm_num

private lemma rpow_twentySeven_quarter_sq : ((27 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 27 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 27)]
  norm_num

/-- Exact fourth power $A^4 = 27 / 16$. -/
theorem auxConst_pow_four : auxConst ^ 4 = 27 / 16 := by
  rw [auxConst_def, mul_pow, rpow_twentySeven_quarter_pow_four]; norm_num

/-- Exact fourth power $C^4 = 432$. -/
theorem const_pow_four : const ^ 4 = 432 := by
  rw [const_def, mul_pow, rpow_twentySeven_quarter_pow_four]; norm_num

/-- Since $2^4 = 16 < 27$, the auxiliary constant $A = \frac{1}{2}\sqrt[4]{27}$ exceeds $1$. -/
theorem one_lt_auxConst : 1 < auxConst := by
  by_contra! hle
  have := pow_le_pow_left₀ auxConst_pos.le hle 4
  linarith [auxConst_pow_four]

private lemma four_lt_const : 4 < const := by
  by_contra! hle
  have := pow_le_pow_left₀ const_pos.le hle 4
  linarith [const_pow_four]

/-- Linear relation $C = 4A$. -/
theorem const_eq_four_mul_auxConst : const = 4 * auxConst := by
  rw [const_def, auxConst_def]; ring

private lemma auxConst_mul_const : auxConst * const = Real.sqrt 27 := by
  calc
    auxConst * const = ((27 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [auxConst_def, const_def]; ring
    _ = Real.sqrt 27 := rpow_twentySeven_quarter_sq

/-- Ratio identity $\sqrt{27} / A = C$. -/
theorem sqrt_twentySeven_div_auxConst : Real.sqrt 27 / auxConst = const := by
  rw [div_eq_iff auxConst_pos.ne', mul_comm]
  exact auxConst_mul_const.symm

/-! ### Dyadic and Triadic Exponents $a(n)$ and $b(n)$ -/

private lemma exists_pow_succ_ge (x : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    ∃ k : ℕ, x ≤ (b : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k, hk.le.trans ?_⟩
  have hpow : k ≤ b ^ (k + 1) :=
    k.lt_two_pow_self.le.trans <|
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)).trans (Nat.pow_le_pow_left hb _)
  exact_mod_cast hpow

/-- The dyadic exponent $a(n)$, defined as the least $k \in \mathbb{N}$ such that
$\sqrt{n} / A \le 2^{k+1}$. For $n \ge 7$ it is the unique natural number satisfying
$2^{a(n)} < \sqrt{n} / A \le 2^{a(n)+1}$. -/
noncomputable def dyadicExp (n : ℕ) : ℕ :=
  sInf {k : ℕ | Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (k + 1)}

/-- The triadic exponent $b(n)$, defined as the least $k \in \mathbb{N}$ such that
$A\sqrt{n} \le 3^{k+1}$. For $n \ge 7$ it is the unique natural number satisfying
$3^{b(n)} < A\sqrt{n} \le 3^{b(n)+1}$. -/
noncomputable def triadicExp (n : ℕ) : ℕ :=
  sInf {k : ℕ | auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (k + 1)}

/-- Explicit formula for `dyadicExp`. -/
theorem dyadicExp_def (n : ℕ) :
    dyadicExp n = sInf {k : ℕ | Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (k + 1)} := by rfl

/-- Explicit formula for `triadicExp`. -/
theorem triadicExp_def (n : ℕ) :
    triadicExp n = sInf {k : ℕ | auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (k + 1)} := by rfl

/-- Upper dyadic bound $\sqrt{n} / A \le 2^{a(n)+1}$. -/
theorem sqrt_div_auxConst_le_two_pow_dyadicExp_succ (n : ℕ) :
    Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (dyadicExp n + 1) := by
  rw [dyadicExp_def]
  obtain ⟨k, hk⟩ := exists_pow_succ_ge (b := 2) (Real.sqrt n / auxConst) (by decide)
  exact Nat.sInf_mem (s := {k : ℕ | Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (k + 1)})
    ⟨k, by simpa using hk⟩

/-- Upper triadic bound $A\sqrt{n} \le 3^{b(n)+1}$. -/
theorem auxConst_mul_sqrt_le_three_pow_triadicExp_succ (n : ℕ) :
    auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (triadicExp n + 1) := by
  rw [triadicExp_def]
  obtain ⟨k, hk⟩ := exists_pow_succ_ge (b := 3) (auxConst * Real.sqrt n) (by decide)
  exact Nat.sInf_mem (s := {k : ℕ | auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (k + 1)})
    ⟨k, by simpa using hk⟩

private lemma two_lt_sqrt_div_auxConst {n : ℕ} (hn : 7 ≤ n) :
    2 < Real.sqrt n / auxConst := by
  rw [lt_div_iff₀ auxConst_pos]
  by_contra! hle
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg n) hle 4
  have hsqrt4 : (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 := by
    calc
      (Real.sqrt n) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have haux4 : (2 * auxConst) ^ 4 = 27 := by
    rw [mul_pow, auxConst_pow_four]; norm_num
  have hn_cast : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma three_lt_auxConst_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    3 < auxConst * Real.sqrt n := by
  by_contra! hle
  have hpow := pow_le_pow_left₀
    (mul_nonneg auxConst_pos.le (Real.sqrt_nonneg n)) hle 4
  have hlhs : (auxConst * Real.sqrt n) ^ 4 = (27 / 16 : ℝ) * (n : ℝ) ^ 2 := by
    calc
      (auxConst * Real.sqrt n) ^ 4 = auxConst ^ 4 * ((Real.sqrt n) ^ 2) ^ 2 := by ring
      _ = (27 / 16 : ℝ) * (n : ℝ) ^ 2 := by
        rw [auxConst_pow_four, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn_cast : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- For $n \ge 7$, the dyadic exponent satisfies $a(n) \ge 1$. -/
theorem one_le_dyadicExp {n : ℕ} (hn : 7 ≤ n) : 1 ≤ dyadicExp n := by
  by_contra! ha0
  have ha_eq : dyadicExp n = 0 := by omega
  have hup := sqrt_div_auxConst_le_two_pow_dyadicExp_succ n
  rw [ha_eq] at hup
  norm_num at hup
  linarith [two_lt_sqrt_div_auxConst hn]

/-- For $n \ge 7$, the triadic exponent satisfies $b(n) \ge 1$. -/
theorem one_le_triadicExp {n : ℕ} (hn : 7 ≤ n) : 1 ≤ triadicExp n := by
  by_contra! hb0
  have hb_eq : triadicExp n = 0 := by omega
  have hup := auxConst_mul_sqrt_le_three_pow_triadicExp_succ n
  rw [hb_eq] at hup
  norm_num at hup
  linarith [three_lt_auxConst_mul_sqrt hn]

/-- Strict lower dyadic bound $2^{a(n)} < \sqrt{n} / A$ for $n \ge 7$. -/
theorem two_pow_dyadicExp_lt {n : ℕ} (hn : 7 ≤ n) :
    (2 : ℝ) ^ dyadicExp n < Real.sqrt n / auxConst := by
  have ha1 := one_le_dyadicExp hn
  by_contra! hle
  have hmem : dyadicExp n - 1 ∈ {k : ℕ | Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (k + 1)} := by
    change Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (dyadicExp n - 1 + 1)
    rwa [Nat.sub_add_cancel ha1]
  have hmin := Nat.sInf_le hmem
  rw [← dyadicExp_def] at hmin
  omega

/-- Strict lower triadic bound $3^{b(n)} < A\sqrt{n}$ for $n \ge 7$. -/
theorem three_pow_triadicExp_lt {n : ℕ} (hn : 7 ≤ n) :
    (3 : ℝ) ^ triadicExp n < auxConst * Real.sqrt n := by
  have hb1 := one_le_triadicExp hn
  by_contra! hle
  have hmem : triadicExp n - 1 ∈ {k : ℕ | auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (k + 1)} := by
    change auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (triadicExp n - 1 + 1)
    rwa [Nat.sub_add_cancel hb1]
  have hmin := Nat.sInf_le hmem
  rw [← triadicExp_def] at hmin
  omega

/-- Uniqueness characterization of the dyadic exponent $a(n)$ by
$2^k < \sqrt{n} / A \le 2^{k+1}$. -/
theorem eq_dyadicExp_of_bounds {n k : ℕ}
    (hlow : (2 : ℝ) ^ k < Real.sqrt n / auxConst)
    (hhigh : Real.sqrt n / auxConst ≤ (2 : ℝ) ^ (k + 1)) :
    k = dyadicExp n := by
  have hle : dyadicExp n ≤ k := by
    rw [dyadicExp_def]
    exact Nat.sInf_le hhigh
  by_contra hne
  have hpow : (2 : ℝ) ^ (dyadicExp n + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [sqrt_div_auxConst_le_two_pow_dyadicExp_succ n]

/-- Uniqueness characterization of the triadic exponent $b(n)$ by $3^k < A\sqrt{n} \le 3^{k+1}$. -/
theorem eq_triadicExp_of_bounds {n k : ℕ}
    (hlow : (3 : ℝ) ^ k < auxConst * Real.sqrt n)
    (hhigh : auxConst * Real.sqrt n ≤ (3 : ℝ) ^ (k + 1)) :
    k = triadicExp n := by
  have hle : triadicExp n ≤ k := by
    rw [triadicExp_def]
    exact Nat.sInf_le hhigh
  by_contra hne
  have hpow : (3 : ℝ) ^ (triadicExp n + 1) ≤ (3 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [auxConst_mul_sqrt_le_three_pow_triadicExp_succ n]

/-! ### Shifted Quotient $U(n)$, Remainder $V(n)$, and Linear Diophantine Solution $(w(n), W(n))$ -/

/-- The shifted dyadic quotient $U(n) = \lfloor n / 2^{a(n)} \rfloor - 1 \in \mathbb{Z}$. -/
noncomputable def quot (n : ℕ) : ℤ :=
  ((n / 2 ^ dyadicExp n : ℕ) : ℤ) - 1

/-- The shifted dyadic remainder $V(n) = n - 2^{a(n)} U(n) \in \mathbb{Z}$. -/
noncomputable def rem (n : ℕ) : ℤ :=
  (n : ℤ) - (2 : ℤ) ^ dyadicExp n * quot n

/-- The Bézout-reduced positive coefficient $w(n) \in \{1, \dots, 2^{a(n)}\}$ solving
$3^{b(n)} w(n) \equiv V(n) \pmod{2^{a(n)}}$. -/
noncomputable def smallFactor (n : ℕ) : ℕ :=
  (((rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) %
    (2 : ℤ) ^ dyadicExp n) + 1).natAbs

/-- The integer shift $W(n) = (3^{b(n)} w(n) - V(n)) / 2^{a(n)}$ satisfying
$V(n) = -2^{a(n)} W(n) + 3^{b(n)} w(n)$. -/
noncomputable def shift (n : ℕ) : ℤ :=
  ((3 : ℤ) ^ triadicExp n * (smallFactor n : ℤ) - rem n) / (2 : ℤ) ^ dyadicExp n

/-- Explicit formula for `quot`. -/
theorem quot_def (n : ℕ) : quot n = ((n / 2 ^ dyadicExp n : ℕ) : ℤ) - 1 := by rfl

/-- Explicit formula for `rem`. -/
theorem rem_def (n : ℕ) : rem n = (n : ℤ) - (2 : ℤ) ^ dyadicExp n * quot n := by rfl

/-- Explicit formula for `smallFactor`. -/
theorem smallFactor_def (n : ℕ) :
    smallFactor n =
      (((rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) %
        (2 : ℤ) ^ dyadicExp n) + 1).natAbs := by rfl

/-- Explicit formula for `shift`. -/
theorem shift_def (n : ℕ) :
    shift n =
      ((3 : ℤ) ^ triadicExp n * (smallFactor n : ℤ) - rem n) / (2 : ℤ) ^ dyadicExp n := by rfl

/-- For $n \ge 7$, we have $2^{a(n)} < n$, so $U(n) = \lfloor n / 2^{a(n)} \rfloor - 1 \ge 0$. -/
theorem quot_nonneg {n : ℕ} (hn : 7 ≤ n) : 0 ≤ quot n := by
  have hlt_real : ((2 ^ dyadicExp n : ℕ) : ℝ) < (n : ℝ) := by
    have h1 := two_pow_dyadicExp_lt hn
    have h2 : Real.sqrt n / auxConst ≤ Real.sqrt n :=
      div_le_self (Real.sqrt_nonneg n) one_lt_auxConst.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h3 : Real.sqrt n ≤ (n : ℝ) := by
      have hsq : (Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
      nlinarith [Real.sqrt_nonneg n]
    simpa using h1.trans_le (h2.trans h3)
  have hlt_nat : 2 ^ dyadicExp n < n := by exact_mod_cast hlt_real
  have hdiv_pos : 1 ≤ n / 2 ^ dyadicExp n := Nat.div_pos hlt_nat.le (by positivity)
  rw [quot_def]; omega

/-- Division-with-shift identity $2^{a(n)} U(n) + V(n) = n$. -/
theorem two_pow_dyadicExp_mul_quot_add_rem (n : ℕ) :
    (2 : ℤ) ^ dyadicExp n * quot n + rem n = n := by
  rw [rem_def]; ring

private lemma rem_eq_mod_add_two_pow (n : ℕ) :
    rem n = ((n % 2 ^ dyadicExp n : ℕ) : ℤ) + (2 : ℤ) ^ dyadicExp n := by
  have hcast : (2 : ℤ) ^ dyadicExp n * ((n / 2 ^ dyadicExp n : ℕ) : ℤ) +
      ((n % 2 ^ dyadicExp n : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_add_mod n (2 ^ dyadicExp n)
  rw [rem_def, quot_def]; linarith

/-- Lower bound $2^{a(n)} \le V(n)$ on the shifted remainder. -/
theorem two_pow_dyadicExp_le_rem (n : ℕ) : (2 : ℤ) ^ dyadicExp n ≤ rem n := by
  rw [rem_eq_mod_add_two_pow]; omega

/-- Strict upper bound $V(n) < 2^{a(n)+1}$ on the shifted remainder. -/
theorem rem_lt_two_pow_dyadicExp_succ (n : ℕ) :
    rem n < (2 : ℤ) ^ (dyadicExp n + 1) := by
  have hmod_int : ((n % 2 ^ dyadicExp n : ℕ) : ℤ) < (2 : ℤ) ^ dyadicExp n := by
    exact_mod_cast Nat.mod_lt n (by positivity)
  rw [rem_eq_mod_add_two_pow, pow_succ']; linarith

private lemma smallFactor_cast_eq (n : ℕ) :
    (smallFactor n : ℤ) =
      ((rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) %
        (2 : ℤ) ^ dyadicExp n) + 1 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ dyadicExp n := by positivity
  have hnonneg : 0 ≤
      ((rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) %
        (2 : ℤ) ^ dyadicExp n) + 1 := by
    linarith [Int.emod_nonneg
      (rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) hpos.ne']
  rw [smallFactor_def, Int.natAbs_of_nonneg hnonneg]

/-- Lower bound $1 \le w(n)$ on the Bézout-reduced coefficient. -/
theorem one_le_smallFactor (n : ℕ) : 1 ≤ smallFactor n := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ dyadicExp n := by positivity
  have h1 : (1 : ℤ) ≤ (smallFactor n : ℤ) := by
    rw [smallFactor_cast_eq]
    linarith [Int.emod_nonneg
      (rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) hpos.ne']
  exact_mod_cast h1

/-- Upper bound $w(n) \le 2^{a(n)}$ on the Bézout-reduced coefficient. -/
theorem smallFactor_le_two_pow (n : ℕ) : smallFactor n ≤ 2 ^ dyadicExp n := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ dyadicExp n := by positivity
  have hle : (smallFactor n : ℤ) ≤ (2 : ℤ) ^ dyadicExp n := by
    rw [smallFactor_cast_eq]
    have hlt := Int.emod_lt_of_pos
      (rem n * Int.gcdA ((3 : ℤ) ^ triadicExp n) ((2 : ℤ) ^ dyadicExp n) - 1) hpos
    omega
  exact_mod_cast hle

/-- Linear Diophantine representation $V(n) = -2^{a(n)} W(n) + 3^{b(n)} w(n)$. -/
theorem rem_eq_diophantine (n : ℕ) :
    rem n = -(2 : ℤ) ^ dyadicExp n * shift n + (3 : ℤ) ^ triadicExp n * smallFactor n := by
  set a := dyadicExp n
  set b := triadicExp n
  set V := rem n
  have hcop : Nat.Coprime (3 ^ b) (2 ^ a) := (by decide : Nat.Coprime 3 2).pow b a
  have hgcd : (Int.gcd ((3 : ℤ) ^ b) ((2 : ℤ) ^ a) : ℤ) = 1 := by
    have hnat : Int.gcd ((3 : ℤ) ^ b) ((2 : ℤ) ^ a) = 1 := by
      simpa [Int.gcd] using hcop.gcd_eq_one
    exact_mod_cast hnat
  have hbezout : (1 : ℤ) =
      (3 : ℤ) ^ b * Int.gcdA ((3 : ℤ) ^ b) ((2 : ℤ) ^ a) +
        (2 : ℤ) ^ a * Int.gcdB ((3 : ℤ) ^ b) ((2 : ℤ) ^ a) := by
    rw [← hgcd]; exact Int.gcd_eq_gcd_ab ((3 : ℤ) ^ b) ((2 : ℤ) ^ a)
  set w₀ : ℤ := V * Int.gcdA ((3 : ℤ) ^ b) ((2 : ℤ) ^ a)
  have hw_eq : (smallFactor n : ℤ) = w₀ - (2 : ℤ) ^ a * ((w₀ - 1) / (2 : ℤ) ^ a) := by
    rw [smallFactor_cast_eq, Int.emod_def]; ring
  have hdvd : (2 : ℤ) ^ a ∣ (3 : ℤ) ^ b * (smallFactor n : ℤ) - V := by
    refine ⟨-(3 : ℤ) ^ b * ((w₀ - 1) / (2 : ℤ) ^ a) -
      V * Int.gcdB ((3 : ℤ) ^ b) ((2 : ℤ) ^ a), ?_⟩
    have hV1 : V = V * 1 := (mul_one V).symm
    calc
      (3 : ℤ) ^ b * (smallFactor n : ℤ) - V =
          (3 : ℤ) ^ b * (w₀ - (2 : ℤ) ^ a * ((w₀ - 1) / (2 : ℤ) ^ a)) -
            V * ((3 : ℤ) ^ b * Int.gcdA ((3 : ℤ) ^ b) ((2 : ℤ) ^ a) +
              (2 : ℤ) ^ a * Int.gcdB ((3 : ℤ) ^ b) ((2 : ℤ) ^ a)) := by
        rw [hw_eq, ← hbezout, ← hV1]
      _ = (2 : ℤ) ^ a * (-(3 : ℤ) ^ b * ((w₀ - 1) / (2 : ℤ) ^ a) -
            V * Int.gcdB ((3 : ℤ) ^ b) ((2 : ℤ) ^ a)) := by
        dsimp only [w₀]; ring
  have hmul : (2 : ℤ) ^ a * shift n = (3 : ℤ) ^ b * (smallFactor n : ℤ) - V := by
    rw [shift_def]; exact Int.mul_ediv_cancel' hdvd
  linarith

/-! ### Summands $u(n)$ and $v(n)$ and Squarefree Kernel Estimates -/

/-- The second summand $v(n) = 3^{b(n)} w(n)$ in Brüdern and Robert's decomposition. -/
noncomputable def secondSummand (n : ℕ) : ℕ :=
  3 ^ triadicExp n * smallFactor n

/-- The complementary first summand $u(n) = n - v(n)$, which equals $2^{a(n)} (U(n) - W(n))$ for
$n \ge 7$. -/
noncomputable def firstSummand (n : ℕ) : ℕ :=
  n - secondSummand n

/-- Explicit formula for `secondSummand`. -/
theorem secondSummand_def (n : ℕ) :
    secondSummand n = 3 ^ triadicExp n * smallFactor n := by rfl

/-- Explicit formula for `firstSummand`. -/
theorem firstSummand_def (n : ℕ) : firstSummand n = n - secondSummand n := by rfl

/-- Lower bound $3^{b(n)} \le v(n)$ on the second summand. -/
theorem three_pow_le_secondSummand (n : ℕ) : 3 ^ triadicExp n ≤ secondSummand n := by
  rw [secondSummand_def]
  exact Nat.le_mul_of_pos_right _ (one_le_smallFactor n)

/-- Upper bound $v(n) \le 2^{a(n)} 3^{b(n)}$ on the second summand. -/
theorem secondSummand_le_mul_pow (n : ℕ) :
    secondSummand n ≤ 2 ^ dyadicExp n * 3 ^ triadicExp n := by
  rw [secondSummand_def, mul_comm]
  exact Nat.mul_le_mul_right _ (smallFactor_le_two_pow n)

/-- Product bound $2^{a(n)} 3^{b(n)} < n$ for $n \ge 7$. -/
theorem two_pow_mul_three_pow_lt_self {n : ℕ} (hn : 7 ≤ n) :
    2 ^ dyadicExp n * 3 ^ triadicExp n < n := by
  have hmul : (2 : ℝ) ^ dyadicExp n * (3 : ℝ) ^ triadicExp n <
      (Real.sqrt n / auxConst) * (auxConst * Real.sqrt n) :=
    mul_lt_mul'' (two_pow_dyadicExp_lt hn) (three_pow_triadicExp_lt hn)
      (by positivity) (by positivity)
  have hprod : (Real.sqrt n / auxConst) * (auxConst * Real.sqrt n) = (n : ℝ) := by
    have hA : auxConst ≠ 0 := auxConst_pos.ne'
    calc
      (Real.sqrt n / auxConst) * (auxConst * Real.sqrt n) = (Real.sqrt n) ^ 2 := by
        field_simp [hA]
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [hprod] at hmul
  exact_mod_cast hmul

/-- Additive decomposition $u(n) + v(n) = n$ for $n \ge 7$. -/
theorem firstSummand_add_secondSummand {n : ℕ} (hn : 7 ≤ n) :
    firstSummand n + secondSummand n = n := by
  have hv_lt : secondSummand n < n :=
    (secondSummand_le_mul_pow n).trans_lt (two_pow_mul_three_pow_lt_self hn)
  rw [firstSummand_def]
  exact Nat.sub_add_cancel hv_lt.le

/-- Divisibility representation $u(n) = 2^{a(n)} (U(n) - W(n))$ in $\mathbb{Z}$ for $n \ge 7$. -/
theorem firstSummand_cast_eq {n : ℕ} (hn : 7 ≤ n) :
    (firstSummand n : ℤ) = (2 : ℤ) ^ dyadicExp n * (quot n - shift n) := by
  have hsum : (firstSummand n : ℤ) + (secondSummand n : ℤ) = (n : ℤ) := by
    exact_mod_cast firstSummand_add_secondSummand hn
  have hn_eq := two_pow_dyadicExp_mul_quot_add_rem n
  have hv_eq := rem_eq_diophantine n
  have hv_cast : (secondSummand n : ℤ) =
      (3 : ℤ) ^ triadicExp n * (smallFactor n : ℤ) := by
    rw [secondSummand_def]; push_cast; rfl
  linarith

/-- Lower bound $2^{a(n)} \le u(n)$ on the first summand for $n \ge 7$. -/
theorem two_pow_le_firstSummand {n : ℕ} (hn : 7 ≤ n) :
    2 ^ dyadicExp n ≤ firstSummand n := by
  have hv_lt : secondSummand n < n :=
    (secondSummand_le_mul_pow n).trans_lt (two_pow_mul_three_pow_lt_self hn)
  have hu_pos : (0 : ℤ) < (firstSummand n : ℤ) := by
    rw [firstSummand_def]; omega
  have hcast := firstSummand_cast_eq hn
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ dyadicExp n := by positivity
  have hdiff_pos : 1 ≤ quot n - shift n := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos h2pos.le (by omega : quot n - shift n ≤ 0)
    linarith
  have hge_int : (2 : ℤ) ^ dyadicExp n ≤ (firstSummand n : ℤ) := by
    rw [hcast]; nlinarith
  exact_mod_cast hge_int

/-- For $n \ge 7$, the first summand satisfies $u(n) \ge 2$. -/
theorem two_le_firstSummand {n : ℕ} (hn : 7 ≤ n) : 2 ≤ firstSummand n :=
  (Nat.pow_le_pow_right (by decide) (one_le_dyadicExp hn)).trans (two_pow_le_firstSummand hn)

/-- For $n \ge 7$, the second summand satisfies $v(n) \ge 2$. -/
theorem two_le_secondSummand {n : ℕ} (hn : 7 ≤ n) : 2 ≤ secondSummand n :=
  (by decide : 2 ≤ 3 ^ 1).trans <|
    (Nat.pow_le_pow_right (by decide) (one_le_triadicExp hn)).trans
      (three_pow_le_secondSummand n)

/-- Quantitative lower bound $\sqrt{n} / (2A) \le u(n)$ for $n \ge 7$. -/
theorem sqrt_div_two_mul_auxConst_le_firstSummand {n : ℕ} (hn : 7 ≤ n) :
    Real.sqrt n / (2 * auxConst) ≤ (firstSummand n : ℝ) := by
  have hup := sqrt_div_auxConst_le_two_pow_dyadicExp_succ n
  have hdiv : Real.sqrt n / (2 * auxConst) ≤ (2 : ℝ) ^ dyadicExp n := by
    rw [div_le_iff₀ (mul_pos zero_lt_two auxConst_pos)]
    rw [div_le_iff₀ auxConst_pos, pow_succ'] at hup
    linarith
  have hu : ((2 ^ dyadicExp n : ℕ) : ℝ) ≤ (firstSummand n : ℝ) := by
    exact_mod_cast two_pow_le_firstSummand hn
  exact hdiv.trans (by simpa using hu)

/-- Quantitative lower bound $A\sqrt{n} / 3 \le v(n)$. -/
theorem auxConst_mul_sqrt_div_three_le_secondSummand (n : ℕ) :
    auxConst * Real.sqrt n / 3 ≤ (secondSummand n : ℝ) := by
  have hup := auxConst_mul_sqrt_le_three_pow_triadicExp_succ n
  have hdiv : auxConst * Real.sqrt n / 3 ≤ (3 : ℝ) ^ triadicExp n := by
    rw [pow_succ'] at hup; linarith
  have hv : ((3 ^ triadicExp n : ℕ) : ℝ) ≤ (secondSummand n : ℝ) := by
    exact_mod_cast three_pow_le_secondSummand n
  exact hdiv.trans (by simpa using hv)

private lemma radical_prime_pow_mul_le {p k m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    radical (p ^ k * m) ≤ p * m := by
  have hmul : radical (p ^ k * m) ≤ radical (p ^ k) * radical m :=
    Nat.le_of_dvd (mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
  have hpk : radical (p ^ k) ≤ p := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hp.one_lt.le]
    · rw [radical_pow p hk, radical_of_prime hp.prime, normalize_eq]
  exact hmul.trans (Nat.mul_le_mul hpk (Nat.radical_le_self_iff.mpr (by omega)))

/-- Strict squarefree kernel bound $\mathrm{rad}(v(n)) < C\sqrt{v(n)}$ for $n \ge 7$. -/
theorem radical_secondSummand_lt_const_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    ((radical (secondSummand n) : ℕ) : ℝ) < const * Real.sqrt (secondSummand n) := by
  set a := dyadicExp n
  set b := triadicExp n
  set w := smallFactor n
  set v := secondSummand n
  have hw1 := one_le_smallFactor n
  have hrad_real : ((radical v : ℕ) : ℝ) ≤ 3 * (w : ℝ) := by
    exact_mod_cast radical_prime_pow_mul_le Nat.prime_three hw1
  have hw_le_2a : (w : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast smallFactor_le_two_pow n
  have hA_pos := auxConst_pos
  have hC_pos := const_pos
  have hAw_lt : auxConst * (w : ℝ) < Real.sqrt n := by
    have hlt := two_pow_dyadicExp_lt hn
    rw [lt_div_iff₀ hA_pos] at hlt
    have := mul_le_mul_of_nonneg_right hw_le_2a hA_pos.le
    linarith
  have hA2w_lt : auxConst ^ 2 * (w : ℝ) < 3 * (3 : ℝ) ^ b := by
    have h1 := mul_lt_mul_of_pos_left hAw_lt hA_pos
    have h2 := auxConst_mul_sqrt_le_three_pow_triadicExp_succ n
    rw [pow_succ'] at h2
    linarith
  have hAC_sq : auxConst ^ 2 * const ^ 2 = 27 := by
    calc
      auxConst ^ 2 * const ^ 2 = (auxConst * const) ^ 2 := by ring
      _ = (Real.sqrt 27) ^ 2 := by rw [auxConst_mul_const]
      _ = 27 := Real.sq_sqrt (by norm_num)
  have h9w_lt : 9 * (w : ℝ) < const ^ 2 * (3 : ℝ) ^ b := by
    have := mul_lt_mul_of_pos_left hA2w_lt (sq_pos_of_pos hC_pos)
    nlinarith [hAC_sq]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw1
  have hv_eq_real : (v : ℝ) = (3 : ℝ) ^ b * (w : ℝ) := by exact_mod_cast (rfl : v = 3 ^ b * w)
  have hsq_lt : (3 * (w : ℝ)) ^ 2 < (const * Real.sqrt (v : ℝ)) ^ 2 := by
    have hrhs : (const * Real.sqrt (v : ℝ)) ^ 2 = const ^ 2 * ((3 : ℝ) ^ b * (w : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg v), hv_eq_real]
    rw [hrhs]; nlinarith [h9w_lt, hw_pos]
  have h3w_lt : 3 * (w : ℝ) < const * Real.sqrt (v : ℝ) := by
    have hrhs_nonneg : 0 ≤ const * Real.sqrt (v : ℝ) :=
      mul_nonneg hC_pos.le (Real.sqrt_nonneg v)
    nlinarith [hsq_lt, hw_pos, hrhs_nonneg]
  exact hrad_real.trans_lt h3w_lt

/-- Strict squarefree kernel bound $\mathrm{rad}(u(n)) < C\sqrt{u(n)}$ for $n \ge 7$. -/
theorem radical_firstSummand_lt_const_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    ((radical (firstSummand n) : ℕ) : ℝ) < const * Real.sqrt (firstSummand n) := by
  set a := dyadicExp n
  set u := firstSummand n
  have hcast := firstSummand_cast_eq hn
  set q : ℕ := (quot n - shift n).natAbs
  have hu2 := two_le_firstSummand hn
  have hq_nonneg : 0 ≤ quot n - shift n := by
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
    by_contra! hneg
    have hmul_neg := mul_neg_of_pos_of_neg h2pos hneg
    dsimp only [a] at hmul_neg
    omega
  have hu_eq : u = 2 ^ a * q := by
    have hq_cast : (q : ℤ) = quot n - shift n := Int.natAbs_of_nonneg hq_nonneg
    have hu_int : (u : ℤ) = ((2 ^ a * q : ℕ) : ℤ) := by push_cast; rw [hq_cast]; exact hcast
    exact_mod_cast hu_int
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero, mul_zero] at hu_eq
    omega
  have hrad_nat : radical u ≤ 2 * q := by
    rw [hu_eq]; exact radical_prime_pow_mul_le Nat.prime_two hq1
  have hmul_rad : (2 : ℝ) ^ a * ((radical u : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
    have hmul_nat : 2 ^ a * radical u ≤ 2 * u :=
      (Nat.mul_le_mul_left (2 ^ a) hrad_nat).trans (by rw [hu_eq]; ring_nf; rfl)
    exact_mod_cast hmul_nat
  have hu_lt_n : u < n := by
    have := firstSummand_add_secondSummand hn
    have := two_le_secondSummand hn
    omega
  have hsqrt_u_lt : Real.sqrt (u : ℝ) < Real.sqrt (n : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg u) (by exact_mod_cast hu_lt_n)
  have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ 2 * auxConst * (2 : ℝ) ^ a := by
    have hup := sqrt_div_auxConst_le_two_pow_dyadicExp_succ n
    rw [div_le_iff₀ auxConst_pos, pow_succ'] at hup
    linarith
  have hsqrt_u_pos : 0 < Real.sqrt (u : ℝ) :=
    Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < u))
  have h2u_lt : 2 * (u : ℝ) < const * Real.sqrt (u : ℝ) * (2 : ℝ) ^ a := by
    calc
      2 * (u : ℝ) = 2 * Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg u)]
      _ < 2 * Real.sqrt (u : ℝ) * (2 * auxConst * (2 : ℝ) ^ a) :=
        mul_lt_mul_of_pos_left (hsqrt_u_lt.trans_le hsqrt_n_le) (by positivity)
      _ = const * Real.sqrt (u : ℝ) * (2 : ℝ) ^ a := by
        rw [const_eq_four_mul_auxConst]; ring
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hprod_lt : (2 : ℝ) ^ a * ((radical u : ℕ) : ℝ) <
      (2 : ℝ) ^ a * (const * Real.sqrt (u : ℝ)) := by linarith
  exact lt_of_mul_lt_mul_left hprod_lt h2a_pos.le

/-- Non-strict squarefree kernel bound $\mathrm{rad}(v(n)) \le C\sqrt{v(n)}$ for $n \ge 7$. -/
theorem radical_secondSummand_le_const_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    ((radical (secondSummand n) : ℕ) : ℝ) ≤ const * Real.sqrt (secondSummand n) :=
  (radical_secondSummand_lt_const_mul_sqrt hn).le

/-- Non-strict squarefree kernel bound $\mathrm{rad}(u(n)) \le C\sqrt{u(n)}$ for $n \ge 7$. -/
theorem radical_firstSummand_le_const_mul_sqrt {n : ℕ} (hn : 7 ≤ n) :
    ((radical (firstSummand n) : ℕ) : ℝ) ≤ const * Real.sqrt (firstSummand n) :=
  (radical_firstSummand_lt_const_mul_sqrt hn).le

/-! ### Binary Representation for All $n \ge 4$ and Sharpness -/

private lemma radical_le_const_mul_sqrt_of_le_four {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    ((radical m : ℕ) : ℝ) ≤ const * Real.sqrt m := by
  have hrad_real : ((radical m : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast (Nat.radical_le_self_iff.mpr (by omega)).trans hm4
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  have hC4 := four_lt_const
  nlinarith [const_pos]

/-- Every natural number $n \ge 4$ is the sum $n = m_1 + m_2$ of two natural numbers
$m_1, m_2 \ge 2$ satisfying $\mathrm{rad}(m_j) \le C\sqrt{m_j}$, where $C = 2\sqrt[4]{27}$. -/
theorem exists_add_eq_and_radical_le_mul_sqrt {n : ℕ} (hn : 4 ≤ n) :
    ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ n = m₁ + m₂ ∧
      ((radical m₁ : ℕ) : ℝ) ≤ const * Real.sqrt m₁ ∧
      ((radical m₂ : ℕ) : ℝ) ≤ const * Real.sqrt m₂ := by
  by_cases hn6 : n ≤ 6
  · refine ⟨2, n - 2, le_rfl, by omega, by omega,
      radical_le_const_mul_sqrt_of_le_four (by decide) (by decide),
      radical_le_const_mul_sqrt_of_le_four (by omega) (by omega)⟩
  · have hn7 : 7 ≤ n := by omega
    exact ⟨firstSummand n, secondSummand n,
      two_le_firstSummand hn7, two_le_secondSummand hn7,
      (firstSummand_add_secondSummand hn7).symm,
      radical_firstSummand_le_const_mul_sqrt hn7,
      radical_secondSummand_le_const_mul_sqrt hn7⟩

/-- Every natural number $n \ge 4$ admits a representation $n = m_1 + m_2$ with $m_1, m_2 \ge 2$
and $\mathrm{rad}(m_j) \le 2 \cdot 27^{1/4} \sqrt{m_j}$ for $j = 1, 2$. -/
theorem exists_add_eq_and_radical_le_two_mul_rpow_sqrt {n : ℕ} (hn : 4 ≤ n) :
    ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ n = m₁ + m₂ ∧
      ((radical m₁ : ℕ) : ℝ) ≤ 2 * (27 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt m₁ ∧
      ((radical m₂ : ℕ) : ℝ) ≤ 2 * (27 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt m₂ := by
  simpa only [← const_def] using exists_add_eq_and_radical_le_mul_sqrt hn

/-- Sharpness of the hypothesis $n \ge 4$: no natural number $n < 4$ can be written as $m_1 + m_2$
with $m_1 \ge 2$ and $m_2 \ge 2$. -/
theorem not_exists_two_le_add_eq_of_lt_four {n : ℕ} (hn : n < 4) :
    ¬ ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ n = m₁ + m₂ := by
  rintro ⟨m₁, m₂, hm₁, hm₂, hsum⟩
  omega

/-! ### Counterexample and Sharp Repair for $3^{2-b} w \le 2^a / 3^{b-2} < 27 / A^2$ -/

private lemma sqrt_eight_pow_four : (Real.sqrt (8 : ℕ)) ^ 4 = 64 := by
  calc
    (Real.sqrt (8 : ℕ)) ^ 4 = ((Real.sqrt (8 : ℕ)) ^ 2) ^ 2 := by ring
    _ = 64 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- At $n = 8$, the dyadic exponent equals $a(8) = 1$. -/
theorem dyadicExp_eight : dyadicExp 8 = 1 := by
  refine (eq_dyadicExp_of_bounds ?_ ?_).symm
  · rw [lt_div_iff₀ auxConst_pos]
    by_contra! hle
    have hpow := pow_le_pow_left₀ (by positivity) hle 4
    have hlhs : ((2 : ℝ) ^ 1 * auxConst) ^ 4 = 27 := by
      rw [mul_pow, auxConst_pow_four]; norm_num
    linarith [sqrt_eight_pow_four]
  · rw [div_le_iff₀ auxConst_pos]
    by_contra! hlt
    have hpow := pow_le_pow_left₀ (mul_nonneg (by positivity) auxConst_pos.le) hlt.le 4
    have hrhs : ((2 : ℝ) ^ (1 + 1) * auxConst) ^ 4 = 432 := by
      rw [mul_pow, auxConst_pow_four]; norm_num
    linarith [sqrt_eight_pow_four]

/-- At $n = 8$, the triadic exponent equals $b(8) = 1$. -/
theorem triadicExp_eight : triadicExp 8 = 1 := by
  refine (eq_triadicExp_of_bounds ?_ ?_).symm
  · by_contra! hle
    have hpow := pow_le_pow_left₀ (mul_nonneg auxConst_pos.le (by positivity)) hle 4
    have hrhs : (auxConst * Real.sqrt (8 : ℕ)) ^ 4 = 108 := by
      rw [mul_pow, auxConst_pow_four, sqrt_eight_pow_four]; norm_num
    have h3 : ((3 : ℝ) ^ 1) ^ 4 = 81 := by norm_num
    linarith
  · by_contra! hlt
    have hpow := pow_le_pow_left₀ (by positivity) hlt.le 4
    have hlhs : (auxConst * Real.sqrt (8 : ℕ)) ^ 4 = 108 := by
      rw [mul_pow, auxConst_pow_four, sqrt_eight_pow_four]; norm_num
    have h3 : ((3 : ℝ) ^ (1 + 1)) ^ 4 = 6561 := by norm_num
    linarith

/-- At $n = 8$, the Bézout-reduced coefficient equals $w(8) = 2^1 = 2$. -/
theorem smallFactor_eight : smallFactor 8 = 2 := by
  have ha := dyadicExp_eight
  have hb := triadicExp_eight
  have hrem : rem 8 = 2 := by
    rw [rem_def, quot_def, ha]; norm_num
  have hdio := rem_eq_diophantine 8
  rw [ha, hb, hrem] at hdio
  have hw1 := one_le_smallFactor 8
  have hw2 : smallFactor 8 ≤ 2 := by
    simpa [ha] using smallFactor_le_two_pow 8
  omega

/-- Counterexample at $n = 8$ to the strict inequality $3^{2-b} w < 2^a / 3^{b-2}$ written in
`main.tex:359`: here $a = 1$, $b = 1$, $w = 2$, and both sides equal
$6$. -/
theorem not_three_zpow_two_sub_triadicExp_mul_smallFactor_lt_at_eight :
    ¬ ((3 : ℝ) ^ ((2 : ℤ) - (triadicExp 8 : ℤ)) * (smallFactor 8 : ℝ) <
      (2 : ℝ) ^ dyadicExp 8 / (3 : ℝ) ^ ((triadicExp 8 : ℤ) - 2)) := by
  rw [dyadicExp_eight, triadicExp_eight, smallFactor_eight]
  norm_num

/-- Universal counterexample at $n = 8$: for any parameters $(a, b, W, w)$ satisfying the
specifications `\eqref{Defa}`, `\eqref{1}`, and `\eqref{2}` of
`main.tex:344-351` at $n = 8$, necessarily $a = 1$, $b = 1$, and
$w = 2$, so the strict inequality $3^{2-b} w < 2^a / 3^{b-2}$ written at `main.tex:359` fails for
every valid choice of $(W, w)$. -/
theorem not_three_zpow_two_sub_mul_lt_of_paper_specs_at_eight
    {a b : ℕ} {W w : ℤ}
    (ha_lo : (2 : ℝ) ^ a < Real.sqrt 8 / auxConst)
    (ha_hi : Real.sqrt 8 / auxConst ≤ (2 : ℝ) ^ (a + 1))
    (hb_lo : (3 : ℝ) ^ b < auxConst * Real.sqrt 8)
    (hb_hi : auxConst * Real.sqrt 8 ≤ (3 : ℝ) ^ (b + 1))
    (hw_lo : 1 ≤ w)
    (hw_hi : w ≤ (2 : ℤ) ^ a)
    (hV : ((8 : ℤ) - (2 : ℤ) ^ a * (((8 / 2 ^ a : ℕ) : ℤ) - 1)) =
      -(2 : ℤ) ^ a * W + (3 : ℤ) ^ b * w) :
    ¬ ((3 : ℝ) ^ ((2 : ℤ) - (b : ℤ)) * (w : ℝ) <
      (2 : ℝ) ^ a / (3 : ℝ) ^ ((b : ℤ) - 2)) := by
  have ha : a = 1 :=
    (eq_dyadicExp_of_bounds (by simpa using ha_lo) (by simpa using ha_hi)).trans dyadicExp_eight
  have hb : b = 1 :=
    (eq_triadicExp_of_bounds (by simpa using hb_lo) (by simpa using hb_hi)).trans triadicExp_eight
  subst ha hb
  have hw : w = 2 := by
    norm_num at hw_hi hV
    omega
  subst hw
  norm_num

/-- Non-vacuity witness at $n = 8$: the tuple `(a, b, W, w) = (1, 1, 2, 2)` satisfies all
hypotheses of `not_three_zpow_two_sub_mul_lt_of_paper_specs_at_eight`. -/
theorem exists_paper_specs_at_eight :
    ∃ (a b : ℕ) (W w : ℤ),
      (2 : ℝ) ^ a < Real.sqrt 8 / auxConst ∧
      Real.sqrt 8 / auxConst ≤ (2 : ℝ) ^ (a + 1) ∧
      (3 : ℝ) ^ b < auxConst * Real.sqrt 8 ∧
      auxConst * Real.sqrt 8 ≤ (3 : ℝ) ^ (b + 1) ∧
      1 ≤ w ∧ w ≤ (2 : ℤ) ^ a ∧
      ((8 : ℤ) - (2 : ℤ) ^ a * (((8 / 2 ^ a : ℕ) : ℤ) - 1)) =
        -(2 : ℤ) ^ a * W + (3 : ℤ) ^ b * w := by
  refine ⟨1, 1, 2, 2, ?_, ?_, ?_, ?_, by decide, by decide, by norm_num⟩
  · have h := two_pow_dyadicExp_lt (n := 8) (by decide)
    simpa [dyadicExp_eight] using h
  · have h := sqrt_div_auxConst_le_two_pow_dyadicExp_succ 8
    simpa [dyadicExp_eight] using h
  · have h := three_pow_triadicExp_lt (n := 8) (by decide)
    simpa [triadicExp_eight] using h
  · have h := auxConst_mul_sqrt_le_three_pow_triadicExp_succ 8
    simpa [triadicExp_eight] using h

/-- Sharp replacement for `main.tex:359`: for every $n \ge 7$,
$3^{2-b(n)} w(n) \le 2^{a(n)} / 3^{b(n)-2} < 27 / A^2$. -/
theorem three_zpow_two_sub_triadicExp_mul_smallFactor_le_and_lt {n : ℕ} (hn : 7 ≤ n) :
    (3 : ℝ) ^ ((2 : ℤ) - (triadicExp n : ℤ)) * (smallFactor n : ℝ) ≤
        (2 : ℝ) ^ dyadicExp n / (3 : ℝ) ^ ((triadicExp n : ℤ) - 2) ∧
      (2 : ℝ) ^ dyadicExp n / (3 : ℝ) ^ ((triadicExp n : ℤ) - 2) < 27 / auxConst ^ 2 := by
  set a := dyadicExp n
  set b := triadicExp n
  set w := smallFactor n
  have hzpow_neg :
      (3 : ℝ) ^ ((2 : ℤ) - (b : ℤ)) = ((3 : ℝ) ^ ((b : ℤ) - 2))⁻¹ := by
    have heq : (2 : ℤ) - (b : ℤ) = -((b : ℤ) - 2) := by ring
    rw [heq, zpow_neg]
  have hden_pos : (0 : ℝ) < (3 : ℝ) ^ ((b : ℤ) - 2) := zpow_pos (by norm_num) _
  refine ⟨?_, ?_⟩
  · rw [hzpow_neg, inv_mul_eq_div]
    have hw_le : (w : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast smallFactor_le_two_pow n
    exact div_le_div_of_nonneg_right hw_le hden_pos.le
  · have hden_eq : (3 : ℝ) ^ ((b : ℤ) - 2) = (3 : ℝ) ^ b / 9 := by
      have heq : (b : ℤ) - 2 = (b : ℤ) + (-2 : ℤ) := by ring
      rw [heq, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      norm_num; ring
    have hlow_den : auxConst * Real.sqrt n / 27 ≤ (3 : ℝ) ^ ((b : ℤ) - 2) := by
      have hup := auxConst_mul_sqrt_le_three_pow_triadicExp_succ n
      rw [pow_succ'] at hup
      rw [hden_eq]
      linarith
    have hsqrt_pos : 0 < Real.sqrt n :=
      Real.sqrt_pos_of_pos (by exact_mod_cast (by omega : 0 < n))
    have hfrac_pos : 0 < auxConst * Real.sqrt n / 27 :=
      div_pos (mul_pos auxConst_pos hsqrt_pos) (by norm_num)
    have hstep1 : (2 : ℝ) ^ a / (3 : ℝ) ^ ((b : ℤ) - 2) ≤
        (2 : ℝ) ^ a / (auxConst * Real.sqrt n / 27) :=
      div_le_div_of_nonneg_left (by positivity) hfrac_pos hlow_den
    have hstep2 : (2 : ℝ) ^ a / (auxConst * Real.sqrt n / 27) <
        (Real.sqrt n / auxConst) / (auxConst * Real.sqrt n / 27) :=
      div_lt_div_of_pos_right (two_pow_dyadicExp_lt hn) hfrac_pos
    have hstep3 : (Real.sqrt n / auxConst) / (auxConst * Real.sqrt n / 27) =
        27 / auxConst ^ 2 := by
      have hA : auxConst ≠ 0 := auxConst_pos.ne'
      have hS : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
      field_simp [hA, hS]
    exact hstep1.trans_lt (hstep3 ▸ hstep2)

end Papers.arxiv_2306_12431
