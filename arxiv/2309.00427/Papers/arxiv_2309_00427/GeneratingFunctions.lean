module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Meghali Garg, "Infinite
   families of solutions for $A^3 + B^3 = C^3 + D^3$ and $A^4 + B^4 + C^4 + D^4 + E^4 = F^4$ in
   the spirit of Ramanujan", arXiv:2309.00427 (2023-09-01), https://arxiv.org/abs/2309.00427.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quadratic Lucas Generating Functions and Rational Power Series Equivalences

This module builds the algebraic and analytic generating-function infrastructure underlying the
infinite families of Diophantine solutions in Archit Agarwal and Meghali Garg,
*Infinite families of solutions for $A^3 + B^3 = C^3 + D^3$ and
$A^4 + B^4 + C^4 + D^4 + E^4 = F^4$ in the spirit of Ramanujan* (`arXiv:2309.00427`).

## Main declarations

* `Papers.arxiv_2309_00427.homBinaryRec_cassini`: Cassini identity
  $W_{n + 1}^2 - W_n W_{n + 2} = (-v)^n$ for the homogeneous binary recurrence `homBinaryRec u v 1`.
* `Papers.arxiv_2309_00427.homBinaryRec_one_one_eq_fib`: identification of `homBinaryRec 1 1 1`
  with the Fibonacci sequence `Nat.fib` over any commutative ring.
* `Papers.arxiv_2309_00427.bilateralBinaryRec`: bilateral extension of `homBinaryRec u v 1` to
  $\mathbb{Z}$ over a field, together with `bilateralBinaryRec_add_two` and
  `bilateralBinaryRec_cassini`.
* `Papers.arxiv_2309_00427.cubicSeries`, `Papers.arxiv_2309_00427.quadSeries`,
  `Papers.arxiv_2309_00427.lucasQuadDenom`, `Papers.arxiv_2309_00427.lucasQuadDenomRev`: cubic
  denominator and quadratic numerator formal power series.
* `Papers.arxiv_2309_00427.cubicSeries_mul_mk_eq_quadSeries_iff`,
  `Papers.arxiv_2309_00427.eq_of_cubicSeries_mul_mk_eq`: coefficient recurrence characterization
  and uniqueness for cubic-denominator rational series.
* `Papers.arxiv_2309_00427.cubicSeries_mul_mk_map_iff`,
  `Papers.arxiv_2309_00427.cubicSeries_mul_mk_int_iff_rat`: transfer of cubic-denominator
  rational series identities along injective ring homomorphisms and between $\mathbb{Z}$ and
  $\mathbb{Q}$.
* `Papers.arxiv_2309_00427.lucasQuadDenom_mul_mk_quad`: master positive-index generating function
  identity for quadratic forms $c_1 W_{n + 1}^2 + c_2 W_n W_{n + 1} + c_3 W_n^2$ in
  `homBinaryRec u v 1`.
* `Papers.arxiv_2309_00427.lucasQuadDenomRev_mul_mk_quad_neg`: master negative-index generating
  function identity in terms of `bilateralBinaryRec u v`.
* `Papers.arxiv_2309_00427.bilateralBinaryRec_quad_mul_pow_eq_int`: denominator-clearing
  integrality identity for negative-index quadratic forms scaled by $v^{2(n + 1)}$.
* `Papers.arxiv_2309_00427.laurentSeries_div_eq_mk_iff`,
  `Papers.arxiv_2309_00427.laurentSeries_inv_div_eq_X_mul_mk_iff`,
  `Papers.arxiv_2309_00427.hasSum_at_zero_iff_cubicSeries_mul_mk_eq`,
  `Papers.arxiv_2309_00427.hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq`,
  `Papers.arxiv_2309_00427.hasSum_Ici_one_zpow_neg_iff`: equivalences between formal power
  series, formal Laurent series over any field $K$, convergent real power series near $0$ and
  $\infty$, and $1$-based tail series $\sum_{n \ge 1} \alpha_{n - 1} x^{-n}$.

## Source correspondence

* Section 1, Section 2, and
  Section 3:
  unified Cassini identity, Fibonacci identification, bilateral recurrence extension, quadratic
  generating functions at $0$ and $\infty$, denominator clearing, and formal/analytic series
  equivalences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_00427

section CassiniAndBilateral

/-- Cassini identity for the homogeneous binary recurrence `homBinaryRec u v 1`:
$W_{n + 1}^2 - W_n W_{n + 2} = (-v)^n$ over any commutative ring. -/
theorem homBinaryRec_cassini {R : Type*} [CommRing R] (u v : R) (n : ℕ) :
    homBinaryRec u v 1 (n + 1) ^ 2 - homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 2) =
      (-v) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      homBinaryRec u v 1 (n + 2) ^ 2 - homBinaryRec u v 1 (n + 1) * homBinaryRec u v 1 (n + 3)
        = (-v) * (homBinaryRec u v 1 (n + 1) ^ 2 -
            homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 2)) := by
          rw [homBinaryRec_add_two u v 1 (n + 1), homBinaryRec_add_two u v 1 n]
          ring
      _ = (-v) ^ (n + 1) := by rw [ih]; ring

/-- Identification of `homBinaryRec 1 1 1` with the standard Fibonacci sequence `Nat.fib` over
any commutative ring. -/
theorem homBinaryRec_one_one_eq_fib {R : Type*} [CommRing R] (n : ℕ) :
    homBinaryRec (1 : R) 1 1 n = (Nat.fib n : R) := by
  suffices h : ∀ k,
      homBinaryRec (1 : R) 1 1 k = (Nat.fib k : R) ∧
        homBinaryRec (1 : R) 1 1 (k + 1) = (Nat.fib (k + 1) : R) from
    (h n).1
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [homBinaryRec_add_two, one_mul, one_mul, ih.2, ih.1, Nat.fib_add_two, Nat.cast_add,
      add_comm]

variable {K : Type*} [Field K]

/-- Bilateral extension of `homBinaryRec u v 1` to all integers over a field $K$:
for $n \in \mathbb{N}$ it equals `homBinaryRec u v 1 n`, and for $-(m + 1)$ it equals
$(-1)^{m + 2} W_{m + 1} / v^{m + 1}$. -/
def bilateralBinaryRec (u v : K) : ℤ → K
  | Int.ofNat n => homBinaryRec u v 1 n
  | Int.negSucc m => ((-1 : K) ^ (m + 2)) * homBinaryRec u v 1 (m + 1) / v ^ (m + 1)

/-- Definitional unfolding of `bilateralBinaryRec`. -/
lemma bilateralBinaryRec_def (u v : K) (k : ℤ) :
    bilateralBinaryRec u v k =
      match k with
      | Int.ofNat n => homBinaryRec u v 1 n
      | Int.negSucc m => ((-1 : K) ^ (m + 2)) * homBinaryRec u v 1 (m + 1) / v ^ (m + 1) := rfl

private lemma bilateralBinaryRec_negSucc (u v : K) (m : ℕ) :
    bilateralBinaryRec u v (Int.negSucc m) =
      ((-1 : K) ^ (m + 2)) * homBinaryRec u v 1 (m + 1) / v ^ (m + 1) := rfl

/-- Evaluation of `bilateralBinaryRec` at a non-negative integer. -/
@[simp, grind =]
theorem bilateralBinaryRec_natCast (u v : K) (n : ℕ) :
    bilateralBinaryRec u v (n : ℤ) = homBinaryRec u v 1 n := rfl

/-- Evaluation of `bilateralBinaryRec` at a negated natural number $-(n : \mathbb{Z})$:
$W_{-n} = (-1)^{n + 1} W_n / v^n$. -/
theorem bilateralBinaryRec_neg_natCast (u v : K) (n : ℕ) :
    bilateralBinaryRec u v (-(n : ℤ)) = (-1 : K) ^ (n + 1) * homBinaryRec u v 1 n / v ^ n := by
  cases n with
  | zero =>
    simp [bilateralBinaryRec_def]
  | succ m =>
    exact bilateralBinaryRec_negSucc u v m

/-- Initial value $W_0 = 0$ of `bilateralBinaryRec`. -/
@[simp, grind =]
theorem bilateralBinaryRec_zero (u v : K) : bilateralBinaryRec u v 0 = 0 := rfl

/-- Initial value $W_1 = 1$ of `bilateralBinaryRec`. -/
@[simp, grind =]
theorem bilateralBinaryRec_one (u v : K) : bilateralBinaryRec u v 1 = 1 := rfl

/-- Two-step recurrence $W_{k + 2} = u W_{k + 1} + v W_k$ for `bilateralBinaryRec` across all
$k \in \mathbb{Z}$ when $v \ne 0$. -/
theorem bilateralBinaryRec_add_two {u v : K} (hv : v ≠ 0) (k : ℤ) :
    bilateralBinaryRec u v (k + 2) =
      u * bilateralBinaryRec u v (k + 1) + v * bilateralBinaryRec u v k := by
  cases k with
  | ofNat n =>
    exact homBinaryRec_add_two u v 1 n
  | negSucc m =>
    cases m with
    | zero =>
      change bilateralBinaryRec u v 1 =
        u * bilateralBinaryRec u v 0 + v * bilateralBinaryRec u v (Int.negSucc 0)
      rw [bilateralBinaryRec_one, bilateralBinaryRec_zero, bilateralBinaryRec_negSucc]
      simp [hv]
    | succ m =>
      cases m with
      | zero =>
        change bilateralBinaryRec u v 0 =
          u * bilateralBinaryRec u v (Int.negSucc 0) + v * bilateralBinaryRec u v (Int.negSucc 1)
        rw [bilateralBinaryRec_zero, bilateralBinaryRec_negSucc, bilateralBinaryRec_negSucc]
        have h2 : homBinaryRec u v 1 2 = u := by simp
        rw [show (1 + 1 : ℕ) = 2 from rfl, h2, homBinaryRec_one]
        field_simp [hv]
        ring
      | succ m =>
        have hstep :
            Int.negSucc (m + 2) + 2 = Int.negSucc m ∧
              Int.negSucc (m + 2) + 1 = Int.negSucc (m + 1) := by
          constructor <;> omega
        rw [hstep.1, hstep.2, bilateralBinaryRec_negSucc, bilateralBinaryRec_negSucc,
          bilateralBinaryRec_negSucc]
        have hrec := homBinaryRec_add_two u v 1 (m + 1)
        rw [show m + 1 + 1 + 1 = m + 1 + 2 from rfl, hrec]
        have hpow : ∀ j : ℕ, (-1 : K) ^ (j + 1) = -((-1 : K) ^ j) := fun j ↦ by
          rw [pow_succ]; ring
        have hvm : v ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hv
        simp only [pow_succ]
        field_simp [hv, hvm]
        ring

/-- Bilateral Cassini identity $W_{k + 1}^2 - W_k W_{k + 2} = (-v)^k$ for all $k \in \mathbb{Z}$
when $v \ne 0$. -/
theorem bilateralBinaryRec_cassini {u v : K} (hv : v ≠ 0) (k : ℤ) :
    bilateralBinaryRec u v (k + 1) ^ 2 -
      bilateralBinaryRec u v k * bilateralBinaryRec u v (k + 2) = (-v) ^ k := by
  have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
  cases k with
  | ofNat n =>
    have h1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
    have h2 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by omega
    rw [Int.ofNat_eq_natCast, h1, h2, bilateralBinaryRec_natCast, bilateralBinaryRec_natCast,
      bilateralBinaryRec_natCast, zpow_natCast]
    exact homBinaryRec_cassini u v n
  | negSucc m =>
    induction m with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = 0 := by omega
      have h2 : (Int.negSucc 0 : ℤ) + 2 = 1 := by omega
      rw [h1, h2, bilateralBinaryRec_zero, bilateralBinaryRec_one, bilateralBinaryRec_negSucc]
      simp only [Int.negSucc_eq, zpow_neg, Nat.cast_zero, zero_add, zpow_one, pow_one,
        homBinaryRec_one]
      field_simp [hv, hnv]
      ring
    | succ m ih =>
      have hshift :
          Int.negSucc (m + 1) + 1 = Int.negSucc m ∧
            Int.negSucc (m + 1) + 2 = Int.negSucc m + 1 := by
        constructor <;> omega
      have hrec := bilateralBinaryRec_add_two (u := u) hv (Int.negSucc (m + 1))
      have hrec' := bilateralBinaryRec_add_two (u := u) hv (Int.negSucc m)
      have hrel :
          (-v) * (bilateralBinaryRec u v (Int.negSucc (m + 1) + 1) ^ 2 -
            bilateralBinaryRec u v (Int.negSucc (m + 1)) *
              bilateralBinaryRec u v (Int.negSucc (m + 1) + 2)) =
          bilateralBinaryRec u v (Int.negSucc m + 1) ^ 2 -
            bilateralBinaryRec u v (Int.negSucc m) *
              bilateralBinaryRec u v (Int.negSucc m + 2) := by
        rw [hshift.1, hshift.2] at hrec ⊢
        rw [hrec']
        linear_combination -bilateralBinaryRec u v (Int.negSucc m + 1) * hrec
      have hzpow : (-v) * (-v) ^ (Int.negSucc (m + 1)) = (-v) ^ (Int.negSucc m) := by
        have hexp : (Int.negSucc m : ℤ) = 1 + Int.negSucc (m + 1) := by omega
        rw [hexp, zpow_add₀ hnv, zpow_one]
      rw [ih] at hrel
      exact mul_left_cancel₀ hnv (hrel.trans hzpow.symm)

end CassiniAndBilateral

section CubicAndQuadraticSeries

section SingleRing

variable {R : Type*} [CommRing R]

/-- Formal power series $q_0 + q_1 X + q_2 X^2 + q_3 X^3$ of degree at most $3$. -/
noncomputable def cubicSeries (q₀ q₁ q₂ q₃ : R) : PowerSeries R :=
  PowerSeries.C q₀ + PowerSeries.C q₁ * PowerSeries.X + PowerSeries.C q₂ * PowerSeries.X ^ 2 +
    PowerSeries.C q₃ * PowerSeries.X ^ 3

/-- Definitional unfolding of `cubicSeries`. -/
lemma cubicSeries_def (q₀ q₁ q₂ q₃ : R) :
    cubicSeries q₀ q₁ q₂ q₃ =
      PowerSeries.C q₀ + PowerSeries.C q₁ * PowerSeries.X + PowerSeries.C q₂ * PowerSeries.X ^ 2 +
        PowerSeries.C q₃ * PowerSeries.X ^ 3 := rfl

/-- Constant coefficient of `cubicSeries`. -/
@[simp, grind =]
theorem coeff_zero_cubicSeries (q₀ q₁ q₂ q₃ : R) :
    PowerSeries.coeff 0 (cubicSeries q₀ q₁ q₂ q₃) = q₀ := by
  simp [cubicSeries_def]

/-- Linear coefficient of `cubicSeries`. -/
@[simp, grind =]
theorem coeff_one_cubicSeries (q₀ q₁ q₂ q₃ : R) :
    PowerSeries.coeff 1 (cubicSeries q₀ q₁ q₂ q₃) = q₁ := by
  simp [cubicSeries_def]

/-- Quadratic coefficient of `cubicSeries`. -/
@[simp, grind =]
theorem coeff_two_cubicSeries (q₀ q₁ q₂ q₃ : R) :
    PowerSeries.coeff 2 (cubicSeries q₀ q₁ q₂ q₃) = q₂ := by
  simp [cubicSeries_def]

/-- Cubic coefficient of `cubicSeries`. -/
@[simp, grind =]
theorem coeff_three_cubicSeries (q₀ q₁ q₂ q₃ : R) :
    PowerSeries.coeff 3 (cubicSeries q₀ q₁ q₂ q₃) = q₃ := by
  simp [cubicSeries_def]

/-- Higher coefficients ($n \ge 4$) of `cubicSeries` vanish. -/
@[simp, grind =]
theorem coeff_add_four_cubicSeries (q₀ q₁ q₂ q₃ : R) (n : ℕ) :
    PowerSeries.coeff (n + 4) (cubicSeries q₀ q₁ q₂ q₃) = 0 := by
  simp [cubicSeries_def]

/-- Formal power series $p_0 + p_1 X + p_2 X^2$ of degree at most $2$. -/
noncomputable def quadSeries (p₀ p₁ p₂ : R) : PowerSeries R :=
  PowerSeries.C p₀ + PowerSeries.C p₁ * PowerSeries.X + PowerSeries.C p₂ * PowerSeries.X ^ 2

/-- Definitional unfolding of `quadSeries`. -/
lemma quadSeries_def (p₀ p₁ p₂ : R) :
    quadSeries p₀ p₁ p₂ =
      PowerSeries.C p₀ + PowerSeries.C p₁ * PowerSeries.X +
        PowerSeries.C p₂ * PowerSeries.X ^ 2 := rfl

/-- Constant coefficient of `quadSeries`. -/
@[simp, grind =]
theorem coeff_zero_quadSeries (p₀ p₁ p₂ : R) :
    PowerSeries.coeff 0 (quadSeries p₀ p₁ p₂) = p₀ := by
  simp [quadSeries_def]

/-- Linear coefficient of `quadSeries`. -/
@[simp, grind =]
theorem coeff_one_quadSeries (p₀ p₁ p₂ : R) :
    PowerSeries.coeff 1 (quadSeries p₀ p₁ p₂) = p₁ := by
  simp [quadSeries_def]

/-- Quadratic coefficient of `quadSeries`. -/
@[simp, grind =]
theorem coeff_two_quadSeries (p₀ p₁ p₂ : R) :
    PowerSeries.coeff 2 (quadSeries p₀ p₁ p₂) = p₂ := by
  simp [quadSeries_def]

/-- Higher coefficients ($n \ge 3$) of `quadSeries` vanish. -/
@[simp, grind =]
theorem coeff_add_three_quadSeries (p₀ p₁ p₂ : R) (n : ℕ) :
    PowerSeries.coeff (n + 3) (quadSeries p₀ p₁ p₂) = 0 := by
  simp [quadSeries_def]

/-- Cubic denominator $1 - (u^2 + v) X - v(u^2 + v) X^2 + v^3 X^3$ for quadratic forms in the
binary recurrence `homBinaryRec u v 1`. -/
noncomputable def lucasQuadDenom (u v : R) : PowerSeries R :=
  cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3)

/-- Definitional unfolding of `lucasQuadDenom`. -/
lemma lucasQuadDenom_def (u v : R) :
    lucasQuadDenom u v = cubicSeries 1 (-(u ^ 2 + v)) (-(v * (u ^ 2 + v))) (v ^ 3) := rfl

/-- Reversed cubic denominator $v^3 - v(u^2 + v) X - (u^2 + v) X^2 + X^3$ for negative-index
quadratic forms in `bilateralBinaryRec u v`. -/
noncomputable def lucasQuadDenomRev (u v : R) : PowerSeries R :=
  cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1

/-- Definitional unfolding of `lucasQuadDenomRev`. -/
lemma lucasQuadDenomRev_def (u v : R) :
    lucasQuadDenomRev u v = cubicSeries (v ^ 3) (-(v * (u ^ 2 + v))) (-(u ^ 2 + v)) 1 := rfl

private lemma coeff_zero_cubicSeries_mul_mk (q₀ q₁ q₂ q₃ : R) (a : ℕ → R) :
    PowerSeries.coeff 0 (cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a) = q₀ * a 0 := by
  rw [cubicSeries_def]
  simp only [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_mk, mul_zero, add_zero]
  have h2 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * PowerSeries.mk a) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have h3 : PowerSeries.coeff 0 (PowerSeries.X ^ 3 * PowerSeries.mk a) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  rw [h2, h3]
  ring

private lemma coeff_one_cubicSeries_mul_mk (q₀ q₁ q₂ q₃ : R) (a : ℕ → R) :
    PowerSeries.coeff 1 (cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a) = q₀ * a 1 + q₁ * a 0 := by
  rw [cubicSeries_def]
  simp only [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have h1 : PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.mk a) = a 0 := by simp
  have h2 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * PowerSeries.mk a) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have h3 : PowerSeries.coeff 1 (PowerSeries.X ^ 3 * PowerSeries.mk a) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  rw [h1, h2, h3]
  ring

private lemma coeff_two_cubicSeries_mul_mk (q₀ q₁ q₂ q₃ : R) (a : ℕ → R) :
    PowerSeries.coeff 2 (cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a) =
      q₀ * a 2 + q₁ * a 1 + q₂ * a 0 := by
  rw [cubicSeries_def]
  simp only [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have h1 : PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.mk a) = a 1 := by simp
  have h2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * PowerSeries.mk a) = a 0 := by
    simpa using PowerSeries.coeff_X_pow_mul (PowerSeries.mk a) 2 0
  have h3 : PowerSeries.coeff 2 (PowerSeries.X ^ 3 * PowerSeries.mk a) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  rw [h1, h2, h3]
  ring

private lemma coeff_add_three_cubicSeries_mul_mk (q₀ q₁ q₂ q₃ : R) (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff (n + 3) (cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a) =
      q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n := by
  rw [cubicSeries_def]
  simp only [add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have h1 : PowerSeries.coeff (n + 3) (PowerSeries.X * PowerSeries.mk a) = a (n + 2) := by simp
  have h2 : PowerSeries.coeff (n + 3) (PowerSeries.X ^ 2 * PowerSeries.mk a) = a (n + 1) := by
    simpa [Nat.add_assoc] using PowerSeries.coeff_X_pow_mul (PowerSeries.mk a) 2 (n + 1)
  have h3 : PowerSeries.coeff (n + 3) (PowerSeries.X ^ 3 * PowerSeries.mk a) = a n := by simp
  rw [h1, h2, h3]

/-- Characterization of `cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂` via
its initial conditions ($n = 0, 1, 2$) and the homogeneous 3-term recurrence
$q_0 a_{n + 3} + q_1 a_{n + 2} + q_2 a_{n + 1} + q_3 a_n = 0$. -/
theorem cubicSeries_mul_mk_eq_quadSeries_iff (q₀ q₁ q₂ q₃ p₀ p₁ p₂ : R) (a : ℕ → R) :
    cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ ↔
      q₀ * a 0 = p₀ ∧
        q₀ * a 1 + q₁ * a 0 = p₁ ∧
        q₀ * a 2 + q₁ * a 1 + q₂ * a 0 = p₂ ∧
        ∀ n, q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n = 0 := by
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [coeff_zero_cubicSeries_mul_mk] using h 0
    · simpa [coeff_one_cubicSeries_mul_mk] using h 1
    · simpa [coeff_two_cubicSeries_mul_mk] using h 2
    · intro n
      simpa [coeff_add_three_cubicSeries_mul_mk] using h (n + 3)
  · rintro ⟨h0, h1, h2, hrec⟩ n
    match n with
    | 0 => simpa [coeff_zero_cubicSeries_mul_mk] using h0
    | 1 => simpa [coeff_one_cubicSeries_mul_mk] using h1
    | 2 => simpa [coeff_two_cubicSeries_mul_mk] using h2
    | n + 3 => simpa [coeff_add_three_cubicSeries_mul_mk] using hrec n

/-- Uniqueness of the coefficient sequence $a : \mathbb{N} \to R$ solving
`cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂` when $q_0$ is a unit. -/
theorem eq_of_cubicSeries_mul_mk_eq {q₀ q₁ q₂ q₃ p₀ p₁ p₂ : R} (hq₀ : IsUnit q₀)
    {a b : ℕ → R}
    (ha : cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂)
    (hb : cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk b = quadSeries p₀ p₁ p₂) :
    a = b := by
  rw [cubicSeries_mul_mk_eq_quadSeries_iff] at ha hb
  rcases ha with ⟨ha0, ha1, ha2, harec⟩
  rcases hb with ⟨hb0, hb1, hb2, hbrec⟩
  have hmul : ∀ x y : R, q₀ * x = q₀ * y → x = y := fun x y hxy ↦ hq₀.mul_left_cancel hxy
  have h0 : a 0 = b 0 := hmul _ _ (ha0.trans hb0.symm)
  have h1 : a 1 = b 1 := hmul _ _ (by linear_combination ha1 - hb1 - q₁ * h0)
  have h2 : a 2 = b 2 := hmul _ _ (by linear_combination ha2 - hb2 - q₁ * h1 - q₂ * h0)
  suffices h : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) ∧ a (n + 2) = b (n + 2) by
    funext n; exact (h n).1
  intro n
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, hmul _ _ ?_⟩
    linear_combination harec n - hbrec n - q₁ * ih.2.2 - q₂ * ih.2.1 - q₃ * ih.1

end SingleRing

/-- Transfer of cubic-denominator rational power series identities along an injective ring
homomorphism. -/
theorem cubicSeries_mul_mk_map_iff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (q₀ q₁ q₂ q₃ p₀ p₁ p₂ : R) (a : ℕ → R) :
    cubicSeries (f q₀) (f q₁) (f q₂) (f q₃) * PowerSeries.mk (fun n ↦ f (a n)) =
        quadSeries (f p₀) (f p₁) (f p₂) ↔
      cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  rw [cubicSeries_mul_mk_eq_quadSeries_iff, cubicSeries_mul_mk_eq_quadSeries_iff]
  have hzero : (0 : S) = f 0 := (map_zero f).symm
  simp only [← map_mul, ← map_add]
  refine and_congr hf.eq_iff (and_congr hf.eq_iff (and_congr hf.eq_iff
    (forall_congr' fun n ↦ ?_)))
  rw [hzero, hf.eq_iff]

/-- Transfer between `PowerSeries ℤ` and `PowerSeries ℚ` for a cubic-denominator rational series
identity. -/
theorem cubicSeries_mul_mk_int_iff_rat (q₀ q₁ q₂ q₃ p₀ p₁ p₂ : ℤ) (a : ℕ → ℤ) :
    cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ ↔
      cubicSeries (q₀ : ℚ) (q₁ : ℚ) (q₂ : ℚ) (q₃ : ℚ) *
          PowerSeries.mk (fun n ↦ (a n : ℚ)) =
        quadSeries (p₀ : ℚ) (p₁ : ℚ) (p₂ : ℚ) :=
  (cubicSeries_mul_mk_map_iff (Int.castRingHom ℚ) Int.cast_injective
    q₀ q₁ q₂ q₃ p₀ p₁ p₂ a).symm

/-- Master positive-index generating function identity: for any $u, v, c_1, c_2, c_3$ in a
commutative ring $R$ and $W = \mathrm{homBinaryRec}\, u\, v\, 1$,
$$(1 - (u^2 + v) X - v(u^2 + v) X^2 + v^3 X^3)
  \sum_{n \ge 0} (c_1 W_{n + 1}^2 + c_2 W_n W_{n + 1} + c_3 W_n^2) X^n
  = c_1 + (c_2 u + c_3 - c_1 v) X - c_3 v X^2.$$ -/
theorem lucasQuadDenom_mul_mk_quad {R : Type*} [CommRing R] (u v c₁ c₂ c₃ : R) :
    lucasQuadDenom u v *
        PowerSeries.mk (fun n ↦
          c₁ * homBinaryRec u v 1 (n + 1) ^ 2 +
            c₂ * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
            c₃ * homBinaryRec u v 1 n ^ 2) =
      quadSeries c₁ (c₂ * u + c₃ - c₁ * v) (-(c₃ * v)) := by
  rw [lucasQuadDenom_def, cubicSeries_mul_mk_eq_quadSeries_iff]
  refine ⟨?_, ?_, ?_, fun n ↦ ?_⟩
  · simp
  · simp; ring
  · simp; ring
  · have h2 := homBinaryRec_add_two u v 1 n
    have h3 := homBinaryRec_add_two u v 1 (n + 1)
    have h4 := homBinaryRec_add_two u v 1 (n + 2)
    rw [h4, h3, h2]
    ring

/-- Master negative-index generating function identity: over a field $K$ with $v \ne 0$, letting
$W = \mathrm{bilateralBinaryRec}\, u\, v$,
$$(v^3 - v(u^2 + v) X - (u^2 + v) X^2 + X^3)
  \sum_{n \ge 0} \bigl(-(c_1 W_{-n}^2 + c_2 W_{-(n + 1)} W_{-n} + c_3 W_{-(n + 1)}^2)\bigr) X^n
  = -c_3 v + (c_2 u + c_3 - c_1 v) X + c_1 X^2.$$ -/
theorem lucasQuadDenomRev_mul_mk_quad_neg {K : Type*} [Field K] {u v : K} (hv : v ≠ 0)
    (c₁ c₂ c₃ : K) :
    lucasQuadDenomRev u v *
        PowerSeries.mk (fun n ↦
          -(c₁ * bilateralBinaryRec u v (-(n : ℤ)) ^ 2 +
            c₂ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) * bilateralBinaryRec u v (-(n : ℤ)) +
            c₃ * bilateralBinaryRec u v (-((n + 1 : ℕ) : ℤ)) ^ 2)) =
      quadSeries (-(c₃ * v)) (c₂ * u + c₃ - c₁ * v) c₁ := by
  rw [lucasQuadDenomRev_def, cubicSeries_mul_mk_eq_quadSeries_iff]
  have hneg : ∀ k : ℕ,
      bilateralBinaryRec u v (-(k : ℤ)) =
        (-1 : K) ^ (k + 1) * homBinaryRec u v 1 k / v ^ k :=
    bilateralBinaryRec_neg_natCast u v
  have hw2 : homBinaryRec u v 1 2 = u := by simp
  have hw3 : homBinaryRec u v 1 3 = u ^ 2 + v := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, homBinaryRec_add_two, hw2, homBinaryRec_one]; ring
  refine ⟨?_, ?_, ?_, fun n ↦ ?_⟩
  · simp only [Nat.cast_zero, neg_zero, bilateralBinaryRec_zero, zero_add, Nat.cast_one]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, hneg 1, homBinaryRec_one]
    field_simp [hv]; ring
  · simp only [Nat.cast_zero, neg_zero, bilateralBinaryRec_zero, zero_add, Nat.cast_one]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl,
      show (-((1 + 1 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) from rfl,
      hneg 1, hneg 2, homBinaryRec_one, hw2]
    field_simp [hv]; ring
  · simp only [Nat.cast_zero, neg_zero, bilateralBinaryRec_zero, zero_add, Nat.cast_one]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl,
      show (-((1 + 1 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) from rfl,
      show (-((2 + 1 : ℕ) : ℤ)) = -((3 : ℕ) : ℤ) from rfl,
      hneg 1, hneg 2, hneg 3, homBinaryRec_one, hw2, hw3]
    field_simp [hv]; ring
  · rw [hneg (n + 3), hneg (n + 4), hneg (n + 2), hneg (n + 1), hneg n]
    have h2 := homBinaryRec_add_two u v 1 n
    have h3 := homBinaryRec_add_two u v 1 (n + 1)
    have h4 := homBinaryRec_add_two u v 1 (n + 2)
    rw [h4, h3, h2]
    have hvpow : v ^ n ≠ 0 := pow_ne_zero n hv
    simp only [pow_succ]
    field_simp [hv, hvpow]
    ring

/-- Denominator-clearing integrality identity for negative-index quadratic forms in
`bilateralBinaryRec`: multiplying by $v^{2(n + 1)}$ clears denominators to an explicit integer
quadratic form in `homBinaryRec u v 1`. -/
theorem bilateralBinaryRec_quad_mul_pow_eq_int (u v c₁ c₂ c₃ : ℤ) (hv : v ≠ 0) (n : ℕ) :
    ((v : ℚ) ^ (2 * (n + 1))) *
        (-(c₁ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-(n : ℤ)) ^ 2 +
          c₂ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-((n + 1 : ℕ) : ℤ)) *
            bilateralBinaryRec (u : ℚ) (v : ℚ) (-(n : ℤ)) +
          c₃ * bilateralBinaryRec (u : ℚ) (v : ℚ) (-((n + 1 : ℕ) : ℤ)) ^ 2)) =
      ↑(-(c₁ * v ^ 2 * homBinaryRec u v 1 n ^ 2 -
          c₂ * v * homBinaryRec u v 1 n * homBinaryRec u v 1 (n + 1) +
          c₃ * homBinaryRec u v 1 (n + 1) ^ 2) : ℤ) := by
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  rw [bilateralBinaryRec_neg_natCast (u : ℚ) (v : ℚ) n,
    bilateralBinaryRec_neg_natCast (u : ℚ) (v : ℚ) (n + 1)]
  have hmap : ∀ k, ((homBinaryRec u v 1 k : ℤ) : ℚ) = homBinaryRec (u : ℚ) (v : ℚ) 1 k :=
    fun k ↦ by
      simpa only [eq_intCast, Int.cast_one] using homBinaryRec_map (Int.castRingHom ℚ) u v 1 k
  have hsign : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hvpow : (v : ℚ) ^ n ≠ 0 := pow_ne_zero n hvq
  have hpow2 : (v : ℚ) ^ (2 * (n + 1)) = ((v : ℚ) ^ n) ^ 2 * (v : ℚ) ^ 2 := by
    rw [mul_add, mul_one, pow_add, pow_mul']
  rw [hpow2]
  push_cast
  rw [hmap n, hmap (n + 1)]
  simp only [pow_succ]
  field_simp [hvq, hvpow]
  linear_combination
    (-(c₁ : ℚ) * (v : ℚ) ^ 2 * homBinaryRec (u : ℚ) (v : ℚ) 1 n ^ 2 +
      (c₂ : ℚ) * (v : ℚ) * homBinaryRec (u : ℚ) (v : ℚ) 1 n *
        homBinaryRec (u : ℚ) (v : ℚ) 1 (n + 1) -
      (c₃ : ℚ) * homBinaryRec (u : ℚ) (v : ℚ) 1 (n + 1) ^ 2) * hsign

end CubicAndQuadraticSeries

section LaurentAndAnalyticEquivalences

private lemma coe_cubicSeries_ne_zero {K : Type*} [Field K] {q₀ q₁ q₂ q₃ : K} (hq₀ : q₀ ≠ 0) :
    ((cubicSeries q₀ q₁ q₂ q₃ : PowerSeries K) : LaurentSeries K) ≠ 0 := by
  intro h
  have h0 : (HahnSeries.ofPowerSeries ℤ K (cubicSeries q₀ q₁ q₂ q₃)).coeff 0 = 0 := by
    simpa using congrArg (fun f : LaurentSeries K ↦ f.coeff 0) h
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    coeff_zero_cubicSeries] at h0
  exact hq₀ h0

/-- Equivalence between formal Laurent series division at $0$ and formal power series
multiplication for cubic-denominator rational functions over any field $K$ with $q_0 \ne 0$. -/
theorem laurentSeries_div_eq_mk_iff {K : Type*} [Field K] {q₀ : K} (hq₀ : q₀ ≠ 0)
    (q₁ q₂ q₃ p₀ p₁ p₂ : K) (a : ℕ → K) :
    ((quadSeries p₀ p₁ p₂ : PowerSeries K) : LaurentSeries K) /
        ((cubicSeries q₀ q₁ q₂ q₃ : PowerSeries K) : LaurentSeries K) =
      (PowerSeries.mk a : LaurentSeries K) ↔
      cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  have hne := coe_cubicSeries_ne_zero (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) hq₀
  rw [div_eq_iff hne, mul_comm, ← PowerSeries.coe_mul]
  exact ⟨fun h ↦ HahnSeries.ofPowerSeries_injective h.symm, fun h ↦ by rw [h]⟩

/-- Equivalence between formal Laurent series division in $X^{-1}$ (expansion at $\infty$) and
formal power series multiplication by the reversed cubic denominator over any field $K$ when
$q_3 \ne 0$. -/
theorem laurentSeries_inv_div_eq_X_mul_mk_iff {K : Type*} [Field K] {q₃ : K} (hq₃ : q₃ ≠ 0)
    (q₀ q₁ q₂ p₀ p₁ p₂ : K) (a : ℕ → K) :
    let X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
    (HahnSeries.C p₀ + HahnSeries.C p₁ * X_L⁻¹ + HahnSeries.C p₂ * X_L⁻¹ ^ 2) /
        (HahnSeries.C q₀ + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
          HahnSeries.C q₃ * X_L⁻¹ ^ 3) =
      X_L * (PowerSeries.mk a : LaurentSeries K) ↔
      cubicSeries q₃ q₂ q₁ q₀ * PowerSeries.mk a = quadSeries p₂ p₁ p₀ := by
  dsimp only
  set X_L : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  have hX_ne : X_L ≠ 0 := by
    intro h
    have hps : (PowerSeries.X : PowerSeries K) = 0 :=
      HahnSeries.ofPowerSeries_injective (h.trans (PowerSeries.coe_zero (R := K)).symm)
    exact PowerSeries.X_ne_zero hps
  have hnum :
      X_L ^ 2 * (HahnSeries.C p₀ + HahnSeries.C p₁ * X_L⁻¹ + HahnSeries.C p₂ * X_L⁻¹ ^ 2) =
        ((quadSeries p₂ p₁ p₀ : PowerSeries K) : LaurentSeries K) := by
    rw [quadSeries_def]
    simp only [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow]
    change X_L ^ 2 * (HahnSeries.C p₀ + HahnSeries.C p₁ * X_L⁻¹ + HahnSeries.C p₂ * X_L⁻¹ ^ 2) =
      HahnSeries.C p₂ + HahnSeries.C p₁ * X_L + HahnSeries.C p₀ * X_L ^ 2
    field_simp [hX_ne]
    ring
  have hden :
      X_L ^ 3 * (HahnSeries.C q₀ + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
          HahnSeries.C q₃ * X_L⁻¹ ^ 3) =
        ((cubicSeries q₃ q₂ q₁ q₀ : PowerSeries K) : LaurentSeries K) := by
    rw [cubicSeries_def]
    simp only [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow]
    change X_L ^ 3 * (HahnSeries.C q₀ + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
        HahnSeries.C q₃ * X_L⁻¹ ^ 3) =
      HahnSeries.C q₃ + HahnSeries.C q₂ * X_L + HahnSeries.C q₁ * X_L ^ 2 +
        HahnSeries.C q₀ * X_L ^ 3
    field_simp [hX_ne]
    ring
  have hden_rev_ne :
      ((cubicSeries q₃ q₂ q₁ q₀ : PowerSeries K) : LaurentSeries K) ≠ 0 :=
    coe_cubicSeries_ne_zero hq₃
  have hden_inv_ne :
      HahnSeries.C q₀ + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
        HahnSeries.C q₃ * X_L⁻¹ ^ 3 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden
    exact hden_rev_ne hden.symm
  have hfrac :
      (HahnSeries.C p₀ + HahnSeries.C p₁ * X_L⁻¹ + HahnSeries.C p₂ * X_L⁻¹ ^ 2) /
          (HahnSeries.C q₀ + HahnSeries.C q₁ * X_L⁻¹ + HahnSeries.C q₂ * X_L⁻¹ ^ 2 +
            HahnSeries.C q₃ * X_L⁻¹ ^ 3) =
        X_L * (((quadSeries p₂ p₁ p₀ : PowerSeries K) : LaurentSeries K) /
          ((cubicSeries q₃ q₂ q₁ q₀ : PowerSeries K) : LaurentSeries K)) := by
    rw [← hnum, ← hden]
    field_simp [hX_ne, hden_inv_ne]
  rw [hfrac, mul_right_inj' hX_ne]
  exact laurentSeries_div_eq_mk_iff hq₃ q₂ q₁ q₀ p₂ p₁ p₀ a

private lemma geometric_bound_of_cubic_rec {q₀ q₁ q₂ q₃ : ℝ} (hq₀ : q₀ ≠ 0)
    {a : ℕ → ℝ}
    (hrec : ∀ n, q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n = 0) :
    ∃ C > 0, ∃ M ≥ 1, ∀ n, |a n| ≤ C * M ^ n := by
  set M : ℝ := max 1 ((|q₁| + |q₂| + |q₃|) / |q₀|)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set C : ℝ := max 1 (max |a 0| (max |a 1| |a 2|))
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC0, M, hM1, ?_⟩
  have hmain : ∀ n, |a n| ≤ C * M ^ n ∧ |a (n + 1)| ≤ C * M ^ (n + 1) ∧
      |a (n + 2)| ≤ C * M ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [pow_zero, mul_one]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      · have h1 : |a 1| ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_max_right _ _)
        calc |a 1| ≤ C := h1
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * M ^ 1 := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_left hM1 hC0.le
      · have h2 : |a 2| ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)
        have hMsq : 1 ≤ M ^ 2 := one_le_pow₀ hM1
        calc |a 2| ≤ C := h2
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * M ^ 2 := mul_le_mul_of_nonneg_left hMsq hC0.le
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hsolve : a (n + 3) = -(q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n) / q₀ := by
        rw [eq_div_iff hq₀]
        linarith [hrec n]
      have hpow1 : M ^ n ≤ M ^ (n + 2) := pow_le_pow_right₀ hM1 (by omega)
      have hpow2 : M ^ (n + 1) ≤ M ^ (n + 2) := pow_le_pow_right₀ hM1 (by omega)
      have hb0 : |a n| ≤ C * M ^ (n + 2) :=
        ih.1.trans (mul_le_mul_of_nonneg_left hpow1 hC0.le)
      have hb1 : |a (n + 1)| ≤ C * M ^ (n + 2) :=
        ih.2.1.trans (mul_le_mul_of_nonneg_left hpow2 hC0.le)
      have hb2 : |a (n + 2)| ≤ C * M ^ (n + 2) := ih.2.2
      have htri : |q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n| ≤
          (|q₁| + |q₂| + |q₃|) * (C * M ^ (n + 2)) := by
        calc
          |q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n|
            ≤ |q₁ * a (n + 2) + q₂ * a (n + 1)| + |q₃ * a n| := abs_add_le _ _
          _ ≤ |q₁ * a (n + 2)| + |q₂ * a (n + 1)| + |q₃ * a n| :=
              add_le_add_left (abs_add_le _ _) _
          _ = |q₁| * |a (n + 2)| + |q₂| * |a (n + 1)| + |q₃| * |a n| := by
              simp only [abs_mul]
          _ ≤ |q₁| * (C * M ^ (n + 2)) + |q₂| * (C * M ^ (n + 2)) +
                |q₃| * (C * M ^ (n + 2)) := by
              gcongr
          _ = (|q₁| + |q₂| + |q₃|) * (C * M ^ (n + 2)) := by ring
      have hqpos : 0 < |q₀| := abs_pos.mpr hq₀
      have hratio : (|q₁| + |q₂| + |q₃|) / |q₀| ≤ M := le_max_right _ _
      calc
        |a (n + 3)|
          = |q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n| / |q₀| := by
            rw [hsolve, abs_div, abs_neg]
        _ ≤ ((|q₁| + |q₂| + |q₃|) * (C * M ^ (n + 2))) / |q₀| :=
            div_le_div_of_nonneg_right htri hqpos.le
        _ = ((|q₁| + |q₂| + |q₃|) / |q₀|) * (C * M ^ (n + 2)) := by ring
        _ ≤ M * (C * M ^ (n + 2)) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg hC0.le (pow_nonneg hM0.le _))
        _ = C * M ^ (n + 3) := by rw [pow_succ]; ring
  intro n
  exact (hmain n).1

private lemma hasSum_real_cubic_rec {q₀ q₁ q₂ q₃ p₀ p₁ p₂ : ℝ} (hq₀ : q₀ ≠ 0)
    {a : ℕ → ℝ}
    (h0 : q₀ * a 0 = p₀)
    (h1 : q₀ * a 1 + q₁ * a 0 = p₁)
    (h2 : q₀ * a 2 + q₁ * a 1 + q₂ * a 0 = p₂)
    (hrec : ∀ n, q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n = 0) :
    ∀ᶠ x : ℝ in nhds (0 : ℝ),
      HasSum (fun n ↦ a n * x ^ n)
        ((p₀ + p₁ * x + p₂ * x ^ 2) / (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3)) := by
  obtain ⟨C, hC0, M, hM1, hbound⟩ := geometric_bound_of_cubic_rec hq₀ hrec
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hcont : Continuous (fun x : ℝ ↦ q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3) := by fun_prop
  have hden_ne : ∀ᶠ x : ℝ in nhds (0 : ℝ), q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3 ≠ 0 := by
    have h0' : (fun x : ℝ ↦ q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3) 0 ≠ 0 := by
      simpa using hq₀
    exact hcont.continuousAt.eventually_ne h0'
  have hsmall : ∀ᶠ x : ℝ in nhds (0 : ℝ), |x| < M⁻¹ := by
    have hopen : IsOpen {x : ℝ | |x| < M⁻¹} :=
      isOpen_lt continuous_abs continuous_const
    exact hopen.mem_nhds (by simpa using inv_pos.mpr hM0)
  filter_upwards [hden_ne, hsmall] with x hxden hxabs
  have hMx : M * |x| < 1 :=
    (mul_lt_mul_of_pos_left hxabs hM0).trans_eq (mul_inv_cancel₀ hM0.ne')
  have hsumm : Summable (fun n : ℕ ↦ a n * x ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * (M * |x|) ^ n) ?_ ?_
    · have hgeom : Summable (fun n : ℕ ↦ (M * |x|) ^ n) :=
        summable_geometric_of_abs_lt_one (by rw [abs_mul, abs_of_pos hM0, abs_abs]; exact hMx)
      exact hgeom.mul_left C
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (abs_nonneg x) n)
  set S : ℝ := ∑' n : ℕ, a n * x ^ n
  have hS : HasSum (fun n : ℕ ↦ a n * x ^ n) S := hsumm.hasSum
  have hS_shift3 :
      HasSum (fun n : ℕ ↦ a (n + 3) * x ^ (n + 3))
        (S - (a 0 + a 1 * x + a 2 * x ^ 2)) := by
    have hshift := (hasSum_nat_add_iff' (f := fun n ↦ a n * x ^ n) 3).2 hS
    simpa [Finset.sum_range_succ, pow_zero, pow_one, mul_one, add_assoc] using hshift
  have hS_shift2 :
      HasSum (fun n : ℕ ↦ a (n + 2) * x ^ (n + 3))
        (x * (S - (a 0 + a 1 * x))) := by
    have hshift : HasSum (fun n : ℕ ↦ a (n + 2) * x ^ (n + 2)) (S - (a 0 + a 1 * x)) := by
      have h := (hasSum_nat_add_iff' (f := fun n ↦ a n * x ^ n) 2).2 hS
      simpa [Finset.sum_range_succ, pow_zero, pow_one, mul_one, add_assoc] using h
    have hmul := hshift.mul_left x
    refine hmul.congr_fun fun n ↦ ?_
    rw [pow_succ]; ring
  have hS_shift1 :
      HasSum (fun n : ℕ ↦ a (n + 1) * x ^ (n + 3))
        (x ^ 2 * (S - a 0)) := by
    have hshift : HasSum (fun n : ℕ ↦ a (n + 1) * x ^ (n + 1)) (S - a 0) := by
      have h := (hasSum_nat_add_iff' (f := fun n ↦ a n * x ^ n) 1).2 hS
      simpa [Finset.sum_range_one, pow_zero, mul_one] using h
    have hmul := hshift.mul_left (x ^ 2)
    refine hmul.congr_fun fun n ↦ ?_
    rw [show n + 3 = n + 1 + 2 from by omega, pow_add]; ring
  have hS_shift0 :
      HasSum (fun n : ℕ ↦ a n * x ^ (n + 3)) (x ^ 3 * S) := by
    have hmul := hS.mul_left (x ^ 3)
    refine hmul.congr_fun fun n ↦ ?_
    rw [pow_add]; ring
  have hcomb :
      HasSum (fun n : ℕ ↦
        (q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n) * x ^ (n + 3))
        (q₀ * (S - (a 0 + a 1 * x + a 2 * x ^ 2)) +
          q₁ * (x * (S - (a 0 + a 1 * x))) +
          q₂ * (x ^ 2 * (S - a 0)) +
          q₃ * (x ^ 3 * S)) := by
    have hsum := (((hS_shift3.mul_left q₀).add (hS_shift2.mul_left q₁)).add
      (hS_shift1.mul_left q₂)).add (hS_shift0.mul_left q₃)
    refine hsum.congr_fun fun n ↦ ?_
    ring
  have hzero : HasSum (fun n : ℕ ↦
      (q₀ * a (n + 3) + q₁ * a (n + 2) + q₂ * a (n + 1) + q₃ * a n) * x ^ (n + 3)) 0 := by
    convert hasSum_zero using 1
    funext n
    rw [hrec n, zero_mul]
  have heq0 :
      q₀ * (S - (a 0 + a 1 * x + a 2 * x ^ 2)) +
        q₁ * (x * (S - (a 0 + a 1 * x))) +
        q₂ * (x ^ 2 * (S - a 0)) +
        q₃ * (x ^ 3 * S) = 0 := hcomb.unique hzero
  have hSeq : S = (p₀ + p₁ * x + p₂ * x ^ 2) / (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3) := by
    rw [eq_div_iff hxden]
    linear_combination heq0 + h0 + x * h1 + x ^ 2 * h2
  rwa [← hSeq]

private lemma eq_zero_of_hasSum_zero_right {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ x, 0 < x → x ≤ r → HasSum (fun n ↦ c n * x ^ n) 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hshift : ∀ x, 0 < x → x ≤ r → HasSum (fun m : ℕ ↦ c (m + n) * x ^ m) 0 := by
      intro x hxpos hxr
      have hx0 : x ≠ 0 := hxpos.ne'
      have h1 := (hasSum_nat_add_iff' (f := fun k ↦ c k * x ^ k) n).2 (hc x hxpos hxr)
      have hfin : ∑ k ∈ Finset.range n, c k * x ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hfin, sub_zero] at h1
      have h2 := h1.mul_left ((x ^ n)⁻¹)
      simpa [mul_zero] using h2.congr_fun fun m ↦ by
        rw [pow_add]
        field_simp [hx0]
    have hsum_r : Summable (fun m : ℕ ↦ c (m + n) * r ^ m) :=
      (hshift r hr le_rfl).summable
    have htend0 : Filter.Tendsto (fun m : ℕ ↦ c (m + n) * r ^ m) Filter.atTop (nhds 0) :=
      Nat.cofinite_eq_atTop ▸ hsum_r.tendsto_cofinite_zero
    have hbdd : ∃ B > 0, ∀ m : ℕ, |c (m + n) * r ^ m| ≤ B := by
      have hult : ∀ᶠ m in Filter.atTop, |c (m + n) * r ^ m| < 1 := by
        have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
        exact htend0.eventually (hopen.mem_nhds (by norm_num))
      rw [Filter.eventually_atTop] at hult
      obtain ⟨N, hN⟩ := hult
      have hneN : (Finset.range (N + 1)).Nonempty :=
        Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)
      set B : ℝ := max 1 ((Finset.range (N + 1)).sup' hneN (fun m ↦ |c (m + n) * r ^ m|))
      refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun m ↦ ?_⟩
      by_cases hm : m < N + 1
      · exact le_trans (Finset.le_sup' (f := fun k ↦ |c (k + n) * r ^ k|)
          (Finset.mem_range.mpr hm)) (le_max_right _ _)
      · exact le_trans (hN m (by omega)).le (le_max_left _ _)
    obtain ⟨B, hB0, hB⟩ := hbdd
    by_contra hcn
    have hcn_pos : 0 < |c n| := abs_pos.mpr hcn
    set t : ℝ := min (r / 2) (r * |c n| / (4 * B))
    have ht_pos : 0 < t :=
      lt_min (half_pos hr) (div_pos (mul_pos hr hcn_pos) (by positivity))
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have htail : HasSum (fun m : ℕ ↦ c (m + 1 + n) * t ^ (m + 1)) (-c n) := by
      have h1 := (hasSum_nat_add_iff' (f := fun m ↦ c (m + n) * t ^ m) 1).2
        (hshift t ht_pos ht_lt_r.le)
      simpa [Finset.sum_range_one, pow_zero, mul_one, Nat.add_right_comm] using h1
    have htr_lt : t / r < 1 := (div_lt_one hr).mpr ht_lt_r
    have htr_nonneg : 0 ≤ t / r := div_nonneg ht_pos.le hr.le
    have hgeom : HasSum (fun m : ℕ ↦ B * (t / r) * (t / r) ^ m)
        (B * (t / r) * (1 - t / r)⁻¹) :=
      (hasSum_geometric_of_lt_one htr_nonneg htr_lt).mul_left (B * (t / r))
    have hterm_le : ∀ m : ℕ, ‖c (m + 1 + n) * t ^ (m + 1)‖ ≤ B * (t / r) * (t / r) ^ m := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht_pos]
      have hbm := hB (m + 1)
      rw [abs_mul, abs_pow, abs_of_pos hr] at hbm
      calc
        |c (m + 1 + n)| * t ^ (m + 1)
          = (|c (m + 1 + n)| * r ^ (m + 1)) * (t / r) ^ (m + 1) := by
            rw [div_pow]; field_simp [hr.ne']
        _ ≤ B * (t / r) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hbm (pow_nonneg htr_nonneg _)
        _ = B * (t / r) * (t / r) ^ m := by rw [pow_succ]; ring
    have hnorm_summ : Summable (fun m : ℕ ↦ ‖c (m + 1 + n) * t ^ (m + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
    have hle : |c n| ≤ B * (t / r) * (1 - t / r)⁻¹ := by
      have hnorm : ‖-c n‖ ≤ ∑' m : ℕ, ‖c (m + 1 + n) * t ^ (m + 1)‖ := by
        rw [← htail.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_summ
      have hle_sum : ∑' m : ℕ, ‖c (m + 1 + n) * t ^ (m + 1)‖ ≤
          ∑' m : ℕ, (B * (t / r) * (t / r) ^ m) :=
        Summable.tsum_le_tsum hterm_le hnorm_summ hgeom.summable
      rw [Real.norm_eq_abs, abs_neg] at hnorm
      exact hnorm.trans (hle_sum.trans hgeom.tsum_eq.le)
    have htr_le_half : t / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith [min_le_left (r / 2) (r * |c n| / (4 * B))]
    have hinv_le : (1 - t / r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have htr_le_c : t / r ≤ |c n| / (4 * B) := by
      rw [div_le_iff₀ hr]
      have hmin := min_le_right (r / 2) (r * |c n| / (4 * B))
      have : r * |c n| / (4 * B) = |c n| / (4 * B) * r := by ring
      linarith
    have hfinal : |c n| ≤ |c n| / 2 := by
      calc
        |c n| ≤ B * (t / r) * (1 - t / r)⁻¹ := hle
        _ ≤ B * (t / r) * 2 :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hB0.le htr_nonneg)
        _ ≤ B * (|c n| / (4 * B)) * 2 := by gcongr
        _ = |c n| / 2 := by field_simp [hB0.ne']; ring
    linarith

private lemma cubicSeries_mul_inv_quad {K : Type*} [Field K] {q₀ : K} (hq₀ : q₀ ≠ 0)
    (q₁ q₂ q₃ p₀ p₁ p₂ : K) :
    cubicSeries q₀ q₁ q₂ q₃ *
        PowerSeries.mk (fun n ↦
          PowerSeries.coeff n ((cubicSeries q₀ q₁ q₂ q₃)⁻¹ * quadSeries p₀ p₁ p₂)) =
      quadSeries p₀ p₁ p₂ := by
  have hconst : PowerSeries.constantCoeff (cubicSeries q₀ q₁ q₂ q₃) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_cubicSeries]
    exact hq₀
  have hmk :
      PowerSeries.mk (fun n ↦
          PowerSeries.coeff n ((cubicSeries q₀ q₁ q₂ q₃)⁻¹ * quadSeries p₀ p₁ p₂)) =
        (cubicSeries q₀ q₁ q₂ q₃)⁻¹ * quadSeries p₀ p₁ p₂ := by
    ext n; simp
  rw [hmk, ← mul_assoc, PowerSeries.mul_inv_cancel _ hconst, one_mul]

/-- Equivalence between real analytic `HasSum` expansion around $0$ and the formal power series
equation `cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂` over `ℝ` when
$q_0 \ne 0$. -/
theorem hasSum_at_zero_iff_cubicSeries_mul_mk_eq {q₀ : ℝ} (hq₀ : q₀ ≠ 0)
    (q₁ q₂ q₃ p₀ p₁ p₂ : ℝ) (a : ℕ → ℝ) :
    (∀ᶠ x : ℝ in nhds (0 : ℝ),
        HasSum (fun n ↦ a n * x ^ n)
          ((p₀ + p₁ * x + p₂ * x ^ 2) /
            (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))) ↔
      cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk a = quadSeries p₀ p₁ p₂ := by
  constructor
  · intro hhas
    let f : ℕ → ℝ := fun n ↦
      PowerSeries.coeff n ((cubicSeries q₀ q₁ q₂ q₃)⁻¹ * quadSeries p₀ p₁ p₂)
    have hfb : cubicSeries q₀ q₁ q₂ q₃ * PowerSeries.mk f = quadSeries p₀ p₁ p₂ :=
      cubicSeries_mul_inv_quad hq₀ q₁ q₂ q₃ p₀ p₁ p₂
    have hfb_coeff := (cubicSeries_mul_mk_eq_quadSeries_iff q₀ q₁ q₂ q₃ p₀ p₁ p₂ f).1 hfb
    have hhas_f : ∀ᶠ x : ℝ in nhds (0 : ℝ),
        HasSum (fun n ↦ f n * x ^ n)
          ((p₀ + p₁ * x + p₂ * x ^ 2) /
            (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3)) :=
      hasSum_real_cubic_rec hq₀ hfb_coeff.1 hfb_coeff.2.1 hfb_coeff.2.2.1 hfb_coeff.2.2.2
    have hdiff : ∀ᶠ x : ℝ in nhds (0 : ℝ),
        HasSum (fun n ↦ (a n - f n) * x ^ n) 0 := by
      filter_upwards [hhas, hhas_f] with x hxa hxf
      have hsub := hxa.sub hxf
      rw [sub_self] at hsub
      exact hsub.congr_fun fun n ↦ by ring
    rw [Metric.eventually_nhds_iff] at hdiff
    obtain ⟨δ, hδ, hball⟩ := hdiff
    have haeq : a = f := by
      funext n
      have h0 := eq_zero_of_hasSum_zero_right (r := δ / 2) (half_pos hδ) (fun x hx0 hxr ↦ by
        refine hball ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
        linarith) n
      exact sub_eq_zero.mp h0
    rwa [haeq]
  · intro hps
    have hcoeff := (cubicSeries_mul_mk_eq_quadSeries_iff q₀ q₁ q₂ q₃ p₀ p₁ p₂ a).1 hps
    exact hasSum_real_cubic_rec hq₀ hcoeff.1 hcoeff.2.1 hcoeff.2.2.1 hcoeff.2.2.2

/-- Equivalence between real analytic `HasSum` expansion as $x \to +\infty$ and the reversed
formal power series equation `cubicSeries q₃ q₂ q₁ q₀ * PowerSeries.mk a = quadSeries p₂ p₁ p₀`
over `ℝ` when $q_3 \ne 0$. -/
theorem hasSum_atTop_iff_cubicSeries_rev_mul_mk_eq {q₃ : ℝ} (hq₃ : q₃ ≠ 0)
    (q₀ q₁ q₂ p₀ p₁ p₂ : ℝ) (a : ℕ → ℝ) :
    (∀ᶠ x : ℝ in Filter.atTop,
        HasSum (fun n ↦ a n * x ^ (-(n + 1 : ℤ)))
          ((p₀ + p₁ * x + p₂ * x ^ 2) /
            (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))) ↔
      cubicSeries q₃ q₂ q₁ q₀ * PowerSeries.mk a = quadSeries p₂ p₁ p₀ := by
  rw [← hasSum_at_zero_iff_cubicSeries_mul_mk_eq hq₃ q₂ q₁ q₀ p₂ p₁ p₀ a]
  constructor
  · intro htop
    let f : ℕ → ℝ := fun n ↦
      PowerSeries.coeff n ((cubicSeries q₃ q₂ q₁ q₀)⁻¹ * quadSeries p₂ p₁ p₀)
    have hfb : ∀ᶠ y : ℝ in nhds (0 : ℝ),
        HasSum (fun n ↦ f n * y ^ n)
          ((p₂ + p₁ * y + p₀ * y ^ 2) /
            (q₃ + q₂ * y + q₁ * y ^ 2 + q₀ * y ^ 3)) :=
      (hasSum_at_zero_iff_cubicSeries_mul_mk_eq hq₃ q₂ q₁ q₀ p₂ p₁ p₀ f).2
        (cubicSeries_mul_inv_quad hq₃ q₂ q₁ q₀ p₂ p₁ p₀)
    have hdiff_top : ∀ᶠ x : ℝ in Filter.atTop,
        HasSum (fun n ↦ (a n - f n) * (x⁻¹) ^ n) 0 := by
      have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero
      filter_upwards [htop, hinv.eventually hfb, Filter.eventually_gt_atTop (0 : ℝ)] with
        x hxa hxf hxpos
      have hx0 : x ≠ 0 := hxpos.ne'
      have hxa_mul : HasSum (fun n ↦ a n * (x⁻¹) ^ n)
          (x * ((p₀ + p₁ * x + p₂ * x ^ 2) /
            (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3))) := by
        have h1 := hxa.mul_left x
        refine h1.congr_fun fun n ↦ ?_
        rw [zpow_neg, zpow_add₀ hx0, zpow_natCast, zpow_one, mul_inv, inv_pow]
        field_simp [hx0]
      have hrat :
          x * ((p₀ + p₁ * x + p₂ * x ^ 2) /
              (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3)) =
            (p₂ + p₁ * x⁻¹ + p₀ * (x⁻¹) ^ 2) /
              (q₃ + q₂ * x⁻¹ + q₁ * (x⁻¹) ^ 2 + q₀ * (x⁻¹) ^ 3) := by
        field_simp [hx0]
        ring
      rw [hrat] at hxa_mul
      have hsub := hxa_mul.sub hxf
      rw [sub_self] at hsub
      exact hsub.congr_fun fun n ↦ by ring
    rw [Filter.eventually_atTop] at hdiff_top
    obtain ⟨X, hX⟩ := hdiff_top
    set R : ℝ := max X 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have haeq : a = f := by
      funext n
      have h0 := eq_zero_of_hasSum_zero_right (r := R⁻¹) (inv_pos.mpr hR_pos) (fun y hy0 hyr ↦ by
        have hgeR : R ≤ y⁻¹ := by
          rw [le_inv_comm₀ hR_pos hy0]
          exact hyr
        have hsum := hX y⁻¹ (le_trans (le_max_left _ _) hgeR)
        simpa [inv_inv] using hsum) n
      exact sub_eq_zero.mp h0
    rwa [haeq]
  · intro hzero
    have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero
    filter_upwards [hinv.eventually hzero, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hx0 : x ≠ 0 := hxpos.ne'
    have hmul := hx.mul_left x⁻¹
    have hrat :
        x⁻¹ * ((p₂ + p₁ * x⁻¹ + p₀ * (x⁻¹) ^ 2) /
            (q₃ + q₂ * x⁻¹ + q₁ * (x⁻¹) ^ 2 + q₀ * (x⁻¹) ^ 3)) =
          (p₀ + p₁ * x + p₂ * x ^ 2) /
            (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3) := by
      field_simp [hx0]
      ring
    rw [hrat] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [zpow_neg, zpow_add₀ hx0, zpow_natCast, zpow_one, mul_inv, inv_pow]
    ring

/-- Reindexing equivalence between the $1$-based tail sum
$\sum_{n = 1}^\infty \alpha_{n - 1} x^{-n}$ over `Set.Ici 1` and the $0$-based sum
$\sum_{n = 0}^\infty \alpha_n x^{-(n + 1)}$. -/
theorem hasSum_Ici_one_zpow_neg_iff (α : ℕ → ℝ) (x S : ℝ) :
    HasSum (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ))) S ↔
      HasSum (fun n : ℕ ↦ α n * x ^ (-(n + 1 : ℤ))) S := by
  let e : ℕ ≃ ↑(Set.Ici (1 : ℕ)) :=
    { toFun := fun n ↦ ⟨n + 1, Nat.le_add_left 1 n⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn) }
  have hcomp :
      (fun n : ↑(Set.Ici (1 : ℕ)) ↦ α ((n : ℕ) - 1) * x ^ (-(n : ℤ))) ∘ e =
        fun n : ℕ ↦ α n * x ^ (-(n + 1 : ℤ)) := by
    funext n
    rfl
  rw [← e.hasSum_iff, hcomp]

end LaurentAndAnalyticEquivalences

end Papers.arxiv_2309_00427
