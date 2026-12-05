module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Papers.arxiv_2308_12521.LinearSystemLogistic
import Mathlib.Basic.Complex.Basic

/-!
# Hyperbolic Symmetry Coefficients and Combined Rational Weights

This module develops the hyperbolic symmetry identities and rational coefficient formulas used in
Section 5 to express $\zeta(2n + 1) / \pi^{2n}$ as a rational linear combination of the
hyperbolic integrals $I_k = \int_0^1 \frac{u^{2k-1}}{\mathrm{asech}(u)} \, du$:

- the integer recurrence coefficients $q_j^{(l)} \in \mathbb{Z}$ (`qCoeff`);
- the Laurent-polynomial symmetry identity
  $\sum_{p=0}^{l-1} t^{2p + 1 - l} =
  \sum_{j=1}^{\lceil l/2 \rceil} q_j^{(l)} (t + t^{-1})^{l + 1 - 2j}$
  in $\mathbb{Z}[T, T^{-1}]$, in any commutative ring, and in any field;
- the top odd evaluation $q_{n+1}^{(2n+1)} = (-1)^n$;
- the combined rational coefficients $\tau_j^{(m)}$ (`tauCoeff`) with exact top value
  $\tau_{n+1}^{(2n+1)} = (2^{2n+1} - 1)^{-1} \neq 0$ for all $n \ge 1$.

## Source correspondence

Formalizes the algebraic and combinatorial formulas of Section 5 in
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Equation (26) and recurrence below it (`qCoeff`, `qCoeff_succ_of_one_le`,
  `sum_T_eq_sum_qCoeff_mul_add_pow`, `sum_zpow_eq_sum_qCoeff_mul_add_pow`,
  `sum_zpow_eq_sum_qCoeff_mul_add_pow_field`);
- Equation (28) and the nonvanishing hypothesis in Theorem 5.2 (`tauCoeff`, `qCoeff_odd_top`,
  `tauCoeff_top_odd`, `tauCoeff_top_odd_ne_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_12521

open Finset

/-- The integer hyperbolic symmetry coefficients $q_j^{(l)} \in \mathbb{Z}$, defined by
$q_0^{(l)} = 0$, $q_1^{(l)} = 1$, and
$q_j^{(l)} = 1 - \sum_{\kappa=1}^{j-1} \binom{l + 1 - 2\kappa}{j - \kappa} q_{\kappa}^{(l)}$
for $j \ge 2$. -/
def qCoeff (l : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 =>
      1 - ∑ κ : Fin (j + 1),
        ((l + 1 - 2 * (κ.1 + 1)).choose (j + 1 - κ.1) : ℤ) * qCoeff l (κ.1 + 1)

/-- Boundary value `qCoeff l 0 = 0`. -/
@[simp, grind =]
theorem qCoeff_zero (l : ℕ) : qCoeff l 0 = 0 := by simp [qCoeff]

/-- Initial value `qCoeff l 1 = 1`. -/
@[simp, grind =]
theorem qCoeff_one (l : ℕ) : qCoeff l 1 = 1 := by simp [qCoeff]

/-- Recurrence for `qCoeff l (j + 1)` when $j \ge 1$:
$q_{j+1}^{(l)} = 1 - \sum_{\kappa=1}^j \binom{l + 1 - 2\kappa}{j + 1 - \kappa} q_{\kappa}^{(l)}$.
-/
theorem qCoeff_succ_of_one_le (l j : ℕ) (hj : 1 ≤ j) :
    qCoeff l (j + 1) =
      1 - ∑ κ ∈ Finset.Icc 1 j,
        ((l + 1 - 2 * κ).choose (j + 1 - κ) : ℤ) * qCoeff l κ := by
  obtain ⟨j₀, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [qCoeff]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (n := j₀ + 1)
    (fun κ ↦ ((l + 1 - 2 * (κ + 1)).choose (j₀ + 1 - κ) : ℤ) * qCoeff l (κ + 1))]
  refine Finset.sum_bij (fun κ _ ↦ κ + 1) ?_ ?_ ?_ ?_
  · intro κ hκ; rw [Finset.mem_range] at hκ; rw [Finset.mem_Icc]; omega
  · intro κ₁ _ κ₂ _ h; omega
  · intro κ hκ; rw [Finset.mem_Icc] at hκ
    exact ⟨κ - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro κ _; rw [show j₀ + 1 + 1 - (κ + 1) = j₀ + 1 - κ by omega]

private lemma invert_sum_T (l : ℕ) :
    LaurentPolynomial.invert
        (∑ p ∈ Finset.range l,
          (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ)) =
      ∑ p ∈ Finset.range l,
        (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ) := by
  rw [map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpl : p < l := Finset.mem_range.mp hp
  rw [LaurentPolynomial.invert_T]
  congr 1
  have hsub : ((l - 1 - p : ℕ) : ℤ) = (l : ℤ) - 1 - (p : ℤ) := by omega
  rw [hsub]; ring

private lemma invert_sum_qCoeff (l : ℕ) :
    LaurentPolynomial.invert
        (∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
          LaurentPolynomial.C (qCoeff l j) *
            (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j)) =
      ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        LaurentPolynomial.C (qCoeff l j) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, LaurentPolynomial.invert_C, map_pow, map_add, LaurentPolynomial.invert_T,
    LaurentPolynomial.invert_T, neg_neg, add_comm (LaurentPolynomial.T (-1))]

private lemma coeff_T_add_T_inv_pow (r : ℕ) (m : ℤ) :
    ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ r).coeff m =
      ∑ s ∈ Finset.range (r + 1), if (r : ℤ) - 2 * (s : ℤ) = m then (r.choose s : ℤ) else 0 := by
  rw [add_comm (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)), add_pow,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
    mul_comm, show ((r.choose s : ℕ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.C ((r.choose s : ℕ) : ℤ) by simp,
    ← LaurentPolynomial.smul_eq_C_mul]
  change ((r.choose s : ℤ) •
      LaurentPolynomial.T ((s : ℤ) * -1 + ((r - s : ℕ) : ℤ) * 1)).coeff m = _
  have hsub : ((r - s : ℕ) : ℤ) = (r : ℤ) - (s : ℤ) := by omega
  rw [show (s : ℤ) * -1 + ((r - s : ℕ) : ℤ) * 1 = (r : ℤ) - 2 * (s : ℤ) by rw [hsub]; ring]
  change (r.choose s : ℤ) * (LaurentPolynomial.T ((r : ℤ) - 2 * (s : ℤ)) :
    LaurentPolynomial ℤ).coeff m = _
  rw [LaurentPolynomial.T_apply]
  split_ifs <;> simp

/-- Hyperbolic symmetry identity in the Laurent polynomial ring $\mathbb{Z}[T, T^{-1}]$:
$$\sum_{p=0}^{l-1} T^{2p + 1 - l} =
\sum_{j=1}^{\lceil l/2 \rceil} q_j^{(l)} (T + T^{-1})^{l + 1 - 2j}.$$ -/
theorem sum_T_eq_sum_qCoeff_mul_add_pow (l : ℕ) :
    (∑ p ∈ Finset.range l,
      (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ)) =
      ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        LaurentPolynomial.C (qCoeff l j) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j) := by
  let L : LaurentPolynomial ℤ := ∑ p ∈ Finset.range l,
    (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ)
  let R : LaurentPolynomial ℤ := ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
    LaurentPolynomial.C (qCoeff l j) *
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j)
  have hsymL : ∀ m : ℤ, L.coeff (-m) = L.coeff m := fun m ↦ by
    rw [← LaurentPolynomial.invert_apply, invert_sum_T]
  have hsymR : ∀ m : ℤ, R.coeff (-m) = R.coeff m := fun m ↦ by
    rw [← LaurentPolynomial.invert_apply, invert_sum_qCoeff]
  have hcoeffL_eq : ∀ {k : ℕ}, 1 ≤ k → k ≤ l → L.coeff ((l : ℤ) + 1 - 2 * (k : ℤ)) = 1 := by
    intro k hk1 hkl
    change (∑ p ∈ Finset.range l,
      (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ)).coeff
        ((l : ℤ) + 1 - 2 * (k : ℤ)) = 1
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp_rw [LaurentPolynomial.T_apply]
    rw [Finset.sum_eq_single (l - k)]
    · rw [ite_eq_left (by omega)]
    · intro p _ hp; rw [ite_eq_right (by omega)]
    · intro hp; exfalso; exact hp (Finset.mem_range.mpr (by omega))
  have hcoeffR_eq : ∀ {k : ℕ}, 1 ≤ k → k ≤ (l + 1) / 2 →
      R.coeff ((l : ℤ) + 1 - 2 * (k : ℤ)) = 1 := by
    intro k hk1 hkl
    change (∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
      LaurentPolynomial.C (qCoeff l j) *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j)).coeff
          ((l : ℤ) + 1 - 2 * (k : ℤ)) = 1
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    have hterm : ∀ j ∈ Finset.Icc 1 ((l + 1) / 2),
        (LaurentPolynomial.C (qCoeff l j) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j)).coeff
            ((l : ℤ) + 1 - 2 * (k : ℤ)) =
          if j ≤ k then qCoeff l j * ((l + 1 - 2 * j).choose (k - j) : ℤ) else 0 := by
      intro j hj
      have hj_le : j ≤ (l + 1) / 2 := (Finset.mem_Icc.mp hj).2
      have hj2 : 2 * j ≤ l + 1 := by omega
      rw [← LaurentPolynomial.smul_eq_C_mul]
      change qCoeff l j * ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial ℤ) ^ (l + 1 - 2 * j)).coeff ((l : ℤ) + 1 - 2 * (k : ℤ)) = _
      rw [coeff_T_add_T_inv_pow]
      split_ifs with hjk
      · have hkj_le : k - j ≤ l + 1 - 2 * j := by omega
        rw [Finset.sum_eq_single (k - j)]
        · rw [ite_eq_left (by omega)]
        · intro s _ hs; rw [ite_eq_right (by omega)]
        · intro hs; exfalso; exact hs (Finset.mem_range.mpr (by omega))
      · have hsum0 :
            ∑ s ∈ Finset.range (l + 1 - 2 * j + 1),
              (if ((l + 1 - 2 * j : ℕ) : ℤ) - 2 * (s : ℤ) = (l : ℤ) + 1 - 2 * (k : ℤ)
               then ((l + 1 - 2 * j).choose s : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [ite_eq_right (by omega)]
        rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
            (if j ≤ k then qCoeff l j * ((l + 1 - 2 * j).choose (k - j) : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 k, qCoeff l j * ((l + 1 - 2 * j).choose (k - j) : ℤ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [Finset.mem_Icc]; omega
    rw [hsplit]
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    cases k₀ with
    | zero => simp
    | succ k₀ =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k₀ + 1 + 1),
        qCoeff_succ_of_one_le l (k₀ + 1) (by omega), Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      have hcomm :
          ∑ κ ∈ Finset.Icc 1 (k₀ + 1),
              qCoeff l κ * ((l + 1 - 2 * κ).choose (k₀ + 1 + 1 - κ) : ℤ) =
            ∑ κ ∈ Finset.Icc 1 (k₀ + 1),
              ((l + 1 - 2 * κ).choose (k₀ + 1 + 1 - κ) : ℤ) * qCoeff l κ :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]; ring
  ext m
  by_cases hm : ∃ k : ℕ, 1 ≤ k ∧ k ≤ l ∧ m = (l : ℤ) + 1 - 2 * (k : ℤ)
  · rcases hm with ⟨k, hk1, hkl, rfl⟩
    by_cases hk_half : k ≤ (l + 1) / 2
    · exact (hcoeffL_eq hk1 hkl).trans (hcoeffR_eq hk1 hk_half).symm
    · have hk1' : 1 ≤ l + 1 - k := by omega
      have hkl' : l + 1 - k ≤ l := by omega
      have hk_half' : l + 1 - k ≤ (l + 1) / 2 := by omega
      have hneg :
          -((l : ℤ) + 1 - 2 * (k : ℤ)) = (l : ℤ) + 1 - 2 * ((l + 1 - k : ℕ) : ℤ) := by omega
      rw [← hsymL, ← hsymR, hneg]
      exact (hcoeffL_eq hk1' hkl').trans (hcoeffR_eq hk1' hk_half').symm
  · have hL0 : L.coeff m = 0 := by
      change (∑ p ∈ Finset.range l,
        (LaurentPolynomial.T (2 * (p : ℤ) + 1 - (l : ℤ)) : LaurentPolynomial ℤ)).coeff m = 0
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [LaurentPolynomial.T_apply, ite_eq_right]
      intro hpeq
      have hpl : p < l := Finset.mem_range.mp hp
      exact hm ⟨l - p, by omega, by omega, by omega⟩
    have hR0 : R.coeff m = 0 := by
      change (∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        LaurentPolynomial.C (qCoeff l j) *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ (l + 1 - 2 * j)).coeff m = 0
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [← LaurentPolynomial.smul_eq_C_mul]
      change qCoeff l j * ((LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial ℤ) ^ (l + 1 - 2 * j)).coeff m = 0
      rw [coeff_T_add_T_inv_pow]
      have hsum0 :
          ∑ s ∈ Finset.range (l + 1 - 2 * j + 1),
            (if ((l + 1 - 2 * j : ℕ) : ℤ) - 2 * (s : ℤ) = m
             then ((l + 1 - 2 * j).choose s : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [ite_eq_right]
        intro hseq
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ (l + 1) / 2 := (Finset.mem_Icc.mp hj).2
        have hsl : s ≤ l + 1 - 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact hm ⟨j + s, by omega, by omega, by omega⟩
      rw [hsum0, mul_zero]
    exact hL0.trans hR0.symm

/-- Hyperbolic symmetry identity for any unit $t \in R^{\times}$ in any commutative ring $R$:
$$\sum_{p=0}^{l-1} t^{2p + 1 - l} =
\sum_{j=1}^{\lceil l/2 \rceil} q_j^{(l)} (t + t^{-1})^{l + 1 - 2j}.$$ -/
theorem sum_zpow_eq_sum_qCoeff_mul_add_pow {R : Type*} [CommRing R] (l : ℕ) (t : Rˣ) :
    (∑ p ∈ Finset.range l, ((t ^ (2 * (p : ℤ) + 1 - (l : ℤ)) : Rˣ) : R)) =
      ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        (qCoeff l j : R) * ((t : R) + ((t⁻¹ : Rˣ) : R)) ^ (l + 1 - 2 * j) := by
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) t)
    (sum_T_eq_sum_qCoeff_mul_add_pow l)
  rw [map_sum, map_sum] at h
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (h.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  · rw [LaurentPolynomial.eval₂_T]
  · rw [map_mul, LaurentPolynomial.eval₂_C, eq_intCast, map_pow, map_add,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, zpow_one, zpow_neg, zpow_one]

/-- Field version of the hyperbolic symmetry identity for any $t \neq 0$ in a field $K$. -/
theorem sum_zpow_eq_sum_qCoeff_mul_add_pow_field {K : Type*} [Field K] (l : ℕ) {t : K}
    (ht : t ≠ 0) :
    (∑ p ∈ Finset.range l, t ^ (2 * (p : ℤ) + 1 - (l : ℤ))) =
      ∑ j ∈ Finset.Icc 1 ((l + 1) / 2),
        (qCoeff l j : K) * (t + t⁻¹) ^ (l + 1 - 2 * j) := by
  simpa using sum_zpow_eq_sum_qCoeff_mul_add_pow l (Units.mk0 t ht)

/-- Top odd evaluation $q_{n+1}^{(2n+1)} = (-1)^n$ for every $n \in \mathbb{N}$. -/
theorem qCoeff_odd_top (n : ℕ) : qCoeff (2 * n + 1) (n + 1) = (-1 : ℤ) ^ n := by
  have h := sum_zpow_eq_sum_qCoeff_mul_add_pow_field (2 * n + 1) Complex.I_ne_zero
  have hIinv : Complex.I + Complex.I⁻¹ = 0 := by simp
  have hdiv : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  rw [hIinv, hdiv] at h
  have hrhs :
      ∑ j ∈ Finset.Icc 1 (n + 1),
          (qCoeff (2 * n + 1) j : ℂ) * (0 : ℂ) ^ (2 * n + 1 + 1 - 2 * j) =
        (qCoeff (2 * n + 1) (n + 1) : ℂ) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hlow :
        ∑ j ∈ Finset.Icc 1 n,
            (qCoeff (2 * n + 1) j : ℂ) * (0 : ℂ) ^ (2 * n + 1 + 1 - 2 * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [zero_pow (by have := (Finset.mem_Icc.mp hj).2; omega), mul_zero]
    rw [hlow, zero_add, show 2 * n + 1 + 1 - 2 * (n + 1) = 0 by omega, pow_zero, mul_one]
  have hmul := congrArg ((-1 : ℂ) ^ n * ·) h
  rw [hrhs, Finset.mul_sum] at hmul
  have hlhs :
      (∑ p ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ n * Complex.I ^ (2 * (p : ℤ) + 1 - ((2 * n + 1 : ℕ) : ℤ))) = 1 := by
    have hterm : ∀ p : ℕ,
        (-1 : ℂ) ^ n * Complex.I ^ (2 * (p : ℤ) + 1 - ((2 * n + 1 : ℕ) : ℤ)) =
          (-1 : ℂ) ^ p := fun p ↦ by
      have hIn : (Complex.I : ℂ) ^ (2 * (n : ℤ)) = (-1 : ℂ) ^ n := by
        rw [zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = (-1 : ℂ) by simp, zpow_natCast]
      have hIp : (Complex.I : ℂ) ^ (2 * (p : ℤ)) = (-1 : ℂ) ^ p := by
        rw [zpow_mul, show (Complex.I : ℂ) ^ (2 : ℤ) = (-1 : ℂ) by simp, zpow_natCast]
      have hexp : 2 * (p : ℤ) + 1 - ((2 * n + 1 : ℕ) : ℤ) + 2 * (n : ℤ) = 2 * (p : ℤ) := by
        push_cast; ring
      calc
        (-1 : ℂ) ^ n * Complex.I ^ (2 * (p : ℤ) + 1 - ((2 * n + 1 : ℕ) : ℤ))
            = Complex.I ^ (2 * (n : ℤ)) *
                Complex.I ^ (2 * (p : ℤ) + 1 - ((2 * n + 1 : ℕ) : ℤ)) := by rw [hIn]
        _ = Complex.I ^ (2 * (p : ℤ)) := by
              rw [mul_comm, ← zpow_add₀ Complex.I_ne_zero, hexp]
        _ = (-1 : ℂ) ^ p := hIp
    simp_rw [hterm]
    have hsum : ∀ k : ℕ, (∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p) = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        simp [pow_add, pow_mul]
    exact hsum n
  rw [hlhs] at hmul
  have hres := congrArg ((-1 : ℂ) ^ n * ·) hmul
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, hsq, one_mul, mul_one] at hres
  have hint : ((qCoeff (2 * n + 1) (n + 1) : ℤ) : ℂ) = (((-1 : ℤ) ^ n : ℤ) : ℂ) := by
    have h1 : (((-1 : ℤ) ^ n : ℤ) : ℂ) = (-1 : ℂ) ^ n := by push_cast; rfl
    rw [h1]
    exact hres.symm
  exact Int.cast_injective hint

/-- The combined rational coefficients
$\tau_j^{(m)} = -\frac{2^{m-1}}{(m - 1)! (2^m - 1)} \frac{1}{4^{j-1}}
\sum_{l=2j-1}^m w^{\mathrm{std}}_l q_j^{(l)} \in \mathbb{Q}$. -/
noncomputable def tauCoeff (m j : ℕ) : ℚ :=
  -((2 : ℚ) ^ (m - 1) / (((m - 1).factorial : ℚ) * ((2 : ℚ) ^ m - 1))) *
    (∑ l ∈ Finset.Icc (2 * j - 1) m, wStd m l * (qCoeff l j : ℚ)) / (4 : ℚ) ^ (j - 1)

/-- Definitional formula for `tauCoeff`. -/
theorem tauCoeff_def (m j : ℕ) :
    tauCoeff m j =
      -((2 : ℚ) ^ (m - 1) / (((m - 1).factorial : ℚ) * ((2 : ℚ) ^ m - 1))) *
        (∑ l ∈ Finset.Icc (2 * j - 1) m, wStd m l * (qCoeff l j : ℚ)) / (4 : ℚ) ^ (j - 1) := by
  rfl

/-- Exact top coefficient evaluation $\tau_{n+1}^{(2n+1)} = \frac{1}{2^{2n+1} - 1}$ for all
$n \ge 1$. -/
theorem tauCoeff_top_odd (n : ℕ) (hn : 1 ≤ n) :
    tauCoeff (2 * n + 1) (n + 1) = 1 / ((2 : ℚ) ^ (2 * n + 1) - 1) := by
  have hge : 3 ≤ 2 * n + 1 := by omega
  rw [tauCoeff_def, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Finset.Icc_self,
    Finset.sum_singleton, wStd_self (2 * n + 1) (by omega), stdFactor_odd n, qCoeff_odd_top n,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hpow4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
  have hfac0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow2 : (2 : ℚ) ^ (2 * n) ≠ 0 := by positivity
  have hden0 : (2 : ℚ) ^ (2 * n + 1) - 1 ≠ 0 := by
    have hlt : (1 : ℚ) < (2 : ℚ) ^ (2 * n + 1) := by
      have : 1 < 2 ^ (2 * n + 1) := Nat.one_lt_two_pow (by omega)
      exact_mod_cast this
    linarith
  have hsign : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  rw [hpow4]
  field_simp [hfac0, hpow2, hden0]
  rw [hsign]

/-- Nonvanishing of the top odd coefficient $\tau_{n+1}^{(2n+1)} \neq 0$ for all $n \ge 1$. -/
theorem tauCoeff_top_odd_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    tauCoeff (2 * n + 1) (n + 1) ≠ 0 := by
  rw [tauCoeff_top_odd n hn]
  have hlt : (1 : ℚ) < (2 : ℚ) ^ (2 * n + 1) := by
    have : 1 < 2 ^ (2 * n + 1) := Nat.one_lt_two_pow (by omega)
    exact_mod_cast this
  exact one_div_ne_zero (by linarith)

end Papers.arxiv_2308_12521
