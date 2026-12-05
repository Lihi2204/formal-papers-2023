module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark E. AlSukaiti, Nafaa Chbili, "Alexander
   and Jones Polynomials of weaving 3-braid links and Whitney rank polynomials of Lucas
   lattice", arXiv:2303.11398, https://arxiv.org/abs/2303.11398v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11398.AlexanderFormula
public import PaperLib.Order.Monotone.TrapezoidalSequence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trapezoidality of the Alexander Polynomial of Weaving Links (Lemma 4.1 & Theorem 1.2(2))

This module formalizes Part (2) of Theorem 1.2 and Lemma 4.1
in AlSukaiti–Chbili (`arXiv:2303.11398`):

- `foldedLucasWhitneyCoeff`: the folded Lucas-Whitney sequence $c^*_{n,k}$ defined in Section 4
  by $c^*_{n,0} = c_{n,0} = 1$, $c^*_{n,k} = c_{n,k} + c_{n,k-1}$ for $0 < k < n$,
  $c^*_{n,n} = c_{n,n} + c_{n,n-1} - 2$, and $c^*_{n,k} = c^*_{n, 2n - k + 1}$ for $k > n$.
- `foldedPoly_eq_one_add_X_mul` and `one_add_X_cube_mul_alexanderPoly_eq_foldedPoly`: the exact
  polynomial identities
  $$\sum_{k=0}^{2n+1} c^*_{n,k} X^k = (1 + X)\Bigl(\sum_{k=0}^{2n} c_{n,k} X^k - 2 X^n\Bigr)
    = (1 + X^3)\sum_{k=0}^{2n-2} \alpha_{n,k} X^k.$$
- `weavingAlexanderCoeff_eq_alt_sum` and `weavingAlexanderCoeff_symm`: the alternating three-step
  expression $\alpha_{n,k} = \sum_{i=0}^{\lfloor k/3 \rfloor} (-1)^i c^*_{n, k - 3i}$ and
  palindromic symmetry $\alpha_{n, 2n - 2 - k} = \alpha_{n,k}$.
- `weavingAlexanderCoeff_recurrence`: **Lemma 4.1**, establishing the
  linear recurrence for $\alpha_{n,k}$ ($0 \le k \le n - 1$, $n \ge 3$) with the $+2$ boundary
  term at $k = n - 1$.
- `weavingAlexanderCoeff_telescoping`: the exact telescoping expansion of Section 4,
  $$\alpha_{n,k} = \alpha_{n-1,k} + \sum_{i=1}^{\lfloor k/2 \rfloor} \alpha_{n-i, k - 2i + 1}
    + (k \bmod 2) + (\text{if } k = n - 1 \text{ then } 2 \text{ else } 0).$$
- `weavingAlexanderCoeff_strictMono_half`, `weavingAlexanderCoeff_strictAnti_right_half`,
  `isTrapezoidalFin_weavingAlexanderCoeff`, and `isUnimodalFin_weavingAlexanderCoeff`:
  **Theorem 1.2(2)**, proving that for every $n \ge 1$ the coefficient vector
  $(\alpha_{n,0}, \dots, \alpha_{n,2n-2})$ is trapezoidal with plateau half-width $r = 0$ (and
  hence unimodal).

## Source correspondence

- Theorem 1.2(2): `weavingAlexanderCoeff_strictMono_half`,
  `weavingAlexanderCoeff_strictAnti_right_half`, `isTrapezoidalFin_weavingAlexanderCoeff`,
  `isUnimodalFin_weavingAlexanderCoeff`.
- Lemma 4.1 and Section 4: `foldedLucasWhitneyCoeff`,
  `foldedPoly_eq_one_add_X_mul`, `one_add_X_cube_mul_alexanderPoly_eq_foldedPoly`,
  `weavingAlexanderCoeff_eq_alt_sum`, `weavingAlexanderCoeff_symm`,
  `weavingAlexanderCoeff_recurrence`, `weavingAlexanderCoeff_telescoping`.
-/

@[expose] public section

namespace Papers.arxiv_2303_11398

open _root_.TauCeti _root_.TauCeti.KnotTheory KnotTheory
open scoped Polynomial

/-! ### 1. The Folded Sequence $c^*_{n,k}$ and Polynomial Identities -/

/-- The folded Lucas-Whitney sequence $c^*_{n,k}$ defined in Section 4:
$c^*_{n,0} = c_{n,0}$, $c^*_{n,k} = c_{n,k} + c_{n,k-1}$ for $0 < k < n$,
$c^*_{n,n} = c_{n,n} + c_{n,n-1} - 2$, $c^*_{n,k} = c^*_{n, 2n - k + 1}$ for $n < k \le 2n + 1$,
and $0$ for $k > 2n + 1$. -/
noncomputable def foldedLucasWhitneyCoeff (n k : ℕ) : ℤ :=
  if k = 0 then (lucasWhitneyNumber n 0 : ℤ)
  else if k < n then (lucasWhitneyNumber n k : ℤ) + (lucasWhitneyNumber n (k - 1) : ℤ)
  else if k = n then (lucasWhitneyNumber n n : ℤ) + (lucasWhitneyNumber n (n - 1) : ℤ) - 2
  else if k ≤ 2 * n + 1 then
    let j := 2 * n + 1 - k
    if j = 0 then (lucasWhitneyNumber n 0 : ℤ)
    else if j < n then (lucasWhitneyNumber n j : ℤ) + (lucasWhitneyNumber n (j - 1) : ℤ)
    else (lucasWhitneyNumber n n : ℤ) + (lucasWhitneyNumber n (n - 1) : ℤ) - 2
  else 0

lemma foldedLucasWhitneyCoeff_zero_right {n : ℕ} (hn : 1 ≤ n) :
    foldedLucasWhitneyCoeff n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [foldedLucasWhitneyCoeff, lucasWhitneyNumber_zero_right]

lemma foldedLucasWhitneyCoeff_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    foldedLucasWhitneyCoeff n k =
      (lucasWhitneyNumber n k : ℤ) + (lucasWhitneyNumber n (k - 1) : ℤ) := by
  have hk0' : k ≠ 0 := by omega
  simp [foldedLucasWhitneyCoeff, hk0', hkn]

lemma foldedLucasWhitneyCoeff_self {n : ℕ} (hn : 1 ≤ n) :
    foldedLucasWhitneyCoeff n n =
      (lucasWhitneyNumber n n : ℤ) + (lucasWhitneyNumber n (n - 1) : ℤ) - 2 := by
  have hn0 : n ≠ 0 := by omega
  simp [foldedLucasWhitneyCoeff, hn0]

lemma foldedLucasWhitneyCoeff_symm {n k : ℕ} (hk : k ≤ 2 * n + 1) :
    foldedLucasWhitneyCoeff n (2 * n + 1 - k) = foldedLucasWhitneyCoeff n k := by
  dsimp only [foldedLucasWhitneyCoeff]
  split_ifs <;> first
    | omega
    | (have hsub : 2 * n + 1 - (2 * n + 1 - k) = k := by omega
       rw [hsub])

lemma foldedLucasWhitneyCoeff_eq_zero_of_gt {n k : ℕ} (hk : 2 * n + 1 < k) :
    foldedLucasWhitneyCoeff n k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬ k < n := by omega
  have hkne : k ≠ n := by omega
  have hle : ¬ k ≤ 2 * n + 1 := by omega
  simp [foldedLucasWhitneyCoeff, hk0, hkn, hkne, hle]

private lemma sum_poly_coeff {R : Type*} [Semiring R] (S : Finset ℕ) (f : ℕ → R[X]) (d : ℕ) :
    (∑ k ∈ S, f k).coeff d = ∑ k ∈ S, (f k).coeff d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha _ => simp [Finset.sum_insert ha]

/-- Unified difference-sum expression for $c^*_{n,k}$ on $0 \le k \le 2n + 1$. -/
lemma foldedLucasWhitneyCoeff_eq_add_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n + 1) :
    foldedLucasWhitneyCoeff n k =
      (lucasWhitneyNumber n k : ℤ) +
        (if k = 0 then 0 else (lucasWhitneyNumber n (k - 1) : ℤ)) -
        (if k = n ∨ k = n + 1 then 2 else 0) := by
  by_cases hk0 : k = 0
  · subst k
    have h0n : (0 : ℕ) ≠ n := by omega
    simp [foldedLucasWhitneyCoeff, h0n]
  · by_cases hlt : k < n
    · have hne : ¬ (k = n ∨ k = n + 1) := by omega
      simp [foldedLucasWhitneyCoeff, hk0, hlt, hne]
    · by_cases hkeq : k = n
      · subst k
        simp [foldedLucasWhitneyCoeff, hk0]
      · by_cases hksucc : k = n + 1
        · subst k
          have hsymm : lucasWhitneyNumber n (n + 1) = lucasWhitneyNumber n (n - 1) := by
            have h1 : n + 1 ≤ 2 * n := by omega
            have h2 : 2 * n - (n + 1) = n - 1 := by omega
            rw [← lucasWhitneyNumber_symm h1, h2]
          dsimp only [foldedLucasWhitneyCoeff]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hsymm, ite_eq_right (by omega : n + 1 ≠ 0), ite_eq_left (Or.inr rfl),
            Nat.add_sub_cancel]
          ring
        · by_cases hk2n : k ≤ 2 * n
          · have hj0 : 2 * n + 1 - k ≠ 0 := by omega
            have hjlt : 2 * n + 1 - k < n := by omega
            have hsym1 : lucasWhitneyNumber n (2 * n + 1 - k) = lucasWhitneyNumber n (k - 1) := by
              have hle1 : 2 * n + 1 - k ≤ 2 * n := by omega
              have hsub1 : 2 * n - (2 * n + 1 - k) = k - 1 := by omega
              rw [← lucasWhitneyNumber_symm hle1, hsub1]
            have hsym2 : lucasWhitneyNumber n (2 * n + 1 - k - 1) = lucasWhitneyNumber n k := by
              have hle2 : 2 * n + 1 - k - 1 ≤ 2 * n := by omega
              have hsub2 : 2 * n - (2 * n + 1 - k - 1) = k := by omega
              rw [← lucasWhitneyNumber_symm hle2, hsub2]
            dsimp only [foldedLucasWhitneyCoeff]
            rw [ite_eq_right hk0, ite_eq_right hlt, ite_eq_right hkeq, ite_eq_left hk,
              ite_eq_right hj0, ite_eq_left hjlt,
              hsym1, hsym2, ite_eq_right hk0, ite_eq_right (by omega : ¬ (k = n ∨ k = n + 1)),
              sub_zero]
            ring
          · have hk_top : k = 2 * n + 1 := by omega
            subst k
            have hgt0 : lucasWhitneyNumber n (2 * n + 1) = 0 :=
              lucasWhitneyNumber_of_gt (by omega)
            have hsym : lucasWhitneyNumber n (2 * n) = lucasWhitneyNumber n 0 := by
              have h := lucasWhitneyNumber_symm (n := n) (k := 0) (by omega)
              simpa using h
            dsimp only [foldedLucasWhitneyCoeff]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left le_rfl,
              ite_eq_left (by omega : 2 * n + 1 - (2 * n + 1) = 0),
              ite_eq_right (by omega : 2 * n + 1 ≠ 0),
              ite_eq_right (by omega : ¬ (2 * n + 1 = n ∨ 2 * n + 1 = n + 1)),
              sub_zero, Nat.add_sub_cancel, hgt0, hsym]
            simp

/-- Polynomial identity relating the folded sequence $c^*_{n,k}$ to the Lucas rank polynomial:
$$\sum_{k=0}^{2n+1} c^*_{n,k} X^k = (1 + X)\Bigl(\sum_{k=0}^{2n} c_{n,k} X^k - 2 X^n\Bigr).$$ -/
theorem foldedPoly_eq_one_add_X_mul {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (2 * n + 2), (foldedLucasWhitneyCoeff n k : ℤ[X]) * Polynomial.X ^ k) =
      (1 + Polynomial.X) *
        ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℤ[X]) * Polynomial.X ^ k) -
          2 * Polynomial.X ^ n) := by
  ext d
  simp only [sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  have h1x :
      ((1 + Polynomial.X) *
        ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℤ[X]) * Polynomial.X ^ k) -
          2 * Polynomial.X ^ n)).coeff d =
      ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℤ[X]) * Polynomial.X ^ k) -
        2 * Polynomial.X ^ n).coeff d +
      (if d = 0 then 0 else
        ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℤ[X]) * Polynomial.X ^ k) -
          2 * Polynomial.X ^ n).coeff (d - 1)) := by
    rw [add_mul, one_mul, Polynomial.coeff_add]
    congr 1
    cases d with
    | zero => simp
    | succ m =>
      rw [mul_comm Polynomial.X _, Polynomial.coeff_mul_X]
      simp
  rw [h1x]
  simp only [Polynomial.coeff_sub, sum_poly_coeff, Polynomial.coeff_natCast_mul,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  by_cases hd : d < 2 * n + 2
  · rw [ite_eq_left hd, foldedLucasWhitneyCoeff_eq_add_sub hn (by omega)]
    by_cases hd0 : d = 0
    · subst d
      have h0n : (0 : ℕ) ≠ n := by omega
      simp [h0n]
    · by_cases hdn : d = n
      · subst d
        have hlt1 : n < 2 * n + 1 := by omega
        have hlt2 : n - 1 < 2 * n + 1 := by omega
        have hne : n - 1 ≠ n := by omega
        simp [hd0, hlt1, hlt2, hne]
        ring
      · by_cases hdn1 : d = n + 1
        · subst d
          have hlt1 : n + 1 < 2 * n + 1 := by omega
          have hlt2 : n < 2 * n + 1 := by omega
          simp [hlt1, hlt2]
          ring
        · by_cases hd2n : d < 2 * n + 1
          · have hlt2 : d - 1 < 2 * n + 1 := by omega
            have hne2 : d - 1 ≠ n := by omega
            simp [hd0, hdn, hdn1, hd2n, hlt2, hne2]
          · have hd_eq : d = 2 * n + 1 := by omega
            subst d
            have hlt2 : 2 * n < 2 * n + 1 := by omega
            have hne2 : 2 * n ≠ n := by omega
            have hgt0 : lucasWhitneyNumber n (2 * n + 1) = 0 :=
              lucasWhitneyNumber_of_gt (by omega)
            simp [hlt2, hne2, hgt0]
            ring
  · rw [ite_eq_right hd]
    have hd_gt : 2 * n + 2 ≤ d := by omega
    have h1 : ¬ d < 2 * n + 1 := by omega
    have h2 : ¬ d - 1 < 2 * n + 1 := by omega
    have hd0 : d ≠ 0 := by omega
    have hne1 : d ≠ n := by omega
    have hne2 : d - 1 ≠ n := by omega
    simp [hd0, h1, h2, hne1, hne2]

/-- Core polynomial relation connecting $\Delta_{W(3,n)}(s)$ and $c^*_{n,k}$:
$$(1 + X^3) \sum_{k=0}^{2n-2} \alpha_{n,k} X^k = \sum_{k=0}^{2n+1} c^*_{n,k} X^k.$$ -/
theorem one_add_X_cube_mul_alexanderPoly_eq_foldedPoly {n : ℕ} (hn : 1 ≤ n) :
    (1 + Polynomial.X ^ 3) *
        (∑ k ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n k : ℤ[X]) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range (2 * n + 2), (foldedLucasWhitneyCoeff n k : ℤ[X]) * Polynomial.X ^ k := by
  let L : ℚ[X] :=
    (1 + Polynomial.X ^ 3) *
      (∑ k ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n k : ℚ[X]) * Polynomial.X ^ k)
  let R : ℚ[X] :=
    ∑ k ∈ Finset.range (2 * n + 2), (foldedLucasWhitneyCoeff n k : ℚ[X]) * Polynomial.X ^ k
  let D : ℚ[X] := L - R
  have hD_eval (m : ℕ) : D.eval (-((m : ℚ) + 1) ^ 2) = 0 := by
    let q : ℚ := (m : ℚ) + 1
    have hq : q ≠ 0 := by positivity
    let u : ℚˣ := Units.mk0 q hq
    let s : ℚ := -((u ^ 2 : ℚˣ) : ℚ)
    have hs_eq : s = -((m : ℚ) + 1) ^ 2 := by
      dsimp only [s, u, q]
      simp
    have hs : s ≠ 0 := by
      rw [hs_eq]
      exact neg_ne_zero.mpr (by positivity)
    have heval_sum (S : Finset ℕ) (f : ℕ → ℚ[X]) :
        Polynomial.eval s (∑ k ∈ S, f k) = ∑ k ∈ S, Polynomial.eval s (f k) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => simp [Finset.sum_insert ha, ih]
    have hL :
        L.eval s =
          (1 + s ^ 3) * (s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u) := by
      dsimp only [L]
      rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X_pow,
        heval_sum]
      have hsum :
          (∑ k ∈ Finset.range (2 * n - 1),
            Polynomial.eval s ((weavingAlexanderCoeff n k : ℚ[X]) * Polynomial.X ^ k)) =
          s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u := by
        simp only [Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.eval_X_pow]
        exact (shift_mul_normalizedBurauAlexander_weavingLink_eq_sum hn u).symm
      rw [hsum]
    have hR :
        R.eval s =
          (1 + s) *
            ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ) * s ^ k) -
              2 * s ^ n) := by
      have hfoldZ := congrArg (Polynomial.map (Int.castRingHom ℚ)) (foldedPoly_eq_one_add_X_mul hn)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_intCast, Polynomial.map_natCast] at hfoldZ
      have hR_eq :
          R = (1 + Polynomial.X) *
            ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ[X]) * Polynomial.X ^ k) -
              2 * Polynomial.X ^ n) := hfoldZ
      rw [hR_eq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_sub, heval_sum, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X_pow]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    have hbridge :
        (1 - s + s ^ 2) * (s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u) =
          (∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ) * s ^ k) - 2 * s ^ n := by
      let t : ℚˣ := u ^ 2
      have ht_val : (t : ℚ) = -s := by
        dsimp only [t, s]
        ring
      have h1t : 1 + (t : ℚ) + (t : ℚ) ^ 2 = 1 - s + s ^ 2 := by
        rw [ht_val]
        ring
      have hu2 : ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) * (t : ℚ) = 1 := by
        calc ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) * (t : ℚ)
            = ((u ^ (-2 : ℤ) * u ^ (2 : ℤ) : ℚˣ) : ℚ) := by simp [t]
          _ = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      have hdet2 :
          Matrix.det ((reducedBurauCol 3 t (weavingBraid n) : Matrix (Fin 2) (Fin 2) ℚ) - 1) =
            2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) := by
        let M : Matrix (Fin 2) (Fin 2) ℚ :=
          (reducedBurauCol 3 t (weavingBraid n) : Matrix (Fin 2) (Fin 2) ℚ)
        have hdetM : M.det = 1 := by
          have hd := congrArg Units.val (det_reducedBurauCol t (weavingBraid n))
          have hexp :
              Multiplicative.toAdd (ArtinGroup.exponentSum _ (weavingBraid n)) = 0 := by
            rw [exponentSum_weavingBraid]
          rw [hexp, zpow_zero, Units.val_one] at hd
          exact hd
        have htrM : Matrix.trace M =
            2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) := by
          have h := trace_reducedBurauCol_generalizedWeavingBraid_eq_chebyshevT t n 1
          simpa [M, weavingBraid_def, quantumInt_one, ht_val] using h
        have hdet_sub : (M - 1).det = 1 - Matrix.trace M + M.det := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
          simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
          ring
        rw [hdet_sub, hdetM, htrM]
        ring
      have hburau := one_add_add_sq_mul_burauAlexander_threeStrand t (weavingBraid n)
      rw [h1t, hdet2] at hburau
      have hnorm :
          (1 - s + s ^ 2) * (weavingLink n).normalizedBurauAlexander u =
            (-s) * (2 - 2 *
              (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
        rw [MarkovBraid.normalizedBurauAlexander_def, weavingLink_def]
        have hexp :
            Multiplicative.toAdd (ArtinGroup.exponentSum _ (weavingBraid n)) = 0 := by
          rw [exponentSum_weavingBraid]
        rw [hexp, zero_add]
        calc (1 - s + s ^ 2) *
              ((-1 : ℚ) ^ (2 + 1 - 1) * ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
                (⟨2, weavingBraid n⟩ : MarkovBraid).burauAlexander t)
            = ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
                ((1 - s + s ^ 2) *
                  (⟨2, weavingBraid n⟩ : MarkovBraid).burauAlexander t) := by ring
          _ = ((u ^ (-2 : ℤ) : ℚˣ) : ℚ) *
                ((t : ℚ) ^ 2 *
                  (2 - 2 *
                    (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)))) := by
              rw [hburau]
          _ = (((u ^ (-2 : ℤ) : ℚˣ) : ℚ) * (t : ℚ)) * (t : ℚ) *
                (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
              ring
          _ = (-s) * (2 - 2 *
                (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
              rw [hu2, one_mul, ht_val]
      have hcheb := eval_lucasRankPoly_eq_chebyshevT (F := ℚ) hs n
      rw [lucasRankPoly_def, heval_sum] at hcheb
      have hcheb' :
          (∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ) * s ^ k) =
            2 * s ^ n * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) := by
        convert hcheb using 2 with k
        simp
      have hsn : s ^ (n - 1) * (-s) = -(s ^ n) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [pow_succ]
      calc (1 - s + s ^ 2) * (s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u)
          = s ^ (n - 1) * ((1 - s + s ^ 2) * (weavingLink n).normalizedBurauAlexander u) := by ring
        _ = (s ^ (n - 1) * (-s)) *
              (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
            rw [hnorm]; ring
        _ = (-(s ^ n)) *
              (2 - 2 * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s))) := by
            rw [hsn]
        _ = 2 * s ^ n * (Polynomial.Chebyshev.T ℚ (n : ℤ)).eval ((1 + s + s ^ 2) / (2 * s)) -
              2 * s ^ n := by ring
        _ = (∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ) * s ^ k) -
              2 * s ^ n := by rw [← hcheb']
    have hLR : L.eval s = R.eval s := by
      calc L.eval s
          = (1 + s ^ 3) * (s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u) := hL
        _ = (1 + s) *
              ((1 - s + s ^ 2) * (s ^ (n - 1) * (weavingLink n).normalizedBurauAlexander u)) := by
            ring
        _ = (1 + s) *
              ((∑ k ∈ Finset.range (2 * n + 1), (lucasWhitneyNumber n k : ℚ) * s ^ k) -
                2 * s ^ n) := by rw [hbridge]
        _ = R.eval s := hR.symm
    dsimp only [D]
    rw [Polynomial.eval_sub, ← hs_eq, hLR, sub_self]
  have hD_zero : D = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq D 0 ?_
    have hinj : Function.Injective (fun m : ℕ ↦ -((m : ℚ) + 1) ^ 2) := by
      intro a b hab
      have hsq : ((a : ℚ) + 1) ^ 2 = ((b : ℚ) + 1) ^ 2 := by linarith
      have ha : (0 : ℚ) ≤ (a : ℚ) + 1 := by positivity
      have hb : (0 : ℚ) ≤ (b : ℚ) + 1 := by positivity
      have heq : (a : ℚ) + 1 = (b : ℚ) + 1 := by nlinarith
      exact Nat.cast_injective (add_right_cancel heq)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp [hD_eval m]
  ext d
  have hdQ := congrArg (fun p : ℚ[X] ↦ p.coeff d) hD_zero
  simp only [D, L, R, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_eq_zero] at hdQ
  have hmapL :
      (Polynomial.map (Int.castRingHom ℚ)
        ((1 + Polynomial.X ^ 3) *
          ∑ k ∈ Finset.range (2 * n - 1),
            (weavingAlexanderCoeff n k : ℤ[X]) * Polynomial.X ^ k)).coeff d =
      ((1 + Polynomial.X ^ 3) *
        ∑ k ∈ Finset.range (2 * n - 1),
          (weavingAlexanderCoeff n k : ℚ[X]) * Polynomial.X ^ k).coeff d := by
    simp [Polynomial.map_sum]
  have hmapR :
      (Polynomial.map (Int.castRingHom ℚ)
        (∑ k ∈ Finset.range (2 * n + 2),
          (foldedLucasWhitneyCoeff n k : ℤ[X]) * Polynomial.X ^ k)).coeff d =
      (∑ k ∈ Finset.range (2 * n + 2),
        (foldedLucasWhitneyCoeff n k : ℚ[X]) * Polynomial.X ^ k).coeff d := by
    simp [Polynomial.map_sum]
  rw [← hmapL, ← hmapR, Polynomial.coeff_map, Polynomial.coeff_map] at hdQ
  exact Int.cast_injective hdQ

/-! ### 2. Three-Step Alternating Formula and Palindromic Symmetry -/

/-- Three-step recurrence relating $\alpha_{n,k}$ and $c^*_{n,k}$ for all $n \ge 1$ and
$k \in \mathbb{N}$:
$$\alpha_{n,k} + \alpha_{n,k-3} = c^*_{n,k}$$
(with $\alpha_{n,m} = 0$ for $m < 0$). -/
theorem weavingAlexanderCoeff_add_prev_three {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    weavingAlexanderCoeff n k + (if k < 3 then 0 else weavingAlexanderCoeff n (k - 3)) =
      foldedLucasWhitneyCoeff n k := by
  have hpoly := congrArg (fun p : ℤ[X] ↦ p.coeff k)
    (one_add_X_cube_mul_alexanderPoly_eq_foldedPoly hn)
  have hlhs :
      ((1 + Polynomial.X ^ 3) *
        ∑ j ∈ Finset.range (2 * n - 1),
          (weavingAlexanderCoeff n j : ℤ[X]) * Polynomial.X ^ j).coeff k =
      weavingAlexanderCoeff n k + (if k < 3 then 0 else weavingAlexanderCoeff n (k - 3)) := by
    rw [add_mul, one_mul, Polynomial.coeff_add]
    simp only [sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    have h1 :
        (if k < 2 * n - 1 then (weavingAlexanderCoeff n k : ℤ) else 0) =
          weavingAlexanderCoeff n k := by
      split_ifs with hlt
      · rfl
      · exact (weavingAlexanderCoeff_eq_zero_of_gt (by omega)).symm
    simp only [Int.cast_id]
    rw [h1]
    congr 1
    by_cases hk3 : k < 3
    · rw [ite_eq_left hk3]
      rw [mul_comm (Polynomial.X ^ 3 : ℤ[X]) _, Polynomial.coeff_mul_X_pow']
      simp [hk3]
    · rw [ite_eq_right hk3]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ k)
      have hm_sub : m + 3 - 3 = m := by omega
      rw [hm_sub, mul_comm (Polynomial.X ^ 3 : ℤ[X]) _, Polynomial.coeff_mul_X_pow']
      simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel,
        sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hlt
      · rfl
      · exact (weavingAlexanderCoeff_eq_zero_of_gt (by omega)).symm
  have hrhs :
      (∑ j ∈ Finset.range (2 * n + 2),
        (foldedLucasWhitneyCoeff n j : ℤ[X]) * Polynomial.X ^ j).coeff k =
      foldedLucasWhitneyCoeff n k := by
    simp only [sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hlt
    · rfl
    · exact (foldedLucasWhitneyCoeff_eq_zero_of_gt (by omega)).symm
  rw [hlhs, hrhs] at hpoly
  exact hpoly

/-- **Alternating three-step sum (Section 4)**: for all $n \ge 1$ and $k \in \mathbb{N}$,
$$\alpha_{n,k} = \sum_{i=0}^{\lfloor k/3 \rfloor} (-1)^i c^*_{n, k - 3i}.$$ -/
theorem weavingAlexanderCoeff_eq_alt_sum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    weavingAlexanderCoeff n k =
      ∑ i ∈ Finset.range (k / 3 + 1), (-1 : ℤ) ^ i * foldedLucasWhitneyCoeff n (k - 3 * i) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hstep := weavingAlexanderCoeff_add_prev_three hn k
    by_cases hk3 : k < 3
    · have hkdiv : k / 3 = 0 := Nat.div_eq_of_lt hk3
      rw [ite_eq_left hk3, add_zero] at hstep
      rw [hkdiv, Finset.sum_range_one]
      simpa using hstep
    · rw [ite_eq_right hk3] at hstep
      have hk_ge : 3 ≤ k := by omega
      have hdiv : k / 3 = (k - 3) / 3 + 1 := by omega
      have hih := ih (k - 3) (by omega)
      have ha : weavingAlexanderCoeff n k =
          foldedLucasWhitneyCoeff n k - weavingAlexanderCoeff n (k - 3) := by linarith
      rw [ha, hdiv, Finset.sum_range_succ', hih]
      have hcongr :
          (∑ x ∈ Finset.range ((k - 3) / 3 + 1),
            (-1 : ℤ) ^ (x + 1) * foldedLucasWhitneyCoeff n (k - 3 * (x + 1))) =
          -(∑ x ∈ Finset.range ((k - 3) / 3 + 1),
            (-1 : ℤ) ^ x * foldedLucasWhitneyCoeff n (k - 3 - 3 * x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsub : k - 3 * (x + 1) = k - 3 - 3 * x := by omega
        rw [hsub, pow_succ', neg_one_mul, neg_mul]
      rw [hcongr]
      simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul]
      ring

/-- **Palindromic symmetry of $\alpha_{n,k}$**: for all $n \ge 1$ and $k \le 2n - 2$,
$$\alpha_{n, 2n - 2 - k} = \alpha_{n,k}.$$ -/
theorem weavingAlexanderCoeff_symm {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ 2 * n - 2) :
    weavingAlexanderCoeff n (2 * n - 2 - k) = weavingAlexanderCoeff n k := by
  let A : ℤ[X] :=
    ∑ j ∈ Finset.range (2 * n - 1), (weavingAlexanderCoeff n j : ℤ[X]) * Polynomial.X ^ j
  let Arev : ℤ[X] :=
    ∑ j ∈ Finset.range (2 * n - 1),
      (weavingAlexanderCoeff n (2 * n - 2 - j) : ℤ[X]) * Polynomial.X ^ j
  let F : ℤ[X] :=
    ∑ j ∈ Finset.range (2 * n + 2), (foldedLucasWhitneyCoeff n j : ℤ[X]) * Polynomial.X ^ j
  have hrev_prod : (1 + Polynomial.X ^ 3) * Arev = F := by
    ext d
    have hcoeff_Arev (m : ℕ) :
        Arev.coeff m =
        if m < 2 * n - 1 then weavingAlexanderCoeff n (2 * n - 2 - m) else 0 := by
      simp only [Arev, sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> rfl
    have h2 :
        (Polynomial.X ^ 3 * Arev).coeff d =
        if d < 3 then 0 else
          if d - 3 < 2 * n - 1 then weavingAlexanderCoeff n (2 * n - 2 - (d - 3)) else 0 := by
      by_cases hd3 : d < 3
      · rw [ite_eq_left hd3, mul_comm (Polynomial.X ^ 3 : ℤ[X]) _,
          Polynomial.coeff_mul_X_pow']
        simp [hd3]
      · rw [ite_eq_right hd3]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ d)
        rw [mul_comm (Polynomial.X ^ 3 : ℤ[X]) _, Polynomial.coeff_mul_X_pow']
        simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
        exact hcoeff_Arev m
    have h3 :
        F.coeff d =
        if d < 2 * n + 2 then foldedLucasWhitneyCoeff n d else 0 := by
      simp only [F, sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs <;> rfl
    rw [add_mul, one_mul, Polynomial.coeff_add, hcoeff_Arev d, h2, h3]
    by_cases hd : d < 2 * n + 2
    · rw [ite_eq_left hd, ← foldedLucasWhitneyCoeff_symm (n := n) (k := d) (by omega)]
      have hrec := weavingAlexanderCoeff_add_prev_three hn (2 * n + 1 - d)
      by_cases hd3 : d < 3
      · rw [ite_eq_left hd3, add_zero]
        by_cases hlt2 : 2 * n + 1 - d < 3
        · have hlt1 : ¬ d < 2 * n - 1 := by omega
          rw [ite_eq_right hlt1]
          rw [ite_eq_left hlt2, add_zero,
            weavingAlexanderCoeff_eq_zero_of_gt (by omega : 2 * n - 2 < 2 * n + 1 - d)] at hrec
          exact hrec
        · have hlt1 : d < 2 * n - 1 := by omega
          have hsub : 2 * n + 1 - d - 3 = 2 * n - 2 - d := by omega
          have hgt : 2 * n - 2 < 2 * n + 1 - d := by omega
          rw [ite_eq_left hlt1]
          rw [ite_eq_right hlt2, hsub, weavingAlexanderCoeff_eq_zero_of_gt hgt, zero_add] at hrec
          exact hrec
      · rw [ite_eq_right hd3]
        by_cases hlt1 : d < 2 * n - 1
        · have hlt2 : ¬ 2 * n + 1 - d < 3 := by omega
          have hlt3 : d - 3 < 2 * n - 1 := by omega
          have hsub1 : 2 * n - 2 - (d - 3) = 2 * n + 1 - d := by omega
          have hsub2 : 2 * n + 1 - d - 3 = 2 * n - 2 - d := by omega
          rw [ite_eq_left hlt1, ite_eq_left hlt3, hsub1, add_comm]
          rw [ite_eq_right hlt2, hsub2] at hrec
          exact hrec
        · have hlt3 : d - 3 < 2 * n - 1 := by omega
          have hlt2 : 2 * n + 1 - d < 3 := by omega
          have hsub1 : 2 * n - 2 - (d - 3) = 2 * n + 1 - d := by omega
          rw [ite_eq_right hlt1, ite_eq_left hlt3, zero_add, hsub1]
          rw [ite_eq_left hlt2, add_zero] at hrec
          exact hrec
    · rw [ite_eq_right hd]
      have hd_ge : 2 * n + 2 ≤ d := by omega
      have hlt1 : ¬ d < 2 * n - 1 := by omega
      have hd3 : ¬ d < 3 := by omega
      have hlt3 : ¬ d - 3 < 2 * n - 1 := by omega
      simp [hlt1, hd3, hlt3]
  have hprod_eq : (1 + Polynomial.X ^ 3) * Arev = (1 + Polynomial.X ^ 3) * A := by
    rw [hrev_prod]
    exact (one_add_X_cube_mul_alexanderPoly_eq_foldedPoly hn).symm
  have hne : (1 + Polynomial.X ^ 3 : ℤ[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    simp at hcoeff
  have hpoly_eq : Arev = A := mul_left_cancel₀ hne hprod_eq
  have hcoeff_eq := congrArg (fun p : ℤ[X] ↦ p.coeff k) hpoly_eq
  simp only [Arev, A, sum_poly_coeff, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at hcoeff_eq
  have hlt : k < 2 * n - 1 := by omega
  simpa [hlt] using hcoeff_eq

/-! ### 3. Lemma 4.1 and Exact Telescoping Expansion -/

/-- Recurrence relation satisfied by the folded sequence $c^*_{n,k}$ for $n \ge 3$ and
$0 \le k \le n - 1$, mirroring Lemma 4.1. -/
lemma foldedLucasWhitneyCoeff_recurrence {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n - 1) :
    foldedLucasWhitneyCoeff n k =
      if k = 0 then 1
      else if k = 1 then
        foldedLucasWhitneyCoeff (n - 1) 1 + foldedLucasWhitneyCoeff (n - 1) 0
      else
        foldedLucasWhitneyCoeff (n - 1) k + foldedLucasWhitneyCoeff (n - 1) (k - 1) +
          foldedLucasWhitneyCoeff (n - 1) (k - 2) - foldedLucasWhitneyCoeff (n - 2) (k - 2) +
          (if k = n - 1 then 2 else 0) := by
  by_cases hk0 : k = 0
  · subst k
    simp [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n)]
  · by_cases hk1 : k = 1
    · subst k
      have h1 : 1 < n := by omega
      have h2 : 1 < n - 1 := by omega
      rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl,
        foldedLucasWhitneyCoeff_of_lt (by omega) h1,
        foldedLucasWhitneyCoeff_of_lt (by omega) h2,
        foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n - 1)]
      simp only [Nat.sub_self]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show m + 3 - 1 = m + 1 + 1 by omega, show m + 3 = m + 2 + 1 by omega,
        lucasWhitneyNumber_one_right (m + 2), lucasWhitneyNumber_one_right (m + 1),
        lucasWhitneyNumber_zero_right (m + 2), lucasWhitneyNumber_zero_right (m + 1)]
      push_cast
      ring
    · rw [ite_eq_right hk0, ite_eq_right hk1]
      have hk2 : 2 ≤ k := by omega
      have hrec_c (j : ℕ) (hj : 2 ≤ j) :
          (lucasWhitneyNumber n j : ℤ) =
            (lucasWhitneyNumber (n - 1) j : ℤ) + (lucasWhitneyNumber (n - 1) (j - 1) : ℤ) +
              (lucasWhitneyNumber (n - 1) (j - 2) : ℤ) -
              (lucasWhitneyNumber (n - 2) (j - 2) : ℤ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
        rw [show m + 3 = (m + 1) + 2 by omega, show m + 3 - 1 = m + 1 + 1 by omega,
          show m + 3 - 2 = m + 1 by omega,
          show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
        have h := lucasWhitneyNumber_add_two_add_two (m + 1) r
        zify at h
        linarith
      by_cases htop : k = n - 1
      · subst k
        rw [ite_eq_left rfl,
          foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : n - 1 < n),
          foldedLucasWhitneyCoeff_self (by omega : 1 ≤ n - 1),
          foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : n - 1 - 1 < n - 1)]
        by_cases hn3 : n = 3
        · subst n
          simp only [Nat.reduceSubDiff, foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ 2),
            foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ 1)]
          have hc1 := hrec_c 2 (by omega)
          simp only [Nat.reduceSubDiff] at hc1
          have h10 : lucasWhitneyNumber 1 0 = 1 := lucasWhitneyNumber_zero_right 0
          have h20 : lucasWhitneyNumber 2 0 = 1 := lucasWhitneyNumber_zero_right 1
          have h30 : lucasWhitneyNumber 3 0 = 1 := lucasWhitneyNumber_zero_right 2
          have h11 : lucasWhitneyNumber 1 1 = 1 := lucasWhitneyNumber_one_right 0
          have h21 : lucasWhitneyNumber 2 1 = 2 := lucasWhitneyNumber_one_right 1
          have h31 : lucasWhitneyNumber 3 1 = 3 := lucasWhitneyNumber_one_right 2
          have h22 : lucasWhitneyNumber 2 2 = 1 := by
            have h := lucasWhitneyNumber_add_two_add_two 0 0
            simp only [zero_add] at h
            have h00 : lucasWhitneyNumber 0 0 = 2 := lucasWhitneyNumber_zero_left 0
            have h12 : lucasWhitneyNumber 1 2 = 1 := by
              have hs := lucasWhitneyNumber_symm (n := 1) (k := 0) (by omega)
              simpa [h10] using hs
            omega
          zify [h10, h20, h30, h11, h21, h31, h22] at hc1 ⊢
          linarith
        · have hn4 : 4 ≤ n := by omega
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn4
          rw [foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : m + 4 - 1 - 2 < m + 4 - 1),
            foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : m + 4 - 1 - 2 < m + 4 - 2)]
          have hc1 := hrec_c (m + 4 - 1) hk2
          have hc2 := hrec_c (m + 4 - 1 - 1) (by omega : 2 ≤ m + 4 - 1 - 1)
          simp only [Nat.reduceSubDiff] at hc1 hc2 ⊢
          linarith
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn4
        have hm1 : m + 4 - 1 = m + 3 := by omega
        have hm2 : m + 4 - 2 = m + 2 := by omega
        have hk_le : k ≤ m + 2 := by omega
        rw [ite_eq_right htop, hm1, hm2,
          foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : k < m + 4),
          foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : k < m + 3),
          foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : k - 1 < m + 3)]
        have hc1 := hrec_c k hk2
        rw [hm1, hm2] at hc1
        by_cases hk_eq2 : k = 2
        · subst k
          simp only [Nat.reduceSubDiff, foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ m + 3),
            foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ m + 2)]
          have hz1 : lucasWhitneyNumber (m + 3) 0 = 1 := by
            rw [show m + 3 = m + 2 + 1 by omega]
            exact lucasWhitneyNumber_zero_right (m + 2)
          have hz2 : lucasWhitneyNumber (m + 2) 0 = 1 := by
            rw [show m + 2 = m + 1 + 1 by omega]
            exact lucasWhitneyNumber_zero_right (m + 1)
          have h1_rec :
              (lucasWhitneyNumber (m + 4) 1 : ℤ) =
                (lucasWhitneyNumber (m + 3) 1 : ℤ) + (lucasWhitneyNumber (m + 3) 0 : ℤ) := by
            rw [show m + 3 = m + 2 + 1 by omega, show m + 4 = m + 3 + 1 by omega,
              lucasWhitneyNumber_one_right (m + 3), lucasWhitneyNumber_one_right (m + 2),
              lucasWhitneyNumber_zero_right (m + 2)]
            push_cast
            ring
          simp only [Nat.reduceSubDiff] at hc1 ⊢
          linarith
        · have hk3 : 3 ≤ k := by omega
          rw [foldedLucasWhitneyCoeff_of_lt (by omega : 0 < k - 2) (by omega : k - 2 < m + 3),
            foldedLucasWhitneyCoeff_of_lt (by omega : 0 < k - 2) (by omega : k - 2 < m + 2)]
          have hc2 := hrec_c (k - 1) (by omega : 2 ≤ k - 1)
          have hsub : k - 1 - 1 = k - 2 := by omega
          have hsub2 : k - 1 - 2 = k - 3 := by omega
          have hsub3 : k - 2 - 1 = k - 3 := by omega
          rw [hm1, hm2, hsub, hsub2] at hc2
          rw [hsub, hsub3]
          linarith

/-- **Lemma 4.1**: for every $n \ge 3$ and $0 \le k \le n - 1$, the Alexander
coefficients $\alpha_{n,k}$ satisfy
$$\begin{aligned}
  \alpha_{n,0} &= 1, \\
  \alpha_{n,1} &= \alpha_{n-1,1} + \alpha_{n-1,0}, \\
  \alpha_{n,k} &= \alpha_{n-1,k} + \alpha_{n-1,k-1} + \alpha_{n-1,k-2} - \alpha_{n-2,k-2}
    \qquad (1 < k < n - 1), \\
  \alpha_{n,n-1} &= \alpha_{n-1,n-1} + \alpha_{n-1,n-2} + \alpha_{n-1,n-3} - \alpha_{n-2,n-3} + 2.
\end{aligned}$$ -/
theorem weavingAlexanderCoeff_recurrence {n k : ℕ} (hn : 3 ≤ n) (hkn : k ≤ n - 1) :
    weavingAlexanderCoeff n k =
      if k = 0 then 1
      else if k = 1 then
        weavingAlexanderCoeff (n - 1) 1 + weavingAlexanderCoeff (n - 1) 0
      else
        weavingAlexanderCoeff (n - 1) k + weavingAlexanderCoeff (n - 1) (k - 1) +
          weavingAlexanderCoeff (n - 1) (k - 2) - weavingAlexanderCoeff (n - 2) (k - 2) +
          (if k = n - 1 then 2 else 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ha_self := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n) k
    have ha_n1_k := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 1) k
    have hc := foldedLucasWhitneyCoeff_recurrence hn hkn
    by_cases hk0 : k = 0
    · subst k
      simp only [Nat.reduceLT, ↓reduceIte, add_zero] at ha_self
      rw [ite_eq_left rfl, ha_self, foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n)]
    · by_cases hk1 : k = 1
      · subst k
        simp only [Nat.reduceLT, ↓reduceIte, add_zero] at ha_self ha_n1_k
        have ha_n1_0 := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 1) 0
        simp only [Nat.reduceLT, ↓reduceIte, add_zero] at ha_n1_0
        rw [ite_eq_right hk0, ite_eq_left rfl, ha_self, ha_n1_k, ha_n1_0]
        simpa [hk0] using hc
      · rw [ite_eq_right hk0, ite_eq_right hk1]
        rw [ite_eq_right hk0, ite_eq_right hk1] at hc
        have ha_n1_k1 := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 1) (k - 1)
        have ha_n1_k2 := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 1) (k - 2)
        have ha_n2_k2 := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 2) (k - 2)
        by_cases hk3 : k < 3
        · have hk2 : k = 2 := by omega
          subst k
          norm_num at ha_self ha_n1_k ha_n1_k1 ha_n1_k2 ha_n2_k2
          rw [ha_self, ha_n1_k, ha_n1_k1, ha_n1_k2, ha_n2_k2]
          exact hc
        · rw [ite_eq_right hk3] at ha_self ha_n1_k
          by_cases hk4 : k = 3
          · subst k
            simp only [Nat.reduceSubDiff, Nat.reduceLT, ↓reduceIte, add_zero]
              at ha_n1_k1 ha_n1_k2 ha_n2_k2
            have ha_0 : weavingAlexanderCoeff n 0 = 1 := by
              have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n) 0
              simpa [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n)] using h
            have ha_n1_0 : weavingAlexanderCoeff (n - 1) 0 = 1 := by
              have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 1) 0
              simpa [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n - 1)] using h
            linarith
          · by_cases hk5 : k = 4
            · subst k
              simp only [Nat.reduceSubDiff, Nat.reduceLT, ↓reduceIte, add_zero]
                at ha_n1_k2 ha_n2_k2
              rw [ite_eq_right (by omega : ¬ 3 < 3)] at ha_n1_k1
              simp only [Nat.reduceSubDiff] at ha_n1_k1
              have hih := ih 1 (by omega) (by omega)
              simp only [one_ne_zero, ↓reduceIte] at hih
              linarith
            · have hk_ge5 : 5 ≤ k := by omega
              rw [ite_eq_right (by omega : ¬ k - 1 < 3)] at ha_n1_k1
              rw [ite_eq_right (by omega : ¬ k - 2 < 3)] at ha_n1_k2 ha_n2_k2
              have hih := ih (k - 3) (by omega) (by omega)
              have hne0 : k - 3 ≠ 0 := by omega
              have hne1 : k - 3 ≠ 1 := by omega
              have hne_top : k - 3 ≠ n - 1 := by omega
              rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hne_top,
                add_zero] at hih
              have hs1 : k - 1 - 3 = k - 3 - 1 := by omega
              have hs2 : k - 2 - 3 = k - 3 - 2 := by omega
              rw [hs1] at ha_n1_k1
              rw [hs2] at ha_n1_k2 ha_n2_k2
              linarith

/-- **Exact telescoping expansion (Section 4)**: for every $n \ge 3$ and $2 < k \le n - 1$,
$$\alpha_{n,k} = \alpha_{n-1,k} + \sum_{i=1}^{\lfloor k/2 \rfloor} \alpha_{n-i, k - 2i + 1}
  + (k \bmod 2) + (\text{if } k = n - 1 \text{ then } 2 \text{ else } 0).$$ -/
theorem weavingAlexanderCoeff_telescoping {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 < k) (hkn : k ≤ n - 1) :
    weavingAlexanderCoeff n k =
      weavingAlexanderCoeff (n - 1) k +
        (∑ i ∈ Finset.Icc 1 (k / 2), weavingAlexanderCoeff (n - i) (k - 2 * i + 1)) +
        (k % 2 : ℤ) + (if k = n - 1 then 2 else 0) := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    have hrec := weavingAlexanderCoeff_recurrence hn hkn
    rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1)] at hrec
    by_cases hk3 : k = 3
    · subst k
      have hdiv : (3 : ℕ) / 2 = 1 := rfl
      have h1 : weavingAlexanderCoeff (n - 1) 1 =
          weavingAlexanderCoeff (n - 2) 1 + weavingAlexanderCoeff (n - 2) 0 := by
        by_cases hn3 : n = 3
        · omega
        · have h :=
            weavingAlexanderCoeff_recurrence (by omega : 3 ≤ n - 1) (by omega : 1 ≤ n - 1 - 1)
          have hsub1 : n - 1 - 1 = n - 2 := by omega
          rw [hsub1] at h
          simpa using h
      have h0 : weavingAlexanderCoeff (n - 2) 0 = 1 := by
        have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 2) 0
        simpa [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n - 2)] using h
      rw [hdiv, Finset.Icc_self, Finset.sum_singleton]
      norm_num
      linarith
    · by_cases hk4 : k = 4
      · subst k
        have hdiv : (4 : ℕ) / 2 = 2 := rfl
        have h2 : weavingAlexanderCoeff (n - 1) 2 =
            weavingAlexanderCoeff (n - 2) 2 + weavingAlexanderCoeff (n - 2) 1 +
              weavingAlexanderCoeff (n - 2) 0 - weavingAlexanderCoeff (n - 3) 0 := by
          have h :=
            weavingAlexanderCoeff_recurrence (by omega : 3 ≤ n - 1) (by omega : 2 ≤ n - 1 - 1)
          have hsub1 : n - 1 - 1 = n - 2 := by omega
          have hsub2 : n - 1 - 2 = n - 3 := by omega
          rw [hsub1, hsub2] at h
          have hne_top : (2 : ℕ) ≠ n - 2 := by omega
          simpa [hne_top] using h
        have hz1 : weavingAlexanderCoeff (n - 2) 0 = 1 := by
          have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 2) 0
          simpa [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n - 2)] using h
        have hz2 : weavingAlexanderCoeff (n - 3) 0 = 1 := by
          have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ n - 3) 0
          simpa [foldedLucasWhitneyCoeff_zero_right (by omega : 1 ≤ n - 3)] using h
        rw [hdiv, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self,
          Finset.sum_singleton]
        norm_num
        linarith
      · have hk5 : 5 ≤ k := by omega
        have hih := ih (k - 2) (by omega) (by omega : 3 ≤ n - 1) (by omega : 2 < k - 2)
          (by omega : k - 2 ≤ n - 1 - 1)
        have hne_top : k - 2 ≠ n - 1 - 1 := by omega
        rw [ite_eq_right hne_top, add_zero, show n - 1 - 1 = n - 2 by omega] at hih
        have hmod : ((k : ℤ) % 2) = (((k - 2 : ℕ) : ℤ) % 2) := by omega
        have hsum_split :
            (∑ i ∈ Finset.Icc 1 (k / 2), weavingAlexanderCoeff (n - i) (k - 2 * i + 1)) =
            weavingAlexanderCoeff (n - 1) (k - 1) +
              ∑ j ∈ Finset.Icc 1 ((k - 2) / 2),
                weavingAlexanderCoeff (n - 1 - j) (k - 2 - 2 * j + 1) := by
          have hIcc1 : Finset.Icc 1 (k / 2) = Finset.Ico 1 (k / 2 + 1) := rfl
          have hIcc2 : Finset.Icc 1 ((k - 2) / 2) = Finset.Ico 1 ((k - 2) / 2 + 1) := rfl
          rw [hIcc1, hIcc2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
          have hlen1 : k / 2 + 1 - 1 = (k - 2) / 2 + 1 := by omega
          have hlen2 : (k - 2) / 2 + 1 - 1 = (k - 2) / 2 := by omega
          rw [hlen1, hlen2, Finset.sum_range_succ', add_comm]
          congr 1
          · simp only [add_zero, Nat.mul_one]
            congr 1
            omega
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hn_eq : n - (1 + (j + 1)) = n - 1 - (1 + j) := by omega
            have hk_eq : k - 2 * (1 + (j + 1)) + 1 = k - 2 - 2 * (1 + j) + 1 := by omega
            rw [hn_eq, hk_eq]
        rw [hsum_split, hmod]
        linarith

/-! ### 4. Theorem 1.2(2) -/

/-- Strict monotonicity of $\alpha_{n,k}$ on the left half $0 \le j < k \le n - 1$ for every
$n \ge 2$. -/
theorem weavingAlexanderCoeff_strictMono_half {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hjk : j < k) (hkn : k ≤ n - 1) :
    weavingAlexanderCoeff n j < weavingAlexanderCoeff n k := by
  suffices hstep : ∀ m : ℕ, 2 ≤ m → ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 →
      weavingAlexanderCoeff m (i - 1) < weavingAlexanderCoeff m i by
    obtain ⟨d, hk_eq⟩ := Nat.exists_eq_add_of_le' hjk
    subst hk_eq
    rw [Nat.succ_eq_add_one] at hkn ⊢
    induction d with
    | zero =>
      have hkn0 : j + 1 ≤ n - 1 := by simpa using hkn
      simpa using hstep n hn (j + 1) (by omega) hkn0
    | succ d ih =>
      have h2 := hstep n hn (d + 1 + (j + 1)) (by omega) hkn
      have hsub : d + 1 + (j + 1) - 1 = d + (j + 1) := by omega
      rw [hsub] at h2
      have hih := ih (by omega) (by omega)
      exact lt_trans hih h2
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi1 him
    have ha0 (r : ℕ) (hr : 1 ≤ r) : weavingAlexanderCoeff r 0 = 1 := by
      have h := weavingAlexanderCoeff_add_prev_three hr 0
      simpa [foldedLucasWhitneyCoeff_zero_right hr] using h
    by_cases hm2 : m = 2
    · subst m
      have hi_eq : i = 1 := by omega
      subst i
      have ha21 : weavingAlexanderCoeff 2 1 = 3 := by
        have h := weavingAlexanderCoeff_add_prev_three (by omega : 1 ≤ 2) 1
        have hf : foldedLucasWhitneyCoeff 2 1 = 3 := by
          rw [foldedLucasWhitneyCoeff_of_lt (by omega) (by omega : 1 < 2),
            lucasWhitneyNumber_one_right 1, lucasWhitneyNumber_zero_right 1]
          norm_num
        simpa [hf] using h
      rw [ha0 2 (by omega), ha21]
      norm_num
    · have hm3 : 3 ≤ m := by omega
      by_cases hi_eq1 : i = 1
      · subst i
        have hrec := weavingAlexanderCoeff_recurrence hm3 (by omega : 1 ≤ m - 1)
        simp only [one_ne_zero, ↓reduceIte] at hrec
        have hprev := ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) 1 (by omega)
          (by omega : 1 ≤ m - 1 - 1)
        have h0_prev := ha0 (m - 1) (by omega)
        rw [ha0 m (by omega), hrec]
        linarith
      · by_cases hi_eq2 : i = 2
        · subst i
          by_cases hm3' : m = 3
          · subst m
            have hrec2 := weavingAlexanderCoeff_recurrence (by omega : 3 ≤ 3) (by omega : 2 ≤ 2)
            have hrec1 := weavingAlexanderCoeff_recurrence (by omega : 3 ≤ 3) (by omega : 1 ≤ 2)
            have ha22 : weavingAlexanderCoeff 2 2 = 1 := by
              have h := weavingAlexanderCoeff_symm (by omega : 1 ≤ 2) (by omega : 0 ≤ 2)
              simpa [ha0 2 (by omega)] using h
            have ha10 := ha0 1 (by omega)
            have ha20 := ha0 2 (by omega)
            norm_num at hrec2 hrec1
            linarith
          · have hrec2 := weavingAlexanderCoeff_recurrence hm3 (by omega : 2 ≤ m - 1)
            have hrec1 := weavingAlexanderCoeff_recurrence hm3 (by omega : 1 ≤ m - 1)
            have hne2 : (2 : ℕ) ≠ m - 1 := by omega
            rw [ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
              ite_eq_right hne2, add_zero] at hrec2
            rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left rfl] at hrec1
            simp only [Nat.reduceSubDiff] at hrec2 hrec1
            have hprev := ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) 2 (by omega)
              (by omega : 2 ≤ m - 1 - 1)
            have h1_gt : 1 < weavingAlexanderCoeff (m - 1) 1 := by
              rw [← ha0 (m - 1) (by omega)]
              exact ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) 1 (by omega)
                (by omega : 1 ≤ m - 1 - 1)
            rw [ha0 (m - 1) (by omega)] at hrec2 hrec1
            rw [ha0 (m - 2) (by omega)] at hrec2
            linarith
        · have hi3 : 3 ≤ i := by omega
          have htel_i := weavingAlexanderCoeff_telescoping hm3 (by omega : 2 < i) him
          have hterm_lt :
              ∀ j ∈ Finset.Icc 1 ((i - 1) / 2),
                weavingAlexanderCoeff (m - j) (i - 1 - 2 * j + 1) <
                  weavingAlexanderCoeff (m - j) (i - 2 * j + 1) := by
            intro j hj
            simp only [Finset.mem_Icc] at hj
            have hj1 : 1 ≤ j := hj.1
            have hj2 : 2 * j ≤ i - 1 := by omega
            have hjm : j < m := by omega
            have hmj_lt : m - j < m := by omega
            have hmj : 2 ≤ m - j := by omega
            have hidx_pos : 1 ≤ i - 2 * j + 1 := by omega
            have hidx_top : i - 2 * j + 1 ≤ m - j - 1 := by
              have hle : i ≤ m - 1 := him
              omega
            have hsub : i - 2 * j + 1 - 1 = i - 1 - 2 * j + 1 := by omega
            have h := ih (m - j) hmj_lt hmj (i - 2 * j + 1) hidx_pos hidx_top
            rwa [hsub] at h
          by_cases hi_eq3 : i = 3
          · subst i
            have hrec2 := weavingAlexanderCoeff_recurrence hm3 (by omega : 2 ≤ m - 1)
            have hne2 : (2 : ℕ) ≠ m - 1 := by omega
            rw [ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_right (by omega : (2 : ℕ) ≠ 1),
              ite_eq_right hne2, add_zero] at hrec2
            simp only [Nat.reduceSubDiff] at hrec2
            rw [ha0 (m - 1) (by omega), ha0 (m - 2) (by omega)] at hrec2
            have hdiv : (3 : ℕ) / 2 = 1 := rfl
            rw [hdiv, Finset.Icc_self, Finset.sum_singleton] at htel_i
            norm_num at htel_i
            have ht1 := hterm_lt 1 (by simp)
            norm_num at ht1
            have h1_lt_2 : weavingAlexanderCoeff (m - 1) 1 < weavingAlexanderCoeff (m - 1) 2 :=
              ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) 2 (by omega) (by omega : 2 ≤ m - 1 - 1)
            by_cases hm4 : m = 4
            · subst m
              have hsym33 : weavingAlexanderCoeff 3 3 = weavingAlexanderCoeff 3 1 := by
                have h := weavingAlexanderCoeff_symm (by omega : 1 ≤ 3) (k := 1) (by omega)
                simpa using h
              norm_num at hrec2 htel_i
              linarith
            · have h2_lt_3 : weavingAlexanderCoeff (m - 1) 2 < weavingAlexanderCoeff (m - 1) 3 :=
                ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) 3 (by omega) (by omega : 3 ≤ m - 1 - 1)
              have h0_lt_1 : weavingAlexanderCoeff (m - 2) 0 < weavingAlexanderCoeff (m - 2) 1 :=
                ih (m - 2) (by omega) (by omega : 2 ≤ m - 2) 1 (by omega)
                  (by omega : 1 ≤ m - 2 - 1)
              have htop_nonneg : (0 : ℤ) ≤ if (3 : ℕ) = m - 1 then 2 else 0 := by
                split_ifs <;> norm_num
              simp only [Nat.reduceSubDiff]
              linarith
          · have hi4 : 4 ≤ i := by omega
            have htel_prev :=
              weavingAlexanderCoeff_telescoping hm3 (by omega : 2 < i - 1)
                (by omega : i - 1 ≤ m - 1)
            have hne_prev : i - 1 ≠ m - 1 := by omega
            rw [ite_eq_right hne_prev, add_zero] at htel_prev
            rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
            · have hi_div : i / 2 = r := by omega
              have hip_div : (i - 1) / 2 = r - 1 := by omega
              have hi_mod : ((i : ℤ) % 2) = 0 := by omega
              have hip_mod : (((i - 1 : ℕ) : ℤ) % 2) = 1 := by omega
              rw [hi_div, hi_mod, add_zero] at htel_i
              rw [hip_div, hip_mod] at htel_prev
              have hr2 : 2 ≤ r := by omega
              rw [show r = (r - 1) + 1 by omega,
                Finset.sum_Icc_succ_top (by omega : 1 ≤ (r - 1) + 1),
                show r - 1 + 1 = r by omega] at htel_i
              have hsum_le :
                  (∑ j ∈ Finset.Icc 1 (r - 1), weavingAlexanderCoeff (m - j) (i - 1 - 2 * j + 1)) ≤
                    ∑ j ∈ Finset.Icc 1 (r - 1), weavingAlexanderCoeff (m - j) (i - 2 * j + 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                simp only [Finset.mem_Icc] at hj
                exact (hterm_lt j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)).le
              have hlast : 1 < weavingAlexanderCoeff (m - r) (i - 2 * r + 1) := by
                have hmr : 2 ≤ m - r := by omega
                have hidx : i - 2 * r + 1 = 1 := by omega
                rw [hidx, ← ha0 (m - r) (by omega)]
                exact ih (m - r) (by omega) hmr 1 (by omega) (by omega : 1 ≤ m - r - 1)
              by_cases htop : i = m - 1
              · rw [ite_eq_left htop] at htel_i
                have hsymm_top :
                    weavingAlexanderCoeff (m - 1) i = weavingAlexanderCoeff (m - 1) (i - 2) := by
                  have h :=
                    weavingAlexanderCoeff_symm (by omega : 1 ≤ m - 1) (k := i - 2) (by omega)
                  have hsub : 2 * (m - 1) - 2 - (i - 2) = i := by omega
                  rwa [hsub] at h
                have hsplit_i :
                    (∑ j ∈ Finset.Icc 1 (r - 1), weavingAlexanderCoeff (m - j) (i - 2 * j + 1)) =
                    weavingAlexanderCoeff (m - 1) (i - 1) +
                      ∑ j ∈ Finset.range (r - 2),
                        weavingAlexanderCoeff (m - (2 + j)) (i - 2 * (2 + j) + 1) := by
                  have hIcc : Finset.Icc 1 (r - 1) = Finset.Ico 1 r := by congr 1
                  rw [hIcc, Finset.sum_Ico_eq_sum_range, show r - 1 = (r - 2) + 1 by omega,
                    Finset.sum_range_succ', add_comm]
                  congr 1
                  · simp only [add_zero, Nat.mul_one]
                    congr 1; omega
                  · refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [show 1 + (j + 1) = 2 + j by omega]
                have hsplit_prev :
                    (∑ j ∈ Finset.Icc 1 (r - 1),
                      weavingAlexanderCoeff (m - j) (i - 1 - 2 * j + 1)) =
                    weavingAlexanderCoeff (m - 1) (i - 2) +
                      ∑ j ∈ Finset.range (r - 2),
                        weavingAlexanderCoeff (m - (2 + j)) (i - 1 - 2 * (2 + j) + 1) := by
                  have hIcc : Finset.Icc 1 (r - 1) = Finset.Ico 1 r := by congr 1
                  rw [hIcc, Finset.sum_Ico_eq_sum_range, show r - 1 = (r - 2) + 1 by omega,
                    Finset.sum_range_succ', add_comm]
                  congr 1
                  · simp only [add_zero, Nat.mul_one]
                    congr 1; omega
                  · refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [show 1 + (j + 1) = 2 + j by omega]
                have hrem_le :
                    (∑ j ∈ Finset.range (r - 2),
                      weavingAlexanderCoeff (m - (2 + j)) (i - 1 - 2 * (2 + j) + 1)) ≤
                    ∑ j ∈ Finset.range (r - 2),
                      weavingAlexanderCoeff (m - (2 + j)) (i - 2 * (2 + j) + 1) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hj_lt : j < r - 2 := Finset.mem_range.mp hj
                  exact (hterm_lt (2 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le
                rw [hsplit_i] at htel_i
                rw [hsplit_prev] at htel_prev
                linarith
              · rw [ite_eq_right htop, add_zero] at htel_i
                have hhead :
                    weavingAlexanderCoeff (m - 1) (i - 1) < weavingAlexanderCoeff (m - 1) i :=
                  ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) i (by omega)
                    (by omega : i ≤ m - 1 - 1)
                linarith
            · have hi_div : i / 2 = r := by omega
              have hip_div : (i - 1) / 2 = r := by omega
              have hi_mod : ((i : ℤ) % 2) = 1 := by omega
              have hip_mod : (((i - 1 : ℕ) : ℤ) % 2) = 0 := by omega
              rw [hi_div, hi_mod] at htel_i
              rw [hip_div, hip_mod, add_zero] at htel_prev
              have hsum_lt :
                  (∑ j ∈ Finset.Icc 1 r, weavingAlexanderCoeff (m - j) (i - 1 - 2 * j + 1)) <
                    ∑ j ∈ Finset.Icc 1 r, weavingAlexanderCoeff (m - j) (i - 2 * j + 1) := by
                refine Finset.sum_lt_sum (fun j hj ↦ (hterm_lt j (by rwa [hip_div])).le) ?_
                exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
                  hterm_lt 1 (by rw [hip_div]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
              by_cases htop : i = m - 1
              · rw [ite_eq_left htop] at htel_i
                have hr2 : 2 ≤ r := by omega
                have hsymm_top :
                    weavingAlexanderCoeff (m - 1) i = weavingAlexanderCoeff (m - 1) (i - 2) := by
                  have h :=
                    weavingAlexanderCoeff_symm (by omega : 1 ≤ m - 1) (k := i - 2) (by omega)
                  have hsub : 2 * (m - 1) - 2 - (i - 2) = i := by omega
                  rwa [hsub] at h
                have hsplit_i :
                    (∑ j ∈ Finset.Icc 1 r, weavingAlexanderCoeff (m - j) (i - 2 * j + 1)) =
                    weavingAlexanderCoeff (m - 1) (i - 1) +
                      ∑ j ∈ Finset.range (r - 1),
                        weavingAlexanderCoeff (m - (2 + j)) (i - 2 * (2 + j) + 1) := by
                  have hIcc : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := rfl
                  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right,
                    show r = (r - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
                  congr 1
                  · simp only [add_zero, Nat.mul_one]
                    congr 1; omega
                  · refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [show 1 + (j + 1) = 2 + j by omega]
                have hsplit_prev :
                    (∑ j ∈ Finset.Icc 1 r, weavingAlexanderCoeff (m - j) (i - 1 - 2 * j + 1)) =
                    weavingAlexanderCoeff (m - 1) (i - 2) +
                      ∑ j ∈ Finset.range (r - 1),
                        weavingAlexanderCoeff (m - (2 + j)) (i - 1 - 2 * (2 + j) + 1) := by
                  have hIcc : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := rfl
                  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right,
                    show r = (r - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
                  congr 1
                  · simp only [add_zero, Nat.mul_one]
                    congr 1; omega
                  · refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [show 1 + (j + 1) = 2 + j by omega]
                have hrem_le :
                    (∑ j ∈ Finset.range (r - 1),
                      weavingAlexanderCoeff (m - (2 + j)) (i - 1 - 2 * (2 + j) + 1)) ≤
                    ∑ j ∈ Finset.range (r - 1),
                      weavingAlexanderCoeff (m - (2 + j)) (i - 2 * (2 + j) + 1) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hj_lt : j < r - 1 := Finset.mem_range.mp hj
                  exact (hterm_lt (2 + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le
                rw [hsplit_i] at htel_i
                rw [hsplit_prev] at htel_prev
                linarith
              · rw [ite_eq_right htop, add_zero] at htel_i
                have hhead :
                    weavingAlexanderCoeff (m - 1) (i - 1) < weavingAlexanderCoeff (m - 1) i :=
                  ih (m - 1) (by omega) (by omega : 2 ≤ m - 1) i (by omega)
                    (by omega : i ≤ m - 1 - 1)
                linarith

/-- Positivity of $\alpha_{n,k}$ for all $n \ge 1$ and $0 \le k \le 2n - 2$. -/
theorem weavingAlexanderCoeff_pos {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ 2 * n - 2) :
    0 < weavingAlexanderCoeff n k := by
  have ha0 : weavingAlexanderCoeff n 0 = 1 := by
    have h := weavingAlexanderCoeff_add_prev_three hn 0
    simpa [foldedLucasWhitneyCoeff_zero_right hn] using h
  by_cases hn1 : n = 1
  · subst hn1
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  · have hn2 : 2 ≤ n := by omega
    by_cases hkn : k ≤ n - 1
    · by_cases hk0 : k = 0
      · subst hk0; omega
      · have hlt := weavingAlexanderCoeff_strictMono_half hn2 (by omega : 0 < k) hkn
        omega
    · rw [← weavingAlexanderCoeff_symm hn hk]
      have hsym : 2 * n - 2 - k ≤ n - 1 := by omega
      by_cases hk0 : 2 * n - 2 - k = 0
      · rw [hk0]; omega
      · have hlt := weavingAlexanderCoeff_strictMono_half hn2 (by omega : 0 < 2 * n - 2 - k) hsym
        omega

/-- Strict decrease of $\alpha_{n,k}$ on the right half $n - 1 \le j < k \le 2n - 2$ for every
$n \ge 2$. Together with `weavingAlexanderCoeff_strictMono_half`, this witnesses that the
trapezoidal plateau of $\Delta_{W(3,n)}(s)$ has length $r = 0$ centered at $n - 1$
(`Weavingknotsarxiv.tex`, line 555). -/
theorem weavingAlexanderCoeff_strictAnti_right_half {n : ℕ} (hn : 2 ≤ n) {j k : ℕ}
    (hj : n - 1 ≤ j) (hjk : j < k) (hk : k ≤ 2 * n - 2) :
    weavingAlexanderCoeff n k < weavingAlexanderCoeff n j := by
  have hn1 : 1 ≤ n := by omega
  rw [← weavingAlexanderCoeff_symm hn1 hk,
    ← weavingAlexanderCoeff_symm hn1 (by omega : j ≤ 2 * n - 2)]
  exact weavingAlexanderCoeff_strictMono_half hn (by omega) (by omega)

/-- **Theorem 1.2(2)**: for every $n \ge 1$, the Alexander polynomial
coefficients $(\alpha_{n,0}, \alpha_{n,1}, \dots, \alpha_{n,2n-2})$ of the weaving 3-braid link
$W(3,n)$ form a trapezoidal sequence (`IsTrapezoidalFin`) with plateau half-width $r = 0$. -/
theorem isTrapezoidalFin_weavingAlexanderCoeff {n : ℕ} (hn : 1 ≤ n) :
    IsTrapezoidalFin (fun k : Fin (2 * n - 1) ↦ weavingAlexanderCoeff n k) := by
  refine ⟨fun k ↦ weavingAlexanderCoeff_pos hn (by omega), 0, by omega, ?_, ?_, ?_⟩
  · intro i j hij hj
    exact weavingAlexanderCoeff_strictMono_half (by omega : 2 ≤ n) hij (by omega)
  · intro i j hi _ hj
    dsimp only
    have hij_eq : (i : ℕ) = (j : ℕ) := by omega
    rw [hij_eq]
  · intro i j hi hij
    dsimp only
    rw [← weavingAlexanderCoeff_symm hn (by omega : (i : ℕ) ≤ 2 * n - 2),
      ← weavingAlexanderCoeff_symm hn (by omega : (j : ℕ) ≤ 2 * n - 2)]
    exact weavingAlexanderCoeff_strictMono_half (by omega : 2 ≤ n) (by omega) (by omega)

/-- Corollary of Theorem 1.2(2): the Alexander polynomial coefficients of $W(3,n)$ are unimodal
(`IsUnimodalFin`) for every $n \ge 1$. -/
theorem isUnimodalFin_weavingAlexanderCoeff {n : ℕ} (hn : 1 ≤ n) :
    IsUnimodalFin (fun k : Fin (2 * n - 1) ↦ weavingAlexanderCoeff n k) :=
  (isTrapezoidalFin_weavingAlexanderCoeff hn).isUnimodalFin

end Papers.arxiv_2303_11398
