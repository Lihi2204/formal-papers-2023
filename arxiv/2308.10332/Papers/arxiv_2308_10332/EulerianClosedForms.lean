module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.GeneralizedEulerian
public import Papers.arxiv_2308_10332.Algebra

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Closed-Form Generalized Eulerian Formulas, Row Generating Series, and Word Combinatorics

Closed-form evaluations, row-polynomial generating series, and combinatorial interpretations of
three-parameter generalized Eulerian numbers $E_{n,k}(\alpha, \beta; r)$ from Robert S. Maier,
*Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers*
(`arXiv:2308.10332`), proved under standard Lean axioms:

* Equal-stride and opposite-stride factorial product formulas for $E_{n,k}(\beta, \beta; r)$ and
  $E_{n,k}(-\beta, \beta; r)$ over arbitrary commutative rings, together with operator-ordering
  specializations $E_{n,k}(-1, -2; 0)$ and $E_{n,k}(-1, -1; 1)$.
* Explicit factorial-binomial evaluations for $E_{n,k}(-1, 2; r)$ at $r = 0, 1, 2$ and for all
  $r = 2 - \zeta + 2p \in \mathbb{N}$ ($\zeta \in \{0, 1\}$, $p \in \mathbb{N}$).
* Formal power-series and convergent complex-analytic Worpitzky row-polynomial identities
  expressing $E_n(t) = (1 - t)^{n+1} \sum_{j=0}^\infty (\beta j + r)^{\underline{n},\alpha} t^j$
  for $\lVert t \rVert < 1$, with classical and $\alpha = 0$ specializations.
* Classical permutation-descent bridges for $E_{n,k}(0, 1; 1)$ and $E_{n,k}(0, 1; 0)$, MacMahon
  type-$B$ Eulerian and Stirling numbers $E_{n,k}(0, 2; 1)$ and $S_{n,k}(0, 2; 1)$ and their
  Worpitzky and binomial-transform relations, and the combinatorial interpretation of
  $E_{n,k}(-1, b; r) / n!$ ($0 \le r \le b$) via descents of words in $\{0, \dots, b - 1\}^n$
  prefixed by a hidden zeroth letter $s_0 = b - r$.
-/

public section

namespace Papers.arxiv_2308_10332

open Combinatorics Finset Polynomial
open scoped PowerSeries

/-! ### Equal-stride and opposite-stride closed-form evaluations -/

section StrideClosedForms

variable {R : Type*} [CommRing R]

private lemma degenerateDescFactorial_add_left_succ (β x : R) (k : ℕ) :
    degenerateDescFactorial β (x + β) (k + 1) = (x + β) * degenerateDescFactorial β x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, ih, degenerateDescFactorial_succ]; push_cast; ring

private lemma degenerateDescFactorial_neg_eq_reflect (β r : R) (m : ℕ) :
    degenerateDescFactorial (-β) (β - r) m =
      degenerateDescFactorial β (β * (m : R) - r) m := by
  rw [degenerateDescFactorial_def, degenerateDescFactorial_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
  have hsub : ((m - 1 - j : ℕ) : R) = (m : R) - 1 - (j : R) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ m), Nat.cast_add, Nat.cast_one]; ring
  rw [hsub]; ring

private lemma degenerateDescFactorial_sub_eq_risingStridedFactorial {n k : ℕ} (hk : k ≤ n)
    (β r : R) :
    degenerateDescFactorial β (β * (n : R) - (β - r)) (n - k) =
      risingStridedFactorial β (β * (k : R) + r) (n - k) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · obtain ⟨d, hnk⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
    have hn : (n : R) = (k : R) + (d : R) + 1 := by
      have : n = k + d + 1 := by omega
      simp [this, add_assoc]
    rw [hnk, degenerateDescFactorial_def, risingStridedFactorial_def, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.cast_sub hjd, hn]; ring

/-- Equal-stride closed form
$E_{n,k}(\beta, \beta; r) = \binom{n}{k} (r)^{\underline{n-k},\beta}
(\beta n - r)^{\underline{k},\beta}$ over any commutative ring. -/
theorem generalizedEulerian_same_stride (β r : R) (n k : ℕ) :
    generalizedEulerian β β r n k =
      (n.choose k : R) * degenerateDescFactorial β r (n - k) *
        degenerateDescFactorial β (β * (n : R) - r) k := by
  induction n generalizing k with
  | zero => cases k <;> simp [generalizedEulerian_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedEulerian_succ_zero, ih 0, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_zero,
        degenerateDescFactorial_zero, degenerateDescFactorial_succ]
      simp [mul_comm]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · have hlt' : n + 1 < k + 1 := Nat.succ_lt_succ hlt
        rw [generalizedEulerian_eq_zero_of_lt _ _ _ hlt', Nat.choose_eq_zero_of_lt hlt']; simp
      · rw [generalizedEulerian_self, Nat.choose_self, Nat.sub_self, degenerateDescFactorial_zero,
          Nat.cast_one, one_mul, one_mul, degenerateDescFactorial_neg_eq_reflect]
      · have hkn1 : k + 1 ≤ n := hgt
        have habs : (n.choose (k + 1) : R) * ((k : R) + 1) =
            (n.choose k : R) * ((n : R) - (k : R)) := by
          have hcast := congrArg (Nat.cast (R := R)) (Nat.choose_succ_right_eq n k)
          push_cast at hcast; rw [Nat.cast_sub (Nat.le_of_lt hgt)] at hcast; exact hcast
        rw [generalizedEulerian_succ_succ, ih (k + 1), ih k, Nat.add_sub_add_right,
          Nat.choose_succ_succ, show n.choose k.succ = n.choose (k + 1) from rfl, Nat.cast_add]
        have hr_step : (-(n : R) * β + ((k : R) + 1) * β + r) *
            degenerateDescFactorial β r (n - (k + 1)) = degenerateDescFactorial β r (n - k) := by
          conv_rhs => rw [show n - k = (n - (k + 1)) + 1 by omega, degenerateDescFactorial_succ]
          rw [Nat.cast_sub hkn1]; push_cast; ring
        have hk_step : degenerateDescFactorial β (β * ((n + 1 : ℕ) : R) - r) (k + 1) =
            (β * ((n + 1 : ℕ) : R) - r) * degenerateDescFactorial β (β * (n : R) - r) k := by
          have harg : β * ((n + 1 : ℕ) : R) - r = (β * (n : R) - r) + β := by push_cast; ring
          rw [harg, degenerateDescFactorial_add_left_succ]
        rw [hk_step, degenerateDescFactorial_succ β (β * (n : R) - r) k]; push_cast
        have h1 : (-(n : R) * β + ((k : R) + 1) * β + r) *
            ((n.choose (k + 1) : R) * degenerateDescFactorial β r (n - (k + 1)) *
              (degenerateDescFactorial β (β * (n : R) - r) k *
                (β * (n : R) - r - (k : R) * β))) =
            (n.choose (k + 1) : R) * (β * (n : R) - r - (k : R) * β) *
              (degenerateDescFactorial β r (n - k) *
                degenerateDescFactorial β (β * (n : R) - r) k) := by rw [← hr_step]; ring
        rw [h1]
        linear_combination
          -β * degenerateDescFactorial β r (n - k) *
            degenerateDescFactorial β (β * (n : R) - r) k * habs

/-- Opposite-stride closed form
$E_{n,k}(-\beta, \beta; r) = \binom{n}{k} (\beta k + r)^{\overline{n-k},\beta}
(\beta - r)^{\underline{k},\beta}$ over any commutative ring. -/
theorem generalizedEulerian_neg_stride (β r : R) (n k : ℕ) :
    generalizedEulerian (-β) β r n k =
      (n.choose k : R) * risingStridedFactorial β (β * (k : R) + r) (n - k) *
        degenerateDescFactorial β (β - r) k := by
  rcases le_or_gt k n with hk | hlt
  · have href := generalizedEulerian_sub hk β β (β - r)
    rw [sub_sub_cancel] at href
    rw [← href, generalizedEulerian_same_stride, Nat.choose_symm hk, Nat.sub_sub_self hk,
      degenerateDescFactorial_sub_eq_risingStridedFactorial hk]; ring
  · rw [generalizedEulerian_eq_zero_of_lt _ _ _ hlt, Nat.choose_eq_zero_of_lt hlt]; simp

end StrideClosedForms

/-! ### Factorial-binomial evaluations for `(-1, 2; r)` -/

section NegOneTwoClosedForms

variable {R : Type*} [CommRing R]

private lemma choose_two_step_int (m d : ℕ) :
    (m : ℤ) * ((m + 1).choose (d + 2) : ℤ) =
      ((m + d + 2 : ℕ) : ℤ) * (m.choose (d + 2) : ℤ) +
        ((m : ℤ) - (d : ℤ)) * (m.choose d : ℤ) := by
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < d + 2),
      Nat.choose_eq_zero_of_lt (by omega : m < d + 2), Nat.choose_eq_zero_of_lt hlt]; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2),
      Nat.choose_eq_zero_of_lt (by omega : m < m + 2), sub_self]; simp
  · have hdm : d + 1 ≤ m := hgt
    have hnat : (d + 2) * (m * (m + 1).choose (d + 2)) =
        (d + 2) * ((m + d + 2) * m.choose (d + 2) + (m - d) * m.choose d) := by
      have h1 : (d + 2) * (m + 1).choose (d + 2) = (m + 1) * m.choose (d + 1) := by
        simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m (d + 1)).symm
      have h2 : m.choose (d + 2) * (d + 2) = m.choose (d + 1) * (m - (d + 1)) :=
        Nat.choose_succ_right_eq m (d + 1)
      have h3 : m.choose (d + 1) * (d + 1) = m.choose d * (m - d) :=
        Nat.choose_succ_right_eq m d
      calc
        (d + 2) * (m * (m + 1).choose (d + 2))
          = m * ((d + 2) * (m + 1).choose (d + 2)) := by ring
        _ = (m * (m + 1)) * m.choose (d + 1) := by rw [h1]; ring
        _ = ((m + d + 2) * (m - (d + 1)) + (d + 2) * (d + 1)) * m.choose (d + 1) := by
          congr 1; zify [hdm]; ring
        _ = (m + d + 2) * (m.choose (d + 1) * (m - (d + 1))) +
              (d + 2) * (m.choose (d + 1) * (d + 1)) := by ring
        _ = (d + 2) * ((m + d + 2) * m.choose (d + 2) + (m - d) * m.choose d) := by
          rw [← h2, h3]; ring
    have hcast := congrArg (Nat.cast (R := ℤ))
      (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 2) hnat)
    push_cast [Nat.le_of_lt hgt] at hcast; exact hcast

private lemma choose_two_step (m d : ℕ) :
    (m : R) * ((m + 1).choose (d + 2) : R) =
      ((m + d + 2 : ℕ) : R) * (m.choose (d + 2) : R) +
        ((m : R) - (d : R)) * (m.choose d : R) := by
  simpa only [map_add, map_mul, map_sub, eq_intCast, Int.cast_natCast] using
    congrArg (Int.castRingHom R) (choose_two_step_int m d)

/-- Boundary evaluation $E_{n,0}(-1, 2; 0) = \delta_{n,0}$. -/
theorem generalizedEulerian_neg_one_two_zero_zero (n : ℕ) :
    generalizedEulerian (-1 : R) 2 0 n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [generalizedEulerian_zero_right, degenerateDescFactorial_zero_arg_succ]

private theorem generalizedEulerian_neg_one_two_zero_pos_aux {n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) :
    generalizedEulerian (-1 : R) 2 0 n k =
      (n.factorial : R) * ((n + 1).choose (2 * k - 1) : R) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing k with
  | zero =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases j with
    | zero => rw [generalizedEulerian_succ_succ]; norm_num
    | succ j =>
      rw [generalizedEulerian_eq_zero_of_lt _ _ _ (by omega : 1 < j + 2),
        Nat.choose_eq_zero_of_lt (by omega : 2 < 2 * (j + 2) - 1)]; simp
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases j with
    | zero =>
      rw [generalizedEulerian_succ_succ, ih (Nat.le_refl 1),
        generalizedEulerian_neg_one_two_zero_zero (m + 1)]
      simp [Nat.choose_one_right, Nat.factorial_succ]; ring
    | succ j =>
      rw [generalizedEulerian_succ_succ, ih (by omega : 1 ≤ j + 2), ih (by omega : 1 ≤ j + 1)]
      have hstep := choose_two_step (R := R) (m + 2) (2 * j + 1)
      rw [show 2 * (j + 2) - 1 = (2 * j + 1) + 2 by omega,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
        show m + 1 + 1 + 1 = (m + 2) + 1 by omega, Nat.factorial_succ (m + 1)]
      push_cast at hstep ⊢; linear_combination -((m + 1).factorial : R) * hstep

/-- Closed-form evaluation $E_{n,k}(-1, 2; 0) = n! \binom{n+1}{2k-1}$ for $1 \le k \le n$. -/
theorem generalizedEulerian_neg_one_two_zero_of_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    generalizedEulerian (-1 : R) 2 0 n k =
      (n.factorial : R) * ((n + 1).choose (2 * k - 1) : R) :=
  generalizedEulerian_neg_one_two_zero_pos_aux (le_trans hk1 hkn) hk1

/-- Closed-form evaluation of $E_{n,k}(-1, 2; 0)$ for $0 \le k \le n$: equal to $\delta_{n,0}$ at
$k = 0$ and to $n! \binom{n+1}{2k-1}$ for $1 \le k \le n$. -/
theorem generalizedEulerian_neg_one_two_zero {n k : ℕ} (hkn : k ≤ n) :
    generalizedEulerian (-1 : R) 2 0 n k =
      if k = 0 then (if n = 0 then 1 else 0)
      else (n.factorial : R) * ((n + 1).choose (2 * k - 1) : R) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [generalizedEulerian_neg_one_two_zero_zero]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    exact generalizedEulerian_neg_one_two_zero_of_pos (Nat.pos_of_ne_zero hk0) hkn

/-- Closed-form evaluation $E_{n,k}(-1, 2; 1) = n! \binom{n+1}{2k}$ for all $n, k \in \mathbb{N}$.
-/
theorem generalizedEulerian_neg_one_two_one (n k : ℕ) :
    generalizedEulerian (-1 : R) 2 1 n k =
      (n.factorial : R) * ((n + 1).choose (2 * k) : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [generalizedEulerian_zero_succ, Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (k + 1))]
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedEulerian_succ_zero, ih 0, Nat.mul_zero, Nat.choose_zero_right,
        Nat.choose_zero_right, Nat.factorial_succ]; push_cast; ring
    | succ k =>
      rw [generalizedEulerian_succ_succ, ih (k + 1), ih k, Nat.factorial_succ]
      have hstep := choose_two_step (R := R) (n + 1) (2 * k)
      rw [show 2 * (k + 1) = 2 * k + 2 by omega]
      push_cast at hstep ⊢; linear_combination -(n.factorial : R) * hstep

/-- Closed-form evaluation $E_{n,k}(-1, 2; 2) = n! \binom{n+1}{2k+1}$ for all
$n, k \in \mathbb{N}$. -/
theorem generalizedEulerian_neg_one_two_two (n k : ℕ) :
    generalizedEulerian (-1 : R) 2 2 n k =
      (n.factorial : R) * ((n + 1).choose (2 * k + 1) : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [generalizedEulerian_zero_succ,
        Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (k + 1) + 1)]; simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedEulerian_succ_zero, ih 0, Nat.mul_zero, zero_add, Nat.choose_one_right,
        Nat.choose_one_right, Nat.factorial_succ]; push_cast; ring
    | succ k =>
      rw [generalizedEulerian_succ_succ, ih (k + 1), ih k, Nat.factorial_succ]
      have hstep := choose_two_step (R := R) (n + 1) (2 * k + 1)
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
      push_cast at hstep ⊢; linear_combination -(n.factorial : R) * hstep

/-- Closed-form evaluation of $E_{n,k}(-1, 2; 2 - \zeta + 2p)$ for all $p \in \mathbb{N}$ and
$\zeta \in \{0, 1\}$ over any commutative ring. -/
theorem generalizedEulerian_neg_one_two_shift (n k p : ℕ) {ζ : ℕ} (hζ : ζ = 0 ∨ ζ = 1) :
    generalizedEulerian (-1 : R) 2 ((2 - ζ + 2 * p : ℕ) : R) n k =
      (n.factorial : R) * ((n + 1).choose (2 * k + 2 * p + 1 - ζ) : R) -
        (-1 : R) ^ (k + p) *
          ∑ l ∈ Finset.range p,
            (-1 : R) ^ l * (ascPochhammer R n).eval ((2 - ζ + 2 * l : ℕ) : R) *
              ((n + 1).choose (k + p - l) : R) := by
  induction p generalizing k with
  | zero =>
    rcases hζ with rfl | rfl
    · simpa using generalizedEulerian_neg_one_two_two (R := R) n k
    · simpa using generalizedEulerian_neg_one_two_one (R := R) n k
  | succ p ih =>
    have harg : ((2 - ζ + 2 * (p + 1) : ℕ) : R) = ((2 - ζ + 2 * p : ℕ) : R) + 2 := by
      rw [show 2 - ζ + 2 * (p + 1) = (2 - ζ + 2 * p) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
    rw [harg, generalizedEulerian_add_beta_eq, degenerateDescFactorial_neg_one_left, ih (k + 1),
      show 2 * (k + 1) + 2 * p + 1 - ζ = 2 * k + 2 * (p + 1) + 1 - ζ by omega,
      show k + 1 + p = k + (p + 1) by omega, Finset.sum_range_succ,
      show k + (p + 1) - p = k + 1 by omega]
    have hsign : (-1 : R) ^ (k + (p + 1)) * (-1 : R) ^ p = -((-1 : R) ^ k) := by
      have hsq : (-1 : R) ^ p * (-1 : R) ^ p = 1 := by rw [← mul_pow]; simp
      rw [pow_add, pow_add, pow_one]; linear_combination -((-1 : R) ^ k) * hsq
    linear_combination
      (ascPochhammer R n).eval ((2 - ζ + 2 * p : ℕ) : R) * ((n + 1).choose (k + 1) : R) * hsign

/-- Finset-membership form of the closed-form evaluation of $E_{n,k}(-1, 2; 2 - \zeta + 2p)$ for
$\zeta \in \{0, 1\}$. -/
theorem generalizedEulerian_neg_one_two_shift_mem (n k p : ℕ) {ζ : ℕ}
    (hζ : ζ ∈ ({0, 1} : Finset ℕ)) :
    generalizedEulerian (-1 : R) 2 ((2 - ζ + 2 * p : ℕ) : R) n k =
      (n.factorial : R) * ((n + 1).choose (2 * k + 2 * p + 1 - ζ) : R) -
        (-1 : R) ^ (k + p) *
          ∑ l ∈ Finset.range p,
            (-1 : R) ^ l * (ascPochhammer R n).eval ((2 - ζ + 2 * l : ℕ) : R) *
              ((n + 1).choose (k + p - l) : R) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
  exact generalizedEulerian_neg_one_two_shift n k p hζ

/-- Explicit evaluation of $E_{n,k}(-1, 2; r)$ for every positive integer $r \ge 1$ via
$r = 2 - (r \bmod 2) + 2 \lfloor (r - 1) / 2 \rfloor$. -/
theorem generalizedEulerian_neg_one_two_of_one_le (n k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    generalizedEulerian (-1 : R) 2 (r : R) n k =
      (n.factorial : R) * ((n + 1).choose (2 * k + r - 1) : R) -
        (-1 : R) ^ (k + (r - 1) / 2) *
          ∑ l ∈ Finset.range ((r - 1) / 2),
            (-1 : R) ^ l * (ascPochhammer R n).eval ((2 - r % 2 + 2 * l : ℕ) : R) *
              ((n + 1).choose (k + (r - 1) / 2 - l) : R) := by
  have h := generalizedEulerian_neg_one_two_shift (R := R) n k ((r - 1) / 2)
    (by omega : r % 2 = 0 ∨ r % 2 = 1)
  rwa [show 2 - r % 2 + 2 * ((r - 1) / 2) = r by omega,
    show 2 * k + 2 * ((r - 1) / 2) + 1 - r % 2 = 2 * k + r - 1 by omega] at h

end NegOneTwoClosedForms

/-! ### Operator-ordering specializations `(-1, -2; 0)` and `(-1, -1; 1)` -/

section OrderingSpecializations

variable {R : Type*} [CommRing R]

/-- Closed-form evaluation $E_{n,k}(-1, -2; 0) = (-1)^n n! \binom{n+1}{2n - 2k + 1}$ for
$0 \le k \le n$, obtained from $E_{n,n-k}(-1, 2; 2)$ by homogeneity and reflection symmetry. -/
theorem generalizedEulerian_neg_one_neg_two_zero {n k : ℕ} (hk : k ≤ n) :
    generalizedEulerian (-1 : R) (-2) 0 n k =
      (-1 : R) ^ n * (n.factorial : R) * ((n + 1).choose (2 * n - 2 * k + 1) : R) := by
  have hhom := generalizedEulerian_homogeneity (-1 : R) 1 2 0 n k
  simp only [neg_one_mul, mul_zero] at hhom
  have href := generalizedEulerian_sub hk (-1 : R) 2 2
  simp only [neg_neg, sub_self] at href
  rw [hhom, ← href, generalizedEulerian_neg_one_two_two,
    show 2 * (n - k) + 1 = 2 * n - 2 * k + 1 by omega, mul_assoc]

/-- Reflected form $E_{n,n-k}(-1, -2; 0) = (-1)^n n! \binom{n+1}{2k + 1}$ for $0 \le k \le n$. -/
theorem generalizedEulerian_neg_one_neg_two_zero_sub {n k : ℕ} (hk : k ≤ n) :
    generalizedEulerian (-1 : R) (-2) 0 n (n - k) =
      (-1 : R) ^ n * (n.factorial : R) * ((n + 1).choose (2 * k + 1) : R) := by
  rw [generalizedEulerian_neg_one_neg_two_zero (Nat.sub_le n k),
    show 2 * n - 2 * (n - k) + 1 = 2 * k + 1 by omega]

/-- Vanishing of $E_{n,n-k}(-1, -2; 0)$ outside $0 \le k \le \lfloor n / 2 \rfloor$. -/
theorem generalizedEulerian_neg_one_neg_two_zero_sub_eq_zero_of_gt {n k : ℕ} (hk : k ≤ n)
    (h2k : n < 2 * k) :
    generalizedEulerian (-1 : R) (-2) 0 n (n - k) = 0 := by
  rw [generalizedEulerian_neg_one_neg_two_zero_sub hk,
    Nat.choose_eq_zero_of_lt (by omega : n + 1 < 2 * k + 1)]; simp

private lemma degenerateDescFactorial_neg_one_one (m : ℕ) :
    degenerateDescFactorial (-1 : R) 1 m = (m.factorial : R) := by
  induction m with
  | zero => simp
  | succ m ih => rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma degenerateDescFactorial_neg_one_neg_succ {n k : ℕ} (hk : k ≤ n) :
    degenerateDescFactorial (-1 : R) ((-1 : R) * (n : R) - 1) k =
      (-1 : R) ^ k * (k.factorial : R) * ((n + 1).choose k : R) := by
  have hprod : degenerateDescFactorial (-1 : R) ((-1 : R) * (n : R) - 1) k =
      ∏ j ∈ Finset.range k, ((-1 : R) * ((n + 1 - j : ℕ) : R)) := by
    rw [degenerateDescFactorial_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n + 1 := by have := Finset.mem_range.mp hj; omega
    rw [Nat.cast_sub hjn]; push_cast; ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- Closed-form evaluation $E_{n,k}(-1, -1; 1) = (-1)^k n! \binom{n+1}{k}$ for $0 \le k \le n$,
derived from the equal-stride product formula at $(\beta, r) = (-1, 1)$. -/
theorem generalizedEulerian_neg_one_neg_one_one {n k : ℕ} (hk : k ≤ n) :
    generalizedEulerian (-1 : R) (-1) 1 n k =
      (-1 : R) ^ k * (n.factorial : R) * ((n + 1).choose k : R) := by
  rw [generalizedEulerian_same_stride (-1 : R) 1 n k, degenerateDescFactorial_neg_one_one,
    degenerateDescFactorial_neg_one_neg_succ hk]
  have hfac : (n.choose k : R) * ((n - k).factorial : R) * (k.factorial : R) =
      (n.factorial : R) := by
    have hcast := congrArg (Nat.cast (R := R)) (Nat.choose_mul_factorial_mul_factorial hk)
    push_cast at hcast; linear_combination hcast
  linear_combination (-1 : R) ^ k * ((n + 1).choose k : R) * hfac

/-- Normalized coefficient identity
$E_{n,k}(-1, -1; 1) / ((-1)^n n!) = (-1)^{n-k} \binom{n+1}{k}$ for $0 \le k \le n$ over any
characteristic-zero field. -/
theorem generalizedEulerian_neg_one_neg_one_one_div {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hk : k ≤ n) :
    generalizedEulerian (-1 : K) (-1) 1 n k / ((-1 : K) ^ n * (n.factorial : K)) =
      (-1 : K) ^ (n - k) * ((n + 1).choose k : K) := by
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsign0 : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (-1 : K) ^ k = (-1 : K) ^ n * (-1 : K) ^ (n - k) := by
    have h1 : (-1 : K) ^ n = (-1 : K) ^ k * (-1 : K) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    calc
      (-1 : K) ^ k = (-1 : K) ^ k * ((-1 : K) ^ (n - k) * (-1 : K) ^ (n - k)) := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (-1 : K) ^ n * (-1 : K) ^ (n - k) := by rw [h1]; ring
  rw [generalizedEulerian_neg_one_neg_one_one hk, hpow]; field_simp [hn0, hsign0]

end OrderingSpecializations

/-! ### Row-polynomial formal and complex-analytic generating series -/

section RowPolynomialSeries

/-- Formal power-series Worpitzky identity for the $n$-th generalized Eulerian row polynomial
$E_n(X; \alpha, \beta, r) = (1 - X)^{n+1} \sum_{j=0}^\infty (\beta j + r)^{\underline{n},\alpha}
X^j$ over any commutative ring. -/
theorem coe_generalizedEulerianPoly_eq_one_sub_X_pow_mul_mk {R : Type*} [CommRing R]
    (α β r : R) (n : ℕ) :
    (generalizedEulerianPoly α β r n : R⟦X⟧) =
      (1 - PowerSeries.X) ^ (n + 1) *
        PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial α (β * (j : R) + r) n) :=
  (PowerSeries.one_sub_X_pow_mul_mk_degenerateDescFactorial α β r n).symm

private lemma hasSum_shifted_choose_mul_pow {n k : ℕ} (hk : k ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ ↦ ((j + (n - k)).choose n : ℂ) * t ^ j)
      (t ^ k / (1 - t) ^ (n + 1)) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, ((i + (n - k)).choose n : ℂ) * t ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [Nat.choose_eq_zero_of_lt (by omega : i + (n - k) < n)]; simp
  rw [hzero, sub_zero]
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one n ht).mul_right (t ^ k)
  rw [one_div_mul_eq_div] at hgeom
  exact hgeom.congr_fun fun m ↦ by rw [show m + k + (n - k) = m + n by omega, pow_add]; ring

/-- Convergent complex-analytic Worpitzky series for $\lVert t \rVert < 1$:
$\sum_{j=0}^\infty (\beta j + r)^{\underline{n},\alpha} t^j =
E_n(t; \alpha, \beta, r) / (1 - t)^{n+1}$. -/
theorem hasSum_degenerateDescFactorial_mul_pow (α β r : ℂ) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ ↦ degenerateDescFactorial α (β * (j : ℂ) + r) n * t ^ j)
      ((generalizedEulerianPoly α β r n).eval t / (1 - t) ^ (n + 1)) := by
  have hsum : HasSum
      (fun j : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian α β r n k * (((j + (n - k)).choose n : ℂ) * t ^ j))
      (∑ k ∈ Finset.range (n + 1),
        generalizedEulerian α β r n k * (t ^ k / (1 - t) ^ (n + 1))) :=
    hasSum_sum fun k hk ↦ (hasSum_shifted_choose_mul_pow
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht).mul_left _
  have hrhs : (∑ k ∈ Finset.range (n + 1),
        generalizedEulerian α β r n k * (t ^ k / (1 - t) ^ (n + 1))) =
      (generalizedEulerianPoly α β r n).eval t / (1 - t) ^ (n + 1) := by
    rw [generalizedEulerianPoly_def, Polynomial.eval_finsetSum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_div_assoc]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun j ↦ ?_
  rw [degenerateDescFactorial_natCast_add_eq_sum_generalizedEulerian, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Row-polynomial identity
$E_n(t) = (1 - t)^{n+1} \sum_{j=0}^\infty (\beta j + r)^{\underline{n},\alpha} t^j$
for $\lVert t \rVert < 1$. -/
theorem eval_generalizedEulerianPoly_eq_one_sub_pow_mul_tsum (α β r : ℂ) (n : ℕ) {t : ℂ}
    (ht : ‖t‖ < 1) :
    (generalizedEulerianPoly α β r n).eval t =
      (1 - t) ^ (n + 1) *
        ∑' j : ℕ, degenerateDescFactorial α (β * (j : ℂ) + r) n * t ^ j := by
  have ht1 : 1 - t ≠ 0 := fun h0 ↦ by
    have : t = 1 := by linear_combination -h0
    rw [this, norm_one] at ht; exact lt_irrefl 1 ht
  rw [(hasSum_degenerateDescFactorial_mul_pow α β r n ht).tsum_eq,
    mul_div_cancel₀ _ (pow_ne_zero (n + 1) ht1)]

/-- Specialization at $\alpha = 0$ (Mező): for $\lVert t \rVert < 1$,
$\sum_{j=0}^\infty (\beta j + r)^n t^j = E_n(t; 0, \beta, r) / (1 - t)^{n+1}$. -/
theorem hasSum_linear_pow_mul_pow (β r : ℂ) (n : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ ↦ (β * (j : ℂ) + r) ^ n * t ^ j)
      ((generalizedEulerianPoly 0 β r n).eval t / (1 - t) ^ (n + 1)) := by
  simpa using hasSum_degenerateDescFactorial_mul_pow 0 β r n ht

/-- Classical specialization at $(\alpha, \beta; r) = (0, 1; 0)$ for $n \ge 1$ and
$\lVert t \rVert < 1$: $\sum_{j=0}^\infty j^n t^j = t A_n(t) / (1 - t)^{n+1}$. -/
theorem hasSum_natCast_pow_mul_pow {n : ℕ} (hn : 1 ≤ n) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ ↦ (j : ℂ) ^ n * t ^ j)
      (t * (Polynomial.hirzebruchEulerianPoly ℂ n).eval t / (1 - t) ^ (n + 1)) := by
  have h := hasSum_degenerateDescFactorial_mul_pow 0 1 0 n ht
  rw [generalizedEulerianPoly_zero_one_zero hn, Polynomial.eval_mul, Polynomial.eval_X] at h
  simpa using h

end RowPolynomialSeries

/-! ### Classical permutation-descent and MacMahon type-`B` specializations -/

section ClassicalAndTypeB

variable {R : Type*} [CommRing R]

/-- Explicit horizontal-shift formula $E_{n,k}(0, 1; 0) = \left\langle \begin{matrix} n \\ k - 1
\end{matrix} \right\rangle$ ($k \ge 1$) with $E_{n,0}(0, 1; 0) = 0$ for $n \ge 1$. -/
theorem generalizedEulerian_zero_one_zero_eq_eulerianNumber {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    generalizedEulerian (0 : R) 1 0 n k =
      if k = 0 then 0 else (n.eulerianNumber (k - 1) : R) := by
  cases k with
  | zero =>
    rw [Combinatorics.generalizedEulerian_zero_one_zero_zero,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]; simp
  | succ k => simp [Combinatorics.generalizedEulerian_zero_one_zero_succ hn]

/-- Combinatorial interpretation of $E_{n,k}(0, 1; 1) = \left\langle \begin{matrix} n \\ k
\end{matrix} \right\rangle$: counts permutations in $\mathfrak{S}_n$ with exactly $k$ descents. -/
theorem generalizedEulerian_zero_one_one_eq_card_descentCount (n k : ℕ) :
    generalizedEulerian (0 : R) 1 1 n k =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.descentCount = k).card : R) := by
  rw [Combinatorics.generalizedEulerian_zero_one_one,
    ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- Combinatorial interpretation of the shifted classical Eulerian number
$E_{n,k+1}(0, 1; 0) = A_{n,k+1}$ for $n \ge 1$: counts permutations in $\mathfrak{S}_n$ with
exactly $k$ descents. -/
theorem generalizedEulerian_zero_one_zero_succ_eq_card_descentCount {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    generalizedEulerian (0 : R) 1 0 n (k + 1) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.descentCount = k).card : R) := by
  rw [Combinatorics.generalizedEulerian_zero_one_zero_succ hn,
    ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- Combinatorial interpretation of $E_{n,k}(0, 1; 0) = A_{n,k}$ for $n \ge 1$: counts
permutations in $\mathfrak{S}_n$ whose incremented descent count $\mathrm{des}(\sigma) + 1$
equals $k$. -/
theorem generalizedEulerian_zero_one_zero_eq_card_descentCount_succ {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    generalizedEulerian (0 : R) 1 0 n k =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.descentCount + 1 = k).card : R) := by
  cases k with
  | zero =>
    rw [Combinatorics.generalizedEulerian_zero_one_zero_zero,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)]; simp
  | succ k => rw [generalizedEulerian_zero_one_zero_succ_eq_card_descentCount hn]; congr 2

/-- The MacMahon or type-$B$ Eulerian numbers
$\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle_B = E_{n,k}(0, 2; 1)$. -/
def eulerianTypeB (n k : ℕ) : R := generalizedEulerian 0 2 1 n k

theorem eulerianTypeB_def : (eulerianTypeB : ℕ → ℕ → R) = generalizedEulerian 0 2 1 := by rfl

@[simp, grind =]
theorem eulerianTypeB_apply (n k : ℕ) :
    (eulerianTypeB n k : R) = generalizedEulerian 0 2 1 n k := by rfl

/-- The type-$B$ Stirling numbers of the second kind
${\genfrac{\{}{\}}{0pt}{}{n}{k}}_B = S_{n,k}(0, 2; 1)$. -/
def stirlingTypeB (n k : ℕ) : R := generalizedStirling 0 2 1 n k

theorem stirlingTypeB_def : (stirlingTypeB : ℕ → ℕ → R) = generalizedStirling 0 2 1 := by rfl

@[simp, grind =]
theorem stirlingTypeB_apply (n k : ℕ) :
    (stirlingTypeB n k : R) = generalizedStirling 0 2 1 n k := by rfl

/-- Row-sum identity $\sum_{k=0}^n \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle_B
= 2^n n!$, the cardinality of the signed permutation group $B_n$. -/
theorem sum_eulerianTypeB (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (eulerianTypeB n k : R) = (2 : R) ^ n * (n.factorial : R) := by
  simpa using Combinatorics.sum_generalizedEulerian (0 : R) 2 1 n

/-- Palindromic reflection symmetry
$\left\langle \begin{matrix} n \\ n - k \end{matrix} \right\rangle_B =
\left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle_B$ for $0 \le k \le n$. -/
theorem eulerianTypeB_sub {n k : ℕ} (hk : k ≤ n) :
    (eulerianTypeB n (n - k) : R) = eulerianTypeB n k := by
  simpa [show (2 : R) - 1 = 1 by ring] using Combinatorics.generalizedEulerian_sub hk (0 : R) 2 1

/-- Polynomial Worpitzky expansion at $(\alpha, \beta; r) = (0, 2; 1)$:
$2^n n! x^n = \sum_{k=0}^n \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle_B
(x - 1 + 2(n - k))^{\underline{n}, 2}$. -/
theorem mul_pow_eq_sum_eulerianTypeB (x : R) (n : ℕ) :
    (2 : R) ^ n * (n.factorial : R) * x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (eulerianTypeB n k : R) *
          degenerateDescFactorial 2 (x - 1 + 2 * ((n - k : ℕ) : R)) n := by
  simpa using Combinatorics.mul_degenerateDescFactorial_eq_sum_generalizedEulerian (0 : R) 2 1 x n

/-- Odd-power integer Worpitzky identity for type-$B$ Eulerian numbers:
$(2m + 1)^n = \sum_{k=0}^n \left\langle \begin{matrix} n \\ k \end{matrix} \right\rangle_B
\binom{m + n - k}{n}$. -/
theorem odd_pow_eq_sum_eulerianTypeB (m n : ℕ) :
    (2 * (m : R) + 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), (eulerianTypeB n k : R) * ((m + (n - k)).choose n : R) := by
  simpa using
    Combinatorics.degenerateDescFactorial_natCast_add_eq_sum_generalizedEulerian (0 : R) 2 1 m n

/-- Hsu–Shiue power expansion for type-$B$ Stirling numbers:
$x^n = \sum_{k=0}^n {\genfrac{\{}{\}}{0pt}{}{n}{k}}_B (x - 1)^{\underline{k}, 2}$. -/
theorem pow_eq_sum_stirlingTypeB (x : R) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (stirlingTypeB n k : R) * degenerateDescFactorial 2 (x - 1) k := by
  simpa using Combinatorics.degenerateDescFactorial_eq_sum_generalizedStirling (0 : R) 2 1 x n

/-- Binomial-transform expression of type-$B$ Eulerian numbers in terms of type-$B$ Stirling
numbers for $0 \le k \le n$. -/
theorem eulerianTypeB_eq_sum_stirlingTypeB {n k : ℕ} (hk : k ≤ n) :
    (eulerianTypeB n k : R) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * ((n - j).choose (n - k) : R) *
          ((2 : R) ^ j * (j.factorial : R) * stirlingTypeB n j) := by
  rw [eulerianTypeB_apply, Combinatorics.generalizedEulerian_eq_sum_scaledGeneralizedStirling hk]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Combinatorics.scaledGeneralizedStirling_def, stirlingTypeB_apply]

/-- Inverse binomial-transform expression of scaled type-$B$ Stirling numbers in terms of
type-$B$ Eulerian numbers for $0 \le k \le n$. -/
theorem scaled_stirlingTypeB_eq_sum_eulerianTypeB {n k : ℕ} (hk : k ≤ n) :
    (2 : R) ^ k * (k.factorial : R) * (stirlingTypeB n k : R) =
      ∑ j ∈ Finset.range (k + 1), ((n - j).choose (n - k) : R) * eulerianTypeB n j := by
  have h := Combinatorics.scaledGeneralizedStirling_eq_sum_generalizedEulerian hk (0 : R) 2 1
  rwa [Combinatorics.scaledGeneralizedStirling_def] at h

end ClassicalAndTypeB

/-! ### Combinatorial interpretation of $E_{n,k}(-1, b; r) / n!$ via prefixed words -/

section PrefixedWordCombinatorics

/-- The $(n + 1)$-letter sequence in $\mathbb{N}$ obtained by prefixing a word
`s : Fin n → Fin b` with a zeroth letter `s₀ : ℕ`. -/
def prefixedWord {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) : Fin (n + 1) → ℕ :=
  Fin.cases s₀ (fun i : Fin n ↦ (s i : ℕ))

theorem prefixedWord_def {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) :
    prefixedWord s₀ s = Fin.cases s₀ (fun i : Fin n ↦ (s i : ℕ)) := by rfl

@[simp, grind =]
theorem prefixedWord_zero {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) :
    prefixedWord s₀ s 0 = s₀ := by simp [prefixedWord_def]

@[simp, grind =]
theorem prefixedWord_succ {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) (i : Fin n) :
    prefixedWord s₀ s i.succ = (s i : ℕ) := by simp [prefixedWord_def]

/-- Number of descents of a word `s : Fin n → Fin b` when prefixed with a hidden zeroth letter
`s₀ : ℕ`, counting positions `j : Fin n` where `prefixedWord s₀ s` strictly decreases. -/
def prefixedWordDescentCount {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦
    prefixedWord s₀ s j.succ < prefixedWord s₀ s j.castSucc).card

theorem prefixedWordDescentCount_def {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) :
    prefixedWordDescentCount s₀ s =
      (Finset.univ.filter fun j : Fin n ↦
        prefixedWord s₀ s j.succ < prefixedWord s₀ s j.castSucc).card := by rfl

@[simp, grind =]
theorem prefixedWordDescentCount_zero_len {b : ℕ} (s₀ : ℕ) (s : Fin 0 → Fin b) :
    prefixedWordDescentCount s₀ s = 0 := by simp [prefixedWordDescentCount_def]

/-- The prefixed-word descent count of a word of length $n$ is at most $n$. -/
theorem prefixedWordDescentCount_le {n b : ℕ} (s₀ : ℕ) (s : Fin n → Fin b) :
    prefixedWordDescentCount s₀ s ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- First-letter decomposition of `prefixedWordDescentCount`: prepending `a : Fin b` to
`t : Fin n → Fin b` contributes an initial descent iff `(a : ℕ) < s₀`, and shifts the prefix of
the tail `t` to `(a : ℕ)`. -/
theorem prefixedWordDescentCount_cons {n b : ℕ} (s₀ : ℕ) (a : Fin b) (t : Fin n → Fin b) :
    prefixedWordDescentCount s₀ (Fin.cons a t) =
      (if (a : ℕ) < s₀ then 1 else 0) + prefixedWordDescentCount (a : ℕ) t := by
  simp_rw [prefixedWordDescentCount_def, Finset.card_filter]
  rw [Fin.sum_univ_succ]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : prefixedWord s₀ (Fin.cons a t) i.succ.castSucc =
      prefixedWord (a : ℕ) t i.castSucc := by
    rcases n with _ | m
    · exact Fin.elim0 i
    · cases i using Fin.cases <;> rfl
  rw [show prefixedWord s₀ (Fin.cons a t) i.succ.succ = prefixedWord (a : ℕ) t i.succ by simp,
    hcast]

private lemma multichoose_add_sum_eq (A k n : ℕ) :
    Nat.multichoose A (n + 1) + ∑ j ∈ Finset.range k, Nat.multichoose (A + j + 1) n =
      Nat.multichoose (A + k) (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, show A + k + 1 = (A + k) + 1 by omega,
      ← Nat.multichoose_succ_succ, Nat.add_assoc]

private def wordWorpitzkySum (n b s₀ m : ℕ) : ℕ :=
  ∑ s : Fin n → Fin b, (m + n - prefixedWordDescentCount s₀ s).choose n

private lemma sum_fin_cons {M : Type*} [AddCommMonoid M] {n b : ℕ}
    (f : (Fin (n + 1) → Fin b) → M) :
    ∑ s : Fin (n + 1) → Fin b, f s =
      ∑ a : Fin b, ∑ t : Fin n → Fin b, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin b)).sum_comp, Fintype.sum_prod_type]; rfl

private lemma wordWorpitzkySum_eq_multichoose :
    ∀ (n b s₀ : ℕ), s₀ ≤ b → ∀ m : ℕ,
      wordWorpitzkySum n b s₀ m = Nat.multichoose (b * m + (b - s₀)) n
  | 0, b, s₀, _, m => by simp [wordWorpitzkySum, Finset.univ_unique]
  | n + 1, b, s₀, hs₀, m => by
    induction m with
    | zero =>
      dsimp only [wordWorpitzkySum]
      rw [zero_add, Nat.mul_zero, zero_add, sum_fin_cons]
      have hinner : ∀ a : Fin b,
          (∑ t : Fin n → Fin b,
              (n + 1 - prefixedWordDescentCount s₀ (Fin.cons a t)).choose (n + 1)) =
            if (a : ℕ) < s₀ then 0 else Nat.multichoose (b - (a : ℕ)) n := fun a ↦ by
        by_cases ha : (a : ℕ) < s₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [prefixedWordDescentCount_cons, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
          exact Nat.choose_eq_zero_of_lt (by omega)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
          have hcongr :
              (∑ t : Fin n → Fin b,
                  (n + 1 - prefixedWordDescentCount s₀ (Fin.cons a t)).choose (n + 1)) =
                wordWorpitzkySum n b (a : ℕ) 0 := by
            dsimp only [wordWorpitzkySum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [prefixedWordDescentCount_cons, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
              zero_add, zero_add]
            have hle := prefixedWordDescentCount_le (a : ℕ) t
            set d := prefixedWordDescentCount (a : ℕ) t
            rcases eq_or_ne d 0 with hd0 | hd0
            · rw [hd0]; simp
            · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 - d < n + 1),
                Nat.choose_eq_zero_of_lt (by omega : n - d < n)]
          rw [hcongr, wordWorpitzkySum_eq_multichoose n b (a : ℕ) (Nat.le_of_lt a.isLt) 0,
            Nat.mul_zero, zero_add]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < s₀ then 0 else Nat.multichoose (b - i) n),
        show b = s₀ + (b - s₀) by omega, Finset.sum_range_add]
      have hleft : (∑ x ∈ Finset.range s₀,
          if x < s₀ then 0 else Nat.multichoose (s₀ + (b - s₀) - x) n) = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h
      rw [hleft, zero_add]
      have hright :
          (∑ x ∈ Finset.range (b - s₀),
              if s₀ + x < s₀ then 0 else Nat.multichoose (s₀ + (b - s₀) - (s₀ + x)) n) =
            ∑ j ∈ Finset.range (b - s₀), Nat.multichoose (j + 1) n := by
        trans ∑ x ∈ Finset.range (b - s₀), Nat.multichoose ((b - s₀) - x) n
        · exact Finset.sum_congr rfl fun x _ ↦ by
            rw [ite_eq_right_iff.mpr (by omega),
              show s₀ + (b - s₀) - (s₀ + x) = (b - s₀) - x by omega]
        · rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt := Finset.mem_range.mp hj
          congr 1; omega
      rw [hright]
      simpa [Nat.multichoose_zero_succ] using multichoose_add_sum_eq 0 (b - s₀) n
    | succ m ihm =>
      have hdiff : wordWorpitzkySum (n + 1) b s₀ (m + 1) =
          wordWorpitzkySum (n + 1) b s₀ m +
            ∑ s : Fin (n + 1) → Fin b,
              (m + (n + 1) - prefixedWordDescentCount s₀ s).choose n := by
        dsimp only [wordWorpitzkySum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hle := prefixedWordDescentCount_le s₀ s
        rw [show m + 1 + (n + 1) - prefixedWordDescentCount s₀ s =
            (m + (n + 1) - prefixedWordDescentCount s₀ s) + 1 by omega,
          Nat.choose_succ_succ, add_comm]
      rw [hdiff, ihm, sum_fin_cons]
      have hstep : ∀ a : Fin b,
          (∑ t : Fin n → Fin b,
              (m + (n + 1) - prefixedWordDescentCount s₀ (Fin.cons a t)).choose n) =
            if (a : ℕ) < s₀ then Nat.multichoose (b * m + (b - (a : ℕ))) n
            else Nat.multichoose (b * (m + 1) + (b - (a : ℕ))) n := fun a ↦ by
        by_cases ha : (a : ℕ) < s₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
            ← wordWorpitzkySum_eq_multichoose n b (a : ℕ) (Nat.le_of_lt a.isLt) m]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [prefixedWordDescentCount_cons, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
          congr 1; omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha,
            ← wordWorpitzkySum_eq_multichoose n b (a : ℕ) (Nat.le_of_lt a.isLt) (m + 1)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [prefixedWordDescentCount_cons, ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_add]
          congr 1; omega
      simp_rw [hstep]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦
        if i < s₀ then Nat.multichoose (b * m + (b - i)) n
        else Nat.multichoose (b * (m + 1) + (b - i)) n)]
      have hsplit :
          (∑ i ∈ Finset.range b,
              if i < s₀ then Nat.multichoose (b * m + (b - i)) n
              else Nat.multichoose (b * (m + 1) + (b - i)) n) =
            ∑ j ∈ Finset.range b, Nat.multichoose (b * m + (b - s₀) + j + 1) n := by
        let fl (i : ℕ) : ℕ :=
          if i < s₀ then Nat.multichoose (b * m + (b - i)) n
          else Nat.multichoose (b * (m + 1) + (b - i)) n
        let fr (j : ℕ) : ℕ := Nat.multichoose (b * m + (b - s₀) + j + 1) n
        change ∑ i ∈ Finset.range b, fl i = ∑ j ∈ Finset.range b, fr j
        rw [show Finset.range b = Finset.range (s₀ + (b - s₀)) from
          congrArg Finset.range (by omega), Finset.sum_range_add, Finset.sum_range_add]
        congr 1
        · rw [← Finset.sum_range_reflect fr s₀]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have his₀ : i < s₀ := Finset.mem_range.mp hi
          dsimp only [fl, fr]; rw [ite_eq_left_iff.mpr fun h ↦ absurd his₀ h]; congr 1; omega
        · rw [← Finset.sum_range_reflect (fun j ↦ fr (s₀ + j)) (b - s₀)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hib : i < b - s₀ := Finset.mem_range.mp hi
          dsimp only [fl, fr]; rw [ite_eq_right_iff.mpr (by omega), Nat.mul_succ]; congr 1; omega
      rw [hsplit, multichoose_add_sum_eq (b * m + (b - s₀)) b n]; congr 1; ring

private lemma factorial_mul_multichoose_eq_prod (N n : ℕ) :
    n.factorial * Nat.multichoose N n = ∏ j ∈ Finset.range n, (N + j) := by
  rcases eq_or_ne N 0 with rfl | hN
  · cases n with
    | zero => simp
    | succ n => rw [Nat.multichoose_zero_succ, mul_zero, Finset.prod_range_succ']; simp
  · rw [Nat.multichoose_eq, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    omega

/-- Unscaled prefixed-word descent theorem over any commutative ring $R$: for all $b, r \in
\mathbb{N}$ with $r \le b$ and all $n, k \in \mathbb{N}$, $E_{n,k}(-1, b; r)$ equals $n!$ times
the number of words $s \in \{0, \dots, b - 1\}^n$ having $k$ descents when prefixed by $s_0 =
b - r$. -/
theorem generalizedEulerian_neg_one_natCast_eq_factorial_mul_card_words {R : Type*} [CommRing R]
    {b r : ℕ} (hr : r ≤ b) (n k : ℕ) :
    generalizedEulerian (-1 : R) (b : R) (r : R) n k =
      (n.factorial : R) *
        ((Finset.univ.filter fun s : Fin n → Fin b ↦
          prefixedWordDescentCount (b - r) s = k).card : R) := by
  rcases le_or_gt k n with hkn | hlt
  · let cnt (j : ℕ) : ℕ :=
      (Finset.univ.filter fun s : Fin n → Fin b ↦ prefixedWordDescentCount (b - r) s = j).card
    have hworp_int : ∀ m ≤ n,
        degenerateDescFactorial (-1 : ℤ) ((b : ℤ) * (m : ℤ) + (r : ℤ)) n =
          ∑ j ∈ Finset.range (n + 1),
            ((n.factorial * cnt j : ℕ) : ℤ) * ((m + (n - j)).choose n : ℤ) := fun m _ ↦ by
      have hfib : wordWorpitzkySum n b (b - r) m =
          ∑ j ∈ Finset.range (n + 1), cnt j * (m + (n - j)).choose n := by
        dsimp only [wordWorpitzkySum, cnt]
        rw [← Finset.sum_fiberwise_of_maps_to (g := prefixedWordDescentCount (b - r))
          (t := Finset.range (n + 1)) (fun s _ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (prefixedWordDescentCount_le (b - r) s)))]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hconst :
            (∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin b ↦
                prefixedWordDescentCount (b - r) s = j),
              (m + n - prefixedWordDescentCount (b - r) s).choose n) =
            ∑ _s ∈ Finset.univ.filter (fun s : Fin n → Fin b ↦
                prefixedWordDescentCount (b - r) s = j), (m + (n - j)).choose n :=
          Finset.sum_congr rfl fun s hs ↦ by
            rw [(Finset.mem_filter.mp hs).2, show m + n - j = m + (n - j) by omega]
        rw [hconst, Finset.sum_const, smul_eq_mul]
      have hnat : ∏ i ∈ Finset.range n, ((b * m + r) + i) =
          ∑ j ∈ Finset.range (n + 1), (n.factorial * cnt j) * (m + (n - j)).choose n := by
        rw [← factorial_mul_multichoose_eq_prod,
          ← show b - (b - r) = r by omega,
          ← wordWorpitzkySum_eq_multichoose n b (b - r) (Nat.sub_le b r) m, hfib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcast := congrArg (Nat.cast (R := ℤ)) hnat
      rw [Nat.cast_prod, Nat.cast_sum] at hcast
      have hlhs : degenerateDescFactorial (-1 : ℤ) ((b : ℤ) * (m : ℤ) + (r : ℤ)) n =
          ∏ i ∈ Finset.range n, (((b * m + r) + i : ℕ) : ℤ) := by
        rw [degenerateDescFactorial_def]
        exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hlhs, hcast]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl
    have heq_int := Combinatorics.eq_generalizedEulerian_of_natCast_worpitzky
      (-1 : ℤ) (b : ℤ) (r : ℤ) n (fun j ↦ ((n.factorial * cnt j : ℕ) : ℤ)) hworp_int k hkn
    have hmap := (RingHom.map_generalizedEulerian (Int.castRingHom R) (-1) (b : ℤ) (r : ℤ)
      n k).symm
    rw [← heq_int] at hmap; simpa [cnt] using hmap
  · rw [generalizedEulerian_eq_zero_of_lt _ _ _ hlt]
    have hempty : (Finset.univ.filter fun s : Fin n → Fin b ↦
        prefixedWordDescentCount (b - r) s = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro s _ hs
      have := prefixedWordDescentCount_le (b - r) s; omega
    rw [hempty]; simp

/-- Combinatorial interpretation of $E_{n,k}(-1, b; r) / n!$ over any characteristic-zero field
$K$ (in particular $\mathbb{C}$): for $r \le b$, $E_{n,k}(-1, b; r) / n!$ counts the words
$s \in \{0, \dots, b - 1\}^n$ with exactly $k$ descents when prefixed by $s_0 = b - r$. -/
theorem generalizedEulerian_neg_one_natCast_div_factorial_eq_card_words {K : Type*} [Field K]
    [CharZero K] {b r : ℕ} (hr : r ≤ b) (n k : ℕ) :
    generalizedEulerian (-1 : K) (b : K) (r : K) n k / (n.factorial : K) =
      ((Finset.univ.filter fun s : Fin n → Fin b ↦
        prefixedWordDescentCount (b - r) s = k).card : K) := by
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [generalizedEulerian_neg_one_natCast_eq_factorial_mul_card_words hr,
    mul_div_cancel_left₀ _ hn0]

/-- Exact binomial count of binary words in $\{0, 1\}^n$ having $k$ descents ($1 \le k \le n$)
when prefixed by $s_0 = 2$: equals $\binom{n+1}{2k-1}$. -/
theorem card_binaryWords_prefixedTwo_descentCount {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun s : Fin n → Fin 2 ↦ prefixedWordDescentCount 2 s = k).card =
      (n + 1).choose (2 * k - 1) := by
  have h1 := generalizedEulerian_neg_one_natCast_eq_factorial_mul_card_words (R := ℤ)
    (Nat.zero_le 2) n k
  norm_num at h1
  rw [generalizedEulerian_neg_one_two_zero_of_pos (R := ℤ) hk1 hkn] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (by exact_mod_cast h1.symm)

/-- Exact binomial count of binary words in $\{0, 1\}^n$ having $k$ descents when prefixed by
$s_0 = 1$: equals $\binom{n+1}{2k}$. -/
theorem card_binaryWords_prefixedOne_descentCount (n k : ℕ) :
    (Finset.univ.filter fun s : Fin n → Fin 2 ↦ prefixedWordDescentCount 1 s = k).card =
      (n + 1).choose (2 * k) := by
  have h1 := generalizedEulerian_neg_one_natCast_eq_factorial_mul_card_words (R := ℤ)
    (by decide : 1 ≤ 2) n k
  norm_num at h1
  rw [generalizedEulerian_neg_one_two_one (R := ℤ) n k] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (by exact_mod_cast h1.symm)

/-- Exact binomial count of binary words in $\{0, 1\}^n$ having $k$ descents when prefixed by
$s_0 = 0$ (i.e., ordinary unprefixed descents): equals $\binom{n+1}{2k+1}$. -/
theorem card_binaryWords_prefixedZero_descentCount (n k : ℕ) :
    (Finset.univ.filter fun s : Fin n → Fin 2 ↦ prefixedWordDescentCount 0 s = k).card =
      (n + 1).choose (2 * k + 1) := by
  have h1 := generalizedEulerian_neg_one_natCast_eq_factorial_mul_card_words (R := ℤ)
    (le_refl 2) n k
  norm_num at h1
  rw [generalizedEulerian_neg_one_two_two (R := ℤ) n k] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n) (by exact_mod_cast h1.symm)

end PrefixedWordCombinatorics

end Papers.arxiv_2308_10332
