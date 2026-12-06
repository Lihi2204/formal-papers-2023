module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions and Elementary Bounds for $k$-Generalized Lucas Numbers

This module defines the $k$-generalized Lucas numbers $L_n^{(k)}$, the largest prime factor
function $P(m)$ with $P(0) = P(\pm 1) = 1$, the characteristic polynomial
$\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j$, its dominant real root $\alpha(k)$, and the
coefficient rational function $f_k(x) = \frac{x - 1}{2 + (k + 1)(x - 2)}$, together with the
elementary inequalities in Section 2.1 of Batte and Luca (`arXiv:2311.13047`).
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2311_13047

/-! ### $k$-Generalized Lucas Numbers -/

/-- Natural-number $k$-generalized Lucas sequence $L_n^{(k)}$ for $n \ge 0$, with $L_0^{(k)} = 2$,
$L_1^{(k)} = 1$, and $L_{m+2}^{(k)} = \sum_{j=0}^{\min(k-1, m+1)} L_{m+1-j}^{(k)}$. -/
def genLucasNat (k n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | 1 => 1
  | m + 2 => ∑ j ∈ range k, if j ≤ m + 1 then genLucasNat k (m + 1 - j) else 0

@[simp]
theorem genLucasNat_zero (k : ℕ) : genLucasNat k 0 = 2 := by
  rw [genLucasNat]

@[simp]
theorem genLucasNat_one (k : ℕ) : genLucasNat k 1 = 1 := by
  rw [genLucasNat]

theorem genLucasNat_succ_succ (k m : ℕ) :
    genLucasNat k (m + 2) =
      ∑ j ∈ range k, if j ≤ m + 1 then genLucasNat k (m + 1 - j) else 0 := by
  rw [genLucasNat]

theorem genLucasNat_eq_sum_of_le {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    genLucasNat k n = ∑ j ∈ range k, genLucasNat k (n - 1 - j) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [genLucasNat_succ_succ]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := mem_range.mp hj
  exact ite_eq_left (by omega)

/-- Integer-indexed $k$-generalized Lucas numbers $(L_n^{(k)})_{n \ge 2 - k}$, extended by $0$
for negative indices $2 - k \le n \le -1$ (and $n < 2 - k$). -/
def genLucas (k : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (genLucasNat k n.toNat : ℤ) else 0

@[simp]
theorem genLucas_zero (k : ℕ) : genLucas k 0 = 2 := by
  simp [genLucas]

@[simp]
theorem genLucas_one (k : ℕ) : genLucas k 1 = 1 := by
  simp [genLucas]

theorem genLucas_neg {k : ℕ} {n : ℤ} (hn : n < 0) : genLucas k n = 0 := by
  simp [genLucas, not_le.mpr hn]

theorem genLucas_of_nonneg {k : ℕ} {n : ℤ} (hn : 0 ≤ n) :
    genLucas k n = (genLucasNat k n.toNat : ℤ) :=
  ite_eq_left hn

@[simp]
theorem genLucas_natCast (k n : ℕ) : genLucas k (n : ℤ) = (genLucasNat k n : ℤ) := by
  simp [genLucas]

theorem genLucasNat_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 < genLucasNat k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [genLucasNat_succ_succ]
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, mem_range.mpr hk, ?_⟩
      simp [ih (m + 1) (by omega)]

theorem genLucas_nonneg (k : ℕ) (n : ℤ) : 0 ≤ genLucas k n := by
  rcases le_or_gt 0 n with hn | hn
  · rw [genLucas_of_nonneg hn]
    exact Nat.cast_nonneg _
  · rw [genLucas_neg hn]

theorem genLucas_pos_of_nonneg {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : 0 ≤ n) : 0 < genLucas k n := by
  rw [genLucas_of_nonneg hn]
  exact Nat.cast_pos.mpr (genLucasNat_pos hk n.toNat)

/-- Recurrence relation $L_n^{(k)} = \sum_{j=1}^k L_{n - j}^{(k)}$ for all $n \ge 2$. -/
theorem genLucas_recurrence (k : ℕ) {n : ℤ} (hn : 2 ≤ n) :
    genLucas k n = ∑ j ∈ Icc (1 : ℤ) k, genLucas k (n - j) := by
  lift n to ℕ using (by omega)
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [genLucas_natCast, genLucasNat_succ_succ]
    let f : ℕ ↪ ℤ :=
      ⟨fun j : ℕ ↦ (j : ℤ) + 1, fun a b h ↦ Int.ofNat.inj (add_right_cancel h)⟩
    have hf : ∀ j : ℕ, f j = (j : ℤ) + 1 := fun _ ↦ rfl
    have himg : Icc (1 : ℤ) k = (range k).map f := by
      ext x
      simp only [mem_Icc, mem_map, mem_range, hf]
      constructor
      · rintro ⟨hx1, hxk⟩
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x - 1)
        refine ⟨j, ?_, ?_⟩
        · exact_mod_cast (by omega : (j : ℤ) < k)
        · omega
      · rintro ⟨j, hj, rfl⟩
        change 1 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 ≤ k
        omega
    rw [himg, sum_map, Nat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hf]
    split_ifs with hj
    · have heq : ((m + 2 : ℕ) : ℤ) - ((j : ℤ) + 1) = ((m + 1 - j : ℕ) : ℤ) := by omega
      rw [heq, genLucas_natCast]
    · have hneg : ((m + 2 : ℕ) : ℤ) - ((j : ℤ) + 1) < 0 := by omega
      rw [genLucas_neg hneg, Nat.cast_zero]

/-- Two-term difference recurrence $L_{n+1}^{(k)} + [k \le n] L_{n-k}^{(k)} = 2 L_n^{(k)}$
for $n \ge 2$ and $k \ge 1$. -/
theorem genLucasNat_succ_eq_two_mul_sub {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    genLucasNat k (n + 1) + (if k ≤ n then genLucasNat k (n - k) else 0) =
      2 * genLucasNat k n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases n with _ | _ | m
  · omega
  · omega
  · rw [genLucasNat_succ_succ, genLucasNat_succ_succ]
    set S1 : ℕ := ∑ j ∈ range k', if j ≤ m + 1 then genLucasNat (k' + 1) (m + 1 - j) else 0
    set tail : ℕ := if k' ≤ m + 1 then genLucasNat (k' + 1) (m + 1 - k') else 0
    have hsplit :
        (∑ j ∈ range (k' + 1), if j ≤ m + 2 then genLucasNat (k' + 1) (m + 2 - j) else 0) =
          genLucasNat (k' + 1) (m + 2) + S1 := by
      rw [sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · rfl
    have hsplit2 :
        (∑ j ∈ range (k' + 1), if j ≤ m + 1 then genLucasNat (k' + 1) (m + 1 - j) else 0) =
          S1 + tail :=
      sum_range_succ _ k'
    have htail :
        (if k' + 1 ≤ m + 2 then genLucasNat (k' + 1) (m + 2 - (k' + 1)) else 0) = tail := by
      dsimp only [tail]
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · rfl
    rw [hsplit, hsplit2, htail]
    rw [genLucasNat_succ_succ (k' + 1) m, hsplit2]
    ring

/-- Explicit formula `\eqref{eq2.2}`: $L_n^{(k)} = 3 \cdot 2^{n - 2}$ for all $2 \le n \le k$. -/
theorem genLucasNat_eq_three_mul_two_pow {k n : ℕ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    genLucasNat k n = 3 * 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [genLucasNat_succ_succ, sum_range_succ', sum_range_succ']
      have htail : (∑ x ∈ range k',
          if x + 1 + 1 ≤ 1 then genLucasNat (k' + 2) (1 - (x + 1 + 1)) else 0) = 0 := by
        refine sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
      rw [htail]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      have hmk : m ≤ k := by omega
      have h1 : 1 ≤ k := by omega
      have hrec := genLucasNat_succ_eq_two_mul_sub h1 hm2
      have hnot : ¬ (k ≤ m) := by omega
      rw [ite_eq_right hnot, add_zero, ih m (by omega) hm2 hmk] at hrec
      rw [hrec, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
      ring

theorem genLucas_eq_three_mul_two_pow {k : ℕ} {n : ℤ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    genLucas k n = 3 * 2 ^ (n - 2).toNat := by
  lift n to ℕ using (by omega)
  rw [genLucas_natCast, genLucasNat_eq_three_mul_two_pow (by omega) (by omega)]
  have hto : ((n : ℤ) - 2).toNat = n - 2 := by omega
  rw [hto]
  norm_cast

/-- Boundary value $L_{k+1}^{(k)} = 3 \cdot 2^{k - 1} - 2$ for all $k \ge 2$. -/
theorem genLucasNat_succ_self {k : ℕ} (hk : 2 ≤ k) :
    genLucasNat k (k + 1) = 3 * 2 ^ (k - 1) - 2 := by
  have hrec := genLucasNat_succ_eq_two_mul_sub (by omega : 1 ≤ k) hk
  rw [ite_eq_left le_rfl, Nat.sub_self, genLucasNat_zero,
    genLucasNat_eq_three_mul_two_pow hk le_rfl] at hrec
  have hpow : 2 * (3 * 2 ^ (k - 2)) = 3 * 2 ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    ring
  omega

/-- Strict upper bound `\eqref{eq:32}`: $L_n^{(k)} < 3 \cdot 2^{n - 2}$ for all $k \ge 2$ and
$n \ge k + 1$. -/
theorem genLucasNat_lt_three_mul_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    genLucasNat k n < 3 * 2 ^ (n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn_gt
    · rw [genLucasNat_succ_self hk]
      have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have hexp : k + 1 - 2 = k - 1 := by omega
      rw [hexp]
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm_ge : k + 1 ≤ m := by omega
      have hrec := genLucasNat_succ_eq_two_mul_sub (by omega : 1 ≤ k) (by omega : 2 ≤ m)
      have hpos_tail : 0 < if k ≤ m then genLucasNat k (m - k) else 0 := by
        rw [ite_eq_left (by omega)]
        exact genLucasNat_pos (by omega : 1 ≤ k) (m - k)
      have ihm := ih m (by omega) hm_ge
      have hpow : 2 * (3 * 2 ^ (m - 2)) = 3 * 2 ^ (m + 1 - 2) := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
        ring
      omega

theorem genLucas_lt_three_mul_two_pow {k : ℕ} {n : ℤ} (hk : 2 ≤ k) (hn : (k : ℤ) + 1 ≤ n) :
    genLucas k n < 3 * 2 ^ (n - 2).toNat := by
  lift n to ℕ using (by omega)
  rw [genLucas_natCast]
  have hto : ((n : ℤ) - 2).toNat = n - 2 := by omega
  rw [hto]
  exact_mod_cast genLucasNat_lt_three_mul_two_pow hk (by omega)

/-! ### Largest Prime Factor -/

/-- Largest prime factor $P(n)$ of a natural number $n$, with $P(0) = P(1) = 1$. -/
def largestPrimeFactorNat (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

/-- Largest prime factor $P(m)$ of an integer $m$, with $P(0) = P(\pm 1) = 1$. -/
def largestPrimeFactor (m : ℤ) : ℕ :=
  largestPrimeFactorNat m.natAbs

@[simp]
theorem largestPrimeFactorNat_zero : largestPrimeFactorNat 0 = 1 := by
  simp [largestPrimeFactorNat]

@[simp]
theorem largestPrimeFactorNat_one : largestPrimeFactorNat 1 = 1 := by
  simp [largestPrimeFactorNat]

@[simp]
theorem largestPrimeFactor_zero : largestPrimeFactor 0 = 1 := by
  simp [largestPrimeFactor]

@[simp]
theorem largestPrimeFactor_one : largestPrimeFactor 1 = 1 := by
  simp [largestPrimeFactor]

@[simp]
theorem largestPrimeFactor_neg_one : largestPrimeFactor (-1) = 1 := by
  simp [largestPrimeFactor]

theorem largestPrimeFactorNat_pos (n : ℕ) : 0 < largestPrimeFactorNat n := by
  unfold largestPrimeFactorNat
  split_ifs with h
  · exact (Nat.prime_of_mem_primeFactors (max'_mem _ h)).pos
  · exact one_pos

theorem largestPrimeFactor_pos (m : ℤ) : 0 < largestPrimeFactor m :=
  largestPrimeFactorNat_pos m.natAbs

theorem le_largestPrimeFactorNat_of_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    p ≤ largestPrimeFactorNat n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  have hne : n.primeFactors.Nonempty := ⟨p, hmem⟩
  rw [largestPrimeFactorNat, dite_eq_left hne]
  exact le_max' _ _ hmem

theorem largestPrimeFactorNat_prime {n : ℕ} (hn : 2 ≤ n) : (largestPrimeFactorNat n).Prime := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hne : n.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  rw [largestPrimeFactorNat, dite_eq_left hne]
  exact Nat.prime_of_mem_primeFactors (max'_mem _ hne)

theorem largestPrimeFactorNat_dvd {n : ℕ} (hn : 2 ≤ n) : largestPrimeFactorNat n ∣ n := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hne : n.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  rw [largestPrimeFactorNat, dite_eq_left hne]
  exact Nat.dvd_of_mem_primeFactors (max'_mem _ hne)

theorem primeFactors_subset_Iic_largestPrimeFactorNat (n : ℕ) :
    ∀ p ∈ n.primeFactors, p ≤ largestPrimeFactorNat n := by
  intro p hp
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  rw [largestPrimeFactorNat, dite_eq_left hne]
  exact le_max' _ _ hp

theorem largestPrimeFactorNat_le_iff {n B : ℕ} (hn : n ≠ 0) (hB : 1 ≤ B) :
    largestPrimeFactorNat n ≤ B ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B := by
  constructor
  · intro hle p hp hd
    exact (le_largestPrimeFactorNat_of_dvd hp hn hd).trans hle
  · intro h
    unfold largestPrimeFactorNat
    split_ifs with hne
    · refine max'_le _ hne B fun p hp ↦ ?_
      exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    · exact hB

/-- In the range $2 \le n \le k$, $P(L_n^{(k)}) = 3$. -/
theorem largestPrimeFactor_genLucas_of_le {k : ℕ} {n : ℤ} (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    largestPrimeFactor (genLucas k n) = 3 := by
  rw [genLucas_eq_three_mul_two_pow hn2 hnk, largestPrimeFactor]
  set m := (n - 2).toNat
  have habs : ((3 * 2 ^ m : ℤ)).natAbs = 3 * 2 ^ m := by exact_mod_cast rfl
  rw [habs]
  have hne : 3 * 2 ^ m ≠ 0 := by positivity
  apply le_antisymm
  · rw [largestPrimeFactorNat_le_iff hne (by decide)]
    intro p hp hd
    rcases hp.dvd_mul.mp hd with hd3 | hd2
    · exact Nat.le_of_dvd (by decide) hd3
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd2)
      omega
  · exact le_largestPrimeFactorNat_of_dvd Nat.prime_three hne (dvd_mul_right 3 _)

/-! ### Characteristic Polynomial $\Psi_k$, Dominant Root $\alpha(k)$, and $f_k$ -/

/-- Characteristic polynomial $\Psi_k(X) = X^k - \sum_{j=0}^{k-1} X^j \in \mathbb{Z}[X]$. -/
noncomputable def charPoly (k : ℕ) : ℤ[X] :=
  X ^ k - ∑ j ∈ range k, X ^ j

theorem charPoly_def (k : ℕ) : charPoly k = X ^ k - ∑ j ∈ range k, X ^ j := rfl

theorem degree_charPoly {k : ℕ} (_hk : 1 ≤ k) : (charPoly k).degree = k := by
  rw [charPoly_def]
  have hlt : (∑ j ∈ range k, (X ^ j : ℤ[X])).degree < (X ^ k : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ ?_
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]

theorem natDegree_charPoly (k : ℕ) : (charPoly k).natDegree = k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [charPoly_def]
  · exact natDegree_eq_of_degree_eq_some (degree_charPoly (Nat.pos_of_ne_zero hk))

theorem monic_charPoly (k : ℕ) : (charPoly k).Monic := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [charPoly_def]
  · rw [Monic, leadingCoeff, natDegree_charPoly, charPoly_def, coeff_sub, coeff_X_pow_self]
    have hcoeff : (∑ j ∈ range k, (X ^ j : ℤ[X])).coeff k = 0 := by
      rw [← lcoeff_apply, map_sum]
      exact sum_eq_zero fun j hj ↦ by
        rw [lcoeff_apply, coeff_X_pow]
        exact ite_eq_right (mem_range.mp hj).ne.symm
    rw [hcoeff, sub_zero]

theorem charPoly_ne_zero (k : ℕ) : charPoly k ≠ 0 :=
  (monic_charPoly k).ne_zero

theorem charPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) : (charPoly k).eval 0 = -1 := by
  rw [charPoly_def, eval_sub, eval_X_pow, zero_pow (by omega), zero_sub]
  have hsum : (∑ j ∈ range k, (X ^ j : ℤ[X])).eval 0 = 1 := by
    rw [← coe_evalRingHom, map_sum]
    rw [← Nat.sub_add_cancel hk, sum_range_succ']
    simp
  rw [hsum]

/-- Fundamental polynomial identity $(X - 1)\Psi_k(X) = X^{k+1} - 2 X^k + 1$. -/
theorem X_sub_one_mul_charPoly (k : ℕ) :
    (X - 1) * charPoly k = X ^ (k + 1) - 2 * X ^ k + 1 := by
  rw [charPoly_def, mul_sub]
  have hgeom : (X - 1) * ∑ j ∈ range k, (X ^ j : ℤ[X]) = X ^ k - 1 := by
    rw [mul_comm, geom_sum_mul]
  rw [hgeom, sub_mul, one_mul, ← pow_succ']
  ring

theorem aeval_charPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} {x : R}
    (hx : x ≠ 1) : aeval x (charPoly k) = 0 ↔ x ^ (k + 1) - 2 * x ^ k + 1 = 0 := by
  have h := congrArg (aeval x) (X_sub_one_mul_charPoly k)
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one, aeval_X] at h
  rw [← h, mul_eq_zero, sub_eq_zero, or_iff_right hx]

private lemma bernoulli_one_sub {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have hx_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih hx_nn
    nlinarith [sq_nonneg x]

private lemma one_sub_inv_two_pow_lt_half {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / 2 < (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · norm_num
  · have hge : (1 : ℝ) - (k : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ k :=
      bernoulli_one_sub (pow_le_one₀ (by positivity) (by norm_num)) k
    have h2k : 2 * k + 1 ≤ 2 ^ k := by
      clear hge
      induction k, hk3 using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
        omega
    have hlt : (k : ℝ) * (2 : ℝ)⁻¹ ^ k < 1 / 2 := by
      have h2k' : (2 * k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k
      rw [inv_pow, inv_eq_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

lemma exists_root_charPoly_Ioo {k : ℕ} (hk : 2 ≤ k) :
    ∃ α ∈ Set.Ioo (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2, aeval α (charPoly k) = 0 := by
  let P : ℝ[X] := (charPoly k).map (Int.castRingHom ℝ)
  let a : ℝ := 2 * (1 - (2 : ℝ)⁻¹ ^ k)
  have ha1 : 1 < a := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
      rw [inv_pow, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    dsimp [a]
    linarith
  have ha2 : a < 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    dsimp [a]
    linarith
  have hPa : P.eval a < 0 := by
    have hmul : (a - 1) * P.eval a = a ^ (k + 1) - 2 * a ^ k + 1 := by
      have h := congrArg (eval a)
        (congrArg (Polynomial.map (Int.castRingHom ℝ)) (X_sub_one_mul_charPoly k))
      simpa [P] using h
    have hval : a ^ (k + 1) - 2 * a ^ k + 1 = 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
      have ha_sub : a - 2 = -2 * (2 : ℝ)⁻¹ ^ k := by dsimp [a]; ring
      calc a ^ (k + 1) - 2 * a ^ k + 1
          = a ^ k * (a - 2) + 1 := by ring
        _ = (2 * (1 - (2 : ℝ)⁻¹ ^ k)) ^ k * (-2 * (2 : ℝ)⁻¹ ^ k) + 1 := by rw [ha_sub]
        _ = 1 - 2 * ((2 * (2 : ℝ)⁻¹) ^ k * (1 - (2 : ℝ)⁻¹ ^ k) ^ k) := by
            rw [mul_pow, mul_pow]
            ring
        _ = 1 - 2 * (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
            rw [mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    have hneg : a ^ (k + 1) - 2 * a ^ k + 1 < 0 := by
      rw [hval]
      linarith [one_sub_inv_two_pow_lt_half hk]
    nlinarith
  have hP2 : 0 < P.eval 2 := by
    have hmul : ((2 : ℝ) - 1) * P.eval 2 = (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 := by
      have h := congrArg (eval 2)
        (congrArg (Polynomial.map (Int.castRingHom ℝ)) (X_sub_one_mul_charPoly k))
      simpa [P] using h
    have hval : (2 : ℝ) ^ (k + 1) - 2 * (2 : ℝ) ^ k + 1 = 1 := by ring
    linarith
  have hivt := intermediate_value_Ioo ha2.le P.continuous.continuousOn
  obtain ⟨α, hα_mem, hα_eval⟩ := hivt (Set.mem_Ioo.mpr ⟨hPa, hP2⟩)
  refine ⟨α, hα_mem, ?_⟩
  simpa [P, aeval_def, eval₂_eq_eval_map] using hα_eval

/-- Dominant real root $\alpha(k)$ of $\Psi_k(X)$ for $k \ge 2$ (defaulting to `2` for $k < 2$). -/
noncomputable def dominantRoot (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (exists_root_charPoly_Ioo hk) else 2

/-- Interval bound `\eqref{eq2.3}`: $2(1 - 2^{-k}) < \alpha(k) < 2$ for all $k \ge 2$. -/
theorem dominantRoot_mem_Ioo {k : ℕ} (hk : 2 ≤ k) :
    dominantRoot k ∈ Set.Ioo (2 * (1 - (2 : ℝ)⁻¹ ^ k)) 2 := by
  rw [dominantRoot, dite_eq_left hk]
  exact (Classical.choose_spec (exists_root_charPoly_Ioo hk)).1

theorem two_mul_one_sub_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    2 * (1 - (2 : ℝ)⁻¹ ^ k) < dominantRoot k :=
  (dominantRoot_mem_Ioo hk).1

theorem dominantRoot_lt_two {k : ℕ} (hk : 2 ≤ k) : dominantRoot k < 2 :=
  (dominantRoot_mem_Ioo hk).2

theorem one_lt_dominantRoot {k : ℕ} (hk : 2 ≤ k) : 1 < dominantRoot k := by
  have h1 := two_mul_one_sub_lt_dominantRoot hk
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk)
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
    rw [inv_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  linarith

theorem dominantRoot_pos {k : ℕ} (hk : 2 ≤ k) : 0 < dominantRoot k :=
  zero_lt_one.trans (one_lt_dominantRoot hk)

theorem aeval_dominantRoot {k : ℕ} (hk : 2 ≤ k) :
    aeval (dominantRoot k) (charPoly k) = 0 := by
  rw [dominantRoot, dite_eq_left hk]
  exact (Classical.choose_spec (exists_root_charPoly_Ioo hk)).2

theorem dominantRoot_pow_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    dominantRoot k ^ k = ∑ j ∈ range k, dominantRoot k ^ j := by
  have h := aeval_dominantRoot hk
  rw [charPoly_def, map_sub, map_pow, map_sum, aeval_X] at h
  simp only [map_pow, aeval_X] at h
  exact sub_eq_zero.mp h

theorem dominantRoot_pow_succ_eq {k : ℕ} (hk : 2 ≤ k) :
    dominantRoot k ^ (k + 1) = 2 * dominantRoot k ^ k - 1 := by
  have h := (aeval_charPoly_eq_zero_iff (one_lt_dominantRoot hk).ne').mp (aeval_dominantRoot hk)
  linarith

/-- Uniqueness of the positive real root of $\Psi_k$: any $x > 0$ with $\Psi_k(x) = 0$ equals
$\alpha(k)$. -/
theorem eq_dominantRoot_of_pos {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x)
    (hroot : aeval x (charPoly k) = 0) : x = dominantRoot k := by
  have hsum : ∀ y : ℝ, 0 < y → aeval y (charPoly k) = 0 →
      ∑ j ∈ range k, y⁻¹ ^ (j + 1) = 1 := by
    intro y hy hr
    have hyk : y ^ k = ∑ j ∈ range k, y ^ j := by
      rw [charPoly_def, map_sub, map_pow, map_sum, aeval_X] at hr
      simp only [map_pow, aeval_X] at hr
      exact sub_eq_zero.mp hr
    have hmul : y ^ k * ∑ j ∈ range k, y⁻¹ ^ (j + 1) = y ^ k := by
      calc y ^ k * ∑ j ∈ range k, y⁻¹ ^ (j + 1)
          = ∑ j ∈ range k, y ^ k * y⁻¹ ^ (j + 1) := mul_sum _ _ _
        _ = ∑ j ∈ range k, y ^ (k - 1 - j) := by
            refine sum_congr rfl fun j hj ↦ ?_
            have hj' : j < k := mem_range.mp hj
            have hadd : k - 1 - j + (j + 1) = k := by omega
            rw [inv_pow, inv_eq_one_div, mul_one_div, div_eq_iff (pow_ne_zero _ hy.ne'),
              ← pow_add, hadd]
        _ = ∑ j ∈ range k, y ^ j := sum_range_reflect (fun j ↦ y ^ j) k
        _ = y ^ k := hyk.symm
    exact mul_left_cancel₀ (pow_ne_zero k hy.ne') (hmul.trans (mul_one _).symm)
  have ha_pos := dominantRoot_pos hk
  have hx1 := hsum x hx hroot
  have ha1 := hsum (dominantRoot k) ha_pos (aeval_dominantRoot hk)
  rcases lt_trichotomy x (dominantRoot k) with hlt | rfl | hgt
  · have hlt_sum :
        ∑ j ∈ range k, (dominantRoot k)⁻¹ ^ (j + 1) < ∑ j ∈ range k, x⁻¹ ^ (j + 1) := by
      refine sum_lt_sum (fun j _ ↦ ?_) ⟨0, mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hx hlt.le) (j + 1)
      · simpa using inv_strictAnti₀ hx hlt
    linarith
  · rfl
  · have hlt_sum :
        ∑ j ∈ range k, x⁻¹ ^ (j + 1) < ∑ j ∈ range k, (dominantRoot k)⁻¹ ^ (j + 1) := by
      refine sum_lt_sum (fun j _ ↦ ?_) ⟨0, mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (by positivity) (inv_anti₀ ha_pos hgt.le) (j + 1)
      · simpa using inv_strictAnti₀ ha_pos hgt
    linarith

/-! ### Growth Bounds `\eqref{eq2.4}`, `\eqref{eq2.5}`, `\eqref{eq2.7}`, and `\eqref{eq2.8}` -/

private lemma three_mul_two_pow_le_two_mul_dominantRoot_pow {k n : ℕ} (hk : 2 ≤ k)
    (hn2 : 2 ≤ n) (hnk : n ≤ k) :
    (3 : ℝ) * 2 ^ (n - 2) ≤ 2 * dominantRoot k ^ n := by
  have ha_pos : 0 < dominantRoot k := dominantRoot_pos hk
  have ha_lb : 2 * (1 - (2 : ℝ)⁻¹ ^ n) < dominantRoot k := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hnk
    linarith [two_mul_one_sub_lt_dominantRoot hk]
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have ha15 : (3 : ℝ) / 2 < dominantRoot k := by
      have h2 : (2 : ℝ)⁻¹ ^ 2 = 1 / 4 := by norm_num
      linarith
    norm_num
    nlinarith
  · rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | hn4
    · have ha175 : (7 : ℝ) / 4 < dominantRoot k := by
        have h3 : (2 : ℝ)⁻¹ ^ 3 = 1 / 8 := by norm_num
        linarith
      norm_num
      nlinarith [sq_nonneg (dominantRoot k - 7 / 4)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hbern : (1 : ℝ) - ((m + 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (m + 2) ≤
          (1 - (2 : ℝ)⁻¹ ^ (m + 2)) ^ (m + 2) :=
        bernoulli_one_sub (pow_le_one₀ (by positivity) (by norm_num)) (m + 2)
      have hn_le : 4 * (m + 2) ≤ 2 ^ (m + 2) := by
        clear hbern ha_lb
        induction m, (by omega : 2 ≤ m) using Nat.le_induction with
        | base => decide
        | succ r hr ih =>
          have hpow : 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := pow_succ' 2 (r + 2)
          omega
      have hfrac : (3 : ℝ) / 4 ≤ (1 - (2 : ℝ)⁻¹ ^ (m + 2)) ^ (m + 2) := by
        have hn_le' : (4 * ((m + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (m + 2) := by exact_mod_cast hn_le
        have hle : ((m + 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (m + 2) ≤ 1 / 4 := by
          rw [inv_pow, inv_eq_one_div, mul_one_div,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      have hbase_nn : (0 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ (m + 2)) := by
        have hpow : (2 : ℝ)⁻¹ ^ (m + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      have hpow_lt : (2 * (1 - (2 : ℝ)⁻¹ ^ (m + 2))) ^ (m + 2) < dominantRoot k ^ (m + 2) :=
        pow_lt_pow_left₀ ha_lb hbase_nn (by omega)
      rw [mul_pow, show (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m by rw [pow_add]; ring] at hpow_lt
      have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      have h34 : (3 : ℝ) * (2 : ℝ) ^ m ≤
          2 * (4 * (2 : ℝ) ^ m * (1 - (2 : ℝ)⁻¹ ^ (m + 2)) ^ (m + 2)) := by
        nlinarith
      simp only [add_tsub_cancel_right]
      linarith

/-- Growth lower bound `\eqref{eq2.4}`: $\alpha(k)^{n - 1} \le L_n^{(k)}$ for all $k \ge 2$ and
$n \ge 1$. -/
theorem dominantRoot_pow_le_genLucas {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    dominantRoot k ^ (n - 1) ≤ (genLucasNat k n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rcases le_or_gt n k with hnk | hkn
      · rw [genLucasNat_eq_three_mul_two_pow hn2 hnk]
        push_cast
        have hlt : dominantRoot k ^ (n - 1) < (2 : ℝ) ^ (n - 1) :=
          pow_lt_pow_left₀ (dominantRoot_lt_two hk) (dominantRoot_pos hk).le (by omega)
        have hpow : (2 : ℝ) ^ (n - 1) ≤ 3 * (2 : ℝ) ^ (n - 2) := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by positivity
          linarith
        linarith
      · rw [genLucasNat_eq_sum_of_le (by omega : 1 ≤ k) hkn]
        push_cast
        have hge : ∑ j ∈ range k, dominantRoot k ^ (n - 2 - j) ≤
            ∑ j ∈ range k, (genLucasNat k (n - 1 - j) : ℝ) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj' := mem_range.mp hj
          have hm1 : 1 ≤ n - 1 - j := by omega
          have hmlt : n - 1 - j < n := by omega
          have him := ih (n - 1 - j) hmlt hm1
          rwa [show n - 1 - j - 1 = n - 2 - j by omega] at him
        have hsum_eq :
            ∑ j ∈ range k, dominantRoot k ^ (n - 2 - j) = dominantRoot k ^ (n - 1) := by
          rw [← sum_range_reflect (fun j ↦ dominantRoot k ^ (n - 2 - j)) k]
          have hcongr : ∀ j ∈ range k, dominantRoot k ^ (n - 2 - (k - 1 - j)) =
              dominantRoot k ^ (n - 1 - k) * dominantRoot k ^ j := by
            intro j hj
            have hj' := mem_range.mp hj
            rw [← pow_add]
            congr 1
            omega
          rw [sum_congr rfl hcongr, ← mul_sum, ← dominantRoot_pow_eq_sum hk, ← pow_add]
          congr 1
          omega
        linarith

/-- Growth upper bound `\eqref{eq2.4}`: $L_n^{(k)} \le 2 \alpha(k)^n$ for all $k \ge 2$ and
$n \ge 1$. -/
theorem genLucasNat_le_two_mul_dominantRoot_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (genLucasNat k n : ℝ) ≤ 2 * dominantRoot k ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [genLucasNat_one, Nat.cast_one, pow_one]
      linarith [one_lt_dominantRoot hk]
    · rcases le_or_gt n k with hnk | hkn
      · rw [genLucasNat_eq_three_mul_two_pow hn2 hnk]
        push_cast
        exact three_mul_two_pow_le_two_mul_dominantRoot_pow hk hn2 hnk
      · rw [genLucasNat_eq_sum_of_le (by omega : 1 ≤ k) hkn]
        push_cast
        have hle : ∑ j ∈ range k, (genLucasNat k (n - 1 - j) : ℝ) ≤
            ∑ j ∈ range k, 2 * dominantRoot k ^ (n - 1 - j) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj' := mem_range.mp hj
          exact ih (n - 1 - j) (by omega) (by omega)
        have hsum_eq :
            ∑ j ∈ range k, 2 * dominantRoot k ^ (n - 1 - j) = 2 * dominantRoot k ^ n := by
          rw [← mul_sum, ← sum_range_reflect (fun j ↦ dominantRoot k ^ (n - 1 - j)) k]
          have hcongr : ∀ j ∈ range k, dominantRoot k ^ (n - 1 - (k - 1 - j)) =
              dominantRoot k ^ (n - k) * dominantRoot k ^ j := by
            intro j hj
            have hj' := mem_range.mp hj
            rw [← pow_add]
            congr 1
            omega
          rw [sum_congr rfl hcongr, ← mul_sum, ← dominantRoot_pow_eq_sum hk, ← pow_add]
          congr 2
          omega
        linarith

theorem genLucas_le_two_mul_dominantRoot_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (genLucas k n : ℝ) ≤ 2 * dominantRoot k ^ n := by
  rw [genLucas_natCast]
  exact genLucasNat_le_two_mul_dominantRoot_pow hk hn

/-! ### Coefficient Function $f_k(x)$ and Bounds `\eqref{eq2.5}`, `\eqref{eq2.7}` -/

/-- Coefficient rational function $f_k(x) = \frac{x - 1}{2 + (k + 1)(x - 2)}$
from `\eqref{eq:fk}`. -/
def binetCoeff (k : ℕ) {R : Type*} [Field R] (x : R) : R :=
  (x - 1) / (2 + (k + 1 : R) * (x - 2))

theorem binetCoeff_def (k : ℕ) {R : Type*} [Field R] (x : R) :
    binetCoeff k x = (x - 1) / (2 + (k + 1 : R) * (x - 2)) := rfl

theorem two_add_mul_dominantRoot_sub_two_pos {k : ℕ} (hk : 2 ≤ k) :
    (0 : ℝ) < 2 + (k + 1 : ℝ) * (dominantRoot k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have ha : (3 : ℝ) / 2 < dominantRoot 2 := by
      have h := two_mul_one_sub_lt_dominantRoot (by decide : 2 ≤ 2)
      norm_num at h
      exact h
    norm_num
    linarith
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hlt : 2 - dominantRoot (k' + 1) < 2 * (2 : ℝ)⁻¹ ^ (k' + 1) := by
      linarith [two_mul_one_sub_lt_dominantRoot hk]
    have hk_le : k' + 2 ≤ 2 ^ k' := by
      clear hlt
      induction k', (by omega : 2 ≤ k') using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
        omega
    have hmul : ((k' + 1 : ℕ) + 1 : ℝ) * (2 - dominantRoot (k' + 1)) < 1 := by
      have h1 : ((k' + 1 : ℕ) + 1 : ℝ) * (2 - dominantRoot (k' + 1)) <
          ((k' + 1 : ℕ) + 1 : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (k' + 1)) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have h2 : ((k' + 1 : ℕ) + 1 : ℝ) * (2 * (2 : ℝ)⁻¹ ^ (k' + 1)) ≤ 1 := by
        have hk_le' : ((k' + 1 : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ k' := by exact_mod_cast hk_le
        have hpow2 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (k' + 1) = 1 / (2 : ℝ) ^ k' := by
          rw [inv_pow, pow_succ]
          field_simp
        rw [hpow2, mul_one_div, div_le_one (by positivity)]
        exact hk_le'
      linarith
    push_cast at hmul ⊢
    linarith

private lemma three_mul_sub_one_le_two_pow {k : ℕ} (hk : 3 ≤ k) : 3 * k - 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m : 8 ≤ 2 ^ m :=
      (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hm)
    calc 3 * (m + 1) - 1 = (3 * m - 1) + 3 := by omega
      _ ≤ 2 ^ m + 3 := Nat.add_le_add_right ih 3
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left (by omega) _
      _ = 2 ^ (m + 1) := by rw [pow_succ']; ring

/-- Bounds `\eqref{eq2.5}`: $\frac{1}{2} < f_k(\alpha(k)) < \frac{3}{4}$ for all $k \ge 2$. -/
theorem binetCoeff_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / 2 < binetCoeff k (dominantRoot k) ∧ binetCoeff k (dominantRoot k) < 3 / 4 := by
  rw [binetCoeff_def]
  set α := dominantRoot k
  set denom : ℝ := 2 + (k + 1 : ℝ) * (α - 2)
  have hden : 0 < denom := two_add_mul_dominantRoot_sub_two_pos hk
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]
    have hdiff : 2 * (α - 1) - 1 * denom = (k - 1 : ℝ) * (2 - α) := by
      simp only [denom]
      ring
    have hk1 : (0 : ℝ) < k - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have ha2 : 0 < 2 - α := sub_pos.mpr (dominantRoot_lt_two hk)
    linarith [mul_pos hk1 ha2]
  · rw [div_lt_div_iff₀ hden (by norm_num)]
    have hdiff : 3 * denom - 4 * (α - 1) = 2 - (3 * k - 1 : ℝ) * (2 - α) := by
      simp only [denom]
      ring
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have ha15 : (3 : ℝ) / 2 < α := by
        have h := two_mul_one_sub_lt_dominantRoot (by decide : 2 ≤ 2)
        norm_num at h
        exact h
      have ha_sq : α ^ 2 = α + 1 := by
        have h := dominantRoot_pow_eq_sum (by decide : 2 ≤ 2)
        rw [sum_range_succ, sum_range_one, pow_zero, pow_one] at h
        linarith
      have ha158 : (158 / 100 : ℝ) < α := by nlinarith
      have ha16 : (8 / 5 : ℝ) < α := by
        nlinarith [show (158 / 100 : ℝ) ^ 2 < α ^ 2 by nlinarith]
      norm_num [denom]
      linarith
    · have hlt : 2 - α < 2 * (2 : ℝ)⁻¹ ^ k := by
        linarith [two_mul_one_sub_lt_dominantRoot hk]
      have hk_le : 3 * k - 1 ≤ 2 ^ k := three_mul_sub_one_le_two_pow hk3
      have hmul : (3 * k - 1 : ℝ) * (2 - α) < 2 := by
        have hk_pos : (0 : ℝ) < 3 * k - 1 := by
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          linarith
        have h1 : (3 * k - 1 : ℝ) * (2 - α) < (3 * k - 1 : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) :=
          mul_lt_mul_of_pos_left hlt hk_pos
        have h2 : (3 * k - 1 : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) ≤ 2 := by
          have hk_le' : (3 * k - 1 : ℝ) ≤ (2 : ℝ) ^ k := by
            have hcast : ((3 * k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_le
            rw [Nat.cast_sub (by omega)] at hcast
            simpa using hcast
          rw [inv_pow, inv_eq_one_div, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
        linarith
      linarith

theorem binetCoeff_pos {k : ℕ} (hk : 2 ≤ k) : 0 < binetCoeff k (dominantRoot k) :=
  lt_trans (by norm_num) (binetCoeff_bounds hk).1

/-- Prime exponent bound `\eqref{eq2.7}`: if $p^e \mid L_n^{(k)}$ with $p$ prime and $n \ge 3$,
then $e < n + 1$. -/
theorem prime_pow_exponent_lt {k n p e : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (hp : p.Prime)
    (hdvd : p ^ e ∣ genLucasNat k n) : e < n + 1 := by
  have hpos : 0 < genLucasNat k n := genLucasNat_pos (by omega : 1 ≤ k) n
  have hle_val : p ^ e ≤ genLucasNat k n := Nat.le_of_dvd hpos hdvd
  have h2_le : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
  have h_real : ((2 : ℝ) ^ e) ≤ (genLucasNat k n : ℝ) := by exact_mod_cast (h2_le.trans hle_val)
  have h_ub : (genLucasNat k n : ℝ) ≤ 2 * dominantRoot k ^ n :=
    genLucasNat_le_two_mul_dominantRoot_pow hk (by omega)
  have h_dom : 2 * dominantRoot k ^ n < (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (dominantRoot_lt_two hk)
      (dominantRoot_pos hk).le (by omega)) zero_lt_two
  have h2_lt : (2 : ℝ) ^ e < (2 : ℝ) ^ (n + 1) := lt_of_le_of_lt (h_real.trans h_ub) h_dom
  have h2_nat : 2 ^ e < 2 ^ (n + 1) := by exact_mod_cast h2_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_nat

/-- Reciprocal logarithm bound `\eqref{eq2.8}`: $\frac{1}{\log \alpha(k)} < 2.1$
for all $k \ge 2$. -/
theorem inv_log_dominantRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    (Real.log (dominantRoot k))⁻¹ < 21 / 10 := by
  have hlog_gt : (10 : ℝ) / 21 < Real.log (dominantRoot k) := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have ha15 : (3 : ℝ) / 2 < dominantRoot 2 := by
        have h := two_mul_one_sub_lt_dominantRoot (by decide : 2 ≤ 2)
        norm_num at h
        exact h
      have ha_sq : dominantRoot 2 ^ 2 = dominantRoot 2 + 1 := by
        have h := dominantRoot_pow_eq_sum (by decide : 2 ≤ 2)
        rw [sum_range_succ, sum_range_one, pow_zero, pow_one] at h
        linarith
      have ha158 : (158 / 100 : ℝ) < dominantRoot 2 := by nlinarith
      have ha809 : (809 / 500 : ℝ) < dominantRoot 2 := by
        nlinarith [show (158 / 100 : ℝ) ^ 2 < dominantRoot 2 ^ 2 by nlinarith]
      have hlog_mono : Real.log (2 * (809 / 1000)) < Real.log (dominantRoot 2) :=
        Real.log_lt_log (by norm_num) (by linarith)
      have hlog_split :
          Real.log (2 * (809 / 1000 : ℝ)) = Real.log 2 + Real.log (1 - 191 / 1000) := by
        rw [Real.log_mul two_ne_zero (by norm_num)]
        norm_num
      have hseries := Real.abs_log_sub_add_sum_range_le (x := (191 : ℝ) / 1000)
        (by norm_num) 3
      have hlog_rem : -Real.log (1 - (191 : ℝ) / 1000) ≤
          (∑ i ∈ range 3, ((191 : ℝ) / 1000) ^ (i + 1) / (i + 1)) +
            |(191 : ℝ) / 1000| ^ 4 / (1 - |(191 : ℝ) / 1000|) := by
        linarith [(abs_le.mp hseries).1]
      have hnum : (∑ i ∈ range 3, ((191 : ℝ) / 1000) ^ (i + 1) / (i + 1)) +
          |(191 : ℝ) / 1000| ^ 4 / (1 - |(191 : ℝ) / 1000|) < 2138 / 10000 := by
        norm_num [sum_range_succ]
      linarith [Real.log_two_gt_d9]
    · have h74 : (7 : ℝ) / 4 < dominantRoot k := by
        have h1 := two_mul_one_sub_lt_dominantRoot hk
        have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (show 2 ^ 3 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk3)
        have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 / 8 := by
          rw [inv_pow, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h8
        linarith
      have hlog_mono : Real.log (7 / 4) < Real.log (dominantRoot k) :=
        Real.log_lt_log (by norm_num) h74
      have hlog74 : Real.log (7 / 4 : ℝ) = Real.log 2 - Real.log (8 / 7) := by
        rw [← Real.log_div two_ne_zero (by norm_num)]
        norm_num
      have hlog87 : Real.log (8 / 7 : ℝ) ≤ 1 / 7 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
      linarith [Real.log_two_gt_d9]
  rw [inv_lt_comm₀ (Real.log_pos (one_lt_dominantRoot hk)) (by norm_num)]
  linarith

end Papers.arxiv_2311_13047
