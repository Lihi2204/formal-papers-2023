module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2304_11253.TransferSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Examples and Exact Rational Generating Functions

Verifies all concrete examples and exact bivariate rational generating functions from the paper
using the finite-state transfer-matrix system of `TransferSystem.lean`:

1. Three-letter alphabet examples (`A = Fin 3` representing `{1, 2, 3}`, forbidden set
   `{[0, 1, 2], [1, 0, 2]}`): dirty word, clean word, and Hamming neighbors of `[0, 0, 0]`.
2. Fibonacci words (`A = Fin 2`, forbidden set `{[1, 1]}`): length-3 enumeration, clean neighbor
   count and monomial weight of `[1, 0, 1, 0, 1]`, exact cardinality `Nat.fib (n + 2)` for all `n`,
   and the exact bivariate rational generating function of Klavžar–Mollard–Petkovšek and
   Ekhad–Zeilberger via the 3-state transfer system at `k = 2`.
3. Binary words avoiding `000` and `111` (`A = Fin 2`, forbidden set `{[0, 0, 0], [1, 1, 1]}`):
   exact bivariate rational generating function via the 10-state transfer system at `k = 4`.
4. Sharpness example demonstrating that `alphaDiff` can take negative values (`-1`), explaining why
   the intermediate transfer matrix takes entries in `LaurentPolynomial ℤ`.

## Main declarations

* `example3Forbidden`, `example_12212312_isDirty`, `example_111222333_isClean`,
  `example_neighbors_111`: concrete three-letter examples.
* `fibForbidden`, `fibonacciWords_three`, `fibonacci_ncn_10101`, `fibonacci_weight_10101`,
  `card_fibonacciWords`: Fibonacci-word combinatorics.
* `fibGFNum`, `fibGFDen`, `fibGF_mul_eq`, `fibGF_eq_mul_invOfUnit`: exact bivariate generating
  function for Fibonacci words.
* `noThreeSameForbidden`, `noThreeSameGFNum`, `noThreeSameGFDen`, `noThreeSameGF_mul_eq`,
  `noThreeSameGF_eq_mul_invOfUnit`: exact bivariate generating function for binary words avoiding
  `000` and `111`.
* `negAlphaForbidden`, `alphaDiff_neg_example`: concrete witness of negative `alphaDiff`.

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Line 93 (Dirty/clean words for `A = {1, 2, 3}`, `M = {123, 213}`): `example3Forbidden`,
    `example_12212312_isDirty`, `example_111222333_isClean`.
  * Lines 114–117 (Neighbors of `111` over `{1, 2, 3}`): `example_neighbors_111`.
  * Lines 67, 104, 178 (Fibonacci word count `F_{n+2}`, length-3 list, and `Weight(10101)`):
    `card_fibonacciWords`, `fibonacciWords_three`, `fibonacci_ncn_10101`, `fibonacci_weight_10101`.
  * Lines 57, 76 (Bivariate generating function for Fibonacci words): `fibGFNum`, `fibGFDen`,
    `fibGF_mul_eq`, `fibGF_eq_mul_invOfUnit`.
  * Lines 148–154 (Bivariate generating function avoiding `000` and `111`): `noThreeSameForbidden`,
    `noThreeSameGFNum`, `noThreeSameGFDen`, `noThreeSameGF_mul_eq`,
    `noThreeSameGF_eq_mul_invOfUnit`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators

/-! ### Private computational and algebraic helpers -/

section Helpers

private def allBinWords : ℕ → Finset (List (Fin 2))
  | 0 => {[]}
  | n + 1 => (allBinWords n).image (0 :: ·) ∪ (allBinWords n).image (1 :: ·)

private theorem mem_allBinWords (n : ℕ) (w : List (Fin 2)) :
    w ∈ allBinWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allBinWords, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBinWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;> simp
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons a u =>
        have hu : u.length = n := by simpa using hlen
        fin_cases a
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

private theorem cleanWordsOfLength_bin_eq (M : Finset (List (Fin 2))) (n : ℕ) :
    cleanWordsOfLength M n = (allBinWords n).filter (fun w ↦ ∀ m ∈ M, ¬ (m <:+: w)) := by
  ext w
  rw [mem_cleanWordsOfLength, isClean_iff, Finset.mem_filter, mem_allBinWords]

private theorem cleanNeighborCount_eq_card_filter {A : Type*} [Fintype A] [DecidableEq A]
    (M : Finset (List A)) (u : List A) :
    cleanNeighborCount M u =
      ∑ i : Fin u.length,
        (Finset.univ.filter (fun b : A ↦ b ≠ u[i] ∧ ∀ m ∈ M, ¬ (m <:+: u.set i b))).card := by
  rw [cleanNeighborCount_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  simp only [isClean_iff]

private theorem neighbors_eq_image {A : Type*} [Fintype A] [DecidableEq A] (u : List A) :
    neighbors u =
      ((Finset.univ : Finset (Fin u.length × A)).filter (fun p ↦ p.2 ≠ u[p.1])).image
        (fun p ↦ u.set p.1 p.2) := by
  ext v
  simp only [mem_neighbors, isNeighbor_iff_set, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, b, hb, h⟩ ↦ ⟨i, b, hb, h.symm⟩, fun ⟨i, b, hb, h⟩ ↦ ⟨i, b, hb, h.symm⟩⟩

private theorem laurent_T_natCast (k : ℕ) :
    (LaurentPolynomial.T (k : ℤ) : LaurentPolynomial ℤ) =
      (LaurentPolynomial.T (1 : ℤ)) ^ k := by
  induction k with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [Nat.cast_succ, LaurentPolynomial.T_add, ih, pow_succ]

private theorem powerSeries_C_T_natCast (k : ℕ) :
    (PowerSeries.C (LaurentPolynomial.T (k : ℤ)) : PowerSeries (LaurentPolynomial ℤ)) =
      (PowerSeries.C (LaurentPolynomial.T (1 : ℤ))) ^ k := by
  rw [laurent_T_natCast, map_pow]

private theorem coeff_X_pow_mul_C_T_pow (m k n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ m *
          (PowerSeries.C (LaurentPolynomial.T (1 : ℤ))) ^ k) =
      if n = m then LaurentPolynomial.T (k : ℤ) else 0 := by
  rw [mul_comm, ← powerSeries_C_T_natCast, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private theorem toLaurentPS_prefixBaseTerm {A : Type*} [Fintype A] [DecidableEq A]
    (M : Finset (List A)) (v : List A) :
    toLaurentPS ℤ (prefixBaseTerm M (fun _ ↦ (1 : ℤ)) v) =
      (PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ v.length *
        (PowerSeries.C (LaurentPolynomial.T (1 : ℤ))) ^ cleanNeighborCount M v := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_toLaurentPS, coeff_prefixBaseTerm, coeff_X_pow_mul_C_T_pow]
  split_ifs with h₁ h₂ h₂
  · simp [wordLetterWeight_ones, Polynomial.toLaurent_X_pow]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

private theorem toLaurentPS_shortWordsPS {A : Type*} [Fintype A] [DecidableEq A]
    (M : Finset (List A)) (k : ℕ) :
    toLaurentPS ℤ (shortWordsPS M (fun _ ↦ (1 : ℤ)) k) =
      ∑ i ∈ Finset.range k,
        ∑ w ∈ cleanWordsOfLength M i,
          (PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ i *
            (PowerSeries.C (LaurentPolynomial.T (1 : ℤ))) ^ cleanNeighborCount M w := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_toLaurentPS, coeff_shortWordsPS, map_sum]
  simp_rw [map_sum, coeff_X_pow_mul_C_T_pow]
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte, map_sum]
    rw [Finset.sum_eq_single n]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [wordLetterWeight_ones, Polynomial.toLaurent_X_pow]
    · intro i _ hin
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [Ne.symm hin]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hnk) hnot
  · simp only [hnk, ↓reduceIte, map_zero]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    have hilt : i < k := Finset.mem_range.mp hi
    have hne : n ≠ i := by omega
    simp [hne]

private theorem sum_const_ncn {M : Finset (List (Fin 2))} {i c : ℕ}
    (h : ∀ w ∈ cleanWordsOfLength M i, cleanNeighborCount M w = c) :
    (∑ w ∈ cleanWordsOfLength M i,
        (PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) ^ i *
          (PowerSeries.C (LaurentPolynomial.T (1 : ℤ))) ^ cleanNeighborCount M w) =
      ((cleanWordsOfLength M i).card : PowerSeries (LaurentPolynomial ℤ)) *
        PowerSeries.X ^ i * PowerSeries.C (LaurentPolynomial.T (1 : ℤ)) ^ c := by
  rw [Finset.sum_congr rfl (fun w hw ↦ by rw [h w hw]), Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem sum_cleanState_transfer {A : Type*} [Fintype A] [DecidableEq A]
    (M : Finset (List A)) {k : ℕ} (hk1 : 1 ≤ k) (u : CleanState M k)
    (U : List A → PowerSeries (LaurentPolynomial ℤ)) :
    (∑ w : CleanState M k,
        PowerSeries.X * PowerSeries.C (transferMatrix M (fun _ ↦ (1 : ℤ)) hk1 u w) * U w.1) =
      ∑ a : A,
        if IsClean M (u.1 ++ [a]) then
          PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u.1 a)) *
            U (u.1.tail ++ [a])
        else 0 := by
  have hne_u : u.1 ≠ [] := cleanState_ne_nil hk1 u
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_of_ne (p := fun w : CleanState M k ↦
      IsClean M (u.1 ++ [w.1.getLast (cleanState_ne_nil hk1 w)]) ∧
        u.1.tail ++ [w.1.getLast (cleanState_ne_nil hk1 w)] = w.1)]
  · refine Finset.sum_bij
      (fun w _ ↦ w.1.getLast (cleanState_ne_nil hk1 w))
      ?_ ?_ ?_ ?_
    · intro w hw
      have hcond := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1⟩
    · intro w₁ hw₁ w₂ hw₂ hlast
      have hc1 := (Finset.mem_filter.mp hw₁).2.2
      have hc2 := (Finset.mem_filter.mp hw₂).2.2
      exact Subtype.ext (hc1.symm.trans (by rw [hlast]; exact hc2))
    · intro a ha
      have hva : IsClean M (u.1 ++ [a]) := (Finset.mem_filter.mp ha).2
      have hmem : u.1.tail ++ [a] ∈ cleanWordsOfLength M k := by
        rw [mem_cleanWordsOfLength]
        have hlen : u.1.length = k := (mem_cleanWordsOfLength.mp u.2).1
        refine ⟨by simp [hlen]; omega, ?_⟩
        exact hva.of_isSuffix (by
          cases hu : u.1 with
          | nil => exact absurd hu hne_u
          | cons c u' => simp)
      refine ⟨⟨u.1.tail ++ [a], hmem⟩, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa using hva
      · simp
    · intro w hw
      have hcond := (Finset.mem_filter.mp hw).2
      rw [transferMatrix_apply]
      simp [hcond.1, hcond.2]
  · intro w _ hne
    by_contra hnot
    apply hne
    rw [transferMatrix_apply]
    simp [hnot]

private theorem bin_step_eq (M : Finset (List (Fin 2)))
    (Q : PowerSeries (LaurentPolynomial ℤ))
    (U : List (Fin 2) → PowerSeries (LaurentPolynomial ℤ))
    (u : List (Fin 2)) (ncn : ℕ) (b0 b1 : Bool) (a0 a1 : ℤ)
    (hncn : cleanNeighborCount M u = ncn)
    (hc0 : IsClean M (u ++ [0]) ↔ b0 = true)
    (hc1 : IsClean M (u ++ [1]) ↔ b1 = true)
    (ha0 : b0 = true → alphaDiff M u 0 = a0)
    (ha1 : b1 = true → alphaDiff M u 1 = a1)
    (heq : U u = Q * (PowerSeries.X ^ u.length *
        PowerSeries.C (LaurentPolynomial.T (1 : ℤ)) ^ ncn) +
      ((if b0 then PowerSeries.X * PowerSeries.C (LaurentPolynomial.T a0) * U (u.tail ++ [0])
        else 0) +
       (if b1 then PowerSeries.X * PowerSeries.C (LaurentPolynomial.T a1) * U (u.tail ++ [1])
        else 0))) :
    U u = Q * (PowerSeries.X ^ u.length *
        PowerSeries.C (LaurentPolynomial.T (1 : ℤ)) ^ cleanNeighborCount M u) +
      ((if IsClean M (u ++ [0]) then
          PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u 0)) *
            U (u.tail ++ [0])
        else 0) +
       (if IsClean M (u ++ [1]) then
          PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u 1)) *
            U (u.tail ++ [1])
        else 0)) := by
  rw [hncn]
  have ht0 :
      (if IsClean M (u ++ [0]) then
        PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u 0)) * U (u.tail ++ [0])
       else 0) =
      if b0 then PowerSeries.X * PowerSeries.C (LaurentPolynomial.T a0) * U (u.tail ++ [0])
      else 0 := by
    cases b0
    · have hfalse : ¬ IsClean M (u ++ [0]) := by rw [hc0]; decide
      simp [hfalse]
    · have htrue : IsClean M (u ++ [0]) := hc0.mpr rfl
      simp [htrue, ha0 rfl]
  have ht1 :
      (if IsClean M (u ++ [1]) then
        PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u 1)) * U (u.tail ++ [1])
       else 0) =
      if b1 then PowerSeries.X * PowerSeries.C (LaurentPolynomial.T a1) * U (u.tail ++ [1])
      else 0 := by
    cases b1
    · have hfalse : ¬ IsClean M (u ++ [1]) := by rw [hc1]; decide
      simp [hfalse]
    · have htrue : IsClean M (u ++ [1]) := hc1.mpr rfl
      simp [htrue, ha1 rfl]
  rw [ht0, ht1]
  exact heq

private theorem scaled_total_eq_of_transfer {A : Type*} [Fintype A] [DecidableEq A]
    (M : Finset (List A)) {k : ℕ} (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2)
    (QPS NPS : PowerSeries (Polynomial ℤ))
    (U : List A → PowerSeries (LaurentPolynomial ℤ))
    (hU : ∀ u : CleanState M k,
      U u.1 = toLaurentPS ℤ QPS * toLaurentPS ℤ (prefixBaseTerm M (fun _ ↦ (1 : ℤ)) u.1) +
        ∑ a : A,
          if IsClean M (u.1 ++ [a]) then
            PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff M u.1 a)) *
              U (u.1.tail ++ [a])
          else 0)
    (hsum : toLaurentPS ℤ QPS * toLaurentPS ℤ (shortWordsPS M (fun _ ↦ (1 : ℤ)) k) +
        ∑ v ∈ cleanWordsOfLength M k, U v = toLaurentPS ℤ NPS) :
    QPS * weightedCleanWordPS M (fun _ ↦ (1 : ℤ)) = NPS := by
  have hsol : ∀ u : CleanState M k,
      toLaurentPS ℤ QPS * toLaurentPS ℤ (weightedCleanWordPrefixPS M (fun _ ↦ (1 : ℤ)) u.1) =
        U u.1 := by
    refine transferSystem_scaled_unique
      (transferMatrix M (fun _ ↦ (1 : ℤ)) hk1)
      (fun u ↦ toLaurentPS ℤ (prefixBaseTerm M (fun _ ↦ (1 : ℤ)) u.1))
      (fun u ↦ toLaurentPS ℤ (weightedCleanWordPrefixPS M (fun _ ↦ (1 : ℤ)) u.1))
      (fun u ↦ U u.1)
      (toLaurentPS ℤ QPS)
      (fun u ↦ transferMatrix_system M (fun _ ↦ (1 : ℤ)) hk1 h2m u)
      (fun u ↦ by rw [sum_cleanState_transfer M hk1 u U]; exact hU u)
  apply toLaurentPS_injective ℤ
  rw [map_mul, weightedCleanWordPS_eq_short_add_sum M (fun _ ↦ (1 : ℤ)) k, map_add, map_sum,
    mul_add, Finset.mul_sum]
  have hpref :
      (∑ v ∈ cleanWordsOfLength M k,
        toLaurentPS ℤ QPS * toLaurentPS ℤ (weightedCleanWordPrefixPS M (fun _ ↦ (1 : ℤ)) v)) =
      ∑ v ∈ cleanWordsOfLength M k, U v := by
    rw [← Finset.sum_attach (cleanWordsOfLength M k),
      ← Finset.sum_attach (cleanWordsOfLength M k)]
    refine Finset.sum_congr rfl fun v _ ↦ hsol v
  rw [hpref]
  exact hsum

private theorem eq_mul_invOfUnit_of_mul_eq {φ ψ f : MvPowerSeries (Fin 2) ℤ} (u : ℤˣ)
    (hu : MvPowerSeries.constantCoeff φ = u) (hmul : φ * f = ψ) :
    f = ψ * φ.invOfUnit u := by
  calc
    f = 1 * f := (one_mul f).symm
    _ = (φ.invOfUnit u * φ) * f := by rw [MvPowerSeries.invOfUnit_mul φ u hu]
    _ = φ.invOfUnit u * (φ * f) := mul_assoc _ _ _
    _ = φ.invOfUnit u * ψ := by rw [hmul]
    _ = ψ * φ.invOfUnit u := mul_comm _ _

end Helpers

/-! ### Section 1: Concrete three-letter examples -/

section ConcreteExamples

/-- Forbidden substring set `{[0, 1, 2], [1, 0, 2]}` over `Fin 3`, representing `{123, 213}`
over `{1, 2, 3}` in zero-based indexing. -/
def example3Forbidden : Finset (List (Fin 3)) :=
  {[(0 : Fin 3), 1, 2], [1, 0, 2]}

theorem example3Forbidden_def :
    example3Forbidden = {[(0 : Fin 3), 1, 2], [1, 0, 2]} := by
  rfl

/-- The word `12212312` (zero-based `[0, 1, 1, 0, 1, 2, 0, 1]`) is dirty for `{123, 213}`. -/
theorem example_12212312_isDirty :
    IsDirty example3Forbidden [0, 1, 1, 0, 1, 2, 0, 1] := by
  rw [isDirty_iff, example3Forbidden_def]
  decide

/-- The word `111222333` (zero-based `[0, 0, 0, 1, 1, 1, 2, 2, 2]`) is clean for `{123, 213}`. -/
theorem example_111222333_isClean :
    IsClean example3Forbidden [0, 0, 0, 1, 1, 1, 2, 2, 2] := by
  rw [isClean_iff, example3Forbidden_def]
  decide

/-- The Hamming-distance-1 neighbors of `111` (zero-based `[0, 0, 0]`) over `Fin 3`. -/
theorem example_neighbors_111 :
    neighbors ([0, 0, 0] : List (Fin 3)) =
      {[1, 0, 0], [2, 0, 0], [0, 1, 0], [0, 2, 0], [0, 0, 1], [0, 0, 2]} := by
  rw [neighbors_eq_image]
  decide

end ConcreteExamples

/-! ### Section 2: Fibonacci words and their bivariate generating function -/

section FibonacciWords

/-- Forbidden substring set `{[1, 1]}` defining binary Fibonacci words. -/
def fibForbidden : Finset (List (Fin 2)) :=
  {[(1 : Fin 2), 1]}

theorem fibForbidden_def : fibForbidden = {[(1 : Fin 2), 1]} := by
  rfl

/-- The five Fibonacci words of length `3`. -/
theorem fibonacciWords_three :
    cleanWordsOfLength fibForbidden 3 =
      {[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [1, 0, 1]} := by
  rw [cleanWordsOfLength_bin_eq, fibForbidden_def]
  decide

/-- The Fibonacci word `[1, 0, 1, 0, 1]` has exactly `3` clean neighbors. -/
theorem fibonacci_ncn_10101 :
    cleanNeighborCount fibForbidden [1, 0, 1, 0, 1] = 3 := by
  rw [cleanNeighborCount_eq_card_filter, fibForbidden_def]
  decide

/-- The monomial weight of `[1, 0, 1, 0, 1]` is `x^5 y^3`. -/
theorem fibonacci_weight_10101 :
    cleanWordWeight fibForbidden [1, 0, 1, 0, 1] =
      MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 3 := by
  rw [cleanWordWeight_def, fibonacci_ncn_10101]
  rfl

private theorem fib_maxLen : ∀ p ∈ fibForbidden, p.length ≤ 2 := by
  intro p hp
  rw [fibForbidden_def, Finset.mem_singleton] at hp
  subst hp
  decide

private theorem isClean_fib_cons_zero (w : List (Fin 2)) :
    IsClean fibForbidden (0 :: w) ↔ IsClean fibForbidden w := by
  rw [isClean_cons_iff fib_maxLen]
  have htake : IsClean fibForbidden ((0 :: w).take 2) := by
    rw [isClean_iff, fibForbidden_def]
    cases w with
    | nil => decide
    | cons b u =>
      simp only [List.take_succ_cons, List.take_zero]
      fin_cases b <;> decide
  exact ⟨And.left, fun h ↦ ⟨h, htake⟩⟩

private theorem isClean_fib_cons_one_zero (w : List (Fin 2)) :
    IsClean fibForbidden (1 :: 0 :: w) ↔ IsClean fibForbidden w := by
  rw [isClean_cons_iff fib_maxLen, isClean_fib_cons_zero]
  have htake : IsClean fibForbidden ((1 :: 0 :: w).take 2) := by
    rw [isClean_iff, fibForbidden_def]
    simp only [List.take_succ_cons, List.take_zero]
    decide
  exact ⟨And.left, fun h ↦ ⟨h, htake⟩⟩

private theorem cleanWordsOfLength_fib_add_two (n : ℕ) :
    cleanWordsOfLength fibForbidden (n + 2) =
      (cleanWordsOfLength fibForbidden (n + 1)).image (0 :: ·) ∪
        (cleanWordsOfLength fibForbidden n).image (fun w ↦ 1 :: 0 :: w) := by
  ext w
  simp only [mem_cleanWordsOfLength, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hlen, hcl⟩
    cases w with
    | nil => simp at hlen
    | cons a u =>
      fin_cases a
      · refine Or.inl ⟨u, ⟨by simpa using hlen, (isClean_fib_cons_zero u).mp hcl⟩, rfl⟩
      · cases u with
        | nil => simp at hlen
        | cons b v =>
          fin_cases b
          · exact Or.inr ⟨v, ⟨by simpa using hlen, (isClean_fib_cons_one_zero v).mp hcl⟩, rfl⟩
          · exfalso
            have hmem : ([(1 : Fin 2), 1] : List (Fin 2)) ∈ fibForbidden := by
              rw [fibForbidden_def]; exact Finset.mem_singleton_self _
            exact (isClean_iff.mp hcl) [1, 1] hmem ⟨[], v, rfl⟩
  · rintro (⟨u, ⟨hu, hcl⟩, rfl⟩ | ⟨v, ⟨hv, hcl⟩, rfl⟩)
    · exact ⟨by simpa using hu, (isClean_fib_cons_zero u).mpr hcl⟩
    · exact ⟨by simpa using hv, (isClean_fib_cons_one_zero v).mpr hcl⟩

/-- There are `Nat.fib (n + 2)` Fibonacci words of length `n`. -/
theorem card_fibonacciWords (n : ℕ) :
    (cleanWordsOfLength fibForbidden n).card = Nat.fib (n + 2) := by
  have hpair : ∀ m : ℕ,
      (cleanWordsOfLength fibForbidden m).card = Nat.fib (m + 2) ∧
      (cleanWordsOfLength fibForbidden (m + 1)).card = Nat.fib (m + 3) := by
    intro m
    induction m with
    | zero =>
      constructor
      · have h0 : cleanWordsOfLength fibForbidden 0 = {[]} := by
          rw [cleanWordsOfLength_bin_eq, fibForbidden_def]; decide
        rw [h0]
        rfl
      · have h1 : cleanWordsOfLength fibForbidden 1 = {[0], [1]} := by
          rw [cleanWordsOfLength_bin_eq, fibForbidden_def]; decide
        rw [h1]
        rfl
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [cleanWordsOfLength_fib_add_two m]
      have hdisj : Disjoint
          ((cleanWordsOfLength fibForbidden (m + 1)).image (0 :: ·))
          ((cleanWordsOfLength fibForbidden m).image (fun w ↦ 1 :: 0 :: w)) := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨v, _, heq⟩
        simp at heq
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2),
        ih.1, ih.2]
      have hfib : Nat.fib (m + 1 + 3) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := m + 2)
      omega
  exact (hpair n).1

/-- Numerator `-(x^2 y^2 - x^2 y - x y - 1)` of the Fibonacci-word generating function. -/
noncomputable def fibGFNum : MvPolynomial (Fin 2) ℤ :=
  -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * MvPolynomial.X 1 - 1)

theorem fibGFNum_def :
    fibGFNum =
      -(MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1 - 1) := by
  rfl

/-- Denominator `x^3 y^2 - x^3 y - x^2 y - x y + 1` of the Fibonacci-word generating function. -/
noncomputable def fibGFDen : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 -
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1 + 1

theorem fibGFDen_def :
    fibGFDen =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 -
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1 + 1 := by
  rfl

private theorem fib_cleanWords_zero : cleanWordsOfLength fibForbidden 0 = {[]} := by
  rw [cleanWordsOfLength_bin_eq, fibForbidden_def]; decide

private theorem fib_cleanWords_one : cleanWordsOfLength fibForbidden 1 = {[0], [1]} := by
  rw [cleanWordsOfLength_bin_eq, fibForbidden_def]; decide

private theorem fib_cleanWords_two :
    cleanWordsOfLength fibForbidden 2 = {[0, 0], [0, 1], [1, 0]} := by
  rw [cleanWordsOfLength_bin_eq, fibForbidden_def]; decide

private noncomputable def fibDenPS : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X;
  x ^ 3 * y ^ 2 - x ^ 3 * y - x ^ 2 * y - x * y + 1

private noncomputable def fibNumPS : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X;
  -(x ^ 2 * y ^ 2 - x ^ 2 * y - x * y - 1)

private noncomputable def fibStateU (w : List (Fin 2)) : PowerSeries (LaurentPolynomial ℤ) :=
  let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1);
  match w with
  | [0, 0] => -x ^ 2 * y ^ 2 * (x ^ 2 * y - x ^ 2 - x - 1)
  | [0, 1] => -x ^ 2 * y * (x * y - x - 1)
  | [1, 0] => -x ^ 2 * y * (x ^ 2 * y ^ 2 - x ^ 2 * y - x * y - 1)
  | _ => 0

private theorem fib_ps_mul_eq :
    fibDenPS * weightedCleanWordPS fibForbidden (fun _ ↦ (1 : ℤ)) = fibNumPS := by
  have hmax : maxForbiddenLen fibForbidden = 2 := by
    rw [maxForbiddenLen_def, fibForbidden_def]; decide
  have h2m : 2 * maxForbiddenLen fibForbidden ≤ 2 + 2 := by omega
  let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X
  let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1)
  have hQ : toLaurentPS ℤ fibDenPS = x ^ 3 * y ^ 2 - x ^ 3 * y - x ^ 2 * y - x * y + 1 := by
    simp [fibDenPS, x, y]
  have hN : toLaurentPS ℤ fibNumPS = -(x ^ 2 * y ^ 2 - x ^ 2 * y - x * y - 1) := by
    simp [fibNumPS, x, y]
  refine scaled_total_eq_of_transfer fibForbidden (by decide : 1 ≤ 2) h2m fibDenPS fibNumPS
    fibStateU ?_ ?_
  · intro u
    have hu : u.1 = [0, 0] ∨ u.1 = [0, 1] ∨ u.1 = [1, 0] := by
      have hmem : u.1 ∈ ({[0, 0], [0, 1], [1, 0]} : Finset (List (Fin 2))) :=
        fib_cleanWords_two ▸ u.2
      simpa using hmem
    rw [Fin.sum_univ_two, toLaurentPS_prefixBaseTerm, hQ]
    rcases hu with h | h | h <;> rw [h]
    · refine bin_step_eq _ _ _ _ 2 true true 1 1
        (by rw [cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
          cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
          cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
          List.nil_append, ↓reduceIte, fibStateU, x, y]; ring)
    · refine bin_step_eq _ _ _ _ 1 true false 0 0
        (by rw [cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
          cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (fun h ↦ absurd h (by decide))
        (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
          List.nil_append, ↓reduceIte, Bool.false_eq_true, LaurentPolynomial.T_zero, map_one,
          fibStateU, x, y]; ring)
    · refine bin_step_eq _ _ _ _ 1 true true 0 1
        (by rw [cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (by rw [isClean_iff, fibForbidden_def]; decide)
        (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
          cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
          cleanNeighborCount_eq_card_filter, fibForbidden_def]; decide)
        (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
          List.nil_append, ↓reduceIte, LaurentPolynomial.T_zero, map_one, fibStateU, x, y]; ring)
  · rw [toLaurentPS_shortWordsPS, Finset.sum_range_succ, Finset.sum_range_one, hQ, hN]
    have hs0 : (∑ w ∈ cleanWordsOfLength fibForbidden 0,
        x ^ 0 * y ^ cleanNeighborCount fibForbidden w) = 1 := by
      rw [fib_cleanWords_zero]; simp [x, y]
    have hs1 : (∑ w ∈ cleanWordsOfLength fibForbidden 1,
        x ^ 1 * y ^ cleanNeighborCount fibForbidden w) = 2 * x * y := by
      have h1 : ∀ w ∈ cleanWordsOfLength fibForbidden 1, cleanNeighborCount fibForbidden w = 1 := by
        rw [fib_cleanWords_one]
        simp_rw [cleanNeighborCount_eq_card_filter, fibForbidden_def]
        decide
      rw [show (∑ w ∈ cleanWordsOfLength fibForbidden 1,
          x ^ 1 * y ^ cleanNeighborCount fibForbidden w) =
          ((cleanWordsOfLength fibForbidden 1).card : PowerSeries (LaurentPolynomial ℤ)) *
            x ^ 1 * y ^ 1 from sum_const_ncn h1, fib_cleanWords_one]
      norm_num
    rw [hs0, hs1, fib_cleanWords_two]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      List.cons.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true, or_self,
      not_false_eq_true, fibStateU, x, y]
    ring

/-- Polynomial-relation form of the Klavžar–Mollard–Petkovšek / Ekhad–Zeilberger bivariate
generating function for Fibonacci words. -/
theorem fibGF_mul_eq :
    (fibGFDen : MvPowerSeries (Fin 2) ℤ) * cleanWordGF fibForbidden =
      (fibGFNum : MvPowerSeries (Fin 2) ℤ) := by
  have h := congrArg (bivariateToMv ℤ) fib_ps_mul_eq
  rw [map_mul, bivariateToMv_weightedCleanWordPS] at h
  have hD : bivariateToMv ℤ fibDenPS = (fibGFDen : MvPowerSeries (Fin 2) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, fibDenPS, fibGFDen]
    simp only [map_add, map_sub, map_mul, map_pow, map_one,
      bivariateToMv_X, bivariateToMv_C_X,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have hN : bivariateToMv ℤ fibNumPS = (fibGFNum : MvPowerSeries (Fin 2) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, fibNumPS, fibGFNum]
    simp only [map_sub, map_mul, map_neg, map_pow, map_one,
      bivariateToMv_X, bivariateToMv_C_X,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  rwa [hD, hN] at h

/-- Explicit rational-function form of the Fibonacci-word bivariate generating function. -/
theorem fibGF_eq_mul_invOfUnit :
    cleanWordGF fibForbidden =
      (fibGFNum : MvPowerSeries (Fin 2) ℤ) *
        (fibGFDen : MvPowerSeries (Fin 2) ℤ).invOfUnit 1 := by
  refine eq_mul_invOfUnit_of_mul_eq 1 ?_ fibGF_mul_eq
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, fibGFDen]
  simp only [map_add, map_sub, map_mul, map_pow, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    MvPowerSeries.constantCoeff_X]
  norm_num

end FibonacciWords

/-! ### Section 3: Binary words avoiding `000` and `111` -/

section NoThreeSame

/-- Forbidden substring set `{[0, 0, 0], [1, 1, 1]}` over `Fin 2`. -/
def noThreeSameForbidden : Finset (List (Fin 2)) :=
  {[(0 : Fin 2), 0, 0], [1, 1, 1]}

theorem noThreeSameForbidden_def :
    noThreeSameForbidden = {[(0 : Fin 2), 0, 0], [1, 1, 1]} := by
  rfl

/-- Numerator of the bivariate generating function for binary words avoiding `000` and `111`. -/
noncomputable def noThreeSameGFNum : MvPolynomial (Fin 2) ℤ :=
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0;
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1;
  2 * x ^ 5 * y ^ 4 - 4 * x ^ 5 * y ^ 3 + 2 * x ^ 5 * y ^ 2 - 2 * x ^ 4 * y ^ 3 +
    4 * x ^ 4 * y ^ 2 - 2 * x ^ 4 * y - y ^ 2 * x ^ 3 + 2 * x ^ 3 * y - 4 * x ^ 2 * y ^ 2 -
    x ^ 3 + 2 * x ^ 2 * y + x ^ 2 - 2 * x * y + x - 1

theorem noThreeSameGFNum_def :
    noThreeSameGFNum =
      2 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 4 -
        4 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 3 +
        2 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 2 -
        2 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 +
        4 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 -
        2 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 -
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 +
        2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 -
        4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 0 ^ 3 + 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 - 1 := by
  rfl

/-- Denominator `y^2 x^3 - x^3 + x^2 + x - 1` of the generating function for `{000, 111}`. -/
noncomputable def noThreeSameGFDen : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 +
    MvPolynomial.X 0 - 1

theorem noThreeSameGFDen_def :
    noThreeSameGFDen =
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0 ^ 2 +
        MvPolynomial.X 0 - 1 := by
  rfl

private theorem nts_cleanWords_zero : cleanWordsOfLength noThreeSameForbidden 0 = {[]} := by
  rw [cleanWordsOfLength_bin_eq, noThreeSameForbidden_def]; decide

private theorem nts_cleanWords_one :
    cleanWordsOfLength noThreeSameForbidden 1 = {[0], [1]} := by
  rw [cleanWordsOfLength_bin_eq, noThreeSameForbidden_def]; decide

private theorem nts_cleanWords_two :
    cleanWordsOfLength noThreeSameForbidden 2 = {[0, 0], [0, 1], [1, 0], [1, 1]} := by
  rw [cleanWordsOfLength_bin_eq, noThreeSameForbidden_def]; decide

private theorem nts_cleanWords_three :
    cleanWordsOfLength noThreeSameForbidden 3 =
      {[0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0]} := by
  rw [cleanWordsOfLength_bin_eq, noThreeSameForbidden_def]; decide

private theorem nts_cleanWords_four :
    cleanWordsOfLength noThreeSameForbidden 4 =
      {[0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 1, 0],
       [1, 0, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [1, 1, 0, 0], [1, 1, 0, 1]} := by
  rw [cleanWordsOfLength_bin_eq, noThreeSameForbidden_def]; decide

private noncomputable def ntsDenPS : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X;
  y ^ 2 * x ^ 3 - x ^ 3 + x ^ 2 + x - 1

private noncomputable def ntsNumPS : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X;
  2 * x ^ 5 * y ^ 4 - 4 * x ^ 5 * y ^ 3 + 2 * x ^ 5 * y ^ 2 - 2 * x ^ 4 * y ^ 3 +
    4 * x ^ 4 * y ^ 2 - 2 * x ^ 4 * y - y ^ 2 * x ^ 3 + 2 * x ^ 3 * y - 4 * x ^ 2 * y ^ 2 -
    x ^ 3 + 2 * x ^ 2 * y + x ^ 2 - 2 * x * y + x - 1

private noncomputable def ntsStateU (w : List (Fin 2)) : PowerSeries (LaurentPolynomial ℤ) :=
  let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X;
  let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1);
  match w with
  | [0, 0, 1, 0] | [1, 1, 0, 1] => -x ^ 6 * y ^ 4 + x ^ 6 * y ^ 3 - x ^ 5 * y ^ 4 - x ^ 4 * y ^ 3
  | [0, 0, 1, 1] | [1, 1, 0, 0] => -x ^ 6 * y ^ 3 + x ^ 6 * y ^ 2 - x ^ 4 * y ^ 2
  | [0, 1, 0, 0] | [1, 0, 1, 1] => -x ^ 6 * y ^ 4 + x ^ 6 * y ^ 3 - x ^ 4 * y ^ 3
  | [0, 1, 0, 1] | [1, 0, 1, 0] => -x ^ 6 * y ^ 3 + x ^ 6 * y ^ 2 - x ^ 5 * y ^ 3 - x ^ 4 * y ^ 2
  | [0, 1, 1, 0] | [1, 0, 0, 1] => -x ^ 6 * y ^ 4 + x ^ 6 * y ^ 2 - x ^ 5 * y ^ 3 - x ^ 4 * y ^ 2
  | _ => 0

private theorem nts_state_eq_of_clean (u : List (Fin 2))
    (hu : u ∈ cleanWordsOfLength noThreeSameForbidden 4) :
    let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X;
    let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1);
    ntsStateU u =
      (y ^ 2 * x ^ 3 - x ^ 3 + x ^ 2 + x - 1) *
        (x ^ u.length * y ^ cleanNeighborCount noThreeSameForbidden u) +
      ((if IsClean noThreeSameForbidden (u ++ [0]) then
          PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff noThreeSameForbidden u 0)) *
            ntsStateU (u.tail ++ [0])
        else 0) +
       (if IsClean noThreeSameForbidden (u ++ [1]) then
          PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (alphaDiff noThreeSameForbidden u 1)) *
            ntsStateU (u.tail ++ [1])
        else 0)) := by
  intro x y
  rw [nts_cleanWords_four] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine bin_step_eq _ _ _ _ 3 true true 1 1
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 true false 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun h ↦ absurd h (by decide))
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, Bool.false_eq_true, LaurentPolynomial.T_zero, map_one,
        ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 3 false true 0 1
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun h ↦ absurd h (by decide))
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, Bool.false_eq_true, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 true true 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, LaurentPolynomial.T_zero, map_one, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 true true 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, LaurentPolynomial.T_zero, map_one, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 true true 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, LaurentPolynomial.T_zero, map_one, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 true true 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, LaurentPolynomial.T_zero, map_one, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 3 true false 1 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun h ↦ absurd h (by decide))
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, Bool.false_eq_true, ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 2 false true 0 0
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun h ↦ absurd h (by decide))
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, Bool.false_eq_true, LaurentPolynomial.T_zero, map_one,
        ntsStateU, x, y]; ring)
  · refine bin_step_eq _ _ _ _ 3 true true 1 1
      (by rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (by rw [isClean_iff, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (fun _ ↦ by rw [alphaDiff_def, cleanNeighborCount_eq_card_filter,
        cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide)
      (by simp only [List.length_cons, List.length_nil, List.tail_cons, List.cons_append,
        List.nil_append, ↓reduceIte, ntsStateU, x, y]; ring)

private theorem nts_shortWords_eval :
    let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X;
    let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1);
    toLaurentPS ℤ (shortWordsPS noThreeSameForbidden (fun _ ↦ (1 : ℤ)) 4) =
      1 + 2 * x * y + 4 * x ^ 2 * y ^ 2 + 6 * x ^ 3 * y ^ 2 := by
  intro x y
  rw [toLaurentPS_shortWordsPS, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs0 : (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 0,
      x ^ 0 * y ^ cleanNeighborCount noThreeSameForbidden w) = 1 := by
    rw [nts_cleanWords_zero]; simp [x, y]
  have hs1 : (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 1,
      x ^ 1 * y ^ cleanNeighborCount noThreeSameForbidden w) = 2 * x * y := by
    have h1 : ∀ w ∈ cleanWordsOfLength noThreeSameForbidden 1,
        cleanNeighborCount noThreeSameForbidden w = 1 := by
      rw [nts_cleanWords_one]
      simp_rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide
    rw [show (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 1,
        x ^ 1 * y ^ cleanNeighborCount noThreeSameForbidden w) =
        ((cleanWordsOfLength noThreeSameForbidden 1).card : PowerSeries (LaurentPolynomial ℤ)) *
          x ^ 1 * y ^ 1 from sum_const_ncn h1, nts_cleanWords_one]
    norm_num
  have hs2 : (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 2,
      x ^ 2 * y ^ cleanNeighborCount noThreeSameForbidden w) = 4 * x ^ 2 * y ^ 2 := by
    have h2 : ∀ w ∈ cleanWordsOfLength noThreeSameForbidden 2,
        cleanNeighborCount noThreeSameForbidden w = 2 := by
      rw [nts_cleanWords_two]
      simp_rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide
    rw [show (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 2,
        x ^ 2 * y ^ cleanNeighborCount noThreeSameForbidden w) =
        ((cleanWordsOfLength noThreeSameForbidden 2).card : PowerSeries (LaurentPolynomial ℤ)) *
          x ^ 2 * y ^ 2 from sum_const_ncn h2, nts_cleanWords_two]
    norm_num
  have hs3 : (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 3,
      x ^ 3 * y ^ cleanNeighborCount noThreeSameForbidden w) = 6 * x ^ 3 * y ^ 2 := by
    have h3 : ∀ w ∈ cleanWordsOfLength noThreeSameForbidden 3,
        cleanNeighborCount noThreeSameForbidden w = 2 := by
      rw [nts_cleanWords_three]
      simp_rw [cleanNeighborCount_eq_card_filter, noThreeSameForbidden_def]; decide
    rw [show (∑ w ∈ cleanWordsOfLength noThreeSameForbidden 3,
        x ^ 3 * y ^ cleanNeighborCount noThreeSameForbidden w) =
        ((cleanWordsOfLength noThreeSameForbidden 3).card : PowerSeries (LaurentPolynomial ℤ)) *
          x ^ 3 * y ^ 2 from sum_const_ncn h3, nts_cleanWords_three]
    norm_num
  rw [hs0, hs1, hs2, hs3]

private theorem nts_ps_mul_eq :
    ntsDenPS * weightedCleanWordPS noThreeSameForbidden (fun _ ↦ (1 : ℤ)) = ntsNumPS := by
  have hmax : maxForbiddenLen noThreeSameForbidden = 3 := by
    rw [maxForbiddenLen_def, noThreeSameForbidden_def]; decide
  have h2m : 2 * maxForbiddenLen noThreeSameForbidden ≤ 4 + 2 := by omega
  let x : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.X
  let y : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.C (LaurentPolynomial.T 1)
  have hQ : toLaurentPS ℤ ntsDenPS = y ^ 2 * x ^ 3 - x ^ 3 + x ^ 2 + x - 1 := by
    simp [ntsDenPS, x, y]
  have hN : toLaurentPS ℤ ntsNumPS =
      2 * x ^ 5 * y ^ 4 - 4 * x ^ 5 * y ^ 3 + 2 * x ^ 5 * y ^ 2 - 2 * x ^ 4 * y ^ 3 +
        4 * x ^ 4 * y ^ 2 - 2 * x ^ 4 * y - y ^ 2 * x ^ 3 + 2 * x ^ 3 * y - 4 * x ^ 2 * y ^ 2 -
        x ^ 3 + 2 * x ^ 2 * y + x ^ 2 - 2 * x * y + x - 1 := by
    simp [ntsNumPS, x, y, map_ofNat]
  refine scaled_total_eq_of_transfer noThreeSameForbidden (by decide : 1 ≤ 4) h2m ntsDenPS ntsNumPS
    ntsStateU ?_ ?_
  · intro u
    rw [Fin.sum_univ_two, toLaurentPS_prefixBaseTerm, hQ]
    exact nts_state_eq_of_clean u.1 u.2
  · rw [nts_shortWords_eval, nts_cleanWords_four, hQ, hN]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      List.cons.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true, or_self,
      not_false_eq_true, ntsStateU, x, y]
    ring

/-- Polynomial-relation form of the bivariate generating function for binary words avoiding `000`
and `111`. -/
theorem noThreeSameGF_mul_eq :
    (noThreeSameGFDen : MvPowerSeries (Fin 2) ℤ) * cleanWordGF noThreeSameForbidden =
      (noThreeSameGFNum : MvPowerSeries (Fin 2) ℤ) := by
  have h := congrArg (bivariateToMv ℤ) nts_ps_mul_eq
  rw [map_mul, bivariateToMv_weightedCleanWordPS] at h
  have hD : bivariateToMv ℤ ntsDenPS = (noThreeSameGFDen : MvPowerSeries (Fin 2) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ntsDenPS, noThreeSameGFDen]
    simp only [map_add, map_sub, map_mul, map_pow, map_one,
      bivariateToMv_X, bivariateToMv_C_X,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have hN : bivariateToMv ℤ ntsNumPS = (noThreeSameGFNum : MvPowerSeries (Fin 2) ℤ) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ntsNumPS, noThreeSameGFNum]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      bivariateToMv_X, bivariateToMv_C_X,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  rwa [hD, hN] at h

/-- Explicit rational-function form of the bivariate generating function for binary words avoiding
`000` and `111`. -/
theorem noThreeSameGF_eq_mul_invOfUnit :
    cleanWordGF noThreeSameForbidden =
      (noThreeSameGFNum : MvPowerSeries (Fin 2) ℤ) *
        (noThreeSameGFDen : MvPowerSeries (Fin 2) ℤ).invOfUnit (-1) := by
  refine eq_mul_invOfUnit_of_mul_eq (-1) ?_ noThreeSameGF_mul_eq
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, noThreeSameGFDen]
  simp only [map_add, map_sub, map_mul, map_pow, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    MvPowerSeries.constantCoeff_X]
  norm_num

end NoThreeSame

/-! ### Section 4: Sharpness example with negative `alphaDiff` -/

section NegativeAlphaDiff

/-- Forbidden substring set `{[0, 0, 0], [1, 0, 1]}` witnessing negative values of `alphaDiff`. -/
def negAlphaForbidden : Finset (List (Fin 2)) :=
  {[(0 : Fin 2), 0, 0], [1, 0, 1]}

theorem negAlphaForbidden_def :
    negAlphaForbidden = {[(0 : Fin 2), 0, 0], [1, 0, 1]} := by
  rfl

/-- Explicit witness that `alphaDiff` can be negative: for `M = {[0, 0, 0], [1, 0, 1]}`, deleting
the leading letter of `[1, 0, 0, 1, 1]` increases the number of clean neighbors from `1` to `2`,
giving `alphaDiff M [1, 0, 0, 1] 1 = -1`. -/
theorem alphaDiff_neg_example :
    alphaDiff negAlphaForbidden [1, 0, 0, 1] 1 = -1 := by
  rw [alphaDiff_def, cleanNeighborCount_eq_card_filter, cleanNeighborCount_eq_card_filter,
    negAlphaForbidden_def]
  decide

end NegativeAlphaDiff

end Papers.arxiv_2304_11253
