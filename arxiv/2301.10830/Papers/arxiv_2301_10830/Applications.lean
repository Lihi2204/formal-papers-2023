module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer J. Franks, Pamela E. Harris,
   Kimberly Harry, Jan Kretschmann, Megan Vance, "Counting Parking Sequences and Parking
   Assortments Through Permutations", arXiv:2301.10830, https://arxiv.org/abs/2301.10830.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10830.ParkingSequences
public import Papers.arxiv_2301_10830.ParkingAssortments
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Identity-Permutation Applications and Catalan-Difference Repair

This module formalizes the closing applications of Section 1 of *Counting Parking Sequences and
Parking Assortments Through Permutations* (`arXiv:2301.10830`, `main.tex` lines 283–291),
proved under standard Lean axioms.

For the identity spatial order permutation `1 : Equiv.Perm (Fin n)` (`123⋯n`), every car arrives in
the same order in which it sits from left to right, leaving no gaps to skip; hence the outcome
fibers `fiberPS y 1` and `fiberPA y 1` coincide identically, with cardinality
`∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, y k)`. Specializing `y` yields:

1. **Lazy Caterer's sequence** (`y i = i.1 + 1`, OEIS A000124 and partial products A128814):
   `(fiberPA (fun i : Fin n ↦ i.1 + 1) 1).card = ∏ m ∈ Finset.range n, lazyCaterer m`,
   giving `1, 2, 8, 56, 616, 9856, 216832, 6288128` for `n = 1, …, 8`.
2. **Fibonacci lengths** (`y i = Nat.fib (i.1 + 1)`, OEIS A003266):
   `(fiberPA (fun i : Fin n ↦ fibCarLength i.1) 1).card = ∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j`,
   giving `1, 2, 6, 30, 240, 3120, 65520, 2227680` for `n = 1, …, 8`.
3. **Catalan differences** (`catalanDiff k = Nat.catalan (k + 2) - Nat.catalan (k + 1)`, OEIS
   A071724 and partial products A003046):
   `(fiberPA (fun i : Fin n ↦ catalanDiff i.1) 1).card = ∏ j ∈ Finset.range (n + 1), Nat.catalan j`,
   with `catalanDiff k = 3 * Nat.choose (2 * (k + 1)) k / (k + 3)` and exact divisibility
   `(k + 3) ∣ 3 * Nat.choose (2 * (k + 1)) k`, giving `1, 2, 10, 140, 5880, 776160` for
   `n = 1, …, 6`.

## Source correspondence

* Section 1 (`main.tex` lines 283–291): identity-permutation specialization and Applications 1–3.

## Indexing note for Application 3

Application 3 (`main.tex` lines 289–290, `arXiv:2301.10830`) describes `y = (1, 3, 9, 28, 90, …)` as
the first `n + 1` terms `y_i = 3 / (i + 3) * binom(2(i + 1), i)` for `i ∈ [n + 1]`. Under
`[n] = {1, …, n}`, a car-length tuple for `n` cars has `n` terms (`y ∈ ℕ^n`), not `n + 1`, and
evaluating the formula at 1-based index `i = k + 1` yields `(3, 9, 28, 90, …)` with fiber size
`4 ≠ 2` at `n = 2` (`catalan_literal_one_indexed_counterexample`). Taking `n` terms with 0-based
index `k ∈ {0, …, n - 1}` (equivalently `3 / (i + 2) * binom(2i, i - 1)` for 1-based `i ∈ [n]`)
yields `(1, 3, 9, 28, 90, …)` and recovers the partial products of Catalan numbers
(`card_fiberPA_one_catalanDiff`).
-/

public section

namespace Papers.arxiv_2301_10830

open Combinatorics

/-! ### Identity-permutation specialization (`σ = 123⋯n`) -/

section IdentityPermutation

/-- For the identity spatial order permutation `1 : Equiv.Perm (Fin n)`, the left-run car set
`seqLeftCars 1 i` is `Finset.Iio i`. -/
@[simp, grind =]
theorem seqLeftCars_one {n : ℕ} (i : Fin n) :
    seqLeftCars (1 : Equiv.Perm (Fin n)) i = Finset.Iio i := by
  ext k
  rw [mem_seqLeftCars_iff_forall, Finset.mem_Iio]
  exact ⟨fun h ↦ h.1, fun hki ↦ ⟨hki, fun _ _ hri ↦ hri⟩⟩

/-- For the identity spatial order permutation `1`, the single-car preference sets under the
parking-sequence and parking-assortment rules coincide. -/
theorem prefSetPS_one_eq_prefSetPA_one {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) (i : Fin n) :
    prefSetPS y hy 1 i = prefSetPA y hy 1 i := by
  refine Finset.eq_of_subset_of_card_le (prefSetPS_subset_prefSetPA y hy 1 i) ?_
  calc
    (prefSetPA y hy 1 i).card ≤ 1 + partialSpotSum y 1 i := card_prefSetPA_le y hy 1 i
    _ = 1 + ∑ k ∈ seqLeftCars (1 : Equiv.Perm (Fin n)) i, y k := by
      rw [partialSpotSum_def, seqLeftCars_one]
      simp
    _ = (prefSetPS y hy 1 i).card := (lemma_prefSetPS_card y hy 1 i).symm

/-- For any car-length tuple `y : Fin n → ℕ`, the identity-permutation outcome fibers `fiberPS y 1`
and `fiberPA y 1` are equal as finsets. -/
theorem fiberPS_one_eq_fiberPA_one {n : ℕ} (y : Fin n → ℕ) :
    fiberPS y 1 = fiberPA y 1 := by
  ext x
  refine ⟨fun hx ↦ fiberPS_subset_fiberPA y 1 hx, fun hx ↦ ?_⟩
  obtain ⟨hx_pa, _⟩ := mem_fiberPA.mp hx
  have hy : ∀ k, 0 < y k := hx_pa.pos
  rw [mem_fiberPS_iff_forall_mem_prefSetPS hy]
  intro i
  rw [prefSetPS_one_eq_prefSetPA_one y hy i]
  exact (mem_fiberPA_iff_forall_mem_prefSetPA hy).mp hx i

/-- Exact cardinality of `fiberPS y 1` for positive car lengths `y : Fin n → ℕ`:
`∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, y k)`. -/
theorem card_fiberPS_one {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) :
    (fiberPS y 1).card = ∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, y k) := by
  rw [card_fiberPS y hy 1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [seqLeftCars_one]

/-- Exact cardinality of `fiberPA y 1` for positive car lengths `y : Fin n → ℕ`:
`∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, y k)`. -/
theorem card_fiberPA_one {n : ℕ} (y : Fin n → ℕ) (hy : ∀ k, 0 < y k) :
    (fiberPA y 1).card = ∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, y k) := by
  rw [← fiberPS_one_eq_fiberPA_one, card_fiberPS_one y hy]

private lemma sum_Iio_fin_eq_sum_range (f : ℕ → ℕ) {n : ℕ} (i : Fin n) :
    ∑ k ∈ Finset.Iio i, f k.1 = ∑ k ∈ Finset.range i.1, f k := by
  refine Finset.sum_bij (fun k _ ↦ k.1)
    (fun _ hk ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk)))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
      Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hm)), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_one_add_sum_Iio_eq_prod_range (f : ℕ → ℕ) (n : ℕ) :
    (∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, f k.1)) =
      ∏ i ∈ Finset.range n, (1 + ∑ k ∈ Finset.range i, f k) := by
  have hrew :
      (∏ i : Fin n, (1 + ∑ k ∈ Finset.Iio i, f k.1)) =
        ∏ i : Fin n, (1 + ∑ k ∈ Finset.range i.1, f k) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [sum_Iio_fin_eq_sum_range f i]
  rw [hrew]
  exact Finset.prod_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end IdentityPermutation

/-! ### Application 1: Lazy Caterer's sequence (`y = (1, 2, ..., n)`) -/

section LazyCaterer

/-- The `n`-th term of the Lazy Caterer's sequence (`n * (n + 1) / 2 + 1`, OEIS A000124). -/
def lazyCaterer (n : ℕ) : ℕ := n * (n + 1) / 2 + 1

/-- Definitional unfolding of `lazyCaterer`. -/
theorem lazyCaterer_def (n : ℕ) : lazyCaterer n = n * (n + 1) / 2 + 1 := by rfl

/-- Every term of `lazyCaterer` is positive. -/
theorem lazyCaterer_pos (n : ℕ) : 0 < lazyCaterer n := by
  rw [lazyCaterer_def]
  omega

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Prefix sum identity: `1 + ∑ k ∈ Finset.range m, (k + 1) = lazyCaterer m`. -/
theorem one_add_sum_range_succ_eq_lazyCaterer (m : ℕ) :
    1 + ∑ k ∈ Finset.range m, (k + 1) = lazyCaterer m := by
  rw [lazyCaterer_def]
  have hmul : 2 * ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) := two_mul_sum_range_succ m
  omega

/-- Application 1 (parking assortments): for `y i = i.1 + 1`, the identity-permutation fiber has
cardinality equal to the partial product `∏ m ∈ Finset.range n, lazyCaterer m` (OEIS A128814). -/
theorem card_fiberPA_one_succ (n : ℕ) :
    (fiberPA (fun i : Fin n ↦ i.1 + 1) 1).card =
      ∏ m ∈ Finset.range n, lazyCaterer m := by
  rw [card_fiberPA_one _ (fun _ ↦ Nat.succ_pos _),
    prod_fin_one_add_sum_Iio_eq_prod_range (fun k ↦ k + 1) n]
  exact Finset.prod_congr rfl fun m _ ↦ one_add_sum_range_succ_eq_lazyCaterer m

/-- Application 1 (parking sequences): for `y i = i.1 + 1`, the identity-permutation fiber has
cardinality equal to `∏ m ∈ Finset.range n, lazyCaterer m` (OEIS A128814). -/
theorem card_fiberPS_one_succ (n : ℕ) :
    (fiberPS (fun i : Fin n ↦ i.1 + 1) 1).card =
      ∏ m ∈ Finset.range n, lazyCaterer m := by
  rw [fiberPS_one_eq_fiberPA_one, card_fiberPA_one_succ]

/-- Application 1 concrete sequence values (`main.tex` line 286): for `n = 1, …, 8`, the
identity-permutation fiber cardinalities are `1, 2, 8, 56, 616, 9856, 216832, 6288128`. -/
theorem card_fiberPA_one_succ_vals :
    (List.range' 1 8).map (fun n ↦ (fiberPA (fun i : Fin n ↦ i.1 + 1) 1).card) =
      [1, 2, 8, 56, 616, 9856, 216832, 6288128] := by
  simp only [card_fiberPA_one_succ]
  decide

end LazyCaterer

/-! ### Application 2: Fibonacci car lengths (`y = (1, 1, 2, 3, 5, 8, ...)`) -/

section Fibonacci

/-- The `(i + 1)`-th Fibonacci number (`Nat.fib (i + 1)`), starting `1, 1, 2, 3, 5, 8, …`. -/
def fibCarLength (i : ℕ) : ℕ := Nat.fib (i + 1)

/-- Definitional unfolding of `fibCarLength`. -/
theorem fibCarLength_def (i : ℕ) : fibCarLength i = Nat.fib (i + 1) := by rfl

/-- Every Fibonacci car length `fibCarLength i` is positive. -/
theorem fibCarLength_pos (i : ℕ) : 0 < fibCarLength i := by
  rw [fibCarLength_def]
  exact Nat.fib_pos.mpr (Nat.succ_pos i)

/-- Prefix sum identity: `1 + ∑ k ∈ Finset.range m, fibCarLength k = Nat.fib (m + 2)`. -/
theorem one_add_sum_range_fibCarLength (m : ℕ) :
    1 + ∑ k ∈ Finset.range m, fibCarLength k = Nat.fib (m + 2) := by
  have hfib := Nat.fib_succ_eq_succ_sum (m + 1)
  rw [Finset.sum_range_succ', Nat.fib_zero, add_zero] at hfib
  change Nat.fib (m + 2) = (∑ k ∈ Finset.range m, fibCarLength k) + 1 at hfib
  omega

private lemma prod_Icc_fib_eq_prod_range (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j = ∏ m ∈ Finset.range n, Nat.fib (m + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
    have hicc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hicc, Finset.prod_insert hmem, ih, Finset.prod_range_succ, mul_comm]

/-- Application 2 (parking assortments): for Fibonacci car lengths `y i = Nat.fib (i.1 + 1)`, the
identity-permutation fiber has cardinality equal to the product of the first `n + 1` nonzero
Fibonacci numbers `∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j` (OEIS A003266). -/
theorem card_fiberPA_one_fib (n : ℕ) :
    (fiberPA (fun i : Fin n ↦ fibCarLength i.1) 1).card =
      ∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j := by
  rw [card_fiberPA_one _ (fun _ ↦ fibCarLength_pos _),
    prod_fin_one_add_sum_Iio_eq_prod_range fibCarLength n, prod_Icc_fib_eq_prod_range]
  exact Finset.prod_congr rfl fun m _ ↦ one_add_sum_range_fibCarLength m

/-- Application 2 (parking sequences): for Fibonacci car lengths `y i = Nat.fib (i.1 + 1)`, the
identity-permutation fiber has cardinality equal to `∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j`
(OEIS A003266). -/
theorem card_fiberPS_one_fib (n : ℕ) :
    (fiberPS (fun i : Fin n ↦ fibCarLength i.1) 1).card =
      ∏ j ∈ Finset.Icc 1 (n + 1), Nat.fib j := by
  rw [fiberPS_one_eq_fiberPA_one, card_fiberPA_one_fib]

/-- Application 2 concrete sequence values (`main.tex` line 288): for `n = 1, …, 8`, the
identity-permutation fiber cardinalities are `1, 2, 6, 30, 240, 3120, 65520, 2227680`. -/
theorem card_fiberPA_one_fib_vals :
    (List.range' 1 8).map (fun n ↦ (fiberPA (fun i : Fin n ↦ fibCarLength i.1) 1).card) =
      [1, 2, 6, 30, 240, 3120, 65520, 2227680] := by
  simp only [card_fiberPA_one_fib]
  decide

end Fibonacci

/-! ### Application 3: Catalan differences (OEIS A071724, A003046) and indexing repair -/

section CatalanDifferences

/-- First difference of consecutive shifted Catalan numbers:
`catalanDiff k = catalan (k + 2) - catalan (k + 1)` (OEIS A071724 starting at `1, 3, 9,
28, 90, …`). -/
def catalanDiff (k : ℕ) : ℕ := catalan (k + 2) - catalan (k + 1)

/-- Definitional unfolding of `catalanDiff`. -/
theorem catalanDiff_def (k : ℕ) :
    catalanDiff k = catalan (k + 2) - catalan (k + 1) := by rfl

private lemma catalan_pos_local (n : ℕ) : 0 < catalan n := by
  have hmul : (n + 1) * catalan n = Nat.centralBinom n :=
    succ_mul_catalan_eq_centralBinom n
  have hpos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma catalan_succ_mul_eq (m : ℕ) :
    (m + 2) * catalan (m + 1) = (4 * m + 2) * catalan m := by
  have h1 : (m + 1) * ((m + 2) * catalan (m + 1)) =
      (m + 1) * Nat.centralBinom (m + 1) := by
    rw [succ_mul_catalan_eq_centralBinom (m + 1)]
  have h2 : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
    Nat.succ_mul_centralBinom_succ m
  have h3 : 2 * (2 * m + 1) * Nat.centralBinom m =
      (m + 1) * ((4 * m + 2) * catalan m) := by
    rw [← succ_mul_catalan_eq_centralBinom m]
    ring
  exact Nat.mul_left_cancel (Nat.succ_pos m) (h1.trans (h2.trans h3))

private lemma catalan_succ_lt_catalan_add_two (k : ℕ) :
    catalan (k + 1) < catalan (k + 2) := by
  have hmul := catalan_succ_mul_eq (k + 1)
  have hpos : 0 < catalan (k + 1) := catalan_pos_local (k + 1)
  have hlt : (k + 3) * catalan (k + 1) < (4 * (k + 1) + 2) * catalan (k + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  rw [← hmul] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Every term `catalanDiff k` is positive. -/
theorem catalanDiff_pos (k : ℕ) : 0 < catalanDiff k := by
  rw [catalanDiff_def]
  have hlt := catalan_succ_lt_catalan_add_two k
  omega

private lemma succ_mul_catalan_succ_eq_choose (k : ℕ) :
    (k + 1) * catalan (k + 1) = Nat.choose (2 * (k + 1)) k := by
  have hc : (k + 2) * catalan (k + 1) = Nat.choose (2 * (k + 1)) (k + 1) := by
    rw [succ_mul_catalan_eq_centralBinom (k + 1), Nat.centralBinom_eq_two_mul_choose]
  have hch := Nat.choose_succ_right_eq (2 * (k + 1)) k
  have hsub : 2 * (k + 1) - k = k + 2 := by omega
  rw [hsub, ← hc] at hch
  have hmul : (k + 2) * ((k + 1) * catalan (k + 1)) =
      (k + 2) * Nat.choose (2 * (k + 1)) k := by
    nlinarith
  exact Nat.mul_left_cancel (Nat.succ_pos (k + 1)) hmul

/-- Linear divisibility identity for `catalanDiff`:
`(k + 3) * catalanDiff k = 3 * Nat.choose (2 * (k + 1)) k`. -/
theorem add_three_mul_catalanDiff (k : ℕ) :
    (k + 3) * catalanDiff k = 3 * Nat.choose (2 * (k + 1)) k := by
  have hmul := catalan_succ_mul_eq (k + 1)
  have hch := succ_mul_catalan_succ_eq_choose k
  rw [catalanDiff_def, Nat.mul_sub_left_distrib, show k + 1 + 2 = k + 3 by omega, hmul, ← hch,
    ← Nat.mul_sub_right_distrib, show 4 * (k + 1) + 2 - (k + 3) = 3 * (k + 1) by omega]
  ring

/-- Divisibility `(k + 3) ∣ 3 * Nat.choose (2 * (k + 1)) k`. -/
theorem add_three_dvd_three_mul_choose (k : ℕ) :
    (k + 3) ∣ 3 * Nat.choose (2 * (k + 1)) k :=
  ⟨catalanDiff k, (add_three_mul_catalanDiff k).symm⟩

/-- Closed binomial quotient formula for `catalanDiff`:
`catalanDiff k = 3 * Nat.choose (2 * (k + 1)) k / (k + 3)`. -/
theorem catalanDiff_eq_choose_div (k : ℕ) :
    catalanDiff k = 3 * Nat.choose (2 * (k + 1)) k / (k + 3) := by
  rw [← add_three_mul_catalanDiff k, Nat.mul_div_right _ (Nat.succ_pos (k + 2))]

/-- Telescoping prefix sum identity: `1 + ∑ k ∈ Finset.range m, catalanDiff k = catalan (m +
1)`. -/
theorem one_add_sum_range_catalanDiff (m : ℕ) :
    1 + ∑ k ∈ Finset.range m, catalanDiff k = catalan (m + 1) := by
  induction m with
  | zero => simp [catalan_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, catalanDiff_def, show m + 1 + 1 = m + 2 by omega]
    have hlt := catalan_succ_lt_catalan_add_two m
    omega

private lemma prod_range_catalan_eq (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), catalan j =
      ∏ m ∈ Finset.range n, catalan (m + 1) := by
  rw [Finset.prod_range_succ', catalan_zero, mul_one]

/-- Application 3 (repaired 0-based indexing over `Fin n`, parking assortments): for
`y i = 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)` (`catalanDiff i.1`), the
identity-permutation fiber cardinality equals `∏ j ∈ Finset.range (n + 1), catalan j`
(OEIS A003046). -/
theorem card_fiberPA_one_catalanDiff (n : ℕ) :
    (fiberPA (fun i : Fin n ↦ 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)) 1).card =
      ∏ j ∈ Finset.range (n + 1), catalan j := by
  have hfun :
      (fun i : Fin n ↦ 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)) =
        fun i : Fin n ↦ catalanDiff i.1 := by
    funext i
    exact (catalanDiff_eq_choose_div i.1).symm
  rw [hfun, card_fiberPA_one _ (fun _ ↦ catalanDiff_pos _),
    prod_fin_one_add_sum_Iio_eq_prod_range catalanDiff n, prod_range_catalan_eq]
  exact Finset.prod_congr rfl fun m _ ↦ one_add_sum_range_catalanDiff m

/-- Application 3 (repaired 0-based indexing over `Fin n`, parking sequences): for
`y i = 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)`, the identity-permutation fiber
cardinality equals `∏ j ∈ Finset.range (n + 1), catalan j` (OEIS A003046). -/
theorem card_fiberPS_one_catalanDiff (n : ℕ) :
    (fiberPS (fun i : Fin n ↦ 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)) 1).card =
      ∏ j ∈ Finset.range (n + 1), catalan j := by
  rw [fiberPS_one_eq_fiberPA_one, card_fiberPA_one_catalanDiff]

/-- Application 3 concrete sequence values (`main.tex` line 290): the first five terms of
`catalanDiff` are `[1, 3, 9, 28, 90]`, and for `n = 1, …, 6` the identity-permutation fiber
cardinalities are `1, 2, 10, 140, 5880, 776160`. -/
theorem card_fiberPA_one_catalanDiff_vals :
    (List.range 5).map (fun k ↦ 3 * Nat.choose (2 * (k + 1)) k / (k + 3)) =
        [1, 3, 9, 28, 90] ∧
      (List.range' 1 6).map
          (fun n ↦ (fiberPA
            (fun i : Fin n ↦ 3 * Nat.choose (2 * (i.1 + 1)) i.1 / (i.1 + 3)) 1).card) =
        [1, 2, 10, 140, 5880, 776160] := by
  simp only [card_fiberPA_one_catalanDiff, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose]
  decide

/-- Counterexample for 1-based indexing in Application 3 (`main.tex` lines 289–290,
`arXiv:2301.10830`): evaluating the literal formula `3 * Nat.choose (2 * (i + 1)) i / (i + 3)` at
1-based car index `i = k + 1` (`k : Fin n`) yields `[3, 9, 28, 90, 297]` rather than
`[1, 3, 9, 28, 90]`, and at `n = 2` produces fiber cardinality
`4 ≠ 2 = ∏ j ∈ Finset.range 3, catalan j`. -/
theorem catalan_literal_one_indexed_counterexample :
    (List.range 5).map (fun k ↦ 3 * Nat.choose (2 * (k + 2)) (k + 1) / (k + 4)) =
        [3, 9, 28, 90, 297] ∧
      (fiberPA (fun i : Fin 2 ↦
        3 * Nat.choose (2 * (i.1 + 2)) (i.1 + 1) / (i.1 + 4)) 1).card = 4 ∧
      ∏ j ∈ Finset.range 3, catalan j = 2 ∧ (4 : ℕ) ≠ 2 := by
  have hpos : ∀ i : Fin 2, 0 < 3 * Nat.choose (2 * (i.1 + 2)) (i.1 + 1) / (i.1 + 4) := by
    decide
  rw [card_fiberPA_one _ hpos]
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  decide

end CatalanDifferences

end Papers.arxiv_2301_10830
