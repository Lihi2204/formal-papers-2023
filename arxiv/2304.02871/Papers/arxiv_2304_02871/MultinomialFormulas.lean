module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "On the
   linear space of the two-sided generalized Fibonacci sequences", arXiv:2304.02871,
   https://arxiv.org/abs/2304.02871v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.Counting
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2304_02871.FibonacciSpace
public import Papers.arxiv_2304_02871.LoebCoefficients

import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Multinomial Formulas for Two-Sided Fibonacci Sequences and Board Tilings

This module formalizes the explicit generalized multinomial formulas of Section 4 and the
one-dimensional board-tiling connection of Section 5 of Bunder and Tonien, *On the linear space of
the two-sided generalized Fibonacci sequences* (`arXiv:2304.02871v1`), under standard Lean axioms.

We establish explicit finite-support theorems for generalized multinomial sums over integer tuples
with prescribed or bounded weighted sum, construct the auxiliary sequence $X_n$ and prove that it
satisfies the order-$k$ Fibonacci recurrence, derive the two-sided generalized multinomial formulas
for $B^{(0)}$, $B^{(k-1)}$, and $B^{(j)}$ ($0 \le j < k$) together with Rabinowitz's tribonacci
sequence and its identification with `Int.kGenFib 3`, formalize the combinatorial sequence $C$
directly via `Int.kGenFib` and its exact correspondence with $\{1, \dots, k\}$-board tilings of
$[n]$, and instantiate the full basis-multinomial expansion on the concrete order-$5$ pentanacci
sequence over $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2304_02871.finite_suffixSum_prod_ne_zero`,
  `Papers.arxiv_2304_02871.finite_weightedSum_eq_and_genMultinom_ne_zero`,
  `Papers.arxiv_2304_02871.finite_weightedSum_Icc_and_genMultinom_ne_zero`: finite-support
  theorems for generalized multinomial summations over $\mathrm{Fin}\,k \to \mathbb{Z}$.
* `Papers.arxiv_2304_02871.multinomSeq`,
  `Papers.arxiv_2304_02871.multinomSeq_eq_finsum_suffix`,
  `Papers.arxiv_2304_02871.isFibonacciSeq_multinomSeq`,
  `Papers.arxiv_2304_02871.mem_fibonacciSpace_cast_multinomSeq`: auxiliary sequence $X_n$,
  equivalence of weighted-sum and suffix-sum formulas, and order-$k$ Fibonacci recurrence.
* `Papers.arxiv_2304_02871.basisSeq_zero_eq_finsum_genMultinom_int`,
  `Papers.arxiv_2304_02871.basisSeq_zero_eq_finsum_genMultinom`: generalized multinomial formula
  for $B^{(0)}_n$.
* `Papers.arxiv_2304_02871.basisSeq_last_eq_finsum_genMultinom_int`,
  `Papers.arxiv_2304_02871.basisSeq_last_eq_finsum_genMultinom`: generalized multinomial formula
  for $B^{(k-1)}_n$.
* `Papers.arxiv_2304_02871.tribonacciRabinowitz`,
  `Papers.arxiv_2304_02871.tribonacciRabinowitz_neg_one`,
  `Papers.arxiv_2304_02871.tribonacciRabinowitz_eq_leftShiftEnd_basisElem`,
  `Papers.arxiv_2304_02871.tribonacciRabinowitz_apply_eq_kGenFib`: Rabinowitz's order-$3$
  tribonacci sequence, its realization as $\mathtt{L}(B^{(2)})$, and its bridge to
  `Int.kGenFib 3`.
* `Papers.arxiv_2304_02871.basisSeq_eq_finsum_genMultinom_int`,
  `Papers.arxiv_2304_02871.basisSeq_eq_finsum_genMultinom`,
  `Papers.arxiv_2304_02871.finsum_genMultinom_eq_of_last`: generalized multinomial formula for
  all basis sequences $B^{(j)}_n$ ($0 \le j < k$) and equality of the two formulas for $B^{(k-1)}$.
* `Papers.arxiv_2304_02871.combinatorialElem`, `Papers.arxiv_2304_02871.combinatorialSeq`,
  `Papers.arxiv_2304_02871.combinatorialSeq_eq_kGenFib`,
  `Papers.arxiv_2304_02871.combinatorialElem_eq_leftShiftEnd_pow`,
  `Papers.arxiv_2304_02871.card_boardTilings_Icc_eq_combinatorialSeq_succ`,
  `Papers.arxiv_2304_02871.combinatorialSeq_eq_boardTilingCount_sub_one`: combinatorial tiling
  sequence $C$ built on `Int.kGenFib`, shift relation $C = \mathtt{L}^{k-2}(B^{(k-1)})$, and
  exact bridge to `Finpartition.boardTilings` and `Finpartition.boardTilingCount`.
* `Papers.arxiv_2304_02871.examplePentanacciReal`,
  `Papers.arxiv_2304_02871.examplePentanacciComplex`,
  `Papers.arxiv_2304_02871.examplePentanacciReal_eq_sum_finsum_genMultinom`,
  `Papers.arxiv_2304_02871.examplePentanacciComplex_eq_sum_finsum_genMultinom`: concrete
  order-$5$ pentanacci benchmarks over $\mathbb{R}$ and $\mathbb{C}$.

## Source correspondence

* Section 4 (`arXiv:2304.02871v1`, lines 1063–1125, Theorem 9, ):
  `finite_suffixSum_prod_ne_zero`, `finite_weightedSum_eq_and_genMultinom_ne_zero`,
  `finite_weightedSum_Icc_and_genMultinom_ne_zero`, `multinomSeq`, `multinomSeq_def`,
  `multinomSeq_eq_finsum_suffix`, `isFibonacciSeq_multinomSeq`,
  `mem_fibonacciSpace_cast_multinomSeq`.
* Section 4 (`arXiv:2304.02871v1`, lines 1126–1156, Theorem 10, ,
  ): `basisSeq_zero_eq_finsum_genMultinom_int`,
  `basisSeq_zero_eq_finsum_genMultinom`.
* Section 4 (`arXiv:2304.02871v1`, lines 1159–1196, Theorem 11, , and
  Rabinowitz tribonacci remark): `basisSeq_last_eq_finsum_genMultinom_int`,
  `basisSeq_last_eq_finsum_genMultinom`, `tribonacciRabinowitz`,
  `tribonacciRabinowitz_neg_one`, `tribonacciRabinowitz_eq_leftShiftEnd_basisElem`,
  `tribonacciRabinowitz_apply_eq_kGenFib`, `tribonacciRabinowitz_apply_eq_finsum_genMultinom`.
* Section 4 (`arXiv:2304.02871v1`, lines 1202–1229, Theorem 12, ):
  `basisSeq_eq_finsum_genMultinom_int`, `basisSeq_eq_finsum_genMultinom`,
  `finsum_genMultinom_eq_of_last`, `fibonacciSeq_eq_sum_finsum_genMultinom_mul`.
* Section 5 (`arXiv:2304.02871v1`, lines 1231–1267, ): `combinatorialElem`,
  `combinatorialSeq`, `combinatorialSeq_eq_kGenFib`, `combinatorialSeq_zero`,
  `combinatorialSeq_one`, `combinatorialSeq_eq_sum_prefix`, `isFibonacciSeq_combinatorialSeq`,
  `combinatorialSeq_neg_of_le`, `combinatorialElem_eq_leftShiftEnd_pow`,
  `combinatorialSeq_eq_basisSeq_last_shift`, `combinatorialElem_ne_rightShiftEnd_pow`,
  `combinatorialElem_real_three_ne_rightShiftEnd`,
  `card_boardTilings_Icc_eq_combinatorialSeq_succ`, `combinatorialSeq_eq_boardTilingCount_sub_one`,
  `card_boardTilings_one_two_two_ne_fib_two`, `card_boardTilings_Icc_two_ne_combinatorialSeq_two`.
* Section 1 & Section 4 joint benchmark (`arXiv:2304.02871v1`, lines 92–108 and Theorem 12):
  `examplePentanacciReal`, `examplePentanacciComplex`,
  `examplePentanacciReal_eq_sum_finsum_genMultinom`,
  `examplePentanacciComplex_eq_sum_finsum_genMultinom`.

## Formalization Notes

Two notation/indexing discrepancies in Section 5 of `arXiv:2304.02871v1` are recorded with
counterexamples and sharp repaired statements:

1. **Shift direction in Section 5 (`arXiv:2304.02871v1`, line 1261)**: After noting in prose that
   $C$ is a left shift of $B^{(k-1)}$, line 1261 writes $C = \mathtt{R}^{k-2}(B^{(k-1)})$ using the
   right-shift operator $\mathtt{R}$ instead of the left-shift operator $\mathtt{L}$. Over any
   characteristic-zero ring and any order $k \ge 3$, $C \neq \mathtt{R}^{k-2}(B^{(k-1)})$
   (`combinatorialElem_ne_rightShiftEnd_pow`, specialized at $k = 3$ over $\mathbb{R}$ and
   $\mathbb{C}$ in `combinatorialElem_real_three_ne_rightShiftEnd` and
   `combinatorialElem_complex_three_ne_rightShiftEnd`); the repaired identity is
   $C = \mathtt{L}^{k-2}(B^{(k-1)})$ (`combinatorialElem_eq_leftShiftEnd_pow`).
2. **Board-tiling index offset in Section 5 (`arXiv:2304.02871v1`, lines 1237–1255)**: With the
   paper's initial conditions $F_0 = 0, F_1 = 1$ and $C_0 = 0, C_1 = 1$, the number of tilings of
   a $1 \times n$ board by tiles of lengths in $\{1, \dots, k\}$ equals $C_{n+1}$ (and $F_{n+1}$
   when $k = 2$) rather than $C_n$ (or $F_n$). At $n = 2$, a $1 \times 2$ board admits $2$ tilings
   whereas $F_2 = 1$ and $C_2 = 1$ (`card_boardTilings_one_two_two_ne_fib_two`,
   `card_boardTilings_Icc_two_ne_combinatorialSeq_two`); the repaired correspondence is proved in
   `card_boardTilings_Icc_eq_combinatorialSeq_succ` and
   `combinatorialSeq_eq_boardTilingCount_sub_one`.
-/

public section

open Finset PaperLib

namespace Papers.arxiv_2304_02871

/-! ### Finite-support guards for generalized multinomial sums -/

section FiniteSupport

/-- For `2 ≤ k` and any integer `m`, only finitely many tuples `s : Fin k → ℤ` have total sum `m`
and nonzero product of consecutive Loeb generalized binomial coefficients. -/
theorem finite_suffixSum_prod_ne_zero {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    {s : Fin k → ℤ | (∑ r : Fin k, s r = m) ∧
      (∏ r : Fin (k - 1), genBinom (s ⟨r.1, by omega⟩) (s ⟨r.1 + 1, by omega⟩)) ≠ 0}.Finite := by
  have hfin : ((Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℤ) m) ∪
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc m (-1 : ℤ))).Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Icc 0 m).union
      (Set.Finite.pi fun _ ↦ Set.finite_Icc m (-1))
  refine hfin.subset fun s ⟨hsum, hprod⟩ ↦ ?_
  rw [Finset.prod_ne_zero_iff] at hprod
  have hstep : ∀ r : Fin (k - 1),
      (0 ≤ s ⟨r.1 + 1, by omega⟩ ∧ s ⟨r.1 + 1, by omega⟩ ≤ s ⟨r.1, by omega⟩) ∨
        (s ⟨r.1 + 1, by omega⟩ ≤ s ⟨r.1, by omega⟩ ∧ s ⟨r.1, by omega⟩ ≤ -1) :=
    fun r ↦ genBinom_ne_zero_iff.mp (hprod r (Finset.mem_univ r))
  by_cases hs0 : 0 ≤ s ⟨0, by omega⟩
  · left
    have hall : ∀ (i : ℕ) (hi : i < k), 0 ≤ s ⟨i, hi⟩ := by
      intro i; induction i with
      | zero => exact fun _ ↦ hs0
      | succ i ih =>
        intro hi
        have hi0 : 0 ≤ s ⟨i, by omega⟩ := ih (by omega)
        rcases hstep ⟨i, by omega⟩ with ⟨hpos, _⟩ | ⟨_, hneg⟩
        · exact hpos
        · change s ⟨i, _⟩ ≤ -1 at hneg; omega
    intro r _
    exact ⟨hall r.1 r.2,
      hsum ▸ Finset.single_le_sum (fun j _ ↦ hall j.1 j.2) (Finset.mem_univ r)⟩
  · right
    have hall : ∀ (i : ℕ) (hi : i < k), s ⟨i, hi⟩ ≤ -1 := by
      intro i; induction i with
      | zero => exact fun _ ↦ by omega
      | succ i ih =>
        intro hi
        have hi1 : s ⟨i, by omega⟩ ≤ -1 := ih (by omega)
        rcases hstep ⟨i, by omega⟩ with ⟨_, hle⟩ | ⟨hle, _⟩ <;>
          (change s ⟨i + 1, hi⟩ ≤ s ⟨i, _⟩ at hle; omega)
    intro r _
    have hneg_sum : ∑ j : Fin k, (-s j) = -m := by rw [Finset.sum_neg_distrib, hsum]
    have hle_neg : -s r ≤ -m := hneg_sum ▸ Finset.single_le_sum (f := fun j : Fin k ↦ -s j)
      (fun j _ ↦ by have hj : s j ≤ -1 := hall j.1 j.2; omega) (Finset.mem_univ r)
    exact ⟨by omega, hall r.1 r.2⟩

/-- For `2 ≤ k` and any integer `m`, only finitely many tuples `a : Fin k → ℤ` satisfy
`weightedSum a = m` and `genMultinom a ≠ 0`. -/
theorem finite_weightedSum_eq_and_genMultinom_ne_zero {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    {a : Fin k → ℤ | weightedSum a = m ∧ genMultinom a ≠ 0}.Finite := by
  refine ((finite_suffixSum_prod_ne_zero hk m).preimage
    (suffixSumEquiv k).injective.injOn).subset fun a ⟨hw, hne⟩ ↦ ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, suffixSumEquiv_apply, sum_suffixSum]
  exact ⟨hw, by rwa [← genMultinom_def]⟩

/-- For `2 ≤ k` and any integer bounds `lo` and `hi`, only finitely many tuples `a : Fin k → ℤ`
satisfy `lo ≤ weightedSum a ≤ hi` and `genMultinom a ≠ 0`. -/
theorem finite_weightedSum_Icc_and_genMultinom_ne_zero {k : ℕ} (hk : 2 ≤ k) (lo hi : ℤ) :
    {a : Fin k → ℤ | lo ≤ weightedSum a ∧ weightedSum a ≤ hi ∧ genMultinom a ≠ 0}.Finite := by
  refine ((Set.finite_Icc lo hi).biUnion fun m _ ↦
    finite_weightedSum_eq_and_genMultinom_ne_zero hk m).subset fun a ⟨hlo, hhi, hne⟩ ↦ ?_
  exact Set.mem_biUnion ⟨hlo, hhi⟩ ⟨rfl, hne⟩

private lemma intCast_finsum_genMultinom (R : Type*) [Ring R] {k : ℕ}
    {S : Set (Fin k → ℤ)} (hfin : (S ∩ Function.support genMultinom).Finite) :
    ((∑ᶠ a ∈ S, genMultinom a : ℤ) : R) = ∑ᶠ a ∈ S, (genMultinom a : R) :=
  (Int.castRingHom R).toAddMonoidHom.map_finsum_mem' hfin

private lemma finsum_mem_sum_comm {α β M : Type*} [AddCommMonoid M] (S : Set α) (t : Finset β)
    (f : α → β → M) (hfin : ∀ b ∈ t, (S ∩ Function.support (fun a ↦ f a b)).Finite) :
    (∑ᶠ a ∈ S, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ᶠ a ∈ S, f a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert b u hbu ih =>
    have hfin_u : (S ∩ Function.support (fun a ↦ ∑ c ∈ u, f a c)).Finite := by
      refine (u.finite_toSet.biUnion fun c hc ↦
        hfin c (Finset.mem_insert_of_mem hc)).subset fun a ⟨haS, hsum⟩ ↦ ?_
      rw [Function.mem_support] at hsum
      obtain ⟨c, hc, hfc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      exact Set.mem_biUnion hc ⟨haS, hfc⟩
    have hcongr : ∑ᶠ a ∈ S, ∑ c ∈ insert b u, f a c =
        ∑ᶠ a ∈ S, (f a b + ∑ c ∈ u, f a c) :=
      finsum_mem_congr rfl fun a _ ↦ Finset.sum_insert hbu
    rw [hcongr, finsum_mem_add_distrib' (hfin b (Finset.mem_insert_self b u)) hfin_u,
      Finset.sum_insert hbu, ih fun c hc ↦ hfin c (Finset.mem_insert_of_mem hc)]

private lemma weightedSum_update {t : ℕ} (a : Fin t → ℤ) (m : Fin t) (v : ℤ) :
    weightedSum (Function.update a m v) = weightedSum a + ((m : ℤ) + 1) * (v - a m) := by
  rw [weightedSum_def, weightedSum_def]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun r : Fin t ↦ ((r : ℤ) + 1) * Function.update a m v r) (Finset.mem_univ m)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun r : Fin t ↦ ((r : ℤ) + 1) * a r) (Finset.mem_univ m)
  have herase : ∑ r ∈ Finset.univ.erase m, ((r : ℤ) + 1) * Function.update a m v r =
      ∑ r ∈ Finset.univ.erase m, ((r : ℤ) + 1) * a r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [Function.update_self, herase] at h1
  linarith

end FiniteSupport

/-! ### Auxiliary sequence `multinomSeq` and order-`k` Fibonacci recurrence -/

section MultinomSeq

/-- The auxiliary two-sided integer sequence
$X_n = \sum_{a_1 + 2 a_2 + \dots + k a_k = n + c} \left\langle (a_1, \dots, a_k) \right\rangle$
parameterized by the order `k` and integer shift constant `c`. -/
noncomputable def multinomSeq (k : ℕ) (c : ℤ) (n : ℤ) : ℤ :=
  ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n + c}, genMultinom a

/-- Unfolding lemma for `multinomSeq`. -/
theorem multinomSeq_def (k : ℕ) (c : ℤ) (n : ℤ) :
    multinomSeq k c n = ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n + c}, genMultinom a := by rfl

/-- Equivalence between the weighted-sum multinomial formula for `multinomSeq k c n` and the
suffix-sum product of Loeb generalized binomial coefficients (`2 ≤ k`). -/
theorem multinomSeq_eq_finsum_suffix {k : ℕ} (hk : 2 ≤ k) (c n : ℤ) :
    multinomSeq k c n =
      ∑ᶠ s ∈ {s : Fin k → ℤ | ∑ r : Fin k, s r = n + c},
        ∏ r : Fin (k - 1), genBinom (s ⟨r.1, by omega⟩) (s ⟨r.1 + 1, by omega⟩) := by
  have hfinL := finite_weightedSum_eq_and_genMultinom_ne_zero hk (n + c)
  have hfinR := finite_suffixSum_prod_ne_zero hk (n + c)
  rw [multinomSeq_def, finsum_mem_eq_sum _ hfinL, finsum_mem_eq_sum _ hfinR]
  refine Finset.sum_bij (fun a _ ↦ suffixSumEquiv k a) ?_ ?_ ?_ ?_
  · intro a ha
    rcases hfinL.mem_toFinset.mp ha with ⟨hw, hne⟩
    exact hfinR.mem_toFinset.mpr
      ⟨by simpa [suffixSumEquiv_apply, sum_suffixSum] using hw,
        by simpa [suffixSumEquiv_apply, ← genMultinom_def] using hne⟩
  · exact fun _ _ _ _ hEq ↦ (suffixSumEquiv k).injective hEq
  · intro s hs
    rcases hfinR.mem_toFinset.mp hs with ⟨hsum, hprod⟩
    refine ⟨(suffixSumEquiv k).symm s, hfinL.mem_toFinset.mpr ⟨?_, ?_⟩,
      (suffixSumEquiv k).apply_symm_apply s⟩
    · have h := sum_suffixSum ((suffixSumEquiv k).symm s)
      simp only [← suffixSumEquiv_apply, Equiv.apply_symm_apply] at h
      exact h.symm.trans hsum
    · rw [genMultinom_def]
      simpa only [← suffixSumEquiv_apply, Equiv.apply_symm_apply] using hprod
  · exact fun _ _ ↦ by simp only [genMultinom_def, suffixSumEquiv_apply]

private def decCoordEquiv {k : ℕ} (m : Fin k) : (Fin k → ℤ) ≃ (Fin k → ℤ) where
  toFun a := Function.update a m (a m - 1)
  invFun b := Function.update b m (b m + 1)
  left_inv a := by ext r; by_cases h : r = m <;> simp [h]
  right_inv b := by ext r; by_cases h : r = m <;> simp [h]

/-- For `2 ≤ k` and any integer constant `c`, `multinomSeq k c` satisfies the order-`k` Fibonacci
recurrence on all of `ℤ`. -/
theorem isFibonacciSeq_multinomSeq {k : ℕ} (hk : 2 ≤ k) (c : ℤ) :
    IsFibonacciSeq k (multinomSeq k c) := by
  rw [isFibonacciSeq_iff]; intro n
  let S : Set (Fin k → ℤ) := {a | weightedSum a = n + c}
  have hpascal : multinomSeq k c n =
      ∑ᶠ a ∈ S, ∑ m : Fin k, genMultinom (decCoordEquiv m a) := by
    rw [multinomSeq_def]; exact finsum_mem_congr rfl fun a _ ↦ genMultinom_eq_sum_sub_one hk a
  have hfin_m : ∀ m ∈ (Finset.univ : Finset (Fin k)),
      (S ∩ Function.support (fun a ↦ genMultinom (decCoordEquiv m a))).Finite := fun m _ ↦ by
    refine ((finite_weightedSum_eq_and_genMultinom_ne_zero hk
      (n - ((m : ℤ) + 1) + c)).preimage (decCoordEquiv m).injective.injOn).subset
      fun a ⟨haS, hne⟩ ↦ ⟨?_, hne⟩
    have hw := weightedSum_update a m (a m - 1)
    change weightedSum a = n + c at haS
    change weightedSum (Function.update a m (a m - 1)) = n - ((m : ℤ) + 1) + c; linarith
  rw [hpascal, finsum_mem_sum_comm S Finset.univ _ hfin_m]
  have hterm : ∀ m : Fin k, (∑ᶠ a ∈ S, genMultinom (decCoordEquiv m a)) =
      multinomSeq k c (n - ((m : ℤ) + 1)) := fun m ↦ by
    rw [multinomSeq_def]
    refine finsum_mem_eq_of_bijOn (decCoordEquiv m) ⟨?_, (decCoordEquiv m).injective.injOn, ?_⟩
      fun _ _ ↦ rfl
    · intro a haS; have hw := weightedSum_update a m (a m - 1)
      change weightedSum a = n + c at haS
      change weightedSum (Function.update a m (a m - 1)) = n - ((m : ℤ) + 1) + c; linarith
    · intro b hb; refine ⟨(decCoordEquiv m).symm b, ?_, (decCoordEquiv m).apply_symm_apply b⟩
      have hw := weightedSum_update b m (b m + 1)
      change weightedSum b = n - ((m : ℤ) + 1) + c at hb
      change weightedSum (Function.update b m (b m + 1)) = n + c; linarith
  simp_rw [hterm]
  refine Finset.sum_bij (fun m _ ↦ m.1 + 1) (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ _ ↦ Fin.ext (by omega))
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩, mem_univ _, by dsimp; omega⟩)
    fun m _ ↦ congr_arg (multinomSeq k c) (by push_cast; ring)

/-- Casting `multinomSeq k c` into any ring `R` yields an element of `fibonacciSpace R k`
(`2 ≤ k`). -/
theorem mem_fibonacciSpace_cast_multinomSeq (R : Type*) [Ring R] {k : ℕ} (hk : 2 ≤ k) (c : ℤ) :
    (fun n ↦ (multinomSeq k c n : R)) ∈ fibonacciSpace R k :=
  mem_fibonacciSpace_iff.mpr ((isFibonacciSeq_multinomSeq hk c).map (Int.castRingHom R))

end MultinomSeq

/-! ### Explicit generalized multinomial formulas for `B^{(0)}`, `B^{(k-1)}`, and `B^{(j)}` -/

section BasisMultinomialFormulas

private lemma weightedSum_diff_eq {k : ℕ} (a : Fin k → ℤ) :
    ∑ r : Fin k, ((k : ℤ) - (r : ℤ) - 1) * a r =
      (k : ℤ) * (∑ r : Fin k, a r) - weightedSum a := by
  rw [weightedSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma weightedSum_le_neg_cast_of_neg {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℤ}
    (hne : genMultinom a ≠ 0) (hneg : weightedSum a < 0) :
    (∀ r : Fin k, r.1 + 1 < k → 0 ≤ a r) ∧ ∑ r : Fin k, a r ≤ -1 ∧
      weightedSum a ≤ -(k : ℤ) := by
  rcases (genMultinom_ne_zero_iff hk a).mp hne with hall | ⟨hinit, hsum⟩
  · exfalso
    have hnonneg : 0 ≤ weightedSum a := by
      rw [weightedSum_def]; exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (by omega) (hall r)
    omega
  · refine ⟨hinit, hsum, ?_⟩
    have hdiff_nonneg : 0 ≤ ∑ r : Fin k, ((k : ℤ) - (r : ℤ) - 1) * a r :=
      Finset.sum_nonneg fun r _ ↦ by
        by_cases hr : r.1 + 1 < k
        · exact mul_nonneg (by omega) (hinit r hr)
        · rw [show (k : ℤ) - (r : ℤ) - 1 = 0 by have := r.2; omega, zero_mul]
    rw [weightedSum_diff_eq] at hdiff_nonneg
    have hmul : (k : ℤ) * (∑ r : Fin k, a r) ≤ -(k : ℤ) := by nlinarith
    linarith

/-- Explicit generalized multinomial formula for the `0`-th standard basis sequence `B^{(0)}_n`
over `ℤ` (`2 ≤ k`). -/
theorem basisSeq_zero_eq_finsum_genMultinom_int {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq ℤ k 0 n = ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n - (k : ℤ)}, genMultinom a := by
  have heq : basisSeq ℤ k 0 = multinomSeq k (-(k : ℤ)) := by
    refine eq_of_isFibonacciSeq_of_eq_init isFibonacciSeq_basisSeq
      (isFibonacciSeq_multinomSeq hk (-(k : ℤ))) fun j hj ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [basisSeq_self (j := 0) (by omega : 0 < k), Nat.cast_zero, multinomSeq_def, zero_add]
      let a₀ : Fin k → ℤ := Function.update 0 ⟨k - 1, by omega⟩ (-1)
      have ha₀_sum : weightedSum a₀ = -(k : ℤ) := by
        have hw := weightedSum_update (0 : Fin k → ℤ) ⟨k - 1, by omega⟩ (-1)
        have hw0 : weightedSum (0 : Fin k → ℤ) = 0 := by simp [weightedSum_def]
        change weightedSum a₀ = weightedSum (0 : Fin k → ℤ) +
          ((((k - 1 : ℕ) : ℤ) + 1) * (-1 - 0)) at hw
        rw [hw0] at hw; omega
      have hset : ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = -(k : ℤ)}, genMultinom a =
          ∑ᶠ a ∈ ({a₀} : Set (Fin k → ℤ)), genMultinom a := by
        refine finsum_mem_inter_support_eq' genMultinom _ _ fun a hne ↦ ?_
        rw [Function.mem_support] at hne
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hw ↦ ?_, fun hEq ↦ hEq ▸ ha₀_sum⟩
        obtain ⟨hinit, hsum, _⟩ := weightedSum_le_neg_cast_of_neg hk hne (by omega)
        have hmul_le : (k : ℤ) * (∑ r : Fin k, a r) ≤ -(k : ℤ) := by nlinarith
        have hdiff_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin k)),
            0 ≤ ((k : ℤ) - (r : ℤ) - 1) * a r := fun r _ ↦ by
          by_cases hr : r.1 + 1 < k
          · exact mul_nonneg (by omega) (hinit r hr)
          · rw [show (k : ℤ) - (r : ℤ) - 1 = 0 by have := r.2; omega, zero_mul]
        have hsum_diff_zero : ∑ r : Fin k, ((k : ℤ) - (r : ℤ) - 1) * a r = 0 := by
          linarith [Finset.sum_nonneg hdiff_nonneg, weightedSum_diff_eq a]
        have hsum_eq : ∑ r : Fin k, a r = -1 := by nlinarith [weightedSum_diff_eq a]
        have hzero_init : ∀ r : Fin k, r.1 + 1 < k → a r = 0 := fun r hr ↦
          (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_diff_zero
            r (Finset.mem_univ r))).resolve_left (by omega)
        have hlast : a ⟨k - 1, by omega⟩ = -1 := by
          have hsingle : ∑ r : Fin k, a r = a ⟨k - 1, by omega⟩ :=
            Finset.sum_eq_single ⟨k - 1, by omega⟩
              (fun r _ hne_last ↦ hzero_init r (by
                have := r.2; have : r.1 ≠ k - 1 := fun hv ↦ hne_last (Fin.ext hv); omega))
              (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
          linarith
        ext r; by_cases hr : r.1 + 1 < k
        · have hne_last : r ≠ ⟨k - 1, by omega⟩ := fun hEq ↦ by
            have := congr_arg Fin.val hEq; dsimp at this; omega
          simp [a₀, Function.update_of_ne hne_last, hzero_init r hr]
        · have hEq : r = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := r.2; omega)
          rw [hEq]; simp [a₀, hlast]
      rw [hset, finsum_mem_singleton, genMultinom_update_zero_last_neg_one (by omega : 1 ≤ k)]
    · rw [basisSeq_of_lt_ne hj hj0, multinomSeq_def]; symm
      refine finsum_mem_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
      by_contra hne
      obtain ⟨_, _, hle⟩ := weightedSum_le_neg_cast_of_neg hk hne (by
        change weightedSum a = (j : ℤ) + -(k : ℤ) at ha; omega)
      change weightedSum a = (j : ℤ) + -(k : ℤ) at ha; omega
  rw [congr_fun heq n, multinomSeq_def]; simp only [sub_eq_add_neg]

/-- Explicit generalized multinomial formula for `B^{(0)}_n` over any ring `R` (`2 ≤ k`). -/
theorem basisSeq_zero_eq_finsum_genMultinom (R : Type*) [Ring R] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq R k 0 n =
      ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n - (k : ℤ)}, (genMultinom a : R) := by
  rw [← intCast_basisSeq R k 0 n, basisSeq_zero_eq_finsum_genMultinom_int hk n]
  exact intCast_finsum_genMultinom R (finite_weightedSum_eq_and_genMultinom_ne_zero hk _)

/-- Explicit generalized multinomial formula for the `(k - 1)`-th standard basis sequence
`B^{(k-1)}_n` over `ℤ` (`2 ≤ k`). -/
theorem basisSeq_last_eq_finsum_genMultinom_int {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq ℤ k (k - 1) n =
      ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n - (k : ℤ) + 1}, genMultinom a := by
  rw [basisSeq_last_eq_basisSeq_zero_add_one hk n, basisSeq_zero_eq_finsum_genMultinom_int hk]
  exact finsum_mem_congr (by ext a; simp only [Set.mem_ofPred_eq]; omega) fun _ _ ↦ rfl

/-- Explicit generalized multinomial formula for `B^{(k-1)}_n` over any ring `R` (`2 ≤ k`). -/
theorem basisSeq_last_eq_finsum_genMultinom (R : Type*) [Ring R] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    basisSeq R k (k - 1) n =
      ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n - (k : ℤ) + 1}, (genMultinom a : R) := by
  rw [← intCast_basisSeq R k (k - 1) n, basisSeq_last_eq_finsum_genMultinom_int hk n]
  exact intCast_finsum_genMultinom R (finite_weightedSum_eq_and_genMultinom_ne_zero hk _)

/-- Rabinowitz's two-sided order-`3` tribonacci sequence in `fibonacciSpace R 3`, defined by the
initial values `(0, 1, 1)` on `(0, 1, 2)`. -/
def tribonacciRabinowitz (R : Type*) [Ring R] : fibonacciSpace R 3 :=
  ⟨extendInit 3 (![0, 1, 1] : Fin 3 → R),
    mem_fibonacciSpace_iff.mpr (isFibonacciSeq_extendInit 3 (![0, 1, 1] : Fin 3 → R))⟩

/-- Unfolding lemma for `tribonacciRabinowitz`. -/
theorem tribonacciRabinowitz_def (R : Type*) [Ring R] :
    tribonacciRabinowitz R =
      ⟨extendInit 3 (![0, 1, 1] : Fin 3 → R),
        mem_fibonacciSpace_iff.mpr (isFibonacciSeq_extendInit 3 (![0, 1, 1] : Fin 3 → R))⟩ := by
  rfl

/-- Initial values `(0, 1, 1)` of `tribonacciRabinowitz R` at indices `0, 1, 2`. -/
theorem tribonacciRabinowitz_init (R : Type*) [Ring R] :
    (tribonacciRabinowitz R : ℤ → R) 0 = 0 ∧
      (tribonacciRabinowitz R : ℤ → R) 1 = 1 ∧
      (tribonacciRabinowitz R : ℤ → R) 2 = 1 :=
  ⟨by simpa [tribonacciRabinowitz_def] using
      extendInit_natCast_of_lt (![0, 1, 1] : Fin 3 → R) (n := 0) (by omega),
    by simpa [tribonacciRabinowitz_def] using
      extendInit_natCast_of_lt (![0, 1, 1] : Fin 3 → R) (n := 1) (by omega),
    by simpa [tribonacciRabinowitz_def] using
      extendInit_natCast_of_lt (![0, 1, 1] : Fin 3 → R) (n := 2) (by omega)⟩

/-- At index `-1`, Rabinowitz's tribonacci sequence evaluates to `0`. -/
@[simp]
theorem tribonacciRabinowitz_neg_one (R : Type*) [Ring R] :
    (tribonacciRabinowitz R : ℤ → R) (-1) = 0 := by
  rcases tribonacciRabinowitz_init R with ⟨h0, h1, h2⟩
  have hrec := (mem_fibonacciSpace_iff.mp (tribonacciRabinowitz R).2).apply 2
  rw [(by decide : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3})] at hrec
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hrec
  change (tribonacciRabinowitz R : ℤ → R) 2 = (tribonacciRabinowitz R : ℤ → R) 1 +
    ((tribonacciRabinowitz R : ℤ → R) 0 + (tribonacciRabinowitz R : ℤ → R) (-1)) at hrec
  rw [h0, h1, h2, zero_add] at hrec; simpa using sub_eq_zero.mpr hrec.symm

/-- Rabinowitz's tribonacci sequence equals the left shift `L(B^{(2)})` in `fibonacciSpace R 3`. -/
theorem tribonacciRabinowitz_eq_leftShiftEnd_basisElem (R : Type*) [Ring R] :
    tribonacciRabinowitz R = leftShiftEnd R 3 (basisElem R 3 2) := by
  rcases tribonacciRabinowitz_init R with ⟨h0, h1, h2⟩
  refine ext_fibonacciSpace fun j hj ↦ ?_
  rw [coe_leftShiftEnd_apply, coe_basisElem]
  rcases j with _ | _ | _ | j
  · change (tribonacciRabinowitz R : ℤ → R) 0 = basisSeq R 3 2 ((1 : ℕ) : ℤ)
    rw [h0, basisSeq_of_lt_ne (n := 1) (by omega) (by omega)]
  · change (tribonacciRabinowitz R : ℤ → R) 1 = basisSeq R 3 2 ((2 : ℕ) : ℤ)
    rw [h1, basisSeq_self (j := 2) (by omega)]
  · change (tribonacciRabinowitz R : ℤ → R) 2 = basisSeq R 3 2 3
    have hrec := isFibonacciSeq_basisSeq (R := R) (k := 3) (j := 2).apply 3
    rw [(by decide : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3})] at hrec
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hrec
    change basisSeq R 3 2 3 = basisSeq R 3 2 ((2 : ℕ) : ℤ) +
      (basisSeq R 3 2 ((1 : ℕ) : ℤ) + basisSeq R 3 2 ((0 : ℕ) : ℤ)) at hrec
    rw [h2, hrec, basisSeq_self (j := 2) (by omega),
      basisSeq_of_lt_ne (n := 1) (by omega) (by omega),
      basisSeq_of_lt_ne (n := 0) (by omega) (by omega), add_zero, add_zero]
  · omega

/-- Bridge identifying Rabinowitz's tribonacci sequence with `Int.kGenFib 3`. -/
theorem tribonacciRabinowitz_apply_eq_kGenFib (R : Type*) [Ring R] (n : ℤ) :
    (tribonacciRabinowitz R : ℤ → R) n = (Int.kGenFib 3 n : R) := by
  rw [tribonacciRabinowitz_eq_leftShiftEnd_basisElem R, coe_leftShiftEnd_apply, coe_basisElem,
    basisSeq_last_eq_kGenFib R (k := 3) (by omega) (n + 1)]
  congr 2; ring

/-- Two-sided generalized multinomial formula for Rabinowitz's tribonacci sequence over all integer
indices `n`. -/
theorem tribonacciRabinowitz_apply_eq_finsum_genMultinom (R : Type*) [Ring R] (n : ℤ) :
    (tribonacciRabinowitz R : ℤ → R) n =
      ∑ᶠ a ∈ {a : Fin 3 → ℤ | weightedSum a = n - 1}, (genMultinom a : R) := by
  rw [tribonacciRabinowitz_eq_leftShiftEnd_basisElem R, coe_leftShiftEnd_apply, coe_basisElem,
    basisSeq_last_eq_finsum_genMultinom R (k := 3) (by omega) (n + 1)]
  exact finsum_mem_congr (by ext a; simp only [Set.mem_ofPred_eq]; omega) fun _ _ ↦ rfl

private lemma sum_range_finsum_weightedSum {k : ℕ} (hk : 2 ≤ k) (m : ℤ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1),
        (∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = m - (i : ℤ)}, genMultinom a) =
      ∑ᶠ a ∈ {a : Fin k → ℤ | m - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ m}, genMultinom a := by
  induction j with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero]
    exact finsum_mem_congr (by ext a; simp only [Set.mem_ofPred_eq]; omega) fun _ _ ↦ rfl
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    let S₁ : Set (Fin k → ℤ) := {a | m - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ m}
    let S₂ : Set (Fin k → ℤ) := {a | weightedSum a = m - ((j + 1 : ℕ) : ℤ)}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]; intro a ha₁ ha₂; simp only [S₁, S₂, Set.mem_ofPred_eq] at ha₁ ha₂
      omega
    have hfin₁ : (S₁ ∩ Function.support genMultinom).Finite :=
      (finite_weightedSum_Icc_and_genMultinom_ne_zero hk (m - (j : ℤ)) m).subset
        fun _ ⟨⟨hlo, hhi⟩, hne⟩ ↦ ⟨hlo, hhi, hne⟩
    have hfin₂ : (S₂ ∩ Function.support genMultinom).Finite :=
      finite_weightedSum_eq_and_genMultinom_ne_zero hk (m - ((j + 1 : ℕ) : ℤ))
    rw [← finsum_mem_union' hdisj hfin₁ hfin₂]
    exact finsum_mem_congr (by ext a; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]; omega)
      fun _ _ ↦ rfl

/-- Explicit generalized multinomial formula for all standard basis sequences `B^{(j)}_n`
(`0 ≤ j < k`, `2 ≤ k`) over `ℤ`. -/
theorem basisSeq_eq_finsum_genMultinom_int {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) (n : ℤ) :
    basisSeq ℤ k j n = ∑ᶠ a ∈ {a : Fin k → ℤ |
        n - (k : ℤ) - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ n - (k : ℤ)}, genMultinom a := by
  rw [basisSeq_eq_sum_basisSeq_zero hk hj n]
  have hstep : ∑ i ∈ Finset.range (j + 1), basisSeq ℤ k 0 (n - (i : ℤ)) =
      ∑ i ∈ Finset.range (j + 1),
        ∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = (n - (k : ℤ)) - (i : ℤ)}, genMultinom a :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [basisSeq_zero_eq_finsum_genMultinom_int hk (n - (i : ℤ))]
      exact finsum_mem_congr (by ext a; simp only [Set.mem_ofPred_eq]; ring_nf) fun _ _ ↦ rfl
  rw [hstep, sum_range_finsum_weightedSum hk (n - (k : ℤ)) j]

/-- Explicit generalized multinomial formula for all standard basis sequences `B^{(j)}_n`
(`0 ≤ j < k`, `2 ≤ k`) over any ring `R`. -/
theorem basisSeq_eq_finsum_genMultinom (R : Type*) [Ring R] {k j : ℕ} (hk : 2 ≤ k) (hj : j < k)
    (n : ℤ) :
    basisSeq R k j n = ∑ᶠ a ∈ {a : Fin k → ℤ |
        n - (k : ℤ) - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ n - (k : ℤ)},
      (genMultinom a : R) := by
  rw [← intCast_basisSeq R k j n, basisSeq_eq_finsum_genMultinom_int hk hj n]
  exact intCast_finsum_genMultinom R ((finite_weightedSum_Icc_and_genMultinom_ne_zero hk _ _).subset
    fun _ ⟨⟨hlo, hhi⟩, hne⟩ ↦ ⟨hlo, hhi, hne⟩)

/-- Equality of the single-hyperplane and interval-slab generalized multinomial formulas for
`B^{(k-1)}_n` (`2 ≤ k`). -/
theorem finsum_genMultinom_eq_of_last {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (∑ᶠ a ∈ {a : Fin k → ℤ | weightedSum a = n - (k : ℤ) + 1}, genMultinom a) =
      ∑ᶠ a ∈ {a : Fin k → ℤ |
          n - 2 * (k : ℤ) + 1 ≤ weightedSum a ∧ weightedSum a ≤ n - (k : ℤ)}, genMultinom a := by
  rw [← basisSeq_last_eq_finsum_genMultinom_int hk n,
    basisSeq_eq_finsum_genMultinom_int hk (by omega : k - 1 < k) n]
  exact finsum_mem_congr (by ext a; simp only [Set.mem_ofPred_eq]; omega) fun _ _ ↦ rfl

/-- Full expansion of any order-`k` Fibonacci sequence (`2 ≤ k`) over a commutative ring in terms
of its initial values and generalized multinomial sums. -/
theorem fibonacciSeq_eq_sum_finsum_genMultinom_mul {R : Type*} [CommRing R] {k : ℕ}
    (hk : 2 ≤ k) {F : ℤ → R} (hF : IsFibonacciSeq k F) (n : ℤ) :
    F n = ∑ j ∈ Finset.range k,
      (∑ᶠ a ∈ {a : Fin k → ℤ |
          n - (k : ℤ) - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ n - (k : ℤ)},
        (genMultinom a : R)) * F (j : ℤ) := by
  rw [fibonacciSeq_eq_sum_basisSeq_mul hk hF n]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [basisSeq_eq_finsum_genMultinom R hk (Finset.mem_range.mp hj) n]

end BasisMultinomialFormulas

/-! ### Combinatorial tiling sequence `C`, `BoardTiling` bridge, and errata counterexamples -/

section CombinatorialTiling

private theorem isFibonacciSeq_kGenFib_int (k : ℕ) : IsFibonacciSeq k (Int.kGenFib k) := by
  rw [isFibonacciSeq_iff]; intro n
  by_cases hk : 2 ≤ k
  · rw [Int.kGenFib_eq_sum hk n]
    refine Finset.sum_bij (fun i _ ↦ i.toNat)
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨(j : ℤ), Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
        Int.toNat_natCast j⟩)
      fun i hi ↦ by have := Finset.mem_Icc.mp hi; congr 1; omega
  · have hk' : k < 2 := by omega
    simp [Int.kGenFib_of_lt_two hk']

/-- The element `C` in `fibonacciSpace R k` realized directly via the canonical two-sided
`k`-generalized Fibonacci sequence `Int.kGenFib k`. -/
def combinatorialElem (R : Type*) [Ring R] (k : ℕ) : fibonacciSpace R k :=
  ⟨fun n : ℤ ↦ (Int.kGenFib k n : R),
    mem_fibonacciSpace_iff.mpr ((isFibonacciSeq_kGenFib_int k).map (Int.castRingHom R))⟩

/-- The two-sided combinatorial sequence `C : ℤ → R` underlying `combinatorialElem R k`. -/
def combinatorialSeq (R : Type*) [Ring R] (k : ℕ) : ℤ → R := (combinatorialElem R k : ℤ → R)

/-- Unfolding lemma for `combinatorialElem`. -/
theorem combinatorialElem_def (R : Type*) [Ring R] (k : ℕ) :
    (combinatorialElem R k : ℤ → R) = fun n ↦ (Int.kGenFib k n : R) := by rfl

/-- Unfolding lemma for `combinatorialSeq`. -/
theorem combinatorialSeq_def (R : Type*) [Ring R] (k : ℕ) :
    combinatorialSeq R k = (combinatorialElem R k : ℤ → R) := by rfl

@[simp, grind =]
theorem coe_combinatorialElem {R : Type*} [Ring R] {k : ℕ} :
    (combinatorialElem R k : ℤ → R) = combinatorialSeq R k := by rfl

/-- Pointwise bridge identifying `combinatorialSeq R k` with the ring cast of `Int.kGenFib k`. -/
theorem combinatorialSeq_eq_kGenFib (R : Type*) [Ring R] (k : ℕ) (n : ℤ) :
    combinatorialSeq R k n = (Int.kGenFib k n : R) := by rfl

/-- Defining initial value `C_0 = 0` (`2 ≤ k`). -/
@[simp]
theorem combinatorialSeq_zero {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    combinatorialSeq R k 0 = 0 := by
  have _ := hk
  rw [combinatorialSeq_eq_kGenFib, Int.kGenFib_zero, Int.cast_zero]

/-- Defining initial value `C_1 = 1` (`2 ≤ k`). -/
@[simp]
theorem combinatorialSeq_one {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    combinatorialSeq R k 1 = 1 := by
  rw [combinatorialSeq_eq_kGenFib, Int.kGenFib_one hk, Int.cast_one]

/-- Prefix-sum equation `C_n = C_0 + C_1 + ... + C_{n-1}` for `2 ≤ n < k`. -/
theorem combinatorialSeq_eq_sum_prefix {R : Type*} [Ring R] {k n : ℕ}
    (hn2 : 2 ≤ n) (hnk : n < k) :
    combinatorialSeq R k (n : ℤ) = ∑ m ∈ Finset.range n, combinatorialSeq R k (m : ℤ) := by
  induction n, hn2 using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one,
      combinatorialSeq_zero (by omega), combinatorialSeq_one (by omega), zero_add,
      combinatorialSeq_eq_kGenFib, Int.kGenFib_eq_two_pow (by omega) (le_refl 2) (by omega)]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), combinatorialSeq_eq_kGenFib,
      combinatorialSeq_eq_kGenFib, Int.kGenFib_eq_two_pow (by omega) (by omega) (by omega),
      Int.kGenFib_eq_two_pow (by omega) hm (by omega),
      show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']
    push_cast; rw [two_mul]

/-- The combinatorial sequence `combinatorialSeq R k` satisfies the order-`k` Fibonacci
recurrence. -/
theorem isFibonacciSeq_combinatorialSeq {R : Type*} [Ring R] {k : ℕ} :
    IsFibonacciSeq k (combinatorialSeq R k) :=
  mem_fibonacciSpace_iff.mp (combinatorialElem R k).2

/-- Vanishing of `C_{-m}` on the negative window `1 ≤ m ≤ k - 2`. -/
theorem combinatorialSeq_neg_of_le {R : Type*} [Ring R] {k m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 2) :
    combinatorialSeq R k (-(m : ℤ)) = 0 := by
  rw [combinatorialSeq_eq_kGenFib, Int.kGenFib_neg_of_lt (by omega) (by omega), Int.cast_zero]

private lemma leftShiftEnd_pow_rightShiftEnd_pow {R : Type*} [Ring R] (k m : ℕ)
    (X : fibonacciSpace R k) :
    (leftShiftEnd R k ^ m) ((rightShiftEnd R k ^ m) X) = X := by
  refine Subtype.ext ?_; ext n
  rw [coe_leftShiftEnd_pow, coe_rightShiftEnd_pow, add_sub_cancel_right]

/-- Repaired shift identity `C = L^{k-2}(B^{(k-1)})` in `fibonacciSpace R k` (`2 ≤ k`). -/
theorem combinatorialElem_eq_leftShiftEnd_pow {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    combinatorialElem R k = (leftShiftEnd R k ^ (k - 2)) (basisElem R k (k - 1)) := by
  have hr : (rightShiftEnd R k ^ (k - 2)) (combinatorialElem R k) = basisElem R k (k - 1) := by
    refine ext_fibonacciSpace fun j hj ↦ ?_
    rw [coe_rightShiftEnd_pow, coe_combinatorialElem, coe_basisElem]
    by_cases hj_lt : j < k - 2
    · rw [show (j : ℤ) - ((k - 2 : ℕ) : ℤ) = -(((k - 2 - j : ℕ) : ℤ)) by omega,
        combinatorialSeq_neg_of_le (by omega) (by omega), basisSeq_of_lt_ne hj (by omega)]
    · rcases eq_or_ne j (k - 2) with rfl | hj_ne
      · rw [sub_self, combinatorialSeq_zero hk, basisSeq_of_lt_ne hj (by omega)]
      · have hj_last : j = k - 1 := by omega
        subst hj_last
        rw [show ((k - 1 : ℕ) : ℤ) - ((k - 2 : ℕ) : ℤ) = 1 by omega,
          combinatorialSeq_one hk, basisSeq_self hj]
  rw [← hr, leftShiftEnd_pow_rightShiftEnd_pow]

/-- Pointwise shift formula `C_n = B^{(k-1)}_{n + (k - 2)}` (`2 ≤ k`). -/
theorem combinatorialSeq_eq_basisSeq_last_shift {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k)
    (n : ℤ) :
    combinatorialSeq R k n = basisSeq R k (k - 1) (n + ((k - 2 : ℕ) : ℤ)) := by
  have h := congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) n)
    (combinatorialElem_eq_leftShiftEnd_pow (R := R) hk)
  simpa [coe_leftShiftEnd_pow] using h

/-- Counterexample to the right-shift formula `C = R^{k-2}(B^{(k-1)})`: over any characteristic-zero
ring `R` and any order `3 ≤ k`, `combinatorialElem R k` is distinct from
`(rightShiftEnd R k ^ (k - 2)) (basisElem R k (k - 1))`. -/
theorem combinatorialElem_ne_rightShiftEnd_pow {R : Type*} [Ring R] [CharZero R] {k : ℕ}
    (hk : 3 ≤ k) :
    combinatorialElem R k ≠ (rightShiftEnd R k ^ (k - 2)) (basisElem R k (k - 1)) := by
  intro hEq
  have hval := congr_arg (fun Y : fibonacciSpace R k ↦ (Y : ℤ → R) (((k - 2 : ℕ) : ℤ))) hEq
  have hb0 : basisSeq R k (k - 1) 0 = 0 := by
    simpa using basisSeq_of_lt_ne (R := R) (k := k) (n := 0) (j := k - 1) (by omega) (by omega)
  rw [coe_combinatorialElem, coe_rightShiftEnd_pow, sub_self, coe_basisElem, hb0,
    combinatorialSeq_eq_kGenFib] at hval
  rcases eq_or_ne k 3 with rfl | hk3
  · rw [show ((3 - 2 : ℕ) : ℤ) = 1 by decide, Int.kGenFib_one (by omega), Int.cast_one] at hval
    exact one_ne_zero hval
  · rw [Int.kGenFib_eq_two_pow (by omega) (by omega) (by omega)] at hval
    have hcast : (((2 ^ (k - 2 - 2) : ℕ) : R)) = 0 := by simpa using hval
    exact Nat.cast_ne_zero.mpr (by positivity) hcast

/-- Concrete real counterexample at `k = 3`:
`combinatorialElem ℝ 3 ≠ rightShiftEnd ℝ 3 (basisElem ℝ 3 2)`. -/
theorem combinatorialElem_real_three_ne_rightShiftEnd :
    combinatorialElem ℝ 3 ≠ rightShiftEnd ℝ 3 (basisElem ℝ 3 2) := by
  simpa using combinatorialElem_ne_rightShiftEnd_pow (R := ℝ) (k := 3) (by omega)

/-- Concrete complex counterexample at `k = 3`:
`combinatorialElem ℂ 3 ≠ rightShiftEnd ℂ 3 (basisElem ℂ 3 2)`. -/
theorem combinatorialElem_complex_three_ne_rightShiftEnd :
    combinatorialElem ℂ 3 ≠ rightShiftEnd ℂ 3 (basisElem ℂ 3 2) := by
  simpa using combinatorialElem_ne_rightShiftEnd_pow (R := ℂ) (k := 3) (by omega)

/-- Repaired integer-indexed board-tiling identity (`2 ≤ k`): for all `n ≥ -(k - 2)`, `C_n` equals
the `{1, ..., k}`-board tiling count at index `n - 1`. -/
theorem combinatorialSeq_eq_boardTilingCount_sub_one {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn : -((k - 2 : ℕ) : ℤ) ≤ n) :
    combinatorialSeq ℤ k n = (Finpartition.boardTilingCount (Set.Icc 1 k) (n - 1) : ℤ) := by
  have hS : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ) = Set.Icc 1 k := Finset.coe_Icc 1 k
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  have hstep : ∀ d : ℕ, combinatorialSeq ℤ k (-((k - 2 : ℕ) : ℤ) + (d : ℤ)) =
      (Finpartition.boardTilingCount (Set.Icc 1 k)
        (-((k - 2 : ℕ) : ℤ) + (d : ℤ) - 1) : ℤ) := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      set m : ℤ := -((k - 2 : ℕ) : ℤ) + (d : ℤ)
      by_cases hm0 : m ≤ 0
      · rcases eq_or_lt_of_le hm0 with hm_eq | hm_lt
        · rw [hm_eq, combinatorialSeq_zero hk, zero_sub,
            Finpartition.boardTilingCount_of_neg (by omega), Nat.cast_zero]
        · lift -m to ℕ using (by omega : 0 ≤ -m) with r hr
          rw [show m = -(r : ℤ) by omega, combinatorialSeq_neg_of_le (by omega) (by omega),
            Finpartition.boardTilingCount_of_neg (by omega), Nat.cast_zero]
      · by_cases hm1 : m = 1
        · rw [hm1, combinatorialSeq_one hk, sub_self, Finpartition.boardTilingCount_zero,
            Nat.cast_one]
        · rw [isFibonacciSeq_combinatorialSeq.apply m]
          have hbt := Finpartition.boardTilingCount_finset_eq_sum h0 (m := m - 1) (by omega)
          rw [hS] at hbt; rw [hbt, Nat.cast_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          rw [show m - (l : ℤ) = -((k - 2 : ℕ) : ℤ) + ((d - l : ℕ) : ℤ) by omega,
            show m - 1 - (l : ℤ) = -((k - 2 : ℕ) : ℤ) + ((d - l : ℕ) : ℤ) - 1 by omega]
          exact ih (d - l) (by omega)
  lift n + ((k - 2 : ℕ) : ℤ) to ℕ using (by omega) with d hd
  rw [show n = -((k - 2 : ℕ) : ℤ) + (d : ℤ) by omega]
  exact hstep d

/-- Repaired enumeration formula (`2 ≤ k`): the number of tilings of `[n]` by contiguous tiles of
lengths in `{1, ..., k}` equals `C_{n + 1}`. -/
theorem card_boardTilings_Icc_eq_combinatorialSeq_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (#(Finpartition.boardTilings (Set.Icc 1 k) n) : ℤ) = combinatorialSeq ℤ k ((n : ℤ) + 1) := by
  rw [combinatorialSeq_eq_boardTilingCount_sub_one hk (by omega), add_sub_cancel_right,
    Finpartition.boardTilingCount_ofNat]

/-- At index `2`, the combinatorial sequence `C_2` equals `1` (`2 ≤ k`). -/
theorem combinatorialSeq_two {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    combinatorialSeq R k 2 = 1 := by
  rw [combinatorialSeq_eq_kGenFib, Int.kGenFib_two hk, Int.cast_one]

/-- At index `3`, the combinatorial sequence `C_3` equals `2` (`2 ≤ k`). -/
theorem combinatorialSeq_three {R : Type*} [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    combinatorialSeq R k 3 = 2 := by
  rw [combinatorialSeq_eq_kGenFib]
  rcases eq_or_ne k 2 with rfl | hk2
  · have hrec := Int.kGenFib_eq_sum (by omega : 2 ≤ 2) 3
    rw [(by decide : (Finset.Icc (1 : ℤ) (2 : ℕ)) = {1, 2}), Finset.sum_pair (by decide)] at hrec
    norm_num [Int.kGenFib_two (by omega : 2 ≤ 2), Int.kGenFib_one (by omega : 2 ≤ 2)] at hrec
    rw [hrec]; norm_num
  · change (Int.kGenFib k (3 : ℕ) : R) = 2
    rw [Int.kGenFib_eq_two_pow hk (n := 3) (by omega) (by omega)]
    norm_num

/-- A `1 × 2` board has exactly `2` tilings by `{1, 2}`-tiles. -/
theorem card_boardTilings_one_two_two :
    #(Finpartition.boardTilings ({1, 2} : Set ℕ) 2) = 2 := by
  rw [Finpartition.card_boardTilings_one_two]; decide

/-- Counterexample to the unshifted `{1, 2}`-tiling count at `n = 2`: a `1 × 2` board has `2`
tilings whereas `Nat.fib 2 = 1`. -/
theorem card_boardTilings_one_two_two_ne_fib_two :
    #(Finpartition.boardTilings ({1, 2} : Set ℕ) 2) ≠ Nat.fib 2 := by
  rw [card_boardTilings_one_two_two, Nat.fib_two]; decide

/-- For `2 ≤ k`, a `1 × 2` board has exactly `2` tilings by tiles of lengths in `{1, ..., k}`. -/
theorem card_boardTilings_Icc_two {k : ℕ} (hk : 2 ≤ k) :
    (#(Finpartition.boardTilings (Set.Icc 1 k) 2) : ℤ) = 2 := by
  rw [card_boardTilings_Icc_eq_combinatorialSeq_succ hk 2]; exact combinatorialSeq_three hk

/-- Counterexample to the unshifted `{1, ..., k}`-tiling count at `n = 2` (`2 ≤ k`): a `1 × 2`
board admits `2` tilings whereas `C_2 = 1`. -/
theorem card_boardTilings_Icc_two_ne_combinatorialSeq_two {k : ℕ} (hk : 2 ≤ k) :
    (#(Finpartition.boardTilings (Set.Icc 1 k) 2) : ℤ) ≠ combinatorialSeq ℤ k 2 := by
  rw [card_boardTilings_Icc_two hk, combinatorialSeq_two hk]; decide

end CombinatorialTiling

/-! ### Concrete order-`5` pentanacci benchmark on `ℝ` and `ℂ` -/

section PentanacciBenchmark

/-- The concrete two-sided pentanacci sequence with initial values `(3, 1, 4, 1, 5)` in the real
vector space `fibonacciSpace ℝ 5`. -/
def examplePentanacciReal : fibonacciSpace ℝ 5 :=
  ⟨extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℝ),
    mem_fibonacciSpace_iff.mpr (isFibonacciSeq_extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℝ))⟩

/-- The concrete two-sided pentanacci sequence with initial values `(3, 1, 4, 1, 5)` in the complex
vector space `fibonacciSpace ℂ 5`. -/
def examplePentanacciComplex : fibonacciSpace ℂ 5 :=
  ⟨extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℂ),
    mem_fibonacciSpace_iff.mpr (isFibonacciSeq_extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℂ))⟩

/-- Unfolding lemma for `examplePentanacciReal`. -/
theorem examplePentanacciReal_def :
    examplePentanacciReal =
      ⟨extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℝ),
        mem_fibonacciSpace_iff.mpr
          (isFibonacciSeq_extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℝ))⟩ := by rfl

/-- Unfolding lemma for `examplePentanacciComplex`. -/
theorem examplePentanacciComplex_def :
    examplePentanacciComplex =
      ⟨extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℂ),
        mem_fibonacciSpace_iff.mpr
          (isFibonacciSeq_extendInit 5 (![3, 1, 4, 1, 5] : Fin 5 → ℂ))⟩ := by rfl

/-- Agreement of `examplePentanacciReal` with the integer benchmark `examplePentanacci` cast to
`ℝ`. -/
theorem intCast_examplePentanacci_real (n : ℤ) :
    (examplePentanacci n : ℝ) = examplePentanacciReal.1 n := by
  refine congr_fun (eq_of_isFibonacciSeq_of_eq_init
    (isFibonacciSeq_examplePentanacci.map (Int.castRingHom ℝ))
    (mem_fibonacciSpace_iff.mp examplePentanacciReal.2) fun j hj ↦ ?_) n
  simp only [Function.comp_apply, examplePentanacciReal_def,
    extendInit_natCast_of_lt (![3, 1, 4, 1, 5] : Fin 5 → ℝ) hj]
  rcases examplePentanacci_values with ⟨_, _, _, _, h0, h1, h2, h3, h4, _, _⟩
  rcases j with _ | _ | _ | _ | _ | j <;> first | omega | simp [h0, h1, h2, h3, h4]

/-- Agreement of `examplePentanacciComplex` with the integer benchmark `examplePentanacci` cast to
`ℂ`. -/
theorem intCast_examplePentanacci_complex (n : ℤ) :
    (examplePentanacci n : ℂ) = examplePentanacciComplex.1 n := by
  refine congr_fun (eq_of_isFibonacciSeq_of_eq_init
    (isFibonacciSeq_examplePentanacci.map (Int.castRingHom ℂ))
    (mem_fibonacciSpace_iff.mp examplePentanacciComplex.2) fun j hj ↦ ?_) n
  simp only [Function.comp_apply, examplePentanacciComplex_def,
    extendInit_natCast_of_lt (![3, 1, 4, 1, 5] : Fin 5 → ℂ) hj]
  rcases examplePentanacci_values with ⟨_, _, _, _, h0, h1, h2, h3, h4, _, _⟩
  rcases j with _ | _ | _ | _ | _ | j <;> first | omega | simp [h0, h1, h2, h3, h4]

/-- Full basis expansion of `examplePentanacciReal` across all `n : ℤ` via generalized multinomial
sums. -/
theorem examplePentanacciReal_eq_sum_finsum_genMultinom :
    ∀ n : ℤ, examplePentanacciReal.1 n =
      ∑ j ∈ Finset.range 5,
        (∑ᶠ a ∈ {a : Fin 5 → ℤ | n - 5 - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ n - 5},
          (genMultinom a : ℝ)) * examplePentanacciReal.1 (j : ℤ) :=
  fun n ↦ fibonacciSeq_eq_sum_finsum_genMultinom_mul (k := 5) (by omega)
    (mem_fibonacciSpace_iff.mp examplePentanacciReal.2) n

/-- Full basis expansion of `examplePentanacciComplex` across all `n : ℤ` via generalized
multinomial sums. -/
theorem examplePentanacciComplex_eq_sum_finsum_genMultinom :
    ∀ n : ℤ, examplePentanacciComplex.1 n =
      ∑ j ∈ Finset.range 5,
        (∑ᶠ a ∈ {a : Fin 5 → ℤ | n - 5 - (j : ℤ) ≤ weightedSum a ∧ weightedSum a ≤ n - 5},
          (genMultinom a : ℂ)) * examplePentanacciComplex.1 (j : ℤ) :=
  fun n ↦ fibonacciSeq_eq_sum_finsum_genMultinom_mul (k := 5) (by omega)
    (mem_fibonacciSpace_iff.mp examplePentanacciComplex.2) n

end PentanacciBenchmark

end Papers.arxiv_2304_02871
