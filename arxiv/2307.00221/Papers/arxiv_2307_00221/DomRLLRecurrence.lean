module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Enumeration, Recurrence, and Asymptotics of $0$-$3$-Dominant $\ell$-RLL Sequences

This module formalizes the enumeration, linear recurrence, characteristic equation, explicit
tables, asymptotic growth rate, and exact $n = 100$ count of $0$-$3$-dominant $\ell$-run-length
limited binary sequences $f(\ell, n)$ and $f_i(\ell, n)$ from Section IV-A (`\label{subsecA}`,
lines 245–312 and Remark 2 lines 331–333) of `main.tex`, using
standard Lean axioms:

1. **Lemma 5**:
   `zeroDomRLLSet`, `zeroDomRLLSet_nonempty`, `leadingZeroRun`, `zeroDomRLLLeadingSet`, the
   partition `card_zeroDomRLLSet_eq_sum_leading`, the shift bijection
   `card_zeroDomRLLLeadingSet_eq_zero`, and the recurrences `card_zeroDomRLLSet_eq_sum_zero`,
   `card_zeroDomRLLLeadingSet_zero_eq_sum_leading`, and `card_zeroDomRLLLeadingSet_zero_rec`.
2. **Example 1 Tables II & III**:
   Exact cardinalities and explicit Finset equalities `zeroDomRLLLeadingSet_four_{four..seven}_eq`
   and `zeroDomRLLSet_four_{seven,eight}_eq`.
3. **Characteristic function, unique positive root, and largest real root**:
   `rllDomCharFunction`, `exists_root_rllDomCharFunction`,
   `rllDomCharFunction_neg_of_nonneg_le_one`, `strictMonoOn_rllDomCharFunction_div_pow`,
   `existsUnique_pos_root_rllDomCharFunction`, `rllDomGrowthBase`, `rllDomGrowthBase_spec`, and
   `isGreatest_rllDomGrowthBase`.
4. **$\ell = 4$ bounds, asymptotic rate, and prefactor refutation (`Remark 2`, line 311)**:
   `rllDomGrowthBase_four_bounds`, `one_add_logb_rllDomGrowthBase_four_bounds`,
   `card_zeroDomRLLLeadingSet_four_le_three_fourths_pow`,
   `card_zeroDomRLLLeadingSet_four_bounds`, `card_zeroDomRLLSet_four_le_five_halves_pow`,
   `card_zeroDomRLLSet_four_bounds`, and `tendsto_logb_card_zeroDomRLLSet_four`.
5. **Exact $|f(4, 100)|$ (`main.tex:310–311`) and uniform prefactor bound**:
   `card_zeroDomRLLLeadingSet_four_100`, `card_zeroDomRLLSet_four_100`,
   `card_zeroDomRLLSet_four_100_bounds`, `card_zeroDomRLLSet_four_100_lt_two_pow_43`, and
   `card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow`.

## Main declarations

* `Papers.arxiv_2307_00221.zeroDomRLLSet`, `Papers.arxiv_2307_00221.zeroDomRLLSet_nonempty`,
  `Papers.arxiv_2307_00221.leadingZeroRun`, `Papers.arxiv_2307_00221.zeroDomRLLLeadingSet`
* `Papers.arxiv_2307_00221.card_zeroDomRLLSet_eq_sum_leading`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_eq_zero`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_eq_sum_zero`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_zero_eq_sum_leading`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_zero_rec`
* `Papers.arxiv_2307_00221.rllDomCharFunction`, `Papers.arxiv_2307_00221.rllDomGrowthBase`,
  `Papers.arxiv_2307_00221.rllDomGrowthBase_spec`,
  `Papers.arxiv_2307_00221.isGreatest_rllDomGrowthBase`,
  `Papers.arxiv_2307_00221.rllDomGrowthBase_four_bounds`,
  `Papers.arxiv_2307_00221.one_add_logb_rllDomGrowthBase_four_bounds`
* `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_four_le_three_fourths_pow`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_le_five_halves_pow`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_bounds`,
  `Papers.arxiv_2307_00221.tendsto_logb_card_zeroDomRLLSet_four`
* `Papers.arxiv_2307_00221.card_zeroDomRLLLeadingSet_four_100`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_100`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_100_bounds`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_100_lt_two_pow_43`,
  `Papers.arxiv_2307_00221.card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow`

## Source correspondence

* Section IV-A (`\label{subsecA}`, lines 245–312, 331–333): Lemma 5, Example 1
  Tables II & III, exact evaluation at $n = 100$, characteristic root
  analysis, and asymptotic growth rate in Remark 2.

## Formalization Notes

* `main.tex:310`: claims $|f(4, 100)| \approx 2^{43}$, whereas the exact recurrence yields
  $|f(4, 100)| = 3059961912097 \in (2^{41}, 2^{42})$ with $|f(4, 100)| < 0.35 \cdot 2^{43}$
  (`card_zeroDomRLLSet_four_100`, `card_zeroDomRLLSet_four_100_bounds`,
  `card_zeroDomRLLSet_four_100_lt_two_pow_43`).
* `main.tex:311`: claims $|f_0(4, n)| \approx \rho_4^n$ and $|f(4, n)| \approx 5\rho_4^n$, whereas
  $|f_0(4, n)| \le \frac{3}{4}\rho_4^n$ for $n \ge 3$, $|f(4, n)| \le \frac{5}{2}\rho_4^n$ for
  $n \ge 7$, and $|f(4, n)| < 2\rho_4^n$ for all $n \ge 10$
  (`card_zeroDomRLLLeadingSet_four_le_three_fourths_pow`,
  `card_zeroDomRLLSet_four_le_five_halves_pow`,
  `card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow`).
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Enumeration and Lemma 5 -/

/-- The finite set $f(\ell, n) \subseteq \mathbb{Z}_2^n$ of binary sequences of length $n$ that are
both $0$-$3$-dominant and $\ell$-run-length limited. -/
noncomputable def zeroDomRLLSet (ℓ n : ℕ) : Finset (Fin n → ZMod 2) :=
  @Finset.filter (Fin n → ZMod 2) (fun x ↦ IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x)
    (Classical.decPred _) Finset.univ

theorem zeroDomRLLSet_def (ℓ n : ℕ) :
    zeroDomRLLSet ℓ n =
      @Finset.filter (Fin n → ZMod 2) (fun x ↦ IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_zeroDomRLLSet {ℓ n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ zeroDomRLLSet ℓ n ↔ IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x := by
  classical simp [zeroDomRLLSet_def]

/-- The number of leading zeros in a binary sequence $\mathbf{x} \in \mathbb{Z}_2^n$. -/
def leadingZeroRun {n : ℕ} (x : Fin n → ZMod 2) : ℕ := List.leadingRun 0 (List.ofFn x)

theorem leadingZeroRun_def {n : ℕ} (x : Fin n → ZMod 2) :
    leadingZeroRun x = List.leadingRun 0 (List.ofFn x) := by rfl

/-- The subset $f_i(\ell, n) \subseteq f(\ell, n)$ of $0$-$3$-dominant, $\ell$-run-length limited
binary sequences of length $n$ whose initial run of zeros has exact length $i$. -/
noncomputable def zeroDomRLLLeadingSet (ℓ n i : ℕ) : Finset (Fin n → ZMod 2) :=
  (zeroDomRLLSet ℓ n).filter (fun x ↦ leadingZeroRun x = i)

theorem zeroDomRLLLeadingSet_def (ℓ n i : ℕ) :
    zeroDomRLLLeadingSet ℓ n i = (zeroDomRLLSet ℓ n).filter (fun x ↦ leadingZeroRun x = i) := by
  rfl

@[simp, grind =] theorem mem_zeroDomRLLLeadingSet {ℓ n i : ℕ} {x : Fin n → ZMod 2} :
    x ∈ zeroDomRLLLeadingSet ℓ n i ↔
      (IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x) ∧ leadingZeroRun x = i := by
  simp [zeroDomRLLLeadingSet_def]

/-- The leading zero run length of a length-$n$ binary word is at most $n$. -/
theorem leadingZeroRun_le_length {n : ℕ} (x : Fin n → ZMod 2) : leadingZeroRun x ≤ n := by
  simpa [leadingZeroRun_def, List.length_ofFn] using List.leadingRun_le_length 0 (List.ofFn x)

/-- In an $\ell$-run-length limited binary sequence, the leading zero run length is at most $\ell$.
-/
theorem leadingZeroRun_le_of_isRunLengthLimited {n ℓ : ℕ} {x : Fin n → ZMod 2}
    (h : IsRunLengthLimited ℓ x) : leadingZeroRun x ≤ ℓ :=
  (List.leadingRun_le_longestRun 0 (List.ofFn x)).trans
    ((isRunLengthLimited_iff_forall_hasMaxRun ℓ x).mp h 0)

/-- Partition of $f(\ell, n)$ by leading zero-run length $i \in \{0, \dots, \ell\}$:
$|f(\ell, n)| = \sum_{i=0}^\ell |f_i(\ell, n)|$. -/
theorem card_zeroDomRLLSet_eq_sum_leading (ℓ n : ℕ) :
    (zeroDomRLLSet ℓ n).card =
      ∑ i ∈ Finset.range (ℓ + 1), (zeroDomRLLLeadingSet ℓ n i).card := by
  simp only [zeroDomRLLLeadingSet_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  refine congrArg Finset.card (Finset.filter_true_of_mem fun x hx ↦ ?_).symm
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact leadingZeroRun_le_of_isRunLengthLimited (mem_zeroDomRLLSet.mp hx).2

private lemma zmod_two_eq_one_iff_ne_zero (b : ZMod 2) : b = 1 ↔ b ≠ 0 := by revert b; decide

private lemma le_leadingZeroRun_iff {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) :
    k ≤ leadingZeroRun x ↔ ∃ hk : k ≤ n, ∀ (j : ℕ) (hj : j < k), x ⟨j, by omega⟩ = 0 := by
  rw [leadingZeroRun_def]
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.ofFn_succ, List.leadingRun_cons]
      by_cases h0 : x 0 = 0
      · simp only [h0, ↓reduceIte, Nat.add_le_add_iff_right]
        rw [ih (fun i : Fin m ↦ x i.succ)]
        refine ⟨fun ⟨hk, hj⟩ ↦ ⟨by omega, fun j hj_lt ↦ ?_⟩,
          fun ⟨hk, hj⟩ ↦ ⟨by omega, fun j hj_lt ↦ hj (j + 1) (by omega)⟩⟩
        cases j with
        | zero => exact h0
        | succ j' => exact hj j' (by omega)
      · simp only [h0, ↓reduceIte]
        exact ⟨fun h ↦ by omega, fun ⟨_, hj⟩ ↦ False.elim (h0 (hj 0 (Nat.zero_lt_succ k)))⟩

private lemma leadingZeroRun_eq_iff_of_lt {n i : ℕ} (x : Fin n → ZMod 2) (hi : i < n) :
    leadingZeroRun x = i ↔ (∀ (j : ℕ) (hj : j < i), x ⟨j, by omega⟩ = 0) ∧ x ⟨i, hi⟩ = 1 := by
  have hiff : leadingZeroRun x = i ↔ i ≤ leadingZeroRun x ∧ ¬ (i + 1 ≤ leadingZeroRun x) := by
    omega
  rw [hiff, le_leadingZeroRun_iff, le_leadingZeroRun_iff]
  constructor
  · rintro ⟨⟨_, hzeros⟩, hnot⟩
    refine ⟨hzeros, (zmod_two_eq_one_iff_ne_zero _).mpr fun hxi ↦ hnot ⟨by omega, fun j hj ↦ ?_⟩⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact hzeros j hlt
    · exact hxi
  · rintro ⟨hzeros, hxi⟩
    refine ⟨⟨by omega, hzeros⟩, fun ⟨_, hall⟩ ↦ ?_⟩
    have h0 := hall i (Nat.lt_succ_self i)
    rw [hxi] at h0
    exact one_ne_zero h0

private lemma leadingZeroRun_eq_zero_iff_of_pos {n : ℕ} (x : Fin n → ZMod 2) (hn : 0 < n) :
    leadingZeroRun x = 0 ↔ x ⟨0, hn⟩ = 1 := by
  simpa using leadingZeroRun_eq_iff_of_lt x hn

private lemma zeroWeight_fin_three_gt_iff (w : Fin 3 → ZMod 2) :
    3 < 2 * zeroWeight w ↔
      (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 2 = 0) ∨ (w 1 = 0 ∧ w 2 = 0) := by
  rw [zeroWeight_eq_sum, Fin.sum_univ_three]
  have h : ∀ a b c : ZMod 2,
      3 < 2 * ((if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
        (if c = 0 then 1 else 0)) ↔
        (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by decide
  exact h (w 0) (w 1) (w 2)

private lemma isZeroDominant_three_iff {n : ℕ} (x : Fin n → ZMod 2) :
    IsZeroDominant 3 x ↔
      ∀ (p : ℕ) (hp : p + 3 ≤ n),
        (x ⟨p, by omega⟩ = 0 ∧ x ⟨p + 1, by omega⟩ = 0) ∨
        (x ⟨p, by omega⟩ = 0 ∧ x ⟨p + 2, by omega⟩ = 0) ∨
        (x ⟨p + 1, by omega⟩ = 0 ∧ x ⟨p + 2, by omega⟩ = 0) := by
  rw [isZeroDominant_iff_mul]
  refine forall₂_congr fun p hp ↦ ?_
  rw [zeroWeight_fin_three_gt_iff]
  have h0 : (0 : Fin 3).val = 0 := rfl
  have h1 : (1 : Fin 3).val = 1 := rfl
  have h2 : (2 : Fin 3).val = 2 := rfl
  simp only [subword_apply, h0, h1, h2, add_zero]

/-- For every $\ell \ge 2$ and every length $n$, the set $f(\ell, n)$ is nonempty (witnessed by
the period-$3$ sequence $1, 0, 0, 1, 0, 0, \dots$). -/
theorem zeroDomRLLSet_nonempty {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) : (zeroDomRLLSet ℓ n).Nonempty := by
  refine ⟨fun i ↦ if i.val % 3 = 0 then 1 else 0, mem_zeroDomRLLSet.mpr ⟨?_, ?_⟩⟩
  · rw [isZeroDominant_three_iff]
    intro p hp
    have hm : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · right; right
      simp [show (p + 1) % 3 ≠ 0 by omega, show (p + 2) % 3 ≠ 0 by omega]
    · left
      simp [show p % 3 ≠ 0 by omega, show (p + 1) % 3 ≠ 0 by omega]
    · right; left
      simp [show p % 3 ≠ 0 by omega, show (p + 2) % 3 ≠ 0 by omega]
  · rw [isRunLengthLimited_def]
    intro i k hi hconst
    by_contra hk
    have hk3 : 3 ≤ k := by omega
    have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · have h := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
      simp [h0, show (i + 1) % 3 ≠ 0 by omega] at h
    · have h := hconst ⟨0, by omega⟩ ⟨2, by omega⟩
      simp [show i % 3 ≠ 0 by omega, show (i + 2) % 3 = 0 by omega] at h
    · have h := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
      simp [show i % 3 ≠ 0 by omega, show (i + 1) % 3 = 0 by omega] at h

private lemma prefix_one_zero_zero_of_mem_zeroDomRLLLeadingSet_zero {ℓ n : ℕ}
    {w : Fin n → ZMod 2} (hw : w ∈ zeroDomRLLLeadingSet ℓ n 0) (hn : 3 ≤ n) :
    w ⟨0, by omega⟩ = 1 ∧ w ⟨1, by omega⟩ = 0 ∧ w ⟨2, by omega⟩ = 0 := by
  rw [mem_zeroDomRLLLeadingSet] at hw
  have hw0 : w ⟨0, by omega⟩ = 1 := (leadingZeroRun_eq_zero_iff_of_pos w (by omega)).mp hw.2
  have hdom := (isZeroDominant_three_iff w).mp hw.1.1 0 (by omega)
  simp only [zero_add] at hdom
  rcases hdom with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, h2⟩
  · rw [hw0] at h0; exact False.elim (one_ne_zero h0)
  · rw [hw0] at h0; exact False.elim (one_ne_zero h0)
  · exact ⟨hw0, h1, h2⟩

private def dropPrefix {n : ℕ} (i : ℕ) (x : Fin n → ZMod 2) : Fin (n - i) → ZMod 2 :=
  fun j ↦ x ⟨i + j.val, by omega⟩

private def prependZeros {n : ℕ} (i : ℕ) (w : Fin (n - i) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ if h : j.val < i then 0 else w ⟨j.val - i, by omega⟩

private lemma dropPrefix_prependZeros {n : ℕ} (i : ℕ) (w : Fin (n - i) → ZMod 2) :
    dropPrefix i (prependZeros i w) = w := by
  funext j
  have hnot : ¬ (i + j.val < i) := by omega
  simp only [dropPrefix, prependZeros, hnot, ↓reduceDIte]
  exact congrArg w (Fin.ext (Nat.add_sub_cancel_left i j.val))

private lemma prependZeros_dropPrefix {n i : ℕ} (hi : i ≤ n) {x : Fin n → ZMod 2}
    (hzeros : ∀ (j : ℕ) (hj : j < i), x ⟨j, by omega⟩ = 0) :
    prependZeros i (dropPrefix i x) = x := by
  funext j
  simp only [prependZeros, dropPrefix]
  split_ifs with h
  · exact (hzeros j.val h).symm
  · exact congrArg x (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))

private lemma dropPrefix_mem_zeroDomRLLLeadingSet_zero {ℓ n i : ℕ} (hn : i + 3 ≤ n)
    {x : Fin n → ZMod 2} (hx : x ∈ zeroDomRLLLeadingSet ℓ n i) :
    dropPrefix i x ∈ zeroDomRLLLeadingSet ℓ (n - i) 0 := by
  rw [mem_zeroDomRLLLeadingSet] at hx ⊢
  obtain ⟨⟨hdom, hrll⟩, hlead⟩ := hx
  obtain ⟨_, hxi⟩ := (leadingZeroRun_eq_iff_of_lt x (by omega)).mp hlead
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isZeroDominant_three_iff] at hdom ⊢
    intro p hp
    simpa [dropPrefix, Nat.add_assoc] using hdom (i + p) (by omega)
  · rw [isRunLengthLimited_def] at hrll ⊢
    intro p k hp hconst
    exact hrll (i + p) k (by omega) fun a b ↦ by
      simpa [dropPrefix, Nat.add_assoc] using hconst a b
  · rw [leadingZeroRun_eq_zero_iff_of_pos _ (by omega)]
    simpa [dropPrefix] using hxi

private lemma prependZeros_mem_zeroDomRLLLeadingSet {ℓ n i : ℕ} (hi : i ≤ ℓ) (hn : i + 3 ≤ n)
    {w : Fin (n - i) → ZMod 2} (hw : w ∈ zeroDomRLLLeadingSet ℓ (n - i) 0) :
    prependZeros i w ∈ zeroDomRLLLeadingSet ℓ n i := by
  have ⟨hw0, hw1, hw2⟩ := prefix_one_zero_zero_of_mem_zeroDomRLLLeadingSet_zero hw (by omega)
  rw [mem_zeroDomRLLLeadingSet] at hw ⊢
  obtain ⟨⟨hdom, hrll⟩, _⟩ := hw
  have hval_zero_of_ne : ∀ (q : ℕ) (hq : q < i + 3), q ≠ i →
      prependZeros i w ⟨q, by omega⟩ = 0 := fun q hq hne ↦ by
    simp only [prependZeros]
    split_ifs with hlt
    · rfl
    · rcases (show q - i = 1 ∨ q - i = 2 by omega) with h1 | h2
      · exact (congrArg w (Fin.ext h1)).trans hw1
      · exact (congrArg w (Fin.ext h2)).trans hw2
  have hval_i : prependZeros i w ⟨i, by omega⟩ = 1 := by
    simp only [prependZeros, lt_irrefl, ↓reduceDIte]
    exact (congrArg w (Fin.ext (Nat.sub_self i))).trans hw0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isZeroDominant_three_iff] at hdom ⊢
    intro p hp
    by_cases hpi : p < i
    · by_cases hp1 : p + 1 = i
      · right; left
        exact ⟨hval_zero_of_ne p (by omega) (by omega),
          hval_zero_of_ne (p + 2) (by omega) (by omega)⟩
      · left
        exact ⟨hval_zero_of_ne p (by omega) (by omega),
          hval_zero_of_ne (p + 1) (by omega) hp1⟩
    · have hsub : ∀ (r : ℕ) (hr : r < 3),
          prependZeros i w ⟨p + r, by omega⟩ = w ⟨(p - i) + r, by omega⟩ := fun r hr ↦ by
        have hnot : ¬ (p + r < i) := by omega
        simp only [prependZeros, hnot, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; omega))
      have h0 := hsub 0 (by omega); simp only [add_zero] at h0
      rw [h0, hsub 1 (by omega), hsub 2 (by omega)]
      exact hdom (p - i) (by omega)
  · rw [isRunLengthLimited_def] at hrll ⊢
    intro p k hp hconst
    by_cases hpk : p + k ≤ i
    · omega
    · by_cases hpi : i ≤ p
      · refine hrll (p - i) k (by omega) fun a b ↦ ?_
        have ha : prependZeros i w ⟨p + a.val, by omega⟩ = w ⟨p - i + a.val, by omega⟩ := by
          have hnot : ¬ (p + a.val < i) := by omega
          simp only [prependZeros, hnot, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp; omega))
        have hb : prependZeros i w ⟨p + b.val, by omega⟩ = w ⟨p - i + b.val, by omega⟩ := by
          have hnot : ¬ (p + b.val < i) := by omega
          simp only [prependZeros, hnot, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp; omega))
        exact ha.symm.trans ((hconst a b).trans hb)
      · exfalso
        have h0 := hconst ⟨0, by omega⟩ ⟨i - p, by omega⟩
        have hleft : prependZeros i w ⟨p + 0, by omega⟩ = 0 := by
          simp [prependZeros, show p < i by omega]
        have hright : prependZeros i w ⟨p + (i - p), by omega⟩ = 1 :=
          (congrArg (prependZeros i w) (Fin.ext (by dsimp; omega))).trans hval_i
        rw [hleft, hright] at h0
        exact zero_ne_one h0
  · rw [leadingZeroRun_eq_iff_of_lt _ (by omega)]
    exact ⟨fun j hj ↦ by simp [prependZeros, hj], hval_i⟩

/-- Bijection equality $|f_i(\ell, n)| = |f_0(\ell, n - i)|$ for $i \le \ell$ and $i + 3 \le n$,
obtained by stripping the initial run of $i$ zeros before the first $1$. -/
theorem card_zeroDomRLLLeadingSet_eq_zero {ℓ n i : ℕ} (hi : i ≤ ℓ) (hn : i + 3 ≤ n) :
    (zeroDomRLLLeadingSet ℓ n i).card = (zeroDomRLLLeadingSet ℓ (n - i) 0).card := by
  refine Finset.card_bij (fun x _ ↦ dropPrefix i x)
    (fun x hx ↦ dropPrefix_mem_zeroDomRLLLeadingSet_zero hn hx)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun w hw ↦ ⟨prependZeros i w, prependZeros_mem_zeroDomRLLLeadingSet hi hn hw,
      dropPrefix_prependZeros i w⟩)
  have hz₁ := ((leadingZeroRun_eq_iff_of_lt x₁ (by omega)).mp
    (mem_zeroDomRLLLeadingSet.mp hx₁).2).1
  have hz₂ := ((leadingZeroRun_eq_iff_of_lt x₂ (by omega)).mp
    (mem_zeroDomRLLLeadingSet.mp hx₂).2).1
  rw [← prependZeros_dropPrefix (by omega) hz₁, ← prependZeros_dropPrefix (by omega) hz₂, heq]

/-- First recurrence equation of Lemma 5: for $\ell + 3 \le n$,
$|f(\ell, n)| = \sum_{i=0}^\ell |f_0(\ell, n - i)|$. -/
theorem card_zeroDomRLLSet_eq_sum_zero {ℓ n : ℕ} (hn : ℓ + 3 ≤ n) :
    (zeroDomRLLSet ℓ n).card =
      ∑ i ∈ Finset.range (ℓ + 1), (zeroDomRLLLeadingSet ℓ (n - i) 0).card := by
  rw [card_zeroDomRLLSet_eq_sum_leading]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  exact card_zeroDomRLLLeadingSet_eq_zero hi (by omega)

private def prepend100 {n : ℕ} (y : Fin (n - 3) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ if j.val = 0 then 1 else if h : j.val < 3 then 0 else y ⟨j.val - 3, by omega⟩

private lemma dropPrefix_three_prepend100 {n : ℕ} (y : Fin (n - 3) → ZMod 2) :
    dropPrefix 3 (prepend100 y) = y := by
  funext j
  have h0 : ¬ (3 + j.val = 0) := by omega
  have h3 : ¬ (3 + j.val < 3) := by omega
  simp only [dropPrefix, prepend100, h0, h3, ↓reduceIte, ↓reduceDIte]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel_left 3 j.val))

private lemma prepend100_dropPrefix_three {ℓ n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → ZMod 2} (hx : x ∈ zeroDomRLLLeadingSet ℓ n 0) :
    prepend100 (dropPrefix 3 x) = x := by
  have ⟨hx0, hx1, hx2⟩ := prefix_one_zero_zero_of_mem_zeroDomRLLLeadingSet_zero hx hn
  funext j
  simp only [prepend100, dropPrefix]
  split_ifs with h0 hlt
  · exact ((congrArg x (Fin.ext h0)).trans hx0).symm
  · rcases (show j.val = 1 ∨ j.val = 2 by omega) with h1 | h2
    · exact ((congrArg x (Fin.ext h1)).trans hx1).symm
    · exact ((congrArg x (Fin.ext h2)).trans hx2).symm
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma dropPrefix_three_mem_zeroDomRLLSet_and_leading_le {ℓ n : ℕ}
    (hℓ : 2 ≤ ℓ) (hn : 6 ≤ n) {x : Fin n → ZMod 2} (hx : x ∈ zeroDomRLLLeadingSet ℓ n 0) :
    dropPrefix 3 x ∈ zeroDomRLLSet ℓ (n - 3) ∧ leadingZeroRun (dropPrefix 3 x) ≤ ℓ - 2 := by
  have ⟨_, hx1, hx2⟩ := prefix_one_zero_zero_of_mem_zeroDomRLLLeadingSet_zero hx (by omega)
  rw [mem_zeroDomRLLLeadingSet] at hx
  obtain ⟨⟨hdom, hrll⟩, _⟩ := hx
  rw [isRunLengthLimited_def] at hrll
  refine ⟨mem_zeroDomRLLSet.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isZeroDominant_three_iff] at hdom ⊢
    intro p hp
    simpa [dropPrefix, Nat.add_assoc] using hdom (3 + p) (by omega)
  · rw [isRunLengthLimited_def]
    intro p k hp hconst
    exact hrll (3 + p) k (by omega) fun a b ↦ by
      simpa [dropPrefix, Nat.add_assoc] using hconst a b
  · set i := leadingZeroRun (dropPrefix 3 x)
    obtain ⟨hi_len, hzeros⟩ := (le_leadingZeroRun_iff (dropPrefix 3 x) i).mp le_rfl
    have hconst_i2 : i + 2 ≤ ℓ := by
      refine hrll 1 (i + 2) (by omega) fun a b ↦ ?_
      have hzero_at : ∀ r : Fin (i + 2), x ⟨1 + r.val, by omega⟩ = 0 := fun r ↦ by
        rcases eq_or_ne r.val 0 with hr0 | hr0
        · exact (congrArg x (Fin.ext (by dsimp; omega))).trans hx1
        · rcases eq_or_ne r.val 1 with hr1 | hr1
          · exact (congrArg x (Fin.ext (by dsimp; omega))).trans hx2
          · simpa [dropPrefix, show 3 + (r.val - 2) = 1 + r.val by omega] using
              hzeros (r.val - 2) (by omega)
      exact (hzero_at a).trans (hzero_at b).symm
    omega

private lemma prepend100_mem_zeroDomRLLLeadingSet_zero {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 6 ≤ n)
    {y : Fin (n - 3) → ZMod 2} (hy : y ∈ zeroDomRLLSet ℓ (n - 3))
    (hlead : leadingZeroRun y ≤ ℓ - 2) :
    prepend100 y ∈ zeroDomRLLLeadingSet ℓ n 0 := by
  rw [mem_zeroDomRLLSet] at hy
  obtain ⟨hdom, hrll⟩ := hy
  rw [mem_zeroDomRLLLeadingSet]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isZeroDominant_three_iff] at hdom ⊢
    intro p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · right; right; exact ⟨rfl, rfl⟩
    · rcases eq_or_ne p 1 with rfl | hp1
      · left; exact ⟨rfl, rfl⟩
      · rcases eq_or_ne p 2 with rfl | hp2
        · rcases hdom 0 (by omega) with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
          · left; exact ⟨rfl, h0⟩
          · left; exact ⟨rfl, h0⟩
          · right; left; exact ⟨rfl, h1⟩
        · have hsub : ∀ (r : ℕ) (hr : r < 3),
              prepend100 y ⟨p + r, by omega⟩ = y ⟨(p - 3) + r, by omega⟩ := fun r hr ↦ by
            have h0 : ¬ (p + r = 0) := by omega
            have h3 : ¬ (p + r < 3) := by omega
            simp only [prepend100, h0, h3, ↓reduceIte, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp; omega))
          have h0 := hsub 0 (by omega); simp only [add_zero] at h0
          rw [h0, hsub 1 (by omega), hsub 2 (by omega)]
          exact hdom (p - 3) (by omega)
  · rw [isRunLengthLimited_def] at hrll ⊢
    intro p k hp hconst
    by_cases hk1 : k ≤ 1
    · omega
    · rcases eq_or_ne p 0 with rfl | hp0
      · exfalso
        have h01 := hconst ⟨0, by omega⟩ ⟨1, by omega⟩
        change (1 : ZMod 2) = 0 at h01
        exact one_ne_zero h01
      · by_cases hp3 : 3 ≤ p
        · refine hrll (p - 3) k (by omega) fun a b ↦ ?_
          have ha : prepend100 y ⟨p + a.val, by omega⟩ = y ⟨p - 3 + a.val, by omega⟩ := by
            have h0 : ¬ (p + a.val = 0) := by omega
            have h3 : ¬ (p + a.val < 3) := by omega
            simp only [prepend100, h0, h3, ↓reduceIte, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp; omega))
          have hb : prepend100 y ⟨p + b.val, by omega⟩ = y ⟨p - 3 + b.val, by omega⟩ := by
            have h0 : ¬ (p + b.val = 0) := by omega
            have h3 : ¬ (p + b.val < 3) := by omega
            simp only [prepend100, h0, h3, ↓reduceIte, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp; omega))
          exact ha.symm.trans ((hconst a b).trans hb)
        · have hp_zero : prepend100 y ⟨p, by omega⟩ = 0 := by
            simp [prepend100, hp0, show p < 3 by omega]
          have hle_lead : p + k - 3 ≤ leadingZeroRun y := by
            rw [le_leadingZeroRun_iff]
            refine ⟨by omega, fun j hj ↦ ?_⟩
            have hj_eq := hconst ⟨3 + j - p, by omega⟩ ⟨0, by omega⟩
            have hleft : prepend100 y ⟨p + (3 + j - p), by omega⟩ = y ⟨j, by omega⟩ := by
              have h0 : ¬ (p + (3 + j - p) = 0) := by omega
              have h3 : ¬ (p + (3 + j - p) < 3) := by omega
              simp only [prepend100, h0, h3, ↓reduceIte, ↓reduceDIte]
              exact congrArg y (Fin.ext (by dsimp; omega))
            have hright : prepend100 y ⟨p + 0, by omega⟩ = 0 := by simpa using hp_zero
            exact hleft.symm.trans (hj_eq.trans hright)
          omega
  · rw [leadingZeroRun_eq_zero_iff_of_pos _ (by omega)]; rfl

/-- Prefix-$100$ decomposition of $f_0(\ell, n)$ for $2 \le \ell$ and $6 \le n$:
$|f_0(\ell, n)| = \sum_{i=0}^{\ell-2} |f_i(\ell, n - 3)|$. -/
theorem card_zeroDomRLLLeadingSet_zero_eq_sum_leading {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 6 ≤ n) :
    (zeroDomRLLLeadingSet ℓ n 0).card =
      ∑ i ∈ Finset.range (ℓ - 1), (zeroDomRLLLeadingSet ℓ (n - 3) i).card := by
  simp only [zeroDomRLLLeadingSet_def ℓ (n - 3)]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ dropPrefix 3 x) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨hmem, hle⟩ := dropPrefix_three_mem_zeroDomRLLSet_and_leading_le hℓ hn hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hmem, by omega⟩
  · rw [← prepend100_dropPrefix_three (by omega) hx₁,
      ← prepend100_dropPrefix_three (by omega) hx₂, heq]
  · rw [Finset.mem_filter, Finset.mem_range] at hy
    exact ⟨prepend100 y, prepend100_mem_zeroDomRLLLeadingSet_zero hℓ hn hy.1 (by omega),
      dropPrefix_three_prepend100 y⟩

/-- Second recurrence equation of Lemma 5: for $2 \le \ell$ and $\ell + 4 \le n$,
$|f_0(\ell, n)| = \sum_{i=0}^{\ell-2} |f_0(\ell, n - 3 - i)|$. -/
theorem card_zeroDomRLLLeadingSet_zero_rec {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : ℓ + 4 ≤ n) :
    (zeroDomRLLLeadingSet ℓ n 0).card =
      ∑ i ∈ Finset.range (ℓ - 1), (zeroDomRLLLeadingSet ℓ (n - 3 - i) 0).card := by
  rw [card_zeroDomRLLLeadingSet_zero_eq_sum_leading hℓ (by omega)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact card_zeroDomRLLLeadingSet_eq_zero (by omega) (by omega)

/-! ### Example 1: Tables II and III (`\label{t1}`, $\ell = 4$) -/

private instance instDecidableIsZeroDominantThree {n : ℕ} (x : Fin n → ZMod 2) :
    Decidable (IsZeroDominant 3 x) :=
  decidable_of_iff
    (∀ p : Fin (n + 1),
      if hp : p.val + 3 ≤ n then
        (x ⟨p.val, by omega⟩ = 0 ∧ x ⟨p.val + 1, by omega⟩ = 0) ∨
        (x ⟨p.val, by omega⟩ = 0 ∧ x ⟨p.val + 2, by omega⟩ = 0) ∨
        (x ⟨p.val + 1, by omega⟩ = 0 ∧ x ⟨p.val + 2, by omega⟩ = 0)
      else True)
    ((isZeroDominant_three_iff x).trans
      ⟨fun h p ↦ by split_ifs with hp; exact h p.val hp,
        fun h p hp ↦ by simpa [hp] using h ⟨p, by omega⟩⟩).symm

private lemma isRunLengthLimited_iff_forall_succ {n ℓ : ℕ} (x : Fin n → ZMod 2) :
    IsRunLengthLimited ℓ x ↔
      ∀ p : Fin (n + 1),
        if hp : p.val + (ℓ + 1) ≤ n then
          ¬ (∀ a : Fin (ℓ + 1), x ⟨p.val + a.val, by omega⟩ = x ⟨p.val, by omega⟩)
        else True := by
  rw [isRunLengthLimited_iff_not_exists_const_succ]
  constructor
  · intro h p
    split_ifs with hp
    intro hconst
    refine h p.val hp fun a b ↦ ?_
    exact (hconst a).trans (hconst b).symm
  · intro h p hp hconst
    have h' := h ⟨p, by omega⟩
    simp only [hp, ↓reduceDIte] at h'
    exact h' fun a ↦ hconst a ⟨0, Nat.zero_lt_succ ℓ⟩

private instance instDecidableIsRunLengthLimited {n ℓ : ℕ} (x : Fin n → ZMod 2) :
    Decidable (IsRunLengthLimited ℓ x) :=
  decidable_of_iff _ (isRunLengthLimited_iff_forall_succ x).symm

private lemma leadingZeroRun_eq_iff_fin {n i : ℕ} (x : Fin n → ZMod 2) :
    leadingZeroRun x = i ↔
      if hi : i < n then (∀ j : Fin i, x ⟨j.val, by omega⟩ = 0) ∧ x ⟨i, hi⟩ = 1
      else i = n ∧ ∀ j : Fin n, x j = 0 := by
  split_ifs with hi
  · rw [leadingZeroRun_eq_iff_of_lt x hi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ h1 j.val j.isLt, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, hj⟩, h2⟩⟩
  · have hle : leadingZeroRun x ≤ n := leadingZeroRun_le_length x
    constructor
    · intro heq
      have hlen : i = n := by omega
      subst hlen
      obtain ⟨_, hz⟩ := (le_leadingZeroRun_iff x i).mp (by omega)
      exact ⟨rfl, fun j ↦ hz j.val j.isLt⟩
    · rintro ⟨rfl, hz⟩
      have hge : i ≤ leadingZeroRun x :=
        (le_leadingZeroRun_iff x i).mpr ⟨le_rfl, fun j hj ↦ hz ⟨j, hj⟩⟩
      omega

private def hasLeadingZeroRunBool {n : ℕ} (i : ℕ) (x : Fin n → ZMod 2) : Bool :=
  decide
    (if hi : i < n then (∀ j : Fin i, x ⟨j.val, by omega⟩ = 0) ∧ x ⟨i, hi⟩ = 1
     else i = n ∧ ∀ j : Fin n, x j = 0)

private lemma hasLeadingZeroRunBool_eq_true {n i : ℕ} {x : Fin n → ZMod 2} :
    hasLeadingZeroRunBool i x = true ↔ leadingZeroRun x = i :=
  decide_eq_true_iff.trans (leadingZeroRun_eq_iff_fin x).symm

private def computableZeroDomRLLLeadingCard (ℓ n i : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
    (IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x) ∧ hasLeadingZeroRunBool i x = true)).card

private lemma card_zeroDomRLLLeadingSet_eq_computable (ℓ n i : ℕ) :
    (zeroDomRLLLeadingSet ℓ n i).card = computableZeroDomRLLLeadingCard ℓ n i := by
  rw [computableZeroDomRLLLeadingCard]
  refine congrArg Finset.card ?_
  ext x
  simp [zeroDomRLLLeadingSet_def, hasLeadingZeroRunBool_eq_true]

/-- Base case $|f_0(4, 3)| = 1$ (consisting of the unique word $100$). -/
theorem card_zeroDomRLLLeadingSet_four_three : (zeroDomRLLLeadingSet 4 3 0).card = 1 := by
  rw [card_zeroDomRLLLeadingSet_eq_computable]; decide

/-- Table II cardinality $|f_0(4, 4)| = 2$. -/
theorem card_zeroDomRLLLeadingSet_four_four : (zeroDomRLLLeadingSet 4 4 0).card = 2 := by
  rw [card_zeroDomRLLLeadingSet_eq_computable]; decide

/-- Table II cardinality $|f_0(4, 5)| = 3$. -/
theorem card_zeroDomRLLLeadingSet_four_five : (zeroDomRLLLeadingSet 4 5 0).card = 3 := by
  rw [card_zeroDomRLLLeadingSet_eq_computable]; decide

/-- Table II cardinality $|f_0(4, 6)| = 3$. -/
theorem card_zeroDomRLLLeadingSet_four_six : (zeroDomRLLLeadingSet 4 6 0).card = 3 := by
  rw [card_zeroDomRLLLeadingSet_zero_eq_sum_leading (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : (zeroDomRLLLeadingSet 4 3 1).card = 1 := by
    rw [card_zeroDomRLLLeadingSet_eq_computable]; decide
  have h2 : (zeroDomRLLLeadingSet 4 3 2).card = 1 := by
    rw [card_zeroDomRLLLeadingSet_eq_computable]; decide
  rw [show 6 - 3 = 3 from rfl, card_zeroDomRLLLeadingSet_four_three, h1, h2]

/-- Table II cardinality $|f_0(4, 7)| = 4$. -/
theorem card_zeroDomRLLLeadingSet_four_seven : (zeroDomRLLLeadingSet 4 7 0).card = 4 := by
  rw [card_zeroDomRLLLeadingSet_zero_eq_sum_leading (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : (zeroDomRLLLeadingSet 4 4 1).card = 1 := by
    rw [card_zeroDomRLLLeadingSet_eq_zero (by omega) (by omega)]
    exact card_zeroDomRLLLeadingSet_four_three
  have h2 : (zeroDomRLLLeadingSet 4 4 2).card = 1 := by
    rw [card_zeroDomRLLLeadingSet_eq_computable]; decide
  rw [show 7 - 3 = 4 from rfl, card_zeroDomRLLLeadingSet_four_four, h1, h2]

/-- Table III cardinality $|f(4, 7)| = 13$. -/
theorem card_zeroDomRLLSet_four_seven : (zeroDomRLLSet 4 7).card = 13 := by
  rw [card_zeroDomRLLSet_eq_sum_zero (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
  rw [card_zeroDomRLLLeadingSet_four_seven, card_zeroDomRLLLeadingSet_four_six,
    card_zeroDomRLLLeadingSet_four_five, card_zeroDomRLLLeadingSet_four_four,
    card_zeroDomRLLLeadingSet_four_three]

/-- Recurrence value $|f_0(4, 8)| = 6$. -/
theorem card_zeroDomRLLLeadingSet_four_eight : (zeroDomRLLLeadingSet 4 8 0).card = 6 := by
  rw [card_zeroDomRLLLeadingSet_zero_rec (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
  rw [card_zeroDomRLLLeadingSet_four_five, card_zeroDomRLLLeadingSet_four_four,
    card_zeroDomRLLLeadingSet_four_three]

/-- Table III cardinality $|f(4, 8)| = 18$. -/
theorem card_zeroDomRLLSet_four_eight : (zeroDomRLLSet 4 8).card = 18 := by
  rw [card_zeroDomRLLSet_eq_sum_zero (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
  rw [card_zeroDomRLLLeadingSet_four_eight, card_zeroDomRLLLeadingSet_four_seven,
    card_zeroDomRLLLeadingSet_four_six, card_zeroDomRLLLeadingSet_four_five,
    card_zeroDomRLLLeadingSet_four_four]

private def isZeroDomRLLBool {n : ℕ} (ℓ : ℕ) (x : Fin n → ZMod 2) : Bool :=
  decide (IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x)

private def isZeroDomRLLLeadingBool {n : ℕ} (ℓ i : ℕ) (x : Fin n → ZMod 2) : Bool :=
  decide ((IsZeroDominant 3 x ∧ IsRunLengthLimited ℓ x) ∧ hasLeadingZeroRunBool i x = true)

private lemma mem_zeroDomRLLSet_iff_bool {n ℓ : ℕ} {x : Fin n → ZMod 2} :
    x ∈ zeroDomRLLSet ℓ n ↔ isZeroDomRLLBool ℓ x = true := by
  rw [isZeroDomRLLBool, decide_eq_true_eq, mem_zeroDomRLLSet]

private lemma mem_zeroDomRLLLeadingSet_iff_bool {n ℓ i : ℕ} {x : Fin n → ZMod 2} :
    x ∈ zeroDomRLLLeadingSet ℓ n i ↔ isZeroDomRLLLeadingBool ℓ i x = true := by
  rw [isZeroDomRLLLeadingBool, decide_eq_true_eq, mem_zeroDomRLLLeadingSet,
    hasLeadingZeroRunBool_eq_true]

/-- Explicit enumeration of $f_0(4, 4)$ matching Table II. -/
theorem zeroDomRLLLeadingSet_four_four_eq :
    zeroDomRLLLeadingSet 4 4 0 = {![1, 0, 0, 0], ![1, 0, 0, 1]} := by
  let S : Finset (Fin 4 → ZMod 2) := {![1, 0, 0, 0], ![1, 0, 0, 1]}
  have hsub : S ⊆ zeroDomRLLLeadingSet 4 4 0 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLLeadingSet_iff_bool]
    decide
  have hcard : S.card = 2 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLLeadingSet_four_four, hcard])).symm

/-- Explicit enumeration of $f_0(4, 5)$ matching Table II. -/
theorem zeroDomRLLLeadingSet_four_five_eq :
    zeroDomRLLLeadingSet 4 5 0 =
      {![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0]} := by
  let S : Finset (Fin 5 → ZMod 2) := {![1, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![1, 0, 0, 1, 0]}
  have hsub : S ⊆ zeroDomRLLLeadingSet 4 5 0 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLLeadingSet_iff_bool]
    decide
  have hcard : S.card = 3 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLLeadingSet_four_five, hcard])).symm

/-- Explicit enumeration of $f_0(4, 6)$ matching Table II. -/
theorem zeroDomRLLLeadingSet_four_six_eq :
    zeroDomRLLLeadingSet 4 6 0 =
      {![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0]} := by
  let S : Finset (Fin 6 → ZMod 2) :=
    {![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0]}
  have hsub : S ⊆ zeroDomRLLLeadingSet 4 6 0 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLLeadingSet_iff_bool]
    decide
  have hcard : S.card = 3 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLLeadingSet_four_six, hcard])).symm

/-- Explicit enumeration of $f_0(4, 7)$ matching Table II. -/
theorem zeroDomRLLLeadingSet_four_seven_eq :
    zeroDomRLLLeadingSet 4 7 0 =
      {![1, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0],
       ![1, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 1]} := by
  let S : Finset (Fin 7 → ZMod 2) :=
    {![1, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0],
     ![1, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 1]}
  have hsub : S ⊆ zeroDomRLLLeadingSet 4 7 0 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLLeadingSet_iff_bool]
    decide
  have hcard : S.card = 4 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLLeadingSet_four_seven, hcard])).symm

private def bitsToNat : ∀ {n : ℕ}, (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 = 0 then 0 else 1) + 2 * bitsToNat (fun i : Fin n ↦ x i.succ)

/-- Explicit enumeration of the 13 words of $f(4, 7)$ matching Table III. -/
theorem zeroDomRLLSet_four_seven_eq :
    zeroDomRLLSet 4 7 =
      {![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1],
       ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1, 0],
       ![0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0, 0],
       ![1, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0, 0],
       ![1, 0, 0, 1, 0, 0, 1]} := by
  let S : Finset (Fin 7 → ZMod 2) :=
    {![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1],
     ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1, 0],
     ![0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0, 0],
     ![1, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0, 0],
     ![1, 0, 0, 1, 0, 0, 1]}
  have hsub : S ⊆ zeroDomRLLSet 4 7 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLSet_iff_bool]
    decide
  have himg : (S.image bitsToNat).card = 13 := by
    simp only [S, Finset.image_insert, Finset.image_singleton]
    decide
  have hcard : 13 ≤ S.card := himg ▸ Finset.card_image_le
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLSet_four_seven]; exact hcard)).symm

/-- Explicit enumeration of the 18 words of $f(4, 8)$ matching Table III. -/
theorem zeroDomRLLSet_four_eight_eq :
    zeroDomRLLSet 4 8 =
      {![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0],
       ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 1],
       ![0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0],
       ![0, 1, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 1],
       ![1, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 1],
       ![1, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0, 1, 0]} := by
  let S : Finset (Fin 8 → ZMod 2) :=
    {![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 1],
     ![0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0],
     ![0, 1, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 1],
     ![1, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 1],
     ![1, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0, 1, 0]}
  have hsub : S ⊆ zeroDomRLLSet 4 8 := by
    simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      mem_zeroDomRLLSet_iff_bool]
    decide
  have himg : (S.image bitsToNat).card = 18 := by
    simp only [S, Finset.image_insert, Finset.image_singleton]
    decide
  have hcard : 18 ≤ S.card := himg ▸ Finset.card_image_le
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_zeroDomRLLSet_four_eight]; exact hcard)).symm

/-! ### Characteristic Function, Unique Positive Root, and Largest Real Root -/

/-- The characteristic polynomial function $x^{\ell + 1} - \sum_{i=0}^{\ell - 2} x^i$ governing the
asymptotic growth rate of $f_0(\ell, n)$ and $f(\ell, n)$. -/
def rllDomCharFunction (ℓ : ℕ) (x : ℝ) : ℝ :=
  x ^ (ℓ + 1) - ∑ i ∈ Finset.range (ℓ - 1), x ^ i

theorem rllDomCharFunction_def (ℓ : ℕ) (x : ℝ) :
    rllDomCharFunction ℓ x = x ^ (ℓ + 1) - ∑ i ∈ Finset.range (ℓ - 1), x ^ i := by rfl

private lemma sum_two_pow_range (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 : ℝ) ^ i) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- For every $\ell \ge 3$, the characteristic function `rllDomCharFunction ℓ` has a real root
$\rho \in (1, 2)$. -/
theorem exists_root_rllDomCharFunction {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ rllDomCharFunction ℓ ρ = 0 := by
  have hsum_cont : ∀ m : ℕ, Continuous (fun x : ℝ ↦ ∑ i ∈ Finset.range m, x ^ i) := fun m ↦ by
    induction m with
    | zero => simpa using continuous_const
    | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_pow m)
  have hcont : ContinuousOn (rllDomCharFunction ℓ) (Set.Icc 1 2) :=
    ((continuous_pow (ℓ + 1)).sub (hsum_cont (ℓ - 1))).continuousOn
  have h1 : rllDomCharFunction ℓ 1 < 0 := by
    simp only [rllDomCharFunction_def, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    have hge : (2 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ ℓ - 1 by omega)
    linarith
  have h2 : 0 < rllDomCharFunction ℓ 2 := by
    rw [rllDomCharFunction_def, sum_two_pow_range]
    have hle : (2 : ℝ) ^ (ℓ - 1) ≤ (2 : ℝ) ^ (ℓ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ0⟩ :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont ⟨h1, h2⟩
  exact ⟨ρ, hρ1, hρ2, hρ0⟩

/-- On $[0, 1]$, the characteristic function `rllDomCharFunction ℓ` is strictly negative whenever
$\ell \ge 3$. -/
theorem rllDomCharFunction_neg_of_nonneg_le_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : rllDomCharFunction ℓ x < 0 := by
  rw [rllDomCharFunction_def]
  have hpow : x ^ (ℓ + 1) ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx0 hx1 (by omega : 1 ≤ ℓ + 1)
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (ℓ - 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl <;> omega
  have hsum : 1 + x ≤ ∑ i ∈ Finset.range (ℓ - 1), x ^ i := by
    calc 1 + x = ∑ i ∈ ({0, 1} : Finset ℕ), x ^ i := by
          rw [Finset.sum_pair (by decide)]; simp
      _ ≤ ∑ i ∈ Finset.range (ℓ - 1), x ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ pow_nonneg hx0 i
  linarith

private lemma rllDomCharFunction_div_pow_eq {ℓ : ℕ} (x : ℝ) (hx : x ≠ 0) :
    rllDomCharFunction ℓ x / x ^ (ℓ + 1) =
      1 - ∑ i ∈ Finset.range (ℓ - 1), (x⁻¹) ^ (ℓ + 1 - i) := by
  rw [rllDomCharFunction_def, sub_div, div_self (pow_ne_zero _ hx), div_eq_mul_inv,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hexp : x ^ (ℓ + 1) = x ^ i * x ^ (ℓ + 1 - i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [← div_eq_mul_inv, hexp, div_mul_eq_div_div, div_self (pow_ne_zero _ hx), one_div, inv_pow]

/-- For $\ell \ge 3$, the normalized characteristic function $x \mapsto \Phi_\ell(x) / x^{\ell+1}$
is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_rllDomCharFunction_div_pow {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    StrictMonoOn (fun x : ℝ ↦ rllDomCharFunction ℓ x / x ^ (ℓ + 1)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  rw [rllDomCharFunction_div_pow_eq x hx0.ne', rllDomCharFunction_div_pow_eq y hy0.ne',
    sub_lt_sub_iff_left]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact pow_lt_pow_left₀ ((inv_lt_inv₀ hy0 hx0).mpr hxy) (inv_nonneg.mpr hy0.le) (by omega)

/-- For $\ell \ge 3$, `rllDomCharFunction ℓ` has a unique positive real root. -/
theorem existsUnique_pos_root_rllDomCharFunction {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ∃! ρ : ℝ, 0 < ρ ∧ rllDomCharFunction ℓ ρ = 0 := by
  obtain ⟨ρ, hρ1, _, hρ0⟩ := exists_root_rllDomCharFunction hℓ
  refine ⟨ρ, ⟨by linarith, hρ0⟩, fun y ⟨hy0, hy_root⟩ ↦ ?_⟩
  have hmono := strictMonoOn_rllDomCharFunction_div_pow hℓ
  have heq : rllDomCharFunction ℓ y / y ^ (ℓ + 1) = rllDomCharFunction ℓ ρ / ρ ^ (ℓ + 1) := by
    rw [hy_root, hρ0, zero_div, zero_div]
  exact hmono.injOn hy0 (by change (0 : ℝ) < ρ; linarith) heq

/-- The unique positive root $\rho_\ell \in (1, 2)$ of the characteristic function
`rllDomCharFunction ℓ` for $\ell \ge 3$ (and `0` otherwise). -/
noncomputable def rllDomGrowthBase (ℓ : ℕ) : ℝ :=
  if hℓ : 3 ≤ ℓ then Classical.choose (exists_root_rllDomCharFunction hℓ) else 0

/-- Specification of `rllDomGrowthBase ℓ` for $\ell \ge 3$: it lies in $(1, 2)$ and is a root of
`rllDomCharFunction ℓ`. -/
theorem rllDomGrowthBase_spec {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    1 < rllDomGrowthBase ℓ ∧ rllDomGrowthBase ℓ < 2 ∧
      rllDomCharFunction ℓ (rllDomGrowthBase ℓ) = 0 := by
  simp only [rllDomGrowthBase, hℓ, ↓reduceDIte]
  exact Classical.choose_spec (exists_root_rllDomCharFunction hℓ)

/-- For every $\ell \ge 3$, `rllDomGrowthBase ℓ` is the largest real root of
`rllDomCharFunction ℓ`. -/
theorem isGreatest_rllDomGrowthBase {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsGreatest {r : ℝ | rllDomCharFunction ℓ r = 0} (rllDomGrowthBase ℓ) := by
  obtain ⟨hρ1, _, hρ0⟩ := rllDomGrowthBase_spec hℓ
  refine ⟨hρ0, fun r hr ↦ ?_⟩
  by_cases hr0 : 0 < r
  · obtain ⟨ρ, _, huniq⟩ := existsUnique_pos_root_rllDomCharFunction hℓ
    have hr_eq := huniq r ⟨hr0, hr⟩
    have hρ_eq := huniq (rllDomGrowthBase ℓ) ⟨by linarith, hρ0⟩
    rw [hr_eq, hρ_eq]
  · linarith [not_lt.mp hr0]

/-! ### $\ell = 4$ Bounds, Asymptotic Rate (`Remark 2`), and Prefactor Refutation -/

private lemma rllDomCharFunction_four_eq (x : ℝ) :
    rllDomCharFunction 4 x = x ^ 5 - (1 + x + x ^ 2) := by
  rw [rllDomCharFunction_def]
  simp only [show 4 + 1 = 5 from rfl, show 4 - 1 = 3 from rfl, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma rllDomGrowthBase_four_pow_five :
    (rllDomGrowthBase 4) ^ 5 = (rllDomGrowthBase 4) ^ 2 + rllDomGrowthBase 4 + 1 := by
  have hroot := (rllDomGrowthBase_spec (by omega : 3 ≤ 4)).2.2
  rw [rllDomCharFunction_four_eq] at hroot
  linarith

/-- Numerical bracket for the plastic constant $\rho_4 \approx 1.324718$:
$1.3247 < \rho_4 < 1.3248$. -/
theorem rllDomGrowthBase_four_bounds :
    1.3247 < rllDomGrowthBase 4 ∧ rllDomGrowthBase 4 < 1.3248 := by
  have hspec := rllDomGrowthBase_spec (by omega : 3 ≤ 4)
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith
  have hmono := strictMonoOn_rllDomCharFunction_div_pow (by omega : 3 ≤ 4)
  have hfρ : rllDomCharFunction 4 (rllDomGrowthBase 4) / (rllDomGrowthBase 4) ^ 5 = 0 := by
    rw [hspec.2.2, zero_div]
  have hneg : rllDomCharFunction 4 1.3247 < 0 := by
    rw [rllDomCharFunction_four_eq]; norm_num
  have hpos : 0 < rllDomCharFunction 4 1.3248 := by
    rw [rllDomCharFunction_four_eq]; norm_num
  constructor
  · by_contra hle
    have h1 := hmono.le_iff_le hρ_pos (by norm_num : (0 : ℝ) < 1.3247)
    have hdiv : rllDomCharFunction 4 (rllDomGrowthBase 4) / (rllDomGrowthBase 4) ^ 5 ≤
        rllDomCharFunction 4 1.3247 / (1.3247 : ℝ) ^ 5 := h1.mpr (not_lt.mp hle)
    rw [hfρ] at hdiv
    have hdiv_neg : rllDomCharFunction 4 1.3247 / (1.3247 : ℝ) ^ 5 < 0 :=
      div_neg_of_neg_of_pos hneg (by positivity)
    linarith
  · by_contra hle
    have h1 := hmono.le_iff_le (by norm_num : (0 : ℝ) < 1.3248) hρ_pos
    have hdiv : rllDomCharFunction 4 1.3248 / (1.3248 : ℝ) ^ 5 ≤
        rllDomCharFunction 4 (rllDomGrowthBase 4) / (rllDomGrowthBase 4) ^ 5 :=
      h1.mpr (not_lt.mp hle)
    rw [hfρ] at hdiv
    have hdiv_pos : 0 < rllDomCharFunction 4 1.3248 / (1.3248 : ℝ) ^ 5 :=
      div_pos hpos (by positivity)
    linarith

/-- Remark 2 asymptotic rate check for $\ell = 4$:
$1.4056 < 1 + \log_2 \rho_4 < 1.4058$ (matching $\approx 1.4057$). -/
theorem one_add_logb_rllDomGrowthBase_four_bounds :
    1.4056 < 1 + Real.logb 2 (rllDomGrowthBase 4) ∧
      1 + Real.logb 2 (rllDomGrowthBase 4) < 1.4058 := by
  obtain ⟨hlo, hhi⟩ := rllDomGrowthBase_four_bounds
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_lo : (2 : ℝ) ^ 1014 < (rllDomGrowthBase 4) ^ 2500 := by
    have h25 : (1129 : ℝ) < (1.3247 : ℝ) ^ 25 := by norm_num
    have h100 : ((2 : ℝ) ^ 13) ^ 78 < (1129 : ℝ) ^ 100 := by norm_num
    have h2pow : (2 : ℝ) ^ 1014 = ((2 : ℝ) ^ 13) ^ 78 := by
      rw [← pow_mul, show 13 * 78 = 1014 from rfl]
    have h1 : (1129 : ℝ) ^ 100 < ((1.3247 : ℝ) ^ 25) ^ 100 :=
      pow_lt_pow_left₀ h25 (by norm_num) (by norm_num)
    have h2 : (1.3247 : ℝ) ^ 2500 < (rllDomGrowthBase 4) ^ 2500 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
    rw [← pow_mul, show 25 * 100 = 2500 from rfl] at h1
    rw [h2pow]
    exact h100.trans (h1.trans h2)
  have hpow_hi : (rllDomGrowthBase 4) ^ 5000 < (2 : ℝ) ^ 2029 := by
    have h50 : (1.3248 : ℝ) ^ 50 < (1281000 : ℝ) := by norm_num
    have h100 : (1281000 : ℝ) ^ 100 < (2 : ℝ) ^ 29 * ((2 : ℝ) ^ 20) ^ 100 := by norm_num
    have h2pow : (2 : ℝ) ^ 2029 = (2 : ℝ) ^ 29 * ((2 : ℝ) ^ 20) ^ 100 := by
      rw [← pow_mul, ← pow_add, show 29 + 20 * 100 = 2029 from rfl]
    have h1 : ((1.3248 : ℝ) ^ 50) ^ 100 < (1281000 : ℝ) ^ 100 :=
      pow_lt_pow_left₀ h50 (by positivity) (by norm_num)
    have h2 : (rllDomGrowthBase 4) ^ 5000 < (1.3248 : ℝ) ^ 5000 :=
      pow_lt_pow_left₀ hhi hρ_pos.le (by norm_num)
    rw [← pow_mul, show 50 * 100 = 5000 from rfl] at h1
    rw [h2pow]
    exact h2.trans (h1.trans h100)
  have hlog_lo : 1014 * Real.log 2 < 2500 * Real.log (rllDomGrowthBase 4) := by
    have h := Real.log_lt_log (by positivity) hpow_lo
    simpa [Real.log_pow] using h
  have hlog_hi : 5000 * Real.log (rllDomGrowthBase 4) < 2029 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hpow_hi
    simpa [Real.log_pow] using h
  have hlogb_lo : (0.4056 : ℝ) < Real.logb 2 (rllDomGrowthBase 4) := by
    rw [Real.logb, lt_div_iff₀ hlog2]
    linarith
  have hlogb_hi : Real.logb 2 (rllDomGrowthBase 4) < (0.4058 : ℝ) := by
    rw [Real.logb, div_lt_iff₀ hlog2]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma rllDomGrowthBase_four_rec_pow {n : ℕ} (hn : 5 ≤ n) :
    (rllDomGrowthBase 4) ^ (n - 3) + (rllDomGrowthBase 4) ^ (n - 4) +
      (rllDomGrowthBase 4) ^ (n - 5) = (rllDomGrowthBase 4) ^ n := by
  have hm : (n - 5) + 5 = n := by omega
  rw [show n - 3 = (n - 5) + 2 by omega, show n - 4 = (n - 5) + 1 by omega]
  calc (rllDomGrowthBase 4) ^ ((n - 5) + 2) + (rllDomGrowthBase 4) ^ ((n - 5) + 1) +
        (rllDomGrowthBase 4) ^ (n - 5)
    _ = (rllDomGrowthBase 4) ^ (n - 5) *
          ((rllDomGrowthBase 4) ^ 2 + rllDomGrowthBase 4 + 1) := by
        rw [pow_add, pow_add, pow_one]; ring
    _ = (rllDomGrowthBase 4) ^ (n - 5) * (rllDomGrowthBase 4) ^ 5 := by
        rw [← rllDomGrowthBase_four_pow_five]
    _ = (rllDomGrowthBase 4) ^ n := by rw [← pow_add, hm]

private lemma rllDomGrowthBase_four_sum_five {n : ℕ} (hn : 4 ≤ n) :
    (rllDomGrowthBase 4) ^ (n - 4) + (rllDomGrowthBase 4) ^ (n - 3) +
      (rllDomGrowthBase 4) ^ (n - 2) + (rllDomGrowthBase 4) ^ (n - 1) +
      (rllDomGrowthBase 4) ^ n =
    (rllDomGrowthBase 4) ^ n * (rllDomGrowthBase 4) ^ 4 := by
  let ρ : ℝ := rllDomGrowthBase 4
  have hm : (n - 4) + 4 = n := by omega
  rw [show n - 3 = (n - 4) + 1 by omega, show n - 2 = (n - 4) + 2 by omega,
    show n - 1 = (n - 4) + 3 by omega]
  calc ρ ^ (n - 4) + ρ ^ ((n - 4) + 1) + ρ ^ ((n - 4) + 2) + ρ ^ ((n - 4) + 3) + ρ ^ n
    _ = ρ ^ (n - 4) + ρ ^ ((n - 4) + 1) + ρ ^ ((n - 4) + 2) + ρ ^ ((n - 4) + 3) +
          ρ ^ ((n - 4) + 4) := by rw [hm]
    _ = ρ ^ (n - 4) * (1 + ρ + ρ ^ 2 + ρ ^ 3 + ρ ^ 4) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_one]; ring
    _ = ρ ^ (n - 4) * (ρ ^ 5 + ρ ^ 3 + ρ ^ 4) := by
        rw [show 1 + ρ + ρ ^ 2 + ρ ^ 3 + ρ ^ 4 = (ρ ^ 2 + ρ + 1) + ρ ^ 3 + ρ ^ 4 by ring,
          ← rllDomGrowthBase_four_pow_five]
    _ = ρ ^ (n - 4) * (ρ ^ 3 * (ρ ^ 2 + ρ + 1)) := by ring
    _ = ρ ^ (n - 4) * (ρ ^ 3 * ρ ^ 5) := by rw [← rllDomGrowthBase_four_pow_five]
    _ = (ρ ^ (n - 4) * ρ ^ 4) * ρ ^ 4 := by ring
    _ = ρ ^ n * ρ ^ 4 := by rw [← pow_add, hm]

private lemma card_zeroDomRLLLeadingSet_four_rec {n : ℕ} (hn : 8 ≤ n) :
    ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) =
      ((zeroDomRLLLeadingSet 4 (n - 3) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 4) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 5) 0).card : ℝ) := by
  rw [card_zeroDomRLLLeadingSet_zero_rec (by omega) (by omega)]
  simp only [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero, Nat.cast_add]
  rw [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega]

private lemma card_zeroDomRLLSet_four_sum_eq {n : ℕ} (hn : 7 ≤ n) :
    ((zeroDomRLLSet 4 n).card : ℝ) =
      ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 1) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 2) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 3) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 4) 0).card : ℝ) := by
  rw [card_zeroDomRLLSet_eq_sum_zero (by omega)]
  simp only [show 4 + 1 = 5 from rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero, Nat.cast_add]

/-- Exponential upper bound $|f_0(4, n)| \le \frac{3}{4} \rho_4^n$ for all $n \ge 3$. -/
theorem card_zeroDomRLLLeadingSet_four_le_three_fourths_pow {n : ℕ} (hn : 3 ≤ n) :
    ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ≤ (3 / 4 : ℝ) * (rllDomGrowthBase 4) ^ n := by
  have hlo : (1.3247 : ℝ) < rllDomGrowthBase 4 := rllDomGrowthBase_four_bounds.1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with
      rfl | rfl | rfl | rfl | rfl | h8
    · rw [card_zeroDomRLLLeadingSet_four_three]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 3
      have hnum : (1 : ℝ) ≤ (3 / 4 : ℝ) * (1.3247 : ℝ) ^ 3 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_four]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 4
      have hnum : (2 : ℝ) ≤ (3 / 4 : ℝ) * (1.3247 : ℝ) ^ 4 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_five]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 5
      have hnum : (3 : ℝ) ≤ (3 / 4 : ℝ) * (1.3247 : ℝ) ^ 5 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_six]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 6
      have hnum : (3 : ℝ) ≤ (3 / 4 : ℝ) * (1.3247 : ℝ) ^ 6 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_seven]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 7
      have hnum : (4 : ℝ) ≤ (3 / 4 : ℝ) * (1.3247 : ℝ) ^ 7 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_rec h8]
      have ih1 := ih (n - 3) (by omega) (by omega)
      have ih2 := ih (n - 4) (by omega) (by omega)
      have ih3 := ih (n - 5) (by omega) (by omega)
      have hpow := rllDomGrowthBase_four_rec_pow (n := n) (by omega)
      linarith

/-- Exponential envelope $\frac{2}{5} \rho_4^n \le |f_0(4, n)| \le \rho_4^n$ for all $n \ge 3$. -/
theorem card_zeroDomRLLLeadingSet_four_bounds {n : ℕ} (hn : 3 ≤ n) :
    (2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n ≤ ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ∧
      ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ≤ (rllDomGrowthBase 4) ^ n := by
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith [rllDomGrowthBase_four_bounds.1]
  refine ⟨?_, ?_⟩
  · have hhi : rllDomGrowthBase 4 < 1.3248 := rllDomGrowthBase_four_bounds.2
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with
        rfl | rfl | rfl | rfl | rfl | h8
      · rw [card_zeroDomRLLLeadingSet_four_three]; push_cast
        have hp := pow_le_pow_left₀ hρ_pos.le hhi.le 3
        have hnum : (2 / 5 : ℝ) * (1.3248 : ℝ) ^ 3 ≤ 1 := by norm_num
        linarith
      · rw [card_zeroDomRLLLeadingSet_four_four]; push_cast
        have hp := pow_le_pow_left₀ hρ_pos.le hhi.le 4
        have hnum : (2 / 5 : ℝ) * (1.3248 : ℝ) ^ 4 ≤ 2 := by norm_num
        linarith
      · rw [card_zeroDomRLLLeadingSet_four_five]; push_cast
        have hp := pow_le_pow_left₀ hρ_pos.le hhi.le 5
        have hnum : (2 / 5 : ℝ) * (1.3248 : ℝ) ^ 5 ≤ 3 := by norm_num
        linarith
      · rw [card_zeroDomRLLLeadingSet_four_six]; push_cast
        have hp := pow_le_pow_left₀ hρ_pos.le hhi.le 6
        have hnum : (2 / 5 : ℝ) * (1.3248 : ℝ) ^ 6 ≤ 3 := by norm_num
        linarith
      · rw [card_zeroDomRLLLeadingSet_four_seven]; push_cast
        have hp := pow_le_pow_left₀ hρ_pos.le hhi.le 7
        have hnum : (2 / 5 : ℝ) * (1.3248 : ℝ) ^ 7 ≤ 4 := by norm_num
        linarith
      · rw [card_zeroDomRLLLeadingSet_four_rec h8]
        have ih1 := ih (n - 3) (by omega) (by omega)
        have ih2 := ih (n - 4) (by omega) (by omega)
        have ih3 := ih (n - 5) (by omega) (by omega)
        have hpow := rllDomGrowthBase_four_rec_pow (n := n) (by omega)
        linarith
  · have h34 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow hn
    nlinarith [pow_nonneg hρ_pos.le n]

/-- Sharp prefactor upper bound $|f(4, n)| \le \frac{5}{2} \rho_4^n$ for all $n \ge 7$, refuting
the claimed $5\rho_4^n$ approximation in `main.tex:311`. -/
theorem card_zeroDomRLLSet_four_le_five_halves_pow {n : ℕ} (hn : 7 ≤ n) :
    ((zeroDomRLLSet 4 n).card : ℝ) ≤ (5 / 2 : ℝ) * (rllDomGrowthBase 4) ^ n := by
  rw [card_zeroDomRLLSet_four_sum_eq hn]
  have h0 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow (n := n) (by omega)
  have h1 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow (n := n - 1) (by omega)
  have h2 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow (n := n - 2) (by omega)
  have h3 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow (n := n - 3) (by omega)
  have h4 := card_zeroDomRLLLeadingSet_four_le_three_fourths_pow (n := n - 4) (by omega)
  let ρ : ℝ := rllDomGrowthBase 4
  have hsum := rllDomGrowthBase_four_sum_five (n := n) (by omega)
  have hρ_pos : 0 < ρ := by linarith [rllDomGrowthBase_four_bounds.1]
  have hhi : ρ < 1.3248 := rllDomGrowthBase_four_bounds.2
  have hpow4 : ρ ^ 4 < (1.3248 : ℝ) ^ 4 := pow_lt_pow_left₀ hhi hρ_pos.le (by norm_num)
  have hcoef : (3 / 4 : ℝ) * ρ ^ 4 ≤ 5 / 2 := by
    have hnum : (3 / 4 : ℝ) * (1.3248 : ℝ) ^ 4 ≤ 5 / 2 := by norm_num
    linarith
  have hle : (3 / 4 : ℝ) * (ρ ^ n * ρ ^ 4) ≤ (5 / 2 : ℝ) * ρ ^ n := by
    have := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hρ_pos.le n)
    linarith
  have hcomb : ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 1) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 2) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 3) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 4) 0).card : ℝ) ≤
      (3 / 4 : ℝ) * (ρ ^ (n - 4) + ρ ^ (n - 3) + ρ ^ (n - 2) + ρ ^ (n - 1) + ρ ^ n) := by
    linarith
  rw [hsum] at hcomb
  exact hcomb.trans hle

/-- Exponential envelope $\frac{2}{5} \rho_4^n \le |f(4, n)| \le 5 \rho_4^n$ for all $n \ge 7$.
-/
theorem card_zeroDomRLLSet_four_bounds {n : ℕ} (hn : 7 ≤ n) :
    (2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n ≤ ((zeroDomRLLSet 4 n).card : ℝ) ∧
      ((zeroDomRLLSet 4 n).card : ℝ) ≤ 5 * (rllDomGrowthBase 4) ^ n := by
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith [rllDomGrowthBase_four_bounds.1]
  have hlo : (2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n ≤ ((zeroDomRLLSet 4 n).card : ℝ) := by
    have hlead := (card_zeroDomRLLLeadingSet_four_bounds (by omega : 3 ≤ n)).1
    have hsub : (zeroDomRLLLeadingSet 4 n 0).card ≤ (zeroDomRLLSet 4 n).card := by
      rw [zeroDomRLLLeadingSet_def]
      exact Finset.card_filter_le _ _
    have hcast : ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ≤ ((zeroDomRLLSet 4 n).card : ℝ) := by
      exact_mod_cast hsub
    linarith
  have hup : ((zeroDomRLLSet 4 n).card : ℝ) ≤ 5 * (rllDomGrowthBase 4) ^ n := by
    have h52 := card_zeroDomRLLSet_four_le_five_halves_pow hn
    nlinarith [pow_nonneg hρ_pos.le n]
  exact ⟨hlo, hup⟩

/-- Exact asymptotic binary entropy rate $\lim_{n \to \infty} \frac{\log_2 |f(4, n)|}{n} =
\log_2 \rho_4$. -/
theorem tendsto_logb_card_zeroDomRLLSet_four :
    Filter.Tendsto (fun n ↦ Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase 4))) := by
  have hρ_pos : 0 < rllDomGrowthBase 4 := by linarith [rllDomGrowthBase_four_bounds.1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlo_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (2 / 5 : ℝ) / (n : ℝ) + Real.logb 2 (rllDomGrowthBase 4) ≤
        Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbd := (card_zeroDomRLLSet_four_bounds hn).1
    have hc_pos : 0 < (2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n := by positivity
    have hlog_le : Real.log ((2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n) ≤
        Real.log ((zeroDomRLLSet 4 n).card : ℝ) :=
      Real.log_le_log hc_pos hbd
    have hlogb_eq : Real.log ((2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n) / Real.log 2 =
        Real.logb 2 (2 / 5 : ℝ) + (n : ℝ) * Real.logb 2 (rllDomGrowthBase 4) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero n hρ_pos.ne'), Real.log_pow, Real.logb,
        Real.logb, add_div, mul_div_assoc]
    have hdiv : (Real.logb 2 (2 / 5 : ℝ) + (n : ℝ) * Real.logb 2 (rllDomGrowthBase 4)) /
        (n : ℝ) ≤ Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right (hlogb_eq ▸ div_le_div_of_nonneg_right hlog_le hlog2.le)
        hn_pos.le
    simpa [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] using hdiv
  have hhi_ev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ) ≤
        Real.logb 2 (5 : ℝ) / (n : ℝ) + Real.logb 2 (rllDomGrowthBase 4) := by
    refine Filter.eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbds := card_zeroDomRLLSet_four_bounds hn
    have hc_pos : 0 < ((zeroDomRLLSet 4 n).card : ℝ) := by
      have : (0 : ℝ) < (2 / 5 : ℝ) * (rllDomGrowthBase 4) ^ n := by positivity
      linarith [hbds.1]
    have hlog_le : Real.log ((zeroDomRLLSet 4 n).card : ℝ) ≤
        Real.log (5 * (rllDomGrowthBase 4) ^ n) :=
      Real.log_le_log hc_pos hbds.2
    have hlogb_eq : Real.log (5 * (rllDomGrowthBase 4) ^ n) / Real.log 2 =
        Real.logb 2 (5 : ℝ) + (n : ℝ) * Real.logb 2 (rllDomGrowthBase 4) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero n hρ_pos.ne'), Real.log_pow, Real.logb,
        Real.logb, add_div, mul_div_assoc]
    have hdiv : Real.logb 2 ((zeroDomRLLSet 4 n).card : ℝ) / (n : ℝ) ≤
        (Real.logb 2 (5 : ℝ) + (n : ℝ) * Real.logb 2 (rllDomGrowthBase 4)) / (n : ℝ) := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hlog_le hlog2.le).trans_eq
        hlogb_eq) hn_pos.le
    simpa [add_div, mul_div_cancel_left₀ _ hn_pos.ne'] using hdiv
  have hlim_lo : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (2 / 5 : ℝ) / (n : ℝ) + Real.logb 2 (rllDomGrowthBase 4))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase 4))) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (2 / 5 : ℝ) / (n : ℝ)) Filter.atTop
        (nhds 0) :=
      (tendsto_const_nhds (x := Real.logb 2 (2 / 5 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using ht.add (tendsto_const_nhds (x := Real.logb 2 (rllDomGrowthBase 4)))
  have hlim_hi : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (5 : ℝ) / (n : ℝ) + Real.logb 2 (rllDomGrowthBase 4))
      Filter.atTop (nhds (Real.logb 2 (rllDomGrowthBase 4))) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (5 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := Real.logb 2 (5 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa using ht.add (tendsto_const_nhds (x := Real.logb 2 (rllDomGrowthBase 4)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hlo_ev hhi_ev

/-! ### Exact Value at $n = 100$ and Erratum for `main.tex:310` -/

private def f0Step (t : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1 + t.2.1 + t.2.2.1)

private lemma f0Step_iterate (k : ℕ) :
    f0Step^[k] (1, 2, 3, 3, 4) =
      ((zeroDomRLLLeadingSet 4 (k + 3) 0).card,
       (zeroDomRLLLeadingSet 4 (k + 4) 0).card,
       (zeroDomRLLLeadingSet 4 (k + 5) 0).card,
       (zeroDomRLLLeadingSet 4 (k + 6) 0).card,
       (zeroDomRLLLeadingSet 4 (k + 7) 0).card) := by
  induction k with
  | zero =>
    simp [card_zeroDomRLLLeadingSet_four_three, card_zeroDomRLLLeadingSet_four_four,
      card_zeroDomRLLLeadingSet_four_five, card_zeroDomRLLLeadingSet_four_six,
      card_zeroDomRLLLeadingSet_four_seven]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, f0Step]
    have hrec := card_zeroDomRLLLeadingSet_zero_rec (ℓ := 4) (n := k + 8) (by omega) (by omega)
    simp only [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero] at hrec
    have hadd : (zeroDomRLLLeadingSet 4 (k + 3) 0).card +
        (zeroDomRLLLeadingSet 4 (k + 4) 0).card +
        (zeroDomRLLLeadingSet 4 (k + 5) 0).card =
        (zeroDomRLLLeadingSet 4 (k + 1 + 7) 0).card := by
      rw [show k + 1 + 7 = k + 8 from by omega, hrec,
        show k + 8 - 3 - 2 = k + 3 from by omega,
        show k + 8 - 3 - 1 = k + 4 from by omega,
        show k + 8 - 3 = k + 5 from by omega]
      ring
    refine Prod.ext (congrArg (fun m ↦ (zeroDomRLLLeadingSet 4 m 0).card) (by omega))
      (Prod.ext (congrArg (fun m ↦ (zeroDomRLLLeadingSet 4 m 0).card) (by omega))
        (Prod.ext (congrArg (fun m ↦ (zeroDomRLLLeadingSet 4 m 0).card) (by omega))
          (Prod.ext (congrArg (fun m ↦ (zeroDomRLLLeadingSet 4 m 0).card) (by omega)) hadd)))

private lemma f0Step_five_eq {a b c d e a' b' c' d' e' : ℕ}
    (ha : a' = a + b + c) (hb : b' = b + c + d) (hc : c' = c + d + e)
    (hd : d' = d + e + a') (he : e' = e + a' + b') :
    f0Step^[5] (a, b, c, d, e) = (a', b', c', d', e') := by
  subst ha hb hc hd he; rfl

private lemma f0Step_three_eq {a b c d e c' d' e' : ℕ}
    (hc : c' = a + b + c) (hd : d' = b + c + d) (he : e' = c + d + e) :
    f0Step^[3] (a, b, c, d, e) = (d, e, c', d', e') := by
  subst hc hd he; rfl

private lemma f0Step_step_five {k a b c d e : ℕ} (k' a' b' c' d' e' : ℕ)
    {t₀ : ℕ × ℕ × ℕ × ℕ × ℕ} (hk : f0Step^[k] t₀ = (a, b, c, d, e)) (hk' : k' = 5 + k)
    (ha : a' = a + b + c) (hb : b' = b + c + d) (hc : c' = c + d + e)
    (hd : d' = d + e + a') (he : e' = e + a' + b') :
    f0Step^[k'] t₀ = (a', b', c', d', e') := by
  rw [hk', Function.iterate_add_apply, hk]
  exact f0Step_five_eq ha hb hc hd he

private lemma f0Step_step_three {k a b c d e : ℕ} (k' c' d' e' : ℕ)
    {t₀ : ℕ × ℕ × ℕ × ℕ × ℕ} (hk : f0Step^[k] t₀ = (a, b, c, d, e)) (hk' : k' = 3 + k)
    (hc : c' = a + b + c) (hd : d' = b + c + d) (he : e' = c + d + e) :
    f0Step^[k'] t₀ = (d, e, c', d', e') := by
  rw [hk', Function.iterate_add_apply, hk]
  exact f0Step_three_eq hc hd he

private lemma card_zeroDomRLLLeadingSet_four_96_to_100 :
    (zeroDomRLLLeadingSet 4 96 0).card = 322647744322 ∧
      (zeroDomRLLLeadingSet 4 97 0).card = 427417260768 ∧
      (zeroDomRLLLeadingSet 4 98 0).card = 566207320575 ∧
      (zeroDomRLLLeadingSet 4 99 0).card = 750065005089 ∧
      (zeroDomRLLLeadingSet 4 100 0).card = 993624581343 := by
  have h5 : f0Step^[5] (1, 2, 3, 3, 4) = (6, 8, 10, 13, 18) :=
    f0Step_five_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := f0Step_step_five 10 24 31 41 55 73 h5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := f0Step_step_five 15 96 127 169 224 296 h10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 := f0Step_step_five 20 392 520 689 912 1208 h15
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 := f0Step_step_five 25 1601 2121 2809 3721 4930 h20
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 := f0Step_step_five 30 6531 8651 11460 15182 20112 h25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 := f0Step_step_five 35 26642 35293 46754 61936 82047 h30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h40 := f0Step_step_five 40 108689 143983 190737 252672 334719 h35
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h45 := f0Step_step_five 45 443409 587392 778128 1030800 1365520 h40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h50 := f0Step_step_five 50 1808929 2396320 3174448 4205249 5570769 h45
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h55 := f0Step_step_five 55 7379697 9776017 12950466 17155715 22726483 h50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h60 := f0Step_step_five 60 30106180 39882198 52832664 69988378 92714861 h55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h65 := f0Step_step_five 65 122821042 162703240 215535903 285524281 378239143 h60
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h70 := f0Step_step_five 70 501060185 663763424 879299327 1164823609 1543062752 h65
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h75 := f0Step_step_five 75 2044122936 2707886360 3587185688 4752009297 6295072048 h70
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h80 := f0Step_step_five 80 8339194984 11047081345 14634267033 19386276329 25681348377 h75
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h85 := f0Step_step_five 85
    34020543362 45067624707 59701891739 79088168068 104769516446 h80
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h90 := f0Step_step_five 90
    138790059808 183857684514 243559576253 322647744322 427417260768 h85
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hval := f0Step_step_three 93 566207320575 750065005089 993624581343 h90
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq := (f0Step_iterate 93).symm.trans hval
  simp only [Prod.mk.injEq] at heq
  exact heq

/-- Exact value $|f_0(4, 100)| = 993624581343$. -/
theorem card_zeroDomRLLLeadingSet_four_100 :
    (zeroDomRLLLeadingSet 4 100 0).card = 993624581343 :=
  card_zeroDomRLLLeadingSet_four_96_to_100.2.2.2.2

/-- Exact value $|f(4, 100)| = 3059961912097$. -/
theorem card_zeroDomRLLSet_four_100 :
    (zeroDomRLLSet 4 100).card = 3059961912097 := by
  rw [card_zeroDomRLLSet_eq_sum_zero (by omega)]
  simp only [show 4 + 1 = 5 from rfl, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero]
  rw [show 100 - 1 = 99 from by norm_num, show 100 - 2 = 98 from by norm_num,
    show 100 - 3 = 97 from by norm_num, show 100 - 4 = 96 from by norm_num]
  obtain ⟨h96, h97, h98, h99, h100⟩ := card_zeroDomRLLLeadingSet_four_96_to_100
  simp only [h96, h97, h98, h99, h100]

/-- Sharp power-of-$2$ bracket $2^{41} < |f(4, 100)| < 2^{42}$. -/
theorem card_zeroDomRLLSet_four_100_bounds :
    2 ^ 41 < (zeroDomRLLSet 4 100).card ∧ (zeroDomRLLSet 4 100).card < 2 ^ 42 := by
  rw [card_zeroDomRLLSet_four_100]
  norm_num

/-- Refutation of `main.tex:310` (`|f(4, 100)| \approx 2^{43}`):
$|f(4, 100)| = 3059961912097 < 0.35 \cdot 2^{43}$. -/
theorem card_zeroDomRLLSet_four_100_lt_two_pow_43 :
    ((zeroDomRLLSet 4 100).card : ℝ) < (0.35 : ℝ) * 2 ^ 43 := by
  rw [card_zeroDomRLLSet_four_100]
  norm_num

private lemma card_zeroDomRLLLeadingSet_four_nine_ten :
    (zeroDomRLLLeadingSet 4 9 0).card = 8 ∧ (zeroDomRLLLeadingSet 4 10 0).card = 10 := by
  have h9 : (zeroDomRLLLeadingSet 4 9 0).card = 8 := by
    rw [card_zeroDomRLLLeadingSet_zero_rec (by omega) (by omega)]
    simp only [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero]
    rw [card_zeroDomRLLLeadingSet_four_six, card_zeroDomRLLLeadingSet_four_five,
      card_zeroDomRLLLeadingSet_four_four]
  have h10 : (zeroDomRLLLeadingSet 4 10 0).card = 10 := by
    rw [card_zeroDomRLLLeadingSet_zero_rec (by omega) (by omega)]
    simp only [show 4 - 1 = 3 from rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero]
    rw [card_zeroDomRLLLeadingSet_four_seven, card_zeroDomRLLLeadingSet_four_six,
      card_zeroDomRLLLeadingSet_four_five]
  exact ⟨h9, h10⟩

private lemma card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow {n : ℕ} (hn : 6 ≤ n) :
    ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) ≤ (16 / 25 : ℝ) * (rllDomGrowthBase 4) ^ n := by
  have hlo : (1.3247 : ℝ) < rllDomGrowthBase 4 := rllDomGrowthBase_four_bounds.1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega) with
      rfl | rfl | rfl | rfl | rfl | h11
    · rw [card_zeroDomRLLLeadingSet_four_six]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 6
      have hnum : (3 : ℝ) ≤ (16 / 25 : ℝ) * (1.3247 : ℝ) ^ 6 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_seven]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 7
      have hnum : (4 : ℝ) ≤ (16 / 25 : ℝ) * (1.3247 : ℝ) ^ 7 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_eight]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 8
      have hnum : (6 : ℝ) ≤ (16 / 25 : ℝ) * (1.3247 : ℝ) ^ 8 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_nine_ten.1]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 9
      have hnum : (8 : ℝ) ≤ (16 / 25 : ℝ) * (1.3247 : ℝ) ^ 9 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_nine_ten.2]; push_cast
      have hp := pow_le_pow_left₀ (by norm_num) hlo.le 10
      have hnum : (10 : ℝ) ≤ (16 / 25 : ℝ) * (1.3247 : ℝ) ^ 10 := by norm_num
      linarith
    · rw [card_zeroDomRLLLeadingSet_four_rec (by omega)]
      have ih1 := ih (n - 3) (by omega) (by omega)
      have ih2 := ih (n - 4) (by omega) (by omega)
      have ih3 := ih (n - 5) (by omega) (by omega)
      have hpow := rllDomGrowthBase_four_rec_pow (n := n) (by omega)
      linarith

/-- Uniform prefactor bound $|f(4, n)| < 2 \rho_4^n$ for all $n \ge 10$ (strictly below the
value $5$ claimed in `main.tex:311`). -/
theorem card_zeroDomRLLSet_four_lt_two_mul_growthBase_pow {n : ℕ} (hn : 10 ≤ n) :
    ((zeroDomRLLSet 4 n).card : ℝ) < (2 : ℝ) * (rllDomGrowthBase 4) ^ n := by
  rw [card_zeroDomRLLSet_four_sum_eq (by omega)]
  have h0 := card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow (n := n) (by omega)
  have h1 := card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow (n := n - 1) (by omega)
  have h2 := card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow (n := n - 2) (by omega)
  have h3 := card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow (n := n - 3) (by omega)
  have h4 := card_zeroDomRLLLeadingSet_four_le_sixteen_twentyfifths_pow (n := n - 4) (by omega)
  let ρ : ℝ := rllDomGrowthBase 4
  have hsum := rllDomGrowthBase_four_sum_five (n := n) (by omega)
  have hρ_pos : 0 < ρ := by linarith [rllDomGrowthBase_four_bounds.1]
  have hhi : ρ < 1.3248 := rllDomGrowthBase_four_bounds.2
  have hpow4 : ρ ^ 4 < (1.3248 : ℝ) ^ 4 := pow_lt_pow_left₀ hhi hρ_pos.le (by norm_num)
  have hcoef : (16 / 25 : ℝ) * ρ ^ 4 < 2 := by
    have hnum : (16 / 25 : ℝ) * (1.3248 : ℝ) ^ 4 < 2 := by norm_num
    linarith
  have hlt : (16 / 25 : ℝ) * (ρ ^ n * ρ ^ 4) < (2 : ℝ) * ρ ^ n := by
    have hmul := mul_lt_mul_of_pos_right hcoef (pow_pos hρ_pos n)
    linarith
  have hcomb : ((zeroDomRLLLeadingSet 4 n 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 1) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 2) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 3) 0).card : ℝ) +
      ((zeroDomRLLLeadingSet 4 (n - 4) 0).card : ℝ) ≤
      (16 / 25 : ℝ) * (ρ ^ (n - 4) + ρ ^ (n - 3) + ρ ^ (n - 2) + ρ ^ (n - 1) + ρ ^ n) := by
    linarith
  rw [hsum] at hcomb
  exact hcomb.trans_lt hlt

end Papers.arxiv_2307_00221
