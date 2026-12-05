module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyo Jin Ihn, "Modular Arithmetic Study on
   Ascending and Descending Operations Related with Collatz Conjecture", arXiv:2311.12038 (v1),
   https://arxiv.org/abs/2311.12038v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Collatz.Accelerated
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.ModEq

/-!
# Ascending and Descending Collatz Operations (Sections 1–2.2)

This module formalizes Sections 1 and 2.1–2.2 of Kyo Jin Ihn,
*Modular Arithmetic Study on Ascending and Descending Operations Related with Collatz Conjecture
and Origin of the Operation* (`arXiv:2311.12038v1`):

1. **Descending and ascending operations** (`descendingStep`, `halvingCount`, `ascendingStep`,
   `IsValidAscending`): exact inverse correspondence, uniqueness of descending sequences,
   inaccessibility of multiples of $3$ under descending steps (terminal numbers), and equivalence
   with the $3x + 1$ problem on positive integers via `Nat.collatzConjecture_iff_syracuse`.
2. **Parity of doubling counts (`Theorem 1`)**: $2^{2m} x \equiv 1 \pmod 3$ for $x \equiv 1 \pmod 3$
   and $2^{2m - 1} x \equiv 1 \pmod 3$ for $x \equiv 2 \pmod 3$ ($m \ge 1$), plus Tables 1 and 2
   at $x_0 = 1$ and $x_0 = 5$.
3. **Injectivity across distinct predecessors (`Lemma 2`)**: ascending steps from distinct odd
   numbers not divisible by $3$ never coincide.
4. **Parametric generation of all odds (`Theorem 3`)**: the families
   $2^{2m+1} n + \sum_{j=0}^{m-1} 4^j$ (from $6n + 1$) and
   $2^{2m-1}(2n + 1) + \sum_{j=0}^{m-1} 4^j$ (from $6n + 5$) cover every positive odd, with
   descending steps reaching $1$ precisely on $\sum_{j=0}^{m} 4^j$ and yielding $\ge 5$ otherwise.
5. **Unique trivial fixed point (Section 2.2)**: $(x, m) = (1, 2)$ is the unique positive integer
   solution to $(2^m - 3) x = 1$.

## Main declarations

- `descendingStep`, `halvingCount`, `ascendingStep`, `IsValidAscending`: core descending and
  ascending operations on positive odds.
- `descendingStep_ascendingStep`, `ascendingStep_halvingCount_descendingStep`,
  `not_three_dvd_descendingStep`, `not_exists_ascendingStep_of_three_dvd`: inverse duality and
  terminal numbers.
- `theorem1_mod_one`, `theorem1_mod_two`, `isValidAscending_iff_parity`: Theorem 1 and exact
  parity criterion for $2^m x \equiv 1 \pmod 3$.
- `ascendingStep_one_even`, `ascendingStep_five_odd`: Tables 1 and 2 closed forms.
- `lemma2_ascending_injective`, `lemma2_distinct_predecessors`: Lemma 2.
- `theorem3_six_n_add_one`, `theorem3_six_n_add_five`, `theorem3_surjective_odd`,
  `descendingStep_eq_one_iff_sum_four_pow`, `five_le_descendingStep_of_ne_sum_four_pow`: Theorem 3.
- `unique_ascending_fixed_point`: unique fixed point $(1, 2)$ of the ascending recurrence.

## Source correspondence

- `main.tex` (`arXiv:2311.12038v1`):
  - Section 1 (lines 136–146): `descendingStep`, `halvingCount`, `ascendingStep`,
    `IsValidAscending`, `descendingStep_unique`, `collatzConjecture_iff_descending`.
  - Section 2.1, Theorem 1 (lines 154–156): `theorem1_mod_one`, `theorem1_mod_two`,
    `isValidAscending_iff_parity`.
  - Section 2.1, Tables 1–2 (lines 158–211): `ascendingStep_one_even`, `ascendingStep_five_odd`,
    `table1_examples`, `table2_examples`.
  - Section 2.1, Lemma 2 (lines 215–217): `lemma2_ascending_injective`,
    `lemma2_distinct_predecessors`.
  - Section 2.1, Theorem 3 (lines 223–225): `theorem3_six_n_add_one`, `theorem3_six_n_add_five`,
    `theorem3_surjective_odd`, `descendingStep_eq_one_iff_sum_four_pow`,
    `five_le_descendingStep_of_ne_sum_four_pow`.
  - Section 2.2 (lines 229–231): `unique_ascending_fixed_point`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_12038

open Finset

/-! ### 1. Descending and Ascending Operations -/

/-- The **descending operation** on a positive odd integer $x$:
$\mathrm{desc}(x) = (3x + 1) / 2^{\nu_2(3x + 1)}$, identified with `Nat.collatzSyracuseStep`. -/
def descendingStep (x : ℕ) : ℕ :=
  Nat.collatzSyracuseStep x

/-- Definitional unfolding of `descendingStep`. -/
lemma descendingStep_def (x : ℕ) : descendingStep x = Nat.collatzSyracuseStep x :=
  rfl

/-- Number of halving operations $m = \nu_2(3x + 1)$ in one descending step from $x$. -/
noncomputable def halvingCount (x : ℕ) : ℕ :=
  padicValNat 2 (3 * x + 1)

/-- Definitional unfolding of `halvingCount`. -/
lemma halvingCount_def (x : ℕ) : halvingCount x = padicValNat 2 (3 * x + 1) :=
  rfl

/-- `halvingCount x` coincides with `multiplicity 2 (3 * x + 1)`. -/
theorem halvingCount_eq_multiplicity (x : ℕ) :
    halvingCount x = multiplicity 2 (3 * x + 1) :=
  Nat.padicValNat_def

/-- Exact factorization $2^{\nu_2(3x + 1)} \cdot \mathrm{desc}(x) = 3x + 1$. -/
theorem two_pow_halvingCount_mul_descendingStep (x : ℕ) :
    2 ^ halvingCount x * descendingStep x = 3 * x + 1 := by
  rw [halvingCount_eq_multiplicity, descendingStep_def]
  exact Nat.two_pow_mul_collatzSyracuseStep x

/-- Explicit division formula $\mathrm{desc}(x) = (3x + 1) / 2^{\nu_2(3x + 1)}$. -/
theorem descendingStep_eq_div (x : ℕ) :
    descendingStep x = (3 * x + 1) / 2 ^ halvingCount x := by
  rw [← two_pow_halvingCount_mul_descendingStep x, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

/-- The result of a descending operation is always odd. -/
theorem odd_descendingStep (x : ℕ) : Odd (descendingStep x) :=
  Nat.odd_collatzSyracuseStep x

/-- The result of a descending operation is always positive. -/
theorem descendingStep_pos (x : ℕ) : 0 < descendingStep x :=
  Nat.collatzSyracuseStep_pos x

/-- Iterates of `descendingStep` preserve oddness. -/
theorem odd_iterate_descendingStep {x : ℕ} (hx : Odd x) (k : ℕ) :
    Odd (descendingStep^[k] x) :=
  Nat.odd_iterate_collatzSyracuseStep hx k

/-- Iterates of `descendingStep` preserve positivity. -/
theorem iterate_descendingStep_pos {x : ℕ} (hx : 0 < x) (k : ℕ) :
    0 < descendingStep^[k] x :=
  Nat.iterate_collatzSyracuseStep_pos hx k

/-- At least one halving occurs when $x$ is odd: $\nu_2(3x + 1) \ge 1$. -/
theorem one_le_halvingCount {x : ℕ} (hx : Odd x) : 1 ≤ halvingCount x := by
  rw [halvingCount_eq_multiplicity]
  exact Nat.one_le_multiplicity_two_three_mul_add_one hx

/-- Fixed point of `descendingStep` at $1$. -/
@[simp, grind =]
theorem descendingStep_one : descendingStep 1 = 1 :=
  Nat.collatzSyracuseStep_one

/-- Iterates of `descendingStep` at $1$ stay at $1$. -/
@[simp, grind =]
theorem iterate_descendingStep_one (k : ℕ) : descendingStep^[k] 1 = 1 :=
  Nat.collatzSyracuseStep_iterate_one k

/-- Any odd number generated by a descending operation is not a multiple of $3$. -/
theorem not_three_dvd_descendingStep (x : ℕ) : ¬ 3 ∣ descendingStep x := by
  intro hdvd
  have hmul := two_pow_halvingCount_mul_descendingStep x
  have h3 : 3 ∣ 3 * x + 1 := hmul ▸ dvd_mul_of_dvd_right hdvd _
  omega

/-- Uniqueness of the descending step: if $2^m y = 3x + 1$ with $y$ odd, then
$m = \nu_2(3x + 1)$ and $y = \mathrm{desc}(x)$. -/
theorem descendingStep_unique {x y m : ℕ} (hy : Odd y) (hmul : 2 ^ m * y = 3 * x + 1) :
    m = halvingCount x ∧ y = descendingStep x := by
  have h0 := two_pow_halvingCount_mul_descendingStep x
  have hodd0 := odd_descendingStep x
  have heq : 2 ^ m * y = 2 ^ halvingCount x * descendingStep x := hmul.trans h0.symm
  have hm_eq : m = halvingCount x := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : halvingCount x = m + (halvingCount x - m) := by omega
      have hpos : 1 ≤ halvingCount x - m := by omega
      rw [hsub, pow_add, mul_assoc] at heq
      have hy_eq : y = 2 ^ (halvingCount x - m) * descendingStep x :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) heq
      obtain ⟨k, hk⟩ : ∃ k, halvingCount x - m = k + 1 := ⟨halvingCount x - m - 1, by omega⟩
      rw [hk, pow_succ', mul_assoc] at hy_eq
      obtain ⟨r, hr⟩ := hy
      omega
    · have hsub : m = halvingCount x + (m - halvingCount x) := by omega
      have hpos : 1 ≤ m - halvingCount x := by omega
      rw [hsub, pow_add, mul_assoc] at heq
      have hy0_eq : descendingStep x = 2 ^ (m - halvingCount x) * y :=
        (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) heq).symm
      obtain ⟨k, hk⟩ : ∃ k, m - halvingCount x = k + 1 := ⟨m - halvingCount x - 1, by omega⟩
      rw [hk, pow_succ', mul_assoc] at hy0_eq
      obtain ⟨r, hr⟩ := hodd0
      omega
  subst hm_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) heq⟩

/-- Section 1 equivalence: the Collatz conjecture on all positive integers holds if and only if
iterated descending operations from every positive odd integer reach $1$. -/
theorem collatzConjecture_iff_descending :
    PaperLib.Nat.CollatzConjecture ↔ ∀ x : ℕ, Odd x → ∃ k : ℕ, descendingStep^[k] x = 1 :=
  Nat.collatzConjecture_iff_syracuse

/-- The **ascending operation** with $m$ doublings against $x$:
$\mathrm{asc}(m, x) = (2^m x - 1) / 3$. -/
def ascendingStep (m x : ℕ) : ℕ :=
  (2 ^ m * x - 1) / 3

/-- Definitional unfolding of `ascendingStep`. -/
lemma ascendingStep_def (m x : ℕ) : ascendingStep m x = (2 ^ m * x - 1) / 3 :=
  rfl

/-- Validity condition for an ascending operation $(m, x)$: $x$ is odd, not a multiple of $3$,
$m \ge 1$, and $2^m x \equiv 1 \pmod 3$. -/
def IsValidAscending (m x : ℕ) : Prop :=
  Odd x ∧ ¬ 3 ∣ x ∧ 1 ≤ m ∧ 2 ^ m * x ≡ 1 [MOD 3]

/-- Unfolding lemma for `IsValidAscending`. -/
@[simp, grind =]
theorem isValidAscending_iff (m x : ℕ) :
    IsValidAscending m x ↔ Odd x ∧ ¬ 3 ∣ x ∧ 1 ≤ m ∧ 2 ^ m * x ≡ 1 [MOD 3] :=
  Iff.rfl

/-- Exact divisibility $3 \cdot \mathrm{asc}(m, x) + 1 = 2^m x$ for a valid ascending step. -/
theorem three_mul_ascendingStep_add_one {m x : ℕ} (h : IsValidAscending m x) :
    3 * ascendingStep m x + 1 = 2 ^ m * x := by
  obtain ⟨hx, -, hm, hmod⟩ := h
  have hpos : 1 ≤ 2 ^ m * x := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨k, rfl⟩ := hx
    nlinarith
  have hdvd : 3 ∣ 2 ^ m * x - 1 := by
    rw [Nat.ModEq] at hmod
    omega
  rw [ascendingStep_def]
  omega

/-- Every valid ascending step produces an odd positive integer. -/
theorem odd_ascendingStep {m x : ℕ} (h : IsValidAscending m x) : Odd (ascendingStep m x) := by
  have heq := three_mul_ascendingStep_add_one h
  obtain ⟨-, -, hm, -⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', mul_assoc] at heq
  rcases Nat.even_or_odd (ascendingStep (k + 1) x) with ⟨r, hr⟩ | hodd
  · omega
  · exact hodd

/-- Every valid ascending step produces a strictly positive integer. -/
theorem ascendingStep_pos {m x : ℕ} (h : IsValidAscending m x) : 0 < ascendingStep m x := by
  obtain ⟨k, hk⟩ := odd_ascendingStep h
  omega

/-- Descending is left-inverse to a valid ascending operation, recovering both the halving count
$m$ and the predecessor $x$. -/
theorem halvingCount_and_descendingStep_ascendingStep {m x : ℕ} (h : IsValidAscending m x) :
    halvingCount (ascendingStep m x) = m ∧ descendingStep (ascendingStep m x) = x :=
  (descendingStep_unique h.1 (three_mul_ascendingStep_add_one h).symm).imp Eq.symm Eq.symm

/-- `descendingStep (ascendingStep m x) = x` for every valid ascending step. -/
theorem descendingStep_ascendingStep {m x : ℕ} (h : IsValidAscending m x) :
    descendingStep (ascendingStep m x) = x :=
  (halvingCount_and_descendingStep_ascendingStep h).2

/-- `halvingCount (ascendingStep m x) = m` for every valid ascending step. -/
theorem halvingCount_ascendingStep {m x : ℕ} (h : IsValidAscending m x) :
    halvingCount (ascendingStep m x) = m :=
  (halvingCount_and_descendingStep_ascendingStep h).1

/-- Every odd integer $y$ arises from a valid ascending operation applied to `descendingStep y`
with `halvingCount y` doublings. -/
theorem isValidAscending_descendingStep {y : ℕ} (hy : Odd y) :
    IsValidAscending (halvingCount y) (descendingStep y) := by
  refine ⟨odd_descendingStep y, not_three_dvd_descendingStep y, one_le_halvingCount hy, ?_⟩
  have hmul := two_pow_halvingCount_mul_descendingStep y
  rw [Nat.ModEq]
  omega

/-- Ascending is right-inverse to descending on every odd integer $y$:
$\mathrm{asc}(\nu_2(3y + 1), \mathrm{desc}(y)) = y$. -/
theorem ascendingStep_halvingCount_descendingStep {y : ℕ} (hy : Odd y) :
    ascendingStep (halvingCount y) (descendingStep y) = y := by
  have hval := isValidAscending_descendingStep hy
  have h1 := three_mul_ascendingStep_add_one hval
  have h2 := two_pow_halvingCount_mul_descendingStep y
  omega

/-- Terminal numbers: if $3 \mid y$, no further valid ascending step exists from $y$. -/
theorem not_isValidAscending_of_three_dvd {y : ℕ} (hdvd : 3 ∣ y) (m : ℕ) :
    ¬ IsValidAscending m y :=
  fun h ↦ h.2.1 hdvd

/-! ### 2. Theorem 1 and First-Generation Examples (Tables 1 and 2) -/

/-- Powers of $4$ are congruent to $1$ modulo $3$: $2^{2m} \equiv 1 \pmod 3$. -/
theorem two_pow_two_mul_modEq_one (m : ℕ) : 2 ^ (2 * m) ≡ 1 [MOD 3] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    exact (ih.mul_right (2 ^ 2)).trans (by decide : 1 * 2 ^ 2 ≡ 1 [MOD 3])

/-- Odd powers of $2$ are congruent to $2$ modulo $3$: $2^{2m - 1} \equiv 2 \pmod 3$ for $m \ge 1$.
-/
theorem two_pow_two_mul_sub_one_modEq_two {m : ℕ} (hm : 1 ≤ m) :
    2 ^ (2 * m - 1) ≡ 2 [MOD 3] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ]
  exact ((two_pow_two_mul_modEq_one k).mul_right 2).trans (by decide : 1 * 2 ≡ 2 [MOD 3])

/-- **Theorem 1 (first case)**: if $x \equiv 1 \pmod 3$, then $2^{2m} x \equiv 1 \pmod 3$. -/
theorem theorem1_mod_one {x m : ℕ} (hx : x ≡ 1 [MOD 3]) :
    2 ^ (2 * m) * x ≡ 1 [MOD 3] :=
  ((two_pow_two_mul_modEq_one m).mul hx).trans (by decide : 1 * 1 ≡ 1 [MOD 3])

/-- **Theorem 1 (second case)**: if $x \equiv 2 \pmod 3$ and $m \ge 1$, then
$2^{2m - 1} x \equiv 1 \pmod 3$. -/
theorem theorem1_mod_two {x m : ℕ} (hx : x ≡ 2 [MOD 3]) (hm : 1 ≤ m) :
    2 ^ (2 * m - 1) * x ≡ 1 [MOD 3] :=
  ((two_pow_two_mul_sub_one_modEq_two hm).mul hx).trans (by decide : 2 * 2 ≡ 1 [MOD 3])

/-- Exact characterization of valid doubling counts $m \ge 1$ in terms of $x \bmod 3$. -/
theorem isValidAscending_iff_parity {m x : ℕ} (hx : Odd x) (hm : 1 ≤ m) :
    IsValidAscending m x ↔
      (x % 3 = 1 ∧ Even m) ∨ (x % 3 = 2 ∧ Odd m) := by
  rw [isValidAscending_iff, Nat.ModEq]
  have hmod3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2m : 2 ^ (r + r) ≡ 1 [MOD 3] := by
      rw [← two_mul]
      exact two_pow_two_mul_modEq_one r
    rw [Nat.ModEq] at h2m
    have hmul : (2 ^ (r + r) * x) % 3 = x % 3 := by
      rw [Nat.mul_mod, h2m]
      omega
    have hev : Even (r + r) := ⟨r, rfl⟩
    have hnodd : ¬ Odd (r + r) := Nat.not_odd_iff_even.mpr hev
    simp only [hx, true_and, hm, hmul, hev, hnodd, and_true, and_false, or_false]
    omega
  · have hm1 : 1 ≤ r + 1 := by omega
    have h2m : 2 ^ (2 * (r + 1) - 1) ≡ 2 [MOD 3] := two_pow_two_mul_sub_one_modEq_two hm1
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.ModEq] at h2m
    have hmul : (2 ^ (2 * r + 1) * x) % 3 = (2 * (x % 3)) % 3 := by
      rw [Nat.mul_mod, h2m]
    have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hnev : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr hodd
    simp only [hx, true_and, hm, hmul, hodd, hnev, and_true, and_false, false_or]
    omega

/-- Geometric series identity $3 \sum_{j=0}^{r-1} 4^j + 1 = 4^r$. -/
theorem three_mul_sum_four_pow_add_one (r : ℕ) :
    3 * (∑ j ∈ range r, 4 ^ j) + 1 = 4 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    omega

/-- Table 1 formula: ascending operations against $x_0 = 1$ with even $m = 2r$ ($r \ge 1$) produce
$x_1 = \sum_{j=0}^{(m-2)/2} 4^j$. -/
theorem ascendingStep_one_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ascendingStep m 1 = ∑ j ∈ range ((m - 2) / 2 + 1), 4 ^ j := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 1 ≤ r := by omega
  have hsub : (r + r - 2) / 2 + 1 = r := by omega
  rw [hsub, ascendingStep_def, mul_one]
  have h4 : 2 ^ (r + r) = 4 ^ r := by
    rw [← two_mul, pow_mul]
    norm_num
  have hsum := three_mul_sum_four_pow_add_one r
  omega

/-- Table 2 formula: ascending operations against $x_0 = 5$ with odd $m = 2r - 1$ ($r \ge 1$)
produce $x_1 = 2^m + \sum_{j=0}^{(m-1)/2} 4^j$. -/
theorem ascendingStep_five_odd {m : ℕ} (hodd : Odd m) :
    ascendingStep m 5 = 2 ^ m + ∑ j ∈ range ((m - 1) / 2 + 1), 4 ^ j := by
  obtain ⟨r, rfl⟩ := hodd
  have hsub : (2 * r + 1 - 1) / 2 + 1 = r + 1 := by omega
  rw [hsub, ascendingStep_def]
  have h4 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [pow_succ', pow_mul]
    norm_num
  have hsum := three_mul_sum_four_pow_add_one (r + 1)
  rw [pow_succ] at hsum
  have hpos : 1 ≤ 2 ^ (2 * r + 1) * 5 :=
    Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 3)
  rw [Nat.sub_eq_iff_eq_add hpos]
  linarith

/-- Table 1 tabulated examples for $x_0 = 1$ and $m \in \{2, 4, 6, 8, 10, 12\}$. -/
theorem table1_examples :
    ascendingStep 2 1 = 1 ∧
    ascendingStep 4 1 = 5 ∧
    ascendingStep 6 1 = 21 ∧
    ascendingStep 8 1 = 85 ∧
    ascendingStep 10 1 = 341 ∧
    ascendingStep 12 1 = 1365 := by
  decide

/-- Table 2 tabulated examples for $x_0 = 5$ and $m \in \{1, 3, 5, 7, 9, 11\}$. -/
theorem table2_examples :
    ascendingStep 1 5 = 3 ∧
    ascendingStep 3 5 = 13 ∧
    ascendingStep 5 5 = 53 ∧
    ascendingStep 7 5 = 213 ∧
    ascendingStep 9 5 = 853 ∧
    ascendingStep 11 5 = 3413 := by
  decide

/-! ### 3. Lemma 2 and Theorem 3 -/

/-- **Lemma 2 (injectivity)**: if valid ascending operations from $x_1$ and $x_2$ yield the same
odd integer, then $x_1 = x_2$ and $m_1 = m_2$. -/
theorem lemma2_ascending_injective {m₁ x₁ m₂ x₂ : ℕ}
    (h₁ : IsValidAscending m₁ x₁) (h₂ : IsValidAscending m₂ x₂)
    (heq : ascendingStep m₁ x₁ = ascendingStep m₂ x₂) :
    x₁ = x₂ ∧ m₁ = m₂ := by
  have hd₁ := descendingStep_ascendingStep h₁
  have hd₂ := descendingStep_ascendingStep h₂
  have hm₁ := halvingCount_ascendingStep h₁
  have hm₂ := halvingCount_ascendingStep h₂
  rw [heq] at hd₁ hm₁
  exact ⟨hd₁.symm.trans hd₂, hm₁.symm.trans hm₂⟩

/-- **Lemma 2 (paper phrasing)**: distinct odd predecessors not divisible by $3$ generate
distinct odds in the next generation. -/
theorem lemma2_distinct_predecessors {m₁ x₁ m₂ x₂ : ℕ}
    (h₁ : IsValidAscending m₁ x₁) (h₂ : IsValidAscending m₂ x₂) (hne : x₁ ≠ x₂) :
    ascendingStep m₁ x₁ ≠ ascendingStep m₂ x₂ :=
  fun heq ↦ hne (lemma2_ascending_injective h₁ h₂ heq).1

/-- Every positive odd integer not divisible by $3$ has the form $6n + 1$ or $6n + 5$ for a unique
$n \in \mathbb{N}$. -/
theorem odd_not_three_dvd_iff_six_mul {x : ℕ} :
    (Odd x ∧ ¬ 3 ∣ x) ↔ ∃ n : ℕ, x = 6 * n + 1 ∨ x = 6 * n + 5 := by
  constructor
  · rintro ⟨⟨k, rfl⟩, h3⟩
    refine ⟨k / 3, ?_⟩
    omega
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨⟨3 * n, by omega⟩, by omega⟩
    · exact ⟨⟨3 * n + 2, by omega⟩, by omega⟩

/-- **Theorem 3 (first family)**: for $x_{k-1} = 6n + 1$ and $m \ge 1$,
$\mathrm{asc}(2m, 6n + 1) = 2^{2m+1} n + \sum_{j=0}^{m-1} 4^j$. -/
theorem theorem3_six_n_add_one (n m : ℕ) :
    ascendingStep (2 * m) (6 * n + 1) = 2 ^ (2 * m + 1) * n + ∑ j ∈ range m, 4 ^ j := by
  rw [ascendingStep_def]
  have h4 : 2 ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]
    norm_num
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ', h4]
  have hsum := three_mul_sum_four_pow_add_one m
  have hpos : 1 ≤ 2 ^ (2 * m) * (6 * n + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 3)
  rw [Nat.sub_eq_iff_eq_add hpos]
  calc
    2 ^ (2 * m) * (6 * n + 1) = 4 ^ m * (6 * n + 1) := by rw [h4]
    _ = (2 * 4 ^ m * n + ∑ j ∈ range m, 4 ^ j) * 3 + 1 := by linarith
    _ = (2 ^ (2 * m + 1) * n + ∑ j ∈ range m, 4 ^ j) * 3 + 1 := by rw [hpow]

/-- **Theorem 3 (second family)**: for $x_{k-1} = 6n + 5$ and $m \ge 1$,
$\mathrm{asc}(2m - 1, 6n + 5) = 2^{2m-1}(2n + 1) + \sum_{j=0}^{m-1} 4^j$. -/
theorem theorem3_six_n_add_five (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ascendingStep (2 * m - 1) (6 * n + 5) =
      2 ^ (2 * m - 1) * (2 * n + 1) + ∑ j ∈ range m, 4 ^ j := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, ascendingStep_def]
  have h4 : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [pow_succ', pow_mul]
    norm_num
  have hsum := three_mul_sum_four_pow_add_one (r + 1)
  rw [pow_succ] at hsum
  have hpos : 1 ≤ 2 ^ (2 * r + 1) * (6 * n + 5) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 3)
  rw [Nat.sub_eq_iff_eq_add hpos]
  calc
    2 ^ (2 * r + 1) * (6 * n + 5) = 2 * 4 ^ r * (6 * n + 5) := by rw [h4]
    _ = (2 * 4 ^ r * (2 * n + 1) + ∑ j ∈ range (r + 1), 4 ^ j) * 3 + 1 := by linarith
    _ = (2 ^ (2 * r + 1) * (2 * n + 1) + ∑ j ∈ range (r + 1), 4 ^ j) * 3 + 1 := by rw [h4]

/-- **Theorem 3 (surjectivity onto all positive odds)**: every positive odd integer $y$ is
uniquely generated in one of the two parametric families of Theorem 3. -/
theorem theorem3_surjective_odd {y : ℕ} (hy : Odd y) :
    ∃ (n m : ℕ), 1 ≤ m ∧
      (y = 2 ^ (2 * m + 1) * n + ∑ j ∈ range m, 4 ^ j ∨
       y = 2 ^ (2 * m - 1) * (2 * n + 1) + ∑ j ∈ range m, 4 ^ j) := by
  have hval := isValidAscending_descendingStep hy
  have hrec := ascendingStep_halvingCount_descendingStep hy
  obtain ⟨hodd, h3, hm, -⟩ := hval
  obtain ⟨n, hform | hform⟩ := odd_not_three_dvd_iff_six_mul.mp ⟨hodd, h3⟩
  · have hev : Even (halvingCount y) := by
      have hp := (isValidAscending_iff_parity hodd hm).mp (isValidAscending_descendingStep hy)
      have hmod : (6 * n + 1) % 3 = 1 := by omega
      rw [hform, hmod] at hp
      simp only [true_and, Nat.reduceEqDiff, false_and, or_false] at hp
      exact hp
    obtain ⟨r, hr⟩ := hev
    have hr1 : 1 ≤ r := by omega
    refine ⟨n, r, hr1, Or.inl ?_⟩
    rw [← hrec, hform, hr, ← two_mul, theorem3_six_n_add_one]
  · have hodd_m : Odd (halvingCount y) := by
      have hp := (isValidAscending_iff_parity hodd hm).mp (isValidAscending_descendingStep hy)
      have hmod : (6 * n + 5) % 3 = 2 := by omega
      rw [hform, hmod] at hp
      simp only [Nat.reduceEqDiff, false_and, true_and, false_or] at hp
      exact hp
    obtain ⟨r, hr⟩ := hodd_m
    refine ⟨n, r + 1, by omega, Or.inr ?_⟩
    have h5 := theorem3_six_n_add_five n (by omega : 1 ≤ r + 1)
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at h5
    rw [← hrec, hform, hr, show 2 * (r + 1) - 1 = 2 * r + 1 by omega, h5]

/-- Descending operations reach $1$ in a single step if and only if $y = \sum_{j=0}^{m} 4^j$ for
some $m \in \mathbb{N}$ (i.e. $y \in \{1, 5, 21, 85, \dots\}$). -/
theorem descendingStep_eq_one_iff_sum_four_pow {y : ℕ} (hy : Odd y) :
    descendingStep y = 1 ↔ ∃ m : ℕ, y = ∑ j ∈ range (m + 1), 4 ^ j := by
  constructor
  · intro hd
    have hrec := ascendingStep_halvingCount_descendingStep hy
    have hval := isValidAscending_descendingStep hy
    rw [hd] at hrec hval
    have hm := one_le_halvingCount hy
    have hev : Even (halvingCount y) := by
      have hp := (isValidAscending_iff_parity (by decide : Odd 1) hm).mp hval
      simp only [Nat.one_mod, true_and, Nat.reduceEqDiff, false_and, or_false] at hp
      exact hp
    have hm2 : 2 ≤ halvingCount y := by
      obtain ⟨r, hr⟩ := hev
      omega
    refine ⟨(halvingCount y - 2) / 2, ?_⟩
    conv_lhs => rw [← hrec, ascendingStep_one_even hm2 hev]
  · rintro ⟨m, rfl⟩
    have hvalid : IsValidAscending (2 * (m + 1)) 1 := by
      refine ⟨by decide, by decide, by omega, theorem1_mod_one (by decide : 1 ≡ 1 [MOD 3])⟩
    have h1 := ascendingStep_one_even (by omega : 2 ≤ 2 * (m + 1)) ⟨m + 1, by omega⟩
    have hsub : (2 * (m + 1) - 2) / 2 + 1 = m + 1 := by omega
    rw [hsub] at h1
    rw [← h1]
    exact descendingStep_ascendingStep hvalid

/-- For any positive odd $y \notin \{1, 5, 21, 85, \dots\}$, one descending step yields an odd
integer $\ge 5$. -/
theorem five_le_descendingStep_of_ne_sum_four_pow {y : ℕ} (hy : Odd y)
    (hne : ∀ m : ℕ, y ≠ ∑ j ∈ range (m + 1), 4 ^ j) :
    5 ≤ descendingStep y := by
  have hd1 : descendingStep y ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := (descendingStep_eq_one_iff_sum_four_pow hy).mp h1
    exact hne m hm
  have hodd := odd_descendingStep y
  have h3 := not_three_dvd_descendingStep y
  obtain ⟨k, hk⟩ := hodd
  omega

/-! ### 4. Section 2.2: Unique Fixed Point of the Ascending Recurrence -/

/-- Section 2.2: $(x, m) = (1, 2)$ is the unique positive integer solution to
$(2^m - 3) x = 1$ (equivalently $x = (2^m x - 1) / 3$). -/
theorem unique_ascending_fixed_point {x m : ℕ} (hx : 0 < x)
    (hfix : (2 ^ m - 3) * x = 1) :
    x = 1 ∧ m = 2 := by
  have hx1 : x = 1 := by
    rcases x with _ | _ | x <;> simp_all
  subst hx1
  rw [mul_one] at hfix
  have hpow : 2 ^ m = 2 ^ 2 := by
    have : 2 ^ m = 4 := by omega
    simpa using this
  exact ⟨rfl, Nat.pow_right_injective (by omega : 1 < 2) hpow⟩

end Papers.arxiv_2311_12038
