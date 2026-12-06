module

/- Source paper attribution (adapted work):
   Adapted from: Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery,
   and Joshua Zelinsky, "On 2-Near Perfect Numbers", arXiv:2310.01305 (v1),
   https://arxiv.org/abs/2310.01305v1. Copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2310_01305.PowerOfTwoPrime

import Mathlib.Tactic.NormNum.Prime

/-!
# Strongly $2$-Near Perfect Numbers and Complete Classification for $2^k p$

This module formalizes Section 4 of Vedant Aryan, Dev Madhavani, Savan Parikh, Ingrid Slattery,
and Joshua Zelinsky, *On 2-Near Perfect Numbers* (`arXiv:2310.01305v1`), in Lean with standard
axioms:
- strongly pseudoperfect and strongly $2$-near-perfect predicates, complementary-divisor and
  simultaneous-subset characterizations, and counterexamples ($n = 36$ and $n = 84$) separating
  `IsStronglyTwoNearPerfect` from the uncoupled conjunction
  `IsStronglyPseudoperfect n ∧ Nat.IsTwoNearPerfect n`;
- verification of all seven strongly $2$-near-perfect numbers below $10^6$ ($156$, $352$, $6832$,
  $60976$, $91648$, $152812$, and the odd witness $260865$);
- reduction of strongly $2$-near-perfect numbers of the form $2^k p$ ($p$ prime) to the third
  family $p = (2^{k+1} - 2^a - 1) / (1 + 2^{k-a})$, the exponent inequality $k < 2a$, the complete
  solution of $(2^b + 1) \mid (3 \cdot 2^a + 1)$ over $\mathbb{N} \times \mathbb{N}$ (together with
  the $p = 29$ shared-prime-divisor counterexample), and the complete classification
  $k = a + 2$, $\{d_1, d_2\} = \{2^a, 4p\}$, $p = (2^{a+3} - 2^a - 1) / 5$, $a \equiv 3 \pmod 4$.

## Main declarations

- **Strongly pseudoperfect & strongly $2$-near-perfect numbers**:
  - `IsStronglyPseudoperfectWith`, `isStronglyPseudoperfectWith_def`,
    `isStronglyPseudoperfectWith_iff`, `IsStronglyPseudoperfect`,
    `isStronglyPseudoperfect_def`, `isStronglyPseudoperfect_iff`,
    `instDecidableIsStronglyPseudoperfect`, `Perfect.isStronglyPseudoperfect`.
  - `IsStronglyTwoNearPerfectWith`, `isStronglyTwoNearPerfectWith_def`,
    `isStronglyTwoNearPerfectWith_iff`, `IsStronglyTwoNearPerfectWith.symm`,
    `IsStronglyTwoNearPerfectWith.pair_eq`, `IsStronglyTwoNearPerfect`,
    `isStronglyTwoNearPerfect_def`, `isStronglyTwoNearPerfect_iff`,
    `instDecidableIsStronglyTwoNearPerfect`,
    `IsStronglyTwoNearPerfect.isStronglyPseudoperfect_and_isTwoNearPerfect`.
  - Equivalences and square parity: `odd_sigma_one_sq`,
    `isStronglyTwoNearPerfect_iff_exists_divisor_add_eq`,
    `isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq`,
    `isStronglyTwoNearPerfect_iff_exists_simultaneous_subset`.
  - Uncoupled-conjunction counterexamples ($n = 36, 84$):
    `isStronglyPseudoperfectWith_thirty_six`, `isStronglyPseudoperfect_thirty_six`,
    `isTwoNearPerfectWith_one_eighteen_thirty_six_strong_ce`,
    `isTwoNearPerfect_thirty_six`, `not_isStronglyTwoNearPerfect_thirty_six`,
    `isStronglyPseudoperfectWith_eighty_four`, `isStronglyPseudoperfect_eighty_four`,
    `isTwoNearPerfectWith_fourteen_forty_two_eighty_four`,
    `isTwoNearPerfect_eighty_four`, `not_isStronglyTwoNearPerfect_eighty_four`,
    `exists_isStronglyPseudoperfect_and_isTwoNearPerfect_not_exists_divisor_sub_eq`,
    `not_forall_isStronglyPseudoperfect_and_isTwoNearPerfect_iff_exists_divisor_sub_eq`.
- **Table of strongly $2$-near-perfect numbers $< 10^6$**:
  - `isStronglyTwoNearPerfectWith_156`, `isStronglyTwoNearPerfect_156`,
    `isStronglyTwoNearPerfectWith_352`, `isStronglyTwoNearPerfect_352`,
    `isStronglyTwoNearPerfectWith_6832`, `isStronglyTwoNearPerfect_6832`,
    `isStronglyTwoNearPerfectWith_60976`, `isStronglyTwoNearPerfect_60976`,
    `isStronglyTwoNearPerfectWith_91648`, `isStronglyTwoNearPerfect_91648`,
    `isStronglyTwoNearPerfectWith_152812`, `isStronglyTwoNearPerfect_152812`,
    `isStronglyTwoNearPerfectWith_260865`, `isStronglyTwoNearPerfect_260865`,
    `exists_odd_isStronglyTwoNearPerfect`.
- **Classification of strongly $2$-near-perfect numbers of the form $2^k p$**:
  - Family 3 reduction & $k < 2a$ bound:
    `isStronglyTwoNearPerfect_two_pow_mul_odd_prime_family_three`,
    `IsStronglyTwoNearPerfect.two_pow_mul_prime_family_three`,
    `two_pow_add_one_dvd_three_mul_two_pow_add_one_iff`,
    `eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one`,
    `eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one_of_pos_left`,
    `two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two`,
    `not_forall_two_pow_add_one_dvd_three_mul_two_pow_add_one_eq_two`,
    `twenty_nine_dvd_two_pow_fourteen_add_one_and_three_mul_two_pow_nine_add_one`,
    `eq_add_two_and_mod_four_of_mul_one_add_two_pow_eq`,
    `lt_two_mul_of_mul_one_add_two_pow_eq`,
    `lt_two_mul_of_isStronglyTwoNearPerfect_two_pow_mul_prime`.
  - Complete characterization & family table witnesses ($a = 3, 7$):
    `isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_mul_eq`,
    `isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_div`,
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_description_of_mul_eq`,
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_description`,
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_iff`,
    `isStronglyTwoNearPerfect_two_pow_mul_prime_iff`,
    `isStronglyTwoNearPerfectWith_family_a_three`,
    `isStronglyTwoNearPerfectWith_family_a_seven`.

## Source correspondence

- `arXiv:2310.01305v1`, Section 4 (Strongly 2 near perfect numbers):
  - Introductory definitions, $\sigma(n) - d - n/d = 2n$ equivalence, and $< 10^6$ table
    (`main.tex:705–721`):
    `IsStronglyPseudoperfectWith`, `IsStronglyPseudoperfect`,
    `IsStronglyTwoNearPerfectWith`, `IsStronglyTwoNearPerfect`,
    `isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq`,
    `isStronglyTwoNearPerfect_iff_exists_simultaneous_subset`,
    `isStronglyTwoNearPerfectWith_156` through `isStronglyTwoNearPerfectWith_260865`.
  - Lemma 14 (`main.tex:726–731`):
    `isStronglyTwoNearPerfect_two_pow_mul_odd_prime_family_three`,
    `IsStronglyTwoNearPerfect.two_pow_mul_prime_family_three`.
  - Lemma 15 (`main.tex:733–760`):
    `lt_two_mul_of_isStronglyTwoNearPerfect_two_pow_mul_prime`,
    `lt_two_mul_of_mul_one_add_two_pow_eq`.
  - Proposition 16 (`main.tex:763–765, 804–811`):
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_description`,
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_description_of_mul_eq`,
    `isStronglyTwoNearPerfectWith_two_pow_mul_prime_iff`,
    `isStronglyTwoNearPerfect_two_pow_mul_prime_iff`.
  - Lemma 17 and shared-prime-divisor remark (`main.tex:769–802`):
    `two_pow_add_one_dvd_three_mul_two_pow_add_one_iff`,
    `eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one`,
    `eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one_of_pos_left`,
    `two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two`,
    `twenty_nine_dvd_two_pow_fourteen_add_one_and_three_mul_two_pow_nine_add_one`.
  - Table of primes $(2^{a+3} - 2^a - 1) / 5$ ($a = 3, 7$, `main.tex:814–832`):
    `isStronglyTwoNearPerfectWith_family_a_three`,
    `isStronglyTwoNearPerfectWith_family_a_seven`.

## Formalization Notes

- **Section 4 introductory prose (`arXiv:2310.01305v1`, `main.tex:705`)**:
  The text defines $n$ to be strongly $2$-near-perfect if $n$ is strongly pseudoperfect and also
  $2$-near-perfect, and immediately states that this is equivalent to $n$ having a divisor $d$ such
  that $\sigma(n) - d - n/d = 2n$. That equivalence holds when a single divisor subset
  $S \subseteq D(n)$ witnesses strong pseudoperfectness with complement $D(n) \setminus S$ of
  cardinality $2$ (`isStronglyTwoNearPerfect_iff_exists_simultaneous_subset`). If the subsets
  witnessing `IsStronglyPseudoperfect n` and `IsTwoNearPerfect n` are allowed to be chosen
  independently, the reverse implication does not hold: for example, $n = 36$ (strongly
  pseudoperfect via $\{1, 2, 3, 12, 18, 36\}$ and $2$-near-perfect via omitted divisors $\{1, 18\}$)
  and the non-square $n = 84$ (strongly pseudoperfect via $\{1, 2, 6, 7, 12, 14, 42, 84\}$ and
  $2$-near-perfect via omitted divisors $\{14, 42\}$) satisfy both properties while admitting no
  divisor $d \mid n$ with $\sigma(n) - d - n/d = 2n$
  (`exists_isStronglyPseudoperfect_and_isTwoNearPerfect_not_exists_divisor_sub_eq`). Every
  subsequent argument in Section 4 uses the complementary-divisor condition $d_1 d_2 = n$
  (`IsStronglyTwoNearPerfect`).
- **Lemma 17 positive-exponent convention (`arXiv:2310.01305v1`, `main.tex:769`)**:
  Following the source paper's standing convention $\mathbb{N} = \mathbb{Z}_{\ge 1}$ (contrasted
  with "non-negative integers" in Section 3), Lemma 17 takes `1 ≤ b` (or `1 ≤ a`); over Lean's
  `ℕ = ℤ_{≥ 0}`, `(a, b) = (0, 0)` is the sole additional solution (`2 ∣ 4`, witnessed by
  `two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two`), captured in the full `ℕ`
  biconditional `two_pow_add_one_dvd_three_mul_two_pow_add_one_iff`.
-/

public section

namespace Papers.arxiv_2310_01305

open Nat Finset
open scoped ArithmeticFunction.sigma

/-! ### Strongly Pseudoperfect and Strongly $2$-Near-Perfect Numbers -/

section PredicatesAndEquivalences

/-- `n` is strongly pseudoperfect with witness `S`: `0 < n`, `S ⊆ n.divisors`, `S` is closed under
divisor complementation `d ↦ n / d`, and `∑ d ∈ S, d = 2 * n`. -/
@[expose] def IsStronglyPseudoperfectWith (S : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ S ⊆ n.divisors ∧ (∀ d ∈ n.divisors, d ∈ S ↔ n / d ∈ S) ∧ ∑ d ∈ S, d = 2 * n
deriving Decidable

theorem isStronglyPseudoperfectWith_def (S : Finset ℕ) (n : ℕ) :
    IsStronglyPseudoperfectWith S n =
      (0 < n ∧ S ⊆ n.divisors ∧ (∀ d ∈ n.divisors, d ∈ S ↔ n / d ∈ S) ∧ ∑ d ∈ S, d = 2 * n) :=
  rfl
@[grind =] theorem isStronglyPseudoperfectWith_iff {S : Finset ℕ} {n : ℕ} :
    IsStronglyPseudoperfectWith S n ↔
      0 < n ∧ S ⊆ n.divisors ∧ (∀ d ∈ n.divisors, d ∈ S ↔ n / d ∈ S) ∧ ∑ d ∈ S, d = 2 * n :=
  Iff.rfl
/-- Positivity of `n` from `IsStronglyPseudoperfectWith S n`. -/
theorem IsStronglyPseudoperfectWith.pos {S : Finset ℕ} {n : ℕ}
    (h : IsStronglyPseudoperfectWith S n) : 0 < n := h.1
/-- Divisor-subset property `S ⊆ n.divisors` from `IsStronglyPseudoperfectWith S n`. -/
theorem IsStronglyPseudoperfectWith.subset_divisors {S : Finset ℕ} {n : ℕ}
    (h : IsStronglyPseudoperfectWith S n) : S ⊆ n.divisors := h.2.1
/-- Divisor-complement symmetry `d ∈ S ↔ n / d ∈ S` for `d ∈ n.divisors`. -/
theorem IsStronglyPseudoperfectWith.mem_iff_div_mem {S : Finset ℕ} {n d : ℕ}
    (h : IsStronglyPseudoperfectWith S n) (hd : d ∈ n.divisors) :
    d ∈ S ↔ n / d ∈ S := h.2.2.1 d hd
/-- Subset-sum equation `∑ d ∈ S, d = 2 * n` from `IsStronglyPseudoperfectWith S n`. -/
theorem IsStronglyPseudoperfectWith.sum_eq {S : Finset ℕ} {n : ℕ}
    (h : IsStronglyPseudoperfectWith S n) : ∑ d ∈ S, d = 2 * n := h.2.2.2

/-- A natural number `n` is strongly pseudoperfect if some `S ⊆ n.divisors` witnesses
`IsStronglyPseudoperfectWith S n`. -/
@[expose] def IsStronglyPseudoperfect (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, IsStronglyPseudoperfectWith S n
theorem isStronglyPseudoperfect_def (n : ℕ) :
    IsStronglyPseudoperfect n = ∃ S : Finset ℕ, IsStronglyPseudoperfectWith S n := rfl
@[grind =] theorem isStronglyPseudoperfect_iff {n : ℕ} :
    IsStronglyPseudoperfect n ↔ ∃ S : Finset ℕ, IsStronglyPseudoperfectWith S n := Iff.rfl
theorem isStronglyPseudoperfect_iff_mem_powerset {n : ℕ} :
    IsStronglyPseudoperfect n ↔
      0 < n ∧ ∃ S ∈ n.divisors.powerset,
        (∀ d ∈ n.divisors, d ∈ S ↔ n / d ∈ S) ∧ ∑ d ∈ S, d = 2 * n :=
  ⟨fun ⟨S, hp, hs, hc, hsum⟩ ↦ ⟨hp, S, mem_powerset.mpr hs, hc, hsum⟩,
   fun ⟨hp, S, hs, hc, hsum⟩ ↦ ⟨S, hp, mem_powerset.mp hs, hc, hsum⟩⟩
/-- Computable decidability of `IsStronglyPseudoperfect` via `n.divisors.powerset`. -/
instance instDecidableIsStronglyPseudoperfect (n : ℕ) :
    Decidable (IsStronglyPseudoperfect n) :=
  decidable_of_iff' _ isStronglyPseudoperfect_iff_mem_powerset
/-- Positivity of a strongly pseudoperfect number. -/
theorem IsStronglyPseudoperfect.pos {n : ℕ} (h : IsStronglyPseudoperfect n) : 0 < n :=
  let ⟨_, hS⟩ := h; hS.pos
/-- Every perfect number is strongly pseudoperfect (witnessed by all of `n.divisors`). -/
theorem Perfect.isStronglyPseudoperfect {n : ℕ} (h : n.Perfect) :
    IsStronglyPseudoperfect n := by
  refine ⟨n.divisors, h.2, Subset.rfl, fun d hd ↦ ?_, ?_⟩
  · exact ⟨fun _ ↦ mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_of_mem_divisors hd), h.2.ne'⟩,
      fun _ ↦ hd⟩
  · rw [← ArithmeticFunction.sigma_one_apply, h.sigma_one_eq_two_mul]

/-- `n` is strongly `2`-near-perfect with omitted divisors `d₁` and `d₂` if
`IsTwoNearPerfectWith d₁ d₂ n` holds and `d₁ * d₂ = n`. -/
@[expose] def IsStronglyTwoNearPerfectWith (d₁ d₂ n : ℕ) : Prop :=
  IsTwoNearPerfectWith d₁ d₂ n ∧ d₁ * d₂ = n
deriving Decidable
theorem isStronglyTwoNearPerfectWith_def (d₁ d₂ n : ℕ) :
    IsStronglyTwoNearPerfectWith d₁ d₂ n = (IsTwoNearPerfectWith d₁ d₂ n ∧ d₁ * d₂ = n) := rfl
@[grind =] theorem isStronglyTwoNearPerfectWith_iff {d₁ d₂ n : ℕ} :
    IsStronglyTwoNearPerfectWith d₁ d₂ n ↔ IsTwoNearPerfectWith d₁ d₂ n ∧ d₁ * d₂ = n := Iff.rfl
/-- Underlying `IsTwoNearPerfectWith` witness of `IsStronglyTwoNearPerfectWith`. -/
theorem IsStronglyTwoNearPerfectWith.isTwoNearPerfectWith {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : IsTwoNearPerfectWith d₁ d₂ n := h.1
/-- Complementary-divisor product identity `d₁ * d₂ = n`. -/
theorem IsStronglyTwoNearPerfectWith.mul_eq {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : d₁ * d₂ = n := h.2
/-- Positivity of `n` from `IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
theorem IsStronglyTwoNearPerfectWith.pos {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : 0 < n := h.1.pos
/-- Membership `d₁ ∈ n.divisors` from `IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
theorem IsStronglyTwoNearPerfectWith.left_mem_divisors {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : d₁ ∈ n.divisors := h.1.left_mem_divisors
/-- Membership `d₂ ∈ n.divisors` from `IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
theorem IsStronglyTwoNearPerfectWith.right_mem_divisors {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : d₂ ∈ n.divisors := h.1.right_mem_divisors
/-- Distinctness `d₁ ≠ d₂` from `IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
theorem IsStronglyTwoNearPerfectWith.ne {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : d₁ ≠ d₂ := h.1.ne
/-- Divisor-sum equation `σ 1 n = 2 * n + d₁ + d₂` from `IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
theorem IsStronglyTwoNearPerfectWith.sigma_one_eq {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : σ 1 n = 2 * n + d₁ + d₂ := h.1.sigma_one_eq
/-- Symmetry of `IsStronglyTwoNearPerfectWith` in its two omitted divisors. -/
theorem IsStronglyTwoNearPerfectWith.symm {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) : IsStronglyTwoNearPerfectWith d₂ d₁ n :=
  ⟨h.1.symm, by rw [mul_comm, h.2]⟩

/-- For any fixed `n`, the unordered pair `{d₁, d₂}` witnessing `IsStronglyTwoNearPerfectWith` is
uniquely determined by `d₁ + d₂ = σ 1 n - 2 * n` and `d₁ * d₂ = n`. -/
theorem IsStronglyTwoNearPerfectWith.pair_eq {d₁ d₂ e₁ e₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n)
    (h' : IsStronglyTwoNearPerfectWith e₁ e₂ n) :
    ({d₁, d₂} : Finset ℕ) = {e₁, e₂} := by
  have hsum : d₁ + d₂ = e₁ + e₂ := by
    have := h.sigma_one_eq; have := h'.sigma_one_eq; omega
  have hprod : d₁ * d₂ = e₁ * e₂ := h.mul_eq.trans h'.mul_eq.symm
  have hsum_z : (d₁ : ℤ) + (d₂ : ℤ) = (e₁ : ℤ) + (e₂ : ℤ) := by exact_mod_cast hsum
  have hprod_z : (d₁ : ℤ) * (d₂ : ℤ) = (e₁ : ℤ) * (e₂ : ℤ) := by exact_mod_cast hprod
  have hquad : ((d₁ : ℤ) - (e₁ : ℤ)) * ((d₁ : ℤ) - (e₂ : ℤ)) = 0 := by
    calc ((d₁ : ℤ) - (e₁ : ℤ)) * ((d₁ : ℤ) - (e₂ : ℤ))
        = (d₁ : ℤ) ^ 2 - ((e₁ : ℤ) + (e₂ : ℤ)) * (d₁ : ℤ) + (e₁ : ℤ) * (e₂ : ℤ) := by ring
      _ = (d₁ : ℤ) ^ 2 - ((d₁ : ℤ) + (d₂ : ℤ)) * (d₁ : ℤ) + (d₁ : ℤ) * (d₂ : ℤ) := by
          rw [← hsum_z, ← hprod_z]
      _ = 0 := by ring
  rw [pair_eq_pair_iff]
  rcases _root_.mul_eq_zero.mp hquad with h1 | h2
  · have heq : d₁ = e₁ := by omega
    exact Or.inl ⟨heq, by omega⟩
  · have heq : d₁ = e₂ := by omega
    exact Or.inr ⟨heq, by omega⟩

/-- A natural number `n` is strongly `2`-near-perfect if some pair `(d₁, d₂)` witnesses
`IsStronglyTwoNearPerfectWith d₁ d₂ n`. -/
@[expose] def IsStronglyTwoNearPerfect (n : ℕ) : Prop :=
  ∃ d₁ d₂ : ℕ, IsStronglyTwoNearPerfectWith d₁ d₂ n

theorem isStronglyTwoNearPerfect_def (n : ℕ) :
    IsStronglyTwoNearPerfect n = ∃ d₁ d₂ : ℕ, IsStronglyTwoNearPerfectWith d₁ d₂ n := rfl

@[grind =]
theorem isStronglyTwoNearPerfect_iff {n : ℕ} :
    IsStronglyTwoNearPerfect n ↔ ∃ d₁ d₂ : ℕ, IsStronglyTwoNearPerfectWith d₁ d₂ n := Iff.rfl

/-- Positivity of a strongly `2`-near-perfect number. -/
theorem IsStronglyTwoNearPerfect.pos {n : ℕ} (h : IsStronglyTwoNearPerfect n) : 0 < n :=
  let ⟨_, _, hw⟩ := h; hw.pos

private lemma geom_sum_odd_mod_two_aux {b : ℕ} (hb : Odd b) (k : ℕ) :
    (∑ i ∈ range k, b ^ i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, Nat.add_mod, ih, odd_iff.mp hb.pow]; omega

/-- For every positive natural number `m`, the sum of divisors `σ 1 (m ^ 2)` of the square `m ^ 2`
is odd. -/
theorem odd_sigma_one_sq {m : ℕ} (hm : 0 < m) : Odd (σ 1 (m ^ 2)) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  rw [sigma_one_eq_prod_primeFactors_geom_sum hm2]
  have hodd_term : ∀ p ∈ (m ^ 2).primeFactors,
      Odd (∑ i ∈ range ((m ^ 2).factorization p + 1), p ^ i) := by
    intro p hp_mem
    have hp : p.Prime := prime_of_mem_primeFactors hp_mem
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    set e := m.factorization p
    by_cases hp2 : p = 2
    · subst hp2
      rw [← ArithmeticFunction.sigma_one_apply_prime_pow prime_two, sigma_one_two_pow_eq, pow_succ']
      have h1 : 1 ≤ 2 ^ (2 * e) := one_le_pow₀ (by decide)
      exact ⟨2 ^ (2 * e) - 1, by omega⟩
    · rw [odd_iff, geom_sum_odd_mod_two_aux (hp.odd_of_ne_two hp2)]
      omega
  refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one hodd_term

/-- A natural number `n` is strongly `2`-near-perfect if and only if `0 < n` and some divisor
`d ∈ n.divisors` satisfies `σ 1 n = 2 * n + d + n / d` (with `d ≠ n / d` automatic by
`odd_sigma_one_sq`). -/
theorem isStronglyTwoNearPerfect_iff_exists_divisor_add_eq {n : ℕ} :
    IsStronglyTwoNearPerfect n ↔
      0 < n ∧ ∃ d ∈ n.divisors, σ 1 n = 2 * n + d + n / d := by
  refine ⟨fun ⟨d₁, d₂, h⟩ ↦ ⟨h.pos, d₁, h.left_mem_divisors, ?_⟩,
    fun ⟨hpos, d, hd, hσ⟩ ↦ ?_⟩
  · have hd₁_pos : 0 < d₁ := pos_of_mem_divisors h.left_mem_divisors
    have hdiv : n / d₁ = d₂ := by rw [← h.mul_eq, Nat.mul_div_right d₂ hd₁_pos]
    rw [hdiv, h.sigma_one_eq]
  · have hd_pos : 0 < d := pos_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (dvd_of_mem_divisors hd)
    have hdiv_mem : n / d ∈ n.divisors :=
      mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_of_mem_divisors hd), hpos.ne'⟩
    have hne : d ≠ n / d := fun heq ↦ by
      have hsq : n = d ^ 2 := by rw [← hmul, ← heq, sq]
      rw [← heq, hsq] at hσ
      have hodd := odd_sigma_one_sq hd_pos
      rw [odd_iff, hσ] at hodd
      omega
    exact ⟨d, n / d, ⟨hpos, hd, hdiv_mem, hne, hσ⟩, hmul⟩

/-- Subtraction form of the complementary-divisor characterization: `n` is strongly
`2`-near-perfect if and only if `0 < n` and some divisor `d ∈ n.divisors` satisfies
`σ 1 n - d - n / d = 2 * n`. -/
theorem isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq {n : ℕ} :
    IsStronglyTwoNearPerfect n ↔
      0 < n ∧ ∃ d ∈ n.divisors, σ 1 n - d - n / d = 2 * n := by
  rw [isStronglyTwoNearPerfect_iff_exists_divisor_add_eq]
  exact and_congr_right fun hpos ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ by omega

/-- Computable decidability of `IsStronglyTwoNearPerfect` via search over `n.divisors`. -/
instance instDecidableIsStronglyTwoNearPerfect (n : ℕ) :
    Decidable (IsStronglyTwoNearPerfect n) :=
  decidable_of_iff' _ isStronglyTwoNearPerfect_iff_exists_divisor_add_eq

private lemma sdiff_pair_isStronglyPseudoperfectWith {d₁ d₂ n : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) :
    IsStronglyPseudoperfectWith (n.divisors \ {d₁, d₂}) n ∧
      IsKNearPerfectWith 2 {d₁, d₂} n := by
  have hk : IsKNearPerfectWith 2 {d₁, d₂} n :=
    isTwoNearPerfectWith_iff_isKNearPerfectWith.mp h.isTwoNearPerfectWith
  refine ⟨⟨h.pos, sdiff_subset, fun d hd ↦ ?_, ?_⟩, hk⟩
  · have hd_pos : 0 < d := pos_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (dvd_of_mem_divisors hd)
    have hdiv_mem : n / d ∈ n.divisors :=
      mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_of_mem_divisors hd), h.pos.ne'⟩
    have hdiv_pos : 0 < n / d := pos_of_mem_divisors hdiv_mem
    have hinv : n / (n / d) = d := by
      have hmul' : (n / d) * d = n := mul_comm d (n / d) ▸ hmul
      calc n / (n / d) = ((n / d) * d) / (n / d) := by rw [hmul']
        _ = d := Nat.mul_div_right d hdiv_pos
    have hd₁_pos : 0 < d₁ := pos_of_mem_divisors h.left_mem_divisors
    have hd₂_pos : 0 < d₂ := pos_of_mem_divisors h.right_mem_divisors
    have hpair_closed : ∀ x, x ∈ ({d₁, d₂} : Finset ℕ) → n / x ∈ ({d₁, d₂} : Finset ℕ) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx2
      · rw [← h.mul_eq, Nat.mul_div_right d₂ hd₁_pos]; simp
      · rw [mem_singleton.mp hx2, ← h.mul_eq, mul_comm, Nat.mul_div_right d₁ hd₂_pos]; simp
    simp only [mem_sdiff, hd, hdiv_mem, true_and]
    exact ⟨fun hnot hx ↦ hnot (hinv ▸ hpair_closed (n / d) hx),
      fun hnot hx ↦ hnot (hpair_closed d hx)⟩
  · have hsum := Finset.sum_sdiff (f := fun x ↦ x) hk.subset_divisors
    rw [← ArithmeticFunction.sigma_one_apply, hk.sigma_one_eq] at hsum
    omega

/-- Simultaneous-subset characterization: `n` is strongly `2`-near-perfect if and only if some
`S ⊆ n.divisors` simultaneously witnesses `IsStronglyPseudoperfectWith S n` and has complement
`n.divisors \ S` witnessing `IsKNearPerfectWith 2 (n.divisors \ S) n`. -/
theorem isStronglyTwoNearPerfect_iff_exists_simultaneous_subset {n : ℕ} :
    IsStronglyTwoNearPerfect n ↔
      ∃ S : Finset ℕ, IsStronglyPseudoperfectWith S n ∧
        IsKNearPerfectWith 2 (n.divisors \ S) n := by
  refine ⟨fun ⟨d₁, d₂, h⟩ ↦ ?_, fun ⟨S, hSP, hNP⟩ ↦ ?_⟩
  · obtain ⟨hSP, hNP⟩ := sdiff_pair_isStronglyPseudoperfectWith h
    refine ⟨n.divisors \ {d₁, d₂}, hSP, ?_⟩
    rwa [Finset.sdiff_sdiff_eq_self hNP.subset_divisors]
  · obtain ⟨d₁, d₂, hne, hT⟩ := card_eq_two.mp hNP.card_eq
    have h2NP : IsTwoNearPerfectWith d₁ d₂ n :=
      isTwoNearPerfectWith_iff_isKNearPerfectWith.mpr (hT ▸ hNP)
    have hclosed : ∀ d, d ∈ ({d₁, d₂} : Finset ℕ) → n / d ∈ ({d₁, d₂} : Finset ℕ) := by
      intro d hd
      have hd_sdiff : d ∈ n.divisors \ S := hT ▸ hd
      obtain ⟨hd_div, hd_notS⟩ := mem_sdiff.mp hd_sdiff
      have hdiv_div : n / d ∈ n.divisors :=
        mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dvd_of_mem_divisors hd_div), hSP.pos.ne'⟩
      have hdiv_notS : n / d ∉ S := fun hm ↦ hd_notS ((hSP.mem_iff_div_mem hd_div).mpr hm)
      exact hT ▸ mem_sdiff.mpr ⟨hdiv_div, hdiv_notS⟩
    have hd₁_mul : d₁ * (n / d₁) = n :=
      Nat.mul_div_cancel' (dvd_of_mem_divisors h2NP.left_mem_divisors)
    have hd₂_mul : d₂ * (n / d₂) = n :=
      Nat.mul_div_cancel' (dvd_of_mem_divisors h2NP.right_mem_divisors)
    have hd₁_div : n / d₁ = d₁ ∨ n / d₁ = d₂ := by simpa using hclosed d₁ (by simp)
    have hd₂_div : n / d₂ = d₁ ∨ n / d₂ = d₂ := by simpa using hclosed d₂ (by simp)
    rcases hd₁_div with h11 | h12
    · exfalso
      rw [h11] at hd₁_mul
      rcases hd₂_div with h21 | h22
      · rw [h21] at hd₂_mul
        have hd₁_pos : 0 < d₁ := pos_of_mem_divisors h2NP.left_mem_divisors
        have : d₂ * d₁ = d₁ * d₁ := hd₂_mul.trans hd₁_mul.symm
        exact hne (Nat.eq_of_mul_eq_mul_right hd₁_pos this).symm
      · rw [h22] at hd₂_mul
        have hsq : d₁ * d₁ = d₂ * d₂ := hd₁_mul.trans hd₂_mul.symm
        exact hne (by nlinarith)
    · exact ⟨d₁, d₂, h2NP, by rwa [h12] at hd₁_mul⟩

/-- Every strongly `2`-near-perfect number is both strongly pseudoperfect and `2`-near-perfect. -/
theorem IsStronglyTwoNearPerfect.isStronglyPseudoperfect_and_isTwoNearPerfect {n : ℕ}
    (h : IsStronglyTwoNearPerfect n) :
    IsStronglyPseudoperfect n ∧ IsTwoNearPerfect n := by
  obtain ⟨d₁, d₂, hw⟩ := h
  exact ⟨⟨_, (sdiff_pair_isStronglyPseudoperfectWith hw).1⟩, ⟨d₁, d₂, hw.isTwoNearPerfectWith⟩⟩

end PredicatesAndEquivalences

/-! ### Uncoupled-Conjunction Counterexamples ($n = 36$ and $n = 84$) -/

section Counterexamples

/-- `36` is strongly pseudoperfect with witness `{1, 2, 3, 12, 18, 36}` (sum `72 = 2 * 36`). -/
theorem isStronglyPseudoperfectWith_thirty_six :
    IsStronglyPseudoperfectWith {1, 2, 3, 12, 18, 36} 36 := by decide
/-- `36` is strongly pseudoperfect. -/
theorem isStronglyPseudoperfect_thirty_six : IsStronglyPseudoperfect 36 :=
  ⟨{1, 2, 3, 12, 18, 36}, isStronglyPseudoperfectWith_thirty_six⟩
/-- `36` is `2`-near-perfect with omitted divisors `1` and `18` (`σ 1 36 = 91 = 72 + 1 + 18`). -/
theorem isTwoNearPerfectWith_one_eighteen_thirty_six_strong_ce :
    IsTwoNearPerfectWith 1 18 36 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide
/-- `36` is `2`-near-perfect. -/
theorem isTwoNearPerfect_thirty_six : IsTwoNearPerfect 36 :=
  ⟨1, 18, isTwoNearPerfectWith_one_eighteen_thirty_six_strong_ce⟩
/-- `36` is not strongly `2`-near-perfect (`19^2 - 4 * 36 = 217` is not a square). -/
theorem not_isStronglyTwoNearPerfect_thirty_six : ¬ IsStronglyTwoNearPerfect 36 := by
  rw [isStronglyTwoNearPerfect_iff_exists_divisor_add_eq, ArithmeticFunction.sigma_one_apply]
  decide

/-- Non-square witness: `84` is strongly pseudoperfect with witness
`{1, 2, 6, 7, 12, 14, 42, 84}` (sum `168 = 2 * 84`). -/
theorem isStronglyPseudoperfectWith_eighty_four :
    IsStronglyPseudoperfectWith {1, 2, 6, 7, 12, 14, 42, 84} 84 := by decide
/-- `84` is strongly pseudoperfect. -/
theorem isStronglyPseudoperfect_eighty_four : IsStronglyPseudoperfect 84 :=
  ⟨{1, 2, 6, 7, 12, 14, 42, 84}, isStronglyPseudoperfectWith_eighty_four⟩
/-- `84` is `2`-near-perfect with omitted divisors `14` and `42`
(`σ 1 84 = 224 = 168 + 14 + 42`). -/
theorem isTwoNearPerfectWith_fourteen_forty_two_eighty_four :
    IsTwoNearPerfectWith 14 42 84 := by
  rw [isTwoNearPerfectWith_iff, ArithmeticFunction.sigma_one_apply]; decide
/-- `84` is `2`-near-perfect. -/
theorem isTwoNearPerfect_eighty_four : IsTwoNearPerfect 84 :=
  ⟨14, 42, isTwoNearPerfectWith_fourteen_forty_two_eighty_four⟩
/-- `84` is not strongly `2`-near-perfect. -/
theorem not_isStronglyTwoNearPerfect_eighty_four : ¬ IsStronglyTwoNearPerfect 84 := by
  rw [isStronglyTwoNearPerfect_iff_exists_divisor_add_eq, ArithmeticFunction.sigma_one_apply]
  decide

/-- There exist natural numbers (such as `36` and the non-square `84`) that are both strongly
pseudoperfect and `2`-near-perfect yet have no divisor `d` satisfying
`σ 1 n - d - n / d = 2 * n`. -/
theorem exists_isStronglyPseudoperfect_and_isTwoNearPerfect_not_exists_divisor_sub_eq :
    ∃ n : ℕ, IsStronglyPseudoperfect n ∧ IsTwoNearPerfect n ∧
      ¬ ∃ d ∈ n.divisors, σ 1 n - d - n / d = 2 * n :=
  ⟨84, isStronglyPseudoperfect_eighty_four, isTwoNearPerfect_eighty_four, fun hex ↦
    not_isStronglyTwoNearPerfect_eighty_four
      (isStronglyTwoNearPerfect_iff_exists_divisor_sub_eq.mpr ⟨by decide, hex⟩)⟩

/-- Direct refutation of the Section 4 prose equivalence: it is false that every natural number
`n` satisfies `(IsStronglyPseudoperfect n ∧ IsTwoNearPerfect n) ↔
∃ d ∈ n.divisors, σ 1 n - d - n / d = 2 * n`. -/
theorem not_forall_isStronglyPseudoperfect_and_isTwoNearPerfect_iff_exists_divisor_sub_eq :
    ¬ ∀ n : ℕ, (IsStronglyPseudoperfect n ∧ IsTwoNearPerfect n ↔
      ∃ d ∈ n.divisors, σ 1 n - d - n / d = 2 * n) := by
  intro hall
  obtain ⟨n, hSP, hNP, hnot⟩ :=
    exists_isStronglyPseudoperfect_and_isTwoNearPerfect_not_exists_divisor_sub_eq
  exact hnot ((hall n).mp ⟨hSP, hNP⟩)

end Counterexamples

/-! ### All Seven Strongly $2$-Near-Perfect Numbers Below $10^6$ -/

section SevenWitnessesBelowMillion

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm] at h
  exact h

private lemma sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) hp
  rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one] at h
  omega

private lemma isStronglyTwoNearPerfectWith_of_sigma_eq {d₁ d₂ n : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) (hmul : d₁ * d₂ = n)
    (hσ : σ 1 n = 2 * n + d₁ + d₂) :
    IsStronglyTwoNearPerfectWith d₁ d₂ n := by
  subst hmul
  have hn_pos : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  rw [isStronglyTwoNearPerfectWith_iff, isTwoNearPerfectWith_iff]
  exact ⟨⟨hn_pos, mem_divisors.mpr ⟨⟨d₂, rfl⟩, hn_pos.ne'⟩,
    mem_divisors.mpr ⟨⟨d₁, mul_comm d₁ d₂⟩, hn_pos.ne'⟩, hne, hσ⟩, rfl⟩

private lemma sigma_one_two_pow_mul_two_primes (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : ¬ (2 ∣ p * q)) (hpq : ¬ (p ∣ q)) :
    σ 1 (2 ^ k * (p * q)) = (2 ^ (k + 1) - 1) * ((p + 1) * (q + 1)) := by
  have hcop2 : (2 ^ k).Coprime (p * q) := (prime_two.coprime_iff_not_dvd.mpr hp2).pow_left k
  have hcop_pq : p.Coprime q := hp.coprime_iff_not_dvd.mpr hpq
  rw [hcop2.sigma_one_mul, sigma_one_two_pow_eq, hcop_pq.sigma_one_mul, sigma_one_prime_eq hp,
    sigma_one_prime_eq hq]

/-- `156 = 2 ^ 2 * 3 * 13` is strongly `2`-near-perfect with omitted divisors `2` and `78`
(`σ 1 156 = 392`). -/
theorem isStronglyTwoNearPerfectWith_156 : IsStronglyTwoNearPerfectWith 2 78 156 := by
  refine isStronglyTwoNearPerfectWith_of_sigma_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have h := sigma_one_two_pow_mul_two_primes 2 (p := 3) (q := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- `156` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_156 : IsStronglyTwoNearPerfect 156 :=
  ⟨2, 78, isStronglyTwoNearPerfectWith_156⟩

/-- `352 = 2 ^ 5 * 11` is strongly `2`-near-perfect with omitted divisors `8` and `44`
(`σ 1 352 = 756`). -/
theorem isStronglyTwoNearPerfectWith_352 : IsStronglyTwoNearPerfectWith 8 44 352 :=
  ⟨isTwoNearPerfectWith_eight_forty_four_three_hundred_fifty_two, by norm_num⟩

/-- `352` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_352 : IsStronglyTwoNearPerfect 352 :=
  ⟨8, 44, isStronglyTwoNearPerfectWith_352⟩

/-- `6832 = 2 ^ 4 * 7 * 61` is strongly `2`-near-perfect with omitted divisors `4` and `1708`
(`σ 1 6832 = 15376`). -/
theorem isStronglyTwoNearPerfectWith_6832 : IsStronglyTwoNearPerfectWith 4 1708 6832 := by
  refine isStronglyTwoNearPerfectWith_of_sigma_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have h := sigma_one_two_pow_mul_two_primes 4 (p := 7) (q := 61)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- `6832` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_6832 : IsStronglyTwoNearPerfect 6832 :=
  ⟨4, 1708, isStronglyTwoNearPerfectWith_6832⟩

/-- `60976 = 2 ^ 4 * 37 * 103` is strongly `2`-near-perfect with omitted divisors `148` and `412`
(`σ 1 60976 = 122512`). -/
theorem isStronglyTwoNearPerfectWith_60976 : IsStronglyTwoNearPerfectWith 148 412 60976 := by
  refine isStronglyTwoNearPerfectWith_of_sigma_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have h := sigma_one_two_pow_mul_two_primes 4 (p := 37) (q := 103)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

/-- `60976` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_60976 : IsStronglyTwoNearPerfect 60976 :=
  ⟨148, 412, isStronglyTwoNearPerfectWith_60976⟩

/-- `91648 = 2 ^ 9 * 179` is strongly `2`-near-perfect with omitted divisors `128` and `716`
(`σ 1 91648 = 184140`). -/
theorem isStronglyTwoNearPerfectWith_91648 : IsStronglyTwoNearPerfectWith 128 716 91648 := by
  refine ⟨?_, by norm_num⟩
  simpa using isTwoNearPerfectWith_two_pow_mul_prime_of_case_three_div
    (k := 9) (p := 179) (a := 7) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `91648` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_91648 : IsStronglyTwoNearPerfect 91648 :=
  ⟨128, 716, isStronglyTwoNearPerfectWith_91648⟩

/-- `152812 = 2 ^ 2 * 11 * 23 * 151` is strongly `2`-near-perfect with omitted divisors `302` and
`506` (`σ 1 152812 = 306432`). -/
theorem isStronglyTwoNearPerfectWith_152812 : IsStronglyTwoNearPerfectWith 302 506 152812 := by
  refine isStronglyTwoNearPerfectWith_of_sigma_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have hp11 : Nat.Prime 11 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp151 : Nat.Prime 151 := by norm_num
  have h1 : σ 1 (2 ^ 2 * (11 * (23 * 151))) = σ 1 (2 ^ 2) * (σ 1 11 * (σ 1 23 * σ 1 151)) := by
    rw [((prime_two.coprime_iff_not_dvd.mpr (by norm_num)).pow_left 2).sigma_one_mul,
      (hp11.coprime_iff_not_dvd.mpr (by norm_num)).sigma_one_mul,
      (hp23.coprime_iff_not_dvd.mpr (by norm_num)).sigma_one_mul]
  rw [sigma_one_two_pow_eq, sigma_one_prime_eq hp11, sigma_one_prime_eq hp23,
    sigma_one_prime_eq hp151] at h1
  norm_num at h1 ⊢; exact h1
/-- `152812` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_152812 : IsStronglyTwoNearPerfect 152812 :=
  ⟨302, 506, isStronglyTwoNearPerfectWith_152812⟩

/-- Odd witness: `260865 = 3 ^ 2 * 5 * 11 * 17 * 31` is strongly `2`-near-perfect with omitted
divisors `15` and `17391` (`σ 1 260865 = 539136`). -/
theorem isStronglyTwoNearPerfectWith_260865 : IsStronglyTwoNearPerfectWith 15 17391 260865 := by
  refine isStronglyTwoNearPerfectWith_of_sigma_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have ⟨hp3, hp5, hp11, hp17, hp31⟩ :
      Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 11 ∧ Nat.Prime 17 ∧ Nat.Prime 31 := by norm_num
  have h1 : σ 1 (3 ^ 2 * (5 * (11 * (17 * 31)))) =
      σ 1 (3 ^ 2) * (σ 1 5 * (σ 1 11 * (σ 1 17 * σ 1 31))) := by
    rw [((hp3.coprime_iff_not_dvd.mpr (by norm_num)).pow_left 2).sigma_one_mul,
      (hp5.coprime_iff_not_dvd.mpr (by norm_num)).sigma_one_mul,
      (hp11.coprime_iff_not_dvd.mpr (by norm_num)).sigma_one_mul,
      (hp17.coprime_iff_not_dvd.mpr (by norm_num)).sigma_one_mul]
  rw [sigma_one_prime_sq_eq hp3, sigma_one_prime_eq hp5, sigma_one_prime_eq hp11,
    sigma_one_prime_eq hp17, sigma_one_prime_eq hp31] at h1
  norm_num at h1 ⊢; exact h1
/-- `260865` is strongly `2`-near-perfect. -/
theorem isStronglyTwoNearPerfect_260865 : IsStronglyTwoNearPerfect 260865 :=
  ⟨15, 17391, isStronglyTwoNearPerfectWith_260865⟩
/-- There exists an odd strongly `2`-near-perfect number (`n = 260865`). -/
theorem exists_odd_isStronglyTwoNearPerfect : ∃ n : ℕ, Odd n ∧ IsStronglyTwoNearPerfect n :=
  ⟨260865, ⟨130432, by norm_num⟩, isStronglyTwoNearPerfect_260865⟩

end SevenWitnessesBelowMillion

/-! ### Family 3 Reduction, $(2^b + 1) \mid (3 \cdot 2^a + 1)$, and $2^k p$ Classification -/

section PowerOfTwoMulPrime

private lemma mul_eq_of_pair_eq {d₁ d₂ u v : ℕ} (h : ({d₁, d₂} : Finset ℕ) = {u, v}) :
    d₁ * d₂ = u * v := by
  rcases pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact mul_comm d₁ d₂

/-- Every strongly `2`-near-perfect number `n = 2 ^ k * p` for an odd prime `p` belongs to the
third divisor family, satisfying `p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ (k - a))` for some
`1 ≤ a < k`. -/
theorem isStronglyTwoNearPerfect_two_pow_mul_odd_prime_family_three {n k p : ℕ}
    (h : IsStronglyTwoNearPerfect n) (hn : n = 2 ^ k * p) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧
      p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1) ∧
      (1 + 2 ^ (k - a)) ∣ (2 ^ (k + 1) - 2 ^ a - 1) ∧
      p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ (k - a)) ∧
      (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ (k - a)) := by
  subst hn
  obtain ⟨d₁, d₂, hw⟩ := h
  have hk1 : 1 ≤ k :=
    IsTwoNearPerfectWith.one_le_exp_of_two_pow_mul_prime hp hw.isTwoNearPerfectWith
  rcases IsTwoNearPerfectWith.two_pow_mul_prime_cases hp hw.isTwoNearPerfectWith with
    ⟨_, hpair⟩ | ⟨a, b, _, _, _, _, _, hpair⟩ |
      ⟨a, b, ha, _, hb, _, hmul_eq, hdvd, hp_div, hpair⟩ |
      ⟨a, b, _, _, _, _, _, _, hpair⟩
  · exfalso
    have hprod : 2 ^ 0 * p ^ 1 = 2 ^ k * p ^ 1 := by
      simpa using (mul_eq_of_pair_eq hpair).symm.trans hw.mul_eq
    have hk0 := ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp hprod).1
    omega
  · exfalso
    have hprod : 2 ^ (a + b) * p ^ 0 = 2 ^ k * p ^ 1 := by
      calc 2 ^ (a + b) * p ^ 0 = 2 ^ a * 2 ^ b := by rw [pow_add, pow_zero, mul_one]
        _ = d₁ * d₂ := (mul_eq_of_pair_eq hpair).symm
        _ = 2 ^ k * p ^ 1 := by rw [pow_one, hw.mul_eq]
    exact absurd ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp hprod).2 (by decide)
  · have hprod : 2 ^ (a + b) * p ^ 1 = 2 ^ k * p ^ 1 := by
      calc 2 ^ (a + b) * p ^ 1 = 2 ^ a * (2 ^ b * p) := by rw [pow_add, pow_one]; ring
        _ = d₁ * d₂ := (mul_eq_of_pair_eq hpair).symm
        _ = 2 ^ k * p ^ 1 := by rw [pow_one, hw.mul_eq]
    have habk : a + b = k := ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp hprod).1
    have hb_eq : b = k - a := by omega
    subst hb_eq
    have h2NP : IsTwoNearPerfectWith (2 ^ a) (2 ^ (k - a) * p) (2 ^ k * p) := by
      rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw.isTwoNearPerfectWith
      · exact hw.isTwoNearPerfectWith.symm
    exact ⟨a, ha, by omega, hmul_eq, hdvd, hp_div,
      IsTwoNearPerfectWith.two_pow_mul_prime_case_three_eq_rat hp h2NP⟩
  · exfalso
    have hprod : 2 ^ (a + b) * p ^ 2 = 2 ^ k * p ^ 1 := by
      calc 2 ^ (a + b) * p ^ 2 = (2 ^ a * p) * (2 ^ b * p) := by rw [pow_add]; ring
        _ = d₁ * d₂ := (mul_eq_of_pair_eq hpair).symm
        _ = 2 ^ k * p ^ 1 := by rw [pow_one, hw.mul_eq]
    exact absurd ((two_pow_mul_odd_prime_pow_inj_iff hp hp2).mp hprod).2 (by decide)

/-- Generalized Family 3 reduction for `IsStronglyTwoNearPerfect (2 ^ k * p)` for any prime `p`
(deriving `p ≠ 2` automatically). -/
theorem IsStronglyTwoNearPerfect.two_pow_mul_prime_family_three {k p : ℕ} (hp : p.Prime)
    (h : IsStronglyTwoNearPerfect (2 ^ k * p)) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧
      p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1) ∧
      (1 + 2 ^ (k - a)) ∣ (2 ^ (k + 1) - 2 ^ a - 1) ∧
      p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ (k - a)) ∧
      (p : ℚ) = ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ (k - a)) := by
  obtain ⟨d₁, d₂, hw⟩ := h
  exact isStronglyTwoNearPerfect_two_pow_mul_odd_prime_family_three ⟨d₁, d₂, hw⟩ rfl hp
    (IsTwoNearPerfectWith.ne_two_of_two_pow_mul hw.isTwoNearPerfectWith)

private lemma three_dvd_two_pow_odd_add_one (t : ℕ) : 3 ∣ 2 ^ (2 * t + 1) + 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2 ^ (2 * (t + 1) + 1) + 1 = 3 * 2 ^ (2 * t + 1) + (2 ^ (2 * t + 1) + 1) by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring]
    exact dvd_add ⟨2 ^ (2 * t + 1), rfl⟩ ih

private lemma three_mul_two_pow_add_one_mod_five (q r : ℕ) :
    (3 * 2 ^ (4 * q + r) + 1) % 5 = (3 * 2 ^ r + 1) % 5 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 3 * 2 ^ (4 * (q + 1) + r) + 1 =
        5 * (9 * 2 ^ (4 * q + r)) + (3 * 2 ^ (4 * q + r) + 1) by
      rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, pow_add]; ring]
    rw [Nat.mul_add_mod, ih]

private lemma two_pow_mul_sub_neg_one_pow_dvd (b q : ℕ) :
    ((2 : ℤ) ^ b + 1) ∣ ((2 : ℤ) ^ (b * q) - (-1 : ℤ) ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hid : (2 : ℤ) ^ (b * (q + 1)) - (-1 : ℤ) ^ (q + 1) =
        (2 : ℤ) ^ (b * q) * ((2 : ℤ) ^ b + 1) - ((2 : ℤ) ^ (b * q) - (-1 : ℤ) ^ q) := by
      rw [mul_add_one, _root_.pow_add, _root_.pow_succ]
      ring
    rw [hid]
    exact _root_.dvd_sub (dvd_mul_left _ _) ih

/-- Over all natural numbers `a, b : ℕ`, `(2 ^ b + 1) ∣ (3 * 2 ^ a + 1)` holds if and only if
`(a = 0 ∧ b = 0)` or `(b = 2 ∧ a % 4 = 3)`. -/
theorem two_pow_add_one_dvd_three_mul_two_pow_add_one_iff {a b : ℕ} :
    (2 ^ b + 1) ∣ (3 * 2 ^ a + 1) ↔ (a = 0 ∧ b = 0) ∨ (b = 2 ∧ a % 4 = 3) := by
  refine ⟨fun hdvd ↦ ?_, fun h ↦ ?_⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a = 0 := by
        by_contra ha
        obtain ⟨u, hu⟩ : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
        obtain ⟨v, hv⟩ : 2 ∣ 3 * 2 ^ a + 1 := hdvd
        omega
      exact Or.inl ⟨ha0, rfl⟩
    · rcases Nat.even_or_odd b with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · by_cases ht1 : t = 1
        · subst ht1
          have hmod5 : (3 * 2 ^ a + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
          rw [hdiv, three_mul_two_pow_add_one_mod_five] at hmod5
          set r := a % 4
          have hr4 : r < 4 := Nat.mod_lt a (by decide)
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with hr | hr | hr | hr
          · rw [hr] at hmod5; norm_num at hmod5
          · rw [hr] at hmod5; norm_num at hmod5
          · rw [hr] at hmod5; norm_num at hmod5
          · exact Or.inr ⟨rfl, hr⟩
        · exfalso
          obtain ⟨b', hb'_eq⟩ : ∃ b', t + t = b' := ⟨t + t, rfl⟩
          rw [hb'_eq] at hdvd hb0
          have hb4 : 4 ≤ b' := by omega
          set q := a / b'
          set r := a % b'
          have hrb : r < b' := Nat.mod_lt a (by omega)
          have ha_eq : a = b' * q + r := (Nat.div_add_mod a b').symm
          have hdvd_z : ((2 : ℤ) ^ b' + 1) ∣ (3 * (2 : ℤ) ^ a + 1) := by
            exact_mod_cast hdvd
          have hpow_a : (2 : ℤ) ^ a = (2 : ℤ) ^ (b' * q) * (2 : ℤ) ^ r := by
            rw [ha_eq, _root_.pow_add]
          have hdiff : ((2 : ℤ) ^ b' + 1) ∣
              ((3 * (2 : ℤ) ^ a + 1) - (3 * (-1 : ℤ) ^ q * (2 : ℤ) ^ r + 1)) := by
            rw [hpow_a, show 3 * ((2 : ℤ) ^ (b' * q) * (2 : ℤ) ^ r) + 1 -
                (3 * (-1 : ℤ) ^ q * (2 : ℤ) ^ r + 1) =
                3 * (2 : ℤ) ^ r * ((2 : ℤ) ^ (b' * q) - (-1 : ℤ) ^ q) by ring]
            exact dvd_mul_of_dvd_right (two_pow_mul_sub_neg_one_pow_dvd b' q) _
          have hred : ((2 : ℤ) ^ b' + 1) ∣ (3 * (-1 : ℤ) ^ q * (2 : ℤ) ^ r + 1) := by
            have := _root_.dvd_sub hdvd_z hdiff
            rwa [sub_sub_cancel] at this
          have hb2_pos : 1 ≤ 2 ^ (b' - 2) := one_le_pow₀ (by decide)
          have hpow_b : 2 ^ b' = 4 * 2 ^ (b' - 2) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 2 ≤ b' by omega), pow_add]
            ring
          have hpow_b1 : 2 ^ b' = 2 * 2 ^ (b' - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ b' by omega), pow_succ']
          rcases Nat.even_or_odd q with ⟨s, hs⟩ | ⟨s, hs⟩
          · have hq1 : (-1 : ℤ) ^ q = 1 := by
              rw [hs, ← two_mul, _root_.pow_mul]; norm_num
            rw [hq1, mul_one] at hred
            have hred_nat : (2 ^ b' + 1) ∣ (3 * 2 ^ r + 1) := by exact_mod_cast hred
            have hle : 2 ^ b' + 1 ≤ 3 * 2 ^ r + 1 := Nat.le_of_dvd (by positivity) hred_nat
            have hrb1 : r = b' - 1 := by
              by_contra hne
              have hr_le : 2 ^ r ≤ 2 ^ (b' - 2) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [hrb1, show 3 * 2 ^ (b' - 1) + 1 = (2 ^ b' + 1) + 2 ^ (b' - 1) by omega] at hred_nat
            have hdvd_rem : (2 ^ b' + 1) ∣ 2 ^ (b' - 1) :=
              (Nat.dvd_add_right (dvd_refl _)).mp hred_nat
            have := Nat.le_of_dvd (pow_pos (by decide) _) hdvd_rem
            omega
          · have hq1 : (-1 : ℤ) ^ q = -1 := by
              rw [hs, _root_.pow_add, _root_.pow_mul]; norm_num
            rw [hq1] at hred
            have hred' : ((2 : ℤ) ^ b' + 1) ∣ (3 * (2 : ℤ) ^ r - 1) := by
              rw [show 3 * (-1 : ℤ) * (2 : ℤ) ^ r + 1 = -(3 * (2 : ℤ) ^ r - 1) by ring] at hred
              exact dvd_neg.mp hred
            have hr_pos : 1 ≤ 2 ^ r := one_le_pow₀ (by decide)
            have hred_nat : (2 ^ b' + 1) ∣ (3 * 2 ^ r - 1) := by
              have hcast : ((2 ^ b' + 1 : ℕ) : ℤ) ∣ ((3 * 2 ^ r - 1 : ℕ) : ℤ) := by
                zify [show 1 ≤ 3 * 2 ^ r by omega]; exact hred'
              exact Int.ofNat_dvd.mp hcast
            have hle : 2 ^ b' + 1 ≤ 3 * 2 ^ r - 1 := Nat.le_of_dvd (by omega) hred_nat
            have hrb1 : r = b' - 1 := by
              by_contra hne
              have hr_le : 2 ^ r ≤ 2 ^ (b' - 2) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have h8 : 8 ≤ 2 ^ (b' - 1) :=
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (b' - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [hrb1, show 3 * 2 ^ (b' - 1) - 1 = (2 ^ b' + 1) + (2 ^ (b' - 1) - 2) by omega]
              at hred_nat
            have hdvd_rem : (2 ^ b' + 1) ∣ (2 ^ (b' - 1) - 2) :=
              (Nat.dvd_add_right (dvd_refl _)).mp hred_nat
            have := Nat.le_of_dvd (by omega) hdvd_rem
            omega
      · exfalso
        have h3 : 3 ∣ 3 * 2 ^ a + 1 := dvd_trans (three_dvd_two_pow_odd_add_one t) hdvd
        have h3_one : 3 ∣ 1 := (Nat.dvd_add_right ⟨2 ^ a, rfl⟩).mp h3
        omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hmod⟩
    · decide
    · refine Nat.dvd_of_mod_eq_zero ?_
      have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
      rw [show 2 ^ 2 + 1 = 5 by norm_num, hdiv, three_mul_two_pow_add_one_mod_five, hmod]
      norm_num

/-- Positive-exponent form: if `1 ≤ b` and `(2 ^ b + 1) ∣ (3 * 2 ^ a + 1)`, then `b = 2`. -/
theorem eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one {a b : ℕ} (hb : 1 ≤ b)
    (h : (2 ^ b + 1) ∣ (3 * 2 ^ a + 1)) : b = 2 := by
  rcases two_pow_add_one_dvd_three_mul_two_pow_add_one_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · omega
  · rfl

/-- Left-positive-exponent form: if `1 ≤ a` and `(2 ^ b + 1) ∣ (3 * 2 ^ a + 1)`, then `b = 2`. -/
theorem eq_two_of_two_pow_add_one_dvd_three_mul_two_pow_add_one_of_pos_left {a b : ℕ} (ha : 1 ≤ a)
    (h : (2 ^ b + 1) ∣ (3 * 2 ^ a + 1)) : b = 2 := by
  rcases two_pow_add_one_dvd_three_mul_two_pow_add_one_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · rfl

/-- Boundary witness over `ℕ = ℤ_{≥ 0}`: `(a, b) = (0, 0)` satisfies `(2 ^ 0 + 1) ∣ (3 * 2 ^ 0 + 1)`
with `b ≠ 2`, explaining why Lemma 17 requires positive exponents (`1 ≤ a` or `1 ≤ b`). -/
theorem two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two :
    (2 ^ 0 + 1) ∣ (3 * 2 ^ 0 + 1) ∧ (0 : ℕ) ≠ 2 := by
  decide

/-- Over unconstrained `ℕ`, `∀ a b, (2 ^ b + 1) ∣ (3 * 2 ^ a + 1) → b = 2` is false, witnessed by
`(a, b) = (0, 0)`. -/
theorem not_forall_two_pow_add_one_dvd_three_mul_two_pow_add_one_eq_two :
    ¬ ∀ a b : ℕ, (2 ^ b + 1) ∣ (3 * 2 ^ a + 1) → b = 2 := by
  intro hall
  exact two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two.2
    (hall 0 0 two_pow_zero_add_one_dvd_three_mul_two_pow_zero_add_one_ne_two.1)

/-- Counterexample showing `(2 ^ b + 1) ∣ (3 * 2 ^ a + 1) → b = 2` cannot be strengthened to
shared prime divisors: the prime `29 ≠ 5` divides both `2 ^ 14 + 1` (`14` even) and
`3 * 2 ^ 9 + 1`. -/
theorem twenty_nine_dvd_two_pow_fourteen_add_one_and_three_mul_two_pow_nine_add_one :
    Nat.Prime 29 ∧ Even 14 ∧ 29 ∣ 2 ^ 14 + 1 ∧ 29 ∣ 3 * 2 ^ 9 + 1 ∧ 29 ≠ 5 := by
  refine ⟨by decide, ⟨7, rfl⟩, ?_, ?_, by decide⟩ <;> norm_num

/-- Algebraic core for the third strong family: whenever `a ≤ k`, `1 ≤ p`, and
`p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)`, one has `k = a + 2` and `a ≡ 3 [MOD 4]`. -/
theorem eq_add_two_and_mod_four_of_mul_one_add_two_pow_eq {a k p : ℕ} (hak : a ≤ k)
    (hp_pos : 1 ≤ p) (heq : p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)) :
    k = a + 2 ∧ a ≡ 3 [MOD 4] := by
  set b := k - a
  have hk_eq : k = a + b := by omega
  have hid : (2 ^ b + 1) * p + (3 * 2 ^ a + 1) = (2 ^ b + 1) * 2 ^ (a + 1) := by
    have hpow : 2 ^ (k + 1) = 2 ^ (a + 1) * 2 ^ b := by
      rw [hk_eq, show a + b + 1 = (a + 1) + b by omega, pow_add]
    calc (2 ^ b + 1) * p + (3 * 2 ^ a + 1)
        = (p * (1 + 2 ^ b) + 2 ^ a + 1) + 2 * 2 ^ a := by ring
      _ = 2 ^ (a + 1) * 2 ^ b + 2 * 2 ^ a := by rw [heq, hpow]
      _ = (2 ^ b + 1) * 2 ^ (a + 1) := by rw [pow_succ']; ring
  have hdvd : (2 ^ b + 1) ∣ (3 * 2 ^ a + 1) := by
    refine (Nat.dvd_add_right ⟨p, rfl⟩).mp ?_
    rw [hid]
    exact ⟨2 ^ (a + 1), rfl⟩
  rcases two_pow_add_one_dvd_three_mul_two_pow_add_one_iff.mp hdvd with ⟨ha0, hb0⟩ | ⟨hb2, hmod⟩
  · exfalso
    rw [ha0, hb0] at hk_eq
    rw [ha0, hb0, hk_eq] at heq
    omega
  · exact ⟨by omega, hmod⟩

/-- Cleared-denominator form of the exponent bound `k < 2 * a`: whenever `a ≤ k`, `1 ≤ p`, and
`p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)`, one has `k < 2 * a`. -/
theorem lt_two_mul_of_mul_one_add_two_pow_eq {a k p : ℕ} (hak : a ≤ k) (hp_pos : 1 ≤ p)
    (heq : p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)) :
    k < 2 * a := by
  obtain ⟨hk, hmod⟩ := eq_add_two_and_mod_four_of_mul_one_add_two_pow_eq hak hp_pos heq
  change a % 4 = 3 at hmod
  omega

private lemma add_eq_of_rat_zpow_eq {a k p : ℕ} (hp_pos : 1 ≤ p)
    (hp_eq : (p : ℚ) =
      ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ ((k : ℤ) - (a : ℤ)))) :
    a ≤ k ∧ p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1) := by
  have hden_pos : (0 : ℚ) < 1 + (2 : ℚ) ^ ((k : ℤ) - (a : ℤ)) :=
    add_pos zero_lt_one (zpow_pos (by norm_num : (0 : ℚ) < 2) _)
  have hp_qpos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hnum_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1 := by
    have hmul : (p : ℚ) * (1 + (2 : ℚ) ^ ((k : ℤ) - (a : ℤ))) =
        (2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1 := (eq_div_iff hden_pos.ne').mp hp_eq
    nlinarith
  have hak : a ≤ k := by
    by_contra hlt
    have hpow : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ a :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hz : (k : ℤ) - (a : ℤ) = ((k - a : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast] at hp_eq
  rw [eq_div_iff (by positivity)] at hp_eq
  have hcast : ((p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 : ℕ) : ℚ) = ((2 ^ (k + 1) : ℕ) : ℚ) := by
    push_cast; linarith
  exact ⟨hak, Nat.cast_injective hcast⟩

/-- If `n = 2 ^ k * p` (`p` prime) is strongly `2`-near-perfect with
`p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ (k - a))` over `ℚ`, then `k < 2 * a`. -/
theorem lt_two_mul_of_isStronglyTwoNearPerfect_two_pow_mul_prime {n k p a : ℕ}
    (h : IsStronglyTwoNearPerfect n) (hn : n = 2 ^ k * p) (hp : p.Prime)
    (hp_eq : (p : ℚ) =
      ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ ((k : ℤ) - (a : ℤ)))) :
    k < 2 * a := by
  subst hn
  obtain ⟨d₁, d₂, hw⟩ := h
  have hp2 : p ≠ 2 := IsTwoNearPerfectWith.ne_two_of_two_pow_mul hw.isTwoNearPerfectWith
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨hak, heq⟩ := add_eq_of_rat_zpow_eq (by omega) hp_eq
  exact lt_two_mul_of_mul_one_add_two_pow_eq hak (by omega) heq

/-- Converse constructor (multiplicative form) for strongly `2`-near-perfect numbers of the form
`2 ^ (a + 2) * p`: whenever `p` is prime and `5 * p + 2 ^ a + 1 = 2 ^ (a + 3)`, the number
`2 ^ (a + 2) * p` is strongly `2`-near-perfect with omitted divisors `2 ^ a` and `4 * p`. -/
theorem isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_mul_eq {a p : ℕ} (hp : p.Prime)
    (heq : 5 * p + 2 ^ a + 1 = 2 ^ (a + 3)) :
    IsStronglyTwoNearPerfectWith (2 ^ a) (4 * p) (2 ^ (a + 2) * p) := by
  have heq' : p * (1 + 2 ^ ((a + 2) - a)) + 2 ^ a + 1 = 2 ^ ((a + 2) + 1) := by
    rw [Nat.add_sub_cancel_left]
    calc p * (1 + 2 ^ 2) + 2 ^ a + 1 = 5 * p + 2 ^ a + 1 := by ring
      _ = 2 ^ (a + 3) := heq
  obtain ⟨_, hmod⟩ := eq_add_two_and_mod_four_of_mul_one_add_two_pow_eq
    (Nat.le_add_right a 2) hp.pos heq'
  change a % 4 = 3 at hmod
  have h2NP : IsTwoNearPerfectWith (2 ^ a) (2 ^ 2 * p) (2 ^ (a + 2) * p) :=
    isTwoNearPerfectWith_two_pow_mul_prime_of_case_three hp (by omega) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel_left] at heq'; exact heq')
  refine ⟨by simpa [show (2 ^ 2 : ℕ) = 4 by norm_num] using h2NP, ?_⟩
  rw [pow_add]
  ring

/-- Converse constructor (exact quotient form) for strongly `2`-near-perfect numbers of the form
`2 ^ (a + 2) * p`: whenever `5 ∣ (2 ^ (a + 3) - 2 ^ a - 1)` and
`p = (2 ^ (a + 3) - 2 ^ a - 1) / 5` is prime, `2 ^ (a + 2) * p` is strongly `2`-near-perfect with
omitted divisors `2 ^ a` and `4 * p`. -/
theorem isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_div {a p : ℕ} (hp : p.Prime)
    (hdvd : 5 ∣ (2 ^ (a + 3) - 2 ^ a - 1)) (hp_eq : p = (2 ^ (a + 3) - 2 ^ a - 1) / 5) :
    IsStronglyTwoNearPerfectWith (2 ^ a) (4 * p) (2 ^ (a + 2) * p) := by
  have h5p : 5 * p = 2 ^ (a + 3) - 2 ^ a - 1 := by
    rw [hp_eq, mul_comm, Nat.div_mul_cancel hdvd]
  have hpow : 2 ^ (a + 3) = 8 * 2 ^ a := by rw [pow_add]; ring
  have h1 : 1 ≤ 2 ^ a := one_le_pow₀ (by decide)
  exact isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_mul_eq hp (by omega)

/-- Structural description of strongly `2`-near-perfect numbers `n = 2 ^ k * p` (`p` prime) under
the cleared-denominator equation `p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)` with `a ≤ k`. -/
theorem isStronglyTwoNearPerfectWith_two_pow_mul_prime_description_of_mul_eq {n d₁ d₂ k p a : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p) (hp : p.Prime)
    (hak : a ≤ k) (heq : p * (1 + 2 ^ (k - a)) + 2 ^ a + 1 = 2 ^ (k + 1)) :
    k = a + 2 ∧ ({d₁, d₂} : Finset ℕ) = {2 ^ a, 4 * p} ∧ 5 * p + 2 ^ a + 1 = 2 ^ (a + 3) ∧
      5 ∣ (2 ^ (a + 3) - 2 ^ a - 1) ∧ p = (2 ^ (a + 3) - 2 ^ a - 1) / 5 ∧
      (p : ℚ) = ((2 : ℚ) ^ (a + 3) - (2 : ℚ) ^ a - 1) / 5 ∧ a ≡ 3 [MOD 4] := by
  subst hn
  obtain ⟨hk_eq, hmod⟩ := eq_add_two_and_mod_four_of_mul_one_add_two_pow_eq hak hp.pos heq
  subst hk_eq; rw [Nat.add_sub_cancel_left] at heq
  have h5p_add : 5 * p + 2 ^ a + 1 = 2 ^ (a + 3) := by
    calc 5 * p + 2 ^ a + 1 = p * (1 + 2 ^ 2) + 2 ^ a + 1 := by ring
      _ = 2 ^ (a + 3) := heq
  have h5p_sub : 5 * p = 2 ^ (a + 3) - 2 ^ a - 1 := by omega
  have hcanon := isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_mul_eq hp h5p_add
  have hrat : (p : ℚ) = ((2 : ℚ) ^ (a + 3) - (2 : ℚ) ^ a - 1) / 5 := by
    have hq : ((5 * p + 2 ^ a + 1 : ℕ) : ℚ) = ((2 ^ (a + 3) : ℕ) : ℚ) :=
      congr_arg Nat.cast h5p_add
    push_cast at hq; linarith
  exact ⟨rfl, h.pair_eq hcanon, h5p_add, ⟨p, by rw [← h5p_sub]⟩,
    by rw [← h5p_sub, mul_comm, Nat.mul_div_cancel _ (by decide)], hrat, hmod⟩

/-- Structural description of strongly `2`-near-perfect numbers `n = 2 ^ k * p` (`p` prime) under
`p = (2 ^ (k + 1) - 2 ^ a - 1) / (1 + 2 ^ (k - a))` over `ℚ`: `k = a + 2`,
`{d₁, d₂} = {2 ^ a, 4 * p}`, `p = (2 ^ (a + 3) - 2 ^ a - 1) / 5`, and `a ≡ 3 [MOD 4]`. -/
theorem isStronglyTwoNearPerfectWith_two_pow_mul_prime_description {n d₁ d₂ k p a : ℕ}
    (h : IsStronglyTwoNearPerfectWith d₁ d₂ n) (hn : n = 2 ^ k * p) (hp : p.Prime)
    (hp_eq : (p : ℚ) =
      ((2 : ℚ) ^ (k + 1) - (2 : ℚ) ^ a - 1) / (1 + (2 : ℚ) ^ ((k : ℤ) - (a : ℤ)))) :
    k = a + 2 ∧ ({d₁, d₂} : Finset ℕ) = {2 ^ a, 4 * p} ∧ 5 * p + 2 ^ a + 1 = 2 ^ (a + 3) ∧
      5 ∣ (2 ^ (a + 3) - 2 ^ a - 1) ∧ p = (2 ^ (a + 3) - 2 ^ a - 1) / 5 ∧
      (p : ℚ) = ((2 : ℚ) ^ (a + 3) - (2 : ℚ) ^ a - 1) / 5 ∧ a ≡ 3 [MOD 4] := by
  obtain ⟨hak, heq⟩ := add_eq_of_rat_zpow_eq hp.pos hp_eq
  exact isStronglyTwoNearPerfectWith_two_pow_mul_prime_description_of_mul_eq h hn hp hak heq

/-- Complete characterization of `IsStronglyTwoNearPerfectWith d₁ d₂ (2 ^ k * p)` for any prime
`p`, eliminating `a` from the hypotheses. -/
theorem isStronglyTwoNearPerfectWith_two_pow_mul_prime_iff {d₁ d₂ k p : ℕ} (hp : p.Prime) :
    IsStronglyTwoNearPerfectWith d₁ d₂ (2 ^ k * p) ↔
      ∃ a : ℕ, k = a + 2 ∧ a ≡ 3 [MOD 4] ∧ 5 * p + 2 ^ a + 1 = 2 ^ (a + 3) ∧
        5 ∣ (2 ^ (a + 3) - 2 ^ a - 1) ∧ p = (2 ^ (a + 3) - 2 ^ a - 1) / 5 ∧
        ({d₁, d₂} : Finset ℕ) = {2 ^ a, 4 * p} := by
  refine ⟨fun h ↦ ?_, fun ⟨a, hk, _, h5p, _, _, hpair⟩ ↦ ?_⟩
  · obtain ⟨a, _, hak_lt, heq, _, _, _⟩ :=
      IsStronglyTwoNearPerfect.two_pow_mul_prime_family_three hp ⟨d₁, d₂, h⟩
    obtain ⟨hk, hpair, h5p, hdvd, hp_div, _, hmod⟩ :=
      isStronglyTwoNearPerfectWith_two_pow_mul_prime_description_of_mul_eq h rfl hp hak_lt.le heq
    exact ⟨a, hk, hmod, h5p, hdvd, hp_div, hpair⟩
  · subst hk
    have hcanon := isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_mul_eq hp h5p
    rcases pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcanon
    · exact hcanon.symm

/-- Witness-free complete characterization of `IsStronglyTwoNearPerfect (2 ^ k * p)` for any prime
`p`. -/
theorem isStronglyTwoNearPerfect_two_pow_mul_prime_iff {k p : ℕ} (hp : p.Prime) :
    IsStronglyTwoNearPerfect (2 ^ k * p) ↔
      ∃ a : ℕ, k = a + 2 ∧ a ≡ 3 [MOD 4] ∧ 5 ∣ (2 ^ (a + 3) - 2 ^ a - 1) ∧
        p = (2 ^ (a + 3) - 2 ^ a - 1) / 5 := by
  refine ⟨fun h ↦ ?_, fun ⟨a, hk, _, hdvd, hp_div⟩ ↦ ?_⟩
  · obtain ⟨d₁, d₂, hw⟩ := h
    obtain ⟨a, hk, hmod, _, hdvd, hp_div, _⟩ :=
      (isStronglyTwoNearPerfectWith_two_pow_mul_prime_iff hp).mp hw
    exact ⟨a, hk, hmod, hdvd, hp_div⟩
  · subst hk
    exact ⟨2 ^ a, 4 * p,
      isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_div hp hdvd hp_div⟩

/-- First member of the `(2 ^ (a + 3) - 2 ^ a - 1) / 5` family (`a = 3, p = 11, n = 352`), derived
directly from the parametric converse constructor. -/
theorem isStronglyTwoNearPerfectWith_family_a_three :
    IsStronglyTwoNearPerfectWith (2 ^ 3) (4 * 11) (2 ^ (3 + 2) * 11) :=
  isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_div (a := 3) (p := 11)
    (by decide) (by norm_num) (by norm_num)

/-- Second member of the `(2 ^ (a + 3) - 2 ^ a - 1) / 5` family (`a = 7, p = 179, n = 91648`),
derived directly from the parametric converse constructor. -/
theorem isStronglyTwoNearPerfectWith_family_a_seven :
    IsStronglyTwoNearPerfectWith (2 ^ 7) (4 * 179) (2 ^ (7 + 2) * 179) :=
  isStronglyTwoNearPerfectWith_two_pow_add_two_mul_prime_of_div (a := 7) (p := 179)
    (by norm_num) (by norm_num) (by norm_num)

end PowerOfTwoMulPrime

end Papers.arxiv_2310_01305
