module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedran Krčadinac, Mario Osvin Pavčević,
   Kristijan Tabak, "Three-dimensional Hadamard matrices of Paley type", arXiv:2305.12415,
   https://arxiv.org/abs/2305.12415v2, DOI: https://doi.org/10.1016/j.ffa.2023.102306. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2305_12415.DimensionConstructions
public import Papers.arxiv_2305_12415.PaleyThreeDim

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Prime-Power Orders, Previously Open Orders, and the Order-22 Analysis

This module formalizes the prime-power order existence theorems, infinite family of previously open
orders $v \equiv 2 \pmod{4}$, and concluding analysis of order $v = 22$ from the Abstract,
Section 1, Section 2, and Section 3 of V. Krčadinac, M. O. Pavčević, and K. Tabak,
*Three-dimensional Hadamard matrices of Paley type*, Finite Fields and Their Applications 92 (2023),
102306 (`arXiv:2305.12415v2`):

1. **Prime-power and even-order existence theorems**: instantiating
   `Papers.arxiv_2305_12415.paley3DMatrix` over `GaloisField p k` and reindexing
   `OnePoint (GaloisField p k)` to `Fin (q + 1)` yields three-dimensional Hadamard arrays of order
   $q + 1$ for every odd prime power $q$ (proper when $q \equiv 3 \pmod{4}$ and improper when
   $q \equiv 1 \pmod{4}$), and hence for every even order $v$ such that $v - 1$ is a prime power
   (and in every dimension $n \ge 3$ by dimension-stepping).
2. **Previously open orders and infinite family**: verification for the concrete orders
   $v \in \{10, 14, 26, 30, 38, 42\}$ that $v \equiv 2 \pmod{4}$, $v \neq 2 \cdot 3^k$ for all
   $k \in \mathbb{N}$, and an improper three-dimensional Hadamard array of order $v$ exists,
   together with infinitude of such orders via $v_r = 5^{2(r + 1)} + 1$.
3. **Order $22$ in dimensions $n \ge 4$ and the open $3$-dimensional question**: proof that
   $v = 22$ is the smallest positive integer $v \equiv 2 \pmod{4}$ not covered by $v = 2$ or
   prime-power $v - 1$ ($22 - 1 = 21$ is not a prime power, whereas every $v \equiv 2 \pmod{4}$
   with $v < 22$ admits a $3$-dimensional Hadamard array); construction of a $4$-dimensional
   Hadamard array of order $22$ from the order-$484$ ($22^2$) Paley Type II Hadamard matrix over
   `ZMod 241`, extending to all dimensions $n \ge 4$ by dimension-stepping; non-existence of proper
   arrays of order $22$; and the open problem predicate
   `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`.

## Main declarations

- `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_isPrimePow_odd`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_fin_three_of_isPrimePow`,
  `Papers.arxiv_2305_12415.exists_improper_isHadamardArray_fin_three_of_isPrimePow`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_even_isPrimePow_pred`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_of_three_le_of_even_isPrimePow_pred`:
  prime-power and even-order three-dimensional (and $n$-dimensional, $n \ge 3$) Hadamard existence
  theorems.
- `Papers.arxiv_2305_12415.exists_hadamard3D_previously_open_orders`,
  `Papers.arxiv_2305_12415.infinite_orders_mod_four_eq_two_not_two_mul_three_pow_hadamard3D`:
  concrete orders $v \in \{10, 14, 26, 30, 38, 42\}$ and infinitude of improper $3$-dimensional
  Hadamard orders $v \equiv 2 \pmod{4}$ outside $\{2 \cdot 3^k \mid k \in \mathbb{N}\}$.
- `Papers.arxiv_2305_12415.not_isPrimePow_twentyOne`,
  `Papers.arxiv_2305_12415.isPrimePow_pred_of_mod_four_eq_two_lt_22`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_mod_four_eq_two_lt_22`: complete
  coverage of all $v \equiv 2 \pmod{4}$ below $22$ and failure of prime-power hypothesis at
  $v = 22$.
- `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_four_order_22`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_order_22_of_four_le`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_order_22`,
  `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_def`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_iff`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_iff_fintype`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_order_22_of_three_le`: order-$22$ Hadamard
  arrays in all dimensions $n \ge 4$, impropriety at order $22$, and the open $3$-dimensional
  problem.

## Source correspondence

`main.tex` (`arXiv:2305.12415v2`):
- Abstract (`lines 58–62`), Section 1 (`lines 119–120`), and Theorem
  (`lines 212–216`):
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_isPrimePow_odd`,
  `Papers.arxiv_2305_12415.exists_isProperHadamardArray_fin_three_of_isPrimePow`,
  `Papers.arxiv_2305_12415.exists_improper_isHadamardArray_fin_three_of_isPrimePow`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_even_isPrimePow_pred`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_of_three_le_of_even_isPrimePow_pred`.
- Section 1 (`lines 115–120`, `126–127`) and Section 3 (, `lines 246–248`):
  `Papers.arxiv_2305_12415.exists_hadamard3D_previously_open_orders`,
  `Papers.arxiv_2305_12415.infinite_orders_mod_four_eq_two_not_two_mul_three_pow_hadamard3D`.
- Section 3 (, `lines 252–259`):
  `Papers.arxiv_2305_12415.not_isPrimePow_twentyOne`,
  `Papers.arxiv_2305_12415.isPrimePow_pred_of_mod_four_eq_two_lt_22`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_three_of_mod_four_eq_two_lt_22`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_fin_four_order_22`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_order_22_of_four_le`,
  `Papers.arxiv_2305_12415.not_isProperHadamardArray_order_22`,
  `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_def`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_iff`,
  `Papers.arxiv_2305_12415.existsHadamard3DOrder22_iff_fintype`,
  `Papers.arxiv_2305_12415.exists_isHadamardArray_order_22_of_three_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12415

open Matrix
open scoped OnePoint

/-! ### 1. Prime-Power `q` and Even-Order `v` Existence Theorems -/

section PrimePowerExistence

private lemma exists_paley3D_fin_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ H : (Fin 3 → Fin (q + 1)) → ℤ,
      (Odd q → IsHadamardArray H) ∧
      (IsProperHadamardArray H ↔ q % 4 = 3) := by
  classical
  obtain ⟨p, k, hp, hk, hpq⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let instFin : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcardGF : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpq]
  have hcardOP : Fintype.card (OnePoint (GaloisField p k)) = Fintype.card (Fin (q + 1)) := by
    rw [OnePoint.card_onePoint, hcardGF, Fintype.card_fin]
  let e : Fin (q + 1) ≃ OnePoint (GaloisField p k) := (Fintype.equivOfCardEq hcardOP).symm
  refine ⟨fun x ↦ paley3DMatrix (GaloisField p k) (e ∘ x), ?_, ?_⟩
  · intro hodd
    rw [isHadamardArray_comp_equiv_iff]
    exact isHadamardArray_paley3DMatrix_of_odd_card (hcardGF ▸ hodd)
  · rw [isProperHadamardArray_comp_equiv_iff,
      isProperHadamardArray_paley3DMatrix_iff, hcardGF]

/-- For every odd prime power `q`, there exists a `3`-dimensional Hadamard array of order
`q + 1`. -/
theorem exists_isHadamardArray_fin_three_of_isPrimePow_odd {q : ℕ} (hq : IsPrimePow q)
    (hodd : Odd q) :
    ∃ H : (Fin 3 → Fin (q + 1)) → ℤ, IsHadamardArray H := by
  obtain ⟨H, hHad, -⟩ := exists_paley3D_fin_of_isPrimePow hq
  exact ⟨H, hHad hodd⟩

/-- For every prime power `q` with `q % 4 = 3`, there exists a proper `3`-dimensional Hadamard
array of order `q + 1`. -/
theorem exists_isProperHadamardArray_fin_three_of_isPrimePow {q : ℕ} (hq : IsPrimePow q)
    (hq3 : q % 4 = 3) :
    ∃ H : (Fin 3 → Fin (q + 1)) → ℤ, IsProperHadamardArray H := by
  obtain ⟨H, -, hProp⟩ := exists_paley3D_fin_of_isPrimePow hq
  exact ⟨H, hProp.mpr hq3⟩

/-- For every prime power `q` with `q % 4 = 1`, there exists an improper `3`-dimensional Hadamard
array of order `q + 1` (hence of order congruent to `2` modulo `4`). -/
theorem exists_improper_isHadamardArray_fin_three_of_isPrimePow {q : ℕ} (hq : IsPrimePow q)
    (hq1 : q % 4 = 1) :
    ∃ H : (Fin 3 → Fin (q + 1)) → ℤ, IsHadamardArray H ∧ ¬ IsProperHadamardArray H := by
  obtain ⟨H, hHad, hProp⟩ := exists_paley3D_fin_of_isPrimePow hq
  have hodd : Odd q := ⟨q / 2, by omega⟩
  exact ⟨H, hHad hodd, fun hp ↦ by have := hProp.mp hp; omega⟩

/-- For every even natural number `v` such that `v - 1` is a prime power, there exists a
`3`-dimensional Hadamard array of order `v`. -/
theorem exists_isHadamardArray_fin_three_of_even_isPrimePow_pred {v : ℕ} (hv : Even v)
    (hp : IsPrimePow (v - 1)) :
    ∃ H : (Fin 3 → Fin v) → ℤ, IsHadamardArray H := by
  have hv2 : 2 ≤ v - 1 := hp.two_le
  obtain ⟨m, rfl⟩ := hv
  have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
  have hsucc : m + m - 1 + 1 = m + m := by omega
  rw [← hsucc]
  exact exists_isHadamardArray_fin_three_of_isPrimePow_odd hp hodd

/-- For every dimension `n ≥ 3` and every even natural number `v` such that `v - 1` is a prime
power, there exists an `n`-dimensional Hadamard array of order `v`. -/
theorem exists_isHadamardArray_of_three_le_of_even_isPrimePow_pred {n v : ℕ} (hn : 3 ≤ n)
    (hv : Even v) (hp : IsPrimePow (v - 1)) :
    ∃ H : (Fin n → Fin v) → ℤ, IsHadamardArray H := by
  have hv_pos : v ≠ 0 := by have := hp.two_le; omega
  have : NeZero v := ⟨hv_pos⟩
  exact exists_isHadamardArray_fin_of_le (by decide) hn
    (exists_isHadamardArray_fin_three_of_even_isPrimePow_pred hv hp)

end PrimePowerExistence

/-! ### 2. Previously Open Orders and Infinitely Many Orders `v ≡ 2 (mod 4)` -/

section PreviouslyOpenOrders

private lemma ne_two_mul_three_pow_of_le_42 {v : ℕ} (hv : v ≤ 42)
    (h0123 : v ≠ 2 ∧ v ≠ 6 ∧ v ≠ 18) (k : ℕ) :
    v ≠ 2 * 3 ^ k := by
  by_cases hk : k < 4
  · rcases h0123 with ⟨h0, h1, h2⟩
    interval_cases k
    · exact h0
    · exact h1
    · exact h2
    · omega
  · have hpow : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Every order `v ∈ {10, 14, 26, 30, 38, 42}` satisfies `v % 4 = 2`, is not of the perfect-binary
form `2 * 3 ^ k` for any `k : ℕ`, and admits an improper `3`-dimensional Hadamard array of order
`v`. -/
theorem exists_hadamard3D_previously_open_orders :
    ∀ v ∈ ({10, 14, 26, 30, 38, 42} : Finset ℕ),
      v % 4 = 2 ∧ (∀ k : ℕ, v ≠ 2 * 3 ^ k) ∧
        ∃ H : (Fin 3 → Fin v) → ℤ, IsHadamardArray H ∧ ¬ IsProperHadamardArray H := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 9)
      (by simpa using Nat.prime_three.isPrimePow.pow (by decide : 2 ≠ 0)) rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 13)
      (Nat.Prime.isPrimePow (by decide)) rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 25)
      (by simpa using Nat.prime_five.isPrimePow.pow (by decide : 2 ≠ 0)) rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 29)
      (Nat.Prime.isPrimePow (by decide)) rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 37)
      (Nat.Prime.isPrimePow (by decide)) rfl
  · refine ⟨rfl, ne_two_mul_three_pow_of_le_42 (by decide) (by decide), ?_⟩
    exact exists_improper_isHadamardArray_fin_three_of_isPrimePow (q := 41)
      (Nat.Prime.isPrimePow (by decide)) rfl

private lemma five_pow_mod_four (m : ℕ) : 5 ^ m % 4 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ]; omega

private lemma twentyFive_pow_mod_three (m : ℕ) : 25 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ]; omega

/-- There exist infinitely many orders `v ≡ 2 (mod 4)` not of the form `2 * 3 ^ k` that admit an
improper `3`-dimensional Hadamard array of order `v`. -/
theorem infinite_orders_mod_four_eq_two_not_two_mul_three_pow_hadamard3D :
    {v : ℕ | v % 4 = 2 ∧ (∀ k : ℕ, v ≠ 2 * 3 ^ k) ∧
      ∃ H : (Fin 3 → Fin v) → ℤ, IsHadamardArray H ∧ ¬ IsProperHadamardArray H}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ ↦ 5 ^ (2 * (r + 1)) + 1) ?_ ?_
  · intro r s hrs
    dsimp only at hrs
    have hpow : 5 ^ (2 * (r + 1)) = 5 ^ (2 * (s + 1)) := by omega
    have hexp : 2 * (r + 1) = 2 * (s + 1) := Nat.pow_right_injective (by decide) hpow
    omega
  · intro r
    have hq4 : 5 ^ (2 * (r + 1)) % 4 = 1 := five_pow_mod_four (2 * (r + 1))
    have hq_pp : IsPrimePow (5 ^ (2 * (r + 1))) :=
      Nat.prime_five.isPrimePow.pow (by omega)
    refine ⟨by omega, fun k hk ↦ ?_,
      exists_improper_isHadamardArray_fin_three_of_isPrimePow hq_pp hq4⟩
    have h25 : 5 ^ (2 * (r + 1)) = 25 ^ (r + 1) := by rw [pow_mul]; rfl
    rcases k with _ | k
    · have hge : 25 ≤ 25 ^ (r + 1) := Nat.le_self_pow (by omega) 25
      omega
    · have hmod3 : (25 ^ (r + 1) + 1) % 3 = 2 := by
        have := twentyFive_pow_mod_three (r + 1)
        omega
      rw [h25, pow_succ] at hk
      omega

end PreviouslyOpenOrders

/-! ### 3. Order `22`, Four-Dimensional Construction, `n ≥ 4`, and Open `3`-Dimensional Problem -/

section Order22

/-- `22 - 1 = 21` is not a prime power, making `v = 22` the first order `v ≡ 2 (mod 4)` above `2`
not covered by the prime-power `v - 1` construction. -/
theorem not_isPrimePow_twentyOne : ¬ IsPrimePow (22 - 1) := by
  intro h21
  obtain ⟨p, k, hp, -, hpk⟩ := (isPrimePow_nat_iff 21).mp h21
  have hdvd3 : 3 ∣ p ^ k := by rw [hpk]; decide
  have hp3 : p = 3 :=
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hdvd3)).resolve_left
      (by decide)).symm
  subst hp3
  have hdvd7 : 7 ∣ 3 ^ k := by rw [hpk]; decide
  have h73 : 7 ∣ 3 := (by decide : Nat.Prime 7).dvd_of_dvd_pow hdvd7
  omega

/-- Every integer `v` with `v % 4 = 2` and `2 < v < 22` (`v ∈ {6, 10, 14, 18}`) has prime-power
predecessor `v - 1` (`5, 9, 13, 17`). -/
theorem isPrimePow_pred_of_mod_four_eq_two_lt_22 {v : ℕ} (hmod : v % 4 = 2) (hgt : 2 < v)
    (hlt : v < 22) :
    IsPrimePow (v - 1) := by
  have hcases : v = 6 ∨ v = 10 ∨ v = 14 ∨ v = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact Nat.prime_five.isPrimePow
  · simpa using Nat.prime_three.isPrimePow.pow (by decide : 2 ≠ 0)
  · exact Nat.Prime.isPrimePow (by decide)
  · exact Nat.Prime.isPrimePow (by decide)

/-- Every order `v < 22` congruent to `2` modulo `4` (`v ∈ {2, 6, 10, 14, 18}`) admits a
`3`-dimensional Hadamard array. -/
theorem exists_isHadamardArray_fin_three_of_mod_four_eq_two_lt_22 {v : ℕ} (hmod : v % 4 = 2)
    (hlt : v < 22) :
    ∃ H : (Fin 3 → Fin v) → ℤ, IsHadamardArray H := by
  by_cases hv2 : v = 2
  · subst hv2
    exact ⟨yangProductArray 3 sylvesterTwoInt,
      isHadamardArray_yangProductArray (by decide) isHadamard_sylvesterTwoInt⟩
  · have hgt : 2 < v := by omega
    exact exists_isHadamardArray_fin_three_of_even_isPrimePow_pred ⟨v / 2, by omega⟩
      (isPrimePow_pred_of_mod_four_eq_two_lt_22 hmod hgt hlt)

/-- A `4`-dimensional Hadamard array of order `22` exists, constructed by reshaping the order-`484`
(`22 ^ 2`) Paley Type II Hadamard matrix over `ZMod 241`. -/
theorem exists_isHadamardArray_fin_four_order_22 :
    ∃ H : (Fin 4 → Fin 22) → ℤ, IsHadamardArray H := by
  obtain ⟨h, hh⟩ := FiniteField.exists_isHadamard_prod_fin_22
  exact ⟨fourDimOfSqOrder h, isHadamardArray_fourDimOfSqOrder hh⟩

/-- An `n`-dimensional Hadamard array of order `22` exists in every dimension `n ≥ 4`. -/
theorem exists_isHadamardArray_order_22_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ H : (Fin n → Fin 22) → ℤ, IsHadamardArray H :=
  exists_isHadamardArray_fin_of_le (by decide) hn exists_isHadamardArray_fin_four_order_22

/-- No proper `n`-dimensional Hadamard array (`2 ≤ n`) of order `22` exists, because `4` does not
divide `22`. -/
theorem not_isProperHadamardArray_order_22 {n : ℕ} (hn : 2 ≤ n) (H : (Fin n → Fin 22) → ℤ) :
    ¬ IsProperHadamardArray H := by
  intro hProp
  have hdvd : 4 ∣ Fintype.card (Fin 22) := hProp.four_dvd_card hn (by simp)
  rw [Fintype.card_fin] at hdvd
  omega

/-- Open problem predicate: existence of a `3`-dimensional Hadamard array of order `22`. -/
@[expose]
def ExistsHadamard3DOrder22 : Prop :=
  ∃ H : (Fin 3 → Fin 22) → ℤ, IsHadamardArray H

/-- Definitional expansion of `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`. -/
theorem existsHadamard3DOrder22_def :
    ExistsHadamard3DOrder22 = (∃ H : (Fin 3 → Fin 22) → ℤ, IsHadamardArray H) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`. -/
@[grind =]
theorem existsHadamard3DOrder22_iff :
    ExistsHadamard3DOrder22 ↔ ∃ H : (Fin 3 → Fin 22) → ℤ, IsHadamardArray H :=
  Iff.rfl

/-- Equivalence of `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22` with existence over any
`22`-element finite index type `ι`. -/
theorem existsHadamard3DOrder22_iff_fintype {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 22) :
    ExistsHadamard3DOrder22 ↔ ∃ H : (Fin 3 → ι) → ℤ, IsHadamardArray H := by
  rw [existsHadamard3DOrder22_iff]
  have hcard' : Fintype.card ι = Fintype.card (Fin 22) := by rw [hcard, Fintype.card_fin]
  let e : ι ≃ Fin 22 := Fintype.equivOfCardEq hcard'
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨fun x ↦ H (e ∘ x), hH.comp_equiv e⟩,
    fun ⟨H, hH⟩ ↦ ⟨fun x ↦ H (e.symm ∘ x), hH.comp_equiv e.symm⟩⟩

/-- Conditional on `Papers.arxiv_2305_12415.ExistsHadamard3DOrder22`, an `n`-dimensional
Hadamard array of order `22` exists in every dimension `n ≥ 3`. -/
theorem exists_isHadamardArray_order_22_of_three_le (h22 : ExistsHadamard3DOrder22) {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ H : (Fin n → Fin 22) → ℤ, IsHadamardArray H :=
  exists_isHadamardArray_fin_of_le (by decide) hn h22

end Order22

end Papers.arxiv_2305_12415
