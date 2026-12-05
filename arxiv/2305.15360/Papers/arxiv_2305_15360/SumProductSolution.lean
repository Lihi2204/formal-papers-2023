module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15360.SumProductPuzzle
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3 & Section 6: Exact Solution of the Sum and Product Puzzle

This module completes the formalization of Section 4.3 ("Calculating the answer") and the
Section 6 combined-`b1` remark of Lifschitz, *On Program Completion, with an Application to the
Sum and Product Puzzle* (`arXiv:2305.15360`):

* `puzzleB1_iff`: exact characterization of the ten sums `{11, 17, 23, 27, 29, 35, 37, 41, 47, 53}`
  surviving Step 1 (`¬ puzzlePossiblyEasy (m + n)`).
* `puzzleB3_iff`: kernel-verified proof (without `native_decide`) that
  `puzzleB3 m n ↔ m = 4 ∧ n = 13`.
* `sumProductProgram_unique_b3_atom`: in the unique stable model `S` of the reverse-completion
  program `(sp)`, the unique atom with predicate symbol `b3` is `b3(4, 13)`.
* `puzzleAxB1Combined` and `puzzleAxB1Combined_equiv`: equivalence of the Section 6 single-formula
  combined `b1` axiom with `(ax3)` and `(ax4)`.
-/

public section

namespace Papers.arxiv_2305_15360

universe v w

/-! ### Exact Solution of the Sum and Product Puzzle (`M = 4, N = 13`) -/

/-- The ten surviving sums after Step 1 (`¬ puzzlePossiblyEasy s` with `5 ≤ s ≤ 100`). -/
@[expose]
def s1List : List ℕ := [11, 17, 23, 27, 29, 35, 37, 41, 47, 53]

/-- The 38 prime pairs `(p, q)` with `p < q` witnessing `puzzlePossiblyEasy (p + q)` for every
sum in `[5, 54] \ (s1List ∪ {6, 51})`. -/
private def easyPrimeTable : List (ℕ × ℕ) :=
  [(2, 3), (2, 5), (3, 5), (2, 7), (3, 7), (5, 7), (2, 11), (3, 11), (2, 13), (3, 13),
   (5, 13), (2, 17), (3, 17), (2, 19), (3, 19), (5, 19), (2, 23), (3, 23), (5, 23), (7, 23),
   (2, 29), (3, 29), (2, 31), (3, 31), (5, 31), (7, 31), (2, 37), (3, 37), (5, 37), (2, 41),
   (3, 41), (2, 43), (3, 43), (5, 43), (2, 47), (3, 47), (5, 47), (7, 47)]

private theorem easyPrimeTable_ok :
    easyPrimeTable.all (fun pq => decide (pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      pq.1 + pq.2 ≤ 100)) = true := by
  decide

private theorem range55_covered :
    (List.range 55).all (fun s =>
      decide (s < 5 ∨ s ∈ s1List ∨ s = 6 ∨ s = 51 ∨
        easyPrimeTable.any (fun pq => decide (pq.1 + pq.2 = s)))) = true := by
  decide

private theorem eq_of_mul_eq_prime_mul {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (ha : 1 < a) (hab : a < b) (hmul : a * b = p * q) :
    a = p ∧ b = q := by
  have hpdvd : p ∣ a * b := ⟨q, hmul⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hqeq : c * b = q := by
      have : p * (c * b) = p * q := by rw [← mul_assoc]; exact hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases (Nat.dvd_prime hq).mp ⟨b, hqeq.symm⟩ with hc1 | hcq
    · subst hc1
      simp only [one_mul] at hqeq
      exact ⟨mul_one p, hqeq⟩
    · subst hcq
      have hb1 : b = 1 := by
        have : c * b = c * 1 := by simpa using hqeq
        exact Nat.eq_of_mul_eq_mul_left hq.pos this
      omega
  · have hqeq : a * c = q := by
      have : p * (a * c) = p * q := by
        calc p * (a * c) = a * (p * c) := by rw [mul_left_comm]
          _ = p * q := hmul
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases (Nat.dvd_prime hq).mp ⟨c, hqeq.symm⟩ with ha1 | haq
    · omega
    · subst haq
      have hc1 : c = 1 := by
        have : a * c = a * 1 := by simpa using hqeq
        exact Nat.eq_of_mul_eq_mul_left hq.pos this
      subst hc1
      simp only [mul_one] at hab
      omega

private theorem not_puzzling0_of_prime_pair {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ¬ puzzlePuzzling0 ((p : ℤ) * (q : ℤ)) := by
  rintro ⟨j₁, k₁, j₂, k₂, ⟨hj1, hjk1, _⟩, ⟨hj2, hjk2, _⟩, heq1, heq2, hne⟩
  have h1 := eq_of_mul_eq_prime_mul hp hq hlt
    (a := j₁.toNat) (b := k₁.toNat) (by omega) (by omega) (by
      have : ((j₁.toNat * k₁.toNat : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) := by
        have hj : (j₁.toNat : ℤ) = j₁ := Int.toNat_of_nonneg (by omega)
        have hk : (k₁.toNat : ℤ) = k₁ := Int.toNat_of_nonneg (by omega)
        rw [Nat.cast_mul, Nat.cast_mul, hj, hk]; exact heq1.symm
      exact Int.ofNat.inj this)
  have h2 := eq_of_mul_eq_prime_mul hp hq hlt
    (a := j₂.toNat) (b := k₂.toNat) (by omega) (by omega) (by
      have : ((j₂.toNat * k₂.toNat : ℕ) : ℤ) = ((p * q : ℕ) : ℤ) := by
        have hj : (j₂.toNat : ℤ) = j₂ := Int.toNat_of_nonneg (by omega)
        have hk : (k₂.toNat : ℤ) = k₂ := Int.toNat_of_nonneg (by omega)
        rw [Nat.cast_mul, Nat.cast_mul, hj, hk]; exact (heq1.trans heq2).symm
      exact Int.ofNat.inj this)
  omega

private theorem possiblyEasy_of_prime_pair {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hle : p + q ≤ 100) :
    puzzlePossiblyEasy ((p : ℤ) + (q : ℤ)) :=
  ⟨p, q, ⟨by have := hp.two_le; omega, by omega, by omega⟩, rfl,
    not_puzzling0_of_prime_pair hp hq hlt⟩

private theorem possiblyEasy_six : puzzlePossiblyEasy 6 := by
  refine ⟨2, 4, ⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  rintro ⟨j₁, k₁, j₂, k₂, hb1, hb2, heq1, heq2, hne⟩
  have hfac : ∀ j k : ℤ, puzzleB0 j k → j * k = 8 → j = 2 := fun j k hb hjk => by
    rcases hb with ⟨hb1, hb2, _⟩
    have hjlt : j < 3 := by nlinarith
    omega
  exact hne ((hfac j₁ k₁ hb1 heq1.symm).trans (hfac j₂ k₂ hb2 (heq1.trans heq2).symm).symm)

private theorem possiblyEasy_51 : puzzlePossiblyEasy 51 := by
  refine ⟨17, 34, ⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  rintro ⟨j₁, k₁, j₂, k₂, hb1, hb2, heq1, heq2, hne⟩
  have h17 : Nat.Prime 17 := by decide
  have hfac : ∀ j k : ℤ, puzzleB0 j k → j * k = 578 → j = 17 := fun j k hb hjk => by
    rcases hb with ⟨hb1, hb2, hb3⟩
    have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hmul : j.toNat * k.toNat = 17 * 34 := by
      have : ((j.toNat * k.toNat : ℕ) : ℤ) = ((17 * 34 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hj, hk]; exact hjk
      exact Int.ofNat.inj this
    have hdvd : 17 ∣ j.toNat * k.toNat := ⟨34, hmul⟩
    rcases h17.dvd_mul.mp hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc; omega
      have hck : c * k.toNat = 34 := by
        have : 17 * (c * k.toNat) = 17 * 34 := by rw [← mul_assoc, ← hc]; exact hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hcle : c ≤ 1 := by
        by_contra hgt
        have hc2 : 2 ≤ c := by omega
        have hklt : k.toNat ≤ 17 := by nlinarith
        have hjge : 34 ≤ j.toNat := by omega
        omega
      have hc1 : c = 1 := by omega
      omega
    · have hcj : j.toNat * c = 34 := by
        have : 17 * (j.toNat * c) = 17 * 34 := by
          calc 17 * (j.toNat * c) = j.toNat * (17 * c) := by rw [mul_left_comm]
            _ = j.toNat * k.toNat := by rw [hc]
            _ = 17 * 34 := hmul
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hc0 : c ≠ 0 := by intro h0; rw [h0] at hcj; omega
      have hcle5 : c ≤ 5 := by
        have : j.toNat + 17 * c ≤ 100 := by omega
        omega
      have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  exact hne ((hfac j₁ k₁ hb1 heq1.symm).trans (hfac j₂ k₂ hb2 (heq1.trans heq2).symm).symm)

private theorem possiblyEasy_of_ge_55 {s : ℤ} (h55 : 55 ≤ s) (h100 : s ≤ 100) :
    puzzlePossiblyEasy s := by
  refine ⟨s - 53, 53, ⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  rintro ⟨j₁, k₁, j₂, k₂, hb1, hb2, heq1, heq2, hne⟩
  have h53 : Nat.Prime 53 := by decide
  have hfac : ∀ j k : ℤ, puzzleB0 j k → j * k = (s - 53) * 53 → j = s - 53 := fun j k hb hjk => by
    rcases hb with ⟨hb1, hb2, hb3⟩
    have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hmul : j.toNat * k.toNat = (s - 53).toNat * 53 := by
      have hs : ((s - 53).toNat : ℤ) = s - 53 := Int.toNat_of_nonneg (by omega)
      have : ((j.toNat * k.toNat : ℕ) : ℤ) = (((s - 53).toNat * 53 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hj, hk, hs]; exact hjk
      exact Int.ofNat.inj this
    have hdvd : 53 ∣ j.toNat * k.toNat := ⟨(s - 53).toNat, by rw [hmul, mul_comm]⟩
    rcases h53.dvd_mul.mp hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hc1 : 1 ≤ c := by
        by_contra h0
        have : c = 0 := by omega
        rw [this] at hc; omega
      have : 53 ≤ j.toNat := by nlinarith
      omega
    · have hc1 : 1 ≤ c := by
        by_contra h0
        have : c = 0 := by omega
        rw [this] at hc; omega
      have hc2 : c < 2 := by
        by_contra hge
        have : 106 ≤ k.toNat := by nlinarith
        omega
      have hkeq : k = 53 := by omega
      rw [hkeq] at hjk
      omega
  exact hne ((hfac j₁ k₁ hb1 heq1.symm).trans (hfac j₂ k₂ hb2 (heq1.trans heq2).symm).symm)

private theorem mem_s1List_of_not_possiblyEasy {s : ℤ} (h5 : 5 ≤ s) (h100 : s ≤ 100)
    (hnp : ¬ puzzlePossiblyEasy s) : s.toNat ∈ s1List := by
  by_cases h55 : 55 ≤ s
  · exact absurd (possiblyEasy_of_ge_55 h55 h100) hnp
  · have hlt55 : s.toNat < 55 := by omega
    have hcov := (List.all_eq_true.mp range55_covered) s.toNat (List.mem_range.mpr hlt55)
    simp only [decide_eq_true_eq] at hcov
    rcases hcov with hsmall | hmem | h6 | h51 | hex
    · omega
    · exact hmem
    · have hs6 : s = 6 := by omega
      exact absurd (hs6 ▸ possiblyEasy_six) hnp
    · have hs51 : s = 51 := by omega
      exact absurd (hs51 ▸ possiblyEasy_51) hnp
    · rcases List.any_eq_true.mp hex with ⟨pq, hpq, hsum⟩
      simp only [decide_eq_true_eq] at hsum
      have hok := (List.all_eq_true.mp easyPrimeTable_ok) pq hpq
      simp only [decide_eq_true_eq] at hok
      exfalso; apply hnp
      have hs : s = (pq.1 : ℤ) + (pq.2 : ℤ) := by omega
      rw [hs]
      exact possiblyEasy_of_prime_pair hok.1 hok.2.1 hok.2.2.1 hok.2.2.2

private theorem not_possiblyEasy_of_mem_s1List {s : ℤ} (hs0 : 0 ≤ s) (hmem : s.toNat ∈ s1List) :
    ¬ puzzlePossiblyEasy s := by
  rintro ⟨j, k, hb, hs, hnp⟩
  have ⟨hb1, hb2, hb3⟩ := hb
  apply hnp
  have hsVal : s = 11 ∨ s = 17 ∨ s = 23 ∨ s = 27 ∨ s = 29 ∨
      s = 35 ∨ s = 37 ∨ s = 41 ∨ s = 47 ∨ s = 53 := by
    simp only [s1List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  have hsOdd : s % 2 = 1 := by rcases hsVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> omega
  have hsLe : s ≤ 53 := by rcases hsVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> omega
  have hcase : ∀ (m o : ℤ), (j = 2 * m ∧ k = o) ∨ (j = o ∧ k = 2 * m) →
      1 ≤ m → 3 ≤ o → 2 * m + o = s → puzzlePuzzling0 (j * k) := by
    intro m o hsplit hm1 ho3 hsum
    by_cases hm : m = 1
    · have hj2 : j = 2 := by rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hk : k = s - 2 := by omega
      have hfact : ∃ d q : ℤ, (d = 3 ∨ d = 5) ∧ d * q = k ∧ 3 ≤ q ∧ q ≤ 17 := by
        rcases hsVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨3, 3, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 5, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 7, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨5, 5, Or.inr rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 9, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 11, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨5, 7, Or.inr rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 13, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 15, Or.inl rfl, by omega, by omega, by omega⟩
        · exact ⟨3, 17, Or.inl rfl, by omega, by omega, by omega⟩
      rcases hfact with ⟨d, q, hd, hdq, hq3, hq17⟩
      refine ⟨j, k, d, 2 * q, hb, ⟨by omega, by omega, by omega⟩, rfl, ?_, by omega⟩
      rw [hj2, ← hdq]; ring
    · by_cases hmo : m = o
      · have hjk : j = 9 ∧ k = 18 := by
          rcases hsVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        exact ⟨9, 18, 6, 27, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
          by rw [hjk.1, hjk.2], by decide, by decide⟩
      · by_cases hm2o : m = 2 * o
        · have hjk : j = 7 ∧ k = 28 := by
            rcases hsVal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
          exact ⟨7, 28, 4, 49, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
            by rw [hjk.1, hjk.2], by decide, by decide⟩
        · have hprod : j * k = m * (2 * o) := by
            rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
          by_cases hlt : m < 2 * o
          · refine ⟨j, k, m, 2 * o, hb, ⟨by omega, hlt, by omega⟩, rfl, hprod, ?_⟩
            rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          · refine ⟨j, k, 2 * o, m, hb, ⟨by omega, by omega, by omega⟩, rfl, ?_, ?_⟩
            · rw [hprod, mul_comm]
            · rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  by_cases hjEven : j % 2 = 0
  · exact hcase (j / 2) k (Or.inl ⟨by omega, rfl⟩) (by omega) (by omega) (by omega)
  · exact hcase (k / 2) j (Or.inr ⟨rfl, by omega⟩) (by omega) (by omega) (by omega)

/-- Exact characterization of `puzzleB1`: the ten sums `{11, 17, 23, 27, 29, 35, 37, 41, 47, 53}`
are precisely those surviving Step 1. -/
theorem puzzleB1_iff (m n : ℤ) :
    puzzleB1 m n ↔ puzzleB0 m n ∧ (m + n).toNat ∈ s1List := by
  constructor
  · rintro ⟨hb, hnp⟩
    have ⟨hb1, hb2, hb3⟩ := hb
    exact ⟨hb, mem_s1List_of_not_possiblyEasy (by omega) hb3 hnp⟩
  · rintro ⟨hb, hmem⟩
    have ⟨hb1, hb2, _⟩ := hb
    exact ⟨hb, not_possiblyEasy_of_mem_s1List (by omega) hmem⟩

private theorem b2_of_small_check (m n : ℕ)
    (hb0 : 1 < m ∧ m < n ∧ m + n ≤ 100)
    (hs1 : m + n ∈ s1List)
    (hprod : m * n < 289)
    (hcheck : (List.range 17).all (fun j =>
      decide (j ≤ 1 ∨ m * n ≤ j * j ∨ j = m ∨
        (m * n) % j ≠ 0 ∨ j + (m * n) / j ∉ s1List)) = true) :
    puzzleB2 (m : ℤ) (n : ℤ) := by
  refine ⟨(puzzleB1_iff m n).mpr ⟨⟨by omega, by omega, by omega⟩, ?_⟩, ?_⟩
  · have hmn : ((m : ℤ) + (n : ℤ)).toNat = m + n := by omega
    rwa [hmn]
  · rintro ⟨j₁, k₁, j₂, k₂, h1, h2, heq1, heq2, hne⟩
    have h1' := (puzzleB1_iff j₁ k₁).mp h1
    have h2' := (puzzleB1_iff j₂ k₂).mp h2
    have hbad : ∀ j k : ℤ, puzzleB0 j k → (j + k).toNat ∈ s1List → j * k = (m : ℤ) * (n : ℤ) →
        j = (m : ℤ) := fun j k hbj hjs hjk => by
      rcases hbj with ⟨hbj1, hbj2, _⟩
      have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hmul : j.toNat * k.toNat = m * n := by
        have : ((j.toNat * k.toNat : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, hj, hk]; exact hjk
        exact Int.ofNat.inj this
      have hjkNat : j.toNat < k.toNat := by omega
      have hjlt17 : j.toNat < 17 := by
        by_contra hge
        have : 17 * 17 ≤ j.toNat * k.toNat := by nlinarith
        omega
      have hmem := (List.all_eq_true.mp hcheck) j.toNat (List.mem_range.mpr hjlt17)
      simp only [decide_eq_true_eq] at hmem
      rcases hmem with hle1 | hsq | heqm | hmod | hnotS1
      · omega
      · have : j.toNat * j.toNat < j.toNat * k.toNat := by nlinarith
        omega
      · omega
      · exfalso; apply hmod
        rw [← hmul, Nat.mul_mod_right]
      · exfalso; apply hnotS1
        have hdiv : (m * n) / j.toNat = k.toNat := by
          rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
        rw [hdiv]
        have : (j + k).toNat = j.toNat + k.toNat := by omega
        rwa [← this]
    have hj1 := hbad j₁ k₁ h1'.1 h1'.2 heq1.symm
    have hj2 := hbad j₂ k₂ h2'.1 h2'.2 (heq1.trans heq2).symm
    exact hne (hj1.trans hj2.symm)

private theorem puzzling2_of_two_b2 {m₁ n₁ m₂ n₂ : ℤ}
    (h1 : puzzleB2 m₁ n₁) (h2 : puzzleB2 m₂ n₂) (hsum : m₁ + n₁ = m₂ + n₂) (hne : m₁ ≠ m₂) :
    puzzlePuzzling2 (m₁ + n₁) :=
  ⟨m₁, n₁, m₂, n₂, h1, h2, rfl, hsum, hne⟩

private theorem puzzling2_of_ne_17 {s : ℤ} (hs0 : 0 ≤ s) (hs1 : s.toNat ∈ s1List) (hne : s ≠ 17) :
    puzzlePuzzling2 s := by
  simp only [s1List, List.mem_cons, List.not_mem_nil, or_false] at hs1
  have hcases : s = 11 ∨ s = 23 ∨ s = 27 ∨ s = 29 ∨ s = 35 ∨ s = 37 ∨
      s = 41 ∨ s = 47 ∨ s = 53 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact puzzling2_of_two_b2
      (b2_of_small_check 2 9 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 3 8 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 4 19 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 7 16 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 2 25 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 4 23 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 2 27 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 4 25 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 3 32 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 4 31 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 5 32 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 6 31 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 3 38 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 4 37 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 4 43 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 6 41 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)
  · exact puzzling2_of_two_b2
      (b2_of_small_check 5 48 (by decide) (by decide) (by decide) (by decide))
      (b2_of_small_check 6 47 (by decide) (by decide) (by decide) (by decide))
      rfl (by decide)

private theorem b2_sum_17_iff (m n : ℤ) :
    puzzleB2 m n ∧ m + n = 17 ↔ m = 4 ∧ n = 13 := by
  constructor
  · rintro ⟨⟨hb1, hnp1⟩, hsum⟩
    have ⟨hb01, hb02, _⟩ := ((puzzleB1_iff m n).mp hb1).1
    have hcases : (m = 2 ∧ n = 15) ∨ (m = 3 ∧ n = 14) ∨ (m = 4 ∧ n = 13) ∨
        (m = 5 ∧ n = 12) ∨ (m = 6 ∧ n = 11) ∨ (m = 7 ∧ n = 10) ∨ (m = 8 ∧ n = 9) := by
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨2, 15, 5, 6, hb1,
        (puzzleB1_iff 5 6).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
    · exact absurd ⟨3, 14, 2, 21, hb1,
        (puzzleB1_iff 2 21).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨5, 12, 3, 20, hb1,
        (puzzleB1_iff 3 20).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
    · exact absurd ⟨6, 11, 2, 33, hb1,
        (puzzleB1_iff 2 33).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
    · exact absurd ⟨7, 10, 2, 35, hb1,
        (puzzleB1_iff 2 35).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
    · exact absurd ⟨8, 9, 3, 24, hb1,
        (puzzleB1_iff 3 24).mpr ⟨⟨by omega, by omega, by omega⟩, by decide⟩,
        rfl, rfl, by decide⟩ hnp1
  · rintro ⟨rfl, rfl⟩
    exact ⟨b2_of_small_check 4 13 (by decide) (by decide) (by decide) (by decide), rfl⟩

/-- **Exact solution of the Sum and Product Puzzle** (Section 4.3, lines 592–595):
`(4, 13)` is the unique pair of integers satisfying `puzzleB3 m n`. -/
theorem puzzleB3_iff (m n : ℤ) : puzzleB3 m n ↔ m = 4 ∧ n = 13 := by
  constructor
  · rintro ⟨hb2, hnp2⟩
    have hb1 := (puzzleB1_iff m n).mp hb2.1
    have ⟨hb01, hb02, _⟩ := hb1.1
    by_cases h17 : m + n = 17
    · exact (b2_sum_17_iff m n).mp ⟨hb2, h17⟩
    · exact absurd (puzzling2_of_ne_17 (by omega) hb1.2 h17) hnp2
  · rintro ⟨rfl, rfl⟩
    refine ⟨(b2_sum_17_iff 4 13).mpr ⟨rfl, rfl⟩ |>.1, ?_⟩
    rintro ⟨j₁, k₁, j₂, k₂, h1, h2, hs1, hs2, hne⟩
    have h41 : j₁ = 4 ∧ k₁ = 13 := (b2_sum_17_iff j₁ k₁).mp ⟨h1, hs1.symm⟩
    have h42 : j₂ = 4 ∧ k₂ = 13 := (b2_sum_17_iff j₂ k₂).mp ⟨h2, (hs1.trans hs2).symm⟩
    exact hne (h41.1.trans h42.1.symm)

/-- **Main application theorem** (Section 4.3, lines 585–595):
In the unique stable model `S` of the reverse-completion program `(sp)`, the unique atom with
predicate symbol `b3` is `b3(4, 13)`. -/
theorem sumProductProgram_unique_b3_atom
    {S : Set (GroundAtom PuzzleSym)} (hS : IsStableModel sumProductProgram S)
    (args : List (PrecomputedTerm PuzzleSym)) :
    (⟨.b3, args⟩ : GroundAtom PuzzleSym) ∈ S ↔ args = [.num 4, .num 13] := by
  rw [(sumProductProgram_stableModel_iff S).mp hS, mem_sumProductStableModel_b3_iff]
  constructor
  · rintro ⟨m, n, rfl, hmn⟩
    rcases (puzzleB3_iff m n).mp hmn with ⟨rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨4, 13, rfl, (puzzleB3_iff 4 13).mpr ⟨rfl, rfl⟩⟩

/-! ### Section 6 Remark: Combined `b1` Axiom -/

/-- The single-formula replacement for `(ax3)` and `(ax4)` noted in Section 6 (lines 937–943):
$b_1(M, N) \leftrightarrow b_0(M, N) \land \neg \exists J K\,
(b_0(J, K) \land M + N = J + K \land \neg \mathrm{puzzling}_0(J \times K))$. -/
@[expose]
def puzzleAxB1Combined : Formula PuzzleSym :=
  .iff (.atom .b1 [spIntVar 0, spIntVar 1])
    (.conj (.atom .b0 [spIntVar 0, spIntVar 1])
      (.neg (Formula.existsInts [⟨2⟩, ⟨3⟩]
        (.conj (.atom .b0 [spIntVar 2, spIntVar 3])
          (.conj (.eq (spIntAdd 0 1) (spIntAdd 2 3))
            (.neg (.atom .puzzling0 [spIntMul 2 3])))))))

/-- Over any two-sorted structure satisfying the universal closure of `(ax3)`, the universal
closure of `(ax4)` is equivalent to the universal closure of `puzzleAxB1Combined` (Section 6,
lines 937–943). -/
theorem puzzleAxB1Combined_equiv {M : TwoSortedStructure.{0, v, w} PuzzleSym}
    (h3 : SatisfiesAll M puzzleAx3.universalClosure) :
    SatisfiesAll M puzzleAx4.universalClosure ↔
      SatisfiesAll M puzzleAxB1Combined.universalClosure := by
  have h02 : (⟨0⟩ : IntVar) ≠ ⟨2⟩ := by simp
  have h03 : (⟨0⟩ : IntVar) ≠ ⟨3⟩ := by simp
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by simp
  have h13 : (⟨1⟩ : IntVar) ≠ ⟨3⟩ := by simp
  have h23 : (⟨2⟩ : IntVar) ≠ ⟨3⟩ := by simp
  have h3' : ∀ (ρ : Valuation M) (a : M.IntDom),
      M.pred .possiblyEasy [M.coeInt a] ↔
        ∃ j k : M.IntDom, M.pred .b0 [M.coeInt j, M.coeInt k] ∧
          M.coeInt a = M.coeInt (M.arith .add j k) ∧
          ¬ M.pred .puzzling0 [M.coeInt (M.arith .mul j k)] := fun ρ a => by
    have hinst := satisfies_puzzleAx3_iff.mp
      ((satisfies_universalClosure_iff.mp (h3 ρ)) (ρ.updateInt ⟨0⟩ a))
    simpa [Valuation.updateInt_self] using hinst
  have hcomb : ∀ ρ' : Valuation M, Satisfies M ρ' puzzleAxB1Combined ↔
      (M.pred .b1 [M.coeInt (ρ'.int ⟨0⟩), M.coeInt (ρ'.int ⟨1⟩)] ↔
        M.pred .b0 [M.coeInt (ρ'.int ⟨0⟩), M.coeInt (ρ'.int ⟨1⟩)] ∧
        ¬ ∃ j k : M.IntDom, M.pred .b0 [M.coeInt j, M.coeInt k] ∧
          M.coeInt (M.arith .add (ρ'.int ⟨0⟩) (ρ'.int ⟨1⟩)) = M.coeInt (M.arith .add j k) ∧
          ¬ M.pred .puzzling0 [M.coeInt (M.arith .mul j k)]) := fun ρ' => by
    simp only [puzzleAxB1Combined, Formula.existsInts_cons, Formula.existsInts_nil,
      satisfies_iff, satisfies_atom, satisfies_conj, satisfies_neg, satisfies_existsInt,
      satisfies_eq, List.map_cons, List.map_nil, evalGenTerm_ofInt, evalIntTerm_var,
      evalIntTerm_binOp, Valuation.updateInt_of_ne _ h03, Valuation.updateInt_of_ne _ h02,
      Valuation.updateInt_of_ne _ h13, Valuation.updateInt_of_ne _ h12,
      Valuation.updateInt_of_ne _ h23, Valuation.updateInt_self]
  constructor
  · intro h4 ρ
    rw [satisfies_universalClosure_iff]
    intro ρ'
    have hinst := satisfies_puzzleAx4_iff.mp ((satisfies_universalClosure_iff.mp (h4 ρ)) ρ')
    rw [hcomb, hinst, h3' ρ' (M.arith .add (ρ'.int ⟨0⟩) (ρ'.int ⟨1⟩))]
  · intro hc ρ
    rw [satisfies_universalClosure_iff]
    intro ρ'
    have hinst := (hcomb ρ').mp ((satisfies_universalClosure_iff.mp (hc ρ)) ρ')
    rw [satisfies_puzzleAx4_iff, hinst, h3' ρ' (M.arith .add (ρ'.int ⟨0⟩) (ρ'.int ⟨1⟩))]

end Papers.arxiv_2305_15360
