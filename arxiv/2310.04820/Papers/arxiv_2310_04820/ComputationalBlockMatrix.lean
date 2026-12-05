module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MultinomialLucas
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2310_04820.ComputationalEvaluators
public import Papers.arxiv_2310_04820.PolynomialRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Bitmask Evaluators and Block-Matrix Coefficient Equivalence for `bchDiffPoly`

This module establishes the soundness of the decidable bit-level submask/enumerator helpers in
`ComputationalEvaluators`, the exact combinatorial characterization of nonzero entries of
`bchDiffPoly n ^ (2 ^ t - 1)` over `ZMod 2`, and the `P × P` block matrix `blockMatrix n P A`
along with its transpose symmetry `blockMatrix n P (n * (P - 1) - A) = (blockMatrix n P A)ᵀ`.

## Main declarations

- `choose_mod_two_eq_one_iff`, `pow2Fast_eq`, `allSubmasks_true`, `testBit_bitJoin_add`,
  `testBit_bitJoin_lt`: Lucas modulo-2 binomial criterion, `allSubmasks` soundness, and
  `bitJoin` bit-indexing laws.
- `coeff_bchDiffPoly_pow_eq_one_iff`, `blockEntry_eq_true_iff_coeff`: exact equivalence between
  `blockEntry n P A i j` and non-zero entries of `bchDiffPoly n ^ (P - 1)` when `P = 2 ^ t ≤ 128`,
  `t ≥ 1`, `n ≤ 13`, and `i, j < P`.
- `blockMatrix`, `blockMatrix_def`, `blockMatrix_apply`, `blockMatrix_apply_eq_one_iff`:
  the `P × P` binary matrix of entries at sum `i₁ + n * i₂ = A`.
- `blockMatrix_transpose`, `rank_blockMatrix_symm`: transpose and rank symmetry under
  `A ↦ n * (P - 1) - A`.

## Source correspondence

Supports `main.tex` (`arXiv:2310.04820v1`), Section 5 (L876–900).
-/

public section

namespace Papers.arxiv_2310_04820

open Finset Matrix

/-! ### 1. Bitwise Submask Soundness and `bitJoin` Laws -/

private lemma ble_bit_iff_testBit (a b k : ℕ) :
    Nat.ble ((a / 2 ^ k) % 2) ((b / 2 ^ k) % 2) = true ↔
      (a.testBit k = true → b.testBit k = true) := by
  have ha : (a / 2 ^ k) % 2 = (a.testBit k).toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hb : (b / 2 ^ k) % 2 = (b.testBit k).toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Nat.ble_eq, ha, hb]
  cases a.testBit k <;> cases b.testBit k <;> decide

private lemma submask4_iff {a b : ℕ} (ha : a < 16) (hb : b < 16) :
    submask4 a b = true ↔ ∀ k < 4, a.testBit k = true → b.testBit k = true := by
  have h0 : Nat.ble (a % 2) (b % 2) = true ↔ (a.testBit 0 = true → b.testBit 0 = true) := by
    simpa using ble_bit_iff_testBit a b 0
  have h1 : Nat.ble ((a / 2) % 2) ((b / 2) % 2) = true ↔
      (a.testBit 1 = true → b.testBit 1 = true) := by
    simpa using ble_bit_iff_testBit a b 1
  have h2 : Nat.ble ((a / 4) % 2) ((b / 4) % 2) = true ↔
      (a.testBit 2 = true → b.testBit 2 = true) := by
    simpa using ble_bit_iff_testBit a b 2
  have h3 : Nat.ble ((a / 8) % 2) ((b / 8) % 2) = true ↔
      (a.testBit 3 = true → b.testBit 3 = true) := by
    simpa using ble_bit_iff_testBit a b 3
  have _ := ha
  have _ := hb
  rw [submask4_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h0, h1, h2, h3]
  constructor
  · rintro ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ k hk
    interval_cases k <;> assumption
  · intro h
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩

private lemma submask7_iff {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    submask7 a b = true ↔ Nat.CarrylessAddLe a 0 b := by
  have ha0 : a % 16 < 16 := Nat.mod_lt a (by decide)
  have hb0 : b % 16 < 16 := Nat.mod_lt b (by decide)
  have ha1 : a / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have hb1 : b / 16 < 16 := Nat.div_lt_of_lt_mul (by omega)
  rw [submask7_def, Bool.and_eq_true, Bool.and_eq_true, submask4_iff ha0 hb0, submask4_iff ha1 hb1,
    Nat.carrylessAddLe_zero_right]
  have htb_lo : ∀ x k, k < 4 → (x % 16).testBit k = x.testBit k := fun x k hk ↦ by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have htb_hi : ∀ x k, k < 4 → (x / 16).testBit k = x.testBit (k + 4) := fun x k _ ↦ by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_div_two_pow, add_comm]
  constructor
  · rintro ⟨⟨_, hlo⟩, hhi⟩ k hka
    by_cases hk8 : k < 8
    · by_cases hk4 : k < 4
      · rw [← htb_lo a k hk4] at hka; rw [← htb_lo b k hk4]; exact hlo k hk4 hka
      · have hk' : k - 4 < 4 := by omega
        have heq : k - 4 + 4 = k := by omega
        rw [← heq, ← htb_hi a (k - 4) hk'] at hka
        rw [← heq, ← htb_hi b (k - 4) hk']
        exact hhi (k - 4) hk' hka
    · have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)] at hka
      exact Bool.noConfusion hka
  · intro h
    refine ⟨⟨by simpa using (ble_bit_iff_testBit a b 0).mpr (h 0), fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
    · rw [htb_lo a k hk, htb_lo b k hk]; exact h k
    · rw [htb_hi a k hk, htb_hi b k hk]; exact h (k + 4)

private lemma submask11_iff {a b : ℕ} (ha : a < 4096) (hb : b < 4096) :
    submask11 a b = true ↔ Nat.CarrylessAddLe a 0 b := by
  have ha0 : a % 16 < 16 := Nat.mod_lt a (by decide)
  have hb0 : b % 16 < 16 := Nat.mod_lt b (by decide)
  have ha1 : (a / 16) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hb1 : (b / 16) % 16 < 16 := Nat.mod_lt _ (by decide)
  have ha2 : a / 256 < 16 := Nat.div_lt_of_lt_mul (by omega)
  have hb2 : b / 256 < 16 := Nat.div_lt_of_lt_mul (by omega)
  rw [submask11_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    submask4_iff ha0 hb0, submask4_iff ha1 hb1, submask4_iff ha2 hb2,
    Nat.carrylessAddLe_zero_right]
  have htb0 : ∀ x k, k < 4 → (x % 16).testBit k = x.testBit k := fun x k hk ↦ by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
  have htb1 : ∀ x k, k < 4 → ((x / 16) % 16).testBit k = x.testBit (k + 4) := fun x k hk ↦ by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
      Nat.testBit_div_two_pow, add_comm]
  have htb2 : ∀ x k, k < 4 → (x / 256).testBit k = x.testBit (k + 8) := fun x k _ ↦ by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_div_two_pow, add_comm]
  constructor
  · rintro ⟨⟨⟨_, h0⟩, h1⟩, h2⟩ k hka
    by_cases hk12 : k < 12
    · by_cases hk4 : k < 4
      · rw [← htb0 a k hk4] at hka; rw [← htb0 b k hk4]; exact h0 k hk4 hka
      · by_cases hk8 : k < 8
        · have hk' : k - 4 < 4 := by omega
          have heq : k - 4 + 4 = k := by omega
          rw [← heq, ← htb1 a (k - 4) hk'] at hka
          rw [← heq, ← htb1 b (k - 4) hk']
          exact h1 (k - 4) hk' hka
        · have hk' : k - 8 < 4 := by omega
          have heq : k - 8 + 8 = k := by omega
          rw [← heq, ← htb2 a (k - 8) hk'] at hka
          rw [← heq, ← htb2 b (k - 8) hk']
          exact h2 (k - 8) hk' hka
    · have hpow : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)] at hka
      exact Bool.noConfusion hka
  · intro h
    refine ⟨⟨⟨by simpa using (ble_bit_iff_testBit a b 0).mpr (h 0), fun k hk ↦ ?_⟩,
        fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
    · rw [htb0 a k hk, htb0 b k hk]; exact h k
    · rw [htb1 a k hk, htb1 b k hk]; exact h (k + 4)
    · rw [htb2 a k hk, htb2 b k hk]; exact h (k + 8)

/-- Equivalence between `b.choose a % 2 = 1` and `Nat.CarrylessAddLe a 0 b`. -/
theorem choose_mod_two_eq_one_iff {a b : ℕ} :
    b.choose a % 2 = 1 ↔ Nat.CarrylessAddLe a 0 b := by
  by_cases hab : a ≤ b
  · have htr : Nat.multinomial (Finset.univ : Finset (Fin 3)) ![a, 0, b - (a + 0)] =
        b.choose a := by
      have hfac := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) ![a, 0, b - (a + 0)]
      have hsum : ∑ i : Fin 3, ![a, 0, b - (a + 0)] i = b := by
        simp [Fin.sum_univ_three]; omega
      have hprod :
          (∏ i : Fin 3, (![a, 0, b - (a + 0)] i).factorial) = a.factorial * (b - a).factorial := by
        simp [Fin.prod_univ_three]
      rw [hsum, hprod, ← Nat.choose_mul_factorial_mul_factorial hab] at hfac
      have hpos : 0 < a.factorial * (b - a).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq :
          a.factorial * (b - a).factorial * Nat.multinomial Finset.univ ![a, 0, b - (a + 0)] =
            a.factorial * (b - a).factorial * b.choose a := by
        calc a.factorial * (b - a).factorial * Nat.multinomial Finset.univ ![a, 0, b - (a + 0)]
            = b.choose a * a.factorial * (b - a).factorial := hfac
          _ = a.factorial * (b - a).factorial * b.choose a := by ring
      exact Nat.mul_left_cancel hpos heq
    constructor
    · intro hmod
      rw [Nat.carrylessAddLe_iff_multinomial_mod_two]
      exact ⟨by omega, by rwa [htr]⟩
    · intro hcal
      have h := (Nat.carrylessAddLe_iff_multinomial_mod_two a 0 b).mp hcal
      rw [htr] at h
      exact h.2
  · constructor
    · intro hmod
      rw [Nat.choose_eq_zero_of_lt (by omega)] at hmod
      omega
    · intro hcal
      exact absurd hcal.left_le hab

/-- Exact power-of-two formula `pow2Fast d = 2 ^ d`. -/
theorem pow2Fast_eq : ∀ d : ℕ, pow2Fast d = 2 ^ d
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | n + 12 => by
    change 2 * pow2Fast (n + 11) = 2 ^ (n + 12)
    rw [pow2Fast_eq (n + 11)]
    exact (pow_succ' 2 (n + 11)).symm

private lemma allSubmasks_eq_true_iff (d a cur : ℕ) (p : ℕ → Bool) :
    allSubmasks a p d cur = true ↔
      ∀ x : ℕ, x < 2 ^ d → Nat.CarrylessAddLe x 0 a → p (cur + x) = true := by
  induction d generalizing cur with
  | zero =>
    simp only [allSubmasks_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro hp x hx _
      subst hx
      simpa using hp
    · intro h
      simpa using h 0 rfl (Nat.carrylessAddLe_zero_left.mpr fun _ h0 ↦ by simp at h0)
  | succ d ih =>
    rw [allSubmasks_succ, Bool.and_eq_true, ih cur, pow2Fast_eq]
    have hmod_bit : (a / 2 ^ d) % 2 = 1 ↔ a.testBit d = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
    have hsplit : ∀ x : ℕ, x < 2 ^ (d + 1) →
        (x < 2 ^ d ∧ x / 2 ^ d = 0 ∧ x % 2 ^ d = x) ∨
          (2 ^ d ≤ x ∧ x - 2 ^ d < 2 ^ d ∧ x / 2 ^ d = 1 ∧ x % 2 ^ d = x - 2 ^ d) := by
      intro x hx
      by_cases hx' : x < 2 ^ d
      · exact Or.inl ⟨hx', Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx'⟩
      · have hle : 2 ^ d ≤ x := Nat.le_of_not_lt hx'
        have hsub : x - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hx; omega
        have hdiv : x / 2 ^ d = 1 := by
          rw [show x = 1 * 2 ^ d + (x - 2 ^ d) by omega, Nat.one_mul, Nat.add_comm,
            Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hsub]
        have hmod : x % 2 ^ d = x - 2 ^ d := by
          have hx' : x = (x - 2 ^ d) + 2 ^ d := by omega
          conv_lhs => rw [hx']
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hsub
        exact Or.inr ⟨hle, hsub, hdiv, hmod⟩
    have hcal_bit : ∀ x : ℕ, x < 2 ^ d →
        (Nat.CarrylessAddLe (2 ^ d + x) 0 a ↔
          a.testBit d = true ∧ Nat.CarrylessAddLe x 0 a) := by
      intro x hx
      rw [Nat.carrylessAddLe_zero_right, Nat.carrylessAddLe_zero_right]
      constructor
      · intro h
        refine ⟨h d ?_, fun k hk ↦ h k ?_⟩
        · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff,
            Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hx]
        · by_cases hkd : k < d
          · have htb : (2 ^ d + x).testBit k = x.testBit k := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have hdiv : 2 ^ k ∣ 2 ^ d := Nat.pow_dvd_pow 2 hkd.le
              have h2 : 2 ^ d / 2 ^ k = 2 ^ (d - k) := Nat.pow_div hkd.le (by decide)
              have h2e : 2 ∣ 2 ^ (d - k) := dvd_pow_self 2 (by omega)
              rw [Nat.add_div_of_dvd_right hdiv, h2]
              rcases h2e with ⟨q, hq⟩
              rw [hq, Nat.mul_add_mod]
            rwa [htb]
          · have hlt : 2 ^ d ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hkd)
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hlt)] at hk
            exact Bool.noConfusion hk
      · rintro ⟨had, h⟩ k hk
        by_cases hkd : k < d
        · have htb : (2 ^ d + x).testBit k = x.testBit k := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : 2 ^ k ∣ 2 ^ d := Nat.pow_dvd_pow 2 hkd.le
            have h2 : 2 ^ d / 2 ^ k = 2 ^ (d - k) := Nat.pow_div hkd.le (by decide)
            have h2e : 2 ∣ 2 ^ (d - k) := dvd_pow_self 2 (by omega)
            rw [Nat.add_div_of_dvd_right hdiv, h2]
            rcases h2e with ⟨q, hq⟩
            rw [hq, Nat.mul_add_mod]
          rw [htb] at hk
          exact h k hk
        · by_cases heq : k = d
          · subst heq; exact had
          · have hlt : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            have hsum_lt : 2 ^ d + x < 2 ^ (d + 1) := by rw [pow_succ']; omega
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hsum_lt hlt)] at hk
            exact Bool.noConfusion hk
    constructor
    · rintro ⟨h0, h1⟩ x hx hcal
      rcases hsplit x hx with ⟨hx', _, _⟩ | ⟨hle, hsub, _, _⟩
      · exact h0 x hx' hcal
      · have hx_eq : x = 2 ^ d + (x - 2 ^ d) := (Nat.add_sub_of_le hle).symm
        rw [hx_eq] at hcal
        obtain ⟨had, hcal'⟩ := (hcal_bit (x - 2 ^ d) hsub).mp hcal
        have hbit : ((a / 2 ^ d) % 2 == 1) = true := by
          simpa [beq_iff_eq] using hmod_bit.mpr had
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbit hn), ih (cur + 2 ^ d)] at h1
        have hres := h1 (x - 2 ^ d) hsub hcal'
        simpa only [← Nat.add_assoc, show cur + 2 ^ d + (x - 2 ^ d) = cur + x by omega] using hres
    · intro h
      refine ⟨fun x hx hcal ↦ h x (lt_trans hx (Nat.pow_lt_pow_right (by decide) (by omega))) hcal,
        ?_⟩
      by_cases hbit : ((a / 2 ^ d) % 2 == 1) = true
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hbit hn), ih (cur + 2 ^ d)]
        have had : a.testBit d = true := hmod_bit.mp (by simpa [beq_iff_eq] using hbit)
        intro x hx hcal
        have hsum_lt : 2 ^ d + x < 2 ^ (d + 1) := by rw [pow_succ']; omega
        have hcal' : Nat.CarrylessAddLe (2 ^ d + x) 0 a := (hcal_bit x hx).mpr ⟨had, hcal⟩
        have hres := h (2 ^ d + x) hsum_lt hcal'
        simpa only [Nat.add_assoc] using hres
      · simp [hbit]

/-- Soundness of `allSubmasks`: if `allSubmasks a p d 0 = true` and `x < 2 ^ d` satisfies
`Nat.CarrylessAddLe x 0 a`, then `p x = true`. -/
theorem allSubmasks_true {d a x : ℕ} {p : ℕ → Bool}
    (hall : allSubmasks a p d 0 = true) (hx : x < 2 ^ d) (hcal : Nat.CarrylessAddLe x 0 a) :
    p x = true := by
  simpa using (allSubmasks_eq_true_iff d a 0 p).mp hall x hx hcal

/-- Correctness of `bitJoin` at bit index `s + k`. -/
theorem testBit_bitJoin_add (s lo hi k : ℕ) (hlo : lo < 2 ^ s) :
    (bitJoin s lo hi).testBit (s + k) = hi.testBit k := by
  rw [bitJoin_def, Nat.shiftLeft_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_comm lo, Nat.mul_comm hi (2 ^ s),
    Nat.add_comm (2 ^ s * hi) lo, Nat.mul_comm (2 ^ s) hi,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Correctness of `bitJoin` at bit index `k < s`. -/
theorem testBit_bitJoin_lt (s lo hi k : ℕ) (hk : k < s) :
    (bitJoin s lo hi).testBit k = lo.testBit k := by
  rw [bitJoin_def, Nat.shiftLeft_eq, mul_comm hi (2 ^ s), Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  have hdvd : 2 ^ k ∣ 2 ^ s := Nat.pow_dvd_pow 2 hk.le
  have h2 : 2 ^ s / 2 ^ k = 2 ^ (s - k) := Nat.pow_div hk.le (by decide)
  rw [Nat.add_comm lo, Nat.add_div_of_dvd_right (dvd_mul_of_dvd_left hdvd hi),
    Nat.mul_comm (2 ^ s) hi, Nat.mul_div_assoc hi hdvd, h2]
  rcases dvd_pow_self 2 (by omega : s - k ≠ 0) with ⟨q, hq⟩
  rw [hq, mul_left_comm, Nat.mul_add_mod]

/-! ### 2. Exact Coefficient Formula for `bchDiffPoly n ^ (2 ^ t - 1)` over `ZMod 2` -/

private lemma polyExponentTuple_add (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ) :
    polyExponentTuple a₁ a₂ b₁ b₂ + polyExponentTuple c₁ c₂ d₁ d₂ =
      polyExponentTuple (a₁ + c₁) (a₂ + c₂) (b₁ + d₁) (b₂ + d₂) := by
  ext v
  fin_cases v <;> simp

private lemma single_zero_eq_polyExponentTuple (r : ℕ) :
    Finsupp.single (0 : Fin 4) r = polyExponentTuple r 0 0 0 := by
  ext v; fin_cases v <;> simp

private lemma single_one_eq_polyExponentTuple (s : ℕ) :
    Finsupp.single (1 : Fin 4) s = polyExponentTuple 0 s 0 0 := by
  ext v; fin_cases v <;> simp

private lemma single_two_eq_polyExponentTuple (r : ℕ) :
    Finsupp.single (2 : Fin 4) r = polyExponentTuple 0 0 r 0 := by
  ext v; fin_cases v <;> simp

private lemma single_three_eq_polyExponentTuple (s : ℕ) :
    Finsupp.single (3 : Fin 4) s = polyExponentTuple 0 0 0 s := by
  ext v; fin_cases v <;> simp

private lemma x_add_y_pow_zmod2 (n e : ℕ) :
    ((MvPolynomial.X (0 : Fin 4) + MvPolynomial.X 2 : MvPolynomial (Fin 4) (ZMod 2)) ^ (n * e)) =
      ∑ r ∈ Finset.range (n * e + 1),
        (((n * e).choose r : ℕ) : ZMod 2) •
          MvPolynomial.monomial (polyExponentTuple r 0 (n * e - r) 0) 1 := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hX0 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) (ZMod 2)) ^ r =
      MvPolynomial.monomial (polyExponentTuple r 0 0 0) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, single_zero_eq_polyExponentTuple]
  have hX2 : (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) (ZMod 2)) ^ (n * e - r) =
      MvPolynomial.monomial (polyExponentTuple 0 0 (n * e - r) 0) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, single_two_eq_polyExponentTuple]
  rw [hX0, hX2, MvPolynomial.monomial_mul_monomial, mul_one, polyExponentTuple_add]
  simp only [Nat.add_zero, Nat.zero_add]
  rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Exact characterization of the coefficient of `x₁^{i₁} x₂^{i₂} y₁^{j₁} y₂^{j₂}` in
`bchDiffPoly n ^ (P - 1)` over `ZMod 2` when `P = 2 ^ t` (`t ≥ 1`). -/
theorem coeff_bchDiffPoly_pow_eq_one_iff {n P t : ℕ} (_ht : 1 ≤ t) (hP : P = 2 ^ t)
    (i₁ i₂ j₁ j₂ : ℕ) :
    (bchDiffPoly n ^ (P - 1)).coeff (polyExponentTuple i₁ i₂ j₁ j₂) = 1 ↔
      i₂ + j₂ ≤ P - 1 ∧ Nat.CarrylessAddLe i₂ 0 (i₂ + j₂) ∧
        i₁ + j₁ = n * (P - 1 - i₂ - j₂) ∧
        Nat.CarrylessAddLe i₁ 0 (n * (P - 1 - i₂ - j₂)) := by
  have hPpos : 0 < P := by rw [hP]; exact Nat.two_pow_pos t
  have hPm_lt : P - 1 < 2 ^ t := by rw [hP]; exact Nat.sub_lt (Nat.two_pow_pos t) Nat.one_pos
  have hpow3 : bchDiffPoly n ^ (P - 1) =
      (((MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 4) (ZMod 2)) ^ n) +
        MvPolynomial.X 1 + MvPolynomial.X 3) ^ (P - 1) := by
    rw [bchDiffPoly_def]
  rw [hpow3, add_assoc]
  set A := (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 4) (ZMod 2)) ^ n
  set B := (MvPolynomial.X 1 + MvPolynomial.X 3 : MvPolynomial (Fin 4) (ZMod 2))
  rw [add_pow]
  have hsum_coeff :
      (∑ k ∈ Finset.range (P - 1 + 1),
          A ^ k * B ^ (P - 1 - k) * ((P - 1).choose k : MvPolynomial (Fin 4) (ZMod 2))).coeff
          (polyExponentTuple i₁ i₂ j₁ j₂) =
        ∑ k ∈ Finset.range (P - 1 + 1),
          (((P - 1).choose k : ℕ) : ZMod 2) *
            (A ^ k * B ^ (P - 1 - k)).coeff (polyExponentTuple i₁ i₂ j₁ j₂) := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm _ ((P - 1).choose k : MvPolynomial (Fin 4) (ZMod 2)),
      ← MvPolynomial.C_eq_natCast, MvPolynomial.coeff_C_mul]
  rw [hsum_coeff]
  have hterm : ∀ k ∈ Finset.range (P - 1 + 1),
      (A ^ k * B ^ (P - 1 - k)).coeff (polyExponentTuple i₁ i₂ j₁ j₂) =
        if P - 1 - k = i₂ + j₂ ∧ i₁ + j₁ = n * k then
          (((i₂ + j₂).choose i₂ : ℕ) : ZMod 2) * (((n * k).choose i₁ : ℕ) : ZMod 2)
        else 0 := by
    intro k hk
    have hk_le : k ≤ P - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hAk : A ^ k = ∑ r ∈ Finset.range (n * k + 1),
        (((n * k).choose r : ℕ) : ZMod 2) •
          MvPolynomial.monomial (polyExponentTuple r 0 (n * k - r) 0) 1 := by
      dsimp [A]; rw [← pow_mul]; exact x_add_y_pow_zmod2 n k
    have hBk : B ^ (P - 1 - k) = ∑ s ∈ Finset.range (P - 1 - k + 1),
        (((P - 1 - k).choose s : ℕ) : ZMod 2) •
          MvPolynomial.monomial (polyExponentTuple 0 s 0 (P - 1 - k - s)) 1 := by
      dsimp [B]
      rw [add_pow]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hX1 : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) (ZMod 2)) ^ s =
          MvPolynomial.monomial (polyExponentTuple 0 s 0 0) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, single_one_eq_polyExponentTuple]
      have hX3 : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) (ZMod 2)) ^ (P - 1 - k - s) =
          MvPolynomial.monomial (polyExponentTuple 0 0 0 (P - 1 - k - s)) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, single_three_eq_polyExponentTuple]
      rw [hX1, hX3, MvPolynomial.monomial_mul_monomial, mul_one, polyExponentTuple_add]
      simp only [Nat.add_zero, Nat.zero_add]
      rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hAk, hBk, Finset.sum_mul]
    simp only [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hcell : ∀ r s : ℕ,
        (((n * k).choose r : ZMod 2) •
            MvPolynomial.monomial (polyExponentTuple r 0 (n * k - r) 0) (1 : ZMod 2) *
          (((P - 1 - k).choose s : ZMod 2) •
            MvPolynomial.monomial (polyExponentTuple 0 s 0 (P - 1 - k - s)) (1 : ZMod 2))).coeff
            (polyExponentTuple i₁ i₂ j₁ j₂) =
          if polyExponentTuple r s (n * k - r) (P - 1 - k - s) =
              polyExponentTuple i₁ i₂ j₁ j₂ then
            (((P - 1 - k).choose s : ℕ) : ZMod 2) * (((n * k).choose r : ℕ) : ZMod 2)
          else 0 := by
      intro r s
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, MvPolynomial.monomial_mul_monomial, mul_one,
        polyExponentTuple_add]
      simp only [Nat.add_zero, Nat.zero_add, MvPolynomial.coeff_monomial]
      split_ifs <;> simp [smul_eq_mul, mul_comm]
    have hsum_cell :
        (∑ r ∈ Finset.range (n * k + 1), ∑ s ∈ Finset.range (P - 1 - k + 1),
          (((n * k).choose r : ZMod 2) •
              MvPolynomial.monomial (polyExponentTuple r 0 (n * k - r) 0) (1 : ZMod 2) *
            (((P - 1 - k).choose s : ZMod 2) •
              MvPolynomial.monomial (polyExponentTuple 0 s 0 (P - 1 - k - s)) (1 : ZMod 2))).coeff
              (polyExponentTuple i₁ i₂ j₁ j₂)) =
          ∑ r ∈ Finset.range (n * k + 1), ∑ s ∈ Finset.range (P - 1 - k + 1),
            if polyExponentTuple r s (n * k - r) (P - 1 - k - s) =
                polyExponentTuple i₁ i₂ j₁ j₂ then
              (((P - 1 - k).choose s : ℕ) : ZMod 2) * (((n * k).choose r : ℕ) : ZMod 2)
            else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hcell r s
    rw [hsum_cell]
    have hmatch : ∀ r s, (polyExponentTuple r s (n * k - r) (P - 1 - k - s) =
        polyExponentTuple i₁ i₂ j₁ j₂) ↔
        (r = i₁ ∧ s = i₂ ∧ n * k - r = j₁ ∧ P - 1 - k - s = j₂) := by
      intro r s
      constructor
      · intro h
        have h0 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
        have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h
        have h2 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 3) h
        simp only [polyExponentTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
        exact ⟨h0, h1, h2, h3⟩
      · rintro ⟨rfl, rfl, h2, h3⟩
        rw [h2, h3]
    split_ifs with hc
    · rcases hc with ⟨hk2, hk1⟩
      have hi1 : i₁ ∈ Finset.range (n * k + 1) := Finset.mem_range.mpr (by omega)
      have hi2 : i₂ ∈ Finset.range (P - 1 - k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single i₂]
        · have heq : polyExponentTuple i₁ i₂ (n * k - i₁) (P - 1 - k - i₂) =
              polyExponentTuple i₁ i₂ j₁ j₂ := by
            rw [(hmatch i₁ i₂).mpr ⟨rfl, rfl, by omega, by omega⟩]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd heq hn), hk2]
        · intro s _ hs_ne
          have hne : polyExponentTuple i₁ s (n * k - i₁) (P - 1 - k - s) ≠
              polyExponentTuple i₁ i₂ j₁ j₂ := by
            intro heq; exact hs_ne ((hmatch i₁ s).mp heq).2.1
          exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hne
        · intro hi2'; exact absurd hi2 hi2'
      · intro r _ hr_ne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : polyExponentTuple r s (n * k - r) (P - 1 - k - s) ≠
            polyExponentTuple i₁ i₂ j₁ j₂ := by
          intro heq; exact hr_ne ((hmatch r s).mp heq).1
        exact ite_eq_right_iff.mpr fun hp ↦ absurd hp hne
      · intro hi1'; exact absurd hi1 hi1'
    · refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦ ?_
      have hr_le : r ≤ n * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hs_le : s ≤ P - 1 - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      by_cases heq : polyExponentTuple r s (n * k - r) (P - 1 - k - s) =
          polyExponentTuple i₁ i₂ j₁ j₂
      · obtain ⟨rfl, rfl, h2, h3⟩ := (hmatch r s).mp heq
        exfalso; apply hc; exact ⟨by omega, by omega⟩
      · exact ite_eq_right_iff.mpr fun hp ↦ absurd hp heq
  have hsum_simp :
      ∑ k ∈ Finset.range (P - 1 + 1),
          (((P - 1).choose k : ℕ) : ZMod 2) *
            (A ^ k * B ^ (P - 1 - k)).coeff (polyExponentTuple i₁ i₂ j₁ j₂) =
        if h : i₂ + j₂ ≤ P - 1 ∧ i₁ + j₁ = n * (P - 1 - i₂ - j₂) then
          ((((P - 1).choose (P - 1 - i₂ - j₂) : ℕ) : ZMod 2) *
            (((i₂ + j₂).choose i₂ : ℕ) : ZMod 2) *
            (((n * (P - 1 - i₂ - j₂)).choose i₁ : ℕ) : ZMod 2))
        else 0 := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hterm k hk]]
    split_ifs with hc
    · let k₀ := P - 1 - i₂ - j₂
      have hk₀_mem : k₀ ∈ Finset.range (P - 1 + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single k₀]
      · have hc' : P - 1 - k₀ = i₂ + j₂ ∧ i₁ + j₁ = n * k₀ := ⟨by omega, hc.2⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc' hn), mul_assoc]
      · intro k hk hne
        have hk_le : k ≤ P - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnot : ¬ (P - 1 - k = i₂ + j₂ ∧ i₁ + j₁ = n * k) := by
          rintro ⟨h1, _⟩; exact hne (by omega)
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), mul_zero]
      · intro hk₀'; exact absurd hk₀_mem hk₀'
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ P - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hnot : ¬ (P - 1 - k = i₂ + j₂ ∧ i₁ + j₁ = n * k) := by
        rintro ⟨h1, h2⟩; apply hc; refine ⟨by omega, ?_⟩
        rwa [show P - 1 - i₂ - j₂ = k by omega]
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), mul_zero]
  rw [hsum_simp]
  have hzmod2_eq_one : ∀ m : ℕ, (m : ZMod 2) = 1 ↔ m % 2 = 1 := by
    intro m
    rw [← ZMod.val_natCast 2 m]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, hm] at hv
        exact absurd hv (by decide)
      · intro h; rw [ZMod.val_natCast, hm] at h; exact absurd h (by decide)
    · constructor
      · intro _; exact hm
      · intro _
        have hv : (m : ZMod 2).val = 1 := by rw [ZMod.val_natCast, hm]
        simpa [hv] using (ZMod.natCast_zmod_val (m : ZMod 2)).symm
  have hchoose_all_ones : ∀ k ≤ P - 1, ((P - 1).choose k : ZMod 2) = 1 := by
    intro k hk
    rw [hzmod2_eq_one, choose_mod_two_eq_one_iff, Nat.carrylessAddLe_zero_right]
    intro bit hbit
    have hblt : bit < t := by
      by_contra hge
      have hpow : 2 ^ t ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
      rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt hk (lt_of_lt_of_le hPm_lt hpow))] at hbit
      exact Bool.noConfusion hbit
    rw [hP, Nat.testBit_two_pow_sub_one]
    simp [hblt]
  split_ifs with hc
  · have h1 : (((P - 1).choose (P - 1 - i₂ - j₂) : ℕ) : ZMod 2) = 1 :=
      hchoose_all_ones _ (by omega)
    rw [h1, one_mul]
    have hmul_one : ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
    rw [hmul_one, hzmod2_eq_one, hzmod2_eq_one, choose_mod_two_eq_one_iff,
      choose_mod_two_eq_one_iff]
    exact ⟨fun ⟨h2, h1'⟩ ↦ ⟨hc.1, h2, hc.2, h1'⟩, fun ⟨_, h2, _, h1'⟩ ↦ ⟨h2, h1'⟩⟩
  · simp only [zero_ne_one, false_iff]
    rintro ⟨hsum, _, hdeg, _⟩
    exact hc ⟨hsum, hdeg⟩

/-- Exact equivalence between `blockEntry n P A i j` and non-vanishing of the coefficient of
`x₁^{i₁} x₂^{i₂} y₁^{j₁} y₂^{j₂}` in `bchDiffPoly n ^ (P - 1)` when `i₁ = A - n * i`,
`j₁ = n * (P - 1 - i - j) - i₁`, `P = 2 ^ t ≤ 128`, `n ≤ 13`, `t ≥ 1`. -/
theorem blockEntry_eq_true_iff_coeff {n P t A i j : ℕ} (ht : 1 ≤ t) (hP : P = 2 ^ t)
    (hPle : P ≤ 128) (hn : n ≤ 13) (hA : A ≤ n * (P - 1)) (hi : i < P) (hj : j < P) :
    blockEntry n P A i j = true ↔
      n * i ≤ A ∧ n * j ≤ n * (P - 1) - A ∧
        (bchDiffPoly n ^ (P - 1)).coeff
          (polyExponentTuple (A - n * i) i (n * (P - 1 - i - j) - (A - n * i)) j) = 1 := by
  rw [blockEntry_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Nat.ble_eq, Nat.ble_eq, Nat.ble_eq]
  have hi_lt : i < 256 := lt_of_lt_of_le hi (by omega)
  have hij_lt : i + j < 256 := by omega
  have hsub7 := submask7_iff hi_lt hij_lt
  have hW_lt : n * (P - 1) < 4096 := by
    have hp1 : P - 1 ≤ 127 := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul hn hp1) (by decide)
  constructor
  · rintro ⟨⟨⟨⟨hni, hnj⟩, hij⟩, hs7⟩, hs11⟩
    have hrem_lt : A - n * i < 4096 := lt_of_le_of_lt (Nat.sub_le A (n * i) |>.trans hA) hW_lt
    have htot_lt : n * (P - 1 - i - j) < 4096 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left n (by omega : P - 1 - i - j ≤ P - 1)) hW_lt
    have hcal1 := (submask11_iff hrem_lt htot_lt).mp hs11
    have hrem_le : A - n * i ≤ n * (P - 1 - i - j) := hcal1.left_le
    refine ⟨hni, hnj, (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ i _ j).mpr
      ⟨hij, hsub7.mp hs7, by omega, hcal1⟩⟩
  · rintro ⟨hni, hnj, hcoeff⟩
    obtain ⟨hij, hcal2, _, hcal1⟩ := (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ i _ j).mp hcoeff
    have hrem_lt : A - n * i < 4096 := lt_of_le_of_lt (Nat.sub_le A (n * i) |>.trans hA) hW_lt
    have htot_lt : n * (P - 1 - i - j) < 4096 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left n (by omega : P - 1 - i - j ≤ P - 1)) hW_lt
    exact ⟨⟨⟨⟨hni, hnj⟩, hij⟩, hsub7.mpr hcal2⟩, (submask11_iff hrem_lt htot_lt).mpr hcal1⟩

/-! ### 3. Block Matrices and Transpose Symmetry -/

/-- The `P × P` block matrix `M_A` over `ZMod 2` extracted at diagonal sum `i₁ + n * i₂ = A`:
its `(i, j)`-entry is `1` iff `blockEntry n P A i.1 j.1 = true`. -/
def blockMatrix (n P A : ℕ) : Matrix (Fin P) (Fin P) (ZMod 2) :=
  Matrix.of fun i j ↦ if blockEntry n P A i.1 j.1 = true then 1 else 0

/-- Definitional expansion of `blockMatrix`. -/
theorem blockMatrix_def (n P A : ℕ) :
    blockMatrix n P A = Matrix.of fun i j ↦ if blockEntry n P A i.1 j.1 = true then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `blockMatrix`. -/
@[simp]
theorem blockMatrix_apply (n P A : ℕ) (i j : Fin P) :
    blockMatrix n P A i j = if blockEntry n P A i.1 j.1 = true then 1 else 0 := by
  rfl

/-- Characterization of nonzero entries of `blockMatrix`. -/
theorem blockMatrix_apply_eq_one_iff (n P A : ℕ) (i j : Fin P) :
    blockMatrix n P A i j = 1 ↔ blockEntry n P A i.1 j.1 = true := by
  rw [blockMatrix_apply]
  cases blockEntry n P A i.1 j.1 <;> decide

private lemma carrylessAddLe_sub_of_add {a b : ℕ} (h : Nat.CarrylessAddLe a 0 (a + b)) :
    Nat.CarrylessAddLe b 0 (a + b) := by
  have hm := (Nat.carrylessAddLe_iff_multinomial_mod_two a 0 (a + b)).mp h
  rw [Nat.carrylessAddLe_iff_multinomial_mod_two]
  refine ⟨Nat.le_add_left b a, ?_⟩
  have hmult : Nat.multinomial Finset.univ ![b, 0, a + b - (b + 0)] =
      Nat.multinomial Finset.univ ![a, 0, a + b - (a + 0)] := by
    have hspec1 := Nat.multinomial_spec Finset.univ ![a, 0, a + b - (a + 0)]
    have hspec2 := Nat.multinomial_spec Finset.univ ![b, 0, a + b - (b + 0)]
    have hs1 : ∑ k : Fin 3, ![a, 0, a + b - (a + 0)] k = a + b := by
      simp [Fin.sum_univ_three]
    have hs2 : ∑ k : Fin 3, ![b, 0, a + b - (b + 0)] k = a + b := by
      simp [Fin.sum_univ_three]; omega
    have hp1 : (∏ k : Fin 3, (![a, 0, a + b - (a + 0)] k).factorial) =
        a.factorial * b.factorial := by
      simp [Fin.prod_univ_three]
    have hp2 : (∏ k : Fin 3, (![b, 0, a + b - (b + 0)] k).factorial) =
        a.factorial * b.factorial := by
      simp [Fin.prod_univ_three, show a + b - b = a by omega, mul_comm]
    rw [hs1, hp1] at hspec1
    rw [hs2, hp2] at hspec2
    have hpos : 0 < a.factorial * b.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.mul_left_cancel hpos (hspec2.trans hspec1.symm)
  rw [hmult]
  exact hm.2

private lemma carrylessAddLe_sub_of_le {a c : ℕ} (hle : a ≤ c) (h : Nat.CarrylessAddLe a 0 c) :
    Nat.CarrylessAddLe (c - a) 0 c := by
  have hc : c = a + (c - a) := (Nat.add_sub_of_le hle).symm
  have h' : Nat.CarrylessAddLe a 0 (a + (c - a)) := hc ▸ h
  have hs := carrylessAddLe_sub_of_add h'
  have hsum : a + (c - a) = c := hc.symm
  rwa [hsum] at hs

/-- Symmetry under `A ↦ n * (P - 1) - A`: `blockMatrix n P (n * (P - 1) - A) = (blockMatrix n P A)ᵀ`
whenever `P = 2 ^ t ≤ 128`, `t ≥ 1`, `n ≤ 13`, and `A ≤ n * (P - 1)`. -/
theorem blockMatrix_transpose {n P t A : ℕ} (ht : 1 ≤ t) (hP : P = 2 ^ t)
    (hPle : P ≤ 128) (hn : n ≤ 13) (hA : A ≤ n * (P - 1)) :
    blockMatrix n P (n * (P - 1) - A) = (blockMatrix n P A)ᵀ := by
  have hiff_dir : ∀ (A₀ : ℕ) (i j : Fin P), A₀ ≤ n * (P - 1) →
      blockEntry n P (n * (P - 1) - A₀) i.1 j.1 = true →
      blockEntry n P A₀ j.1 i.1 = true := by
    intro A₀ i j hA₀ hbe
    rw [blockEntry_eq_true_iff_coeff ht hP hPle hn (Nat.sub_le _ _) i.2 j.2] at hbe
    rw [blockEntry_eq_true_iff_coeff ht hP hPle hn hA₀ j.2 i.2]
    rcases hbe with ⟨hni, hnj, hcf⟩
    have hnj' : n * j.1 ≤ A₀ := by omega
    obtain ⟨hij, hcal2, hdeg, hcal1⟩ := (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ _ _ _).mp hcf
    have hmul_sub : n * (P - 1 - i.1 - j.1) = n * (P - 1) - n * i.1 - n * j.1 := by
      rw [Nat.mul_sub, Nat.mul_sub]
    have hmul_sub' : n * (P - 1 - j.1 - i.1) = n * (P - 1) - n * j.1 - n * i.1 := by
      rw [Nat.mul_sub, Nat.mul_sub]
    have hcal1_le : n * (P - 1) - A₀ - n * i.1 ≤ n * (P - 1 - i.1 - j.1) := hcal1.left_le
    have hrem_eq : n * (P - 1 - j.1 - i.1) - (A₀ - n * j.1) = n * (P - 1) - A₀ - n * i.1 := by
      omega
    have hrem_eq' : n * (P - 1 - i.1 - j.1) - (n * (P - 1) - A₀ - n * i.1) = A₀ - n * j.1 := by
      omega
    have hcal2' : Nat.CarrylessAddLe j.1 0 (j.1 + i.1) := by
      rw [add_comm j.1 i.1]
      exact carrylessAddLe_sub_of_add hcal2
    have hcal1' : Nat.CarrylessAddLe (A₀ - n * j.1) 0 (n * (P - 1 - j.1 - i.1)) := by
      rw [show n * (P - 1 - j.1 - i.1) = n * (P - 1 - i.1 - j.1) by congr 1; omega, ← hrem_eq']
      exact carrylessAddLe_sub_of_le hcal1_le hcal1
    refine ⟨hnj', by omega, (coeff_bchDiffPoly_pow_eq_one_iff ht hP _ _ _ _).mpr
      ⟨by omega, hcal2', by omega, hcal1'⟩⟩
  ext i j
  rw [Matrix.transpose_apply, blockMatrix_apply, blockMatrix_apply]
  have hiff : blockEntry n P (n * (P - 1) - A) i.1 j.1 = true ↔
      blockEntry n P A j.1 i.1 = true := by
    constructor
    · exact hiff_dir A i j hA
    · intro h
      have hsub : n * (P - 1) - (n * (P - 1) - A) = A := Nat.sub_sub_self hA
      have h' : blockEntry n P (n * (P - 1) - (n * (P - 1) - A)) j.1 i.1 = true :=
        hsub.symm ▸ h
      exact hiff_dir (n * (P - 1) - A) j i (Nat.sub_le _ _) h'
  by_cases h1 : blockEntry n P (n * (P - 1) - A) i.1 j.1 = true
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 : blockEntry n P A j.1 i.1 ≠ true := fun hp ↦ h1 (hiff.mpr hp)
    simp [h1, h2]

/-- Rank symmetry for block matrices:
`(blockMatrix n P (n * (P - 1) - A)).rank = (blockMatrix n P A).rank`. -/
theorem rank_blockMatrix_symm {n P t A : ℕ} (ht : 1 ≤ t) (hP : P = 2 ^ t)
    (hPle : P ≤ 128) (hn : n ≤ 13) (hA : A ≤ n * (P - 1)) :
    (blockMatrix n P (n * (P - 1) - A)).rank = (blockMatrix n P A).rank := by
  rw [blockMatrix_transpose ht hP hPle hn hA, Matrix.rank_transpose]

end Papers.arxiv_2310_04820
