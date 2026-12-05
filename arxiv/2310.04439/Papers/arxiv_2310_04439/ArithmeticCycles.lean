module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04439.FibonacciCycles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic Progressions of Fibonacci Cycles of Type I and Type II

This module formalizes Sections 1.3, 6, and 7 of `arXiv:2310.04439v1` under standard Lean axioms:

* Section 6 (`s:arithFibonacci-i`): the odd-index d'Ocagne and Vajda lemmas (`lem:dOcagne`,
  `lem:odd-vadja`), the Type I arithmetic-progression identity and base-`b` digit-square step
  `S_b(x_1.x_0) = y_1.y_0|_b` for `b = F_{N + 1} + F_{N + 2} k` (`thm:arithfibcycle-i`), the
  shifted-pair space `PairsPlusArith` and map `psiPlusArith` (`thm:arith-psiplus`), and the
  arithmetic Fibonacci cycle theorem of Type I (`thm:arithFibonacci-i`) with exact terminal
  indices `(n, n + 1)` and `(n - 1, n)`.
* Section 7 (`s:arithFibonacci-ii`): the Type II Vajda and d'Ocagne helper lemmas (`e:lemma3`,
  `e:lemma4`), the Type II arithmetic-progression identity and base-`b` digit-square step
  `S_b(x_1.x_0) = y_1.y_0|_b` for `b = F_{N - 1} + F_{N - 2} k` (`thm:arithfibcycle-ii`), the
  shifted-pair space `PairsMinusArith` and map `psiMinusArith` (`thm:arith-psiminus`), and the
  arithmetic Fibonacci cycle theorem of Type II (`thm:arithFibonacci-ii`), distinguishing the
  `n = 2` fixed point from genuine cycles of length at least `2` for `3 ≤ n`.

## Main declarations

* `lem_dOcagne`, `lem_odd_vadja`: Section 6 Fibonacci identities (`eqn:odd-docagne`,
  `eqn:odd-vadja`).
* `thm_arithfibcycle_i_eq`, `thm_arithfibcycle_i`: Type I arithmetic-progression identity and
  base-`b` step (`thm:arithfibcycle-i`).
* `PairsPlusArith`, `psiPlusArith`, `psiPlusArith_bijective`, `PsiPlusArith`,
  `PsiPlusArith_injective`, `sumSqDigits_PsiPlusArith`, `thm_arith_psiplus`,
  `thm_arithFibonacci_i`: Type I shifted-pair dynamics and arithmetic cycles.
* `lem_arith_minus_vajda`, `lem_arith_minus_docagne`: Section 7 Fibonacci identities (`e:lemma3`,
  `e:lemma4`).
* `thm_arithfibcycle_ii_eq`, `thm_arithfibcycle_ii`: Type II arithmetic-progression identity and
  base-`b` step (`thm:arithfibcycle-ii`).
* `PairsMinusArith`, `psiMinusArith`, `psiMinusArith_bijective`, `PsiMinusArith`,
  `PsiMinusArith_injOn`, `sumSqDigits_PsiMinusArith`, `thm_arith_psiminus`,
  `thm_arithFibonacci_ii`, `arithFibonacci_ii_two_fixedPt`: Type II shifted-pair dynamics and
  arithmetic cycles.

## Source correspondence

Corresponds to Section 1.3 (`intro-arith`, lines 104–109), Section 6 (`s:arithFibonacci-i`, lines
686–788), and Section 7 (`s:arithFibonacci-ii`, lines 790–841) of `arXiv:2310.04439v1`.
-/

namespace Papers.arxiv_2310_04439

public section

/-! ### Section 6: Arithmetic progressions of Fibonacci cycles of type I -/

/-- **Lemma `lem:dOcagne` (`eqn:odd-docagne`, Section 6, line 708)**: For `N = 2n - 1` (`2 ≤ n`)
and `0 ≤ i ≤ n - 1`, `F_{N - 2i} F_{N + 1} = F_{N + 2} F_{N - 2i - 1} + F_{2i + 2}`. -/
theorem lem_dOcagne {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    Nat.fib (N - 2 * i) * Nat.fib (N + 1) =
      Nat.fib (N + 2) * Nat.fib (N - 2 * i - 1) + Nat.fib (2 * i + 2) := by
  dsimp only
  set N := 2 * n - 1
  have hdoc := fib_docagne_general (m := N + 1) (n := N - 2 * i - 1) (by omega)
  have h1 : N - 2 * i - 1 + 1 = N - 2 * i := by omega
  have h2 : N + 1 + 1 = N + 2 := by omega
  have h3 : N + 1 - (N - 2 * i - 1) = 2 * i + 2 := by omega
  have h4 : N - 2 * i - 1 = 2 * (n - 1 - i) := by omega
  have hev : (-1 : ℤ) ^ (2 * (n - 1 - i)) = 1 := by simp [pow_mul]
  rw [h1, h2, h3, h4, hev, one_mul] at hdoc
  rw [h4]
  zify
  linear_combination hdoc

/-- **Lemma `lem:odd-vadja` (`eqn:odd-vadja`, Section 6, line 725)**: For `N = 2n - 1` (`2 ≤ n`)
and `0 ≤ i ≤ n - 1`, `F_{N - 2i} F_{N + 1} = F_{N - i} F_{N - i + 1} + F_i F_{i + 1}`. -/
theorem lem_odd_vadja {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    Nat.fib (N - 2 * i) * Nat.fib (N + 1) =
      Nat.fib (N - i) * Nat.fib (N - i + 1) + Nat.fib i * Nat.fib (i + 1) := by
  dsimp only
  set N := 2 * n - 1
  have hv := fib_vajda (N - 2 * i) i (i + 1)
  have h1 : N - 2 * i + i = N - i := by omega
  have h2 : N - 2 * i + (i + 1) = N - i + 1 := by omega
  have h3 : N - 2 * i + i + (i + 1) = N + 1 := by omega
  have h4 : N - 2 * i = 2 * (n - 1 - i) + 1 := by omega
  have hodd : (-1 : ℤ) ^ (2 * (n - 1 - i) + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h3, h1, h2, h4, hodd] at hv
  rw [h4]
  zify
  linear_combination -hv

/-- Algebraic quadratic identity underlying **Theorem `thm:arithfibcycle-i`**: for `N = 2n - 1`
(`2 ≤ n`), `k : ℕ`, and `0 ≤ i ≤ n - 1`, `x_1^2 + x_0^2 = y_1 b + y_0`. -/
theorem thm_arithfibcycle_i_eq {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1) (k : ℕ) :
    let N := 2 * n - 1
    let b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
    let x₀ := Nat.fib i + Nat.fib (i + 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i + 1) * k
    let y₀ := Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) * k
    let y₁ := Nat.fib (N - (2 * i + 1)) + Nat.fib (N - 2 * i) * k
    x₁ ^ 2 + x₀ ^ 2 = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n - 1
  have h0_nat := thm_fibplus (show 1 ≤ n by omega) hi
  dsimp only at h0_nat
  have hmin : min i (N - i) = i := min_eq_left (by omega)
  rw [hmin] at h0_nat
  have h0 : (Nat.fib (N - i) : ℤ) ^ 2 + (Nat.fib i : ℤ) ^ 2 =
      (Nat.fib (N - (2 * i + 1)) : ℤ) * (Nat.fib (N + 1) : ℤ) +
        (Nat.fib (2 * i + 1) : ℤ) := by exact_mod_cast h0_nat
  have hdoc : (Nat.fib (N - 2 * i) : ℤ) * (Nat.fib (N + 1) : ℤ) =
      (Nat.fib (N + 2) : ℤ) * (Nat.fib (N - 2 * i - 1) : ℤ) +
        (Nat.fib (2 * i + 2) : ℤ) := by exact_mod_cast lem_dOcagne hn hi
  have hv : (Nat.fib (N - 2 * i) : ℤ) * (Nat.fib (N + 1) : ℤ) =
      (Nat.fib (N - i) : ℤ) * (Nat.fib (N - i + 1) : ℤ) +
        (Nat.fib i : ℤ) * (Nat.fib (i + 1) : ℤ) := by exact_mod_cast lem_odd_vadja hn hi
  have hcat := fib_catalan (n := N - i + 1) (r := i + 1) (by omega)
  have hc1 : N - i + 1 + (i + 1) = N + 2 := by omega
  have hc2 : N - i + 1 - (i + 1) = N - 2 * i := by omega
  have hc3 : N - 2 * i = 2 * (n - 1 - i) + 1 := by omega
  have hodd : (-1 : ℤ) ^ (N - 2 * i) = -1 := by
    rw [hc3, pow_add, pow_mul]
    norm_num
  rw [hc1, hc2, hodd] at hcat
  have hsub_eq : N - (2 * i + 1) = N - 2 * i - 1 := by omega
  rw [hsub_eq] at h0 ⊢
  zify
  linear_combination h0 + (2 * (k : ℤ)) * (-hv) + (k : ℤ) * hdoc + ((k : ℤ) ^ 2) * hcat

/-- **Theorem `thm:arithfibcycle-i` (Section 6, line 690)**: For `N = 2n - 1` (`2 ≤ n`), `0 ≤ k`,
and `0 ≤ i ≤ n - 1`, `S_b(x_1.x_0|_b) = y_1.y_0|_b` where `b = F_{N + 1} + F_{N + 2} k`. -/
theorem thm_arithfibcycle_i {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n - 1) (k : ℕ) :
    let N := 2 * n - 1
    let b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
    let x₀ := Nat.fib i + Nat.fib (i + 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i + 1) * k
    let y₀ := Nat.fib (2 * i + 1) + Nat.fib (2 * i + 2) * k
    let y₁ := Nat.fib (N - (2 * i + 1)) + Nat.fib (N - 2 * i) * k
    sumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n - 1
  set b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
  have hb2 : 2 ≤ b := by
    have : 3 ≤ Nat.fib (N + 1) := by
      calc 3 = Nat.fib 4 := by decide
      _ ≤ Nat.fib (N + 1) := Nat.fib_mono (by omega)
    omega
  have hx₀ : Nat.fib i + Nat.fib (i + 1) * k < b := by
    have hf1 : Nat.fib i < Nat.fib (N + 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (i + 1) ≤ Nat.fib (N + 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (i + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hx₁ : Nat.fib (N - i) + Nat.fib (N - i + 1) * k < b := by
    have hf1 : Nat.fib (N - i) < Nat.fib (N + 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (N - i + 1) ≤ Nat.fib (N + 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (N - i + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
    omega
  rw [sumSqDigits_two_digits hb2 hx₁ hx₀]
  exact thm_arithfibcycle_i_eq hn hi k

private theorem arithfibcycle_i_of_le {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ 2 * n - 1) (k : ℕ) :
    let N := 2 * n - 1
    let j := min i (N - i)
    let b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
    let x₀ := Nat.fib i + Nat.fib (i + 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i + 1) * k
    let y₀ := Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) * k
    let y₁ := Nat.fib (N - (2 * j + 1)) + Nat.fib (N - 2 * j) * k
    sumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n - 1
  set j := min i (N - i)
  have hj_le : j ≤ n - 1 := by omega
  by_cases hle : i ≤ N - i
  · have hj : j = i := min_eq_left hle
    rw [hj]
    exact thm_arithfibcycle_i hn (hj ▸ hj_le) k
  · have hj : j = N - i := min_eq_right (by omega)
    have hNj : N - j = i := by omega
    have h := thm_arithfibcycle_i hn hj_le k
    dsimp only at h
    rw [hNj] at h
    have hb2 : 2 ≤ Nat.fib (N + 1) + Nat.fib (N + 2) * k := by
      have : 3 ≤ Nat.fib (N + 1) := by
        calc 3 = Nat.fib 4 := by decide
        _ ≤ Nat.fib (N + 1) := Nat.fib_mono (by omega)
      omega
    have hx₀ : Nat.fib i + Nat.fib (i + 1) * k < Nat.fib (N + 1) + Nat.fib (N + 2) * k := by
      have hf1 : Nat.fib i < Nat.fib (N + 1) :=
        fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
      have hf2 : Nat.fib (i + 1) ≤ Nat.fib (N + 2) := Nat.fib_mono (by omega)
      have hk : Nat.fib (i + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
      omega
    have hx₁ : Nat.fib (N - i) + Nat.fib (N - i + 1) * k <
        Nat.fib (N + 1) + Nat.fib (N + 2) * k := by
      have hf1 : Nat.fib (N - i) < Nat.fib (N + 1) :=
        fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
      have hf2 : Nat.fib (N - i + 1) ≤ Nat.fib (N + 2) := Nat.fib_mono (by omega)
      have hk : Nat.fib (N - i + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
      omega
    rw [sumSqDigits_two_digits hb2 hx₁ hx₀, add_comm, ← hj]
    rw [sumSqDigits_two_digits hb2 hx₀ (hj ▸ hx₁)] at h
    exact h

/-! ### Type I shifted-pair space, dynamics, and arithmetic cycles (`thm:arith-psiplus`,
`thm:arithFibonacci-i`) -/

/-- The shifted-pair space `[[r, r + 1], [s, s + 1]]` with `r + s = N` and `s` odd
(Section 6, line 770). -/
@[ext]
structure PairsPlusArith (N : ℕ) where
  /-- First index `r`. -/
  fst : ℕ
  /-- Shifted first index `r + 1`. -/
  fstSucc : ℕ
  /-- Second index `s`. -/
  snd : ℕ
  /-- Shifted second index `s + 1`. -/
  sndSucc : ℕ
  /-- Shift relation `fstSucc = fst + 1`. -/
  fstSucc_eq : fstSucc = fst + 1
  /-- Shift relation `sndSucc = snd + 1`. -/
  sndSucc_eq : sndSucc = snd + 1
  /-- Index sum `r + s = N`. -/
  sum_eq : fst + snd = N
  /-- Parity condition `Odd s`. -/
  odd_snd : Odd snd

/-- Canonical equivalence between `PairsPlusArith N` and `PairsPlus N`. -/
def pairsPlusArithEquivPairsPlus (N : ℕ) : PairsPlusArith N ≃ PairsPlus N where
  toFun z := ⟨z.fst, z.snd, z.sum_eq, z.odd_snd⟩
  invFun w := ⟨w.fst, w.fst + 1, w.snd, w.snd + 1, rfl, rfl, w.sum_eq, w.odd_snd⟩
  left_inv z := by ext <;> simp [z.fstSucc_eq, z.sndSucc_eq]
  right_inv w := by ext <;> rfl

noncomputable instance instFintypePairsPlusArith (N : ℕ) : Fintype (PairsPlusArith N) :=
  Fintype.ofEquiv (PairsPlus N) (pairsPlusArithEquivPairsPlus N).symm

/-- Cardinality of `PairsPlusArith (2n - 1)` is `n` for `1 ≤ n`. -/
theorem card_pairsPlusArith {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PairsPlusArith (2 * n - 1)) = n := by
  rw [Fintype.card_congr (pairsPlusArithEquivPairsPlus _), card_pairsPlus hn]

/-- Shifted Type I map `ψ_+([[r, r + 1], [s, s + 1]]) = [[N - (2t + 1), N - 2t], [2t + 1, 2t + 2]]`
where `t = min r s` (Section 6, line 770). -/
def psiPlusArith {N : ℕ} (hN : Odd N) (z : PairsPlusArith N) : PairsPlusArith N :=
  let t := min z.fst z.snd
  ⟨N - (2 * t + 1), N - 2 * t, 2 * t + 1, 2 * t + 2, by
    have hsum := z.sum_eq
    obtain ⟨k, hk⟩ := hN
    omega, rfl, by
    have hsum := z.sum_eq
    obtain ⟨k, hk⟩ := hN
    omega, ⟨t, rfl⟩⟩

@[simp]
theorem psiPlusArith_fst {N : ℕ} (hN : Odd N) (z : PairsPlusArith N) :
    (psiPlusArith hN z).fst = N - (2 * min z.fst z.snd + 1) := by
  dsimp only [psiPlusArith]

@[simp]
theorem psiPlusArith_fstSucc {N : ℕ} (hN : Odd N) (z : PairsPlusArith N) :
    (psiPlusArith hN z).fstSucc = N - 2 * min z.fst z.snd := by
  dsimp only [psiPlusArith]

@[simp]
theorem psiPlusArith_snd {N : ℕ} (hN : Odd N) (z : PairsPlusArith N) :
    (psiPlusArith hN z).snd = 2 * min z.fst z.snd + 1 := by
  dsimp only [psiPlusArith]

@[simp]
theorem psiPlusArith_sndSucc {N : ℕ} (hN : Odd N) (z : PairsPlusArith N) :
    (psiPlusArith hN z).sndSucc = 2 * min z.fst z.snd + 2 := by
  dsimp only [psiPlusArith]

theorem psiPlusArith_semiconj {N : ℕ} (hN : Odd N) :
    Function.Semiconj (pairsPlusArithEquivPairsPlus N) (psiPlusArith hN) (psiPlus hN) := by
  intro z
  ext <;> simp [psiPlusArith, pairsPlusArithEquivPairsPlus]

/-- `psiPlusArith` is a bijection on `PairsPlusArith N` for every odd `N`. -/
theorem psiPlusArith_bijective {N : ℕ} (hN : Odd N) :
    Function.Bijective (psiPlusArith hN) := by
  have heq : psiPlusArith hN =
      (pairsPlusArithEquivPairsPlus N).symm ∘ psiPlus hN ∘ pairsPlusArithEquivPairsPlus N := by
    funext z
    apply (pairsPlusArithEquivPairsPlus N).injective
    simp [psiPlusArith_semiconj hN z]
  rw [heq]
  exact (pairsPlusArithEquivPairsPlus N).symm.bijective.comp
    ((psiPlus_bijective hN).comp (pairsPlusArithEquivPairsPlus N).bijective)

/-- Base-`b` evaluation
`Ψ_+([[r, r + 1], [s, s + 1]]) = (F_r + F_{r + 1} k) b + (F_s + F_{s + 1} k)`
where `b = F_{N + 1} + F_{N + 2} k` (Section 6, line 778). -/
def PsiPlusArith {N : ℕ} (k : ℕ) (z : PairsPlusArith N) : ℕ :=
  (Nat.fib z.fst + Nat.fib z.fstSucc * k) * (Nat.fib (N + 1) + Nat.fib (N + 2) * k) +
    (Nat.fib z.snd + Nat.fib z.sndSucc * k)

theorem PsiPlusArith_def {N : ℕ} (k : ℕ) (z : PairsPlusArith N) :
    PsiPlusArith k z =
      (Nat.fib z.fst + Nat.fib z.fstSucc * k) * (Nat.fib (N + 1) + Nat.fib (N + 2) * k) +
        (Nat.fib z.snd + Nat.fib z.sndSucc * k) := by
  dsimp only [PsiPlusArith]

/-- `PsiPlusArith k` is injective on `PairsPlusArith (2n - 1)` for `2 ≤ n` and all `k : ℕ`. -/
theorem PsiPlusArith_injective {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Function.Injective (PsiPlusArith (N := 2 * n - 1) k) := by
  set N := 2 * n - 1
  set b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
  have hN : Odd N := odd_two_mul_sub_one (by omega)
  intro z₁ z₂ h
  have hs₁ : Nat.fib z₁.snd + Nat.fib z₁.sndSucc * k < b := by
    rw [z₁.sndSucc_eq]
    have hf1 : Nat.fib z₁.snd < Nat.fib (N + 1) :=
      fib_lt_fib_of_lt_of_three_le (by have := z₁.sum_eq; omega) (by omega)
    have hf2 : Nat.fib (z₁.snd + 1) ≤ Nat.fib (N + 2) :=
      Nat.fib_mono (by have := z₁.sum_eq; omega)
    have hk : Nat.fib (z₁.snd + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hs₂ : Nat.fib z₂.snd + Nat.fib z₂.sndSucc * k < b := by
    rw [z₂.sndSucc_eq]
    have hf1 : Nat.fib z₂.snd < Nat.fib (N + 1) :=
      fib_lt_fib_of_lt_of_three_le (by have := z₂.sum_eq; omega) (by omega)
    have hf2 : Nat.fib (z₂.snd + 1) ≤ Nat.fib (N + 2) :=
      Nat.fib_mono (by have := z₂.sum_eq; omega)
    have hk : Nat.fib (z₂.snd + 1) * k ≤ Nat.fib (N + 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hd₁ : Nat.fib z₁.fst + Nat.fib z₁.fstSucc * k =
      Nat.fib z₂.fst + Nat.fib z₂.fstSucc * k := by
    have heq : (Nat.fib z₁.fst + Nat.fib z₁.fstSucc * k) * b +
        (Nat.fib z₁.snd + Nat.fib z₁.sndSucc * k) =
        (Nat.fib z₂.fst + Nat.fib z₂.fstSucc * k) * b +
        (Nat.fib z₂.snd + Nat.fib z₂.sndSucc * k) := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nat.fib z₁.fst + Nat.fib z₁.fstSucc * k + 1 ≤
          Nat.fib z₂.fst + Nat.fib z₂.fstSucc * k := hlt
      nlinarith
    · have : Nat.fib z₂.fst + Nat.fib z₂.fstSucc * k + 1 ≤
          Nat.fib z₁.fst + Nat.fib z₁.fstSucc * k := hgt
      nlinarith
  have hev₁ : z₁.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := z₁.odd_snd
    obtain ⟨m, hm⟩ := hN
    have := z₁.sum_eq
    omega
  have hev₂ : z₂.fst ≠ 1 := by
    obtain ⟨a, ha⟩ := z₂.odd_snd
    obtain ⟨m, hm⟩ := hN
    have := z₂.sum_eq
    omega
  have hr_eq : z₁.fst = z₂.fst := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf1 := fib_lt_fib_of_lt_of_ne_one hlt (by omega) hev₁
      have hf2 := Nat.fib_mono (show z₁.fstSucc ≤ z₂.fstSucc by
        rw [z₁.fstSucc_eq, z₂.fstSucc_eq]; omega)
      nlinarith
    · have hf1 := fib_lt_fib_of_lt_of_ne_one hgt (by omega) hev₂
      have hf2 := Nat.fib_mono (show z₂.fstSucc ≤ z₁.fstSucc by
        rw [z₁.fstSucc_eq, z₂.fstSucc_eq]; omega)
      nlinarith
  have hs_eq : z₁.snd = z₂.snd := by
    have := z₁.sum_eq; have := z₂.sum_eq; omega
  ext
  · exact hr_eq
  · rw [z₁.fstSucc_eq, z₂.fstSucc_eq, hr_eq]
  · exact hs_eq
  · rw [z₁.sndSucc_eq, z₂.sndSucc_eq, hs_eq]

/-- **Semiconjugacy (Section 6, line 782)**: For `N = 2n - 1` (`2 ≤ n`), `k : ℕ`, and
`z : PairsPlusArith N`, `S_b(Ψ_+(z)) = Ψ_+(ψ_+(z))`. -/
theorem sumSqDigits_PsiPlusArith {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (z : PairsPlusArith (2 * n - 1)) :
    sumSqDigits (Nat.fib (2 * n - 1 + 1) + Nat.fib (2 * n - 1 + 2) * k) (PsiPlusArith k z) =
      PsiPlusArith k (psiPlusArith (odd_two_mul_sub_one (by omega)) z) := by
  have hsum := z.sum_eq
  have hsub : z.fst = 2 * n - 1 - z.snd := by omega
  have hsub1 : z.fstSucc = 2 * n - 1 - z.snd + 1 := by rw [z.fstSucc_eq, hsub]
  have hs1 : z.sndSucc = z.snd + 1 := z.sndSucc_eq
  have hmin : min z.snd (2 * n - 1 - z.snd) = min z.fst z.snd := by
    rw [min_comm]; congr 1; omega
  have hid := arithfibcycle_i_of_le hn (show z.snd ≤ 2 * n - 1 by omega) k
  dsimp only at hid
  rw [hmin] at hid
  rw [PsiPlusArith_def]
  conv_lhs => rw [hsub, hsub1, hs1]
  rw [hid, PsiPlusArith_def]
  simp only [psiPlusArith_fst, psiPlusArith_fstSucc, psiPlusArith_snd, psiPlusArith_sndSucc]

/-- Initial element `[[0, 1], [N, N + 1]]` of the shifted Type I `ψ_+`-orbit. -/
def initPlusArith (n : ℕ) (hn : 1 ≤ n) : PairsPlusArith (2 * n - 1) :=
  ⟨0, 1, 2 * n - 1, 2 * n, rfl, by omega, by omega, odd_two_mul_sub_one hn⟩

/-- Terminal element `[[n, n + 1], [n - 1, n]]` (`n` even) or `[[n - 1, n], [n, n + 1]]`
(`n` odd) of the shifted Type I `ψ_+`-orbit. -/
def termPlusArith (n : ℕ) (hn : 1 ≤ n) : PairsPlusArith (2 * n - 1) :=
  ⟨if Even n then n else n - 1, if Even n then n + 1 else n,
   if Even n then n - 1 else n, if Even n then n else n + 1,
   by split_ifs <;> omega,
   by split_ifs <;> omega,
   by split_ifs <;> omega,
   by
     split_ifs with hev
     · obtain ⟨k, hk⟩ := hev
       exact ⟨k - 1, by omega⟩
     · by_contra hodd
       exact hev (Nat.not_odd_iff_even.mp hodd)⟩

/-- Base case `n = 1` of **Theorem `thm:arith-psiplus`**: `[[0, 1], [1, 2]]` is a fixed point. -/
theorem thm_arith_psiplus_one :
    Function.IsFixedPt (psiPlusArith (odd_two_mul_sub_one le_rfl))
      (initPlusArith 1 le_rfl) := by
  ext <;> decide

/-- **Theorem `thm:arith-psiplus` (Section 6, line 772)**: For `N = 2n - 1` and `2 ≤ n`, the
iterates of `ψ_+` on `[[0, 1], [N, N + 1]]` form a cycle with initial element
`[[0, 1], [N, N + 1]]` and terminal element `[[n, n + 1], [n - 1, n]]` (`n` even) or
`[[n - 1, n], [n, n + 1]]` (`n` odd). -/
theorem thm_arith_psiplus {n : ℕ} (hn : 2 ≤ n) :
    IsCycleWithTerminal (psiPlusArith (odd_two_mul_sub_one (by omega)))
      (initPlusArith n (by omega)) (termPlusArith n (by omega)) := by
  have hN := odd_two_mul_sub_one (show 1 ≤ n by omega)
  refine isCycleWithTerminal_of_bijective (psiPlusArith_bijective hN) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsPlusArith.fst hfix
    dsimp [psiPlusArith, initPlusArith] at h0
    omega
  · ext
    · dsimp [psiPlusArith, termPlusArith, initPlusArith]; split_ifs <;> omega
    · dsimp [psiPlusArith, termPlusArith, initPlusArith]; split_ifs <;> omega
    · dsimp [psiPlusArith, termPlusArith, initPlusArith]; split_ifs <;> omega
    · dsimp [psiPlusArith, termPlusArith, initPlusArith]; split_ifs <;> omega

/-- **Theorem `thm:arithFibonacci-i` (Section 6, line 786)**: For `N = 2n - 1` (`2 ≤ n`),
`k ≥ 0`, and `b = F_{N + 1} + F_{N + 2} k`, the iterates of `S_b` starting at
`(F_0 + F_1 k).(F_N + F_{N + 1} k)|_b` form a cycle of length at least `2` with terminal element
`(F_n + F_{n + 1} k).(F_{n - 1} + F_n k)|_b` (`n` even) or
`(F_{n - 1} + F_n k).(F_n + F_{n + 1} k)|_b` (`n` odd). -/
theorem thm_arithFibonacci_i {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    let N := 2 * n - 1
    let b := Nat.fib (N + 1) + Nat.fib (N + 2) * k
    IsCycleWithTerminal (sumSqDigits b)
      ((Nat.fib 0 + Nat.fib 1 * k) * b + (Nat.fib N + Nat.fib (N + 1) * k))
      (if Even n then
        (Nat.fib n + Nat.fib (n + 1) * k) * b + (Nat.fib (n - 1) + Nat.fib n * k)
      else
        (Nat.fib (n - 1) + Nat.fib n * k) * b + (Nat.fib n + Nat.fib (n + 1) * k)) := by
  have hcyc := (thm_arith_psiplus hn).map_of_semiconj_inj
    (PsiPlusArith_injective hn k) (fun w ↦ (sumSqDigits_PsiPlusArith hn k w).symm)
  have hinit : PsiPlusArith k (initPlusArith n (by omega)) =
      (Nat.fib 0 + Nat.fib 1 * k) *
        (Nat.fib (2 * n - 1 + 1) + Nat.fib (2 * n - 1 + 2) * k) +
      (Nat.fib (2 * n - 1) + Nat.fib (2 * n - 1 + 1) * k) := by
    dsimp only [PsiPlusArith, initPlusArith]
    have hN1 : 2 * n - 1 + 1 = 2 * n := by omega
    rw [hN1]
  have hterm : PsiPlusArith k (termPlusArith n (by omega)) =
      if Even n then
        (Nat.fib n + Nat.fib (n + 1) * k) *
          (Nat.fib (2 * n - 1 + 1) + Nat.fib (2 * n - 1 + 2) * k) +
        (Nat.fib (n - 1) + Nat.fib n * k)
      else
        (Nat.fib (n - 1) + Nat.fib n * k) *
          (Nat.fib (2 * n - 1 + 1) + Nat.fib (2 * n - 1 + 2) * k) +
        (Nat.fib n + Nat.fib (n + 1) * k) := by
    dsimp only [PsiPlusArith, termPlusArith]
    split_ifs <;> rfl
  rw [hinit, hterm] at hcyc
  exact hcyc

/-! ### Section 7: Arithmetic progressions of Fibonacci cycles of type II -/

/-- **Lemma `e:lemma3` (Section 7, line 811)**: For `N = 2n + 1` (`1 ≤ n`) and `1 ≤ i ≤ n`,
`F_i F_{i - 1} + F_{N - i} F_{N - i - 1} = F_{N - 2i} F_{N - 1}`. -/
theorem lem_arith_minus_vajda {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    let N := 2 * n + 1
    Nat.fib i * Nat.fib (i - 1) + Nat.fib (N - i) * Nat.fib (N - i - 1) =
      Nat.fib (N - 2 * i) * Nat.fib (N - 1) := by
  dsimp only
  set N := 2 * n + 1
  have hv := fib_vajda (N - 2 * i) (i - 1) i
  have h1 : N - 2 * i + (i - 1) = N - i - 1 := by omega
  have h2 : N - 2 * i + i = N - i := by omega
  have h3 : N - 2 * i + (i - 1) + i = N - 1 := by omega
  have h4 : N - 2 * i = 2 * (n - i) + 1 := by omega
  have hodd : (-1 : ℤ) ^ (2 * (n - i) + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h3, h1, h2, h4, hodd] at hv
  rw [h4]
  zify
  linear_combination hv

/-- **Lemma `e:lemma4` (Section 7, line 817)**: For `N = 2n + 1` (`1 ≤ n`) and `1 ≤ i ≤ n`,
`F_{N - 2i} F_{N - 1} = F_{N - (2i - 1)} F_{N - 2} + F_{2i - 2}`. -/
theorem lem_arith_minus_docagne {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    let N := 2 * n + 1
    Nat.fib (N - 2 * i) * Nat.fib (N - 1) =
      Nat.fib (N - (2 * i - 1)) * Nat.fib (N - 2) + Nat.fib (2 * i - 2) := by
  dsimp only
  set N := 2 * n + 1
  have hdoc := fib_docagne_general (m := N - 2) (n := N - 2 * i) (by omega)
  have h1 : N - 2 * i + 1 = N - (2 * i - 1) := by omega
  have h2 : N - 2 + 1 = N - 1 := by omega
  have h3 : N - 2 - (N - 2 * i) = 2 * i - 2 := by omega
  have h4 : N - 2 * i = 2 * (n - i) + 1 := by omega
  have hodd : (-1 : ℤ) ^ (N - 2 * i) = -1 := by
    rw [h4, pow_add, pow_mul]
    norm_num
  rw [h1, h2, h3, hodd] at hdoc
  zify
  linear_combination -hdoc

/-- Algebraic quadratic identity underlying **Theorem `thm:arithfibcycle-ii`**: for `N = 2n + 1`
(`1 ≤ n`), `k : ℕ`, and `1 ≤ i ≤ n`, `x_1^2 + x_0^2 = y_1 b + y_0`. -/
theorem thm_arithfibcycle_ii_eq {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (k : ℕ) :
    let N := 2 * n + 1
    let b := Nat.fib (N - 1) + Nat.fib (N - 2) * k
    let x₀ := Nat.fib i + Nat.fib (i - 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i - 1) * k
    let y₀ := Nat.fib (2 * i - 1) + Nat.fib (2 * i - 2) * k
    let y₁ := Nat.fib (N - (2 * i - 1)) + Nat.fib (N - 2 * i) * k
    x₁ ^ 2 + x₀ ^ 2 = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n + 1
  have h0_nat := thm_fibminus hn hi1 (by omega)
  dsimp only at h0_nat
  have hmin : min i (N - i) = i := min_eq_left (by omega)
  rw [hmin] at h0_nat
  have h0 : (Nat.fib (N - i) : ℤ) ^ 2 + (Nat.fib i : ℤ) ^ 2 =
      (Nat.fib (N - (2 * i - 1)) : ℤ) * (Nat.fib (N - 1) : ℤ) +
        (Nat.fib (2 * i - 1) : ℤ) := by exact_mod_cast h0_nat
  have hv : (Nat.fib i : ℤ) * (Nat.fib (i - 1) : ℤ) +
      (Nat.fib (N - i) : ℤ) * (Nat.fib (N - i - 1) : ℤ) =
      (Nat.fib (N - 2 * i) : ℤ) * (Nat.fib (N - 1) : ℤ) := by
    exact_mod_cast lem_arith_minus_vajda hn hi1 hi2
  have hdoc : (Nat.fib (N - 2 * i) : ℤ) * (Nat.fib (N - 1) : ℤ) =
      (Nat.fib (N - (2 * i - 1)) : ℤ) * (Nat.fib (N - 2) : ℤ) +
        (Nat.fib (2 * i - 2) : ℤ) := by
    exact_mod_cast lem_arith_minus_docagne hn hi1 hi2
  have hcat := fib_catalan (n := N - i - 1) (r := i - 1) (by omega)
  have hc1 : N - i - 1 + (i - 1) = N - 2 := by omega
  have hc2 : N - i - 1 - (i - 1) = N - 2 * i := by omega
  have hc3 : N - 2 * i = 2 * (n - i) + 1 := by omega
  have hodd : (-1 : ℤ) ^ (N - 2 * i) = -1 := by
    rw [hc3, pow_add, pow_mul]
    norm_num
  rw [hc1, hc2, hodd] at hcat
  zify
  linear_combination h0 + (2 * (k : ℤ)) * hv + (k : ℤ) * hdoc + ((k : ℤ) ^ 2) * hcat

/-- **Theorem `thm:arithfibcycle-ii` (Section 7, line 793)**: For `N = 2n + 1` (`2 ≤ n`), `0 ≤ k`,
and `2 ≤ i ≤ n` (the digit-bounded locus `x_1, x_0 < b`), `S_b(x_1.x_0|_b) = y_1.y_0|_b` where
`b = F_{N - 1} + F_{N - 2} k`. -/
theorem thm_arithfibcycle_ii {n i : ℕ} (hn : 2 ≤ n) (hi1 : 2 ≤ i) (hi2 : i ≤ n) (k : ℕ) :
    let N := 2 * n + 1
    let b := Nat.fib (N - 1) + Nat.fib (N - 2) * k
    let x₀ := Nat.fib i + Nat.fib (i - 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i - 1) * k
    let y₀ := Nat.fib (2 * i - 1) + Nat.fib (2 * i - 2) * k
    let y₁ := Nat.fib (N - (2 * i - 1)) + Nat.fib (N - 2 * i) * k
    sumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n + 1
  set b := Nat.fib (N - 1) + Nat.fib (N - 2) * k
  have hb2 : 2 ≤ b := by
    have : 3 ≤ Nat.fib (N - 1) := by
      calc 3 = Nat.fib 4 := by decide
      _ ≤ Nat.fib (N - 1) := Nat.fib_mono (by omega)
    omega
  have hx₀ : Nat.fib i + Nat.fib (i - 1) * k < b := by
    have hf1 : Nat.fib i < Nat.fib (N - 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (i - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (i - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hx₁ : Nat.fib (N - i) + Nat.fib (N - i - 1) * k < b := by
    have hf1 : Nat.fib (N - i) < Nat.fib (N - 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (N - i - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (N - i - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
    omega
  rw [sumSqDigits_two_digits hb2 hx₁ hx₀]
  exact thm_arithfibcycle_ii_eq (show 1 ≤ n by omega) (show 1 ≤ i by omega) hi2 k

private theorem arithfibcycle_ii_of_pos_lt {n i : ℕ} (hn : 2 ≤ n) (hi1 : 2 ≤ i)
    (hiN : i ≤ 2 * n - 1) (k : ℕ) :
    let N := 2 * n + 1
    let j := min i (N - i)
    let b := Nat.fib (N - 1) + Nat.fib (N - 2) * k
    let x₀ := Nat.fib i + Nat.fib (i - 1) * k
    let x₁ := Nat.fib (N - i) + Nat.fib (N - i - 1) * k
    let y₀ := Nat.fib (2 * j - 1) + Nat.fib (2 * j - 2) * k
    let y₁ := Nat.fib (N - (2 * j - 1)) + Nat.fib (N - 2 * j) * k
    sumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  dsimp only
  set N := 2 * n + 1
  set j := min i (N - i)
  have hj1 : 2 ≤ j := by omega
  have hj2 : j ≤ n := by omega
  by_cases hle : i ≤ N - i
  · have hj : j = i := min_eq_left hle
    rw [hj]
    exact thm_arithfibcycle_ii hn (hj ▸ hj1) (hj ▸ hj2) k
  · have hj : j = N - i := min_eq_right (by omega)
    have hNj : N - j = i := by omega
    have h := thm_arithfibcycle_ii hn hj1 hj2 k
    dsimp only at h
    rw [hNj] at h
    have hb2 : 2 ≤ Nat.fib (N - 1) + Nat.fib (N - 2) * k := by
      have : 3 ≤ Nat.fib (N - 1) := by
        calc 3 = Nat.fib 4 := by decide
        _ ≤ Nat.fib (N - 1) := Nat.fib_mono (by omega)
      omega
    have hx₀ : Nat.fib i + Nat.fib (i - 1) * k < Nat.fib (N - 1) + Nat.fib (N - 2) * k := by
      have hf1 : Nat.fib i < Nat.fib (N - 1) :=
        fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
      have hf2 : Nat.fib (i - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
      have hk : Nat.fib (i - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
      omega
    have hx₁ : Nat.fib (N - i) + Nat.fib (N - i - 1) * k <
        Nat.fib (N - 1) + Nat.fib (N - 2) * k := by
      have hf1 : Nat.fib (N - i) < Nat.fib (N - 1) :=
        fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
      have hf2 : Nat.fib (N - i - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
      have hk : Nat.fib (N - i - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
      omega
    rw [sumSqDigits_two_digits hb2 hx₁ hx₀, add_comm, ← hj]
    rw [sumSqDigits_two_digits hb2 hx₀ (hj ▸ hx₁)] at h
    exact h

/-! ### Type II shifted-pair space, dynamics, and arithmetic cycles (`thm:arith-psiminus`,
`thm:arithFibonacci-ii`) -/

/-- The shifted-pair space `[[r, r - 1], [s, s - 1]]` with `0 < r`, `r + s = N`, and `s` odd
(Section 7, line 823). -/
@[ext]
structure PairsMinusArith (N : ℕ) where
  /-- First index `r`. -/
  fst : ℕ
  /-- Shifted first index `r - 1`. -/
  fstPred : ℕ
  /-- Second index `s`. -/
  snd : ℕ
  /-- Shifted second index `s - 1`. -/
  sndPred : ℕ
  /-- Positivity `0 < r`. -/
  pos_fst : 0 < fst
  /-- Predecessor relation `fst = fstPred + 1`. -/
  fst_eq : fst = fstPred + 1
  /-- Predecessor relation `snd = sndPred + 1`. -/
  snd_eq : snd = sndPred + 1
  /-- Index sum `r + s = N`. -/
  sum_eq : fst + snd = N
  /-- Parity condition `Odd s`. -/
  odd_snd : Odd snd

/-- Canonical equivalence between `PairsMinusArith N` and `PairsMinus N`. -/
def pairsMinusArithEquivPairsMinus (N : ℕ) : PairsMinusArith N ≃ PairsMinus N where
  toFun z := ⟨z.fst, z.snd, z.pos_fst, z.sum_eq, z.odd_snd⟩
  invFun w := ⟨w.fst, w.fst - 1, w.snd, w.snd - 1, w.pos_fst, by
    have := w.pos_fst; omega, by
    obtain ⟨k, hk⟩ := w.odd_snd; omega, w.sum_eq, w.odd_snd⟩
  left_inv z := by
    have h1 := z.fst_eq
    have h2 := z.snd_eq
    ext <;> dsimp <;> omega
  right_inv w := by ext <;> rfl

noncomputable instance instFintypePairsMinusArith (N : ℕ) : Fintype (PairsMinusArith N) :=
  Fintype.ofEquiv (PairsMinus N) (pairsMinusArithEquivPairsMinus N).symm

/-- Cardinality of `PairsMinusArith (2n + 1)` is `n` for `1 ≤ n`. -/
theorem card_pairsMinusArith {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PairsMinusArith (2 * n + 1)) = n := by
  rw [Fintype.card_congr (pairsMinusArithEquivPairsMinus _), card_pairsMinus hn]

/-- Shifted Type II map `ψ_-([[r, r - 1], [s, s - 1]]) = [[N - (2t - 1), N - 2t], [2t - 1, 2t - 2]]`
where `t = min r s` (Section 7, line 823). -/
def psiMinusArith {N : ℕ} (hN : Odd N) (z : PairsMinusArith N) : PairsMinusArith N :=
  let t := min z.fst z.snd
  ⟨N - (2 * t - 1), N - 2 * t, 2 * t - 1, 2 * t - 2, by
    have hr := z.pos_fst
    have hsum := z.sum_eq
    obtain ⟨a, ha⟩ := z.odd_snd
    obtain ⟨b, hb⟩ := hN
    omega, by
    have hr := z.pos_fst
    have hsum := z.sum_eq
    obtain ⟨a, ha⟩ := z.odd_snd
    obtain ⟨b, hb⟩ := hN
    omega, by
    have hr := z.pos_fst
    obtain ⟨a, ha⟩ := z.odd_snd
    omega, by
    have hr := z.pos_fst
    have hsum := z.sum_eq
    obtain ⟨a, ha⟩ := z.odd_snd
    obtain ⟨b, hb⟩ := hN
    omega, ⟨t - 1, by
    have hr := z.pos_fst
    obtain ⟨a, ha⟩ := z.odd_snd
    omega⟩⟩

@[simp]
theorem psiMinusArith_fst {N : ℕ} (hN : Odd N) (z : PairsMinusArith N) :
    (psiMinusArith hN z).fst = N - (2 * min z.fst z.snd - 1) := by
  dsimp only [psiMinusArith]

@[simp]
theorem psiMinusArith_fstPred {N : ℕ} (hN : Odd N) (z : PairsMinusArith N) :
    (psiMinusArith hN z).fstPred = N - 2 * min z.fst z.snd := by
  dsimp only [psiMinusArith]

@[simp]
theorem psiMinusArith_snd {N : ℕ} (hN : Odd N) (z : PairsMinusArith N) :
    (psiMinusArith hN z).snd = 2 * min z.fst z.snd - 1 := by
  dsimp only [psiMinusArith]

@[simp]
theorem psiMinusArith_sndPred {N : ℕ} (hN : Odd N) (z : PairsMinusArith N) :
    (psiMinusArith hN z).sndPred = 2 * min z.fst z.snd - 2 := by
  dsimp only [psiMinusArith]

theorem psiMinusArith_semiconj {N : ℕ} (hN : Odd N) :
    Function.Semiconj (pairsMinusArithEquivPairsMinus N) (psiMinusArith hN) (psiMinus hN) := by
  intro z
  ext <;> simp [psiMinusArith, pairsMinusArithEquivPairsMinus]

/-- `psiMinusArith` is a bijection on `PairsMinusArith N` for every odd `N`. -/
theorem psiMinusArith_bijective {N : ℕ} (hN : Odd N) :
    Function.Bijective (psiMinusArith hN) := by
  have heq : psiMinusArith hN =
      (pairsMinusArithEquivPairsMinus N).symm ∘ psiMinus hN ∘ pairsMinusArithEquivPairsMinus N := by
    funext z
    apply (pairsMinusArithEquivPairsMinus N).injective
    simp [psiMinusArith_semiconj hN z]
  rw [heq]
  exact (pairsMinusArithEquivPairsMinus N).symm.bijective.comp
    ((psiMinus_bijective hN).comp (pairsMinusArithEquivPairsMinus N).bijective)

/-- Base-`b` evaluation
`Ψ_-([[r, r - 1], [s, s - 1]]) = (F_r + F_{r - 1} k) b + (F_s + F_{s - 1} k)`
where `b = F_{N - 1} + F_{N - 2} k` (Section 7, line 831). -/
def PsiMinusArith {N : ℕ} (k : ℕ) (z : PairsMinusArith N) : ℕ :=
  (Nat.fib z.fst + Nat.fib z.fstPred * k) * (Nat.fib (N - 1) + Nat.fib (N - 2) * k) +
    (Nat.fib z.snd + Nat.fib z.sndPred * k)

theorem PsiMinusArith_def {N : ℕ} (k : ℕ) (z : PairsMinusArith N) :
    PsiMinusArith k z =
      (Nat.fib z.fst + Nat.fib z.fstPred * k) * (Nat.fib (N - 1) + Nat.fib (N - 2) * k) +
        (Nat.fib z.snd + Nat.fib z.sndPred * k) := by
  dsimp only [PsiMinusArith]

private theorem pairsMinusArith_bounds {n : ℕ} (z : PairsMinusArith (2 * n + 1)) :
    2 ≤ z.fst ∧ z.snd ≤ 2 * n - 1 := by
  have hr := z.pos_fst
  have hsum := z.sum_eq
  obtain ⟨k, hk⟩ := z.odd_snd
  omega

/-- `PsiMinusArith k` is injective on `{ z : PairsMinusArith (2n + 1) | z.fst < 2n }` for
`2 ≤ n` and all `k : ℕ`. -/
theorem PsiMinusArith_injOn {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Set.InjOn (PsiMinusArith (N := 2 * n + 1) k) { z | z.fst < 2 * n } := by
  set N := 2 * n + 1
  set b := Nat.fib (N - 1) + Nat.fib (N - 2) * k
  intro z₁ hz₁ z₂ hz₂ h
  have hb1 := pairsMinusArith_bounds z₁
  have hb2 := pairsMinusArith_bounds z₂
  have hs₁ : Nat.fib z₁.snd + Nat.fib z₁.sndPred * k < b := by
    have hs1_eq : z₁.sndPred = z₁.snd - 1 := by have := z₁.snd_eq; omega
    rw [hs1_eq]
    have hf1 : Nat.fib z₁.snd < Nat.fib (N - 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (z₁.snd - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (z₁.snd - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hs₂ : Nat.fib z₂.snd + Nat.fib z₂.sndPred * k < b := by
    have hs2_eq : z₂.sndPred = z₂.snd - 1 := by have := z₂.snd_eq; omega
    rw [hs2_eq]
    have hf1 : Nat.fib z₂.snd < Nat.fib (N - 1) :=
      fib_lt_fib_of_lt_of_three_le (by omega) (by omega)
    have hf2 : Nat.fib (z₂.snd - 1) ≤ Nat.fib (N - 2) := Nat.fib_mono (by omega)
    have hk : Nat.fib (z₂.snd - 1) * k ≤ Nat.fib (N - 2) * k := Nat.mul_le_mul_right k hf2
    omega
  have hd₁ : Nat.fib z₁.fst + Nat.fib z₁.fstPred * k =
      Nat.fib z₂.fst + Nat.fib z₂.fstPred * k := by
    have heq : (Nat.fib z₁.fst + Nat.fib z₁.fstPred * k) * b +
        (Nat.fib z₁.snd + Nat.fib z₁.sndPred * k) =
        (Nat.fib z₂.fst + Nat.fib z₂.fstPred * k) * b +
        (Nat.fib z₂.snd + Nat.fib z₂.sndPred * k) := h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : Nat.fib z₁.fst + Nat.fib z₁.fstPred * k + 1 ≤
          Nat.fib z₂.fst + Nat.fib z₂.fstPred * k := hlt
      nlinarith
    · have : Nat.fib z₂.fst + Nat.fib z₂.fstPred * k + 1 ≤
          Nat.fib z₁.fst + Nat.fib z₁.fstPred * k := hgt
      nlinarith
  have hr_eq : z₁.fst = z₂.fst := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf1 := fib_lt_fib_of_lt_of_three_le hlt (by omega)
      have hf2 := Nat.fib_mono (show z₁.fstPred ≤ z₂.fstPred by
        have := z₁.fst_eq; have := z₂.fst_eq; omega)
      nlinarith
    · have hf1 := fib_lt_fib_of_lt_of_three_le hgt (by omega)
      have hf2 := Nat.fib_mono (show z₂.fstPred ≤ z₁.fstPred by
        have := z₁.fst_eq; have := z₂.fst_eq; omega)
      nlinarith
  have hs_eq : z₁.snd = z₂.snd := by
    have := z₁.sum_eq; have := z₂.sum_eq; omega
  ext
  · exact hr_eq
  · have := z₁.fst_eq; have := z₂.fst_eq; omega
  · exact hs_eq
  · have := z₁.snd_eq; have := z₂.snd_eq; omega

/-- **Semiconjugacy (Section 7, line 835)**: For `N = 2n + 1` (`2 ≤ n`), `k : ℕ`, and
`z : PairsMinusArith N` with `z.fst < 2n`, `S_b(Ψ_-(z)) = Ψ_-(ψ_-(z))`. -/
theorem sumSqDigits_PsiMinusArith {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {z : PairsMinusArith (2 * n + 1)} (hz : z.fst < 2 * n) :
    sumSqDigits (Nat.fib (2 * n + 1 - 1) + Nat.fib (2 * n + 1 - 2) * k) (PsiMinusArith k z) =
      PsiMinusArith k (psiMinusArith (odd_two_mul_add_one n) z) := by
  have hb := pairsMinusArith_bounds z
  have hsum := z.sum_eq
  have hsub : z.fst = 2 * n + 1 - z.snd := by omega
  have hsub1 : z.fstPred = 2 * n + 1 - z.snd - 1 := by have := z.fst_eq; omega
  have hs1 : z.sndPred = z.snd - 1 := by have := z.snd_eq; omega
  have hmin : min z.snd (2 * n + 1 - z.snd) = min z.fst z.snd := by
    rw [min_comm]; congr 1; omega
  have hid := arithfibcycle_ii_of_pos_lt hn (show 2 ≤ z.snd by omega)
    (show z.snd ≤ 2 * n - 1 by omega) k
  dsimp only at hid
  rw [hmin] at hid
  rw [PsiMinusArith_def]
  conv_lhs => rw [hsub, hsub1, hs1]
  rw [hid, PsiMinusArith_def]
  simp only [psiMinusArith_fst, psiMinusArith_fstPred, psiMinusArith_snd, psiMinusArith_sndPred]

/-- Initial element `[[2, 1], [N - 2, N - 3]]` of the shifted Type II `ψ_-`-orbit. -/
def initMinusArith (n : ℕ) (hn : 1 ≤ n) : PairsMinusArith (2 * n + 1) :=
  ⟨2, 1, 2 * n - 1, 2 * n - 2, by omega, rfl, by omega, by omega, odd_two_mul_sub_one hn⟩

/-- Terminal element `[[n, n - 1], [n + 1, n]]` (`n` even) or `[[n + 1, n], [n, n - 1]]`
(`n` odd) of the shifted Type II `ψ_-`-orbit. -/
def termMinusArith (n : ℕ) (hn : 1 ≤ n) : PairsMinusArith (2 * n + 1) :=
  ⟨if Even n then n else n + 1, if Even n then n - 1 else n,
   if Even n then n + 1 else n, if Even n then n else n - 1,
   by split_ifs <;> omega,
   by split_ifs <;> omega,
   by split_ifs <;> omega,
   by split_ifs <;> omega,
   by
     split_ifs with hev
     · obtain ⟨k, hk⟩ := hev
       exact ⟨k, by omega⟩
     · by_contra hodd
       exact hev (Nat.not_odd_iff_even.mp hodd)⟩

/-- Base cases `n = 1` and `n = 2` of **Theorem `thm:arith-psiminus`**: `[[2, 1], [N - 2, N - 3]]`
is a fixed point of `ψ_-`. -/
theorem thm_arith_psiminus_one_or_two {n : ℕ} (hn : n = 1 ∨ n = 2) :
    Function.IsFixedPt (psiMinusArith (odd_two_mul_add_one n))
      (initMinusArith n (by omega)) := by
  ext
  · dsimp [psiMinusArith, initMinusArith]; omega
  · dsimp [psiMinusArith, initMinusArith]; omega
  · dsimp [psiMinusArith, initMinusArith]; omega
  · dsimp [psiMinusArith, initMinusArith]; omega

/-- **Theorem `thm:arith-psiminus` (Section 7, line 825)**: For `N = 2n + 1` and `3 ≤ n`, the
iterates of `ψ_-` on `[[2, 1], [N - 2, N - 3]]` form a cycle with initial element
`[[2, 1], [N - 2, N - 3]]` and terminal element `[[n, n - 1], [n + 1, n]]` (`n` even) or
`[[n + 1, n], [n, n - 1]]` (`n` odd). -/
theorem thm_arith_psiminus {n : ℕ} (hn : 3 ≤ n) :
    IsCycleWithTerminal (psiMinusArith (odd_two_mul_add_one n))
      (initMinusArith n (by omega)) (termMinusArith n (by omega)) := by
  have hN := odd_two_mul_add_one n
  refine isCycleWithTerminal_of_bijective (psiMinusArith_bijective hN) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsMinusArith.fst hfix
    dsimp [psiMinusArith, initMinusArith] at h0
    omega
  · ext
    · dsimp [psiMinusArith, termMinusArith, initMinusArith]; split_ifs <;> omega
    · dsimp [psiMinusArith, termMinusArith, initMinusArith]; split_ifs <;> omega
    · dsimp [psiMinusArith, termMinusArith, initMinusArith]; split_ifs <;> omega
    · dsimp [psiMinusArith, termMinusArith, initMinusArith]; split_ifs <;> omega

private def psiMinusArithSub {n : ℕ}
    (w : { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n }) :
    { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n } :=
  ⟨psiMinusArith (odd_two_mul_add_one n) w.1, by
    have hr := w.1.pos_fst
    have hsum := w.1.sum_eq
    have hw_lt := w.2
    obtain ⟨k, hk⟩ := w.1.odd_snd
    have hmin : 2 ≤ min w.1.fst w.1.snd := by omega
    rw [psiMinusArith_fst]
    omega⟩

private def PsiMinusArithSub {n : ℕ} (k : ℕ)
    (w : { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n }) : ℕ :=
  PsiMinusArith k w.1

private theorem semiconj_PsiMinusArithSub {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Function.Semiconj (PsiMinusArithSub (n := n) k) (psiMinusArithSub (n := n))
      (sumSqDigits (Nat.fib (2 * n + 1 - 1) + Nat.fib (2 * n + 1 - 2) * k)) := by
  intro w
  exact (sumSqDigits_PsiMinusArith hn k w.2).symm

private theorem injective_PsiMinusArithSub {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Function.Injective (PsiMinusArithSub (n := n) k) := by
  intro w₁ w₂ h
  exact Subtype.ext (PsiMinusArith_injOn hn k w₁.2 w₂.2 h)

/-- Degenerate `n = 2` case of **Theorem `thm:arithFibonacci-ii`**: for `n = 2` (`N = 5`,
`b = F_4 + F_3 k`), `(F_2 + F_1 k).(F_3 + F_2 k)|_b` is a fixed point of `S_b`. -/
theorem arithFibonacci_ii_two_fixedPt (k : ℕ) :
    let b := Nat.fib 4 + Nat.fib 3 * k
    Function.IsFixedPt (sumSqDigits b)
      ((Nat.fib 2 + Nat.fib 1 * k) * b + (Nat.fib 3 + Nat.fib 2 * k)) := by
  dsimp only
  have hsc := sumSqDigits_PsiMinusArith (n := 2) le_rfl k
    (z := initMinusArith 2 (by omega)) (by dsimp [initMinusArith]; omega)
  have hfix := thm_arith_psiminus_one_or_two (n := 2) (Or.inr rfl)
  exact hsc.trans (congrArg (PsiMinusArith k) hfix)

/-- **Theorem `thm:arithFibonacci-ii` (Section 7, line 839)**: For `N = 2n + 1` (`3 ≤ n`),
`k ≥ 0`, and `b = F_{2n} + F_{2n - 1} k`, the iterates of `S_b` starting at
`(F_2 + F_1 k).(F_{2n - 1} + F_{2n - 2} k)|_b` form a cycle of length at least `2` with
terminal element `(F_n + F_{n - 1} k).(F_{n + 1} + F_n k)|_b` (`n` even) or
`(F_{n + 1} + F_n k).(F_n + F_{n - 1} k)|_b` (`n` odd). -/
theorem thm_arithFibonacci_ii {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    let b := Nat.fib (2 * n) + Nat.fib (2 * n - 1) * k
    IsCycleWithTerminal (sumSqDigits b)
      ((Nat.fib 2 + Nat.fib 1 * k) * b + (Nat.fib (2 * n - 1) + Nat.fib (2 * n - 2) * k))
      (if Even n then
        (Nat.fib n + Nat.fib (n - 1) * k) * b + (Nat.fib (n + 1) + Nat.fib n * k)
      else
        (Nat.fib (n + 1) + Nat.fib n * k) * b + (Nat.fib n + Nat.fib (n - 1) * k)) := by
  have ha_lt : (initMinusArith n (by omega)).fst < 2 * n := by
    dsimp [initMinusArith]; omega
  have hz_lt : (termMinusArith n (by omega)).fst < 2 * n := by
    dsimp [termMinusArith]; split_ifs <;> omega
  have hsub : IsCycleWithTerminal (psiMinusArithSub (n := n))
      ⟨initMinusArith n (by omega), ha_lt⟩ ⟨termMinusArith n (by omega), hz_lt⟩ := by
    refine isCycleWithTerminal_of_bijective ?_ ?_ ?_
    · refine ⟨fun w₁ w₂ h ↦ Subtype.ext
        ((psiMinusArith_bijective (odd_two_mul_add_one n)).injective
          (congrArg Subtype.val h)), fun w ↦ ?_⟩
      obtain ⟨u, hu⟩ := (psiMinusArith_bijective (odd_two_mul_add_one n)).surjective w.1
      have hu_lt : u.fst < 2 * n := by
        have hw_lt := w.2
        have hsum := u.sum_eq
        have h1 : (psiMinusArith (odd_two_mul_add_one n) u).fst = w.1.fst :=
          congrArg PairsMinusArith.fst hu
        dsimp [psiMinusArith] at h1
        omega
      exact ⟨⟨u, hu_lt⟩, Subtype.ext hu⟩
    · intro hfix
      have hfix0 : Function.IsFixedPt (psiMinusArith (odd_two_mul_add_one n))
          (initMinusArith n (by omega)) := congrArg Subtype.val hfix
      have hmp1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix0
      have hge2 := (isCycleWithTerminal_iff.mp (thm_arith_psiminus hn)).1
      omega
    · exact Subtype.ext (thm_arith_psiminus hn).map_terminal
  have hcyc := hsub.map_of_semiconj_inj
    (injective_PsiMinusArithSub (show 2 ≤ n by omega) k)
    (semiconj_PsiMinusArithSub (show 2 ≤ n by omega) k)
  have hb_eq : Nat.fib (2 * n + 1 - 1) + Nat.fib (2 * n + 1 - 2) * k =
      Nat.fib (2 * n) + Nat.fib (2 * n - 1) * k := by
    have h1 : 2 * n + 1 - 1 = 2 * n := by omega
    have h2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    rw [h1, h2]
  have hinit : PsiMinusArith k (initMinusArith n (by omega)) =
      (Nat.fib 2 + Nat.fib 1 * k) * (Nat.fib (2 * n) + Nat.fib (2 * n - 1) * k) +
      (Nat.fib (2 * n - 1) + Nat.fib (2 * n - 2) * k) := by
    dsimp only [PsiMinusArith, initMinusArith]
    have h1 : 2 * n + 1 - 1 = 2 * n := by omega
    have h2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    rw [h1, h2]
  have hterm : PsiMinusArith k (termMinusArith n (by omega)) =
      if Even n then
        (Nat.fib n + Nat.fib (n - 1) * k) * (Nat.fib (2 * n) + Nat.fib (2 * n - 1) * k) +
        (Nat.fib (n + 1) + Nat.fib n * k)
      else
        (Nat.fib (n + 1) + Nat.fib n * k) * (Nat.fib (2 * n) + Nat.fib (2 * n - 1) * k) +
        (Nat.fib n + Nat.fib (n - 1) * k) := by
    dsimp only [PsiMinusArith, termMinusArith]
    have h1 : 2 * n + 1 - 1 = 2 * n := by omega
    have h2 : 2 * n + 1 - 2 = 2 * n - 1 := by omega
    rw [h1, h2]
    split_ifs <;> rfl
  dsimp only [PsiMinusArithSub] at hcyc
  rw [hb_eq, hinit, hterm] at hcyc
  exact hcyc

end

end Papers.arxiv_2310_04439
