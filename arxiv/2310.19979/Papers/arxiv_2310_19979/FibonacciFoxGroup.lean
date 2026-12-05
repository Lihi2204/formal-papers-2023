module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.FoxWheelPresentation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Fibonacci Structure of the Reduced Fox Coloring Group of Wheel Graphs

Formalizes Section 2 and Theorem 1.6 of Christiana, Guo, and Przytycki (`arXiv:2310.19979`):
- Lucas numbers `lucas n = F_{n-1} + F_{n+1}` and product-to-sum identities (Proposition 2.12,
  Remark 2.11),
- Equivalence between the reduced Goeritz matrix of Przytycki and `A_{2n}` (Remark 2.10),
- Unimodular column and row reduction of `A_{2n}` for odd and even `n` (Lemmas 2.8 and 2.9),
- Main structure theorem `Col^{red}(D_n) ≃ ℤ_{F_{n-1}+F_{n+1}} ⊕ ℤ_{F_{n-1}+F_{n+1}}` (`n` odd)
  and `ℤ_{5F_n} ⊕ ℤ_{F_n}` (`n` even) (Theorems 1.6 and 2.6), with `n = 2, ..., 7` specializations
  and a torsion counterexample for the sum-all-generators quotient of Definition 1.5 on `D_2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_19979

open TauCeti Matrix

section LucasIdentities

/-- The `n`-th Lucas number `L_n = F_{n-1} + F_{n+1}` extended to all `n : ℤ`. -/
def lucas (n : ℤ) : ℤ :=
  Int.fib (n - 1) + Int.fib (n + 1)

@[simp] theorem lucas_zero : lucas 0 = 2 := by
  simp [lucas, Int.fib_neg_one]

@[simp] theorem lucas_one : lucas 1 = 1 := by
  simp [lucas]

theorem lucas_add_two (n : ℤ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  simp only [lucas]
  have h1 : n + 2 - 1 = (n - 1) + 2 := by ring
  have h2 : n + 2 + 1 = (n + 1) + 2 := by ring
  have h3 : n + 1 - 1 = (n - 1) + 1 := by ring
  have h4 : n + 1 + 1 = (n + 1) + 1 := rfl
  rw [h1, h2, h3, h4, Int.fib_add_two, Int.fib_add_two]
  ring

/-- Alternating sign `(-1)^n` on `ℤ`. -/
def signPow (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

@[simp] theorem signPow_zero : signPow 0 = 1 := rfl
@[simp] theorem signPow_one : signPow 1 = -1 := rfl
@[simp] theorem signPow_neg_one : signPow (-1) = -1 := rfl

theorem signPow_add_two (n : ℤ) : signPow (n + 2) = signPow n := by
  simp only [signPow]
  split_ifs <;> omega

theorem signPow_add_one (n : ℤ) : signPow (n + 1) = -signPow n := by
  simp only [signPow]
  split_ifs <;> omega

/-- Product-to-sum identity `F_m L_n = F_{m+n} + (-1)^n F_{m-n}` (Proposition 2.12). -/
theorem intFib_mul_lucas (m n : ℤ) :
    Int.fib m * lucas n = Int.fib (m + n) + signPow n * Int.fib (m - n) := by
  let d : ℤ → ℤ := fun k ↦
    Int.fib m * lucas k - (Int.fib (m + k) + signPow k * Int.fib (m - k))
  have hd_rec : ∀ k : ℤ, d (k + 2) = d (k + 1) + d k := fun k ↦ by
    dsimp only [d]
    have h1 : m + (k + 2) = (m + k) + 2 := by ring
    have h2 : m + (k + 1) = (m + k) + 1 := by ring
    have h3 : m - k = (m - (k + 2)) + 2 := by ring
    have h4 : m - (k + 1) = (m - (k + 2)) + 1 := by ring
    have hfib_sub : Int.fib (m - (k + 2)) = Int.fib (m - k) - Int.fib (m - (k + 1)) := by
      have hf := Int.fib_add_two (n := m - (k + 2))
      rw [← h3, ← h4] at hf
      linarith
    rw [lucas_add_two, h1, h2, Int.fib_add_two, signPow_add_two, signPow_add_one, hfib_sub]
    ring
  have hd0 : d 0 = 0 := by
    dsimp only [d]
    simp
    ring
  have hd1 : d 1 = 0 := by
    dsimp only [d]
    have h1 : m + 1 = (m - 1) + 2 := by ring
    have h2 : m = (m - 1) + 1 := by ring
    rw [lucas_one, signPow_one, h1, Int.fib_add_two, ← h2]
    ring
  have hpair : ∀ k : ℤ, d k = 0 ∧ d (k + 1) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨hd0, hd1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h := hd_rec i
      have hi1 : (i : ℤ) + 1 + 1 = (i : ℤ) + 2 := by ring
      rw [ih.1, ih.2] at h
      rw [hi1]
      linarith
    | pred i ih =>
      have h := hd_rec (-(i : ℤ) - 1)
      have h1 : (-(i : ℤ) - 1) + 2 = -(i : ℤ) + 1 := by ring
      have h2 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
      rw [h1, h2, ih.1, ih.2] at h
      refine ⟨by linarith, ?_⟩
      rw [h2]
      exact ih.1
  exact sub_eq_zero.1 (hpair n).1

/-- Equivalent form `F_m L_n = F_{m+n} - (-1)^m F_{n-m}` (Proposition 2.12). -/
theorem intFib_mul_lucas_sub (m n : ℤ) :
    Int.fib m * lucas n = Int.fib (m + n) - signPow m * Int.fib (n - m) := by
  rw [intFib_mul_lucas]
  have hneg : Int.fib (n - m) = -(signPow (m - n) * Int.fib (m - n)) := by
    have h := Int.fib_neg (m - n)
    have hnm : -(m - n) = n - m := by ring
    rw [hnm] at h
    rw [h]
    simp only [signPow, Int.even_iff]
    split_ifs <;> ring
  rw [hneg]
  have hp : signPow m * signPow (m - n) = signPow n := by
    simp only [signPow]
    split_ifs <;> omega
  calc
    Int.fib (m + n) + signPow n * Int.fib (m - n)
      = Int.fib (m + n) + (signPow m * signPow (m - n)) * Int.fib (m - n) := by rw [hp]
    _ = Int.fib (m + n) - signPow m * -(signPow (m - n) * Int.fib (m - n)) := by ring

/-- `F_{2n} = F_n (F_{n-1} + F_{n+1})` (Remark 2.11). -/
theorem fib_two_mul_eq_mul_lucas (n : ℤ) :
    Int.fib (2 * n) = Int.fib n * lucas n := by
  have h := intFib_mul_lucas n n
  have h2 : n + n = 2 * n := by ring
  rw [h2, sub_self, Int.fib_zero, mul_zero, add_zero] at h
  exact h.symm

/-- `F_{2n-1} - 1 = F_n (F_{n-2} + F_n)` for even `n = 2k` (Remark 2.11). -/
theorem fib_two_mul_sub_one_sub_one_even (k : ℤ) :
    Int.fib (2 * (2 * k) - 1) - 1 =
      Int.fib (2 * k) * (Int.fib (2 * k - 2) + Int.fib (2 * k)) := by
  have h := intFib_mul_lucas (2 * k) (2 * k - 1)
  have hl : lucas (2 * k - 1) = Int.fib (2 * k - 2) + Int.fib (2 * k) := by
    simp only [lucas]; ring_nf
  have hsum : 2 * k + (2 * k - 1) = 2 * (2 * k) - 1 := by ring
  have hdiff : 2 * k - (2 * k - 1) = 1 := by ring
  have hp : signPow (2 * k - 1) = -1 := by
    simp only [signPow]; split_ifs <;> omega
  rw [hl, hsum, hdiff, hp, Int.fib_one] at h
  linarith

/-- `F_{2n-1} - 1 = F_{n-1} (F_{n-1} + F_{n+1})` for odd `n = 2k + 1` (Remark 2.11). -/
theorem fib_two_mul_sub_one_sub_one_odd (k : ℤ) :
    Int.fib (2 * (2 * k + 1) - 1) - 1 =
      Int.fib (2 * k) * lucas (2 * k + 1) := by
  have h := intFib_mul_lucas (2 * k) (2 * k + 1)
  have hsum : 2 * k + (2 * k + 1) = 2 * (2 * k + 1) - 1 := by ring
  have hdiff : 2 * k - (2 * k + 1) = -1 := by ring
  have hp : signPow (2 * k + 1) = -1 := by
    simp only [signPow]; split_ifs <;> omega
  rw [hsum, hdiff, hp, Int.fib_neg_one] at h
  linarith

end LucasIdentities

section GoeritzComparison

/-- Reduced Goeritz presentation matrix of `D(W_n)` from Przytycki `[Prz2]` (Remark 2.10). -/
def goeritzReducedMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![chebS (3 : ℤ) ((n : ℤ) - 1), 1 - chebS (3 : ℤ) (n : ℤ);
     chebS (3 : ℤ) ((n : ℤ) - 2) + 1, -chebS (3 : ℤ) ((n : ℤ) - 1)]

/-- Equivalence of `goeritzReducedMatrix n` and `foxMatrix n` via invertible `GL₂(ℤ)` row and
column operations (Remark 2.10). -/
theorem exists_gl2_goeritzReducedMatrix_eq_foxMatrix (n : ℕ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧ U * goeritzReducedMatrix n * V = foxMatrix n := by
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; -1, -1]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · have hdet : U.det = -1 := by simp [U, Matrix.det_fin_two]
    rw [hdet]; exact isUnit_neg_one
  · have hdet : V.det = -1 := by simp [V, Matrix.det_fin_two]
    rw [hdet]; exact isUnit_neg_one
  · have hs0 : chebS (3 : ℤ) ((n : ℤ) - 1) = Int.fib (2 * (n : ℤ)) := by
      rw [← fib_two_mul_eq_chebS n, ← Int.fib_natCast]
      push_cast; rfl
    have hs1 : chebS (3 : ℤ) (n : ℤ) = Int.fib (2 * (n : ℤ) + 2) := by
      have h := fib_two_mul_eq_chebS (n + 1)
      have hn1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [hn1] at h
      rw [← h, ← Int.fib_natCast]
      push_cast; ring_nf
    have hs2 : chebS (3 : ℤ) ((n : ℤ) - 2) = Int.fib (2 * (n : ℤ) - 2) := by
      cases n with
      | zero => simp [Int.fib_neg_two]
      | succ m =>
        have h : chebS (3 : ℤ) (((m + 1 : ℕ) : ℤ) - 2) = (Nat.fib (2 * m) : ℤ) := by
          convert (fib_two_mul_eq_chebS m).symm using 2
          push_cast; ring
        rw [h, ← Int.fib_natCast]
        push_cast; ring_nf
    have hf1 : Int.fib (2 * (n : ℤ) + 2) =
        Int.fib (2 * (n : ℤ) + 1) + Int.fib (2 * (n : ℤ)) := by
      rw [Int.fib_add_two]; ring
    have hf2 : Int.fib (2 * (n : ℤ)) =
        Int.fib (2 * (n : ℤ) - 1) + Int.fib (2 * (n : ℤ) - 2) := by
      have hf := Int.fib_add_two (n := 2 * (n : ℤ) - 2)
      have h1 : (2 * (n : ℤ) - 2) + 2 = 2 * (n : ℤ) := by ring
      have h2 : (2 * (n : ℤ) - 2) + 1 = 2 * (n : ℤ) - 1 := by ring
      rw [h1, h2] at hf
      linarith
    have hf3 : Int.fib (2 * (n : ℤ) + 1) =
        Int.fib (2 * (n : ℤ)) + Int.fib (2 * (n : ℤ) - 1) := by
      have hf := Int.fib_add_two (n := 2 * (n : ℤ) - 1)
      have h1 : (2 * (n : ℤ) - 1) + 2 = 2 * (n : ℤ) + 1 := by ring
      have h2 : (2 * (n : ℤ) - 1) + 1 = 2 * (n : ℤ) := by ring
      rw [h1, h2] at hf
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, goeritzReducedMatrix, foxMatrix_def, hs0, hs1, hs2] <;>
      ring_nf at * <;> linarith

end GoeritzComparison

section UnimodularReduction

/-- The `k`-th intermediate `2 × 2` matrix `A_{2n-2k}` in the column reduction of `A_{2n}`
(Lemma 2.8). -/
def foxStepMatrix (n k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Int.fib (2 * n - 2 * k) + Int.fib (2 * k),
     Int.fib (2 * n - (2 * k + 1)) - Int.fib (2 * k + 1);
     Int.fib (2 * n - (2 * k - 1)) - Int.fib (2 * k - 1),
     Int.fib (2 * n - 2 * k) + Int.fib (2 * k)]

theorem foxStepMatrix_zero (n : ℕ) : foxStepMatrix n 0 = foxMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [foxStepMatrix, foxMatrix_def, Int.fib_neg_one]

/-- Single `SL₂(ℤ)` column-reduction step `A_{2n-2k} * [[1, -1], [-1, 2]] = A_{2n-2(k+1)}`
(Lemma 2.8 (1)-(2)). -/
theorem foxStepMatrix_mul_step (n k : ℤ) :
    foxStepMatrix n k * !![1, -1; -1, 2] = foxStepMatrix n (k + 1) := by
  have ha : Int.fib (2 * n - 2 * k) =
      Int.fib (2 * n - 2 * k - 1) + Int.fib (2 * n - 2 * k - 2) := by
    have hf := Int.fib_add_two (n := 2 * n - 2 * k - 2)
    have h1 : 2 * n - 2 * k - 2 + 2 = 2 * n - 2 * k := by ring
    have h2 : 2 * n - 2 * k - 2 + 1 = 2 * n - 2 * k - 1 := by ring
    rw [h1, h2] at hf; linarith
  have hb : Int.fib (2 * n - 2 * k + 1) =
      Int.fib (2 * n - 2 * k) + Int.fib (2 * n - 2 * k - 1) := by
    have hf := Int.fib_add_two (n := 2 * n - 2 * k - 1)
    have h1 : 2 * n - 2 * k - 1 + 2 = 2 * n - 2 * k + 1 := by ring
    have h2 : 2 * n - 2 * k - 1 + 1 = 2 * n - 2 * k := by ring
    rw [h1, h2] at hf; linarith
  have hc : Int.fib (2 * n - 2 * k - 1) =
      Int.fib (2 * n - 2 * k - 2) + Int.fib (2 * n - 2 * k - 3) := by
    have hf := Int.fib_add_two (n := 2 * n - 2 * k - 3)
    have h1 : 2 * n - 2 * k - 3 + 2 = 2 * n - 2 * k - 1 := by ring
    have h2 : 2 * n - 2 * k - 3 + 1 = 2 * n - 2 * k - 2 := by ring
    rw [h1, h2] at hf; linarith
  have hd1 : Int.fib (2 * k + 2) = Int.fib (2 * k + 1) + Int.fib (2 * k) := by
    rw [Int.fib_add_two]; ring
  have hd2 : Int.fib (2 * k + 1) = Int.fib (2 * k) + Int.fib (2 * k - 1) := by
    have hf := Int.fib_add_two (n := 2 * k - 1)
    have h1 : 2 * k - 1 + 2 = 2 * k + 1 := by ring
    have h2 : 2 * k - 1 + 1 = 2 * k := by ring
    rw [h1, h2] at hf; linarith
  have hd3 : Int.fib (2 * k + 3) = Int.fib (2 * k + 2) + Int.fib (2 * k + 1) := by
    have hf := Int.fib_add_two (n := 2 * k + 1)
    have h1 : 2 * k + 1 + 2 = 2 * k + 3 := by ring
    have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [h1, h2] at hf; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [foxStepMatrix] <;> ring_nf at * <;> linarith

theorem foxMatrix_mul_step_pow (n : ℕ) (k : ℕ) :
    foxMatrix n * (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ^ k =
      foxStepMatrix n k := by
  induction k with
  | zero =>
    simp [foxStepMatrix_zero]
  | succ m ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, foxStepMatrix_mul_step]
    push_cast; rfl

/-- Unimodular reduction of `A_{2n}` to `diag(L_n, L_n)` for odd `n = 2m + 1` (Lemma 2.8). -/
theorem exists_gl2_foxMatrix_odd (m : ℕ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧
        U * foxMatrix (2 * m + 1) * V =
          !![lucas (2 * (m : ℤ) + 1), 0; 0, lucas (2 * (m : ℤ) + 1)] := by
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 2]
  let R : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
  refine ⟨1, S ^ (m + 1) * R, by simp, ?_, ?_⟩
  · have hdetS : S.det = 1 := by simp [S, Matrix.det_fin_two]
    have hdetR : R.det = 1 := by simp [R, Matrix.det_fin_two]
    rw [Matrix.det_mul, Matrix.det_pow, hdetS, hdetR, one_pow, mul_one]
    exact isUnit_one
  · rw [Matrix.one_mul, ← Matrix.mul_assoc, foxMatrix_mul_step_pow]
    have hfib_sum : Int.fib (2 * (m : ℤ) + 2) =
        Int.fib (2 * (m : ℤ) + 1) + Int.fib (2 * (m : ℤ)) := by
      rw [Int.fib_add_two]; ring
    have hfib_three : Int.fib (2 * (m : ℤ) + 3) =
        Int.fib (2 * (m : ℤ) + 2) + Int.fib (2 * (m : ℤ) + 1) := by
      have hf := Int.fib_add_two (n := 2 * (m : ℤ) + 1)
      have ha : 2 * (m : ℤ) + 1 + 2 = 2 * (m : ℤ) + 3 := by ring
      have hb : 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 := by ring
      rw [ha, hb] at hf; linarith
    have hfib_sub : Int.fib (2 * (m : ℤ) + 1) =
        Int.fib (2 * (m : ℤ)) + Int.fib (2 * (m : ℤ) - 1) := by
      have hf := Int.fib_add_two (n := 2 * (m : ℤ) - 1)
      have ha : 2 * (m : ℤ) - 1 + 2 = 2 * (m : ℤ) + 1 := by ring
      have hb : 2 * (m : ℤ) - 1 + 1 = 2 * (m : ℤ) := by ring
      rw [ha, hb] at hf; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [foxStepMatrix, R, lucas] <;> ring_nf at *; linarith

/-- Unimodular reduction of `A_{2n}` to `diag(5 F_n, F_n)` for even `n = 2m` (Lemma 2.9). -/
theorem exists_gl2_foxMatrix_even (m : ℕ) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧
        U * foxMatrix (2 * m) * V =
          !![5 * Int.fib (2 * (m : ℤ)), 0; 0, Int.fib (2 * (m : ℤ))] := by
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 2]
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; -1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2, 1]
  refine ⟨U, S ^ m * R, ?_, ?_, ?_⟩
  · have hdetU : U.det = 1 := by simp [U, Matrix.det_fin_two]
    rw [hdetU]; exact isUnit_one
  · have hdetS : S.det = 1 := by simp [S, Matrix.det_fin_two]
    have hdetR : R.det = 1 := by simp [R, Matrix.det_fin_two]
    rw [Matrix.det_mul, Matrix.det_pow, hdetS, hdetR, one_pow, mul_one]
    exact isUnit_one
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc U, foxMatrix_mul_step_pow]
    have hfib : Int.fib (2 * (m : ℤ) + 1) = Int.fib (2 * (m : ℤ)) + Int.fib (2 * (m : ℤ) - 1) := by
      have hf := Int.fib_add_two (n := 2 * (m : ℤ) - 1)
      have ha : 2 * (m : ℤ) - 1 + 2 = 2 * (m : ℤ) + 1 := by ring
      have hb : 2 * (m : ℤ) - 1 + 1 = 2 * (m : ℤ) := by ring
      rw [ha, hb] at hf; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, R, foxStepMatrix] <;> ring_nf at * <;> linarith

end UnimodularReduction

section CokernelInvariance

/-- Row space of a `2 × 2` integer matrix in `Fin 2 → ℤ`. -/
def matRowSpace (M : Matrix (Fin 2) (Fin 2) ℤ) : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ (Set.range fun i ↦ M i)

theorem matRowSpace_mul_left_eq {U M : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnit U.det) :
    matRowSpace (U * M) = matRowSpace M := by
  have hle : ∀ (A B : Matrix (Fin 2) (Fin 2) ℤ), matRowSpace (A * B) ≤ matRowSpace B := by
    intro A B
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
    have hrow : (A * B) i = A i 0 • B 0 + A i 1 • B 1 := by
      ext j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [SetLike.mem_coe, hrow]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine le_antisymm (hle U M) ?_
  have hinv : U⁻¹ * (U * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  calc
    matRowSpace M = matRowSpace (U⁻¹ * (U * M)) := by rw [hinv]
    _ ≤ matRowSpace (U * M) := hle U⁻¹ (U * M)

/-- Right multiplication by a unimodular `2 × 2` integer matrix induces a `ℤ`-linear isomorphism on
row-relation cokernels. -/
def cokernelEquivMulRight {M V : Matrix (Fin 2) (Fin 2) ℤ} (hV : IsUnit V.det) :
    ((Fin 2 → ℤ) ⧸ matRowSpace M) ≃ₗ[ℤ] ((Fin 2 → ℤ) ⧸ matRowSpace (M * V)) :=
  let vecMulLin (A : Matrix (Fin 2) (Fin 2) ℤ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v ↦ v ᵥ* A
      map_add' := fun u v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct]; ring }
  let fwd : ((Fin 2 → ℤ) ⧸ matRowSpace M) →ₗ[ℤ] ((Fin 2 → ℤ) ⧸ matRowSpace (M * V)) :=
    (matRowSpace M).liftQ ((matRowSpace (M * V)).mkQ.comp (vecMulLin V))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hrow : vecMulLin V (M i) = (M * V) i := by
          ext j; simp [vecMulLin, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hrow]
        exact Submodule.subset_span ⟨i, rfl⟩))
  let bwd : ((Fin 2 → ℤ) ⧸ matRowSpace (M * V)) →ₗ[ℤ] ((Fin 2 → ℤ) ⧸ matRowSpace M) :=
    (matRowSpace (M * V)).liftQ ((matRowSpace M).mkQ.comp (vecMulLin V⁻¹))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hrow : vecMulLin V⁻¹ ((M * V) i) = M i := by
          have h1 : (M * V) i = (M i) ᵥ* V := by
            ext j; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
        rw [hrow]
        exact Submodule.subset_span ⟨i, rfl⟩))
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have h1 : bwd (Submodule.Quotient.mk v) = (matRowSpace M).mkQ (vecMulLin V⁻¹ v) := rfl
        have h2 : fwd ((matRowSpace M).mkQ (vecMulLin V⁻¹ v)) =
            (matRowSpace (M * V)).mkQ (vecMulLin V (vecMulLin V⁻¹ v)) := rfl
        rw [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]
        dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
        rfl)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have h1 : fwd (Submodule.Quotient.mk v) = (matRowSpace (M * V)).mkQ (vecMulLin V v) := rfl
        have h2 : bwd ((matRowSpace (M * V)).mkQ (vecMulLin V v)) =
            (matRowSpace M).mkQ (vecMulLin V⁻¹ (vecMulLin V v)) := rfl
        rw [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]
        dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
        rfl)

/-- Cokernel of a diagonal `2 × 2` integer matrix `diag(d₁, d₂)` is `ZMod |d₁| × ZMod |d₂|`. -/
def diagonalCokernelEquiv (d₁ d₂ : ℤ) :
    ((Fin 2 → ℤ) ⧸ matRowSpace !![d₁, 0; 0, d₂]) ≃ₗ[ℤ]
      ZMod d₁.natAbs × ZMod d₂.natAbs :=
  let f : (Fin 2 → ℤ) →ₗ[ℤ] ZMod d₁.natAbs × ZMod d₂.natAbs :=
    { toFun := fun v ↦ ((v 0 : ZMod d₁.natAbs), (v 1 : ZMod d₂.natAbs))
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp }
  have hker : LinearMap.ker f = matRowSpace !![d₁, 0; 0, d₂] := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have h0 : (d₁ : ℤ) ∣ v 0 := by
        have h0' : ((v 0 : ZMod d₁.natAbs)) = 0 := congrArg Prod.fst hv
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
        exact Int.natAbs_dvd.1 h0'
      have h1 : (d₂ : ℤ) ∣ v 1 := by
        have h1' : ((v 1 : ZMod d₂.natAbs)) = 0 := congrArg Prod.snd hv
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1'
        exact Int.natAbs_dvd.1 h1'
      rcases h0 with ⟨q₀, hq₀⟩
      rcases h1 with ⟨q₁, hq₁⟩
      have hv_eq : v = q₀ • (!![d₁, 0; 0, d₂] 0) + q₁ • (!![d₁, 0; 0, d₂] 1) := by
        ext i; fin_cases i <;> simp [hq₀, hq₁, mul_comm]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      fin_cases i
      · ext <;> simp [f, ZMod.intCast_zmod_eq_zero_iff_dvd]
      · ext <;> simp [f, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨![x, y], rfl⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

end CokernelInvariance

section MainTheorems

/-- Structure of `Col^{red}(D_{2m+1})` for odd `n = 2m + 1` (Lemma 2.8). -/
theorem reducedFoxColoringGroup_wheelDiagram_odd (m : ℕ) :
    Nonempty
      (ReducedFoxColoringGroup (wheelDiagram (2 * m + 1)).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
        ZMod (Nat.fib (2 * m) + Nat.fib (2 * m + 2)) ×
          ZMod (Nat.fib (2 * m) + Nat.fib (2 * m + 2))) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_foxMatrix_odd m
  let e1 := reducedFoxColoringGroupWheelEquivCokernel (by omega : 1 ≤ 2 * m + 1)
  have hrow_eq : foxRowSpace (2 * m + 1) = matRowSpace (U * foxMatrix (2 * m + 1)) :=
    (matRowSpace_mul_left_eq hU).symm
  let e2 := Submodule.quotEquivOfEq _ _ hrow_eq
  let e3 := cokernelEquivMulRight (M := U * foxMatrix (2 * m + 1)) hV
  let e4 := Submodule.quotEquivOfEq _ _ (congrArg matRowSpace hUV)
  let e5 := diagonalCokernelEquiv (lucas (2 * (m : ℤ) + 1)) (lucas (2 * (m : ℤ) + 1))
  have hnat : (lucas (2 * (m : ℤ) + 1)).natAbs =
      Nat.fib (2 * m) + Nat.fib (2 * m + 2) := by
    have hl : lucas (2 * (m : ℤ) + 1) =
        ((Nat.fib (2 * m) + Nat.fib (2 * m + 2) : ℕ) : ℤ) := by
      have h1 : 2 * (m : ℤ) + 1 - 1 = ((2 * m : ℕ) : ℤ) := by push_cast; ring
      have h2 : 2 * (m : ℤ) + 1 + 1 = ((2 * m + 2 : ℕ) : ℤ) := by push_cast; ring
      simp only [lucas, h1, h2, ← Int.fib_natCast, Nat.cast_add]
    rw [hl, Int.natAbs_natCast]
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (hnat ▸ e5))))⟩

/-- Structure of `Col^{red}(D_{2m})` for even `n = 2m` with `1 ≤ m` (Lemma 2.9). -/
theorem reducedFoxColoringGroup_wheelDiagram_even {m : ℕ} (hm : 1 ≤ m) :
    Nonempty
      (ReducedFoxColoringGroup (wheelDiagram (2 * m)).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
        ZMod (5 * Nat.fib (2 * m)) × ZMod (Nat.fib (2 * m))) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_gl2_foxMatrix_even m
  let e1 := reducedFoxColoringGroupWheelEquivCokernel (by omega : 1 ≤ 2 * m)
  have hrow_eq : foxRowSpace (2 * m) = matRowSpace (U * foxMatrix (2 * m)) :=
    (matRowSpace_mul_left_eq hU).symm
  let e2 := Submodule.quotEquivOfEq _ _ hrow_eq
  let e3 := cokernelEquivMulRight (M := U * foxMatrix (2 * m)) hV
  let e4 := Submodule.quotEquivOfEq _ _ (congrArg matRowSpace hUV)
  let e5 := diagonalCokernelEquiv (5 * Int.fib (2 * (m : ℤ))) (Int.fib (2 * (m : ℤ)))
  have hnat1 : (5 * Int.fib (2 * (m : ℤ))).natAbs = 5 * Nat.fib (2 * m) := by
    have hf : 5 * Int.fib (2 * (m : ℤ)) = ((5 * Nat.fib (2 * m) : ℕ) : ℤ) := by
      simp [← Int.fib_natCast]
    rw [hf, Int.natAbs_natCast]
  have hnat2 : (Int.fib (2 * (m : ℤ))).natAbs = Nat.fib (2 * m) := by
    have hf : Int.fib (2 * (m : ℤ)) = ((Nat.fib (2 * m) : ℕ) : ℤ) := by
      simp [← Int.fib_natCast]
    rw [hf, Int.natAbs_natCast]
  exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (hnat1 ▸ hnat2 ▸ e5))))⟩

/-- Main structure theorem for `Col^{red}(D_n)` of wheel diagrams (`1 ≤ n`)
(Theorems 1.6 and 2.6). -/
theorem reducedFoxColoringGroup_wheelDiagram {n : ℕ} (hn : 1 ≤ n) :
    if n % 2 = 1 then
      Nonempty
        (ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) ≃ₗ[ℤ]
          ZMod (Nat.fib (n - 1) + Nat.fib (n + 1)) ×
            ZMod (Nat.fib (n - 1) + Nat.fib (n + 1)))
    else
      Nonempty
        (ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) ≃ₗ[ℤ]
          ZMod (5 * Nat.fib n) × ZMod (Nat.fib n)) := by
  split_ifs with hodd
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    simpa [Nat.add_sub_cancel] using reducedFoxColoringGroup_wheelDiagram_odd m
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact reducedFoxColoringGroup_wheelDiagram_even (by omega)

/-- Concrete specializations of Theorem 1.6 for `n = 2, 3, 4, 5, 6, 7`. -/
theorem reducedFoxColoringGroup_wheelDiagram_two :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 2).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 5 × ZMod 1) := by
  have h := reducedFoxColoringGroup_wheelDiagram_even (m := 1) (by omega)
  rw [show Nat.fib (2 * 1) = 1 by decide] at h
  exact h

theorem reducedFoxColoringGroup_wheelDiagram_three :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 3).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 4 × ZMod 4) := by
  have h := reducedFoxColoringGroup_wheelDiagram_odd 1
  rw [show Nat.fib (2 * 1) + Nat.fib (2 * 1 + 2) = 4 by decide] at h
  exact h

theorem reducedFoxColoringGroup_wheelDiagram_four :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 4).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 15 × ZMod 3) := by
  have h := reducedFoxColoringGroup_wheelDiagram_even (m := 2) (by omega)
  rw [show Nat.fib (2 * 2) = 3 by decide] at h
  exact h

theorem reducedFoxColoringGroup_wheelDiagram_five :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 5).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 11 × ZMod 11) := by
  have h := reducedFoxColoringGroup_wheelDiagram_odd 2
  rw [show Nat.fib (2 * 2) + Nat.fib (2 * 2 + 2) = 11 by decide] at h
  exact h

theorem reducedFoxColoringGroup_wheelDiagram_six :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 6).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 40 × ZMod 8) := by
  have h := reducedFoxColoringGroup_wheelDiagram_even (m := 3) (by omega)
  rw [show Nat.fib (2 * 3) = 8 by decide] at h
  exact h

theorem reducedFoxColoringGroup_wheelDiagram_seven :
    Nonempty (ReducedFoxColoringGroup (wheelDiagram 7).toPDCode (wheelBaseGen (by omega)) ≃ₗ[ℤ]
      ZMod 29 × ZMod 29) := by
  have h := reducedFoxColoringGroup_wheelDiagram_odd 3
  rw [show Nat.fib (2 * 3) + Nat.fib (2 * 3 + 2) = 29 by decide] at h
  exact h

/-- Counterexample to the sum-all-generators formulation in Definition 1.5: on `D_2 =
wheelDiagram 2`, `sumZeroReducedFoxColoringGroup` admits a
surjection onto `ZMod 16` (from `foxColoringAugmentation`), so it cannot be isomorphic (or even
equinumerous) to `ZMod 5`. -/
theorem sumZeroReducedFoxColoringGroup_wheelDiagram_two_not_equiv_zmod_five :
    ¬ Nonempty (sumZeroReducedFoxColoringGroup (wheelDiagram 2).toPDCode ≃ ZMod 5) := by
  rintro ⟨e⟩
  let S : Submodule ℤ (FoxColoringGroup (wheelDiagram 2).toPDCode) :=
    Submodule.span ℤ ({∑ g : FoxGen (wheelDiagram 2).toPDCode,
      foxColoringGenerator (wheelDiagram 2).toPDCode g} : Set _)
  let mk16 : ℤ →ₗ[ℤ] ZMod 16 :=
    { toFun := Int.cast
      map_add' := fun a b ↦ Int.cast_add a b
      map_smul' := fun r a ↦ by simp }
  let aug16 : (FoxColoringGroup (wheelDiagram 2).toPDCode ⧸ S) →ₗ[ℤ] ZMod 16 :=
    S.liftQ
      (mk16.comp (foxColoringAugmentation (wheelDiagram 2).toPDCode))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (by
        rw [LinearMap.mem_ker, LinearMap.comp_apply,
          foxColoringAugmentation_sum_all_wheelDiagram_two]
        decide))
  have hsurj : Function.Surjective aug16 := by
    intro c
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    let g0 : FoxGen (wheelDiagram 2).toPDCode := wheelBaseGen (by omega)
    refine ⟨S.mkQ (k • foxColoringGenerator _ g0), ?_⟩
    dsimp only [aug16]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, map_zsmul, LinearMap.comp_apply,
      foxColoringAugmentation_foxColoringGenerator]
    simp [mk16]
  have hfin : Finite (FoxColoringGroup (wheelDiagram 2).toPDCode ⧸ S) :=
    Finite.of_equiv (ZMod 5) e.symm
  let instFin : Fintype (FoxColoringGroup (wheelDiagram 2).toPDCode ⧸ S) :=
    Fintype.ofFinite _
  have hle : Fintype.card (ZMod 16) ≤
      @Fintype.card (FoxColoringGroup (wheelDiagram 2).toPDCode ⧸ S) instFin :=
    @Fintype.card_le_of_surjective _ _ instFin _ aug16 hsurj
  have heq : @Fintype.card (FoxColoringGroup (wheelDiagram 2).toPDCode ⧸ S) instFin = 5 := by
    simpa using @Fintype.card_congr _ _ instFin _ e
  simp [heq] at hle

end MainTheorems

end Papers.arxiv_2310_19979
