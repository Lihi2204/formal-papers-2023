module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v2),
   https://arxiv.org/abs/2303.15203v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2303_15203.FactorialThreeSquaresTables
public import Papers.arxiv_2303_15203.Preliminaries
public import TauCeti.Computability.DFAO

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Factorial as a Sum of Three Squares via Transduction

Formalization of Section 5.1 of Jeffrey Shallit and Anatoly Zavyalov, *Transduction of Automatic
Sequences and Applications* (`arXiv:2303.15203v2`), under standard Lean axioms:

1. **Three-square characterization (`S₃` and `threesq`)**: `S3 := {n | n.IsSumThreeSquares}`,
   Gauss–Legendre exceptional characterization `nat_notMem_S3_iff`, `nu2` and odd-part residue
   `gOddPart` / `gMod8`, `not_isSumThreeSquares_iff_nu2_even_and_gMod8_seven`, and full verification
   of the 6-state msd-2 automaton `threesqDFAO` (`isAutomatic_S3`).
2. **Dyadic valuation and odd-part automata (`NU_MOD2`, `G8`, `G_MOD8`)**: `nu2_mul`,
   `nu2_factorial`, all `gMod8` identities, and full correctness of `nuMod2DFAO`, `g8LsdDFAO`, and
   `gMod8DFAO`.
3. **Transducer pipelines (`RUNPROD1357`, `NU_RUNSUM`, `G_RUNPROD`)**: verification of
   `runProd1357Transducer` as modular running product over `(ZMod 8)ˣ`, `nuRunsumDFAO` computing
   `runSum2Transducer` on `NU_MOD2` (`ν₂(n!) mod 2`), and `gRunprodDFAO` computing
   `runProd1357Transducer` on `G_MOD8` (`g(n!) mod 8`).
4. **Main automaticity theorems (`nfac_in_s`, `nfac_in_s_reverse`)**: `factorial_mem_S_iff`, full
   verification of the 32-state msd-2 automaton `nfacInSDFAO` and the 35-state lsd-2 automaton
   `nfacInSReverseDFAO`, and `isAutomatic_factorial_S3 : TauCeti.IsAutomatic 2 (fun n ↦
   decide (n!).IsSumThreeSquares)`.

## Formalization Notes

In `arxiv2.tex` (L464–465, L496), `g(n) = n / 2^{\nu_2(n)}` is defined without modulo-`8`
reduction while asserting `g(n) ∈ {1, 3, 5, 7}` and `g(8n + i) = i` (`erratum_L465_gOddPart_nine`
disproves both literally at `n = 9`); the intended residue in `{1, 3, 5, 7}` is formalized as
`gMod8 n := gOddPart n % 8`.
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open PaperLib Computability TauCeti

/-! ### 1. Number-theoretic identities: `S₃`, `ν₂`, `g`, and `n!` -/

section NumberTheoryIdentities

/-- The set `S₃` of natural numbers expressible as a sum of three natural squares. -/
def S3 : Set ℕ := {n | n.IsSumThreeSquares}

/-- Unfolded membership characterization of `S3`. -/
@[simp, grind =] theorem mem_S3_iff (n : ℕ) : n ∈ S3 ↔ n.IsSumThreeSquares := Iff.rfl

/-- Legendre–Gauss exceptional characterization of `S₃` (`n ∉ S₃ ↔ ∃ i j, n = 4^i * (8*j + 7)`).
-/
theorem nat_notMem_S3_iff (n : ℕ) : n ∉ S3 ↔ ∃ i j : ℕ, n = 4 ^ i * (8 * j + 7) := by
  rw [mem_S3_iff, Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional, not_not,
    Nat.isThreeSquareExceptional_iff]

/-- Dyadic `2`-adic valuation `ν₂(n) = padicValNat 2 n`. -/
def nu2 (n : ℕ) : ℕ := padicValNat 2 n

/-- Unfolded equation for `nu2`. -/
theorem nu2_def (n : ℕ) : nu2 n = padicValNat 2 n := rfl

private theorem padicValNat_two_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat 2 (m * n) = padicValNat 2 m + padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_mul hm hn

/-- Multiplicativity of `ν₂` for positive natural numbers (`ν₂(m * n) = ν₂(m) + ν₂(n)`). -/
theorem nu2_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : nu2 (m * n) = nu2 m + nu2 n :=
  padicValNat_two_mul (by omega) (by omega)

/-- Value of `ν₂(0)` under `padicValNat 2 0`. -/
@[simp, grind =] theorem nu2_zero : nu2 0 = 0 := by
  rw [nu2_def, padicValNat, Nat.maxPowDvdDiv_zero_right]

/-- Value of `ν₂(1)` is `0`. -/
@[simp, grind =] theorem nu2_one : nu2 1 = 0 := by
  rw [nu2_def, padicValNat, Nat.maxPowDvdDiv_one_right]

/-- For odd `m`, `ν₂(m) = 0`. -/
theorem nu2_of_mod_two_eq_one {m : ℕ} (hm : m % 2 = 1) : nu2 m = 0 := by
  rw [nu2_def, padicValNat, Nat.maxPowDvdDiv_of_not_dvd (by omega)]

/-- For `n ≥ 1`, `ν₂(2 * n) = ν₂(n) + 1`. -/
theorem nu2_two_mul {n : ℕ} (hn : 1 ≤ n) : nu2 (2 * n) = nu2 n + 1 := by
  have h2 : nu2 2 = 1 := by rw [nu2_def, padicValNat, Nat.maxPowDvdDiv_self (by decide)]
  rw [nu2_mul (by decide) hn, h2, add_comm]

/-- For every `n : ℕ`, `ν₂(2 * n + 1) = 0`. -/
@[simp, grind =] theorem nu2_two_mul_add_one (n : ℕ) : nu2 (2 * n + 1) = 0 :=
  nu2_of_mod_two_eq_one (by omega)

/-- For `n : ℕ`, `ν₂(n!) = ∑ i ∈ Finset.Icc 1 n, ν₂(i)`. -/
theorem nu2_factorial (n : ℕ) : nu2 n.factorial = ∑ i ∈ Finset.Icc 1 n, nu2 i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ← ih, Nat.factorial_succ,
      nu2_mul (Nat.succ_pos n) (Nat.factorial_pos n), add_comm]

/-- Odd part `gOddPart n := n / 2 ^ ν₂(n)` for `n ≥ 1`, with `gOddPart 0 = 1`. -/
def gOddPart (n : ℕ) : ℕ := if n = 0 then 1 else n / 2 ^ nu2 n

/-- Unfolded definition of `gOddPart`. -/
theorem gOddPart_def (n : ℕ) : gOddPart n = if n = 0 then 1 else n / 2 ^ nu2 n := rfl

/-- Value of `gOddPart 0` is `1`. -/
@[simp, grind =] theorem gOddPart_zero : gOddPart 0 = 1 := rfl

/-- Value of `gOddPart 1` is `1`. -/
@[simp, grind =] theorem gOddPart_one : gOddPart 1 = 1 := by simp [gOddPart_def]

/-- Residue `gMod8 n := gOddPart n % 8`. -/
def gMod8 (n : ℕ) : ℕ := gOddPart n % 8

/-- Unfolded definition of `gMod8`. -/
theorem gMod8_def (n : ℕ) : gMod8 n = gOddPart n % 8 := rfl

/-- Value of `gMod8 0` is `1`. -/
@[simp, grind =] theorem gMod8_zero : gMod8 0 = 1 := rfl

/-- Value of `gMod8 1` is `1`. -/
@[simp, grind =] theorem gMod8_one : gMod8 1 = 1 := by simp [gMod8_def]

/-- Fundamental factorization `2 ^ ν₂(n) * gOddPart n = n` for `n ≥ 1`. -/
theorem two_pow_nu2_mul_gOddPart {n : ℕ} (hn : 1 ≤ n) : 2 ^ nu2 n * gOddPart n = n := by
  have hmul : n.divMaxPow 2 * 2 ^ nu2 n = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hg : gOddPart n = n.divMaxPow 2 := by
    have hpow_pos : 0 < 2 ^ nu2 n := Nat.pow_pos (by decide)
    rw [gOddPart_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    conv_lhs => arg 1; rw [← hmul]
    exact Nat.mul_div_cancel _ hpow_pos
  rw [hg, Nat.mul_comm, hmul]

/-- `gOddPart n` is always odd. -/
theorem gOddPart_odd (n : ℕ) : gOddPart n % 2 = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmul : n.divMaxPow 2 * 2 ^ nu2 n = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
    have hnodvd : ¬ 2 ∣ n.divMaxPow 2 := Nat.not_dvd_divMaxPow one_lt_two hn
    have hg : gOddPart n = n.divMaxPow 2 := by
      have hpow_pos : 0 < 2 ^ nu2 n := Nat.pow_pos (by decide)
      rw [gOddPart_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
      conv_lhs => arg 1; rw [← hmul]
      exact Nat.mul_div_cancel _ hpow_pos
    rw [hg]; omega

/-- Characterization of `(nu2 n, gOddPart n)` from any `2 ^ k * u = n` with `u % 2 = 1`. -/
theorem nu2_gOddPart_unique {n k u : ℕ} (h : 2 ^ k * u = n) (hu : u % 2 = 1) :
    nu2 n = k ∧ gOddPart n = u := by
  have hn : n ≠ 0 := by
    intro hn0; rw [hn0] at h
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpos : 0 < u := by omega
    exact (Nat.mul_pos hp hpos).ne' h
  have hmax := Nat.maxPowDvdDiv_of_pow_mul_eq (p := 2) hn h (by omega)
  have hnu : nu2 n = k := by
    rw [nu2_def, Nat.padicValNat_def, ← Nat.fst_maxPowDvdDiv, hmax]
  refine ⟨hnu, ?_⟩
  have hmul := two_pow_nu2_mul_gOddPart (Nat.pos_of_ne_zero hn)
  rw [hnu] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (hmul.trans h.symm)

/-- For every `n : ℕ`, `gMod8 n ∈ {1, 3, 5, 7}`. -/
theorem gMod8_mem (n : ℕ) : gMod8 n = 1 ∨ gMod8 n = 3 ∨ gMod8 n = 5 ∨ gMod8 n = 7 := by
  have hodd := gOddPart_odd n
  have hlt : gMod8 n < 8 := Nat.mod_lt _ (by decide)
  have hmod2 : gMod8 n % 2 = 1 := by rw [gMod8_def]; omega
  omega

/-- For odd `n`, `gOddPart n = n` and `gMod8 n = n % 8`. -/
theorem gOddPart_of_mod_two_eq_one {n : ℕ} (hn : n % 2 = 1) : gOddPart n = n := by
  rw [gOddPart_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    nu2_of_mod_two_eq_one hn, pow_zero, Nat.div_one]

/-- For every `n : ℕ`, `gMod8 (2 * n + 1) = (2 * n + 1) % 8`. -/
@[simp, grind =] theorem gMod8_two_mul_add_one (n : ℕ) : gMod8 (2 * n + 1) = (2 * n + 1) % 8 := by
  rw [gMod8_def, gOddPart_of_mod_two_eq_one (by omega)]

/-- Multiplicativity of `gOddPart`: for `m, n ≥ 1`, `gOddPart (m * n) = gOddPart m * gOddPart n`. -/
theorem gOddPart_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gOddPart (m * n) = gOddPart m * gOddPart n := by
  have hpow : 2 ^ (nu2 m + nu2 n) * (gOddPart m * gOddPart n) = m * n := by
    rw [pow_add]
    calc 2 ^ nu2 m * 2 ^ nu2 n * (gOddPart m * gOddPart n)
        = (2 ^ nu2 m * gOddPart m) * (2 ^ nu2 n * gOddPart n) := by ring
      _ = m * n := by rw [two_pow_nu2_mul_gOddPart hm, two_pow_nu2_mul_gOddPart hn]
  have hodd : (gOddPart m * gOddPart n) % 2 = 1 := by
    rw [Nat.mul_mod, gOddPart_odd m, gOddPart_odd n]
  exact (nu2_gOddPart_unique hpow hodd).2

/-- Multiplicativity modulo `8`: for `m, n ≥ 1`, `gMod8 (m * n) = (gMod8 m * gMod8 n) % 8`. -/
theorem gMod8_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gMod8 (m * n) = (gMod8 m * gMod8 n) % 8 := by
  rw [gMod8_def, gMod8_def, gMod8_def, gOddPart_mul hm hn, Nat.mul_mod]

/-- Value of `gMod8 2` is `1`. -/
@[simp, grind =] theorem gMod8_two : gMod8 2 = 1 := by
  have h2 : 2 ^ 1 * 1 = 2 := rfl
  have hg := (nu2_gOddPart_unique h2 rfl).2
  rw [gMod8_def, hg]

/-- Doubling invariance: `gMod8 (2 * n) = gMod8 n` for all `n : ℕ`. -/
@[simp, grind =] theorem gMod8_two_mul (n : ℕ) : gMod8 (2 * n) = gMod8 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [gMod8_mul (by decide) (Nat.pos_of_ne_zero hn), gMod8_two, one_mul]
    rcases gMod8_mem n with h | h | h | h <;> simp [h]

/-- Identity `gMod8 (4 * n + 2) = gMod8 (2 * n + 1)`. -/
theorem gMod8_four_mul_add_two (n : ℕ) : gMod8 (4 * n + 2) = gMod8 (2 * n + 1) := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, gMod8_two_mul]

/-- Identity `gMod8 (8 * n + i) = i` for `i ∈ {1, 3, 5, 7}`. -/
theorem gMod8_eight_mul_add (n i : ℕ) (hi : i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7) :
    gMod8 (8 * n + i) = i := by
  have hodd : (8 * n + i) % 2 = 1 := by omega
  rw [gMod8_def, gOddPart_of_mod_two_eq_one hodd]
  omega

/-- Counterexample showing `gOddPart n := n / 2 ^ ν₂(n)` (`arxiv2.tex`, L464–465, L496) without
modulo-`8` reduction fails both `g(n) ∈ {1, 3, 5, 7}` and `g(8n + i) = i` at `n = 9 = 8 * 1 + 1`.
-/
theorem erratum_L465_gOddPart_nine :
    gOddPart 9 = 9 ∧
      ¬ (∀ n : ℕ, 1 ≤ n →
        gOddPart n = 1 ∨ gOddPart n = 3 ∨ gOddPart n = 5 ∨ gOddPart n = 7) ∧
      ¬ (∀ n i : ℕ, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7) → gOddPart (8 * n + i) = i) := by
  have h9 : gOddPart 9 = 9 := gOddPart_of_mod_two_eq_one (by decide)
  refine ⟨h9, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h 9 (by decide); omega
  · have := h 1 1 (Or.inl rfl); rw [show 8 * 1 + 1 = 9 by rfl, h9] at this; omega

/-- Running product identity `gMod8 (n!) = (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8`. -/
theorem gMod8_factorial (n : ℕ) : gMod8 n.factorial = (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), Nat.factorial_succ,
      gMod8_mul (Nat.succ_pos n) (Nat.factorial_pos n), ih, Nat.mul_mod_mod, mul_comm]

/-- For `n ≥ 1`, `n ∉ S₃ ↔ ν₂(n) % 2 = 0 ∧ gMod8 n = 7`. -/
theorem not_isSumThreeSquares_iff_nu2_even_and_gMod8_seven {n : ℕ} (hn : 1 ≤ n) :
    ¬ n.IsSumThreeSquares ↔ nu2 n % 2 = 0 ∧ gMod8 n = 7 := by
  rw [← mem_S3_iff, nat_notMem_S3_iff]
  constructor
  · rintro ⟨i, j, hij⟩
    have hpow : 2 ^ (2 * i) * (8 * j + 7) = n := by
      rw [hij, show 4 = 2 ^ 2 by rfl, ← pow_mul]
    obtain ⟨hnu, hg⟩ := nu2_gOddPart_unique hpow (by omega)
    refine ⟨by omega, ?_⟩
    rw [gMod8_def, hg]; omega
  · rintro ⟨heven, hg7⟩
    refine ⟨nu2 n / 2, gOddPart n / 8, ?_⟩
    have hmul := two_pow_nu2_mul_gOddPart hn
    have hnu : nu2 n = 2 * (nu2 n / 2) := by omega
    have hg : gOddPart n = 8 * (gOddPart n / 8) + 7 := by rw [gMod8_def] at hg7; omega
    calc n = 2 ^ nu2 n * gOddPart n := hmul.symm
      _ = 2 ^ (2 * (nu2 n / 2)) * (8 * (gOddPart n / 8) + 7) := by rw [← hnu, ← hg]
      _ = 4 ^ (nu2 n / 2) * (8 * (gOddPart n / 8) + 7) := by rw [pow_mul, show 2 ^ 2 = 4 by rfl]

/-- Main arithmetic characterization of `S = {n | n! ∈ S₃}`:
`n! ∈ S₃ ↔ (∑ i ∈ Finset.Icc 1 n, ν₂(i)) % 2 = 1 ∨ (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8 ≠ 7`. -/
theorem factorial_mem_S_iff (n : ℕ) :
    n.factorial ∈ S3 ↔
      (∑ i ∈ Finset.Icc 1 n, nu2 i) % 2 = 1 ∨ (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8 ≠ 7 := by
  rw [mem_S3_iff, ← not_iff_not,
    not_isSumThreeSquares_iff_nu2_even_and_gMod8_seven (Nat.factorial_pos n),
    nu2_factorial, gMod8_factorial, not_or, not_not]
  have hlt : (∑ i ∈ Finset.Icc 1 n, nu2 i) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

end NumberTheoryIdentities

/-! ### 2. Correctness of `threesq`, `NU_MOD2`, `G8`, and `G_MOD8` -/

private theorem msdEval_eq_spec {Q Δ : Type*} (M : DFAO (Fin 2) Q Δ) (spec : ℕ → Q)
    (h0 : M.start = spec 0)
    (hstep : ∀ n (d : Fin 2), M.step (spec n) d = spec (2 * n + d.1)) (w : List (Fin 2)) :
    M.eval w = spec (Nat.ofDigits 2 (w.map Fin.val).reverse) := by
  induction w using List.reverseRecOn with
  | nil => rw [DFAO.eval_nil, h0]; rfl
  | append_singleton w d ih =>
    rw [DFAO.eval_append_singleton, ih, hstep]
    congr 1; simp [Nat.ofDigits_cons]; ring

section DigitAutomataCorrectness

private def threesqSpecState (n : ℕ) : Fin 6 :=
  if n = 0 then 0
  else if gMod8 n = 7 then
    if nu2 n = 0 then 3 else if nu2 n % 2 = 1 then 4 else 5
  else if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else 2

private theorem threesqSpecState_step (n : ℕ) (d : Fin 2) :
    threesqDFAO.step (threesqSpecState n) d = threesqSpecState (2 * n + d.1) := by
  have h2n_g : gMod8 (2 * n) = gMod8 n := gMod8_two_mul n
  have h2n1_g : gMod8 (2 * n + 1) = (2 * n + 1) % 8 := gMod8_two_mul_add_one n
  have h2n1_nu : nu2 (2 * n + 1) = 0 := nu2_two_mul_add_one n
  fin_cases d
  · simp only [add_zero]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [threesqSpecState, ↓reduceIte, mul_zero, threesqDFAO_step]; rfl
    · have h2n_nu : nu2 (2 * n) = nu2 n + 1 := nu2_two_mul (Nat.pos_of_ne_zero hn0)
      have hne0 : 2 * n ≠ 0 := by omega
      simp only [threesqSpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), h2n_g, h2n_nu]
      by_cases hg : gMod8 n = 7
      · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
        by_cases hnu0 : nu2 n = 0
        · simp only [hnu0, ↓reduceIte, Nat.zero_add, one_ne_zero, Nat.one_mod, threesqDFAO_step]
          rfl
        · rcases Nat.mod_two_eq_zero_or_one (nu2 n) with hnu2 | hnu2 <;>
            simp only [hnu0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hnu2,
              Nat.add_mod, Nat.one_mod, Nat.reduceAdd, Nat.mod_self, one_ne_zero,
              threesqDFAO_step] <;> rfl
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
        rcases Nat.mod_two_eq_zero_or_one n with hm2 | hm2
        · simp only [hm2, ↓reduceIte, Nat.mul_mod_right, threesqDFAO_step]; rfl
        · rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with hm4 | hm4 <;>
            simp only [hm2, Nat.one_ne_zero, ↓reduceIte, hm4, Nat.mul_mod_right,
              threesqDFAO_step] <;> rfl
  · have hne0 : 2 * n + 1 ≠ 0 := by omega
    by_cases hn0 : n = 0
    · subst hn0
      simp only [threesqSpecState, ↓reduceIte, mul_zero, zero_add, gMod8_one, Nat.reduceEqDiff,
        Nat.one_mod, one_ne_zero, threesqDFAO_step]; rfl
    · simp only [threesqSpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), h2n1_g, h2n1_nu]
      by_cases hg : gMod8 n = 7
      · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
        have hmul := two_pow_nu2_mul_gOddPart (Nat.pos_of_ne_zero hn0)
        by_cases hnu0 : nu2 n = 0
        · have hn7 : n % 8 = 7 := by
            rw [hnu0, pow_zero, one_mul] at hmul; rw [← hmul]; exact hg
          have h2n1_7 : (2 * n + 1) % 8 = 7 := by omega
          simp only [hnu0, ↓reduceIte, h2n1_7, threesqDFAO_step]; rfl
        · have hdvd : 2 ∣ 2 ^ nu2 n := dvd_pow_self 2 hnu0
          have h2n_mod2 : n % 2 = 0 := by
            obtain ⟨t, ht⟩ := hdvd; rw [← hmul, ht, mul_assoc]; omega
          have h2n1_mod4 : (2 * n + 1) % 4 = 1 := by omega
          have h2n1_ne7 : (2 * n + 1) % 8 ≠ 7 := by omega
          rcases Nat.mod_two_eq_zero_or_one (nu2 n) with hnu2 | hnu2 <;>
            simp only [hnu0, ↓reduceIte, hnu2, one_ne_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2n1_ne7),
              show (2 * n + 1) % 2 = 1 by omega, h2n1_mod4, threesqDFAO_step] <;> rfl
      · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
        rcases Nat.mod_two_eq_zero_or_one n with hm2 | hm2
        · have h2n1_mod4 : (2 * n + 1) % 4 = 1 := by omega
          have h2n1_ne7 : (2 * n + 1) % 8 ≠ 7 := by omega
          simp only [hm2, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h h2n1_ne7),
            show (2 * n + 1) % 2 = 1 by omega, h2n1_mod4, threesqDFAO_step]; rfl
        · have hn8_ne7 : n % 8 ≠ 7 := by
            intro h7; apply hg; rw [gMod8_def, gOddPart_of_mod_two_eq_one hm2]; exact h7
          rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h4 | h4
          · have h2n1_mod8 : (2 * n + 1) % 8 = 3 := by omega
            have h2n1_mod4 : (2 * n + 1) % 4 = 3 := by omega
            simp only [hm2, Nat.one_ne_zero, ↓reduceIte, h4, h2n1_mod8, Nat.reduceEqDiff,
              show (2 * n + 1) % 2 = 1 by omega, h2n1_mod4, threesqDFAO_step]; rfl
          · have h2n1_mod8 : (2 * n + 1) % 8 = 7 := by omega
            simp only [hm2, Nat.one_ne_zero, ↓reduceIte, h4, h2n1_mod8, Nat.reduceEqDiff,
              threesqDFAO_step]; rfl

/-- On every binary word `w` (allowing leading zeros), `threesqDFAO` accepts iff the decoded
natural number is a sum of three squares. -/
theorem threesqDFAO_eval_word (w : List (Fin 2)) :
    threesqDFAO.output (threesqDFAO.eval w) =
      @decide (Nat.ofDigits 2 (w.map Fin.val).reverse).IsSumThreeSquares (Classical.propDecidable _)
      := by
  rw [msdEval_eq_spec threesqDFAO threesqSpecState rfl threesqSpecState_step]
  generalize Nat.ofDigits 2 (w.map Fin.val).reverse = N
  by_cases hN : N = 0
  · subst hN
    simp only [threesqSpecState, ↓reduceIte, threesqDFAO_output]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr Nat.isSumThreeSquares_zero).symm
  · have hS := not_isSumThreeSquares_iff_nu2_even_and_gMod8_seven (Nat.pos_of_ne_zero hN)
    simp only [threesqDFAO_output, threesqSpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hN)]
    by_cases hg : gMod8 N = 7
    · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hg h)]
      by_cases hnu0 : nu2 N = 0
      · have hnot : ¬ N.IsSumThreeSquares := hS.mpr ⟨by omega, hg⟩
        simp only [hnu0, ↓reduceIte]
        exact (@decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr hnot).symm
      · rcases Nat.mod_two_eq_zero_or_one (nu2 N) with hnu2 | hnu2
        · have hnot : ¬ N.IsSumThreeSquares := hS.mpr ⟨hnu2, hg⟩
          simp only [hnu0, ↓reduceIte, hnu2]
          exact (@decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr hnot).symm
        · have his : N.IsSumThreeSquares := by by_contra hn; obtain ⟨h1, _⟩ := hS.mp hn; omega
          simp only [hnu0, ↓reduceIte, hnu2]
          exact (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr his).symm
    · have his : N.IsSumThreeSquares := by by_contra hn; obtain ⟨_, h2⟩ := hS.mp hn; exact hg h2
      simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
      rcases Nat.mod_two_eq_zero_or_one N with hm2 | hm2
      · simp only [hm2, ↓reduceIte]
        exact (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr his).symm
      · rcases (by omega : N % 4 = 1 ∨ N % 4 = 3) with hm4 | hm4 <;>
          simp only [hm2, Nat.one_ne_zero, ↓reduceIte, hm4, Nat.reduceEqDiff] <;>
          exact (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr his).symm

/-- Correctness of `threesqDFAO`: `threesqDFAO` computes `n ↦ decide n.IsSumThreeSquares`. -/
theorem threesqDFAO_correct (n : ℕ) :
    dfaoComputeMsd threesqDFAO n = @decide n.IsSumThreeSquares (Classical.propDecidable _) := by
  rw [dfaoComputeMsd_apply, threesqDFAO_eval_word, ofDigits_msdDigits_reverse (by decide)]

/-- Correctness of `threesqDFA`: `msdDigits 2 n ∈ threesqDFA.accepts ↔ n ∈ S3`. -/
theorem threesqDFA_correct (n : ℕ) : msdDigits 2 n ∈ threesqDFA.accepts ↔ n ∈ S3 := by
  rw [mem_accepts_threesqDFA, ← dfaoComputeMsd_apply, threesqDFAO_correct, mem_S3_iff]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Cobham's theorem (`fig:threesq`): the characteristic sequence of `S₃` is `2`-automatic. -/
theorem isAutomatic_S3 :
    IsAutomatic 2 (fun n : ℕ ↦ @decide n.IsSumThreeSquares (Classical.propDecidable _)) :=
  isAutomatic_iff_exists_dfao_msd.mpr
    ⟨Fin 6, inferInstance, threesqDFAO, fun n ↦ (threesqDFAO_correct n).symm⟩

private def nuMod2SpecState (n : ℕ) : Fin 3 :=
  if n = 0 then 0 else if nu2 n % 2 = 0 then 1 else 2

private theorem nuMod2SpecState_step (n : ℕ) (d : Fin 2) :
    nuMod2DFAO.step (nuMod2SpecState n) d = nuMod2SpecState (2 * n + d.1) := by
  fin_cases d
  · simp only [add_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp only [nuMod2SpecState, ↓reduceIte, mul_zero, nuMod2DFAO_step]; rfl
    · have h2n_nu : nu2 (2 * n) = nu2 n + 1 := nu2_two_mul (Nat.pos_of_ne_zero hn0)
      have hne0 : 2 * n ≠ 0 := by omega
      simp only [nuMod2SpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), h2n_nu]
      rcases Nat.mod_two_eq_zero_or_one (nu2 n) with h2 | h2 <;>
        simp only [h2, ↓reduceIte, Nat.add_mod, Nat.one_mod, Nat.reduceAdd, Nat.mod_self,
          one_ne_zero, nuMod2DFAO_step] <;> rfl
  · have hne0 : 2 * n + 1 ≠ 0 := by omega
    by_cases hn0 : n = 0
    · subst hn0; simp only [nuMod2SpecState, ↓reduceIte, mul_zero, zero_add, Nat.one_ne_zero,
        nu2_one, Nat.zero_mod, nuMod2DFAO_step]; rfl
    · simp only [nuMod2SpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), nu2_two_mul_add_one, Nat.zero_mod,
        ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (nu2 n) with h2 | h2 <;>
        simp only [h2, ↓reduceIte, one_ne_zero, nuMod2DFAO_step] <;> rfl

/-- On every binary word `w` (allowing leading zeros), `nuMod2DFAO` outputs `ν₂(val(w)) mod 2`. -/
theorem nuMod2DFAO_eval_word (w : List (Fin 2)) :
    nuMod2DFAO.output (nuMod2DFAO.eval w) =
      nu2 (Nat.ofDigits 2 (w.map Fin.val).reverse) % 2 := by
  rw [msdEval_eq_spec nuMod2DFAO nuMod2SpecState rfl nuMod2SpecState_step]
  generalize Nat.ofDigits 2 (w.map Fin.val).reverse = N
  by_cases hN : N = 0
  · subst hN; simp only [nuMod2SpecState, ↓reduceIte, nu2_zero, Nat.zero_mod, nuMod2DFAO_output]
    rfl
  · rcases Nat.mod_two_eq_zero_or_one (nu2 N) with h2 | h2 <;>
      simp only [nuMod2SpecState, ite_eq_right_iff.mpr (fun h ↦ absurd h hN), h2, ↓reduceIte,
        one_ne_zero, nuMod2DFAO_output] <;> rfl

/-- Correctness of `nuMod2DFAO` (`NU_MOD2`): `dfaoComputeMsd nuMod2DFAO n = nu2 n % 2` for all `n`.
-/
theorem nuMod2DFAO_correct (n : ℕ) : dfaoComputeMsd nuMod2DFAO n = nu2 n % 2 := by
  rw [dfaoComputeMsd_apply, nuMod2DFAO_eval_word, ofDigits_msdDigits_reverse (by decide)]

/-- `n ↦ ν₂(n) mod 2` is `2`-automatic. -/
theorem isAutomatic_nu2_mod_two : IsAutomatic 2 (fun n ↦ nu2 n % 2) :=
  isAutomatic_iff_exists_dfao_msd.mpr
    ⟨Fin 3, inferInstance, nuMod2DFAO, fun n ↦ (nuMod2DFAO_correct n).symm⟩

private theorem g8LsdDFAO_step_ge_four : ∀ (q : Fin 8) (d : Fin 2),
    4 ≤ q.1 → g8LsdDFAO.step q d = q := by decide

private theorem g8LsdDFAO_evalFrom_ge_four {q : Fin 8} (hq : 4 ≤ q.1) (w : List (Fin 2)) :
    g8LsdDFAO.evalFrom q w = q := by
  induction w with
  | nil => rw [DFAO.evalFrom_nil]
  | cons d w ih =>
    rw [DFAO.evalFrom_cons, g8LsdDFAO_step_ge_four q d hq, ih]

private theorem g8LsdDFAO_evalFrom_two (w : List (Fin 2)) :
    g8LsdDFAO.output (g8LsdDFAO.evalFrom 2 w) = (1 + 4 * Nat.ofDigits 2 (w.map Fin.val)) % 8 := by
  cases w with
  | nil => rw [DFAO.evalFrom_nil]; rfl
  | cons d w =>
    rw [DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    fin_cases d
    · have hs : g8LsdDFAO.step 2 0 = 4 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 2 0) w) = _
      rw [hs, g8LsdDFAO_evalFrom_ge_four (by decide)]
      change 1 = (1 + 4 * (0 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega
    · have hs : g8LsdDFAO.step 2 1 = 5 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 2 1) w) = _
      rw [hs, g8LsdDFAO_evalFrom_ge_four (by decide)]
      change 5 = (1 + 4 * (1 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega

private theorem g8LsdDFAO_evalFrom_three (w : List (Fin 2)) :
    g8LsdDFAO.output (g8LsdDFAO.evalFrom 3 w) = (3 + 4 * Nat.ofDigits 2 (w.map Fin.val)) % 8 := by
  cases w with
  | nil => rw [DFAO.evalFrom_nil]; rfl
  | cons d w =>
    rw [DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    fin_cases d
    · have hs : g8LsdDFAO.step 3 0 = 6 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 3 0) w) = _
      rw [hs, g8LsdDFAO_evalFrom_ge_four (by decide)]
      change 3 = (3 + 4 * (0 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega
    · have hs : g8LsdDFAO.step 3 1 = 7 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 3 1) w) = _
      rw [hs, g8LsdDFAO_evalFrom_ge_four (by decide)]
      change 7 = (3 + 4 * (1 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega

private theorem g8LsdDFAO_evalFrom_one (w : List (Fin 2)) :
    g8LsdDFAO.output (g8LsdDFAO.evalFrom 1 w) = (1 + 2 * Nat.ofDigits 2 (w.map Fin.val)) % 8 := by
  cases w with
  | nil => rw [DFAO.evalFrom_nil]; rfl
  | cons d w =>
    rw [DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    fin_cases d
    · have hs : g8LsdDFAO.step 1 0 = 2 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 1 0) w) = _
      rw [hs, g8LsdDFAO_evalFrom_two]
      change (1 + 4 * Nat.ofDigits 2 (w.map Fin.val)) % 8 =
        (1 + 2 * (0 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega
    · have hs : g8LsdDFAO.step 1 1 = 3 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 1 1) w) = _
      rw [hs, g8LsdDFAO_evalFrom_three]
      change (3 + 4 * Nat.ofDigits 2 (w.map Fin.val)) % 8 =
        (1 + 2 * (1 + 2 * Nat.ofDigits 2 (w.map Fin.val))) % 8
      omega

/-- On every lsd binary word `w` (allowing trailing zeros), `g8LsdDFAO` outputs `gMod8 (val(w))`.
-/
theorem g8LsdDFAO_eval_word (w : List (Fin 2)) :
    g8LsdDFAO.output (g8LsdDFAO.eval w) = gMod8 (Nat.ofDigits 2 (w.map Fin.val)) := by
  rw [DFAO.eval_eq_evalFrom]
  change g8LsdDFAO.output (g8LsdDFAO.evalFrom 0 w) = _
  induction w with
  | nil => rw [DFAO.evalFrom_nil]; rfl
  | cons d w ih =>
    rw [DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    fin_cases d
    · have hs : g8LsdDFAO.step 0 0 = 0 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 0 0) w) = _
      rw [hs, ih]; simp [gMod8_two_mul]
    · have hs : g8LsdDFAO.step 0 1 = 1 := rfl
      change g8LsdDFAO.output (g8LsdDFAO.evalFrom (g8LsdDFAO.step 0 1) w) = _
      rw [hs, g8LsdDFAO_evalFrom_one]
      have h21 : 1 + 2 * Nat.ofDigits 2 (w.map Fin.val) =
          2 * Nat.ofDigits 2 (w.map Fin.val) + 1 := by omega
      rw [h21, gMod8_two_mul_add_one]

/-- Correctness of the lsd-2 automaton `g8LsdDFAO` (`G8`): `g8LsdDFAO.output (g8LsdDFAO.eval
(lsdDigits 2 n)) = gMod8 n`. -/
theorem g8LsdDFAO_correct (n : ℕ) :
    g8LsdDFAO.output (g8LsdDFAO.eval (lsdDigits 2 n)) = gMod8 n := by
  rw [g8LsdDFAO_eval_word, ofDigits_lsdDigits (by decide)]

private def gMod8StateTable (q : Fin 12) (p : Fin 8) : ℕ :=
  match q.1, p.1 with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 3 | 0, 4 => 1 | 0, 5 => 5 | 0, 6 => 3 | 0, _ => 7
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 5 | 1, 3 => 7 | 1, 4 => 1 | 1, 5 => 5 | 1, 6 => 3 | 1, _ => 7
  | 2, 0 => 1 | 2, 1 => 5 | 2, 2 => 1 | 2, 3 => 3 | 2, 4 => 1 | 2, 5 => 5 | 2, 6 => 3 | 2, _ => 7
  | 3, 0 => 3 | 3, 1 => 7 | 3, 2 => 5 | 3, 3 => 7 | 3, 4 => 1 | 3, 5 => 5 | 3, 6 => 3 | 3, _ => 7
  | 4, 0 => 5 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 7 | 4, 4 => 1 | 4, 5 => 5 | 4, 6 => 3 | 4, _ => 7
  | 5, 0 => 3 | 5, 1 => 5 | 5, 2 => 1 | 5, 3 => 3 | 5, 4 => 1 | 5, 5 => 5 | 5, 6 => 3 | 5, _ => 7
  | 6, 0 => 7 | 6, 1 => 7 | 6, 2 => 5 | 6, 3 => 7 | 6, 4 => 1 | 6, 5 => 5 | 6, 6 => 3 | 6, _ => 7
  | 7, 0 => 5 | 7, 1 => 5 | 7, 2 => 1 | 7, 3 => 3 | 7, 4 => 1 | 7, 5 => 5 | 7, 6 => 3 | 7, _ => 7
  | 8, 0 => 3 | 8, 1 => 1 | 8, 2 => 1 | 8, 3 => 3 | 8, 4 => 1 | 8, 5 => 5 | 8, 6 => 3 | 8, _ => 7
  | 9, 0 => 7 | 9, 1 => 5 | 9, 2 => 1 | 9, 3 => 3 | 9, 4 => 1 | 9, 5 => 5 | 9, 6 => 3 | 9, _ => 7
  | 10, 0 => 5 | 10, 1 => 1 | 10, 2 => 1 | 10, 3 => 3 | 10, 4 => 1 | 10, 5 => 5 | 10, 6 => 3
  | 10, _ => 7
  | _, 0 => 7 | _, 1 => 1 | _, 2 => 1 | _, 3 => 3 | _, 4 => 1 | _, 5 => 5 | _, 6 => 3 | _, _ => 7

private theorem gMod8StateTable_zero_eq_g8 : ∀ p : Fin 8,
    gMod8StateTable 0 p = g8LsdDFAO.output p := by decide

private theorem gMod8StateTable_head_eq_output : ∀ q : Fin 12,
    gMod8StateTable q 0 = gMod8DFAO.output q := by decide

private theorem gMod8StateTable_step : ∀ (q : Fin 12) (d : Fin 2) (p : Fin 8),
    gMod8StateTable (gMod8DFAO.step q d) p = gMod8StateTable q (g8LsdDFAO.step p d) := by decide

private theorem gMod8StateTable_eval (w : List (Fin 2)) (p : Fin 8) :
    gMod8StateTable (gMod8DFAO.eval w) p = g8LsdDFAO.output (g8LsdDFAO.evalFrom p w.reverse) := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    rw [DFAO.eval_nil, List.reverse_nil, DFAO.evalFrom_nil]
    exact gMod8StateTable_zero_eq_g8 p
  | append_singleton w d ih =>
    rw [DFAO.eval_append_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, DFAO.evalFrom_cons, gMod8StateTable_step, ih (g8LsdDFAO.step p d)]

/-- On every msd binary word `w`, `gMod8DFAO` matches `g8LsdDFAO` on `w.reverse`. -/
theorem gMod8DFAO_eval_eq_g8LsdDFAO_reverse (w : List (Fin 2)) :
    gMod8DFAO.output (gMod8DFAO.eval w) = g8LsdDFAO.output (g8LsdDFAO.eval w.reverse) := by
  rw [← gMod8StateTable_head_eq_output, gMod8StateTable_eval, DFAO.eval_eq_evalFrom]
  rfl

/-- On every binary word `w` (allowing leading zeros), `gMod8DFAO` outputs `gMod8 (val(w))`. -/
theorem gMod8DFAO_eval_word (w : List (Fin 2)) :
    gMod8DFAO.output (gMod8DFAO.eval w) = gMod8 (Nat.ofDigits 2 (w.map Fin.val).reverse) := by
  rw [gMod8DFAO_eval_eq_g8LsdDFAO_reverse, g8LsdDFAO_eval_word, List.map_reverse]

/-- Correctness of `gMod8DFAO` (`G_MOD8`): `dfaoComputeMsd gMod8DFAO n = gMod8 n` for all `n`. -/
theorem gMod8DFAO_correct (n : ℕ) : dfaoComputeMsd gMod8DFAO n = gMod8 n := by
  rw [dfaoComputeMsd_apply, gMod8DFAO_eval_word, ofDigits_msdDigits_reverse (by decide)]

/-- `gMod8` is `2`-automatic. -/
theorem isAutomatic_gMod8 : IsAutomatic 2 gMod8 :=
  isAutomatic_iff_exists_dfao_msd.mpr
    ⟨Fin 12, inferInstance, gMod8DFAO, fun n ↦ (gMod8DFAO_correct n).symm⟩

end DigitAutomataCorrectness

/-! ### 3. Correctness of `RUNPROD1357`, `NU_RUNSUM`, and `G_RUNPROD` -/

section TransducerPipelines

private theorem oddUnitOfFin4_fin4OfOddUnit : ∀ u : (ZMod 8)ˣ,
    oddUnitOfFin4 (fin4OfOddUnit u) = u := by decide

private theorem runProd1357Step_eq_mul : ∀ (s : Fin 4) (a : (ZMod 8)ˣ),
    runProd1357Transducer.step s a = fin4OfOddUnit (oddUnitOfFin4 s * a) := by decide

private theorem runProd1357Output_eq_mul : ∀ (s : Fin 4) (a : (ZMod 8)ˣ),
    runProd1357Transducer.output s a = oddUnitOfFin4 s * a := by decide

/-- Conversion `oddUnitOfMod8` preserves residue modulo `8` for odd residues `{1, 3, 5, 7}`. -/
theorem val_oddUnitOfMod8_eq {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) :
    (oddUnitOfMod8 m).1.val = m := by
  rcases hm with rfl | rfl | rfl | rfl <;> decide

/-- State of `runProd1357Transducer` before step `n` equals `fin4OfOddUnit (∏ i < n, x i)`. -/
theorem stateAt_runProd1357Transducer (x : ℕ → (ZMod 8)ˣ) (n : ℕ) :
    oddUnitOfFin4 (runProd1357Transducer.stateAt x n) = ∏ i ∈ Finset.range n, x i := by
  induction n with
  | zero =>
    rw [UniformTransducer.stateAt_zero, runProd1357Transducer_start, Finset.prod_range_zero]
    rfl
  | succ n ih =>
    rw [UniformTransducer.stateAt_succ, runProd1357Step_eq_mul, oddUnitOfFin4_fin4OfOddUnit, ih,
      Finset.prod_range_succ]

/-- `runProd1357Transducer` computes the running product `∏ i ≤ n, x i` in `(ZMod 8)ˣ`. -/
@[simp, grind =] theorem transduce_runProd1357Transducer (x : ℕ → (ZMod 8)ˣ) (n : ℕ) :
    runProd1357Transducer.transduce x n = ∏ i ∈ Finset.range (n + 1), x i := by
  rw [UniformTransducer.transduce_apply, runProd1357Output_eq_mul,
    stateAt_runProd1357Transducer, Finset.prod_range_succ]

/-- Value in `ℕ` of `runProd1357Transducer` on `oddUnitOfMod8 ∘ gMod8` equals
`(∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8`. -/
theorem val_transduce_runProd1357Transducer_gMod8 (n : ℕ) :
    (runProd1357Transducer.transduce (fun i ↦ oddUnitOfMod8 (gMod8 i)) n).1.val =
      (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8 := by
  rw [transduce_runProd1357Transducer]
  have hcast : ∀ k : ℕ,
      (∏ i ∈ Finset.range (k + 1), oddUnitOfMod8 (gMod8 i)).1.val =
        (∏ i ∈ Finset.Icc 1 k, gMod8 i) % 8 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Finset.prod_range_succ, Units.val_mul, Finset.prod_Icc_succ_top (Nat.succ_pos k),
        ZMod.val_mul, ih, val_oddUnitOfMod8_eq (gMod8_mem (k + 1)), Nat.mod_mul_mod]
  exact hcast n

private def nuRunsumSpecState (n : ℕ) : Fin 4 :=
  ⟨2 * ((∑ i ∈ Finset.Icc 1 n, nu2 i) % 2) + n % 2, by omega⟩

private theorem sum_nu2_two_mul (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * n), nu2 i = (∑ i ∈ Finset.Icc 1 n, nu2 i) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (2 * (n + 1)) =
        insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 1 (2 * n))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : 2 * n + 2 ∉ insert (2 * n + 1) (Finset.Icc 1 (2 * n)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : 2 * n + 1 ∉ Finset.Icc 1 (2 * n) := by simp
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih,
      nu2_two_mul_add_one, show 2 * n + 2 = 2 * (n + 1) by omega,
      nu2_two_mul (Nat.succ_pos n), Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    ring

private theorem sum_nu2_two_mul_add_one (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * n + 1), nu2 i = ∑ i ∈ Finset.Icc 1 (2 * n), nu2 i := by
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos (2 * n)), nu2_two_mul_add_one, add_zero]

private theorem nuRunsumSpecState_step (n : ℕ) (d : Fin 2) :
    nuRunsumDFAO.step (nuRunsumSpecState n) d = nuRunsumSpecState (2 * n + d.1) := by
  fin_cases d
  · simp only [add_zero, nuRunsumSpecState, sum_nu2_two_mul,
      Nat.add_mod (∑ i ∈ Finset.Icc 1 n, nu2 i)]
    rcases Nat.mod_two_eq_zero_or_one (∑ i ∈ Finset.Icc 1 n, nu2 i) with hs | hs <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp only [hs, hn, Nat.mul_mod_right, nuRunsumDFAO_step] <;> rfl
  · simp only [nuRunsumSpecState, sum_nu2_two_mul_add_one, sum_nu2_two_mul,
      Nat.add_mod (∑ i ∈ Finset.Icc 1 n, nu2 i)]
    rcases Nat.mod_two_eq_zero_or_one (∑ i ∈ Finset.Icc 1 n, nu2 i) with hs | hs <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp only [hs, hn, show (2 * n + 1) % 2 = 1 by omega, nuRunsumDFAO_step] <;> rfl

/-- Correctness of `nuRunsumDFAO` (`NU_RUNSUM`): `dfaoComputeMsd nuRunsumDFAO n =
(∑ i ∈ Finset.Icc 1 n, ν₂(i)) % 2`. -/
theorem nuRunsumDFAO_correct (n : ℕ) :
    dfaoComputeMsd nuRunsumDFAO n = (∑ i ∈ Finset.Icc 1 n, nu2 i) % 2 := by
  rw [dfaoComputeMsd_apply, msdEval_eq_spec nuRunsumDFAO nuRunsumSpecState rfl
    nuRunsumSpecState_step, ofDigits_msdDigits_reverse (by decide)]
  simp only [nuRunsumSpecState, nuRunsumDFAO_output]
  rcases Nat.mod_two_eq_zero_or_one (∑ i ∈ Finset.Icc 1 n, nu2 i) with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp only [hs, hn] <;> rfl

/-- `nuRunsumDFAO` matches `runSum2Transducer` applied to `NU_MOD2`. -/
theorem nuRunsumDFAO_eq_runSum2_nuMod2 (n : ℕ) :
    decide (dfaoComputeMsd nuRunsumDFAO n = 1) =
      runSum2Transducer.transduce (fun i ↦ decide (dfaoComputeMsd nuMod2DFAO i = 1)) n := by
  rw [nuRunsumDFAO_correct, runSum2Transducer_transduce_eq_decide_nat,
    transduce_runSum2NatTransducer]
  have hsum : ∑ i ∈ Finset.range (n + 1), (decide (dfaoComputeMsd nuMod2DFAO i = 1)).toNat =
      ∑ i ∈ Finset.Icc 1 n, nu2 i % 2 := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), nuMod2DFAO_correct]
    simp only [nu2_zero, Nat.zero_mod, zero_ne_one, decide_false, Bool.toNat_false, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nuMod2DFAO_correct]
    rcases Nat.mod_two_eq_zero_or_one (nu2 i) with h | h <;> simp [h]
  rw [hsum]
  have hmod : ∀ m : ℕ, (∑ i ∈ Finset.Icc 1 m, nu2 i % 2) % 2 = (∑ i ∈ Finset.Icc 1 m, nu2 i) % 2
      := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_Icc_succ_top (Nat.succ_pos m),
        Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod n]

private def oddProdMod8 (n : ℕ) : ℕ :=
  match n % 4 with
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | _ => 7

private theorem prod_odd_mod8 (n : ℕ) :
    (∏ j ∈ Finset.range n, (2 * j + 1)) % 8 = oddProdMod8 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.prod_range_succ, Nat.mul_mod, ih]
    have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have hmod8 : (2 * n + 1) % 8 = 2 * (n % 4) + 1 := by omega
    rw [hmod8]
    rcases hmod4 with h | h | h | h <;>
      simp [oddProdMod8, h, show (n + 1) % 4 = (n % 4 + 1) % 4 by omega]

private theorem prod_gMod8_two_mul (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * n), gMod8 i) % 8 =
      ((∏ i ∈ Finset.Icc 1 n, gMod8 i) * oddProdMod8 n) % 8 := by
  have hev : ∀ k : ℕ, (∏ i ∈ Finset.Icc 1 (2 * k), gMod8 i) % 8 =
      ((∏ i ∈ Finset.Icc 1 k, gMod8 i) * (∏ j ∈ Finset.range k, (2 * j + 1))) % 8 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (2 * (k + 1)) =
          insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1 : 2 * k + 2 ∉ insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h2 : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp
      rw [hsplit, Finset.prod_insert h1, Finset.prod_insert h2,
        show 2 * k + 2 = 2 * (k + 1) by omega, gMod8_two_mul, gMod8_two_mul_add_one]
      rw [Nat.mul_mod (gMod8 (k + 1)), Nat.mul_mod ((2 * k + 1) % 8), ih]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Finset.prod_range_succ]
      congr 1; ring
  rw [hev, Nat.mul_mod, prod_odd_mod8, Nat.mod_mul_mod]

private theorem prod_gMod8_two_mul_add_one (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (2 * n + 1), gMod8 i) % 8 =
      ((∏ i ∈ Finset.Icc 1 (2 * n), gMod8 i) * (2 * (n % 4) + 1)) % 8 := by
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos (2 * n)), gMod8_two_mul_add_one,
    show (2 * n + 1) % 8 = 2 * (n % 4) + 1 by omega]

private def gRunprodStateOfPair (p : ℕ) (m : Fin 4) : Fin 16 :=
  match p, m.1 with
  | 1, 0 => 0  | 1, 1 => 1  | 1, 2 => 2  | 1, _ => 12
  | 3, 0 => 4  | 3, 1 => 7  | 3, 2 => 11 | 3, _ => 3
  | 5, 0 => 13 | 5, 1 => 14 | 5, 2 => 6  | 5, _ => 9
  | _, 0 => 10 | _, 1 => 5  | _, 2 => 8  | _, _ => 15

private theorem gRunprodOutput_ofPair (p : ℕ) (m : Fin 4)
    (hp : p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    gRunprodDFAO.output (gRunprodStateOfPair p m) = p := by
  rcases hp with rfl | rfl | rfl | rfl <;> fin_cases m <;> rfl

private theorem gRunprodStep_zero_ofPair (p : ℕ) (m : Fin 4)
    (hp : p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    gRunprodDFAO.step (gRunprodStateOfPair p m) 0 =
      gRunprodStateOfPair ((p * oddProdMod8 m.1) % 8)
        ⟨(2 * m.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rcases hp with rfl | rfl | rfl | rfl <;> fin_cases m <;> rfl

private theorem gRunprodStep_one_ofPair (p : ℕ) (m : Fin 4)
    (hp : p = 1 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    gRunprodDFAO.step (gRunprodStateOfPair p m) 1 =
      gRunprodStateOfPair (((p * oddProdMod8 m.1) % 8 * (2 * m.1 + 1)) % 8)
        ⟨(2 * m.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rcases hp with rfl | rfl | rfl | rfl <;> fin_cases m <;> rfl

private theorem prod_gMod8_mem (n : ℕ) :
    let P := (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8
    P = 1 ∨ P = 3 ∨ P = 5 ∨ P = 7 := by
  have hodd : (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), Nat.mul_mod, ih]
      rcases gMod8_mem (n + 1) with h | h | h | h <;> simp [h]
  have hlt := Nat.mod_lt (∏ i ∈ Finset.Icc 1 n, gMod8 i) (by decide : 0 < 8)
  omega

private def gRunprodSpecState (n : ℕ) : Fin 16 :=
  gRunprodStateOfPair ((∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8) ⟨n % 4, Nat.mod_lt n (by decide)⟩

private theorem gRunprodSpecState_step (n : ℕ) (d : Fin 2) :
    gRunprodDFAO.step (gRunprodSpecState n) d = gRunprodSpecState (2 * n + d.1) := by
  have hmem := prod_gMod8_mem n
  fin_cases d
  · simp only [add_zero, gRunprodSpecState]
    have h0 := gRunprodStep_zero_ofPair ((∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8)
      ⟨n % 4, Nat.mod_lt n (by decide)⟩ hmem
    refine h0.trans ?_
    rw [prod_gMod8_two_mul]
    simp only [oddProdMod8, show n % 4 % 4 = n % 4 by omega,
      show 2 * (n % 4) % 4 = 2 * n % 4 by omega, Nat.mod_mul_mod]
  · simp only [gRunprodSpecState]
    have h1 := gRunprodStep_one_ofPair ((∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8)
      ⟨n % 4, Nat.mod_lt n (by decide)⟩ hmem
    refine h1.trans ?_
    rw [prod_gMod8_two_mul_add_one, Nat.mul_mod (∏ i ∈ Finset.Icc 1 (2 * n), gMod8 i),
      prod_gMod8_two_mul, ← Nat.mul_mod]
    simp only [oddProdMod8, show n % 4 % 4 = n % 4 by omega,
      show (2 * (n % 4) + 1) % 4 = (2 * n + 1) % 4 by omega, Nat.mod_mul_mod]

/-- Correctness of `gRunprodDFAO` (`G_RUNPROD`): `dfaoComputeMsd gRunprodDFAO n =
(∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8`. -/
theorem gRunprodDFAO_correct (n : ℕ) :
    dfaoComputeMsd gRunprodDFAO n = (∏ i ∈ Finset.Icc 1 n, gMod8 i) % 8 := by
  rw [dfaoComputeMsd_apply, msdEval_eq_spec gRunprodDFAO gRunprodSpecState rfl
    gRunprodSpecState_step, ofDigits_msdDigits_reverse (by decide)]
  exact gRunprodOutput_ofPair _ _ (prod_gMod8_mem n)

/-- `gRunprodDFAO` matches `runProd1357Transducer` applied to `G_MOD8`. -/
theorem gRunprodDFAO_eq_runProd1357_gMod8 (n : ℕ) :
    dfaoComputeMsd gRunprodDFAO n =
      (runProd1357Transducer.transduce (fun i ↦ oddUnitOfMod8 (dfaoComputeMsd gMod8DFAO i)) n).1.val
      := by
  have heq : (fun i ↦ oddUnitOfMod8 (dfaoComputeMsd gMod8DFAO i)) =
      (fun i ↦ oddUnitOfMod8 (gMod8 i)) := by
    funext i; rw [gMod8DFAO_correct]
  rw [heq, val_transduce_runProd1357Transducer_gMod8, gRunprodDFAO_correct]

end TransducerPipelines

/-! ### 4. Correctness of `nfac_in_s` and `nfac_in_s_reverse` and Main Theorem -/

section MainAutomataAndTheorem

private def nfacInSProjNu (q : Fin 32) : Fin 4 :=
  match q.1 with
  | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 3  | 4 => 2  | 5 => 3  | 6 => 0  | 7 => 1
  | 8 => 3  | 9 => 0  | 10 => 1 | 11 => 0 | 12 => 1 | 13 => 2 | 14 => 0 | 15 => 1
  | 16 => 0 | 17 => 2 | 18 => 3 | 19 => 1 | 20 => 3 | 21 => 2 | 22 => 1 | 23 => 2
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 2 | 28 => 3 | 29 => 1 | 30 => 0 | _ => 0

private def nfacInSProjG (q : Fin 32) : Fin 16 :=
  match q.1 with
  | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 3  | 4 => 4  | 5 => 5  | 6 => 6   | 7 => 3
  | 8 => 7  | 9 => 8  | 10 => 9 | 11 => 10 | 12 => 7 | 13 => 6 | 14 => 11 | 15 => 12
  | 16 => 13 | 17 => 11 | 18 => 9 | 19 => 5 | 20 => 12 | 21 => 10 | 22 => 14 | 23 => 8
  | 24 => 0  | 25 => 14 | 26 => 15 | 27 => 13 | 28 => 1 | 29 => 15 | 30 => 2 | _ => 4

private theorem nfacInSProj_step : ∀ (q : Fin 32) (d : Fin 2),
    nfacInSProjNu (nfacInSDFAO.step q d) = nuRunsumDFAO.step (nfacInSProjNu q) d ∧
      nfacInSProjG (nfacInSDFAO.step q d) = gRunprodDFAO.step (nfacInSProjG q) d := by decide

private theorem nfacInS_output_eq : ∀ q : Fin 32,
    nfacInSDFAO.output q =
      (decide (nuRunsumDFAO.output (nfacInSProjNu q) = 1) ||
        decide (gRunprodDFAO.output (nfacInSProjG q) ≠ 7)) := by decide

private theorem nfacInSProj_eval (w : List (Fin 2)) :
    nfacInSProjNu (nfacInSDFAO.eval w) = nuRunsumDFAO.eval w ∧
      nfacInSProjG (nfacInSDFAO.eval w) = gRunprodDFAO.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [DFAO.eval_nil, DFAO.eval_nil, DFAO.eval_nil]
    exact ⟨rfl, rfl⟩
  | append_singleton w d ih =>
    rw [DFAO.eval_append_singleton, DFAO.eval_append_singleton, DFAO.eval_append_singleton,
      (nfacInSProj_step (nfacInSDFAO.eval w) d).1,
      (nfacInSProj_step (nfacInSDFAO.eval w) d).2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Logical equivalence `(NU_RUNSUM[n] = 1) ∨ (G_RUNPROD[n] ≠ 7)` for `nfacInSDFAO`. -/
theorem nfacInSDFAO_eval_eq_formula (w : List (Fin 2)) :
    nfacInSDFAO.output (nfacInSDFAO.eval w) =
      (decide (nuRunsumDFAO.output (nuRunsumDFAO.eval w) = 1) ||
        decide (gRunprodDFAO.output (gRunprodDFAO.eval w) ≠ 7)) := by
  rw [nfacInS_output_eq, (nfacInSProj_eval w).1, (nfacInSProj_eval w).2]

/-- Correctness of `nfacInSDFAO` (`nfac_in_s`): `dfaoComputeMsd nfacInSDFAO n =
decide (n!).IsSumThreeSquares`. -/
theorem nfacInSDFAO_correct (n : ℕ) :
    dfaoComputeMsd nfacInSDFAO n =
      @decide n.factorial.IsSumThreeSquares (Classical.propDecidable _) := by
  rw [dfaoComputeMsd_apply, nfacInSDFAO_eval_eq_formula]
  change (decide (dfaoComputeMsd nuRunsumDFAO n = 1) ||
      decide (dfaoComputeMsd gRunprodDFAO n ≠ 7)) =
    @decide n.factorial.IsSumThreeSquares (Classical.propDecidable _)
  rw [nuRunsumDFAO_correct, gRunprodDFAO_correct]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, ← mem_S3_iff]
  exact (factorial_mem_S_iff n).symm

/-- Acceptance correctness of `nfacInSDFA`: `msdDigits 2 n ∈ nfacInSDFA.accepts ↔ n! ∈ S₃`. -/
theorem nfacInSDFA_correct (n : ℕ) : msdDigits 2 n ∈ nfacInSDFA.accepts ↔ n.factorial ∈ S3 := by
  rw [mem_accepts_nfacInSDFA, ← dfaoComputeMsd_apply, nfacInSDFAO_correct, mem_S3_iff]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private def nfacInSRevSubsetMask (q : Fin 35) : Nat :=
  match q.1 with
  | 0 => 537397760   | 1 => 1050720     | 2 => 1174407168  | 3 => 33556552
  | 4 => 2134020     | 5 => 335546432   | 6 => 675414016   | 7 => 134348930
  | 8 => 538976258   | 9 => 2148532544  | 10 => 566231040  | 11 => 142611456
  | 12 => 100745216  | 13 => 268435977  | 14 => 6299776    | 15 => 100663809
  | 16 => 3254779912 | 17 => 45072      | 18 => 17465344   | 19 => 143163392
  | 20 => 2147745888 | 21 => 328448     | 22 => 1064993    | 23 => 25165954
  | 24 => 268517384  | 25 => 3556769792 | 26 => 4194452    | 27 => 16913408
  | 28 => 1074792704 | 29 => 2622468    | 30 => 1114656    | 31 => 533520
  | 32 => 278785     | 33 => 536870934  | _ => 1074006048

private theorem nfacInSRev_start_mask : ∀ p : Fin 32,
    (nfacInSRevSubsetMask 0).testBit p.1 = !(nfacInSDFAO.output p) := by decide

private theorem nfacInSRev_output_mask : ∀ q : Fin 35,
    nfacInSReverseDFAO.output q = (nfacInSRevSubsetMask q).testBit 0 := by decide

private theorem nfacInSRev_step_mask : ∀ (q : Fin 35) (d : Fin 2) (p : Fin 32),
    (nfacInSRevSubsetMask (nfacInSReverseDFAO.step q d)).testBit p.1 =
      (nfacInSRevSubsetMask q).testBit (nfacInSDFAO.step p d).1 := by decide

private theorem nfacInSRev_eval_mask (w : List (Fin 2)) (p : Fin 32) :
    (nfacInSRevSubsetMask (nfacInSReverseDFAO.eval w)).testBit p.1 =
      !(nfacInSDFAO.output (nfacInSDFAO.evalFrom p w.reverse)) := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    rw [DFAO.eval_nil, List.reverse_nil, DFAO.evalFrom_nil]
    exact nfacInSRev_start_mask p
  | append_singleton w d ih =>
    rw [DFAO.eval_append_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, DFAO.evalFrom_cons, nfacInSRev_step_mask, ih (nfacInSDFAO.step p d)]

/-- Reversal-negation equivalence on all binary words: `nfacInSReverseDFAO` outputs
`!(nfacInSDFAO.output (nfacInSDFAO.eval w.reverse))`. -/
theorem nfacInSReverseDFAO_eval_eq_not_nfacInSDFAO (w : List (Fin 2)) :
    nfacInSReverseDFAO.output (nfacInSReverseDFAO.eval w) =
      !(nfacInSDFAO.output (nfacInSDFAO.eval w.reverse)) := by
  rw [nfacInSRev_output_mask]
  have h := nfacInSRev_eval_mask w 0
  change _ = !(nfacInSDFAO.output (nfacInSDFAO.evalFrom nfacInSDFAO.start w.reverse)) at h
  rwa [← DFAO.eval_eq_evalFrom] at h

/-- Correctness of the lsd-2 automaton `nfacInSReverseDFAO` (`nfac_in_s_reverse`):
`nfacInSReverseDFAO.output (nfacInSReverseDFAO.eval (lsdDigits 2 n)) =
!(decide (n!).IsSumThreeSquares)`. -/
theorem nfacInSReverseDFAO_correct (n : ℕ) :
    nfacInSReverseDFAO.output (nfacInSReverseDFAO.eval (lsdDigits 2 n)) =
      !(@decide n.factorial.IsSumThreeSquares (Classical.propDecidable _)) := by
  rw [nfacInSReverseDFAO_eval_eq_not_nfacInSDFAO, lsdDigits_reverse, ← dfaoComputeMsd_apply,
    nfacInSDFAO_correct]

/-- Acceptance correctness of `nfacInSReverseDFA`:
`lsdDigits 2 n ∈ nfacInSReverseDFA.accepts ↔ n! ∉ S3`. -/
theorem nfacInSReverseDFA_correct (n : ℕ) :
    lsdDigits 2 n ∈ nfacInSReverseDFA.accepts ↔ n.factorial ∉ S3 := by
  rw [mem_accepts_nfacInSReverseDFA, nfacInSReverseDFAO_correct, mem_S3_iff]
  simp

/-- Main theorem of Section 5.1: the characteristic sequence of `S = {n | n! ∈ S₃}` is
`2`-automatic (`TauCeti.IsAutomatic 2 (fun n ↦ decide (n!).IsSumThreeSquares)`). -/
theorem isAutomatic_factorial_S3 :
    TauCeti.IsAutomatic 2
      (fun n ↦ @decide n.factorial.IsSumThreeSquares (Classical.propDecidable _)) :=
  isAutomatic_iff_exists_dfao_msd.mpr
    ⟨Fin 32, inferInstance, nfacInSDFAO, fun n ↦ (nfacInSDFAO_correct n).symm⟩

end MainAutomataAndTheorem

end Papers.arxiv_2303_15203
