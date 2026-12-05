module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Chrisnata, Han Mao Kiah, Van Long
   Phuoc Pham, "Deletion Correcting Codes for Efficient DNA Synthesis", arXiv:2305.07274 (v1),
   https://arxiv.org/abs/2305.07274. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_07274.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systematic Single-Indel Encoders and Binary/Quaternary Representations

This module formalizes the binary-to-quaternary coding primitives and base-$2$ / base-$4$ positional
representations used across Section 3 of Chrisnata, Kiah, and Pham (`arXiv:2305.07274v1`):
1. Systematic single-indel correcting encoders `IsSystematicSingleIndelEncoder`
   (Definition `\ref{def:indelencoder}`), together with the induced single-indel error-correction
   property (`IsSingleIndelCorrecting`), injectivity, and parameter inequality $m \le n$.
2. The natural two-bit bijection `quatToBits : Fin 4 ≃ (Fin 2 → ZMod 2)`
   ($1 \leftrightarrow 00, 2 \leftrightarrow 01, 3 \leftrightarrow 10, 4 \leftrightarrow 11$) and
   its coordinatewise word extension `wordQuatToBits n : (Fin n → Fin 4) ≃ (Fin (2 * n) → ZMod 2)`.
3. Big-endian binary positional conversion `bitsToNat` / `natToBits` between `Fin m → ZMod 2` and
   `{0, ..., 2^m - 1}` (used in Algorithms `\ref{alg:constrainedencoderquad}`,
   `\ref{alg:decoderA}`, `\ref{alg:directencoder}`, and `\ref{alg:directdecoder}`).
4. Big-endian quaternary positional conversion `quatDigitsToNat` / `natToQuatDigits` between
   `Fin r → Fin 4` and `{0, ..., 4^r - 1}` (used in Algorithms `\ref{alg:encoder}`,
   `\ref{alg:decoder}`, and `\ref{alg:constraineddecoder}`).

## Main declarations

* `IsSystematicSingleIndelEncoder`, `IsSystematicSingleIndelEncoder.isSingleIndelCorrecting`,
  `IsSystematicSingleIndelEncoder.injective`: systematic single-indel encoder predicate and basic
  properties.
* `quatToBits`, `wordQuatToBits`: natural bijections $\Sigma \leftrightarrow \{0, 1\}^2$ and
  $\Sigma^n \leftrightarrow \{0, 1\}^{2n}$.
* `bitsToNat`, `natToBits`, `bitsToNat_lt_two_pow`, `bitsToNat_natToBits`, `natToBits_bitsToNat`:
  big-endian binary representation and round-trip identities.
* `quatDigitsToNat`, `natToQuatDigits`, `quatDigitsToNat_lt_four_pow`,
  `quatDigitsToNat_natToQuatDigits`, `natToQuatDigits_quatDigitsToNat`: big-endian quaternary
  representation and round-trip identities.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (`\label{sec:encoders}`):
  * Definition `\label{def:indelencoder}` (lines 508–515): `IsSystematicSingleIndelEncoder`,
    `IsSystematicSingleIndelEncoder.isSingleIndelCorrecting`,
    `IsSystematicSingleIndelEncoder.injective`.
  * Two-bit bijection $\phi$ (lines 517–519): `quatToBits`, `wordQuatToBits`,
    `example_wordQuatToBits_2314`.
  * Big-endian binary and quaternary representations (lines 531, 551–552, 663, 689, 730, 732,
    805, 819): `bitsToNat`, `natToBits`, `quatDigitsToNat`, `natToQuatDigits`.

## Formalization notes

Line 509 of the source writes $\{0,1\}^m$ instead of $\Sigma^m$ for the codomain
of ${\rm DEC}$, whereas condition (i) on line 511 specifies ${\rm DEC}(\by) = \bx \in \Sigma^m$.
-/

public section

namespace Papers.arxiv_2305_07274

/-! ### Systematic single-indel correcting encoders -/

/-- Definition `\ref{def:indelencoder}`: `enc : (Fin m → Fin 4) → (Fin n → Fin 4)` is a
systematic single-indel correcting encoder if there exist a decoder `dec : List (Fin 4) →
(Fin m → Fin 4)` recovering `x` from every word in `indelBall (enc x)` and an injective
coordinate map `ω : Fin m ↪ Fin n` such that `enc x (ω i) = x i` for all `x` and `i`. -/
def IsSystematicSingleIndelEncoder (m n : ℕ) (enc : (Fin m → Fin 4) → (Fin n → Fin 4)) : Prop :=
  (∃ dec : List (Fin 4) → (Fin m → Fin 4),
    ∀ x : Fin m → Fin 4, ∀ y ∈ indelBall (enc x), dec y = x) ∧
  (∃ ω : Fin m ↪ Fin n, ∀ x : Fin m → Fin 4, ∀ i : Fin m, enc x (ω i) = x i)

theorem isSystematicSingleIndelEncoder_def (m n : ℕ)
    (enc : (Fin m → Fin 4) → (Fin n → Fin 4)) :
    IsSystematicSingleIndelEncoder m n enc ↔
      (∃ dec : List (Fin 4) → (Fin m → Fin 4),
        ∀ x : Fin m → Fin 4, ∀ y ∈ indelBall (enc x), dec y = x) ∧
      (∃ ω : Fin m ↪ Fin n, ∀ x : Fin m → Fin 4, ∀ i : Fin m, enc x (ω i) = x i) :=
  Iff.rfl

/-- The image of a systematic single-indel correcting encoder is a single-indel correcting code. -/
theorem IsSystematicSingleIndelEncoder.isSingleIndelCorrecting {m n : ℕ}
    {enc : (Fin m → Fin 4) → (Fin n → Fin 4)}
    (henc : IsSystematicSingleIndelEncoder m n enc) :
    IsSingleIndelCorrecting n (Set.range enc) := by
  rcases henc with ⟨⟨dec, hdec⟩, _⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  congr 1
  exact (hdec x₁ y hy₁).symm.trans (hdec x₂ y hy₂)

/-- Every systematic single-indel correcting encoder is injective. -/
theorem IsSystematicSingleIndelEncoder.injective {m n : ℕ}
    {enc : (Fin m → Fin 4) → (Fin n → Fin 4)}
    (henc : IsSystematicSingleIndelEncoder m n enc) :
    Function.Injective enc := by
  rcases henc with ⟨⟨dec, hdec⟩, _⟩
  intro x₁ x₂ heq
  have h1 := hdec x₁ (List.ofFn (enc x₁)) (ofFn_mem_indelBall _)
  have h2 := hdec x₂ (List.ofFn (enc x₂)) (ofFn_mem_indelBall _)
  rw [heq] at h1
  exact h1.symm.trans h2

/-- A systematic single-indel correcting encoder requires `m ≤ n`. -/
theorem IsSystematicSingleIndelEncoder.le_length {m n : ℕ}
    {enc : (Fin m → Fin 4) → (Fin n → Fin 4)}
    (henc : IsSystematicSingleIndelEncoder m n enc) : m ≤ n := by
  rcases henc with ⟨_, ω, _⟩
  simpa using Fintype.card_le_of_injective ω ω.injective

/-! ### Natural two-bit bijections $\Sigma \leftrightarrow \{0, 1\}^2$ -/

private def quatToBitsFun (a : Fin 4) : Fin 2 → ZMod 2
  | ⟨0, _⟩ => ((a.val / 2 : ℕ) : ZMod 2)
  | ⟨1, _⟩ => ((a.val % 2 : ℕ) : ZMod 2)

private def bitsToQuatFun (b : Fin 2 → ZMod 2) : Fin 4 :=
  ⟨2 * (b 0).val + (b 1).val, by
    have h0 : (b 0).val < 2 := ZMod.val_lt (b 0)
    have h1 : (b 1).val < 2 := ZMod.val_lt (b 1)
    omega⟩

private lemma bitsToQuatFun_quatToBitsFun (a : Fin 4) :
    bitsToQuatFun (quatToBitsFun a) = a := by
  fin_cases a <;> decide

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  cases x with
  | mk v hv =>
    interval_cases v
    · left
      rfl
    · right
      rfl

private lemma quatToBitsFun_bitsToQuatFun (b : Fin 2 → ZMod 2) :
    quatToBitsFun (bitsToQuatFun b) = b := by
  ext i
  rcases zmod_two_eq_zero_or_one (b 0) with h0 | h0 <;>
    rcases zmod_two_eq_zero_or_one (b 1) with h1 | h1 <;>
    fin_cases i <;>
    simp [quatToBitsFun, bitsToQuatFun, h0, h1, ZMod.val_zero, ZMod.val_one]

/-- The natural two-bit bijection $\phi : \Sigma \leftrightarrow \{0, 1\}^2$ mapping
$1 \leftrightarrow 00$, $2 \leftrightarrow 01$, $3 \leftrightarrow 10$, and
$4 \leftrightarrow 11$. -/
def quatToBits : Fin 4 ≃ (Fin 2 → ZMod 2) where
  toFun := quatToBitsFun
  invFun := bitsToQuatFun
  left_inv := bitsToQuatFun_quatToBitsFun
  right_inv := quatToBitsFun_bitsToQuatFun

@[simp]
theorem quatToBits_zero : quatToBits 0 = ![0, 0] := by
  ext i
  fin_cases i <;> decide

@[simp]
theorem quatToBits_one : quatToBits 1 = ![0, 1] := by
  ext i
  fin_cases i <;> decide

@[simp]
theorem quatToBits_two : quatToBits 2 = ![1, 0] := by
  ext i
  fin_cases i <;> decide

@[simp]
theorem quatToBits_three : quatToBits 3 = ![1, 1] := by
  ext i
  fin_cases i <;> decide

theorem quatToBits_apply_zero (a : Fin 4) : quatToBits a 0 = ((a.val / 2 : ℕ) : ZMod 2) := by
  simp [quatToBits, quatToBitsFun]

theorem quatToBits_apply_one (a : Fin 4) : quatToBits a 1 = ((a.val % 2 : ℕ) : ZMod 2) := by
  simp [quatToBits, quatToBitsFun]

@[simp]
theorem quatToBits_symm_val (b : Fin 2 → ZMod 2) :
    (quatToBits.symm b).val = 2 * (b 0).val + (b 1).val := by
  simp [quatToBits, bitsToQuatFun]

private def wordQuatToBitsFun (n : ℕ) (x : Fin n → Fin 4) (i : Fin (2 * n)) : ZMod 2 :=
  quatToBits (x ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩

private def wordBitsToQuatFun (n : ℕ) (b : Fin (2 * n) → ZMod 2) (j : Fin n) : Fin 4 :=
  quatToBits.symm ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩]

private lemma wordBitsToQuatFun_wordQuatToBitsFun (n : ℕ) (x : Fin n → Fin 4) :
    wordBitsToQuatFun n (wordQuatToBitsFun n x) = x := by
  ext j
  have hpair :
      ![wordQuatToBitsFun n x ⟨2 * j.val, by omega⟩,
        wordQuatToBitsFun n x ⟨2 * j.val + 1, by omega⟩] = quatToBits (x j) := by
    ext r
    have hq0 : (2 * j.val) / 2 = j.val := by omega
    have hr0 : (2 * j.val) % 2 = 0 := by omega
    have hq1 : (2 * j.val + 1) / 2 = j.val := by omega
    have hr1 : (2 * j.val + 1) % 2 = 1 := by omega
    fin_cases r
    · simp only [wordQuatToBitsFun, hq0, hr0]
      rfl
    · simp only [wordQuatToBitsFun, hq1, hr1]
      rfl
  simp only [wordBitsToQuatFun, hpair, Equiv.symm_apply_apply]

private lemma wordQuatToBitsFun_wordBitsToQuatFun (n : ℕ) (b : Fin (2 * n) → ZMod 2) :
    wordQuatToBitsFun n (wordBitsToQuatFun n b) = b := by
  ext ⟨i, hi⟩
  simp only [wordQuatToBitsFun, wordBitsToQuatFun]
  have hpair :
      quatToBits
        (quatToBits.symm ![b ⟨2 * (i / 2), by omega⟩, b ⟨2 * (i / 2) + 1, by omega⟩]) =
      ![b ⟨2 * (i / 2), by omega⟩, b ⟨2 * (i / 2) + 1, by omega⟩] :=
    quatToBits.apply_symm_apply _
  rw [hpair]
  rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
  · have hidx : (⟨2 * (i / 2), by omega⟩ : Fin (2 * n)) = ⟨i, hi⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [hmod, hidx]
    rfl
  · have hidx : (⟨2 * (i / 2) + 1, by omega⟩ : Fin (2 * n)) = ⟨i, hi⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [hmod, hidx]
    rfl

/-- The coordinatewise bijection $\phi : \Sigma^n \leftrightarrow \{0, 1\}^{2n}$ extending
`quatToBits` to quaternary words of length $n$. -/
def wordQuatToBits (n : ℕ) : (Fin n → Fin 4) ≃ (Fin (2 * n) → ZMod 2) where
  toFun := wordQuatToBitsFun n
  invFun := wordBitsToQuatFun n
  left_inv := wordBitsToQuatFun_wordQuatToBitsFun n
  right_inv := wordQuatToBitsFun_wordBitsToQuatFun n

@[simp]
theorem wordQuatToBits_apply (n : ℕ) (x : Fin n → Fin 4) (i : Fin (2 * n)) :
    wordQuatToBits n x i =
      quatToBits (x ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt i.val (by decide)⟩ := by
  simp [wordQuatToBits, wordQuatToBitsFun]

@[simp]
theorem wordQuatToBits_symm_apply (n : ℕ) (b : Fin (2 * n) → ZMod 2) (j : Fin n) :
    (wordQuatToBits n).symm b j =
      quatToBits.symm ![b ⟨2 * j.val, by omega⟩, b ⟨2 * j.val + 1, by omega⟩] := by
  simp [wordQuatToBits, wordBitsToQuatFun]

/-- Concrete verification of the paper's example $\phi(2314) = 01100011$. -/
theorem example_wordQuatToBits_2314 :
    wordQuatToBits 4 ![1, 2, 0, 3] = ![0, 1, 1, 0, 0, 0, 1, 1] := by
  ext i
  fin_cases i <;> decide

/-! ### Big-endian binary positional representation -/

/-- Big-endian integer value $\sum_{i=0}^{m-1} b_i 2^{m - 1 - i}$ of a binary word
`b : Fin m → ZMod 2` (most significant bit at index `0`). -/
def bitsToNat {m : ℕ} (b : Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin m, (b i).val * 2 ^ (m - 1 - i.val)

theorem bitsToNat_def {m : ℕ} (b : Fin m → ZMod 2) :
    bitsToNat b = ∑ i : Fin m, (b i).val * 2 ^ (m - 1 - i.val) := by
  simp [bitsToNat]

@[simp]
theorem bitsToNat_zero (b : Fin 0 → ZMod 2) : bitsToNat b = 0 := by
  simp [bitsToNat_def]

theorem bitsToNat_snoc {m : ℕ} (b : Fin m → ZMod 2) (d : ZMod 2) :
    bitsToNat (Fin.snoc b d) = 2 * bitsToNat b + d.val := by
  rw [bitsToNat_def, Fin.sum_univ_castSucc, bitsToNat_def, Finset.mul_sum]
  have hcast :
      (∑ i : Fin m,
        ((Fin.snoc b d : Fin (m + 1) → ZMod 2) i.castSucc).val * 2 ^ (m + 1 - 1 - i.castSucc.val)) =
      ∑ i : Fin m, 2 * ((b i).val * 2 ^ (m - 1 - i.val)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    have hexp : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hcast]
  simp

/-- Big-endian `m`-bit binary representation of a natural number `j` (most significant bit at
index `0`). -/
def natToBits (m : ℕ) (j : ℕ) : Fin m → ZMod 2 :=
  fun i ↦ (((j / 2 ^ (m - 1 - i.val)) % 2 : ℕ) : ZMod 2)

@[simp]
theorem natToBits_apply (m j : ℕ) (i : Fin m) :
    natToBits m j i = (((j / 2 ^ (m - 1 - i.val)) % 2 : ℕ) : ZMod 2) := by
  simp [natToBits]

private theorem natToBits_succ (m j : ℕ) :
    natToBits (m + 1) j = Fin.snoc (natToBits m (j / 2)) ((j % 2 : ℕ) : ZMod 2) := by
  ext ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · have hi_eq : (⟨i, hi⟩ : Fin (m + 1)) = (⟨i, hlt⟩ : Fin m).castSucc := rfl
    rw [hi_eq, Fin.snoc_castSucc, natToBits_apply, natToBits_apply]
    simp only [Fin.val_castSucc]
    have hexp : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
    rw [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
  · subst i
    have hi_eq : (⟨m, hi⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hi_eq, Fin.snoc_last, natToBits_apply]
    simp

/-- Every `m`-bit binary word evaluates to a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt_two_pow {m : ℕ} (b : Fin m → ZMod 2) : bitsToNat b < 2 ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hb : b = Fin.snoc (Fin.init b) (b (Fin.last m)) := (Fin.snoc_init_self b).symm
    rw [hb, bitsToNat_snoc]
    have hinit := ih (Fin.init b)
    have hlast : (b (Fin.last m)).val < 2 := ZMod.val_lt _
    rw [pow_succ']
    omega

/-- Converting `j < 2 ^ m` to `m` big-endian bits and back recovers `j`. -/
theorem bitsToNat_natToBits {m j : ℕ} (hj : j < 2 ^ m) : bitsToNat (natToBits m j) = j := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp only [bitsToNat_zero]
    omega
  | succ m ih =>
    rw [natToBits_succ, bitsToNat_snoc]
    have hdiv : j / 2 < 2 ^ m := by
      rw [pow_succ'] at hj
      omega
    rw [ih hdiv, ZMod.val_natCast, Nat.mod_mod]
    omega

/-- Converting a binary word `b : Fin m → ZMod 2` to a natural number and back to `m` bits
recovers `b`. -/
theorem natToBits_bitsToNat {m : ℕ} (b : Fin m → ZMod 2) : natToBits m (bitsToNat b) = b := by
  induction m with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    have hb : b = Fin.snoc (Fin.init b) (b (Fin.last m)) := (Fin.snoc_init_self b).symm
    rw [hb, bitsToNat_snoc, natToBits_succ]
    have hlast : (b (Fin.last m)).val < 2 := ZMod.val_lt _
    have hdiv : (2 * bitsToNat (Fin.init b) + (b (Fin.last m)).val) / 2 =
        bitsToNat (Fin.init b) := by
      omega
    have hmod : (2 * bitsToNat (Fin.init b) + (b (Fin.last m)).val) % 2 =
        (b (Fin.last m)).val := by
      omega
    rw [hdiv, ih (Fin.init b), hmod, ZMod.natCast_zmod_val]

theorem bitsToNat_injective {m : ℕ} : Function.Injective (@bitsToNat m) := by
  intro b₁ b₂ h
  calc b₁ = natToBits m (bitsToNat b₁) := (natToBits_bitsToNat b₁).symm
    _ = natToBits m (bitsToNat b₂) := by rw [h]
    _ = b₂ := natToBits_bitsToNat b₂

/-- Big-endian positional equivalence `(Fin m → ZMod 2) ≃ Fin (2 ^ m)`. -/
def bitsEquivFinTwoPow (m : ℕ) : (Fin m → ZMod 2) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt_two_pow b⟩
  invFun j := natToBits m j.val
  left_inv b := natToBits_bitsToNat b
  right_inv j := Fin.ext (bitsToNat_natToBits j.isLt)

@[simp]
theorem bitsEquivFinTwoPow_apply_val (m : ℕ) (b : Fin m → ZMod 2) :
    (bitsEquivFinTwoPow m b).val = bitsToNat b := by
  simp [bitsEquivFinTwoPow]

@[simp]
theorem bitsEquivFinTwoPow_symm_apply (m : ℕ) (j : Fin (2 ^ m)) :
    (bitsEquivFinTwoPow m).symm j = natToBits m j.val := by
  simp [bitsEquivFinTwoPow]

/-! ### Big-endian quaternary positional representation -/

/-- Big-endian integer value $\sum_{i=0}^{r-1} d_i 4^{r - 1 - i}$ of a quaternary word
`d : Fin r → Fin 4` (most significant digit at index `0`). -/
def quatDigitsToNat {r : ℕ} (d : Fin r → Fin 4) : ℕ :=
  ∑ i : Fin r, (d i).val * 4 ^ (r - 1 - i.val)

theorem quatDigitsToNat_def {r : ℕ} (d : Fin r → Fin 4) :
    quatDigitsToNat d = ∑ i : Fin r, (d i).val * 4 ^ (r - 1 - i.val) := by
  simp [quatDigitsToNat]

@[simp]
theorem quatDigitsToNat_zero (d : Fin 0 → Fin 4) : quatDigitsToNat d = 0 := by
  simp [quatDigitsToNat_def]

theorem quatDigitsToNat_snoc {r : ℕ} (d : Fin r → Fin 4) (a : Fin 4) :
    quatDigitsToNat (Fin.snoc d a) = 4 * quatDigitsToNat d + a.val := by
  rw [quatDigitsToNat_def, Fin.sum_univ_castSucc, quatDigitsToNat_def, Finset.mul_sum]
  have hcast :
      (∑ i : Fin r,
        ((Fin.snoc d a : Fin (r + 1) → Fin 4) i.castSucc).val * 4 ^ (r + 1 - 1 - i.castSucc.val)) =
      ∑ i : Fin r, 4 * ((d i).val * 4 ^ (r - 1 - i.val)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    have hexp : r + 1 - 1 - i.val = (r - 1 - i.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hcast]
  simp

/-- Big-endian `r`-digit quaternary representation of a natural number `j` (most significant digit
at index `0`). -/
def natToQuatDigits (r : ℕ) (j : ℕ) : Fin r → Fin 4 :=
  fun i ↦ ⟨(j / 4 ^ (r - 1 - i.val)) % 4, Nat.mod_lt _ (by decide)⟩

@[simp]
theorem natToQuatDigits_apply (r j : ℕ) (i : Fin r) :
    natToQuatDigits r j i = ⟨(j / 4 ^ (r - 1 - i.val)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  simp [natToQuatDigits]

private theorem natToQuatDigits_succ (r j : ℕ) :
    natToQuatDigits (r + 1) j =
      Fin.snoc (natToQuatDigits r (j / 4)) ⟨j % 4, Nat.mod_lt j (by decide)⟩ := by
  ext ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · have hi_eq : (⟨i, hi⟩ : Fin (r + 1)) = (⟨i, hlt⟩ : Fin r).castSucc := rfl
    rw [hi_eq, Fin.snoc_castSucc, natToQuatDigits_apply, natToQuatDigits_apply]
    simp only [Fin.val_castSucc]
    have hexp : r + 1 - 1 - i = (r - 1 - i) + 1 := by omega
    simp only [hexp, pow_succ', ← Nat.div_div_eq_div_mul]
  · subst i
    have hi_eq : (⟨r, hi⟩ : Fin (r + 1)) = Fin.last r := rfl
    rw [hi_eq, Fin.snoc_last, natToQuatDigits_apply]
    simp

/-- Every `r`-digit quaternary word evaluates to a natural number strictly less than `4 ^ r`. -/
theorem quatDigitsToNat_lt_four_pow {r : ℕ} (d : Fin r → Fin 4) : quatDigitsToNat d < 4 ^ r := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hd : d = Fin.snoc (Fin.init d) (d (Fin.last r)) := (Fin.snoc_init_self d).symm
    rw [hd, quatDigitsToNat_snoc]
    have hinit := ih (Fin.init d)
    have hlast : (d (Fin.last r)).val < 4 := (d (Fin.last r)).isLt
    rw [pow_succ']
    omega

/-- Converting `j < 4 ^ r` to `r` big-endian quaternary digits and back recovers `j`. -/
theorem quatDigitsToNat_natToQuatDigits {r j : ℕ} (hj : j < 4 ^ r) :
    quatDigitsToNat (natToQuatDigits r j) = j := by
  induction r generalizing j with
  | zero =>
    simp only [pow_zero] at hj
    simp only [quatDigitsToNat_zero]
    omega
  | succ r ih =>
    rw [natToQuatDigits_succ, quatDigitsToNat_snoc]
    have hdiv : j / 4 < 4 ^ r := by
      rw [pow_succ'] at hj
      omega
    rw [ih hdiv]
    dsimp
    omega

/-- Converting a quaternary word `d : Fin r → Fin 4` to a natural number and back to `r` digits
recovers `d`. -/
theorem natToQuatDigits_quatDigitsToNat {r : ℕ} (d : Fin r → Fin 4) :
    natToQuatDigits r (quatDigitsToNat d) = d := by
  induction r with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ r ih =>
    have hd : d = Fin.snoc (Fin.init d) (d (Fin.last r)) := (Fin.snoc_init_self d).symm
    rw [hd, quatDigitsToNat_snoc, natToQuatDigits_succ]
    have hlast : (d (Fin.last r)).val < 4 := (d (Fin.last r)).isLt
    have hdiv : (4 * quatDigitsToNat (Fin.init d) + (d (Fin.last r)).val) / 4 =
        quatDigitsToNat (Fin.init d) := by
      omega
    have hmod : (4 * quatDigitsToNat (Fin.init d) + (d (Fin.last r)).val) % 4 =
        (d (Fin.last r)).val := by
      omega
    have hfin : (⟨(4 * quatDigitsToNat (Fin.init d) + (d (Fin.last r)).val) % 4,
        Nat.mod_lt _ (by decide)⟩ : Fin 4) = d (Fin.last r) := by
      ext
      exact hmod
    rw [hdiv, ih (Fin.init d), hfin]

theorem quatDigitsToNat_injective {r : ℕ} : Function.Injective (@quatDigitsToNat r) := by
  intro d₁ d₂ h
  calc d₁ = natToQuatDigits r (quatDigitsToNat d₁) := (natToQuatDigits_quatDigitsToNat d₁).symm
    _ = natToQuatDigits r (quatDigitsToNat d₂) := by rw [h]
    _ = d₂ := natToQuatDigits_quatDigitsToNat d₂

/-- Big-endian positional equivalence `(Fin r → Fin 4) ≃ Fin (4 ^ r)`. -/
def quatDigitsEquivFinFourPow (r : ℕ) : (Fin r → Fin 4) ≃ Fin (4 ^ r) where
  toFun d := ⟨quatDigitsToNat d, quatDigitsToNat_lt_four_pow d⟩
  invFun j := natToQuatDigits r j.val
  left_inv d := natToQuatDigits_quatDigitsToNat d
  right_inv j := Fin.ext (quatDigitsToNat_natToQuatDigits j.isLt)

@[simp]
theorem quatDigitsEquivFinFourPow_apply_val (r : ℕ) (d : Fin r → Fin 4) :
    (quatDigitsEquivFinFourPow r d).val = quatDigitsToNat d := by
  simp [quatDigitsEquivFinFourPow]

@[simp]
theorem quatDigitsEquivFinFourPow_symm_apply (r : ℕ) (j : Fin (4 ^ r)) :
    (quatDigitsEquivFinFourPow r).symm j = natToQuatDigits r j.val := by
  simp [quatDigitsEquivFinFourPow]

end Papers.arxiv_2305_07274
