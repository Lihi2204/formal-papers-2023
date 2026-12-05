module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby Kumari, Jai Gopal Pandey, Abhijit
   Karmakar, "An RTL Implementation of the Data Encryption Standard (DES)", arXiv:2301.05530,
   https://arxiv.org/abs/2301.05530. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.HalfSplit
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases

/-!
# DES Bit Permutations, S-Boxes, and Big-Endian Bit-String Bridge

This module defines the standard FIPS 46-3 Data Encryption Standard (DES) tables used in
`arXiv:2301.05530` (§3.1, §4.2, §4.4–§4.5, §6):

- Initial permutation `IP` (Table I, `main.tex:633–648`) and its exact inverse `IP⁻¹` (`fpTable`,
  matching FIPS 46-3 and the worked trace in `main.tex:1011–1012`; see `TableNotes.lean` for the
  single-entry transcription discrepancy in printed Table II).
- Expansion D-box `E` (§4.2 prose rule `main.tex:688`, and cols 1–6 of Table III), proved equal
  to the closed-form cyclic 4-to-6-bit expansion rule (`expandTable_eq_proseRule`).
- Straight P-box permutation `P` (rows 1–4 of Table IV, `main.tex:728–742`).
- The eight 4×16 DES S-boxes `S₁, …, S₈` (§4.4, `main.tex:718–725`), with row-bijectivity proved
  for every box and every row (`sBoxRow_bijective`).
- Key-schedule permutations `PC-1` (cols 1–7 of Table V, `main.tex:760–774`) and `PC-2` (cols 1–6
  of Table VI, `main.tex:861–875`), with injectivity and exact parity-bit elimination
  (`pc1Table_omits_parityBits`, `pc1Table_range_eq_nonParity`, `main.tex:753`), plus the 16-round
  circular left-shift schedule summing to `28`.
- The big-endian equivalence `bitStringEquivBitVecBE : Cslib.BitString n ≃ BitVec n` matching the
  left-to-right bit numbering of DES (§5, `main.tex:748–756`), together with `BitVec` table
  evaluation proved equivalent to `Cslib.BitString` table evaluation.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_05530

open Cslib

/-! ### Big-endian `BitString` ↔ `BitVec` bridge -/

/-- Big-endian view of a `BitVec n` as a `Cslib.BitString n`: index `0` is the most significant
bit (DES bit `1`) and index `n - 1` is the least significant bit (DES bit `n`). -/
@[expose] def bitStringOfBE {n : ℕ} (v : BitVec n) : BitString n :=
  fun i => v.getMsbD i.val

/-- Convert a big-endian `Cslib.BitString n` to a `BitVec n`, reading index `0` as the most
significant bit, built on `Cslib.BitString.equivBitVec`. -/
@[expose] def bitVecBEOf {n : ℕ} (x : BitString n) : BitVec n :=
  Cslib.BitString.equivBitVec (fun i => x i.rev)

/-- Most significant bit `i` of `bitVecBEOf x` is `x i`. -/
@[simp] theorem getMsbD_bitVecBEOf {n : ℕ} (x : BitString n) (i : Fin n) :
    (bitVecBEOf x).getMsbD i.val = x i := by
  simp only [bitVecBEOf, BitVec.getMsbD, i.isLt, decide_true, Bool.true_and]
  have h := Cslib.BitString.getLsbD_equivBitVec (fun j : Fin n => x j.rev) i.rev
  have hsub : n - 1 - i.val = i.rev.val := by simp [Fin.val_rev]; omega
  rw [hsub, h, Fin.rev_rev]

/-- Bit `i` of `bitStringOfBE v` is `v.getMsbD i.val`. -/
@[simp] theorem bitStringOfBE_apply {n : ℕ} (v : BitVec n) (i : Fin n) :
    bitStringOfBE v i = v.getMsbD i.val :=
  by rfl

/-- `bitStringOfBE` is a left inverse of `bitVecBEOf`. -/
@[simp] theorem bitStringOfBE_bitVecBEOf {n : ℕ} (x : BitString n) :
    bitStringOfBE (bitVecBEOf x) = x := by
  funext i
  exact getMsbD_bitVecBEOf x i

/-- `bitVecBEOf` is a left inverse of `bitStringOfBE`. -/
@[simp] theorem bitVecBEOf_bitStringOfBE {n : ℕ} (v : BitVec n) :
    bitVecBEOf (bitStringOfBE v) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact getMsbD_bitVecBEOf (bitStringOfBE v) ⟨i, hi⟩

/-- Big-endian equivalence `Cslib.BitString n ≃ BitVec n` matching DES left-to-right bit
numbering (`main.tex:748–756`). -/
def bitStringEquivBitVecBE (n : ℕ) : BitString n ≃ BitVec n where
  toFun := bitVecBEOf
  invFun := bitStringOfBE
  left_inv := bitStringOfBE_bitVecBEOf
  right_inv := bitVecBEOf_bitStringOfBE

/-- Evaluating `bitStringEquivBitVecBE` applies `bitVecBEOf`. -/
@[simp] theorem bitStringEquivBitVecBE_apply {n : ℕ} (x : BitString n) :
    bitStringEquivBitVecBE n x = bitVecBEOf x :=
  by rfl

/-- Evaluating `(bitStringEquivBitVecBE n).symm` applies `bitStringOfBE`. -/
@[simp] theorem bitStringEquivBitVecBE_symm_apply {n : ℕ} (v : BitVec n) :
    (bitStringEquivBitVecBE n).symm v = bitStringOfBE v :=
  by rfl

/-- `bitStringOfBE` is injective. -/
theorem bitStringOfBE_injective {n : ℕ} : Function.Injective (bitStringOfBE (n := n)) :=
  (bitStringEquivBitVecBE n).symm.injective

/-- `bitStringOfBE` maps `BitVec` bitwise XOR to `Cslib.BitString` addition. -/
@[simp] theorem bitStringOfBE_xor {n : ℕ} (u v : BitVec n) :
    bitStringOfBE (u ^^^ v) = bitStringOfBE u + bitStringOfBE v := by
  funext i
  change (u ^^^ v).getMsbD i.val = (u.getMsbD i.val ^^ v.getMsbD i.val)
  simp [BitVec.getMsbD_xor]

/-- `bitStringOfBE` maps `0#n` to `0 : BitString n`. -/
@[simp] theorem bitStringOfBE_zero {n : ℕ} :
    bitStringOfBE (0#n) = (0 : BitString n) := by
  funext i
  simp [bitStringOfBE, Bool.zero_eq_false]

/-- `bitStringOfBE` maps `BitVec` bitwise complement `~~~` to Boolean complement `ᶜ`. -/
@[simp] theorem bitStringOfBE_not {n : ℕ} (v : BitVec n) :
    bitStringOfBE (~~~v) = (bitStringOfBE v)ᶜ := by
  funext i
  simp [bitStringOfBE, BitVec.getMsbD_not, i.isLt]

/-- `bitStringOfBE` relates to the little-endian `Cslib.BitString.equivBitVec` by reversing bit
coordinates (`Fin.rev`). -/
theorem bitStringOfBE_eq_equivBitVec_symm_rev {n : ℕ} (v : BitVec n) (i : Fin n) :
    bitStringOfBE v i = (Cslib.BitString.equivBitVec (w := n)).symm v i.rev := by
  simp only [bitStringOfBE, Cslib.BitString.equivBitVec_symm_apply, BitVec.getMsbD, i.isLt,
    decide_true, Bool.true_and, Fin.val_rev]
  rw [BitVec.getLsbD_eq_getElem (by omega)]
  congr 1
  omega

/-- Appending two big-endian `BitVec` words corresponds to `Fin.append` on `BitString`. -/
theorem bitStringOfBE_append {a b : ℕ} (u : BitVec a) (v : BitVec b) :
    bitStringOfBE (u ++ v) = Fin.append (bitStringOfBE u) (bitStringOfBE v) := by
  funext i
  by_cases hi : i.val < a
  · have hleft : Fin.append (bitStringOfBE u) (bitStringOfBE v) i =
        bitStringOfBE u ⟨i.val, hi⟩ := by
      simpa [Fin.castAdd] using
        congrArg (Fin.append (bitStringOfBE u) (bitStringOfBE v))
          (show i = Fin.castAdd b ⟨i.val, hi⟩ from Fin.ext rfl) |>.trans
          (Fin.append_left (bitStringOfBE u) (bitStringOfBE v) ⟨i.val, hi⟩)
    rw [hleft, bitStringOfBE_apply, bitStringOfBE_apply, BitVec.getMsbD_append]
    simp [hi]
  · have hlt : i.val - a < b := by omega
    have hright : Fin.append (bitStringOfBE u) (bitStringOfBE v) i =
        bitStringOfBE v ⟨i.val - a, hlt⟩ := by
      have heq : i = Fin.natAdd a ⟨i.val - a, hlt⟩ := Fin.ext (by dsimp; omega)
      exact (congrArg (Fin.append (bitStringOfBE u) (bitStringOfBE v)) heq).trans
        (Fin.append_right (bitStringOfBE u) (bitStringOfBE v) ⟨i.val - a, hlt⟩)
    rw [hright, bitStringOfBE_apply, bitStringOfBE_apply, BitVec.getMsbD_append]
    simp [hi]

/-- Splitting a `(2 * m)`-bit big-endian `BitVec` via `halfSplitEquiv` yields its high and low
`m`-bit halves. -/
theorem halfSplitEquiv_bitStringOfBE {m : ℕ} (v : BitVec (m + m)) :
    BitString.halfSplitEquiv (m + m) (bitStringOfBE v) =
      (bitStringOfBE ((v.extractLsb' m m).cast (by omega)),
       bitStringOfBE ((v.extractLsb' 0 m).cast (by omega))) := by
  apply (BitString.halfSplitEquiv (m + m)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  simp only [BitString.halfSplitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Function.comp_apply, Fin.appendEquiv_apply, finCongr_apply]
  set j : Fin ((m + m) / 2 + ((m + m) - (m + m) / 2)) :=
    Fin.cast (Nat.add_sub_of_le (Nat.div_le_self (m + m) 2)).symm i
  by_cases hi : i.val < (m + m) / 2
  · have hj : j = Fin.castAdd ((m + m) - (m + m) / 2) ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hj, Fin.append_left]
    simp only [bitStringOfBE_apply, BitVec.getMsbD, BitVec.getLsbD_cast,
      BitVec.getLsbD_extractLsb', i.isLt, hi, decide_true, Bool.true_and,
      show (m + m) / 2 - 1 - i.val < m by omega]
    congr 1
    omega
  · have hlt : i.val - (m + m) / 2 < (m + m) - (m + m) / 2 := by omega
    have hj : j = Fin.natAdd ((m + m) / 2) ⟨i.val - (m + m) / 2, hlt⟩ :=
      Fin.ext (by dsimp [j]; omega)
    rw [hj, Fin.append_right]
    simp only [bitStringOfBE_apply, BitVec.getMsbD, BitVec.getLsbD_cast,
      BitVec.getLsbD_extractLsb', i.isLt, hlt, decide_true, Bool.true_and,
      show (m + m) - (m + m) / 2 - 1 - (i.val - (m + m) / 2) < m by omega, Nat.zero_add]
    congr 1
    omega

/-! ### Generic bit-selection and bit-permutation operators -/

/-- Select `m` bits from an `n`-bit string according to index map `tab : Fin m → Fin n`. -/
def applyBitTable {m n : ℕ} (tab : Fin m → Fin n) (x : BitString n) : BitString m :=
  fun i => x (tab i)

/-- Evaluating `applyBitTable` at coordinate `i` reads coordinate `tab i`. -/
@[simp] theorem applyBitTable_apply {m n : ℕ} (tab : Fin m → Fin n) (x : BitString n)
    (i : Fin m) : applyBitTable tab x i = x (tab i) :=
  by rfl

/-- `applyBitTable` commutes with coordinatewise bitwise complement `ᶜ`. -/
@[simp] theorem applyBitTable_compl {m n : ℕ} (tab : Fin m → Fin n) (x : BitString n) :
    applyBitTable tab xᶜ = (applyBitTable tab x)ᶜ :=
  by rfl

/-- `applyBitTable` is additive with respect to bitwise XOR (`+`). -/
@[simp] theorem applyBitTable_add {m n : ℕ} (tab : Fin m → Fin n) (x y : BitString n) :
    applyBitTable tab (x + y) = applyBitTable tab x + applyBitTable tab y :=
  by rfl

/-- Permuting bit positions by `σ : Equiv.Perm (Fin n)` induces a permutation of `BitString n`,
putting input bit `σ i` at output position `i`. -/
def bitPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (BitString n) where
  toFun := applyBitTable σ
  invFun := applyBitTable σ.symm
  left_inv x := funext fun i => by simp [applyBitTable]
  right_inv x := funext fun i => by simp [applyBitTable]

/-- Output bit `i` of `bitPermEquiv σ x` is `x (σ i)`. -/
@[simp] theorem bitPermEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : BitString n)
    (i : Fin n) : bitPermEquiv σ x i = x (σ i) :=
  by rfl

/-- The inverse of `bitPermEquiv σ` is `bitPermEquiv σ.symm`. -/
@[simp] theorem bitPermEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (bitPermEquiv σ).symm = bitPermEquiv σ.symm :=
  by rfl

/-- `bitPermEquiv σ` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem bitPermEquiv_compl {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : BitString n) :
    bitPermEquiv σ xᶜ = (bitPermEquiv σ x)ᶜ :=
  by rfl

/-- Kernel-GMP-native big-endian bit extraction using only `Nat.div`, `Nat.pow`, and `Nat.mod`. -/
@[expose] def getMsbFast {n : ℕ} (v : BitVec n) (i : ℕ) : Bool :=
  (v.toNat / 2 ^ (n - 1 - i)) % 2 != 0

/-- `getMsbFast` equals `BitVec.getMsbD` at every valid bit position `i < n`. -/
theorem getMsbFast_eq_getMsbD {n : ℕ} (v : BitVec n) {i : ℕ} (hi : i < n) :
    getMsbFast v i = v.getMsbD i := by
  simp only [getMsbFast, BitVec.getMsbD, hi, decide_true, Bool.true_and, BitVec.getLsbD,
    Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]

/-- Fuel-bounded balanced binary-tree big-endian bit accumulator evaluating `tab` on positions
`lo, …, lo + len - 1`, keeping kernel `whnf` depth `O(log len)` with zero well-founded recursion. -/
@[expose] def applyBitTableBVTree {m n : ℕ} (tab : Fin m → Fin n) (v : BitVec n) :
    (d lo len : ℕ) → lo + len ≤ m → ℕ
  | _, _, 0, _ => 0
  | 0, lo, _, _ =>
    if h : lo < m then (getMsbFast v (tab ⟨lo, h⟩).val).toNat else 0
  | d + 1, lo, len, h =>
    if len ≤ 1 then
      if h0 : lo < m then (getMsbFast v (tab ⟨lo, h0⟩).val).toNat else 0
    else
      let half := len / 2
      let rest := len - half
      applyBitTableBVTree tab v d lo half (by omega) * 2 ^ rest +
        applyBitTableBVTree tab v d (lo + half) rest (by omega)

private theorem testBit_mul_two_pow_add (a b r j : ℕ) (hb : b < 2 ^ r) :
    (a * 2 ^ r + b).testBit j = if j < r then b.testBit j else a.testBit (j - r) := by
  induction r generalizing b j with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    simp [hb0]
  | succ r ih =>
    have hb2 : b / 2 < 2 ^ r := by
      rw [Nat.pow_succ] at hb
      omega
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte]
      have hpow : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
      rw [hpow]
      have hmod : (2 * (a * 2 ^ r) + b) % 2 = b % 2 := by omega
      rw [hmod]
    | succ j =>
      simp only [Nat.testBit_succ]
      have hpow : a * 2 ^ (r + 1) = 2 * (a * 2 ^ r) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
      have hdiv : (a * 2 ^ (r + 1) + b) / 2 = a * 2 ^ r + b / 2 := by
        rw [hpow]
        omega
      rw [hdiv, ih (b / 2) j hb2]
      by_cases hj : j < r
      · have hj1 : j + 1 < r + 1 := by omega
        simp [hj, hj1]
      · have hj1 : ¬ j + 1 < r + 1 := by omega
        have hsub : j + 1 - (r + 1) = j - r := by omega
        simp [hj, hj1, hsub]

private theorem applyBitTableBVTree_spec {m n : ℕ} (tab : Fin m → Fin n) (v : BitVec n) :
    ∀ (d lo len : ℕ) (h : lo + len ≤ m), len ≤ 2 ^ d →
      applyBitTableBVTree tab v d lo len h < 2 ^ len ∧
      ∀ j : ℕ, (applyBitTableBVTree tab v d lo len h).testBit j =
        if hj : j < len then v.getMsbD (tab ⟨lo + (len - 1 - j), by omega⟩).val else false
  | d, lo, 0, _, _ => by
    refine ⟨by simp [applyBitTableBVTree], fun j => by simp [applyBitTableBVTree]⟩
  | 0, lo, len + 1, h, hlen => by
    have hlen0 : len = 0 := by simp at hlen; omega
    subst hlen0
    have hlo : lo < m := by omega
    simp only [applyBitTableBVTree, hlo, ↓reduceDIte, Nat.zero_add,
      getMsbFast_eq_getMsbD v (tab ⟨lo, hlo⟩).isLt]
    refine ⟨by cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> decide, fun j => ?_⟩
    cases j with
    | zero =>
      simp only [Nat.lt_one_iff, ↓reduceDIte, Nat.sub_zero]
      cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> decide
    | succ j =>
      simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte]
      cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> simp [Nat.testBit_succ]
  | d + 1, lo, len + 1, h, hlen => by
    by_cases h1 : len + 1 ≤ 1
    · have hlen0 : len = 0 := by omega
      subst hlen0
      have hlo : lo < m := by omega
      simp only [applyBitTableBVTree, h1, ↓reduceIte, hlo, ↓reduceDIte, Nat.zero_add,
        getMsbFast_eq_getMsbD v (tab ⟨lo, hlo⟩).isLt]
      refine ⟨by cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> decide, fun j => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.lt_one_iff, ↓reduceDIte, Nat.sub_zero]
        cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> decide
      | succ j =>
        simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte]
        cases v.getMsbD (tab ⟨lo, hlo⟩).val <;> simp [Nat.testBit_succ]
    · set half := (len + 1) / 2
      set rest := len + 1 - half
      have hhalf_le : half ≤ 2 ^ d := by
        rw [Nat.pow_succ] at hlen
        omega
      have hrest_le : rest ≤ 2 ^ d := by
        rw [Nat.pow_succ] at hlen
        omega
      have ⟨hAlt, hAbit⟩ := applyBitTableBVTree_spec tab v d lo half (by omega) hhalf_le
      have ⟨hBlt, hBbit⟩ :=
        applyBitTableBVTree_spec tab v d (lo + half) rest (by omega) hrest_le
      simp only [applyBitTableBVTree, h1, ↓reduceIte]
      refine ⟨?_, fun j => ?_⟩
      · have hpow : 2 ^ (len + 1) = 2 ^ half * 2 ^ rest := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [hpow]
        have hlt1 :
            applyBitTableBVTree tab v d lo half (by omega) * 2 ^ rest +
              applyBitTableBVTree tab v d (lo + half) rest (by omega) <
              applyBitTableBVTree tab v d lo half (by omega) * 2 ^ rest + 2 ^ rest :=
          Nat.add_lt_add_left hBlt _
        have hmul :
            applyBitTableBVTree tab v d lo half (by omega) * 2 ^ rest + 2 ^ rest ≤
              2 ^ half * 2 ^ rest := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hAlt
        exact Nat.lt_of_lt_of_le hlt1 hmul
      · rw [testBit_mul_two_pow_add _ _ rest j hBlt]
        by_cases hjr : j < rest
        · have hjlen : j < len + 1 := by omega
          have hidx : (⟨lo + half + (rest - 1 - j), by omega⟩ : Fin m) =
              ⟨lo + (len + 1 - 1 - j), by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [hjr, hjlen, ↓reduceDIte, ↓reduceIte, hBbit, hidx]
        · simp only [hjr, ↓reduceIte]
          change (applyBitTableBVTree tab v d lo half (by omega)).testBit (j - rest) = _
          rw [hAbit (j - rest)]
          by_cases hjlen : j < len + 1
          · have hsub : j - rest < half := by omega
            have hidx : (⟨lo + (half - 1 - (j - rest)), by omega⟩ : Fin m) =
                ⟨lo + (len + 1 - 1 - j), by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [hsub, hjlen, ↓reduceDIte, hidx]
          · have hsub : ¬ j - rest < half := by omega
            simp only [hsub, hjlen, ↓reduceDIte]

private theorem le_two_pow_log2_succ (m : ℕ) : m ≤ 2 ^ (Nat.log2 m + 1) := by
  by_cases hm : m = 0
  · subst hm; decide
  · exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m |>.trans_eq (by
      rw [Nat.log2_eq_log_two]))

/-- Fast `BitVec` counterpart of `applyBitTable`, evaluating `tab` on a big-endian `BitVec n`
via a balanced binary tree (`O(log m)` kernel `whnf` depth). -/
@[expose] def applyBitTableBV {m n : ℕ} (tab : Fin m → Fin n) (v : BitVec n) : BitVec m :=
  BitVec.ofNat m (applyBitTableBVTree tab v (Nat.log2 m + 1) 0 m (by omega))

/-- `bitStringOfBE` intertwines `applyBitTableBV` with `applyBitTable`. -/
theorem bitStringOfBE_applyBitTableBV {m n : ℕ} (tab : Fin m → Fin n) (v : BitVec n) :
    bitStringOfBE (applyBitTableBV tab v) = applyBitTable tab (bitStringOfBE v) := by
  funext i
  have hlt : m - 1 - i.val < m := by omega
  have hi' : (⟨0 + (m - 1 - (m - 1 - i.val)), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  have hspec := (applyBitTableBVTree_spec tab v (Nat.log2 m + 1) 0 m (by omega)
    (le_two_pow_log2_succ m)).2 (m - 1 - i.val)
  simp only [bitStringOfBE_apply, applyBitTableBV, applyBitTable_apply, BitVec.getMsbD,
    i.isLt, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hlt, hspec, ↓reduceDIte, hi']

/-! ### Helper for 1-indexed FIPS 46-3 bit tables -/

/-- Look up a 1-indexed entry in a concrete `Array Nat` and convert it to a 0-indexed `Fin n`. -/
@[expose] def tableIdxNZ {m n : ℕ} [NeZero n] (arr : Array ℕ) (i : Fin m) : Fin n :=
  let v := arr.getD i.val 1 - 1
  if h : v < n then ⟨v, h⟩ else ⟨0, NeZero.pos n⟩

/-! ### Initial Permutation `IP` and Final Permutation `IP⁻¹` (Tables I–II) -/

/-- Raw 1-indexed entries of DES Initial Permutation `IP` (Table I, `main.tex:633–648`). -/
@[expose] def ipRaw : Array ℕ :=
  #[58, 50, 42, 34, 26, 18, 10, 2,
    60, 52, 44, 36, 28, 20, 12, 4,
    62, 54, 46, 38, 30, 22, 14, 6,
    64, 56, 48, 40, 32, 24, 16, 8,
    57, 49, 41, 33, 25, 17, 9,  1,
    59, 51, 43, 35, 27, 19, 11, 3,
    61, 53, 45, 37, 29, 21, 13, 5,
    63, 55, 47, 39, 31, 23, 15, 7]

/-- Raw 1-indexed entries of standard FIPS 46-3 DES Final Permutation `IP⁻¹` (Table II with
entry `(6, 3)` repaired from `53` to `43`; see `TableNotes.lean`). -/
@[expose] def fpRaw : Array ℕ :=
  #[40, 8, 48, 16, 56, 24, 64, 32,
    39, 7, 47, 15, 55, 23, 63, 31,
    38, 6, 46, 14, 54, 22, 62, 30,
    37, 5, 45, 13, 53, 21, 61, 29,
    36, 4, 44, 12, 52, 20, 60, 28,
    35, 3, 43, 11, 51, 19, 59, 27,
    34, 2, 42, 10, 50, 18, 58, 26,
    33, 1, 41, 9,  49, 17, 57, 25]

/-- 0-indexed DES Initial Permutation index map `Fin 64 → Fin 64` (Table I, `main.tex:633–648`). -/
@[expose] def ipTable : Fin 64 → Fin 64 := tableIdxNZ ipRaw

/-- 0-indexed DES Final Permutation index map `Fin 64 → Fin 64` (standard FIPS 46-3 `IP⁻¹`). -/
@[expose] def fpTable : Fin 64 → Fin 64 := tableIdxNZ fpRaw

/-- `fpTable` is a left inverse of `ipTable` on `Fin 64`. -/
theorem fpTable_ipTable (i : Fin 64) : fpTable (ipTable i) = i := by
  revert i; decide

/-- `ipTable` is a left inverse of `fpTable` on `Fin 64`. -/
theorem ipTable_fpTable (i : Fin 64) : ipTable (fpTable i) = i := by
  revert i; decide

/-- Bundled index permutation `IP : Equiv.Perm (Fin 64)` with inverse `IP⁻¹ = fpTable`. -/
def ipPerm : Equiv.Perm (Fin 64) where
  toFun := ipTable
  invFun := fpTable
  left_inv := fpTable_ipTable
  right_inv := ipTable_fpTable

/-- Forward map of `ipPerm` is `ipTable`. -/
@[simp] theorem ipPerm_apply (i : Fin 64) : ipPerm i = ipTable i := by rfl

/-- Inverse map of `ipPerm` is `fpTable`. -/
@[simp] theorem ipPerm_symm_apply (i : Fin 64) : ipPerm.symm i = fpTable i := by rfl

/-- DES Initial Permutation `IP : Equiv.Perm (BitString 64)` (§3.1, Table I,
`main.tex:622–648`). -/
def desInitialPerm : Equiv.Perm (BitString 64) :=
  bitPermEquiv ipPerm

/-- DES Final Permutation `IP⁻¹ : Equiv.Perm (BitString 64)` (§3.1, `main.tex:622–666`). -/
def desFinalPerm : Equiv.Perm (BitString 64) :=
  desInitialPerm.symm

/-- Output bit `i` of `desInitialPerm x` is `x (ipTable i)`. -/
@[simp] theorem desInitialPerm_apply (x : BitString 64) (i : Fin 64) :
    desInitialPerm x i = x (ipTable i) := by
  rfl

/-- Output bit `i` of `desFinalPerm x` is `x (fpTable i)`. -/
@[simp] theorem desFinalPerm_apply (x : BitString 64) (i : Fin 64) :
    desFinalPerm x i = x (fpTable i) := by
  rfl

/-- The inverse of `desInitialPerm` is `desFinalPerm`. -/
@[simp] theorem desInitialPerm_symm_eq : desInitialPerm.symm = desFinalPerm := by
  rfl

/-- `desInitialPerm` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem desInitialPerm_compl (x : BitString 64) :
    desInitialPerm xᶜ = (desInitialPerm x)ᶜ := by
  rfl

/-- `desFinalPerm` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem desFinalPerm_compl (x : BitString 64) :
    desFinalPerm xᶜ = (desFinalPerm x)ᶜ := by
  rfl

/-- `IP` and `IP⁻¹` are mutual inverses: `IP⁻¹(IP(x)) = x` (§3.1, `main.tex:623–624`). -/
@[simp] theorem desFinalPerm_desInitialPerm (x : BitString 64) :
    desFinalPerm (desInitialPerm x) = x :=
  desInitialPerm.symm_apply_apply x

/-- `IP` and `IP⁻¹` are mutual inverses: `IP(IP⁻¹(x)) = x` (§3.1, `main.tex:623–624`). -/
@[simp] theorem desInitialPerm_desFinalPerm (x : BitString 64) :
    desInitialPerm (desFinalPerm x) = x :=
  desInitialPerm.apply_symm_apply x

/-- Exact bit-58 / bit-1 correspondence cited in §3.1 (`main.tex:623–624`): in `IP`, the 58th bit
(0-index `57`) of the input becomes the 1st bit (0-index `0`) of the output; in `IP⁻¹`, the 1st
bit of the input becomes the 58th bit of the output; composing `IP` and `IP⁻¹` leaves bit 58
unchanged. -/
theorem desInitialPerm_bit1_and_bit58 (x : BitString 64) :
    desInitialPerm x ⟨0, by omega⟩ = x ⟨57, by omega⟩ ∧
    desFinalPerm x ⟨57, by omega⟩ = x ⟨0, by omega⟩ ∧
    desFinalPerm (desInitialPerm x) ⟨57, by omega⟩ = x ⟨57, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · change x (ipTable ⟨0, by omega⟩) = x ⟨57, by omega⟩
    have h : ipTable ⟨0, by omega⟩ = ⟨57, by omega⟩ := by decide
    rw [h]
  · change x (fpTable ⟨57, by omega⟩) = x ⟨0, by omega⟩
    have h : fpTable ⟨57, by omega⟩ = ⟨0, by omega⟩ := by decide
    rw [h]
  · rw [desFinalPerm_desInitialPerm]

/-! ### Expansion D-Box `E` (§4.2, `main.tex:687–704`) -/

/-- Raw 1-indexed 48-entry FIPS 46-3 DES Expansion D-box `E` (matching §4.2 prose rule
`main.tex:688` and columns 1–6 of Table III `main.tex:690–704`). -/
@[expose] def expandRaw : Array ℕ :=
  #[32, 1,  2,  3,  4,  5,
    4,  5,  6,  7,  8,  9,
    8,  9,  10, 11, 12, 13,
    12, 13, 14, 15, 16, 17,
    16, 17, 18, 19, 20, 21,
    20, 21, 22, 23, 24, 25,
    24, 25, 26, 27, 28, 29,
    28, 29, 30, 31, 32, 1]

/-- 0-indexed DES Expansion D-box index map `Fin 48 → Fin 32`. -/
@[expose] def expandTable : Fin 48 → Fin 32 := tableIdxNZ expandRaw

/-- Closed-form prose expansion rule of §4.2 (`main.tex:688`): dividing 32 bits into eight 4-bit
sections and expanding each section `s ∈ {0,…,7}` to 6 bits `j ∈ {0,…,5}` maps `(s, j)` to bit
`(4 * s + j + 31) % 32`, copying bits `0..3` of section `s` to positions `1..4`, bit `3` of the
preceding cyclic section to position `0`, and bit `0` of the following cyclic section to
position `5`. -/
def expandProseRule (i : Fin 48) : Fin 32 :=
  let s := i.val / 6
  let j := i.val % 6
  ⟨(4 * s + j + 31) % 32, Nat.mod_lt _ (by omega)⟩

/-- `expandTable` agrees identically with the closed-form prose expansion rule of §4.2
(`main.tex:688`). -/
theorem expandTable_eq_proseRule (i : Fin 48) : expandTable i = expandProseRule i := by
  revert i; decide

/-- `expandTable` is surjective onto `Fin 32` (every bit of the 32-bit half `R` enters the
expanded 48-bit word at least once). -/
theorem expandTable_surjective : Function.Surjective expandTable := by
  intro y
  refine ⟨⟨6 * (y.val / 4) + (y.val % 4) + 1, by omega⟩, ?_⟩
  rw [expandTable_eq_proseRule]
  apply Fin.ext
  change (4 * ((6 * (y.val / 4) + y.val % 4 + 1) / 6) +
    (6 * (y.val / 4) + y.val % 4 + 1) % 6 + 31) % 32 = y.val
  omega

/-! ### Straight P-Box Permutation `P` (§4.5, Table IV `main.tex:726–742`) -/

/-- Raw 1-indexed 32-entry FIPS 46-3 DES Straight Permutation `P` (rows 1–4 of Table IV,
`main.tex:733–736`). -/
@[expose] def pBoxRaw : Array ℕ :=
  #[16, 7,  20, 21, 29, 12, 28, 17,
    1,  15, 23, 26, 5,  18, 31, 10,
    2,  8,  24, 14, 32, 27, 3,  9,
    19, 13, 30, 6,  22, 11, 4,  25]

/-- Raw 1-indexed inverse of `P` on `1..32`. -/
@[expose] def pBoxInvRaw : Array ℕ :=
  #[9,  17, 23, 31, 13, 28, 2,  18,
    24, 16, 30, 6,  26, 20, 10, 1,
    8,  14, 25, 3,  4,  29, 11, 19,
    32, 12, 22, 7,  5,  27, 15, 21]

/-- 0-indexed DES P-box index map `Fin 32 → Fin 32`. -/
@[expose] def pBoxTable : Fin 32 → Fin 32 := tableIdxNZ pBoxRaw

/-- 0-indexed inverse of `pBoxTable`. -/
@[expose] def pBoxInvTable : Fin 32 → Fin 32 := tableIdxNZ pBoxInvRaw

/-- `pBoxInvTable` is a left inverse of `pBoxTable`. -/
theorem pBoxInvTable_pBoxTable (i : Fin 32) : pBoxInvTable (pBoxTable i) = i := by
  revert i; decide

/-- `pBoxTable` is a left inverse of `pBoxInvTable`. -/
theorem pBoxTable_pBoxInvTable (i : Fin 32) : pBoxTable (pBoxInvTable i) = i := by
  revert i; decide

/-- Bundled P-box index permutation `Equiv.Perm (Fin 32)`. -/
def pBoxPerm : Equiv.Perm (Fin 32) where
  toFun := pBoxTable
  invFun := pBoxInvTable
  left_inv := pBoxInvTable_pBoxTable
  right_inv := pBoxTable_pBoxInvTable

/-- Forward map of `pBoxPerm` is `pBoxTable`. -/
@[simp] theorem pBoxPerm_apply (i : Fin 32) : pBoxPerm i = pBoxTable i := by rfl

/-- DES Straight P-box permutation `Equiv.Perm (BitString 32)` (§4.5, `main.tex:726–742`). -/
def desPBox : Equiv.Perm (BitString 32) :=
  bitPermEquiv pBoxPerm

/-- Output bit `i` of `desPBox x` is `x (pBoxTable i)`. -/
@[simp] theorem desPBox_apply (x : BitString 32) (i : Fin 32) :
    desPBox x i = x (pBoxTable i) := by
  rfl

/-- `desPBox` commutes with bitwise complement `ᶜ`. -/
@[simp] theorem desPBox_compl (x : BitString 32) : desPBox xᶜ = (desPBox x)ᶜ := by
  rfl

/-! ### The Eight DES S-Boxes `S₁, …, S₈` (§4.4, `main.tex:717–725`, §6 `main.tex:944–956`) -/

/-- Raw 4×16 lookup tables (flattened row-major, 64 entries each) for the eight standard
FIPS 46-3 DES S-boxes `S₁, …, S₈`. -/
@[expose] def sBoxRaw : Array (Array ℕ) := #[
  -- S1
  #[14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7,
    0, 15, 7, 4, 14, 2, 13, 1, 10, 6, 12, 11, 9, 5, 3, 8,
    4, 1, 14, 8, 13, 6, 2, 11, 15, 12, 9, 7, 3, 10, 5, 0,
    15, 12, 8, 2, 4, 9, 1, 7, 5, 11, 3, 14, 10, 0, 6, 13],
  -- S2
  #[15, 1, 8, 14, 6, 11, 3, 4, 9, 7, 2, 13, 12, 0, 5, 10,
    3, 13, 4, 7, 15, 2, 8, 14, 12, 0, 1, 10, 6, 9, 11, 5,
    0, 14, 7, 11, 10, 4, 13, 1, 5, 8, 12, 6, 9, 3, 2, 15,
    13, 8, 10, 1, 3, 15, 4, 2, 11, 6, 7, 12, 0, 5, 14, 9],
  -- S3
  #[10, 0, 9, 14, 6, 3, 15, 5, 1, 13, 12, 7, 11, 4, 2, 8,
    13, 7, 0, 9, 3, 4, 6, 10, 2, 8, 5, 14, 12, 11, 15, 1,
    13, 6, 4, 9, 8, 15, 3, 0, 11, 1, 2, 12, 5, 10, 14, 7,
    1, 10, 13, 0, 6, 9, 8, 7, 4, 15, 14, 3, 11, 5, 2, 12],
  -- S4
  #[7, 13, 14, 3, 0, 6, 9, 10, 1, 2, 8, 5, 11, 12, 4, 15,
    13, 8, 11, 5, 6, 15, 0, 3, 4, 7, 2, 12, 1, 10, 14, 9,
    10, 6, 9, 0, 12, 11, 7, 13, 15, 1, 3, 14, 5, 2, 8, 4,
    3, 15, 0, 6, 10, 1, 13, 8, 9, 4, 5, 11, 12, 7, 2, 14],
  -- S5
  #[2, 12, 4, 1, 7, 10, 11, 6, 8, 5, 3, 15, 13, 0, 14, 9,
    14, 11, 2, 12, 4, 7, 13, 1, 5, 0, 15, 10, 3, 9, 8, 6,
    4, 2, 1, 11, 10, 13, 7, 8, 15, 9, 12, 5, 6, 3, 0, 14,
    11, 8, 12, 7, 1, 14, 2, 13, 6, 15, 0, 9, 10, 4, 5, 3],
  -- S6
  #[12, 1, 10, 15, 9, 2, 6, 8, 0, 13, 3, 4, 14, 7, 5, 11,
    10, 15, 4, 2, 7, 12, 9, 5, 6, 1, 13, 14, 0, 11, 3, 8,
    9, 14, 15, 5, 2, 8, 12, 3, 7, 0, 4, 10, 1, 13, 11, 6,
    4, 3, 2, 12, 9, 5, 15, 10, 11, 14, 1, 7, 6, 0, 8, 13],
  -- S7
  #[4, 11, 2, 14, 15, 0, 8, 13, 3, 12, 9, 7, 5, 10, 6, 1,
    13, 0, 11, 7, 4, 9, 1, 10, 14, 3, 5, 12, 2, 15, 8, 6,
    1, 4, 11, 13, 12, 3, 7, 14, 10, 15, 6, 8, 0, 5, 9, 2,
    6, 11, 13, 8, 1, 4, 10, 7, 9, 5, 0, 15, 14, 2, 3, 12],
  -- S8
  #[13, 2, 8, 4, 6, 15, 11, 1, 10, 9, 3, 14, 5, 0, 12, 7,
    1, 15, 13, 8, 10, 3, 7, 4, 12, 5, 6, 11, 0, 14, 9, 2,
    7, 11, 4, 1, 9, 12, 14, 2, 0, 6, 10, 13, 15, 3, 5, 8,
    2, 1, 14, 7, 4, 10, 8, 13, 15, 12, 9, 0, 3, 5, 6, 11]
]

/-- Look up the 4-bit value (in `Fin 16`) of S-box `b : Fin 8` at row `row : Fin 4` and column
`col : Fin 16`. -/
@[expose] def sBoxLookup (b : Fin 8) (row : Fin 4) (col : Fin 16) : Fin 16 :=
  let v := (sBoxRaw.getD b.val #[]).getD (16 * row.val + col.val) 0
  if h : v < 16 then ⟨v, h⟩ else ⟨0, by omega⟩

private theorem sBoxRow_surjective (b : Fin 8) (row : Fin 4) :
    Function.Surjective (sBoxLookup b row) := by
  have hall : ∀ (b : Fin 8) (r : Fin 4) (y : Fin 16), ∃ c : Fin 16, sBoxLookup b r c = y := by
    intro b r
    fin_cases b <;> fin_cases r <;> decide
  exact hall b row

/-- Every row of every DES S-box `S₁, …, S₈` is a permutation (bijection) of `Fin 16`, a core
FIPS 46-3 design criterion ensuring uniform output balance. -/
theorem sBoxRow_bijective (b : Fin 8) (row : Fin 4) :
    Function.Bijective (sBoxLookup b row) :=
  ⟨Finite.injective_iff_surjective.mpr (sBoxRow_surjective b row), sBoxRow_surjective b row⟩

/-! ### Key-Schedule Permutations `PC-1`, `PC-2`, and Shift Schedule (§6) -/

/-- Raw 1-indexed 56-entry FIPS 46-3 Permuted Choice 1 (`PC-1`, cols 1–7 of Table V,
`main.tex:760–774`). -/
@[expose] def pc1Raw : Array ℕ :=
  #[57, 49, 41, 33, 25, 17, 9,
    1,  58, 50, 42, 34, 26, 18,
    10, 2,  59, 51, 43, 35, 27,
    19, 11, 3,  60, 52, 44, 36,
    63, 55, 47, 39, 31, 23, 15,
    7,  62, 54, 46, 38, 30, 22,
    14, 6,  61, 53, 45, 37, 29,
    21, 13, 5,  28, 20, 12, 4]

/-- 0-indexed DES `PC-1` index map `Fin 56 → Fin 64`. -/
@[expose] def pc1Table : Fin 56 → Fin 64 := tableIdxNZ pc1Raw

/-- Explicit partial left inverse of `pc1Table` (mapping each 0-indexed key bit `j : Fin 64` to
its unique position in `Fin 56`, or `none` for the 8 dropped parity bits). -/
private def pc1LeftInv (j : Fin 64) : Option (Fin 56) :=
  (List.finRange 56).find? fun i => pc1Table i == j

private theorem pc1LeftInv_pc1Table (i : Fin 56) : pc1LeftInv (pc1Table i) = some i := by
  revert i; decide

/-- `PC-1` selects 56 distinct bit positions from the 64-bit key (§6, `main.tex:758`). -/
theorem pc1Table_injective : Function.Injective pc1Table := by
  intro i₁ i₂ h
  have h1 := pc1LeftInv_pc1Table i₁
  have h2 := pc1LeftInv_pc1Table i₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- `PC-1` eliminates all eight parity bits (1-indexed bits `8, 16, 24, 32, 40, 48, 56, 64`, i.e.,
0-indexed positions `j` with `j % 8 = 7`; §5 `main.tex:753`). -/
theorem pc1Table_omits_parityBits (i : Fin 56) : (pc1Table i).val % 8 ≠ 7 := by
  revert i; decide

private theorem pc1Table_pc1LeftInv_of_nonParity (j : Fin 64) (hj : j.val % 8 ≠ 7) :
    pc1Table ((pc1LeftInv j).getD ⟨0, by omega⟩) = j := by
  revert j hj; decide

/-- Every non-parity key bit (`j.val % 8 ≠ 7`) appears in the range of `PC-1`. -/
theorem pc1Table_range_eq_nonParity (j : Fin 64) :
    (∃ i : Fin 56, pc1Table i = j) ↔ j.val % 8 ≠ 7 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact pc1Table_omits_parityBits i
  · intro hj
    exact ⟨(pc1LeftInv j).getD ⟨0, by omega⟩, pc1Table_pc1LeftInv_of_nonParity j hj⟩

/-- Raw 1-indexed 48-entry FIPS 46-3 Permuted Choice 2 (`PC-2`, cols 1–6 of Table VI,
`main.tex:861–875`). -/
@[expose] def pc2Raw : Array ℕ :=
  #[14, 17, 11, 24, 1,  5,
    3,  28, 15, 6,  21, 10,
    23, 19, 12, 4,  26, 8,
    16, 7,  27, 20, 13, 2,
    41, 52, 31, 37, 47, 55,
    30, 40, 51, 45, 33, 48,
    44, 49, 39, 56, 34, 53,
    46, 42, 50, 36, 29, 32]

/-- 0-indexed DES `PC-2` index map `Fin 48 → Fin 56`. -/
@[expose] def pc2Table : Fin 48 → Fin 56 := tableIdxNZ pc2Raw

private def pc2LeftInv (j : Fin 56) : Option (Fin 48) :=
  (List.finRange 48).find? fun i => pc2Table i == j

private theorem pc2LeftInv_pc2Table (i : Fin 48) : pc2LeftInv (pc2Table i) = some i := by
  revert i; decide

/-- `PC-2` selects 48 distinct bit positions from the 56-bit key state `(C_r, D_r)`. -/
theorem pc2Table_injective : Function.Injective pc2Table := by
  intro i₁ i₂ h
  have h1 := pc2LeftInv_pc2Table i₁
  have h2 := pc2LeftInv_pc2Table i₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Standard FIPS 46-3 circular left-shift counts for rounds `1..16` (0-indexed `0..15`):
rounds `1, 2, 9, 16` shift by `1` bit, and all other rounds shift by `2` bits. -/
@[expose] def shiftSchedule (r : Fin 16) : ℕ :=
  match r.val with
  | 0 | 1 | 8 | 15 => 1
  | _ => 2

/-- Cumulative left-shift count after the first `r` rounds (`0 ≤ r ≤ 16`). -/
@[expose] def cumShift : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    if h : r < 16 then cumShift r + shiftSchedule ⟨r, h⟩ else cumShift r

/-- Cumulative shift after `0` rounds is `0`. -/
@[simp] theorem cumShift_zero : cumShift 0 = 0 := by rfl

/-- One-step recurrence for `cumShift`. -/
theorem cumShift_succ (r : ℕ) :
    cumShift (r + 1) =
      if h : r < 16 then cumShift r + shiftSchedule ⟨r, h⟩ else cumShift r := by
  rfl

/-- The 16 DES key-schedule shifts sum to exactly `28` (one full 28-bit half-key cycle). -/
theorem sum_shiftSchedule : (∑ r : Fin 16, shiftSchedule r) = 28 := by
  decide

/-- Cumulative shift after all 16 rounds equals `28`. -/
theorem cumShift_sixteen : cumShift 16 = 28 := by
  decide

end Papers.arxiv_2301_05530
