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
public import «Papers».arxiv_2305_07274.TenengoltsVT
public import «Papers».arxiv_2305_07274.BinaryCoding
public import «Papers».arxiv_2305_07274.BlockEncoder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systematic Single-Indel Encoder ${\rm ENC}^\vH$ and Instantiated Block Encoder ${\rm ENC}^\vA$

This module formalizes the linear-time systematic single-indel correcting encoder ${\rm ENC}^\vH$
(Algorithm `\ref{alg:encoder}`), its single-indel decoder ${\rm DEC}^\vH$ (Algorithm
`\ref{alg:decoder}`), the systematic single-indel theorem in Section 3.1 (lines 538–541), and the
concrete instantiation of the block synthesis-constrained encoder ${\rm ENC}^\vA$ with
${\rm ENC}^\vH$ (Theorem `\ref{thm:generalencoder}`) from Chrisnata, Kiah, and Pham
(`arXiv:2305.07274v1`) under standard Lean axioms:
1. Systematic encoder `encH` mapping `x : Fin m → Fin 4` (`1 ≤ m`, `m < 4 ^ r`) to a quaternary
   word of length `n = m + r + 3` consisting of the systematic prefix `x`, two marker symbols
   `x_{m-1} + 2 mod 4`, the symbol sum `∑ x_i mod 4`, and the `r`-digit base-4 representation of
   `binVTSyndrome (auxBinSeq x) % m`.
2. Single-indel decoder `decH` and correctness theorem `decH_correct` proving `decH y = x` for every
   `y ∈ indelBall (encH m r hm x)`, yielding `encH_isSystematicSingleIndelEncoder`, the synthesis
   time bound `synthesisTime (encH m r hm x) ≤ synthesisTime x + 4 * (r + 3)`, the redundancy
   formula `codeRedundancy (m + r + 3) (4 ^ m) = 2 * (r + 3)` bits (at most `⌈log_2 n⌉ + 7` bits
   in general, and `⌈log_2 n⌉ + 6` bits when `⌈log_2 n⌉` is even), and the existence of a
   systematic binary-to-quaternary single-indel encoder of redundancy at most `log_2 n + 12`
   (Theorem 2, third sentence).
3. Concrete block encoder `encABlock` and decoder `decABlock` specializing `encA` / `decA` to
   `encH (ℓ * k) r` / `decH (ℓ * k) r`, establishing
   `encABlock_isSingleIndelSynthEncoder`, `encABlock_isIndelSynthesisCode`,
   `encABlock_redundancy_le`, `encABlock_of_params`, and `encABlock_of_output_length`
   (Theorem `\ref{thm:generalencoder}`).

## Main declarations

* `encH`, `encH_castAdd`, `encH_pos_m`, `encH_pos_m_add_one`, `encH_pos_m_add_two`,
  `encH_pos_tail`: systematic single-indel correcting encoder ${\rm ENC}^\vH$ and coordinate
  equations.
* `decH`, `decH_correct`, `encH_isSystematicSingleIndelEncoder`, `encH_isSingleIndelCorrecting`,
  `synthesisTime_encH_le`, `encH_redundancy`, `encH_range_redundancy`, `encH_redundancy_le_clog`,
  `encH_redundancy_odd_clog`, `clog_four_add_four_le`, `sub_clog_four_sub_three_lt_pow`,
  `encH_isSystematicSingleIndelEncoder_of_length`,
  `exists_tenengolts_systematic_binary_encoder`: decoder ${\rm DEC}^\vH$, correctness,
  systematic encoder theorem, synthesis-time bound, redundancy formulas, and Tenengolts'
  systematic binary-to-quaternary encoder existence.
* `encABlock`, `decABlock`, `decABlock_encABlock`, `synthesisTime_encABlock_le`,
  `encABlock_isSingleIndelSynthEncoder`, `encABlock_isIndelSynthesisCode`,
  `encABlock_redundancy`, `encABlock_redundancy_le`, `encABlock_of_params`,
  `encABlock_of_output_length`, `encH_and_encABlock_witness`: instantiation of ${\rm ENC}^\vA$ with
  ${\rm ENC}^\vH$ (Theorem `\ref{thm:generalencoder}`) and concrete non-degenerate joint witness.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (Section 2 & Section 3.1):
  * Theorem 2 (lines 399–401, third sentence): `exists_tenengolts_systematic_binary_encoder`.
  * Algorithm `\ref{alg:encoder}` (lines 523–534): `encH`, `encH_castAdd`, `encH_pos_m`,
    `encH_pos_m_add_one`, `encH_pos_m_add_two`, `encH_pos_tail`.
  * Theorem (lines 538–541) & Algorithm `\ref{alg:decoder}` (lines 544–556): `decH`,
    `decH_correct`, `encH_isSystematicSingleIndelEncoder`,
    `encH_isSystematicSingleIndelEncoder_of_length`, `encH_isSingleIndelCorrecting`,
    `synthesisTime_encH_le`, `encH_redundancy`, `encH_range_redundancy`,
    `encH_redundancy_le_clog`, `encH_redundancy_odd_clog`.
  * Theorem `\ref{thm:generalencoder}` (lines 669–675): `encABlock`, `decABlock`,
    `decABlock_encABlock`, `synthesisTime_encABlock_le`, `encABlock_isSingleIndelSynthEncoder`,
    `encABlock_isIndelSynthesisCode`, `encABlock_redundancy`, `encABlock_redundancy_le`,
    `encABlock_of_params`, `encABlock_of_output_length`, `encH_and_encABlock_witness`.

## Formalization notes

Three minor discrepancies in the source text/algorithms are documented and resolved here:
1. Algorithm `\ref{alg:encoder}` line 531 writes ${\rm VT}(\tilde{\bx}) \bmod n$ instead of
   ${\rm VT}(\tilde{\bx}) \bmod m$; because ${\rm DEC}_{a,b}$ decodes in $\mathrm{VT}_m(a,b)$
   (modulo $m$), reducing modulo $n$ only determines the residue modulo $m$ when $m \mid n$.
2. Algorithm `\ref{alg:decoder}` lines 551–552 swap the parameter names $a$ and $b$, assigning the
   single symbol $c_{m+4}$ (or $c_{m+2}$) to $a$ and the $r$-digit base-4 VT syndrome to $b$,
   whereas $\mathrm{VT}_m(a,b)$ uses $a \in \mathbb{Z}_m$ for the VT syndrome and
   $b \in \mathbb{Z}_4$ for the symbol sum.
3. Lines 521 and 539 state the bit redundancy of ${\rm ENC}^\vH$ for
   $m = n - \lceil \log_4 n \rceil - 3$ as $\lceil \log_2 n \rceil + 6$ bits; because
   $2 \lceil \log_4 n \rceil = \lceil \log_2 n \rceil + 1$ whenever $\lceil \log_2 n \rceil$ is
   odd, the exact bit redundancy $2(\lceil \log_4 n \rceil + 3)$ equals $\lceil \log_2 n \rceil + 6$
   when $\lceil \log_2 n \rceil$ is even (`encH_redundancy_le_clog`) and
   $\lceil \log_2 n \rceil + 7$ when $\lceil \log_2 n \rceil$ is odd (`encH_redundancy_odd_clog`,
   e.g. $12$ bits at $n = 32$).
-/

@[expose] public section

namespace Papers.arxiv_2305_07274

/-! ### Systematic single-indel correcting encoder ${\rm ENC}^\vH$ -/

/-- Algorithm `\ref{alg:encoder}`: systematic single-indel correcting encoder ${\rm ENC}^\vH$
mapping `x : Fin m → Fin 4` (`1 ≤ m`) to a quaternary word of length `m + r + 3`:
- positions `0 .. m - 1`: systematic message `x`,
- positions `m` and `m + 1`: duplicate marker `x_{m-1} + 2 mod 4`,
- position `m + 2`: symbol sum `∑ i, x_i mod 4`,
- positions `m + 3 .. m + r + 2`: `r`-digit big-endian base-4 representation of
  `binVTSyndrome (auxBinSeq x) % m`. -/
def encH (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) : Fin (m + r + 3) → Fin 4 :=
  fun i ↦
    if h1 : i.val < m then
      x ⟨i.val, h1⟩
    else if h2 : i.val ≤ m + 1 then
      shiftMod4 ((symVal (x ⟨m - 1, by omega⟩) : ℤ) + 2)
    else if h3 : i.val = m + 2 then
      shiftMod4 (∑ j : Fin m, (symVal (x j) : ℤ))
    else
      natToQuatDigits r (binVTSyndrome (auxBinSeq x) % m) ⟨i.val - (m + 3), by omega⟩

theorem encH_def (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    encH m r hm x = fun i ↦
      if h1 : i.val < m then
        x ⟨i.val, h1⟩
      else if h2 : i.val ≤ m + 1 then
        shiftMod4 ((symVal (x ⟨m - 1, by omega⟩) : ℤ) + 2)
      else if h3 : i.val = m + 2 then
        shiftMod4 (∑ j : Fin m, (symVal (x j) : ℤ))
      else
        natToQuatDigits r (binVTSyndrome (auxBinSeq x) % m) ⟨i.val - (m + 3), by omega⟩ :=
  rfl

@[simp]
theorem encH_castAdd (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) (i : Fin m) :
    encH m r hm x (Fin.castAdd (r + 3) i) = x i := by
  have hi : (Fin.castAdd (r + 3) i).val < m := i.isLt
  dsimp only [encH]
  split_ifs <;> rfl

@[simp]
theorem encH_pos_m (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    encH m r hm x ⟨m, by omega⟩ = shiftMod4 ((symVal (x ⟨m - 1, by omega⟩) : ℤ) + 2) := by
  dsimp only [encH]
  split_ifs <;> first | rfl | omega

@[simp]
theorem encH_pos_m_add_one (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    encH m r hm x ⟨m + 1, by omega⟩ = shiftMod4 ((symVal (x ⟨m - 1, by omega⟩) : ℤ) + 2) := by
  dsimp only [encH]
  split_ifs <;> first | rfl | omega

@[simp]
theorem encH_pos_m_add_two (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    encH m r hm x ⟨m + 2, by omega⟩ = shiftMod4 (∑ j : Fin m, (symVal (x j) : ℤ)) := by
  dsimp only [encH]
  split_ifs <;> first | rfl | omega

@[simp]
theorem encH_pos_tail (m r : ℕ) (hm : 1 ≤ m) (x : Fin m → Fin 4) (j : Fin r) :
    encH m r hm x ⟨m + 3 + j.val, by omega⟩ =
      natToQuatDigits r (binVTSyndrome (auxBinSeq x) % m) j := by
  dsimp only [encH]
  split_ifs <;> try omega
  congr 1
  ext
  dsimp only
  omega

/-! ### Systematic single-indel decoder ${\rm DEC}^\vH$ -/

/-- Algorithm `\ref{alg:decoder}`: single-indel decoder ${\rm DEC}^\vH$ for ${\rm ENC}^\vH$ on
received words `y : List (Fin 4)` of length `m + r + 3` (no error), `m + r + 4` (one insertion),
or `m + r + 2` (one deletion). -/
noncomputable def decH (m r : ℕ) (hm : 1 ≤ m) (y : List (Fin 4)) : Fin m → Fin 4 :=
  if h0 : y.length = m + r + 3 then
    fun i : Fin m ↦ y[i.val]'(by omega)
  else if h1 : y.length = m + r + 4 then
    if y[m]'(by omega) = y[m + 1]'(by omega) then
      fun i : Fin m ↦ y[i.val]'(by omega)
    else
      let b : ZMod 4 := (symVal (y[m + 3]'(by omega)) : ZMod 4)
      let a : ZMod m :=
        (quatDigitsToNat (fun j : Fin r ↦ y[m + 4 + j.val]'(by omega)) : ZMod m)
      tenengoltsDec m a b (y.take (m + 1))
  else if h2 : y.length = m + r + 2 then
    if y[m - 1]'(by omega) = y[m]'(by omega) then
      let b : ZMod 4 := (symVal (y[m + 1]'(by omega)) : ZMod 4)
      let a : ZMod m :=
        (quatDigitsToNat (fun j : Fin r ↦ y[m + 2 + j.val]'(by omega)) : ZMod m)
      tenengoltsDec m a b (y.take (m - 1))
    else
      fun i : Fin m ↦ y[i.val]'(by omega)
  else
    0

theorem decH_def (m r : ℕ) (hm : 1 ≤ m) (y : List (Fin 4)) :
    decH m r hm y =
      if h0 : y.length = m + r + 3 then
        fun i : Fin m ↦ y[i.val]'(by omega)
      else if h1 : y.length = m + r + 4 then
        if y[m]'(by omega) = y[m + 1]'(by omega) then
          fun i : Fin m ↦ y[i.val]'(by omega)
        else
          let b : ZMod 4 := (symVal (y[m + 3]'(by omega)) : ZMod 4)
          let a : ZMod m :=
            (quatDigitsToNat (fun j : Fin r ↦ y[m + 4 + j.val]'(by omega)) : ZMod m)
          tenengoltsDec m a b (y.take (m + 1))
      else if h2 : y.length = m + r + 2 then
        if y[m - 1]'(by omega) = y[m]'(by omega) then
          let b : ZMod 4 := (symVal (y[m + 1]'(by omega)) : ZMod 4)
          let a : ZMod m :=
            (quatDigitsToNat (fun j : Fin r ↦ y[m + 2 + j.val]'(by omega)) : ZMod m)
          tenengoltsDec m a b (y.take (m - 1))
        else
          fun i : Fin m ↦ y[i.val]'(by omega)
      else
        0 :=
  rfl

/-! ### Helper lemmas for single-indel decoding correctness -/

private lemma shiftMod4_add_two_ne (a : Fin 4) : shiftMod4 ((symVal a : ℤ) + 2) ≠ a := by
  fin_cases a <;> decide

private lemma symVal_zmod_shiftMod4_sum {m : ℕ} (x : Fin m → Fin 4) :
    (symVal (shiftMod4 (∑ j : Fin m, (symVal (x j) : ℤ))) : ZMod 4) =
      ∑ j : Fin m, (symVal (x j) : ZMod 4) := by
  have hmod := symVal_shiftMod4_modEq (∑ j : Fin m, (symVal (x j) : ℤ))
  have hz : ((symVal (shiftMod4 (∑ j : Fin m, (symVal (x j) : ℤ))) : ℤ) : ZMod 4) =
      ((∑ j : Fin m, (symVal (x j) : ℤ) : ℤ) : ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hmod
  simpa using hz

private lemma encH_mem_tenengoltsVT {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r) (x : Fin m → Fin 4) :
    x ∈ tenengoltsVT m
      (quatDigitsToNat (fun j : Fin r ↦ encH m r hm x ⟨m + 3 + j.val, by omega⟩) : ZMod m)
      (symVal (encH m r hm x ⟨m + 2, by omega⟩) : ZMod 4) := by
  rw [mem_tenengoltsVT_iff]
  refine ⟨?_, ?_⟩
  · have hdigits : (fun j : Fin r ↦ encH m r hm x ⟨m + 3 + j.val, by omega⟩) =
        natToQuatDigits r (binVTSyndrome (auxBinSeq x) % m) := by
      ext j
      rw [encH_pos_tail]
    have hlt : binVTSyndrome (auxBinSeq x) % m < 4 ^ r :=
      lt_trans (Nat.mod_lt _ (by omega)) hr
    rw [hdigits, quatDigitsToNat_natToQuatDigits hlt, ZMod.natCast_mod]
  · rw [encH_pos_m_add_two, symVal_zmod_shiftMod4_sum]

private lemma singleInsdelStep_exists_insert_or_delete {α : Type*} {u v : List α}
    (h : SingleInsdelStep u v) :
    (∃ (p : ℕ) (_ : p ≤ u.length) (a : α), v = u.take p ++ [a] ++ u.drop p) ∨
      (∃ (p : ℕ) (_ : p < u.length), v = u.take p ++ u.drop (p + 1)) := by
  induction h with
  | delete a u =>
    exact Or.inr ⟨0, by simp, rfl⟩
  | insert a u =>
    exact Or.inl ⟨0, Nat.zero_le _, a, rfl⟩
  | cons b _ ih =>
    rcases ih with ⟨p, hp, a, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨p + 1, by simp [hp], a, rfl⟩
    · exact Or.inr ⟨p + 1, by simp [hp], rfl⟩

private lemma singleInsdelStep_insert {α : Type*} (u : List α) {p : ℕ} (hp : p ≤ u.length) (a : α) :
    SingleInsdelStep u (u.take p ++ [a] ++ u.drop p) := by
  induction p generalizing u with
  | zero =>
    simpa using SingleInsdelStep.insert a u
  | succ p ih =>
    cases u with
    | nil =>
      simp at hp
    | cons b u' =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hp
      simpa using SingleInsdelStep.cons b (ih u' hp)

private lemma singleInsdelStep_delete {α : Type*} (u : List α) {p : ℕ} (hp : p < u.length) :
    SingleInsdelStep u (u.take p ++ u.drop (p + 1)) := by
  induction p generalizing u with
  | zero =>
    cases u with
    | nil => simp at hp
    | cons b u' => simpa using SingleInsdelStep.delete b u'
  | succ p ih =>
    cases u with
    | nil => simp at hp
    | cons b u' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hp
      simpa using SingleInsdelStep.cons b (ih u' hp)

private lemma insert_mem_indelBall {n : ℕ} (x : Fin n → Fin 4) {p : ℕ} (hp : p ≤ n) (a : Fin 4) :
    (List.ofFn x).take p ++ [a] ++ (List.ofFn x).drop p ∈ indelBall x := by
  have hp' : p ≤ (List.ofFn x).length := by simpa using hp
  exact ⟨1, le_rfl, .step (singleInsdelStep_insert (List.ofFn x) hp' a) (.refl _)⟩

private lemma delete_mem_indelBall {n : ℕ} (x : Fin n → Fin 4) {p : ℕ} (hp : p < n) :
    (List.ofFn x).take p ++ (List.ofFn x).drop (p + 1) ∈ indelBall x := by
  have hp' : p < (List.ofFn x).length := by simpa using hp
  exact ⟨1, le_rfl, .step (singleInsdelStep_delete (List.ofFn x) hp') (.refl _)⟩

private lemma getElem_insert_lt {α : Type*} {L : List α} {p i : ℕ} (hp : p ≤ L.length) (a : α)
    (hi : i < p) (hb : i < (L.take p ++ [a] ++ L.drop p).length) :
    (L.take p ++ [a] ++ L.drop p)[i]'hb = L[i]'(by omega) := by
  have hlen : (L.take p).length = p := by simp [hp]
  have h1 : i < (L.take p ++ [a]).length := by simp [hlen]; omega
  rw [List.getElem_append_left h1, List.getElem_append_left (by omega), List.getElem_take]

private lemma getElem_insert_eq {α : Type*} {L : List α} {p : ℕ} (hp : p ≤ L.length) (a : α)
    (hb : p < (L.take p ++ [a] ++ L.drop p).length) :
    (L.take p ++ [a] ++ L.drop p)[p]'hb = a := by
  have hlen : (L.take p).length = p := by simp [hp]
  have h1 : p < (L.take p ++ [a]).length := by simp [hlen]
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp [hlen]

private lemma getElem_insert_gt {α : Type*} {L : List α} {p i : ℕ} (hp : p ≤ L.length) (a : α)
    (hi : p < i) (hb : i < (L.take p ++ [a] ++ L.drop p).length) :
    (L.take p ++ [a] ++ L.drop p)[i]'hb = L[i - 1]'(by simp at hb; omega) := by
  have hlen : (L.take p ++ [a]).length = p + 1 := by simp [hp]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1
  omega

private lemma getElem_delete_lt {α : Type*} {L : List α} {p i : ℕ} (hp : p < L.length)
    (hi : i < p) (hb : i < (L.take p ++ L.drop (p + 1)).length) :
    (L.take p ++ L.drop (p + 1))[i]'hb = L[i]'(by omega) := by
  have hp_le : p ≤ L.length := Nat.le_of_lt hp
  have hlen : (L.take p).length = p := by simp [hp_le]
  rw [List.getElem_append_left (by omega), List.getElem_take]

private lemma getElem_delete_ge {α : Type*} {L : List α} {p i : ℕ} (hp : p < L.length)
    (hi : p ≤ i) (hb : i < (L.take p ++ L.drop (p + 1)).length) :
    (L.take p ++ L.drop (p + 1))[i]'hb = L[i + 1]'(by simp at hb; omega) := by
  have hp_le : p ≤ L.length := Nat.le_of_lt hp
  have hlen : (L.take p).length = p := by simp [hp_le]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1
  omega

private lemma take_insert_of_le {α : Type*} {L : List α} {p k : ℕ} (hp : p ≤ k) (hk : k < L.length)
    (a : α) :
    (L.take p ++ [a] ++ L.drop p).take (k + 1) =
      (L.take k).take p ++ [a] ++ (L.take k).drop p := by
  have hpL : p ≤ L.length := by omega
  have hkL : k ≤ L.length := by omega
  apply List.ext_getElem
  · simp [hp, hpL, hkL]
    omega
  · intro i hi1 hi2
    rw [List.getElem_take]
    rcases lt_trichotomy i p with hlt | rfl | hgt
    · rw [getElem_insert_lt hpL a hlt,
        getElem_insert_lt (by simp; omega) a hlt, List.getElem_take]
    · rw [getElem_insert_eq hpL a, getElem_insert_eq (by simp; omega) a]
    · rw [getElem_insert_gt hpL a hgt,
        getElem_insert_gt (by simp; omega) a hgt, List.getElem_take]

private lemma take_delete_of_lt {α : Type*} {L : List α} {p k : ℕ} (hp : p < k)
    (hk : k ≤ L.length) :
    (L.take p ++ L.drop (p + 1)).take (k - 1) =
      (L.take k).take p ++ (L.take k).drop (p + 1) := by
  have hpL : p < L.length := by omega
  have hp_le : p ≤ k := by omega
  have hpL_le : p ≤ L.length := by omega
  apply List.ext_getElem
  · simp [hp_le, hpL_le, hk]
    omega
  · intro i hi1 hi2
    rw [List.getElem_take]
    rcases lt_or_ge i p with hlt | hge
    · rw [getElem_delete_lt hpL hlt,
        getElem_delete_lt (by simp; omega) hlt, List.getElem_take]
    · rw [getElem_delete_ge hpL hge,
        getElem_delete_ge (by simp; omega) hge, List.getElem_take]

private lemma take_encH_ofFn {m r : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    (List.ofFn (encH m r hm x)).take m = List.ofFn x := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hi_lt : i < m := by simpa using hi2
    have hidx : (⟨i, by omega⟩ : Fin (m + r + 3)) = Fin.castAdd (r + 3) ⟨i, hi_lt⟩ := rfl
    rw [hidx, encH_castAdd]

private lemma decH_correct_insert {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r)
    (x : Fin m → Fin 4) {p : ℕ} (hp : p ≤ m + r + 3) (a : Fin 4) :
    decH m r hm ((List.ofFn (encH m r hm x)).take p ++ [a] ++
      (List.ofFn (encH m r hm x)).drop p) = x := by
  set c := encH m r hm x
  set L := List.ofFn c
  set y := L.take p ++ [a] ++ L.drop p
  have hL_len : L.length = m + r + 3 := List.length_ofFn
  have hpL : p ≤ L.length := by omega
  have hy_len_raw : (L.take p ++ [a] ++ L.drop p).length = m + r + 4 := by
    simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton,
      hL_len]
    omega
  have hy_len : y.length = m + r + 4 := hy_len_raw
  dsimp only [decH]
  split_ifs <;> try omega
  · next heq =>
    have hp_ge_m : m ≤ p := by
      by_contra hlt
      have hgt1 : p < m := by omega
      have hgt2 : p < m + 1 := by omega
      rw [getElem_insert_gt hpL a hgt1 (by omega),
        getElem_insert_gt hpL a hgt2 (by omega)] at heq
      simp only [L, c, List.getElem_ofFn] at heq
      have hidx1 : (⟨m - 1, by omega⟩ : Fin (m + r + 3)) =
          Fin.castAdd (r + 3) ⟨m - 1, by omega⟩ := rfl
      have hidx2 : (⟨m + 1 - 1, by omega⟩ : Fin (m + r + 3)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx1, hidx2, encH_castAdd, encH_pos_m] at heq
      exact shiftMod4_add_two_ne (x ⟨m - 1, by omega⟩) heq.symm
    ext i
    have hi_lt : i.val < p := lt_of_lt_of_le i.isLt hp_ge_m
    rw [getElem_insert_lt hpL a hi_lt]
    simp only [L, c, List.getElem_ofFn]
    have hidx : (⟨i.val, by omega⟩ : Fin (m + r + 3)) = Fin.castAdd (r + 3) i := rfl
    rw [hidx, encH_castAdd]
  · next heq =>
    have hp_le_m1 : p ≤ m + 1 := by
      by_contra hgt
      have hlt1 : m < p := by omega
      have hlt2 : m + 1 < p := by omega
      rw [getElem_insert_lt hpL a hlt1 (by omega),
        getElem_insert_lt hpL a hlt2 (by omega)] at heq
      simp only [L, c, List.getElem_ofFn, encH_pos_m, encH_pos_m_add_one] at heq
      simp at heq
    have hball : y.take (m + 1) ∈ indelBall x := by
      rcases le_or_gt p m with hpm | hpm1
      · have htake : y.take (m + 1) =
            (List.ofFn x).take p ++ [a] ++ (List.ofFn x).drop p := by
          rw [take_insert_of_le hpm (by omega) a, take_encH_ofFn]
        rw [htake]
        exact insert_mem_indelBall x hpm a
      · have hp_eq : p = m + 1 := by omega
        subst hp_eq
        have hlen_x : (List.ofFn x).length = m := List.length_ofFn
        have htake : y.take (m + 1) =
            (List.ofFn x).take m ++ [c ⟨m, by omega⟩] ++ (List.ofFn x).drop m := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_append, List.length_drop,
              List.length_singleton, hy_len, hlen_x]
            omega
          · intro i hi1 hi2
            have hi_lt : i < m + 1 := by
              simp only [List.length_take, hy_len] at hi1
              omega
            rw [List.getElem_take, getElem_insert_lt hpL a hi_lt]
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with him | rfl
            · rw [getElem_insert_lt (by omega) _ him]
              simp only [L, c, List.getElem_ofFn]
              have hidx : (⟨i, by omega⟩ : Fin (m + r + 3)) =
                  Fin.castAdd (r + 3) ⟨i, him⟩ := rfl
              rw [hidx, encH_castAdd]
            · rw [getElem_insert_eq (by omega) _]
              simp only [L, c, List.getElem_ofFn]
        rw [htake]
        exact insert_mem_indelBall x le_rfl _
    have hgt_b : p < m + 3 := by omega
    have hb_eq : y[m + 3]'(by omega) = c ⟨m + 2, by omega⟩ := by
      rw [getElem_insert_gt hpL a hgt_b (by omega)]
      simp only [L, c, List.getElem_ofFn]
      exact congrArg (encH m r hm x) (Fin.ext (by dsimp only; omega))
    have hdigits_eq : (fun j : Fin r ↦ y[m + 4 + j.val]'(by omega)) =
        fun j : Fin r ↦ c ⟨m + 3 + j.val, by omega⟩ := by
      ext j
      have hgt_j : p < m + 4 + j.val := by omega
      rw [getElem_insert_gt hpL a hgt_j (by omega)]
      simp only [L, c, List.getElem_ofFn]
      congr 1
      exact congrArg (encH m r hm x) (Fin.ext (by dsimp only; omega))
    rw [hb_eq, hdigits_eq]
    exact tenengoltsDec_correct _ _ (encH_mem_tenengoltsVT hm hr x) hball

private lemma decH_correct_delete {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r)
    (x : Fin m → Fin 4) {p : ℕ} (hp : p < m + r + 3) :
    decH m r hm ((List.ofFn (encH m r hm x)).take p ++
      (List.ofFn (encH m r hm x)).drop (p + 1)) = x := by
  set c := encH m r hm x
  set L := List.ofFn c
  set y := L.take p ++ L.drop (p + 1)
  have hL_len : L.length = m + r + 3 := List.length_ofFn
  have hpL : p < L.length := by omega
  have hy_len_raw : (L.take p ++ L.drop (p + 1)).length = m + r + 2 := by
    simp only [List.length_append, List.length_take, List.length_drop, hL_len]
    omega
  have hy_len : y.length = m + r + 2 := hy_len_raw
  dsimp only [decH]
  split_ifs <;> try omega
  · next heq =>
    have hp_lt_m : p < m := by
      by_contra hge
      have hlt1 : m - 1 < p := by omega
      have hb1 : m - 1 < (L.take p ++ L.drop (p + 1)).length := by
        change m - 1 < y.length
        omega
      have hb2 : m < (L.take p ++ L.drop (p + 1)).length := by
        change m < y.length
        omega
      have hym : y[m]'hb2 = shiftMod4 ((symVal (x ⟨m - 1, by omega⟩) : ℤ) + 2) := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt2
        · rw [getElem_delete_ge hpL le_rfl hb2]
          simp only [L, c, List.getElem_ofFn, encH_pos_m_add_one]
        · rw [getElem_delete_lt hpL hlt2 hb2]
          simp only [L, c, List.getElem_ofFn, encH_pos_m]
      rw [getElem_delete_lt hpL hlt1 hb1, hym] at heq
      simp only [L, c, List.getElem_ofFn] at heq
      have hidx : (⟨m - 1, by omega⟩ : Fin (m + r + 3)) =
          Fin.castAdd (r + 3) ⟨m - 1, by omega⟩ := rfl
      rw [hidx, encH_castAdd] at heq
      exact shiftMod4_add_two_ne (x ⟨m - 1, by omega⟩) heq.symm
    have hball : y.take (m - 1) ∈ indelBall x := by
      have htake : y.take (m - 1) =
          (List.ofFn x).take p ++ (List.ofFn x).drop (p + 1) := by
        rw [take_delete_of_lt hp_lt_m (by omega), take_encH_ofFn]
      rw [htake]
      exact delete_mem_indelBall x hp_lt_m
    have hge_b : p ≤ m + 1 := by omega
    have hb_eq : y[m + 1]'(by omega) = c ⟨m + 2, by omega⟩ := by
      rw [getElem_delete_ge hpL hge_b (by omega)]
      simp only [L, c, List.getElem_ofFn]
    have hdigits_eq : (fun j : Fin r ↦ y[m + 2 + j.val]'(by omega)) =
        fun j : Fin r ↦ c ⟨m + 3 + j.val, by omega⟩ := by
      ext j
      have hge_j : p ≤ m + 2 + j.val := by omega
      rw [getElem_delete_ge hpL hge_j (by omega)]
      simp only [L, c, List.getElem_ofFn]
      congr 1
      exact congrArg (encH m r hm x) (Fin.ext (by dsimp only; omega))
    rw [hb_eq, hdigits_eq]
    exact tenengoltsDec_correct _ _ (encH_mem_tenengoltsVT hm hr x) hball
  · next heq =>
    have hp_ge_m : m ≤ p := by
      by_contra hlt
      have hge1 : p ≤ m - 1 := by omega
      have hge2 : p ≤ m := by omega
      rw [getElem_delete_ge hpL hge1 (by omega),
        getElem_delete_ge hpL hge2 (by omega)] at heq
      have hidx_m : (⟨m - 1 + 1, by omega⟩ : Fin (m + r + 3)) = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [L, c, List.getElem_ofFn, hidx_m, encH_pos_m, encH_pos_m_add_one] at heq
      simp at heq
    ext i
    have hi_lt : i.val < p := lt_of_lt_of_le i.isLt hp_ge_m
    rw [getElem_delete_lt hpL hi_lt]
    simp only [L, c, List.getElem_ofFn]
    have hidx : (⟨i.val, by omega⟩ : Fin (m + r + 3)) = Fin.castAdd (r + 3) i := rfl
    rw [hidx, encH_castAdd]

/-! ### Correctness, synthesis time, and redundancy of ${\rm ENC}^\vH$ -/

/-- Correctness of Algorithm `\ref{alg:decoder}` (Theorem at lines 538–541): for every
`1 ≤ m < 4 ^ r`, `x : Fin m → Fin 4`, and `y ∈ indelBall (encH m r hm x)`, `decH m r hm y = x`. -/
theorem decH_correct {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r)
    (x : Fin m → Fin 4) {y : List (Fin 4)} (hy : y ∈ indelBall (encH m r hm x)) :
    decH m r hm y = x := by
  rcases hy with ⟨k, hk, hseq⟩
  interval_cases k
  · rw [hasInsdelSeq_zero_iff] at hseq
    subst hseq
    have hlen : (List.ofFn (encH m r hm x)).length = m + r + 3 := List.length_ofFn
    simp only [decH, hlen, ↓reduceDIte]
    ext i
    simp only [List.getElem_ofFn]
    have hidx : (⟨i.val, by omega⟩ : Fin (m + r + 3)) = Fin.castAdd (r + 3) i := rfl
    rw [hidx, encH_castAdd]
  · rw [hasInsdelSeq_succ_iff] at hseq
    rcases hseq with ⟨v, hstep, hrest⟩
    rw [hasInsdelSeq_zero_iff] at hrest
    subst hrest
    rcases singleInsdelStep_exists_insert_or_delete hstep with
      ⟨p, hp, a, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : p ≤ m + r + 3 := by
        rw [List.length_ofFn] at hp
        exact hp
      exact decH_correct_insert hm hr x hp' a
    · have hp' : p < m + r + 3 := by
        rw [List.length_ofFn] at hp
        exact hp
      exact decH_correct_delete hm hr x hp'

/-- Theorem (Section 3.1, lines 538–541): for every `1 ≤ m < 4 ^ r`, ${\rm ENC}^\vH$ is a
systematic single-indel correcting encoder mapping `Fin m → Fin 4` into `Fin (m + r + 3) → Fin 4`.
-/
theorem encH_isSystematicSingleIndelEncoder {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r) :
    IsSystematicSingleIndelEncoder m (m + r + 3) (encH m r hm) := by
  rw [isSystematicSingleIndelEncoder_def]
  let ω : Fin m ↪ Fin (m + r + 3) :=
    (Fin.castAddEmb (r + 3)).trans (finCongr (by omega)).toEmbedding
  refine ⟨⟨decH m r hm, fun x _ hy ↦ decH_correct hm hr x hy⟩, ⟨ω, fun x i ↦ ?_⟩⟩
  have hω : ω i = Fin.castAdd (r + 3) i := Fin.ext rfl
  rw [hω, encH_castAdd]

/-- The image of ${\rm ENC}^\vH$ is a single-indel correcting quaternary code of length `m + r + 3`.
-/
theorem encH_isSingleIndelCorrecting {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r) :
    IsSingleIndelCorrecting (m + r + 3) (Set.range (encH m r hm)) :=
  (encH_isSystematicSingleIndelEncoder hm hr).isSingleIndelCorrecting

private lemma diffWord_encH_castAdd {m r : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin 4) (i : Fin m) :
    diffWord (encH m r hm x) (Fin.castAdd (r + 3) i) = diffWord x i := by
  rcases i with ⟨_ | k, hi⟩
  · simp only [diffWord, Fin.castAdd_mk]
    exact encH_castAdd m r hm x ⟨0, hi⟩
  · simp only [diffWord, Fin.castAdd_mk]
    have h1 : (⟨k + 1, by omega⟩ : Fin (m + r + 3)) =
        Fin.castAdd (r + 3) ⟨k + 1, hi⟩ := rfl
    have h2 : (⟨k, by omega⟩ : Fin (m + r + 3)) =
        Fin.castAdd (r + 3) ⟨k, by omega⟩ := rfl
    rw [h1, h2, encH_castAdd, encH_castAdd]

/-- Synthesis-time upper bound for ${\rm ENC}^\vH$: appending `r + 3` redundant symbols increases
synthesis time by at most `4 * (r + 3)`. -/
theorem synthesisTime_encH_le {m r : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    synthesisTime (encH m r hm x) ≤ synthesisTime x + 4 * (r + 3) := by
  rw [synthesisTime_eq_wordNorm_diffWord, synthesisTime_eq_wordNorm_diffWord,
    wordNorm_def, wordNorm_def]
  have hsum_split :
      (∑ i : Fin (m + r + 3), symVal (diffWord (encH m r hm x) i)) =
        (∑ i : Fin m, symVal (diffWord (encH m r hm x) (Fin.castAdd (r + 3) i))) +
          ∑ j : Fin (r + 3), symVal (diffWord (encH m r hm x) (Fin.natAdd m j)) := by
    have hassoc : m + r + 3 = m + (r + 3) := by omega
    let e : Fin (m + (r + 3)) ≃ Fin (m + r + 3) := finCongr hassoc.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  rw [hsum_split]
  have hprefix :
      (∑ i : Fin m, symVal (diffWord (encH m r hm x) (Fin.castAdd (r + 3) i))) =
        ∑ i : Fin m, symVal (diffWord x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffWord_encH_castAdd]
  have htail :
      (∑ j : Fin (r + 3), symVal (diffWord (encH m r hm x) (Fin.natAdd m j))) ≤ 4 * (r + 3) := by
    calc ∑ j : Fin (r + 3), symVal (diffWord (encH m r hm x) (Fin.natAdd m j))
      _ ≤ ∑ _j : Fin (r + 3), 4 := Finset.sum_le_sum fun j _ ↦ symVal_le_four _
      _ = 4 * (r + 3) := by simp [Nat.mul_comm]
  omega

/-- Every codeword produced by ${\rm ENC}^\vH$ has synthesis time at most `4 * (m + r + 3)`. -/
theorem synthesisTime_encH_le_four_mul {m r : ℕ} (hm : 1 ≤ m) (x : Fin m → Fin 4) :
    synthesisTime (encH m r hm x) ≤ 4 * (m + r + 3) :=
  synthesisTime_le_four_mul (encH m r hm x)

/-- The codebook of ${\rm ENC}^\vH$ has cardinality `4 ^ m`. -/
theorem ncard_range_encH {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r) :
    (Set.range (encH m r hm)).ncard = 4 ^ m := by
  have hinj := (encH_isSystematicSingleIndelEncoder hm hr).injective
  rw [Set.ncard_range_of_injective hinj]
  simp

/-- Redundancy formula for ${\rm ENC}^\vH$: a code of length `m + r + 3` and size `4 ^ m` has
redundancy `2 * (r + 3)` bits. -/
theorem encH_redundancy (m r : ℕ) :
    codeRedundancy (m + r + 3) (4 ^ m) = 2 * (r + 3 : ℝ) := by
  rw [codeRedundancy]
  have hpow : ((4 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
    have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]
      norm_num
    rw [h4]
    norm_cast
  rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  ring

/-- Redundancy of the range of ${\rm ENC}^\vH$ in bits. -/
theorem encH_range_redundancy {m r : ℕ} (hm : 1 ≤ m) (hr : m < 4 ^ r) :
    codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard = 2 * (r + 3 : ℝ) := by
  rw [ncard_range_encH hm hr, encH_redundancy]

/-- Bit-redundancy bound for `r = Nat.clog 4 n`: `2 * (Nat.clog 4 n + 3) ≤ Nat.clog 2 n + 7` for
every `n`, with equality `2 * (Nat.clog 4 n + 3) = Nat.clog 2 n + 6` whenever `2 ∣ Nat.clog 2 n`. -/
theorem encH_redundancy_le_clog (n : ℕ) :
    2 * (Nat.clog 4 n + 3 : ℝ) ≤ (Nat.clog 2 n : ℝ) + 7 ∧
      (2 ∣ Nat.clog 2 n → 2 * (Nat.clog 4 n + 3 : ℝ) = (Nat.clog 2 n : ℝ) + 6) := by
  have hclog4_le : Nat.clog 4 n ≤ (Nat.clog 2 n + 1) / 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      _ ≤ 2 ^ (2 * ((Nat.clog 2 n + 1) / 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4 ^ ((Nat.clog 2 n + 1) / 2) := by
        rw [pow_mul]
        norm_num
  have hnat_le : 2 * Nat.clog 4 n ≤ Nat.clog 2 n + 1 := by omega
  refine ⟨?_, ?_⟩
  · have hcast : (2 * Nat.clog 4 n : ℝ) ≤ (Nat.clog 2 n + 1 : ℝ) := by exact_mod_cast hnat_le
    linarith
  · rintro ⟨q, hq⟩
    have hclog2_le : Nat.clog 2 n ≤ 2 * Nat.clog 4 n := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      calc n ≤ 4 ^ Nat.clog 4 n := Nat.le_pow_clog (by decide) n
        _ = 2 ^ (2 * Nat.clog 4 n) := by
          rw [pow_mul]
          norm_num
    have hnat_eq : 2 * Nat.clog 4 n = Nat.clog 2 n := by omega
    have hcast : (2 * Nat.clog 4 n : ℝ) = (Nat.clog 2 n : ℝ) := by exact_mod_cast hnat_eq
    linarith

/-- When `Nat.clog 2 n` is odd, `2 * (Nat.clog 4 n + 3) = Nat.clog 2 n + 7` (for example at
`n = 32`, where `Nat.clog 2 32 = 5` and `2 * (Nat.clog 4 32 + 3) = 12`). -/
theorem encH_redundancy_odd_clog {n : ℕ} (hodd : ¬ 2 ∣ Nat.clog 2 n) :
    2 * (Nat.clog 4 n + 3 : ℝ) = (Nat.clog 2 n : ℝ) + 7 := by
  have hle : 2 * (Nat.clog 4 n + 3 : ℝ) ≤ (Nat.clog 2 n : ℝ) + 7 :=
    (encH_redundancy_le_clog n).1
  have hclog2_le : Nat.clog 2 n ≤ 2 * Nat.clog 4 n := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    calc n ≤ 4 ^ Nat.clog 4 n := Nat.le_pow_clog (by decide) n
      _ = 2 ^ (2 * Nat.clog 4 n) := by
        rw [pow_mul]
        norm_num
  have hlt : Nat.clog 2 n < 2 * Nat.clog 4 n := by
    refine lt_of_le_of_ne hclog2_le ?_
    intro heq
    exact hodd ⟨Nat.clog 4 n, by omega⟩
  have hcast : (Nat.clog 2 n + 1 : ℝ) ≤ (2 * Nat.clog 4 n : ℝ) := by
    exact_mod_cast (by omega : Nat.clog 2 n + 1 ≤ 2 * Nat.clog 4 n)
  linarith

/-- For every `n ≥ 6`, `Nat.clog 4 n + 4 ≤ n` (equivalently, `Nat.clog 4 n ≤ n - 4`). -/
theorem clog_four_add_four_le {n : ℕ} (hn : 6 ≤ n) : Nat.clog 4 n + 4 ≤ n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
  clear hn
  have hpow : k + 6 ≤ 4 ^ (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      calc (k + 1) + 6
        _ ≤ 4 * (k + 6) := by omega
        _ ≤ 4 * 4 ^ (k + 2) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ ((k + 1) + 2) := by ring
  have hclog : Nat.clog 4 (k + 6) ≤ k + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr hpow
  omega

/-- For every `n ≥ 6`, `n - Nat.clog 4 n - 3 < 4 ^ Nat.clog 4 n`. -/
theorem sub_clog_four_sub_three_lt_pow {n : ℕ} (hn : 6 ≤ n) :
    n - Nat.clog 4 n - 3 < 4 ^ Nat.clog 4 n := by
  have hpow : n ≤ 4 ^ Nat.clog 4 n := Nat.le_pow_clog (by decide : 1 < 4) n
  omega

/-- Output-length parameterization of Theorem (Section 3.1, lines 538–541): for every output length
`n ≥ 6`, setting `r = Nat.clog 4 n` and `m = n - r - 3` gives `1 ≤ m`, `m + r + 3 = n`, a
systematic single-indel correcting encoder `encH m r hm`, and code redundancy `2 * (r + 3)` bits,
which is at most `Nat.clog 2 n + 7` (and equal to `Nat.clog 2 n + 6` when `Nat.clog 2 n` is even,
or `Nat.clog 2 n + 7` when `Nat.clog 2 n` is odd). -/
theorem encH_isSystematicSingleIndelEncoder_of_length {n : ℕ} (hn : 6 ≤ n) :
    let r := Nat.clog 4 n
    let m := n - r - 3
    ∃ hm : 1 ≤ m,
      m + r + 3 = n ∧
      IsSystematicSingleIndelEncoder m (m + r + 3) (encH m r hm) ∧
      codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard = 2 * (r + 3 : ℝ) ∧
      codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard ≤ (Nat.clog 2 n : ℝ) + 7 ∧
      (2 ∣ Nat.clog 2 n →
        codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard = (Nat.clog 2 n : ℝ) + 6) ∧
      (¬ 2 ∣ Nat.clog 2 n →
        codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard = (Nat.clog 2 n : ℝ) + 7) := by
  dsimp only
  set r := Nat.clog 4 n
  set m := n - r - 3
  have hclog : r + 4 ≤ n := clog_four_add_four_le hn
  have hm : 1 ≤ m := by omega
  have hlen : m + r + 3 = n := by omega
  have hr : m < 4 ^ r := sub_clog_four_sub_three_lt_pow hn
  have hred := encH_range_redundancy hm hr
  obtain ⟨hle, heven⟩ := encH_redundancy_le_clog n
  refine ⟨hm, hlen, encH_isSystematicSingleIndelEncoder hm hr, hred, ?_, ?_, ?_⟩
  · rw [hred]
    exact hle
  · intro h2
    rw [hred]
    exact heven h2
  · intro hodd
    rw [hred]
    exact encH_redundancy_odd_clog hodd

private lemma indelBall_comp_finCast {a b : ℕ} (h : b = a) (w : Fin a → Fin 4) :
    indelBall (fun i : Fin b ↦ w (Fin.cast h i)) = indelBall w := by
  subst h
  rfl

private lemma synthesisTime_comp_finCast {a b : ℕ} (h : b = a) (w : Fin a → Fin 4) :
    synthesisTime (fun i : Fin b ↦ w (Fin.cast h i)) = synthesisTime w := by
  subst h
  rfl

/-- Theorem 2 (third sentence, lines 400–401): for every output length `n ≥ 1`, there exists a
systematic quaternary single-indel encoder `encQ` inducing a binary-to-quaternary single-indel
correcting encoder `enc` of length `n` with redundancy at most `log_2 n + 12` bits. -/
theorem exists_tenengolts_systematic_binary_encoder {n : ℕ} (hn : 1 ≤ n) :
    ∃ (m : ℕ) (encQ : (Fin m → Fin 4) → (Fin n → Fin 4)),
      IsSystematicSingleIndelEncoder m n encQ ∧
      let enc : (Fin (2 * m) → ZMod 2) → (Fin n → Fin 4) :=
        fun x ↦ encQ ((wordQuatToBits m).symm x)
      (∃ dec : List (Fin 4) → (Fin (2 * m) → ZMod 2),
        ∀ x : Fin (2 * m) → ZMod 2, ∀ y ∈ indelBall (enc x), dec y = x) ∧
      IsSingleIndelCorrecting n (Set.range enc) ∧
      (Set.range enc).ncard = 4 ^ m ∧
      codeRedundancy n (Set.range enc).ncard ≤ Real.logb 2 (n : ℝ) + 12 := by
  rcases le_or_gt 6 n with hn6 | hn5
  · obtain ⟨hm, hlen, hencH, _, hclog_le, _, _⟩ :=
      encH_isSystematicSingleIndelEncoder_of_length hn6
    let r := Nat.clog 4 n
    let m := n - r - 3
    let encQ : (Fin m → Fin 4) → (Fin n → Fin 4) :=
      fun u i ↦ encH m r hm u (Fin.cast hlen.symm i)
    rw [isSystematicSingleIndelEncoder_def] at hencH
    rcases hencH with ⟨⟨decQ, hdecQ⟩, ⟨ω, hω⟩⟩
    have hencQ : IsSystematicSingleIndelEncoder m n encQ := by
      rw [isSystematicSingleIndelEncoder_def]
      refine ⟨⟨decQ, fun u y hy ↦ ?_⟩, ⟨ω.trans (finCongr hlen).toEmbedding, fun u i ↦ ?_⟩⟩
      · change y ∈ indelBall (fun j : Fin n ↦ encH m r hm u (Fin.cast hlen.symm j)) at hy
        rw [indelBall_comp_finCast] at hy
        exact hdecQ u y hy
      · have hidx : Fin.cast hlen.symm ((ω.trans (finCongr hlen).toEmbedding) i) = ω i :=
          Fin.ext rfl
        dsimp only [encQ]
        rw [hidx]
        exact hω u i
    refine ⟨m, encQ, hencQ, ?_⟩
    dsimp only
    let enc : (Fin (2 * m) → ZMod 2) → (Fin n → Fin 4) :=
      fun x ↦ encQ ((wordQuatToBits m).symm x)
    have hrange_eq : Set.range enc = Set.range encQ :=
      (wordQuatToBits m).symm.surjective.range_comp encQ
    have hcard_enc : (Set.range enc).ncard = 4 ^ m := by
      rw [hrange_eq, Set.ncard_range_of_injective hencQ.injective]
      simp
    have hcardH : (Set.range (encH m r hm)).ncard = 4 ^ m :=
      ncard_range_encH hm (sub_clog_four_sub_three_lt_pow hn6)
    have hred_clog : codeRedundancy n (Set.range enc).ncard ≤ (Nat.clog 2 n : ℝ) + 7 := by
      have heq : codeRedundancy n (Set.range enc).ncard =
          codeRedundancy (m + r + 3) (Set.range (encH m r hm)).ncard := by
        rw [hcard_enc, hcardH, hlen]
      rw [heq]
      exact hclog_le
    have hclog_le_logb : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      set c := Nat.clog 2 n
      have hc_pos : 1 ≤ c := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hnot_le : ¬ (c ≤ c - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), not_le] at hnot_le
      have hpow_le : ((2 : ℝ) ^ (c - 1)) ≤ (n : ℝ) := by exact_mod_cast hnot_le.le
      have hlog_le : Real.logb 2 ((2 : ℝ) ^ (c - 1)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
        Nat.cast_sub hc_pos, Nat.cast_one] at hlog_le
      linarith
    refine ⟨⟨fun y ↦ wordQuatToBits m (decQ y), fun x y hy ↦ ?_⟩, ?_, hcard_enc, ?_⟩
    · dsimp only
      change y ∈ indelBall
        (fun j : Fin n ↦ encH m r hm ((wordQuatToBits m).symm x) (Fin.cast hlen.symm j)) at hy
      rw [indelBall_comp_finCast] at hy
      rw [hdecQ _ y hy, Equiv.apply_symm_apply]
    · rw [hrange_eq]
      exact hencQ.isSingleIndelCorrecting
    · linarith
  · refine ⟨0, fun _ ↦ (0 : Fin n → Fin 4), ?_, ?_⟩
    · rw [isSystematicSingleIndelEncoder_def]
      refine ⟨⟨fun _ ↦ 0, fun x _ _ ↦ Subsingleton.elim _ x⟩,
        ⟨Function.Embedding.ofIsEmpty, fun _ i ↦ Fin.elim0 i⟩⟩
    · dsimp only
      let enc : (Fin (2 * 0) → ZMod 2) → (Fin n → Fin 4) :=
        fun _ ↦ (0 : Fin n → Fin 4)
      have hrange : Set.range enc = {(0 : Fin n → Fin 4)} := by
        ext z
        simp [enc]
      have hcard : (Set.range enc).ncard = 4 ^ 0 := by
        rw [hrange, Set.ncard_singleton]
        rfl
      refine ⟨⟨fun _ ↦ 0, fun x _ _ ↦ ?_⟩, ?_, hcard, ?_⟩
      · ext i
        exact Fin.elim0 (finCongr (Nat.mul_zero 2) i)
      · rw [hrange]
        rintro x hx y hy hne
        rw [Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hne
      · rw [hcard, pow_zero, codeRedundancy]
        simp only [Nat.cast_one, Real.logb_one, sub_zero]
        have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
        have hn_le : (n : ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
        linarith

/-! ### Instantiation of Block Encoder ${\rm ENC}^\vA$ with ${\rm ENC}^\vH$ -/

/-- Block synthesis-constrained single-indel encoder ${\rm ENC}^\vA$ instantiated with
${\rm ENC}^\vH$ as its outer systematic single-indel encoder (Algorithm
`\ref{alg:constrainedencoderquad}` and Theorem `\ref{thm:generalencoder}`). -/
def encABlock (ℓ m k B r : ℕ) (hℓk : 1 ≤ ℓ * k) (x : Fin (ℓ * m) → ZMod 2) :
    Fin (ℓ * k + r + 3) → Fin 4 :=
  encA ℓ m k B (ℓ * k + r + 3) (encH (ℓ * k) r hℓk) x

theorem encABlock_def (ℓ m k B r : ℕ) (hℓk : 1 ≤ ℓ * k) (x : Fin (ℓ * m) → ZMod 2) :
    encABlock ℓ m k B r hℓk x =
      encA ℓ m k B (ℓ * k + r + 3) (encH (ℓ * k) r hℓk) x :=
  rfl

/-- Block synthesis-constrained single-indel decoder ${\rm DEC}^\vA$ instantiated with
${\rm DEC}^\vH$ (Algorithm `\ref{alg:decoderA}`). -/
noncomputable def decABlock (ℓ m k B r : ℕ) (hℓk : 1 ≤ ℓ * k) (c : List (Fin 4)) :
    Fin (ℓ * m) → ZMod 2 :=
  decA ℓ m k B (ℓ * k + r + 3) (decH (ℓ * k) r hℓk) c

theorem decABlock_def (ℓ m k B r : ℕ) (hℓk : 1 ≤ ℓ * k) (c : List (Fin 4)) :
    decABlock ℓ m k B r hℓk c =
      decA ℓ m k B (ℓ * k + r + 3) (decH (ℓ * k) r hℓk) c :=
  rfl

/-- Single-indel decoding correctness for `encABlock` and `decABlock`. -/
theorem decABlock_encABlock {ℓ m k B r : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k) (hr : ℓ * k < 4 ^ r)
    (hm : 2 ^ m ≤ synthCodeSize k B) (x : Fin (ℓ * m) → ZMod 2) {c : List (Fin 4)}
    (hc : c ∈ indelBall (encABlock ℓ m k B r hℓk x)) :
    decABlock ℓ m k B r hℓk c = x :=
  decA_encA hk hm (fun y _ hcy ↦ decH_correct hℓk hr y hcy) x hc

/-- Synthesis-time upper bound for `encABlock` (Theorem `\ref{thm:generalencoder}`). -/
theorem synthesisTime_encABlock_le {ℓ m k B r T : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k)
    (hm : 2 ^ m ≤ synthCodeSize k B) (hT : ℓ * B + 4 * ℓ + 4 * (r + 3) ≤ T)
    (x : Fin (ℓ * m) → ZMod 2) :
    synthesisTime (encABlock ℓ m k B r hℓk x) ≤ T := by
  have hsub : ℓ * k + r + 3 - ℓ * k = r + 3 := by omega
  have hT' : ℓ * B + 4 * ℓ + 4 * (ℓ * k + r + 3 - ℓ * k) ≤ T := by
    rw [hsub]
    exact hT
  exact synthesisTime_encA_le hk hm hT'
    (fun y ↦ by rw [hsub]; exact synthesisTime_encH_le hℓk y) x

/-- Theorem `\ref{thm:generalencoder}` (instantiated encoder correctness): `encABlock` is a
single-indel correcting synthesis-constrained encoder for parameters `(ℓ * k + r + 3, T)`. -/
theorem encABlock_isSingleIndelSynthEncoder {ℓ m k B r T : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k)
    (hr : ℓ * k < 4 ^ r) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (r + 3) ≤ T) :
    IsSingleIndelSynthEncoder (ℓ * m) (ℓ * k + r + 3) T (encABlock ℓ m k B r hℓk) :=
  ⟨⟨decABlock ℓ m k B r hℓk, fun x _ hc ↦ decABlock_encABlock hk hℓk hr hm x hc⟩,
    fun x ↦ synthesisTime_encABlock_le hk hℓk hm hT x⟩

/-- Theorem `\ref{thm:generalencoder}` (instantiated $(n, T, \mathcal{B})$-synthesis code): the
image of `encABlock` is an `(ℓ * k + r + 3, T, \mathcal{B})`-synthesis code. -/
theorem encABlock_isIndelSynthesisCode {ℓ m k B r T : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k)
    (hr : ℓ * k < 4 ^ r) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (r + 3) ≤ T) :
    IsIndelSynthesisCode (ℓ * k + r + 3) T (Set.range (encABlock ℓ m k B r hℓk)) :=
  (encABlock_isSingleIndelSynthEncoder hk hℓk hr hm hT).isIndelSynthesisCode

/-- Theorem `\ref{thm:generalencoder}` (instantiated redundancy formula): the redundancy of
`encABlock` is `2 * (ℓ * k + r + 3) - ℓ * m` bits. -/
theorem encABlock_redundancy {ℓ m k B r T : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k)
    (hr : ℓ * k < 4 ^ r) (hm : 2 ^ m ≤ synthCodeSize k B)
    (hT : ℓ * B + 4 * ℓ + 4 * (r + 3) ≤ T) :
    codeRedundancy (ℓ * k + r + 3) (Set.range (encABlock ℓ m k B r hℓk)).ncard =
      2 * ((ℓ * k + r + 3 : ℕ) : ℝ) - (ℓ * m : ℝ) := by
  have hsub : ℓ * k + r + 3 - ℓ * k = r + 3 := by omega
  have hT' : ℓ * B + 4 * ℓ + 4 * (ℓ * k + r + 3 - ℓ * k) ≤ T := by
    rw [hsub]
    exact hT
  exact encA_redundancy hk hm hT' (fun y _ hcy ↦ decH_correct hℓk hr y hcy)
    (fun y ↦ by rw [hsub]; exact synthesisTime_encH_le hℓk y)

/-- Theorem `\ref{thm:generalencoder}` (instantiated concrete parameter specialization): with
`ε = 4 * (r + ℓ + 3)`, `B = (T - ε) / ℓ`, and `m = Nat.log 2 (synthCodeSize k B)`, `encABlock` is a
single-indel correcting synthesis-constrained encoder with redundancy
`2 * (ℓ * k + r + 3) - ℓ * m` bits. -/
theorem encABlock_redundancy_le {ℓ k r T : ℕ} (hk : 1 ≤ k) (hℓk : 1 ≤ ℓ * k) (hr : ℓ * k < 4 ^ r)
    (hT : 4 * (r + ℓ + 3) ≤ T) (hA : 1 ≤ synthCodeSize k ((T - 4 * (r + ℓ + 3)) / ℓ)) :
    let ε := 4 * (r + ℓ + 3)
    let B := (T - ε) / ℓ
    let m := Nat.log 2 (synthCodeSize k B)
    IsSingleIndelSynthEncoder (ℓ * m) (ℓ * k + r + 3) T (encABlock ℓ m k B r hℓk) ∧
      codeRedundancy (ℓ * k + r + 3) (Set.range (encABlock ℓ m k B r hℓk)).ncard =
        2 * ((ℓ * k + r + 3 : ℕ) : ℝ) - (ℓ * m : ℝ) := by
  have hsub : ℓ * k + r + 3 - ℓ * k = r + 3 := by omega
  exact encA_redundancy_le hk hsub hT hA (fun y _ hcy ↦ decH_correct hℓk hr y hcy)
    (fun y ↦ by rw [hsub]; exact synthesisTime_encH_le hℓk y)

/-- Output-length parameterization of Theorem `\ref{thm:generalencoder}`: given output length `n`,
block count `ℓ ≥ 1`, block length `k ≥ 1`, and synthesis time budget `T` satisfying
`n = ℓ * k + Nat.clog 4 n + 3` and `4 * (Nat.clog 4 n + ℓ + 3) + ℓ * k ≤ T`, setting
`r = Nat.clog 4 n`, `ε = 4 * (r + ℓ + 3)`, `B = (T - ε) / ℓ`, and
`m = Nat.log 2 (synthCodeSize k B)` automatically gives `ℓ * k < 4 ^ r` and
`1 ≤ synthCodeSize k B`, yielding a single-indel correcting synthesis-constrained encoder
`encABlock ℓ m k B r (Nat.mul_pos hℓ hk)` whose image is an `(n, T, \mathcal{B})`-synthesis code
with redundancy `2 * n - ℓ * m` bits. -/
theorem encABlock_of_params {n ℓ k T : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hn : n = ℓ * k + Nat.clog 4 n + 3)
    (hT : 4 * (Nat.clog 4 n + ℓ + 3) + ℓ * k ≤ T) :
    let r := Nat.clog 4 n
    let ε := 4 * (r + ℓ + 3)
    let B := (T - ε) / ℓ
    let m := Nat.log 2 (synthCodeSize k B)
    IsSingleIndelSynthEncoder (ℓ * m) (ℓ * k + r + 3) T
      (encABlock ℓ m k B r (Nat.mul_pos hℓ hk)) ∧
      IsIndelSynthesisCode (ℓ * k + r + 3) T
        (Set.range (encABlock ℓ m k B r (Nat.mul_pos hℓ hk))) ∧
      codeRedundancy (ℓ * k + r + 3)
        (Set.range (encABlock ℓ m k B r (Nat.mul_pos hℓ hk))).ncard =
        2 * (n : ℝ) - (ℓ * m : ℝ) := by
  dsimp only
  set r := Nat.clog 4 n
  set ε := 4 * (r + ℓ + 3)
  set B := (T - ε) / ℓ
  have hℓk : 1 ≤ ℓ * k := Nat.mul_pos hℓ hk
  have hr : ℓ * k < 4 ^ r := by
    have hpow : n ≤ 4 ^ r := Nat.le_pow_clog (by decide : 1 < 4) n
    omega
  have hε : ε ≤ T := by omega
  have hkB : k ≤ B := by
    rw [Nat.le_div_iff_mul_le hℓ, Nat.mul_comm]
    omega
  have hA : 1 ≤ synthCodeSize k B := one_le_synthCodeSize_of_le hkB
  obtain ⟨henc, hred⟩ := encABlock_redundancy_le hk hℓk hr hε hA
  refine ⟨henc, henc.isIndelSynthesisCode, ?_⟩
  rw [hred, ← hn]

/-- Output-length parameterization of Theorem `\ref{thm:generalencoder}` with codomain literally
`Fin n → Fin 4`: reindexing the output of `encABlock` along `hn : n = ℓ * k + Nat.clog 4 n + 3`
yields a single-indel correcting synthesis-constrained encoder mapping `Fin (ℓ * m) → ZMod 2`
directly into `Fin n → Fin 4` whose image is an `(n, T, \mathcal{B})`-synthesis code of
redundancy `2 * n - ℓ * m` bits. -/
theorem encABlock_of_output_length {n ℓ k T : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hn : n = ℓ * k + Nat.clog 4 n + 3)
    (hT : 4 * (Nat.clog 4 n + ℓ + 3) + ℓ * k ≤ T) :
    let r := Nat.clog 4 n
    let ε := 4 * (r + ℓ + 3)
    let B := (T - ε) / ℓ
    let m := Nat.log 2 (synthCodeSize k B)
    let enc : (Fin (ℓ * m) → ZMod 2) → (Fin n → Fin 4) :=
      fun x i ↦ encABlock ℓ m k B r (Nat.mul_pos hℓ hk) x (Fin.cast hn i)
    IsSingleIndelSynthEncoder (ℓ * m) n T enc ∧
      IsIndelSynthesisCode n T (Set.range enc) ∧
      codeRedundancy n (Set.range enc).ncard = 2 * (n : ℝ) - (ℓ * m : ℝ) := by
  dsimp only
  set r := Nat.clog 4 n
  set ε := 4 * (r + ℓ + 3)
  set B := (T - ε) / ℓ
  set m := Nat.log 2 (synthCodeSize k B)
  set enc0 := encABlock ℓ m k B r (Nat.mul_pos hℓ hk)
  set enc : (Fin (ℓ * m) → ZMod 2) → (Fin n → Fin 4) := fun x i ↦ enc0 x (Fin.cast hn i)
  obtain ⟨henc0, _, hred0⟩ := encABlock_of_params hℓ hk hn hT
  have henc : IsSingleIndelSynthEncoder (ℓ * m) n T enc := by
    rcases henc0 with ⟨⟨dec0, hdec0⟩, htime0⟩
    refine ⟨⟨dec0, fun x y hy ↦ ?_⟩, fun x ↦ ?_⟩
    · change y ∈ indelBall (fun i : Fin n ↦ enc0 x (Fin.cast hn i)) at hy
      rw [indelBall_comp_finCast] at hy
      exact hdec0 x y hy
    · change synthesisTime (fun i : Fin n ↦ enc0 x (Fin.cast hn i)) ≤ T
      rw [synthesisTime_comp_finCast]
      exact htime0 x
  have hcard : (Set.range enc).ncard = (Set.range enc0).ncard := by
    rw [Set.ncard_range_of_injective henc.injective,
      Set.ncard_range_of_injective henc0.injective]
  refine ⟨henc, henc.isIndelSynthesisCode, ?_⟩
  rw [hcard, hn, hred0, ← hn]

/-- Concrete non-degenerate joint witness for ${\rm ENC}^\vH$ and ${\rm ENC}^\vA$:
1. At `n = 16`, `encH 11 2` is a systematic single-indel correcting encoder mapping `11`
   quaternary symbols to `16` quaternary symbols with redundancy `10` bits
   (`= Nat.clog 2 16 + 6`).
2. At `n = 32` (`Nat.clog 2 32 = 5` odd), `encH 26 3` is a systematic single-indel correcting
   encoder mapping `26` quaternary symbols to `32` quaternary symbols with redundancy `12` bits
   (`= Nat.clog 2 32 + 7 > Nat.clog 2 32 + 6`).
3. At `n = 11`, `ℓ = 2` blocks of length `k = 3`, and synthesis time `T = 40 < 4 * 11`, we have
   `r = Nat.clog 4 11 = 2`, `B = (40 - 4 * (2 + 2 + 3)) / 2 = 6`, `synthCodeSize 3 6 = 20`,
   `m = Nat.log 2 20 = 4`, and `encABlock 2 4 3 6 2` is a single-indel correcting
   synthesis-constrained encoder mapping `8` binary bits (`256` codewords) to length-`11`
   quaternary words with synthesis time at most `40` and redundancy `14` bits. -/
theorem encH_and_encABlock_witness :
    IsSystematicSingleIndelEncoder 11 16 (encH 11 2 (by decide)) ∧
      codeRedundancy 16 (Set.range (encH 11 2 (by decide))).ncard = 10 ∧
    IsSystematicSingleIndelEncoder 26 32 (encH 26 3 (by decide)) ∧
      codeRedundancy 32 (Set.range (encH 26 3 (by decide))).ncard = 12 ∧
    IsSingleIndelSynthEncoder 8 11 40 (encABlock 2 4 3 6 2 (by decide)) ∧
      IsIndelSynthesisCode 11 40 (Set.range (encABlock 2 4 3 6 2 (by decide))) ∧
      (Set.range (encABlock 2 4 3 6 2 (by decide))).ncard = 256 ∧
      codeRedundancy 11 (Set.range (encABlock 2 4 3 6 2 (by decide))).ncard = 14 := by
  have hclog16 : Nat.clog 4 16 = 2 := by decide
  obtain ⟨hm16, _, henc16, hred16, _, _, _⟩ :=
    encH_isSystematicSingleIndelEncoder_of_length (n := 16) (by decide)
  have henc16' : IsSystematicSingleIndelEncoder 11 16 (encH 11 2 (by decide)) := by
    generalize h : Nat.clog 4 16 = r at hm16 henc16
    have hr : r = 2 := h.symm.trans hclog16
    subst hr
    exact henc16
  have hred16' : codeRedundancy 16 (Set.range (encH 11 2 (by decide))).ncard = 10 := by
    generalize h : Nat.clog 4 16 = r at hm16 hred16
    have hr : r = 2 := h.symm.trans hclog16
    subst hr
    norm_num at hred16 ⊢
    exact hred16
  have hclog32 : Nat.clog 4 32 = 3 := by decide
  obtain ⟨hm32, _, henc32, hred32, _, _, _⟩ :=
    encH_isSystematicSingleIndelEncoder_of_length (n := 32) (by decide)
  have henc32' : IsSystematicSingleIndelEncoder 26 32 (encH 26 3 (by decide)) := by
    generalize h : Nat.clog 4 32 = r at hm32 henc32
    have hr : r = 3 := h.symm.trans hclog32
    subst hr
    exact henc32
  have hred32' : codeRedundancy 32 (Set.range (encH 26 3 (by decide))).ncard = 12 := by
    generalize h : Nat.clog 4 32 = r at hm32 hred32
    have hr : r = 3 := h.symm.trans hclog32
    subst hr
    norm_num at hred32 ⊢
    exact hred32
  have hclog11 : Nat.clog 4 11 = 2 := by decide
  have hsize36 : synthCodeSize 3 6 = 20 := example_synthCodeSize_3_6.2.2.2.2
  have hlog20 : Nat.log 2 20 = 4 := by decide
  obtain ⟨hencA, _, hredA⟩ := encABlock_of_params (n := 11) (ℓ := 2) (k := 3) (T := 40)
    (by decide) (by decide) (by decide) (by decide)
  have hencA' : IsSingleIndelSynthEncoder 8 11 40 (encABlock 2 4 3 6 2 (by decide)) := by
    generalize hr_eq : Nat.clog 4 11 = r at hencA
    have hr : r = 2 := hr_eq.symm.trans hclog11
    subst hr
    generalize hB_eq : (40 - 4 * (2 + 2 + 3)) / 2 = B at hencA
    have hB : B = 6 := hB_eq.symm.trans (by decide)
    subst hB
    generalize hm_eq : Nat.log 2 (synthCodeSize 3 6) = m at hencA
    have hm : m = 4 := hm_eq.symm.trans (by rw [hsize36]; exact hlog20)
    subst hm
    exact hencA
  have hcardA : (Set.range (encABlock 2 4 3 6 2 (by decide))).ncard = 256 := by
    rw [Set.ncard_range_of_injective hencA'.injective]
    simp
  have hredA' : codeRedundancy 11 (Set.range (encABlock 2 4 3 6 2 (by decide))).ncard = 14 := by
    generalize hr_eq : Nat.clog 4 11 = r at hredA
    have hr : r = 2 := hr_eq.symm.trans hclog11
    subst hr
    generalize hB_eq : (40 - 4 * (2 + 2 + 3)) / 2 = B at hredA
    have hB : B = 6 := hB_eq.symm.trans (by decide)
    subst hB
    generalize hm_eq : Nat.log 2 (synthCodeSize 3 6) = m at hredA
    have hm : m = 4 := hm_eq.symm.trans (by rw [hsize36]; exact hlog20)
    subst hm
    norm_num at hredA ⊢
    exact hredA
  exact ⟨henc16', hred16', henc32', hred32', hencA', hencA'.isIndelSynthesisCode, hcardA, hredA'⟩

end Papers.arxiv_2305_07274
