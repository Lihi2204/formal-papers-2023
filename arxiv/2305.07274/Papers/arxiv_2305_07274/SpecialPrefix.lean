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
public import «Papers».arxiv_2305_07274.BinaryCoding
public import «Papers».arxiv_2305_07274.GeneratingFunction
public import «Papers».arxiv_2305_07274.SystematicEncoder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Special Synthesis-Constrained Encoder/Decoder Definitions and Prefix Lemmas

This module defines the coordinatewise quaternary word complement `compWord`, the special
single-indel synthesis-constrained encoder `encB` (Algorithm `\ref{alg:constrainedencoder}`), the
special single-indel decoder `decB` (Algorithm `\ref{alg:constraineddecoder}`), the synthesis-time
bound `synthesisTime_encB_le` ($S(\bc) \le 2.5 n$), and the prefix, marker, and single-indel
differential-word lemmas used by `Papers/arxiv-2305.07274/SpecialEncoder.lean`.

## Main declarations

* `compWord`, `wordNorm_add_wordNorm_compWord`: coordinatewise quaternary complement
  $\overline{\bw} = (5 - w_1, \dots, 5 - w_k)$ and norm identity $\|w\| + \|\overline{w}\| = 5k$.
* `encB`, `encB_def`, `synthesisTime_encB_le`, `synthesisTime_encB_le_of_mul`: Algorithm
  `\ref{alg:constrainedencoder}` and synthesis-time bound $2 S(\bc) \le 5 n$.
* `decodeBPrefix`, `decB`, `decB_def`: prefix decoder and Algorithm `\ref{alg:constraineddecoder}`.

## Source correspondence

* `Deletion_Correcting_Codes_arxiv.tex` (`\label{subsec:special}`):
  * Algorithm `\ref{alg:constrainedencoder}` (lines 707–720): `compWord`, `encB`, `encB_def`.
  * Algorithm `\ref{alg:constraineddecoder}` (lines 724–737): `decodeBPrefix`, `decB`, `decB_def`.
  * Theorem `\ref{thm:constrainedencoder2.5}` (lines 740–750): `synthesisTime_encB_le`,
    `synthesisTime_encB_le_of_mul`.

## Formalization notes

See `Papers/arxiv-2305.07274/SpecialEncoder.lean` and `Papers/arxiv-2305.07274/README.md`
(`## Formalization Notes`) for the three boundary discrepancies in Algorithm
`\ref{alg:constraineddecoder}` (lines 724–737).
-/

@[expose] public section

namespace Papers.arxiv_2305_07274

/-! ### Coordinatewise word complement -/

/-- Coordinatewise complement $\overline{\bw} = (5 - w_1, \dots, 5 - w_k)$ of a quaternary word
`w : Fin k → Fin 4`. -/
def compWord {k : ℕ} (w : Fin k → Fin 4) : Fin k → Fin 4 :=
  fun i ↦ compSym (w i)

theorem compWord_def {k : ℕ} (w : Fin k → Fin 4) :
    compWord w = fun i ↦ compSym (w i) := rfl

@[simp]
theorem compWord_apply {k : ℕ} (w : Fin k → Fin 4) (i : Fin k) :
    compWord w i = compSym (w i) := rfl

@[simp]
theorem compWord_compWord {k : ℕ} (w : Fin k → Fin 4) :
    compWord (compWord w) = w := by
  ext i
  simp

/-- The sum of the $L_1$-norms of a quaternary word and its complement equals $5k$. -/
theorem wordNorm_add_wordNorm_compWord {k : ℕ} (w : Fin k → Fin 4) :
    wordNorm w + wordNorm (compWord w) = 5 * k := by
  rw [wordNorm_def, wordNorm_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      symVal (w i) + symVal (compWord w i) = 5 := fun i _ ↦ symVal_add_symVal_compSym (w i)
  rw [Finset.sum_congr rfl hterm]
  simp [Nat.mul_comm]

private lemma two_mul_wordNorm_ite_compWord {k : ℕ} (w : Fin k → Fin 4) :
    2 * wordNorm (if 5 * k < 2 * wordNorm w then compWord w else w) ≤ 5 * k := by
  have hsum := wordNorm_add_wordNorm_compWord w
  split_ifs with hlt <;> omega

/-! ### Special synthesis-constrained encoder ${\rm ENC}^\vB$ -/

/-- Step 2–3 systematic prefix differential word $\by' \in \Sigma^{m+1}$ of Algorithm
`\ref{alg:constrainedencoder}`. -/
def encBPrefixWord (m : ℕ) (x : Fin (2 * m) → ZMod 2) : Fin (m + 1) → Fin 4 :=
  let y : Fin m → Fin 4 := (wordQuatToBits m).symm x
  let y'₀ : Fin (m + 1) → Fin 4 := Fin.snoc (diffWord y) (0 : Fin 4)
  if 5 * (m + 1) < 2 * wordNorm y'₀ then compWord y'₀ else y'₀

/-- First $m + r + 4$ coordinates of ${\rm ENC}^\cH(D^{-1}(\by'))$ in Step 4 of Algorithm
`\ref{alg:constrainedencoder}`. -/
noncomputable def encHStep1 (m r : ℕ) (hm : 1 ≤ m) (u : Fin (m + 1) → Fin 4) :
    Fin (m + r + 4) → Fin 4 :=
  fun i ↦ encH (m + 1) r (by omega) u ⟨i.val, by omega⟩

/-- Uncomplemented differential word $D(\bz) \circ 1$ of length $m + r + 5$ in Step 5 of
Algorithm `\ref{alg:constrainedencoder}`. -/
noncomputable def encBSuffixRaw (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    Fin (m + r + 5) → Fin 4 :=
  Fin.snoc (diffWord (encHStep1 m r hm (invDiffWord (encBPrefixWord m x)))) (0 : Fin 4)

/-- Suffix norm $\sum_{j=m+2}^{n} z'_j$ in Step 6 of Algorithm `\ref{alg:constrainedencoder}`. -/
noncomputable def encBSuffixNorm (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) : ℕ :=
  ∑ j : Fin (r + 4), symVal (encBSuffixRaw m r hm x ⟨m + 1 + j.val, by omega⟩)

/-- Final differential codeword $\bz' \in \Sigma^{m+r+5}$ produced in Step 6 of Algorithm
`\ref{alg:constrainedencoder}`. -/
noncomputable def encBDiffWord (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    Fin (m + r + 5) → Fin 4 :=
  let z'₀ := encBSuffixRaw m r hm x
  let suffixNorm := encBSuffixNorm m r hm x
  fun i ↦ if m + 1 ≤ i.val ∧ 5 * (r + 4) < 2 * suffixNorm then compSym (z'₀ i) else z'₀ i

/-- Algorithm `\ref{alg:constrainedencoder}`: special single-indel correcting
synthesis-constrained encoder ${\rm ENC}^\vB$ mapping a binary word `x : Fin (2 * m) → ZMod 2`
(`1 ≤ m`) to a quaternary word of length `n = m + r + 5` with synthesis time at most `2.5 n`. -/
noncomputable def encB (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    Fin (m + r + 5) → Fin 4 :=
  invDiffWord (encBDiffWord m r hm x)

theorem encB_def (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    encB m r hm x =
      let y : Fin m → Fin 4 := (wordQuatToBits m).symm x
      let y'₀ : Fin (m + 1) → Fin 4 := Fin.snoc (diffWord y) (0 : Fin 4)
      let y' : Fin (m + 1) → Fin 4 :=
        if 5 * (m + 1) < 2 * wordNorm y'₀ then compWord y'₀ else y'₀
      let z : Fin (m + r + 4) → Fin 4 :=
        fun i ↦ encH (m + 1) r (by omega) (invDiffWord y') ⟨i.val, by omega⟩
      let z'₀ : Fin (m + r + 5) → Fin 4 := Fin.snoc (diffWord z) (0 : Fin 4)
      let suffixNorm : ℕ := ∑ j : Fin (r + 4), symVal (z'₀ ⟨m + 1 + j.val, by omega⟩)
      let z' : Fin (m + r + 5) → Fin 4 :=
        fun i ↦ if m + 1 ≤ i.val ∧ 5 * (r + 4) < 2 * suffixNorm then compSym (z'₀ i) else z'₀ i
      invDiffWord z' :=
  rfl

theorem diffWord_encHStep1_prefix (m r : ℕ) (hm : 1 ≤ m) (u : Fin (m + 1) → Fin 4)
    (i : Fin (m + 1)) :
    diffWord (encHStep1 m r hm u) ⟨i.val, by omega⟩ = diffWord u i := by
  rcases i with ⟨_ | k, hi⟩
  · have h0a : (⟨0, by omega⟩ : Fin (m + r + 4)) = 0 := rfl
    have h0b : (⟨0, hi⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0a, h0b, diffWord_zero, diffWord_zero]
    exact encH_castAdd (m + 1) r (by omega) u ⟨0, hi⟩
  · have hs1 : (⟨k + 1, by omega⟩ : Fin (m + r + 4)) = (⟨k, by omega⟩ : Fin (m + r + 3)).succ := rfl
    have hs2 : (⟨k + 1, hi⟩ : Fin (m + 1)) = (⟨k, by omega⟩ : Fin m).succ := rfl
    rw [hs1, hs2, diffWord_succ, diffWord_succ]
    dsimp only [encHStep1, Fin.castSucc_mk, Fin.val_succ]
    have h1 : (⟨k + 1, by omega⟩ : Fin (m + 1 + r + 3)) =
        Fin.castAdd (r + 3) (⟨k, by omega⟩ : Fin m).succ := rfl
    have h2 : (⟨k, by omega⟩ : Fin (m + 1 + r + 3)) =
        Fin.castAdd (r + 3) (⟨k, by omega⟩ : Fin m).castSucc := rfl
    have hcast_u : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
    rw [h1, h2, encH_castAdd, encH_castAdd, hcast_u]

theorem encBSuffixRaw_lt (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2)
    (i : Fin (m + 1)) :
    encBSuffixRaw m r hm x ⟨i.val, by omega⟩ = encBPrefixWord m x i := by
  dsimp only [encBSuffixRaw]
  have hidx : (⟨i.val, by omega⟩ : Fin (m + r + 5)) =
      (⟨i.val, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc, diffWord_encHStep1_prefix, diffWord_invDiffWord]

theorem encBDiffWord_lt (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2)
    (i : Fin (m + 1)) :
    encBDiffWord m r hm x ⟨i.val, by omega⟩ = encBPrefixWord m x i := by
  dsimp only [encBDiffWord]
  have hnot : ¬ (m + 1 ≤ i.val) := by omega
  simp [hnot, encBSuffixRaw_lt]

/-- Synthesis-time bound for ${\rm ENC}^\vB$: `2 * synthesisTime (encB m r hm x) ≤ 5 * (m + r + 5)`
(i.e. $S(\bc) \le 2.5 n$). -/
theorem synthesisTime_encB_le (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    2 * synthesisTime (encB m r hm x) ≤ 5 * (m + r + 5) := by
  rw [synthesisTime_eq_wordNorm_diffWord]
  have hdiff : diffWord (encB m r hm x) = encBDiffWord m r hm x := by
    dsimp only [encB]
    exact diffWord_invDiffWord _
  rw [hdiff, wordNorm_def]
  have hsplit :
      (∑ i : Fin (m + r + 5), symVal (encBDiffWord m r hm x i)) =
        (∑ i : Fin (m + 1), symVal (encBDiffWord m r hm x ⟨i.val, by omega⟩)) +
          ∑ j : Fin (r + 4), symVal (encBDiffWord m r hm x ⟨m + 1 + j.val, by omega⟩) := by
    have hassoc : m + r + 5 = (m + 1) + (r + 4) := by omega
    let e : Fin ((m + 1) + (r + 4)) ≃ Fin (m + r + 5) := finCongr hassoc.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  rw [hsplit]
  have hpref_sum :
      (∑ i : Fin (m + 1), symVal (encBDiffWord m r hm x ⟨i.val, by omega⟩)) =
        wordNorm (encBPrefixWord m x) := by
    rw [wordNorm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [encBDiffWord_lt]
  have hpref_le : 2 * wordNorm (encBPrefixWord m x) ≤ 5 * (m + 1) := by
    dsimp only [encBPrefixWord]
    exact two_mul_wordNorm_ite_compWord _
  set s := encBSuffixNorm m r hm x
  have hsuff_le :
      2 * (∑ j : Fin (r + 4), symVal (encBDiffWord m r hm x ⟨m + 1 + j.val, by omega⟩)) ≤
        5 * (r + 4) := by
    by_cases hcomp : 5 * (r + 4) < 2 * s
    · have hsum_comp :
          (∑ j : Fin (r + 4), symVal (encBDiffWord m r hm x ⟨m + 1 + j.val, by omega⟩)) + s =
            5 * (r + 4) := by
        dsimp only [s, encBSuffixNorm]
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (r + 4))),
            symVal (encBDiffWord m r hm x ⟨m + 1 + j.val, by omega⟩) +
              symVal (encBSuffixRaw m r hm x ⟨m + 1 + j.val, by omega⟩) = 5 := by
          intro j _
          dsimp only [encBDiffWord]
          dsimp only [s] at hcomp
          have hge : m + 1 ≤ m + 1 + j.val := by omega
          simp only [hge, hcomp, and_self, ↓reduceIte]
          rw [Nat.add_comm]
          exact symVal_add_symVal_compSym _
        rw [Finset.sum_congr rfl hterm]
        simp [Nat.mul_comm]
      omega
    · have hsum_eq :
          (∑ j : Fin (r + 4), symVal (encBDiffWord m r hm x ⟨m + 1 + j.val, by omega⟩)) = s := by
        dsimp only [s, encBSuffixNorm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [encBDiffWord]
        have hnot : ¬ (m + 1 ≤ m + 1 + j.val ∧ 5 * (r + 4) < 2 * encBSuffixNorm m r hm x) := by
          intro h
          exact hcomp h.2
        rw [ite_eq_right (fun h ↦ absurd h hnot)]
      omega
  omega

/-- If `5 * (m + r + 5) ≤ 2 * T` (i.e. $T \ge 2.5 n$), every codeword produced by ${\rm ENC}^\vB$
has synthesis time at most `T`. -/
theorem synthesisTime_encB_le_of_mul {m r T : ℕ} (hm : 1 ≤ m)
    (hT : 5 * (m + r + 5) ≤ 2 * T) (x : Fin (2 * m) → ZMod 2) :
    synthesisTime (encB m r hm x) ≤ T := by
  have h := synthesisTime_encB_le m r hm x
  omega

/-! ### Special single-indel decoder ${\rm DEC}^\vB$ -/

/-- Prefix decoder recovering a `2 * m`-bit message from the `m + 1`-symbol systematic prefix
$D^{-1}(\by')$ by undoing the optional complement in Step 3 of Algorithm
`\ref{alg:constrainedencoder}`. -/
def decodeBPrefix (m : ℕ) (u : Fin (m + 1) → Fin 4) : Fin (2 * m) → ZMod 2 :=
  let y' := diffWord u
  let y'' := if y' (Fin.last m) = 3 then compWord y' else y'
  wordQuatToBits m (invDiffWord (Fin.init y''))

theorem decodeBPrefix_def (m : ℕ) (u : Fin (m + 1) → Fin 4) :
    decodeBPrefix m u =
      let y' := diffWord u
      let y'' := if y' (Fin.last m) = 3 then compWord y' else y'
      wordQuatToBits m (invDiffWord (Fin.init y'')) :=
  rfl

/-- Algorithm `\ref{alg:constraineddecoder}`: single-indel decoder ${\rm DEC}^\vB$ for
${\rm ENC}^\vB$ on received words `w : List (Fin 4)` of length `m + r + 5` (no error),
`m + r + 4` (one deletion), or `m + r + 6` (one insertion). -/
noncomputable def decB (m r : ℕ) (hm : 1 ≤ m) (w : List (Fin 4)) : Fin (2 * m) → ZMod 2 :=
  if h0 : w.length = m + r + 5 then
    decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
  else if h1 : w.length = m + r + 4 then
    let d := diffWord (fun i : Fin (m + r + 4) ↦ w[i.val]'(by omega))
    if (d ⟨m, by omega⟩, d ⟨m + 1, by omega⟩) ∈
        ({(1, 3), (2, 3), (2, 0), (3, 0)} : Finset (Fin 4 × Fin 4)) then
      let d' : Fin (m + r + 4) → Fin 4 := fun j ↦
        if j.val = m ∧ d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0 then
          2
        else if m ≤ j.val ∧ d ⟨m + 1, by omega⟩ = 0 then
          compSym (d j)
        else
          d j
      let u := decH (m + 1) r (by omega) (List.ofFn (invDiffWord (Fin.init d')))
      decodeBPrefix m u
    else
      decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
  else if h2 : w.length = m + r + 6 then
    let d := diffWord (fun i : Fin (m + r + 6) ↦ w[i.val]'(by omega))
    if w[m + 1]'(by omega) ≠ w[m + 2]'(by omega) ∧
        (d ⟨m + 2, by omega⟩, d ⟨m + 3, by omega⟩) ∈
          ({(1, 3), (2, 0)} : Finset (Fin 4 × Fin 4)) then
      let d' : Fin (m + r + 6) → Fin 4 := fun j ↦
        if m + 2 ≤ j.val ∧ d (Fin.last (m + r + 5)) = 3 then compSym (d j) else d j
      let u := decH (m + 1) r (by omega) (List.ofFn (invDiffWord (Fin.init d')))
      decodeBPrefix m u
    else
      decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
  else
    0

theorem decB_def (m r : ℕ) (hm : 1 ≤ m) (w : List (Fin 4)) :
    decB m r hm w =
      if h0 : w.length = m + r + 5 then
        decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
      else if h1 : w.length = m + r + 4 then
        let d := diffWord (fun i : Fin (m + r + 4) ↦ w[i.val]'(by omega))
        if (d ⟨m, by omega⟩, d ⟨m + 1, by omega⟩) ∈
            ({(1, 3), (2, 3), (2, 0), (3, 0)} : Finset (Fin 4 × Fin 4)) then
          let d' : Fin (m + r + 4) → Fin 4 := fun j ↦
            if j.val = m ∧ d ⟨m, by omega⟩ = 3 ∧ d ⟨m + 1, by omega⟩ = 0 then
              2
            else if m ≤ j.val ∧ d ⟨m + 1, by omega⟩ = 0 then
              compSym (d j)
            else
              d j
          let u := decH (m + 1) r (by omega) (List.ofFn (invDiffWord (Fin.init d')))
          decodeBPrefix m u
        else
          decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
      else if h2 : w.length = m + r + 6 then
        let d := diffWord (fun i : Fin (m + r + 6) ↦ w[i.val]'(by omega))
        if w[m + 1]'(by omega) ≠ w[m + 2]'(by omega) ∧
            (d ⟨m + 2, by omega⟩, d ⟨m + 3, by omega⟩) ∈
              ({(1, 3), (2, 0)} : Finset (Fin 4 × Fin 4)) then
          let d' : Fin (m + r + 6) → Fin 4 := fun j ↦
            if m + 2 ≤ j.val ∧ d (Fin.last (m + r + 5)) = 3 then compSym (d j) else d j
          let u := decH (m + 1) r (by omega) (List.ofFn (invDiffWord (Fin.init d')))
          decodeBPrefix m u
        else
          decodeBPrefix m (fun i : Fin (m + 1) ↦ w[i.val]'(by omega))
      else
        0 :=
  rfl

/-! ### Prefix, marker, and single-indel differential-word lemmas -/

theorem compSym_values :
    compSym 0 = 3 ∧ compSym 1 = 2 ∧ compSym 2 = 1 ∧ compSym 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [← symVal_inj, symVal_compSym, symVal_def, symVal_def]; norm_num)

theorem encBPrefixWord_last (m : ℕ) (x : Fin (2 * m) → ZMod 2) :
    encBPrefixWord m x (Fin.last m) =
      if 5 * (m + 1) < 2 * wordNorm (Fin.snoc (diffWord ((wordQuatToBits m).symm x)) 0) then
        3
      else
        0 := by
  dsimp only [encBPrefixWord]
  split_ifs <;> simp [Fin.snoc_last, compSym_values]

theorem decodeBPrefix_invDiffWord_encBPrefixWord (m : ℕ) (x : Fin (2 * m) → ZMod 2) :
    decodeBPrefix m (invDiffWord (encBPrefixWord m x)) = x := by
  dsimp only [decodeBPrefix]
  rw [diffWord_invDiffWord, encBPrefixWord_last]
  by_cases hlt :
      5 * (m + 1) < 2 * wordNorm (Fin.snoc (diffWord ((wordQuatToBits m).symm x)) 0)
  · simp only [hlt, ↓reduceIte]
    have heq : encBPrefixWord m x =
        compWord (Fin.snoc (diffWord ((wordQuatToBits m).symm x)) 0) := by
      dsimp only [encBPrefixWord]
      simp [hlt]
    rw [heq, compWord_compWord, Fin.init_snoc, invDiffWord_diffWord,
      (wordQuatToBits m).apply_symm_apply]
  · have h03 : ¬ ((0 : Fin 4) = 3) := by decide
    simp only [hlt, h03, ↓reduceIte]
    have heq : encBPrefixWord m x = Fin.snoc (diffWord ((wordQuatToBits m).symm x)) 0 := by
      dsimp only [encBPrefixWord]
      simp [hlt]
    rw [heq, Fin.init_snoc, invDiffWord_diffWord, (wordQuatToBits m).apply_symm_apply]

theorem encBSuffixRaw_pos_m1 (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    encBSuffixRaw m r hm x ⟨m + 1, by omega⟩ = 1 := by
  dsimp only [encBSuffixRaw]
  have hidx : (⟨m + 1, by omega⟩ : Fin (m + r + 5)) =
      (⟨m + 1, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]
  have hstep : (⟨m + 1, by omega⟩ : Fin (m + r + 4)) =
      (⟨m, by omega⟩ : Fin (m + r + 3)).succ := rfl
  rw [hstep, diffWord_succ]
  dsimp only [encHStep1, Fin.castSucc_mk, Fin.val_succ]
  have h1 : (⟨m + 1, by omega⟩ : Fin (m + 1 + r + 3)) = ⟨m + 1, by omega⟩ := rfl
  have h2 : (⟨m, by omega⟩ : Fin (m + 1 + r + 3)) =
      Fin.castAdd (r + 3) (Fin.last m) := rfl
  rw [h1, h2, encH_pos_m, encH_castAdd, shiftMod4_symVal_shiftMod4_sub]
  have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; dsimp
  rw [hlast_eq]
  have hsub : (symVal (invDiffWord (encBPrefixWord m x) (Fin.last m)) : ℤ) + 2 -
      (symVal (invDiffWord (encBPrefixWord m x) (Fin.last m)) : ℤ) = 2 := by ring
  rw [hsub]
  decide

theorem encBSuffixRaw_pos_m2 (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    encBSuffixRaw m r hm x ⟨m + 2, by omega⟩ = 3 := by
  dsimp only [encBSuffixRaw]
  have hidx : (⟨m + 2, by omega⟩ : Fin (m + r + 5)) =
      (⟨m + 2, by omega⟩ : Fin (m + r + 4)).castSucc := rfl
  rw [hidx, Fin.snoc_castSucc]
  have hstep : (⟨m + 2, by omega⟩ : Fin (m + r + 4)) =
      (⟨m + 1, by omega⟩ : Fin (m + r + 3)).succ := rfl
  rw [hstep, diffWord_succ]
  dsimp only [encHStep1, Fin.castSucc_mk, Fin.val_succ]
  have h1 : (⟨m + 2, by omega⟩ : Fin (m + 1 + r + 3)) = ⟨(m + 1) + 1, by omega⟩ := rfl
  have h2 : (⟨m + 1, by omega⟩ : Fin (m + 1 + r + 3)) = ⟨m + 1, by omega⟩ := rfl
  rw [h1, h2, encH_pos_m_add_one, encH_pos_m]
  have hm_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; dsimp
  rw [hm_eq]
  have hsub :
      (symVal (shiftMod4
          ((symVal (invDiffWord (encBPrefixWord m x) (Fin.last m)) : ℤ) + 2)) : ℤ) -
        (symVal (shiftMod4
          ((symVal (invDiffWord (encBPrefixWord m x) (Fin.last m)) : ℤ) + 2)) : ℤ) = 0 := by
    ring
  rw [hsub]
  decide

theorem encBDiffWord_markers (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    (encBDiffWord m r hm x ⟨m + 1, by omega⟩, encBDiffWord m r hm x ⟨m + 2, by omega⟩) =
      if 5 * (r + 4) < 2 * encBSuffixNorm m r hm x then (2, 0) else (1, 3) := by
  dsimp only [encBDiffWord]
  have h1 : m + 1 ≤ m + 1 := le_rfl
  have h2 : m + 1 ≤ m + 2 := by omega
  simp only [h1, h2, true_and, encBSuffixRaw_pos_m1, encBSuffixRaw_pos_m2]
  split_ifs <;> simp [compSym_values]

theorem encBDiffWord_markers_mem (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    (encBDiffWord m r hm x ⟨m + 1, by omega⟩, encBDiffWord m r hm x ⟨m + 2, by omega⟩) ∈
      ({(1, 3), (2, 0)} : Finset (Fin 4 × Fin 4)) := by
  rw [encBDiffWord_markers]
  split_ifs <;> decide

theorem encBDiffWord_uncomp_suffix (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2)
    (j : Fin (m + r + 5)) (hj : m + 1 ≤ j.val) :
    (if encBDiffWord m r hm x ⟨m + 1, by omega⟩ = 2 then
      compSym (encBDiffWord m r hm x j)
    else
      encBDiffWord m r hm x j) = encBSuffixRaw m r hm x j := by
  have hm1 : encBDiffWord m r hm x ⟨m + 1, by omega⟩ =
      if 5 * (r + 4) < 2 * encBSuffixNorm m r hm x then 2 else 1 := by
    have h := congrArg Prod.fst (encBDiffWord_markers m r hm x)
    split_ifs at h ⊢ <;> exact h
  dsimp only [encBDiffWord] at hm1 ⊢
  simp only [hm1, hj, true_and]
  by_cases hc : 5 * (r + 4) < 2 * encBSuffixNorm m r hm x <;> simp [hc]

theorem encB_prefix (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) (i : Fin (m + 1)) :
    encB m r hm x ⟨i.val, by omega⟩ = invDiffWord (encBPrefixWord m x) i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    dsimp only [encB]
    have h0a : (⟨0, by omega⟩ : Fin (m + r + 5)) = 0 := rfl
    have h0b : (⟨0, hk⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0a, h0b, invDiffWord_zero, invDiffWord_zero]
    exact encBDiffWord_lt m r hm x ⟨0, hk⟩
  | succ k ih =>
    dsimp only [encB]
    have h1 : (⟨k + 1, by omega⟩ : Fin (m + r + 5)) =
        (⟨k, by omega⟩ : Fin (m + r + 4)).succ := rfl
    have h2 : (⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, by omega⟩ : Fin m).succ := rfl
    rw [h1, h2, invDiffWord_succ, invDiffWord_succ]
    have hcast1 : (⟨k, by omega⟩ : Fin (m + r + 4)).castSucc = ⟨k, by omega⟩ := rfl
    have hcast2 : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
    rw [hcast1, hcast2]
    have hih : encB m r hm x ⟨k, by omega⟩ = invDiffWord (encBPrefixWord m x) ⟨k, by omega⟩ :=
      ih (by omega)
    dsimp only [encB] at hih
    have hsucc_eq : (⟨k, by omega⟩ : Fin (m + r + 4)).succ = ⟨k + 1, by omega⟩ := rfl
    have h2' : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
    rw [hih, hsucc_eq, h2', encBDiffWord_lt m r hm x ⟨k + 1, hk⟩]

theorem encB_eq_encHStep1_prefix (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2)
    (i : Fin (m + 1)) :
    encB m r hm x ⟨i.val, by omega⟩ =
      encHStep1 m r hm (invDiffWord (encBPrefixWord m x)) ⟨i.val, by omega⟩ := by
  rw [encB_prefix]
  dsimp only [encHStep1]
  have hidx : (⟨i.val, by omega⟩ : Fin (m + 1 + r + 3)) = Fin.castAdd (r + 3) i := rfl
  rw [hidx, encH_castAdd]

theorem encB_m1_ne_m2 (m r : ℕ) (hm : 1 ≤ m) (x : Fin (2 * m) → ZMod 2) :
    encB m r hm x ⟨m + 1, by omega⟩ ≠ encB m r hm x ⟨m, by omega⟩ := by
  have hm1 : (⟨m + 1, by omega⟩ : Fin (m + r + 5)) =
      (⟨m, by omega⟩ : Fin (m + r + 4)).succ := rfl
  have hdiff : diffWord (encB m r hm x) ⟨m + 1, by omega⟩ =
      encBDiffWord m r hm x ⟨m + 1, by omega⟩ := by
    dsimp only [encB]
    rw [diffWord_invDiffWord]
  rw [hm1, diffWord_succ] at hdiff
  have hcast : (⟨m, by omega⟩ : Fin (m + r + 4)).castSucc = ⟨m, by omega⟩ := rfl
  rw [hcast, ← hm1] at hdiff
  intro heq
  rw [heq] at hdiff
  have hsub : (symVal (encB m r hm x ⟨m, by omega⟩) : ℤ) -
      (symVal (encB m r hm x ⟨m, by omega⟩) : ℤ) = 0 := by ring
  rw [hsub] at hdiff
  have hmarkers := encBDiffWord_markers m r hm x
  have hfst := congrArg Prod.fst hmarkers
  dsimp only at hfst
  rw [hfst] at hdiff
  split_ifs at hdiff <;>
    { have hv := congrArg Fin.val hdiff; rw [shiftMod4_val] at hv; norm_num at hv }

theorem singleInsdelStep_insert_list {α : Type*} (u : List α) {p : ℕ} (hp : p ≤ u.length)
    (a : α) :
    SingleInsdelStep u (u.take p ++ [a] ++ u.drop p) := by
  induction p generalizing u with
  | zero => simpa using SingleInsdelStep.insert a u
  | succ p ih =>
    cases u with
    | nil => simp at hp
    | cons b u' =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hp
      simpa using SingleInsdelStep.cons b (ih u' hp)

theorem singleInsdelStep_delete_list {α : Type*} (u : List α) {p : ℕ} (hp : p < u.length) :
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

theorem singleInsdelStep_cases {α : Type*} {u v : List α}
    (h : SingleInsdelStep u v) :
    (∃ (p : ℕ) (_ : p ≤ u.length) (a : α), v = u.take p ++ [a] ++ u.drop p) ∨
      (∃ (p : ℕ) (_ : p < u.length), v = u.take p ++ u.drop (p + 1)) := by
  induction h with
  | delete a u => exact Or.inr ⟨0, by simp, rfl⟩
  | insert a u => exact Or.inl ⟨0, Nat.zero_le _, a, rfl⟩
  | cons b _ ih =>
    rcases ih with ⟨p, hp, a, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨p + 1, by simp [hp], a, rfl⟩
    · exact Or.inr ⟨p + 1, by simp [hp], rfl⟩

theorem list_ofFn_encHStep1 {m r : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → Fin 4) :
    List.ofFn (encHStep1 m r hm u) = List.ofFn (encH (m + 1) r (by omega) u) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, encHStep1]

theorem diffWord_delete_elem {N : ℕ} (c : Fin (N + 1) → Fin 4) {p : ℕ} (hp : p < N + 1)
    (w : Fin N → Fin 4)
    (hw : ∀ i : Fin N, w i = if i.val < p then c ⟨i.val, by omega⟩ else c ⟨i.val + 1, by omega⟩)
    (i : Fin N) :
    diffWord w i =
      if hlt : i.val < p then
        diffWord c ⟨i.val, by omega⟩
      else if heq : i.val = p then
        if hp0 : p = 0 then
          c ⟨1, by omega⟩
        else
          shiftMod4 ((symVal (diffWord c ⟨p, hp⟩) : ℤ) +
            (symVal (diffWord c ⟨p + 1, by omega⟩) : ℤ))
      else
        diffWord c ⟨i.val + 1, by omega⟩ := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ M =>
    rcases i with ⟨_ | k, hi⟩
    · have h0' : (⟨0, hi⟩ : Fin (M + 1)) = 0 := rfl
      rw [h0', diffWord_zero, hw 0]
      simp only [Fin.val_zero]
      by_cases h0 : (0 : ℕ) < p
      · simp only [h0, ↓reduceIte, ↓reduceDIte]
        have h0'' : (⟨0, by omega⟩ : Fin (M + 2)) = 0 := rfl
        rw [h0'', diffWord_zero]
      · have hp0 : p = 0 := by omega
        subst hp0
        simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
    · have hsucc : (⟨k + 1, hi⟩ : Fin (M + 1)) = (⟨k, by omega⟩ : Fin M).succ := rfl
      rw [hsucc, diffWord_succ]
      have hcast : (⟨k, by omega⟩ : Fin M).castSucc = ⟨k, by omega⟩ := rfl
      rw [hcast, hw (⟨k, by omega⟩ : Fin M).succ, hw ⟨k, by omega⟩]
      dsimp only [Fin.val_succ, Fin.val_mk]
      by_cases hlt1 : k + 1 < p
      · have hlt0 : k < p := by omega
        simp only [hlt1, hlt0, ↓reduceIte, ↓reduceDIte]
        have hs1 : (⟨k + 1, by omega⟩ : Fin (M + 2)) = (⟨k, by omega⟩ : Fin (M + 1)).succ := rfl
        rw [hs1, diffWord_succ]
        rfl
      · by_cases heq1 : k + 1 = p
        · have hlt0 : k < p := by omega
          have hp0 : p ≠ 0 := by omega
          subst heq1
          simp only [lt_self_iff_false, hlt0, hp0, ↓reduceIte, ↓reduceDIte]
          have hs1 : (⟨k + 1, hp⟩ : Fin (M + 2)) = (⟨k, by omega⟩ : Fin (M + 1)).succ := rfl
          have hs2 : (⟨k + 1 + 1, by omega⟩ : Fin (M + 2)) =
              (⟨k + 1, by omega⟩ : Fin (M + 1)).succ := rfl
          rw [hs1, hs2, diffWord_succ, diffWord_succ]
          have hcast1 : (⟨k, by omega⟩ : Fin (M + 1)).castSucc = ⟨k, by omega⟩ := rfl
          have hcast2 : (⟨k + 1, by omega⟩ : Fin (M + 1)).castSucc = ⟨k + 1, by omega⟩ := rfl
          rw [hcast1, hcast2]
          refine shiftMod4_congr ?_
          have hmod := Int.ModEq.add
            (symVal_shiftMod4_modEq
              ((symVal (c (⟨k, by omega⟩ : Fin (M + 1)).succ) : ℤ) -
                (symVal (c (⟨k, by omega⟩ : Fin (M + 2))) : ℤ)))
            (symVal_shiftMod4_modEq
              ((symVal (c (⟨k + 1, hi⟩ : Fin (M + 1)).succ) : ℤ) -
                (symVal (c ⟨k + 1, hp⟩) : ℤ)))
          simp only [Fin.succ_mk] at hmod ⊢
          refine Int.ModEq.trans ?_ hmod.symm
          have hring :
              (symVal (c (⟨k + 1, by omega⟩ : Fin (M + 2))) : ℤ) -
                (symVal (c (⟨k, by omega⟩ : Fin (M + 2))) : ℤ) +
              ((symVal (c (⟨k + 2, by omega⟩ : Fin (M + 2))) : ℤ) -
                (symVal (c ⟨k + 1, hp⟩) : ℤ)) =
              (symVal (c (⟨k + 2, by omega⟩ : Fin (M + 2))) : ℤ) -
                (symVal (c (⟨k, by omega⟩ : Fin (M + 2))) : ℤ) := by ring
          rw [hring]
        · have hnot0 : ¬ (k < p) := by omega
          simp only [hlt1, heq1, hnot0, ↓reduceIte, ↓reduceDIte]
          have hs2 : (⟨k + 1 + 1, by omega⟩ : Fin (M + 2)) =
              (⟨k + 1, by omega⟩ : Fin (M + 1)).succ := rfl
          rw [hs2, diffWord_succ]
          rfl

theorem diffWord_insert_elem {N : ℕ} (c : Fin N → Fin 4) {p : ℕ} (hp : p ≤ N) (a : Fin 4)
    (w : Fin (N + 1) → Fin 4)
    (hw : ∀ i : Fin (N + 1), w i =
      if hlt : i.val < p then c ⟨i.val, by omega⟩
      else if heq : i.val = p then a
      else c ⟨i.val - 1, by have := i.isLt; omega⟩)
    (i : Fin (N + 1)) :
    diffWord w i =
      if hlt : i.val < p then
        diffWord c ⟨i.val, by have := i.isLt; omega⟩
      else if heq : i.val = p then
        if hp0 : p = 0 then
          a
        else
          shiftMod4 ((symVal a : ℤ) - (symVal (c ⟨p - 1, by omega⟩) : ℤ))
      else if heq1 : i.val = p + 1 then
        shiftMod4 ((symVal (c ⟨p, by omega⟩) : ℤ) - (symVal a : ℤ))
      else
        diffWord c ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  cases N with
  | zero =>
    rcases i with ⟨_ | k, hi⟩
    · have hp0 : p = 0 := by omega
      subst hp0
      have h0' : (⟨0, hi⟩ : Fin 1) = 0 := rfl
      rw [h0', diffWord_zero, hw 0]
      simp
    · omega
  | succ M =>
    rcases i with ⟨_ | k, hi⟩
    · have h0' : (⟨0, hi⟩ : Fin (M + 2)) = 0 := rfl
      rw [h0', diffWord_zero, hw 0]
      simp only [Fin.val_zero]
      by_cases h0 : (0 : ℕ) < p
      · simp only [h0, ↓reduceDIte]
        have h0'' : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := rfl
        rw [h0'', diffWord_zero]
      · have hp0 : p = 0 := by omega
        subst hp0
        simp only [lt_self_iff_false, ↓reduceDIte]
    · have hsucc : (⟨k + 1, hi⟩ : Fin (M + 2)) = (⟨k, by omega⟩ : Fin (M + 1)).succ := rfl
      rw [hsucc, diffWord_succ]
      have hcast : (⟨k, by omega⟩ : Fin (M + 1)).castSucc = ⟨k, by omega⟩ := rfl
      rw [hcast, hw (⟨k, by omega⟩ : Fin (M + 1)).succ, hw ⟨k, by omega⟩]
      dsimp only [Fin.val_succ, Fin.val_mk]
      by_cases hlt1 : k + 1 < p
      · have hlt0 : k < p := by omega
        simp only [hlt1, hlt0, ↓reduceDIte]
        have hs1 : (⟨k + 1, by omega⟩ : Fin (M + 1)) = (⟨k, by omega⟩ : Fin M).succ := rfl
        rw [hs1, diffWord_succ]
        rfl
      · by_cases heq1 : k + 1 = p
        · have hlt0 : k < p := by omega
          have hp0 : p ≠ 0 := by omega
          subst heq1
          simp only [lt_self_iff_false, hlt0, hp0, ↓reduceDIte]
          congr 2
        · by_cases heq2 : k + 1 = p + 1
          · have hnot0 : ¬ (k < p) := by omega
            have heq0 : k = p := by omega
            subst heq0
            have hnot_lt : ¬ (k + 1 < k) := by omega
            have hnot_eq : ¬ (k + 1 = k) := by omega
            simp only [hnot_lt, hnot_eq, hnot0, ↓reduceDIte]
            congr 2
          · have hnot0 : ¬ (k < p) := by omega
            have hneq0 : ¬ (k = p) := by omega
            simp only [hlt1, heq1, heq2, hnot0, hneq0, ↓reduceDIte]
            have hs1 : (⟨k + 1 - 1, by omega⟩ : Fin (M + 1)) =
                (⟨k - 1, by omega⟩ : Fin M).succ := by
              ext; dsimp; omega
            rw [hs1, diffWord_succ]
            congr 2

end Papers.arxiv_2305_07274
