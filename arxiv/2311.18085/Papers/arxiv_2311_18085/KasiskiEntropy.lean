module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubham Gandhi, Om Khare, Mihika Dravid,
   Mihika Sanghvi, Sunil Mane, Aadesh Gajaralwar, Saloni Gandhi, "Leveraging a Randomized Key
   Matrix to Enhance the Security of Symmetric Substitution Ciphers", arXiv:2311.18085,
   https://arxiv.org/abs/2311.18085. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2311_18085.CipherCorrectness

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kasiski Periodicity Analysis and Shannon Entropy Analysis

This module formalizes the mathematical content of Section IV-F (Kasiski analysis,
`main.tex:267-281`) and Section IV-G (Shannon entropy analysis, Eq. (2), `main.tex:283-301`) of
Gandhi et al. (`arXiv:2311.18085`), directly reusing `Cslib.Probability.PMF.entropy` from
`CslibFrontier.Probability.Entropy`.

## Main definitions

- `Papers.arxiv_2311_18085.listGcd`: greatest common divisor of a list of natural numbers.
- `Papers.arxiv_2311_18085.distancesFromFirst`: Kasiski distances from the first occurrence
  position (`main.tex:278`).
- `Papers.arxiv_2311_18085.paperKasiskiPositions`: the exact 16 occurrence positions of `'4'`
  reported in §4.6 (`main.tex:278`).
- `Papers.arxiv_2311_18085.shannonEntropy`: alias for `Cslib.Probability.PMF.entropy`, matching
  Eq. (2) (`main.tex:289`).

## Main results

- `Papers.arxiv_2311_18085.encryptList_repeated_char_block_distance` and
  `kasiski_aligned_blocks_gcd_dvd`: repeated plaintext characters always produce identical
  `k`-character ciphertext blocks at offsets whose spacing and GCD are divisible by `k`.
- `Papers.arxiv_2311_18085.paperKasiskiDistances_eq`, `paperKasiskiGcd_eq_one`, and
  `asciiKeyMatrix_singleChar_kasiski_gcd_one`: exact verification of the paper's §4.6 Kasiski
  computation (`GCD = 1 ≠ 6`) and an explicit constructive witness on `asciiKeyMatrix` explaining
  why single-character occurrence distances need not be multiples of `k`.
- `Papers.arxiv_2311_18085.shannonEntropy_eq_neg_sum_log2`: exact equivalence between
  `Cslib.Probability.PMF.entropy` and Eq. (2) (`-\sum_i P(x_i) \log_2 P(x_i)`).
- `Papers.arxiv_2311_18085.shannonEntropy_substBlock_eq` and `shannonEntropy_encryptBlocks_eq`:
  fixed-key block encryption preserves block-level Shannon entropy.
- `Papers.arxiv_2311_18085.shannonEntropy_cyclic_substBlock_uniform`: under a uniform random key,
  each single-character cyclic RKM ciphertext block achieves the maximum entropy `k * log₂ r`.
- `Papers.arxiv_2311_18085.ascii94_log2_gt_paper_entropy`,
  `ascii95_log2_gt_paper_entropy`, and `ascii95_entropy_lt_bound`: rigorous bounds placing the
  paper's §4.7 empirical entropy `6.495` strictly below both `log₂ 94` and `log₂ 95 < 46 / 7`.
-/

public section

namespace Papers.arxiv_2311_18085

open Cslib.Probability.PMF

/-! ### Part 1: Kasiski Periodicity and §4.6 Verification -/

/-- Greatest common divisor of a list of natural numbers (with `listGcd [] = 0`). -/
def listGcd (xs : List ℕ) : ℕ :=
  xs.foldr Nat.gcd 0

/-- `listGcd` of the empty list is `0`. -/
@[simp]
theorem listGcd_nil : listGcd [] = 0 := by
  rfl

/-- Cons recursion equation for `listGcd`. -/
@[simp]
theorem listGcd_cons (a : ℕ) (xs : List ℕ) : listGcd (a :: xs) = Nat.gcd a (listGcd xs) := by
  rfl

/-- `d` divides `listGcd xs` if and only if `d` divides every element of `xs`. -/
theorem dvd_listGcd_iff {d : ℕ} {xs : List ℕ} :
    d ∣ listGcd xs ↔ ∀ x ∈ xs, d ∣ x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [listGcd_cons, Nat.dvd_gcd_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- `listGcd xs` divides every element of `xs`. -/
theorem listGcd_dvd_of_mem {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : listGcd xs ∣ x :=
  dvd_listGcd_iff.mp dvd_rfl x hx

/-- Distances from the first occurrence position, matching the Kasiski procedure in §4.6
(`main.tex:278`). -/
def distancesFromFirst : List ℕ → List ℕ
  | [] => []
  | p₀ :: ps => ps.map (· - p₀)

/-- `distancesFromFirst` on the empty list is empty. -/
@[simp]
theorem distancesFromFirst_nil : distancesFromFirst [] = [] := by
  rfl

/-- `distancesFromFirst` on a nonempty list subtracts the first element from each later element. -/
@[simp]
theorem distancesFromFirst_cons (p₀ : ℕ) (ps : List ℕ) :
    distancesFromFirst (p₀ :: ps) = ps.map (· - p₀) := by
  rfl

/-- For any key matrix and key of length `k`, the length-`k` ciphertext slice starting at offset
`k * i` is exactly the substitution block of plaintext symbol `m[i]`. -/
theorem encryptList_block_slice_eq {r c k : ℕ} {α : Type*} (M : KeyMatrix r c α)
    (key : RowKey r k) (m : List (Fin c)) (i : ℕ) (hi : i < m.length) :
    ((M.encryptList key m).drop (k * i)).take k = List.ofFn (M.substBlock key (m[i]'hi)) := by
  induction m generalizing i with
  | nil => simp at hi
  | cons j rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, KeyMatrix.encryptList_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by simp [List.length_ofFn])]
      simp [List.length_ofFn]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hmul : k * (i' + 1) = k + k * i' := by rw [Nat.mul_succ, Nat.add_comm]
      have hdrop : (List.ofFn (M.substBlock key j)).drop (k + k * i') = [] :=
        List.drop_eq_nil_of_le (by simp [List.length_ofFn])
      rw [KeyMatrix.encryptList_cons, hmul, List.drop_append, hdrop]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.nil_append,
        List.getElem_cons_succ]
      exact ih i' hi'

/-- Repeated plaintext symbols at positions `i ≤ j` produce identical `k`-character ciphertext
blocks at offsets `k * i` and `k * j`, whose spacing `k * j - k * i` is divisible by `k`. -/
theorem encryptList_repeated_char_block_distance {r c k : ℕ} {α : Type*} (M : KeyMatrix r c α)
    (key : RowKey r k) (m : List (Fin c)) {i j : ℕ} (hi : i < m.length) (hj : j < m.length)
    (heq : m[i]'hi = m[j]'hj) :
    ((M.encryptList key m).drop (k * i)).take k = ((M.encryptList key m).drop (k * j)).take k ∧
      k ∣ (k * j - k * i) := by
  refine ⟨?_, ?_⟩
  · rw [encryptList_block_slice_eq M key m i hi, encryptList_block_slice_eq M key m j hj, heq]
  · rw [← Nat.mul_sub]
    exact Nat.dvd_mul_right k (j - i)

/-- The Kasiski GCD of any list of `k`-aligned block offsets `pos.map (k * ·)` is divisible by
the key length `k`. -/
theorem kasiski_aligned_blocks_gcd_dvd (k : ℕ) (pos : List ℕ) :
    k ∣ listGcd (distancesFromFirst (pos.map (k * ·))) := by
  cases pos with
  | nil => simp
  | cons p₀ ps =>
    rw [List.map_cons, distancesFromFirst_cons, dvd_listGcd_iff]
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨y, hy, rfl⟩ := hd
    rw [List.mem_map] at hy
    obtain ⟨p, -, rfl⟩ := hy
    rw [← Nat.mul_sub]
    exact Nat.dvd_mul_right k (p - p₀)

/-- The 16 occurrence positions of character `'4'` in the §4.6 ciphertext (`main.tex:278`). -/
def paperKasiskiPositions : List ℕ :=
  [2, 27, 45, 52, 57, 67, 85, 99, 109, 130, 139, 147, 165, 181, 189, 231]

/-- The paper's §4.6 Kasiski trace records exactly 16 occurrences (`main.tex:278`). -/
theorem paperKasiskiPositions_length : paperKasiskiPositions.length = 16 := by
  decide

/-- The distances from the first occurrence match the exact 15 numbers listed in §4.6
(`main.tex:278`). -/
theorem paperKasiskiDistances_eq :
    distancesFromFirst paperKasiskiPositions =
      [25, 43, 50, 55, 65, 83, 97, 107, 128, 137, 145, 163, 179, 187, 229] := by
  decide

/-- The GCD of the §4.6 Kasiski distances equals `1`, disagreeing with key length `6`
(`main.tex:271,278`). -/
theorem paperKasiskiGcd_eq_one :
    listGcd (distancesFromFirst paperKasiskiPositions) = 1 ∧
      listGcd (distancesFromFirst paperKasiskiPositions) ≠ kasiskiKeyLength := by
  decide

/-- Constructive explanation of §4.6 on `asciiKeyMatrix` at key length `6`: unlike aligned
`k`-blocks, single ciphertext symbols can appear at different residues modulo `6`, so their
occurrence positions (`[1, 6, 13]`) have distance GCD `1 ≠ 6`. -/
theorem asciiKeyMatrix_singleChar_kasiski_gcd_one :
    let key : RowKey asciiRows kasiskiKeyLength :=
      fun t ↦ ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩
    let msg : List (Fin asciiCols) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
    let ct : List (Fin asciiRows) := asciiKeyMatrix.encryptList key msg
    let target : Fin asciiRows := ⟨1, by decide⟩
    let occs : List ℕ := [1, 6, 13]
    ct.length = 18 ∧
    (∀ p ∈ occs, ∃ hp : p < ct.length, ct[p]'hp = target) ∧
    listGcd (distancesFromFirst occs) = 1 ∧
    listGcd (distancesFromFirst occs) ≠ kasiskiKeyLength := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp
  · intro p hp
    have hct : asciiKeyMatrix.encryptList
        (fun t : Fin 6 ↦ ⟨t.val, Nat.lt_trans t.isLt (by decide)⟩)
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
          ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
          ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
          ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by
      simp only [KeyMatrix.encryptList_cons, KeyMatrix.encryptList_nil, List.ofFn_succ,
        List.ofFn_zero, KeyMatrix.substBlock_apply, asciiKeyMatrix_entries]
      decide
    rw [hct]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

/-! ### Part 2: Shannon Entropy Analysis (§4.7, Eq. 2) -/

/-- Finite Shannon entropy in bits, directly reusing `Cslib.Probability.PMF.entropy`
(Eq. (2), `main.tex:289`). -/
noncomputable abbrev shannonEntropy {α : Type*} [Finite α] (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.entropy p

/-- Exact equivalence with Equation (2) of §4.7 (`main.tex:289`):
`H(p) = - ∑ x, P(x) * log₂ P(x)`. -/
theorem shannonEntropy_eq_neg_sum_log2 {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p = - ∑ x : α, (p x).toReal * Real.logb 2 (p x).toReal := by
  rw [shannonEntropy, entropy_eq_sum_surprisal]
  simp only [surprisal, mul_neg, Finset.sum_neg_distrib]

/-- Shannon entropy is nonnegative (recalled from `CslibFrontier.Probability.Entropy`). -/
theorem shannonEntropy_nonneg {α : Type*} [Finite α] (p : PMF α) :
    0 ≤ shannonEntropy p :=
  entropy_nonneg p

/-- Shannon entropy on a finite alphabet `α` is bounded above by `log₂ |α|`
(recalled from `CslibFrontier.Probability.Entropy`). -/
theorem shannonEntropy_le_log2_card {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) :=
  entropy_le_log_card p

/-- The uniform distribution on a finite nonempty alphabet achieves maximum entropy `log₂ |α|`. -/
theorem shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (uniformOfFintype α) = Real.logb 2 (Fintype.card α) :=
  entropy_uniform

/-- Under any fixed key of positive length `k`, single-character block substitution is injective
and therefore preserves Shannon entropy exactly. -/
theorem shannonEntropy_substBlock_eq {r c k : ℕ} {α : Type*} [Finite α] (M : KeyMatrix r c α)
    (hk : 0 < k) (key : RowKey r k) (p : PMF (Fin c)) :
    shannonEntropy (p.map (M.substBlock key)) = shannonEntropy p :=
  entropy_map_of_injective p (M.substBlock_injective hk key)

/-- Under any fixed key of positive length `k`, length-`L` block encryption preserves message
Shannon entropy exactly. -/
theorem shannonEntropy_encryptBlocks_eq {r c k L : ℕ} {α : Type*} [Finite α] (M : KeyMatrix r c α)
    (hk : 0 < k) (key : RowKey r k) (p : PMF (Fin L → Fin c)) :
    shannonEntropy (p.map (M.encryptBlocks key)) = shannonEntropy p :=
  entropy_map_of_injective p (M.encryptBlocks_injective hk key)

/-- Under a uniformly random key of length `k`, encrypting any single plaintext column `j` with
`cyclicKeyMatrix r c hcr` yields maximum block entropy `k * log₂ r`. -/
theorem shannonEntropy_cyclic_substBlock_uniform (r c k : ℕ) (hcr : c ≤ r) (hr : 0 < r)
    (j : Fin c) :
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    shannonEntropy ((uniformOfFintype (RowKey r k)).map
      fun key ↦ (cyclicKeyMatrix r c hcr).substBlock key j) =
      (k : ℝ) * Real.logb 2 (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  dsimp only
  rw [cyclicKeyMatrix_substBlock_uniform r c k hcr hr j, shannonEntropy_uniform]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow,
    Real.logb_pow]

/-- Quantitative lower bound on `log₂ 94`: the §4.7 empirical ciphertext entropy `6.495` lies
strictly below the 94-character alphabet ceiling `log₂ 94` (via `2 ^ 13 = 8192 < 8836 = 94 ^ 2`). -/
theorem ascii94_log2_gt_paper_entropy :
    (6.495 : ℝ) < Real.logb 2 (asciiCols : ℝ) := by
  change (6.495 : ℝ) < Real.logb 2 (94 : ℝ)
  have h1 : (6.495 : ℝ) < (13 : ℝ) / 2 := by norm_num
  have hlog : (13 : ℝ) / 2 < Real.logb 2 (94 : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 94)]
    have hpow : ((2 : ℝ) ^ ((13 : ℝ) / 2)) ^ (2 : ℕ) < (94 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((13 : ℝ) / 2)]
  exact h1.trans hlog

/-- The §4.7 empirical ciphertext entropy `6.495` lies strictly below the 95-character printable
ASCII maximum entropy `log₂ 95`. -/
theorem ascii95_log2_gt_paper_entropy :
    (6.495 : ℝ) < Real.logb 2 (asciiRows : ℝ) := by
  change (6.495 : ℝ) < Real.logb 2 (95 : ℝ)
  have hmono : Real.logb 2 (94 : ℝ) < Real.logb 2 (95 : ℝ) :=
    Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
  exact ascii94_log2_gt_paper_entropy.trans hmono

/-- Tight rational upper bound on the 95-character printable ASCII entropy ceiling:
`log₂ 95 < 46 / 7 < 6.572` (via `95 ^ 7 < 2 ^ 46`). -/
theorem ascii95_log2_lt_bound :
    Real.logb 2 (asciiRows : ℝ) < (46 : ℝ) / 7 := by
  change Real.logb 2 (95 : ℝ) < (46 : ℝ) / 7
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 95)]
  have hpow : (95 : ℝ) ^ (7 : ℕ) < ((2 : ℝ) ^ ((46 : ℝ) / 7)) ^ (7 : ℕ) := by
    calc
      (95 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (46 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (((46 : ℝ) / 7) * (7 : ℕ)) := by norm_num
      _ = ((2 : ℝ) ^ ((46 : ℝ) / 7)) ^ (7 : ℕ) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((46 : ℝ) / 7) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  exact lt_of_pow_lt_pow_left₀ 7 hpos hpow

/-- Every probability distribution over the 95-character printable ASCII alphabet has Shannon
entropy strictly below `46 / 7` (`< 6.572` bits), showing that the §4.7 empirical value `6.495`
lies within `0.077` bits of the theoretical ceiling. -/
theorem ascii95_entropy_lt_bound (p : PMF (Fin asciiRows)) :
    shannonEntropy p < (46 : ℝ) / 7 := by
  have hle : shannonEntropy p ≤ Real.logb 2 (asciiRows : ℝ) := by
    simpa [Fintype.card_fin] using shannonEntropy_le_log2_card p
  exact lt_of_le_of_lt hle ascii95_log2_lt_bound

end Papers.arxiv_2311_18085
