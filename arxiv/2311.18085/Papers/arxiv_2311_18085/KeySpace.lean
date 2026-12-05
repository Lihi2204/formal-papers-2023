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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2311_18085.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Key Space Analysis and Table 1 Comparison

This module formalizes the keyspace analysis of Section IV-E (`main.tex:245-264`, Table 1) of
Gandhi et al. (`arXiv:2311.18085`), comparing the Caesar cipher, the `5 × 5` Playfair cipher, and
the Randomized Key Matrix (RKM) cipher across fixed-length, variable-length, distinct-row, and
unordered row-selection models.

## Main definitions

- `Papers.arxiv_2311_18085.CaesarKey`: non-trivial Caesar cipher shifts on `ZMod 26`.
- `Papers.arxiv_2311_18085.PlayfairKey`: `5 × 5` grid permutations `Equiv.Perm (Fin 25)`.
- `Papers.arxiv_2311_18085.OrderedKeySpace`, `VariableOrderedKeySpace`,
  `DistinctOrderedKeySpace`, `UnorderedKeySpace`: RKM keyspace carriers under the four standard
  combinatorial row-selection models.

## Main results

- `Papers.arxiv_2311_18085.caesarKey_card`: `Fintype.card CaesarKey = 25`.
- `Papers.arxiv_2311_18085.playfairKey_card_exact` and `playfairKey_card_bounds`:
  `25! = 15511210043330985984000000 ∈ [1.55 × 10²⁵, 1.56 × 10²⁵)`.
- `Papers.arxiv_2311_18085.rkmKeySpace_95_16_exact`, `rkmKeySpace_95_16_bounds`, and
  `rkmKeySpace_95_16_exceeds_table1_by_million`: exact evaluation `95 ^ 16 ≈ 4.401 × 10³¹`,
  matching the mantissa `4.40` of Table 1 while exceeding the printed `4.40 × 10²⁵` by `10⁶`.
- `Papers.arxiv_2311_18085.table1_keySpace_hierarchy`:
  `Caesar < Playfair < RKM` at `r = 95, k = 16` (and likewise for variable-length, distinct-row,
  and 94-row variants).
- `Papers.arxiv_2311_18085.rkmKeySpace_gt_playfair_iff`: exact length threshold `k ≥ 13` at which
  `95 ^ k` overtakes Playfair's `25!`, together with sharpness theorems showing `95 ^ 8 < 25!` (§4.2
  implementation length `k = 8`) and unordered subset selection `< 25!`.
-/

public section

namespace Papers.arxiv_2311_18085

/-- Non-trivial Caesar cipher shifts on the 26-letter Latin alphabet (§4.5, `main.tex:248`). -/
abbrev CaesarKey : Type := { s : ZMod 26 // s ≠ 0 }

/-- Keyspace of the `5 × 5` Playfair cipher grid (§4.5, `main.tex:248`). -/
abbrev PlayfairKey : Type := Equiv.Perm (Fin 25)

/-- Ordered fixed-length RKM keys with replacement: `k`-tuples of rows from `Fin r`. -/
abbrev OrderedKeySpace (r k : ℕ) : Type := RowKey r k

/-- Ordered variable-length RKM keys of length `1 ≤ k ≤ K` with replacement (§3.2). -/
abbrev VariableOrderedKeySpace (r K : ℕ) : Type := Σ k : Fin K, RowKey r (k.val + 1)

/-- Ordered fixed-length RKM keys without replacement: injective maps `Fin k ↪ Fin r`. -/
abbrev DistinctOrderedKeySpace (r k : ℕ) : Type := Fin k ↪ Fin r

/-- Unordered fixed-length RKM row subsets of cardinality `k` from `Fin r`. -/
abbrev UnorderedKeySpace (r k : ℕ) : Type := { s : Finset (Fin r) // s.card = k }

/-- The Caesar cipher has exactly 25 non-trivial shift keys (Table 1, `main.tex:259`). -/
theorem caesarKey_card : Fintype.card CaesarKey = 25 := by
  classical
  have hcard : Fintype.card { s : ZMod 26 // s ≠ 0 } = Fintype.card (ZMod 26) - 1 := by
    simp [ne_eq]
  rw [hcard, ZMod.card]

/-- The `5 × 5` Playfair cipher has `25!` unique grid configurations (§4.5, `main.tex:248`). -/
theorem playfairKey_card : Fintype.card PlayfairKey = Nat.factorial 25 := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Exact integer value of the Playfair keyspace `25!`. -/
theorem playfairKey_card_exact :
    Fintype.card PlayfairKey = 15511210043330985984000000 := by
  rw [playfairKey_card]
  norm_num [Nat.factorial]

/-- Scientific-notation bounds confirming Table 1's `1.55 × 10²⁵` for Playfair (`main.tex:260`). -/
theorem playfairKey_card_bounds :
    155 * 10 ^ 23 ≤ Fintype.card PlayfairKey ∧ Fintype.card PlayfairKey < 156 * 10 ^ 23 := by
  rw [playfairKey_card_exact]
  norm_num

/-- Cardinality of fixed-length ordered RKM keys with replacement: `r ^ k`. -/
theorem orderedKeySpace_card (r k : ℕ) : Fintype.card (OrderedKeySpace r k) = r ^ k := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]

/-- Cardinality of variable-length ordered RKM keys of length `1 ≤ k ≤ K`. -/
theorem variableOrderedKeySpace_card (r K : ℕ) :
    Fintype.card (VariableOrderedKeySpace r K) = ∑ k ∈ Finset.Icc 1 K, r ^ k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ r ^ (i + 1)) K]
  symm
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have : k - 1 + 1 = k := by omega
    rw [this]

/-- Geometric-series closed form for variable-length ordered keyspace cardinality (`1 ≤ r`). -/
theorem variableOrderedKeySpace_card_closed_form (r K : ℕ) (hr : 1 ≤ r) :
    (r - 1) * Fintype.card (VariableOrderedKeySpace r K) = r ^ (K + 1) - r := by
  rw [variableOrderedKeySpace_card]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), Nat.mul_add, ih]
    have hle1 : r ≤ r ^ (K + 1) := by
      simpa using Nat.pow_le_pow_right hr (by omega : 1 ≤ K + 1)
    have hmul : (r - 1) * r ^ (K + 1) = r ^ (K + 2) - r ^ (K + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hmul]
    have hle2 : r ^ (K + 1) ≤ r ^ (K + 2) := Nat.pow_le_pow_right hr (by omega)
    have hpow : r ^ (K + 1 + 1) = r ^ (K + 2) := rfl
    rw [hpow]
    omega

/-- Cardinality of fixed-length ordered RKM keys without replacement: `r.descFactorial k`. -/
theorem distinctOrderedKeySpace_card (r k : ℕ) :
    Fintype.card (DistinctOrderedKeySpace r k) = r.descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Cardinality of fixed-length unordered RKM key subsets: `r.choose k`. -/
theorem unorderedKeySpace_card (r k : ℕ) :
    Fintype.card (UnorderedKeySpace r k) = r.choose k := by
  have heq : Fintype.card { s : Finset (Fin r) // s.card = k } =
      (Finset.powersetCard k (Finset.univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of fixed-length ordered keyspace cardinality in key length (`1 ≤ r`). -/
theorem orderedKeySpace_card_mono_length {r k₁ k₂ : ℕ} (hr : 1 ≤ r) (hk : k₁ ≤ k₂) :
    Fintype.card (OrderedKeySpace r k₁) ≤ Fintype.card (OrderedKeySpace r k₂) := by
  simp only [orderedKeySpace_card]
  exact Nat.pow_le_pow_right hr hk

/-- Monotonicity of fixed-length ordered keyspace cardinality in row count. -/
theorem orderedKeySpace_card_mono_rows {r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) :
    Fintype.card (OrderedKeySpace r₁ k) ≤ Fintype.card (OrderedKeySpace r₂ k) := by
  simp only [orderedKeySpace_card]
  exact Nat.pow_le_pow_left hr k

/-- Exact integer value of `95 ^ 16` for 16-row ordered keys over the 95-row ASCII matrix. -/
theorem rkmKeySpace_95_16_exact :
    Fintype.card (OrderedKeySpace asciiRows maxKeyLength) =
      44012666865176569775543212890625 := by
  rw [orderedKeySpace_card]
  norm_num

/-- Scientific-notation bounds showing `95 ^ 16 ∈ [4.40 × 10³¹, 4.41 × 10³¹)`. -/
theorem rkmKeySpace_95_16_bounds :
    440 * 10 ^ 29 ≤ Fintype.card (OrderedKeySpace asciiRows maxKeyLength) ∧
      Fintype.card (OrderedKeySpace asciiRows maxKeyLength) < 441 * 10 ^ 29 := by
  rw [rkmKeySpace_95_16_exact]
  norm_num

/-- Formalization-note witness for Table 1 (`main.tex:261`): `95 ^ 16` matches the mantissa `4.40`
reported in Table 1 while exceeding the printed `4.40 × 10²⁵` by at least a factor of `10⁶`
(and in particular does not lie below `4.41 × 10²⁵`). -/
theorem rkmKeySpace_95_16_exceeds_table1_by_million :
    10 ^ 6 * (440 * 10 ^ 23) ≤ Fintype.card (OrderedKeySpace asciiRows maxKeyLength) ∧
      ¬ (Fintype.card (OrderedKeySpace asciiRows maxKeyLength) < 441 * 10 ^ 23) := by
  rw [rkmKeySpace_95_16_exact]
  norm_num

/-- Table 1 keyspace ordering (`main.tex:248-264`): Caesar (`25`) `<` Playfair (`25!`) `<`
16-character RKM (`95 ^ 16`). -/
theorem table1_keySpace_hierarchy :
    Fintype.card CaesarKey < Fintype.card PlayfairKey ∧
      Fintype.card PlayfairKey < Fintype.card (OrderedKeySpace asciiRows maxKeyLength) := by
  rw [caesarKey_card, playfairKey_card_exact, rkmKeySpace_95_16_exact]
  norm_num

/-- Even without row replacement, ordered 16-row keys from 95 rows strictly exceed Playfair's `25!`
(`P(95, 16) ≈ 1.15 × 10³¹ > 1.55 × 10²⁵`). -/
theorem table1_keySpace_hierarchy_distinct :
    Fintype.card PlayfairKey < Fintype.card (DistinctOrderedKeySpace asciiRows maxKeyLength) := by
  rw [playfairKey_card_exact, distinctOrderedKeySpace_card]
  decide

/-- Variable-length ordered keys of length `1 ≤ k ≤ 16` strictly exceed fixed-length `95 ^ 16` and
therefore Playfair's `25!`. -/
theorem table1_keySpace_hierarchy_variable :
    Fintype.card PlayfairKey < Fintype.card (VariableOrderedKeySpace asciiRows maxKeyLength) := by
  have hle : Fintype.card (OrderedKeySpace asciiRows maxKeyLength) ≤
      Fintype.card (VariableOrderedKeySpace asciiRows maxKeyLength) := by
    rw [orderedKeySpace_card, variableOrderedKeySpace_card]
    exact Finset.single_le_sum (f := fun k ↦ asciiRows ^ k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
  exact lt_of_lt_of_le table1_keySpace_hierarchy.2 hle

/-- Even restricting selection to the 94 non-first rows, `94 ^ 16` strictly exceeds Playfair's
`25!`. -/
theorem table1_keySpace_hierarchy_94_rows :
    Fintype.card PlayfairKey < Fintype.card (OrderedKeySpace asciiCols maxKeyLength) := by
  rw [playfairKey_card_exact, orderedKeySpace_card]
  norm_num

/-- Exact key-length threshold at `r = 95`: ordered keys of length `k` exceed Playfair's `25!` if
and only if `13 ≤ k`. -/
theorem rkmKeySpace_gt_playfair_iff (k : ℕ) :
    Fintype.card PlayfairKey < Fintype.card (OrderedKeySpace asciiRows k) ↔ 13 ≤ k := by
  rw [playfairKey_card_exact, orderedKeySpace_card]
  change 15511210043330985984000000 < 95 ^ k ↔ 13 ≤ k
  constructor
  · intro hgt
    by_contra hlt
    have hle : 95 ^ k ≤ 95 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    have h12 : 95 ^ 12 ≤ 15511210043330985984000000 := by norm_num
    omega
  · intro hk
    have h13 : 15511210043330985984000000 < 95 ^ 13 := by norm_num
    have hle : 95 ^ 13 ≤ 95 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega

/-- Sharpness at the §4.2 implementation key length (`k = 8`, `main.tex:213`): `95 ^ 8` is strictly
smaller than Playfair's `25!`. -/
theorem rkmKeySpace_95_8_lt_playfair :
    Fintype.card (OrderedKeySpace asciiRows implKeyLength) < Fintype.card PlayfairKey := by
  rw [orderedKeySpace_card, playfairKey_card_exact]
  norm_num

/-- Sharpness for unordered row sets: the sum of unordered `k`-subsets of 95 rows for `1 ≤ k ≤ 16`
is strictly smaller than Playfair's `25!`, showing row ordering is essential for Table 1. -/
theorem rkmUnorderedKeySpace_95_16_lt_playfair :
    (∑ k ∈ Finset.Icc 1 maxKeyLength, Fintype.card (UnorderedKeySpace asciiRows k)) <
      Fintype.card PlayfairKey := by
  simp only [unorderedKeySpace_card]
  rw [playfairKey_card_exact]
  decide

end Papers.arxiv_2311_18085
