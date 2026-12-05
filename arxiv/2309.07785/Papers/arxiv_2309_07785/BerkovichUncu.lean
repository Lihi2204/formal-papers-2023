module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, Avi Mukhopadhyay, "A
   bijective proof of an identity of Berkovich and Uncu", arXiv:2309.07785,
   https://arxiv.org/abs/2309.07785v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2309_07785.BgRank
public import Papers.arxiv_2309_07785.BlockBijection

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fu–Tang's Strict-Partition Injection `\iota` and Bijective Proof of Berkovich–Uncu's Identity

This module formalizes Section 2.3 and Section 3 of Aritram Dhar and Avi Mukhopadhyay, *"A
bijective proof of
an identity of Berkovich and Uncu"* (`arXiv:2309.07785v1`), under standard Lean axioms.

## Main declarations

* **Section 2.3 (`\iota` on strict partitions)**:
  `Papers.arxiv_2309_07785.existsUnique_altPrefix`, `Papers.arxiv_2309_07785.iotaPrefix`,
  `Papers.arxiv_2309_07785.iotaTail`, `Papers.arxiv_2309_07785.isFuTangSequence_iotaTail`,
  `Papers.arxiv_2309_07785.iotaMap`, `Papers.arxiv_2309_07785.card_eq_iotaMap`,
  `Papers.arxiv_2309_07785.iotaMap_injective`, `Papers.arxiv_2309_07785.IsIotaImage`,
  `Papers.arxiv_2309_07785.range_iotaMap`, `Papers.arxiv_2309_07785.iotaEquiv`.
* **Unified Fu–Tang fiber and strict-partition bijections**:
  `Papers.arxiv_2309_07785.iotaFiberEquivDiagram`,
  `Papers.arxiv_2309_07785.sum_eq_two_mul_card_iotaFiberEquivDiagram`,
  `Papers.arxiv_2309_07785.fuTangStrictEquiv`.
* **Section 3 (Lemma 3.2 erratum, repaired trichotomy, Lemma 3.3, bijections, Theorem 3.1)**:
  `Papers.arxiv_2309_07785.StrictBgBounded`, `Papers.arxiv_2309_07785.BoundedTargetDiagram`,
  `Papers.arxiv_2309_07785.iotaPrefix_eq_of_bgRank`,
  `Papers.arxiv_2309_07785.relka_counterexample_pos`,
  `Papers.arxiv_2309_07785.relka_counterexample_neg`,
  `Papers.arxiv_2309_07785.repaired_relka_trichotomy`,
  `Papers.arxiv_2309_07785.seqParamA_iotaTail_eq_of_lt_numRows`,
  `Papers.arxiv_2309_07785.lastBlockIndex_eq_rowLen_sub`,
  `Papers.arxiv_2309_07785.lastBlockIndex_le_rowLen_sub`,
  `Papers.arxiv_2309_07785.boundedTargetConjEquiv`, `Papers.arxiv_2309_07785.psiMinusEquiv`,
  `Papers.arxiv_2309_07785.psiPlusEquiv`, `Papers.arxiv_2309_07785.psiPlusConjEquiv`,
  `Papers.arxiv_2309_07785.berkovichUncuBijection`,
  `Papers.arxiv_2309_07785.berkovichUncuBoxEquiv`,
  `Papers.arxiv_2309_07785.card_berkovichUncuBoxEquiv`,
  `Papers.arxiv_2309_07785.card_strictPartitions_bgRank_eq_card_partitions`,
  `Papers.arxiv_2309_07785.card_strictPartitions_bgRank_eq_card_natPartitions`.

## Source correspondence

Source file: `BerkovichUncu_Bijective.tex` (`arXiv:2309.07785v1`)

* Section 2.3 (, lines 208–226): `existsUnique_altPrefix`, `iotaPrefix`, `iotaTail`,
  `isFuTangSequence_iotaTail`, `iotaMap`, `card_eq_iotaMap`, `iotaMap_injective`, `IsIotaImage`,
  `range_iotaMap`, `iotaEquiv`.
* Section 3, Lemma 3.2 (, lines 237–253): `iotaPrefix_eq_of_bgRank`,
  `relka_counterexample_pos`, `relka_counterexample_neg`, `repaired_relka_trichotomy`,
  `seqParamA_iotaTail_eq_of_lt_numRows`.
* Section 3, Lemma 3.3 (, lines 258–263): `lastBlockIndex_eq_rowLen_sub`,
  `lastBlockIndex_le_rowLen_sub`.
* Section 3, bijections `\psi_-`, `\psi_+`, `\psi_+^\ast` and Theorem 3.1 (,
  lines 231–346): `boundedTargetConjEquiv`, `psiMinusEquiv`, `psiPlusEquiv`, `psiPlusConjEquiv`,
  `berkovichUncuBijection`, `berkovichUncuBoxEquiv`, `card_berkovichUncuBoxEquiv`,
  `card_strictPartitions_bgRank_eq_card_partitions`,
  `card_strictPartitions_bgRank_eq_card_natPartitions`.

## Formalization Notes

* **Section 3, Lemma 3.2 (, lines 237–253 of `arXiv:2309.07785v1`)**:
  Lemma 3.2 writes $\Delta \in \mathcal{S}_{a, b}$ and claims $a = a(\Delta) = -2k$ for $k \le 0$
  and $a = a(\Delta) = 2k - 1$ for $k > 0$ for every $\pi_d \in \mathcal{D}_{n, k}^{N, \nu}$.
  As Section 2.3 (lines 221–225) notes, the prefix length $m$ determined by
  $\sum_{i=1}^m (-1)^i c_i = \sum_{i=1}^{\lambda_1} (-1)^i c_i$ equals $-2k$ (if $k \le 0$) or
  $2k - 1$ (if $k > 0$), whereas the tail $\Delta = \{c_{m+1}, \dots, c_{\lambda_1}\}$ can also
  satisfy $\Delta = \varepsilon$ (when $\lambda_1 = m$) or $a(\Delta) < m$ with $b(\Delta) = 1$
  (when $r = m < \lambda_1$). Concrete counterexamples are recorded in `relka_counterexample_pos`
  ($\pi_d = (3) \in \mathcal{D}_{3, 1}^{2, 0}$, where $\Delta = [1, 1] \in \mathcal{S}_{0, 1}$ and
  $a(\Delta) = 0 \ne 1$) and `relka_counterexample_neg`
  ($\pi_d = (4, 3) \in \mathcal{D}_{7, -1}^{2, 0}$, where
  $\Delta = [2, 2] \in \mathcal{S}_{1, 1}$ and $a(\Delta) = 1 \ne 2$). The sharp statement is
  the three-case characterization `repaired_relka_trichotomy`; in particular,
  `seqParamA_iotaTail_eq_of_lt_numRows` holds whenever $m < r$. Because the last occupied block
  index in the non-empty tail cases still satisfies
  `lastBlockIndex (seqParamA (iotaTail S)) π = S.rowLen 0 - m - 1 ≤ S.rowLen 0 - a(Δ) - 1`,
  the bounds in Theorem 3.1 remain valid in all cases.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2309_07785

/-! ### Section 2.3: Fu–Tang's Injection `\iota` on Strict Partitions -/

private theorem seqAltSum_shiftedColSeq (S : ShiftedYoungDiagram) :
    seqAltSum (shiftedColSeq S) = -bgRank S.shape := by
  rw [seqAltSum_eq_sum_range, length_shiftedColSeq]
  calc
    ∑ i ∈ Finset.range (S.rowLen 0), (-1 : ℤ) ^ (i + 1) * ((shiftedColSeq S).getD i 0 : ℤ) =
        ∑ i ∈ Finset.range (S.rowLen 0), (-1 : ℤ) ^ (i + 1) * (S.colLen i : ℤ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [getD_shiftedColSeq]
    _ = -bgRank S.shape := sum_alt_colLen_eq_neg_bgRank S

private theorem seqAltSum_take_shiftedColSeq {S : ShiftedYoungDiagram} {m : ℕ}
    (hm : m ≤ S.numRows) :
    seqAltSum ((shiftedColSeq S).take m) = altStaircaseSum m := by
  have hm_len : m ≤ (shiftedColSeq S).length := by
    rw [length_shiftedColSeq]; exact hm.trans (numRows_le_rowLen_zero S)
  rw [seqAltSum_eq_sum_range, List.length_take_of_le hm_len,
    ← sum_alt_colLen_prefix_eq_altStaircaseSum hm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hilt : i < ((shiftedColSeq S).take m).length := by
    rw [List.length_take_of_le hm_len]; exact him
  have hilt' : i < (shiftedColSeq S).length := him.trans_le hm_len
  rw [List.getD_eq_getElem _ _ hilt, List.getElem_take, ← List.getD_eq_getElem _ _ hilt',
    getD_shiftedColSeq]

/-- Existence and uniqueness of the staircase prefix length `m ≤ S.numRows` whose alternating sum
equals the total alternating column sum of `S`. -/
theorem existsUnique_altPrefix (S : ShiftedYoungDiagram) :
    ∃! m, m ≤ S.numRows ∧ seqAltSum ((shiftedColSeq S).take m) = seqAltSum (shiftedColSeq S) := by
  refine ⟨bgTriangularIndex (bgRank S.shape), ⟨bgTriangularIndex_bgRank_le_numRows S, ?_⟩, ?_⟩
  · rw [seqAltSum_take_shiftedColSeq (bgTriangularIndex_bgRank_le_numRows S),
      seqAltSum_shiftedColSeq, altStaircaseSum_bgTriangularIndex]
  · rintro m ⟨hm_rows, hm_eq⟩
    rw [seqAltSum_take_shiftedColSeq hm_rows, seqAltSum_shiftedColSeq] at hm_eq
    have hneg : -altStaircaseSum m = bgRank S.shape := by omega
    rw [← hneg, bgTriangularIndex_neg_altStaircaseSum]

/-- The canonical prefix length `m = bgTriangularIndex (bgRank S.shape)` for Fu–Tang's map
`\iota` on a shifted Young diagram `S`. -/
def iotaPrefix (S : ShiftedYoungDiagram) : ℕ :=
  bgTriangularIndex (bgRank S.shape)

/-- Definitional unfolding of `iotaPrefix`. -/
theorem iotaPrefix_def (S : ShiftedYoungDiagram) :
    iotaPrefix S = bgTriangularIndex (bgRank S.shape) := rfl

/-- The empty shifted Young diagram has `iotaPrefix ⊥ = 0`. -/
@[simp, grind =]
theorem iotaPrefix_bot : iotaPrefix ⊥ = 0 := by
  rw [iotaPrefix_def, ShiftedYoungDiagram.shape_bot, bgRank_bot, bgTriangularIndex_zero]

/-- `iotaPrefix S` never exceeds `S.numRows`. -/
theorem iotaPrefix_le_numRows (S : ShiftedYoungDiagram) : iotaPrefix S ≤ S.numRows :=
  bgTriangularIndex_bgRank_le_numRows S

/-- `iotaPrefix S` never exceeds `S.rowLen 0`. -/
theorem iotaPrefix_le_rowLen_zero (S : ShiftedYoungDiagram) : iotaPrefix S ≤ S.rowLen 0 :=
  (iotaPrefix_le_numRows S).trans (numRows_le_rowLen_zero S)

/-- Taking the first `iotaPrefix S` entries of `shiftedColSeq S` preserves the alternating sum. -/
theorem seqAltSum_take_iotaPrefix (S : ShiftedYoungDiagram) :
    seqAltSum ((shiftedColSeq S).take (iotaPrefix S)) = seqAltSum (shiftedColSeq S) := by
  rw [seqAltSum_take_shiftedColSeq (iotaPrefix_le_numRows S), seqAltSum_shiftedColSeq,
    iotaPrefix_def, altStaircaseSum_bgTriangularIndex]

/-- Uniqueness characterization of `iotaPrefix S`: any `m ≤ S.numRows` with matching prefix
alternating sum equals `iotaPrefix S`. -/
theorem eq_iotaPrefix_of_altPrefix {S : ShiftedYoungDiagram} {m : ℕ} (hm : m ≤ S.numRows)
    (halt : seqAltSum ((shiftedColSeq S).take m) = seqAltSum (shiftedColSeq S)) :
    m = iotaPrefix S :=
  (existsUnique_altPrefix S).unique ⟨hm, halt⟩
    ⟨iotaPrefix_le_numRows S, seqAltSum_take_iotaPrefix S⟩

/-- The unimodal tail sequence $\Delta = \{c_{m+1}, \dots, c_{\lambda_1}\}$ obtained by dropping
the first `iotaPrefix S` column lengths of `S`. -/
def iotaTail (S : ShiftedYoungDiagram) : List ℕ :=
  (shiftedColSeq S).drop (iotaPrefix S)

/-- Definitional unfolding of `iotaTail`. -/
theorem iotaTail_def (S : ShiftedYoungDiagram) :
    iotaTail S = (shiftedColSeq S).drop (iotaPrefix S) := rfl

/-- The empty shifted Young diagram has empty tail `iotaTail ⊥ = []`. -/
@[simp, grind =]
theorem iotaTail_bot : iotaTail ⊥ = [] := by
  simp [iotaTail_def]

/-- Length of `iotaTail S` equals `S.rowLen 0 - iotaPrefix S`. -/
@[simp, grind =]
theorem length_iotaTail (S : ShiftedYoungDiagram) :
    (iotaTail S).length = S.rowLen 0 - iotaPrefix S := by
  rw [iotaTail_def, List.length_drop, length_shiftedColSeq]

/-- The tail sequence `iotaTail S` has vanishing alternating sum. -/
theorem seqAltSum_iotaTail (S : ShiftedYoungDiagram) : seqAltSum (iotaTail S) = 0 := by
  have hsplit : shiftedColSeq S = (shiftedColSeq S).take (iotaPrefix S) ++ iotaTail S := by
    rw [iotaTail_def, List.take_append_drop]
  have happ := congrArg seqAltSum hsplit
  rw [seqAltSum_append, seqAltSum_take_iotaPrefix S] at happ
  have hzero : (-1 : ℤ) ^ ((shiftedColSeq S).take (iotaPrefix S)).length *
      seqAltSum (iotaTail S) = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by decide))

private theorem iotaTail_getElem (S : ShiftedYoungDiagram) {i : ℕ} (hi : i < (iotaTail S).length) :
    (iotaTail S)[i] = S.colLen (iotaPrefix S + i) := by
  have hlt : iotaPrefix S + i < (shiftedColSeq S).length := by
    rw [length_iotaTail] at hi; rw [length_shiftedColSeq]; omega
  rw [List.getElem_of_eq (iotaTail_def S) hi, List.getElem_drop, getElem_shiftedColSeq S _ hlt]

private theorem iotaTail_cases (S : ShiftedYoungDiagram) :
    (S.rowLen 0 = iotaPrefix S ∧ iotaTail S = []) ∨
      (S.numRows = iotaPrefix S ∧ iotaPrefix S < S.rowLen 0 ∧
        IsABSequence (S.colLen (iotaPrefix S) - 1) 1 (iotaTail S) ∧
        S.colLen (iotaPrefix S) ≤ iotaPrefix S) ∨
      (iotaPrefix S < S.numRows ∧
        IsABSequence (iotaPrefix S) (S.numRows - iotaPrefix S) (iotaTail S)) := by
  set m := iotaPrefix S
  have hm_rows : m ≤ S.numRows := iotaPrefix_le_numRows S
  have hm_top : m ≤ S.rowLen 0 := iotaPrefix_le_rowLen_zero S
  have halt : seqAltSum (iotaTail S) = 0 := seqAltSum_iotaTail S
  rcases eq_or_lt_of_le hm_top with htop | htop
  · refine Or.inl ⟨htop.symm, ?_⟩
    rw [← List.length_eq_zero_iff, length_iotaTail]; omega
  · right
    rcases eq_or_lt_of_le hm_rows with hrows | hrows
    · left
      have hpos_col : 1 ≤ S.colLen m := colLen_pos_iff_lt_rowLen_zero.mpr htop
      have hle_m : S.colLen m ≤ m := by
        by_contra! hgt
        have hdiag : (m, m) ∈ S := ShiftedYoungDiagram.mem_iff_lt_colLen.mpr hgt
        have hlt := ShiftedYoungDiagram.diag_mem_iff_lt_numRows.mp hdiag
        omega
      refine ⟨hrows.symm, htop, ?_, hle_m⟩
      rw [isABSequence_iff]
      refine ⟨le_rfl, by rw [length_iotaTail]; omega, ?_, ?_, halt⟩
      · intro i hi hib
        have hi0 : i = 0 := by omega
        subst hi0
        have hm_def : m = iotaPrefix S := rfl
        rw [iotaTail_getElem S hi, Nat.add_zero, ← hm_def]
        omega
      · intro i j hi hj _ hij
        rw [iotaTail_getElem S hi, iotaTail_getElem S hj]
        rw [length_iotaTail] at hj
        exact colLen_pos_and_anti_of_ge_pred_numRows (by omega) (by omega) (by omega)
    · right
      refine ⟨hrows, ?_⟩
      rw [isABSequence_iff]
      have hrows_top : S.numRows ≤ S.rowLen 0 := numRows_le_rowLen_zero S
      refine ⟨by omega, by rw [length_iotaTail]; omega, ?_, ?_, halt⟩
      · intro i hi hib
        rw [iotaTail_getElem S hi, colLen_eq_succ_of_lt_numRows (by omega)]
      · intro i j hi hj hbi hij
        rw [iotaTail_getElem S hi, iotaTail_getElem S hj]
        rw [length_iotaTail] at hj
        exact colLen_pos_and_anti_of_ge_pred_numRows (by omega) (by omega) (by omega)

/-- The tail sequence `iotaTail S` belongs to Fu–Tang's unimodal sequence class
$\mathcal{S}$. -/
theorem isFuTangSequence_iotaTail (S : ShiftedYoungDiagram) : IsFuTangSequence (iotaTail S) := by
  rw [isFuTangSequence_iff]
  rcases iotaTail_cases S with ⟨-, hnil⟩ | ⟨-, -, hab, -⟩ | ⟨-, hab⟩
  · exact Or.inl hnil
  · exact Or.inr ⟨_, _, hab⟩
  · exact Or.inr ⟨_, _, hab⟩

/-- Fu–Tang's injection $\iota : \mathcal{D} \to \mathcal{T} \times \mathcal{S}$, sending a
shifted Young diagram `S` to `(triangularNum (iotaPrefix S : ℤ), iotaTail S)`. -/
def iotaMap (S : ShiftedYoungDiagram) : {t : ℕ // t ∈ triangularSet} × FuTangSequence :=
  (⟨triangularNum (iotaPrefix S : ℤ), ⟨(iotaPrefix S : ℤ), rfl⟩⟩,
    ⟨iotaTail S, isFuTangSequence_iotaTail S⟩)

/-- Explicit formula for `iotaMap`. -/
@[simp, grind =]
theorem iotaMap_apply (S : ShiftedYoungDiagram) :
    iotaMap S = (⟨triangularNum (iotaPrefix S : ℤ), ⟨(iotaPrefix S : ℤ), rfl⟩⟩,
      ⟨iotaTail S, isFuTangSequence_iotaTail S⟩) := rfl

private theorem take_iotaPrefix_eq_map (S : ShiftedYoungDiagram) :
    (shiftedColSeq S).take (iotaPrefix S) = (List.range (iotaPrefix S)).map (· + 1) := by
  have hm_len : iotaPrefix S ≤ (shiftedColSeq S).length := by
    rw [length_shiftedColSeq]; exact iotaPrefix_le_rowLen_zero S
  refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
  · rw [List.length_take_of_le hm_len, List.length_map, List.length_range]
  · have hj_lt : j < iotaPrefix S := by simpa [List.length_take_of_le hm_len] using hj₁
    have hj_len : j < (shiftedColSeq S).length := hj_lt.trans_le hm_len
    rw [List.getElem_take, getElem_shiftedColSeq S j hj_len,
      colLen_eq_succ_of_lt_numRows (hj_lt.trans_le (iotaPrefix_le_numRows S))]
    simp [List.getElem_map, List.getElem_range]

private theorem sum_take_iotaPrefix (S : ShiftedYoungDiagram) :
    ((shiftedColSeq S).take (iotaPrefix S)).sum = triangularNum (iotaPrefix S : ℤ) := by
  rw [take_iotaPrefix_eq_map, triangularNum_natCast]
  induction (iotaPrefix S) with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih]
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

/-- Size identity $|\lambda| = t + |\Delta|$ for Fu–Tang's map `iotaMap`. -/
theorem card_eq_iotaMap (S : ShiftedYoungDiagram) :
    S.card = (iotaMap S).1.1 + (iotaMap S).2.1.sum := by
  have hsplit : shiftedColSeq S = (shiftedColSeq S).take (iotaPrefix S) ++ iotaTail S := by
    rw [iotaTail_def, List.take_append_drop]
  have hsum := congrArg List.sum hsplit
  rw [sum_shiftedColSeq, List.sum_append, sum_take_iotaPrefix] at hsum
  exact hsum

private theorem shiftedColSeq_injective : Function.Injective shiftedColSeq := by
  intro S₁ S₂ hseq
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rw [ShiftedYoungDiagram.mem_iff_lt_colLen, ShiftedYoungDiagram.mem_iff_lt_colLen,
    ← getD_shiftedColSeq S₁ j, ← getD_shiftedColSeq S₂ j, hseq]

/-- Fu–Tang's map `iotaMap` is injective on `ShiftedYoungDiagram`. -/
theorem iotaMap_injective : Function.Injective iotaMap := by
  intro S₁ S₂ heq
  have htri : triangularNum (iotaPrefix S₁ : ℤ) = triangularNum (iotaPrefix S₂ : ℤ) :=
    congrArg (fun p ↦ p.1.1) heq
  have htail : iotaTail S₁ = iotaTail S₂ := congrArg (fun p ↦ p.2.1) heq
  rw [triangularNum_natCast, triangularNum_natCast] at htri
  have hm : iotaPrefix S₁ = iotaPrefix S₂ := injective_natTriangular htri
  apply shiftedColSeq_injective
  have htake :
      (shiftedColSeq S₁).take (iotaPrefix S₁) = (shiftedColSeq S₂).take (iotaPrefix S₂) := by
    rw [take_iotaPrefix_eq_map, take_iotaPrefix_eq_map, hm]
  rw [← List.take_append_drop (iotaPrefix S₁) (shiftedColSeq S₁),
    ← List.take_append_drop (iotaPrefix S₂) (shiftedColSeq S₂), htake, ← iotaTail_def,
    ← iotaTail_def, htail]

/-- Image-characterization predicate for `(m(m+1)/2, d)` under Fu–Tang's map `\iota`: either `d`
is an `(m, b)`-sequence for some `b ≥ 1`, or `d` is an `(a, 1)`-sequence with `a + 1 ≤ m`, or
`d = []`. -/
def IsIotaImage (m : ℕ) (d : List ℕ) : Prop :=
  (∃ b, IsABSequence m b d) ∨ (∃ a, a + 1 ≤ m ∧ IsABSequence a 1 d) ∨ d = []

/-- Definitional unfolding of `IsIotaImage`. -/
theorem isIotaImage_def (m : ℕ) (d : List ℕ) :
    IsIotaImage m d =
      ((∃ b, IsABSequence m b d) ∨ (∃ a, a + 1 ≤ m ∧ IsABSequence a 1 d) ∨ d = []) := rfl

/-- Equivalence characterization of `IsIotaImage`. -/
theorem isIotaImage_iff (m : ℕ) (d : List ℕ) :
    IsIotaImage m d ↔
      (∃ b, IsABSequence m b d) ∨ (∃ a, a + 1 ≤ m ∧ IsABSequence a 1 d) ∨ d = [] := Iff.rfl

/-- Parameter-based characterization of `IsIotaImage m d.1` for `d : FuTangSequence`. -/
theorem isIotaImage_iff_seqParam (m : ℕ) (d : FuTangSequence) :
    IsIotaImage m d.1 ↔
      (d.1 ≠ [] ∧ seqParamA d.1 = m) ∨
      (d.1 ≠ [] ∧ seqParamA d.1 + 1 ≤ m ∧ seqParamB d.1 = 1) ∨
      d.1 = [] := by
  rw [isIotaImage_iff]
  constructor
  · rintro (⟨b, hab⟩ | ⟨a, ham, hab⟩ | hnil)
    · have hne : d.1 ≠ [] := by have := hab.two_le_length; intro h; simp [h] at this
      exact Or.inl ⟨hne, hab.seqParamA_eq⟩
    · have hne : d.1 ≠ [] := by have := hab.two_le_length; intro h; simp [h] at this
      exact Or.inr (Or.inl ⟨hne, by rw [hab.seqParamA_eq]; exact ham, hab.seqParamB_eq⟩)
    · exact Or.inr (Or.inr hnil)
  · rintro (⟨hne, ha⟩ | ⟨hne, ham, hb⟩ | hnil)
    · rcases (isFuTangSequence_iff d.1).mp d.2 with hnil | ⟨a, b, hab⟩
      · exact absurd hnil hne
      · have hm : a = m := hab.seqParamA_eq.symm.trans ha; subst hm
        exact Or.inl ⟨b, hab⟩
    · rcases (isFuTangSequence_iff d.1).mp d.2 with hnil | ⟨a, b, hab⟩
      · exact absurd hnil hne
      · rw [hab.seqParamA_eq] at ham; rw [hab.seqParamB_eq] at hb; subst hb
        exact Or.inr (Or.inl ⟨a, ham, hab⟩)
    · exact Or.inr (Or.inr hnil)

/-- Every `iotaTail S` satisfies the `\iota`-image admissibility predicate `IsIotaImage`. -/
theorem isIotaImage_iotaTail (S : ShiftedYoungDiagram) :
    IsIotaImage (iotaPrefix S) (iotaTail S) := by
  rw [isIotaImage_iff]
  rcases iotaTail_cases S with ⟨-, hnil⟩ | ⟨-, -, hab, hle⟩ | ⟨-, hab⟩
  · exact Or.inr (Or.inr hnil)
  · refine Or.inr (Or.inl ⟨S.colLen (iotaPrefix S) - 1, ?_, hab⟩)
    have hpos := hab.getElem_pos (by have := hab.two_le_length; omega : 0 < (iotaTail S).length)
    rw [iotaTail_getElem S, Nat.add_zero] at hpos
    omega
  · exact Or.inl ⟨S.numRows - iotaPrefix S, hab⟩

/-- Row count of the reconstructed shifted diagram for an admissible tail sequence `d` at prefix
length `m`. -/
def iotaPreimageRowCount (m : ℕ) (d : List ℕ) : ℕ :=
  if d ≠ [] ∧ seqParamA d = m then m + seqParamB d else m

private theorem isValidShiftedColSeq_iotaPreimage {m : ℕ} {d : List ℕ}
    (hiota : IsIotaImage m d) :
    IsValidShiftedColSeq (iotaPreimageRowCount m d) ((List.range m).map (· + 1) ++ d) := by
  set pref := (List.range m).map (· + 1)
  have hpref_len : pref.length = m := by simp [pref]
  have hpref_get : ∀ j < m, pref.getD j 0 = j + 1 := fun j hj ↦ by
    have hj' : j < pref.length := by simpa [hpref_len] using hj
    rw [List.getD_eq_getElem _ _ hj']
    simp [pref]
  have happ_lt : ∀ j < m, (pref ++ d).getD j 0 = j + 1 := fun j hj ↦ by
    have hj' : j < pref.length := by simpa [hpref_len] using hj
    rw [List.getD_eq_getElem _ _ (by simp [hpref_len]; omega), List.getElem_append_left hj',
      ← List.getD_eq_getElem _ _ hj', hpref_get j hj]
  have happ_ge : ∀ (k : ℕ) (hk : k < d.length), (pref ++ d).getD (m + k) 0 = d[k] :=
    fun k hk ↦ by
      have hlt : m + k < (pref ++ d).length := by simp [hpref_len]; omega
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
      simp [hpref_len]
  rw [isIotaImage_iff] at hiota
  rcases hiota with ⟨b, hab⟩ | ⟨a, ham, hab⟩ | rfl
  · have hne : d ≠ [] := by have := hab.two_le_length; intro h; simp [h] at this
    have hr : iotaPreimageRowCount m d = m + b := by
      simp [iotaPreimageRowCount, hne, hab.seqParamA_eq, hab.seqParamB_eq]
    rw [hr, isValidShiftedColSeq_iff]; right
    rcases hab with ⟨hb1, hbl, hinc, hdec, -⟩
    refine ⟨by omega, by simp [hpref_len]; omega, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j < m
      · exact happ_lt j hjm
      · have hjm' : j - m < d.length := by omega
        have hjb : j - m < b := by omega
        have hj_add : m + (j - m) = j := by omega
        have hj_eq : (pref ++ d).getD j 0 = d[j - m] := by
          have := happ_ge (j - m) hjm'; rwa [hj_add] at this
        rw [hj_eq, hinc (j - m) hjm' hjb]; omega
    · intro i j hi hij hj
      simp only [List.length_append, hpref_len] at hj
      have him : b - 1 ≤ i - m := by omega
      have hjm : j - m < d.length := by omega
      have him_lt : i - m < d.length := by omega
      have hj_eq : (pref ++ d).getD j 0 = d[j - m] := by
        have h := happ_ge (j - m) hjm; rwa [show m + (j - m) = j by omega] at h
      have hi_eq : (pref ++ d).getD i 0 = d[i - m] := by
        have h := happ_ge (i - m) him_lt; rwa [show m + (i - m) = i by omega] at h
      rw [hj_eq, hi_eq]
      exact hdec (i - m) (j - m) him_lt hjm him (by omega)
  · have hr : iotaPreimageRowCount m d = m := by
      simp only [iotaPreimageRowCount, hab.seqParamA_eq, ite_eq_right_iff]
      intro h; omega
    rw [hr, isValidShiftedColSeq_iff]; right
    rcases hab with ⟨-, h1l, hinc, hdec, -⟩
    refine ⟨by omega, by simp [hpref_len], happ_lt, ?_⟩
    intro i j hi hij hj
    simp only [List.length_append, hpref_len] at hj
    by_cases hjm_lt : j < m
    · have hij_eq : i = m - 1 ∧ j = m - 1 := by omega
      rcases hij_eq with ⟨rfl, rfl⟩
      rw [happ_lt (m - 1) (by omega)]
      omega
    · have hjm : j - m < d.length := by omega
      have hj_eq : (pref ++ d).getD j 0 = d[j - m] := by
        have h := happ_ge (j - m) hjm; rwa [show m + (j - m) = j by omega] at h
      by_cases him : i < m
      · have him_eq : i = m - 1 := by omega
        subst him_eq
        rw [happ_lt (m - 1) (by omega), hj_eq]
        have hdec0 := hdec 0 (j - m) (by omega) hjm le_rfl (by omega)
        have hd0 : d[0]'(by omega) = a + 1 := by simpa using hinc 0 (by omega) (by omega)
        omega
      · have him_lt : i - m < d.length := by omega
        have hi_eq : (pref ++ d).getD i 0 = d[i - m] := by
          have h := happ_ge (i - m) him_lt; rwa [show m + (i - m) = i by omega] at h
        rw [hj_eq, hi_eq]
        exact hdec (i - m) (j - m) him_lt hjm (by omega) (by omega)
  · have hr : iotaPreimageRowCount m [] = m := by simp [iotaPreimageRowCount]
    rw [hr, List.append_nil, isValidShiftedColSeq_iff]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl ⟨rfl, by simp [pref]⟩
    · right
      refine ⟨hm, by simp [hpref_len], hpref_get, ?_⟩
      intro i j hi hij hj
      rw [hpref_len] at hj
      have hij_eq : i = m - 1 ∧ j = m - 1 := by omega
      rcases hij_eq with ⟨rfl, rfl⟩
      rw [hpref_get (m - 1) (by omega)]
      omega

private theorem le_iotaPreimageRowCount (m : ℕ) (d : List ℕ) :
    m ≤ iotaPreimageRowCount m d := by
  rw [iotaPreimageRowCount]; split_ifs <;> omega

private theorem seqAltSum_of_isFuTangSequence {d : List ℕ} (hd : IsFuTangSequence d) :
    seqAltSum d = 0 := by
  rcases (isFuTangSequence_iff d).mp hd with rfl | ⟨a, b, hab⟩
  · exact seqAltSum_nil
  · exact hab.2.2.2.2

/-- Inverse reconstruction of a shifted Young diagram from prefix length `m` and an admissible
Fu–Tang tail sequence `d`. -/
def iotaPreimage (m : ℕ) (d : FuTangSequence) (hiota : IsIotaImage m d.1) :
    ShiftedYoungDiagram :=
  shiftedOfColSeq (iotaPreimageRowCount m d.1) ((List.range m).map (· + 1) ++ d.1)
    (by exact isValidShiftedColSeq_iotaPreimage hiota)

private theorem iotaPrefix_iotaPreimage (m : ℕ) (d : FuTangSequence) (hiota : IsIotaImage m d.1) :
    iotaPrefix (iotaPreimage m d hiota) = m := by
  set S := iotaPreimage m d hiota
  have hcol : shiftedColSeq S = (List.range m).map (· + 1) ++ d.1 :=
    shiftedColSeq_shiftedOfColSeq _ _ _
  have hrows : S.numRows = iotaPreimageRowCount m d.1 := numRows_shiftedOfColSeq _ _ _
  have hm_rows : m ≤ S.numRows := hrows ▸ le_iotaPreimageRowCount m d.1
  have htake : (shiftedColSeq S).take m = (List.range m).map (· + 1) := by
    rw [hcol, List.take_left' (by simp)]
  have halt : seqAltSum ((shiftedColSeq S).take m) = seqAltSum (shiftedColSeq S) := by
    rw [htake, hcol, seqAltSum_append, seqAltSum_of_isFuTangSequence d.2, mul_zero, add_zero]
  exact (eq_iotaPrefix_of_altPrefix hm_rows halt).symm

private theorem iotaTail_iotaPreimage (m : ℕ) (d : FuTangSequence) (hiota : IsIotaImage m d.1) :
    iotaTail (iotaPreimage m d hiota) = d.1 := by
  rw [iotaTail_def, iotaPrefix_iotaPreimage, iotaPreimage, shiftedColSeq_shiftedOfColSeq,
    List.drop_left' (by simp)]

private theorem iotaMap_iotaPreimage (m : ℕ) (d : FuTangSequence) (hiota : IsIotaImage m d.1) :
    iotaMap (iotaPreimage m d hiota) =
      (⟨m * (m + 1) / 2, ⟨(m : ℤ), triangularNum_natCast m⟩⟩, d) := by
  apply Prod.ext
  · apply Subtype.ext; dsimp only [iotaMap_apply]
    rw [iotaPrefix_iotaPreimage, triangularNum_natCast]
  · apply Subtype.ext; exact iotaTail_iotaPreimage m d hiota

/-- Exact characterization of the range of Fu–Tang's map `iotaMap`. -/
theorem range_iotaMap :
    Set.range iotaMap =
      {p : {t : ℕ // t ∈ triangularSet} × FuTangSequence |
        ∃ m : ℕ, p.1.1 = m * (m + 1) / 2 ∧ IsIotaImage m p.2.1} := by
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨iotaPrefix S, triangularNum_natCast (iotaPrefix S), isIotaImage_iotaTail S⟩
  · rintro ⟨m, ht, hiota⟩
    refine ⟨iotaPreimage m p.2 hiota, ?_⟩
    rw [iotaMap_iotaPreimage m p.2 hiota]
    ext
    · exact ht.symm
    · rfl

/-- Integer triangular root `(Nat.sqrt (8 * t + 1) - 1) / 2`, recovering `m` from `m(m + 1) / 2`.
-/
def natTriangularRoot (t : ℕ) : ℕ :=
  (Nat.sqrt (8 * t + 1) - 1) / 2

private theorem natTriangularRoot_eq (m : ℕ) :
    natTriangularRoot (m * (m + 1) / 2) = m := by
  rw [natTriangularRoot]
  have hdiv : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
  rcases hdiv with ⟨q, hq⟩
  have hsq : 8 * (m * (m + 1) / 2) + 1 = (2 * m + 1) * (2 * m + 1) := by
    rw [hq, Nat.mul_div_cancel_left _ (by omega)]
    have : 2 * q = m * (m + 1) := hq.symm
    nlinarith
  rw [hsq, ← pow_two, Nat.sqrt_eq']
  omega

/-- Constructive equivalence $\iota : \mathcal{D} \simeq \{(t, \Delta) \in \mathcal{T} \times
\mathcal{S} : \text{admissible}\}$ between strict partitions (as shifted Young diagrams) and
admissible pairs `(m(m+1)/2, d)` under `IsIotaImage`. -/
def iotaEquiv :
    ShiftedYoungDiagram ≃
      {p : {t : ℕ // t ∈ triangularSet} × FuTangSequence //
        ∃ m : ℕ, p.1.1 = m * (m + 1) / 2 ∧ IsIotaImage m p.2.1} where
  toFun S := ⟨iotaMap S, iotaPrefix S, triangularNum_natCast (iotaPrefix S), isIotaImage_iotaTail S⟩
  invFun p :=
    iotaPreimage (natTriangularRoot p.1.1.1) p.1.2 (by
      rcases p.2 with ⟨m, hm, hiota⟩
      rw [hm, natTriangularRoot_eq]
      exact hiota)
  left_inv S := by
    dsimp only
    apply iotaMap_injective
    rw [iotaMap_iotaPreimage]
    apply Prod.ext
    · apply Subtype.ext; dsimp only [iotaMap_apply]
      rw [triangularNum_natCast, natTriangularRoot_eq]
    · rfl
  right_inv p := by
    apply Subtype.ext; dsimp only
    rcases p.2 with ⟨m, hm, -⟩
    rw [iotaMap_iotaPreimage]
    apply Prod.ext
    · apply Subtype.ext; dsimp only; rw [hm, natTriangularRoot_eq, ← hm]
    · rfl

/-- Forward evaluation of `iotaEquiv`. -/
@[simp, grind =]
theorem iotaEquiv_apply (S : ShiftedYoungDiagram) : (iotaEquiv S).1 = iotaMap S := rfl

/-- Column-length sequence of the preimage under `iotaEquiv.symm`. -/
theorem shiftedColSeq_iotaEquiv_symm
    (p : {p : {t : ℕ // t ∈ triangularSet} × FuTangSequence //
      ∃ m : ℕ, p.1.1 = m * (m + 1) / 2 ∧ IsIotaImage m p.2.1})
    {m : ℕ} (hm : p.1.1.1 = m * (m + 1) / 2) :
    shiftedColSeq (iotaEquiv.symm p) = (List.range m).map (· + 1) ++ p.1.2.1 := by
  have hiota : IsIotaImage (natTriangularRoot p.1.1.1) p.1.2.1 := by
    rcases p.2 with ⟨m', hm', hi⟩; rw [hm', natTriangularRoot_eq]; exact hi
  change shiftedColSeq (iotaPreimage (natTriangularRoot p.1.1.1) p.1.2 hiota) = _
  rw [iotaPreimage, shiftedColSeq_shiftedOfColSeq, hm, natTriangularRoot_eq]

/-! ### Unified Fu–Tang Fiber and Strict-Partition Bijections -/

/-- Converts any Fu–Tang sequence `d : FuTangSequence` to a `YoungDiagram`, sending `[]` to `⊥`
and non-empty `(a, b)`-sequences to `(phiEquiv a b d).1`. -/
def fuTangToDiagram (d : FuTangSequence) : YoungDiagram :=
  if h : d.1 = [] then ⊥
  else
    have hab : IsABSequence (seqParamA d.1) (seqParamB d.1) d.1 := by
      rcases (isFuTangSequence_iff d.1).mp d.2 with hnil | ⟨a, b, hab⟩
      · exact absurd hnil h
      · rwa [hab.seqParamA_eq, hab.seqParamB_eq]
    (phiEquiv (seqParamA d.1) (seqParamB d.1) ⟨d.1, hab⟩).1

private theorem fuTangToDiagram_nil {d : FuTangSequence} (hd : d.1 = []) :
    fuTangToDiagram d = ⊥ := by
  rw [fuTangToDiagram, dite_eq_left hd]

private theorem fuTangToDiagram_of_isAB {d : FuTangSequence} {a b : ℕ}
    (hab : IsABSequence a b d.1) :
    fuTangToDiagram d = (phiEquiv a b ⟨d.1, hab⟩).1 := by
  have hne : d.1 ≠ [] := by have := hab.two_le_length; intro h; simp [h] at this
  have ha : seqParamA d.1 = a := hab.seqParamA_eq
  have hb : seqParamB d.1 = b := hab.seqParamB_eq
  rw [fuTangToDiagram, dite_eq_right hne]
  subst ha hb
  rfl

private theorem sum_eq_two_mul_card_fuTangToDiagram (d : FuTangSequence) :
    d.1.sum = 2 * (fuTangToDiagram d).card := by
  rcases (isFuTangSequence_iff d.1).mp d.2 with hnil | ⟨a, b, hab⟩
  · rw [fuTangToDiagram_nil hnil, hnil]; simp
  · rw [fuTangToDiagram_of_isAB hab]
    exact sum_eq_two_mul_card_phiEquiv a b ⟨d.1, hab⟩

/-- Parameter `b` determined by Chu's `a`-Durfee rectangle of `μ` when `a + 1 ≤ μ.rowLen 0`. -/
def pabWitnessB (a : ℕ) (μ : YoungDiagram) : ℕ :=
  if μ.rowLen (durfeeRectHeight (a : ℤ) μ - 1) = a + durfeeRectHeight (a : ℤ) μ then
    2 * durfeeRectHeight (a : ℤ) μ - 1
  else 2 * durfeeRectHeight (a : ℤ) μ

private theorem isInPab_pabWitnessB {a : ℕ} {μ : YoungDiagram} (h0 : a + 1 ≤ μ.rowLen 0) :
    IsInPab a (pabWitnessB a μ) μ := by
  have hm : 1 ≤ durfeeRectHeight (a : ℤ) μ :=
    le_durfeeRectHeight ((fitsDurfeeRect_natCast_iff a μ 1).mpr (Or.inr (by simpa using h0)))
  have hdurf := (durfeeRectHeight_natCast_eq_iff a μ hm).mp rfl
  rw [pabWitnessB]
  split_ifs with heq
  · exact (isInPab_two_mul_sub_one_iff a hm μ).mpr heq
  · exact (isInPab_two_mul_iff a hm μ).mpr ⟨by omega, hdurf.2⟩

private theorem rowLen_zero_eq_zero_iff_bot (μ : YoungDiagram) : μ.rowLen 0 = 0 ↔ μ = ⊥ := by
  refine ⟨fun h0 ↦ YoungDiagram.rowLen_injective (funext fun r ↦ ?_),
    fun h ↦ h ▸ YoungDiagram.rowLen_bot 0⟩
  have hle := μ.rowLen_anti 0 r (Nat.zero_le r)
  rw [YoungDiagram.rowLen_bot]; omega

/-- Inverse of `fuTangToDiagram` on the `m`-th `\iota`-admissible fiber, mapping `⊥` to `[]`,
`1 ≤ μ.rowLen 0 ≤ m` to `S_{μ.rowLen 0 - 1, 1}`, and `m + 1 ≤ μ.rowLen 0` to `S_{m, b}`. -/
def diagramToIotaFiber (m : ℕ) (μ : YoungDiagram) :
    {d : FuTangSequence // IsIotaImage m d.1} :=
  if h0 : μ.rowLen 0 = 0 then
    ⟨⟨[], Or.inl rfl⟩, Or.inr (Or.inr rfl)⟩
  else if hm : μ.rowLen 0 ≤ m then
    let a := μ.rowLen 0 - 1
    let d := (phiEquiv a 1).symm ⟨μ, by exact (isInPab_one_iff a μ).mpr (by omega)⟩
    ⟨⟨d.1, Or.inr ⟨a, 1, d.2⟩⟩, Or.inr (Or.inl ⟨a, by omega, d.2⟩)⟩
  else
    let b := pabWitnessB m μ
    let d := (phiEquiv m b).symm ⟨μ, by exact isInPab_pabWitnessB (by omega)⟩
    ⟨⟨d.1, Or.inr ⟨m, b, d.2⟩⟩, Or.inl ⟨b, d.2⟩⟩

/-- Exact bijection between `iota`-admissible sequences for fixed prefix length `m` and all
`YoungDiagram`s, mapping `[] ↔ ⊥`, `(a, 1)`-sequences (`a + 1 ≤ m`) to `1 ≤ μ.rowLen 0 ≤ m`, and
`(m, b)`-sequences to `m + 1 ≤ μ.rowLen 0`. -/
def iotaFiberEquivDiagram (m : ℕ) :
    {d : FuTangSequence // IsIotaImage m d.1} ≃ YoungDiagram where
  toFun d := fuTangToDiagram d.1
  invFun := diagramToIotaFiber m
  left_inv d := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    rcases (isFuTangSequence_iff d.1.1).mp d.1.2 with hnil | ⟨a, b, hab⟩
    · rw [fuTangToDiagram_nil hnil, diagramToIotaFiber]
      simp [YoungDiagram.rowLen_bot, hnil]
    · rw [fuTangToDiagram_of_isAB hab]
      set μ := (phiEquiv a b ⟨d.1.1, hab⟩).1
      have hμ_pab : IsInPab a b μ := (phiEquiv a b ⟨d.1.1, hab⟩).2
      have hμ_pos : a + 1 ≤ μ.rowLen 0 := (setOf_exists_isInPab a).subset ⟨b, hμ_pab⟩
      have hne0 : μ.rowLen 0 ≠ 0 := by omega
      rcases (isIotaImage_iff m d.1.1).mp d.2 with ⟨b', hab'⟩ | ⟨a', ha'm, hab'⟩ | hnil
      · obtain ⟨ham, hbb'⟩ := hab.unique_ab hab'
        have hm_not : ¬ μ.rowLen 0 ≤ m := by rw [← ham]; omega
        rw [diagramToIotaFiber, dite_eq_right hne0, dite_eq_right hm_not]
        dsimp only
        have hsymm : ∀ m0 (hm0 : m0 = a) b0 (hb0 : b0 = b) (hμ0 : IsInPab m0 b0 μ),
            ((phiEquiv m0 b0).symm ⟨μ, hμ0⟩).1 = d.1.1 := by
          rintro m0 rfl b0 rfl hμ0
          exact congrArg Subtype.val ((phiEquiv m0 b0).left_inv ⟨d.1.1, hab⟩)
        have hb_eq : pabWitnessB m μ = b := by
          have hm_eq : m = a := ham.symm
          rw [hm_eq]; exact (isInPab_pabWitnessB (by omega)).unique_b hμ_pab
        exact hsymm m ham.symm (pabWitnessB m μ) hb_eq _
      · obtain ⟨haa', hb1⟩ := hab.unique_ab hab'
        have hrow : μ.rowLen 0 = a + 1 := (isInPab_one_iff a μ).mp (hb1 ▸ hμ_pab)
        have hm_le : μ.rowLen 0 ≤ m := by omega
        rw [diagramToIotaFiber, dite_eq_right hne0, dite_eq_left hm_le]
        dsimp only
        have hsymm : ∀ a0 (ha0 : a0 = a) b0 (hb0 : b0 = b) (hμ0 : IsInPab a0 b0 μ),
            ((phiEquiv a0 b0).symm ⟨μ, hμ0⟩).1 = d.1.1 := by
          rintro a0 rfl b0 rfl hμ0
          exact congrArg Subtype.val ((phiEquiv a0 b0).left_inv ⟨d.1.1, hab⟩)
        exact hsymm (μ.rowLen 0 - 1) (by omega) 1 hb1.symm _
      · have := hab.two_le_length; simp [hnil] at this
  right_inv μ := by
    dsimp only [diagramToIotaFiber]
    split_ifs with h0 hm
    · rw [fuTangToDiagram_nil rfl, (rowLen_zero_eq_zero_iff_bot μ).mp h0]
    · set a := μ.rowLen 0 - 1
      set d := (phiEquiv a 1).symm ⟨μ, (isInPab_one_iff a μ).mpr (by omega)⟩
      rw [fuTangToDiagram_of_isAB d.2]
      exact congrArg Subtype.val ((phiEquiv a 1).right_inv _)
    · set b := pabWitnessB m μ
      set d := (phiEquiv m b).symm ⟨μ, isInPab_pabWitnessB (by omega)⟩
      rw [fuTangToDiagram_of_isAB d.2]
      exact congrArg Subtype.val ((phiEquiv m b).right_inv _)

/-- Unfolding `iotaFiberEquivDiagram` in the forward direction. -/
@[simp, grind =]
theorem iotaFiberEquivDiagram_apply (m : ℕ) (d : {d : FuTangSequence // IsIotaImage m d.1}) :
    iotaFiberEquivDiagram m d = fuTangToDiagram d.1 := rfl

/-- Evaluation of `iotaFiberEquivDiagram` on the empty tail `[]`. -/
theorem iotaFiberEquivDiagram_nil (m : ℕ) (h : IsIotaImage m []) :
    iotaFiberEquivDiagram m ⟨⟨[], Or.inl rfl⟩, h⟩ = ⊥ :=
  fuTangToDiagram_nil (d := ⟨[], Or.inl rfl⟩) rfl

/-- Evaluation of `iotaFiberEquivDiagram` on an `(a, b)`-sequence tail. -/
theorem iotaFiberEquivDiagram_of_isAB {m a b : ℕ}
    (d : {d : FuTangSequence // IsIotaImage m d.1}) (hab : IsABSequence a b d.1.1) :
    iotaFiberEquivDiagram m d = (phiEquiv a b ⟨d.1.1, hab⟩).1 :=
  fuTangToDiagram_of_isAB hab

/-- Weight-halving identity $|\Delta| = 2 |\pi|$ on `iotaFiberEquivDiagram`. -/
theorem sum_eq_two_mul_card_iotaFiberEquivDiagram (m : ℕ)
    (d : {d : FuTangSequence // IsIotaImage m d.1}) :
    d.1.1.sum = 2 * (iotaFiberEquivDiagram m d).card :=
  sum_eq_two_mul_card_fuTangToDiagram d.1

/-- Master Fu–Tang bijection `ShiftedYoungDiagram ≃ ℤ × YoungDiagram`, decomposing a strict
partition `S` into its BG-rank `k = bgRank S.shape` and weight-halved diagram `π` satisfying
`|S| = (2k^2 - k) + 2|π|`. -/
def fuTangStrictEquiv : ShiftedYoungDiagram ≃ ℤ × YoungDiagram where
  toFun S :=
    (bgRank S.shape, iotaFiberEquivDiagram (iotaPrefix S)
      ⟨⟨iotaTail S, isFuTangSequence_iotaTail S⟩, by exact isIotaImage_iotaTail S⟩)
  invFun kp :=
    let m := bgTriangularIndex kp.1
    let d := (iotaFiberEquivDiagram m).symm kp.2
    iotaPreimage m d.1 d.2
  left_inv S := by
    dsimp only
    set m := iotaPrefix S
    have hm : bgTriangularIndex (bgRank S.shape) = m := rfl
    have hinv : (iotaFiberEquivDiagram m).symm
        (iotaFiberEquivDiagram m ⟨⟨iotaTail S, isFuTangSequence_iotaTail S⟩,
          isIotaImage_iotaTail S⟩) =
        ⟨⟨iotaTail S, isFuTangSequence_iotaTail S⟩, isIotaImage_iotaTail S⟩ :=
      (iotaFiberEquivDiagram m).left_inv _
    apply iotaMap_injective
    rw [hm, hinv, iotaMap_iotaPreimage]
    apply Prod.ext
    · apply Subtype.ext; dsimp only [iotaMap_apply]; rw [triangularNum_natCast]
    · rfl
  right_inv kp := by
    dsimp only
    set m := bgTriangularIndex kp.1
    set d := (iotaFiberEquivDiagram m).symm kp.2
    set S := iotaPreimage m d.1 d.2
    have hpref : iotaPrefix S = m := iotaPrefix_iotaPreimage m d.1 d.2
    have htail : iotaTail S = d.1.1 := iotaTail_iotaPreimage m d.1 d.2
    have hrank : bgRank S.shape = kp.1 := by
      rw [iotaPrefix_def] at hpref
      exact bgTriangularIndexEquiv.injective hpref
    apply Prod.ext hrank
    have hcast : ∀ (m0 : ℕ) (hm0 : m0 = bgTriangularIndex kp.1)
        (t : List ℕ) (ht : t = ((iotaFiberEquivDiagram (bgTriangularIndex kp.1)).symm kp.2).1.1)
        (hf : IsFuTangSequence t) (hi : IsIotaImage m0 t),
        iotaFiberEquivDiagram m0 ⟨⟨t, hf⟩, hi⟩ = kp.2 := by
      intro m0 hm0 t ht hf hi
      subst m0 t
      exact (iotaFiberEquivDiagram _).right_inv kp.2
    exact hcast (iotaPrefix S) hpref (iotaTail S) htail _ _

/-- The first component of `fuTangStrictEquiv S` is `bgRank S.shape`. -/
@[simp, grind =]
theorem fuTangStrictEquiv_fst (S : ShiftedYoungDiagram) :
    (fuTangStrictEquiv S).1 = bgRank S.shape := rfl

/-- The second component of `fuTangStrictEquiv S` is `iotaFiberEquivDiagram (iotaPrefix S)` applied
to `iotaTail S`. -/
theorem fuTangStrictEquiv_snd (S : ShiftedYoungDiagram) :
    (fuTangStrictEquiv S).2 =
      iotaFiberEquivDiagram (iotaPrefix S)
        ⟨⟨iotaTail S, isFuTangSequence_iotaTail S⟩, isIotaImage_iotaTail S⟩ := rfl

/-- Weight decomposition identity $|S| = (2 k^2 - k) + 2 |\pi|$ for `fuTangStrictEquiv`. -/
theorem card_eq_fuTangStrictEquiv (S : ShiftedYoungDiagram) :
    (S.card : ℤ) =
      (2 * (bgRank S.shape) ^ 2 - bgRank S.shape) + 2 * ((fuTangStrictEquiv S).2.card : ℤ) := by
  have hcard := card_eq_iotaMap S
  dsimp only [iotaMap_apply] at hcard
  have htri : (triangularNum (iotaPrefix S : ℤ) : ℤ) =
      2 * (bgRank S.shape) ^ 2 - bgRank S.shape := by
    rw [iotaPrefix_def]; exact intCast_triangularNum_bgTriangularIndex (bgRank S.shape)
  have hsum : (iotaTail S).sum = 2 * (fuTangStrictEquiv S).2.card := by
    rw [fuTangStrictEquiv_snd]
    exact sum_eq_two_mul_card_iotaFiberEquivDiagram (iotaPrefix S)
      ⟨⟨iotaTail S, isFuTangSequence_iotaTail S⟩, isIotaImage_iotaTail S⟩
  omega

/-- The preimage under `fuTangStrictEquiv.symm (k, π)` has BG-rank `k`. -/
@[simp, grind =]
theorem bgRank_fuTangStrictEquiv_symm (k : ℤ) (π : YoungDiagram) :
    bgRank (fuTangStrictEquiv.symm (k, π)).shape = k := by
  have h : (fuTangStrictEquiv (fuTangStrictEquiv.symm (k, π))).1 = k :=
    congrArg Prod.fst (fuTangStrictEquiv.right_inv (k, π))
  rwa [fuTangStrictEquiv_fst] at h

/-- Weight identity for `fuTangStrictEquiv.symm (k, π)`. -/
theorem card_fuTangStrictEquiv_symm (k : ℤ) (π : YoungDiagram) :
    ((fuTangStrictEquiv.symm (k, π)).card : ℤ) = (2 * k ^ 2 - k) + 2 * (π.card : ℤ) := by
  have h := card_eq_fuTangStrictEquiv (fuTangStrictEquiv.symm (k, π))
  have hfst := bgRank_fuTangStrictEquiv_symm k π
  have hsnd : (fuTangStrictEquiv (fuTangStrictEquiv.symm (k, π))).2 = π :=
    congrArg Prod.snd (fuTangStrictEquiv.right_inv (k, π))
  rw [hfst, hsnd] at h
  exact h

/-- Fiber equivalence `{S : ShiftedYoungDiagram // bgRank S.shape = k} ≃ YoungDiagram` induced by
`fuTangStrictEquiv`. -/
def fuTangFiberEquiv (k : ℤ) :
    {S : ShiftedYoungDiagram // bgRank S.shape = k} ≃ YoungDiagram where
  toFun S := (fuTangStrictEquiv S.1).2
  invFun π := ⟨fuTangStrictEquiv.symm (k, π), by exact bgRank_fuTangStrictEquiv_symm k π⟩
  left_inv S := by
    apply Subtype.ext; dsimp only
    have hpair : (k, (fuTangStrictEquiv S.1).2) = fuTangStrictEquiv S.1 :=
      Prod.ext (by rw [fuTangStrictEquiv_fst, S.2]) rfl
    exact (congrArg fuTangStrictEquiv.symm hpair).trans (fuTangStrictEquiv.left_inv S.1)
  right_inv π := congrArg Prod.snd (fuTangStrictEquiv.right_inv (k, π))

/-- Evaluation of `fuTangFiberEquiv`. -/
@[simp, grind =]
theorem fuTangFiberEquiv_apply (k : ℤ) (S : {S : ShiftedYoungDiagram // bgRank S.shape = k}) :
    fuTangFiberEquiv k S = (fuTangStrictEquiv S.1).2 := rfl

/-! ### Section 3: Lemma 3.2 Erratum, Repaired Trichotomy, and Lemma 3.3 -/

/-- The set $\mathcal{D}_{n, k}^{N, \nu}$ of strict partitions of `n` with BG-rank `k` and
largest part at most `2 * N + ν`. -/
def StrictBgBounded (n : ℕ) (k : ℤ) (N ν : ℕ) : Type :=
  {p : n.Partition //
    p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k ∧ p.largestPart ≤ 2 * N + ν}

/-- The set $\mathcal{P}_{(n - 2k^2 + k)/2, L, m}$ of target Young diagrams `π` satisfying
`2 |π| = n - (2k^2 - k)`, largest part `π.rowLen 0 ≤ L`, and part count `π.colLen 0 ≤ m`. -/
def BoundedTargetDiagram (n : ℕ) (k L m : ℤ) : Type :=
  {π : YoungDiagram //
    2 * (π.card : ℤ) = (n : ℤ) - (2 * k ^ 2 - k) ∧ (π.rowLen 0 : ℤ) ≤ L ∧ (π.colLen 0 : ℤ) ≤ m}

/-- Prefix-length formula: for any shifted Young diagram `S` of BG-rank `k`, the
prefix length `iotaPrefix S` equals `-2 * k` for `k ≤ 0` and `2 * k - 1` for `0 < k`. -/
theorem iotaPrefix_eq_of_bgRank {S : ShiftedYoungDiagram} {k : ℤ} (hk : bgRank S.shape = k) :
    iotaPrefix S = if k ≤ 0 then (-2 * k).toNat else (2 * k - 1).toNat := by
  rw [iotaPrefix_def, hk, bgTriangularIndex_def]

/-- Counterexample (`k > 0`) to the unqualified claim `seqParamA (iotaTail S) = 2k - 1`: the
strict partition `(3)` in $\mathcal{D}_{3, 1}^{2, 0}$ has `iotaTail S = [1, 1]`, which is a
`(0, 1)`-sequence with `seqParamA (iotaTail S) = 0 ≠ (2 * 1 - 1).toNat`. -/
theorem relka_counterexample_pos :
    ∃ p : StrictBgBounded 3 1 2 0,
      let S := (strictPartitionEquivShifted 3 (2 * 2 + 0) ⟨p.1, p.2.1, p.2.2.2⟩).1
      iotaTail S = [1, 1] ∧ IsABSequence 0 1 (iotaTail S) ∧
        seqParamA (iotaTail S) = 0 ∧ seqParamA (iotaTail S) ≠ (2 * (1 : ℤ) - 1).toNat := by
  let p0 : Nat.Partition 3 := Nat.Partition.indiscrete 3
  have hp0_dist : p0 ∈ Nat.Partition.distincts 3 := by
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and, p0,
      Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0), Multiset.nodup_singleton]
  have hp0_large : p0.largestPart ≤ 2 * 2 + 0 := by
    rw [Nat.Partition.largestPart_indiscrete]; decide
  have hS_shape :
      (ShiftedYoungDiagram.equivStrictPartition.symm
        ⟨YoungDiagram.ofPartition p0, isStrictPartition_ofPartition_iff.mpr hp0_dist⟩).shape =
        YoungDiagram.ofPartition p0 :=
    ShiftedYoungDiagram.equivStrictPartition_symm_shape _
  let S0 : ShiftedYoungDiagram :=
    ShiftedYoungDiagram.equivStrictPartition.symm
      ⟨YoungDiagram.ofPartition p0, isStrictPartition_ofPartition_iff.mpr hp0_dist⟩
  have hS0_rows : S0.numRows = 1 := by
    rw [ShiftedYoungDiagram.numRows_def, hS_shape, YoungDiagram.colLen_zero_ofPartition]
    simp [p0, Nat.Partition.indiscrete_parts]
  have hS0_row0 : S0.rowLen 0 = 3 := by
    rw [ShiftedYoungDiagram.rowLen_def, hS_shape, ← Nat.Partition.largestPart_eq_rowLen_zero,
      Nat.Partition.largestPart_indiscrete]
  have hS0_seq : shiftedColSeq S0 = [1, 1, 1] := by
    refine List.ext_getElem (by rw [length_shiftedColSeq, hS0_row0]; rfl) fun j hj₁ hj₂ ↦ ?_
    rw [getElem_shiftedColSeq, colLen_eq_card_filter_numRows, hS0_rows, Finset.range_one]
    have hj3 : j < 3 := by simpa using hj₂
    have hj0 : 0 ≤ j := Nat.zero_le j
    have hlt : j < 0 + S0.rowLen 0 := by rw [hS0_row0, Nat.zero_add]; exact hj3
    rw [Finset.filter_true_of_mem (fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; subst hi; exact ⟨hj0, hlt⟩)]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hS0_bg : bgRank S0.shape = 1 := by
    have halt := sum_alt_colLen_eq_neg_bgRank S0
    rw [hS0_row0] at halt
    have hlhs : (∑ j ∈ Finset.range 3, (-1) ^ (j + 1) * (S0.colLen j : ℤ)) =
        ∑ j ∈ Finset.range 3,
          (-1) ^ (j + 1) * ((([1, 1, 1] : List ℕ).getD j 0 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← getD_shiftedColSeq, hS0_seq]
    rw [hlhs] at halt
    have heval : (∑ j ∈ Finset.range 3,
        (-1) ^ (j + 1) * ((([1, 1, 1] : List ℕ).getD j 0 : ℕ) : ℤ)) = -1 := by decide
    omega
  have hp0_bg : partitionBgRank p0 = 1 := by
    rw [partitionBgRank_def, ← hS_shape]; exact hS0_bg
  refine ⟨⟨p0, hp0_dist, hp0_bg, hp0_large⟩, ?_⟩
  change let S := (strictPartitionEquivShifted 3 (2 * 2 + 0) ⟨p0, hp0_dist, hp0_large⟩).1
    iotaTail S = [1, 1] ∧ IsABSequence 0 1 (iotaTail S) ∧
      seqParamA (iotaTail S) = 0 ∧ seqParamA (iotaTail S) ≠ (2 * (1 : ℤ) - 1).toNat
  have hS_eq : (strictPartitionEquivShifted 3 (2 * 2 + 0) ⟨p0, hp0_dist, hp0_large⟩).1 = S0 := rfl
  rw [hS_eq]
  have hpref : iotaPrefix S0 = 1 := by
    rw [iotaPrefix_eq_of_bgRank hS0_bg]; decide
  have htail : iotaTail S0 = [1, 1] := by
    rw [iotaTail_def, hpref, hS0_seq]; decide
  refine ⟨htail, ?_, ?_, ?_⟩ <;> rw [htail] <;> decide

/-- Counterexample (`k ≤ 0`) to the unqualified claim `seqParamA (iotaTail S) = -2k`: the strict
partition `(4, 3)` in $\mathcal{D}_{7, -1}^{2, 0}$ has `iotaTail S = [2, 2]`, which is a
`(1, 1)`-sequence with `seqParamA (iotaTail S) = 1 ≠ (-2 * (-1)).toNat`. -/
theorem relka_counterexample_neg :
    ∃ p : StrictBgBounded 7 (-1) 2 0,
      let S := (strictPartitionEquivShifted 7 (2 * 2 + 0) ⟨p.1, p.2.1, p.2.2.2⟩).1
      iotaTail S = [2, 2] ∧ IsABSequence 1 1 (iotaTail S) ∧
        seqParamA (iotaTail S) = 1 ∧ seqParamA (iotaTail S) ≠ (-2 * (-1 : ℤ)).toNat := by
  let μ0 : YoungDiagram := YoungDiagram.ofRowLens [4, 3] (by decide)
  have hμ0_lens : μ0.rowLens = [4, 3] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
  have hμ0_card : μ0.card = 7 := by
    rw [← YoungDiagram.sum_rowLens_eq_card, hμ0_lens]; rfl
  let p0 : Nat.Partition 7 := μ0.toPartition hμ0_card
  have hp0_of : YoungDiagram.ofPartition p0 = μ0 := YoungDiagram.ofPartition_toPartition hμ0_card
  have hp0_dist : p0 ∈ Nat.Partition.distincts 7 := by
    rw [← isStrictPartition_ofPartition_iff, hp0_of]
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro i hi
    have hrow : ∀ r, μ0.rowLen r = ([4, 3] : List ℕ).getD r 0 := fun r ↦ by
      rw [← YoungDiagram.getD_rowLens, hμ0_lens]
    rw [hrow i] at hi ⊢; rw [hrow (i + 1)]
    rcases i with _ | _ | i <;> simp at hi ⊢
  have hp0_large : p0.largestPart ≤ 2 * 2 + 0 := by
    rw [Nat.Partition.largestPart_eq_rowLen_zero, hp0_of, ← YoungDiagram.getD_rowLens, hμ0_lens]
    decide
  let S0 : ShiftedYoungDiagram :=
    ShiftedYoungDiagram.equivStrictPartition.symm
      ⟨YoungDiagram.ofPartition p0, isStrictPartition_ofPartition_iff.mpr hp0_dist⟩
  have hS_shape : S0.shape = μ0 := by
    dsimp only [S0]; rw [ShiftedYoungDiagram.equivStrictPartition_symm_shape]; exact hp0_of
  have hS0_rows : S0.numRows = 2 := by
    rw [ShiftedYoungDiagram.numRows_def, hS_shape, ← YoungDiagram.length_rowLens, hμ0_lens]; rfl
  have hS0_row : ∀ r, S0.rowLen r = ([4, 3] : List ℕ).getD r 0 := fun r ↦ by
    rw [ShiftedYoungDiagram.rowLen_def, hS_shape, ← YoungDiagram.getD_rowLens, hμ0_lens]
  have hS0_seq : shiftedColSeq S0 = [1, 2, 2, 2] := by
    refine List.ext_getElem (by rw [length_shiftedColSeq, hS0_row 0]; rfl) fun j hj₁ hj₂ ↦ ?_
    rw [getElem_shiftedColSeq, colLen_eq_card_filter_numRows, hS0_rows]
    have hj4 : j < 4 := by simpa using hj₂
    have hcongr : (Finset.range 2).filter (fun i ↦ i ≤ j ∧ j < i + S0.rowLen i) =
        (Finset.range 2).filter (fun i ↦ i ≤ j ∧ j < i + ([4, 3] : List ℕ).getD i 0) :=
      Finset.filter_congr fun i _ ↦ by rw [hS0_row i]
    rw [hcongr, ← List.getD_eq_getElem _ 0 hj₂]
    rcases j with _ | _ | _ | _ | j <;> first | decide | omega
  have hS0_bg : bgRank S0.shape = -1 := by
    have halt := sum_alt_colLen_eq_neg_bgRank S0
    rw [hS0_row 0] at halt
    change ∑ j ∈ Finset.range 4, (-1) ^ (j + 1) * (S0.colLen j : ℤ) = -bgRank S0.shape at halt
    have hlhs : (∑ j ∈ Finset.range 4, (-1) ^ (j + 1) * (S0.colLen j : ℤ)) =
        ∑ j ∈ Finset.range 4,
          (-1) ^ (j + 1) * ((([1, 2, 2, 2] : List ℕ).getD j 0 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← getD_shiftedColSeq, hS0_seq]
    rw [hlhs] at halt
    have heval : (∑ j ∈ Finset.range 4,
        (-1) ^ (j + 1) * ((([1, 2, 2, 2] : List ℕ).getD j 0 : ℕ) : ℤ)) = 1 := by decide
    omega
  have hp0_bg : partitionBgRank p0 = -1 := by
    rw [partitionBgRank_def, hp0_of, ← hS_shape]; exact hS0_bg
  refine ⟨⟨p0, hp0_dist, hp0_bg, hp0_large⟩, ?_⟩
  change let S := (strictPartitionEquivShifted 7 (2 * 2 + 0) ⟨p0, hp0_dist, hp0_large⟩).1
    iotaTail S = [2, 2] ∧ IsABSequence 1 1 (iotaTail S) ∧
      seqParamA (iotaTail S) = 1 ∧ seqParamA (iotaTail S) ≠ (-2 * (-1 : ℤ)).toNat
  have hS_eq : (strictPartitionEquivShifted 7 (2 * 2 + 0) ⟨p0, hp0_dist, hp0_large⟩).1 = S0 := rfl
  rw [hS_eq]
  have hpref : iotaPrefix S0 = 2 := by
    rw [iotaPrefix_eq_of_bgRank hS0_bg]; decide
  have htail : iotaTail S0 = [2, 2] := by
    rw [iotaTail_def, hpref, hS0_seq]; decide
  refine ⟨htail, ?_, ?_, ?_⟩ <;> rw [htail] <;> decide

/-- Sharp trichotomy for `iotaTail S`: for any shifted Young diagram `S` of BG-rank `k` and
prefix length `m := bgTriangularIndex k`, either `S.rowLen 0 = m` (`iotaTail S = []`), or
`S.numRows = m < S.rowLen 0` (`IsABSequence (seqParamA (iotaTail S)) 1 (iotaTail S)` with
`seqParamA (iotaTail S) + 1 ≤ m`), or `m < S.numRows`
(`IsABSequence m (S.numRows - m) (iotaTail S)` with `seqParamA (iotaTail S) = m`). -/
theorem repaired_relka_trichotomy {S : ShiftedYoungDiagram} {k : ℤ} (hk : bgRank S.shape = k) :
    let m := bgTriangularIndex k
    (S.rowLen 0 = m ∧ iotaTail S = []) ∨
      (S.numRows = m ∧ m < S.rowLen 0 ∧
        IsABSequence (seqParamA (iotaTail S)) 1 (iotaTail S) ∧ seqParamA (iotaTail S) + 1 ≤ m) ∨
      (m < S.numRows ∧
        IsABSequence m (S.numRows - m) (iotaTail S) ∧ seqParamA (iotaTail S) = m) := by
  have hm_eq : iotaPrefix S = bgTriangularIndex k := by rw [iotaPrefix_def, hk]
  rcases iotaTail_cases S with ⟨htop, hnil⟩ | ⟨hrows, htop, hab, hle⟩ | ⟨hrows, hab⟩
  · exact Or.inl ⟨hm_eq ▸ htop, hnil⟩
  · right; left
    have hpos := hab.getElem_pos (by have := hab.two_le_length; omega : 0 < (iotaTail S).length)
    rw [iotaTail_getElem S, Nat.add_zero] at hpos
    have ha : seqParamA (iotaTail S) = S.colLen (iotaPrefix S) - 1 := hab.seqParamA_eq
    refine ⟨hm_eq ▸ hrows, hm_eq ▸ htop, ?_, ?_⟩
    · rwa [ha]
    · rw [ha, ← hm_eq]; omega
  · right; right
    rw [hm_eq] at hrows hab
    exact ⟨hrows, hab, hab.seqParamA_eq⟩

/-- When `bgTriangularIndex k < S.numRows`, the tail `iotaTail S` is a genuine
`(bgTriangularIndex k, S.numRows - bgTriangularIndex k)`-sequence with
`seqParamA (iotaTail S) = bgTriangularIndex k`. -/
theorem seqParamA_iotaTail_eq_of_lt_numRows {S : ShiftedYoungDiagram} {k : ℤ}
    (hk : bgRank S.shape = k) (hlt : bgTriangularIndex k < S.numRows) :
    IsABSequence (bgTriangularIndex k) (S.numRows - bgTriangularIndex k) (iotaTail S) ∧
      seqParamA (iotaTail S) = bgTriangularIndex k := by
  rcases repaired_relka_trichotomy hk with ⟨htop, -⟩ | ⟨hrows, -, -⟩ | ⟨-, hab, ha⟩
  · have := numRows_le_rowLen_zero S; omega
  · omega
  · exact ⟨hab, ha⟩

/-- Exact formula for the last occupied block index of `(fuTangStrictEquiv S).2` when
`iotaTail S ≠ []`: it equals `S.rowLen 0 - iotaPrefix S - 1`. -/
theorem lastBlockIndex_eq_rowLen_sub (S : ShiftedYoungDiagram) (hne : iotaTail S ≠ []) :
    lastBlockIndex (seqParamA (iotaTail S)) (fuTangStrictEquiv S).2 =
      S.rowLen 0 - iotaPrefix S - 1 := by
  rcases (isFuTangSequence_iff (iotaTail S)).mp (isFuTangSequence_iotaTail S) with
      hnil | ⟨a, b, hab⟩
  · exact absurd hnil hne
  · let Δ : ABSequence a b := ⟨iotaTail S, hab⟩
    rw [fuTangStrictEquiv_snd, iotaFiberEquivDiagram_of_isAB _ hab, hab.seqParamA_eq]
    have hlen : Δ.1.length = S.rowLen 0 - iotaPrefix S := length_iotaTail S
    rw [lastBlockIndex_phiEquiv a b Δ, hlen]

/-- Upper bound on the last occupied block index: when `iotaTail S ≠ []`, the last occupied block
index of `(fuTangStrictEquiv S).2` is at most `S.rowLen 0 - seqParamA (iotaTail S) - 1`. -/
theorem lastBlockIndex_le_rowLen_sub (S : ShiftedYoungDiagram) (hne : iotaTail S ≠ []) :
    lastBlockIndex (seqParamA (iotaTail S)) (fuTangStrictEquiv S).2 ≤
      S.rowLen 0 - seqParamA (iotaTail S) - 1 := by
  rw [lastBlockIndex_eq_rowLen_sub S hne]
  have ha_le : seqParamA (iotaTail S) ≤ iotaPrefix S := by
    rcases repaired_relka_trichotomy (rfl : bgRank S.shape = bgRank S.shape) with
        ⟨-, hnil⟩ | ⟨-, -, -, hle⟩ | ⟨-, -, heq⟩
    · exact absurd hnil hne
    · rw [iotaPrefix_def]; omega
    · rw [iotaPrefix_def, heq]
  omega

/-! ### Section 3: Bounded Bijections `\psi_-`, `\psi_+`, `\psi_+^\ast` and Theorem 3.1 -/

private theorem pab_one_row_col {a : ℕ} {S : ShiftedYoungDiagram}
    (hab : IsABSequence a 1 (iotaTail S)) :
    (fuTangStrictEquiv S).2.rowLen 0 = a + 1 ∧
      (iotaTail S).length = 2 * (fuTangStrictEquiv S).2.colLen 0 ∧
      1 ≤ (fuTangStrictEquiv S).2.colLen 0 := by
  let Δ : ABSequence a 1 := ⟨iotaTail S, hab⟩
  have hπ_pab : (fuTangStrictEquiv S).2 = (phiEquiv a 1 Δ).1 := by
    rw [fuTangStrictEquiv_snd, iotaFiberEquivDiagram_of_isAB _ hab]
  have hrow_π : (fuTangStrictEquiv S).2.rowLen 0 = a + 1 := by
    rw [hπ_pab]; exact (isInPab_one_iff a _).mp (phiEquiv a 1 Δ).2
  let P : PabPartition a 1 := ⟨(fuTangStrictEquiv S).2, (isInPab_one_iff a _).mpr hrow_π⟩
  have h1 : P = phiEquiv a 1 Δ := Subtype.ext hπ_pab
  have hsymm : ((phiEquiv a 1).symm P).1 = iotaTail S := by
    rw [h1]; exact congrArg Subtype.val ((phiEquiv a 1).left_inv Δ)
  have hlen : (iotaTail S).length = 2 * (fuTangStrictEquiv S).2.colLen 0 :=
    hsymm ▸ length_phiEquiv_symm_pab_one a P
  have h2 := hab.two_le_length
  exact ⟨hrow_π, hlen, by omega⟩

private theorem pab_mb_stats (m b : ℕ) {S : ShiftedYoungDiagram}
    (hab : IsABSequence m b (iotaTail S)) :
    lastBlockIndex m (fuTangStrictEquiv S).2 = (iotaTail S).length - 1 ∧
      (fuTangStrictEquiv S).2.rowLen 0 = m + 1 + evenBlockCount m (fuTangStrictEquiv S).2 ∧
      evenBlockCount m (fuTangStrictEquiv S).2 ≤ lastBlockIndex m (fuTangStrictEquiv S).2 / 2 ∧
      (fuTangStrictEquiv S).2.colLen 0 ≤ (lastBlockIndex m (fuTangStrictEquiv S).2 + 1) / 2 ∧
      (lastBlockIndex m (fuTangStrictEquiv S).2 =
          2 * evenBlockCount m (fuTangStrictEquiv S).2 ∨
        (lastBlockIndex m (fuTangStrictEquiv S).2 =
            2 * (fuTangStrictEquiv S).2.colLen 0 - 1 ∧
          1 ≤ (fuTangStrictEquiv S).2.colLen 0)) := by
  let Δ : ABSequence m b := ⟨iotaTail S, hab⟩
  have hπ_pab : (fuTangStrictEquiv S).2 = (phiEquiv m b Δ).1 := by
    rw [fuTangStrictEquiv_snd, iotaFiberEquivDiagram_of_isAB _ hab]
  have hI : lastBlockIndex m (fuTangStrictEquiv S).2 = (iotaTail S).length - 1 := by
    have h := lastBlockIndex_phiEquiv m b Δ; rwa [← hπ_pab] at h
  have hrow : (fuTangStrictEquiv S).2.rowLen 0 =
      m + 1 + evenBlockCount m (fuTangStrictEquiv S).2 := by
    have h := rowLen_zero_phiEquiv m b Δ; rwa [← hπ_pab] at h
  have hcol : (fuTangStrictEquiv S).2.colLen 0 ≤
      (lastBlockIndex m (fuTangStrictEquiv S).2 + 1) / 2 := by
    have h := colLen_zero_phiEquiv_le m b Δ; rwa [← hπ_pab] at h
  refine ⟨hI, hrow, evenBlockCount_le_div_two m _, hcol, ?_⟩
  rcases Nat.even_or_odd (lastBlockIndex m (fuTangStrictEquiv S).2) with h_even | h_odd
  · exact Or.inl (lastBlockIndex_eq_two_mul_evenBlockCount_of_even (by omega) h_even)
  · refine Or.inr ⟨lastBlockIndex_eq_two_mul_colLen_sub_one_of_odd h_odd, ?_⟩
    by_contra! h0
    have hbot : (fuTangStrictEquiv S).2 = ⊥ := (rowLen_zero_eq_zero_iff_bot _).mp
      (YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := (fuTangStrictEquiv S).2) (i := 0) (by omega))
    rw [hbot, lastBlockIndex_bot] at h_odd
    exact Nat.not_odd_zero h_odd

private theorem rowLen_zero_le_iff_of_nonpos {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ)
    {S : ShiftedYoungDiagram} {k : ℤ} (hk : bgRank S.shape = k) (hk0 : k ≤ 0) :
    S.rowLen 0 ≤ 2 * N + ν ↔
      ((fuTangStrictEquiv S).2.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
        ((fuTangStrictEquiv S).2.colLen 0 : ℤ) ≤ (N : ℤ) + k := by
  set u := (-k).toNat
  have hu : (u : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  have hm : iotaPrefix S = 2 * u := Int.ofNat_inj.mp (by
    rw [iotaPrefix_def, hk, intCast_bgTriangularIndex_of_nonpos hk0]; push_cast; omega)
  have hm_top : iotaPrefix S ≤ S.rowLen 0 := iotaPrefix_le_rowLen_zero S
  rcases iotaTail_cases S with ⟨htop, hnil⟩ | ⟨hrows, htop, hab, hle_m⟩ | ⟨hrows, hab⟩
  · have hbot : (fuTangStrictEquiv S).2 = ⊥ := by
      rw [fuTangStrictEquiv_snd, iotaFiberEquivDiagram_apply, fuTangToDiagram_nil hnil]
    rw [hbot, YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
    rcases hν with rfl | rfl <;> omega
  · obtain ⟨hrow_π, hlen_tail, hcol_pos⟩ := pab_one_row_col hab
    have hlen := length_iotaTail S
    have hpos := hab.getElem_pos (by have := hab.two_le_length; omega : 0 < (iotaTail S).length)
    rw [iotaTail_getElem S, Nat.add_zero] at hpos
    rcases hν with rfl | rfl <;> omega
  · obtain ⟨hI, hrow_π, hE_le, hcol_le, hparity⟩ :=
      pab_mb_stats (iotaPrefix S) (S.numRows - iotaPrefix S) hab
    have h2_len : 2 ≤ (iotaTail S).length := hab.two_le_length
    have hlen := length_iotaTail S
    rcases hparity with hI_eq | ⟨hI_eq, hcol_pos⟩ <;> rcases hν with rfl | rfl <;> omega

private theorem rowLen_zero_le_iff_of_pos {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ)
    {S : ShiftedYoungDiagram} {k : ℤ} (hk : bgRank S.shape = k) (hk0 : 0 < k) :
    S.rowLen 0 ≤ 2 * N + ν ↔
      ((fuTangStrictEquiv S).2.rowLen 0 : ℤ) ≤ (N : ℤ) + k ∧
        ((fuTangStrictEquiv S).2.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k := by
  set u := (k - 1).toNat
  have hu : (u : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hm : iotaPrefix S = 2 * u + 1 := Int.ofNat_inj.mp (by
    rw [iotaPrefix_def, hk, intCast_bgTriangularIndex_of_pos hk0]; push_cast; omega)
  have hm_top : iotaPrefix S ≤ S.rowLen 0 := iotaPrefix_le_rowLen_zero S
  rcases iotaTail_cases S with ⟨htop, hnil⟩ | ⟨hrows, htop, hab, hle_m⟩ | ⟨hrows, hab⟩
  · have hbot : (fuTangStrictEquiv S).2 = ⊥ := by
      rw [fuTangStrictEquiv_snd, iotaFiberEquivDiagram_apply, fuTangToDiagram_nil hnil]
    rw [hbot, YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]
    rcases hν with rfl | rfl <;> omega
  · obtain ⟨hrow_π, hlen_tail, hcol_pos⟩ := pab_one_row_col hab
    have hlen := length_iotaTail S
    have hpos := hab.getElem_pos (by have := hab.two_le_length; omega : 0 < (iotaTail S).length)
    rw [iotaTail_getElem S, Nat.add_zero] at hpos
    rcases hν with rfl | rfl <;> omega
  · obtain ⟨hI, hrow_π, hE_le, hcol_le, hparity⟩ :=
      pab_mb_stats (iotaPrefix S) (S.numRows - iotaPrefix S) hab
    have h2_len : 2 ≤ (iotaTail S).length := hab.two_le_length
    have hlen := length_iotaTail S
    rcases hparity with hI_eq | ⟨hI_eq, hcol_pos⟩ <;> rcases hν with rfl | rfl <;> omega

/-- Diagram conjugation equivalence $\ast : \mathcal{P}_{n, L, m} \simeq \mathcal{P}_{n, m, L}$
sending a Young diagram `π` to `π.transpose`. -/
def boundedTargetConjEquiv (n : ℕ) (k L m : ℤ) :
    BoundedTargetDiagram n k L m ≃ BoundedTargetDiagram n k m L where
  toFun π := ⟨π.1.transpose, by
    exact ⟨by simpa [YoungDiagram.card_transpose] using π.2.1,
      by simpa [YoungDiagram.rowLen_transpose] using π.2.2.2,
      by simpa [YoungDiagram.colLen_transpose] using π.2.2.1⟩⟩
  invFun π := ⟨π.1.transpose, by
    exact ⟨by simpa [YoungDiagram.card_transpose] using π.2.1,
      by simpa [YoungDiagram.rowLen_transpose] using π.2.2.2,
      by simpa [YoungDiagram.colLen_transpose] using π.2.2.1⟩⟩
  left_inv π := Subtype.ext (YoungDiagram.transpose_transpose π.1)
  right_inv π := Subtype.ext (YoungDiagram.transpose_transpose π.1)

/-- Forward evaluation of `boundedTargetConjEquiv`. -/
@[simp, grind =]
theorem boundedTargetConjEquiv_apply (n : ℕ) (k L m : ℤ) (π : BoundedTargetDiagram n k L m) :
    (boundedTargetConjEquiv n k L m π).1 = π.1.transpose := rfl

/-- Inverse evaluation of `boundedTargetConjEquiv`. -/
@[simp, grind =]
theorem boundedTargetConjEquiv_symm_apply (n : ℕ) (k L m : ℤ) (π : BoundedTargetDiagram n k m L) :
    ((boundedTargetConjEquiv n k L m).symm π).1 = π.1.transpose := rfl

/-- Equivalence converting `StrictBgBounded n k N ν` to BG-rank-`k` shifted Young diagrams of
size `n` and top row length at most `2 * N + ν`. -/
def strictBgBoundedEquivShifted (n : ℕ) (k : ℤ) (N ν : ℕ) :
    StrictBgBounded n k N ν ≃
      {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} //
        S.1.card = n ∧ S.1.rowLen 0 ≤ 2 * N + ν} where
  toFun p :=
    let S := strictPartitionEquivShifted n (2 * N + ν) ⟨p.1, p.2.1, p.2.2.2⟩
    ⟨⟨S.1, by rw [bgRank_strictPartitionEquivShifted]; exact p.2.2.1⟩, S.2⟩
  invFun S :=
    let p := (strictPartitionEquivShifted n (2 * N + ν)).symm ⟨S.1.1, S.2⟩
    ⟨p.1, p.2.1, by rw [partitionBgRank_strictPartitionEquivShifted_symm]; exact S.1.2, p.2.2⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((strictPartitionEquivShifted n (2 * N + ν)).left_inv
      ⟨p.1, p.2.1, p.2.2.2⟩)
  right_inv S := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((strictPartitionEquivShifted n (2 * N + ν)).right_inv
      ⟨S.1.1, S.2⟩)

/-- Explicit bijection $\psi_- : \mathcal{D}_{n, k}^{N, \nu} \simeq
\mathcal{P}_{(n - 2k^2 + k)/2, N + \nu - k, N + k}$ for non-positive BG-rank `k ≤ 0`. -/
def psiMinusEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : k ≤ 0) :
    StrictBgBounded n k N ν ≃ BoundedTargetDiagram n k ((N : ℤ) + (ν : ℤ) - k) ((N : ℤ) + k) :=
  (strictBgBoundedEquivShifted n k N ν).trans
    (Equiv.subtypeEquiv
      (p := fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦
        S.1.card = n ∧ S.1.rowLen 0 ≤ 2 * N + ν)
      (q := fun π : YoungDiagram ↦
        2 * (π.card : ℤ) = (n : ℤ) - (2 * k ^ 2 - k) ∧
          (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
          (π.colLen 0 : ℤ) ≤ (N : ℤ) + k)
      (fuTangFiberEquiv k) fun S ↦ by
        rw [fuTangFiberEquiv_apply]
        have hcard := card_eq_fuTangStrictEquiv S.1
        rw [S.2] at hcard
        have hbound := rowLen_zero_le_iff_of_nonpos hν N S.2 hk
        constructor
        · rintro ⟨hS_card, hS_row⟩
          exact ⟨by omega, (hbound.mp hS_row).1, (hbound.mp hS_row).2⟩
        · rintro ⟨hπ_card, hπ_row, hπ_col⟩
          exact ⟨by omega, hbound.mpr ⟨hπ_row, hπ_col⟩⟩)

/-- Explicit evaluation of `psiMinusEquiv` via `fuTangStrictEquiv`. -/
@[simp, grind =]
theorem psiMinusEquiv_apply_coe {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : k ≤ 0)
    (p : StrictBgBounded n k N ν) :
    (psiMinusEquiv hν N n hk p).1 =
      (fuTangStrictEquiv (strictPartitionEquivShifted n (2 * N + ν) ⟨p.1, p.2.1, p.2.2.2⟩).1).2 :=
  rfl

/-- Explicit bijection $\psi_+ : \mathcal{D}_{n, k}^{N, \nu} \simeq
\mathcal{P}_{(n - 2k^2 + k)/2, N + k, N + \nu - k}$ for positive BG-rank `0 < k`. -/
def psiPlusEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : 0 < k) :
    StrictBgBounded n k N ν ≃ BoundedTargetDiagram n k ((N : ℤ) + k) ((N : ℤ) + (ν : ℤ) - k) :=
  (strictBgBoundedEquivShifted n k N ν).trans
    (Equiv.subtypeEquiv
      (p := fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦
        S.1.card = n ∧ S.1.rowLen 0 ≤ 2 * N + ν)
      (q := fun π : YoungDiagram ↦
        2 * (π.card : ℤ) = (n : ℤ) - (2 * k ^ 2 - k) ∧
          (π.rowLen 0 : ℤ) ≤ (N : ℤ) + k ∧
          (π.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k)
      (fuTangFiberEquiv k) fun S ↦ by
        rw [fuTangFiberEquiv_apply]
        have hcard := card_eq_fuTangStrictEquiv S.1
        rw [S.2] at hcard
        have hbound := rowLen_zero_le_iff_of_pos hν N S.2 hk
        constructor
        · rintro ⟨hS_card, hS_row⟩
          exact ⟨by omega, (hbound.mp hS_row).1, (hbound.mp hS_row).2⟩
        · rintro ⟨hπ_card, hπ_row, hπ_col⟩
          exact ⟨by omega, hbound.mpr ⟨hπ_row, hπ_col⟩⟩)

/-- Explicit evaluation of `psiPlusEquiv` via `fuTangStrictEquiv`. -/
@[simp, grind =]
theorem psiPlusEquiv_apply_coe {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : 0 < k)
    (p : StrictBgBounded n k N ν) :
    (psiPlusEquiv hν N n hk p).1 =
      (fuTangStrictEquiv (strictPartitionEquivShifted n (2 * N + ν) ⟨p.1, p.2.1, p.2.2.2⟩).1).2 :=
  rfl

/-- Conjugated positive-rank bijection $\psi_+^\ast = \ast \circ \psi_+ :
\mathcal{D}_{n, k}^{N, \nu} \simeq \mathcal{P}_{(n - 2k^2 + k)/2, N + \nu - k, N + k}$ for
`0 < k`. -/
def psiPlusConjEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : 0 < k) :
    StrictBgBounded n k N ν ≃ BoundedTargetDiagram n k ((N : ℤ) + (ν : ℤ) - k) ((N : ℤ) + k) :=
  (psiPlusEquiv hν N n hk).trans
    (boundedTargetConjEquiv n k ((N : ℤ) + k) ((N : ℤ) + (ν : ℤ) - k))

/-- Explicit evaluation of `psiPlusConjEquiv`. -/
@[simp, grind =]
theorem psiPlusConjEquiv_apply_coe {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ} (hk : 0 < k)
    (p : StrictBgBounded n k N ν) :
    (psiPlusConjEquiv hν N n hk p).1 = (psiPlusEquiv hν N n hk p).1.transpose := rfl

/-- Unified Berkovich–Uncu bijection $\mathcal{D}_{n, k}^{N, \nu} \simeq
\mathcal{P}_{(n - 2k^2 + k)/2, N + \nu - k, N + k}$ for all `k : ℤ`, combining `psiMinusEquiv`
(`k ≤ 0`) and `psiPlusConjEquiv` (`0 < k`). -/
def berkovichUncuBijection {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) (k : ℤ) :
    StrictBgBounded n k N ν ≃ BoundedTargetDiagram n k ((N : ℤ) + (ν : ℤ) - k) ((N : ℤ) + k) :=
  if hk : k ≤ 0 then psiMinusEquiv hν N n hk else psiPlusConjEquiv hν N n (not_le.mp hk)

/-- Evaluation of `berkovichUncuBijection` for `k ≤ 0`. -/
@[simp]
theorem berkovichUncuBijection_of_nonpos {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ}
    (hk : k ≤ 0) :
    berkovichUncuBijection hν N n k = psiMinusEquiv hν N n hk := by
  rw [berkovichUncuBijection, dite_eq_left hk]

/-- Evaluation of `berkovichUncuBijection` for `0 < k`. -/
@[simp]
theorem berkovichUncuBijection_of_pos {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) {k : ℤ}
    (hk : 0 < k) :
    berkovichUncuBijection hν N n k = psiPlusConjEquiv hν N n hk := by
  rw [berkovichUncuBijection, dite_eq_right (not_le.mpr hk)]

/-- Equivalence converting strict Young diagrams of BG-rank `k` and top row at most `M` into
shifted Young diagrams of BG-rank `k` and top row at most `M`. -/
def strictDiagEquivShiftedRank (k : ℤ) (M : ℕ) :
    {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ M} ≃
      {S : {S : ShiftedYoungDiagram // bgRank S.shape = k} // S.1.rowLen 0 ≤ M} where
  toFun μ :=
    let S := ShiftedYoungDiagram.equivStrictPartition.symm ⟨μ.1, μ.2.1⟩
    ⟨⟨S, by rw [ShiftedYoungDiagram.equivStrictPartition_symm_shape]; exact μ.2.2.1⟩,
      by rw [ShiftedYoungDiagram.rowLen_def, ShiftedYoungDiagram.equivStrictPartition_symm_shape]
         exact μ.2.2.2⟩
  invFun S :=
    ⟨S.1.1.shape, S.1.1.isStrictPartition, S.1.2, by
      rw [← ShiftedYoungDiagram.rowLen_def]; exact S.2⟩
  left_inv μ := Subtype.ext (ShiftedYoungDiagram.equivStrictPartition_symm_shape _)
  right_inv S := by
    apply Subtype.ext; apply Subtype.ext; apply ShiftedYoungDiagram.ext
    exact ShiftedYoungDiagram.equivStrictPartition_symm_shape _

/-- Diagram transposition equivalence between `L × m`-bounded and `m × L`-bounded Young diagrams.
-/
def transposeBoundEquiv (L m : ℤ) :
    {π : YoungDiagram // (π.rowLen 0 : ℤ) ≤ L ∧ (π.colLen 0 : ℤ) ≤ m} ≃
      {π : YoungDiagram // (π.rowLen 0 : ℤ) ≤ m ∧ (π.colLen 0 : ℤ) ≤ L} where
  toFun π := ⟨π.1.transpose, by
    exact ⟨by simpa [YoungDiagram.rowLen_transpose] using π.2.2,
      by simpa [YoungDiagram.colLen_transpose] using π.2.1⟩⟩
  invFun π := ⟨π.1.transpose, by
    exact ⟨by simpa [YoungDiagram.rowLen_transpose] using π.2.2,
      by simpa [YoungDiagram.colLen_transpose] using π.2.1⟩⟩
  left_inv π := Subtype.ext (YoungDiagram.transpose_transpose π.1)
  right_inv π := Subtype.ext (YoungDiagram.transpose_transpose π.1)

/-- Ungraded Berkovich–Uncu box bijection between bounded strict Young diagrams of BG-rank `k`
and partitions fitting inside an `(N + k) × (N + ν - k)` box. -/
def berkovichUncuBoxEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ) :
    {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ 2 * N + ν} ≃
      {π : YoungDiagram //
        (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧ (π.colLen 0 : ℤ) ≤ (N : ℤ) + k} :=
  if hk : k ≤ 0 then
    (strictDiagEquivShiftedRank k (2 * N + ν)).trans
      (Equiv.subtypeEquiv
        (p := fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦
          S.1.rowLen 0 ≤ 2 * N + ν)
        (q := fun π : YoungDiagram ↦
          (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧ (π.colLen 0 : ℤ) ≤ (N : ℤ) + k)
        (fuTangFiberEquiv k)
        fun S ↦ by rw [fuTangFiberEquiv_apply]; exact rowLen_zero_le_iff_of_nonpos hν N S.2 hk)
  else
    (strictDiagEquivShiftedRank k (2 * N + ν)).trans
      ((Equiv.subtypeEquiv
        (p := fun S : {S : ShiftedYoungDiagram // bgRank S.shape = k} ↦
          S.1.rowLen 0 ≤ 2 * N + ν)
        (q := fun π : YoungDiagram ↦
          (π.rowLen 0 : ℤ) ≤ (N : ℤ) + k ∧ (π.colLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k)
        (fuTangFiberEquiv k)
        fun S ↦ by
          rw [fuTangFiberEquiv_apply]
          exact rowLen_zero_le_iff_of_pos hν N S.2 (not_le.mp hk)).trans
        (transposeBoundEquiv ((N : ℤ) + k) ((N : ℤ) + (ν : ℤ) - k)))

/-- Weight-halving identity $|\mu| = (2k^2 - k) + 2|\pi|$ for `berkovichUncuBoxEquiv`. -/
theorem card_berkovichUncuBoxEquiv {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N : ℕ) (k : ℤ)
    (μ : {μ : YoungDiagram // μ.IsStrictPartition ∧ bgRank μ = k ∧ μ.rowLen 0 ≤ 2 * N + ν}) :
    μ.1.card = (2 * k ^ 2 - k).toNat + 2 * (berkovichUncuBoxEquiv hν N k μ).1.card := by
  let S : ShiftedYoungDiagram := ShiftedYoungDiagram.equivStrictPartition.symm ⟨μ.1, μ.2.1⟩
  have hS_shape : S.shape = μ.1 := ShiftedYoungDiagram.equivStrictPartition_symm_shape _
  have hS_card : S.card = μ.1.card := by rw [ShiftedYoungDiagram.card_eq_shape_card, hS_shape]
  have hS_bg : bgRank S.shape = k := by rw [hS_shape]; exact μ.2.2.1
  have hcard_eq := card_eq_fuTangStrictEquiv S
  rw [hS_bg, hS_card] at hcard_eq
  have hπ_card : (berkovichUncuBoxEquiv hν N k μ).1.card = (fuTangStrictEquiv S).2.card := by
    by_cases hk : k ≤ 0
    · rw [berkovichUncuBoxEquiv, dite_eq_left hk]
      simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply, strictDiagEquivShiftedRank,
        Equiv.coe_fn_mk, fuTangFiberEquiv_apply]
      rfl
    · rw [berkovichUncuBoxEquiv, dite_eq_right hk]
      simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply, strictDiagEquivShiftedRank,
        transposeBoundEquiv, Equiv.coe_fn_mk, YoungDiagram.card_transpose, fuTangFiberEquiv_apply]
      rfl
  have hnonneg : 0 ≤ 2 * k ^ 2 - k := nonneg_two_mul_sq_sub k
  apply Int.ofNat_inj.mp
  rw [hπ_card, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hnonneg]
  omega

/-- Bijective partition-count identity of Berkovich and Uncu: the number of strict partitions
of `n` with BG-rank `k` and largest part at most `2 * N + ν` equals the number of Young diagrams
of size `(n - 2k^2 + k) / 2` with largest part at most `N + ν - k` and at most `N + k` parts. -/
theorem card_strictPartitions_bgRank_eq_card_partitions
    {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N n : ℕ) (k : ℤ) :
    Nat.card {p : n.Partition //
      p ∈ Nat.Partition.distincts n ∧ partitionBgRank p = k ∧ p.largestPart ≤ 2 * N + ν} =
    Nat.card {π : YoungDiagram //
      (π.card : ℚ) = ((n : ℚ) - 2 * (k : ℚ) ^ 2 + (k : ℚ)) / 2 ∧
        (π.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
        (π.colLen 0 : ℤ) ≤ (N : ℤ) + k} := by
  have heq : ∀ π : YoungDiagram,
      2 * (π.card : ℤ) = (n : ℤ) - (2 * k ^ 2 - k) ↔
        (π.card : ℚ) = ((n : ℚ) - 2 * (k : ℚ) ^ 2 + (k : ℚ)) / 2 := fun π ↦ by
    constructor
    · intro h
      have hq : ((2 * (π.card : ℤ) : ℤ) : ℚ) = (((n : ℤ) - (2 * k ^ 2 - k) : ℤ) : ℚ) :=
        congrArg Int.cast h
      push_cast at hq
      linarith
    · intro h
      have hq : ((2 * (π.card : ℤ) : ℤ) : ℚ) = (((n : ℤ) - (2 * k ^ 2 - k) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact Int.cast_inj.mp hq
  exact Nat.card_congr
    ((berkovichUncuBijection hν N n k).trans
      (Equiv.subtypeEquivRight fun π ↦
        ⟨fun h ↦ ⟨(heq π).mp h.1, h.2⟩, fun h ↦ ⟨(heq π).mpr h.1, h.2⟩⟩))

/-- Graded `Nat.Partition` specialization of Berkovich and Uncu's bijective partition-count
identity for `n = 2 * m + (2 * k ^ 2 - k).toNat`. -/
theorem card_strictPartitions_bgRank_eq_card_natPartitions
    {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (N m : ℕ) (k : ℤ) :
    Nat.card {p : (2 * m + (2 * k ^ 2 - k).toNat).Partition //
      p ∈ Nat.Partition.distincts (2 * m + (2 * k ^ 2 - k).toNat) ∧
        partitionBgRank p = k ∧ p.largestPart ≤ 2 * N + ν} =
    Nat.card {π : m.Partition //
      (π.largestPart : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
        (π.parts.card : ℤ) ≤ (N : ℤ) + k} := by
  set n := 2 * m + (2 * k ^ 2 - k).toNat
  have hnonneg : 0 ≤ 2 * k ^ 2 - k := nonneg_two_mul_sq_sub k
  have hcard_iff : ∀ π : YoungDiagram,
      2 * (π.card : ℤ) = (n : ℤ) - (2 * k ^ 2 - k) ↔ π.card = m := fun π ↦ by
    have hn_eq : (n : ℤ) = 2 * (m : ℤ) + (2 * k ^ 2 - k) := by
      dsimp only [n]
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hnonneg]
      norm_num
    omega
  have hequiv1 : BoundedTargetDiagram n k ((N : ℤ) + (ν : ℤ) - k) ((N : ℤ) + k) ≃
      {π : {π : YoungDiagram // π.card = m} //
        (π.1.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
          (π.1.colLen 0 : ℤ) ≤ (N : ℤ) + k} :=
    { toFun := fun π ↦ ⟨⟨π.1, (hcard_iff π.1).mp π.2.1⟩, π.2.2⟩
      invFun := fun π ↦ ⟨π.1.1, (hcard_iff π.1.1).mpr π.1.2, π.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hequiv2 :
      {π : {π : YoungDiagram // π.card = m} //
        (π.1.rowLen 0 : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
          (π.1.colLen 0 : ℤ) ≤ (N : ℤ) + k} ≃
      {π : m.Partition //
        (π.largestPart : ℤ) ≤ (N : ℤ) + (ν : ℤ) - k ∧
          (π.parts.card : ℤ) ≤ (N : ℤ) + k} :=
    Equiv.subtypeEquiv YoungDiagram.equivPartition fun π ↦ by
      have hp : YoungDiagram.equivPartition π = π.1.toPartition π.2 := rfl
      rw [hp, Nat.Partition.largestPart_eq_rowLen_zero, ← YoungDiagram.colLen_zero_ofPartition,
        YoungDiagram.ofPartition_toPartition π.2]
  exact Nat.card_congr ((berkovichUncuBijection hν N n k).trans (hequiv1.trans hequiv2))

end Papers.arxiv_2309_07785

end
