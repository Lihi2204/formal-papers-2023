module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: NallappaBhavithran G, Selvakumar R, "Kernel
   Code for DNA Digital Data Storage", arXiv:2304.04470 (v1), https://arxiv.org/abs/2304.04470.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04470.GCContent

/-!
# Reverse, Reverse-Complement, Correlation, Figure 1, and Table 1 Properties

Formalizes the remaining properties and numerical verifications in Section 5 (lines 246–296) and
Figure 1 (`DNACode.jpg`) of NallappaBhavithran and Selvakumar (`arXiv:2304.04470v1`):

1. **Reverse & Reverse-Complement Distance Bounds and Sharpness** (Sections 3.2–3.3 and Section 5,
   Eq. (4), lines 246–248):
   - `generatedDNACode_satisfiesReverseConstraint` and
     `repairedGeneratedDNACode_satisfiesReverseConstraint`: `H(y^R, y') ≥ 2 * ⌊(n - 3) / 2⌋`.
   - `revComp_hammingDist_ge_of_outerConcatMap`, `revComp_hammingDist_ge`,
     `generatedDNACode_satisfiesRevCompConstraint`, and
     `repairedGeneratedDNACode_satisfiesRevCompConstraint`: `H(y^{RC}, y') ≥ 2 * ⌊(n - 3) / 2⌋`.
   - `revComp_hammingDist_sharp_five` and `repaired_revComp_hammingDist_sharp_five`: equality
     `d_{rc} = 2` is attained at `n = 5`.
2. **Low Cross-Correlation Structure** (Section 5, line 249):
   - `dnaCorrelation_eq_zero_of_gt_half` and `repaired_dnaCorrelation_eq_zero_of_gt_half`: for
     all `n ≥ 3` and `y, y'`, `(y ∘ y')[i] = 0` for every interior shift `n / 2 < i` with
     `i + 1 < n`.
3. **Complete Figure 1 (`DNACode.jpg`) Verification** (lines 266–274):
   - `figure1ExpectedTable` and `figure1_all_rows`: all 32 codewords for `l = 5`, `n = 6` in
     `DNACode.jpg` match `repairedDNAEncode` row-for-row.
   - `figure1_code_card`, `figure1_repaired_properties`, `figure1_revComp_constraint`.
4. **Table 1 Comparative Summary** (lines 277–296):
   - `table1_kernel_code_summary`: bundles the odd-length `[40%, 60%]` GC-content bound,
     even-length `50%` GC-content bound, arbitrary-length `d_{rc}` bound, and dictionary-free
     decoding `dnaDecode_repairedDNAEncode` uniformly for `repairedGeneratedDNACode`.

## Main declarations

- `generatedDNACode_satisfiesReverseConstraint`,
  `repairedGeneratedDNACode_satisfiesReverseConstraint`
- `revComp_hammingDist_ge_of_outerConcatMap`, `revComp_hammingDist_ge`,
  `generatedDNACode_satisfiesRevCompConstraint`,
  `repairedGeneratedDNACode_satisfiesRevCompConstraint`, `revComp_hammingDist_sharp_five`,
  `repaired_revComp_hammingDist_sharp_five`
- `dnaCorrelation_eq_zero_of_gt_half`, `repaired_dnaCorrelation_eq_zero_of_gt_half`
- `figure1InputTable`, `figure1ExpectedTable`, `figure1_all_rows`, `figure1_code_card`,
  `figure1_repaired_properties`, `figure1_revComp_constraint`
- `table1_kernel_code_summary`

## Source correspondence

- `bhavithran_DNA_Paper.tex`:
  - Section 3.2 (line 117): `generatedDNACode_satisfiesReverseConstraint`,
    `repairedGeneratedDNACode_satisfiesReverseConstraint`.
  - Section 5, Eq. (4) (lines 246–248): `revComp_hammingDist_ge`,
    `generatedDNACode_satisfiesRevCompConstraint`,
    `repairedGeneratedDNACode_satisfiesRevCompConstraint`, `revComp_hammingDist_sharp_five`,
    `repaired_revComp_hammingDist_sharp_five`.
  - Section 5, correlation remark (line 249): `dnaCorrelation_eq_zero_of_gt_half`,
    `repaired_dnaCorrelation_eq_zero_of_gt_half`.
  - Section 5, Figure 1 (`DNACode.jpg`, lines 266–274): `figure1InputTable`,
    `figure1ExpectedTable`, `figure1_all_rows`, `figure1_code_card`,
    `figure1_repaired_properties`, `figure1_revComp_constraint`.
  - Section 5.1, Table 1 (lines 277–296): `table1_kernel_code_summary`.
-/

public section

namespace Papers.arxiv_2304_04470

/-! ### Helper Lemmas on 2-Bit Pairs, GC Indicator, and Complement -/

private theorem zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bitsToNucleotide_isGC' (b₁ b₂ : ZMod 2) :
    (bitsToNucleotide b₁ b₂).isGC = decide (b₁ = b₂) := by
  rcases zmod2_eq_zero_or_one' b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₂ with rfl | rfl <;>
    simp [bitsToNucleotide_zero_zero, bitsToNucleotide_zero_one,
      bitsToNucleotide_one_zero, bitsToNucleotide_one_one]

private theorem bitsToNucleotide_complement (b₁ b₂ : ZMod 2) :
    (bitsToNucleotide b₁ b₂).complement = bitsToNucleotide (b₁ + 1) (b₂ + 1) := by
  rcases zmod2_eq_zero_or_one' b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₂ with rfl | rfl <;>
    simp [zero_add, CharTwo.add_self_eq_zero]

private theorem bitsToNucleotide_ne_of_eq_iff_not_eq {b₁ b₂ c₁ c₂ : ZMod 2}
    (h : (b₁ = b₂) ↔ ¬(c₁ = c₂)) :
    bitsToNucleotide b₁ b₂ ≠ bitsToNucleotide c₁ c₂ := by
  apply Nucleotide.ne_of_isGC_ne
  rw [bitsToNucleotide_isGC', bitsToNucleotide_isGC']
  by_cases hc : c₁ = c₂
  · have hb : ¬(b₁ = b₂) := fun h' => (h.mp h') hc
    simp [hb, hc]
  · have hb : b₁ = b₂ := h.mpr hc
    simp [hb, hc]

private theorem zmod2_one_add_self_ne' (x : ZMod 2) : 1 + x ≠ x := by
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;> decide

private theorem outerConcat_isGC_low {n : ℕ} (g : Fin (n + 1) → ZMod 2)
    (i : Fin n) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ (n - 1) / 2) :
    (binaryToDNA (outerConcatMap n g) i).isGC = true := by
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_ge n g _ (by dsimp; omega),
    redundancyBit_def, bitsToNucleotide_isGC']
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  simp only [hr, hi2, ↓reduceIte, decide_eq_true_eq]

private theorem outerConcat_isGC_high {n : ℕ} (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (i : Fin n) (hgt : (n - 1) / 2 < i.1) (hnotmid : ¬(Even n ∧ i.1 = n / 2)) :
    (binaryToDNA (outerConcatMap n g) i).isGC = false := by
  have hi1 : 1 ≤ i.1 := by omega
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_ge n g _ (by dsimp; omega),
    redundancyBit_def, bitsToNucleotide_isGC']
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  have hnotle : ¬(i.1 ≤ (n - 1) / 2) := by omega
  simp only [hr, hnotle, hnotmid, ↓reduceIte, hg0, decide_eq_false_iff_not]
  exact Ne.symm (zmod2_one_add_self_ne' _)

private theorem repairedOuterConcat_isGC_low {n : ℕ} (g : Fin (n + 1) → ZMod 2)
    (i : Fin n) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ (n - 1) / 2) :
    (binaryToDNA (repairedOuterConcatMap n g) i).isGC = true := by
  rw [binaryToDNA_apply,
    repairedOuterConcatMap_apply_lt n g _ (by dsimp; omega),
    repairedOuterConcatMap_apply_ge n g _ (by dsimp; omega),
    repairedRedundancyBit_def, bitsToNucleotide_isGC']
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  simp only [hr, hi2, ↓reduceIte, decide_eq_true_eq]

private theorem repairedOuterConcat_isGC_high {n : ℕ} (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (i : Fin n) (hgt : (n - 1) / 2 < i.1) (hnotmid : ¬(Even n ∧ i.1 = n / 2)) :
    (binaryToDNA (repairedOuterConcatMap n g) i).isGC = false := by
  have hi1 : 1 ≤ i.1 := by omega
  rw [binaryToDNA_apply,
    repairedOuterConcatMap_apply_lt n g _ (by dsimp; omega),
    repairedOuterConcatMap_apply_ge n g _ (by dsimp; omega),
    repairedRedundancyBit_def, bitsToNucleotide_isGC']
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  have hnotle : ¬(i.1 ≤ (n - 1) / 2) := by omega
  simp only [hr, hnotle, hnotmid, ↓reduceIte, hg0, decide_eq_false_iff_not]
  exact Ne.symm (zmod2_one_add_self_ne' _)

/-! ### Reverse Distance Bound (`H(y^R, y') ≥ 2 * ⌊(n - 3) / 2⌋`, Section 3.2) -/

private theorem two_mul_floor_le_hammingDist_of_pair {n : ℕ} (u v : DNACodeword n)
    (hlow : ∀ k : Fin ((n - 3) / 2),
      u ⟨k.1 + 1, by have := k.2; omega⟩ ≠ v ⟨k.1 + 1, by have := k.2; omega⟩)
    (hhigh : ∀ k : Fin ((n - 3) / 2),
      u ⟨n - 2 - k.1, by have := k.2; omega⟩ ≠ v ⟨n - 2 - k.1, by have := k.2; omega⟩) :
    2 * ((n - 3) / 2) ≤ hammingDist u v := by
  let idx : Fin 2 × Fin ((n - 3) / 2) → Fin n := fun p =>
    if p.1 = 0 then ⟨p.2.1 + 1, by have := p.2.2; omega⟩
    else ⟨n - 2 - p.2.1, by have := p.2.2; omega⟩
  have hidx_inj : Function.Injective idx := by
    intro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
    have hk₁ : k₁.1 < (n - 3) / 2 := k₁.2
    have hk₂ : k₂.1 < (n - 3) / 2 := k₂.2
    fin_cases b₁ <;> fin_cases b₂
    · simp only [idx, Fin.zero_eta, ↓reduceIte, Fin.mk.injEq] at h
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · simp only [idx, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, Fin.mk.injEq] at h
      omega
    · simp only [idx, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero, Fin.mk.injEq] at h
      omega
    · simp only [idx, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.mk.injEq] at h
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hsub : Finset.univ.image idx ⊆ Finset.univ.filter fun i : Fin n => u i ≠ v i := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨⟨b, k⟩, _, rfl⟩ := hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    fin_cases b
    · simpa [idx] using hlow k
    · simpa [idx] using hhigh k
  have hcard : (Finset.univ.image idx).card = 2 * ((n - 3) / 2) := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hammingDist, ← hcard]
  exact Finset.card_le_card hsub

private theorem reverse_hammingDist_ge_of_outerConcatMap {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) (hg'0 : g' 0 = 1) :
    2 * ((n - 3) / 2) ≤
      hammingDist
        (dnaReverse (binaryToDNA (outerConcatMap n g)))
        (binaryToDNA (outerConcatMap n g')) := by
  apply two_mul_floor_le_hammingDist_of_pair
  · intro k
    have hk : k.1 < (n - 3) / 2 := k.2
    apply Nucleotide.ne_of_isGC_ne
    rw [dnaReverse_apply]
    have hrev_high : (n - 1) / 2 < (⟨k.1 + 1, by omega⟩ : Fin n).rev.1 := by
      dsimp [Fin.rev]; omega
    have hrev_notmid : ¬(Even n ∧ (⟨k.1 + 1, by omega⟩ : Fin n).rev.1 = n / 2) := by
      rintro ⟨⟨m, rfl⟩, hm⟩; dsimp [Fin.rev] at hm; omega
    rw [outerConcat_isGC_high g hg0 _ hrev_high hrev_notmid,
      outerConcat_isGC_low g' _ (by dsimp; omega) (by dsimp; omega)]
    decide
  · intro k
    have hk : k.1 < (n - 3) / 2 := k.2
    apply Nucleotide.ne_of_isGC_ne
    rw [dnaReverse_apply]
    have hhigh : (n - 1) / 2 < (⟨n - 2 - k.1, by omega⟩ : Fin n).1 := by dsimp; omega
    have hnotmid : ¬(Even n ∧ (⟨n - 2 - k.1, by omega⟩ : Fin n).1 = n / 2) := by
      rintro ⟨⟨m, rfl⟩, hm⟩; dsimp at hm; omega
    rw [outerConcat_isGC_low g _ (by dsimp [Fin.rev]; omega) (by dsimp [Fin.rev]; omega),
      outerConcat_isGC_high g' hg'0 _ hhigh hnotmid]
    decide

/-- `generatedDNACode hl` satisfies the reverse Hamming distance constraint with
`d = 2 * ⌊(n - 3) / 2⌋` for all `n ≥ 3` (Section 3.2, line 117). -/
theorem generatedDNACode_satisfiesReverseConstraint {l n : ℕ} (hl : l + 1 ≤ n) (hn : 3 ≤ n) :
    SatisfiesReverseConstraint (generatedDNACode hl : Set (DNACodeword n)) (2 * ((n - 3) / 2)) := by
  rw [satisfiesReverseConstraint_iff]
  intro y hy y' hy'
  rw [Finset.mem_coe, mem_generatedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [dnaEncode_def, encodedBinaryWord_def, dnaEncode_def, encodedBinaryWord_def]
  exact reverse_hammingDist_ge_of_outerConcatMap hn _ _
    (kernelMap_zero hl a) (kernelMap_zero hl a')

private theorem repaired_reverse_hammingDist_ge_of_outerConcatMap {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) (hg'0 : g' 0 = 1) :
    2 * ((n - 3) / 2) ≤
      hammingDist
        (dnaReverse (binaryToDNA (repairedOuterConcatMap n g)))
        (binaryToDNA (repairedOuterConcatMap n g')) := by
  apply two_mul_floor_le_hammingDist_of_pair
  · intro k
    have hk : k.1 < (n - 3) / 2 := k.2
    apply Nucleotide.ne_of_isGC_ne
    rw [dnaReverse_apply]
    have hrev_high : (n - 1) / 2 < (⟨k.1 + 1, by omega⟩ : Fin n).rev.1 := by
      dsimp [Fin.rev]; omega
    have hrev_notmid : ¬(Even n ∧ (⟨k.1 + 1, by omega⟩ : Fin n).rev.1 = n / 2) := by
      rintro ⟨⟨m, rfl⟩, hm⟩; dsimp [Fin.rev] at hm; omega
    rw [repairedOuterConcat_isGC_high g hg0 _ hrev_high hrev_notmid,
      repairedOuterConcat_isGC_low g' _ (by dsimp; omega) (by dsimp; omega)]
    decide
  · intro k
    have hk : k.1 < (n - 3) / 2 := k.2
    apply Nucleotide.ne_of_isGC_ne
    rw [dnaReverse_apply]
    have hhigh : (n - 1) / 2 < (⟨n - 2 - k.1, by omega⟩ : Fin n).1 := by dsimp; omega
    have hnotmid : ¬(Even n ∧ (⟨n - 2 - k.1, by omega⟩ : Fin n).1 = n / 2) := by
      rintro ⟨⟨m, rfl⟩, hm⟩; dsimp at hm; omega
    rw [repairedOuterConcat_isGC_low g _ (by dsimp [Fin.rev]; omega) (by dsimp [Fin.rev]; omega),
      repairedOuterConcat_isGC_high g' hg'0 _ hhigh hnotmid]
    decide

/-- `repairedGeneratedDNACode hl` satisfies the reverse Hamming distance constraint with
`d = 2 * ⌊(n - 3) / 2⌋` for all `n ≥ 3` (Section 3.2, line 117). -/
theorem repairedGeneratedDNACode_satisfiesReverseConstraint {l n : ℕ} (hl : l + 1 ≤ n)
    (hn : 3 ≤ n) :
    SatisfiesReverseConstraint
      (repairedGeneratedDNACode hl : Set (DNACodeword n)) (2 * ((n - 3) / 2)) := by
  rw [satisfiesReverseConstraint_iff]
  intro y hy y' hy'
  rw [Finset.mem_coe, mem_repairedGeneratedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [repairedDNAEncode_def, repairedDNAEncode_def]
  exact repaired_reverse_hammingDist_ge_of_outerConcatMap hn _ _
    (kernelMap_zero hl a) (kernelMap_zero hl a')

/-! ### Reverse-Complement Distance Bound and Sharpness (Section 5, Eq. (4)) -/

private theorem revComp_mismatch_low {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (k : Fin ((n - 3) / 2)) :
    dnaRevComp (binaryToDNA (outerConcatMap n g)) ⟨k.1 + 1, by omega⟩ ≠
      binaryToDNA (outerConcatMap n g') ⟨k.1 + 1, by omega⟩ := by
  have hk : k.1 < (n - 3) / 2 := k.2
  have hk_bound : 2 * k.1 + 4 ≤ n := by omega
  let i : Fin n := ⟨k.1 + 1, by omega⟩
  rw [dnaRevComp_apply, binaryToDNA_apply, binaryToDNA_apply, bitsToNucleotide_complement]
  rw [outerConcatMap_apply_lt n g _ (by dsimp [i, Fin.rev]; omega),
    outerConcatMap_apply_ge n g _ (by dsimp [i, Fin.rev]; omega),
    outerConcatMap_apply_lt n g' _ (by dsimp [i]; omega),
    outerConcatMap_apply_ge n g' _ (by dsimp [i]; omega)]
  rw [redundancyBit_def, redundancyBit_def]
  dsimp only [i, Fin.rev]
  have hr_rev : n + (n - (k.1 + 1 + 1)) - (n + 1) + 1 = n - (k.1 + 2) := by omega
  have hr_low : n + (k.1 + 1) - (n + 1) + 1 = k.1 + 1 := by omega
  have hnotle_rev : ¬(n - (k.1 + 2) ≤ (n - 1) / 2) := by omega
  have hnotmid_rev : ¬(Even n ∧ n - (k.1 + 2) = n / 2) := by
    rintro ⟨⟨m, rfl⟩, hmid⟩
    omega
  have hle_low : k.1 + 1 ≤ (n - 1) / 2 := by omega
  simp only [hr_rev, hnotle_rev, hnotmid_rev, hr_low, hle_low, ↓reduceIte, hg0]
  have hidx_rev : (⟨n - (k.1 + 2), by omega⟩ : Fin (n + 1)) =
      ⟨n - (k.1 + 1 + 1), by omega⟩ := Fin.ext rfl
  rw [hidx_rev]
  apply bitsToNucleotide_ne_of_eq_iff_not_eq
  generalize g ⟨n - (k.1 + 1 + 1), by omega⟩ = x
  generalize g' ⟨k.1 + 1, by omega⟩ = y
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' y with rfl | rfl <;> decide

private theorem revComp_mismatch_high {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg'0 : g' 0 = 1)
    (k : Fin ((n - 3) / 2)) :
    dnaRevComp (binaryToDNA (outerConcatMap n g)) ⟨n - 2 - k.1, by omega⟩ ≠
      binaryToDNA (outerConcatMap n g') ⟨n - 2 - k.1, by omega⟩ := by
  have hk : k.1 < (n - 3) / 2 := k.2
  have hk_bound : 2 * k.1 + 4 ≤ n := by omega
  let i : Fin n := ⟨n - 2 - k.1, by omega⟩
  rw [dnaRevComp_apply, binaryToDNA_apply, binaryToDNA_apply, bitsToNucleotide_complement]
  rw [outerConcatMap_apply_lt n g _ (by dsimp [i, Fin.rev]; omega),
    outerConcatMap_apply_ge n g _ (by dsimp [i, Fin.rev]; omega),
    outerConcatMap_apply_lt n g' _ (by dsimp [i]; omega),
    outerConcatMap_apply_ge n g' _ (by dsimp [i]; omega)]
  rw [redundancyBit_def, redundancyBit_def]
  dsimp only [i, Fin.rev]
  have hr_rev : n + (n - (n - 2 - k.1 + 1)) - (n + 1) + 1 = k.1 + 1 := by omega
  have hr_high : n + (n - 2 - k.1) - (n + 1) + 1 = n - 2 - k.1 := by omega
  have hle_rev : k.1 + 1 ≤ (n - 1) / 2 := by omega
  have hnotle_high : ¬(n - 2 - k.1 ≤ (n - 1) / 2) := by omega
  have hnotmid_high : ¬(Even n ∧ n - 2 - k.1 = n / 2) := by
    rintro ⟨⟨m, rfl⟩, hmid⟩
    omega
  simp only [hr_rev, hle_rev, hr_high, hnotle_high, hnotmid_high, ↓reduceIte, hg'0]
  have hidx_rev : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨n - (n - 2 - k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_rev]
  apply bitsToNucleotide_ne_of_eq_iff_not_eq
  generalize g ⟨n - (n - 2 - k.1 + 1), by omega⟩ = x
  generalize g' ⟨n - 2 - k.1, by omega⟩ = y
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' y with rfl | rfl <;> decide

/-- General reverse-complement distance lower bound: for any `n ≥ 3` and any
`g, g' : Fin (n + 1) → ZMod 2` with `g 0 = 1` and `g' 0 = 1`,
`H(y^{RC}, y') ≥ 2 * ⌊(n - 3) / 2⌋` (Section 5, Eq. (4)). -/
theorem revComp_hammingDist_ge_of_outerConcatMap {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) (hg'0 : g' 0 = 1) :
    2 * ((n - 3) / 2) ≤
      hammingDist
        (dnaRevComp (binaryToDNA (outerConcatMap n g)))
        (binaryToDNA (outerConcatMap n g')) :=
  two_mul_floor_le_hammingDist_of_pair _ _
    (revComp_mismatch_low hn g g' hg0) (revComp_mismatch_high hn g g' hg'0)

private theorem repaired_revComp_mismatch_low {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (k : Fin ((n - 3) / 2)) :
    dnaRevComp (binaryToDNA (repairedOuterConcatMap n g)) ⟨k.1 + 1, by omega⟩ ≠
      binaryToDNA (repairedOuterConcatMap n g') ⟨k.1 + 1, by omega⟩ := by
  have hk : k.1 < (n - 3) / 2 := k.2
  have hk_bound : 2 * k.1 + 4 ≤ n := by omega
  let i : Fin n := ⟨k.1 + 1, by omega⟩
  rw [dnaRevComp_apply, binaryToDNA_apply, binaryToDNA_apply, bitsToNucleotide_complement,
    repairedOuterConcatMap_apply_lt n g _ (by dsimp [i, Fin.rev]; omega),
    repairedOuterConcatMap_apply_ge n g _ (by dsimp [i, Fin.rev]; omega),
    repairedOuterConcatMap_apply_lt n g' _ (by dsimp [i]; omega),
    repairedOuterConcatMap_apply_ge n g' _ (by dsimp [i]; omega),
    repairedRedundancyBit_def, repairedRedundancyBit_def]
  dsimp only [i, Fin.rev]
  have hr_rev : n + (n - (k.1 + 1 + 1)) - (n + 1) + 1 = n - (k.1 + 2) := by omega
  have hr_low : n + (k.1 + 1) - (n + 1) + 1 = k.1 + 1 := by omega
  have hnotle_rev : ¬(n - (k.1 + 2) ≤ (n - 1) / 2) := by omega
  have hnotmid_rev : ¬(Even n ∧ n - (k.1 + 2) = n / 2) := by
    rintro ⟨⟨m, rfl⟩, hmid⟩
    omega
  have hle_low : k.1 + 1 ≤ (n - 1) / 2 := by omega
  simp only [hr_rev, hnotle_rev, hnotmid_rev, hr_low, hle_low, ↓reduceIte, hg0]
  have hidx_rev : (⟨n - (k.1 + 2), by omega⟩ : Fin (n + 1)) =
      ⟨n - (k.1 + 1 + 1), by omega⟩ := Fin.ext rfl
  rw [hidx_rev]
  apply bitsToNucleotide_ne_of_eq_iff_not_eq
  generalize g ⟨n - (k.1 + 1 + 1), by omega⟩ = x
  generalize g' ⟨k.1 + 1, by omega⟩ = z
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' z with rfl | rfl <;> decide

private theorem repaired_revComp_mismatch_high {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg'0 : g' 0 = 1)
    (k : Fin ((n - 3) / 2)) :
    dnaRevComp (binaryToDNA (repairedOuterConcatMap n g)) ⟨n - 2 - k.1, by omega⟩ ≠
      binaryToDNA (repairedOuterConcatMap n g') ⟨n - 2 - k.1, by omega⟩ := by
  have hk : k.1 < (n - 3) / 2 := k.2
  have hk_bound : 2 * k.1 + 4 ≤ n := by omega
  let i : Fin n := ⟨n - 2 - k.1, by omega⟩
  rw [dnaRevComp_apply, binaryToDNA_apply, binaryToDNA_apply, bitsToNucleotide_complement,
    repairedOuterConcatMap_apply_lt n g _ (by dsimp [i, Fin.rev]; omega),
    repairedOuterConcatMap_apply_ge n g _ (by dsimp [i, Fin.rev]; omega),
    repairedOuterConcatMap_apply_lt n g' _ (by dsimp [i]; omega),
    repairedOuterConcatMap_apply_ge n g' _ (by dsimp [i]; omega),
    repairedRedundancyBit_def, repairedRedundancyBit_def]
  dsimp only [i, Fin.rev]
  have hr_rev : n + (n - (n - 2 - k.1 + 1)) - (n + 1) + 1 = k.1 + 1 := by omega
  have hr_high : n + (n - 2 - k.1) - (n + 1) + 1 = n - 2 - k.1 := by omega
  have hle_rev : k.1 + 1 ≤ (n - 1) / 2 := by omega
  have hnotle_high : ¬(n - 2 - k.1 ≤ (n - 1) / 2) := by omega
  have hnotmid_high : ¬(Even n ∧ n - 2 - k.1 = n / 2) := by
    rintro ⟨⟨m, rfl⟩, hmid⟩
    omega
  simp only [hr_rev, hle_rev, hr_high, hnotle_high, hnotmid_high, ↓reduceIte, hg'0]
  have hidx_rev : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) =
      ⟨n - (n - 2 - k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_rev]
  apply bitsToNucleotide_ne_of_eq_iff_not_eq
  generalize g ⟨n - (n - 2 - k.1 + 1), by omega⟩ = x
  generalize g' ⟨n - 2 - k.1, by omega⟩ = z
  rcases zmod2_eq_zero_or_one' x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' z with rfl | rfl <;> decide

/-- Repaired reverse-complement distance lower bound: for any `n ≥ 3` and `g, g'` with
`g 0 = 1` and `g' 0 = 1`, `H(y^{RC}, y') ≥ 2 * ⌊(n - 3) / 2⌋` under `repairedOuterConcatMap`. -/
theorem revComp_hammingDist_ge_of_repairedOuterConcatMap {n : ℕ} (hn : 3 ≤ n)
    (g g' : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) (hg'0 : g' 0 = 1) :
    2 * ((n - 3) / 2) ≤
      hammingDist
        (dnaRevComp (binaryToDNA (repairedOuterConcatMap n g)))
        (binaryToDNA (repairedOuterConcatMap n g')) :=
  two_mul_floor_le_hammingDist_of_pair _ _
    (repaired_revComp_mismatch_low hn g g' hg0) (repaired_revComp_mismatch_high hn g g' hg'0)

/-- Reverse-complement Hamming distance bound for `generatedDNACode hl`:
for all `n ≥ 3` and all `y, y' ∈ generatedDNACode hl`,
`H(y^{RC}, y') ≥ 2 * ⌊(n - 3) / 2⌋` (Section 5, Eq. (4), line 248). -/
theorem revComp_hammingDist_ge {l n : ℕ} (hl : l + 1 ≤ n) (hn : 3 ≤ n)
    {y y' : DNACodeword n} (hy : y ∈ generatedDNACode hl) (hy' : y' ∈ generatedDNACode hl) :
    2 * ((n - 3) / 2) ≤ hammingDist (dnaRevComp y) y' := by
  rw [mem_generatedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [dnaEncode_def, encodedBinaryWord_def, dnaEncode_def, encodedBinaryWord_def]
  exact revComp_hammingDist_ge_of_outerConcatMap hn _ _
    (kernelMap_zero hl a) (kernelMap_zero hl a')

/-- `generatedDNACode hl` satisfies the reverse-complement constraint with distance
`d_{rc} = 2 * ⌊(n - 3) / 2⌋` for all `n ≥ 3` (Section 5, Eq. (4)). -/
theorem generatedDNACode_satisfiesRevCompConstraint {l n : ℕ} (hl : l + 1 ≤ n) (hn : 3 ≤ n) :
    SatisfiesRevCompConstraint (generatedDNACode hl : Set (DNACodeword n)) (2 * ((n - 3) / 2)) := by
  rw [satisfiesRevCompConstraint_iff]
  intro y hy y' hy'
  rw [Finset.mem_coe] at hy hy'
  exact revComp_hammingDist_ge hl hn hy hy'

/-- `repairedGeneratedDNACode hl` satisfies the reverse-complement constraint with distance
`d_{rc} = 2 * ⌊(n - 3) / 2⌋` for all `n ≥ 3` (Section 5, Eq. (4)). -/
theorem repairedGeneratedDNACode_satisfiesRevCompConstraint {l n : ℕ} (hl : l + 1 ≤ n)
    (hn : 3 ≤ n) :
    SatisfiesRevCompConstraint
      (repairedGeneratedDNACode hl : Set (DNACodeword n)) (2 * ((n - 3) / 2)) := by
  rw [satisfiesRevCompConstraint_iff]
  intro y hy y' hy'
  rw [Finset.mem_coe, mem_repairedGeneratedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [repairedDNAEncode_def, repairedDNAEncode_def]
  exact revComp_hammingDist_ge_of_repairedOuterConcatMap hn _ _
    (kernelMap_zero hl a) (kernelMap_zero hl a')

/-- Sharpness of Eq. (4) for `n = 5` (`d_{rc} = 2 * ⌊(5 - 3) / 2⌋ = 2`). -/
theorem revComp_hammingDist_sharp_five :
    ∃ y ∈ generatedDNACode (by omega : 4 + 1 ≤ 5),
      ∃ y' ∈ generatedDNACode (by omega : 4 + 1 ≤ 5),
        hammingDist (dnaRevComp y) y' = 2 * ((5 - 3) / 2) := by
  let hl : 4 + 1 ≤ 5 := by omega
  let y := dnaEncode hl ![0, 1, 0, 0]
  let y' := dnaEncode hl ![1, 0, 0, 0]
  refine ⟨y, (mem_generatedDNACode hl).mpr ⟨![0, 1, 0, 0], rfl⟩,
    y', (mem_generatedDNACode hl).mpr ⟨![1, 0, 0, 0], rfl⟩, ?_⟩
  have hy : y = ![.T, .C, .G, .A, .A] := by
    ext i
    fin_cases i <;>
      simp [y, dnaEncode_apply, redundancyBit_def, kernelMap_def,
        Fin.sum_univ_four, CharTwo.add_self_eq_zero]
  have hy' : y' = ![.T, .G, .C, .A, .A] := by
    ext i
    fin_cases i <;>
      simp [y', dnaEncode_apply, redundancyBit_def, kernelMap_def,
        Fin.sum_univ_four, CharTwo.add_self_eq_zero]
  rw [hy, hy', dnaRevComp_def]
  simp only [hammingDist, Fin.univ_succ, Finset.card_filter, Fin.rev]
  norm_num

/-- Sharpness of Eq. (4) for `repairedGeneratedDNACode` at `n = 5` (`d_{rc} = 2`). -/
theorem repaired_revComp_hammingDist_sharp_five :
    ∃ y ∈ repairedGeneratedDNACode (by omega : 4 + 1 ≤ 5),
      ∃ y' ∈ repairedGeneratedDNACode (by omega : 4 + 1 ≤ 5),
        hammingDist (dnaRevComp y) y' = 2 * ((5 - 3) / 2) := by
  rw [repairedGeneratedDNACode_eq_of_odd (by omega : 4 + 1 ≤ 5) (by decide : Odd 5)]
  exact revComp_hammingDist_sharp_five

/-! ### Low Cross-Correlation Structure (Section 5, Line 249) -/

/-- For all `n ≥ 3`, any `y, y' ∈ generatedDNACode hl`, and any shift `i : Fin n` with
`n / 2 < i` and `i + 1 < n`, the cross-correlation `(y ∘ y')[i]` vanishes because `y'[1]` is a
GC base (`1 ≤ (n - 1) / 2`) whereas `y[i + 1]` is an AT base (`i + 1 > n / 2`)
(Section 5, line 249). -/
theorem dnaCorrelation_eq_zero_of_gt_half {l n : ℕ} (hl : l + 1 ≤ n) (hn : 3 ≤ n)
    {y y' : DNACodeword n} (hy : y ∈ generatedDNACode hl) (hy' : y' ∈ generatedDNACode hl)
    (i : Fin n) (hgt : n / 2 < i.1) (hlt : i.1 + 1 < n) :
    dnaCorrelation y y' i = 0 := by
  rw [mem_generatedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [dnaCorrelation_apply, ite_eq_right_iff]
  intro hall
  have h1 : 1 < n - i.1 := by omega
  have heq := hall ⟨1, h1⟩
  have hgc := congrArg Nucleotide.isGC heq
  rw [dnaEncode_def, encodedBinaryWord_def, dnaEncode_def, encodedBinaryWord_def] at hgc
  have hhigh : (n - 1) / 2 < (⟨i.1 + 1, by omega⟩ : Fin n).1 := by dsimp; omega
  have hnotmid : ¬(Even n ∧ (⟨i.1 + 1, by omega⟩ : Fin n).1 = n / 2) := by
    rintro ⟨_, hm⟩; dsimp at hm; omega
  rw [outerConcat_isGC_high _ (kernelMap_zero hl a) _ hhigh hnotmid,
    outerConcat_isGC_low _ _ (by dsimp; omega) (by dsimp; omega)] at hgc
  exact absurd hgc (by decide)

/-- Low cross-correlation also holds for `repairedGeneratedDNACode hl`: for all `n ≥ 3`,
`y, y' ∈ repairedGeneratedDNACode hl`, and `n / 2 < i` with `i + 1 < n`, `(y ∘ y')[i] = 0`. -/
theorem repaired_dnaCorrelation_eq_zero_of_gt_half {l n : ℕ} (hl : l + 1 ≤ n) (hn : 3 ≤ n)
    {y y' : DNACodeword n} (hy : y ∈ repairedGeneratedDNACode hl)
    (hy' : y' ∈ repairedGeneratedDNACode hl)
    (i : Fin n) (hgt : n / 2 < i.1) (hlt : i.1 + 1 < n) :
    dnaCorrelation y y' i = 0 := by
  rw [mem_repairedGeneratedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  rw [dnaCorrelation_apply, ite_eq_right_iff]
  intro hall
  have h1 : 1 < n - i.1 := by omega
  have heq := hall ⟨1, h1⟩
  have hgc := congrArg Nucleotide.isGC heq
  rw [repairedDNAEncode_def, repairedDNAEncode_def] at hgc
  have hhigh : (n - 1) / 2 < (⟨i.1 + 1, by omega⟩ : Fin n).1 := by dsimp; omega
  have hnotmid : ¬(Even n ∧ (⟨i.1 + 1, by omega⟩ : Fin n).1 = n / 2) := by
    rintro ⟨_, hm⟩; dsimp at hm; omega
  rw [repairedOuterConcat_isGC_high _ (kernelMap_zero hl a) _ hhigh hnotmid,
    repairedOuterConcat_isGC_low _ _ (by dsimp; omega) (by dsimp; omega)] at hgc
  exact absurd hgc (by decide)

/-! ### Complete Figure 1 (`DNACode.jpg`) Verification (Section 5, Lines 266–274) -/

/-- All 32 DNA codewords printed in Figure 1 (`DNACode.jpg`, lines 266–274) for `l = 5`, `n = 6`,
indexed by `0, ..., 31` in binary order `00000, ..., 11111`. -/
def figure1ExpectedTable (i : Fin 32) : DNACodeword 6 :=
  match i.1 with
  | 0 => ![.G, .C, .C, .A, .A, .A]
  | 1 => ![.T, .C, .C, .C, .A, .T]
  | 2 => ![.T, .C, .C, .C, .T, .A]
  | 3 => ![.G, .C, .C, .A, .T, .T]
  | 4 => ![.T, .C, .C, .G, .A, .A]
  | 5 => ![.G, .C, .C, .T, .A, .T]
  | 6 => ![.G, .C, .C, .T, .T, .A]
  | 7 => ![.T, .C, .C, .G, .T, .T]
  | 8 => ![.T, .C, .G, .C, .A, .A]
  | 9 => ![.G, .C, .G, .A, .A, .T]
  | 10 => ![.G, .C, .G, .A, .T, .A]
  | 11 => ![.T, .C, .G, .C, .T, .T]
  | 12 => ![.G, .C, .G, .T, .A, .A]
  | 13 => ![.T, .C, .G, .G, .A, .T]
  | 14 => ![.T, .C, .G, .G, .T, .A]
  | 15 => ![.G, .C, .G, .T, .T, .T]
  | 16 => ![.T, .G, .C, .C, .A, .A]
  | 17 => ![.G, .G, .C, .A, .A, .T]
  | 18 => ![.G, .G, .C, .A, .T, .A]
  | 19 => ![.T, .G, .C, .C, .T, .T]
  | 20 => ![.G, .G, .C, .T, .A, .A]
  | 21 => ![.T, .G, .C, .G, .A, .T]
  | 22 => ![.T, .G, .C, .G, .T, .A]
  | 23 => ![.G, .G, .C, .T, .T, .T]
  | 24 => ![.G, .G, .G, .A, .A, .A]
  | 25 => ![.T, .G, .G, .C, .A, .T]
  | 26 => ![.T, .G, .G, .C, .T, .A]
  | 27 => ![.G, .G, .G, .A, .T, .T]
  | 28 => ![.T, .G, .G, .G, .A, .A]
  | 29 => ![.G, .G, .G, .T, .A, .T]
  | 30 => ![.G, .G, .G, .T, .T, .A]
  | _ => ![.T, .G, .G, .G, .T, .T]

/-- The 32 binary 5-bit information words `00000, ..., 11111` in Figure 1 (`DNACode.jpg`). -/
def figure1InputTable (i : Fin 32) : Fin 5 → ZMod 2 :=
  match i.1 with
  | 0 => ![0, 0, 0, 0, 0]
  | 1 => ![0, 0, 0, 0, 1]
  | 2 => ![0, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 1, 1]
  | 4 => ![0, 0, 1, 0, 0]
  | 5 => ![0, 0, 1, 0, 1]
  | 6 => ![0, 0, 1, 1, 0]
  | 7 => ![0, 0, 1, 1, 1]
  | 8 => ![0, 1, 0, 0, 0]
  | 9 => ![0, 1, 0, 0, 1]
  | 10 => ![0, 1, 0, 1, 0]
  | 11 => ![0, 1, 0, 1, 1]
  | 12 => ![0, 1, 1, 0, 0]
  | 13 => ![0, 1, 1, 0, 1]
  | 14 => ![0, 1, 1, 1, 0]
  | 15 => ![0, 1, 1, 1, 1]
  | 16 => ![1, 0, 0, 0, 0]
  | 17 => ![1, 0, 0, 0, 1]
  | 18 => ![1, 0, 0, 1, 0]
  | 19 => ![1, 0, 0, 1, 1]
  | 20 => ![1, 0, 1, 0, 0]
  | 21 => ![1, 0, 1, 0, 1]
  | 22 => ![1, 0, 1, 1, 0]
  | 23 => ![1, 0, 1, 1, 1]
  | 24 => ![1, 1, 0, 0, 0]
  | 25 => ![1, 1, 0, 0, 1]
  | 26 => ![1, 1, 0, 1, 0]
  | 27 => ![1, 1, 0, 1, 1]
  | 28 => ![1, 1, 1, 0, 0]
  | 29 => ![1, 1, 1, 0, 1]
  | 30 => ![1, 1, 1, 1, 0]
  | _ => ![1, 1, 1, 1, 1]

private theorem repairedDNAEncode_fig1_eval (a : Fin 5 → ZMod 2) :
    repairedDNAEncode (by omega : 5 + 1 ≤ 6) a =
      ![bitsToNucleotide 1 (1 + ∑ j : Fin 5, a j),
        bitsToNucleotide (a 0) (a 0),
        bitsToNucleotide (a 1) (a 1),
        bitsToNucleotide (a 2) (a 2 + (1 + ∑ j : Fin 5, a j)),
        bitsToNucleotide (a 3) (1 + a 3),
        bitsToNucleotide (a 4) (1 + a 4)] := by
  have hev6 : Even 6 := ⟨3, rfl⟩
  ext i
  fin_cases i <;>
    · rw [repairedDNAEncode_apply, repairedOuterConcatMap_def, repairedOuterConcatMap_def]
      simp [repairedRedundancyBit_def, kernelMap_def, hev6]

private theorem repairedDNAEncode_fig1_bits (b₀ b₁ b₂ b₃ b₄ : ZMod 2) :
    repairedDNAEncode (by omega : 5 + 1 ≤ 6) ![b₀, b₁, b₂, b₃, b₄] =
      ![bitsToNucleotide 1 (1 + (b₀ + b₁ + b₂ + b₃ + b₄)),
        bitsToNucleotide b₀ b₀,
        bitsToNucleotide b₁ b₁,
        bitsToNucleotide b₂ (b₂ + (1 + (b₀ + b₁ + b₂ + b₃ + b₄))),
        bitsToNucleotide b₃ (1 + b₃),
        bitsToNucleotide b₄ (1 + b₄)] := by
  rw [repairedDNAEncode_fig1_eval]
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, add_assoc]

/-- Complete Figure 1 (`DNACode.jpg`, lines 266–274) table verification: all 32 codewords
produced by `repairedDNAEncode` for `l = 5`, `n = 6` match `figure1ExpectedTable` row-for-row. -/
theorem figure1_all_rows (m : Fin 32) :
    repairedDNAEncode (by omega : 5 + 1 ≤ 6) (figure1InputTable m) =
      figure1ExpectedTable m := by
  fin_cases m <;>
    simp only [figure1InputTable, figure1ExpectedTable, repairedDNAEncode_fig1_bits,
      zero_add, add_zero, CharTwo.add_self_eq_zero,
      bitsToNucleotide_zero_zero, bitsToNucleotide_zero_one,
      bitsToNucleotide_one_zero, bitsToNucleotide_one_one]

/-- Figure 1 (`DNACode.jpg`, lines 266–274): for `l = 5` and `n = 6`, the generated DNA code has
cardinality `32` (`2 ^ 5`). -/
theorem figure1_code_card :
    (generatedDNACode (by omega : 5 + 1 ≤ 6)).card = 32 := by
  simpa using generatedDNACode_card (by omega : 5 + 1 ≤ 6)

/-- Figure 1 (`DNACode.jpg`, lines 266–274): for `l = 5` and `n = 6`, the repaired DNA code has
cardinality `32` (`2 ^ 5`), uniform GC-content `1 / 2` (50%), and satisfies the
reverse-complement constraint with distance `2`. -/
theorem figure1_repaired_properties :
    (repairedGeneratedDNACode (by omega : 5 + 1 ≤ 6)).card = 32 ∧
      SatisfiesGCContentRange
        (repairedGeneratedDNACode (by omega : 5 + 1 ≤ 6) : Set (DNACodeword 6)) (1 / 2) (1 / 2) ∧
      SatisfiesRevCompConstraint
        (repairedGeneratedDNACode (by omega : 5 + 1 ≤ 6) : Set (DNACodeword 6)) 2 :=
  ⟨repairedGeneratedDNACode_card (by omega : 5 + 1 ≤ 6),
    repaired_gcContent_even_range (by omega : 5 + 1 ≤ 6) ⟨3, rfl⟩,
    by simpa using
      repairedGeneratedDNACode_satisfiesRevCompConstraint (by omega : 5 + 1 ≤ 6) (by omega : 3 ≤ 6)⟩

/-- Figure 1 (`DNACode.jpg`, lines 266–274): for `l = 5` and `n = 6`, the generated DNA code
satisfies the reverse-complement constraint with distance `d_{rc} = 2 * ⌊(6 - 3) / 2⌋ = 2`. -/
theorem figure1_revComp_constraint :
    SatisfiesRevCompConstraint
      (generatedDNACode (by omega : 5 + 1 ≤ 6) : Set (DNACodeword 6)) 2 := by
  simpa using generatedDNACode_satisfiesRevCompConstraint (by omega : 5 + 1 ≤ 6) (by omega : 3 ≤ 6)

/-! ### Table 1 Comparative Summary (Section 5.1, Lines 277–296) -/

/-- Summary of the four headline guarantees in Section 5.1, Table 1 (lines 277–296) for the
repaired DNA code `repairedGeneratedDNACode hl` (`repairedDNAEncode hl`):
(1) odd lengths `n ≥ 5` maintain `[40%, 60%]` GC-content;
(2) even lengths `n ≥ 2` maintain exact `50%` GC-content;
(3) every length `n ≥ 3` achieves reverse-complement distance `d_{rc} = 2 * ⌊(n - 3) / 2⌋`; and
(4) decoding `dnaDecode` recovers any binary message `a` directly without a lookup dictionary. -/
theorem table1_kernel_code_summary {l n : ℕ} (hl : l + 1 ≤ n) :
    (Odd n → 5 ≤ n →
      SatisfiesGCContentRange
        (repairedGeneratedDNACode hl : Set (DNACodeword n)) (2 / 5) (3 / 5)) ∧
    (Even n →
      SatisfiesGCContentRange
        (repairedGeneratedDNACode hl : Set (DNACodeword n)) (1 / 2) (1 / 2)) ∧
    (3 ≤ n →
      SatisfiesRevCompConstraint
        (repairedGeneratedDNACode hl : Set (DNACodeword n)) (2 * ((n - 3) / 2))) ∧
    (∀ a : Fin l → ZMod 2, dnaDecode hl (repairedDNAEncode hl a) = a) :=
  ⟨fun hodd hn5 => repaired_gcContent_odd_range hl hodd hn5,
   fun heven => repaired_gcContent_even_range hl heven,
   fun hn3 => repairedGeneratedDNACode_satisfiesRevCompConstraint hl hn3,
   fun a => dnaDecode_repairedDNAEncode hl a⟩

end Papers.arxiv_2304_04470
