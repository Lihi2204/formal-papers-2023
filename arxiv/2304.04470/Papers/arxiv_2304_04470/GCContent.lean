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

public import Papers.arxiv_2304_04470.Construction
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# GC-Content Preservation, Eq. (3) Repair, and Minimum Hamming Distance

Formalizes the GC-content preservation theorems (Section 5, line 245) and minimum Hamming
distance `d = 2` (Section 3.1) for the kernel-based DNA codes of NallappaBhavithran and
Selvakumar (`arXiv:2304.04470v1`):

1. **GC-Content under Literal Eq. (3) & Middle-Check Repair** (Section 5, line 218 vs. line 245):
   - Under literal Eq. (3) (`h_{n/2}(g) = g_1 + g_{n/2+1} + g_{n+1}` for even `n`), every
     codeword of even length `n ≥ 2` has GC-weight `(n / 2) - 1` or `(n / 2) + 1`, refuting the
     50% GC-content claim at `n = 6, l = 5` (`even_gcContent_half_counterexample`,
     `even_gcContent_half_not_satisfied`, `even_gcContent_range_counterexample`).
   - Replacing the even middle check by `g_{n/2+1} + g_{n+1}` (`repairedRedundancyBit`, which
     matches Examples 5.2, 5.3, and Figure 1 `DNACode.jpg`) restores exact GC-weight `n / 2`
     (50% GC-content) for every even-length codeword (`repaired_gcContent_even_range`) and agrees
     with `redundancyBit` for odd `n` (`repaired_gcContent_odd_range`).
   - For every odd codeword length `n ≥ 1`, literal Eq. (3) has GC-weight in
     `{(n - 1) / 2, (n + 1) / 2}`, yielding GC-content in `[2 / 5, 3 / 5]` (40%–60%) for all
     odd `n ≥ 5` (`gcContent_odd_range`), while failing at `n = 1` and `n = 3`
     (`odd_gcContent_range_counterexample_one`, `odd_gcContent_range_counterexample_three`).
2. **Minimum Hamming Distance `d = 2`** (Section 3.1): `hammingDist_ge_two_of_mem_generatedDNACode`,
   `generatedDNACode_satisfiesHammingConstraint`, `two_le_generatedDNACode_hammingMinDist`,
   `hammingDist_ge_two_of_mem_repairedGeneratedDNACode`,
   `repairedGeneratedDNACode_satisfiesHammingConstraint`, and
   `two_le_repairedGeneratedDNACode_hammingMinDist`.

## Main declarations

- `gcWeight_binaryToDNA_outerConcatMap`, `gcWeight_even_literal_eq3`,
  `even_gcContent_half_counterexample`, `even_gcContent_half_not_satisfied`,
  `even_gcContent_range_counterexample`
- `repairedRedundancyBit`, `repairedOuterConcatMap`, `repairedDNAEncode`,
  `repairedGeneratedDNACode`, `dnaDecode_repairedDNAEncode`, `repairedDNAEncode_injective`,
  `repairedGeneratedDNACode_card`, `repaired_gcWeight_even`, `repaired_gcContent_even_range`,
  `repaired_example5_2`, `repaired_example5_3`, `repairedGeneratedDNACode_eq_of_odd`,
  `repaired_gcContent_odd_range`
- `gcWeight_odd_of_mem_generatedDNACode`, `gcContent_odd_bounds`, `gcContent_odd_range`,
  `odd_gcContent_range_counterexample_three`, `odd_gcContent_range_counterexample_one`
- `hammingDist_ge_two_of_mem_generatedDNACode`, `generatedDNACode_satisfiesHammingConstraint`,
  `two_le_generatedDNACode_hammingMinDist`,
  `hammingDist_ge_two_of_mem_repairedGeneratedDNACode`,
  `repairedGeneratedDNACode_satisfiesHammingConstraint`,
  `two_le_repairedGeneratedDNACode_hammingMinDist`

## Source correspondence

- `bhavithran_DNA_Paper.tex`:
  - Section 3.1 (line 115): `hammingDist_ge_two_of_mem_generatedDNACode`,
    `generatedDNACode_satisfiesHammingConstraint`, `two_le_generatedDNACode_hammingMinDist`,
    `repairedGeneratedDNACode_satisfiesHammingConstraint`.
  - Section 5 (line 245): `gcWeight_binaryToDNA_outerConcatMap`, `gcWeight_even_literal_eq3`,
    `even_gcContent_half_counterexample`, `repairedRedundancyBit`, `repaired_gcWeight_even`,
    `repaired_gcContent_even_range`, `repaired_gcContent_odd_range`,
    `gcWeight_odd_of_mem_generatedDNACode`, `gcContent_odd_bounds`, `gcContent_odd_range`,
    `odd_gcContent_range_counterexample_three`, `odd_gcContent_range_counterexample_one`.
-/

public section

namespace Papers.arxiv_2304_04470

/-! ### Helper Lemmas on 2-Bit Pairs and GC Indicator -/

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bitsToNucleotide_isGC (b₁ b₂ : ZMod 2) :
    (bitsToNucleotide b₁ b₂).isGC = decide (b₁ = b₂) := by
  rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
    simp [bitsToNucleotide_zero_zero, bitsToNucleotide_zero_one,
      bitsToNucleotide_one_zero, bitsToNucleotide_one_one]

private theorem zmod2_one_add_self_ne (x : ZMod 2) : 1 + x ≠ x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-! ### GC-Content Analysis under Literal Eq. (3) (Section 5, Line 245) -/

private theorem gc_indicator_at_zero {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) :
    (binaryToDNA (outerConcatMap n g) ⟨0, by omega⟩).isGC =
      decide (g ⟨n, Nat.lt_succ_self n⟩ = 1) := by
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    bitsToNucleotide_isGC]
  have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
  rw [h0, hg0]
  by_cases hgn : g ⟨n, Nat.lt_succ_self n⟩ = 1
  · simp [hgn]
  · have hgn0 : g ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      rcases zmod2_eq_zero_or_one (g ⟨n, Nat.lt_succ_self n⟩) with h0' | h1'
      · exact h0'
      · exact absurd h1' hgn
    simp [hgn0]

private theorem gc_indicator_low {n : ℕ} (g : Fin (n + 1) → ZMod 2)
    (i : Fin n) (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ (n - 1) / 2) :
    (binaryToDNA (outerConcatMap n g) i).isGC = true := by
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_ge n g _ (by dsimp; omega),
    redundancyBit_def]
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  simp only [hr, hi2, ↓reduceIte, bitsToNucleotide_isGC, decide_eq_true_eq]

private theorem gc_indicator_mid {n : ℕ} (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (i : Fin n) (heven : Even n) (himid : i.1 = n / 2) :
    (binaryToDNA (outerConcatMap n g) i).isGC =
      decide (g ⟨n, Nat.lt_succ_self n⟩ = 1) := by
  rcases heven with ⟨m, hm⟩
  have hn2 : 2 ≤ n := by omega
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_ge n g _ (by dsimp; omega),
    redundancyBit_def]
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = n / 2 := by omega
  have hnotle : ¬(n / 2 ≤ (n - 1) / 2) := by omega
  have hcond : Even n ∧ n / 2 = n / 2 := ⟨⟨m, hm⟩, rfl⟩
  simp only [hr, hnotle, hcond, and_self, ↓reduceIte, hg0, bitsToNucleotide_isGC]
  have hidx : (⟨n / 2, by omega⟩ : Fin (n + 1)) = ⟨i.1, by omega⟩ := Fin.ext himid.symm
  rw [hidx]
  rcases zmod2_eq_zero_or_one (g ⟨n, Nat.lt_succ_self n⟩) with hgn0 | hgn1
  · have hne : g ⟨i.1, by omega⟩ ≠ 1 + g ⟨i.1, by omega⟩ + 0 := by
      generalize g ⟨i.1, by omega⟩ = x
      rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
    rw [hgn0, decide_eq_false hne]
    rfl
  · have heq_bit : g ⟨i.1, by omega⟩ = 1 + g ⟨i.1, by omega⟩ + 1 := by
      generalize g ⟨i.1, by omega⟩ = x
      rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
    rw [hgn1, decide_eq_true heq_bit]
    rfl

private theorem gc_indicator_high {n : ℕ} (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1)
    (i : Fin n) (hgt : (n - 1) / 2 < i.1) (hnotmid : ¬(Even n ∧ i.1 = n / 2)) :
    (binaryToDNA (outerConcatMap n g) i).isGC = false := by
  have hi1 : 1 ≤ i.1 := by omega
  rw [binaryToDNA_apply,
    outerConcatMap_apply_lt n g _ (by dsimp; omega),
    outerConcatMap_apply_ge n g _ (by dsimp; omega),
    redundancyBit_def]
  dsimp only
  have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
  have hnotle : ¬(i.1 ≤ (n - 1) / 2) := by omega
  simp only [hr, hnotle, hnotmid, ↓reduceIte, hg0, bitsToNucleotide_isGC, decide_eq_false_iff_not]
  exact Ne.symm (zmod2_one_add_self_ne _)

private theorem card_filter_low (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 ≤ (n - 1) / 2).card = (n - 1) / 2 := by
  have hrange : (n - 1) / 2 = (Finset.range ((n - 1) / 2)).card := (Finset.card_range _).symm
  rw [hrange]
  refine Finset.card_bij (fun (i : Fin n) _ => i.1 - 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k + 1, by omega⟩, by simp; omega⟩

private theorem card_filter_mid_even (n : ℕ) (heven : Even n) (hn : 1 ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.1 = n / 2).card = 1 := by
  rcases heven with ⟨m, hm⟩
  have hn2 : 2 ≤ n := by omega
  have heq : (Finset.univ.filter fun i : Fin n => i.1 = n / 2) = {⟨n / 2, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [heq, Finset.card_singleton]

/-- Exact GC-weight formula under literal Eq. (3) for any `1 ≤ n` and `g 0 = 1`:
`w_{GC}(y) = 1_{g_n = 1} + ⌊(n - 1) / 2⌋ + (if Even n then 1_{g_n = 1} else 0)`. -/
theorem gcWeight_binaryToDNA_outerConcatMap {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → ZMod 2) (hg0 : g 0 = 1) :
    gcWeight (binaryToDNA (outerConcatMap n g)) =
      (if g ⟨n, Nat.lt_succ_self n⟩ = 1 then 1 else 0) +
        (n - 1) / 2 +
        (if Even n ∧ g ⟨n, Nat.lt_succ_self n⟩ = 1 then 1 else 0) := by
  let S := Finset.univ.filter fun i : Fin n => (binaryToDNA (outerConcatMap n g) i).isGC = true
  let S₀ := S.filter fun i : Fin n => i.1 = 0
  let S₁ := S.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 ≤ (n - 1) / 2
  let S₂ := S.filter fun i : Fin n => Even n ∧ i.1 = n / 2
  have hS_eq : S = (S₀ ∪ S₁) ∪ S₂ := by
    ext i
    simp only [S, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hgc
      by_cases h0 : i.1 = 0
      · exact Or.inl (Or.inl ⟨hgc, h0⟩)
      · by_cases hle : i.1 ≤ (n - 1) / 2
        · exact Or.inl (Or.inr ⟨hgc, by omega, hle⟩)
        · by_cases hmid : Even n ∧ i.1 = n / 2
          · exact Or.inr ⟨hgc, hmid⟩
          · have hfalse := gc_indicator_high g hg0 i (by omega) hmid
            rw [hfalse] at hgc
            exact absurd hgc (by decide)
    · rintro ((⟨hgc, _⟩ | ⟨hgc, _⟩) | ⟨hgc, _⟩) <;> exact hgc
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    simp only [S₀, S₁, Finset.mem_filter] at hi₀ hi₁
    omega
  have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]
    intro i hi01 hi2
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hi01 hi2
    rcases hi01 with ⟨_, h0⟩ | ⟨_, _, hle⟩
    · have himid : i.1 = n / 2 := hi2.2.2
      have hev : Even n := hi2.2.1
      rcases hev with ⟨m, hm⟩
      omega
    · rcases hi2.2.1 with ⟨m, hm⟩
      omega
  have hS₀_card : S₀.card = if g ⟨n, Nat.lt_succ_self n⟩ = 1 then 1 else 0 := by
    have h0 := gc_indicator_at_zero hn g hg0
    by_cases hgn : g ⟨n, Nat.lt_succ_self n⟩ = 1
    · have heq : S₀ = {⟨0, by omega⟩} := by
        ext i
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi0⟩; exact Fin.ext hi0
        · rintro rfl; exact ⟨by simpa [hgn] using h0, rfl⟩
      rw [heq, Finset.card_singleton]
      simp [hgn]
    · have heq : S₀ = ∅ := by
        ext i
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hgc hi0
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, h0] at hgc
        simp [hgn] at hgc
      rw [heq, Finset.card_empty]
      simp [hgn]
  have hS₁_card : S₁.card = (n - 1) / 2 := by
    have heq : S₁ = Finset.univ.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 ≤ (n - 1) / 2 := by
      ext i
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨hi1, hi2⟩
      exact gc_indicator_low g i hi1 hi2
    rw [heq, card_filter_low n hn]
  have hS₂_card : S₂.card = if Even n ∧ g ⟨n, Nat.lt_succ_self n⟩ = 1 then 1 else 0 := by
    split_ifs with hboth
    · have heq : S₂ = Finset.univ.filter fun i : Fin n => i.1 = n / 2 := by
        ext i
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.2.2, fun hmid => ⟨?_, hboth.1, hmid⟩⟩
        simpa [hboth.2] using gc_indicator_mid g hg0 i hboth.1 hmid
      rw [heq, card_filter_mid_even n hboth.1 hn]
    · have heq : S₂ = ∅ := by
        ext i
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hgc hev hmid
        have hgn : g ⟨n, Nat.lt_succ_self n⟩ ≠ 1 := fun h1 => hboth ⟨hev, h1⟩
        have hmid_gc := gc_indicator_mid g hg0 i hev hmid
        rw [hmid_gc] at hgc
        simp only [decide_eq_true_eq] at hgc
        exact hgn hgc
      rw [heq, Finset.card_empty]
  rw [gcWeight_def]
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
    hS₀_card, hS₁_card, hS₂_card]

/-- Under literal Eq. (3) (line 218), even-length codewords `y ∈ generatedDNACode hl` have
GC-weight `n / 2 - 1` or `n / 2 + 1` rather than `n / 2`. -/
theorem gcWeight_even_literal_eq3 {l n : ℕ} (hl : l + 1 ≤ n) (heven : Even n)
    {y : DNACodeword n} (hy : y ∈ generatedDNACode hl) :
    gcWeight y = n / 2 - 1 ∨ gcWeight y = n / 2 + 1 := by
  rw [mem_generatedDNACode] at hy
  obtain ⟨a, rfl⟩ := hy
  have hn : 1 ≤ n := by omega
  have hg0 : kernelMap hl a 0 = 1 := kernelMap_zero hl a
  rw [dnaEncode_def, encodedBinaryWord_def, gcWeight_binaryToDNA_outerConcatMap hn _ hg0]
  rcases heven with ⟨m, hm⟩
  split_ifs with h1 h2 h3
  · right; omega
  · exact absurd ⟨⟨m, hm⟩, h1⟩ h2
  · exact absurd h3.2 h1
  · left; omega

/-- Counterexample to the Section 5 line 245 even-length 50% GC-content claim under literal
Eq. (3): for `l = 5`, `n = 6`, and `a = 00000`, `dnaEncode` produces `GCCCAA` with
`w_{GC} = 4` and `GC-content = 2 / 3 ≠ 1 / 2`. -/
theorem even_gcContent_half_counterexample :
    ∃ y ∈ generatedDNACode (by omega : 5 + 1 ≤ 6),
      gcWeight y = 4 ∧ gcContent y ≠ 1 / 2 := by
  let hl : 5 + 1 ≤ 6 := by omega
  let y := dnaEncode hl ![0, 0, 0, 0, 0]
  have hev6 : Even 6 := ⟨3, rfl⟩
  have hy : y = ![.G, .C, .C, .C, .A, .A] := by
    ext i
    fin_cases i <;>
      simp [y, dnaEncode_apply, redundancyBit_def, kernelMap_def,
        Fin.sum_univ_five, CharTwo.add_self_eq_zero, hev6]
  have hw : gcWeight y = 4 := by
    rw [hy, gcWeight_def, Fin.univ_succ]
    simp [Finset.filter_insert, Nucleotide.isGC_G, Nucleotide.isGC_C,
      Nucleotide.isGC_A, Fin.univ_succ]
  refine ⟨y, (mem_generatedDNACode hl).mpr ⟨![0, 0, 0, 0, 0], rfl⟩, hw, ?_⟩
  rw [gcContent_def, hw]
  norm_num

/-- Direct refutation of the Section 5 line 245 50% GC-content claim under literal Eq. (3) at
`l = 5`, `n = 6`. -/
theorem even_gcContent_half_not_satisfied :
    ¬ SatisfiesGCContentRange
        (generatedDNACode (by omega : 5 + 1 ≤ 6) : Set (DNACodeword 6)) (1 / 2) (1 / 2) := by
  intro hsat
  rw [satisfiesGCContentRange_iff] at hsat
  obtain ⟨y, hy, _, hne⟩ := even_gcContent_half_counterexample
  have hb := hsat y (Finset.mem_coe.mpr hy)
  exact hne (le_antisymm hb.2 hb.1)

/-- Under literal Eq. (3) at `l = 5`, `n = 6`, the `[40%, 60%]` GC-content bound claimed in
Section 5.1 (line 296) also fails because `GC-content(GCCCAA) = 2 / 3 > 3 / 5`. -/
theorem even_gcContent_range_counterexample :
    ¬ SatisfiesGCContentRange
        (generatedDNACode (by omega : 5 + 1 ≤ 6) : Set (DNACodeword 6)) (2 / 5) (3 / 5) := by
  intro hsat
  rw [satisfiesGCContentRange_iff] at hsat
  obtain ⟨y, hy, hw, _⟩ := even_gcContent_half_counterexample
  have hb := (hsat y (Finset.mem_coe.mpr hy)).2
  rw [gcContent_def, hw] at hb
  norm_num at hb

/-! ### Repaired Even-Length Check (`g_{n/2+1} + g_{n+1}`, Matching Examples 5.2–5.3 & Fig. 1) -/

/-- Repaired redundancy bit matching Examples 5.2, 5.3, and Figure 1 (`DNACode.jpg`): at
`r = n / 2` (for even `n`), the check bit is `g_{n/2+1} + g_{n+1}` (without `g_1`). -/
def repairedRedundancyBit (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (n - 1)) : ZMod 2 :=
  let r := i.1 + 1
  if r ≤ (n - 1) / 2 then g ⟨r, by omega⟩
  else if Even n ∧ r = n / 2 then g ⟨r, by omega⟩ + g ⟨n, Nat.lt_succ_self n⟩
  else g 0 + g ⟨r, by omega⟩

theorem repairedRedundancyBit_def (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (n - 1)) :
    repairedRedundancyBit n g i =
      let r := i.1 + 1
      if r ≤ (n - 1) / 2 then g ⟨r, by omega⟩
      else if Even n ∧ r = n / 2 then g ⟨r, by omega⟩ + g ⟨n, Nat.lt_succ_self n⟩
      else g 0 + g ⟨r, by omega⟩ := by
  unfold repairedRedundancyBit; rfl

/-- Repaired outer concatenation homomorphism using `repairedRedundancyBit`. -/
def repairedOuterConcatMap (n : ℕ) : (Fin (n + 1) → ZMod 2) →+ (Fin (2 * n) → ZMod 2) where
  toFun g i :=
    if hi : i.1 < n + 1 then g ⟨i.1, hi⟩
    else repairedRedundancyBit n g ⟨i.1 - (n + 1), by omega⟩
  map_zero' := by
    ext i
    simp only [Pi.zero_apply]
    split_ifs with hi
    · rfl
    · simp [repairedRedundancyBit_def]
  map_add' g₁ g₂ := by
    ext i
    simp only [Pi.add_apply]
    split_ifs with hi
    · rfl
    · simp only [repairedRedundancyBit_def, Pi.add_apply]
      split_ifs <;> abel

theorem repairedOuterConcatMap_def (n : ℕ) (g : Fin (n + 1) → ZMod 2) (i : Fin (2 * n)) :
    repairedOuterConcatMap n g i =
      if hi : i.1 < n + 1 then g ⟨i.1, hi⟩
      else repairedRedundancyBit n g ⟨i.1 - (n + 1), by omega⟩ := by
  unfold repairedOuterConcatMap; rfl

@[simp] theorem repairedOuterConcatMap_apply_lt (n : ℕ) (g : Fin (n + 1) → ZMod 2)
    (i : Fin (2 * n)) (hi : i.1 < n + 1) :
    repairedOuterConcatMap n g i = g ⟨i.1, hi⟩ := by
  rw [repairedOuterConcatMap_def]
  split_ifs
  rfl

@[simp] theorem repairedOuterConcatMap_apply_ge (n : ℕ) (g : Fin (n + 1) → ZMod 2)
    (i : Fin (2 * n)) (hi : n + 1 ≤ i.1) :
    repairedOuterConcatMap n g i = repairedRedundancyBit n g ⟨i.1 - (n + 1), by omega⟩ := by
  rw [repairedOuterConcatMap_def]
  split_ifs with h
  · omega
  · rfl

/-- Repaired DNA encoder matching Figure 1 (`DNACode.jpg`). -/
def repairedDNAEncode {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) : DNACodeword n :=
  binaryToDNA (repairedOuterConcatMap n (kernelMap hl a))

theorem repairedDNAEncode_def {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    repairedDNAEncode hl a = binaryToDNA (repairedOuterConcatMap n (kernelMap hl a)) := by
  unfold repairedDNAEncode; rfl

@[simp] theorem repairedDNAEncode_apply {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2)
    (i : Fin n) :
    repairedDNAEncode hl a i =
      bitsToNucleotide
        (repairedOuterConcatMap n (kernelMap hl a) ⟨i.1, by omega⟩)
        (repairedOuterConcatMap n (kernelMap hl a) ⟨n + i.1, by omega⟩) := by
  rw [repairedDNAEncode_def, binaryToDNA_apply]

/-- Repaired finite DNA code of length `n` from length-`l` binary messages (`l + 1 ≤ n`). -/
def repairedGeneratedDNACode {l n : ℕ} (hl : l + 1 ≤ n) : Finset (DNACodeword n) :=
  Finset.univ.image (repairedDNAEncode hl)

theorem repairedGeneratedDNACode_def {l n : ℕ} (hl : l + 1 ≤ n) :
    repairedGeneratedDNACode hl = Finset.univ.image (repairedDNAEncode hl) := by
  unfold repairedGeneratedDNACode; rfl

@[simp] theorem mem_repairedGeneratedDNACode {l n : ℕ} (hl : l + 1 ≤ n) {y : DNACodeword n} :
    y ∈ repairedGeneratedDNACode hl ↔ ∃ a : Fin l → ZMod 2, repairedDNAEncode hl a = y := by
  simp [repairedGeneratedDNACode_def]

/-- Decoding `repairedDNAEncode` recovers the original information word `a`. -/
theorem dnaDecode_repairedDNAEncode {l n : ℕ} (hl : l + 1 ≤ n) (a : Fin l → ZMod 2) :
    dnaDecode hl (repairedDNAEncode hl a) = a := by
  ext j
  have hj := j.2
  simp only [dnaDecode_apply, repairedDNAEncode_apply, nucleotideToBit_bitsToNucleotide]
  rw [repairedOuterConcatMap_apply_lt n _ _ (by dsimp; omega)]
  exact kernelMap_msg_add hl a j

theorem repairedDNAEncode_injective {l n : ℕ} (hl : l + 1 ≤ n) :
    Function.Injective (repairedDNAEncode hl) := by
  intro a₁ a₂ h
  have hd := congrArg (dnaDecode hl) h
  simpa only [dnaDecode_repairedDNAEncode] using hd

theorem repairedGeneratedDNACode_card {l n : ℕ} (hl : l + 1 ≤ n) :
    (repairedGeneratedDNACode hl).card = 2 ^ l := by
  rw [repairedGeneratedDNACode_def,
    Finset.card_image_of_injective _ (repairedDNAEncode_injective hl),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Under `repairedRedundancyBit`, every even-length codeword in
`repairedGeneratedDNACode hl` has exact GC-weight `n / 2` (50% GC-content, Section 5 line 245). -/
theorem repaired_gcWeight_even {l n : ℕ} (hl : l + 1 ≤ n) (heven : Even n)
    {y : DNACodeword n} (hy : y ∈ repairedGeneratedDNACode hl) :
    gcWeight y = n / 2 := by
  rw [mem_repairedGeneratedDNACode] at hy
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨m, hm⟩ := heven
  have hm_n : n = m + m := hm
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hg0 : kernelMap hl a 0 = 1 := kernelMap_zero hl a
  have hind : ∀ i : Fin n,
      (repairedDNAEncode hl a i).isGC =
        if i.1 = 0 then decide (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1)
        else if i.1 ≤ (n - 1) / 2 then true
        else if i.1 = n / 2 then decide (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 0)
        else false := by
    intro i
    have hi_n : i.1 < n := i.2
    rw [repairedDNAEncode_apply,
      repairedOuterConcatMap_apply_lt n _ _ (by dsimp; omega), bitsToNucleotide_isGC]
    by_cases h0 : i.1 = 0
    · have hi_eq : (⟨i.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext h0
      have hni_lt : (⟨n + i.1, by omega⟩ : Fin (2 * n)).1 < n + 1 := by dsimp; omega
      rw [repairedOuterConcatMap_apply_lt n _ _ hni_lt]
      have hni_eq : (⟨n + i.1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi_eq, hni_eq, hg0]
      simp only [h0, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩) with hgn0 | hgn1
      · rw [hgn0]; decide
      · rw [hgn1]
    · have hni_ge : n + 1 ≤ (⟨n + i.1, by omega⟩ : Fin (2 * n)).1 := by dsimp; omega
      rw [repairedOuterConcatMap_apply_ge n _ _ hni_ge, repairedRedundancyBit_def]
      dsimp only
      have hr : n + i.1 - (n + 1) + 1 = i.1 := by omega
      simp only [h0, ↓reduceIte, hr]
      by_cases hle : i.1 ≤ (n - 1) / 2
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        by_cases hmid : i.1 = n / 2
        · have hboth : Even n ∧ i.1 = n / 2 := ⟨⟨m, hm_n⟩, hmid⟩
          simp only [hboth, and_self, ↓reduceIte]
          have hidx : (⟨n / 2, by omega⟩ : Fin (n + 1)) = ⟨i.1, by omega⟩ :=
            Fin.ext hmid.symm
          rw [hidx]
          rcases zmod2_eq_zero_or_one (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩) with hgn0 | hgn1
          · rw [hgn0]
            simp
          · have hne : kernelMap hl a ⟨i.1, by omega⟩ ≠
                kernelMap hl a ⟨i.1, by omega⟩ + 1 := by
              generalize kernelMap hl a ⟨i.1, by omega⟩ = x
              rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
            rw [hgn1, decide_eq_false hne]
            rfl
        · have hnboth : ¬(Even n ∧ i.1 = n / 2) := fun h => hmid h.2
          split_ifs
          rw [hg0]
          simp only [decide_eq_false_iff_not]
          exact Ne.symm (zmod2_one_add_self_ne _)
  let S := Finset.univ.filter fun i : Fin n => (repairedDNAEncode hl a i).isGC = true
  let S₀ := S.filter fun i : Fin n => i.1 = 0
  let S₁ := S.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 ≤ (n - 1) / 2
  let S₂ := S.filter fun i : Fin n => i.1 = n / 2
  have hS_eq : S = (S₀ ∪ S₁) ∪ S₂ := by
    ext i
    simp only [S, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hgc
      by_cases h0 : i.1 = 0
      · exact Or.inl (Or.inl ⟨hgc, h0⟩)
      · by_cases hle : i.1 ≤ (n - 1) / 2
        · exact Or.inl (Or.inr ⟨hgc, by omega, hle⟩)
        · by_cases hmid : i.1 = n / 2
          · exact Or.inr ⟨hgc, hmid⟩
          · rw [hind i] at hgc
            simp [h0, hle, hmid] at hgc
    · rintro ((⟨hgc, _⟩ | ⟨hgc, _⟩) | ⟨hgc, _⟩) <;> exact hgc
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    simp only [S₀, S₁, Finset.mem_filter] at hi₀ hi₁
    omega
  have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]
    intro i hi01 hi2
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hi01 hi2
    rcases hi01 with ⟨_, h0⟩ | ⟨_, _, hle⟩ <;> omega
  have hS₀_card : S₀.card = if kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1 then 1 else 0 := by
    by_cases hgn : kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1
    · have heq : S₀ = {⟨0, by omega⟩} := by
        ext i
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi0⟩; exact Fin.ext hi0
        · rintro rfl; exact ⟨by rw [hind]; simp [hgn], rfl⟩
      rw [heq, Finset.card_singleton]; simp [hgn]
    · have heq : S₀ = ∅ := by
        ext i
        simp only [S₀, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hgc hi0
        rw [hind i] at hgc
        have hi0' : (if i.1 = 0 then decide (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1)
            else if i.1 ≤ (n - 1) / 2 then true
            else if i.1 = n / 2 then decide (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 0)
            else false) = decide (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 1) := by
          simp [hi0]
        rw [hi0'] at hgc
        simp only [decide_eq_true_eq] at hgc
        exact hgn hgc
      rw [heq, Finset.card_empty]
      split_ifs
      rfl
  have hS₁_card : S₁.card = (n - 1) / 2 := by
    have heq : S₁ = Finset.univ.filter fun i : Fin n => 1 ≤ i.1 ∧ i.1 ≤ (n - 1) / 2 := by
      ext i
      simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨hi1, hi2⟩
      rw [hind i]
      have h0 : i.1 ≠ 0 := by omega
      simp [h0, hi2]
    rw [heq, card_filter_low n hn1]
  have hS₂_card : S₂.card = if kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 0 then 1 else 0 := by
    by_cases hgn : kernelMap hl a ⟨n, Nat.lt_succ_self n⟩ = 0
    · have heq : S₂ = Finset.univ.filter fun i : Fin n => i.1 = n / 2 := by
        ext i
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hmid
        rw [hind i]
        have h0 : i.1 ≠ 0 := by omega
        have hnotle : ¬(i.1 ≤ (n - 1) / 2) := by omega
        split_ifs <;> simp_all
      rw [heq, card_filter_mid_even n ⟨m, hm_n⟩ hn1]; simp [hgn]
    · have heq : S₂ = ∅ := by
        ext i
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hgc hmid
        rw [hind i] at hgc
        have h0 : i.1 ≠ 0 := by omega
        have hnotle : ¬(i.1 ≤ (n - 1) / 2) := by omega
        split_ifs at hgc <;> simp_all
      rw [heq, Finset.card_empty]
      split_ifs; simp_all
  rw [gcWeight_def]
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
    hS₀_card, hS₁_card, hS₂_card]
  rcases zmod2_eq_zero_or_one (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩) with h0 | h1
  · simp [h0]; omega
  · simp [h1]; omega

/-- Under `repairedRedundancyBit`, `repairedGeneratedDNACode hl` satisfies exact 50% GC-content
(`GC-content(y) = 1 / 2`) for every even codeword length `n` (`n ≥ 2`). -/
theorem repaired_gcContent_even_range {l n : ℕ} (hl : l + 1 ≤ n) (heven : Even n) :
    SatisfiesGCContentRange
      (repairedGeneratedDNACode hl : Set (DNACodeword n)) (1 / 2) (1 / 2) := by
  rw [satisfiesGCContentRange_iff]
  intro y hy
  rw [Finset.mem_coe] at hy
  have hw := repaired_gcWeight_even hl heven hy
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hc : gcContent y = 1 / 2 := by
    rw [gcContent_def, hw]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    push_cast
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
    ring
  exact ⟨le_of_eq hc.symm, le_of_eq hc⟩

/-- Under `repairedOuterConcatMap`, Example 5.2 (`n = 6`, `g = 1011010`) produces the exact
printed string `101101001110` (line 223). -/
theorem repaired_example5_2 :
    repairedOuterConcatMap 6 ![1, 0, 1, 1, 0, 1, 0] = ![1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0] := by
  ext i
  fin_cases i <;> decide

/-- Under `repairedDNAEncode`, Example 5.3 (`n = 8`, `a = 1100101`) produces the exact printed
DNA codeword `GGGCATAT` (line 243). -/
theorem repaired_example5_3 :
    repairedDNAEncode (by omega : 7 + 1 ≤ 8) ![1, 1, 0, 0, 1, 0, 1] =
      ![.G, .G, .G, .C, .A, .T, .A, .T] := by
  have hev8 : Even 8 := ⟨4, rfl⟩
  ext i
  fin_cases i <;>
    · rw [repairedDNAEncode_apply, repairedOuterConcatMap_def, repairedOuterConcatMap_def]
      simp [repairedRedundancyBit_def, kernelMap_def, hev8, Fin.sum_univ_seven,
        CharTwo.add_self_eq_zero]

/-- For odd `n`, `repairedRedundancyBit` agrees identically with `redundancyBit`. -/
theorem repairedRedundancyBit_eq_of_odd {n : ℕ} (hodd : Odd n) :
    repairedRedundancyBit n = redundancyBit n := by
  ext g i
  have hnot_even : ¬Even n := Nat.not_even_iff_odd.mpr hodd
  simp [repairedRedundancyBit_def, redundancyBit_def, hnot_even]

/-- For odd `n`, `repairedOuterConcatMap` agrees identically with `outerConcatMap`. -/
theorem repairedOuterConcatMap_eq_of_odd {n : ℕ} (hodd : Odd n) :
    repairedOuterConcatMap n = outerConcatMap n := by
  apply AddMonoidHom.ext
  intro g
  ext i
  rw [repairedOuterConcatMap_def, outerConcatMap_def]
  split_ifs with hi
  · rfl
  · rw [repairedRedundancyBit_eq_of_odd hodd]

/-- For odd `n`, `repairedDNAEncode` agrees identically with `dnaEncode`. -/
theorem repairedDNAEncode_eq_of_odd {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n) :
    repairedDNAEncode hl = dnaEncode hl := by
  ext a i
  simp only [repairedDNAEncode_def, dnaEncode_def, encodedBinaryWord_def,
    repairedOuterConcatMap_eq_of_odd hodd]

/-- For odd `n`, `repairedGeneratedDNACode` equals `generatedDNACode`. -/
theorem repairedGeneratedDNACode_eq_of_odd {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n) :
    repairedGeneratedDNACode hl = generatedDNACode hl := by
  simp [repairedGeneratedDNACode_def, generatedDNACode_def, repairedDNAEncode_eq_of_odd hl hodd]

/-! ### Odd-Length GC-Content Preservation (Section 5, Line 245) -/

/-- For every odd codeword length `n` and every `y ∈ generatedDNACode hl`,
`w_{GC}(y) ∈ {(n - 1) / 2, (n + 1) / 2}` (Section 5, line 245). -/
theorem gcWeight_odd_of_mem_generatedDNACode {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n)
    {y : DNACodeword n} (hy : y ∈ generatedDNACode hl) :
    gcWeight y = (n - 1) / 2 ∨ gcWeight y = (n + 1) / 2 := by
  rw [mem_generatedDNACode] at hy
  obtain ⟨a, rfl⟩ := hy
  have hn : 1 ≤ n := by omega
  have hnot_even : ¬Even n := Nat.not_even_iff_odd.mpr hodd
  have hg0 : kernelMap hl a 0 = 1 := kernelMap_zero hl a
  rw [dnaEncode_def, encodedBinaryWord_def, gcWeight_binaryToDNA_outerConcatMap hn _ hg0]
  simp only [hnot_even, false_and, ↓reduceIte, add_zero]
  rcases zmod2_eq_zero_or_one (kernelMap hl a ⟨n, Nat.lt_succ_self n⟩) with h0 | h1
  · left
    simp [h0]
  · right
    simp only [h1, ↓reduceIte]
    obtain ⟨m, hm⟩ := hodd
    omega

/-- For every odd codeword length `n ≥ 5` and every `y ∈ generatedDNACode hl`,
`2 / 5 ≤ GC-content(y) ≤ 3 / 5` (40%–60%, Section 5, line 245). -/
theorem gcContent_odd_bounds {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n) (hn5 : 5 ≤ n)
    {y : DNACodeword n} (hy : y ∈ generatedDNACode hl) :
    (2 / 5 : ℚ) ≤ gcContent y ∧ gcContent y ≤ (3 / 5 : ℚ) := by
  have hw := gcWeight_odd_of_mem_generatedDNACode hl hodd hy
  obtain ⟨m, hm_eq⟩ := hodd
  have hm2 : 2 ≤ m := by omega
  have hm : (2 : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hm2
  rw [gcContent_def]
  have hden : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hden, div_le_iff₀ hden]
  rcases hw with hw1 | hw2
  · have hw1' : gcWeight y = m := by omega
    rw [hw1', hm_eq]
    push_cast
    ring_nf
    constructor <;> linarith
  · have hw2' : gcWeight y = m + 1 := by omega
    rw [hw2', hm_eq]
    push_cast
    ring_nf
    constructor <;> linarith

/-- Odd-length GC-content constraint: for odd `n ≥ 5`, `generatedDNACode hl` satisfies the
40%–60% GC-content range `[2 / 5, 3 / 5]` (Section 5, line 245). -/
theorem gcContent_odd_range {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n) (hn5 : 5 ≤ n) :
    SatisfiesGCContentRange (generatedDNACode hl : Set (DNACodeword n)) (2 / 5) (3 / 5) := by
  rw [satisfiesGCContentRange_iff]
  intro y hy
  rw [Finset.mem_coe] at hy
  exact gcContent_odd_bounds hl hodd hn5 hy

/-- Odd-length GC-content constraint for `repairedGeneratedDNACode hl` (which coincides with
`generatedDNACode hl` for odd `n`): for odd `n ≥ 5`, GC-content lies in `[2 / 5, 3 / 5]`. -/
theorem repaired_gcContent_odd_range {l n : ℕ} (hl : l + 1 ≤ n) (hodd : Odd n) (hn5 : 5 ≤ n) :
    SatisfiesGCContentRange
      (repairedGeneratedDNACode hl : Set (DNACodeword n)) (2 / 5) (3 / 5) := by
  rw [repairedGeneratedDNACode_eq_of_odd hl hodd]
  exact gcContent_odd_range hl hodd hn5

/-- Counterexample showing why `5 ≤ n` is sharp in `gcContent_odd_range` at `n = 3` (`l = 2`):
`a = 00` produces `GCA` with `GC-content = 2 / 3 > 3 / 5`, while `a = 01` produces `TCT` with
`GC-content = 1 / 3 < 2 / 5`, refuting the unguarded odd-`n` `[40%, 60%]` claim (Section 5,
line 245; Table 1, lines 289, 296). -/
theorem odd_gcContent_range_counterexample_three :
    (∃ y ∈ generatedDNACode (by omega : 2 + 1 ≤ 3),
      gcWeight y = 2 ∧ (3 / 5 : ℚ) < gcContent y) ∧
    (∃ y' ∈ generatedDNACode (by omega : 2 + 1 ≤ 3),
      gcWeight y' = 1 ∧ gcContent y' < (2 / 5 : ℚ)) ∧
    ¬ SatisfiesGCContentRange
        (generatedDNACode (by omega : 2 + 1 ≤ 3) : Set (DNACodeword 3)) (2 / 5) (3 / 5) := by
  let hl : 2 + 1 ≤ 3 := by omega
  let y := dnaEncode hl ![0, 0]
  let y' := dnaEncode hl ![0, 1]
  have hnot3 : ¬ Even 3 := by decide
  have hy_eq : y = ![.G, .C, .A] := by
    ext i
    fin_cases i <;>
      simp [y, dnaEncode_apply, redundancyBit_def, kernelMap_def, hnot3,
        Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  have hy'_eq : y' = ![.T, .C, .T] := by
    ext i
    fin_cases i <;>
      simp [y', dnaEncode_apply, redundancyBit_def, kernelMap_def, hnot3,
        Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  have hwy : gcWeight y = 2 := by
    rw [hy_eq, gcWeight_def, Fin.univ_succ]
    simp [Finset.filter_insert, Nucleotide.isGC_G, Nucleotide.isGC_C,
      Nucleotide.isGC_A, Fin.univ_succ]
  have hwy' : gcWeight y' = 1 := by
    rw [hy'_eq, gcWeight_def, Fin.univ_succ]
    simp [Finset.filter_insert, Nucleotide.isGC_T, Nucleotide.isGC_C, Fin.univ_succ]
  have hcy : (3 / 5 : ℚ) < gcContent y := by
    rw [gcContent_def, hwy]; norm_num
  have hcy' : gcContent y' < (2 / 5 : ℚ) := by
    rw [gcContent_def, hwy']; norm_num
  refine ⟨⟨y, (mem_generatedDNACode hl).mpr ⟨![0, 0], rfl⟩, hwy, hcy⟩,
    ⟨y', (mem_generatedDNACode hl).mpr ⟨![0, 1], rfl⟩, hwy', hcy'⟩, ?_⟩
  intro hsat
  rw [satisfiesGCContentRange_iff] at hsat
  have hb := (hsat y (Finset.mem_coe.mpr ((mem_generatedDNACode hl).mpr ⟨![0, 0], rfl⟩))).2
  linarith

/-- Counterexample showing the odd-`n` `[40%, 60%]` GC-content bound also fails at `n = 1`
(`l = 0`): the unique codeword `G` has `GC-content = 1 > 3 / 5` (Section 5, line 245). -/
theorem odd_gcContent_range_counterexample_one :
    (∃ y ∈ generatedDNACode (by omega : 0 + 1 ≤ 1),
      gcWeight y = 1 ∧ (3 / 5 : ℚ) < gcContent y) ∧
    ¬ SatisfiesGCContentRange
        (generatedDNACode (by omega : 0 + 1 ≤ 1) : Set (DNACodeword 1)) (2 / 5) (3 / 5) := by
  let hl : 0 + 1 ≤ 1 := by omega
  let y := dnaEncode hl Fin.elim0
  have hy_eq : y = ![.G] := by
    ext i
    fin_cases i
    simp [y, dnaEncode_apply, kernelMap_def]
  have hwy : gcWeight y = 1 := by
    rw [hy_eq, gcWeight_def, Fin.univ_succ]
    simp [Nucleotide.isGC_G]
  have hcy : (3 / 5 : ℚ) < gcContent y := by
    rw [gcContent_def, hwy]; norm_num
  refine ⟨⟨y, (mem_generatedDNACode hl).mpr ⟨Fin.elim0, rfl⟩, hwy, hcy⟩, ?_⟩
  intro hsat
  rw [satisfiesGCContentRange_iff] at hsat
  have hb := (hsat y (Finset.mem_coe.mpr ((mem_generatedDNACode hl).mpr ⟨Fin.elim0, rfl⟩))).2
  linarith

/-! ### Minimum Hamming Distance of the Generated DNA Code (`d = 2`) -/

/-- Distinct codewords in `generatedDNACode hl` have Hamming distance at least `2`, because any
discrepancy in the message word `a` affects both the message position `n - l + j` and either a
second message position or the inner parity bit at `n` (via the first-half projection at `0`). -/
theorem hammingDist_ge_two_of_mem_generatedDNACode {l n : ℕ} (hl : l + 1 ≤ n)
    {y y' : DNACodeword n} (hy : y ∈ generatedDNACode hl) (hy' : y' ∈ generatedDNACode hl)
    (hne : y ≠ y') : 2 ≤ hammingDist y y' := by
  rw [mem_generatedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  have ha : a ≠ a' := fun h => hne (congrArg (dnaEncode hl) h)
  have hsum : ∃ j : Fin l, a j ≠ a' j := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨j, hj⟩ := hsum
  let idxMsg : Fin n := ⟨n - l + j.1, by have := j.2; omega⟩
  have hne_msg : dnaEncode hl a idxMsg ≠ dnaEncode hl a' idxMsg := by
    intro hEq
    have hbit := congrArg nucleotideToBit hEq
    simp only [dnaEncode_apply, nucleotideToBit_bitsToNucleotide] at hbit
    rw [encodedBinaryWord_apply_lt hl a _ (by dsimp [idxMsg]; omega),
      encodedBinaryWord_apply_lt hl a' _ (by dsimp [idxMsg]; omega),
      kernelMap_msg_add hl a j, kernelMap_msg_add hl a' j] at hbit
    exact hj hbit
  by_cases hsum_eq : ∑ t : Fin l, a t = ∑ t : Fin l, a' t
  · have hother : ∃ j₂ : Fin l, j₂ ≠ j ∧ a j₂ ≠ a' j₂ := by
      by_contra hnone
      push Not at hnone
      have hs₁ : ∑ t : Fin l, a t = a j + ∑ t ∈ Finset.univ.erase j, a' t := by
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        exact hnone t (Finset.mem_erase.mp ht).1
      have hs₂ : ∑ t : Fin l, a' t = a' j + ∑ t ∈ Finset.univ.erase j, a' t :=
        (Finset.add_sum_erase Finset.univ a' (Finset.mem_univ j)).symm
      rw [hs₁, hs₂] at hsum_eq
      exact hj (add_right_cancel hsum_eq)
    obtain ⟨j₂, hj₂ne, hj₂⟩ := hother
    let idxMsg₂ : Fin n := ⟨n - l + j₂.1, by have := j₂.2; omega⟩
    have hne_msg₂ : dnaEncode hl a idxMsg₂ ≠ dnaEncode hl a' idxMsg₂ := by
      intro hEq
      have hbit := congrArg nucleotideToBit hEq
      simp only [dnaEncode_apply, nucleotideToBit_bitsToNucleotide] at hbit
      rw [encodedBinaryWord_apply_lt hl a _ (by dsimp [idxMsg₂]; omega),
        encodedBinaryWord_apply_lt hl a' _ (by dsimp [idxMsg₂]; omega),
        kernelMap_msg_add hl a j₂, kernelMap_msg_add hl a' j₂] at hbit
      exact hj₂ hbit
    have hidx_ne : idxMsg ≠ idxMsg₂ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp [idxMsg, idxMsg₂] at hv
      exact hj₂ne (Fin.ext (by omega))
    have hsub : ({idxMsg, idxMsg₂} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n => dnaEncode hl a i ≠ dnaEncode hl a' i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact hne_msg
      · exact hne_msg₂
    rw [hammingDist, ← Finset.card_pair hidx_ne]
    exact Finset.card_le_card hsub
  · let idx0 : Fin n := ⟨0, by omega⟩
    have hne_zero : dnaEncode hl a idx0 ≠ dnaEncode hl a' idx0 := by
      simp only [dnaEncode_apply, ne_eq, bitsToNucleotide_inj, not_and]
      intro _
      rw [encodedBinaryWord_apply_lt hl a _ (by dsimp [idx0]; omega),
        encodedBinaryWord_apply_lt hl a' _ (by dsimp [idx0]; omega)]
      have hlast : (⟨n + idx0.1, by dsimp [idx0]; omega⟩ : Fin (n + 1)) =
          ⟨n, Nat.lt_succ_self n⟩ := Fin.ext rfl
      rw [hlast, kernelMap_last, kernelMap_last]
      intro hEq
      exact hsum_eq (add_left_cancel hEq)
    have hidx_ne : idx0 ≠ idxMsg := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp [idx0, idxMsg] at hv
      omega
    have hsub : ({idx0, idxMsg} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n => dnaEncode hl a i ≠ dnaEncode hl a' i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact hne_zero
      · exact hne_msg
    rw [hammingDist, ← Finset.card_pair hidx_ne]
    exact Finset.card_le_card hsub

/-- `generatedDNACode hl` satisfies the minimum Hamming distance constraint with `d = 2`. -/
theorem generatedDNACode_satisfiesHammingConstraint {l n : ℕ} (hl : l + 1 ≤ n) :
    SatisfiesHammingConstraint (generatedDNACode hl : Set (DNACodeword n)) 2 := by
  rw [satisfiesHammingConstraint_iff]
  intro y hy y' hy' hne
  rw [Finset.mem_coe] at hy hy'
  exact hammingDist_ge_two_of_mem_generatedDNACode hl hy hy' hne

/-- For any `1 ≤ l` and `l + 1 ≤ n`, the minimum Hamming distance `Set.hammingMinDist` of
`generatedDNACode hl` is at least `2` (Section 3.1). -/
theorem two_le_generatedDNACode_hammingMinDist {l n : ℕ} (hl1 : 1 ≤ l) (hl : l + 1 ≤ n) :
    2 ≤ Set.hammingMinDist (generatedDNACode hl : Set (DNACodeword n)) := by
  have hnt : (generatedDNACode hl : Set (DNACodeword n)).Nontrivial := by
    refine ⟨dnaEncode hl 0, Finset.mem_coe.mpr ((mem_generatedDNACode hl).mpr ⟨0, rfl⟩),
      dnaEncode hl (fun _ => 1),
      Finset.mem_coe.mpr ((mem_generatedDNACode hl).mpr ⟨fun _ => 1, rfl⟩), ?_⟩
    intro hEq
    have ha := dnaEncode_injective hl hEq
    have h0 := congrFun ha ⟨0, hl1⟩
    simp at h0
  rw [Set.le_hammingMinDist_iff hnt]
  intro y hy y' hy' hne
  rw [Finset.mem_coe] at hy hy'
  exact hammingDist_ge_two_of_mem_generatedDNACode hl hy hy' hne

/-- Distinct codewords in `repairedGeneratedDNACode hl` also have Hamming distance at least `2`. -/
theorem hammingDist_ge_two_of_mem_repairedGeneratedDNACode {l n : ℕ} (hl : l + 1 ≤ n)
    {y y' : DNACodeword n} (hy : y ∈ repairedGeneratedDNACode hl)
    (hy' : y' ∈ repairedGeneratedDNACode hl) (hne : y ≠ y') : 2 ≤ hammingDist y y' := by
  rw [mem_repairedGeneratedDNACode] at hy hy'
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hy'
  have ha : a ≠ a' := fun h => hne (congrArg (repairedDNAEncode hl) h)
  have hsum : ∃ j : Fin l, a j ≠ a' j := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨j, hj⟩ := hsum
  let idxMsg : Fin n := ⟨n - l + j.1, by have := j.2; omega⟩
  have hne_msg : repairedDNAEncode hl a idxMsg ≠ repairedDNAEncode hl a' idxMsg := by
    intro hEq
    have hbit := congrArg nucleotideToBit hEq
    simp only [repairedDNAEncode_apply, nucleotideToBit_bitsToNucleotide] at hbit
    rw [repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idxMsg]; omega),
      repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idxMsg]; omega),
      kernelMap_msg_add hl a j, kernelMap_msg_add hl a' j] at hbit
    exact hj hbit
  by_cases hsum_eq : ∑ t : Fin l, a t = ∑ t : Fin l, a' t
  · have hother : ∃ j₂ : Fin l, j₂ ≠ j ∧ a j₂ ≠ a' j₂ := by
      by_contra hnone
      push Not at hnone
      have hs₁ : ∑ t : Fin l, a t = a j + ∑ t ∈ Finset.univ.erase j, a' t := by
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        exact hnone t (Finset.mem_erase.mp ht).1
      have hs₂ : ∑ t : Fin l, a' t = a' j + ∑ t ∈ Finset.univ.erase j, a' t :=
        (Finset.add_sum_erase Finset.univ a' (Finset.mem_univ j)).symm
      rw [hs₁, hs₂] at hsum_eq
      exact hj (add_right_cancel hsum_eq)
    obtain ⟨j₂, hj₂ne, hj₂⟩ := hother
    let idxMsg₂ : Fin n := ⟨n - l + j₂.1, by have := j₂.2; omega⟩
    have hne_msg₂ : repairedDNAEncode hl a idxMsg₂ ≠ repairedDNAEncode hl a' idxMsg₂ := by
      intro hEq
      have hbit := congrArg nucleotideToBit hEq
      simp only [repairedDNAEncode_apply, nucleotideToBit_bitsToNucleotide] at hbit
      rw [repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idxMsg₂]; omega),
        repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idxMsg₂]; omega),
        kernelMap_msg_add hl a j₂, kernelMap_msg_add hl a' j₂] at hbit
      exact hj₂ hbit
    have hidx_ne : idxMsg ≠ idxMsg₂ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp [idxMsg, idxMsg₂] at hv
      exact hj₂ne (Fin.ext (by omega))
    have hsub : ({idxMsg, idxMsg₂} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n =>
          repairedDNAEncode hl a i ≠ repairedDNAEncode hl a' i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact hne_msg
      · exact hne_msg₂
    rw [hammingDist, ← Finset.card_pair hidx_ne]
    exact Finset.card_le_card hsub
  · let idx0 : Fin n := ⟨0, by omega⟩
    have hne_zero : repairedDNAEncode hl a idx0 ≠ repairedDNAEncode hl a' idx0 := by
      simp only [repairedDNAEncode_apply, ne_eq, bitsToNucleotide_inj, not_and]
      intro _
      rw [repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idx0]; omega),
        repairedOuterConcatMap_apply_lt n _ _ (by dsimp [idx0]; omega)]
      have hlast : (⟨n + idx0.1, by dsimp [idx0]; omega⟩ : Fin (n + 1)) =
          ⟨n, Nat.lt_succ_self n⟩ := Fin.ext rfl
      rw [hlast, kernelMap_last, kernelMap_last]
      intro hEq
      exact hsum_eq (add_left_cancel hEq)
    have hidx_ne : idx0 ≠ idxMsg := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp [idx0, idxMsg] at hv
      omega
    have hsub : ({idx0, idxMsg} : Finset (Fin n)) ⊆
        Finset.univ.filter fun i : Fin n =>
          repairedDNAEncode hl a i ≠ repairedDNAEncode hl a' i := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact hne_zero
      · exact hne_msg
    rw [hammingDist, ← Finset.card_pair hidx_ne]
    exact Finset.card_le_card hsub

/-- `repairedGeneratedDNACode hl` satisfies the minimum Hamming distance constraint with
`d = 2`. -/
theorem repairedGeneratedDNACode_satisfiesHammingConstraint {l n : ℕ} (hl : l + 1 ≤ n) :
    SatisfiesHammingConstraint (repairedGeneratedDNACode hl : Set (DNACodeword n)) 2 := by
  rw [satisfiesHammingConstraint_iff]
  intro y hy y' hy' hne
  rw [Finset.mem_coe] at hy hy'
  exact hammingDist_ge_two_of_mem_repairedGeneratedDNACode hl hy hy' hne

/-- For any `1 ≤ l` and `l + 1 ≤ n`, the minimum Hamming distance `Set.hammingMinDist` of
`repairedGeneratedDNACode hl` is at least `2` (Section 3.1). -/
theorem two_le_repairedGeneratedDNACode_hammingMinDist {l n : ℕ} (hl1 : 1 ≤ l) (hl : l + 1 ≤ n) :
    2 ≤ Set.hammingMinDist (repairedGeneratedDNACode hl : Set (DNACodeword n)) := by
  have hnt : (repairedGeneratedDNACode hl : Set (DNACodeword n)).Nontrivial := by
    refine ⟨repairedDNAEncode hl 0,
      Finset.mem_coe.mpr ((mem_repairedGeneratedDNACode hl).mpr ⟨0, rfl⟩),
      repairedDNAEncode hl (fun _ => 1),
      Finset.mem_coe.mpr ((mem_repairedGeneratedDNACode hl).mpr ⟨fun _ => 1, rfl⟩), ?_⟩
    intro hEq
    have ha := repairedDNAEncode_injective hl hEq
    have h0 := congrFun ha ⟨0, hl1⟩
    simp at h0
  rw [Set.le_hammingMinDist_iff hnt]
  intro y hy y' hy' hne
  rw [Finset.mem_coe] at hy hy'
  exact hammingDist_ge_two_of_mem_repairedGeneratedDNACode hl hy hy' hne

end Papers.arxiv_2304_04470
