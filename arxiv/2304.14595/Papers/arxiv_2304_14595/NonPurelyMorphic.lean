module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Abram, Yining Hu, Shuo Li,
   "Block-counting sequences are not purely morphic", arXiv:2304.14595 (v1),
   https://arxiv.org/abs/2304.14595v1, DOI: https://doi.org/10.1016/j.aam.2024.102673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14595.Algebraicity
public import Papers.arxiv_2304_14595.PowerPrefixes
public import Papers.arxiv_2304_14595.SpecialCases

/-!
# Complete Morphic Classification and Full-Paper Synthesis for Block-Counting Sequences

This module assembles the multi-letter `(p + 1)`-power prefix obstruction (`PowerPrefixes`) and
the single-letter, zero-word, and `10`-word analyses (`SpecialCases`) into the complete morphic
classification of prime-base modular block-counting sequences `blockCountMod p w` ($a_{p;w}$),
corresponding to `\label{th1}` (`Introduction.tex`, lines 24–27; `morphic.tex`, lines 226–229) of
Antoine Abram, Yining Hu, and Shuo Li, *"Block-counting sequences are not purely morphic"*
(`arXiv:2304.14595v1`), together with concrete intended-domain synthesis theorems connecting all
four sections of the paper:

1. **Unified prime-base exclusions for `[0]` and `[1, 0]`**:
   - `not_isPurelyMorphic_blockCountMod_zero` and `not_isPurelyMorphic_blockCountMod_oneZero`,
     combining `p = 2` and odd primes `3 ≤ p`.
2. **Exact pure-morphicity characterization and main classification**:
   - `isPurelyMorphic_blockCountMod_iff` and `isKPurelyMorphic_blockCountMod_iff`: for every prime
     `p` and every finite word `w : List (Fin p)`, `blockCountMod p w` is purely morphic (and
     equivalently `p`-purely morphic) if and only if `w.length = 1 ∧ w ≠ [0]`.
   - `thm1_blockCountMod`: for every prime `p` and every finite word `w : List (Fin p)`,
     `blockCountMod p w` is `p`-uniformly morphic, purely morphic when `w.length = 1 ∧ w ≠ [0]`,
     and not purely morphic otherwise.
3. **Intended-domain synthesis across Sections 1–4**:
   - `thueMorse_blockCount_synthesis` (`p = 2, w = [1]`),
     `rudinShapiro_blockCount_synthesis` (`p = 2, w = [1, 1]`),
     `ternary_zero_blockCount_synthesis` (`p = 3, w = [0]`), and
     `ternary_oneZero_blockCount_synthesis` (`p = 3, w = [1, 0]`), witnessing window-algorithm
     prefix generation, exact morphic vs. pure-morphic status, and exact degree-`p` algebraicity
     over `RatFunc (ZMod p)` jointly on concrete sequences.

## Main declarations

- `Papers.arxiv_2304_14595.not_isPurelyMorphic_blockCountMod_zero`,
  `Papers.arxiv_2304_14595.not_isPurelyMorphic_blockCountMod_oneZero`.
- `Papers.arxiv_2304_14595.isPurelyMorphic_blockCountMod_iff`,
  `Papers.arxiv_2304_14595.isKPurelyMorphic_blockCountMod_iff`,
  `Papers.arxiv_2304_14595.thm1_blockCountMod`.
- `Papers.arxiv_2304_14595.thueMorse_blockCount_synthesis`,
  `Papers.arxiv_2304_14595.rudinShapiro_blockCount_synthesis`,
  `Papers.arxiv_2304_14595.ternary_zero_blockCount_synthesis`,
  `Papers.arxiv_2304_14595.ternary_oneZero_blockCount_synthesis`.

## Source correspondence

- `Introduction.tex` (`arXiv:2304.14595v1`, lines 24–27) and `morphic.tex`
  (`arXiv:2304.14595v1`, lines
  226–229): complete characterization of `p`-uniform morphicity and pure morphicity of
  $(a_{p;w}(n))_{n \in \mathbb{N}}$ for every prime $p$ and every finite word $w \in [\![p]\!]^*$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti
open scoped LaurentSeries Polynomial PowerSeries RatFunc

/-! ### 1. Unified Prime-Base Exclusions for `w = [0]` and `w = [1, 0]` -/

section UnifiedSpecialExclusions

/-- For every prime `p` (`p = 2` or `3 ≤ p`), the single-zero block-counting sequence
`blockCountMod p [0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_zero {p : ℕ} [Fact p.Prime] :
    ¬ IsPurelyMorphic (blockCountMod p [0]) := by
  rcases eq_or_lt_of_le (Fact.out : p.Prime).two_le with hp2 | hp3
  · subst hp2
    exact not_isPurelyMorphic_blockCountMod_two_zero
  · exact not_isPurelyMorphic_blockCountMod_prime_zero hp3

/-- For every prime `p` (`p = 2` or `3 ≤ p`), the `10`-block-counting sequence
`blockCountMod p [1, 0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_oneZero {p : ℕ} [Fact p.Prime] :
    ¬ IsPurelyMorphic (blockCountMod p [1, 0]) := by
  rcases eq_or_lt_of_le (Fact.out : p.Prime).two_le with hp2 | hp3
  · subst hp2
    exact not_isPurelyMorphic_blockCountMod_two_oneZero
  · exact not_isPurelyMorphic_blockCountMod_prime_oneZero hp3

end UnifiedSpecialExclusions

/-! ### 2. Complete Morphic Classification -/

section MainClassification

/-- **Pure-morphicity classification**: for every prime `p` and every finite word
`w : List (Fin p)`, the modular block-counting sequence `blockCountMod p w` is purely morphic if
and only if `w` has length `1` and `w ≠ [0]`. -/
theorem isPurelyMorphic_blockCountMod_iff {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsPurelyMorphic (blockCountMod p w) ↔ w.length = 1 ∧ w ≠ [0] := by
  constructor
  · intro hpure
    rcases w with _ | ⟨d, _ | ⟨d₂, rest⟩⟩
    · exact False.elim (not_isPurelyMorphic_blockCountMod_nil hpure)
    · rcases eq_or_ne d 0 with rfl | hd
      · exact False.elim (not_isPurelyMorphic_blockCountMod_zero hpure)
      · exact ⟨rfl, by simpa using hd⟩
    · by_cases hw10 : (d :: d₂ :: rest) = [1, 0]
      · rw [hw10] at hpure
        exact False.elim (not_isPurelyMorphic_blockCountMod_oneZero hpure)
      · exact False.elim ((thm1_weak (d :: d₂ :: rest)).2 (by simp) hw10 hpure)
  · rintro ⟨hlen1, hw_ne0⟩
    rcases w with _ | ⟨d, _ | _⟩
    · simp at hlen1
    · have hd : d ≠ 0 := by simpa using hw_ne0
      exact isPurelyMorphic_blockCountMod_prime_singleton hd
    · simp at hlen1

/-- **`p`-pure-morphicity classification**: for every prime `p` and every finite word
`w : List (Fin p)`, `blockCountMod p w` is `p`-purely morphic if and only if
`w.length = 1 ∧ w ≠ [0]`. -/
theorem isKPurelyMorphic_blockCountMod_iff {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsKPurelyMorphic p (blockCountMod p w) ↔ w.length = 1 ∧ w ≠ [0] := by
  refine ⟨fun hk ↦ (isPurelyMorphic_blockCountMod_iff w).mp hk.isPurelyMorphic, ?_⟩
  rintro ⟨hlen1, hw_ne0⟩
  rcases w with _ | ⟨d, _ | _⟩
  · simp at hlen1
  · have hd : d ≠ 0 := by simpa using hw_ne0
    exact isKPurelyMorphic_blockCountMod_singleton (Fact.out : p.Prime).two_le hd
  · simp at hlen1

/-- **Main classification of prime-base block-counting sequences**: for every prime `p` and every
finite word `w : List (Fin p)`, the modular block-counting sequence `blockCountMod p w` is
`p`-uniformly morphic; moreover, if `w.length = 1` and `w ≠ [0]` then `blockCountMod p w` is
purely morphic, and otherwise `blockCountMod p w` is not purely morphic. -/
theorem thm1_blockCountMod {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsKUniformlyMorphic p (blockCountMod p w) ∧
      (w.length = 1 ∧ w ≠ [0] → IsPurelyMorphic (blockCountMod p w)) ∧
      (¬ (w.length = 1 ∧ w ≠ [0]) → ¬ IsPurelyMorphic (blockCountMod p w)) :=
  ⟨isKUniformlyMorphic_blockCountMod w,
    (isPurelyMorphic_blockCountMod_iff w).mpr,
    mt (isPurelyMorphic_blockCountMod_iff w).mp⟩

end MainClassification

/-! ### 3. Joint Intended-Domain Synthesis Witnesses Across Sections 1–4 -/

section SynthesisWitnesses

/-- Joint verification on the binary `1`-counting (Thue–Morse) sequence `blockCountMod 2 [1]`:
agrees with `thueMorse`, is generated by `thueMorseWordIter` and `nonZeroWindowIter`, is `2`-purely
morphic (hence purely morphic and `2`-uniformly morphic), and its generating formal power series
has exact algebraic degree `2` over `RatFunc (ZMod 2)`. -/
theorem thueMorse_blockCount_synthesis :
    (∀ n, blockCountMod 2 [1] n = if thueMorse n then 1 else 0) ∧
      (∀ i, IsSequencePrefix (thueMorseWordIter i) (blockCountMod 2 [1])) ∧
      (∀ k, IsSequencePrefix (nonZeroWindowIter 2 [1] k) (blockCountMod 2 [1])) ∧
      IsKPurelyMorphic 2 (blockCountMod 2 [1]) ∧
      IsPurelyMorphic (blockCountMod 2 [1]) ∧
      (minpoly (RatFunc (ZMod 2))
        (blockCountPowerSeries 2 [1] : LaurentSeries (ZMod 2))).natDegree = 2 :=
  ⟨blockCountMod_two_one_eq_thueMorse,
    isSequencePrefix_thueMorseWordIter,
    isSequencePrefix_nonZeroWindowIter (by decide) (x := 1) (by decide) (by simp) rfl,
    isKPurelyMorphic_blockCountMod_singleton (by decide) (by decide),
    isPurelyMorphic_blockCountMod_singleton (by decide) (by decide),
    natDegree_minpoly_blockCountPowerSeries [1]⟩

/-- Joint verification on the binary `11`-counting (Rudin–Shapiro) sequence
`blockCountMod 2 [1, 1]`: agrees with `rudinShapiro`, is generated by `nonZeroWindowIter`, is
`2`-uniformly morphic yet not purely morphic, and its generating formal power series has exact
algebraic degree `2` over `RatFunc (ZMod 2)`. -/
theorem rudinShapiro_blockCount_synthesis :
    (∀ n, blockCountMod 2 [1, 1] n = if rudinShapiro n then 1 else 0) ∧
      (∀ k, IsSequencePrefix (nonZeroWindowIter 2 [1, 1] k) (blockCountMod 2 [1, 1])) ∧
      IsKUniformlyMorphic 2 (blockCountMod 2 [1, 1]) ∧
      ¬ IsPurelyMorphic (blockCountMod 2 [1, 1]) ∧
      (minpoly (RatFunc (ZMod 2))
        (blockCountPowerSeries 2 [1, 1] : LaurentSeries (ZMod 2))).natDegree = 2 :=
  ⟨blockCountMod_two_oneOne_eq_rudinShapiro,
    isSequencePrefix_nonZeroWindowIter (by decide) (x := 1) (by decide) (by simp) rfl,
    isKUniformlyMorphic_blockCountMod [1, 1],
    (thm1_blockCountMod (p := 2) [1, 1]).2.2 (by simp),
    natDegree_minpoly_blockCountPowerSeries [1, 1]⟩

/-- Joint verification on the ternary `0`-counting sequence `blockCountMod 3 [0]`: generated by
the repaired zero-word concatenation prefixes `zeroWindowConcatPrefix 3 [0]`, `3`-uniformly
morphic yet not purely morphic, and algebraic of exact degree `3` over `RatFunc (ZMod 3)`. -/
theorem ternary_zero_blockCount_synthesis :
    (∀ K, IsSequencePrefix (zeroWindowConcatPrefix 3 [0] K) (blockCountMod 3 [0])) ∧
      IsKUniformlyMorphic 3 (blockCountMod 3 [0]) ∧
      ¬ IsPurelyMorphic (blockCountMod 3 [0]) ∧
      (minpoly (RatFunc (ZMod 3))
        (blockCountPowerSeries 3 [0] : LaurentSeries (ZMod 3))).natDegree = 3 :=
  ⟨isSequencePrefix_zeroWindowConcatPrefix (by decide) (by simp) rfl,
    isKUniformlyMorphic_blockCountMod [0],
    not_isPurelyMorphic_blockCountMod_zero,
    natDegree_minpoly_blockCountPowerSeries [0]⟩

/-- Joint verification on the ternary `10`-counting sequence `blockCountMod 3 [1, 0]`: generated
by `nonZeroWindowIter 3 [1, 0]`, `3`-uniformly morphic yet not purely morphic, and algebraic of
exact degree `3` over `RatFunc (ZMod 3)`. -/
theorem ternary_oneZero_blockCount_synthesis :
    (∀ k, IsSequencePrefix (nonZeroWindowIter 3 [1, 0] k) (blockCountMod 3 [1, 0])) ∧
      IsKUniformlyMorphic 3 (blockCountMod 3 [1, 0]) ∧
      ¬ IsPurelyMorphic (blockCountMod 3 [1, 0]) ∧
      (minpoly (RatFunc (ZMod 3))
        (blockCountPowerSeries 3 [1, 0] : LaurentSeries (ZMod 3))).natDegree = 3 :=
  ⟨isSequencePrefix_nonZeroWindowIter (by decide) (x := 1) (by decide) (by simp) rfl,
    isKUniformlyMorphic_blockCountMod [1, 0],
    not_isPurelyMorphic_blockCountMod_oneZero,
    natDegree_minpoly_blockCountPowerSeries [1, 0]⟩

end SynthesisWitnesses

end Papers.arxiv_2304_14595
