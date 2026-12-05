module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Pirnes, "Minimal relations for the
   balanced algebra", arXiv:2305.00102v1, https://arxiv.org/abs/2305.00102v1. Original paper
   copyright (c) 2023 Erika Pirnes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_00102.PrimeElevation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Range
import Mathlib.Order.Interval.Finset.Basic

/-!
# Reduced Words and Normal-Form Uniqueness

This module formalizes alphabetical ordering on words, minimal representatives of equivalence
classes, reduced words, the reduction lemma, the normal form of reduced words, the elevation
multiset formula for nonempty reduced words, and uniqueness of the reduced representative in each
balanced equivalence class under standard Lean axioms.

## Main declarations

* `instLinearOrderBalancedLetter`, `instLinearOrderBalancedWord`: alphabetical linear order on
  `BalancedLetter` (`L < R`) and `BalancedWord`.
* `minWordEquivRep`, `wordEquiv_minWordEquivRep`, `minWordEquivRep_le_of_wordEquiv`,
  `existsUnique_minWord_in_wordEquivClass`: minimal alphabetical representative of a word
  equivalence class.
* `IsReduced`, `instDecidablePredIsReduced`: reduced words (containing no subword `U * D` with `U`
  an upper prime and `D` a lower prime).
* `wordEquiv_and_lt_of_lower_upper`, `isReduced_minWordEquivRep`: swapping adjacent `D * U` to
  `U * D` preserves equivalence and strictly decreases alphabetical order, so minimal words are
  reduced.
* `exists_common_elevation_of_le`: discrete intermediate-value property for pairs of elevations
  `e_i(W) ≥ e_j(W)` with `i < j`.
* `reducedNormalForm`, `isReduced_tfae`: equivalence between `IsReduced W`, absence of subwords
  `R * L ^ n * R` (`n ≥ 2`), and the normal form `L ^ a * ∏ i, ((RL) ^ k_i * R) * L ^ b` with
  `a + b = m`.
* `multisetMultiplicity`, `elevationMultiset_reducedNormalForm_of_pos`, `elevationMultiset_one`,
  `erratum_multisetvalues_counterexample`: elevation multiset formula for nonempty reduced words
  (`m ≥ 1`), the `m = 0` identity case `W = 1`, and a counterexample to the literal `m = 0`
  statement.
* `eq_of_wordEquiv_of_isReduced`, `existsUnique_isReduced_in_wordEquivClass`,
  `eq_minWordEquivRep_of_isReduced`: uniqueness of the reduced word in each balanced equivalence
  class and coincidence with `minWordEquivRep`.

## Source correspondence

Formalizes the first half of Section 6 ("Choosing representatives") of Erika Pirnes, "Minimal
relations for the balanced algebra" (`arXiv:2305.00102v1`), including `reductionlemma`,
`minimal-red`, `technical`, `reduced-equiv`, `multisetvalues` (repaired for `m ≥ 1` alongside
`m = 0`), and `unique-red`. The terminating reduction algorithm, minimal-word instantiation of
Section 5's `minimalGenSet`, and concrete Section 6 figures are formalized in
`Papers.arxiv_2305_00102.ReductionAlgorithm`.

## Formalization Notes

* In `multisetvalues` (Section 6), the stated multiset identity
  `E(W) = {0, -1, ..., -a} ∪ {0, 1, ..., b} ∪ {(i - a)^{μ_i}}_{i=0}^m` fails when `m = 0`
  (`a = 0`, `b = 0`, `W = 1`): `elevationMultiset 1 = {0}` has cardinality `1` (multiplicity `1`
  at `0`), whereas `{0} + {0} + ...` has multiplicity at least `2` at `0`, and the piecewise
  definition of `μ_i` collides at `i = 0 = m` while indexing `k_1` and `k_m` out of range.
  Formalized via `elevationMultiset_reducedNormalForm_of_pos` for `m ≥ 1`, `elevationMultiset_one`
  for `W = 1`, and `erratum_multisetvalues_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00102

/-! ### Alphabetical order and minimal representatives -/

/-- Alphabetical linear order on `BalancedLetter` with `L < R`. -/
instance instLinearOrderBalancedLetter : LinearOrder BalancedLetter :=
  LinearOrder.lift' (fun | BalancedLetter.L => (0 : ℕ) | BalancedLetter.R => 1) fun a b h ↦ by
    cases a <;> cases b <;> simp_all

/-- In alphabetical order, `L < R`. -/
@[simp] theorem balancedLetter_L_lt_R : BalancedLetter.L < BalancedLetter.R := by decide

/-- Alphabetical linear order on `BalancedWord` lifted along `FreeMonoid.toList`. -/
instance instLinearOrderBalancedWord : LinearOrder BalancedWord :=
  LinearOrder.lift' FreeMonoid.toList fun _ _ h ↦ FreeMonoid.ext h

/-- Strict alphabetical order on `BalancedWord` coincides with `List.Lex (· < ·)`. -/
theorem lt_iff_list_lex (X Y : BalancedWord) :
    X < Y ↔ List.Lex (· < ·) X.toList Y.toList := List.lt_iff_lex_lt X.toList Y.toList

/-- The single-letter word `L` precedes `R` alphabetically. -/
@[simp] theorem wordL_lt_wordR : wordL < wordR := by decide

/-- Left multiplication preserves strict alphabetical order. -/
theorem mul_lt_mul_left_of_lt (Z : BalancedWord) {X Y : BalancedWord} (h : X < Y) :
    Z * X < Z * Y := by
  rw [lt_iff_list_lex, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
  exact List.Lex.append_left (· < ·) ((lt_iff_list_lex X Y).mp h) Z.toList

/-- Any word starting with `L` precedes any word starting with `R`. -/
theorem wordL_mul_lt_wordR_mul (X Y : BalancedWord) : wordL * X < wordR * Y := by
  rw [lt_iff_list_lex]; exact List.Lex.rel balancedLetter_L_lt_R

/-- Example: `LLRR < RRLL` in alphabetical order. -/
theorem example_lt_LLRR_RRLL :
    wordL * wordL * wordR * wordR < wordR * wordR * wordL * wordL := by decide

/-- Example: `LL < LLR` in alphabetical order. -/
theorem example_lt_LL_LLR : wordL * wordL < wordL * wordL * wordR := by decide

/-- Example: `LLL < LR` in alphabetical order. -/
theorem example_lt_LLL_LR : wordL * wordL * wordL < wordL * wordR := by decide

private lemma wordWeight_eq_of_relatedBySwap {X Y : BalancedWord} (h : RelatedBySwap X Y) :
    wordWeight X = wordWeight Y := by
  obtain ⟨F, G, _, _, _, _, W₁, W₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    simp only [wordWeight_mul] <;> omega

private lemma wordWeight_eq_of_swapSeq {X Y : BalancedWord} (h : SwapSeq X Y) :
    wordWeight X = wordWeight Y := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (wordWeight_eq_of_relatedBySwap hbc)

/-- Equivalent words have equal weight, so balancedness is invariant under `WordEquiv`. -/
theorem isBalanced_of_wordEquiv {X Y : BalancedWord} (h : WordEquiv X Y)
    (hX : IsBalanced X) : IsBalanced Y := by
  rw [isBalanced_iff_wordWeight_eq_zero] at hX ⊢
  rw [← wordWeight_eq_of_swapSeq ((wordEquiv_iff_swapSeq X Y).mp h), hX]

private lemma relatedBySwap_flipWord {X Y : BalancedWord} (h : RelatedBySwap X Y) :
    RelatedBySwap (flipWord X) (flipWord Y) := by
  obtain ⟨F, G, hF1, hG1, hFb, hGb, W₁, W₂, hFG⟩ := h
  refine ⟨flipWord F, flipWord G, fun h1 ↦ hF1 (by simpa using congrArg flipWord h1),
    fun h1 ↦ hG1 (by simpa using congrArg flipWord h1), (isBalanced_flipWord F).mpr hFb,
    (isBalanced_flipWord G).mpr hGb, flipWord W₁, flipWord W₂, ?_⟩
  rcases hFG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mul_assoc]

/-- The letter-flip involution `flipWord` preserves `WordEquiv`. -/
theorem wordEquiv_flipWord {X Y : BalancedWord} (h : WordEquiv X Y) :
    WordEquiv (flipWord X) (flipWord Y) :=
  (wordEquiv_iff_swapSeq _ _).mpr
    (Relation.ReflTransGen.lift flipWord (fun _ _ ↦ relatedBySwap_flipWord) _ _
      ((wordEquiv_iff_swapSeq X Y).mp h))

private lemma count_zero_elevationSeq_eq (W : BalancedWord) {m : ℕ} (hm : wordLen W = m + 2)
    (hbal : IsBalanced W) :
    Multiset.count 0 (elevationMultiset W) =
      2 + ((List.range (m + 1)).map (fun t ↦ elevation W (t + 1))).count 0 := by
  rw [elevationMultiset_def, Multiset.coe_count, elevationSeq_def, hm,
    List.range_succ, List.range_succ_eq_map]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.count_cons, List.count_append, List.count_nil, beq_iff_eq]
  rw [elevation_zero W, ← hm, elevation_eq_zero_of_isBalanced hbal]
  have hite : (if (0 : ℤ) = 0 then (1 : ℕ) else 0) = 1 := rfl
  rw [hite]; change (List.map (fun t ↦ elevation W (t + 1)) (List.range (m + 1))).count 0 + 1 + 1 =
    2 + (List.map (fun t ↦ elevation W (t + 1)) (List.range (m + 1))).count 0; omega

/-- Every word equivalent to an upper prime is an upper prime. -/
theorem isUpperPrime_of_wordEquiv {X Y : BalancedWord} (hU : IsUpperPrime X)
    (h : WordEquiv X Y) : IsUpperPrime Y := by
  have hY_bal := isBalanced_of_wordEquiv h hU.1.2.1
  have hlen : 2 ≤ wordLen Y := (wordLen_eq_of_wordEquiv h).symm ▸ two_le_wordLen_of_isPrime hU.1
  have hmult := (elevationMultiset_eq_of_wordEquiv h).symm
  have hnonneg : ∀ k : ℕ, k ≤ wordLen Y → 0 ≤ elevation Y k := fun k hk ↦ by
    have hmem : elevation Y k ∈ elevationMultiset Y :=
      Multiset.mem_coe.mpr (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    rw [hmult, elevationMultiset_def, Multiset.mem_coe, elevationSeq_def] at hmem
    obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hmem
    have ht_le : t ≤ wordLen X := Nat.lt_succ_iff.mp (List.mem_range.mp ht); rw [← hteq]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp
    · rcases lt_or_eq_of_le ht_le with ht_lt | rfl
      · exact le_of_lt (hU.2 t ht_pos ht_lt)
      · rw [elevation_eq_zero_of_isBalanced hU.1.2.1]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, wordLen Y = m + 2 := ⟨wordLen Y - 2, by omega⟩
  have hmX : wordLen X = m + 2 := by have := wordLen_eq_of_wordEquiv h; omega
  have hcountX : ((List.range (m + 1)).map (fun t ↦ elevation X (t + 1))).count 0 = 0 := by
    rw [List.count_eq_zero]; rintro hmem; obtain ⟨t, ht, ht0⟩ := List.mem_map.mp hmem
    have hpos := hU.2 (t + 1) (by omega) (by rw [hmX]; have := List.mem_range.mp ht; omega); omega
  have hcountY : ((List.range (m + 1)).map (fun t ↦ elevation Y (t + 1))).count 0 = 0 := by
    have h1 := count_zero_elevationSeq_eq X hmX hU.1.2.1
    have h2 := count_zero_elevationSeq_eq Y hm hY_bal; rw [hmult, h1, hcountX] at h2; omega
  have hpos : ∀ k : ℕ, 1 ≤ k → k < wordLen Y → 0 < elevation Y k := fun k hk1 hk2 ↦
    lt_of_le_of_ne (hnonneg k (le_of_lt hk2)) (Ne.symm fun hk0 ↦ List.count_eq_zero.mp hcountY
      (List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega),
        (congrArg (elevation Y) (by omega : k - 1 + 1 = k)).trans hk0⟩))
  exact ⟨(isPrime_iff_elevation_ne_zero hY_bal hlen).mpr fun k hk1 hk2 ↦ ne_of_gt (hpos k hk1 hk2),
    hpos⟩

/-- Every word equivalent to a lower prime is a lower prime. -/
theorem isLowerPrime_of_wordEquiv {X Y : BalancedWord} (hL : IsLowerPrime X)
    (h : WordEquiv X Y) : IsLowerPrime Y := by
  rw [isLowerPrime_iff_isUpperPrime_flipWord] at hL ⊢
  exact isUpperPrime_of_wordEquiv hL (wordEquiv_flipWord h)

/-- The minimal word in the equivalence class of `X` with respect to alphabetical order. -/
noncomputable def minWordEquivRep (X : BalancedWord) : BalancedWord :=
  (finite_wordEquivClass X).toFinset.min'
    ⟨X, (finite_wordEquivClass X).mem_toFinset.mpr (wordEquiv_refl X)⟩

/-- Unfolding lemma for `minWordEquivRep`. -/
theorem minWordEquivRep_def (X : BalancedWord) :
    minWordEquivRep X =
      (finite_wordEquivClass X).toFinset.min'
        ⟨X, (finite_wordEquivClass X).mem_toFinset.mpr (wordEquiv_refl X)⟩ := rfl

/-- Every word is equivalent to the minimal representative of its equivalence class. -/
theorem wordEquiv_minWordEquivRep (X : BalancedWord) : WordEquiv X (minWordEquivRep X) :=
  (finite_wordEquivClass X).mem_toFinset.mp (Finset.min'_mem _ _)

/-- `minWordEquivRep X` is alphabetically `≤` every word equivalent to `X`. -/
theorem minWordEquivRep_le_of_wordEquiv {X Y : BalancedWord} (h : WordEquiv X Y) :
    minWordEquivRep X ≤ Y := Finset.min'_le _ Y ((finite_wordEquivClass X).mem_toFinset.mpr h)

/-- Equivalent words have equal minimal representatives. -/
theorem minWordEquivRep_eq_of_wordEquiv {X Y : BalancedWord} (h : WordEquiv X Y) :
    minWordEquivRep X = minWordEquivRep Y :=
  le_antisymm
    (minWordEquivRep_le_of_wordEquiv (wordEquiv_trans h (wordEquiv_minWordEquivRep Y)))
    (minWordEquivRep_le_of_wordEquiv
      (wordEquiv_trans (wordEquiv_symm h) (wordEquiv_minWordEquivRep X)))

/-- Every equivalence class contains a unique alphabetically minimal word. -/
theorem existsUnique_minWord_in_wordEquivClass (X : BalancedWord) :
    ∃! M : BalancedWord, WordEquiv X M ∧ ∀ Y : BalancedWord, WordEquiv X Y → M ≤ Y :=
  ⟨minWordEquivRep X, ⟨wordEquiv_minWordEquivRep X, fun _ hY ↦ minWordEquivRep_le_of_wordEquiv hY⟩,
    fun _ ⟨hXM, hmin⟩ ↦ le_antisymm (hmin _ (wordEquiv_minWordEquivRep X))
      (minWordEquivRep_le_of_wordEquiv hXM)⟩

/-- The minimal representative of an upper prime is an upper prime. -/
theorem isUpperPrime_minWordEquivRep {X : BalancedWord} (hU : IsUpperPrime X) :
    IsUpperPrime (minWordEquivRep X) := isUpperPrime_of_wordEquiv hU (wordEquiv_minWordEquivRep X)

/-- The minimal representative of a lower prime is a lower prime. -/
theorem isLowerPrime_minWordEquivRep {X : BalancedWord} (hL : IsLowerPrime X) :
    IsLowerPrime (minWordEquivRep X) := isLowerPrime_of_wordEquiv hL (wordEquiv_minWordEquivRep X)

/-! ### Reduced words and the reduction lemma -/

/-- The contiguous subword of `W` from index `i` (inclusive) to `j` (exclusive). -/
def subwordSlice (W : BalancedWord) (i j : ℕ) : BalancedWord :=
  FreeMonoid.ofList ((W.toList.drop i).take (j - i))

/-- Length of `subwordSlice W i j` for `i ≤ j ≤ wordLen W`. -/
theorem wordLen_subwordSlice {W : BalancedWord} {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ wordLen W) : wordLen (subwordSlice W i j) = j - i := by
  simp only [subwordSlice, wordLen_def, List.length_take, List.length_drop]
  rw [← wordLen_def]; omega

/-- Concatenating `take i`, `subwordSlice W i j`, and `drop j` reconstructs `W`. -/
theorem mul_subwordSlice_mul {W : BalancedWord} {i j : ℕ} (hij : i ≤ j) :
    FreeMonoid.ofList (W.toList.take i) * subwordSlice W i j *
      FreeMonoid.ofList (W.toList.drop j) = W := by
  apply FreeMonoid.ext; simp only [subwordSlice, FreeMonoid.toList_mul]
  rw [List.append_assoc, ← show (W.toList.drop i).drop (j - i) = W.toList.drop j by
    rw [List.drop_drop, Nat.add_sub_of_le hij], List.take_append_drop, List.take_append_drop]

/-- Adjacent `subwordSlice` intervals concatenate into a single `subwordSlice`. -/
theorem subwordSlice_mul_subwordSlice {W : BalancedWord} {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    subwordSlice W i j * subwordSlice W j k = subwordSlice W i k := by
  apply FreeMonoid.ext; simp only [subwordSlice, FreeMonoid.toList_mul]
  rw [show k - i = (j - i) + (k - j) by omega, List.take_add,
    show (W.toList.drop i).drop (j - i) = W.toList.drop j by
      rw [List.drop_drop, Nat.add_sub_of_le hij]]

/-- Recovering a middle factor `X` of `W = W₁ * X * W₂` via `subwordSlice`. -/
theorem subwordSlice_eq_of_mul {W₁ X W₂ W : BalancedWord} (hW : W = W₁ * X * W₂) :
    subwordSlice W (wordLen W₁) (wordLen W₁ + wordLen X) = X := by
  apply FreeMonoid.ext
  have hlist : W.toList = W₁.toList ++ (X.toList ++ W₂.toList) := by
    simp [hW, FreeMonoid.toList_mul, List.append_assoc]
  simp only [subwordSlice, hlist, wordLen_def]
  rw [List.drop_left' rfl, Nat.add_sub_cancel_left, List.take_left' rfl]

private lemma elevation_subwordSlice {W : BalancedWord} {i j t : ℕ} (hij : i ≤ j)
    (hj : j ≤ wordLen W) (ht : t ≤ j - i) :
    elevation (subwordSlice W i j) t = elevation W (i + t) - elevation W i := by
  let A := FreeMonoid.ofList (W.toList.take i)
  let B := subwordSlice W i j; let C := FreeMonoid.ofList (W.toList.drop j)
  have hW : W = A * B * C := (mul_subwordSlice_mul hij).symm
  have hlenA : wordLen A = i := by
    simp only [A, wordLen_def, List.length_take]; rw [← wordLen_def]; omega
  have hit_le : i + t ≤ wordLen (A * B) := by
    rw [wordLen_mul, hlenA, wordLen_subwordSlice hij hj]; omega
  have hwA : wordWeight A = elevation W i := by rw [wordWeight_def, elevation_def]
  have h1 : elevation W (i + t) = elevation (A * B) (i + t) := by
    rw [hW]; exact elevation_mul_left (A * B) C hit_le
  have h2 : elevation (A * B) (i + t) = elevation W i + elevation B t := by
    rw [← hlenA, elevation_mul_right A B t, hwA, hlenA]
  change elevation B t = elevation W (i + t) - elevation W i; omega

/-- A word is reduced if it contains no subword of the form `U * D` where `U` is an upper prime
and `D` is a lower prime. -/
def IsReduced (W : BalancedWord) : Prop :=
  ¬ ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧ IsSubword (U * D) W

/-- Unfolding lemma for `IsReduced`. -/
theorem isReduced_def (W : BalancedWord) :
    IsReduced W ↔
      ¬ ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧ IsSubword (U * D) W :=
  Iff.rfl

/-- Decidability of `IsReduced`. -/
instance instDecidablePredIsReduced : DecidablePred IsReduced :=
  fun W ↦
    let hiff :
        (¬ ∃ k < wordLen W + 1, ∃ j < k, ∃ i < j,
          IsUpperPrime (subwordSlice W i j) ∧ IsLowerPrime (subwordSlice W j k)) ↔
          IsReduced W := by
      rw [isReduced_def, not_iff_not]; constructor
      · rintro ⟨k, _, j, hj, i, hi, hU, hD⟩
        refine ⟨subwordSlice W i j, subwordSlice W j k, hU, hD,
          FreeMonoid.ofList (W.toList.take i), FreeMonoid.ofList (W.toList.drop k), ?_⟩
        rw [mul_assoc, subwordSlice_mul_subwordSlice (le_of_lt hi) (le_of_lt hj),
          ← mul_assoc, mul_subwordSlice_mul (by omega)]
      · rintro ⟨U, D, hU, hD, W₁, W₂, hW⟩
        have hU_len := two_le_wordLen_of_isPrime hU.1
        have hD_len := two_le_wordLen_of_isPrime hD.1
        let i := wordLen W₁; let j := i + wordLen U; let k := j + wordLen D
        have hk_le : k ≤ wordLen W := by rw [hW]; simp only [wordLen_mul, i, j, k]; omega
        have hU_eq : subwordSlice W i j = U :=
          subwordSlice_eq_of_mul (show W = W₁ * U * (D * W₂) by rw [hW]; simp only [mul_assoc])
        have hD_eq : subwordSlice W j k = D := by
          have hlen12 : wordLen (W₁ * U) = j := wordLen_mul W₁ U
          simpa [j, k, ← hlen12] using
            subwordSlice_eq_of_mul (show W = (W₁ * U) * D * W₂ by rw [hW]; simp only [mul_assoc])
        exact ⟨k, by omega, j, by omega, i, by omega, hU_eq ▸ hU, hD_eq ▸ hD⟩
    @decidable_of_iff _ _ hiff inferInstance

/-- Every upper prime starts with `R`. -/
theorem exists_eq_wordR_mul_of_isUpperPrime {U : BalancedWord} (hU : IsUpperPrime U) :
    ∃ U' : BalancedWord, U = wordR * U' := by
  obtain ⟨L, _, hUeq⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  exact ⟨L.prod * wordL, by simpa [mul_assoc] using hUeq⟩

/-- Every lower prime starts with `L`. -/
theorem exists_eq_wordL_mul_of_isLowerPrime {D : BalancedWord} (hD : IsLowerPrime D) :
    ∃ D' : BalancedWord, D = wordL * D' := by
  obtain ⟨L, _, hDeq⟩ := exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime hD
  exact ⟨L.prod * wordR, by simpa [mul_assoc] using hDeq⟩

/-- Swapping an adjacent lower prime `D` and upper prime `U` in `W₁ * D * U * W₂` to
`W₁ * U * D * W₂` preserves word equivalence and strictly increases alphabetical order. -/
theorem wordEquiv_and_lt_of_lower_upper {U D : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D) (W₁ W₂ : BalancedWord) :
    WordEquiv (W₁ * D * U * W₂) (W₁ * U * D * W₂) ∧ W₁ * D * U * W₂ < W₁ * U * D * W₂ := by
  refine ⟨?_, ?_⟩
  · rw [wordEquiv_iff_swapSeq]
    exact swapSeq_single ⟨D, U, hD.1.1, hU.1.1, hD.1.2.1, hU.1.2.1, ⟨W₁, W₂, Or.inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨U', rfl⟩ := exists_eq_wordR_mul_of_isUpperPrime hU
    obtain ⟨D', rfl⟩ := exists_eq_wordL_mul_of_isLowerPrime hD
    have h1 : W₁ * (wordL * D') * (wordR * U') * W₂ =
        W₁ * (wordL * (D' * wordR * U' * W₂)) := by simp only [mul_assoc]
    have h2 : W₁ * (wordR * U') * (wordL * D') * W₂ =
        W₁ * (wordR * (U' * wordL * D' * W₂)) := by simp only [mul_assoc]
    rw [h1, h2]; exact mul_lt_mul_left_of_lt W₁ (wordL_mul_lt_wordR_mul _ _)

/-- The minimal alphabetical representative of every equivalence class is reduced. -/
theorem isReduced_minWordEquivRep (X : BalancedWord) : IsReduced (minWordEquivRep X) := by
  by_contra hnot; rw [isReduced_def] at hnot; push Not at hnot
  obtain ⟨U, D, hU, hD, W₁, W₂, hmin⟩ := hnot
  have hred := wordEquiv_and_lt_of_lower_upper hU hD W₁ W₂
  have hmin' : minWordEquivRep X = W₁ * U * D * W₂ := by simpa [mul_assoc] using hmin
  rw [← hmin'] at hred
  exact not_lt_of_ge (minWordEquivRep_le_of_wordEquiv
    (wordEquiv_trans (wordEquiv_minWordEquivRep X) (wordEquiv_symm hred.1))) hred.2

/-! ### Common elevation lemma and normal form of reduced words -/

/-- Discrete intermediate value property for `elevation` crossing any integer `e` upward. -/
theorem exists_elevation_eq_of_le_of_ge {W : BalancedWord} {a b : ℕ} {e : ℤ}
    (hab : a ≤ b) (hb : b ≤ wordLen W) (ha : elevation W a ≤ e) (hbe : e ≤ elevation W b) :
    ∃ c : ℕ, a ≤ c ∧ c ≤ b ∧ elevation W c = e := by
  induction b generalizing a with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact ⟨0, le_rfl, le_rfl, le_antisymm ha hbe⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm ha hbe⟩
    · rcases le_or_gt e (elevation W b) with hb_ge | hb_lt
      · obtain ⟨c, hac, hcb, hce⟩ := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb) ha hb_ge
        exact ⟨c, hac, Nat.le_succ_of_le hcb, hce⟩
      · have hsucc := elevation_succ (Nat.lt_of_succ_le hb)
        have hlw : letterWeight W.toList[b] ≤ 1 := by cases W.toList[b] <;> decide
        exact ⟨b + 1, hab, le_rfl, le_antisymm (by omega) hbe⟩

/-- Discrete intermediate value property for `elevation` crossing any integer `e` downward. -/
theorem exists_elevation_eq_of_ge_of_le {W : BalancedWord} {a b : ℕ} {e : ℤ}
    (hab : a ≤ b) (hb : b ≤ wordLen W) (ha : e ≤ elevation W a) (hbe : elevation W b ≤ e) :
    ∃ c : ℕ, a ≤ c ∧ c ≤ b ∧ elevation W c = e := by
  induction b generalizing a with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact ⟨0, le_rfl, le_rfl, le_antisymm hbe ha⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hbe ha⟩
    · rcases le_or_gt (elevation W b) e with hb_le | hb_gt
      · obtain ⟨c, hac, hcb, hce⟩ := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb) ha hb_le
        exact ⟨c, hac, Nat.le_succ_of_le hcb, hce⟩
      · have hsucc := elevation_succ (Nat.lt_of_succ_le hb)
        have hlw : -1 ≤ letterWeight W.toList[b] := by cases W.toList[b] <;> decide
        exact ⟨b + 1, hab, le_rfl, le_antisymm hbe (by omega)⟩

/-- If `W` is balanced and `e_i(W) ≥ e_j(W)` for `i < j`, then there exist `e ∈ [e_j(W), e_i(W)]`,
`i' ∈ [0, i]`, and `j' ∈ [j, l(W)]` with `e_{i'}(W) = e_{j'}(W) = e`. -/
theorem exists_common_elevation_of_le {W : BalancedWord} (hW : IsBalanced W)
    {i j : ℕ} (hij : i < j) (hj : j ≤ wordLen W) (hle : elevation W j ≤ elevation W i) :
    ∃ e : ℤ, ∃ i' j' : ℕ,
      elevation W j ≤ e ∧ e ≤ elevation W i ∧
      i' ≤ i ∧ j ≤ j' ∧ j' ≤ wordLen W ∧
      elevation W i' = e ∧ elevation W j' = e := by
  rcases le_or_gt 0 (elevation W j) with hj_nonneg | hj_neg
  · obtain ⟨i', _, hi'i, hi'e⟩ :=
      exists_elevation_eq_of_le_of_ge (Nat.zero_le i) (by omega) (by simpa using hj_nonneg) hle
    exact ⟨elevation W j, i', j, le_rfl, hle, hi'i, le_rfl, hj, hi'e, rfl⟩
  · rcases lt_or_ge 0 (elevation W i) with hi_pos | hi_nonpos
    · exact ⟨0, 0, wordLen W, le_of_lt hj_neg, le_of_lt hi_pos,
        Nat.zero_le i, hj, le_rfl, elevation_zero W, elevation_eq_zero_of_isBalanced hW⟩
    · have hW0 : elevation W i ≤ elevation W (wordLen W) := by
        rw [elevation_eq_zero_of_isBalanced hW]; exact hi_nonpos
      obtain ⟨j', hjj', hj'W, hj'e⟩ := exists_elevation_eq_of_le_of_ge hj le_rfl hle hW0
      exact ⟨elevation W i, i, j', hle, le_rfl, le_rfl, hjj', hj'W, rfl, hj'e⟩

/-- The normal form `L ^ a * ∏ i, ((RL) ^ k_i * R) * L ^ b` of a reduced balanced word. -/
def reducedNormalForm (a b m : ℕ) (k : Fin m → ℕ) : BalancedWord :=
  wordL ^ a * (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod * wordL ^ b

/-- Unfolding lemma for `reducedNormalForm`. -/
theorem reducedNormalForm_def (a b m : ℕ) (k : Fin m → ℕ) :
    reducedNormalForm a b m k =
      wordL ^ a * (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod * wordL ^ b :=
  rfl

private lemma wordLen_pow (W : BalancedWord) (n : ℕ) : wordLen (W ^ n) = n * wordLen W := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, wordLen_mul, ih, Nat.succ_mul]

private lemma wordWeight_pow (W : BalancedWord) (n : ℕ) :
    wordWeight (W ^ n) = (n : ℤ) * wordWeight W := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, wordWeight_mul, ih]; push_cast; ring

@[simp] private lemma wordLen_wordL_pow (a : ℕ) : wordLen (wordL ^ a) = a := by
  rw [wordLen_pow, wordLen_wordL, mul_one]

@[simp] private lemma wordWeight_wordL_pow (a : ℕ) : wordWeight (wordL ^ a) = -(a : ℤ) := by
  rw [wordWeight_pow, wordWeight_wordL, mul_neg_one]

private lemma elevation_wordL_pow (a t : ℕ) (ht : t ≤ a) :
    elevation (wordL ^ a) t = -(t : ℤ) := by
  rw [show wordL ^ a = wordL ^ t * wordL ^ (a - t) by rw [← pow_add, Nat.add_sub_of_le ht],
    elevation_mul_left (wordL ^ t) (wordL ^ (a - t)) (wordLen_wordL_pow t).ge,
    elevation_eq_wordWeight_of_le (wordLen_wordL_pow t).le, wordWeight_wordL_pow]

private lemma wordWeight_normalMiddle (m : ℕ) (k : Fin m → ℕ) :
    wordWeight (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod = (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, wordWeight_mul, ih (fun i ↦ k i.succ)]
    simp only [wordWeight_mul, wordWeight_pow, wordWeight_wordR, wordWeight_wordL]; push_cast; ring

private lemma isReduced_imp_not_isSubword_pow {W : BalancedWord} (hW : IsBalanced W)
    (hred : IsReduced W) :
    ∀ n : ℕ, 2 ≤ n → ¬ IsSubword (wordR * wordL ^ n * wordR) W := by
  rintro n hn ⟨W₁, W₂, hWeq⟩
  let i := wordLen W₁; let j := i + n + 2
  have hlen_mid : wordLen (wordR * wordL ^ n * wordR) = n + 2 := by
    simp only [wordLen_mul, wordLen_wordR, wordLen_wordL_pow]; omega
  have hj_le : j ≤ wordLen W := by rw [hWeq]; simp only [wordLen_mul, hlen_mid, i, j]; omega
  have hi_elev : elevation W i = wordWeight W₁ := by
    rw [hWeq, mul_assoc]
    exact (elevation_mul_left W₁ _ le_rfl).trans (elevation_eq_wordWeight_of_le le_rfl)
  have hj_elev : elevation W j = wordWeight W₁ + (2 - (n : ℤ)) := by
    rw [hWeq, show j = wordLen (W₁ * (wordR * wordL ^ n * wordR)) by
        rw [wordLen_mul, hlen_mid]; omega,
      elevation_mul_left _ W₂ le_rfl, elevation_eq_wordWeight_of_le le_rfl]
    simp only [wordWeight_mul, wordWeight_wordR, wordWeight_wordL_pow]; ring
  obtain ⟨e, i', j', hje, hei, hi'i, hjj', hj'W, hi'e, hj'e⟩ :=
    exists_common_elevation_of_le hW (by omega : i < j) hj_le (by omega)
  let S₁ := (Finset.Icc 0 i).filter (fun t ↦ elevation W t = e)
  have hS₁ : S₁.Nonempty :=
    ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi'i⟩, hi'e⟩⟩
  let i₀ := S₁.max' hS₁
  have hi₀_le : i₀ ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)).1).2
  have hi₀_e : elevation W i₀ = e := (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)).2
  let S₂ := (Finset.Icc j (wordLen W)).filter (fun t ↦ elevation W t = e)
  have hS₂ : S₂.Nonempty := ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjj', hj'W⟩, hj'e⟩⟩
  let j₀ := S₂.min' hS₂
  have hj_le_j₀ : j ≤ j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂)).1).1
  have hj₀_le : j₀ ≤ wordLen W :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂)).1).2
  have hj₀_e : elevation W j₀ = e := (Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂)).2
  have hgt1 : ∀ t : ℕ, i₀ < t → t ≤ i → e < elevation W t := fun t ht1 ht2 ↦ by
    by_contra htle
    obtain ⟨c, _, hci, hce⟩ := exists_elevation_eq_of_le_of_ge ht2 (by omega) (not_lt.mp htle) hei
    exact absurd (Finset.le_max' S₁ c
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hci⟩, hce⟩)) (by omega)
  have hlt2 : ∀ t : ℕ, j ≤ t → t < j₀ → elevation W t < e := fun t ht1 ht2 ↦ by
    by_contra htge
    obtain ⟨c, hjc, _, hce⟩ := exists_elevation_eq_of_le_of_ge ht1 (by omega) hje (not_lt.mp htge)
    exact absurd (Finset.min'_le S₂ c
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjc, by omega⟩, hce⟩)) (by omega)
  have hmid_elev : ∀ s : ℕ, s ≤ n → elevation W (i + 1 + s) = elevation W i + 1 - (s : ℤ) := by
    intro s hs
    have hsplit : W = (W₁ * wordR) * (wordL ^ n * (wordR * W₂)) := by
      rw [hWeq]; simp only [mul_assoc]
    have h1 : elevation W (i + 1 + s) =
        wordWeight (W₁ * wordR) + elevation (wordL ^ n * (wordR * W₂)) s := by
      rw [hsplit, show i + 1 + s = wordLen (W₁ * wordR) + s by rw [wordLen_mul, wordLen_wordR],
        elevation_mul_right]
    have h2 : elevation (wordL ^ n * (wordR * W₂)) s = -(s : ℤ) := by
      rw [elevation_mul_left (wordL ^ n) (wordR * W₂) (by rw [wordLen_wordL_pow]; exact hs),
        elevation_wordL_pow n s hs]
    rw [h1, h2, wordWeight_mul, wordWeight_wordR, hi_elev]; ring
  let d := (elevation W i + 1 - e).toNat
  have hd_eq : (d : ℤ) = elevation W i + 1 - e := Int.toNat_of_nonneg (by omega)
  have hd_lt : d < n := by
    have h1 := hmid_elev n le_rfl
    have hsplit : W = (W₁ * wordR * wordL ^ n) * (wordR * W₂) := by rw [hWeq]; simp only [mul_assoc]
    have hlen1 : W₁.toList.length + (wordR.toList.length + (wordL ^ n).toList.length) =
        i + 1 + n := by
      simp only [← wordLen_def, wordLen_wordR, wordLen_wordL_pow, i]; omega
    have hlt_n : i + 1 + n < wordLen W := by omega
    have hstep := elevation_succ hlt_n
    have hlw : W.toList[i + 1 + n]'hlt_n = BalancedLetter.R := by
      have hlist : W.toList = (W₁.toList ++ wordR.toList ++ (wordL ^ n).toList) ++
          (BalancedLetter.R :: W₂.toList) := by
        simp [hsplit, FreeMonoid.toList_mul, wordR_def, List.append_assoc]
      have hlen1' : (W₁.toList ++ wordR.toList ++ (wordL ^ n).toList).length = i + 1 + n := by
        simp only [List.length_append, ← wordLen_def, wordLen_wordR, wordLen_wordL_pow, i]
      have hget : W.toList[i + 1 + n]'hlt_n = (BalancedLetter.R :: W₂.toList)[0] := by
        simp only [hlist]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hget]; rfl
    rw [hlw, letterWeight_R] at hstep
    rw [show i + 1 + n + 1 = j by omega] at hstep; omega
  let m := i + 1 + d
  have hm_elev : elevation W m = e := by rw [hmid_elev d (le_of_lt hd_lt), hd_eq]; ring
  have hm_gt : ∀ t : ℕ, i₀ < t → t < m → e < elevation W t := fun t ht1 ht2 ↦ by
    rcases le_or_gt t i with hti | hti
    · exact hgt1 t ht1 hti
    · rw [show t = i + 1 + (t - (i + 1)) by omega, hmid_elev (t - (i + 1)) (by omega)]; omega
  have hm_lt : ∀ t : ℕ, m < t → t < j₀ → elevation W t < e := fun t ht1 ht2 ↦ by
    rcases le_or_gt j t with hjt | hjt
    · exact hlt2 t hjt ht2
    · rw [show t = i + 1 + (t - (i + 1)) by omega, hmid_elev (t - (i + 1)) (by omega)]; omega
  let U := subwordSlice W i₀ m; let D := subwordSlice W m j₀
  have hU_len : 2 ≤ wordLen U := by rw [wordLen_subwordSlice (by omega) (by omega)]; omega
  have hD_len : 2 ≤ wordLen D := by rw [wordLen_subwordSlice (by omega) hj₀_le]; omega
  have hU_bal : IsBalanced U := by
    rw [isBalanced_iff_wordWeight_eq_zero, ← elevation_eq_wordWeight_of_le le_rfl,
      wordLen_subwordSlice (by omega) (by omega),
      elevation_subwordSlice (by omega) (by omega) le_rfl,
      Nat.add_sub_of_le (by omega), hm_elev, hi₀_e, sub_self]
  have hD_bal : IsBalanced D := by
    rw [isBalanced_iff_wordWeight_eq_zero, ← elevation_eq_wordWeight_of_le le_rfl,
      wordLen_subwordSlice (by omega) hj₀_le, elevation_subwordSlice (by omega) hj₀_le le_rfl,
      Nat.add_sub_of_le (by omega), hj₀_e, hm_elev, sub_self]
  have hU_pos : ∀ t : ℕ, 1 ≤ t → t < wordLen U → 0 < elevation U t := fun t ht1 ht2 ↦ by
    rw [wordLen_subwordSlice (by omega) (by omega)] at ht2
    rw [elevation_subwordSlice (by omega) (by omega) (le_of_lt ht2), hi₀_e]
    exact sub_pos.mpr (hm_gt (i₀ + t) (by omega) (by omega))
  have hD_neg : ∀ t : ℕ, 1 ≤ t → t < wordLen D → elevation D t < 0 := fun t ht1 ht2 ↦ by
    rw [wordLen_subwordSlice (by omega) hj₀_le] at ht2
    rw [elevation_subwordSlice (by omega) hj₀_le (le_of_lt ht2), hm_elev]
    exact sub_neg.mpr (hm_lt (m + t) (by omega) (by omega))
  refine hred ⟨U, D,
    ⟨(isPrime_iff_elevation_ne_zero hU_bal hU_len).mpr fun t h1 h2 ↦ ne_of_gt (hU_pos t h1 h2),
      hU_pos⟩,
    ⟨(isPrime_iff_elevation_ne_zero hD_bal hD_len).mpr fun t h1 h2 ↦ ne_of_lt (hD_neg t h1 h2),
      hD_neg⟩,
    FreeMonoid.ofList (W.toList.take i₀), FreeMonoid.ofList (W.toList.drop j₀), ?_⟩
  rw [mul_assoc, subwordSlice_mul_subwordSlice (by omega) (by omega),
    ← mul_assoc, mul_subwordSlice_mul (by omega)]

private lemma split_wordL_prefix_suffix (W : BalancedWord) :
    ∃ a b : ℕ, ∃ W' : BalancedWord, W = wordL ^ a * W' * wordL ^ b ∧
      (W' = 1 ∨ (∃ X : BalancedWord, W' = wordR * X) ∧ (∃ Y : BalancedWord, W' = Y * wordR)) := by
  obtain ⟨l⟩ := W
  induction l with
  | nil => exact ⟨0, 0, 1, by simp, Or.inl rfl⟩
  | cons c cs ih =>
    rcases ih with ⟨a, b, W', hW', hcase⟩
    cases c with
    | L =>
      have hcons : ({ toList := BalancedLetter.L :: cs } : BalancedWord) =
          wordL * ({ toList := cs } : BalancedWord) := rfl
      exact ⟨a + 1, b, W', by rw [hcons, hW', pow_succ']; simp only [mul_assoc], hcase⟩
    | R =>
      have hcons : ({ toList := BalancedLetter.R :: cs } : BalancedWord) =
          wordR * ({ toList := cs } : BalancedWord) := rfl
      rcases hcase with rfl | ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
      · refine ⟨0, a + b, wordR, ?_, Or.inr ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩⟩
        rw [hcons, hW', mul_one, ← pow_add]; simp only [pow_zero, one_mul]
      · refine ⟨0, b, wordR * wordL ^ a * W', ?_,
          Or.inr ⟨⟨wordL ^ a * W', by simp [mul_assoc]⟩, ⟨wordR * wordL ^ a * Y, ?_⟩⟩⟩
        · rw [hcons, hW']; simp only [pow_zero, one_mul, mul_assoc]
        · rw [hY]; simp only [mul_assoc]

private lemma eq_mul_wordR_of_mul_eq_mul_wordR {A B Y : BalancedWord}
    (hAB : Y * wordR = A * B) (hB : B ≠ 1) : ∃ Z : BalancedWord, B = Z * wordR := by
  obtain ⟨Z, rfl | rfl⟩ : ∃ Z : BalancedWord, B = Z * wordL ∨ B = Z * wordR := by
    obtain ⟨l⟩ := B
    induction l using List.reverseRecOn with
    | nil => exact absurd rfl hB
    | append_singleton xs a _ =>
      cases a with
      | L => exact ⟨FreeMonoid.ofList xs, Or.inl (FreeMonoid.ext (by simp [wordL_def]))⟩
      | R => exact ⟨FreeMonoid.ofList xs, Or.inr (FreeMonoid.ext (by simp [wordR_def]))⟩
  · exfalso
    have h1 : (A * (Z * wordL)).toList.getLast? = some BalancedLetter.L := by
      simp [wordL_def, FreeMonoid.toList_mul]
    have h2 : (Y * wordR).toList.getLast? = some BalancedLetter.R := by
      simp [wordR_def, FreeMonoid.toList_mul]
    rw [← hAB, h2] at h1; cases h1
  · exact ⟨Z, rfl⟩

private lemma not_eq_mul_wordR_of_wordL_pow {p : ℕ} (hp : 1 ≤ p) (Y : BalancedWord) :
    wordL ^ p ≠ Y * wordR := by
  intro heq; obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  have h1 : (wordL ^ (s + 1)).toList.getLast? = some BalancedLetter.L := by
    rw [pow_succ, FreeMonoid.toList_mul]; simp [wordL_def]
  have h2 : (Y * wordR).toList.getLast? = some BalancedLetter.R := by
    simp [wordR_def, FreeMonoid.toList_mul]
  rw [heq, h2] at h1; cases h1

private lemma exists_normalForm_middle_aux (n : ℕ) :
    ∀ W' : BalancedWord, wordLen W' ≤ n →
      (∃ X : BalancedWord, W' = wordR * X) →
      (∃ Y : BalancedWord, W' = Y * wordR) →
      (∀ k : ℕ, 2 ≤ k → ¬ IsSubword (wordR * wordL ^ k * wordR) W') →
      ∃ m : ℕ, 1 ≤ m ∧ ∃ f : Fin m → ℕ,
        W' = (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (f i) * wordR).prod := by
  induction n with
  | zero => intro W' hlen ⟨X, hX⟩ _ _; rw [hX, wordLen_mul, wordLen_wordR] at hlen; omega
  | succ n ih =>
    intro W' hlen ⟨X, hX⟩ ⟨Y, hY⟩ hno
    rcases eq_or_ne X 1 with rfl | hX1
    · exact ⟨1, le_rfl, fun _ ↦ 0, by simp [hX]⟩
    · have hX_end := eq_mul_wordR_of_mul_eq_mul_wordR (hY.symm.trans hX) hX1
      obtain ⟨c, X', hX'⟩ : ∃ c : BalancedLetter, ∃ X' : BalancedWord,
          X = FreeMonoid.of c * X' := by
        obtain ⟨l⟩ := X
        cases l with
        | nil => exact absurd rfl hX1
        | cons c cs => exact ⟨c, FreeMonoid.ofList cs, FreeMonoid.ext (by simp)⟩
      cases c with
      | R =>
        have hX_len : wordLen X ≤ n := by rw [hX, wordLen_mul, wordLen_wordR] at hlen; omega
        have hX_no : ∀ k : ℕ, 2 ≤ k → ¬ IsSubword (wordR * wordL ^ k * wordR) X := fun k hk hsub ↦
          hno k hk (isSubword_trans hsub ⟨wordR, 1, by simp [hX]⟩)
        obtain ⟨m, _, f, hf⟩ := ih X hX_len ⟨X', hX'⟩ hX_end hX_no
        refine ⟨m + 1, by omega, Fin.cases 0 f, ?_⟩
        rw [hX, hf, List.ofFn_succ, List.prod_cons]; simp
      | L =>
        have hX_L : X = wordL * X' := hX'
        have hX'1 : X' ≠ 1 := by
          rintro rfl; obtain ⟨Y', hY'⟩ := hX_end
          exact not_eq_mul_wordR_of_wordL_pow (p := 1) le_rfl Y' (by simpa [hX_L] using hY')
        have hX'_end := eq_mul_wordR_of_mul_eq_mul_wordR
          (by rw [← hY, hX, hX_L, ← mul_assoc]) hX'1
        have hX'_start : ∃ Z : BalancedWord, X' = wordR * Z := by
          obtain ⟨p, q, Z', hZ', hcase'⟩ := split_wordL_prefix_suffix X'
          rcases hcase' with rfl | ⟨⟨U, rfl⟩, _⟩
          · exfalso; obtain ⟨Y', hY'⟩ := hX'_end
            have hpq : 1 ≤ p + q := by
              by_contra h0
              have hp0 : p = 0 := by omega
              have hq0 : q = 0 := by omega
              subst hp0 hq0; exact hX'1 (by simp [hZ'])
            exact not_eq_mul_wordR_of_wordL_pow hpq Y' (by rw [← hY', hZ', mul_one, ← pow_add])
          · rcases eq_or_ne p 0 with rfl | hp
            · exact ⟨U * wordL ^ q, by simp [hZ', mul_assoc]⟩
            · exfalso; refine hno (p + 1) (by omega) ⟨1, U * wordL ^ q, ?_⟩
              rw [hX, hX_L, hZ', one_mul, mul_assoc wordR (wordL ^ (p + 1)) wordR, pow_succ']
              simp only [mul_assoc]
        have hX'_len : wordLen X' ≤ n := by
          rw [hX, hX_L, wordLen_mul, wordLen_mul, wordLen_wordR, wordLen_wordL] at hlen; omega
        have hX'_no : ∀ k : ℕ, 2 ≤ k → ¬ IsSubword (wordR * wordL ^ k * wordR) X' := fun k hk hsub ↦
          hno k hk (isSubword_trans hsub ⟨wordR * wordL, 1, by simp [hX, hX_L, mul_assoc]⟩)
        obtain ⟨m, hm, f, hf⟩ := ih X' hX'_len hX'_start hX'_end hX'_no
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        refine ⟨m' + 1, by omega, Function.update f 0 (f 0 + 1), ?_⟩
        rw [hX, hX_L, hf, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        have htail :
            (List.ofFn fun i : Fin m' ↦
              (wordR * wordL) ^ (Function.update f 0 (f 0 + 1) i.succ) * wordR) =
            (List.ofFn fun i : Fin m' ↦ (wordR * wordL) ^ (f i.succ) * wordR) := by
          congr 1
        rw [htail]; simp only [Function.update_self, pow_succ', mul_assoc]

private lemma not_isSubword_pow_imp_exists_normalForm {W : BalancedWord} (hW : IsBalanced W)
    (hno : ∀ n : ℕ, 2 ≤ n → ¬ IsSubword (wordR * wordL ^ n * wordR) W) :
    ∃ (a b m : ℕ) (k : Fin m → ℕ), a + b = m ∧ W = reducedNormalForm a b m k := by
  obtain ⟨a, b, W', hW', hcase⟩ := split_wordL_prefix_suffix W
  rcases hcase with rfl | ⟨hRstart, hRend⟩
  · have hw : wordWeight W = -((a + b : ℕ) : ℤ) := by
      rw [hW', mul_one, ← pow_add, wordWeight_wordL_pow]
    rw [isBalanced_iff_wordWeight_eq_zero] at hW
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0; exact ⟨0, 0, 0, Fin.elim0, rfl, by simp [reducedNormalForm, hW']⟩
  · have hW'_no : ∀ n : ℕ, 2 ≤ n → ¬ IsSubword (wordR * wordL ^ n * wordR) W' := fun n hn hsub ↦
      hno n hn (isSubword_trans hsub ⟨wordL ^ a, wordL ^ b, hW'⟩)
    obtain ⟨m, _, f, hf⟩ := exists_normalForm_middle_aux (wordLen W') W' le_rfl hRstart hRend hW'_no
    have hWeq : W = reducedNormalForm a b m f := by rw [hW', hf, reducedNormalForm_def]
    have hw : wordWeight W = (m : ℤ) - (a : ℤ) - (b : ℤ) := by
      rw [hWeq, reducedNormalForm_def, wordWeight_mul, wordWeight_mul,
        wordWeight_wordL_pow, wordWeight_wordL_pow, wordWeight_normalMiddle]; ring
    rw [isBalanced_iff_wordWeight_eq_zero] at hW; exact ⟨a, b, m, f, by omega, hWeq⟩

private def NoAdjL (l : List BalancedLetter) : Prop :=
  ∀ i : ℕ, l[i]? = some BalancedLetter.L → l[i + 1]? ≠ some BalancedLetter.L

private lemma noAdjL_append {l₁ l₂ : List BalancedLetter} (h₁ : NoAdjL l₁) (h₂ : NoAdjL l₂)
    (hseam : l₁.getLast? ≠ some BalancedLetter.L ∨ l₂.head? ≠ some BalancedLetter.L) :
    NoAdjL (l₁ ++ l₂) := by
  intro i hi
  rcases lt_trichotomy (i + 1) l₁.length with hlt | heq | hgt
  · rw [List.getElem?_append_left (by omega)] at hi
    rw [List.getElem?_append_left hlt]; exact h₁ i hi
  · rw [List.getElem?_append_left (by omega)] at hi
    rw [List.getElem?_append_right (by omega), heq, Nat.sub_self]
    have hlast : l₁.getLast? = l₁[i]? := by
      rw [List.getLast?_eq_getElem?, show l₁.length - 1 = i by omega]
    rcases hseam with hs | hs
    · exact absurd (hlast.trans hi) hs
    · simpa [List.head?_eq_getElem?] using hs
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_append_right (by omega),
      show i + 1 - l₁.length = (i - l₁.length) + 1 by omega]
    exact h₂ (i - l₁.length) hi

private lemma head?_append_of_ne_nil {α : Type*} (l₁ l₂ : List α) (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with | nil => exact absurd rfl h | cons _ _ => rfl

private lemma noAdjL_block (q : ℕ) :
    NoAdjL ((wordR * wordL) ^ q * wordR).toList ∧
    ((wordR * wordL) ^ q * wordR).toList.head? = some BalancedLetter.R ∧
    ((wordR * wordL) ^ q * wordR).toList.getLast? = some BalancedLetter.R := by
  induction q with
  | zero => refine ⟨?_, rfl, rfl⟩; intro i hi; rcases i with _ | i <;> simp [wordR_def] at hi ⊢
  | succ q ih =>
    rw [show (wordR * wordL) ^ (q + 1) * wordR =
      (wordR * wordL) * ((wordR * wordL) ^ q * wordR) by rw [pow_succ', mul_assoc],
      FreeMonoid.toList_mul]
    have hRL : NoAdjL (wordR * wordL).toList := by
      intro i hi; rcases i with _ | _ | i <;> simp [wordR_def, wordL_def] at hi ⊢
    refine ⟨noAdjL_append hRL ih.1 (Or.inr (by rw [ih.2.1]; decide)),
      head?_append_of_ne_nil _ _ (by simp [wordR_def]),
      (List.getLast?_append_of_ne_nil _ (by intro h; rw [h] at ih; cases ih.2.1)).trans ih.2.2⟩

private lemma noAdjL_middle (m : ℕ) (k : Fin m → ℕ) :
    NoAdjL (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod.toList := by
  induction m with
  | zero => intro i hi; simp at hi
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, FreeMonoid.toList_mul]
    have hb := noAdjL_block (k 0)
    exact noAdjL_append hb.1 (ih fun i ↦ k i.succ) (Or.inl (by rw [hb.2.2]; decide))

private lemma getElem?_wordL_pow {t idx : ℕ} (h : idx < t) :
    (wordL ^ t).toList[idx]? = some BalancedLetter.L := by
  rw [show wordL ^ t = wordL ^ idx * wordL * wordL ^ (t - idx - 1) by
      rw [← pow_succ, ← pow_add, show idx + 1 + (t - idx - 1) = t by omega],
    mul_assoc, FreeMonoid.toList_mul,
    List.getElem?_append_right (by rw [← wordLen_def, wordLen_wordL_pow]),
    ← wordLen_def, wordLen_wordL_pow, Nat.sub_self]; rfl

private lemma exists_normalForm_imp_isReduced {W : BalancedWord}
    (h : ∃ (a b m : ℕ) (k : Fin m → ℕ), a + b = m ∧ W = reducedNormalForm a b m k) :
    IsReduced W := by
  obtain ⟨a, b, m, k, _, rfl⟩ := h
  rintro ⟨U, D, hU, hD, W₁, W₂, hW⟩
  obtain ⟨L₁, _, rfl⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  obtain ⟨L₂, _, rfl⟩ := exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime hD
  let M := (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod
  change wordL ^ a * M * wordL ^ b = _ at hW
  have hW' : wordL ^ a * M * wordL ^ b =
      (W₁ * wordR * L₁.prod) * (wordL * wordL) * (L₂.prod * wordR * W₂) := by
    rw [hW]; simp only [mul_assoc]
  let p := wordLen (W₁ * wordR * L₁.prod)
  have hpL : (wordL ^ a * M * wordL ^ b).toList[p]? = some BalancedLetter.L := by
    rw [hW', mul_assoc, FreeMonoid.toList_mul,
      List.getElem?_append_right (by rw [← wordLen_def]), ← wordLen_def, Nat.sub_self]
    rfl
  have hp1L : (wordL ^ a * M * wordL ^ b).toList[p + 1]? = some BalancedLetter.L := by
    rw [hW', mul_assoc, FreeMonoid.toList_mul,
      List.getElem?_append_right (by rw [← wordLen_def]; omega), ← wordLen_def,
      show p + 1 - p = 1 by omega]; rfl
  have ha_lt : a < p := by
    have hlt_p : wordLen W₁ < p := by simp [p, wordLen_mul, wordLen_wordR]; omega
    by_contra hge
    have hR1 : (wordL ^ a * M * wordL ^ b).toList[wordLen W₁]? = some BalancedLetter.R := by
      have hsplit : wordL ^ a * M * wordL ^ b =
          W₁ * (wordR * (L₁.prod * (wordL * wordL) * L₂.prod * wordR * W₂)) := by
        rw [hW']; simp only [mul_assoc]
      rw [hsplit, FreeMonoid.toList_mul, List.getElem?_append_right (by rw [← wordLen_def]),
        ← wordLen_def, Nat.sub_self]; rfl
    rw [mul_assoc, FreeMonoid.toList_mul,
      List.getElem?_append_left (by rw [← wordLen_def, wordLen_wordL_pow]; omega),
      getElem?_wordL_pow (by omega)] at hR1
    cases hR1
  have hq_lt : p + 1 < a + wordLen M := by
    let q := p + 2 + wordLen L₂.prod
    by_contra hge
    have hR2 : (wordL ^ a * M * wordL ^ b).toList[q]? = some BalancedLetter.R := by
      have hsplit : wordL ^ a * M * wordL ^ b =
          (W₁ * wordR * L₁.prod * (wordL * wordL) * L₂.prod) * (wordR * W₂) := by
        rw [hW']; simp only [mul_assoc]
      have hlenq : (W₁ * wordR * L₁.prod * (wordL * wordL) * L₂.prod).toList.length = q := by
        rw [← wordLen_def]; simp only [q, p, wordLen_mul, wordLen_wordL]
      rw [hsplit, FreeMonoid.toList_mul, List.getElem?_append_right (by rw [hlenq]), hlenq,
        Nat.sub_self]; rfl
    have hlen_aM : (wordL ^ a * M).toList.length = a + wordLen M := by
      rw [← wordLen_def, wordLen_mul, wordLen_wordL_pow]
    have hlen_tot : wordLen (wordL ^ a * M * wordL ^ b) =
        wordLen ((W₁ * wordR * L₁.prod * (wordL * wordL) * L₂.prod) * (wordR * W₂)) := by
      rw [hW']; simp only [mul_assoc]
    simp only [wordLen_mul, wordLen_wordL_pow, wordLen_wordL, wordLen_wordR] at hlen_tot
    have hp_eq : p = wordLen W₁ + 1 + wordLen L₁.prod := by
      simp only [p, wordLen_mul, wordLen_wordR]
    have hq_sub : q - (a + wordLen M) < b := by omega
    rw [FreeMonoid.toList_mul, List.getElem?_append_right (by rw [hlen_aM]; omega), hlen_aM,
      getElem?_wordL_pow hq_sub] at hR2
    cases hR2
  have hM1 : M.toList[p - a]? = some BalancedLetter.L := by
    rw [mul_assoc, FreeMonoid.toList_mul,
      List.getElem?_append_right (by rw [← wordLen_def, wordLen_wordL_pow]; omega),
      ← wordLen_def, wordLen_wordL_pow, FreeMonoid.toList_mul,
      List.getElem?_append_left (by rw [← wordLen_def]; omega)] at hpL
    exact hpL
  have hM2 : M.toList[p - a + 1]? = some BalancedLetter.L := by
    rw [mul_assoc, FreeMonoid.toList_mul,
      List.getElem?_append_right (by rw [← wordLen_def, wordLen_wordL_pow]; omega),
      ← wordLen_def, wordLen_wordL_pow, FreeMonoid.toList_mul,
      List.getElem?_append_left (by rw [← wordLen_def]; omega),
      show p + 1 - a = p - a + 1 by omega] at hp1L
    exact hp1L
  exact noAdjL_middle m k (p - a) hM1 hM2

/-- For a balanced word `W`, the following are equivalent:
(i) `W` is reduced;
(ii) `W` contains no subword of the form `R * L ^ n * R` with `n ≥ 2`;
(iii) `W = L ^ a * ∏ i, ((RL) ^ k_i * R) * L ^ b` for some `a, b, m : ℕ` and `k : Fin m → ℕ`
with `a + b = m`. -/
theorem isReduced_tfae {W : BalancedWord} (hW : IsBalanced W) :
    List.TFAE
      [IsReduced W,
       ∀ n : ℕ, 2 ≤ n → ¬ IsSubword (wordR * wordL ^ n * wordR) W,
       ∃ (a b m : ℕ) (k : Fin m → ℕ), a + b = m ∧ W = reducedNormalForm a b m k] := by
  tfae_have 1 → 2 := isReduced_imp_not_isSubword_pow hW
  tfae_have 2 → 3 := not_isSubword_pow_imp_exists_normalForm hW
  tfae_have 3 → 1 := exists_normalForm_imp_isReduced
  tfae_finish

/-- A balanced word is reduced if and only if it contains no subword `R * L ^ n * R` (`n ≥ 2`). -/
theorem isReduced_iff_not_isSubword_pow {W : BalancedWord} (hW : IsBalanced W) :
    IsReduced W ↔ ∀ n : ℕ, 2 ≤ n → ¬ IsSubword (wordR * wordL ^ n * wordR) W :=
  (isReduced_tfae hW).out 1 2

/-- A balanced word is reduced if and only if it has a normal-form presentation. -/
theorem isReduced_iff_exists_reducedNormalForm {W : BalancedWord} (hW : IsBalanced W) :
    IsReduced W ↔ ∃ (a b m : ℕ) (k : Fin m → ℕ), a + b = m ∧ W = reducedNormalForm a b m k :=
  (isReduced_tfae hW).out 1 3

/-- `LRRL` is reduced with normal-form parameters `a = 1, b = 1, m = 2, k = (0, 0)`. -/
theorem example_reducedNormalForm_LRRL :
    IsReduced (wordL * wordR * wordR * wordL) ∧
      wordL * wordR * wordR * wordL = reducedNormalForm 1 1 2 ![0, 0] := by decide

/-- `RLRRLL` is reduced with normal-form parameters `a = 0, b = 2, m = 2, k = (1, 0)`. -/
theorem example_reducedNormalForm_RLRRLL :
    IsReduced (wordR * wordL * wordR * wordR * wordL * wordL) ∧
      wordR * wordL * wordR * wordR * wordL * wordL = reducedNormalForm 0 2 2 ![1, 0] := by decide

/-- `LLRLRRRLRRLL` is reduced with normal-form parameters `a = 2, b = 2, m = 4`, and
`k = (1, 0, 1, 0)`. -/
theorem example_reducedNormalForm_LLRLRRRLRRLL :
    IsReduced (wordL * wordL * wordR * wordL * wordR * wordR * wordR *
      wordL * wordR * wordR * wordL * wordL) ∧
      wordL * wordL * wordR * wordL * wordR * wordR * wordR *
        wordL * wordR * wordR * wordL * wordL = reducedNormalForm 2 2 4 ![1, 0, 1, 0] := by decide

/-- `LRRRLRLRLL` is reduced with normal-form parameters `a = 1, b = 2, m = 3, k = (0, 0, 2)`. -/
theorem example_reducedNormalForm_LRRRLRLRLL :
    IsReduced (wordL * wordR * wordR * wordR * wordL * wordR * wordL * wordR * wordL * wordL) ∧
      wordL * wordR * wordR * wordR * wordL * wordR * wordL * wordR * wordL * wordL =
        reducedNormalForm 1 2 3 ![0, 0, 2] := by decide

/-! ### Elevation multiset of reduced words and Erratum 2 -/

/-- Multiplicity `μ_i` of `i - a` in the middle contribution to the elevation multiset of a
nonempty reduced balanced word (`1 ≤ m`). -/
def multisetMultiplicity (m : ℕ) (hm : 1 ≤ m) (k : Fin m → ℕ) (i : Fin (m + 1)) : ℕ :=
  if h0 : i.1 = 0 then k ⟨0, hm⟩
  else if hm_eq : i.1 = m then k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  else k ⟨i.1 - 1, by omega⟩ + 1 + k ⟨i.1, by omega⟩

/-- Unfolding lemma for `multisetMultiplicity`. -/
theorem multisetMultiplicity_def (m : ℕ) (hm : 1 ≤ m) (k : Fin m → ℕ) (i : Fin (m + 1)) :
    multisetMultiplicity m hm k i =
      if h0 : i.1 = 0 then k ⟨0, hm⟩
      else if hm_eq : i.1 = m then k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      else k ⟨i.1 - 1, by omega⟩ + 1 + k ⟨i.1, by omega⟩ := rfl

@[simp] private lemma multisetMultiplicity_zero (m : ℕ) (hm : 1 ≤ m) (k : Fin m → ℕ) :
    multisetMultiplicity m hm k 0 = k ⟨0, hm⟩ := by simp [multisetMultiplicity]

@[simp] private lemma multisetMultiplicity_last (m : ℕ) (hm : 1 ≤ m) (k : Fin m → ℕ) :
    multisetMultiplicity m hm k (Fin.last m) = k ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  have hm0 : m ≠ 0 := by omega
  simp [multisetMultiplicity, hm0]

private lemma multisetMultiplicity_of_pos_of_lt {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ)
    {i : Fin (m + 1)} (hi0 : 0 < i.1) (him : i.1 < m) :
    multisetMultiplicity m hm k i = k ⟨i.1 - 1, by omega⟩ + 1 + k ⟨i.1, by omega⟩ := by
  have h1 : i.1 ≠ 0 := by omega
  have h2 : i.1 ≠ m := by omega
  simp [multisetMultiplicity, h1, h2]

private def normalMiddle (m : ℕ) (k : Fin m → ℕ) : BalancedWord :=
  (List.ofFn fun i : Fin m ↦ (wordR * wordL) ^ (k i) * wordR).prod

private lemma wordLen_normalMiddle_pos {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) :
    1 ≤ wordLen (normalMiddle m k) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [normalMiddle, List.ofFn_succ, List.prod_cons, wordLen_mul, wordLen_mul, wordLen_wordR]; omega

private def interiorElevationSeq (W : BalancedWord) : List ℤ :=
  ((List.range (wordLen W)).tail).map (elevation W)

@[simp] private lemma length_interiorElevationSeq (W : BalancedWord) :
    (interiorElevationSeq W).length = wordLen W - 1 := by simp [interiorElevationSeq]

private lemma getElem_interiorElevationSeq {W : BalancedWord} (hW : 1 ≤ wordLen W)
    {idx : ℕ} (hidx : idx < wordLen W - 1) :
    (interiorElevationSeq W)[idx]'(by rw [length_interiorElevationSeq]; exact hidx) =
      elevation W (idx + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, wordLen W = n + 1 := ⟨wordLen W - 1, by omega⟩
  simp only [interiorElevationSeq, hn, List.range_succ_eq_map, List.tail_cons,
    List.getElem_map, List.getElem_range]

private lemma multiset_range_sub_eq (b : ℕ) :
    ((List.range (b + 1)).map (fun s : ℕ ↦ (b : ℤ) - (s : ℤ)) : Multiset ℤ) =
      ((List.range (b + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) := by
  have hrev : (List.range (b + 1)).map (fun s : ℕ ↦ (b : ℤ) - (s : ℤ)) =
      ((List.range (b + 1)).map (fun t : ℕ ↦ (t : ℤ))).reverse := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range, Nat.add_sub_cancel]; omega
  rw [hrev, Multiset.coe_reverse]

private lemma elevationMultiset_reducedNormalForm_split {a b m : ℕ} (hm : 1 ≤ m)
    (hab : a + b = m) (k : Fin m → ℕ) :
    elevationMultiset (reducedNormalForm a b m k) =
      ((List.range (a + 1)).map (fun t : ℕ ↦ -(t : ℤ)) : Multiset ℤ) +
      ((List.range (b + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) +
      ((interiorElevationSeq (normalMiddle m k)).map (· - (a : ℤ)) : Multiset ℤ) := by
  let M := normalMiddle m k; let W := reducedNormalForm a b m k
  have hM_len : 1 ≤ wordLen M := wordLen_normalMiddle_pos hm k
  have hM_w : wordWeight M = (m : ℤ) := wordWeight_normalMiddle m k
  have hW_eq : W = wordL ^ a * M * wordL ^ b := rfl
  have hW_len : wordLen W = a + wordLen M + b := by
    simp [W, hW_eq, wordLen_mul, wordLen_wordL_pow]
  let L₁ := (List.range (a + 1)).map (fun t : ℕ ↦ -(t : ℤ))
  let L₂ := (interiorElevationSeq M).map (· - (a : ℤ))
  let L₃ := (List.range (b + 1)).map (fun s : ℕ ↦ (b : ℤ) - (s : ℤ))
  have hseq : elevationSeq W = L₁ ++ (L₂ ++ L₃) := by
    refine List.ext_getElem ?_ fun idx hidx1 _ ↦ ?_
    · simp only [elevationSeq_def, hW_len, List.length_append, List.length_map, List.length_range,
        length_interiorElevationSeq, L₁, L₂, L₃]; omega
    · simp only [elevationSeq_def, List.length_map, List.length_range, hW_len] at hidx1
      simp only [elevationSeq_def, List.getElem_map, List.getElem_range]
      rcases le_or_gt idx a with h1 | h1
      · rw [List.getElem_append_left (by simp [L₁]; omega)]
        simp only [L₁, List.getElem_map, List.getElem_range]
        rw [hW_eq, mul_assoc, elevation_mul_left (wordL ^ a) (M * wordL ^ b)
          (by rw [wordLen_wordL_pow]; exact h1), elevation_wordL_pow a idx h1]
      · rw [List.getElem_append_right (by simp [L₁]; omega)]
        have hlenL₁ : L₁.length = a + 1 := by simp [L₁]
        rcases lt_or_ge idx (a + wordLen M) with h2 | h2
        · rw [List.getElem_append_left (by simp [L₂, hlenL₁]; omega)]
          simp only [L₂, List.getElem_map]
          have hlenLa : wordLen (wordL ^ a) = a := wordLen_wordL_pow a
          rw [getElem_interiorElevationSeq hM_len (by rw [hlenL₁]; omega)]
          nth_rw 1 [show idx = a + (idx - L₁.length + 1) by omega]
          rw [hW_eq, elevation_mul_left (wordL ^ a * M) (wordL ^ b)
            (by rw [wordLen_mul, wordLen_wordL_pow]; omega)]
          nth_rw 2 [← hlenLa]
          rw [elevation_mul_right (wordL ^ a) M _, wordWeight_wordL_pow]; ring
        · rw [List.getElem_append_right (by simp [L₂, hlenL₁]; omega)]
          have hlenL₂ : L₂.length = wordLen M - 1 := by simp [L₂]
          simp only [L₃, show idx - L₁.length - L₂.length = idx - (a + wordLen M) by omega,
            List.getElem_map, List.getElem_range]
          have hlen_aM : wordLen (wordL ^ a * M) = a + wordLen M := by
            rw [wordLen_mul, wordLen_wordL_pow]
          rw [hW_eq, show idx = wordLen (wordL ^ a * M) + (idx - (a + wordLen M)) by omega,
            elevation_mul_right (wordL ^ a * M) (wordL ^ b) _, wordWeight_mul,
            wordWeight_wordL_pow, hM_w, elevation_wordL_pow b _ (by omega)]
          have hab_z : (a : ℤ) + (b : ℤ) = (m : ℤ) := by exact_mod_cast hab
          omega
  have hL₃ : (L₃ : Multiset ℤ) = ((List.range (b + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) :=
    multiset_range_sub_eq b
  rw [elevationMultiset_def, hseq, ← Multiset.coe_add, ← Multiset.coe_add, hL₃]
  dsimp only [L₁, L₂]; abel

private lemma interiorElevationSeq_mul {A B : BalancedWord}
    (hA : 1 ≤ wordLen A) (hB : 1 ≤ wordLen B) :
    interiorElevationSeq (A * B) =
      interiorElevationSeq A ++ [wordWeight A] ++
        (interiorElevationSeq B).map (wordWeight A + ·) := by
  have hAB : 1 ≤ wordLen (A * B) := by rw [wordLen_mul]; omega
  refine List.ext_getElem ?_ fun idx h1 _ ↦ ?_
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      length_interiorElevationSeq, wordLen_mul]; omega
  · rw [length_interiorElevationSeq, wordLen_mul] at h1
    rw [getElem_interiorElevationSeq hAB (by rw [wordLen_mul]; exact h1)]
    have hlenA : (interiorElevationSeq A).length = wordLen A - 1 := length_interiorElevationSeq A
    rcases lt_or_ge idx (wordLen A - 1) with hlt | hge
    · rw [List.getElem_append_left
          (by rw [List.length_append, hlenA, List.length_singleton]; omega),
        List.getElem_append_left (by rw [hlenA]; exact hlt),
        getElem_interiorElevationSeq hA hlt, elevation_mul_left A B (by omega)]
    · rcases eq_or_lt_of_le hge with heq | hgt
      · rw [List.getElem_append_left
            (by rw [List.length_append, hlenA, List.length_singleton]; omega),
          List.getElem_append_right (by rw [hlenA]; omega)]
        simp only [hlenA, heq, Nat.sub_self, List.getElem_singleton]
        rw [← heq, show wordLen A - 1 + 1 = wordLen A by omega,
          elevation_mul_left A B le_rfl, elevation_eq_wordWeight_of_le le_rfl]
      · rw [List.getElem_append_right
            (by rw [List.length_append, hlenA, List.length_singleton]; omega),
          List.getElem_map]
        have hlen1 : (interiorElevationSeq A ++ [wordWeight A]).length = wordLen A := by
          rw [List.length_append, hlenA, List.length_singleton]; omega
        rw [getElem_interiorElevationSeq hB (by omega),
          show idx + 1 = wordLen A + (idx - (interiorElevationSeq A ++ [wordWeight A]).length + 1)
            by omega, elevation_mul_right A B _]

private lemma multiset_interiorElevationSeq_block (q : ℕ) :
    (interiorElevationSeq ((wordR * wordL) ^ q * wordR) : Multiset ℤ) =
      Multiset.replicate q 0 + Multiset.replicate q 1 := by
  induction q with
  | zero => simp [interiorElevationSeq]
  | succ q ih =>
    rw [show (wordR * wordL) ^ (q + 1) * wordR =
      (wordR * wordL) * ((wordR * wordL) ^ q * wordR) by rw [pow_succ', mul_assoc],
      interiorElevationSeq_mul (by simp) (by simp [wordLen_mul])]
    have hint : interiorElevationSeq (wordR * wordL) = [1] := by decide
    have hw : wordWeight (wordR * wordL) = 0 := by decide
    rw [hint, hw]; simp only [zero_add, List.map_id']
    change (1 : ℤ) ::ₘ ((0 : ℤ) ::ₘ
        (interiorElevationSeq ((wordR * wordL) ^ q * wordR) : Multiset ℤ)) =
      Multiset.replicate (q + 1) 0 + Multiset.replicate (q + 1) 1
    rw [ih, Multiset.replicate_succ, Multiset.replicate_succ, Multiset.cons_add, Multiset.add_cons,
      Multiset.cons_swap]

private lemma multiset_interiorElevationSeq_normalMiddle {m : ℕ} (hm : 1 ≤ m) (k : Fin m → ℕ) :
    (interiorElevationSeq (normalMiddle m k) : Multiset ℤ) =
      ∑ i : Fin (m + 1), Multiset.replicate (multisetMultiplicity m hm k i) (i : ℤ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hM : normalMiddle 1 k = (wordR * wordL) ^ (k 0) * wordR := by simp [normalMiddle]
      rw [hM, multiset_interiorElevationSeq_block (k 0), Fin.sum_univ_two]
      simp [multisetMultiplicity]
    | succ m' =>
      let m := m' + 1; have hm_pos : 1 ≤ m := by omega
      let k' : Fin m → ℕ := fun i ↦ k i.castSucc
      have hM : normalMiddle (m + 1) k =
          normalMiddle m k' * ((wordR * wordL) ^ (k (Fin.last m)) * wordR) := by
        simp only [normalMiddle, List.ofFn_succ', List.concat_eq_append, List.prod_append,
          List.prod_singleton, k']
      have hwM : wordWeight (normalMiddle m k') = (m : ℤ) := wordWeight_normalMiddle m k'
      rw [hM, interiorElevationSeq_mul (wordLen_normalMiddle_pos hm_pos k') (by simp [wordLen_mul]),
        ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.map_coe]
      change (interiorElevationSeq (normalMiddle m k') : Multiset ℤ) +
          ({wordWeight (normalMiddle m k')} : Multiset ℤ) +
          (interiorElevationSeq ((wordR * wordL) ^ k (Fin.last m) * wordR) : Multiset ℤ).map
            (wordWeight (normalMiddle m k') + ·) = _
      rw [hwM, ih hm_pos k', multiset_interiorElevationSeq_block,
        Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate]
      conv_lhs => rw [Fin.sum_univ_castSucc (n := m)]
      conv_rhs => rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
      have hsum_eq :
          (∑ i : Fin m,
            Multiset.replicate (multisetMultiplicity m hm_pos k' i.castSucc) (i.castSucc : ℤ)) =
          (∑ i : Fin m,
            Multiset.replicate (multisetMultiplicity (m + 1) hm k i.castSucc.castSucc)
              ((i.castSucc.castSucc : Fin (m + 2)) : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · have hi0' : i = 0 := Fin.ext hi0
          rw [hi0', Fin.castSucc_zero, Fin.castSucc_zero,
            multisetMultiplicity_zero, multisetMultiplicity_zero]; simp [k']
        · have hi_lt_m : i.1 < m := i.2
          rw [multisetMultiplicity_of_pos_of_lt hm_pos k' hipos hi_lt_m,
            multisetMultiplicity_of_pos_of_lt hm k hipos (Nat.lt_succ_of_lt hi_lt_m)]
          dsimp only [k']
          simp only [Fin.val_castSucc]
          rfl
      have hlast1 : multisetMultiplicity (m + 1) hm k (Fin.last m).castSucc =
          multisetMultiplicity m hm_pos k' (Fin.last m) + 1 + k (Fin.last m) := by
        rw [multisetMultiplicity_of_pos_of_lt hm k (by simp [m]) (by simp [m]),
          multisetMultiplicity_last]
        dsimp only [k', Fin.castSucc_mk, Fin.val_last]
        rfl
      have hlast2 : multisetMultiplicity (m + 1) hm k (Fin.last (m + 1)) = k (Fin.last m) := by
        rw [multisetMultiplicity_last]; rfl
      rw [hsum_eq, hlast1, hlast2,
        Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_one]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one, add_zero]; abel

/-- Elevation multiset formula for a nonempty reduced balanced word (`1 ≤ m`). -/
theorem elevationMultiset_reducedNormalForm_of_pos
    {a b m : ℕ} (hm : 1 ≤ m) (hab : a + b = m) (k : Fin m → ℕ) :
    elevationMultiset (reducedNormalForm a b m k) =
      ((List.range (a + 1)).map (fun t : ℕ ↦ -(t : ℤ)) : Multiset ℤ) +
      ((List.range (b + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) +
      ∑ i : Fin (m + 1),
        Multiset.replicate (multisetMultiplicity m hm k i) ((i : ℤ) - a) := by
  have hmap :
      ((interiorElevationSeq (normalMiddle m k)).map (· - (a : ℤ)) : Multiset ℤ) =
        (interiorElevationSeq (normalMiddle m k) : Multiset ℤ).map (· - (a : ℤ)) :=
    (Multiset.map_coe _ _).symm
  rw [elevationMultiset_reducedNormalForm_split hm hab k, hmap,
    multiset_interiorElevationSeq_normalMiddle hm k]
  congr 1
  induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.map_add, Multiset.map_replicate, ih]

/-- The elevation multiset of the identity word `1` (`m = 0`) is `{0}`. -/
theorem elevationMultiset_one : elevationMultiset 1 = ({0} : Multiset ℤ) := by decide

/-- Concrete elevation multiset decomposition for `W = LL(RL)^3R(RL)^2R(RL)RRLL` with normal-form
parameters `a = 2, b = 2, m = 4, k = (3, 2, 1, 0)`. -/
theorem example_elevationMultiset_LLRL3RRL2RRLRRLL :
    let W := wordL * wordL * (wordR * wordL) ^ 3 * wordR * (wordR * wordL) ^ 2 * wordR *
      (wordR * wordL) * wordR * wordR * wordL * wordL
    W = reducedNormalForm 2 2 4 ![3, 2, 1, 0] ∧
      elevationMultiset W =
        ((List.range 3).map (fun t : ℕ ↦ -(t : ℤ)) : Multiset ℤ) +
        ((List.range 3).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) +
        ∑ i : Fin 5,
          Multiset.replicate (multisetMultiplicity 4 (by omega) ![3, 2, 1, 0] i)
            ((i : ℤ) - 2) := by
  intro W; have hW : W = reducedNormalForm 2 2 4 ![3, 2, 1, 0] := by decide
  refine ⟨hW, ?_⟩; rw [hW]
  exact @elevationMultiset_reducedNormalForm_of_pos 2 2 4 (by decide) rfl ![3, 2, 1, 0]

/-- Witness showing that the `1 ≤ m` hypothesis in `elevationMultiset_reducedNormalForm_of_pos` is
necessary: for `m = 0` (`a = 0`, `b = 0`, `W = 1`), `elevationMultiset 1 = {0}` has cardinality `1`
(multiplicity `1` at `0`), whereas adding `{0, ..., -a}` and `{0, ..., b}` gives at least two
copies of `0` for every multiset `T`. -/
theorem erratum_multisetvalues_counterexample :
    IsReduced (1 : BalancedWord) ∧
      IsBalanced (1 : BalancedWord) ∧
      (1 : BalancedWord) = reducedNormalForm 0 0 0 Fin.elim0 ∧
      ∀ T : Multiset ℤ,
        elevationMultiset (reducedNormalForm 0 0 0 Fin.elim0) ≠
          ((List.range (0 + 1)).map (fun t : ℕ ↦ -(t : ℤ)) : Multiset ℤ) +
          ((List.range (0 + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) + T := by
  have hnf : (1 : BalancedWord) = reducedNormalForm 0 0 0 Fin.elim0 := by simp [reducedNormalForm]
  refine ⟨by decide, isBalanced_one, hnf, fun T heq ↦ ?_⟩
  rw [← hnf, elevationMultiset_one] at heq
  have hcount := congrArg (Multiset.count (0 : ℤ)) heq
  have hc0 : Multiset.count (0 : ℤ) ({0} : Multiset ℤ) = 1 := by decide
  have hc1 : Multiset.count (0 : ℤ)
      ((List.range (0 + 1)).map (fun t : ℕ ↦ -(t : ℤ)) : Multiset ℤ) = 1 := by decide
  have hc2 : Multiset.count (0 : ℤ)
      ((List.range (0 + 1)).map (fun t : ℕ ↦ (t : ℤ)) : Multiset ℤ) = 1 := by decide
  rw [Multiset.count_add, Multiset.count_add, hc0, hc1, hc2] at hcount; omega

/-! ### Uniqueness of reduced words and the reduction algorithm -/

private lemma bounds_elevationMultiset_normalForm {a b m : ℕ} (hm : 1 ≤ m) (hab : a + b = m)
    (k : Fin m → ℕ) :
    (-(a : ℤ) ∈ elevationMultiset (reducedNormalForm a b m k) ∧
      ∀ z ∈ elevationMultiset (reducedNormalForm a b m k), -(a : ℤ) ≤ z) ∧
    ((b : ℤ) ∈ elevationMultiset (reducedNormalForm a b m k) ∧
      ∀ z ∈ elevationMultiset (reducedNormalForm a b m k), z ≤ (b : ℤ)) := by
  rw [elevationMultiset_reducedNormalForm_of_pos hm hab k]
  refine ⟨⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩))))),
    ?_⟩, ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
      (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩))))), ?_⟩⟩
  · intro z hz
    rcases Multiset.mem_add.mp hz with hz12 | hz3
    · rcases Multiset.mem_add.mp hz12 with hz1 | hz2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz1)
        have ht_le : t ≤ a := Nat.lt_succ_iff.mp (List.mem_range.mp ht); omega
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz2); omega
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hz3; rw [Multiset.eq_of_mem_replicate hi]; omega
  · intro z hz
    rcases Multiset.mem_add.mp hz with hz12 | hz3
    · rcases Multiset.mem_add.mp hz12 with hz1 | hz2
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz1); omega
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz2)
        have ht_le : t ≤ b := Nat.lt_succ_iff.mp (List.mem_range.mp ht); omega
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hz3
      rw [Multiset.eq_of_mem_replicate hi]; have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.2; omega

private lemma one_le_m_of_reducedNormalForm_ne_one {W : BalancedWord} {a b m : ℕ} {k : Fin m → ℕ}
    (hW1 : W ≠ 1) (hab : a + b = m) (hW : W = reducedNormalForm a b m k) : 1 ≤ m := by
  by_contra hm0
  have hm : m = 0 := by omega
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst hm ha hb; exact hW1 (by simp [hW, reducedNormalForm])

/-- Two equivalent reduced balanced words are equal. -/
theorem eq_of_wordEquiv_of_isReduced {X Y : BalancedWord} (hX_bal : IsBalanced X)
    (hX_red : IsReduced X) (hY_red : IsReduced Y) (hXY : WordEquiv X Y) : X = Y := by
  rcases eq_or_ne X 1 with rfl | hX1
  · exact (wordLen_eq_zero_iff.mp (by simpa using (wordLen_eq_of_wordEquiv hXY).symm)).symm
  · have hY1 : Y ≠ 1 := fun h1 ↦ hX1 (wordLen_eq_zero_iff.mp (by
      simpa [h1] using wordLen_eq_of_wordEquiv hXY))
    have hY_bal := isBalanced_of_wordEquiv hXY hX_bal
    obtain ⟨a₁, b₁, m₁, k₁, hab₁, hX_nf⟩ :=
      (isReduced_iff_exists_reducedNormalForm hX_bal).mp hX_red
    obtain ⟨a₂, b₂, m₂, k₂, hab₂, hY_nf⟩ :=
      (isReduced_iff_exists_reducedNormalForm hY_bal).mp hY_red
    have hm₁ := one_le_m_of_reducedNormalForm_ne_one hX1 hab₁ hX_nf
    have hm₂ := one_le_m_of_reducedNormalForm_ne_one hY1 hab₂ hY_nf
    have hmult : elevationMultiset (reducedNormalForm a₁ b₁ m₁ k₁) =
        elevationMultiset (reducedNormalForm a₂ b₂ m₂ k₂) := by
      rw [← hX_nf, ← hY_nf]; exact elevationMultiset_eq_of_wordEquiv hXY
    obtain ⟨⟨ha₁_mem, ha₁_min⟩, ⟨hb₁_mem, hb₁_max⟩⟩ :=
      bounds_elevationMultiset_normalForm hm₁ hab₁ k₁
    obtain ⟨⟨ha₂_mem, ha₂_min⟩, ⟨hb₂_mem, hb₂_max⟩⟩ :=
      bounds_elevationMultiset_normalForm hm₂ hab₂ k₂
    have ha_eq : a₁ = a₂ := by
      have h1 := ha₁_min (-(a₂ : ℤ)) (hmult ▸ ha₂_mem)
      have h2 := ha₂_min (-(a₁ : ℤ)) (hmult.symm ▸ ha₁_mem); omega
    have hb_eq : b₁ = b₂ := by
      have h1 := hb₁_max (b₂ : ℤ) (hmult ▸ hb₂_mem)
      have h2 := hb₂_max (b₁ : ℤ) (hmult.symm ▸ hb₁_mem); omega
    subst ha_eq hb_eq; obtain rfl : m₁ = m₂ := by omega
    rw [elevationMultiset_reducedNormalForm_of_pos hm₁ hab₁ k₁,
      elevationMultiset_reducedNormalForm_of_pos hm₁ hab₁ k₂] at hmult
    have hsum := add_left_cancel hmult
    have hmult_eq : ∀ j : Fin (m₁ + 1),
        multisetMultiplicity m₁ hm₁ k₁ j = multisetMultiplicity m₁ hm₁ k₂ j := by
      intro j; have hcount := congrArg (Multiset.count ((j : ℤ) - a₁)) hsum
      simp only [Multiset.count_sum', Multiset.count_replicate] at hcount
      have hsingle : ∀ k : Fin m₁ → ℕ,
          (∑ i : Fin (m₁ + 1),
            if (i : ℤ) - a₁ = (j : ℤ) - a₁ then multisetMultiplicity m₁ hm₁ k i else 0) =
          multisetMultiplicity m₁ hm₁ k j := fun k ↦ by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [show (i : ℤ) - a₁ ≠ (j : ℤ) - a₁ from fun h ↦ hij (Fin.ext (by omega))]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rwa [hsingle k₁, hsingle k₂] at hcount
    have hk_eq : k₁ = k₂ := by
      ext ⟨t, ht⟩
      induction t with
      | zero => simpa using hmult_eq ⟨0, by omega⟩
      | succ t ih =>
        have hprev : k₁ ⟨t, by omega⟩ = k₂ ⟨t, by omega⟩ := ih (by omega)
        have hj := hmult_eq ⟨t + 1, by omega⟩
        rw [multisetMultiplicity_of_pos_of_lt hm₁ k₁ (by simp) ht,
          multisetMultiplicity_of_pos_of_lt hm₁ k₂ (by simp) ht] at hj
        change k₁ ⟨t, _⟩ + 1 + k₁ ⟨t + 1, ht⟩ = k₂ ⟨t, _⟩ + 1 + k₂ ⟨t + 1, ht⟩ at hj; omega
    rw [hX_nf, hY_nf, hk_eq]

/-- Every balanced word equivalence class contains a unique reduced word. -/
theorem existsUnique_isReduced_in_wordEquivClass {X : BalancedWord} (hX : IsBalanced X) :
    ∃! R : BalancedWord, WordEquiv X R ∧ IsReduced R :=
  ⟨minWordEquivRep X, ⟨wordEquiv_minWordEquivRep X, isReduced_minWordEquivRep X⟩,
    fun _ ⟨hXR, hR⟩ ↦ eq_of_wordEquiv_of_isReduced (isBalanced_of_wordEquiv hXR hX) hR
      (isReduced_minWordEquivRep X)
      (wordEquiv_trans (wordEquiv_symm hXR) (wordEquiv_minWordEquivRep X))⟩

/-- Every reduced word equivalent to a balanced word `X` equals `minWordEquivRep X`. -/
theorem eq_minWordEquivRep_of_isReduced {X R : BalancedWord} (hX : IsBalanced X)
    (hXR : WordEquiv X R) (hR : IsReduced R) : R = minWordEquivRep X :=
  eq_of_wordEquiv_of_isReduced (isBalanced_of_wordEquiv hXR hX) hR
    (isReduced_minWordEquivRep X)
    (wordEquiv_trans (wordEquiv_symm hXR) (wordEquiv_minWordEquivRep X))

end Papers.arxiv_2305_00102
