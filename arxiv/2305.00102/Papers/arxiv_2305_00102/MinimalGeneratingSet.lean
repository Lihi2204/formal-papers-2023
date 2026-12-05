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

public import Papers.arxiv_2305_00102.PrimeElevation

import Mathlib.Data.Finsupp.Basic

/-!
# Minimal Generating Sets for the Balanced Algebra

This module formalizes minimal generating sets for the balanced commutator ideal `balancedIdeal`
under standard Lean axioms.

## Main declarations

* `upperSwapCommSet`, `lowerSwapCommSet`, `comm_mem_span_upperSwapCommSet`,
  `comm_mem_span_lowerSwapCommSet`: commutators of upper primes with `LR` and lower primes with
  `RL`, generating commutators of arbitrary pairs of upper primes and pairs of lower primes.
* `upperLowerCommSet`, `span_upperLowerCommSet_eq_balancedIdeal`, `RelatedBySwapUpperLower`,
  `SwapSeqUpperLower`, `wordEquiv_iff_swapSeqUpperLower`: the set `S''` of commutators `UD - DU`
  of upper and lower primes, the proof that `S''` generates `balancedIdeal`, and the induced
  swap-sequence characterization of `WordEquiv`.
* `relatedBySwapOf_upper_mul_lower`, `relatedBySwap_upper_mul_lower`,
  `relatedBySwap_upper_mul_lower_overlap_iff`, `relatedBySwap_upper_mul_lower_trichotomy_of_ne`,
  `erratum_insidelemma_counterexample`: analysis of single swaps applied to `U * D`, the exact
  overlap characterization when `W = U * D` with self-commuting `U` and `D`, the sharp trichotomy
  when `W ≠ U * D`, and the counterexample to literal mutual exclusivity.
* `wordEquiv_class_isUpperPrime`, `wordEquiv_class_isLowerPrime`,
  `span_eq_balancedIdeal_iff_exists_comm`: preservation of upper/lower primality and length under
  `WordEquiv`, and the criterion for a subset of `balancedCommSet` to generate `balancedIdeal`.
* `upperPrimeSetoid`, `UpperPrimeClass`, `lowerPrimeSetoid`, `LowerPrimeClass`, `minimalGenSet`,
  `IsMinimalGeneratingSet`, `minimalGenSet_isMinimalGeneratingSet`, `canonicalMinimalGenSet`:
  equivalence classes of upper and lower primes, the family `S'''` of minimal generating sets
  parameterized by representative sections, and minimality.

## Source correspondence

Formalizes Section 5 ("A minimal generating set") of Erika Pirnes, "Minimal relations for the
balanced algebra" (`arXiv:2305.00102v1`), including `upperandlr`, `lowerandrl`, `sdoubleprime`,
`upperlowerswap`, `insidelemma`, `prime-equiv`, `either`, and `minimal`.

## Formalization Notes

* Literal `insidelemma` claims that when `U` is an upper prime, `D` is a lower prime, and `UD`
  and `W` are related by a swap, *exact* mutual exclusivity holds among (i) `W = DU`,
  (ii) `W = U'D` (`RelatedBySwap U U'`), and (iii) `W = UD'` (`RelatedBySwap D D'`). When
  `W = UD` and both `U` and `D` possess self-commuting swaps (for instance `U = R(RL)(RLRL)L` and
  `D = L(LR)(LRLR)R`), both (ii) and (iii) hold simultaneously
  (`erratum_insidelemma_counterexample`). Exact mutual exclusivity holds whenever `W ≠ UD`
  (`relatedBySwap_upper_mul_lower_trichotomy_of_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00102

/-! ### Upper and lower swap commutator sets (`upperandlr` and `lowerandrl`) -/

/-- The algebra involution on `FreeLRAlgebra` induced by exchanging `L` and `R`. -/
noncomputable def flipAlg : FreeLRAlgebra →ₐ[ℂ] FreeLRAlgebra :=
  FreeAlgebra.lift ℂ (fun a : BalancedLetter ↦ FreeAlgebra.ι ℂ (flipLetter a))

/-- `flipAlg` sends `FreeAlgebra.ι ℂ a` to `FreeAlgebra.ι ℂ (flipLetter a)`. -/
@[simp]
theorem flipAlg_ι (a : BalancedLetter) :
    flipAlg (FreeAlgebra.ι ℂ a) = FreeAlgebra.ι ℂ (flipLetter a) :=
  FreeAlgebra.lift_ι_apply _ a

/-- `flipAlg` intertwines `wordToAlg` with `flipWord`. -/
@[simp]
theorem flipAlg_wordToAlg (W : BalancedWord) :
    flipAlg (wordToAlg W) = wordToAlg (flipWord W) := by
  have hhom : flipAlg.toMonoidHom.comp wordToAlg = wordToAlg.comp flipWord := by
    ext a
    simp
  exact DFunLike.congr_fun hhom W

/-- Applying `flipAlg` twice is the identity on `FreeLRAlgebra`. -/
@[simp]
theorem flipAlg_flipAlg (x : FreeLRAlgebra) : flipAlg (flipAlg x) = x := by
  have hhom : flipAlg.comp flipAlg = AlgHom.id ℂ FreeLRAlgebra := by
    ext a
    simp
  exact DFunLike.congr_fun hhom x

/-- The set of commutators `U(LR) - (LR)U` where `U` is an upper prime. -/
def upperSwapCommSet : Set FreeLRAlgebra :=
  { x | ∃ U : BalancedWord, IsUpperPrime U ∧
    x = wordToAlg (U * (wordL * wordR)) - wordToAlg ((wordL * wordR) * U) }

/-- Unfolding lemma for `upperSwapCommSet`. -/
theorem upperSwapCommSet_def :
    upperSwapCommSet =
      { x | ∃ U : BalancedWord, IsUpperPrime U ∧
        x = wordToAlg (U * (wordL * wordR)) - wordToAlg ((wordL * wordR) * U) } :=
  rfl

/-- Membership characterization for `upperSwapCommSet`. -/
theorem mem_upperSwapCommSet_iff {x : FreeLRAlgebra} :
    x ∈ upperSwapCommSet ↔
      ∃ U : BalancedWord, IsUpperPrime U ∧
        x = wordToAlg (U * (wordL * wordR)) - wordToAlg ((wordL * wordR) * U) :=
  Iff.rfl

/-- Every commutator in `upperSwapCommSet` belongs to `primeCommSet`. -/
theorem upperSwapCommSet_subset_primeCommSet : upperSwapCommSet ⊆ primeCommSet := by
  rintro x ⟨U, hU, rfl⟩
  exact ⟨U, wordL * wordR, hU.1, isLowerPrime_wordL_mul_wordR.1, rfl⟩

/-- Every commutator in `upperSwapCommSet` belongs to `balancedCommSet`. -/
theorem upperSwapCommSet_subset_balancedCommSet : upperSwapCommSet ⊆ balancedCommSet :=
  upperSwapCommSet_subset_primeCommSet.trans primeCommSet_subset_balancedCommSet

/-- The set of commutators `(RL)D - D(RL)` where `D` is a lower prime. -/
def lowerSwapCommSet : Set FreeLRAlgebra :=
  { x | ∃ D : BalancedWord, IsLowerPrime D ∧
    x = wordToAlg ((wordR * wordL) * D) - wordToAlg (D * (wordR * wordL)) }

/-- Unfolding lemma for `lowerSwapCommSet`. -/
theorem lowerSwapCommSet_def :
    lowerSwapCommSet =
      { x | ∃ D : BalancedWord, IsLowerPrime D ∧
        x = wordToAlg ((wordR * wordL) * D) - wordToAlg (D * (wordR * wordL)) } :=
  rfl

/-- Membership characterization for `lowerSwapCommSet`. -/
theorem mem_lowerSwapCommSet_iff {x : FreeLRAlgebra} :
    x ∈ lowerSwapCommSet ↔
      ∃ D : BalancedWord, IsLowerPrime D ∧
        x = wordToAlg ((wordR * wordL) * D) - wordToAlg (D * (wordR * wordL)) :=
  Iff.rfl

/-- Every commutator in `lowerSwapCommSet` belongs to `primeCommSet`. -/
theorem lowerSwapCommSet_subset_primeCommSet : lowerSwapCommSet ⊆ primeCommSet := by
  rintro x ⟨D, hD, rfl⟩
  exact ⟨wordR * wordL, D, isUpperPrime_wordR_mul_wordL.1, hD.1, rfl⟩

/-- Every commutator in `lowerSwapCommSet` belongs to `balancedCommSet`. -/
theorem lowerSwapCommSet_subset_balancedCommSet : lowerSwapCommSet ⊆ balancedCommSet :=
  lowerSwapCommSet_subset_primeCommSet.trans primeCommSet_subset_balancedCommSet

private abbrev UpperPrimeSub := { U : BalancedWord // IsUpperPrime U }

private abbrev UpperSwapSeq (X Y : BalancedWord) : Prop :=
  SwapSeqOf (fun u : UpperPrimeSub ↦ u.1) (fun _ ↦ wordL * wordR) X Y

private lemma upperSwapSeq_lr_mul_prod {L : List BalancedWord}
    (hL : ∀ U ∈ L, IsUpperPrime U) :
    UpperSwapSeq ((wordL * wordR) * L.prod) (L.prod * (wordL * wordR)) := by
  induction L with
  | nil => exact swapSeqOf_refl _ _ _
  | cons U L ih =>
    rw [List.prod_cons]
    have hU : IsUpperPrime U := hL U List.mem_cons_self
    have hstep : UpperSwapSeq ((wordL * wordR) * U * L.prod) (U * (wordL * wordR) * L.prod) :=
      swapSeqOf_single _ _ (i := ⟨U, hU⟩) ⟨1, L.prod, Or.inr ⟨by simp, by simp⟩⟩
    rw [mul_assoc U (wordL * wordR) L.prod] at hstep
    have htail : UpperSwapSeq (U * ((wordL * wordR) * L.prod)) (U * (L.prod * (wordL * wordR))) :=
      swapSeqOf_mul_left _ _ U (ih fun V hV ↦ hL V (List.mem_cons_of_mem U hV))
    simpa only [mul_assoc] using swapSeqOf_trans hstep htail

private lemma upperSwapSeq_word_mul_prod {U : BalancedWord} {L : List BalancedWord}
    (h : ∀ V ∈ L, UpperSwapSeq (U * V) (V * U)) :
    UpperSwapSeq (U * L.prod) (L.prod * U) := by
  induction L with
  | nil => rw [List.prod_nil, mul_one, one_mul]
  | cons V L ih =>
    rw [List.prod_cons]
    have hUV : UpperSwapSeq (U * V * L.prod) (V * U * L.prod) :=
      swapSeqOf_mul_right _ _ (h V List.mem_cons_self) L.prod
    rw [mul_assoc V U L.prod] at hUV
    have htail : UpperSwapSeq (V * (U * L.prod)) (V * (L.prod * U)) :=
      swapSeqOf_mul_left _ _ V (ih fun W hW ↦ h W (List.mem_cons_of_mem V hW))
    simpa only [mul_assoc] using swapSeqOf_trans hUV htail

private lemma upperSwapSeq_prod_mul_prod {L₁ L₂ : List BalancedWord}
    (h : ∀ U ∈ L₁, ∀ V ∈ L₂, UpperSwapSeq (U * V) (V * U)) :
    UpperSwapSeq (L₁.prod * L₂.prod) (L₂.prod * L₁.prod) := by
  induction L₁ with
  | nil => rw [List.prod_nil, one_mul, mul_one]
  | cons U L₁ ih =>
    rw [List.prod_cons]
    have h1 : UpperSwapSeq (U * (L₁.prod * L₂.prod)) (U * (L₂.prod * L₁.prod)) :=
      swapSeqOf_mul_left _ _ U (ih fun W hW V hV ↦ h W (List.mem_cons_of_mem U hW) V hV)
    rw [← mul_assoc U L₂.prod L₁.prod] at h1
    have h2 : UpperSwapSeq ((U * L₂.prod) * L₁.prod) ((L₂.prod * U) * L₁.prod) :=
      swapSeqOf_mul_right _ _ (upperSwapSeq_word_mul_prod (h U List.mem_cons_self)) L₁.prod
    simpa only [mul_assoc] using swapSeqOf_trans h1 h2

private lemma wordLen_le_prod_of_mem {W : BalancedWord} {L : List BalancedWord} (h : W ∈ L) :
    wordLen W ≤ wordLen L.prod := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem h
  simp only [List.prod_append, List.prod_cons, wordLen_mul]
  omega

private lemma upperSwapSeq_of_isUpperPrime_of_wordLen (n : ℕ) :
    ∀ P Q : BalancedWord, IsUpperPrime P → IsUpperPrime Q → wordLen (P * Q) = n →
      UpperSwapSeq (P * Q) (Q * P) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q hP hQ hn
    obtain ⟨L₁, hL₁, rfl⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hP
    obtain ⟨L₂, hL₂, rfl⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hQ
    have hP_len : wordLen (wordR * L₁.prod * wordL) = wordLen L₁.prod + 2 := by
      simp only [wordLen_mul, wordLen_wordR, wordLen_wordL]
      omega
    have hQ_len : wordLen (wordR * L₂.prod * wordL) = wordLen L₂.prod + 2 := by
      simp only [wordLen_mul, wordLen_wordR, wordLen_wordL]
      omega
    have hmid : ∀ U ∈ L₁, ∀ V ∈ L₂, UpperSwapSeq (U * V) (V * U) := by
      intro U hU V hV
      have hU_le : wordLen U ≤ wordLen L₁.prod := wordLen_le_prod_of_mem hU
      have hV_le : wordLen V ≤ wordLen L₂.prod := wordLen_le_prod_of_mem hV
      have hlt : wordLen (U * V) < n := by
        rw [← hn, wordLen_mul (wordR * L₁.prod * wordL) (wordR * L₂.prod * wordL),
          hP_len, hQ_len, wordLen_mul]
        omega
      exact ih (wordLen (U * V)) hlt U V (hL₁ U hU) (hL₂ V hV) rfl
    have hs1 :
        UpperSwapSeq
          ((wordR * L₁.prod * wordL) * (wordR * L₂.prod * wordL))
          ((wordR * L₁.prod) * (L₂.prod * (wordL * wordR)) * wordL) := by
      simpa only [mul_assoc] using swapSeqOf_mul_right _ _
        (swapSeqOf_mul_left _ _ (wordR * L₁.prod) (upperSwapSeq_lr_mul_prod hL₂)) wordL
    have hs2 :
        UpperSwapSeq
          ((wordR * L₁.prod) * (L₂.prod * (wordL * wordR)) * wordL)
          ((wordR * L₂.prod) * (L₁.prod * (wordL * wordR)) * wordL) := by
      simpa only [mul_assoc] using swapSeqOf_mul_right _ _
        (swapSeqOf_mul_left _ _ wordR (upperSwapSeq_prod_mul_prod hmid))
        ((wordL * wordR) * wordL)
    have hs3 :
        UpperSwapSeq
          ((wordR * L₂.prod) * (L₁.prod * (wordL * wordR)) * wordL)
          ((wordR * L₂.prod * wordL) * (wordR * L₁.prod * wordL)) := by
      simpa only [mul_assoc] using swapSeqOf_mul_right _ _
        (swapSeqOf_mul_left _ _ (wordR * L₂.prod)
          (swapSeqOf_symm (upperSwapSeq_lr_mul_prod hL₁))) wordL
    exact swapSeqOf_trans hs1 (swapSeqOf_trans hs2 hs3)

/-- For any two upper primes `P` and `Q`, the commutator `PQ - QP` lies in the two-sided ideal
generated by `upperSwapCommSet`. -/
theorem comm_mem_span_upperSwapCommSet {P Q : BalancedWord}
    (hP : IsUpperPrime P) (hQ : IsUpperPrime Q) :
    wordToAlg (P * Q) - wordToAlg (Q * P) ∈ TwoSidedIdeal.span upperSwapCommSet := by
  let F : UpperPrimeSub → BalancedWord := fun u ↦ u.1
  let G : UpperPrimeSub → BalancedWord := fun _ ↦ wordL * wordR
  have hspan :
      upperSwapCommSet =
        Set.range fun u : UpperPrimeSub ↦ wordToAlg (F u * G u) - wordToAlg (G u * F u) := by
    ext x
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨⟨U, hU⟩, rfl⟩
    · rintro ⟨⟨U, hU⟩, rfl⟩
      exact ⟨U, hU, rfl⟩
  rw [hspan, ideal_mem_sub_iff_swapSeqOf F G (P * Q) (Q * P)]
  exact upperSwapSeq_of_isUpperPrime_of_wordLen (wordLen (P * Q)) P Q hP hQ rfl

/-- For any two lower primes `P` and `Q`, the commutator `PQ - QP` lies in the two-sided ideal
generated by `lowerSwapCommSet`. -/
theorem comm_mem_span_lowerSwapCommSet {P Q : BalancedWord}
    (hP : IsLowerPrime P) (hQ : IsLowerPrime Q) :
    wordToAlg (P * Q) - wordToAlg (Q * P) ∈ TwoSidedIdeal.span lowerSwapCommSet := by
  have hle :
      TwoSidedIdeal.span upperSwapCommSet ≤
        (TwoSidedIdeal.span lowerSwapCommSet).comap flipAlg := by
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨U, hU, rfl⟩
    simp only [SetLike.mem_coe, TwoSidedIdeal.mem_comap, map_sub, flipAlg_wordToAlg,
      flipWord_mul, flipWord_wordL, flipWord_wordR]
    rw [← neg_sub]
    exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.subset_span
      ⟨flipWord U, (isLowerPrime_iff_isUpperPrime_flipWord (flipWord U)).mpr
        (by simpa using hU), rfl⟩)
  have hup := comm_mem_span_upperSwapCommSet
    ((isLowerPrime_iff_isUpperPrime_flipWord P).mp hP)
    ((isLowerPrime_iff_isUpperPrime_flipWord Q).mp hQ)
  have hmem := hle hup
  rw [TwoSidedIdeal.mem_comap, map_sub, flipAlg_wordToAlg, flipAlg_wordToAlg,
    flipWord_mul, flipWord_mul, flipWord_flipWord, flipWord_flipWord] at hmem
  exact hmem

/-! ### The upper-lower commutator set `S''` (`sdoubleprime` and `upperlowerswap`) -/

/-- The set `S''` of commutators `UD - DU` where `U` is an upper prime and `D` is a lower
prime. -/
def upperLowerCommSet : Set FreeLRAlgebra :=
  { x | ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧
    x = wordToAlg (U * D) - wordToAlg (D * U) }

/-- Unfolding lemma for `upperLowerCommSet`. -/
theorem upperLowerCommSet_def :
    upperLowerCommSet =
      { x | ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧
        x = wordToAlg (U * D) - wordToAlg (D * U) } :=
  rfl

/-- Membership characterization for `upperLowerCommSet`. -/
theorem mem_upperLowerCommSet_iff {x : FreeLRAlgebra} :
    x ∈ upperLowerCommSet ↔
      ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧
        x = wordToAlg (U * D) - wordToAlg (D * U) :=
  Iff.rfl

/-- Every commutator in `upperLowerCommSet` belongs to `primeCommSet`. -/
theorem upperLowerCommSet_subset_primeCommSet : upperLowerCommSet ⊆ primeCommSet := by
  rintro x ⟨U, D, hU, hD, rfl⟩
  exact ⟨U, D, hU.1, hD.1, rfl⟩

/-- Every commutator in `upperLowerCommSet` belongs to `balancedCommSet`. -/
theorem upperLowerCommSet_subset_balancedCommSet : upperLowerCommSet ⊆ balancedCommSet :=
  upperLowerCommSet_subset_primeCommSet.trans primeCommSet_subset_balancedCommSet

/-- Every commutator in `upperSwapCommSet` belongs to `upperLowerCommSet`. -/
theorem upperSwapCommSet_subset_upperLowerCommSet : upperSwapCommSet ⊆ upperLowerCommSet := by
  rintro x ⟨U, hU, rfl⟩
  exact ⟨U, wordL * wordR, hU, isLowerPrime_wordL_mul_wordR, rfl⟩

/-- Every commutator in `lowerSwapCommSet` belongs to `upperLowerCommSet`. -/
theorem lowerSwapCommSet_subset_upperLowerCommSet : lowerSwapCommSet ⊆ upperLowerCommSet := by
  rintro x ⟨D, hD, rfl⟩
  exact ⟨wordR * wordL, D, isUpperPrime_wordR_mul_wordL, hD, rfl⟩

/-- The set `S''` of commutators of upper and lower primes generates `balancedIdeal`. -/
theorem span_upperLowerCommSet_eq_balancedIdeal :
    TwoSidedIdeal.span upperLowerCommSet = balancedIdeal := by
  apply le_antisymm
  · rw [balancedIdeal_eq_span, TwoSidedIdeal.span_le]
    exact upperLowerCommSet_subset_balancedCommSet.trans TwoSidedIdeal.subset_span
  · rw [← span_primeCommSet_eq_balancedIdeal, TwoSidedIdeal.span_le]
    rintro x ⟨P, Q, hP, hQ, rfl⟩
    rcases isUpperPrime_or_isLowerPrime hP with hPu | hPl <;>
      rcases isUpperPrime_or_isLowerPrime hQ with hQu | hQl
    · exact TwoSidedIdeal.span_mono upperSwapCommSet_subset_upperLowerCommSet
        (comm_mem_span_upperSwapCommSet hPu hQu)
    · exact TwoSidedIdeal.subset_span ⟨P, Q, hPu, hQl, rfl⟩
    · rw [← neg_sub]
      exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.subset_span ⟨Q, P, hQu, hPl, rfl⟩)
    · exact TwoSidedIdeal.span_mono lowerSwapCommSet_subset_upperLowerCommSet
        (comm_mem_span_lowerSwapCommSet hPl hQl)

/-- `RelatedBySwapUpperLower X Y` holds when `X` and `Y` differ by exchanging adjacent factors
`U` and `D` where `U` is an upper prime and `D` is a lower prime. -/
def RelatedBySwapUpperLower (X Y : BalancedWord) : Prop :=
  ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧ RelatedBySwapOf U D X Y

/-- Unfolding lemma for `RelatedBySwapUpperLower`. -/
theorem relatedBySwapUpperLower_def (X Y : BalancedWord) :
    RelatedBySwapUpperLower X Y ↔
      ∃ U D : BalancedWord, IsUpperPrime U ∧ IsLowerPrime D ∧ RelatedBySwapOf U D X Y :=
  Iff.rfl

/-- `RelatedBySwapUpperLower` is symmetric. -/
@[symm]
theorem relatedBySwapUpperLower_symm {X Y : BalancedWord} (h : RelatedBySwapUpperLower X Y) :
    RelatedBySwapUpperLower Y X := by
  obtain ⟨U, D, hU, hD, hUD⟩ := h
  exact ⟨U, D, hU, hD, relatedBySwapOf_symm hUD⟩

/-- Symmetry equivalence for `RelatedBySwapUpperLower`. -/
theorem relatedBySwapUpperLower_symm_iff (X Y : BalancedWord) :
    RelatedBySwapUpperLower X Y ↔ RelatedBySwapUpperLower Y X :=
  ⟨relatedBySwapUpperLower_symm, relatedBySwapUpperLower_symm⟩

/-- `RelatedBySwapUpperLower` is left-compatible with word concatenation. -/
theorem relatedBySwapUpperLower_mul_left (Z : BalancedWord) {X Y : BalancedWord}
    (h : RelatedBySwapUpperLower X Y) : RelatedBySwapUpperLower (Z * X) (Z * Y) := by
  obtain ⟨U, D, hU, hD, hUD⟩ := h
  exact ⟨U, D, hU, hD, relatedBySwapOf_mul_left Z hUD⟩

/-- `RelatedBySwapUpperLower` is right-compatible with word concatenation. -/
theorem relatedBySwapUpperLower_mul_right {X Y : BalancedWord}
    (h : RelatedBySwapUpperLower X Y) (Z : BalancedWord) :
    RelatedBySwapUpperLower (X * Z) (Y * Z) := by
  obtain ⟨U, D, hU, hD, hUD⟩ := h
  exact ⟨U, D, hU, hD, relatedBySwapOf_mul_right hUD Z⟩

/-- Words related by an upper-lower swap have equal length. -/
theorem wordLen_eq_of_relatedBySwapUpperLower {X Y : BalancedWord}
    (h : RelatedBySwapUpperLower X Y) : wordLen X = wordLen Y := by
  obtain ⟨_, _, _, _, hUD⟩ := h
  exact wordLen_eq_of_relatedBySwapOf hUD

/-- Every upper-lower swap is a swap of nonempty balanced words. -/
theorem relatedBySwapUpperLower_imp_relatedBySwap {X Y : BalancedWord}
    (h : RelatedBySwapUpperLower X Y) : RelatedBySwap X Y := by
  obtain ⟨U, D, hU, hD, hUD⟩ := h
  exact ⟨U, D, hU.1.1, hD.1.1, hU.1.2.1, hD.1.2.1, hUD⟩

/-- `SwapSeqUpperLower X Y` means `X` and `Y` are connected by a finite sequence of swaps of
types `(U, D)` with `U` an upper prime and `D` a lower prime. -/
def SwapSeqUpperLower (X Y : BalancedWord) : Prop :=
  Relation.ReflTransGen RelatedBySwapUpperLower X Y

/-- Unfolding lemma for `SwapSeqUpperLower`. -/
theorem swapSeqUpperLower_def (X Y : BalancedWord) :
    SwapSeqUpperLower X Y ↔ Relation.ReflTransGen RelatedBySwapUpperLower X Y :=
  Iff.rfl

/-- `SwapSeqUpperLower` is reflexive. -/
@[refl]
theorem swapSeqUpperLower_refl (X : BalancedWord) : SwapSeqUpperLower X X :=
  Relation.ReflTransGen.refl

/-- A single upper-lower swap yields a one-step upper-lower swap sequence. -/
theorem swapSeqUpperLower_single {X Y : BalancedWord} (h : RelatedBySwapUpperLower X Y) :
    SwapSeqUpperLower X Y :=
  Relation.ReflTransGen.single h

/-- `SwapSeqUpperLower` is symmetric. -/
@[symm]
theorem swapSeqUpperLower_symm {X Y : BalancedWord} (h : SwapSeqUpperLower X Y) :
    SwapSeqUpperLower Y X := by
  refine Relation.ReflTransGen.swap _ _ ?_
  exact Relation.ReflTransGen.mono (fun _ _ ↦ relatedBySwapUpperLower_symm) _ _ h

/-- `SwapSeqUpperLower` is transitive. -/
@[trans]
theorem swapSeqUpperLower_trans {X Y Z : BalancedWord}
    (h₁ : SwapSeqUpperLower X Y) (h₂ : SwapSeqUpperLower Y Z) : SwapSeqUpperLower X Z :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `SwapSeqUpperLower` is an equivalence relation on `BalancedWord`. -/
theorem equivalence_swapSeqUpperLower : Equivalence SwapSeqUpperLower :=
  ⟨swapSeqUpperLower_refl, @swapSeqUpperLower_symm, @swapSeqUpperLower_trans⟩

/-- `SwapSeqUpperLower` is left-compatible with word concatenation. -/
theorem swapSeqUpperLower_mul_left (Z : BalancedWord) {X Y : BalancedWord}
    (h : SwapSeqUpperLower X Y) : SwapSeqUpperLower (Z * X) (Z * Y) :=
  Relation.ReflTransGen.lift (Z * ·) (fun _ _ ↦ relatedBySwapUpperLower_mul_left Z) _ _ h

/-- `SwapSeqUpperLower` is right-compatible with word concatenation. -/
theorem swapSeqUpperLower_mul_right {X Y : BalancedWord}
    (h : SwapSeqUpperLower X Y) (Z : BalancedWord) : SwapSeqUpperLower (X * Z) (Y * Z) :=
  Relation.ReflTransGen.lift (· * Z) (fun _ _ hxy ↦ relatedBySwapUpperLower_mul_right hxy Z) _ _ h

/-- `SwapSeqUpperLower` is compatible with word concatenation on both sides. -/
theorem swapSeqUpperLower_mul {X₁ Y₁ X₂ Y₂ : BalancedWord}
    (h₁ : SwapSeqUpperLower X₁ Y₁) (h₂ : SwapSeqUpperLower X₂ Y₂) :
    SwapSeqUpperLower (X₁ * X₂) (Y₁ * Y₂) :=
  swapSeqUpperLower_trans (swapSeqUpperLower_mul_right h₁ X₂) (swapSeqUpperLower_mul_left Y₁ h₂)

/-- Words connected by an upper-lower swap sequence have equal length. -/
theorem wordLen_eq_of_swapSeqUpperLower {X Y : BalancedWord} (h : SwapSeqUpperLower X Y) :
    wordLen X = wordLen Y := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (wordLen_eq_of_relatedBySwapUpperLower hbc)

/-- Every upper-lower swap sequence is a swap sequence of nonempty balanced words. -/
theorem swapSeqUpperLower_imp_swapSeq {X Y : BalancedWord} (h : SwapSeqUpperLower X Y) :
    SwapSeq X Y :=
  Relation.ReflTransGen.mono (fun _ _ ↦ relatedBySwapUpperLower_imp_relatedBySwap) _ _ h

/-- Two words are equivalent in the balanced algebra if and only if there is a finite sequence of
swaps of upper and lower primes between them. -/
theorem wordEquiv_iff_swapSeqUpperLower (X Y : BalancedWord) :
    WordEquiv X Y ↔ SwapSeqUpperLower X Y := by
  let ι := { p : BalancedWord × BalancedWord // IsUpperPrime p.1 ∧ IsLowerPrime p.2 }
  let F : ι → BalancedWord := fun i ↦ i.1.1
  let G : ι → BalancedWord := fun i ↦ i.1.2
  have hspan :
      upperLowerCommSet =
        Set.range fun i : ι ↦ wordToAlg (F i * G i) - wordToAlg (G i * F i) := by
    ext x
    constructor
    · rintro ⟨U, D, hU, hD, rfl⟩
      exact ⟨⟨(U, D), hU, hD⟩, rfl⟩
    · rintro ⟨⟨⟨U, D⟩, hU, hD⟩, rfl⟩
      exact ⟨U, D, hU, hD, rfl⟩
  have hrel : (fun A B ↦ ∃ i : ι, RelatedBySwapOf (F i) (G i) A B) = RelatedBySwapUpperLower := by
    ext A B
    constructor
    · rintro ⟨⟨⟨U, D⟩, hU, hD⟩, hUD⟩
      exact ⟨U, D, hU, hD, hUD⟩
    · rintro ⟨U, D, hU, hD, hUD⟩
      exact ⟨⟨(U, D), hU, hD⟩, hUD⟩
  rw [wordEquiv_def, ← span_upperLowerCommSet_eq_balancedIdeal, hspan,
    ideal_mem_sub_iff_swapSeqOf F G X Y, swapSeqOf_def, hrel, swapSeqUpperLower_def]

/-! ### Swaps inside `U * D` (`insidelemma`) and Erratum 1 counterexample -/

private lemma lower_mul_ne_upper_mul {D X U Y : BalancedWord}
    (hD : IsLowerPrime D) (hU : IsUpperPrime U) : D * X ≠ U * Y := by
  obtain ⟨M, _, rfl⟩ := exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime hD
  obtain ⟨L, _, rfl⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  intro heq
  have hl := congrArg FreeMonoid.toList heq
  simp [wordL_def, wordR_def, FreeMonoid.toList_mul] at hl

private lemma elevation_upper_mul_lower_pos {U D : BalancedWord}
    (hU : IsUpperPrime U) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < wordLen U) :
    0 < elevation (U * D) k := by
  rw [elevation_mul_left U D (le_of_lt hk2)]
  exact pos_elevation_of_isUpperPrime hU hk1 hk2

private lemma elevation_upper_mul_lower_neg {U D : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D) {k : ℕ}
    (hk1 : wordLen U < k) (hk2 : k < wordLen U + wordLen D) :
    elevation (U * D) k < 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = wordLen U + j := ⟨k - wordLen U, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hj2 : j < wordLen D := by omega
  have hUw : wordWeight U = 0 := (isBalanced_iff_wordWeight_eq_zero U).mp hU.1.2.1
  rw [elevation_mul_right U D j, hUw, zero_add]
  exact neg_elevation_of_isLowerPrime hD hj1 hj2

private lemma elevation_upper_mul_lower_eq_zero_iff {U D : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D) {k : ℕ} (hk : k ≤ wordLen U + wordLen D) :
    elevation (U * D) k = 0 ↔ k = 0 ∨ k = wordLen U ∨ k = wordLen U + wordLen D := by
  have hUbal : IsBalanced U := hU.1.2.1
  have hDbal : IsBalanced D := hD.1.2.1
  constructor
  · intro he0
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact Or.inl rfl
    · rcases lt_trichotomy k (wordLen U) with hlt | rfl | hgt
      · have hpos := elevation_upper_mul_lower_pos (D := D) hU hk_pos hlt
        omega
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hk with rfl | hlt2
        · exact Or.inr (Or.inr rfl)
        · have hneg := elevation_upper_mul_lower_neg hU hD hgt hlt2
          omega
  · rintro (rfl | rfl | rfl)
    · exact elevation_zero (U * D)
    · rw [elevation_mul_left U D le_rfl]
      exact elevation_eq_zero_of_isBalanced hUbal
    · rw [← wordLen_mul]
      exact elevation_eq_zero_of_isBalanced (isBalanced_mul_of hUbal hDbal)

private lemma mul_left_split_of_wordLen_le {X Y Z W : BalancedWord}
    (heq : X * Y = Z * W) (hlen : wordLen Z ≤ wordLen X) :
    ∃ V : BalancedWord, X = Z * V ∧ W = V * Y := by
  let V : BalancedWord := FreeMonoid.ofList (X.toList.drop (wordLen Z))
  have hlist : X.toList ++ Y.toList = Z.toList ++ W.toList := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
  have htake := congrArg (List.take (wordLen Z)) hlist
  rw [List.take_append_of_le_length hlen, wordLen_def Z, List.take_left] at htake
  have hXZ : X = Z * V := by
    apply FreeMonoid.ext
    rw [FreeMonoid.toList_mul, ← htake]
    exact (List.take_append_drop (wordLen Z) X.toList).symm
  have hW : W = V * Y := by
    have hmul : Z * (V * Y) = Z * W := by
      rw [← mul_assoc, ← hXZ, heq]
    exact (mul_left_cancel hmul).symm
  exact ⟨V, hXZ, hW⟩

private lemma relatedBySwapOf_upper_mul_lower_aux {U D A B W₁ W₂ : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D)
    (hA1 : A ≠ 1) (hB1 : B ≠ 1) (hAb : IsBalanced A) (hBb : IsBalanced B)
    (hEq : U * D = W₁ * A * B * W₂) :
    (A = U ∧ B = D ∧ W₁ * B * A * W₂ = D * U) ∨
    (∃ U' : BalancedWord, W₁ * B * A * W₂ = U' * D ∧ RelatedBySwapOf A B U U') ∨
    (∃ D' : BalancedWord, W₁ * B * A * W₂ = U * D' ∧ RelatedBySwapOf A B D D') := by
  have ha2 : 2 ≤ wordLen A := two_le_wordLen_of_isBalanced_ne_one hAb hA1
  have hb2 : 2 ≤ wordLen B := two_le_wordLen_of_isBalanced_ne_one hBb hB1
  have hlen_sum : wordLen U + wordLen D =
      wordLen W₁ + wordLen A + wordLen B + wordLen W₂ := by
    have hl := congrArg wordLen hEq
    simpa only [wordLen_mul, add_assoc] using hl
  have hAw : wordWeight A = 0 := (isBalanced_iff_wordWeight_eq_zero A).mp hAb
  have hBw : wordWeight B = 0 := (isBalanced_iff_wordWeight_eq_zero B).mp hBb
  have he1 : elevation (U * D) (wordLen W₁) = wordWeight W₁ := by
    rw [hEq, mul_assoc W₁ A B, mul_assoc W₁ (A * B) W₂,
      elevation_mul_left W₁ (A * B * W₂) le_rfl, elevation_eq_wordWeight_of_le le_rfl]
  have he2 : elevation (U * D) (wordLen W₁ + wordLen A) = wordWeight W₁ := by
    rw [hEq, mul_assoc (W₁ * A) B W₂, ← wordLen_mul W₁ A,
      elevation_mul_left (W₁ * A) (B * W₂) le_rfl, elevation_eq_wordWeight_of_le le_rfl,
      wordWeight_mul, hAw, add_zero]
  have he3 : elevation (U * D) (wordLen W₁ + wordLen A + wordLen B) = wordWeight W₁ := by
    rw [hEq, ← wordLen_mul W₁ A, ← wordLen_mul (W₁ * A) B,
      elevation_mul_left (W₁ * A * B) W₂ le_rfl, elevation_eq_wordWeight_of_le le_rfl,
      wordWeight_mul, wordWeight_mul, hAw, hBw, add_zero, add_zero]
  rcases lt_trichotomy (wordWeight W₁) 0 with he_neg | he_zero | he_pos
  · have hk1 : wordLen W₁ ≤ wordLen U + wordLen D := by omega
    have hlt : wordLen W₁ < wordLen U + wordLen D := by omega
    have hnot_pos : ¬ (1 ≤ wordLen W₁ ∧ wordLen W₁ < wordLen U) := by
      rintro ⟨h1, h2⟩
      have hp := elevation_upper_mul_lower_pos (D := D) hU h1 h2
      omega
    have hnot_zero : elevation (U * D) (wordLen W₁) ≠ 0 := by omega
    rw [ne_eq, elevation_upper_mul_lower_eq_zero_iff hU hD hk1] at hnot_zero
    have hu_le : wordLen U ≤ wordLen W₁ := by omega
    obtain ⟨V₁, rfl, hD_eq⟩ :=
      mul_left_split_of_wordLen_le (by simpa [mul_assoc] using hEq.symm) hu_le
    refine Or.inr (Or.inr ⟨V₁ * B * A * W₂, ?_, ⟨V₁, W₂, Or.inl ⟨?_, rfl⟩⟩⟩)
    · simp only [mul_assoc]
    · simpa only [mul_assoc] using hD_eq
  · have hk1 : wordLen W₁ ≤ wordLen U + wordLen D := by omega
    have hk2 : wordLen W₁ + wordLen A ≤ wordLen U + wordLen D := by omega
    have hk3 : wordLen W₁ + wordLen A + wordLen B ≤ wordLen U + wordLen D := by omega
    have hz1 := (elevation_upper_mul_lower_eq_zero_iff hU hD hk1).mp (he1.trans he_zero)
    have hz2 := (elevation_upper_mul_lower_eq_zero_iff hU hD hk2).mp (he2.trans he_zero)
    have hz3 := (elevation_upper_mul_lower_eq_zero_iff hU hD hk3).mp (he3.trans he_zero)
    have hw2_eq : wordLen W₁ + wordLen A = wordLen U := by omega
    have hw1_eq : wordLen W₁ = 0 := by omega
    have hB_eq : wordLen B = wordLen D := by omega
    have hW₂_eq : wordLen W₂ = 0 := by omega
    obtain rfl : W₁ = 1 := wordLen_eq_zero_iff.mp hw1_eq
    obtain rfl : W₂ = 1 := wordLen_eq_zero_iff.mp hW₂_eq
    have hUD_AB : U * D = A * B := by simpa using hEq
    have hlist : U.toList ++ D.toList = A.toList ++ B.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hUD_AB
    have hlen_UA : U.toList.length = A.toList.length := by
      simp only [← wordLen_def]
      omega
    obtain ⟨hUA_l, hDB_l⟩ := List.append_inj hlist hlen_UA
    have hAU : A = U := (FreeMonoid.ext hUA_l).symm
    have hBD : B = D := (FreeMonoid.ext hDB_l).symm
    subst hAU hBD
    exact Or.inl ⟨rfl, rfl, by simp⟩
  · have hk3 : wordLen W₁ + wordLen A + wordLen B ≤ wordLen U + wordLen D := by omega
    have hnot_neg : ¬ (wordLen U < wordLen W₁ + wordLen A + wordLen B ∧
        wordLen W₁ + wordLen A + wordLen B < wordLen U + wordLen D) := by
      rintro ⟨h1, h2⟩
      have hn := elevation_upper_mul_lower_neg hU hD h1 h2
      omega
    have hnot_zero : elevation (U * D) (wordLen W₁ + wordLen A + wordLen B) ≠ 0 := by omega
    rw [ne_eq, elevation_upper_mul_lower_eq_zero_iff hU hD hk3] at hnot_zero
    have hle_u : wordLen (W₁ * A * B) ≤ wordLen U := by
      simp only [wordLen_mul]
      omega
    obtain ⟨V₂, hU_eq, rfl⟩ :=
      mul_left_split_of_wordLen_le (by simpa [mul_assoc] using hEq) hle_u
    refine Or.inr (Or.inl ⟨W₁ * B * A * V₂, ?_, ⟨W₁, V₂, Or.inl ⟨?_, rfl⟩⟩⟩)
    · simp only [mul_assoc]
    · simpa only [mul_assoc] using hU_eq

/-- If `U` is an upper prime, `D` is a lower prime, `F` and `G` are nonempty balanced words, and
`RelatedBySwapOf F G (U * D) W`, then either `W = D * U` (with `{F, G} = {U, D}`), or `W = U' * D`
for some `U'` related to `U` by a `(F, G)`-swap, or `W = U * D'` for some `D'` related to `D`
by a `(F, G)`-swap. -/
theorem relatedBySwapOf_upper_mul_lower {U D F G W : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D)
    (hF1 : F ≠ 1) (hG1 : G ≠ 1) (hFb : IsBalanced F) (hGb : IsBalanced G)
    (hswap : RelatedBySwapOf F G (U * D) W) :
    (((F = U ∧ G = D) ∨ (F = D ∧ G = U)) ∧ W = D * U) ∨
    (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwapOf F G U U') ∨
    (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwapOf F G D D') := by
  obtain ⟨W₁, W₂, ⟨hUD, rfl⟩ | ⟨hUD, rfl⟩⟩ := hswap
  · rcases relatedBySwapOf_upper_mul_lower_aux hU hD hF1 hG1 hFb hGb hUD with
      ⟨rfl, rfl, hW⟩ | ⟨U', hW, hUU'⟩ | ⟨D', hW, hDD'⟩
    · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, hW⟩
    · exact Or.inr (Or.inl ⟨U', hW, hUU'⟩)
    · exact Or.inr (Or.inr ⟨D', hW, hDD'⟩)
  · rcases relatedBySwapOf_upper_mul_lower_aux hU hD hG1 hF1 hGb hFb hUD with
      ⟨rfl, rfl, hW⟩ | ⟨U', hW, hUU'⟩ | ⟨D', hW, hDD'⟩
    · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, hW⟩
    · exact Or.inr (Or.inl ⟨U', hW, (relatedBySwapOf_comm F G U U').mpr hUU'⟩)
    · exact Or.inr (Or.inr ⟨D', hW, (relatedBySwapOf_comm F G D D').mpr hDD'⟩)

/-- If `U` is an upper prime, `D` is a lower prime, and `U * D` is related by a swap to `W`,
then `W = D * U`, or `W = U' * D` with `RelatedBySwap U U'`, or `W = U * D'` with
`RelatedBySwap D D'`. -/
theorem relatedBySwap_upper_mul_lower {U D W : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D)
    (hswap : RelatedBySwap (U * D) W) :
    W = D * U ∨
    (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∨
    (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D') := by
  obtain ⟨F, G, hF1, hG1, hFb, hGb, hFG⟩ := hswap
  rcases relatedBySwapOf_upper_mul_lower hU hD hF1 hG1 hFb hGb hFG with
    ⟨_, hW⟩ | ⟨U', hW, hUU'⟩ | ⟨D', hW, hDD'⟩
  · exact Or.inl hW
  · exact Or.inr (Or.inl ⟨U', hW, ⟨F, G, hF1, hG1, hFb, hGb, hUU'⟩⟩)
  · exact Or.inr (Or.inr ⟨D', hW, ⟨F, G, hF1, hG1, hFb, hGb, hDD'⟩⟩)

/-! ### Preservation of upper and lower primality under `WordEquiv` (`prime-equiv`) -/

private lemma isBalanced_of_relatedBySwap {X Y : BalancedWord}
    (hX : IsBalanced X) (hswap : RelatedBySwap X Y) : IsBalanced Y := by
  obtain ⟨F, G, _, _, hFb, hGb, W₁, W₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hswap
  · simp only [isBalanced_iff_wordWeight_eq_zero, wordWeight_mul] at hX ⊢
    omega
  · simp only [isBalanced_iff_wordWeight_eq_zero, wordWeight_mul] at hX ⊢
    omega

private lemma isBalanced_of_swapSeq {X Y : BalancedWord}
    (hX : IsBalanced X) (hseq : SwapSeq X Y) : IsBalanced Y := by
  induction hseq with
  | refl => exact hX
  | tail _ hbc ih => exact isBalanced_of_relatedBySwap ih hbc

private lemma count_zero_elevationMultiset_eq_two_add {W : BalancedWord}
    (hbal : IsBalanced W) (hlen : 2 ≤ wordLen W) :
    Multiset.count 0 (elevationMultiset W) =
      2 + List.count 0 ((List.range (wordLen W - 1)).map (fun i ↦ elevation W (i + 1))) := by
  set n := wordLen W - 1
  have hn_eq : wordLen W + 1 = (n + 1) + 1 := by omega
  have hrange : List.range (wordLen W + 1) = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by
    rw [hn_eq, List.range_succ, List.range_succ_eq_map]
  have hseq : elevationSeq W =
      0 :: (List.range n).map (fun i ↦ elevation W (i + 1)) ++ [0] := by
    rw [elevationSeq_def, hrange]
    simp only [List.map_cons, List.map_append, List.map_map, elevation_zero]
    have hend : elevation W (n + 1) = 0 := by
      have hnw : n + 1 = wordLen W := by omega
      rw [hnw]
      exact elevation_eq_zero_of_isBalanced hbal
    rw [hend]
    rfl
  have hcnt_nil : List.count (0 : ℤ) [] = 0 := rfl
  rw [elevationMultiset_def, hseq, Multiset.coe_count, List.count_append, List.count_cons_self,
    List.count_cons_self, hcnt_nil]
  omega

/-- Every word equivalent to an upper prime `U` is an upper prime of the same length. -/
theorem wordEquiv_class_isUpperPrime {U W : BalancedWord}
    (hU : IsUpperPrime U) (hUW : WordEquiv U W) :
    IsUpperPrime W ∧ wordLen W = wordLen U := by
  have hWbal : IsBalanced W :=
    isBalanced_of_swapSeq hU.1.2.1 ((wordEquiv_iff_swapSeq U W).mp hUW)
  have hEM : elevationMultiset U = elevationMultiset W :=
    elevationMultiset_eq_of_wordEquiv hUW
  have hlen : wordLen W = wordLen U := by
    have hcard := congrArg Multiset.card hEM
    simp only [elevationMultiset_def, elevationSeq_def, Multiset.coe_card, List.length_map,
      List.length_range] at hcard
    omega
  have hUlen : 2 ≤ wordLen U := two_le_wordLen_of_isPrime hU.1
  have hWlen : 2 ≤ wordLen W := by omega
  have hUzero :
      List.count 0 ((List.range (wordLen U - 1)).map (fun i ↦ elevation U (i + 1))) = 0 := by
    rw [List.count_eq_zero, List.mem_map]
    rintro ⟨i, hi, he0⟩
    rw [List.mem_range] at hi
    have hpos :=
      pos_elevation_of_isUpperPrime hU (by omega : 1 ≤ i + 1) (by omega : i + 1 < wordLen U)
    omega
  have hWzero :
      List.count 0 ((List.range (wordLen W - 1)).map (fun i ↦ elevation W (i + 1))) = 0 := by
    have hcnt := congrArg (Multiset.count 0) hEM
    rw [count_zero_elevationMultiset_eq_two_add hU.1.2.1 hUlen,
      count_zero_elevationMultiset_eq_two_add hWbal hWlen, hUzero] at hcnt
    omega
  have hWprime : IsPrime W := by
    rw [isPrime_iff_elevation_ne_zero hWbal hWlen]
    intro k hk1 hk2 he0
    have hk_mem : k - 1 ∈ List.range (wordLen W - 1) := List.mem_range.mpr (by omega)
    have hmap_mem : 0 ∈ (List.range (wordLen W - 1)).map (fun i ↦ elevation W (i + 1)) := by
      refine List.mem_map.mpr ⟨k - 1, hk_mem, ?_⟩
      have hk_eq : (k - 1) + 1 = k := by omega
      rwa [hk_eq]
    exact (List.count_eq_zero.mp hWzero) hmap_mem
  refine ⟨?_, hlen⟩
  rcases isUpperPrime_or_isLowerPrime hWprime with hWu | hWl
  · exact hWu
  · exfalso
    have h1mem : elevation U 1 ∈ elevationMultiset U := by
      rw [elevationMultiset_def, elevationSeq_def, Multiset.mem_coe, List.mem_map]
      exact ⟨1, List.mem_range.mpr (by omega), rfl⟩
    rw [hEM, elevationMultiset_def, elevationSeq_def, Multiset.mem_coe, List.mem_map] at h1mem
    obtain ⟨j, hj, hj_eq⟩ := h1mem
    rw [List.mem_range] at hj
    have hpos1 : 0 < elevation U 1 := pos_elevation_of_isUpperPrime hU le_rfl (by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [elevation_zero] at hj_eq
      omega
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
      · have hnegj := neg_elevation_of_isLowerPrime hWl hj_pos hj_lt
        omega
      · rw [elevation_eq_zero_of_isBalanced hWbal] at hj_eq
        omega

private lemma relatedBySwap_flipWord {X Y : BalancedWord} (h : RelatedBySwap X Y) :
    RelatedBySwap (flipWord X) (flipWord Y) := by
  obtain ⟨F, G, hF1, hG1, hFb, hGb, W₁, W₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · refine ⟨flipWord F, flipWord G,
      fun h0 ↦ hF1 (by simpa using congrArg flipWord h0),
      fun h0 ↦ hG1 (by simpa using congrArg flipWord h0),
      (isBalanced_flipWord F).mpr hFb, (isBalanced_flipWord G).mpr hGb,
      flipWord W₁, flipWord W₂, Or.inl ⟨by simp [mul_assoc], by simp [mul_assoc]⟩⟩
  · refine ⟨flipWord F, flipWord G,
      fun h0 ↦ hF1 (by simpa using congrArg flipWord h0),
      fun h0 ↦ hG1 (by simpa using congrArg flipWord h0),
      (isBalanced_flipWord F).mpr hFb, (isBalanced_flipWord G).mpr hGb,
      flipWord W₁, flipWord W₂, Or.inr ⟨by simp [mul_assoc], by simp [mul_assoc]⟩⟩

private lemma wordEquiv_flipWord {X Y : BalancedWord} (h : WordEquiv X Y) :
    WordEquiv (flipWord X) (flipWord Y) := by
  rw [wordEquiv_iff_swapSeq] at h ⊢
  exact Relation.ReflTransGen.lift flipWord (fun _ _ ↦ relatedBySwap_flipWord) _ _ h

/-- Every word equivalent to a lower prime `D` is a lower prime of the same length. -/
theorem wordEquiv_class_isLowerPrime {D W : BalancedWord}
    (hD : IsLowerPrime D) (hDW : WordEquiv D W) :
    IsLowerPrime W ∧ wordLen W = wordLen D := by
  have hU : IsUpperPrime (flipWord D) := (isLowerPrime_iff_isUpperPrime_flipWord D).mp hD
  obtain ⟨hWu, hlen⟩ := wordEquiv_class_isUpperPrime hU (wordEquiv_flipWord hDW)
  rw [← isLowerPrime_iff_isUpperPrime_flipWord] at hWu
  rw [wordLen_flipWord, wordLen_flipWord] at hlen
  exact ⟨hWu, hlen⟩

/-! ### Mutual exclusion, overlap characterization, and Erratum 1 for `insidelemma` -/

/-- If `U` is an upper prime and `D` is a lower prime, then `D * U` cannot equal `U' * D` for any
`U'` related to `U` by a swap. -/
theorem not_eq_lower_mul_upper_of_exists_upper_swap {U D : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D) :
    ¬ ∃ U' : BalancedWord, D * U = U' * D ∧ RelatedBySwap U U' := by
  rintro ⟨U', heq, hswap⟩
  have hU' : IsUpperPrime U' :=
    (wordEquiv_class_isUpperPrime hU ((wordEquiv_iff_swapSeq U U').mpr (swapSeq_single hswap))).1
  exact lower_mul_ne_upper_mul hD hU' heq

/-- If `U` is an upper prime and `D` is a lower prime, then `D * U` cannot equal `U * D'` for any
`D'` related to `D` by a swap. -/
theorem not_eq_lower_mul_upper_of_exists_lower_swap {U D : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D) :
    ¬ ∃ D' : BalancedWord, D * U = U * D' ∧ RelatedBySwap D D' := by
  rintro ⟨D', heq, _⟩
  exact lower_mul_ne_upper_mul hD hU heq

/-- For any `U, D, W`, the second and third cases of `relatedBySwap_upper_mul_lower` hold
simultaneously if and only if `W = U * D` and both `U` and `D` possess self-commuting swaps. -/
theorem relatedBySwap_upper_mul_lower_overlap_iff {U D W : BalancedWord} :
    ((∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
     (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D')) ↔
    (W = U * D ∧ RelatedBySwap U U ∧ RelatedBySwap D D) := by
  constructor
  · rintro ⟨⟨U', rfl, hUU'⟩, ⟨D', heq, hDD'⟩⟩
    have hlen : U'.toList.length = U.toList.length := by
      simp only [← wordLen_def]
      exact (wordLen_eq_of_relatedBySwap hUU').symm
    have hlist : U'.toList ++ D.toList = U.toList ++ D'.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
    obtain ⟨hU_l, hD_l⟩ := List.append_inj hlist hlen
    obtain rfl : U' = U := FreeMonoid.ext hU_l
    obtain rfl : D = D' := FreeMonoid.ext hD_l
    exact ⟨rfl, hUU', hDD'⟩
  · rintro ⟨rfl, hUU, hDD⟩
    exact ⟨⟨U, rfl, hUU⟩, ⟨D, rfl, hDD⟩⟩

/-- When `W ≠ U * D`, the three outcomes of `relatedBySwap_upper_mul_lower` are mutually
exclusive. -/
theorem relatedBySwap_upper_mul_lower_trichotomy_of_ne {U D W : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D)
    (hswap : RelatedBySwap (U * D) W) (hne : W ≠ U * D) :
    (W = D * U ∧
      ¬ (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
      ¬ (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D')) ∨
    (W ≠ D * U ∧
      (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
      ¬ (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D')) ∨
    (W ≠ D * U ∧
      ¬ (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
      (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D')) := by
  have hno_overlap :
      ¬ ((∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
         (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D')) := by
    rw [relatedBySwap_upper_mul_lower_overlap_iff]
    rintro ⟨rfl, _⟩
    exact hne rfl
  rcases relatedBySwap_upper_mul_lower hU hD hswap with rfl | h2 | h3
  · exact Or.inl ⟨rfl,
      not_eq_lower_mul_upper_of_exists_upper_swap hU hD,
      not_eq_lower_mul_upper_of_exists_lower_swap hU hD⟩
  · refine Or.inr (Or.inl ⟨?_, h2, fun h3 ↦ hno_overlap ⟨h2, h3⟩⟩)
    rintro rfl
    exact not_eq_lower_mul_upper_of_exists_upper_swap hU hD h2
  · refine Or.inr (Or.inr ⟨?_, fun h2 ↦ hno_overlap ⟨h2, h3⟩, h3⟩)
    rintro rfl
    exact not_eq_lower_mul_upper_of_exists_lower_swap hU hD h3

/-- Witness showing that cases (ii) and (iii) of `relatedBySwap_upper_mul_lower` can overlap when
`W = U * D`: taking `U = R(RL)(RLRL)L`, `D = L(LR)(LRLR)R`, and `W = U * D`, both `U` and `D`
possess self-commuting swaps (`(RL, RLRL)` inside `U` and `(LR, LRLR)` inside `D`), so
`RelatedBySwap (U * D) W` holds while both `W = U' * D` (`U' = U`) and `W = U * D'` (`D' = D`)
hold simultaneously. -/
theorem erratum_insidelemma_counterexample :
    ∃ U D W : BalancedWord,
      IsUpperPrime U ∧ IsLowerPrime D ∧ IsBalanced W ∧ RelatedBySwap (U * D) W ∧
      (∃ U' : BalancedWord, W = U' * D ∧ RelatedBySwap U U') ∧
      (∃ D' : BalancedWord, W = U * D' ∧ RelatedBySwap D D') := by
  let U : BalancedWord :=
    wordR * wordR * wordL * wordR * wordL * wordR * wordL * wordL
  let D : BalancedWord :=
    wordL * wordL * wordR * wordL * wordR * wordL * wordR * wordR
  have hU : IsUpperPrime U := by decide
  have hD : IsLowerPrime D := by decide
  have hUU : RelatedBySwap U U :=
    ⟨wordR * wordL, wordR * wordL * wordR * wordL,
      ne_one_of_wordLen_pos (by simp), ne_one_of_wordLen_pos (by simp),
      by decide, by decide,
      ⟨wordR, wordL, Or.inl ⟨by simp [U, mul_assoc], by simp [U, mul_assoc]⟩⟩⟩
  have hDD : RelatedBySwap D D :=
    ⟨wordL * wordR, wordL * wordR * wordL * wordR,
      ne_one_of_wordLen_pos (by simp), ne_one_of_wordLen_pos (by simp),
      by decide, by decide,
      ⟨wordL, wordR, Or.inl ⟨by simp [D, mul_assoc], by simp [D, mul_assoc]⟩⟩⟩
  exact ⟨U, D, U * D, hU, hD, isBalanced_mul_of hU.1.2.1 hD.1.2.1,
    relatedBySwap_mul_right hUU D, ⟨U, rfl, hUU⟩, ⟨D, rfl, hDD⟩⟩

/-! ### Generating-set criterion (`either`) -/

private lemma sub_mem_span_of_swapSeqUpperLower_lt {Sstar : Set FreeLRAlgebra} (n : ℕ)
    (ih : ∀ U D : BalancedWord, IsUpperPrime U → IsLowerPrime D →
      wordLen (U * D) < n →
      wordToAlg (U * D) - wordToAlg (D * U) ∈ TwoSidedIdeal.span Sstar)
    {X Y : BalancedWord} (hseq : SwapSeqUpperLower X Y) (hlen : wordLen X < n) :
    wordToAlg X - wordToAlg Y ∈ TwoSidedIdeal.span Sstar := by
  set J := TwoSidedIdeal.span Sstar
  induction hseq with
  | refl =>
    rw [sub_self]
    exact J.zero_mem
  | @tail b c hab hbc ih_seq =>
    obtain ⟨U, D, hU, hD, hUD⟩ := hbc
    have hlt : wordLen (U * D) < n := by
      have hxb : wordLen X = wordLen b := wordLen_eq_of_swapSeqUpperLower hab
      obtain ⟨W₁, W₂, ⟨h_eq, _⟩ | ⟨h_eq, _⟩⟩ := hUD
      · have hw := congrArg wordLen h_eq
        simp only [wordLen_mul] at hw hxb ⊢
        omega
      · have hw := congrArg wordLen h_eq
        simp only [wordLen_mul] at hw hxb ⊢
        omega
    have hgen : wordToAlg (U * D) - wordToAlg (D * U) ∈ J := ih U D hU hD hlt
    have hbc_mem : wordToAlg b - wordToAlg c ∈ J := by
      obtain ⟨W₁, W₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hUD
      · have hid : wordToAlg (W₁ * U * D * W₂) - wordToAlg (W₁ * D * U * W₂) =
            wordToAlg W₁ * (wordToAlg (U * D) - wordToAlg (D * U)) * wordToAlg W₂ := by
          simp only [wordToAlg_mul, mul_sub, sub_mul, mul_assoc]
        rw [hid]
        exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hgen)
      · have hid : wordToAlg (W₁ * D * U * W₂) - wordToAlg (W₁ * U * D * W₂) =
            -(wordToAlg W₁ * (wordToAlg (U * D) - wordToAlg (D * U)) * wordToAlg W₂) := by
          simp only [wordToAlg_mul, mul_sub, sub_mul, mul_assoc, neg_sub]
        rw [hid]
        exact J.neg_mem (J.mul_mem_right _ _ (J.mul_mem_left _ _ hgen))
    have hadd := J.add_mem ih_seq hbc_mem
    rwa [sub_add_sub_cancel] at hadd

/-- A subset `Sstar` of `balancedCommSet` generates `balancedIdeal` if and only if for every
upper prime `U` and lower prime `D`, there exist equivalent words `U' ~ U` and `D' ~ D` such
that either `U'D' - D'U' ∈ Sstar` or `D'U' - U'D' ∈ Sstar`. -/
theorem span_eq_balancedIdeal_iff_exists_comm {Sstar : Set FreeLRAlgebra}
    (hS : Sstar ⊆ balancedCommSet) :
    TwoSidedIdeal.span Sstar = balancedIdeal ↔
      ∀ U D : BalancedWord, IsUpperPrime U → IsLowerPrime D →
        ∃ U' D' : BalancedWord, WordEquiv U U' ∧ WordEquiv D D' ∧
          (wordToAlg (U' * D') - wordToAlg (D' * U') ∈ Sstar ∨
           wordToAlg (D' * U') - wordToAlg (U' * D') ∈ Sstar) := by
  constructor
  · intro hspan U D hU hD
    let ι := { p : BalancedWord × BalancedWord //
      p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ IsBalanced p.1 ∧ IsBalanced p.2 ∧
      wordToAlg (p.1 * p.2) - wordToAlg (p.2 * p.1) ∈ Sstar }
    let F : ι → BalancedWord := fun i ↦ i.1.1
    let G : ι → BalancedWord := fun i ↦ i.1.2
    have hrange :
        Sstar = Set.range fun i : ι ↦ wordToAlg (F i * G i) - wordToAlg (G i * F i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨F', G', hF1, hG1, hFb, hGb, rfl⟩ := hS hx
        exact ⟨⟨(F', G'), hF1, hG1, hFb, hGb, hx⟩, rfl⟩
      · rintro ⟨⟨⟨F', G'⟩, _, _, _, _, hx⟩, rfl⟩
        exact hx
    have hmem : wordToAlg (U * D) - wordToAlg (D * U) ∈
        TwoSidedIdeal.span
          (Set.range fun i : ι ↦ wordToAlg (F i * G i) - wordToAlg (G i * F i)) := by
      rw [← hrange, hspan, balancedIdeal_eq_span]
      exact TwoSidedIdeal.subset_span ⟨U, D, hU.1.1, hD.1.1, hU.1.2.1, hD.1.2.1, rfl⟩
    have hseq : SwapSeqOf F G (U * D) (D * U) :=
      (ideal_mem_sub_iff_swapSeqOf F G (U * D) (D * U)).mp hmem
    have hinv : ∀ X : BalancedWord, SwapSeqOf F G (U * D) X →
        (∃ U' D' : BalancedWord, WordEquiv U U' ∧ WordEquiv D D' ∧ X = U' * D') ∨
        (∃ U' D' : BalancedWord, WordEquiv U U' ∧ WordEquiv D D' ∧
          (wordToAlg (U' * D') - wordToAlg (D' * U') ∈ Sstar ∨
           wordToAlg (D' * U') - wordToAlg (U' * D') ∈ Sstar)) := by
      intro X hUX
      induction hUX with
      | refl =>
        exact Or.inl ⟨U, D, wordEquiv_refl U, wordEquiv_refl D, rfl⟩
      | tail _ hbc ih =>
        rcases ih with ⟨U', D', hUU', hDD', rfl⟩ | hright
        · obtain ⟨⟨⟨F', G'⟩, hF1, hG1, hFb, hGb, hFG_mem⟩, hswap⟩ := hbc
          have hU' : IsUpperPrime U' := (wordEquiv_class_isUpperPrime hU hUU').1
          have hD' : IsLowerPrime D' := (wordEquiv_class_isLowerPrime hD hDD').1
          rcases relatedBySwapOf_upper_mul_lower hU' hD' hF1 hG1 hFb hGb hswap with
            ⟨⟨hFU, hGD⟩ | ⟨hFD, hGU⟩, _⟩ | ⟨U'', rfl, hU_sw⟩ | ⟨D'', rfl, hD_sw⟩
          · rw [hFU, hGD] at hFG_mem
            exact Or.inr ⟨U', D', hUU', hDD', Or.inl hFG_mem⟩
          · rw [hFD, hGU] at hFG_mem
            exact Or.inr ⟨U', D', hUU', hDD', Or.inr hFG_mem⟩
          · have hU'U'' : WordEquiv U' U'' :=
              (wordEquiv_iff_swapSeq U' U'').mpr
                (swapSeq_single ⟨F', G', hF1, hG1, hFb, hGb, hU_sw⟩)
            exact Or.inl ⟨U'', D', wordEquiv_trans hUU' hU'U'', hDD', rfl⟩
          · have hD'D'' : WordEquiv D' D'' :=
              (wordEquiv_iff_swapSeq D' D'').mpr
                (swapSeq_single ⟨F', G', hF1, hG1, hFb, hGb, hD_sw⟩)
            exact Or.inl ⟨U', D'', hUU', wordEquiv_trans hDD' hD'D'', rfl⟩
        · exact Or.inr hright
    rcases hinv (D * U) hseq with ⟨U', D', hUU', hDD', heq⟩ | hright
    · exfalso
      have hU' : IsUpperPrime U' := (wordEquiv_class_isUpperPrime hU hUU').1
      exact lower_mul_ne_upper_mul hD hU' heq
    · exact hright
  · intro hex
    apply le_antisymm
    · rw [balancedIdeal_eq_span, TwoSidedIdeal.span_le]
      exact hS.trans TwoSidedIdeal.subset_span
    · rw [← span_upperLowerCommSet_eq_balancedIdeal, TwoSidedIdeal.span_le]
      have hgen : ∀ n : ℕ, ∀ U D : BalancedWord, IsUpperPrime U → IsLowerPrime D →
          wordLen (U * D) = n →
          wordToAlg (U * D) - wordToAlg (D * U) ∈ TwoSidedIdeal.span Sstar := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro U D hU hD hn
          obtain ⟨U', D', hUU', hDD', hmem'⟩ := hex U D hU hD
          set J := TwoSidedIdeal.span Sstar
          have hU'D'_mem : wordToAlg (U' * D') - wordToAlg (D' * U') ∈ J := by
            rcases hmem' with h1 | h2
            · exact TwoSidedIdeal.subset_span h1
            · rw [← neg_sub]
              exact J.neg_mem (TwoSidedIdeal.subset_span h2)
          have hU_len : wordLen U < n := by
            have hD2 : 2 ≤ wordLen D := two_le_wordLen_of_isPrime hD.1
            rw [← hn, wordLen_mul]
            omega
          have hD_len : wordLen D < n := by
            have hU2 : 2 ≤ wordLen U := two_le_wordLen_of_isPrime hU.1
            rw [← hn, wordLen_mul]
            omega
          have hUU'_mem : wordToAlg U - wordToAlg U' ∈ J :=
            sub_mem_span_of_swapSeqUpperLower_lt n
              (fun A B hA hB hAB ↦ ih (wordLen (A * B)) hAB A B hA hB rfl)
              ((wordEquiv_iff_swapSeqUpperLower U U').mp hUU') hU_len
          have hDD'_mem : wordToAlg D - wordToAlg D' ∈ J :=
            sub_mem_span_of_swapSeqUpperLower_lt n
              (fun A B hA hB hAB ↦ ih (wordLen (A * B)) hAB A B hA hB rfl)
              ((wordEquiv_iff_swapSeqUpperLower D D').mp hDD') hD_len
          have hstep1 : wordToAlg (U * D) - wordToAlg (U' * D') ∈ J := by
            have hid : wordToAlg (U * D) - wordToAlg (U' * D') =
                (wordToAlg U - wordToAlg U') * wordToAlg D +
                wordToAlg U' * (wordToAlg D - wordToAlg D') := by
              simp only [wordToAlg_mul, mul_sub, sub_mul]
              abel
            rw [hid]
            exact J.add_mem (J.mul_mem_right _ _ hUU'_mem) (J.mul_mem_left _ _ hDD'_mem)
          have hstep3 : wordToAlg (D' * U') - wordToAlg (D * U) ∈ J := by
            have hid : wordToAlg (D' * U') - wordToAlg (D * U) =
                (wordToAlg D' - wordToAlg D) * wordToAlg U' +
                wordToAlg D * (wordToAlg U' - wordToAlg U) := by
              simp only [wordToAlg_mul, mul_sub, sub_mul]
              abel
            rw [hid]
            have hD'D : wordToAlg D' - wordToAlg D ∈ J := by
              rw [← neg_sub]
              exact J.neg_mem hDD'_mem
            have hU'U : wordToAlg U' - wordToAlg U ∈ J := by
              rw [← neg_sub]
              exact J.neg_mem hUU'_mem
            exact J.add_mem (J.mul_mem_right _ _ hD'D) (J.mul_mem_left _ _ hU'U)
          have htot := J.add_mem (J.add_mem hstep1 hU'D'_mem) hstep3
          rwa [sub_add_sub_cancel, sub_add_sub_cancel] at htot
      rintro x ⟨U, D, hU, hD, rfl⟩
      exact hgen (wordLen (U * D)) U D hU hD rfl

/-! ### Prime equivalence classes and minimal generating sets (`minimal`) -/

/-- Setoid on upper primes induced by `WordEquiv`. -/
def upperPrimeSetoid : Setoid { U : BalancedWord // IsUpperPrime U } where
  r U₁ U₂ := WordEquiv U₁.1 U₂.1
  iseqv := ⟨fun U ↦ wordEquiv_refl U.1, fun h ↦ wordEquiv_symm h,
    fun h₁ h₂ ↦ wordEquiv_trans h₁ h₂⟩

/-- The set `Υ` of equivalence classes of upper primes modulo `WordEquiv`. -/
abbrev UpperPrimeClass := Quotient upperPrimeSetoid

/-- Setoid on lower primes induced by `WordEquiv`. -/
def lowerPrimeSetoid : Setoid { D : BalancedWord // IsLowerPrime D } where
  r D₁ D₂ := WordEquiv D₁.1 D₂.1
  iseqv := ⟨fun D ↦ wordEquiv_refl D.1, fun h ↦ wordEquiv_symm h,
    fun h₁ h₂ ↦ wordEquiv_trans h₁ h₂⟩

/-- The set `Λ` of equivalence classes of lower primes modulo `WordEquiv`. -/
abbrev LowerPrimeClass := Quotient lowerPrimeSetoid

/-- The minimal generating set `S'''` of `balancedIdeal` determined by representative sections
`Urep` for `UpperPrimeClass` and `Drep` for `LowerPrimeClass`. -/
def minimalGenSet
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D }) :
    Set FreeLRAlgebra :=
  { x | ∃ (υ : UpperPrimeClass) (μ : LowerPrimeClass),
    x = wordToAlg ((Urep υ).1 * (Drep μ).1) - wordToAlg ((Drep μ).1 * (Urep υ).1) }

/-- Unfolding lemma for `minimalGenSet`. -/
theorem minimalGenSet_def
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D }) :
    minimalGenSet Urep Drep =
      { x | ∃ (υ : UpperPrimeClass) (μ : LowerPrimeClass),
        x = wordToAlg ((Urep υ).1 * (Drep μ).1) - wordToAlg ((Drep μ).1 * (Urep υ).1) } :=
  rfl

/-- Membership characterization for `minimalGenSet`. -/
theorem mem_minimalGenSet_iff
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D })
    {x : FreeLRAlgebra} :
    x ∈ minimalGenSet Urep Drep ↔
      ∃ (υ : UpperPrimeClass) (μ : LowerPrimeClass),
        x = wordToAlg ((Urep υ).1 * (Drep μ).1) - wordToAlg ((Drep μ).1 * (Urep υ).1) :=
  Iff.rfl

/-- Every element of `minimalGenSet Urep Drep` lies in `balancedCommSet`. -/
theorem minimalGenSet_subset_balancedCommSet
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D }) :
    minimalGenSet Urep Drep ⊆ balancedCommSet := by
  rintro x ⟨υ, μ, rfl⟩
  exact ⟨(Urep υ).1, (Drep μ).1, (Urep υ).2.1.1, (Drep μ).2.1.1,
    (Urep υ).2.1.2.1, (Drep μ).2.1.2.1, rfl⟩

/-- Every element of `minimalGenSet Urep Drep` lies in `upperLowerCommSet`. -/
theorem minimalGenSet_subset_upperLowerCommSet
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D }) :
    minimalGenSet Urep Drep ⊆ upperLowerCommSet := by
  rintro x ⟨υ, μ, rfl⟩
  exact ⟨(Urep υ).1, (Drep μ).1, (Urep υ).2, (Drep μ).2, rfl⟩

/-- For any representative sections `Urep` and `Drep`, `minimalGenSet Urep Drep` generates
`balancedIdeal`. -/
theorem span_minimalGenSet_eq_balancedIdeal
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (hUrep : Function.RightInverse Urep (Quotient.mk upperPrimeSetoid))
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D })
    (hDrep : Function.RightInverse Drep (Quotient.mk lowerPrimeSetoid)) :
    TwoSidedIdeal.span (minimalGenSet Urep Drep) = balancedIdeal := by
  rw [span_eq_balancedIdeal_iff_exists_comm (minimalGenSet_subset_balancedCommSet Urep Drep)]
  intro U D hU hD
  let υ : UpperPrimeClass := Quotient.mk upperPrimeSetoid ⟨U, hU⟩
  let μ : LowerPrimeClass := Quotient.mk lowerPrimeSetoid ⟨D, hD⟩
  have hUU' : WordEquiv U (Urep υ).1 :=
    Quotient.exact ((hUrep υ).symm : Quotient.mk upperPrimeSetoid ⟨U, hU⟩ =
      Quotient.mk upperPrimeSetoid (Urep υ))
  have hDD' : WordEquiv D (Drep μ).1 :=
    Quotient.exact ((hDrep μ).symm : Quotient.mk lowerPrimeSetoid ⟨D, hD⟩ =
      Quotient.mk lowerPrimeSetoid (Drep μ))
  exact ⟨(Urep υ).1, (Drep μ).1, hUU', hDD', Or.inl ⟨υ, μ, rfl⟩⟩

private lemma eq_of_sub_eq_sub_wordToAlg {A B C E : BalancedWord}
    (hAB : A ≠ B) (heq : wordToAlg A - wordToAlg B = wordToAlg C - wordToAlg E) :
    A = C ∧ B = E := by
  let b := FreeAlgebra.basisFreeMonoid ℂ BalancedLetter
  have hrepr : ∀ W : BalancedWord, b.repr (wordToAlg W) = Finsupp.single W (1 : ℂ) := by
    intro W
    rw [wordToAlg_eq_basisFreeMonoid, b.repr_self]
  have hA : b.repr (wordToAlg A - wordToAlg B) A = b.repr (wordToAlg C - wordToAlg E) A :=
    DFunLike.congr_fun (congrArg b.repr heq) A
  simp only [map_sub, hrepr, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply] at hA
  have h1 : (if B = A then (1 : ℂ) else 0) = 0 := by
    split_ifs with h
    · exact absurd h.symm hAB
    · rfl
  have hAC : A = C := by
    by_contra hneAC
    have h2 : (if C = A then (1 : ℂ) else 0) = 0 := by
      split_ifs with h
      · exact absurd h.symm hneAC
      · rfl
    rw [ite_true, h1, h2, sub_zero, zero_sub] at hA
    split_ifs at hA with hEA
    · have h2c : (2 : ℂ) = 0 := by
        calc (2 : ℂ) = 1 + 1 := one_add_one_eq_two.symm
          _ = -1 + 1 := congrArg (· + (1 : ℂ)) hA
          _ = 0 := neg_add_cancel 1
      exact two_ne_zero h2c
    · rw [neg_zero] at hA
      exact one_ne_zero hA
  subst hAC
  refine ⟨rfl, wordToAlg_injective ?_⟩
  have hsub := congrArg (wordToAlg A - ·) heq
  simpa only [sub_sub_cancel] using hsub

/-- Removing any single generator from `minimalGenSet Urep Drep` yields a set whose two-sided
ideal span is strictly smaller than `balancedIdeal`. -/
theorem not_span_minimalGenSet_sdiff_singleton_eq_balancedIdeal
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (hUrep : Function.RightInverse Urep (Quotient.mk upperPrimeSetoid))
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D })
    (hDrep : Function.RightInverse Drep (Quotient.mk lowerPrimeSetoid))
    {g : FreeLRAlgebra} (hg : g ∈ minimalGenSet Urep Drep) :
    TwoSidedIdeal.span (minimalGenSet Urep Drep \ {g}) ≠ balancedIdeal := by
  obtain ⟨υ₀, μ₀, rfl⟩ := hg
  set U₀ := (Urep υ₀).1
  set D₀ := (Drep μ₀).1
  set g₀ := wordToAlg (U₀ * D₀) - wordToAlg (D₀ * U₀)
  intro hspan
  have hsub : minimalGenSet Urep Drep \ {g₀} ⊆ balancedCommSet :=
    Set.sdiff_subset.trans (minimalGenSet_subset_balancedCommSet Urep Drep)
  obtain ⟨U', D', hU₀U', hD₀D', hmem⟩ :=
    (span_eq_balancedIdeal_iff_exists_comm hsub).mp hspan U₀ D₀ (Urep υ₀).2 (Drep μ₀).2
  have hU' : IsUpperPrime U' := (wordEquiv_class_isUpperPrime (Urep υ₀).2 hU₀U').1
  have hD' : IsLowerPrime D' := (wordEquiv_class_isLowerPrime (Drep μ₀).2 hD₀D').1
  rcases hmem with ⟨⟨υ, μ, heq⟩, hne⟩ | ⟨⟨υ, μ, heq⟩, _⟩
  · have hneq : U' * D' ≠ D' * U' := fun h ↦ lower_mul_ne_upper_mul hD' hU' h.symm
    obtain ⟨hprod1, _⟩ := eq_of_sub_eq_sub_wordToAlg hneq heq
    have hlist_eq : [U', D'] = [(Urep υ).1, (Drep μ).1] := by
      refine eq_of_prod_eq_of_forall_isPrime ?_ ?_ (by simpa using hprod1)
      · intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact hU'.1
        · exact hD'.1
      · intro P hP
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact (Urep υ).2.1
        · exact (Drep μ).2.1
    simp only [List.cons.injEq, and_true] at hlist_eq
    obtain ⟨hU'eq, hD'eq⟩ := hlist_eq
    have hυ : υ = υ₀ := by
      calc υ = Quotient.mk upperPrimeSetoid (Urep υ) := (hUrep υ).symm
        _ = Quotient.mk upperPrimeSetoid ⟨U', hU'⟩ := Quotient.sound (by
          change WordEquiv (Urep υ).1 U'
          rw [hU'eq])
        _ = Quotient.mk upperPrimeSetoid (Urep υ₀) := Quotient.sound (wordEquiv_symm hU₀U')
        _ = υ₀ := hUrep υ₀
    have hμ : μ = μ₀ := by
      calc μ = Quotient.mk lowerPrimeSetoid (Drep μ) := (hDrep μ).symm
        _ = Quotient.mk lowerPrimeSetoid ⟨D', hD'⟩ := Quotient.sound (by
          change WordEquiv (Drep μ).1 D'
          rw [hD'eq])
        _ = Quotient.mk lowerPrimeSetoid (Drep μ₀) := Quotient.sound (wordEquiv_symm hD₀D')
        _ = μ₀ := hDrep μ₀
    subst hυ hμ
    exact hne heq
  · have hneq : D' * U' ≠ U' * D' := lower_mul_ne_upper_mul hD' hU'
    obtain ⟨hprod, _⟩ := eq_of_sub_eq_sub_wordToAlg hneq heq
    exact lower_mul_ne_upper_mul hD' (Urep υ).2 hprod

/-- A subset `Sstar` of `balancedCommSet` is a minimal generating set of `balancedIdeal` if it
generates `balancedIdeal` and no proper subset of `Sstar` generates `balancedIdeal`. -/
def IsMinimalGeneratingSet (Sstar : Set FreeLRAlgebra) : Prop :=
  Sstar ⊆ balancedCommSet ∧
  TwoSidedIdeal.span Sstar = balancedIdeal ∧
  ∀ T : Set FreeLRAlgebra, T ⊂ Sstar → TwoSidedIdeal.span T ≠ balancedIdeal

/-- Unfolding lemma for `IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def (Sstar : Set FreeLRAlgebra) :
    IsMinimalGeneratingSet Sstar ↔
      Sstar ⊆ balancedCommSet ∧
      TwoSidedIdeal.span Sstar = balancedIdeal ∧
      ∀ T : Set FreeLRAlgebra, T ⊂ Sstar → TwoSidedIdeal.span T ≠ balancedIdeal :=
  Iff.rfl

/-- A generating subset `Sstar ⊆ balancedCommSet` is minimal if and only if removing any single
element from `Sstar` breaks generation of `balancedIdeal`. -/
theorem isMinimalGeneratingSet_iff_sdiff_singleton (Sstar : Set FreeLRAlgebra) :
    IsMinimalGeneratingSet Sstar ↔
      Sstar ⊆ balancedCommSet ∧
      TwoSidedIdeal.span Sstar = balancedIdeal ∧
      ∀ g ∈ Sstar, TwoSidedIdeal.span (Sstar \ {g}) ≠ balancedIdeal := by
  rw [isMinimalGeneratingSet_def]
  refine and_congr_right fun _ ↦
    and_congr_right fun hspan ↦ ⟨fun hmin g hg ↦ ?_, fun hsdiff T hT ↦ ?_⟩
  · exact hmin (Sstar \ {g}) (Set.sdiff_singleton_ssubset.mpr hg)
  · obtain ⟨_, g, hgS, hgT⟩ := Set.ssubset_iff_exists.mp hT
    have hle1 : TwoSidedIdeal.span T ≤ TwoSidedIdeal.span (Sstar \ {g}) :=
      TwoSidedIdeal.span_mono (Set.subset_sdiff_singleton hT.subset hgT)
    have hle2 : TwoSidedIdeal.span (Sstar \ {g}) ≤ TwoSidedIdeal.span Sstar :=
      TwoSidedIdeal.span_mono Set.sdiff_subset
    intro hTspan
    apply hsdiff g hgS
    apply le_antisymm
    · rwa [hspan] at hle2
    · rwa [hTspan] at hle1

/-- For any representative sections `Urep` and `Drep`, `minimalGenSet Urep Drep` is a minimal
generating set of `balancedIdeal`. -/
theorem minimalGenSet_isMinimalGeneratingSet
    (Urep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U })
    (hUrep : Function.RightInverse Urep (Quotient.mk upperPrimeSetoid))
    (Drep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D })
    (hDrep : Function.RightInverse Drep (Quotient.mk lowerPrimeSetoid)) :
    IsMinimalGeneratingSet (minimalGenSet Urep Drep) := by
  rw [isMinimalGeneratingSet_iff_sdiff_singleton]
  exact ⟨minimalGenSet_subset_balancedCommSet Urep Drep,
    span_minimalGenSet_eq_balancedIdeal Urep hUrep Drep hDrep,
    fun g hg ↦ not_span_minimalGenSet_sdiff_singleton_eq_balancedIdeal Urep hUrep Drep hDrep hg⟩

/-- Canonical choice of representative for each upper prime equivalence class via `Quotient.out`. -/
noncomputable def canonicalUpperRep : UpperPrimeClass → { U : BalancedWord // IsUpperPrime U } :=
  Quotient.out

/-- `canonicalUpperRep` is a right inverse to `Quotient.mk upperPrimeSetoid`. -/
theorem rightInverse_canonicalUpperRep :
    Function.RightInverse canonicalUpperRep (Quotient.mk upperPrimeSetoid) :=
  Quotient.out_eq

/-- Canonical choice of representative for each lower prime equivalence class via `Quotient.out`. -/
noncomputable def canonicalLowerRep : LowerPrimeClass → { D : BalancedWord // IsLowerPrime D } :=
  Quotient.out

/-- `canonicalLowerRep` is a right inverse to `Quotient.mk lowerPrimeSetoid`. -/
theorem rightInverse_canonicalLowerRep :
    Function.RightInverse canonicalLowerRep (Quotient.mk lowerPrimeSetoid) :=
  Quotient.out_eq

/-- The canonical minimal generating set of `balancedIdeal` obtained from `Quotient.out`
representatives. -/
noncomputable def canonicalMinimalGenSet : Set FreeLRAlgebra :=
  minimalGenSet canonicalUpperRep canonicalLowerRep

/-- Unfolding lemma for `canonicalMinimalGenSet`. -/
theorem canonicalMinimalGenSet_def :
    canonicalMinimalGenSet = minimalGenSet canonicalUpperRep canonicalLowerRep :=
  rfl

/-- `canonicalMinimalGenSet` generates `balancedIdeal`. -/
theorem span_canonicalMinimalGenSet_eq_balancedIdeal :
    TwoSidedIdeal.span canonicalMinimalGenSet = balancedIdeal :=
  span_minimalGenSet_eq_balancedIdeal
    canonicalUpperRep rightInverse_canonicalUpperRep
    canonicalLowerRep rightInverse_canonicalLowerRep

/-- `canonicalMinimalGenSet` is a minimal generating set of `balancedIdeal`. -/
theorem canonicalMinimalGenSet_isMinimalGeneratingSet :
    IsMinimalGeneratingSet canonicalMinimalGenSet :=
  minimalGenSet_isMinimalGeneratingSet
    canonicalUpperRep rightInverse_canonicalUpperRep
    canonicalLowerRep rightInverse_canonicalLowerRep

end Papers.arxiv_2305_00102
