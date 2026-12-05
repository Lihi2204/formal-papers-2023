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

public import Papers.arxiv_2305_00102.MinimalGeneratingSet
public import Papers.arxiv_2305_00102.ReducedWords

/-!
# The Reduction Algorithm, Minimal Representatives, and Section 6 Figures

This module formalizes the terminating leftmost `U * D ↦ D * U` reduction algorithm, proves
unambiguity of the leftmost `U * D` factor at any given start position, instantiates Section 5's
minimal generating set `S'''` (`minimalGenSet`) using the unique reduced/minimal alphabetical
representatives of Section 6, and verifies Figures `listupper`, `listlower`, and
`figurealmostcomplete` under standard Lean axioms.

## Main declarations

* `eq_of_isPrime_mul_eq`, `unique_upper_lower_at_start`: uniqueness of a prime factor and of an
  `upperPrime * lowerPrime` decomposition starting at a fixed index.
* `findLeftmostUD`, `reductionStep`, `reductionSeq`, `exists_isReduced_reductionSeq`,
  `reduceWord`, `isReduced_reduceWord`, `wordEquiv_reduceWord`, `reduceWord_eq_minWordEquivRep`:
  the leftmost `U * D ↦ D * U` reduction step, termination of the reduction sequence, and
  coincidence of `reduceWord X` with `minWordEquivRep X` on balanced words.
* `minUpperPrimeRep`, `minLowerPrimeRep`, `alphabeticalMinimalGenSet`,
  `alphabeticalMinimalGenSet_isMinimalGeneratingSet`: explicit choice of reduced/minimal
  alphabetical representatives for `UpperPrimeClass` and `LowerPrimeClass` and the resulting
  concrete minimal generating set of `balancedIdeal`.
* `instDecidableRelRelatedBySwap`, `example_upperPrimeClassesLE10`,
  `example_lowerPrimeClassesLE10`, `example_figurealmostcomplete_reductions`,
  `example_figurealmostcomplete_swapGraph`: decidability of swaps and verification of Figures
  `listupper`, `listlower`, and `figurealmostcomplete`.

## Source correspondence

Formalizes the second half of Section 6 ("Choosing representatives") of Erika Pirnes, "Minimal
relations for the balanced algebra" (`arXiv:2305.00102v1`), including the reduction algorithm,
its termination proposition, its connection to Section 5's minimal generating set `S'''`, and
Figures `listupper`, `listlower`, and `figurealmostcomplete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00102

/-! ### Unambiguity of leftmost `U * D` and the reduction algorithm -/

/-- If two prime words `P` and `Q` satisfy `P * A = Q * B`, then `P = Q` and `A = B`. -/
theorem eq_of_isPrime_mul_eq {P Q A B : BalancedWord} (hP : IsPrime P) (hQ : IsPrime Q)
    (heq : P * A = Q * B) : P = Q ∧ A = B := by
  have hlist : P.toList ++ A.toList = Q.toList ++ B.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
  have hno_lt : ∀ {X Y C D : BalancedWord}, IsPrime X → IsPrime Y →
      X.toList ++ C.toList = Y.toList ++ D.toList → ¬ wordLen X < wordLen Y := by
    intro X Y C D hX hY hl hlt
    have htake : Y.toList.take (wordLen X) = X.toList := by
      have h1 := congrArg (List.take (wordLen X)) hl
      rw [wordLen_def, List.take_left, ← wordLen_def,
        List.take_append_of_le_length (le_of_lt hlt)] at h1
      exact h1.symm
    let R := FreeMonoid.ofList (Y.toList.drop (wordLen X))
    have hYR : Y = X * R := by
      apply FreeMonoid.ext
      simp only [FreeMonoid.toList_mul, R]
      rw [← htake, List.take_append_drop]
    have hRlen : 0 < wordLen R := by
      have hlenY : wordLen Y = wordLen X + wordLen R := by rw [hYR, wordLen_mul]
      omega
    have hRbal : IsBalanced R := by
      rw [isBalanced_iff_wordWeight_eq_zero]
      have hwY : wordWeight Y = 0 := (isBalanced_iff_wordWeight_eq_zero Y).mp hY.2.1
      have hwX : wordWeight X = 0 := (isBalanced_iff_wordWeight_eq_zero X).mp hX.2.1
      rw [hYR, wordWeight_mul, hwX, zero_add] at hwY
      exact hwY
    exact hY.2.2 ⟨X, R, hX.1, ne_one_of_wordLen_pos hRlen, hX.2.1, hRbal, hYR⟩
  have hlen : wordLen P = wordLen Q :=
    le_antisymm (not_lt.mp (hno_lt hQ hP hlist.symm)) (not_lt.mp (hno_lt hP hQ hlist))
  have hPQ : P = Q := by
    apply FreeMonoid.ext
    have h1 := congrArg (List.take (wordLen P)) hlist
    rwa [wordLen_def, List.take_left, ← wordLen_def, hlen, wordLen_def, List.take_left] at h1
  subst hPQ
  exact ⟨rfl, FreeMonoid.ext (List.append_cancel_left hlist)⟩

/-- At any given start position `wordLen W₁ = wordLen W₁'`, a decomposition `W = W₁ * U * D * W₂`
with `U` an upper prime and `D` a lower prime is uniquely determined. -/
theorem unique_upper_lower_at_start {W₁ U D W₂ W₁' U' D' W₂' : BalancedWord}
    (hU : IsUpperPrime U) (hD : IsLowerPrime D)
    (hU' : IsUpperPrime U') (hD' : IsLowerPrime D')
    (hlen : wordLen W₁ = wordLen W₁')
    (heq : W₁ * U * D * W₂ = W₁' * U' * D' * W₂') :
    W₁ = W₁' ∧ U = U' ∧ D = D' ∧ W₂ = W₂' := by
  have hlist : W₁.toList ++ (U * (D * W₂)).toList = W₁'.toList ++ (U' * (D' * W₂')).toList := by
    have h1 := congrArg FreeMonoid.toList heq
    simpa only [FreeMonoid.toList_mul, List.append_assoc] using h1
  have hW₁ : W₁ = W₁' := by
    apply FreeMonoid.ext
    have htake := congrArg (List.take (wordLen W₁)) hlist
    rwa [wordLen_def, List.take_left, ← wordLen_def, hlen, wordLen_def, List.take_left] at htake
  subst hW₁
  have hrest : U * (D * W₂) = U' * (D' * W₂') :=
    FreeMonoid.ext (List.append_cancel_left hlist)
  obtain ⟨rfl, hrest2⟩ := eq_of_isPrime_mul_eq hU.1 hU'.1 hrest
  obtain ⟨rfl, rfl⟩ := eq_of_isPrime_mul_eq hD.1 hD'.1 hrest2
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Ordered list of index triples `(i, j, k)` with `i + 2 ≤ j`, `j + 2 ≤ k`, `k ≤ n`. -/
def allReductionTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun i ↦
    ((List.range (n + 1)).filter (i + 2 ≤ ·)).flatMap fun j ↦
      ((List.range (n + 1)).filter (j + 2 ≤ ·)).map fun k ↦ (i, j, k)

/-- Finds the leftmost triple `(i, j, k)` where `W[i..j)` is an upper prime and `W[j..k)` is a
lower prime. By `unique_upper_lower_at_start`, `j` and `k` are uniquely determined by `i`. -/
def findLeftmostUD (W : BalancedWord) : Option (ℕ × ℕ × ℕ) :=
  (allReductionTriples (wordLen W)).find? fun t ↦
    decide (IsUpperPrime (subwordSlice W t.1 t.2.1) ∧
      IsLowerPrime (subwordSlice W t.2.1 t.2.2))

private lemma mem_allReductionTriples_iff {n i j k : ℕ} :
    (i, j, k) ∈ allReductionTriples n ↔ i + 2 ≤ j ∧ j + 2 ≤ k ∧ k ≤ n := by
  simp only [allReductionTriples, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨by rintro ⟨i', hi', j', ⟨hj', hij⟩, k', ⟨hk', hjk⟩, rfl, rfl, rfl⟩; omega,
    fun ⟨hij, hjk, hkn⟩ ↦ ⟨i, by omega, j, ⟨by omega, hij⟩, k, ⟨by omega, hjk⟩, rfl, rfl, rfl⟩⟩

/-- Performs one step of the reduction algorithm: if `W` is not reduced, replaces the leftmost
subword `U * D` (with `U` upper prime and `D` lower prime) by `D * U`; otherwise returns `W`. -/
def reductionStep (W : BalancedWord) : BalancedWord :=
  match findLeftmostUD W with
  | none => W
  | some (i, j, k) =>
    FreeMonoid.ofList (W.toList.take i) *
      subwordSlice W j k * subwordSlice W i j *
      FreeMonoid.ofList (W.toList.drop k)

private lemma findLeftmostUD_eq_none_iff (W : BalancedWord) :
    findLeftmostUD W = none ↔ IsReduced W := by
  rw [findLeftmostUD, List.find?_eq_none, isReduced_def]; constructor
  · rintro h ⟨U, D, hU, hD, W₁, W₂, hW⟩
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
    have hfalse := h (i, j, k) (mem_allReductionTriples_iff.mpr ⟨by omega, by omega, hk_le⟩)
    simp [hU_eq, hD_eq, hU, hD] at hfalse
  · rintro h ⟨i, j, k⟩ hmem; obtain ⟨hij, hjk, _⟩ := mem_allReductionTriples_iff.mp hmem
    simp only [decide_eq_true_eq, not_and]; intro hU hD
    refine h ⟨subwordSlice W i j, subwordSlice W j k, hU, hD,
      FreeMonoid.ofList (W.toList.take i), FreeMonoid.ofList (W.toList.drop k), ?_⟩
    rw [mul_assoc, subwordSlice_mul_subwordSlice (by omega) (by omega),
      ← mul_assoc, mul_subwordSlice_mul (by omega)]

/-- `reductionStep` fixes reduced words. -/
theorem reductionStep_eq_self_of_isReduced {W : BalancedWord} (h : IsReduced W) :
    reductionStep W = W := by rw [reductionStep, (findLeftmostUD_eq_none_iff W).mpr h]

/-- If `W` is not reduced, `reductionStep W` is equivalent to `W` and strictly smaller
alphabetically. -/
theorem wordEquiv_and_lt_reductionStep {W : BalancedWord} (h : ¬ IsReduced W) :
    WordEquiv (reductionStep W) W ∧ reductionStep W < W := by
  have hne : findLeftmostUD W ≠ none := mt (findLeftmostUD_eq_none_iff W).mp h
  obtain ⟨⟨i, j, k⟩, hsome⟩ := Option.ne_none_iff_exists'.mp hne
  have hpred : IsUpperPrime (subwordSlice W i j) ∧ IsLowerPrime (subwordSlice W j k) := by
    simpa using List.find?_some hsome
  obtain ⟨hij, hjk, _⟩ := mem_allReductionTriples_iff.mp (List.mem_of_find?_eq_some hsome)
  have hW : FreeMonoid.ofList (W.toList.take i) * subwordSlice W i j * subwordSlice W j k *
      FreeMonoid.ofList (W.toList.drop k) = W := by
    calc FreeMonoid.ofList (W.toList.take i) * subwordSlice W i j * subwordSlice W j k *
          FreeMonoid.ofList (W.toList.drop k)
      _ = FreeMonoid.ofList (W.toList.take i) * (subwordSlice W i j * subwordSlice W j k) *
          FreeMonoid.ofList (W.toList.drop k) := by simp only [mul_assoc]
      _ = FreeMonoid.ofList (W.toList.take i) * subwordSlice W i k *
          FreeMonoid.ofList (W.toList.drop k) := by
        rw [subwordSlice_mul_subwordSlice (by omega) (by omega)]
      _ = W := mul_subwordSlice_mul (by omega)
  have hstep : reductionStep W =
      FreeMonoid.ofList (W.toList.take i) * subwordSlice W j k * subwordSlice W i j *
        FreeMonoid.ofList (W.toList.drop k) := by rw [reductionStep, hsome]
  have hred := wordEquiv_and_lt_of_lower_upper hpred.1 hpred.2
    (FreeMonoid.ofList (W.toList.take i)) (FreeMonoid.ofList (W.toList.drop k))
  rwa [← hstep, hW] at hred

/-- The sequence `X_0, X_1, ...` produced by iterating `reductionStep` starting from `X`. -/
def reductionSeq (X : BalancedWord) : ℕ → BalancedWord
  | 0 => X
  | n + 1 => reductionStep (reductionSeq X n)

/-- Every word in `reductionSeq X` is equivalent to `X`. -/
theorem wordEquiv_reductionSeq (X : BalancedWord) (n : ℕ) :
    WordEquiv X (reductionSeq X n) := by
  induction n with
  | zero => exact wordEquiv_refl X
  | succ n ih =>
    rw [reductionSeq]
    by_cases hred : IsReduced (reductionSeq X n)
    · rwa [reductionStep_eq_self_of_isReduced hred]
    · exact wordEquiv_trans ih (wordEquiv_symm (wordEquiv_and_lt_reductionStep hred).1)

/-- The reduction algorithm terminates: some iterate `reductionSeq X n` is reduced. -/
theorem exists_isReduced_reductionSeq (X : BalancedWord) :
    ∃ n : ℕ, IsReduced (reductionSeq X n) := by
  by_contra hnot; push Not at hnot
  have hlt_succ : ∀ n : ℕ, reductionSeq X (n + 1) < reductionSeq X n := fun n ↦
    (wordEquiv_and_lt_reductionStep (hnot n)).2
  have hlt : ∀ a b : ℕ, a < b → reductionSeq X b < reductionSeq X a := by
    intro a b hab; obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    induction d with
    | zero => exact hlt_succ a
    | succ d ih =>
      rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega]
      exact lt_trans (hlt_succ _) (ih (by omega))
  have hinj : Function.Injective (reductionSeq X) := by
    intro a b heq; rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd heq (ne_of_gt (hlt a b hab))
    · rfl
    · exact absurd heq.symm (ne_of_gt (hlt b a hba))
  exact ((finite_wordEquivClass X).subset
    (by rintro Y ⟨n, rfl⟩; exact wordEquiv_reductionSeq X n)).not_infinite
      (Set.infinite_range_of_injective hinj)

/-- Applies the reduction algorithm to `X`, returning the first reduced word in `reductionSeq X`. -/
def reduceWord (X : BalancedWord) : BalancedWord :=
  reductionSeq X (Nat.find (exists_isReduced_reductionSeq X))

/-- The output of `reduceWord X` is always reduced. -/
theorem isReduced_reduceWord (X : BalancedWord) : IsReduced (reduceWord X) :=
  Nat.find_spec (exists_isReduced_reductionSeq X)

/-- The output of `reduceWord X` is equivalent to `X`. -/
theorem wordEquiv_reduceWord (X : BalancedWord) : WordEquiv X (reduceWord X) :=
  wordEquiv_reductionSeq X (Nat.find (exists_isReduced_reductionSeq X))

/-- For any balanced word `X`, `reduceWord X` coincides with `minWordEquivRep X`. -/
theorem reduceWord_eq_minWordEquivRep {X : BalancedWord} (hX : IsBalanced X) :
    reduceWord X = minWordEquivRep X :=
  eq_minWordEquivRep_of_isReduced hX (wordEquiv_reduceWord X) (isReduced_reduceWord X)

/-- `reduceWord` acts as the identity on reduced words. -/
theorem reduceWord_eq_self_of_isReduced {W : BalancedWord} (h : IsReduced W) :
    reduceWord W = W := by
  have h0 : Nat.find (exists_isReduced_reductionSeq W) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (exists_isReduced_reductionSeq W) h)
  rw [reduceWord, h0, reductionSeq]

private lemma reductionSeq_succ_eq (W : BalancedWord) (k : ℕ) :
    reductionSeq W (k + 1) = reductionSeq (reductionStep W) k := by
  induction k with | zero => rfl | succ k ih => rw [reductionSeq, ih, reductionSeq]

/-- `reduceWord` is invariant under `reductionStep`. -/
theorem reduceWord_reductionStep (W : BalancedWord) :
    reduceWord (reductionStep W) = reduceWord W := by
  by_cases hred : IsReduced W
  · rw [reductionStep_eq_self_of_isReduced hred]
  · have hpos : 0 < Nat.find (exists_isReduced_reductionSeq W) := by
      by_contra hle; have hspec := Nat.find_spec (exists_isReduced_reductionSeq W)
      rw [show Nat.find (exists_isReduced_reductionSeq W) = 0 by omega, reductionSeq] at hspec
      exact hred hspec
    obtain ⟨k, hk⟩ : ∃ k, Nat.find (exists_isReduced_reductionSeq W) = k + 1 :=
      ⟨Nat.find (exists_isReduced_reductionSeq W) - 1, by omega⟩
    have hfind : Nat.find (exists_isReduced_reductionSeq (reductionStep W)) = k := by
      refine (Nat.find_eq_iff _).mpr ⟨?_, fun m hm hredm ↦ ?_⟩
      · have hspec := Nat.find_spec (exists_isReduced_reductionSeq W)
        rwa [hk, reductionSeq_succ_eq] at hspec
      · have hm1 : IsReduced (reductionSeq W (m + 1)) := by rw [reductionSeq_succ_eq]; exact hredm
        exact Nat.find_min (exists_isReduced_reductionSeq W) (by omega) hm1
    rw [reduceWord, hfind, reduceWord, hk, reductionSeq_succ_eq]

/-! ### Alphabetical minimal-word instantiation of Section 5's `minimalGenSet` -/

/-- The unique reduced (alphabetically minimal) representative of an upper-prime equivalence
class. -/
noncomputable def minUpperPrimeRep (υ : UpperPrimeClass) :
    { U : BalancedWord // IsUpperPrime U } :=
  Quotient.liftOn υ (fun u ↦ ⟨minWordEquivRep u.1, isUpperPrime_minWordEquivRep u.2⟩)
    fun _ _ h ↦ Subtype.ext (minWordEquivRep_eq_of_wordEquiv h)

/-- `minUpperPrimeRep` is a right inverse to `Quotient.mk upperPrimeSetoid`. -/
theorem rightInverse_minUpperPrimeRep :
    Function.RightInverse minUpperPrimeRep (Quotient.mk upperPrimeSetoid) := by
  intro υ
  refine Quotient.inductionOn υ fun u ↦ Quotient.sound ?_
  exact wordEquiv_symm (wordEquiv_minWordEquivRep u.1)

/-- Every representative selected by `minUpperPrimeRep` is reduced. -/
theorem isReduced_minUpperPrimeRep (υ : UpperPrimeClass) :
    IsReduced (minUpperPrimeRep υ).1 := by
  refine Quotient.inductionOn υ fun u ↦ ?_
  exact isReduced_minWordEquivRep u.1

/-- Applying `reduceWord` to any upper prime `U` computes the representative of `[U]` under
`minUpperPrimeRep`. -/
theorem reduceWord_eq_minUpperPrimeRep {U : BalancedWord} (hU : IsUpperPrime U) :
    reduceWord U = (minUpperPrimeRep (Quotient.mk upperPrimeSetoid ⟨U, hU⟩)).1 :=
  reduceWord_eq_minWordEquivRep hU.1.2.1

/-- The unique reduced (alphabetically minimal) representative of a lower-prime equivalence
class. -/
noncomputable def minLowerPrimeRep (μ : LowerPrimeClass) :
    { D : BalancedWord // IsLowerPrime D } :=
  Quotient.liftOn μ (fun d ↦ ⟨minWordEquivRep d.1, isLowerPrime_minWordEquivRep d.2⟩)
    fun _ _ h ↦ Subtype.ext (minWordEquivRep_eq_of_wordEquiv h)

/-- `minLowerPrimeRep` is a right inverse to `Quotient.mk lowerPrimeSetoid`. -/
theorem rightInverse_minLowerPrimeRep :
    Function.RightInverse minLowerPrimeRep (Quotient.mk lowerPrimeSetoid) := by
  intro μ
  refine Quotient.inductionOn μ fun d ↦ Quotient.sound ?_
  exact wordEquiv_symm (wordEquiv_minWordEquivRep d.1)

/-- Every representative selected by `minLowerPrimeRep` is reduced. -/
theorem isReduced_minLowerPrimeRep (μ : LowerPrimeClass) :
    IsReduced (minLowerPrimeRep μ).1 := by
  refine Quotient.inductionOn μ fun d ↦ ?_
  exact isReduced_minWordEquivRep d.1

/-- Applying `reduceWord` to any lower prime `D` computes the representative of `[D]` under
`minLowerPrimeRep`. -/
theorem reduceWord_eq_minLowerPrimeRep {D : BalancedWord} (hD : IsLowerPrime D) :
    reduceWord D = (minLowerPrimeRep (Quotient.mk lowerPrimeSetoid ⟨D, hD⟩)).1 :=
  reduceWord_eq_minWordEquivRep hD.1.2.1

/-- Explicit minimal generating set `S'''` of `balancedIdeal` formed by taking the unique
alphabetically minimal (reduced) representative of each upper-prime and lower-prime equivalence
class. -/
noncomputable def alphabeticalMinimalGenSet : Set FreeLRAlgebra :=
  minimalGenSet minUpperPrimeRep minLowerPrimeRep

/-- Unfolding lemma for `alphabeticalMinimalGenSet`. -/
theorem alphabeticalMinimalGenSet_def :
    alphabeticalMinimalGenSet = minimalGenSet minUpperPrimeRep minLowerPrimeRep :=
  rfl

/-- `alphabeticalMinimalGenSet` generates `balancedIdeal`. -/
theorem span_alphabeticalMinimalGenSet_eq_balancedIdeal :
    TwoSidedIdeal.span alphabeticalMinimalGenSet = balancedIdeal :=
  span_minimalGenSet_eq_balancedIdeal
    minUpperPrimeRep rightInverse_minUpperPrimeRep
    minLowerPrimeRep rightInverse_minLowerPrimeRep

/-- `alphabeticalMinimalGenSet` is a minimal generating set of `balancedIdeal`. -/
theorem alphabeticalMinimalGenSet_isMinimalGeneratingSet :
    IsMinimalGeneratingSet alphabeticalMinimalGenSet :=
  minimalGenSet_isMinimalGeneratingSet
    minUpperPrimeRep rightInverse_minUpperPrimeRep
    minLowerPrimeRep rightInverse_minLowerPrimeRep

/-! ### Concrete examples from Section 6 -/

/-- Decidability of `RelatedBySwap`. -/
instance instDecidableRelRelatedBySwap : DecidableRel RelatedBySwap :=
  fun X Y ↦
    let check : Prop :=
      wordLen X = wordLen Y ∧
        ∃ i < wordLen X + 1, X.toList.take i = Y.toList.take i ∧
          ∃ m < wordLen X + 1 - i, 2 ≤ m ∧ IsBalanced (subwordSlice X i (i + m)) ∧
            ∃ k < wordLen X + 1 - i - m, 2 ≤ k ∧
              IsBalanced (subwordSlice X (i + m) (i + m + k)) ∧
              Y = FreeMonoid.ofList (X.toList.take i) *
                subwordSlice X (i + m) (i + m + k) * subwordSlice X i (i + m) *
                FreeMonoid.ofList (X.toList.drop (i + m + k))
    let hiff : check ↔ RelatedBySwap X Y := by
      have hof : ∀ {W₁ F G W₂ : BalancedWord}, F ≠ 1 → G ≠ 1 → IsBalanced F → IsBalanced G →
          X = W₁ * F * G * W₂ → Y = W₁ * G * F * W₂ → check := by
        intro W₁ F G W₂ hF1 hG1 hFb hGb hX hY
        have hF_eq : subwordSlice X (wordLen W₁) (wordLen W₁ + wordLen F) = F :=
          subwordSlice_eq_of_mul (show X = W₁ * F * (G * W₂) by rw [hX, mul_assoc])
        have hG_eq : subwordSlice X (wordLen W₁ + wordLen F)
            (wordLen W₁ + wordLen F + wordLen G) = G := by
          have h := subwordSlice_eq_of_mul hX; rwa [wordLen_mul] at h
        refine ⟨by simp only [hX, hY, wordLen_mul]; omega,
          wordLen W₁, by rw [hX]; simp [wordLen_mul]; omega, ?_,
          wordLen F, by rw [hX]; simp [wordLen_mul]; omega,
          two_le_wordLen_of_isBalanced_ne_one hFb hF1, hF_eq.symm ▸ hFb,
          wordLen G, by rw [hX]; simp [wordLen_mul]; omega,
          two_le_wordLen_of_isBalanced_ne_one hGb hG1, hG_eq.symm ▸ hGb, ?_⟩
        · have h1 : X.toList = W₁.toList ++ (F.toList ++ G.toList ++ W₂.toList) := by
            rw [hX]; simp only [FreeMonoid.toList_mul, List.append_assoc]
          have h2 : Y.toList = W₁.toList ++ (G.toList ++ F.toList ++ W₂.toList) := by
            rw [hY]; simp only [FreeMonoid.toList_mul, List.append_assoc]
          rw [h1, h2, wordLen_def, List.take_left, List.take_left]
        · have htake : FreeMonoid.ofList (X.toList.take (wordLen W₁)) = W₁ := by
            apply FreeMonoid.ext; rw [hX]
            simp only [FreeMonoid.toList_mul, List.append_assoc, wordLen_def, List.take_left]
          have hdrop :
              FreeMonoid.ofList (X.toList.drop (wordLen W₁ + wordLen F + wordLen G)) = W₂ := by
            apply FreeMonoid.ext
            have h1 : X.toList = (W₁.toList ++ F.toList ++ G.toList) ++ W₂.toList := by
              rw [hX, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
            have hlen123 : (W₁.toList ++ F.toList ++ G.toList).length =
                wordLen W₁ + wordLen F + wordLen G := by simp [wordLen_def, add_assoc]
            rw [h1, ← hlen123, List.drop_left]
          rw [hF_eq, hG_eq, htake, hdrop, hY]
      constructor
      · rintro ⟨_, i, _, _, m, hm_lt, hm2, hFb, k, hk_lt, hk2, hGb, hY⟩
        have himk : i + m + k ≤ wordLen X := by omega
        refine ⟨subwordSlice X i (i + m), subwordSlice X (i + m) (i + m + k),
          ne_one_of_wordLen_pos (by rw [wordLen_subwordSlice (by omega) (by omega)]; omega),
          ne_one_of_wordLen_pos (by rw [wordLen_subwordSlice (by omega) himk]; omega),
          hFb, hGb, FreeMonoid.ofList (X.toList.take i),
          FreeMonoid.ofList (X.toList.drop (i + m + k)), Or.inl ⟨?_, hY⟩⟩
        have h1 := subwordSlice_mul_subwordSlice (W := X) (i := i) (j := i + m) (k := i + m + k)
          (by omega) (by omega)
        have h2 := mul_subwordSlice_mul (W := X) (i := i) (j := i + m + k) (by omega)
        nth_rw 1 [← h2, ← h1]; simp only [mul_assoc]
      · rintro ⟨F, G, hF1, hG1, hFb, hGb, W₁, W₂, ⟨hX, hY⟩ | ⟨hX, hY⟩⟩
        · exact hof hF1 hG1 hFb hGb hX hY
        · exact hof hG1 hF1 hGb hFb hX hY
    @decidable_of_iff _ _ hiff inferInstance

/-- The 16 equivalence classes of upper primes of length at most `10`, listed in alphabetical
order within each class. -/
def upperPrimeClassesLE10 : List (List BalancedWord) :=
  let w := FreeMonoid.ofList
  [ [w [.R, .L]], [w [.R, .R, .L, .L]], [w [.R, .R, .L, .R, .L, .L]],
    [w [.R, .R, .R, .L, .L, .L]], [w [.R, .R, .L, .R, .L, .R, .L, .L]],
    [w [.R, .R, .L, .R, .R, .L, .L, .L], w [.R, .R, .R, .L, .L, .R, .L, .L]],
    [w [.R, .R, .R, .L, .R, .L, .L, .L]], [w [.R, .R, .R, .R, .L, .L, .L, .L]],
    [w [.R, .R, .L, .R, .L, .R, .L, .R, .L, .L]],
    [w [.R, .R, .L, .R, .L, .R, .R, .L, .L, .L], w [.R, .R, .L, .R, .R, .L, .L, .R, .L, .L],
     w [.R, .R, .R, .L, .L, .R, .L, .R, .L, .L]],
    [w [.R, .R, .L, .R, .R, .L, .R, .L, .L, .L], w [.R, .R, .R, .L, .L, .R, .R, .L, .L, .L],
     w [.R, .R, .R, .L, .R, .L, .L, .R, .L, .L]],
    [w [.R, .R, .L, .R, .R, .R, .L, .L, .L, .L], w [.R, .R, .R, .R, .L, .L, .L, .R, .L, .L]],
    [w [.R, .R, .R, .L, .R, .L, .R, .L, .L, .L]],
    [w [.R, .R, .R, .L, .R, .R, .L, .L, .L, .L], w [.R, .R, .R, .R, .L, .L, .R, .L, .L, .L]],
    [w [.R, .R, .R, .R, .L, .R, .L, .L, .L, .L]],
    [w [.R, .R, .R, .R, .R, .L, .L, .L, .L, .L]] ]

/-- The 16 equivalence classes of lower primes of length at most `10`, listed in alphabetical
order within each class. -/
def lowerPrimeClassesLE10 : List (List BalancedWord) :=
  let w := FreeMonoid.ofList
  [ [w [.L, .R]], [w [.L, .L, .R, .R]], [w [.L, .L, .L, .R, .R, .R]],
    [w [.L, .L, .R, .L, .R, .R]], [w [.L, .L, .L, .L, .R, .R, .R, .R]],
    [w [.L, .L, .L, .R, .L, .R, .R, .R]],
    [w [.L, .L, .L, .R, .R, .L, .R, .R], w [.L, .L, .R, .L, .L, .R, .R, .R]],
    [w [.L, .L, .R, .L, .R, .L, .R, .R]], [w [.L, .L, .L, .L, .L, .R, .R, .R, .R, .R]],
    [w [.L, .L, .L, .L, .R, .L, .R, .R, .R, .R]],
    [w [.L, .L, .L, .L, .R, .R, .L, .R, .R, .R], w [.L, .L, .L, .R, .L, .L, .R, .R, .R, .R]],
    [w [.L, .L, .L, .L, .R, .R, .R, .L, .R, .R], w [.L, .L, .R, .L, .L, .L, .R, .R, .R, .R]],
    [w [.L, .L, .L, .R, .L, .R, .L, .R, .R, .R]],
    [w [.L, .L, .L, .R, .L, .R, .R, .L, .R, .R], w [.L, .L, .L, .R, .R, .L, .L, .R, .R, .R],
     w [.L, .L, .R, .L, .L, .R, .L, .R, .R, .R]],
    [w [.L, .L, .L, .R, .R, .L, .R, .L, .R, .R], w [.L, .L, .R, .L, .L, .R, .R, .L, .R, .R],
     w [.L, .L, .R, .L, .R, .L, .L, .R, .R, .R]],
    [w [.L, .L, .R, .L, .R, .L, .R, .L, .R, .R]] ]

private def wordsOfLen : ℕ → List BalancedWord
  | 0 => [1]
  | n + 1 => (wordsOfLen n).map (wordL * ·) ++ (wordsOfLen n).map (wordR * ·)

private lemma mem_wordsOfLen (W : BalancedWord) : W ∈ wordsOfLen (wordLen W) := by
  obtain ⟨l⟩ := W
  induction l with
  | nil => simp [wordsOfLen]
  | cons c cs ih =>
    have hcons : ({ toList := c :: cs } : BalancedWord) =
        FreeMonoid.of c * ({ toList := cs } : BalancedWord) := rfl
    have hlen : wordLen ({ toList := c :: cs } : BalancedWord) =
        wordLen ({ toList := cs } : BalancedWord) + 1 := rfl
    rw [hlen, wordsOfLen, List.mem_append, List.mem_map, List.mem_map]
    cases c with
    | L => exact Or.inl ⟨{ toList := cs }, ih, hcons.symm⟩
    | R => exact Or.inr ⟨{ toList := cs }, ih, hcons.symm⟩

private lemma mem_wordsOfLen_add {m n : ℕ} {W : BalancedWord} (h : W ∈ wordsOfLen (m + n)) :
    ∃ A ∈ wordsOfLen m, ∃ B ∈ wordsOfLen n, W = A * B := by
  induction m generalizing W with
  | zero => exact ⟨1, by simp [wordsOfLen], W, by simpa using h, (one_mul W).symm⟩
  | succ m ih =>
    rw [Nat.succ_add, wordsOfLen, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨W', hW', rfl⟩ | ⟨W', hW', rfl⟩
    · obtain ⟨A, hA, B, hB, rfl⟩ := ih hW'
      refine ⟨wordL * A, ?_, B, hB, (mul_assoc _ _ _).symm⟩
      simp only [wordsOfLen, List.mem_append, List.mem_map]; exact Or.inl ⟨A, hA, rfl⟩
    · obtain ⟨A, hA, B, hB, rfl⟩ := ih hW'
      refine ⟨wordR * A, ?_, B, hB, (mul_assoc _ _ _).symm⟩
      simp only [wordsOfLen, List.mem_append, List.mem_map]; exact Or.inr ⟨A, hA, rfl⟩

private lemma forall_even_le8 {P : BalancedWord → Prop}
    (h0 : ∀ Z ∈ wordsOfLen 0, P Z)
    (h2 : ∀ A ∈ wordsOfLen 1, ∀ B ∈ wordsOfLen 1, P (A * B))
    (h4 : ∀ A ∈ wordsOfLen 2, ∀ B ∈ wordsOfLen 2, P (A * B))
    (h6 : ∀ A ∈ wordsOfLen 3, ∀ B ∈ wordsOfLen 3, P (A * B))
    (h8 : ∀ A ∈ wordsOfLen 4, ∀ B ∈ wordsOfLen 4, P (A * B)) :
    ∀ Z : BalancedWord, IsBalanced Z → wordLen Z ≤ 8 → P Z := by
  intro Z hbal hlen; obtain ⟨k, hk⟩ := even_wordLen_of_isBalanced hbal
  have hmem := mem_wordsOfLen Z
  have hcases : wordLen Z = 0 ∨ wordLen Z = 2 ∨ wordLen Z = 4 ∨
      wordLen Z = 6 ∨ wordLen Z = 8 := by omega
  rcases hcases with h | h | h | h | h
  · exact h0 Z (h ▸ hmem)
  · obtain ⟨A, hA, B, hB, rfl⟩ := mem_wordsOfLen_add (m := 1) (n := 1) (h ▸ hmem)
    exact h2 A hA B hB
  · obtain ⟨A, hA, B, hB, rfl⟩ := mem_wordsOfLen_add (m := 2) (n := 2) (h ▸ hmem)
    exact h4 A hA B hB
  · obtain ⟨A, hA, B, hB, rfl⟩ := mem_wordsOfLen_add (m := 3) (n := 3) (h ▸ hmem)
    exact h6 A hA B hB
  · obtain ⟨A, hA, B, hB, rfl⟩ := mem_wordsOfLen_add (m := 4) (n := 4) (h ▸ hmem)
    exact h8 A hA B hB

/-- Validity predicate certifying that `C` is a nonempty alphabetically sorted list of words of
length at most `10` satisfying `P`, headed by a reduced word reached within two `reductionStep`
iterations from every member. -/
def classValid (P : BalancedWord → Prop) (C : List BalancedWord) : Prop :=
  C ≠ [] ∧ C.Pairwise (· < ·) ∧ (∀ W ∈ C, P W ∧ wordLen W ≤ 10) ∧
    IsReduced (C.head!) ∧
    ∀ W ∈ C, W = C.head! ∨ reductionStep W = C.head! ∨
      reductionStep (reductionStep W) = C.head!

/-- Decidability of `classValid`. -/
instance instDecidablePredClassValid (P : BalancedWord → Prop) [DecidablePred P] :
    DecidablePred (classValid P) :=
  fun C ↦ inferInstanceAs (Decidable (C ≠ [] ∧ C.Pairwise (· < ·) ∧
    (∀ W ∈ C, P W ∧ wordLen W ≤ 10) ∧ IsReduced (C.head!) ∧
    ∀ W ∈ C, W = C.head! ∨ reductionStep W = C.head! ∨
      reductionStep (reductionStep W) = C.head!))

private lemma classesValid_spec {P : BalancedWord → Prop}
    (hP_bal : ∀ W, P W → IsBalanced W)
    {classes : List (List BalancedWord)} (hvalid : ∀ C ∈ classes, classValid P C)
    (hheads : classes.Pairwise (fun C₁ C₂ ↦ C₁.head! ≠ C₂.head!)) :
    (∀ C ∈ classes, C ≠ [] ∧ C.Pairwise (· < ·) ∧
      (∀ W ∈ C, P W ∧ wordLen W ≤ 10) ∧
      (∀ W ∈ C, WordEquiv (C.head!) W ∧ reduceWord W = C.head! ∧ minWordEquivRep W = C.head!)) ∧
    classes.Pairwise (fun C₁ C₂ ↦ ¬ WordEquiv (C₁.head!) (C₂.head!)) := by
  refine ⟨fun C hC ↦ ?_, ?_⟩
  · have hCV := hvalid C hC; refine ⟨hCV.1, hCV.2.1, hCV.2.2.1, fun W hW ↦ ?_⟩
    have hred0 : reduceWord (C.head!) = C.head! := reduceWord_eq_self_of_isReduced hCV.2.2.2.1
    have hred : reduceWord W = C.head! := by
      rcases hCV.2.2.2.2 W hW with rfl | h1 | h2
      · exact hred0
      · rw [← reduceWord_reductionStep W, h1, hred0]
      · rw [← reduceWord_reductionStep W, ← reduceWord_reductionStep (reductionStep W), h2, hred0]
    exact ⟨hred ▸ wordEquiv_symm (wordEquiv_reduceWord W), hred,
      by rw [← reduceWord_eq_minWordEquivRep (hP_bal W (hCV.2.2.1 W hW).1), hred]⟩
  · refine List.Pairwise.imp_of_mem (fun {C₁ C₂} h1 h2 hne heq ↦ hne ?_) hheads
    have hV₁ := hvalid C₁ h1; have hV₂ := hvalid C₂ h2
    exact eq_of_wordEquiv_of_isReduced
      (hP_bal _ (hV₁.2.2.1 _ (List.head!_mem_self hV₁.1)).1)
      hV₁.2.2.2.1 hV₂.2.2.2.1 heq

/-- `upperPrimeClassesLE10` consists of 16 nonempty alphabetically sorted equivalence classes of
upper primes of length `≤ 10`, with pairwise inequivalent representatives, exhausting all upper
primes of length `≤ 10`. -/
theorem example_upperPrimeClassesLE10 :
    upperPrimeClassesLE10.length = 16 ∧
    (∀ C ∈ upperPrimeClassesLE10, C ≠ [] ∧ C.Pairwise (· < ·) ∧
      (∀ W ∈ C, IsUpperPrime W ∧ wordLen W ≤ 10) ∧
      (∀ W ∈ C, WordEquiv (C.head!) W ∧ reduceWord W = C.head! ∧ minWordEquivRep W = C.head!)) ∧
    upperPrimeClassesLE10.Pairwise (fun C₁ C₂ ↦ ¬ WordEquiv (C₁.head!) (C₂.head!)) ∧
    (∀ W : BalancedWord, IsUpperPrime W → wordLen W ≤ 10 →
      W ∈ upperPrimeClassesLE10.flatten) := by
  have hvalid : ∀ C ∈ upperPrimeClassesLE10, classValid IsUpperPrime C := by decide
  have hheads : upperPrimeClassesLE10.Pairwise (fun C₁ C₂ ↦ C₁.head! ≠ C₂.head!) := by decide
  have hspec := classesValid_spec (fun _ h ↦ h.1.2.1) hvalid hheads
  refine ⟨rfl, hspec.1, hspec.2, fun W hU hlen ↦ ?_⟩
  obtain ⟨L, hL, rfl⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  have hL_bal : IsBalanced L.prod := isBalanced_list_prod fun U hmem ↦ (hL U hmem).1.2.1
  have hL_len : wordLen L.prod ≤ 8 := by
    simp only [wordLen_mul, wordLen_wordR, wordLen_wordL] at hlen; omega
  exact forall_even_le8
    (P := fun Z ↦ IsUpperPrime (wordR * Z * wordL) →
      wordR * Z * wordL ∈ upperPrimeClassesLE10.flatten)
    (by decide) (by decide) (by decide) (by decide) (by decide) L.prod hL_bal hL_len hU

/-- `lowerPrimeClassesLE10` consists of 16 nonempty alphabetically sorted equivalence classes of
lower primes of length `≤ 10`, with pairwise inequivalent representatives, exhausting all lower
primes of length `≤ 10`. -/
theorem example_lowerPrimeClassesLE10 :
    lowerPrimeClassesLE10.length = 16 ∧
    (∀ C ∈ lowerPrimeClassesLE10, C ≠ [] ∧ C.Pairwise (· < ·) ∧
      (∀ W ∈ C, IsLowerPrime W ∧ wordLen W ≤ 10) ∧
      (∀ W ∈ C, WordEquiv (C.head!) W ∧ reduceWord W = C.head! ∧ minWordEquivRep W = C.head!)) ∧
    lowerPrimeClassesLE10.Pairwise (fun C₁ C₂ ↦ ¬ WordEquiv (C₁.head!) (C₂.head!)) ∧
    (∀ W : BalancedWord, IsLowerPrime W → wordLen W ≤ 10 →
      W ∈ lowerPrimeClassesLE10.flatten) := by
  have hvalid : ∀ C ∈ lowerPrimeClassesLE10, classValid IsLowerPrime C := by decide
  have hheads : lowerPrimeClassesLE10.Pairwise (fun C₁ C₂ ↦ C₁.head! ≠ C₂.head!) := by decide
  have hspec := classesValid_spec (fun _ h ↦ h.1.2.1) hvalid hheads
  refine ⟨rfl, hspec.1, hspec.2, fun W hL hlen ↦ ?_⟩
  obtain ⟨D, hD, rfl⟩ := exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime hL
  have hD_bal : IsBalanced D.prod := isBalanced_list_prod fun V hmem ↦ (hD V hmem).1.2.1
  have hD_len : wordLen D.prod ≤ 8 := by
    simp only [wordLen_mul, wordLen_wordL, wordLen_wordR] at hlen; omega
  exact forall_even_le8
    (P := fun Z ↦ IsLowerPrime (wordL * Z * wordR) →
      wordL * Z * wordR ∈ lowerPrimeClassesLE10.flatten)
    (by decide) (by decide) (by decide) (by decide) (by decide) D.prod hD_bal hD_len hL

/-- `W_DDUU = RR(LR)(LR)(RL)(RL)LL`, the minimal reduced word of the length-12 example class. -/
def W_DDUU : BalancedWord := FreeMonoid.ofList [.R, .R, .L, .R, .L, .R, .R, .L, .R, .L, .L, .L]

/-- `W_DUDU = RR(LR)(RL)(LR)(RL)LL` in the length-12 example class. -/
def W_DUDU : BalancedWord := FreeMonoid.ofList [.R, .R, .L, .R, .R, .L, .L, .R, .R, .L, .L, .L]

/-- `W_DUUD = RR(LR)(RL)(RL)(LR)LL` in the length-12 example class. -/
def W_DUUD : BalancedWord := FreeMonoid.ofList [.R, .R, .L, .R, .R, .L, .R, .L, .L, .R, .L, .L]

/-- `W_UDDU = RR(RL)(LR)(LR)(RL)LL` in the length-12 example class. -/
def W_UDDU : BalancedWord := FreeMonoid.ofList [.R, .R, .R, .L, .L, .R, .L, .R, .R, .L, .L, .L]

/-- `W_UDUD = RR(RL)(LR)(RL)(LR)LL` in the length-12 example class. -/
def W_UDUD : BalancedWord := FreeMonoid.ofList [.R, .R, .R, .L, .L, .R, .R, .L, .L, .R, .L, .L]

/-- `W_UUDD = RR(RL)(RL)(LR)(LR)LL` in the length-12 example class. -/
def W_UUDD : BalancedWord := FreeMonoid.ofList [.R, .R, .R, .L, .R, .L, .L, .R, .L, .R, .L, .L]

/-- The 5 directed reduction steps and reduction of all 6 words in the 6-element length-12
upper-prime equivalence class to `W_DDUU`. -/
theorem example_figurealmostcomplete_reductions :
    IsReduced W_DDUU ∧
    reductionStep W_UUDD = W_UDUD ∧
    reductionStep W_UDUD = W_DUUD ∧
    reductionStep W_DUUD = W_DUDU ∧
    reductionStep W_DUDU = W_DDUU ∧
    reductionStep W_UDDU = W_DUDU ∧
    (∀ W ∈ [W_DDUU, W_DUDU, W_DUUD, W_UDDU, W_UDUD, W_UUDD],
      IsUpperPrime W ∧ wordLen W = 12 ∧ WordEquiv W W_DDUU ∧
      reduceWord W = W_DDUU ∧ minWordEquivRep W = W_DDUU) := by
  have hred : IsReduced W_DDUU := by decide
  have h1 : reductionStep W_UUDD = W_UDUD := by decide
  have h2 : reductionStep W_UDUD = W_DUUD := by decide
  have h3 : reductionStep W_DUUD = W_DUDU := by decide
  have h4 : reductionStep W_DUDU = W_DDUU := by decide
  have h5 : reductionStep W_UDDU = W_DUDU := by decide
  have hup : ∀ W ∈ [W_DDUU, W_DUDU, W_DUUD, W_UDDU, W_UDUD, W_UUDD],
      IsUpperPrime W ∧ wordLen W = 12 := by decide
  have hstep : ∀ A B : BalancedWord, reductionStep A = B → reduceWord B = W_DDUU →
      reduceWord A = W_DDUU := fun A B hAB hB ↦ by rw [← reduceWord_reductionStep A, hAB, hB]
  have h0 : reduceWord W_DDUU = W_DDUU := reduceWord_eq_self_of_isReduced hred
  refine ⟨hred, h1, h2, h3, h4, h5, fun W hW ↦ ?_⟩
  obtain ⟨hWU, hWlen⟩ := hup W hW
  have hreduce : reduceWord W = W_DDUU := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact hstep _ _ h4 h0
    · exact hstep _ _ h3 (hstep _ _ h4 h0)
    · exact hstep _ _ h5 (hstep _ _ h4 h0)
    · exact hstep _ _ h2 (hstep _ _ h3 (hstep _ _ h4 h0))
    · exact hstep _ _ h1 (hstep _ _ h2 (hstep _ _ h3 (hstep _ _ h4 h0)))
  exact ⟨hWU, hWlen, hreduce ▸ wordEquiv_reduceWord W, hreduce,
    by rw [← reduceWord_eq_minWordEquivRep hWU.1.2.1, hreduce]⟩

/-- All 13 single-swap adjacency edges and the 2 non-swap pairs among the 6 words of the
length-12 upper-prime equivalence class. -/
theorem example_figurealmostcomplete_swapGraph :
    (RelatedBySwap W_UUDD W_UDUD ∧ RelatedBySwap W_UDUD W_DUUD ∧
     RelatedBySwap W_DUUD W_DUDU ∧ RelatedBySwap W_DUDU W_DDUU ∧
     RelatedBySwap W_UDDU W_DUDU ∧ RelatedBySwap W_DDUU W_UDDU ∧
     RelatedBySwap W_UDDU W_UUDD ∧ RelatedBySwap W_UUDD W_DDUU ∧
     RelatedBySwap W_DDUU W_DUUD ∧ RelatedBySwap W_DUUD W_UDDU ∧
     RelatedBySwap W_UDDU W_UDUD ∧ RelatedBySwap W_UDUD W_DUDU ∧
     RelatedBySwap W_UUDD W_DUUD) ∧
    (¬ RelatedBySwap W_UUDD W_DUDU ∧ ¬ RelatedBySwap W_DDUU W_UDUD) := by
  decide

end Papers.arxiv_2305_00102
