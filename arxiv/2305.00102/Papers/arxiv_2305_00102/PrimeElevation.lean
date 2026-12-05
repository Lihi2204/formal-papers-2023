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

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2305_00102.Words

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Prime Words and Elevation

This module formalizes prime words, unique prime factorization, generation of the balanced
commutator ideal by prime commutators, word elevation, invariance of the elevation multiset under
word equivalence, and the decomposition of upper and lower primes under standard Lean axioms.

## Main declarations

* `IsPrime`, `isPrime_iff_prefix_not_isBalanced`, `instDecidablePredIsPrime`: prime words and their
  characterization via proper non-identity prefixes not being balanced.
* `primeFactors`, `numPrimeFactors`, `existsUnique_prime_factorization`: canonical prime
  factorization of balanced words and its uniqueness.
* `primeCommSet`, `span_primeCommSet_eq_balancedIdeal`: the set `S'` of commutators of prime words
  and the theorem that `S'` generates `balancedIdeal`.
* `letterWeight`, `wordWeight`, `elevation`, `elevationSeq`, `elevationMultiset`: letter weights,
  word elevation sequences, and elevation multisets.
* `elevationMultiset_eq_of_relatedBySwap`, `elevationMultiset_eq_of_wordEquiv`: invariance of the
  elevation multiset under swaps and word equivalence.
* `isPrime_iff_elevation_ne_zero`, `prime_elevation_pos_or_neg`: characterization of primes by
  nonvanishing interior elevations and constant-sign property via discrete intermediate values.
* `IsUpperPrime`, `IsLowerPrime`, `existsUnique_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime`,
  `existsUnique_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime`: classification of primes into upper
  and lower primes and their recursive `RZL` and `LZR` decompositions.

## Source correspondence

Formalizes Section 4 ("Prime words and elevation") of Erika Pirnes, "Minimal relations for the
balanced algebra" (`arXiv:2305.00102v1`), including `primebeginning`, `primelemma`, `sprime`,
`equivmultiset`, `reformulation`, `samesign`, upper and lower primes, and the accompanying
examples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00102

/-! ### Prime words and unique prime factorization -/

/-- If `F * G` and `F` are balanced, then `G` is balanced. -/
theorem isBalanced_right_of_isBalanced_mul {F G : BalancedWord}
    (hFG : IsBalanced (F * G)) (hF : IsBalanced F) : IsBalanced G := by
  simp only [isBalanced_def, FreeMonoid.toList_mul, List.count_append] at hFG hF ⊢
  omega

/-- If `F * G` and `G` are balanced, then `F` is balanced. -/
theorem isBalanced_left_of_isBalanced_mul {F G : BalancedWord}
    (hFG : IsBalanced (F * G)) (hG : IsBalanced G) : IsBalanced F := by
  simp only [isBalanced_def, FreeMonoid.toList_mul, List.count_append] at hFG hG ⊢
  omega

/-- The product of a list of balanced words is balanced. -/
theorem isBalanced_list_prod {L : List BalancedWord} (h : ∀ W ∈ L, IsBalanced W) :
    IsBalanced L.prod := by
  induction L with
  | nil => exact isBalanced_one
  | cons W L ih =>
    rw [List.prod_cons]
    exact isBalanced_mul_of (h W List.mem_cons_self)
      (ih fun U hU ↦ h U (List.mem_cons_of_mem W hU))

/-- A word is prime if it is nonempty, balanced, and cannot be written as the product of two
nonempty balanced words. -/
def IsPrime (W : BalancedWord) : Prop :=
  W ≠ 1 ∧ IsBalanced W ∧
    ¬ ∃ F G : BalancedWord, F ≠ 1 ∧ G ≠ 1 ∧ IsBalanced F ∧ IsBalanced G ∧ W = F * G

/-- Unfolding lemma for `IsPrime`. -/
theorem isPrime_def (W : BalancedWord) :
    IsPrime W ↔
      W ≠ 1 ∧ IsBalanced W ∧
        ¬ ∃ F G : BalancedWord, F ≠ 1 ∧ G ≠ 1 ∧ IsBalanced F ∧ IsBalanced G ∧ W = F * G :=
  Iff.rfl

/-- A prime word is not the identity word. -/
theorem ne_one_of_isPrime {W : BalancedWord} (h : IsPrime W) : W ≠ 1 :=
  h.1

/-- Every prime word is balanced. -/
theorem isBalanced_of_isPrime {W : BalancedWord} (h : IsPrime W) : IsBalanced W :=
  h.2.1

/-- Every prime word has length at least `2`. -/
theorem two_le_wordLen_of_isPrime {W : BalancedWord} (h : IsPrime W) : 2 ≤ wordLen W :=
  two_le_wordLen_of_isBalanced_ne_one h.2.1 h.1

/-- A word is prime if and only if it is nonempty, balanced, and none of its proper nonempty
prefixes is balanced. -/
theorem isPrime_iff_prefix_not_isBalanced (W : BalancedWord) :
    IsPrime W ↔
      W ≠ 1 ∧ IsBalanced W ∧
        ∀ k : ℕ, 1 ≤ k → k < wordLen W → ¬ IsBalanced (FreeMonoid.ofList (W.toList.take k)) := by
  refine ⟨fun ⟨hne, hbal, hno⟩ ↦ ⟨hne, hbal, fun k hk1 hk2 hpref ↦ ?_⟩,
    fun ⟨hne, hbal, hno⟩ ↦ ⟨hne, hbal, ?_⟩⟩
  · let F : BalancedWord := FreeMonoid.ofList (W.toList.take k)
    let G : BalancedWord := FreeMonoid.ofList (W.toList.drop k)
    have hmul : W = F * G := FreeMonoid.ext (by simp [F, G, List.take_append_drop])
    have hF1 : F ≠ 1 := ne_one_of_wordLen_pos (by
      simp only [F, wordLen_def, List.length_take] at hk2 ⊢
      omega)
    have hG1 : G ≠ 1 := ne_one_of_wordLen_pos (by
      simp only [G, wordLen_def, List.length_drop] at hk2 ⊢
      omega)
    have hGb : IsBalanced G := isBalanced_right_of_isBalanced_mul (hmul ▸ hbal) hpref
    exact hno ⟨F, G, hF1, hG1, hpref, hGb, hmul⟩
  · rintro ⟨F, G, hF1, hG1, hFb, _, rfl⟩
    have hk1 : 1 ≤ wordLen F := pos_wordLen_of_ne_one hF1
    have hGpos : 0 < wordLen G := pos_wordLen_of_ne_one hG1
    have hk2 : wordLen F < wordLen (F * G) := by
      rw [wordLen_mul]
      omega
    have htake : (F * G).toList.take (wordLen F) = F.toList := by
      simp [wordLen_def]
    have hpref : IsBalanced (FreeMonoid.ofList ((F * G).toList.take (wordLen F))) := by
      rw [htake]
      simpa using hFb
    exact hno (wordLen F) hk1 hk2 hpref

/-- A nonempty balanced word is prime if and only if none of its proper nonempty prefixes is
balanced. -/
theorem isPrime_iff_forall_prefix {W : BalancedWord} (hne : W ≠ 1) (hbal : IsBalanced W) :
    IsPrime W ↔
      ∀ k : ℕ, 1 ≤ k → k < wordLen W → ¬ IsBalanced (FreeMonoid.ofList (W.toList.take k)) := by
  rw [isPrime_iff_prefix_not_isBalanced]
  simp [hne, hbal]

/-- Decidability of `IsPrime`. -/
instance instDecidablePredIsPrime : DecidablePred IsPrime :=
  fun W ↦
    let hiff :
        (W ≠ 1 ∧ IsBalanced W ∧
          ∀ k ∈ Finset.Ico 1 (wordLen W),
            ¬ IsBalanced (FreeMonoid.ofList (W.toList.take k))) ↔ IsPrime W := by
      rw [isPrime_iff_prefix_not_isBalanced]
      simp only [Finset.mem_Ico, and_imp]
    let hdec :
        Decidable (W ≠ 1 ∧ IsBalanced W ∧
          ∀ k ∈ Finset.Ico 1 (wordLen W),
            ¬ IsBalanced (FreeMonoid.ofList (W.toList.take k))) :=
      @instDecidableAnd _ _ inferInstance
        (@instDecidableAnd _ _ inferInstance
          (@Finset.decidableDforallFinset ℕ (Finset.Ico 1 (wordLen W))
            (fun k _ ↦ ¬ IsBalanced (FreeMonoid.ofList (W.toList.take k)))
            (fun _ _ ↦ inferInstance)))
    @decidable_of_iff _ _ hiff hdec

/-- Canonical list of prime factors of a balanced word `W`, obtained by repeatedly splitting off
the shortest nonempty balanced prefix (returning `[]` if `W = 1` or `W` is not balanced). -/
def primeFactors (W : BalancedWord) : List BalancedWord :=
  if h : W ≠ 1 ∧ IsBalanced W then
    have hpos : 1 ≤ wordLen W := pos_wordLen_of_ne_one h.1
    let S : Finset ℕ :=
      (Finset.Icc 1 (wordLen W)).filter
        (fun k ↦ IsBalanced (FreeMonoid.ofList (W.toList.take k)))
    have htake_all : FreeMonoid.ofList (W.toList.take (wordLen W)) = W :=
      FreeMonoid.ext (by rw [wordLen_def, List.take_length])
    have hS : S.Nonempty := ⟨wordLen W, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩, htake_all.symm ▸ h.2⟩⟩
    let k := S.min' hS
    have hk_mem : k ∈ S := Finset.min'_mem S hS
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
    FreeMonoid.ofList (W.toList.take k) ::
      primeFactors (FreeMonoid.ofList (W.toList.drop k))
  else
    []
termination_by wordLen W
decreasing_by
  change (FreeMonoid.ofList (W.toList.drop (S.min' hS))).toList.length < W.toList.length
  rw [List.length_drop, ← wordLen_def]
  exact Nat.sub_lt (pos_wordLen_of_ne_one h.1) hk_pos

/-- The number of prime factors of a balanced word `W`. -/
def numPrimeFactors (W : BalancedWord) : ℕ :=
  (primeFactors W).length

/-- Unfolding lemma for `numPrimeFactors`. -/
theorem numPrimeFactors_def (W : BalancedWord) : numPrimeFactors W = (primeFactors W).length :=
  rfl

/-- The prime factorization of the identity word is empty. -/
@[simp]
theorem primeFactors_one : primeFactors 1 = [] := by
  rw [primeFactors]
  simp

/-- The prime factorization of a non-balanced word is empty. -/
theorem primeFactors_of_not_isBalanced {W : BalancedWord} (h : ¬ IsBalanced W) :
    primeFactors W = [] := by
  rw [primeFactors]
  simp [h]

/-- The prime factorization of a nonempty balanced word is nonempty. -/
theorem primeFactors_ne_nil {W : BalancedWord} (hne : W ≠ 1) (hbal : IsBalanced W) :
    primeFactors W ≠ [] := by
  rw [primeFactors, dite_eq_left ⟨hne, hbal⟩]
  simp

/-- Every element of `primeFactors W` is a prime word. -/
theorem isPrime_of_mem_primeFactors {W P : BalancedWord} (hP : P ∈ primeFactors W) :
    IsPrime P := by
  induction W using primeFactors.induct with
  | case1 W h hpos S htake_all hS k hk_mem hk_pos ih =>
    rw [primeFactors, dite_eq_left h] at hP
    rcases List.mem_cons.mp hP with rfl | hmem
    · have hk_le : k ≤ wordLen W := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
      have hk_bal : IsBalanced (FreeMonoid.ofList (W.toList.take k)) :=
        (Finset.mem_filter.mp hk_mem).2
      have hlenP : wordLen (FreeMonoid.ofList (W.toList.take k)) = k := by
        simp only [wordLen_def, List.length_take] at hk_le ⊢
        omega
      have hneP : FreeMonoid.ofList (W.toList.take k) ≠ 1 :=
        ne_one_of_wordLen_pos (by omega)
      rw [isPrime_iff_forall_prefix hneP hk_bal, hlenP]
      intro j hj1 hj2 hjbal
      have hj_mem : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, by
          have htake : (FreeMonoid.ofList (W.toList.take k)).toList.take j = W.toList.take j := by
            simp only [List.take_take]
            rw [Nat.min_eq_left (by omega)]
          rwa [htake] at hjbal⟩
      have hkj : k ≤ j := Finset.min'_le S j hj_mem
      omega
    · exact ih hmem
  | case2 W h =>
    rw [primeFactors, dite_eq_right h] at hP
    simp at hP

/-- The product of `primeFactors W` equals `W` for every balanced word `W`. -/
theorem prod_primeFactors {W : BalancedWord} (hbal : IsBalanced W) :
    (primeFactors W).prod = W := by
  induction W using primeFactors.induct with
  | case1 W h hpos S htake_all hS k hk_mem hk_pos ih =>
    rw [primeFactors, dite_eq_left h, List.prod_cons]
    have hk_bal : IsBalanced (FreeMonoid.ofList (W.toList.take k)) :=
      (Finset.mem_filter.mp hk_mem).2
    have hsplit : FreeMonoid.ofList (W.toList.take k) * FreeMonoid.ofList (W.toList.drop k) = W :=
      FreeMonoid.ext (by simp [List.take_append_drop])
    have hR_bal : IsBalanced (FreeMonoid.ofList (W.toList.drop k)) := by
      rw [← hsplit] at hbal
      exact isBalanced_right_of_isBalanced_mul hbal hk_bal
    rw [ih hR_bal, hsplit]
  | case2 W h =>
    rw [primeFactors, dite_eq_right h, List.prod_nil]
    by_contra hne
    exact h ⟨Ne.symm hne, hbal⟩

/-- Two lists of prime words with equal products are equal. -/
theorem eq_of_prod_eq_of_forall_isPrime {L₁ L₂ : List BalancedWord}
    (h₁ : ∀ P ∈ L₁, IsPrime P) (h₂ : ∀ Q ∈ L₂, IsPrime Q) (hprod : L₁.prod = L₂.prod) :
    L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons Q L₂' =>
      exfalso
      have hQ : IsPrime Q := h₂ Q List.mem_cons_self
      have hlen : wordLen (Q * L₂'.prod) = 0 := by
        rw [← List.prod_cons, ← hprod, List.prod_nil, wordLen_one]
      rw [wordLen_mul] at hlen
      have hQ1 : Q = 1 := wordLen_eq_zero_iff.mp (by omega)
      exact hQ.1 hQ1
  | cons P L₁' ih =>
    cases L₂ with
    | nil =>
      exfalso
      have hP : IsPrime P := h₁ P List.mem_cons_self
      have hlen : wordLen (P * L₁'.prod) = 0 := by
        rw [← List.prod_cons, hprod, List.prod_nil, wordLen_one]
      rw [wordLen_mul] at hlen
      have hP1 : P = 1 := wordLen_eq_zero_iff.mp (by omega)
      exact hP.1 hP1
    | cons Q L₂' =>
      have hP : IsPrime P := h₁ P List.mem_cons_self
      have hQ : IsPrime Q := h₂ Q List.mem_cons_self
      have hmul : P * L₁'.prod = Q * L₂'.prod := by
        simpa [List.prod_cons] using hprod
      have hlist : P.toList ++ L₁'.prod.toList = Q.toList ++ L₂'.prod.toList := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul
      have hlen_eq : P.toList.length = Q.toList.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have htake := congrArg (List.take P.toList.length) hlist
          rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at htake
          have hpref : FreeMonoid.ofList (Q.toList.take (wordLen P)) = P :=
            FreeMonoid.ext htake.symm
          have hpref_bal : IsBalanced (FreeMonoid.ofList (Q.toList.take (wordLen P))) := by
            rw [hpref]
            exact hP.2.1
          have hk1 : 1 ≤ wordLen P := pos_wordLen_of_ne_one hP.1
          have hk2 : wordLen P < wordLen Q := hlt
          exact ((isPrime_iff_prefix_not_isBalanced Q).mp hQ).2.2
            (wordLen P) hk1 hk2 hpref_bal
        · have htake := congrArg (List.take Q.toList.length) hlist
          rw [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at htake
          have hpref : FreeMonoid.ofList (P.toList.take (wordLen Q)) = Q :=
            FreeMonoid.ext htake
          have hpref_bal : IsBalanced (FreeMonoid.ofList (P.toList.take (wordLen Q))) := by
            rw [hpref]
            exact hQ.2.1
          have hk1 : 1 ≤ wordLen Q := pos_wordLen_of_ne_one hQ.1
          have hk2 : wordLen Q < wordLen P := hgt
          exact ((isPrime_iff_prefix_not_isBalanced P).mp hP).2.2
            (wordLen Q) hk1 hk2 hpref_bal
      obtain ⟨hPQ_list, hrest_list⟩ := List.append_inj hlist hlen_eq
      have hPQ : P = Q := FreeMonoid.ext hPQ_list
      have hrest : L₁'.prod = L₂'.prod := FreeMonoid.ext hrest_list
      have htail : L₁' = L₂' := ih
        (fun R hR ↦ h₁ R (List.mem_cons_of_mem P hR))
        (fun R hR ↦ h₂ R (List.mem_cons_of_mem Q hR))
        hrest
      rw [hPQ, htail]

/-- Any list of prime words multiplying to `W` coincides with `primeFactors W`. -/
theorem primeFactors_unique {W : BalancedWord} {L : List BalancedWord}
    (hprime : ∀ P ∈ L, IsPrime P) (hprod : L.prod = W) : L = primeFactors W := by
  have hbal : IsBalanced W := hprod ▸ isBalanced_list_prod fun P hP ↦ (hprime P hP).2.1
  exact eq_of_prod_eq_of_forall_isPrime hprime
    (fun P hP ↦ isPrime_of_mem_primeFactors hP)
    (hprod.trans (prod_primeFactors hbal).symm)

/-- Prime factorization is multiplicative on balanced words. -/
theorem primeFactors_mul {F G : BalancedWord} (hF : IsBalanced F) (hG : IsBalanced G) :
    primeFactors (F * G) = primeFactors F ++ primeFactors G := by
  symm
  refine primeFactors_unique ?_ ?_
  · intro P hP
    rcases List.mem_append.mp hP with hPF | hPG
    · exact isPrime_of_mem_primeFactors hPF
    · exact isPrime_of_mem_primeFactors hPG
  · rw [List.prod_append, prod_primeFactors hF, prod_primeFactors hG]

/-- Every nonempty balanced word admits a unique factorization into a nonempty list of prime
words. -/
theorem existsUnique_prime_factorization {W : BalancedWord}
    (hne : W ≠ 1) (hbal : IsBalanced W) :
    ∃! L : List BalancedWord, L ≠ [] ∧ (∀ P ∈ L, IsPrime P) ∧ L.prod = W := by
  refine ⟨primeFactors W, ⟨primeFactors_ne_nil hne hbal,
    fun P hP ↦ isPrime_of_mem_primeFactors hP, prod_primeFactors hbal⟩, ?_⟩
  rintro L ⟨_, hprime, hprod⟩
  exact primeFactors_unique hprime hprod

/-- The identity word has zero prime factors. -/
@[simp]
theorem numPrimeFactors_one : numPrimeFactors 1 = 0 := by
  simp [numPrimeFactors]

/-- Every nonempty balanced word has at least one prime factor. -/
theorem pos_numPrimeFactors_of_ne_one {W : BalancedWord}
    (hne : W ≠ 1) (hbal : IsBalanced W) : 1 ≤ numPrimeFactors W :=
  List.length_pos_of_ne_nil (primeFactors_ne_nil hne hbal)

/-- The number of prime factors is additive under multiplication of balanced words. -/
theorem numPrimeFactors_mul {F G : BalancedWord} (hF : IsBalanced F) (hG : IsBalanced G) :
    numPrimeFactors (F * G) = numPrimeFactors F + numPrimeFactors G := by
  simp only [numPrimeFactors, primeFactors_mul hF hG, List.length_append]

/-- A balanced word is prime if and only if it has exactly one prime factor. -/
theorem numPrimeFactors_eq_one_iff {W : BalancedWord} (hbal : IsBalanced W) :
    numPrimeFactors W = 1 ↔ IsPrime W := by
  constructor
  · intro hlen
    obtain ⟨P, hP⟩ := List.length_eq_one_iff.mp hlen
    have hmem : P ∈ primeFactors W := by simp [hP]
    have hprime : IsPrime P := isPrime_of_mem_primeFactors hmem
    have hprod : W = P := by
      simpa [hP] using (prod_primeFactors hbal).symm
    rwa [hprod]
  · intro hprime
    have hlist : [W] = primeFactors W :=
      primeFactors_unique (by simpa using hprime) (by simp)
    simp [numPrimeFactors, ← hlist]

/-! ### Prime commutator set `S'` -/

/-- The set `S'` of commutators `PQ - QP` of prime words `P` and `Q`. -/
def primeCommSet : Set FreeLRAlgebra :=
  { x | ∃ P Q : BalancedWord, IsPrime P ∧ IsPrime Q ∧
    x = wordToAlg (P * Q) - wordToAlg (Q * P) }

/-- Membership characterization for `primeCommSet`. -/
theorem mem_primeCommSet_iff {x : FreeLRAlgebra} :
    x ∈ primeCommSet ↔
      ∃ P Q : BalancedWord, IsPrime P ∧ IsPrime Q ∧
        x = wordToAlg (P * Q) - wordToAlg (Q * P) :=
  Iff.rfl

/-- Every commutator of prime words is a commutator of nonempty balanced words. -/
theorem primeCommSet_subset_balancedCommSet : primeCommSet ⊆ balancedCommSet := by
  rintro x ⟨P, Q, hP, hQ, rfl⟩
  exact ⟨P, Q, hP.1, hQ.1, hP.2.1, hQ.2.1, rfl⟩

private lemma comm_mem_span_primeCommSet_of_numPrimeFactors (p : ℕ) :
    ∀ F G : BalancedWord, F ≠ 1 → G ≠ 1 → IsBalanced F → IsBalanced G →
      numPrimeFactors (F * G) = p →
      wordToAlg (F * G) - wordToAlg (G * F) ∈ TwoSidedIdeal.span primeCommSet := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro F G hF1 hG1 hFb hGb hp
    set J' := TwoSidedIdeal.span primeCommSet
    by_cases hFp : IsPrime F
    · by_cases hGp : IsPrime G
      · exact TwoSidedIdeal.subset_span ⟨F, G, hFp, hGp, rfl⟩
      · have hex : ∃ G₁ G₂ : BalancedWord,
            G₁ ≠ 1 ∧ G₂ ≠ 1 ∧ IsBalanced G₁ ∧ IsBalanced G₂ ∧ G = G₁ * G₂ := by
          by_contra hno
          exact hGp ⟨hG1, hGb, hno⟩
        obtain ⟨G₁, G₂, hG₁1, hG₂1, hG₁b, hG₂b, rfl⟩ := hex
        have h1 : 1 ≤ numPrimeFactors G₁ := pos_numPrimeFactors_of_ne_one hG₁1 hG₁b
        have h2 : 1 ≤ numPrimeFactors G₂ := pos_numPrimeFactors_of_ne_one hG₂1 hG₂b
        have hp1 : numPrimeFactors (F * G₁) < p := by
          rw [← hp, numPrimeFactors_mul hFb (isBalanced_mul_of hG₁b hG₂b),
            numPrimeFactors_mul hFb hG₁b, numPrimeFactors_mul hG₁b hG₂b]
          omega
        have hp2 : numPrimeFactors (F * G₂) < p := by
          rw [← hp, numPrimeFactors_mul hFb (isBalanced_mul_of hG₁b hG₂b),
            numPrimeFactors_mul hFb hG₂b, numPrimeFactors_mul hG₁b hG₂b]
          omega
        have hm1 : wordToAlg (F * G₁) - wordToAlg (G₁ * F) ∈ J' :=
          ih (numPrimeFactors (F * G₁)) hp1 F G₁ hF1 hG₁1 hFb hG₁b rfl
        have hm2 : wordToAlg (F * G₂) - wordToAlg (G₂ * F) ∈ J' :=
          ih (numPrimeFactors (F * G₂)) hp2 F G₂ hF1 hG₂1 hFb hG₂b rfl
        have hid : wordToAlg (F * (G₁ * G₂)) - wordToAlg ((G₁ * G₂) * F) =
            (wordToAlg (F * G₁) - wordToAlg (G₁ * F)) * wordToAlg G₂ +
            wordToAlg G₁ * (wordToAlg (F * G₂) - wordToAlg (G₂ * F)) := by
          simp only [wordToAlg_mul, mul_sub, sub_mul, mul_assoc]
          abel
        rw [hid]
        exact J'.add_mem (J'.mul_mem_right _ _ hm1) (J'.mul_mem_left _ _ hm2)
    · have hex : ∃ F₁ F₂ : BalancedWord,
          F₁ ≠ 1 ∧ F₂ ≠ 1 ∧ IsBalanced F₁ ∧ IsBalanced F₂ ∧ F = F₁ * F₂ := by
        by_contra hno
        exact hFp ⟨hF1, hFb, hno⟩
      obtain ⟨F₁, F₂, hF₁1, hF₂1, hF₁b, hF₂b, rfl⟩ := hex
      have h1 : 1 ≤ numPrimeFactors F₁ := pos_numPrimeFactors_of_ne_one hF₁1 hF₁b
      have h2 : 1 ≤ numPrimeFactors F₂ := pos_numPrimeFactors_of_ne_one hF₂1 hF₂b
      have hp1 : numPrimeFactors (F₁ * G) < p := by
        rw [← hp, numPrimeFactors_mul (isBalanced_mul_of hF₁b hF₂b) hGb,
          numPrimeFactors_mul hF₁b hGb, numPrimeFactors_mul hF₁b hF₂b]
        omega
      have hp2 : numPrimeFactors (F₂ * G) < p := by
        rw [← hp, numPrimeFactors_mul (isBalanced_mul_of hF₁b hF₂b) hGb,
          numPrimeFactors_mul hF₂b hGb, numPrimeFactors_mul hF₁b hF₂b]
        omega
      have hm1 : wordToAlg (F₁ * G) - wordToAlg (G * F₁) ∈ J' :=
        ih (numPrimeFactors (F₁ * G)) hp1 F₁ G hF₁1 hG1 hF₁b hGb rfl
      have hm2 : wordToAlg (F₂ * G) - wordToAlg (G * F₂) ∈ J' :=
        ih (numPrimeFactors (F₂ * G)) hp2 F₂ G hF₂1 hG1 hF₂b hGb rfl
      have hid : wordToAlg ((F₁ * F₂) * G) - wordToAlg (G * (F₁ * F₂)) =
          wordToAlg F₁ * (wordToAlg (F₂ * G) - wordToAlg (G * F₂)) +
          (wordToAlg (F₁ * G) - wordToAlg (G * F₁)) * wordToAlg F₂ := by
        simp only [wordToAlg_mul, mul_sub, sub_mul, mul_assoc]
        abel
      rw [hid]
      exact J'.add_mem (J'.mul_mem_left _ _ hm2) (J'.mul_mem_right _ _ hm1)

/-- The set `S'` of commutators of prime words generates `balancedIdeal`. -/
theorem span_primeCommSet_eq_balancedIdeal :
    TwoSidedIdeal.span primeCommSet = balancedIdeal := by
  apply le_antisymm
  · rw [balancedIdeal_eq_span, TwoSidedIdeal.span_le]
    exact primeCommSet_subset_balancedCommSet.trans TwoSidedIdeal.subset_span
  · rw [balancedIdeal_eq_span, TwoSidedIdeal.span_le]
    rintro x ⟨F, G, hF1, hG1, hFb, hGb, rfl⟩
    exact comm_mem_span_primeCommSet_of_numPrimeFactors
      (numPrimeFactors (F * G)) F G hF1 hG1 hFb hGb rfl

/-! ### Elevation, elevation sequence, and elevation multiset -/

/-- The integer weight of a letter: `-1` for `L` and `1` for `R`. -/
def letterWeight : BalancedLetter → ℤ
  | .L => -1
  | .R => 1

/-- The weight of `L` is `-1`. -/
@[simp]
theorem letterWeight_L : letterWeight BalancedLetter.L = -1 := rfl

/-- The weight of `R` is `1`. -/
@[simp]
theorem letterWeight_R : letterWeight BalancedLetter.R = 1 := rfl

/-- The total weight of a word, equal to the sum of weights of its letters. -/
def wordWeight (W : BalancedWord) : ℤ :=
  (W.toList.map letterWeight).sum

/-- Unfolding lemma for `wordWeight`. -/
theorem wordWeight_def (W : BalancedWord) :
    wordWeight W = (W.toList.map letterWeight).sum :=
  rfl

/-- The weight of the identity word is `0`. -/
@[simp]
theorem wordWeight_one : wordWeight 1 = 0 := rfl

/-- Weight is additive under word concatenation. -/
@[simp]
theorem wordWeight_mul (W₁ W₂ : BalancedWord) :
    wordWeight (W₁ * W₂) = wordWeight W₁ + wordWeight W₂ := by
  simp [wordWeight]

/-- The weight of a single-letter word equals the weight of that letter. -/
@[simp]
theorem wordWeight_of (a : BalancedLetter) :
    wordWeight (FreeMonoid.of a) = letterWeight a := by
  simp [wordWeight]

/-- The weight of `wordL` is `-1`. -/
@[simp]
theorem wordWeight_wordL : wordWeight wordL = -1 := rfl

/-- The weight of `wordR` is `1`. -/
@[simp]
theorem wordWeight_wordR : wordWeight wordR = 1 := rfl

private lemma list_sum_map_letterWeight (l : List BalancedLetter) :
    (l.map letterWeight).sum =
      (l.count BalancedLetter.R : ℤ) - (l.count BalancedLetter.L : ℤ) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [ih] <;> omega

/-- A word is balanced if and only if its total weight is `0`. -/
theorem isBalanced_iff_wordWeight_eq_zero (W : BalancedWord) :
    IsBalanced W ↔ wordWeight W = 0 := by
  rw [isBalanced_def, wordWeight_def, list_sum_map_letterWeight]
  omega

/-- The `k`-th elevation of a word `W`, defined as the sum of weights of its first `k` letters. -/
def elevation (W : BalancedWord) (k : ℕ) : ℤ :=
  ((W.toList.take k).map letterWeight).sum

/-- Unfolding lemma for `elevation`. -/
theorem elevation_def (W : BalancedWord) (k : ℕ) :
    elevation W k = ((W.toList.take k).map letterWeight).sum :=
  rfl

/-- The `0`-th elevation of any word is `0`. -/
@[simp]
theorem elevation_zero (W : BalancedWord) : elevation W 0 = 0 := by
  simp [elevation]

/-- For `k ≥ wordLen W`, the `k`-th elevation of `W` equals `wordWeight W`. -/
@[simp]
theorem elevation_eq_wordWeight_of_le {W : BalancedWord} {k : ℕ} (hk : wordLen W ≤ k) :
    elevation W k = wordWeight W := by
  simp only [elevation, wordWeight]
  rw [List.take_of_length_le hk]

/-- The elevation at the end of a balanced word is `0`. -/
theorem elevation_eq_zero_of_isBalanced {W : BalancedWord} (h : IsBalanced W) :
    elevation W (wordLen W) = 0 := by
  rw [elevation_eq_wordWeight_of_le le_rfl, (isBalanced_iff_wordWeight_eq_zero W).mp h]

/-- For `k ≤ wordLen W₁`, the `k`-th elevation of `W₁ * W₂` equals `elevation W₁ k`. -/
@[simp]
theorem elevation_mul_left (W₁ W₂ : BalancedWord) {k : ℕ} (hk : k ≤ wordLen W₁) :
    elevation (W₁ * W₂) k = elevation W₁ k := by
  simp only [elevation, FreeMonoid.toList_mul]
  rw [List.take_append_of_le_length hk]

/-- The `(wordLen W₁ + k)`-th elevation of `W₁ * W₂` equals `wordWeight W₁ + elevation W₂ k`. -/
@[simp]
theorem elevation_mul_right (W₁ W₂ : BalancedWord) (k : ℕ) :
    elevation (W₁ * W₂) (wordLen W₁ + k) = wordWeight W₁ + elevation W₂ k := by
  simp only [elevation, wordWeight, FreeMonoid.toList_mul, wordLen_def]
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ k),
    Nat.add_sub_cancel_left, List.map_append, List.sum_append]

/-- Stepping one letter forward adds the weight of that letter to the elevation. -/
theorem elevation_succ {W : BalancedWord} {k : ℕ} (hk : k < wordLen W) :
    elevation W (k + 1) = elevation W k + letterWeight W.toList[k] := by
  simp only [elevation]
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Adjacent elevations of a word always differ by `1` in absolute value. -/
@[simp]
theorem abs_elevation_succ_sub_elevation_eq_one {W : BalancedWord} {k : ℕ}
    (hk : k < wordLen W) : |elevation W (k + 1) - elevation W k| = 1 := by
  rw [elevation_succ hk, add_sub_cancel_left]
  cases W.toList[k] <;> decide

/-- The elevation sequence `Q(W) = [e_0(W), e_1(W), ..., e_n(W)]` of a word `W`. -/
def elevationSeq (W : BalancedWord) : List ℤ :=
  (List.range (wordLen W + 1)).map (elevation W)

/-- Unfolding lemma for `elevationSeq`. -/
theorem elevationSeq_def (W : BalancedWord) :
    elevationSeq W = (List.range (wordLen W + 1)).map (elevation W) :=
  rfl

/-- The elevation multiset `E(W)` of a word `W`. -/
def elevationMultiset (W : BalancedWord) : Multiset ℤ :=
  ↑(elevationSeq W)

/-- Unfolding lemma for `elevationMultiset`. -/
theorem elevationMultiset_def (W : BalancedWord) :
    elevationMultiset W = ↑(elevationSeq W) :=
  rfl

private lemma elevationSeq_eq_four_parts (W₁ F G W₂ : BalancedWord)
    (hF : IsBalanced F) (hG : IsBalanced G) :
    elevationSeq (W₁ * F * G * W₂) =
      (List.range (wordLen W₁)).map (elevation W₁) ++
      ((List.range (wordLen F)).map (fun i ↦ wordWeight W₁ + elevation F i) ++
      ((List.range (wordLen G)).map (fun j ↦ wordWeight W₁ + elevation G j) ++
      (List.range (wordLen W₂ + 1)).map (fun m ↦ wordWeight W₁ + elevation W₂ m))) := by
  have hFw : wordWeight F = 0 := (isBalanced_iff_wordWeight_eq_zero F).mp hF
  have hGw : wordWeight G = 0 := (isBalanced_iff_wordWeight_eq_zero G).mp hG
  rw [elevationSeq_def]
  have hlen : wordLen (W₁ * F * G * W₂) + 1 =
      wordLen W₁ + (wordLen F + (wordLen G + (wordLen W₂ + 1))) := by
    simp only [wordLen_mul]
    omega
  rw [hlen, List.range_add (n := wordLen W₁), List.map_append,
    List.range_add (n := wordLen F), List.map_append, List.map_append,
    List.range_add (n := wordLen G), List.map_append, List.map_append, List.map_append]
  simp only [List.map_map]
  have h1 : (List.range (wordLen W₁)).map (elevation (W₁ * F * G * W₂)) =
      (List.range (wordLen W₁)).map (elevation W₁) := by
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' : k < wordLen W₁ := List.mem_range.mp hk
    rw [mul_assoc, mul_assoc, elevation_mul_left W₁ (F * (G * W₂)) (le_of_lt hk')]
  have h2 : (List.range (wordLen F)).map (elevation (W₁ * F * G * W₂) ∘ (wordLen W₁ + ·)) =
      (List.range (wordLen F)).map (fun i ↦ wordWeight W₁ + elevation F i) := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' : i < wordLen F := List.mem_range.mp hi
    simp only [Function.comp_apply]
    rw [mul_assoc, mul_assoc, elevation_mul_right W₁ (F * (G * W₂)) i,
      elevation_mul_left F (G * W₂) (le_of_lt hi')]
  have h3 : (List.range (wordLen G)).map
      (elevation (W₁ * F * G * W₂) ∘ (wordLen W₁ + ·) ∘ (wordLen F + ·)) =
      (List.range (wordLen G)).map (fun j ↦ wordWeight W₁ + elevation G j) := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' : j < wordLen G := List.mem_range.mp hj
    simp only [Function.comp_apply]
    have hidx : wordLen W₁ + (wordLen F + j) = wordLen (W₁ * F) + j := by
      rw [wordLen_mul, add_assoc]
    rw [hidx, mul_assoc (W₁ * F) G W₂, elevation_mul_right (W₁ * F) (G * W₂) j,
      wordWeight_mul, hFw, add_zero, elevation_mul_left G W₂ (le_of_lt hj')]
  have h4 : (List.range (wordLen W₂ + 1)).map
      (elevation (W₁ * F * G * W₂) ∘ (wordLen W₁ + ·) ∘ (wordLen F + ·) ∘ (wordLen G + ·)) =
      (List.range (wordLen W₂ + 1)).map (fun m ↦ wordWeight W₁ + elevation W₂ m) := by
    refine List.map_congr_left fun m _ ↦ ?_
    simp only [Function.comp_apply]
    have hidx : wordLen W₁ + (wordLen F + (wordLen G + m)) = wordLen (W₁ * F * G) + m := by
      simp only [wordLen_mul, add_assoc]
    rw [hidx, elevation_mul_right (W₁ * F * G) W₂ m,
      wordWeight_mul, wordWeight_mul, hFw, hGw, add_zero, add_zero]
  rw [h1, h2, h3, h4]

private lemma elevationMultiset_swap_comm (W₁ F G W₂ : BalancedWord)
    (hF : IsBalanced F) (hG : IsBalanced G) :
    elevationMultiset (W₁ * F * G * W₂) = elevationMultiset (W₁ * G * F * W₂) := by
  simp only [elevationMultiset_def, Multiset.coe_eq_coe]
  rw [elevationSeq_eq_four_parts W₁ F G W₂ hF hG, elevationSeq_eq_four_parts W₁ G F W₂ hG hF]
  set A := (List.range (wordLen W₁)).map (elevation W₁)
  set B := (List.range (wordLen F)).map (fun i ↦ wordWeight W₁ + elevation F i)
  set C := (List.range (wordLen G)).map (fun j ↦ wordWeight W₁ + elevation G j)
  set D := (List.range (wordLen W₂ + 1)).map (fun m ↦ wordWeight W₁ + elevation W₂ m)
  refine List.Perm.append_left A ?_
  simpa only [List.append_assoc] using List.Perm.append_right D
    (List.perm_append_comm (l₁ := B) (l₂ := C))

/-- Swapping two adjacent balanced factors preserves the elevation multiset. -/
theorem elevationMultiset_eq_of_relatedBySwapOf {F G X Y : BalancedWord}
    (hF : IsBalanced F) (hG : IsBalanced G) (h : RelatedBySwapOf F G X Y) :
    elevationMultiset X = elevationMultiset Y := by
  obtain ⟨W₁, W₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact elevationMultiset_swap_comm W₁ F G W₂ hF hG
  · exact elevationMultiset_swap_comm W₁ G F W₂ hG hF

/-- Words related by a single swap have the same elevation multiset. -/
theorem elevationMultiset_eq_of_relatedBySwap {X Y : BalancedWord} (h : RelatedBySwap X Y) :
    elevationMultiset X = elevationMultiset Y := by
  obtain ⟨F, G, _, _, hFb, hGb, hFG⟩ := h
  exact elevationMultiset_eq_of_relatedBySwapOf hFb hGb hFG

/-- Words connected by a sequence of swaps have the same elevation multiset. -/
theorem elevationMultiset_eq_of_swapSeq {X Y : BalancedWord} (h : SwapSeq X Y) :
    elevationMultiset X = elevationMultiset Y := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (elevationMultiset_eq_of_relatedBySwap hbc)

/-- Equivalent words in the balanced algebra have the same elevation multiset. -/
theorem elevationMultiset_eq_of_wordEquiv {X Y : BalancedWord} (h : WordEquiv X Y) :
    elevationMultiset X = elevationMultiset Y :=
  elevationMultiset_eq_of_swapSeq ((wordEquiv_iff_swapSeq X Y).mp h)

/-- A balanced word of length at least `2` is prime if and only if all of its interior
elevations are nonzero. -/
theorem isPrime_iff_elevation_ne_zero {W : BalancedWord} (hbal : IsBalanced W)
    (hlen : 2 ≤ wordLen W) :
    IsPrime W ↔ ∀ k : ℕ, 1 ≤ k → k < wordLen W → elevation W k ≠ 0 := by
  have hne : W ≠ 1 := ne_one_of_wordLen_pos (by omega)
  rw [isPrime_iff_forall_prefix hne hbal]
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [isBalanced_iff_wordWeight_eq_zero]
  have hw : wordWeight (FreeMonoid.ofList (W.toList.take k)) = elevation W k := rfl
  rw [hw]

/-- Discrete intermediate value property for `elevation`: if `elevation W a ≤ 0` and
`0 ≤ elevation W b` with `a ≤ b ≤ wordLen W`, then `elevation W c = 0` for some `a ≤ c ≤ b`. -/
theorem exists_elevation_eq_zero_of_le_of_ge {W : BalancedWord} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ wordLen W) (ha : elevation W a ≤ 0) (hb0 : 0 ≤ elevation W b) :
    ∃ c : ℕ, a ≤ c ∧ c ≤ b ∧ elevation W c = 0 := by
  induction b generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact ⟨0, le_rfl, le_rfl, elevation_zero W⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm ha hb0⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b ≤ wordLen W := Nat.le_of_succ_le hb
      rcases le_or_gt 0 (elevation W b) with hb_nonneg | hb_neg
      · obtain ⟨c, hac, hcb, hc0⟩ := ih hab' hb' ha hb_nonneg
        exact ⟨c, hac, Nat.le_succ_of_le hcb, hc0⟩
      · have hsucc := elevation_succ (Nat.lt_of_succ_le hb)
        have hlw : letterWeight W.toList[b] ≤ 1 := by
          cases W.toList[b] <;> decide
        have hb1_le : elevation W (b + 1) ≤ 0 := by omega
        exact ⟨b + 1, hab, le_rfl, le_antisymm hb1_le hb0⟩

/-- Symmetric discrete intermediate value property for `elevation`: if `0 ≤ elevation W a` and
`elevation W b ≤ 0` with `a ≤ b ≤ wordLen W`, then `elevation W c = 0` for some `a ≤ c ≤ b`. -/
theorem exists_elevation_eq_zero_of_ge_of_le {W : BalancedWord} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ wordLen W) (ha : 0 ≤ elevation W a) (hb0 : elevation W b ≤ 0) :
    ∃ c : ℕ, a ≤ c ∧ c ≤ b ∧ elevation W c = 0 := by
  induction b generalizing a with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact ⟨0, le_rfl, le_rfl, elevation_zero W⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hb0 ha⟩
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b ≤ wordLen W := Nat.le_of_succ_le hb
      rcases le_or_gt (elevation W b) 0 with hb_nonpos | hb_pos
      · obtain ⟨c, hac, hcb, hc0⟩ := ih hab' hb' ha hb_nonpos
        exact ⟨c, hac, Nat.le_succ_of_le hcb, hc0⟩
      · have hsucc := elevation_succ (Nat.lt_of_succ_le hb)
        have hlw : -1 ≤ letterWeight W.toList[b] := by
          cases W.toList[b] <;> decide
        have hb1_ge : 0 ≤ elevation W (b + 1) := by omega
        exact ⟨b + 1, hab, le_rfl, le_antisymm hb0 hb1_ge⟩

/-- For any prime word `P`, either all interior elevations `e_k(P)` (`1 ≤ k < l(P)`) are
strictly positive, or all of them are strictly negative. -/
theorem prime_elevation_pos_or_neg {P : BalancedWord} (hP : IsPrime P) :
    (∀ k : ℕ, 1 ≤ k → k < wordLen P → 0 < elevation P k) ∨
    (∀ k : ℕ, 1 ≤ k → k < wordLen P → elevation P k < 0) := by
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnotpos, hnotneg⟩ := hneither
  push Not at hnotpos hnotneg
  obtain ⟨k, hk1, hk2, hk_le⟩ := hnotpos
  obtain ⟨m, hm1, hm2, hm_ge⟩ := hnotneg
  have hne : ∀ c : ℕ, 1 ≤ c → c < wordLen P → elevation P c ≠ 0 :=
    (isPrime_iff_elevation_ne_zero hP.2.1 (two_le_wordLen_of_isPrime hP)).mp hP
  rcases le_total k m with hkm | hmk
  · obtain ⟨c, hkc, hcm, hc0⟩ :=
      exists_elevation_eq_zero_of_le_of_ge hkm (le_of_lt hm2) hk_le hm_ge
    exact hne c (by omega) (by omega) hc0
  · obtain ⟨c, hmc, hck, hc0⟩ :=
      exists_elevation_eq_zero_of_ge_of_le hmk (le_of_lt hk2) hm_ge hk_le
    exact hne c (by omega) (by omega) hc0

/-! ### Upper and lower primes and `RZL` / `LZR` decompositions -/

/-- A prime word `P` is an upper prime if `elevation P k > 0` for all `1 ≤ k < wordLen P`. -/
def IsUpperPrime (P : BalancedWord) : Prop :=
  IsPrime P ∧ ∀ k : ℕ, 1 ≤ k → k < wordLen P → 0 < elevation P k

/-- Unfolding lemma for `IsUpperPrime`. -/
theorem isUpperPrime_def (P : BalancedWord) :
    IsUpperPrime P ↔ IsPrime P ∧ ∀ k : ℕ, 1 ≤ k → k < wordLen P → 0 < elevation P k :=
  Iff.rfl

/-- A prime word `P` is a lower prime if `elevation P k < 0` for all `1 ≤ k < wordLen P`. -/
def IsLowerPrime (P : BalancedWord) : Prop :=
  IsPrime P ∧ ∀ k : ℕ, 1 ≤ k → k < wordLen P → elevation P k < 0

/-- Unfolding lemma for `IsLowerPrime`. -/
theorem isLowerPrime_def (P : BalancedWord) :
    IsLowerPrime P ↔ IsPrime P ∧ ∀ k : ℕ, 1 ≤ k → k < wordLen P → elevation P k < 0 :=
  Iff.rfl

/-- Decidability of `IsUpperPrime`. -/
instance instDecidablePredIsUpperPrime : DecidablePred IsUpperPrime :=
  fun P ↦
    let hiff :
        (IsPrime P ∧ ∀ k ∈ Finset.Ico 1 (wordLen P), 0 < elevation P k) ↔ IsUpperPrime P := by
      rw [isUpperPrime_def]
      simp only [Finset.mem_Ico, and_imp]
    let hdec :
        Decidable (IsPrime P ∧ ∀ k ∈ Finset.Ico 1 (wordLen P), 0 < elevation P k) :=
      @instDecidableAnd _ _ inferInstance
        (@Finset.decidableDforallFinset ℕ (Finset.Ico 1 (wordLen P))
          (fun k _ ↦ 0 < elevation P k)
          (fun _ _ ↦ inferInstance))
    @decidable_of_iff _ _ hiff hdec

/-- Decidability of `IsLowerPrime`. -/
instance instDecidablePredIsLowerPrime : DecidablePred IsLowerPrime :=
  fun P ↦
    let hiff :
        (IsPrime P ∧ ∀ k ∈ Finset.Ico 1 (wordLen P), elevation P k < 0) ↔ IsLowerPrime P := by
      rw [isLowerPrime_def]
      simp only [Finset.mem_Ico, and_imp]
    let hdec :
        Decidable (IsPrime P ∧ ∀ k ∈ Finset.Ico 1 (wordLen P), elevation P k < 0) :=
      @instDecidableAnd _ _ inferInstance
        (@Finset.decidableDforallFinset ℕ (Finset.Ico 1 (wordLen P))
          (fun k _ ↦ elevation P k < 0)
          (fun _ _ ↦ inferInstance))
    @decidable_of_iff _ _ hiff hdec

/-- Every upper prime is prime. -/
theorem isPrime_of_isUpperPrime {P : BalancedWord} (h : IsUpperPrime P) : IsPrime P :=
  h.1

/-- Interior elevations of an upper prime are strictly positive. -/
theorem pos_elevation_of_isUpperPrime {P : BalancedWord} (h : IsUpperPrime P)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < wordLen P) : 0 < elevation P k :=
  h.2 k hk1 hk2

/-- Every lower prime is prime. -/
theorem isPrime_of_isLowerPrime {P : BalancedWord} (h : IsLowerPrime P) : IsPrime P :=
  h.1

/-- Interior elevations of a lower prime are strictly negative. -/
theorem neg_elevation_of_isLowerPrime {P : BalancedWord} (h : IsLowerPrime P)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < wordLen P) : elevation P k < 0 :=
  h.2 k hk1 hk2

/-- Every prime word is either an upper prime or a lower prime. -/
theorem isUpperPrime_or_isLowerPrime {P : BalancedWord} (hP : IsPrime P) :
    IsUpperPrime P ∨ IsLowerPrime P := by
  rcases prime_elevation_pos_or_neg hP with hpos | hneg
  · exact Or.inl ⟨hP, hpos⟩
  · exact Or.inr ⟨hP, hneg⟩

/-- No word can be both an upper prime and a lower prime. -/
theorem not_isUpperPrime_and_isLowerPrime (P : BalancedWord) :
    ¬ (IsUpperPrime P ∧ IsLowerPrime P) := by
  rintro ⟨hU, hL⟩
  have hlen : 2 ≤ wordLen P := two_le_wordLen_of_isPrime hU.1
  have hpos : 0 < elevation P 1 := hU.2 1 le_rfl (by omega)
  have hneg : elevation P 1 < 0 := hL.2 1 le_rfl (by omega)
  omega

/-- The word `RL` is an upper prime. -/
theorem isUpperPrime_wordR_mul_wordL : IsUpperPrime (wordR * wordL) := by
  decide

/-- The word `LR` is a lower prime. -/
theorem isLowerPrime_wordL_mul_wordR : IsLowerPrime (wordL * wordR) := by
  decide

/-- Letter-flip involution exchanging `L` and `R`. -/
def flipLetter : BalancedLetter → BalancedLetter
  | .L => .R
  | .R => .L

/-- Flipping a letter twice returns the original letter. -/
@[simp]
theorem flipLetter_flipLetter (a : BalancedLetter) : flipLetter (flipLetter a) = a := by
  cases a <;> rfl

/-- Flipping a letter negates its weight. -/
@[simp]
theorem letterWeight_flipLetter (a : BalancedLetter) :
    letterWeight (flipLetter a) = -letterWeight a := by
  cases a <;> rfl

/-- Monoid automorphism on `BalancedWord` exchanging `L` and `R`. -/
def flipWord : BalancedWord →* BalancedWord :=
  FreeMonoid.lift (fun a ↦ FreeMonoid.of (flipLetter a))

/-- `flipWord` preserves `1`. -/
@[simp]
theorem flipWord_one : flipWord 1 = 1 :=
  map_one flipWord

/-- `flipWord` distributes over concatenation. -/
@[simp]
theorem flipWord_mul (W₁ W₂ : BalancedWord) :
    flipWord (W₁ * W₂) = flipWord W₁ * flipWord W₂ :=
  map_mul flipWord W₁ W₂

/-- `flipWord` applied to a single letter word. -/
@[simp]
theorem flipWord_of (a : BalancedLetter) :
    flipWord (FreeMonoid.of a) = FreeMonoid.of (flipLetter a) :=
  FreeMonoid.lift_eval_of _ _

/-- `flipWord` maps `wordL` to `wordR`. -/
@[simp]
theorem flipWord_wordL : flipWord wordL = wordR := rfl

/-- `flipWord` maps `wordR` to `wordL`. -/
@[simp]
theorem flipWord_wordR : flipWord wordR = wordL := rfl

/-- Underlying list of `flipWord W`. -/
@[simp]
theorem toList_flipWord (W : BalancedWord) :
    (flipWord W).toList = W.toList.map flipLetter := by
  rcases W with ⟨l⟩
  induction l with
  | nil => rfl
  | cons a xs ih =>
    have hcons : ({ toList := a :: xs } : BalancedWord) =
        FreeMonoid.of a * ({ toList := xs } : BalancedWord) := rfl
    rw [hcons, flipWord_mul, FreeMonoid.toList_mul, flipWord_of]
    simp [ih]

/-- Applying `flipWord` twice returns the original word. -/
@[simp]
theorem flipWord_flipWord (W : BalancedWord) : flipWord (flipWord W) = W := by
  apply FreeMonoid.ext
  simp [Function.comp_def]

/-- `flipWord` preserves word length. -/
@[simp]
theorem wordLen_flipWord (W : BalancedWord) : wordLen (flipWord W) = wordLen W := by
  simp [wordLen_def]

/-- `flipWord` negates word weight. -/
@[simp]
theorem wordWeight_flipWord (W : BalancedWord) : wordWeight (flipWord W) = -wordWeight W := by
  simp [wordWeight, List.map_map, Function.comp_def, List.sum_neg]

/-- `flipWord` preserves balancedness. -/
@[simp]
theorem isBalanced_flipWord (W : BalancedWord) : IsBalanced (flipWord W) ↔ IsBalanced W := by
  simp [isBalanced_iff_wordWeight_eq_zero]

/-- `flipWord` negates elevations. -/
@[simp]
theorem elevation_flipWord (W : BalancedWord) (k : ℕ) :
    elevation (flipWord W) k = -elevation W k := by
  simp [elevation, List.map_take, List.map_map, Function.comp_def, List.sum_neg]

/-- `flipWord` preserves primality. -/
@[simp]
theorem isPrime_flipWord (W : BalancedWord) : IsPrime (flipWord W) ↔ IsPrime W := by
  rw [isPrime_iff_prefix_not_isBalanced, isPrime_iff_prefix_not_isBalanced]
  have h1 : flipWord W ≠ 1 ↔ W ≠ 1 :=
    not_congr ⟨fun h ↦ by simpa using congrArg flipWord h, fun h ↦ by simp [h]⟩
  have h2 : ∀ k : ℕ,
      IsBalanced (FreeMonoid.ofList ((flipWord W).toList.take k)) ↔
      IsBalanced (FreeMonoid.ofList (W.toList.take k)) := by
    intro k
    have hlist : FreeMonoid.ofList ((flipWord W).toList.take k) =
        flipWord (FreeMonoid.ofList (W.toList.take k)) := by
      apply FreeMonoid.ext
      simp [List.map_take]
    rw [hlist, isBalanced_flipWord]
  rw [h1, isBalanced_flipWord, wordLen_flipWord]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun k ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact not_congr (h2 k)

/-- A word `P` is a lower prime if and only if `flipWord P` is an upper prime. -/
theorem isLowerPrime_iff_isUpperPrime_flipWord (P : BalancedWord) :
    IsLowerPrime P ↔ IsUpperPrime (flipWord P) := by
  simp [IsLowerPrime, IsUpperPrime]

/-- Every upper prime `P` decomposes as `R * L.prod * L` for a list `L` of upper primes. -/
theorem exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime {P : BalancedWord}
    (hU : IsUpperPrime P) :
    ∃ L : List BalancedWord, (∀ U ∈ L, IsUpperPrime U) ∧ P = wordR * L.prod * wordL := by
  have hP : IsPrime P := hU.1
  have hbal : IsBalanced P := hP.2.1
  have hlen : 2 ≤ wordLen P := two_le_wordLen_of_isPrime hP
  set n := wordLen P - 2
  have hlen_eq : wordLen P = n + 2 := by omega
  have h0_lt : 0 < P.toList.length := by rw [← wordLen_def]; omega
  have h1_lt : 1 < wordLen P := by omega
  have helev1 : elevation P 1 = letterWeight P.toList[0] := by
    simp only [elevation, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt,
      Option.toList_some, List.map_singleton, List.sum_singleton]
  have hpos1 : 0 < elevation P 1 := hU.2 1 le_rfl h1_lt
  have hhead : P.toList[0] = BalancedLetter.R := by
    cases h0 : P.toList[0] with
    | L =>
      rw [helev1, h0, letterWeight_L] at hpos1
      omega
    | R => rfl
  have hn1_lt : n + 1 < wordLen P := by omega
  have hn1_ge : 1 ≤ n + 1 := by omega
  have hpos_last : 0 < elevation P (n + 1) := hU.2 (n + 1) hn1_ge hn1_lt
  have helev_end : elevation P (n + 2) = 0 := by
    rw [← hlen_eq]
    exact elevation_eq_zero_of_isBalanced hbal
  have hsucc_last := elevation_succ hn1_lt
  rw [helev_end] at hsucc_last
  have hlast : P.toList[n + 1] = BalancedLetter.L := by
    cases hl : P.toList[n + 1] with
    | R =>
      rw [hl, letterWeight_R] at hsucc_last
      omega
    | L => rfl
  let Z : BalancedWord := FreeMonoid.ofList ((P.toList.drop 1).take n)
  have hZ_len : wordLen Z = n := by
    simp only [Z, wordLen_def, List.length_take, List.length_drop]
    rw [← wordLen_def, hlen_eq]
    omega
  have hP_eq : P = wordR * Z * wordL := by
    apply FreeMonoid.ext
    have htake1 : P.toList.take 1 = [BalancedLetter.R] := by
      rw [List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt,
        Option.toList_some, hhead]
    have hdrop_last : (P.toList.drop 1).drop n = [BalancedLetter.L] := by
      rw [List.drop_drop, Nat.add_comm]
      have hn1_list : n + 1 < P.toList.length := by rw [← wordLen_def, hlen_eq]; omega
      have hdrop_empty : P.toList.drop (n + 2) = [] :=
        List.drop_of_length_le (by rw [← wordLen_def, hlen_eq])
      have hlast' : P.toList[n + 1]'hn1_list = BalancedLetter.L := hlast
      rw [List.drop_eq_getElem_cons hn1_list, hdrop_empty, hlast']
    calc
      P.toList = P.toList.take 1 ++ P.toList.drop 1 := (List.take_append_drop 1 P.toList).symm
      _ = [BalancedLetter.R] ++ ((P.toList.drop 1).take n ++ (P.toList.drop 1).drop n) := by
        rw [htake1, List.take_append_drop]
      _ = [BalancedLetter.R] ++ Z.toList ++ [BalancedLetter.L] := by
        rw [hdrop_last, ← List.append_assoc]
      _ = (wordR * Z * wordL).toList := by
        simp [wordR_def, wordL_def, FreeMonoid.toList_mul]
  have hZ_nonneg : ∀ k : ℕ, k ≤ wordLen Z → 0 ≤ elevation Z k := by
    intro k hk
    have hk_le : k + 1 ≤ wordLen (wordR * Z) := by
      rw [wordLen_mul, wordLen_wordR]
      omega
    have hk_lt : k + 1 < wordLen P := by omega
    have hk_ge : 1 ≤ k + 1 := by omega
    have helev_step : elevation P (k + 1) = 1 + elevation Z k := by
      rw [hP_eq, elevation_mul_left (wordR * Z) wordL hk_le,
        Nat.add_comm k 1, ← wordLen_wordR, elevation_mul_right wordR Z k, wordWeight_wordR]
    have hpos_step : 0 < elevation P (k + 1) := hU.2 (k + 1) hk_ge hk_lt
    omega
  have hZ_bal : IsBalanced Z := by
    rw [isBalanced_iff_wordWeight_eq_zero, ← elevation_eq_wordWeight_of_le le_rfl, hZ_len]
    have hle : n + 1 ≤ wordLen (wordR * Z) := by
      rw [wordLen_mul, wordLen_wordR, hZ_len]
      omega
    have helev_step : elevation P (n + 1) = 1 + elevation Z n := by
      rw [hP_eq, elevation_mul_left (wordR * Z) wordL hle,
        Nat.add_comm n 1, ← wordLen_wordR, elevation_mul_right wordR Z n, wordWeight_wordR]
    rw [hlast, letterWeight_L] at hsucc_last
    omega
  refine ⟨primeFactors Z, ?_, ?_⟩
  · intro U hU_mem
    have hU_prime : IsPrime U := isPrime_of_mem_primeFactors hU_mem
    rcases isUpperPrime_or_isLowerPrime hU_prime with hU_up | hU_low
    · exact hU_up
    · exfalso
      obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hU_mem
      have hZ_split : Z = L₁.prod * U * L₂.prod := by
        calc
          Z = (primeFactors Z).prod := (prod_primeFactors hZ_bal).symm
          _ = (L₁ ++ U :: L₂).prod := by rw [hL]
          _ = L₁.prod * U * L₂.prod := by simp [List.prod_append, List.prod_cons, mul_assoc]
      have hL1_bal : IsBalanced L₁.prod :=
        isBalanced_list_prod fun V hV ↦
          (isPrime_of_mem_primeFactors (hL ▸ List.mem_append_left _ hV)).2.1
      have hL1_w : wordWeight L₁.prod = 0 := (isBalanced_iff_wordWeight_eq_zero L₁.prod).mp hL1_bal
      have hU_len : 2 ≤ wordLen U := two_le_wordLen_of_isPrime hU_prime
      have hidx_le1 : wordLen L₁.prod + 1 ≤ wordLen (L₁.prod * U) := by
        rw [wordLen_mul]
        omega
      have hidx_le2 : wordLen L₁.prod + 1 ≤ wordLen Z := by
        rw [hZ_split, wordLen_mul, wordLen_mul]
        omega
      have helev_U : elevation Z (wordLen L₁.prod + 1) = elevation U 1 := by
        rw [hZ_split, elevation_mul_left (L₁.prod * U) L₂.prod hidx_le1,
          elevation_mul_right L₁.prod U 1, hL1_w, zero_add]
      have hnn := hZ_nonneg (wordLen L₁.prod + 1) hidx_le2
      have hneg := hU_low.2 1 le_rfl (by omega)
      omega
  · rw [prod_primeFactors hZ_bal, ← hP_eq]

/-- Every upper prime `P` decomposes uniquely as `R * L.prod * L` where `L` is a list of upper
primes. -/
theorem existsUnique_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime {P : BalancedWord}
    (hU : IsUpperPrime P) :
    ∃! L : List BalancedWord, (∀ U ∈ L, IsUpperPrime U) ∧ P = wordR * L.prod * wordL := by
  obtain ⟨L, hL_up, hP_eq⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  refine ⟨L, ⟨hL_up, hP_eq⟩, ?_⟩
  rintro L' ⟨hL'_up, hP_eq'⟩
  have hprod : wordR * L'.prod * wordL = wordR * L.prod * wordL := hP_eq'.symm.trans hP_eq
  have hprod_eq : L'.prod = L.prod := mul_left_cancel (mul_right_cancel hprod)
  exact eq_of_prod_eq_of_forall_isPrime
    (fun U hmem ↦ (hL'_up U hmem).1)
    (fun U hmem ↦ (hL_up U hmem).1)
    hprod_eq

/-- Every lower prime `P` decomposes as `L * D.prod * R` for a list `D` of lower primes. -/
theorem exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime {P : BalancedWord}
    (hL : IsLowerPrime P) :
    ∃ D : List BalancedWord, (∀ W ∈ D, IsLowerPrime W) ∧ P = wordL * D.prod * wordR := by
  have hU : IsUpperPrime (flipWord P) := (isLowerPrime_iff_isUpperPrime_flipWord P).mp hL
  obtain ⟨L, hL_up, hflip_eq⟩ := exists_eq_wordR_mul_prod_mul_wordL_of_isUpperPrime hU
  refine ⟨L.map flipWord, ?_, ?_⟩
  · intro W hW
    obtain ⟨U, hU_mem, rfl⟩ := List.mem_map.mp hW
    rw [isLowerPrime_iff_isUpperPrime_flipWord, flipWord_flipWord]
    exact hL_up U hU_mem
  · have hprod_map : ∀ M : List BalancedWord, (M.map flipWord).prod = flipWord M.prod := by
      intro M
      induction M with
      | nil => simp
      | cons U M ih => simp [List.prod_cons, ih]
    have hP_flip := congrArg flipWord hflip_eq
    simpa [hprod_map L, mul_assoc] using hP_flip

/-- Every lower prime `P` decomposes uniquely as `L * D.prod * R` where `D` is a list of lower
primes. -/
theorem existsUnique_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime {P : BalancedWord}
    (hL : IsLowerPrime P) :
    ∃! D : List BalancedWord, (∀ W ∈ D, IsLowerPrime W) ∧ P = wordL * D.prod * wordR := by
  obtain ⟨D, hD_low, hP_eq⟩ := exists_eq_wordL_mul_prod_mul_wordR_of_isLowerPrime hL
  refine ⟨D, ⟨hD_low, hP_eq⟩, ?_⟩
  rintro D' ⟨hD'_low, hP_eq'⟩
  have hprod : wordL * D'.prod * wordR = wordL * D.prod * wordR := hP_eq'.symm.trans hP_eq
  have hprod_eq : D'.prod = D.prod := mul_left_cancel (mul_right_cancel hprod)
  exact eq_of_prod_eq_of_forall_isPrime
    (fun W hmem ↦ (hD'_low W hmem).1)
    (fun W hmem ↦ (hD_low W hmem).1)
    hprod_eq

/-! ### Concrete examples from Section 4 -/

/-- `RL` is a prime word. -/
theorem example_isPrime_RL : IsPrime (wordR * wordL) := by
  decide

/-- `LLRR` is a prime word. -/
theorem example_isPrime_LLRR : IsPrime (wordL * wordL * wordR * wordR) := by
  decide

/-- `RRRLRLLL` is a prime word. -/
theorem example_isPrime_RRRLRLLL :
    IsPrime (wordR * wordR * wordR * wordL * wordR * wordL * wordL * wordL) := by
  decide

/-- `RRLLRLRLLLRLRR` is not a prime word. -/
theorem example_not_isPrime_RRLLRLRLLLRLRR :
    ¬ IsPrime (wordR * wordR * wordL * wordL * wordR * wordL * wordR *
      wordL * wordL * wordL * wordR * wordL * wordR * wordR) := by
  decide

/-- The prime factorization of `RRLLRLRLLLRLRR` is `(RRLL)(RL)(RL)(LLRLRR)`. -/
theorem example_primeFactors_RRLLRLRLLLRLRR :
    primeFactors (wordR * wordR * wordL * wordL * wordR * wordL * wordR *
      wordL * wordL * wordL * wordR * wordL * wordR * wordR) =
      [wordR * wordR * wordL * wordL, wordR * wordL, wordR * wordL,
        wordL * wordL * wordR * wordL * wordR * wordR] := by
  symm
  refine primeFactors_unique ?_ (by simp [mul_assoc])
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;> decide

/-- The elevation sequence of `RRLL` is `[0, 1, 2, 1, 0]`. -/
theorem example_elevationSeq_RRLL :
    elevationSeq (wordR * wordR * wordL * wordL) = [0, 1, 2, 1, 0] := by
  decide

/-- The elevation multiset of `RRLL` is `{0, 0, 1, 1, 2}`. -/
theorem example_elevationMultiset_RRLL :
    elevationMultiset (wordR * wordR * wordL * wordL) = ({0, 0, 1, 1, 2} : Multiset ℤ) := by
  decide

/-- The elevation sequence of `RRRLLRLLLLRRRL` is
`[0, 1, 2, 3, 2, 1, 2, 1, 0, -1, -2, -1, 0, 1, 0]`. -/
theorem example_elevationSeq_RRRLLRLLLLRRRL :
    elevationSeq (wordR * wordR * wordR * wordL * wordL * wordR * wordL *
      wordL * wordL * wordL * wordR * wordR * wordR * wordL) =
      [0, 1, 2, 3, 2, 1, 2, 1, 0, -1, -2, -1, 0, 1, 0] := by
  decide

/-- The elevation multiset of `RRRLLRLLLLRRRL` is
`{-2, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3}`. -/
theorem example_elevationMultiset_RRRLLRLLLLRRRL :
    elevationMultiset (wordR * wordR * wordR * wordL * wordL * wordR * wordL *
      wordL * wordL * wordL * wordR * wordR * wordR * wordL) =
      ({-2, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3} : Multiset ℤ) := by
  decide

/-- The elevation sequence of `RRRLLRLL` is `[0, 1, 2, 3, 2, 1, 2, 1, 0]`. -/
theorem example_elevationSeq_RRRLLRLL :
    elevationSeq (wordR * wordR * wordR * wordL * wordL * wordR * wordL * wordL) =
      [0, 1, 2, 3, 2, 1, 2, 1, 0] := by
  decide

/-- The elevation sequence of `RRLRRLLL` is `[0, 1, 2, 1, 2, 3, 2, 1, 0]`. -/
theorem example_elevationSeq_RRLRRLLL :
    elevationSeq (wordR * wordR * wordL * wordR * wordR * wordL * wordL * wordL) =
      [0, 1, 2, 1, 2, 3, 2, 1, 0] := by
  decide

/-- `RRRLLRLL` and `RRLRRLLL` have the same elevation multiset. -/
theorem example_elevationMultiset_RRRLLRLL_eq_RRLRRLLL :
    elevationMultiset (wordR * wordR * wordR * wordL * wordL * wordR * wordL * wordL) =
      elevationMultiset (wordR * wordR * wordL * wordR * wordR * wordL * wordL * wordL) := by
  decide

/-- `RRLRRLRRLLLL` is an upper prime. -/
theorem example_isUpperPrime_RRLRRLRRLLLL :
    IsUpperPrime (wordR * wordR * wordL * wordR * wordR * wordL *
      wordR * wordR * wordL * wordL * wordL * wordL) := by
  decide

/-- `LLRLRLRLRR` is a lower prime. -/
theorem example_isLowerPrime_LLRLRLRLRR :
    IsLowerPrime (wordL * wordL * wordR * wordL * wordR * wordL *
      wordR * wordL * wordR * wordR) := by
  decide

/-- `RRLRRLLL` decomposes as `R * ((RL) * (RRLL)) * L` into upper primes `RL` and `RRLL`. -/
theorem example_RRLRRLLL_eq_RZL :
    wordR * wordR * wordL * wordR * wordR * wordL * wordL * wordL =
      wordR * ([wordR * wordL, wordR * wordR * wordL * wordL].prod) * wordL ∧
      ∀ U ∈ [wordR * wordL, wordR * wordR * wordL * wordL], IsUpperPrime U := by
  refine ⟨by simp [mul_assoc], ?_⟩
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl <;> decide

end Papers.arxiv_2305_00102
