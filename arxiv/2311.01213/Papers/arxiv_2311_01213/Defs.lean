module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Ablayev, Marat Ablayev, Nailya
   Salikhova, "Hybrid classical-quantum text search based on hashing", arXiv:2311.01213,
   https://arxiv.org/abs/2311.01213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_01213/README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import Mathlib.Data.Nat.Prime.Nth

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Core Definitions for Hybrid Classical-Quantum Text Search Based on Hashing

This module defines the basic combinatorial, number-theoretic, and universal-hashing objects for
Farid Ablayev, Marat Ablayev, and Nailya Salikhova,
*Hybrid classical-quantum text search based on hashing* (`arXiv:2311.01213`):

* Binary text vocabularies `V(string, m)` and the unique-occurrence hypothesis (Section 3,
  `main.tex:75-78`, `212-225`).
* Integer encodings `a(w) ∈ {0, …, 2^m - 1}`, fixed-width binary representations `bin(r)`,
  sets of the first `d` primes `P_d = {p₁, …, p_d}`, and the Freivalds prime-remainder hash family
  `ℱ = {f₁, …, f_d}` (Section 3.2, `main.tex:303-316`; Section 5, `main.tex:557-566`).
* Strongly `(n, ε)`-universal hash families (Section 5, Definition 1, `main.tex:542-556`),
  extending `Cslib.Probability.IsUniversalHash` and coinciding with it at `n = 1`.

## Main definitions

* `Papers.arxiv_2311_01213.wordVal`: integer value `a(w) ∈ {0, …, 2^m - 1}` of `w : BitString m`.
* `Papers.arxiv_2311_01213.binRep`: fixed-length binary representation `bin(r) : BitString l`.
* `Papers.arxiv_2311_01213.vocabOfString`: vocabulary `V(string, m)` of all length-`m` substrings.
* `Papers.arxiv_2311_01213.OccursUniquely`: predicate asserting a word occurs exactly once in a
  vocabulary.
* `Papers.arxiv_2311_01213.firstPrimes`: set `P_d` of the first `d` prime numbers.
* `Papers.arxiv_2311_01213.freivaldsHashLen`: bit-length `⌈log₂ p_d⌉` of Freivalds prime hashes.
* `Papers.arxiv_2311_01213.freivaldsFamily`: Freivalds prime-remainder hash family `f_j(w)`.
* `Papers.arxiv_2311_01213.IsStronglyUniversalHash`: strongly `(n, ε)`-universal hash family
  (Definition 1, `main.tex:542-552`).
* `Papers.arxiv_2311_01213.badPrimeSet`, `Papers.arxiv_2311_01213.badPrimeProb`: bad prime
  indices `P_bad` and probability `Pr_bad = |P_bad| / |P_d|` (Section 4.3, `main.tex:467-495`).

## Main results

* `Papers.arxiv_2311_01213.isStronglyUniversalHash_one_iff`: equivalence between strongly
  `(1, ε)`-universality and standard `ε`-universality (`main.tex:555`).
* `Papers.arxiv_2311_01213.isStronglyUniversalHash_iff_card_eq`: equivalence with exact
  `n`-subsets whenever `n < |X|`.
* `Papers.arxiv_2311_01213.isStronglyUniversalHash_of_isUniversalHash`: union bound lifting an
  `ε`-universal family to a strongly `(n, n * ε)`-universal family.
-/

public section

namespace Papers.arxiv_2311_01213

open Finset
open scoped ENNReal

/-! ### Binary word encodings and text vocabularies -/

/-- The natural number `a(w) ∈ {0, …, 2^m - 1}` represented by a binary word `w` of length `m`
(`main.tex:305`), defined via the canonical bijection `Cslib.BitString.equivFin`. -/
def wordVal {m : ℕ} (w : Cslib.BitString m) : ℕ :=
  (Cslib.BitString.equivFin m w).val

/-- The integer value of a length-`m` binary word is strictly less than `2^m`. -/
theorem wordVal_lt {m : ℕ} (w : Cslib.BitString m) : wordVal w < 2 ^ m :=
  (Cslib.BitString.equivFin m w).isLt

/-- Distinct length-`m` binary words represent distinct integers. -/
theorem wordVal_injective (m : ℕ) : Function.Injective (@wordVal m) := fun _ _ h =>
  (Cslib.BitString.equivFin m).injective (Fin.ext h)

/-- The length-`l` binary representation `bin(r)` of a natural number `r < 2^l` (`main.tex:308`). -/
def binRep {l : ℕ} (r : ℕ) (hr : r < 2 ^ l) : Cslib.BitString l :=
  (Cslib.BitString.equivFin l).symm ⟨r, hr⟩

/-- `wordVal` is a left inverse to `binRep`. -/
@[simp]
theorem wordVal_binRep {l : ℕ} (r : ℕ) (hr : r < 2 ^ l) : wordVal (binRep r hr) = r := by
  simp [wordVal, binRep]

/-- `binRep` is injective on `{0, …, 2^l - 1}`. -/
theorem binRep_eq_iff {l : ℕ} {r₁ r₂ : ℕ} (h₁ : r₁ < 2 ^ l) (h₂ : r₂ < 2 ^ l) :
    binRep r₁ h₁ = binRep r₂ h₂ ↔ r₁ = r₂ := by
  constructor
  · intro h
    have := congrArg wordVal h
    simpa only [wordVal_binRep] using this
  · intro h
    subst h
    rfl

/-- The vocabulary `V(string, m) = {w₀, …, w_{n-1}}` of all `n = N + 1 - m` contiguous length-`m`
substrings of a binary text `s` of length `N` (`main.tex:216-222`). -/
def vocabOfString {N : ℕ} (s : Cslib.BitString N) (m : ℕ) (hm : m < N) :
    Fin (N + 1 - m) → Cslib.BitString m :=
  fun k i => s ⟨k.val + i.val, by omega⟩

/-- Bit-level formula for `vocabOfString`. -/
theorem vocabOfString_apply {N : ℕ} (s : Cslib.BitString N) (m : ℕ) (hm : m < N)
    (k : Fin (N + 1 - m)) (i : Fin m) :
    vocabOfString s m hm k i = s ⟨k.val + i.val, by omega⟩ := by
  rfl

/-- Standing uniqueness assumption (`main.tex:91, 214`): the target word `w` occurs at a unique
index `k` in the vocabulary `V`. -/
def OccursUniquely {n m : ℕ} (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) : Prop :=
  ∃! k : Fin n, V k = w

/-- Constructor for `OccursUniquely`. -/
theorem occursUniquely_of_unique {n m : ℕ} {V : Fin n → Cslib.BitString m} {w : Cslib.BitString m}
    (k₀ : Fin n) (hk₀ : V k₀ = w) (huniq : ∀ k, V k = w → k = k₀) : OccursUniquely V w :=
  ⟨k₀, hk₀, huniq⟩

/-- The unique index `k` of `w` in a vocabulary satisfying `OccursUniquely V w`. -/
noncomputable def uniqueIndex {n m : ℕ} {V : Fin n → Cslib.BitString m} {w : Cslib.BitString m}
    (h : OccursUniquely V w) : Fin n :=
  h.choose

/-- Specification of `uniqueIndex`: `V (uniqueIndex h) = w`. -/
theorem vocab_uniqueIndex {n m : ℕ} {V : Fin n → Cslib.BitString m} {w : Cslib.BitString m}
    (h : OccursUniquely V w) : V (uniqueIndex h) = w :=
  h.choose_spec.1

/-- Uniqueness of `uniqueIndex`: `V k = w ↔ k = uniqueIndex h`. -/
theorem eq_uniqueIndex_iff {n m : ℕ} {V : Fin n → Cslib.BitString m} {w : Cslib.BitString m}
    (h : OccursUniquely V w) (k : Fin n) : V k = w ↔ k = uniqueIndex h :=
  ⟨fun hk => h.choose_spec.2 k hk, fun hk => hk ▸ vocab_uniqueIndex h⟩

/-! ### First `d` primes and Freivalds prime-remainder hashing -/

/-- The `j`-th prime number (0-indexed: `nthPrime 0 = 2`, so `nthPrime (d - 1) = p_d`). -/
noncomputable abbrev nthPrime (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime j

/-- Every `nthPrime j` is prime. -/
theorem prime_nthPrime (j : ℕ) : (nthPrime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

/-- Every `nthPrime j` is positive. -/
theorem nthPrime_pos (j : ℕ) : 0 < nthPrime j :=
  (prime_nthPrime j).pos

/-- `nthPrime` is strictly monotone. -/
theorem strictMono_nthPrime : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  strictMono_nthPrime.injective

/-- The set `P_d = {p₁, …, p_d}` of the first `d` prime numbers (`main.tex:315`). -/
noncomputable def firstPrimes (d : ℕ) : Finset ℕ :=
  (Finset.range d).image nthPrime

/-- The set `P_d` contains exactly `d` primes. -/
@[simp]
theorem card_firstPrimes (d : ℕ) : (firstPrimes d).card = d := by
  rw [firstPrimes, card_image_of_injective _ nthPrime_injective, card_range]

/-- Every element of `P_d` is prime. -/
theorem prime_of_mem_firstPrimes {d p : ℕ} (hp : p ∈ firstPrimes d) : p.Prime := by
  rcases mem_image.mp hp with ⟨j, _, rfl⟩
  exact prime_nthPrime j

/-- Every element of `P_d` (`d ≥ 1`) is at most the `d`-th prime `p_d = nthPrime (d - 1)`. -/
theorem le_nthPrime_sub_one_of_mem_firstPrimes {d p : ℕ} (hd : 0 < d) (hp : p ∈ firstPrimes d) :
    p ≤ nthPrime (d - 1) := by
  rcases mem_image.mp hp with ⟨j, hj, rfl⟩
  rw [mem_range] at hj
  exact strictMono_nthPrime.monotone (by omega)

/-- The number of bits `⌈log₂ p⌉` needed to encode remainders in `{0, …, p - 1}` for a prime `p`. -/
def primeBitLen (p : ℕ) : ℕ :=
  Nat.clog 2 p

/-- Characterization of `primeBitLen` as `Nat.clog 2`. -/
theorem primeBitLen_eq_clog (p : ℕ) : primeBitLen p = Nat.clog 2 p := by
  rfl

/-- For any prime `p`, `primeBitLen p ≥ 1`. -/
theorem one_le_primeBitLen {p : ℕ} (hp : p.Prime) : 1 ≤ primeBitLen p := by
  rw [primeBitLen]
  have h0 : 0 < Nat.clog 2 p := Nat.clog_pos (by decide : 1 < 2) hp.one_lt
  omega

/-- Every remainder modulo `p` fits in `primeBitLen p` bits. -/
theorem lt_two_pow_primeBitLen (p : ℕ) : p ≤ 2 ^ primeBitLen p :=
  Nat.le_pow_clog (by decide : 1 < 2) p

/-- Upper bound `primeBitLen p ≤ Nat.log 2 p + 1` for every `p : ℕ`. -/
theorem primeBitLen_le_log_add_one (p : ℕ) : primeBitLen p ≤ Nat.log 2 p + 1 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

/-- The uniform bit-length `l = ⌈log₂ p_d⌉` of the Freivalds prime-remainder hash family on the
first `d` primes (`main.tex:565`). -/
noncomputable def freivaldsHashLen (d : ℕ) : ℕ :=
  primeBitLen (nthPrime (d - 1))

/-- Semantic relation between `freivaldsHashLen d` and `primeBitLen` of the `d`-th prime. -/
theorem freivaldsHashLen_eq_primeBitLen (d : ℕ) :
    freivaldsHashLen d = primeBitLen (nthPrime (d - 1)) := by
  rfl

/-- For `d ≥ 1`, the Freivalds hash length is at least `1`. -/
theorem one_le_freivaldsHashLen (d : ℕ) : 1 ≤ freivaldsHashLen d :=
  one_le_primeBitLen (prime_nthPrime (d - 1))

/-- Every prime in `P_d` has bit-length at most `freivaldsHashLen d`. -/
theorem primeBitLen_le_freivaldsHashLen {d p : ℕ} (hd : 0 < d) (hp : p ∈ firstPrimes d) :
    primeBitLen p ≤ freivaldsHashLen d := by
  exact Nat.clog_mono_right 2 (le_nthPrime_sub_one_of_mem_firstPrimes hd hp)

/-- The remainder `r(w)_p = a(w) mod p` of a binary word `w` modulo `p` (`main.tex:314`). -/
def primeRemainder (p : ℕ) {m : ℕ} (w : Cslib.BitString m) : ℕ :=
  wordVal w % p

/-- The hashed binary word `v(w) = bin(r(w)_p)` of length `l` for a prime `p ≤ 2^l`
(`main.tex:314, 564`). -/
def primeHashWord {l : ℕ} (p : ℕ) (hp0 : 0 < p) (hpl : p ≤ 2 ^ l) {m : ℕ}
    (w : Cslib.BitString m) : Cslib.BitString l :=
  binRep (primeRemainder p w) (lt_of_lt_of_le (Nat.mod_lt _ hp0) hpl)

/-- Two words have the same `primeHashWord` iff their integer values are congruent modulo `p`. -/
theorem primeHashWord_eq_iff {l m : ℕ} (p : ℕ) (hp0 : 0 < p) (hpl : p ≤ 2 ^ l)
    (w₁ w₂ : Cslib.BitString m) :
    primeHashWord p hp0 hpl w₁ = primeHashWord p hp0 hpl w₂ ↔
      wordVal w₁ % p = wordVal w₂ % p := by
  rw [primeHashWord, primeHashWord, binRep_eq_iff, primeRemainder, primeRemainder]

/-- The Freivalds prime-remainder hash family `ℱ = {f₁, …, f_d}` of `(m, l)`-functions with
`l = freivaldsHashLen d` (`main.tex:559-565`). -/
noncomputable def freivaldsFamily (d m : ℕ) (hd : 0 < d) :
    Fin d → Cslib.BitString m → Cslib.BitString (freivaldsHashLen d) :=
  fun j w =>
    primeHashWord (nthPrime j.val) (nthPrime_pos j.val)
      (le_trans (strictMono_nthPrime.monotone (by omega))
        (lt_two_pow_primeBitLen (nthPrime (d - 1)))) w

/-- Collision criterion for the Freivalds hash family: `f_j(w₁) = f_j(w₂)` iff
`a(w₁) ≡ a(w₂) (mod p_j)`. -/
theorem freivaldsFamily_eq_iff {d m : ℕ} (hd : 0 < d) (j : Fin d)
    (w₁ w₂ : Cslib.BitString m) :
    freivaldsFamily d m hd j w₁ = freivaldsFamily d m hd j w₂ ↔
      wordVal w₁ % nthPrime j.val = wordVal w₂ % nthPrime j.val :=
  primeHashWord_eq_iff _ _ _ w₁ w₂

/-! ### Strongly `(n, ε)`-universal hash families (Definition 1) -/

/-- A keyed hash family `(seed, hash)` is a **strongly `(n, ε)`-universal family** (Definition 1,
`main.tex:542-552`) if for every set `S` of at most `n` elements and every `w ∉ S`, the probability
that a random hash `f ~ seed` collides `w` with some `v ∈ S` is at most `ε`.

Note: formulating the size condition as `S.card ≤ n` (rather than strictly `S.card = n`) avoids
vacuity when `n ≥ |X|` while remaining equivalent to `S.card = n` whenever `n < |X|`
(see `isStronglyUniversalHash_iff_card_eq`). -/
def IsStronglyUniversalHash {ι X Y : Type*} (seed : PMF ι) (hash : ι → X → Y)
    (n : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (S : Finset X), S.card ≤ n → ∀ w ∉ S,
    seed.toOuterMeasure {i | ∃ v ∈ S, hash i v = hash i w} ≤ ε

/-- A strongly `(1, ε)`-universal hash family is equivalent to a standard `ε`-universal hash family
`Cslib.Probability.IsUniversalHash` (`main.tex:555`). -/
theorem isStronglyUniversalHash_one_iff {ι X Y : Type*} (seed : PMF ι) (hash : ι → X → Y)
    (ε : ℝ≥0∞) :
    IsStronglyUniversalHash seed hash 1 ε ↔ Cslib.Probability.IsUniversalHash seed hash ε := by
  classical
  constructor
  · intro h x x' hne
    have hcard : ({x} : Finset X).card ≤ 1 := by simp
    have hnot : x' ∉ ({x} : Finset X) := by simpa [Finset.mem_singleton] using hne.symm
    have hset : {i | ∃ v ∈ ({x} : Finset X), hash i v = hash i x'} =
        {i | hash i x = hash i x'} := by
      ext i
      simp
    simpa only [hset] using h {x} hcard x' hnot
  · intro h S hcard w hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp
    · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
      have hne : v ≠ w := by
        intro heq
        exact hw (by simp [heq])
      have hset : {i | ∃ u ∈ ({v} : Finset X), hash i u = hash i w} =
          {i | hash i v = hash i w} := by
        ext i
        simp
      simpa only [hset] using h v w hne

/-- Whenever `n < |X|`, strong `(n, ε)`-universality is equivalent to the exact-`n`-subset
condition. -/
theorem isStronglyUniversalHash_iff_card_eq {ι X Y : Type*} [Fintype X]
    (seed : PMF ι) (hash : ι → X → Y) {n : ℕ} (hn : n < Fintype.card X) (ε : ℝ≥0∞) :
    IsStronglyUniversalHash seed hash n ε ↔
      ∀ (S : Finset X), S.card = n → ∀ w ∉ S,
        seed.toOuterMeasure {i | ∃ v ∈ S, hash i v = hash i w} ≤ ε := by
  classical
  constructor
  · intro h S hcard w hw
    exact h S hcard.le w hw
  · intro h S hcard w hw
    have hsub : S ⊆ Finset.univ.erase w := by
      intro x hx
      exact mem_erase.mpr ⟨fun hxw => hw (hxw ▸ hx), mem_univ x⟩
    have hle : n - S.card ≤ ((Finset.univ.erase w) \ S).card := by
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ w), card_univ]
      omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro x hxS hxR
      exact (mem_sdiff.mp (hRsub hxR)).2 hxS
    let T : Finset X := S ∪ R
    have hTcard : T.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, hRcard]
      omega
    have hwT : w ∉ T := by
      intro hmem
      rcases mem_union.mp hmem with hS | hR
      · exact hw hS
      · exact (mem_erase.mp (mem_sdiff.mp (hRsub hR)).1).1 rfl
    have hmono : {i | ∃ v ∈ S, hash i v = hash i w} ⊆ {i | ∃ v ∈ T, hash i v = hash i w} := by
      rintro i ⟨v, hv, heq⟩
      exact ⟨v, mem_union_left R hv, heq⟩
    exact (seed.toOuterMeasure.mono hmono).trans (h T hTcard w hwT)

/-- Union bound: any `ε`-universal hash family is strongly `(n, n * ε)`-universal. -/
theorem isStronglyUniversalHash_of_isUniversalHash {ι X Y : Type*} {seed : PMF ι}
    {hash : ι → X → Y} {ε : ℝ≥0∞} (hh : Cslib.Probability.IsUniversalHash seed hash ε) (n : ℕ) :
    IsStronglyUniversalHash seed hash n (n * ε) := by
  intro S hcard w hw
  have hunion : {i | ∃ v ∈ S, hash i v = hash i w} =
      ⋃ v ∈ (S : Set X), {i | hash i v = hash i w} := by
    ext i
    simp
  rw [hunion]
  calc
    seed.toOuterMeasure (⋃ v ∈ (S : Set X), {i | hash i v = hash i w})
        ≤ ∑ v ∈ S, seed.toOuterMeasure {i | hash i v = hash i w} :=
      MeasureTheory.measure_biUnion_finset_le S fun v => {i | hash i v = hash i w}
    _ ≤ ∑ _v ∈ S, ε := Finset.sum_le_sum fun v hv => hh v w fun hvw => hw (hvw ▸ hv)
    _ = S.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * ε := by gcongr

/-- Monotonicity of strong `(n, ε)`-universality in `ε`. -/
theorem IsStronglyUniversalHash.mono {ι X Y : Type*} {seed : PMF ι} {hash : ι → X → Y}
    {n : ℕ} {ε ε' : ℝ≥0∞} (hh : IsStronglyUniversalHash seed hash n ε) (hε : ε ≤ ε') :
    IsStronglyUniversalHash seed hash n ε' :=
  fun S hS w hw => (hh S hS w hw).trans hε

/-! ### Good and bad hash keys / primes (`main.tex:467-495`) -/

/-- The set of "bad" keys `i` for a vocabulary `V` and word `w`: those for which some word
`V k ≠ w` collides with `w` under `hash i`. -/
def badKeySet {ι Y : Type*} {n m : ℕ} (hash : ι → Cslib.BitString m → Y)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) : Set ι :=
  {i | ∃ k : Fin n, V k ≠ w ∧ hash i (V k) = hash i w}

/-- Membership characterization for `badKeySet`. -/
theorem mem_badKeySet_iff {ι Y : Type*} {n m : ℕ} {hash : ι → Cslib.BitString m → Y}
    {V : Fin n → Cslib.BitString m} {w : Cslib.BitString m} {i : ι} :
    i ∈ badKeySet hash V w ↔ ∃ k : Fin n, V k ≠ w ∧ hash i (V k) = hash i w := by
  rfl

/-- For a strongly `(n, ε)`-universal hash family, the probability of choosing a bad key for any
length-`n` vocabulary `V` and word `w` is at most `ε`. -/
theorem toOuterMeasure_badKeySet_le {ι Y : Type*} {n m : ℕ} {seed : PMF ι}
    {hash : ι → Cslib.BitString m → Y} {ε : ℝ≥0∞}
    (hh : IsStronglyUniversalHash seed hash n ε)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) :
    seed.toOuterMeasure (badKeySet hash V w) ≤ ε := by
  classical
  let S : Finset (Cslib.BitString m) := (Finset.univ.image V).erase w
  have hScard : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ.image V).card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hwS : w ∉ S := Finset.notMem_erase w _
  have hsub : badKeySet hash V w = {i | ∃ v ∈ S, hash i v = hash i w} := by
    ext i
    simp only [badKeySet, S, Set.mem_ofPred_eq, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hcol⟩
      exact ⟨V k, ⟨hk, k, rfl⟩, hcol⟩
    · rintro ⟨v, ⟨hv, k, rfl⟩, hcol⟩
      exact ⟨k, hv, hcol⟩
  rw [hsub]
  exact hh S hScard w hwS

/-- The finite set `P_bad ⊆ P_d` of bad primes for vocabulary `V` and target word `w`
(`main.tex:467-495`). -/
noncomputable def badPrimeSet (d : ℕ) {n m : ℕ} (V : Fin n → Cslib.BitString m)
    (w : Cslib.BitString m) : Finset ℕ :=
  (firstPrimes d).filter fun p => ∃ k : Fin n, V k ≠ w ∧ primeRemainder p (V k) = primeRemainder p w

/-- The probability `Pr_bad = |P_bad| / |P_d|` of choosing a bad prime uniformly from `P_d`
(`main.tex:479, 492`). -/
noncomputable def badPrimeProb (d : ℕ) {n m : ℕ} (V : Fin n → Cslib.BitString m)
    (w : Cslib.BitString m) : ℝ :=
  ((badPrimeSet d V w).card : ℝ) / ((firstPrimes d).card : ℝ)

/-- The uniform distribution on `Fin d` for `d > 0`. -/
noncomputable def uniformIndex (d : ℕ) (hd : 0 < d) : PMF (Fin d) :=
  @Cslib.Probability.PMF.uniformOfFintype (Fin d) _ ⟨⟨0, hd⟩⟩

/-- Point mass of `uniformIndex d hd`: every index has probability `d⁻¹`. -/
theorem uniformIndex_apply {d : ℕ} (hd : 0 < d) (j : Fin d) :
    uniformIndex d hd j = (d : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [uniformIndex, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- Counting criterion for `Cslib.Probability.IsUniversalHash` under `uniformIndex d hd`. -/
theorem isUniversalHash_uniformIndex_of_card_le {d : ℕ} (hd : 0 < d) {X Y : Type*}
    [DecidableEq Y] {hash : Fin d → X → Y} {c : ℕ}
    (hc : ∀ x x', x ≠ x' → (Finset.univ.filter fun i : Fin d => hash i x = hash i x').card ≤ c) :
    Cslib.Probability.IsUniversalHash (uniformIndex d hd) hash ((c : ℝ≥0∞) / d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  simpa only [uniformIndex, Fintype.card_fin] using
    Cslib.Probability.IsUniversalHash.of_card_le (ι := Fin d) (hash := hash) (c := c) hc

/-- Equivalence between `badPrimeProb d V w` and the uniform outer measure of
`badKeySet` for the Freivalds hash family. -/
theorem badPrimeProb_eq_toOuterMeasure_toReal {d n m : ℕ} (hd : 0 < d)
    (V : Fin n → Cslib.BitString m) (w : Cslib.BitString m) :
    badPrimeProb d V w =
      ((uniformIndex d hd).toOuterMeasure
        (badKeySet (freivaldsFamily d m hd) V w)).toReal := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [uniformIndex, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fin,
    ← div_eq_mul_inv, badPrimeProb, card_firstPrimes]
  congr 1
  norm_cast
  have hbij :
      (Finset.univ.filter (fun j : Fin d => j ∈ badKeySet (freivaldsFamily d m hd) V w)).image
        (fun j : Fin d => nthPrime j.val) = badPrimeSet d V w := by
    ext p
    rw [badPrimeSet, firstPrimes, Finset.mem_image, Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, badKeySet,
      Set.mem_ofPred_eq, freivaldsFamily_eq_iff, primeRemainder]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, j.isLt, rfl⟩, hj⟩
    · rintro ⟨⟨j, hj, rfl⟩, hbad⟩
      exact ⟨⟨j, hj⟩, hbad, rfl⟩
  rw [← hbij, Finset.card_image_of_injective]
  intro j₁ j₂ h
  exact Fin.ext (nthPrime_injective h)

end Papers.arxiv_2311_01213
