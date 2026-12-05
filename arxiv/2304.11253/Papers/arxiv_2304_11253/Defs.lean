module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clean Words, Hamming Neighbors, and Weight-Enumerators

Core definitions and foundational API for counting clean words over a finite alphabet according to
their length, individual letter multiplicities, and number of clean Hamming-distance-1 neighbors.

## Main declarations

* `IsClean`, `IsDirty`: words avoiding (resp. containing) a finite set `M` of forbidden consecutive
  substrings (`List.IsInfix`).
* `IsNeighbor`, `neighbors`, `card_neighbors`: Hamming-distance-1 adjacency on words of equal
  length, with exact cardinality `w.length * (Fintype.card A - 1)`.
* `cleanNeighbors`, `cleanNeighborCount`, `cleanNeighborCount_eq_sum`: the clean neighbors of a
  word and their count `NCN(w)`.
* `wordsOfLength`, `cleanWordsOfLength`, `cleanWordsWithPrefix`: finite sets of all words, clean
  words, and prefix-restricted clean words of fixed length.
* `cleanCount`, `cleanPrefixCount`, `cleanWordWeight`, `cleanWordsWeightSum`: bi-sequence counts
  `f_{n,k}` and monomial weights `x^|w| y^{NCN(w)}`.
* `wordLetterWeight`, `weightedCleanWordPS`, `weightedCleanWordPrefixPS`: unified formal power
  series in `PowerSeries (Polynomial R)` parameterized by a letter-weight function `wt : A → R`.
* `cleanWordGF`, `cleanWordPrefixGF`, `bivariateToMv`: bivariate generating function in
  `MvPowerSeries (Fin 2) ℤ` and its injective ring-homomorphism bridge from
  `PowerSeries (Polynomial ℤ)`.
* `letterExponent`, `letterWeightedGF`, `letterWeightedPrefixGF`, `trivariateToMv`: multivariate
  letter-weighted generating function in `MvPowerSeries (Fin 2 ⊕ A) ℤ` and its ring-homomorphism
  bridge from `PowerSeries (Polynomial (MvPolynomial A ℤ))`.

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Lines 90–92 (Definition of clean and dirty words): `IsClean`, `IsDirty`, `isClean_iff`,
    `isDirty_iff`.
  * Lines 111–118 (Definition of Hamming-distance-1 neighbors and count `n * (|A| - 1)`):
    `IsNeighbor`, `isNeighbor_iff_exists_unique`, `neighbors`, `card_neighbors`.
  * Lines 120–128 (Number of clean neighbors `NCN`): `cleanNeighbors`, `cleanNeighborCount`,
    `cleanNeighborCount_eq_sum`.
  * Lines 131–136, 169–191 (Bivariate generating function `f(x, y)` and prefix weight-enumerators):
    `cleanCount`, `cleanWordWeight`, `cleanWordGF`, `cleanWordPrefixGF`, `weightedCleanWordPS`,
    `weightedCleanWordPrefixPS`.
  * Lines 158–160, 225–233 (Letter-weighted generating function): `letterExponent`,
    `letterWeightedGF`, `letterWeightedPrefixGF`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators

/-! ### Clean and dirty words -/

section CleanWords

variable {A : Type*}

/-- A word `w` over `A` is *clean* with respect to a finite set `M` of forbidden words if no
member of `M` occurs as a consecutive substring (`List.IsInfix`) of `w`. -/
def IsClean (M : Finset (List A)) (w : List A) : Prop :=
  ∀ m ∈ M, ¬ (m <:+: w)

/-- A word `w` over `A` is *dirty* with respect to `M` if it is not clean, i.e., some member of
`M` occurs as a consecutive substring of `w`. -/
def IsDirty (M : Finset (List A)) (w : List A) : Prop :=
  ¬ IsClean M w

theorem isClean_iff {M : Finset (List A)} {w : List A} :
    IsClean M w ↔ ∀ m ∈ M, ¬ (m <:+: w) := by
  rfl

theorem isDirty_iff {M : Finset (List A)} {w : List A} :
    IsDirty M w ↔ ∃ m ∈ M, m <:+: w := by
  simp only [IsDirty, IsClean, not_forall, not_not, exists_prop]

/-- Decidability of `IsClean` over an alphabet with decidable equality. -/
instance instDecidablePredIsClean [DecidableEq A] (M : Finset (List A)) :
    DecidablePred (IsClean M) :=
  fun w ↦ decidable_of_iff (∀ m ∈ M, ¬ (m <:+: w)) isClean_iff.symm

/-- Decidability of `IsDirty` over an alphabet with decidable equality. -/
instance instDecidablePredIsDirty [DecidableEq A] (M : Finset (List A)) :
    DecidablePred (IsDirty M) :=
  fun w ↦ decidable_of_iff (∃ m ∈ M, m <:+: w) isDirty_iff.symm

@[simp]
theorem isClean_empty (w : List A) : IsClean (∅ : Finset (List A)) w := by
  simp [IsClean]

theorem isClean_nil_iff {M : Finset (List A)} : IsClean M ([] : List A) ↔ [] ∉ M := by
  simp only [IsClean, List.infix_nil]
  constructor
  · intro h hmem
    exact h [] hmem rfl
  · intro h m hm hm0
    exact h (hm0 ▸ hm)

theorem IsClean.of_isInfix {M : Finset (List A)} {u w : List A}
    (hw : IsClean M w) (huw : u <:+: w) : IsClean M u :=
  fun m hm hmu ↦ hw m hm (hmu.trans huw)

theorem IsClean.of_isPrefix {M : Finset (List A)} {u w : List A}
    (hw : IsClean M w) (huw : u <+: w) : IsClean M u :=
  hw.of_isInfix huw.isInfix

theorem IsClean.of_isSuffix {M : Finset (List A)} {u w : List A}
    (hw : IsClean M w) (huw : u <:+ w) : IsClean M u :=
  hw.of_isInfix huw.isInfix

theorem IsClean.tail {M : Finset (List A)} {w : List A} (hw : IsClean M w) :
    IsClean M w.tail :=
  hw.of_isSuffix (List.tail_suffix w)

theorem IsClean.dropLast {M : Finset (List A)} {w : List A} (hw : IsClean M w) :
    IsClean M w.dropLast :=
  hw.of_isPrefix (List.dropLast_prefix w)

theorem IsClean.take {M : Finset (List A)} {w : List A} (hw : IsClean M w) (n : ℕ) :
    IsClean M (w.take n) :=
  hw.of_isPrefix (List.take_prefix n w)

theorem IsClean.drop {M : Finset (List A)} {w : List A} (hw : IsClean M w) (n : ℕ) :
    IsClean M (w.drop n) :=
  hw.of_isSuffix (List.drop_suffix n w)

theorem not_isClean_of_nil_mem {M : Finset (List A)} (h : [] ∈ M) (w : List A) :
    ¬ IsClean M w :=
  fun hc ↦ hc [] h List.nil_infix

end CleanWords

/-! ### Hamming-distance-1 neighbors and clean neighbor counts -/

section Neighbors

variable {A : Type*} [DecidableEq A]

/-- Two words `u, v : List A` are *neighbors* if they have the same length and their Hamming
distance is `1`. -/
def IsNeighbor (u v : List A) : Prop :=
  ∃ h : u.length = v.length,
    hammingDist (fun i : Fin u.length ↦ u[i]) (fun i : Fin u.length ↦ v[i.cast h]) = 1

theorem isNeighbor_def {u v : List A} :
    IsNeighbor u v ↔
      ∃ h : u.length = v.length,
        hammingDist (fun i : Fin u.length ↦ u[i]) (fun i : Fin u.length ↦ v[i.cast h]) = 1 := by
  rfl

/-- Decidability of `IsNeighbor`. -/
instance instDecidableRelIsNeighbor : DecidableRel (IsNeighbor (A := A)) :=
  fun u v ↦
    decidable_of_iff
      (∃ h : u.length = v.length,
        hammingDist (fun i : Fin u.length ↦ u[i]) (fun i : Fin u.length ↦ v[i.cast h]) = 1)
      isNeighbor_def.symm

theorem IsNeighbor.length_eq {u v : List A} (h : IsNeighbor u v) : u.length = v.length :=
  h.1

/-- `u` and `v` are neighbors iff they have the same length and differ at a unique position. -/
theorem isNeighbor_iff_exists_unique {u v : List A} :
    IsNeighbor u v ↔
      ∃ (h : u.length = v.length) (r : Fin u.length),
        u[r] ≠ v[r.cast h] ∧ ∀ i : Fin u.length, i ≠ r → u[i] = v[i.cast h] := by
  constructor
  · rintro ⟨hlen, hdist⟩
    rw [hammingDist, Finset.card_eq_one] at hdist
    obtain ⟨r, hr⟩ := hdist
    refine ⟨hlen, r, ?_, ?_⟩
    · have hmem : r ∈ Finset.univ.filter (fun i : Fin u.length ↦ u[i] ≠ v[i.cast hlen]) := by
        rw [hr]; exact Finset.mem_singleton_self r
      exact (Finset.mem_filter.mp hmem).2
    · intro i hi
      by_contra hne
      have hmem : i ∈ Finset.univ.filter (fun j : Fin u.length ↦ u[j] ≠ v[j.cast hlen]) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hr, Finset.mem_singleton] at hmem
      exact hi hmem
  · rintro ⟨hlen, r, hrne, hreq⟩
    refine ⟨hlen, ?_⟩
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨r, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne
      by_contra hir
      exact hne (hreq i hir)
    · rintro rfl
      exact hrne

/-- `v` is a neighbor of `u` iff `v` is obtained by replacing a single letter `u[i]` with a
distinct letter `b ≠ u[i]`. -/
theorem isNeighbor_iff_set {u v : List A} :
    IsNeighbor u v ↔ ∃ (i : Fin u.length) (b : A), b ≠ u[i] ∧ v = u.set i b := by
  rw [isNeighbor_iff_exists_unique]
  constructor
  · rintro ⟨hlen, r, hrne, hreq⟩
    refine ⟨r, v[r.cast hlen], hrne.symm, ?_⟩
    refine List.ext_getElem (by rw [List.length_set, hlen]) (fun j hj₁ hj₂ ↦ ?_)
    have hj : j < u.length := by simpa [List.length_set] using hj₂
    rw [List.getElem_set]
    by_cases hjr : r.1 = j
    · subst hjr
      simp
    · simp only [hjr, ↓reduceIte]
      have hne : (⟨j, hj⟩ : Fin u.length) ≠ r := fun h ↦ hjr (congrArg Fin.val h).symm
      exact (hreq ⟨j, hj⟩ hne).symm
  · rintro ⟨r, b, hb, rfl⟩
    refine ⟨(List.length_set).symm, r, ?_, ?_⟩
    · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_set_self]
      exact hb.symm
    · intro i hi
      have hne : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]

theorem IsNeighbor.symm {u v : List A} (h : IsNeighbor u v) : IsNeighbor v u := by
  rw [isNeighbor_iff_exists_unique] at h ⊢
  obtain ⟨hlen, r, hrne, hreq⟩ := h
  refine ⟨hlen.symm, r.cast hlen, ?_, ?_⟩
  · simpa using hrne.symm
  · intro i hi
    have hne : i.cast hlen.symm ≠ r := fun h' ↦ hi (by simpa using congrArg (Fin.cast hlen) h')
    simpa using (hreq (i.cast hlen.symm) hne).symm

theorem isNeighbor_irrefl (u : List A) : ¬ IsNeighbor u u := by
  rw [isNeighbor_iff_exists_unique]
  rintro ⟨_, r, hrne, _⟩
  exact hrne rfl

end Neighbors

/-- The finite set of all words of length `n` over a finite alphabet `A`. -/
def wordsOfLength (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) : Finset (List A) :=
  Finset.univ.image (fun f : Fin n → A ↦ List.ofFn f)

section FiniteWords

variable {A : Type*} [DecidableEq A]

@[simp]
theorem mem_wordsOfLength [Fintype A] {n : ℕ} {w : List A} :
    w ∈ wordsOfLength A n ↔ w.length = n := by
  simp only [wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨fun i ↦ w[i], List.ofFn_getElem⟩

theorem card_wordsOfLength [Fintype A] (n : ℕ) :
    (wordsOfLength A n).card = Fintype.card A ^ n := by
  rw [wordsOfLength, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-- The finite set of all clean words of length `n` with respect to `M`. -/
def cleanWordsOfLength [Fintype A] (M : Finset (List A)) (n : ℕ) : Finset (List A) :=
  (wordsOfLength A n).filter (IsClean M)

@[simp]
theorem mem_cleanWordsOfLength [Fintype A] {M : Finset (List A)} {n : ℕ} {w : List A} :
    w ∈ cleanWordsOfLength M n ↔ w.length = n ∧ IsClean M w := by
  simp [cleanWordsOfLength]

/-- The finite set of all clean words of length `n` starting with prefix `v`. -/
def cleanWordsWithPrefix [Fintype A] (M : Finset (List A)) (v : List A) (n : ℕ) :
    Finset (List A) :=
  (cleanWordsOfLength M n).filter (fun w ↦ v <+: w)

@[simp]
theorem mem_cleanWordsWithPrefix [Fintype A] {M : Finset (List A)} {v : List A} {n : ℕ}
    {w : List A} :
    w ∈ cleanWordsWithPrefix M v n ↔ w.length = n ∧ IsClean M w ∧ v <+: w := by
  simp [cleanWordsWithPrefix, and_assoc]

/-- The finite set of all Hamming-distance-1 neighbors of `u`. -/
def neighbors [Fintype A] (u : List A) : Finset (List A) :=
  (wordsOfLength A u.length).filter (IsNeighbor u)

@[simp]
theorem mem_neighbors [Fintype A] {u v : List A} :
    v ∈ neighbors u ↔ IsNeighbor u v := by
  simp only [neighbors, Finset.mem_filter, mem_wordsOfLength, and_iff_right_iff_imp]
  exact fun h ↦ h.length_eq.symm

omit [DecidableEq A] in
private theorem set_injOn_ne (u : List A) :
    Set.InjOn (fun p : Fin u.length × A ↦ u.set p.1 p.2)
      {p : Fin u.length × A | p.2 ≠ u[p.1]} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hidx : p₁.1 = p₂.1 := by
    by_contra hne
    have hget := congrArg (fun l : List A ↦ l[p₁.1.1]?) heq
    have hne' : (p₂.1 : ℕ) ≠ (p₁.1 : ℕ) := fun h ↦ hne (Fin.ext h.symm)
    simp only [List.getElem?_set_self p₁.1.2, List.getElem?_set_ne hne',
      List.getElem?_eq_getElem p₁.1.2, Option.some.injEq] at hget
    exact hp₁ hget
  have hval : p₁.2 = p₂.2 := by
    dsimp only at heq
    have hget := congrArg (fun l : List A ↦ l[p₂.1.1]?) heq
    rw [hidx] at hget
    simpa [List.getElem?_set_self p₂.1.2] using hget
  exact Prod.ext hidx hval

private theorem card_filter_prod_sigma {ι β : Type*} [Fintype ι] [Fintype β]
    (P : ι → β → Prop) [∀ i b, Decidable (P i b)] :
    (Finset.univ.filter (fun p : ι × β ↦ P p.1 p.2)).card =
      ∑ i : ι, (Finset.univ.filter (fun b : β ↦ P i b)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq] at h
    exact Prod.ext h.1 (eq_of_heq h.2)
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
    exact ⟨(s.1, s.2), by simp [hs], rfl⟩

/-- Every word of length `n` over a finite alphabet `A` has exactly `n * (|A| - 1)` neighbors. -/
theorem card_neighbors [Fintype A] (u : List A) :
    (neighbors u).card = u.length * (Fintype.card A - 1) := by
  let S : Finset (Fin u.length × A) :=
    Finset.univ.filter (fun p : Fin u.length × A ↦ p.2 ≠ u[p.1])
  have hbij : Finset.image (fun p : Fin u.length × A ↦ u.set p.1 p.2) S = neighbors u := by
    ext v
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighbors,
      isNeighbor_iff_set, Prod.exists]
    exact ⟨fun ⟨i, b, hb, h⟩ ↦ ⟨i, b, hb, h.symm⟩, fun ⟨i, b, hb, h⟩ ↦ ⟨i, b, hb, h.symm⟩⟩
  have hinj : Set.InjOn (fun p : Fin u.length × A ↦ u.set p.1 p.2) S := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact set_injOn_ne u (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
  rw [← hbij, Finset.card_image_of_injOn hinj]
  have hS : S.card = ∑ i : Fin u.length, (Finset.univ.filter (fun b : A ↦ b ≠ u[i])).card := by
    convert card_filter_prod_sigma (fun (i : Fin u.length) (b : A) ↦ b ≠ u[i])
  rw [hS]
  have hcard : ∀ i : Fin u.length,
      (Finset.univ.filter (fun b : A ↦ b ≠ u[i])).card = Fintype.card A - 1 := by
    intro i
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp_rw [hcard]
  simp

/-- The finite set of clean neighbors of `u` with respect to `M`. -/
def cleanNeighbors [Fintype A] (M : Finset (List A)) (u : List A) : Finset (List A) :=
  (neighbors u).filter (IsClean M)

@[simp]
theorem mem_cleanNeighbors [Fintype A] {M : Finset (List A)} {u v : List A} :
    v ∈ cleanNeighbors M u ↔ IsNeighbor u v ∧ IsClean M v := by
  simp [cleanNeighbors]

/-- The number of clean Hamming-distance-1 neighbors `NCN(u)` of a word `u`. -/
def cleanNeighborCount [Fintype A] (M : Finset (List A)) (u : List A) : ℕ :=
  (cleanNeighbors M u).card

theorem cleanNeighborCount_def [Fintype A] (M : Finset (List A)) (u : List A) :
    cleanNeighborCount M u = (cleanNeighbors M u).card := by
  rfl

/-- Exact position-by-position decomposition of `cleanNeighborCount M u`. -/
theorem cleanNeighborCount_eq_sum [Fintype A] (M : Finset (List A)) (u : List A) :
    cleanNeighborCount M u =
      ∑ i : Fin u.length,
        (Finset.univ.filter (fun b : A ↦ b ≠ u[i] ∧ IsClean M (u.set i b))).card := by
  let S : Finset (Fin u.length × A) :=
    Finset.univ.filter (fun p : Fin u.length × A ↦ p.2 ≠ u[p.1] ∧ IsClean M (u.set p.1 p.2))
  have hbij : Finset.image (fun p : Fin u.length × A ↦ u.set p.1 p.2) S = cleanNeighbors M u := by
    ext v
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cleanNeighbors, isNeighbor_iff_set, Prod.exists]
    constructor
    · rintro ⟨i, b, ⟨hb, hcl⟩, rfl⟩
      exact ⟨⟨i, b, hb, rfl⟩, hcl⟩
    · rintro ⟨⟨i, b, hb, rfl⟩, hcl⟩
      exact ⟨i, b, ⟨hb, hcl⟩, rfl⟩
  have hinj : Set.InjOn (fun p : Fin u.length × A ↦ u.set p.1 p.2) S := by
    intro p₁ hp₁ p₂ hp₂ heq
    exact set_injOn_ne u (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1 heq
  rw [cleanNeighborCount, ← hbij, Finset.card_image_of_injOn hinj]
  convert card_filter_prod_sigma (fun (i : Fin u.length) (b : A) ↦ b ≠ u[i] ∧ IsClean M (u.set i b))

@[simp]
theorem cleanNeighborCount_nil [Fintype A] (M : Finset (List A)) :
    cleanNeighborCount M ([] : List A) = 0 := by
  simp [cleanNeighborCount_eq_sum]

end FiniteWords

/-! ### Counts, monomial weights, and formal power series -/

section GeneratingFunctions

variable {A R : Type*}

/-- The number `f_{n, k}` of clean words of length `n` having exactly `k` clean neighbors. -/
def cleanCount [Fintype A] [DecidableEq A] (M : Finset (List A)) (n k : ℕ) : ℕ :=
  ((cleanWordsOfLength M n).filter (fun w ↦ cleanNeighborCount M w = k)).card

/-- The number of clean words of length `n` starting with `v` having exactly `k` clean
neighbors. -/
def cleanPrefixCount [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A) (n k : ℕ) :
    ℕ :=
  ((cleanWordsWithPrefix M v n).filter (fun w ↦ cleanNeighborCount M w = k)).card

/-- The bivariate monomial weight `x^|w| y^{NCN(w)}` of a word `w` in `MvPolynomial (Fin 2) ℤ`,
where indeterminate `0` represents `x` (word length) and indeterminate `1` represents `y`
(number of clean neighbors). -/
noncomputable def cleanWordWeight [Fintype A] [DecidableEq A] (M : Finset (List A)) (w : List A) :
    MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ w.length * MvPolynomial.X 1 ^ cleanNeighborCount M w

theorem cleanWordWeight_def [Fintype A] [DecidableEq A] (M : Finset (List A)) (w : List A) :
    cleanWordWeight M w =
      MvPolynomial.X 0 ^ w.length * MvPolynomial.X 1 ^ cleanNeighborCount M w := by
  rfl

/-- The sum of bivariate weights `Weight(w)` over all clean words of length `n`. -/
noncomputable def cleanWordsWeightSum [Fintype A] [DecidableEq A] (M : Finset (List A)) (n : ℕ) :
    MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ cleanWordsOfLength M n, cleanWordWeight M w

/-- The product of letter weights `∏_{j} wt(w_j)` along a word `w`. -/
def wordLetterWeight [CommRing R] (wt : A → R) (w : List A) : R :=
  (w.map wt).prod

@[simp]
theorem wordLetterWeight_nil [CommRing R] (wt : A → R) :
    wordLetterWeight wt ([] : List A) = 1 := by
  rfl

@[simp]
theorem wordLetterWeight_cons [CommRing R] (wt : A → R) (a : A) (w : List A) :
    wordLetterWeight wt (a :: w) = wt a * wordLetterWeight wt w := by
  rfl

@[simp]
theorem wordLetterWeight_append [CommRing R] (wt : A → R) (u v : List A) :
    wordLetterWeight wt (u ++ v) = wordLetterWeight wt u * wordLetterWeight wt v := by
  simp [wordLetterWeight]

@[simp]
theorem wordLetterWeight_ones [CommRing R] (w : List A) :
    wordLetterWeight (fun _ : A ↦ (1 : R)) w = 1 := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Unified formal power series `∑_{w ∈ C(A,M)} wt(w) t^{|w|} y^{NCN(w)}` in
`PowerSeries (Polynomial R)`, where `PowerSeries.X` tracks word length and `Polynomial.X` tracks
the number of clean neighbors. -/
noncomputable def weightedCleanWordPS [Fintype A] [DecidableEq A] [CommRing R]
    (M : Finset (List A)) (wt : A → R) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦
    ∑ w ∈ cleanWordsOfLength M n,
      Polynomial.C (wordLetterWeight wt w) * (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w

/-- Prefix-restricted unified formal power series `∑_{w ∈ C(A,M)_v} wt(w) t^{|w|} y^{NCN(w)}` in
`PowerSeries (Polynomial R)`. -/
noncomputable def weightedCleanWordPrefixPS [Fintype A] [DecidableEq A] [CommRing R]
    (M : Finset (List A)) (wt : A → R) (v : List A) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦
    ∑ w ∈ cleanWordsWithPrefix M v n,
      Polynomial.C (wordLetterWeight wt w) * (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w

@[simp]
theorem coeff_weightedCleanWordPS [Fintype A] [DecidableEq A] [CommRing R]
    (M : Finset (List A)) (wt : A → R) (n : ℕ) :
    PowerSeries.coeff n (weightedCleanWordPS M wt) =
      ∑ w ∈ cleanWordsOfLength M n,
        Polynomial.C (wordLetterWeight wt w) *
          (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w := by
  simp [weightedCleanWordPS]

@[simp]
theorem coeff_weightedCleanWordPrefixPS [Fintype A] [DecidableEq A] [CommRing R]
    (M : Finset (List A)) (wt : A → R) (v : List A) (n : ℕ) :
    PowerSeries.coeff n (weightedCleanWordPrefixPS M wt v) =
      ∑ w ∈ cleanWordsWithPrefix M v n,
        Polynomial.C (wordLetterWeight wt w) *
          (Polynomial.X : Polynomial R) ^ cleanNeighborCount M w := by
  simp [weightedCleanWordPrefixPS]

/-- The bivariate generating function `f(x, y) = ∑_{n,k ≥ 0} f_{n,k} x^n y^k` in
`MvPowerSeries (Fin 2) ℤ`, with variable `0` for word length `x` and variable `1` for the number
of clean neighbors `y`. -/
def cleanWordGF [Fintype A] [DecidableEq A] (M : Finset (List A)) : MvPowerSeries (Fin 2) ℤ :=
  fun e ↦ (cleanCount M (e 0) (e 1) : ℤ)

/-- The prefix-restricted bivariate generating function `∑_{w ∈ C(A,M)_v} x^{|w|} y^{NCN(w)}` in
`MvPowerSeries (Fin 2) ℤ`. -/
def cleanWordPrefixGF [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A) :
    MvPowerSeries (Fin 2) ℤ :=
  fun e ↦ (cleanPrefixCount M v (e 0) (e 1) : ℤ)

@[simp]
theorem coeff_cleanWordGF [Fintype A] [DecidableEq A] (M : Finset (List A)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (cleanWordGF M) = (cleanCount M (e 0) (e 1) : ℤ) := by
  rfl

@[simp]
theorem coeff_cleanWordPrefixGF [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (cleanWordPrefixGF M v) = (cleanPrefixCount M v (e 0) (e 1) : ℤ) := by
  rfl

/-- Agreement between the bi-sequence definition of `cleanWordGF` and the monomial weight sum
`∑_{w ∈ C(A,M)^{(n)}} Weight(w)`. -/
theorem coeff_cleanWordGF_eq_coeff_weightSum [Fintype A] [DecidableEq A] (M : Finset (List A))
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (cleanWordGF M) =
      (cleanWordsWeightSum M (e 0)).coeff e := by
  rw [coeff_cleanWordGF, cleanWordsWeightSum, MvPolynomial.coeff_sum]
  simp only [cleanWordWeight, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul, MvPolynomial.coeff_monomial]
  have hiff : ∀ w ∈ cleanWordsOfLength M (e 0),
      (Finsupp.single (0 : Fin 2) w.length + Finsupp.single (1 : Fin 2) (cleanNeighborCount M w) =
        e) ↔ cleanNeighborCount M w = e 1 := by
    intro w hw
    have hlen : w.length = e 0 := (mem_cleanWordsOfLength.mp hw).1
    constructor
    · intro h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simpa using h1
    · intro h1
      ext i
      fin_cases i
      · simp [hlen]
      · simp [h1]
  rw [cleanCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w hw ↦ ?_)
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd ((hiff w hw).mpr h₁) h₂
  · exact absurd ((hiff w hw).mp h₂) h₁
  · rfl

/-- The multi-index `(w.length, cleanNeighborCount M w, letter multiplicities)` in
`(Fin 2 ⊕ A) →₀ ℕ` attached to a word `w`. -/
noncomputable def letterExponent [Fintype A] [DecidableEq A] (M : Finset (List A)) (w : List A) :
    (Fin 2 ⊕ A) →₀ ℕ :=
  Finsupp.single (Sum.inl 0) w.length +
    Finsupp.single (Sum.inl 1) (cleanNeighborCount M w) +
    (w.map (fun a ↦ Finsupp.single (Sum.inr a) 1)).sum

theorem letterExponent_apply_inl_zero [Fintype A] [DecidableEq A] (M : Finset (List A))
    (w : List A) :
    letterExponent M w (Sum.inl 0) = w.length := by
  have hsum : (w.map (fun a ↦ Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1)).sum (Sum.inl 0) = 0 := by
    induction w with
    | nil => simp
    | cons a ws ih => simp [ih]
  simp [letterExponent, hsum]

theorem letterExponent_apply_inl_one [Fintype A] [DecidableEq A] (M : Finset (List A))
    (w : List A) :
    letterExponent M w (Sum.inl 1) = cleanNeighborCount M w := by
  have hsum : (w.map (fun a ↦ Finsupp.single (Sum.inr a : Fin 2 ⊕ A) 1)).sum (Sum.inl 1) = 0 := by
    induction w with
    | nil => simp
    | cons a ws ih => simp [ih]
  simp [letterExponent, hsum]

theorem letterExponent_apply_inr [Fintype A] [DecidableEq A] (M : Finset (List A))
    (w : List A) (a : A) :
    letterExponent M w (Sum.inr a) = w.count a := by
  have hsum : (w.map (fun b ↦ Finsupp.single (Sum.inr b : Fin 2 ⊕ A) 1)).sum (Sum.inr a) =
      w.count a := by
    induction w with
    | nil => simp
    | cons b ws ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, ih,
        List.count_cons, Finsupp.single_apply, Sum.inr.injEq, beq_iff_eq]
      by_cases hba : b = a <;> simp [hba, add_comm]
  simp [letterExponent, hsum]

/-- The letter-weighted multivariate generating function in `MvPowerSeries (Fin 2 ⊕ A) ℤ`,
tracking word length (`Sum.inl 0`), number of clean neighbors (`Sum.inl 1`), and individual letter
counts (`Sum.inr a`). -/
noncomputable def letterWeightedGF [Fintype A] [DecidableEq A] (M : Finset (List A)) :
    MvPowerSeries (Fin 2 ⊕ A) ℤ :=
  fun e ↦
    (((cleanWordsOfLength M (e (Sum.inl 0))).filter (fun w ↦ letterExponent M w = e)).card : ℤ)

/-- The prefix-restricted letter-weighted multivariate generating function in
`MvPowerSeries (Fin 2 ⊕ A) ℤ`. -/
noncomputable def letterWeightedPrefixGF [Fintype A] [DecidableEq A] (M : Finset (List A))
    (v : List A) : MvPowerSeries (Fin 2 ⊕ A) ℤ :=
  fun e ↦
    (((cleanWordsWithPrefix M v (e (Sum.inl 0))).filter (fun w ↦ letterExponent M w = e)).card : ℤ)

@[simp]
theorem coeff_letterWeightedGF [Fintype A] [DecidableEq A] (M : Finset (List A))
    (e : (Fin 2 ⊕ A) →₀ ℕ) :
    MvPowerSeries.coeff e (letterWeightedGF M) =
      (((cleanWordsOfLength M (e (Sum.inl 0))).filter (fun w ↦ letterExponent M w = e)).card : ℤ) :=
  by rfl

@[simp]
theorem coeff_letterWeightedPrefixGF [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A)
    (e : (Fin 2 ⊕ A) →₀ ℕ) :
    MvPowerSeries.coeff e (letterWeightedPrefixGF M v) =
      (((cleanWordsWithPrefix M v (e (Sum.inl 0))).filter
        (fun w ↦ letterExponent M w = e)).card : ℤ) := by
  rfl

/-! ### Canonical ring-homomorphism bridges to `MvPowerSeries` -/

private theorem coeff_poly_finset_sum {ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-- Canonical injective ring homomorphism `PowerSeries (Polynomial R) →+* MvPowerSeries (Fin 2) R`
identifying the power-series variable with `0` (`x`) and the polynomial variable with `1` (`y`). -/
noncomputable def bivariateToMv (R : Type*) [CommRing R] :
    PowerSeries (Polynomial R) →+* MvPowerSeries (Fin 2) R where
  toFun f := fun e ↦ (PowerSeries.coeff (e 0) f).coeff (e 1)
  map_one' := by
    ext e
    change (PowerSeries.coeff (e 0) (1 : PowerSeries (Polynomial R))).coeff (e 1) =
      MvPowerSeries.coeff e (1 : MvPowerSeries (Fin 2) R)
    rw [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have hiff : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa
    by_cases h0 : e 0 = 0
    · by_cases h1 : e 1 = 0
      · have he : e = 0 := hiff.mpr ⟨h0, h1⟩
        simp [he]
      · have he : e ≠ 0 := fun h ↦ h1 (hiff.mp h).2
        simp [h0, he, Polynomial.coeff_one, h1]
    · have he : e ≠ 0 := fun h ↦ h0 (hiff.mp h).1
      simp [h0, he]
  map_mul' f g := by
    ext e
    let F : MvPowerSeries (Fin 2) R := fun d ↦ (PowerSeries.coeff (d 0) f).coeff (d 1)
    let G : MvPowerSeries (Fin 2) R := fun d ↦ (PowerSeries.coeff (d 0) g).coeff (d 1)
    change (PowerSeries.coeff (e 0) (f * g)).coeff (e 1) = MvPowerSeries.coeff e (F * G)
    rw [PowerSeries.coeff_mul, coeff_poly_finset_sum]
    simp_rw [Polynomial.coeff_mul]
    rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
        (Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single 1 p.2.1,
         Finsupp.single (0 : Fin 2) p.1.2 + Finsupp.single 1 p.2.2))
      (fun q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ ((q.1 0, q.2 0), (q.1 1, q.2 1)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal]
      ext i
      fin_cases i <;> simp [hp.1, hp.2]
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      simp only [Finset.mem_product, Finset.mem_antidiagonal]
      exact ⟨by simpa using congrArg (fun h : Fin 2 →₀ ℕ ↦ h 0) hq,
        by simpa using congrArg (fun h : Fin 2 →₀ ℕ ↦ h 1) hq⟩
    · intro p _
      simp
    · intro q _
      refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp)
    · intro p _
      let d₁ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single 1 p.2.1
      let d₂ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) p.1.2 + Finsupp.single 1 p.2.2
      change ((PowerSeries.coeff p.1.1 f).coeff p.2.1) *
          ((PowerSeries.coeff p.1.2 g).coeff p.2.2) =
        ((PowerSeries.coeff (d₁ 0) f).coeff (d₁ 1)) *
        ((PowerSeries.coeff (d₂ 0) g).coeff (d₂ 1))
      simp [d₁, d₂]
  map_zero' := by
    ext e
    change (PowerSeries.coeff (e 0) (0 : PowerSeries (Polynomial R))).coeff (e 1) = 0
    simp
  map_add' f g := by
    ext e
    change (PowerSeries.coeff (e 0) (f + g)).coeff (e 1) =
      (PowerSeries.coeff (e 0) f).coeff (e 1) + (PowerSeries.coeff (e 0) g).coeff (e 1)
    simp

@[simp]
theorem coeff_bivariateToMv [CommRing R] (f : PowerSeries (Polynomial R)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateToMv R f) = (PowerSeries.coeff (e 0) f).coeff (e 1) := by
  rfl

theorem bivariateToMv_injective (R : Type*) [CommRing R] :
    Function.Injective (bivariateToMv R) := by
  intro f g hfg
  ext n k
  have h := congrArg
    (fun F : MvPowerSeries (Fin 2) R ↦
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k) F) hfg
  simpa using h

@[simp]
theorem bivariateToMv_X (R : Type*) [CommRing R] :
    bivariateToMv R (PowerSeries.X : PowerSeries (Polynomial R)) = MvPowerSeries.X 0 := by
  ext e
  rw [coeff_bivariateToMv, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  have hiff : e = Finsupp.single (0 : Fin 2) 1 ↔ e 0 = 1 ∧ e 1 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa
  by_cases h0 : e 0 = 1
  · by_cases h1 : e 1 = 0
    · have he : e = Finsupp.single (0 : Fin 2) 1 := hiff.mpr ⟨h0, h1⟩
      simp [he]
    · have he : e ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ h1 (hiff.mp h).2
      simp [h0, he, Polynomial.coeff_one, h1]
  · have he : e ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

@[simp]
theorem bivariateToMv_C_X (R : Type*) [CommRing R] :
    bivariateToMv R (PowerSeries.C (Polynomial.X : Polynomial R)) = MvPowerSeries.X 1 := by
  ext e
  rw [coeff_bivariateToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_X]
  have hiff : e = Finsupp.single (1 : Fin 2) 1 ↔ e 0 = 0 ∧ e 1 = 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 1
    · have he : e = Finsupp.single (1 : Fin 2) 1 := hiff.mpr ⟨h0, h1⟩
      simp [he]
    · have he : e ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ h1 (hiff.mp h).2
      simp [h0, he, Polynomial.coeff_X, Ne.symm h1]
  · have he : e ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

@[simp]
theorem bivariateToMv_C_C (R : Type*) [CommRing R] (r : R) :
    bivariateToMv R (PowerSeries.C (Polynomial.C r)) = MvPowerSeries.C r := by
  ext e
  rw [coeff_bivariateToMv, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  have hiff : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa
  by_cases h0 : e 0 = 0
  · by_cases h1 : e 1 = 0
    · have he : e = 0 := hiff.mpr ⟨h0, h1⟩
      simp [he]
    · have he : e ≠ 0 := fun h ↦ h1 (hiff.mp h).2
      simp [h0, he, Polynomial.coeff_C, h1]
  · have he : e ≠ 0 := fun h ↦ h0 (hiff.mp h).1
    simp [h0, he]

/-- `bivariateToMv` maps the unit-weighted power series to `cleanWordGF`. -/
theorem bivariateToMv_weightedCleanWordPS [Fintype A] [DecidableEq A] (M : Finset (List A)) :
    bivariateToMv ℤ (weightedCleanWordPS M (fun _ ↦ (1 : ℤ))) = cleanWordGF M := by
  ext e
  rw [coeff_bivariateToMv, coeff_weightedCleanWordPS, coeff_cleanWordGF,
    coeff_poly_finset_sum, cleanCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  simp [Polynomial.coeff_X_pow, eq_comm]

/-- `bivariateToMv` maps the prefix-restricted unit-weighted power series to
`cleanWordPrefixGF`. -/
theorem bivariateToMv_weightedCleanWordPrefixPS [Fintype A] [DecidableEq A]
    (M : Finset (List A)) (v : List A) :
    bivariateToMv ℤ (weightedCleanWordPrefixPS M (fun _ ↦ (1 : ℤ)) v) =
      cleanWordPrefixGF M v := by
  ext e
  rw [coeff_bivariateToMv, coeff_weightedCleanWordPrefixPS, coeff_cleanWordPrefixGF,
    coeff_poly_finset_sum, cleanPrefixCount, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  simp [Polynomial.coeff_X_pow, eq_comm]

private theorem mapDomain_inr_apply {A : Type*} (x : A →₀ ℕ) (a : A) :
    x.mapDomain (Sum.inr : A → Fin 2 ⊕ A) (Sum.inr a) = x a :=
  Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) Sum.inr_injective.injOn (Set.mem_univ a)

/-- Canonical injective ring homomorphism
`PowerSeries (Polynomial (MvPolynomial A R)) →+* MvPowerSeries (Fin 2 ⊕ A) R` identifying the
power-series variable with `Sum.inl 0` (`t`), the polynomial variable with `Sum.inl 1` (`y`), and
the inner multivariate variables with `Sum.inr a` (`x_a`). -/
noncomputable def trivariateToMv (A R : Type*) [CommRing R] :
    PowerSeries (Polynomial (MvPolynomial A R)) →+* MvPowerSeries (Fin 2 ⊕ A) R where
  toFun f := fun e ↦
    ((PowerSeries.coeff (e (Sum.inl 0)) f).coeff (e (Sum.inl 1))).coeff
      (e.comapDomain Sum.inr Sum.inr_injective.injOn)
  map_one' := by
    classical
    ext e
    change ((PowerSeries.coeff (e (Sum.inl 0))
        (1 : PowerSeries (Polynomial (MvPolynomial A R)))).coeff (e (Sum.inl 1))).coeff
      (e.comapDomain Sum.inr Sum.inr_injective.injOn) =
      MvPowerSeries.coeff e (1 : MvPowerSeries (Fin 2 ⊕ A) R)
    rw [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have hiff : e = 0 ↔
        e (Sum.inl 0) = 0 ∧ e (Sum.inl 1) = 0 ∧
          e.comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨h0, h1, hr⟩
        ext s
        rcases s with i | a
        · fin_cases i <;> simpa
        · have := congrArg (fun d : A →₀ ℕ ↦ d a) hr
          simpa using this
    by_cases h0 : e (Sum.inl 0) = 0
    · by_cases h1 : e (Sum.inl 1) = 0
      · by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn = 0
        · have he : e = 0 := hiff.mpr ⟨h0, h1, hr⟩
          simp [he]
        · have he : e ≠ 0 := fun h ↦ hr (hiff.mp h).2.2
          simp [h0, h1, he, MvPolynomial.coeff_one, Ne.symm hr]
      · have he : e ≠ 0 := fun h ↦ h1 (hiff.mp h).2.1
        simp [h0, he, Polynomial.coeff_one, h1]
    · have he : e ≠ 0 := fun h ↦ h0 (hiff.mp h).1
      simp [h0, he]
  map_mul' f g := by
    classical
    ext e
    let F : MvPowerSeries (Fin 2 ⊕ A) R := fun d ↦
      ((PowerSeries.coeff (d (Sum.inl 0)) f).coeff (d (Sum.inl 1))).coeff
        (d.comapDomain Sum.inr Sum.inr_injective.injOn)
    let G : MvPowerSeries (Fin 2 ⊕ A) R := fun d ↦
      ((PowerSeries.coeff (d (Sum.inl 0)) g).coeff (d (Sum.inl 1))).coeff
        (d.comapDomain Sum.inr Sum.inr_injective.injOn)
    change ((PowerSeries.coeff (e (Sum.inl 0)) (f * g)).coeff (e (Sum.inl 1))).coeff
        (e.comapDomain Sum.inr Sum.inr_injective.injOn) =
      MvPowerSeries.coeff e (F * G)
    rw [PowerSeries.coeff_mul, coeff_poly_finset_sum]
    simp_rw [Polynomial.coeff_mul]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
    rw [MvPowerSeries.coeff_mul, ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((A →₀ ℕ) × (A →₀ ℕ)) ↦
        (Finsupp.single (Sum.inl 0) p.1.1.1 + Finsupp.single (Sum.inl 1) p.1.2.1 +
            p.2.1.mapDomain Sum.inr,
         Finsupp.single (Sum.inl 0) p.1.1.2 + Finsupp.single (Sum.inl 1) p.1.2.2 +
            p.2.2.mapDomain Sum.inr))
      (fun q : ((Fin 2 ⊕ A) →₀ ℕ) × ((Fin 2 ⊕ A) →₀ ℕ) ↦
        (((q.1 (Sum.inl 0), q.2 (Sum.inl 0)), (q.1 (Sum.inl 1), q.2 (Sum.inl 1))),
         (q.1.comapDomain Sum.inr Sum.inr_injective.injOn,
          q.2.comapDomain Sum.inr Sum.inr_injective.injOn)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal]
      ext s
      rcases s with i | a
      · fin_cases i
        · simp [hp.1.1, Finsupp.mapDomain_of_notMem_range]
        · simp [hp.1.2, Finsupp.mapDomain_of_notMem_range]
      · have h2 := congrArg (fun d : A →₀ ℕ ↦ d a) hp.2
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.comapDomain_apply] at h2 ⊢
        simp [mapDomain_inr_apply, h2]
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      simp only [Finset.mem_product, Finset.mem_antidiagonal]
      refine ⟨⟨by simpa using congrArg (fun d : (Fin 2 ⊕ A) →₀ ℕ ↦ d (Sum.inl 0)) hq,
        by simpa using congrArg (fun d : (Fin 2 ⊕ A) →₀ ℕ ↦ d (Sum.inl 1)) hq⟩, ?_⟩
      ext a
      have := congrArg (fun d : (Fin 2 ⊕ A) →₀ ℕ ↦ d (Sum.inr a)) hq
      simpa using this
    · intro p _
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · simp [Finsupp.mapDomain_of_notMem_range]
      · simp [Finsupp.mapDomain_of_notMem_range]
      · ext a; simp [mapDomain_inr_apply]
      · ext a; simp [mapDomain_inr_apply]
    · intro q _
      refine Prod.ext ?_ ?_
      · ext s
        rcases s with i | a
        · fin_cases i <;> simp [Finsupp.mapDomain_of_notMem_range]
        · simp [mapDomain_inr_apply]
      · ext s
        rcases s with i | a
        · fin_cases i <;> simp [Finsupp.mapDomain_of_notMem_range]
        · simp [mapDomain_inr_apply]
    · intro p _
      let d₁ : (Fin 2 ⊕ A) →₀ ℕ :=
        Finsupp.single (Sum.inl 0) p.1.1.1 + Finsupp.single (Sum.inl 1) p.1.2.1 +
          p.2.1.mapDomain Sum.inr
      let d₂ : (Fin 2 ⊕ A) →₀ ℕ :=
        Finsupp.single (Sum.inl 0) p.1.1.2 + Finsupp.single (Sum.inl 1) p.1.2.2 +
          p.2.2.mapDomain Sum.inr
      have h1 : d₁.comapDomain Sum.inr Sum.inr_injective.injOn = p.2.1 := by
        ext a; simp [d₁, mapDomain_inr_apply]
      have h2 : d₂.comapDomain Sum.inr Sum.inr_injective.injOn = p.2.2 := by
        ext a; simp [d₂, mapDomain_inr_apply]
      change ((PowerSeries.coeff p.1.1.1 f).coeff p.1.2.1).coeff p.2.1 *
          ((PowerSeries.coeff p.1.1.2 g).coeff p.1.2.2).coeff p.2.2 =
        ((PowerSeries.coeff (d₁ (Sum.inl 0)) f).coeff (d₁ (Sum.inl 1))).coeff
            (d₁.comapDomain Sum.inr Sum.inr_injective.injOn) *
        ((PowerSeries.coeff (d₂ (Sum.inl 0)) g).coeff (d₂ (Sum.inl 1))).coeff
            (d₂.comapDomain Sum.inr Sum.inr_injective.injOn)
      rw [h1, h2]
      simp [d₁, d₂, Finsupp.mapDomain_of_notMem_range]
  map_zero' := by
    ext e
    change ((PowerSeries.coeff (e (Sum.inl 0))
        (0 : PowerSeries (Polynomial (MvPolynomial A R)))).coeff (e (Sum.inl 1))).coeff
      (e.comapDomain Sum.inr Sum.inr_injective.injOn) = 0
    simp
  map_add' f g := by
    ext e
    change ((PowerSeries.coeff _ (f + g)).coeff _).coeff _ =
      ((PowerSeries.coeff _ f).coeff _).coeff _ + ((PowerSeries.coeff _ g).coeff _).coeff _
    simp

@[simp]
theorem coeff_trivariateToMv [CommRing R] (f : PowerSeries (Polynomial (MvPolynomial A R)))
    (e : (Fin 2 ⊕ A) →₀ ℕ) :
    MvPowerSeries.coeff e (trivariateToMv A R f) =
      ((PowerSeries.coeff (e (Sum.inl 0)) f).coeff (e (Sum.inl 1))).coeff
        (e.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  rfl

private theorem wordLetterWeight_X_eq_monomial (w : List A) :
    wordLetterWeight (fun a : A ↦ (MvPolynomial.X a : MvPolynomial A ℤ)) w =
      MvPolynomial.monomial ((w.map (fun a ↦ Finsupp.single a 1)).sum) (1 : ℤ) := by
  induction w with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons a ws ih =>
    rw [wordLetterWeight_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    simp

private theorem letterSum_apply [DecidableEq A] (w : List A) (a : A) :
    (w.map (fun b ↦ Finsupp.single b 1)).sum a = w.count a := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, ih,
      List.count_cons, Finsupp.single_apply, beq_iff_eq]
    by_cases hba : b = a <;> simp [hba, add_comm]

private theorem trivariate_coeff_sum [Fintype A] [DecidableEq A] (M : Finset (List A))
    (S : Finset (List A)) (e : (Fin 2 ⊕ A) →₀ ℕ)
    (hlen : ∀ w ∈ S, w.length = e (Sum.inl 0)) :
    ((∑ w ∈ S, Polynomial.C
        (wordLetterWeight (fun a : A ↦ (MvPolynomial.X a : MvPolynomial A ℤ)) w) *
        (Polynomial.X : Polynomial (MvPolynomial A ℤ)) ^ cleanNeighborCount M w).coeff
        (e (Sum.inl 1))).coeff (e.comapDomain Sum.inr Sum.inr_injective.injOn) =
      ((S.filter (fun w ↦ letterExponent M w = e)).card : ℤ) := by
  rw [coeff_poly_finset_sum, MvPolynomial.coeff_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun w hw ↦ ?_)
  have hwlen : w.length = e (Sum.inl 0) := hlen w hw
  rw [Polynomial.coeff_C_mul_X_pow]
  have hmon := wordLetterWeight_X_eq_monomial w
  have heq_iff :
      (e (Sum.inl 1) = cleanNeighborCount M w ∧
        (w.map (fun a ↦ Finsupp.single a 1)).sum =
          e.comapDomain Sum.inr Sum.inr_injective.injOn) ↔ letterExponent M w = e := by
    constructor
    · rintro ⟨h1, hr⟩
      ext s
      rcases s with i | a
      · fin_cases i
        · change letterExponent M w (Sum.inl 0) = e (Sum.inl 0)
          rw [letterExponent_apply_inl_zero, hwlen]
        · change letterExponent M w (Sum.inl 1) = e (Sum.inl 1)
          rw [letterExponent_apply_inl_one, h1]
      · rw [letterExponent_apply_inr]
        have ha := congrArg (fun d : A →₀ ℕ ↦ d a) hr
        simpa [letterSum_apply] using ha
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrArg (fun d : (Fin 2 ⊕ A) →₀ ℕ ↦ d (Sum.inl 1)) h
        simpa [letterExponent_apply_inl_one] using this.symm
      · ext a
        have ha := congrArg (fun d : (Fin 2 ⊕ A) →₀ ℕ ↦ d (Sum.inr a)) h
        simpa [letterExponent_apply_inr, letterSum_apply] using ha
  by_cases h1 : e (Sum.inl 1) = cleanNeighborCount M w
  · simp only [h1, ↓reduceIte, hmon, MvPolynomial.coeff_monomial]
    by_cases hr : (w.map (fun a ↦ Finsupp.single a 1)).sum =
        e.comapDomain Sum.inr Sum.inr_injective.injOn
    · have hl : letterExponent M w = e := heq_iff.mp ⟨h1, hr⟩
      simp [hr, hl]
    · have hl : letterExponent M w ≠ e := fun h ↦ hr (heq_iff.mpr h).2
      simp [hr, hl]
  · have hl : letterExponent M w ≠ e := fun h ↦ h1 (heq_iff.mpr h).1
    simp [h1, hl]

/-- `trivariateToMv` maps the letter-weighted power series to `letterWeightedGF`. -/
theorem trivariateToMv_weightedCleanWordPS [Fintype A] [DecidableEq A] (M : Finset (List A)) :
    trivariateToMv A ℤ
      (weightedCleanWordPS M (fun a : A ↦ (MvPolynomial.X a : MvPolynomial A ℤ))) =
      letterWeightedGF M := by
  ext e
  rw [coeff_trivariateToMv, coeff_weightedCleanWordPS, coeff_letterWeightedGF]
  exact trivariate_coeff_sum M (cleanWordsOfLength M (e (Sum.inl 0))) e
    (fun w hw ↦ (mem_cleanWordsOfLength.mp hw).1)

/-- `trivariateToMv` maps the prefix-restricted letter-weighted power series to
`letterWeightedPrefixGF`. -/
theorem trivariateToMv_weightedCleanWordPrefixPS [Fintype A] [DecidableEq A]
    (M : Finset (List A)) (v : List A) :
    trivariateToMv A ℤ
      (weightedCleanWordPrefixPS M (fun a : A ↦ (MvPolynomial.X a : MvPolynomial A ℤ)) v) =
      letterWeightedPrefixGF M v := by
  ext e
  rw [coeff_trivariateToMv, coeff_weightedCleanWordPrefixPS, coeff_letterWeightedPrefixGF]
  exact trivariate_coeff_sum M (cleanWordsWithPrefix M v (e (Sum.inl 0))) e
    (fun w hw ↦ (mem_cleanWordsWithPrefix.mp hw).1)

end GeneratingFunctions

end Papers.arxiv_2304_11253
