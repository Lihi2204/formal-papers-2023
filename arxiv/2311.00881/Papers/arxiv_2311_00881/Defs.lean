module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs
public import PaperLib.GroupTheory.Braid.ArtinMonoid.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn

/-!
# Positive and Full Singular Braid Monoids, Invariants, and Generating Series

This module defines the positive singular braid monoid $SB_n^+$
(`Papers.arxiv_2311_00881.PositiveSingularBraidMonoid`) and the Baez–Birman singular braid monoid
$SB_n$ (`Papers.arxiv_2311_00881.SingularBraidMonoid`) as `PresentedMonoid` quotients of free
monoids over finite generator types indexed by `Fin (n - 1)`, matching the indexing convention of
`TauCeti.BraidGroup n` and `TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))`.

It develops the universal properties, additive word-length and generator-count invariants,
unit-freeness, word-reversal anti-automorphism and strand-reversal involution, canonical
homomorphisms connecting $SB_n^+$ to $SB_n$, the Artin–Tits positive braid monoid $B_n^+$, and the
Artin braid group $B_n$, finite length slices with their formal power-series generating functions,
and the explicit 5-relation presentation equivalence for $SB_3^+$.

## Main declarations

- `Papers.arxiv_2311_00881.Gen`, `Papers.arxiv_2311_00881.FullGen`: finite generator alphabets
  for $SB_n^+$ and $SB_n$.
- `Papers.arxiv_2311_00881.PositiveSingularBraidRel`,
  `Papers.arxiv_2311_00881.PositiveSingularBraidMonoid`, `Papers.arxiv_2311_00881.sigma`,
  `Papers.arxiv_2311_00881.sing`, `Papers.arxiv_2311_00881.ofGen`,
  `Papers.arxiv_2311_00881.ofWord`, `Papers.arxiv_2311_00881.lift`: presentation, generators,
  and universal property of $SB_n^+$.
- `Papers.arxiv_2311_00881.SingularBraidRel`, `Papers.arxiv_2311_00881.SingularBraidMonoid`,
  `Papers.arxiv_2311_00881.fullSigma`, `Papers.arxiv_2311_00881.fullSigmaInv`,
  `Papers.arxiv_2311_00881.fullSing`, `Papers.arxiv_2311_00881.fullLift`,
  `Papers.arxiv_2311_00881.toSingularBraidMonoid`: presentation of the full Baez–Birman monoid
  $SB_n$ and canonical map $SB_n^+ \to SB_n$.
- `Papers.arxiv_2311_00881.wordLen`, `Papers.arxiv_2311_00881.sigmaCount`,
  `Papers.arxiv_2311_00881.singCount`, `Papers.arxiv_2311_00881.hasNoNontrivialUnit`:
  additive length and generator-count invariants and absence of nontrivial units.
- `Papers.arxiv_2311_00881.reverseEquiv`, `Papers.arxiv_2311_00881.reverseSymm`,
  `Papers.arxiv_2311_00881.strandRev`: word-reversal anti-automorphism and strand-reversal
  involution on $SB_n^+$.
- `Papers.arxiv_2311_00881.fromArtinMonoid`,
  `Papers.arxiv_2311_00881.forgetSingToArtinMonoid`,
  `Papers.arxiv_2311_00881.fromArtinMonoid_injective`, `Papers.arxiv_2311_00881.toBraidGroup`:
  canonical bridges with the positive braid monoid $B_n^+$ and the Artin braid group $B_n$.
- `Papers.arxiv_2311_00881.lengthSlice`, `Papers.arxiv_2311_00881.sbCount`,
  `Papers.arxiv_2311_00881.sbGeneratingSeries`,
  `Papers.arxiv_2311_00881.sbGeneratingSeriesReal`: finite length-$k$ slices, counting sequence
  $b_k^{[n]}$, and formal generating series $f^{[n]}(t)$ over $\mathbb{Z}$ and $\mathbb{R}$.
- `Papers.arxiv_2311_00881.SB3Rel`, `Papers.arxiv_2311_00881.sb3PresentationEquiv`: explicit
  5-relation presentation of $SB_3^+$ and multiplicative isomorphism with
  `PositiveSingularBraidMonoid 3`.

## Source correspondence

Corresponds to Sections 1 and 2 of A. L. Anisimov, G. A. Kameneva, and V. V. Vershinin,
*On the generating function and growth of the positive singular braid monoid* (`arXiv:2311.00881`):

- Section 1 (Baez–Birman singular braid monoid $SB_n$): `Papers.arxiv_2311_00881.FullGen`,
  `Papers.arxiv_2311_00881.SingularBraidRel`, `Papers.arxiv_2311_00881.SingularBraidMonoid`,
  `Papers.arxiv_2311_00881.fullSigma`, `Papers.arxiv_2311_00881.fullSigmaInv`,
  `Papers.arxiv_2311_00881.fullSing`, `Papers.arxiv_2311_00881.toSingularBraidMonoid`.
- Section 1 (positive singular braid monoid $SB_n^+$, counts $b_k^{[n]}$, and generating function
  $f^{[n]}(t)$): `Papers.arxiv_2311_00881.Gen`,
  `Papers.arxiv_2311_00881.PositiveSingularBraidRel`,
  `Papers.arxiv_2311_00881.PositiveSingularBraidMonoid`, `Papers.arxiv_2311_00881.sigma`,
  `Papers.arxiv_2311_00881.sing`, `Papers.arxiv_2311_00881.wordLen`,
  `Papers.arxiv_2311_00881.lengthSlice`, `Papers.arxiv_2311_00881.sbCount`,
  `Papers.arxiv_2311_00881.sbGeneratingSeries`,
  `Papers.arxiv_2311_00881.sbGeneratingSeriesReal`.
- Section 2 (explicit 4-generator, 5-relation presentation of $SB_3^+$):
  `Papers.arxiv_2311_00881.SB3Rel`, `Papers.arxiv_2311_00881.sb3PresentationEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881

/-! ### Generator alphabets -/

section Generators

/-- Standard generators of the positive singular braid monoid $SB_n^+$ on $n$ strands:
elementary positive braid crossings $\sigma_i$ and singular crossings $x_i$ for
$i \in \{0, \dots, n - 2\}$. -/
inductive Gen (n : ℕ) : Type
  | sigma (i : Fin (n - 1)) : Gen n
  | sing (i : Fin (n - 1)) : Gen n
  deriving DecidableEq

/-- Equivalence identifying `Gen n` with `Fin (n - 1) ⊕ Fin (n - 1)`. -/
def genEquivSum (n : ℕ) : Gen n ≃ Fin (n - 1) ⊕ Fin (n - 1) where
  toFun
    | .sigma i => Sum.inl i
    | .sing i => Sum.inr i
  invFun
    | Sum.inl i => .sigma i
    | Sum.inr i => .sing i
  left_inv g := by cases g <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] theorem genEquivSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    genEquivSum n (.sigma i) = Sum.inl i := rfl

@[simp, grind =] theorem genEquivSum_sing {n : ℕ} (i : Fin (n - 1)) :
    genEquivSum n (.sing i) = Sum.inr i := rfl

@[simp, grind =] theorem genEquivSum_symm_inl {n : ℕ} (i : Fin (n - 1)) :
    (genEquivSum n).symm (Sum.inl i) = .sigma i := rfl

@[simp, grind =] theorem genEquivSum_symm_inr {n : ℕ} (i : Fin (n - 1)) :
    (genEquivSum n).symm (Sum.inr i) = .sing i := rfl

/-- Finite enumeration of `Gen n`, induced from `Fin (n - 1) ⊕ Fin (n - 1)`. -/
instance instFintypeGen (n : ℕ) : Fintype (Gen n) :=
  Fintype.ofEquiv (Fin (n - 1) ⊕ Fin (n - 1)) (genEquivSum n).symm

/-- The number of generators of $SB_n^+$ is $2(n - 1)$. -/
@[simp, grind =]
theorem card_gen (n : ℕ) : Fintype.card (Gen n) = 2 * (n - 1) := by
  rw [Fintype.card_congr (genEquivSum n), Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Standard generators of the full Baez–Birman singular braid monoid $SB_n$ on $n$ strands:
positive crossings $\sigma_i$, inverse crossings $\sigma_i^{-1}$, and singular crossings $x_i$
for $i \in \{0, \dots, n - 2\}$. -/
inductive FullGen (n : ℕ) : Type
  | sigma (i : Fin (n - 1)) : FullGen n
  | sigmaInv (i : Fin (n - 1)) : FullGen n
  | sing (i : Fin (n - 1)) : FullGen n
  deriving DecidableEq

/-- Equivalence identifying `FullGen n` with `(Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin (n - 1)`. -/
def fullGenEquivSum (n : ℕ) :
    FullGen n ≃ (Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin (n - 1) where
  toFun
    | .sigma i => Sum.inl (Sum.inl i)
    | .sigmaInv i => Sum.inl (Sum.inr i)
    | .sing i => Sum.inr i
  invFun
    | Sum.inl (Sum.inl i) => .sigma i
    | Sum.inl (Sum.inr i) => .sigmaInv i
    | Sum.inr i => .sing i
  left_inv g := by cases g <;> rfl
  right_inv s := by rcases s with (i | i) | i <;> rfl

@[simp, grind =] theorem fullGenEquivSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    fullGenEquivSum n (.sigma i) = Sum.inl (Sum.inl i) := rfl

@[simp, grind =] theorem fullGenEquivSum_sigmaInv {n : ℕ} (i : Fin (n - 1)) :
    fullGenEquivSum n (.sigmaInv i) = Sum.inl (Sum.inr i) := rfl

@[simp, grind =] theorem fullGenEquivSum_sing {n : ℕ} (i : Fin (n - 1)) :
    fullGenEquivSum n (.sing i) = Sum.inr i := rfl

/-- Finite enumeration of `FullGen n`, induced from `(Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin (n - 1)`. -/
instance instFintypeFullGen (n : ℕ) : Fintype (FullGen n) :=
  Fintype.ofEquiv ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) (fullGenEquivSum n).symm

/-- The number of generators of $SB_n$ is $3(n - 1)$. -/
@[simp, grind =]
theorem card_fullGen (n : ℕ) : Fintype.card (FullGen n) = 3 * (n - 1) := by
  rw [Fintype.card_congr (fullGenEquivSum n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin]
  omega

end Generators

/-! ### Positive singular braid monoid $SB_n^+$ -/

section PositiveSingularBraid

/-- Defining relations of the positive singular braid monoid $SB_n^+$ on `FreeMonoid (Gen n)`:
far commutation of crossings, far commutation of singular crossings, commutation of $x_i$ and
$\sigma_j$ whenever $|i - j| \neq 1$, the length-three braid relation, and the two mixed
singular-braid relations. -/
inductive PositiveSingularBraidRel (n : ℕ) : FreeMonoid (Gen n) → FreeMonoid (Gen n) → Prop
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))
  | sing_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sing j))
        (FreeMonoid.of (.sing j) * FreeMonoid.of (.sing i))
  | sing_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sigma j))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sing i))
  | sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
  | sigma_sigma_sing {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sing i))
        (FreeMonoid.of (.sing j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
  | sigma_succ_sigma_sing {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      PositiveSingularBraidRel n
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sing j))
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))

/-- The positive singular braid monoid $SB_n^+$ on $n$ strands, defined as the monoid presented by
`Gen n` and `PositiveSingularBraidRel n`. -/
abbrev PositiveSingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (PositiveSingularBraidRel n)

/-- Canonical map sending a generator `g : Gen n` to its image in `PositiveSingularBraidMonoid n`.
-/
def ofGen {n : ℕ} (g : Gen n) : PositiveSingularBraidMonoid n :=
  PresentedMonoid.of (PositiveSingularBraidRel n) g

/-- Definitional formula for `ofGen`. -/
theorem ofGen_def {n : ℕ} (g : Gen n) :
    ofGen g = PresentedMonoid.of (PositiveSingularBraidRel n) g := rfl

/-- The $i$-th elementary positive crossing generator $\sigma_i$ in `PositiveSingularBraidMonoid n`.
-/
def sigma {n : ℕ} (i : Fin (n - 1)) : PositiveSingularBraidMonoid n :=
  ofGen (.sigma i)

/-- Definitional formula for `sigma`. -/
theorem sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = ofGen (.sigma i) := rfl

/-- The $i$-th elementary singular crossing generator $x_i$ in `PositiveSingularBraidMonoid n`. -/
def sing {n : ℕ} (i : Fin (n - 1)) : PositiveSingularBraidMonoid n :=
  ofGen (.sing i)

/-- Definitional formula for `sing`. -/
theorem sing_def {n : ℕ} (i : Fin (n - 1)) : sing i = ofGen (.sing i) := rfl

@[simp, grind =] theorem ofGen_sigma {n : ℕ} (i : Fin (n - 1)) : ofGen (.sigma i) = sigma i := rfl

@[simp, grind =] theorem ofGen_sing {n : ℕ} (i : Fin (n - 1)) : ofGen (.sing i) = sing i := rfl

/-- The element of `PositiveSingularBraidMonoid n` represented by a word `w : List (Gen n)`. -/
def ofWord {n : ℕ} (w : List (Gen n)) : PositiveSingularBraidMonoid n :=
  PresentedMonoid.mk (PositiveSingularBraidRel n) (FreeMonoid.ofList w)

/-- Definitional formula for `ofWord`. -/
theorem ofWord_def {n : ℕ} (w : List (Gen n)) :
    ofWord w = PresentedMonoid.mk (PositiveSingularBraidRel n) (FreeMonoid.ofList w) := rfl

@[simp, grind =] theorem ofWord_nil {n : ℕ} : ofWord ([] : List (Gen n)) = 1 := rfl

@[simp, grind =] theorem ofWord_singleton {n : ℕ} (g : Gen n) : ofWord [g] = ofGen g := rfl

@[simp, grind =]
theorem ofWord_cons {n : ℕ} (g : Gen n) (w : List (Gen n)) :
    ofWord (g :: w) = ofGen g * ofWord w := by
  rw [ofWord_def, FreeMonoid.ofList_cons, map_mul]
  rfl

@[simp, grind =]
theorem ofWord_append {n : ℕ} (u v : List (Gen n)) :
    ofWord (u ++ v) = ofWord u * ofWord v := by
  rw [ofWord_def, FreeMonoid.ofList_append, map_mul]
  rfl

@[simp, grind =]
theorem prod_map_ofGen {n : ℕ} (w : List (Gen n)) : (w.map ofGen).prod = ofWord w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons, List.prod_cons, ih, ofWord_cons]

/-- Every element of `PositiveSingularBraidMonoid n` is represented by a finite word over `Gen n`.
-/
theorem ofWord_surjective (n : ℕ) : Function.Surjective (ofWord (n := n)) := by
  intro x
  obtain ⟨a, rfl⟩ := PresentedMonoid.surjective_mk x
  exact ⟨FreeMonoid.toList a, by simp [ofWord_def]⟩

/-- Disjoint positive crossings $\sigma_i$ and $\sigma_j$ commute in $SB_n^+$. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigma i * sigma j = sigma j * sigma i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sigma_comm h)
  simpa [sigma_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel

/-- Disjoint singular crossings $x_i$ and $x_j$ commute in $SB_n^+$. -/
theorem sing_mul_sing_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sing i * sing j = sing j * sing i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sing_comm h)
  simpa [sing_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel

/-- A singular crossing $x_i$ commutes with a positive crossing $\sigma_j$ whenever
$|i - j| \neq 1$. -/
theorem sing_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
    sing i * sigma j = sigma j * sing i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sing_sigma_comm h)
  simpa [sing_def, sigma_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel

/-- Each singular crossing $x_i$ commutes with the crossing $\sigma_i$ on the same pair of
strands. -/
theorem sing_mul_sigma_self {n : ℕ} (i : Fin (n - 1)) :
    sing i * sigma i = sigma i * sing i :=
  sing_mul_sigma_comm ⟨by omega, by omega⟩

/-- Adjacent positive crossings satisfy the braid relation
$\sigma_i \sigma_j \sigma_i = \sigma_j \sigma_i \sigma_j$ when $|i - j| = 1$. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  rcases h with h | h
  · have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sigma_braid h)
    simpa [sigma_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel
  · have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sigma_braid h)
    simpa [sigma_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel.symm

/-- First mixed singular-braid relation: $\sigma_i \sigma_j x_i = x_j \sigma_i \sigma_j$ when
$j = i + 1$. -/
theorem sigma_sigma_sing {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma i * sigma j * sing i = sing j * sigma i * sigma j := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sigma_sigma_sing h)
  simpa [sigma_def, sing_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel

/-- Second mixed singular-braid relation: $\sigma_j \sigma_i x_j = x_i \sigma_j \sigma_i$ when
$j = i + 1$. -/
theorem sigma_succ_sigma_sing {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma j * sigma i * sing j = sing i * sigma j * sigma i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (PositiveSingularBraidRel.sigma_succ_sigma_sing h)
  simpa [sigma_def, sing_def, ofGen_def, PresentedMonoid.of, map_mul] using hrel

/-- Universal property of `PositiveSingularBraidMonoid n`: two families `fσ, fX : Fin (n - 1) → M`
into a monoid `M` satisfying the six positive singular braid relations extend uniquely to a monoid
homomorphism `PositiveSingularBraidMonoid n →* M`. -/
def lift {n : ℕ} {M : Type*} [Monoid M]
    (fσ fX : Fin (n - 1) → M)
    (hσσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hXX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fX i * fX j = fX j * fX i)
    (hXσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i → fX i * fσ j = fσ j * fX i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hσσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fX i = fX j * fσ i * fσ j)
    (hσsσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ j * fσ i * fX j = fX i * fσ j * fσ i) :
    PositiveSingularBraidMonoid n →* M :=
  PresentedMonoid.lift
    (fun g : Gen n ↦ match g with | .sigma i => fσ i | .sing i => fX i)
    (by
      intro a b hab
      cases hab with
      | sigma_comm h => simpa [map_mul] using hσσ h
      | sing_comm h => simpa [map_mul] using hXX h
      | sing_sigma_comm h => simpa [map_mul] using hXσ h
      | sigma_braid h => simpa [map_mul] using hbraid h
      | sigma_sigma_sing h => simpa [map_mul] using hσσX h
      | sigma_succ_sigma_sing h => simpa [map_mul] using hσsσX h)

@[simp, grind =]
theorem lift_sigma {n : ℕ} {M : Type*} [Monoid M]
    (fσ fX : Fin (n - 1) → M) (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX)
    (i : Fin (n - 1)) :
    lift fσ fX hσσ hXX hXσ hbraid hσσX hσsσX (sigma i) = fσ i := rfl

@[simp, grind =]
theorem lift_sing {n : ℕ} {M : Type*} [Monoid M]
    (fσ fX : Fin (n - 1) → M) (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX)
    (i : Fin (n - 1)) :
    lift fσ fX hσσ hXX hXσ hbraid hσσX hσsσX (sing i) = fX i := rfl

/-- Two monoid homomorphisms out of `PositiveSingularBraidMonoid n` are equal if they agree on all
`sigma i` and all `sing i`. -/
theorem hom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : PositiveSingularBraidMonoid n →* M}
    (hσ : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hX : ∀ i : Fin (n - 1), φ (sing i) = ψ (sing i)) :
    φ = ψ := by
  apply PresentedMonoid.ext
  intro g
  cases g with
  | sigma i => exact hσ i
  | sing i => exact hX i

/-- Uniqueness of `lift` among monoid homomorphisms taking `sigma i ↦ fσ i` and
`sing i ↦ fX i`. -/
theorem lift_unique {n : ℕ} {M : Type*} [Monoid M]
    (fσ fX : Fin (n - 1) → M)
    (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX)
    (φ : PositiveSingularBraidMonoid n →* M)
    (hσ : ∀ i : Fin (n - 1), φ (sigma i) = fσ i)
    (hX : ∀ i : Fin (n - 1), φ (sing i) = fX i) :
    φ = lift fσ fX hσσ hXX hXσ hbraid hσσX hσsσX :=
  hom_ext hσ hX

/-- Existence and uniqueness of the monoid homomorphism extending two relation-compatible families
`fσ, fX : Fin (n - 1) → M`. -/
theorem existsUnique_lift {n : ℕ} {M : Type*} [Monoid M]
    (fσ fX : Fin (n - 1) → M)
    (hσσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hXX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fX i * fX j = fX j * fX i)
    (hXσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i → fX i * fσ j = fσ j * fX i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hσσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fX i = fX j * fσ i * fσ j)
    (hσsσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ j * fσ i * fX j = fX i * fσ j * fσ i) :
    ∃! φ : PositiveSingularBraidMonoid n →* M,
      (∀ i : Fin (n - 1), φ (sigma i) = fσ i) ∧ (∀ i : Fin (n - 1), φ (sing i) = fX i) :=
  ⟨lift fσ fX hσσ hXX hXσ hbraid hσσX hσsσX,
    ⟨lift_sigma fσ fX hσσ hXX hXσ hbraid hσσX hσsσX,
      lift_sing fσ fX hσσ hXX hXσ hbraid hσσX hσsσX⟩,
    fun φ ⟨hσ, hX⟩ ↦ lift_unique fσ fX hσσ hXX hXσ hbraid hσσX hσsσX φ hσ hX⟩

/-- Induction principle on `PositiveSingularBraidMonoid n`: to prove a predicate for all elements,
it suffices to prove it for `1`, every `sigma i`, every `sing i`, and products. -/
theorem induction_on {n : ℕ} {p : PositiveSingularBraidMonoid n → Prop}
    (x : PositiveSingularBraidMonoid n)
    (one : p 1)
    (hsigma : ∀ i : Fin (n - 1), p (sigma i))
    (hsing : ∀ i : Fin (n - 1), p (sing i))
    (hmul : ∀ a b, p a → p b → p (a * b)) : p x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective n x
  induction w with
  | nil => exact one
  | cons g w ih =>
    rw [ofWord_cons]
    refine hmul (ofGen g) (ofWord w) ?_ ih
    cases g with
    | sigma i => exact hsigma i
    | sing i => exact hsing i

end PositiveSingularBraid

/-! ### Full Baez–Birman singular braid monoid $SB_n$ -/

section FullSingularBraid

/-- Defining relations of the full Baez–Birman singular braid monoid $SB_n$ on
`FreeMonoid (FullGen n)`: the six positive singular braid relations together with
$\sigma_i \sigma_i^{-1} = 1$ and $\sigma_i^{-1} \sigma_i = 1$. -/
inductive SingularBraidRel (n : ℕ) : FreeMonoid (FullGen n) → FreeMonoid (FullGen n) → Prop
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))
  | sing_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sing j))
        (FreeMonoid.of (.sing j) * FreeMonoid.of (.sing i))
  | sing_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
      SingularBraidRel n
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sigma j))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sing i))
  | sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
  | sigma_sigma_sing {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sing i))
        (FreeMonoid.of (.sing j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigma j))
  | sigma_succ_sigma_sing {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        (FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i) * FreeMonoid.of (.sing j))
        (FreeMonoid.of (.sing i) * FreeMonoid.of (.sigma j) * FreeMonoid.of (.sigma i))
  | sigma_mul_sigmaInv (i : Fin (n - 1)) :
      SingularBraidRel n (FreeMonoid.of (.sigma i) * FreeMonoid.of (.sigmaInv i)) 1
  | sigmaInv_mul_sigma (i : Fin (n - 1)) :
      SingularBraidRel n (FreeMonoid.of (.sigmaInv i) * FreeMonoid.of (.sigma i)) 1

/-- The full Baez–Birman singular braid monoid $SB_n$ on $n$ strands, presented by `FullGen n` and
`SingularBraidRel n`. -/
abbrev SingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (SingularBraidRel n)

/-- The positive crossing generator $\sigma_i$ in `SingularBraidMonoid n`. -/
def fullSigma {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.sigma i)

/-- Definitional formula for `fullSigma`. -/
theorem fullSigma_def {n : ℕ} (i : Fin (n - 1)) :
    fullSigma i = PresentedMonoid.of (SingularBraidRel n) (.sigma i) := rfl

/-- The inverse crossing generator $\sigma_i^{-1}$ in `SingularBraidMonoid n`. -/
def fullSigmaInv {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.sigmaInv i)

/-- Definitional formula for `fullSigmaInv`. -/
theorem fullSigmaInv_def {n : ℕ} (i : Fin (n - 1)) :
    fullSigmaInv i = PresentedMonoid.of (SingularBraidRel n) (.sigmaInv i) := rfl

/-- The singular crossing generator $x_i$ in `SingularBraidMonoid n`. -/
def fullSing {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.sing i)

/-- Definitional formula for `fullSing`. -/
theorem fullSing_def {n : ℕ} (i : Fin (n - 1)) :
    fullSing i = PresentedMonoid.of (SingularBraidRel n) (.sing i) := rfl

/-- Disjoint positive crossings commute in $SB_n$. -/
theorem fullSigma_mul_fullSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    fullSigma i * fullSigma j = fullSigma j * fullSigma i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_comm h)
  simpa [fullSigma_def, PresentedMonoid.of, map_mul] using hrel

/-- Disjoint singular crossings commute in $SB_n$. -/
theorem fullSing_mul_fullSing_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    fullSing i * fullSing j = fullSing j * fullSing i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sing_comm h)
  simpa [fullSing_def, PresentedMonoid.of, map_mul] using hrel

/-- A singular crossing $x_i$ commutes with $\sigma_j$ in $SB_n$ whenever $|i - j| \neq 1$. -/
theorem fullSing_mul_fullSigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
    fullSing i * fullSigma j = fullSigma j * fullSing i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sing_sigma_comm h)
  simpa [fullSing_def, fullSigma_def, PresentedMonoid.of, map_mul] using hrel

/-- Adjacent positive crossings satisfy the braid relation in $SB_n$. -/
theorem fullSigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    fullSigma i * fullSigma j * fullSigma i = fullSigma j * fullSigma i * fullSigma j := by
  rcases h with h | h
  · have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_braid h)
    simpa [fullSigma_def, PresentedMonoid.of, map_mul] using hrel
  · have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_braid h)
    simpa [fullSigma_def, PresentedMonoid.of, map_mul] using hrel.symm

/-- First mixed singular-braid relation in $SB_n$. -/
theorem fullSigma_fullSigma_fullSing {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    fullSigma i * fullSigma j * fullSing i = fullSing j * fullSigma i * fullSigma j := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_sigma_sing h)
  simpa [fullSigma_def, fullSing_def, PresentedMonoid.of, map_mul] using hrel

/-- Second mixed singular-braid relation in $SB_n$. -/
theorem fullSigma_succ_fullSigma_fullSing {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    fullSigma j * fullSigma i * fullSing j = fullSing i * fullSigma j * fullSigma i := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_succ_sigma_sing h)
  simpa [fullSigma_def, fullSing_def, PresentedMonoid.of, map_mul] using hrel

/-- Right inverse relation $\sigma_i \sigma_i^{-1} = 1$ in $SB_n$. -/
@[simp, grind =]
theorem fullSigma_mul_fullSigmaInv {n : ℕ} (i : Fin (n - 1)) :
    fullSigma i * fullSigmaInv i = 1 := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_mul_sigmaInv i)
  simpa [fullSigma_def, fullSigmaInv_def, PresentedMonoid.of, map_mul] using hrel

/-- Left inverse relation $\sigma_i^{-1} \sigma_i = 1$ in $SB_n$. -/
@[simp, grind =]
theorem fullSigmaInv_mul_fullSigma {n : ℕ} (i : Fin (n - 1)) :
    fullSigmaInv i * fullSigma i = 1 := by
  have hrel := PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigmaInv_mul_sigma i)
  simpa [fullSigma_def, fullSigmaInv_def, PresentedMonoid.of, map_mul] using hrel

/-- Universal property of `SingularBraidMonoid n`: triples of families
`fσ, fσInv, fX : Fin (n - 1) → M` satisfying the defining relations of $SB_n$ extend uniquely to
a monoid homomorphism `SingularBraidMonoid n →* M`. -/
def fullLift {n : ℕ} {M : Type*} [Monoid M]
    (fσ fσInv fX : Fin (n - 1) → M)
    (hσσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fσ i * fσ j = fσ j * fσ i)
    (hXX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fX i * fX j = fX j * fX i)
    (hXσ : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i → fX i * fσ j = fσ j * fX i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fσ i = fσ j * fσ i * fσ j)
    (hσσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ i * fσ j * fX i = fX j * fσ i * fσ j)
    (hσsσX : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → fσ j * fσ i * fX j = fX i * fσ j * fσ i)
    (hinvR : ∀ i : Fin (n - 1), fσ i * fσInv i = 1)
    (hinvL : ∀ i : Fin (n - 1), fσInv i * fσ i = 1) :
    SingularBraidMonoid n →* M :=
  PresentedMonoid.lift
    (fun g : FullGen n ↦ match g with | .sigma i => fσ i | .sigmaInv i => fσInv i | .sing i => fX i)
    (by
      intro a b hab
      cases hab with
      | sigma_comm h => simpa [map_mul] using hσσ h
      | sing_comm h => simpa [map_mul] using hXX h
      | sing_sigma_comm h => simpa [map_mul] using hXσ h
      | sigma_braid h => simpa [map_mul] using hbraid h
      | sigma_sigma_sing h => simpa [map_mul] using hσσX h
      | sigma_succ_sigma_sing h => simpa [map_mul] using hσsσX h
      | sigma_mul_sigmaInv i => simpa [map_mul] using hinvR i
      | sigmaInv_mul_sigma i => simpa [map_mul] using hinvL i)

@[simp, grind =]
theorem fullLift_fullSigma {n : ℕ} {M : Type*} [Monoid M]
    (fσ fσInv fX : Fin (n - 1) → M)
    (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX) (hinvR) (hinvL) (i : Fin (n - 1)) :
    fullLift fσ fσInv fX hσσ hXX hXσ hbraid hσσX hσsσX hinvR hinvL (fullSigma i) = fσ i := rfl

@[simp, grind =]
theorem fullLift_fullSigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (fσ fσInv fX : Fin (n - 1) → M)
    (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX) (hinvR) (hinvL) (i : Fin (n - 1)) :
    fullLift fσ fσInv fX hσσ hXX hXσ hbraid hσσX hσsσX hinvR hinvL (fullSigmaInv i) = fσInv i :=
  rfl

@[simp, grind =]
theorem fullLift_fullSing {n : ℕ} {M : Type*} [Monoid M]
    (fσ fσInv fX : Fin (n - 1) → M)
    (hσσ) (hXX) (hXσ) (hbraid) (hσσX) (hσsσX) (hinvR) (hinvL) (i : Fin (n - 1)) :
    fullLift fσ fσInv fX hσσ hXX hXσ hbraid hσσX hσsσX hinvR hinvL (fullSing i) = fX i := rfl

/-- Two monoid homomorphisms out of `SingularBraidMonoid n` are equal if they agree on all
`fullSigma i`, `fullSigmaInv i`, and `fullSing i`. -/
theorem fullHom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : SingularBraidMonoid n →* M}
    (hσ : ∀ i : Fin (n - 1), φ (fullSigma i) = ψ (fullSigma i))
    (hσInv : ∀ i : Fin (n - 1), φ (fullSigmaInv i) = ψ (fullSigmaInv i))
    (hX : ∀ i : Fin (n - 1), φ (fullSing i) = ψ (fullSing i)) :
    φ = ψ := by
  apply PresentedMonoid.ext
  intro g
  cases g with
  | sigma i => exact hσ i
  | sigmaInv i => exact hσInv i
  | sing i => exact hX i

/-- Canonical monoid homomorphism `PositiveSingularBraidMonoid n →* SingularBraidMonoid n` sending
$\sigma_i \mapsto \sigma_i$ and $x_i \mapsto x_i$. -/
def toSingularBraidMonoid (n : ℕ) : PositiveSingularBraidMonoid n →* SingularBraidMonoid n :=
  lift fullSigma fullSing
    (fun h ↦ fullSigma_mul_fullSigma_comm h)
    (fun h ↦ fullSing_mul_fullSing_comm h)
    (fun h ↦ fullSing_mul_fullSigma_comm h)
    (fun h ↦ fullSigma_braid (Or.inl h))
    (fun h ↦ fullSigma_fullSigma_fullSing h)
    (fun h ↦ fullSigma_succ_fullSigma_fullSing h)

/-- Definitional expansion of `toSingularBraidMonoid n`. -/
theorem toSingularBraidMonoid_def (n : ℕ) :
    toSingularBraidMonoid n =
      lift fullSigma fullSing
        (fun h ↦ fullSigma_mul_fullSigma_comm h)
        (fun h ↦ fullSing_mul_fullSing_comm h)
        (fun h ↦ fullSing_mul_fullSigma_comm h)
        (fun h ↦ fullSigma_braid (Or.inl h))
        (fun h ↦ fullSigma_fullSigma_fullSing h)
        (fun h ↦ fullSigma_succ_fullSigma_fullSing h) := rfl

@[simp, grind =] theorem toSingularBraidMonoid_sigma (n : ℕ) (i : Fin (n - 1)) :
    toSingularBraidMonoid n (sigma i) = fullSigma i := rfl

@[simp, grind =] theorem toSingularBraidMonoid_sing (n : ℕ) (i : Fin (n - 1)) :
    toSingularBraidMonoid n (sing i) = fullSing i := rfl

end FullSingularBraid

/-! ### Additive invariants: word length, crossing count, and singular count -/

section Invariants

/-- Monoid homomorphism `PositiveSingularBraidMonoid n →* Multiplicative ℕ` measuring positive
word length by sending every generator $\sigma_i$ and $x_i$ to `1`. -/
def wordLenHom (n : ℕ) : PositiveSingularBraidMonoid n →* Multiplicative ℕ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Positive word length on `PositiveSingularBraidMonoid n`, sending every generator $\sigma_i$ and
$x_i$ to `1` and multiplying words by adding lengths. Since every defining relation of $SB_n^+$ is
homogeneous of degree $2$ or $3$, `wordLen x` equals the length of any word representing `x`. -/
def wordLen {n : ℕ} (x : PositiveSingularBraidMonoid n) : ℕ :=
  Multiplicative.toAdd (wordLenHom n x)

/-- Definitional formula for `wordLen` via `wordLenHom`. -/
theorem wordLen_def {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    wordLen x = Multiplicative.toAdd (wordLenHom n x) := rfl

@[simp, grind =]
theorem wordLen_one {n : ℕ} : wordLen (1 : PositiveSingularBraidMonoid n) = 0 := rfl

@[simp, grind =] theorem wordLen_sigma {n : ℕ} (i : Fin (n - 1)) : wordLen (sigma i) = 1 := rfl

@[simp, grind =] theorem wordLen_sing {n : ℕ} (i : Fin (n - 1)) : wordLen (sing i) = 1 := rfl

@[simp, grind =] theorem wordLen_ofGen {n : ℕ} (g : Gen n) : wordLen (ofGen g) = 1 := by
  cases g <;> rfl

@[simp, grind =]
theorem wordLen_mul {n : ℕ} (x y : PositiveSingularBraidMonoid n) :
    wordLen (x * y) = wordLen x + wordLen y := by
  simp only [wordLen, map_mul, toAdd_mul]

@[simp, grind =]
theorem wordLen_pow {n : ℕ} (x : PositiveSingularBraidMonoid n) (k : ℕ) :
    wordLen (x ^ k) = k * wordLen x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', wordLen_mul, ih, Nat.succ_mul, Nat.add_comm]

@[simp, grind =]
theorem wordLen_ofWord {n : ℕ} (w : List (Gen n)) : wordLen (ofWord w) = w.length := by
  induction w with
  | nil => simp
  | cons g w ih => rw [ofWord_cons, wordLen_mul, wordLen_ofGen, ih, List.length_cons, Nat.add_comm]

@[simp, grind =]
theorem wordLen_eq_zero_iff {n : ℕ} {x : PositiveSingularBraidMonoid n} :
    wordLen x = 0 ↔ x = 1 := by
  obtain ⟨w, rfl⟩ := ofWord_surjective n x
  rw [wordLen_ofWord]
  refine ⟨fun h ↦ by rw [List.eq_nil_of_length_eq_zero h, ofWord_nil], fun h ↦ ?_⟩
  have h0 := congrArg wordLen h
  simpa using h0

@[simp]
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have hlen := congrArg wordLen h
  simp at hlen

@[simp]
theorem sing_ne_one {n : ℕ} (i : Fin (n - 1)) : sing i ≠ 1 := by
  intro h
  have hlen := congrArg wordLen h
  simp at hlen

/-- `PositiveSingularBraidMonoid n` has no nontrivial left or right units. -/
theorem hasNoNontrivialUnit (n : ℕ) :
    Monoid.HasNoNontrivialUnit (PositiveSingularBraidMonoid n) :=
  Monoid.hasNoNontrivialUnit_of_length wordLen wordLen_mul (fun _ ↦ wordLen_eq_zero_iff)

/-- Monoid homomorphism `PositiveSingularBraidMonoid n →* Multiplicative ℕ` counting positive
crossing generators $\sigma_i$. -/
def sigmaCountHom (n : ℕ) : PositiveSingularBraidMonoid n →* Multiplicative ℕ :=
  lift (fun _ ↦ Multiplicative.ofAdd 1) (fun _ ↦ Multiplicative.ofAdd 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp)
    (fun _ ↦ rfl)
    (fun _ ↦ by simp [← ofAdd_add])
    (fun _ ↦ by simp [← ofAdd_add])

/-- Number of positive crossing generators $\sigma_i$ occurring in any word representing an element
of `PositiveSingularBraidMonoid n`. -/
def sigmaCount {n : ℕ} (x : PositiveSingularBraidMonoid n) : ℕ :=
  Multiplicative.toAdd (sigmaCountHom n x)

/-- Definitional formula for `sigmaCount`. -/
theorem sigmaCount_def {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    sigmaCount x = Multiplicative.toAdd (sigmaCountHom n x) := rfl

@[simp, grind =] theorem sigmaCount_one {n : ℕ} :
    sigmaCount (1 : PositiveSingularBraidMonoid n) = 0 := rfl

@[simp, grind =] theorem sigmaCount_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaCount (sigma i) = 1 := rfl

@[simp, grind =] theorem sigmaCount_sing {n : ℕ} (i : Fin (n - 1)) :
    sigmaCount (sing i) = 0 := rfl

@[simp, grind =]
theorem sigmaCount_mul {n : ℕ} (x y : PositiveSingularBraidMonoid n) :
    sigmaCount (x * y) = sigmaCount x + sigmaCount y := by
  simp only [sigmaCount, map_mul, toAdd_mul]

/-- Monoid homomorphism `PositiveSingularBraidMonoid n →* Multiplicative ℕ` counting singular
crossing generators $x_i$. -/
def singCountHom (n : ℕ) : PositiveSingularBraidMonoid n →* Multiplicative ℕ :=
  lift (fun _ ↦ Multiplicative.ofAdd 0) (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by simp)
    (fun _ ↦ rfl)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)

/-- Number of singular crossing generators $x_i$ occurring in any word representing an element of
`PositiveSingularBraidMonoid n`. -/
def singCount {n : ℕ} (x : PositiveSingularBraidMonoid n) : ℕ :=
  Multiplicative.toAdd (singCountHom n x)

/-- Definitional formula for `singCount`. -/
theorem singCount_def {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    singCount x = Multiplicative.toAdd (singCountHom n x) := rfl

@[simp, grind =] theorem singCount_one {n : ℕ} :
    singCount (1 : PositiveSingularBraidMonoid n) = 0 := rfl

@[simp, grind =] theorem singCount_sigma {n : ℕ} (i : Fin (n - 1)) :
    singCount (sigma i) = 0 := rfl

@[simp, grind =] theorem singCount_sing {n : ℕ} (i : Fin (n - 1)) :
    singCount (sing i) = 1 := rfl

@[simp, grind =]
theorem singCount_mul {n : ℕ} (x y : PositiveSingularBraidMonoid n) :
    singCount (x * y) = singCount x + singCount y := by
  simp only [singCount, map_mul, toAdd_mul]

/-- The word length of any element of `PositiveSingularBraidMonoid n` decomposes as the sum of its
positive crossing count and its singular crossing count. -/
theorem wordLen_eq_sigmaCount_add_singCount {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    wordLen x = sigmaCount x + singCount x := by
  induction x using induction_on with
  | one => simp
  | hsigma i => simp
  | hsing i => simp
  | hmul a b ha hb =>
    rw [wordLen_mul, sigmaCount_mul, singCount_mul, ha, hb]
    omega

/-- No positive crossing generator `sigma i` equals any singular crossing generator `sing j`. -/
theorem sigma_ne_sing {n : ℕ} (i j : Fin (n - 1)) : sigma i ≠ sing j := by
  intro h
  have hc := congrArg singCount h
  simp at hc

end Invariants

/-! ### Symmetries: word reversal and strand reversal -/

section Symmetries

/-- Monoid homomorphism `PositiveSingularBraidMonoid n →* (PositiveSingularBraidMonoid n)ᵐᵒᵖ`
fixing each generator and reversing word order. -/
def reverseHom (n : ℕ) :
    PositiveSingularBraidMonoid n →* (PositiveSingularBraidMonoid n)ᵐᵒᵖ :=
  lift
    (fun i ↦ MulOpposite.op (sigma i))
    (fun i ↦ MulOpposite.op (sing i))
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa using (sigma_mul_sigma_comm h).symm)
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa using (sing_mul_sing_comm h).symm)
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa using (sing_mul_sigma_comm h).symm)
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using sigma_braid (Or.inl h))
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using (sigma_succ_sigma_sing h).symm)
    (fun h ↦ by
      apply MulOpposite.unop_injective
      simpa [mul_assoc] using (sigma_sigma_sing h).symm)

private theorem reverseHom_op_reverseHom (n : ℕ) (x : PositiveSingularBraidMonoid n) :
    (reverseHom n (reverseHom n x).unop).unop = x := by
  induction x using induction_on with
  | one => simp [reverseHom]
  | hsigma i => simp [reverseHom]
  | hsing i => simp [reverseHom]
  | hmul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, ha, hb]

/-- Word-reversal anti-automorphism on `PositiveSingularBraidMonoid n` into its opposite monoid,
fixing each generator $\sigma_i$ and $x_i$ and reversing the order of multiplication. -/
def reverseEquiv (n : ℕ) :
    PositiveSingularBraidMonoid n ≃* (PositiveSingularBraidMonoid n)ᵐᵒᵖ where
  toFun := reverseHom n
  invFun y := (reverseHom n y.unop).unop
  left_inv x := by exact reverseHom_op_reverseHom n x
  right_inv y := by exact MulOpposite.unop_injective (reverseHom_op_reverseHom n y.unop)
  map_mul' x y := (reverseHom n).map_mul x y

/-- The word-reversal involution on `PositiveSingularBraidMonoid n`, sending a word to its
reversal. -/
def reverseSymm {n : ℕ} (x : PositiveSingularBraidMonoid n) : PositiveSingularBraidMonoid n :=
  (reverseEquiv n x).unop

/-- Definitional formula for `reverseSymm`. -/
theorem reverseSymm_def {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    reverseSymm x = (reverseEquiv n x).unop := rfl

@[simp, grind =] theorem reverseEquiv_apply (n : ℕ) (x : PositiveSingularBraidMonoid n) :
    reverseEquiv n x = MulOpposite.op (reverseSymm x) := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply (n : ℕ) (y : (PositiveSingularBraidMonoid n)ᵐᵒᵖ) :
    (reverseEquiv n).symm y = reverseSymm y.unop := rfl

@[simp, grind =] theorem reverseSymm_one {n : ℕ} :
    reverseSymm (1 : PositiveSingularBraidMonoid n) = 1 := rfl

@[simp, grind =] theorem reverseSymm_sigma {n : ℕ} (i : Fin (n - 1)) :
    reverseSymm (sigma i) = sigma i := rfl

@[simp, grind =] theorem reverseSymm_sing {n : ℕ} (i : Fin (n - 1)) :
    reverseSymm (sing i) = sing i := rfl

@[simp, grind =] theorem reverseSymm_ofGen {n : ℕ} (g : Gen n) :
    reverseSymm (ofGen g) = ofGen g := by
  cases g <;> rfl

@[simp, grind =]
theorem reverseSymm_mul {n : ℕ} (x y : PositiveSingularBraidMonoid n) :
    reverseSymm (x * y) = reverseSymm y * reverseSymm x := by
  simp only [reverseSymm_def, map_mul, MulOpposite.unop_mul]

@[simp, grind =]
theorem reverseSymm_ofWord {n : ℕ} (w : List (Gen n)) :
    reverseSymm (ofWord w) = ofWord w.reverse := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [ofWord_cons, reverseSymm_mul, reverseSymm_ofGen, ih, List.reverse_cons, ofWord_append,
      ofWord_singleton]

@[simp, grind =]
theorem reverseSymm_reverseSymm {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    reverseSymm (reverseSymm x) = x := by
  exact reverseHom_op_reverseHom n x

/-- Word reversal is injective on `PositiveSingularBraidMonoid n`. -/
theorem reverseSymm_injective (n : ℕ) :
    Function.Injective (reverseSymm (n := n)) :=
  Function.Involutive.injective reverseSymm_reverseSymm

@[simp, grind =]
theorem wordLen_reverseSymm {n : ℕ} (x : PositiveSingularBraidMonoid n) :
    wordLen (reverseSymm x) = wordLen x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective n x
  rw [reverseSymm_ofWord, wordLen_ofWord, wordLen_ofWord, List.length_reverse]

/-- Word reversal exchanges left divisibility and right divisibility:
`reverseSymm x` left-divides `reverseSymm y` if and only if `x` right-divides `y`. -/
@[grind =]
theorem leftDvd_reverseSymm_iff {n : ℕ} {x y : PositiveSingularBraidMonoid n} :
    Monoid.LeftDvd (reverseSymm x) (reverseSymm y) ↔ Monoid.RightDvd y x := by
  rw [Monoid.leftDvd_iff, Monoid.rightDvd_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨reverseSymm z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨reverseSymm z, ?_⟩⟩
  · apply reverseSymm_injective n
    rw [reverseSymm_mul, reverseSymm_reverseSymm, hz]
  · rw [hz, reverseSymm_mul]

/-- Word reversal exchanges right divisibility and left divisibility. -/
@[grind =]
theorem rightDvd_reverseSymm_iff {n : ℕ} {x y : PositiveSingularBraidMonoid n} :
    Monoid.RightDvd (reverseSymm x) (reverseSymm y) ↔ Monoid.LeftDvd y x := by
  rw [← leftDvd_reverseSymm_iff, reverseSymm_reverseSymm, reverseSymm_reverseSymm]

private lemma fin_rev_dist_ge_two {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (i.rev : ℕ) + 2 ≤ j.rev ∨ (j.rev : ℕ) + 2 ≤ i.rev := by
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma fin_rev_dist_ne_one {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) :
    (i.rev : ℕ) + 1 ≠ j.rev ∧ (j.rev : ℕ) + 1 ≠ i.rev := by
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

private lemma fin_rev_succ {m : ℕ} {i j : Fin m} (h : (i : ℕ) + 1 = j) :
    (j.rev : ℕ) + 1 = i.rev := by
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- Monoid endomorphism of `PositiveSingularBraidMonoid n` reversing strand indices via `Fin.rev`.
-/
def strandRevHom (n : ℕ) :
    PositiveSingularBraidMonoid n →* PositiveSingularBraidMonoid n :=
  lift
    (fun i ↦ sigma i.rev)
    (fun i ↦ sing i.rev)
    (fun h ↦ by exact sigma_mul_sigma_comm (fin_rev_dist_ge_two h))
    (fun h ↦ by exact sing_mul_sing_comm (fin_rev_dist_ge_two h))
    (fun h ↦ by exact sing_mul_sigma_comm (fin_rev_dist_ne_one h))
    (fun h ↦ by exact sigma_braid (Or.inr (fin_rev_succ h)))
    (fun h ↦ by exact sigma_succ_sigma_sing (fin_rev_succ h))
    (fun h ↦ by exact sigma_sigma_sing (fin_rev_succ h))

private theorem strandRevHom_comp_self (n : ℕ) :
    (strandRevHom n).comp (strandRevHom n) = MonoidHom.id (PositiveSingularBraidMonoid n) := by
  apply hom_ext
  · intro i; simp [strandRevHom]
  · intro i; simp [strandRevHom]

/-- Strand-reversal involution automorphism on `PositiveSingularBraidMonoid n`, sending
$\sigma_i \mapsto \sigma_{n - 2 - i}$ and $x_i \mapsto x_{n - 2 - i}$ (via `Fin.rev`). -/
def strandRev (n : ℕ) :
    PositiveSingularBraidMonoid n ≃* PositiveSingularBraidMonoid n where
  toFun := strandRevHom n
  invFun := strandRevHom n
  left_inv x := by exact DFunLike.congr_fun (strandRevHom_comp_self n) x
  right_inv x := by exact DFunLike.congr_fun (strandRevHom_comp_self n) x
  map_mul' x y := (strandRevHom n).map_mul x y

@[simp, grind =] theorem strandRev_sigma (n : ℕ) (i : Fin (n - 1)) :
    strandRev n (sigma i) = sigma i.rev := rfl

@[simp, grind =] theorem strandRev_sing (n : ℕ) (i : Fin (n - 1)) :
    strandRev n (sing i) = sing i.rev := rfl

@[simp, grind =] theorem strandRev_symm (n : ℕ) : (strandRev n).symm = strandRev n := rfl

@[simp, grind =]
theorem strandRev_strandRev (n : ℕ) (x : PositiveSingularBraidMonoid n) :
    strandRev n (strandRev n x) = x := by
  exact DFunLike.congr_fun (strandRevHom_comp_self n) x

@[simp, grind =]
theorem wordLen_strandRev (n : ℕ) (x : PositiveSingularBraidMonoid n) :
    wordLen (strandRev n x) = wordLen x := by
  induction x using induction_on with
  | one => simp
  | hsigma i => simp
  | hsing i => simp
  | hmul a b ha hb => rw [map_mul, wordLen_mul, wordLen_mul, ha, hb]

end Symmetries

/-! ### Canonical bridges with the Artin–Tits positive braid monoid and braid group -/

section BraidBridges

/-- Canonical monoid homomorphism from the type-$A_{n-1}$ Artin–Tits positive braid monoid $B_n^+$
to `PositiveSingularBraidMonoid n`, sending each standard generator `gen i` to `sigma i`. -/
def fromArtinMonoid (n : ℕ) :
    TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1)) →* PositiveSingularBraidMonoid n :=
  TauCeti.ArtinMonoid.lift (CoxeterMatrix.A (n - 1)) sigma <| by
    intro i j
    rw [TauCeti.prod_map_braidWord_eq_iff_alternatingProd]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [TauCeti.coxeterMatrixA_eq_three hadj,
        Monoid.alternatingProd_three, Monoid.alternatingProd_three]
      exact sigma_braid hadj
    · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
      rw [TauCeti.coxeterMatrixA_eq_two h2,
        Monoid.alternatingProd_two, Monoid.alternatingProd_two]
      exact sigma_mul_sigma_comm h2

@[simp, grind =]
theorem fromArtinMonoid_gen (n : ℕ) (i : Fin (n - 1)) :
    fromArtinMonoid n (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) = sigma i :=
  TauCeti.ArtinMonoid.lift_gen _ _ _ i

/-- Retraction `PositiveSingularBraidMonoid n →* TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))`
replacing every singular crossing $x_i$ by the corresponding positive crossing $\sigma_i$. -/
def forgetSingToArtinMonoid (n : ℕ) :
    PositiveSingularBraidMonoid n →* TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1)) :=
  lift
    (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)))
    (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)))
    (fun h ↦ TauCeti.ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two h))
    (fun h ↦ TauCeti.ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two h))
    (fun {i j} h ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      have hv : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
      have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
      exact TauCeti.ArtinMonoid.gen_mul_gen_comm (TauCeti.coxeterMatrixA_eq_two h2))
    (fun h ↦ TauCeti.ArtinMonoid.gen_braid (TauCeti.coxeterMatrixA_eq_three (Or.inl h)))
    (fun h ↦ TauCeti.ArtinMonoid.gen_braid (TauCeti.coxeterMatrixA_eq_three (Or.inl h)))
    (fun h ↦ TauCeti.ArtinMonoid.gen_braid (TauCeti.coxeterMatrixA_eq_three (Or.inr h)))

@[simp, grind =]
theorem forgetSingToArtinMonoid_sigma (n : ℕ) (i : Fin (n - 1)) :
    forgetSingToArtinMonoid n (sigma i) =
      TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i := rfl

@[simp, grind =]
theorem forgetSingToArtinMonoid_sing (n : ℕ) (i : Fin (n - 1)) :
    forgetSingToArtinMonoid n (sing i) =
      TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i := rfl

@[simp, grind =]
theorem forgetSingToArtinMonoid_fromArtinMonoid (n : ℕ)
    (b : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    forgetSingToArtinMonoid n (fromArtinMonoid n b) = b := by
  have h : (forgetSingToArtinMonoid n).comp (fromArtinMonoid n) =
      MonoidHom.id (TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :=
    TauCeti.ArtinMonoid.hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- The canonical inclusion `fromArtinMonoid n : B_n^+ →* SB_n^+` is injective. -/
theorem fromArtinMonoid_injective (n : ℕ) :
    Function.Injective (fromArtinMonoid n) :=
  Function.LeftInverse.injective (forgetSingToArtinMonoid_fromArtinMonoid n)

@[simp, grind =]
theorem wordLen_fromArtinMonoid (n : ℕ)
    (b : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    wordLen (fromArtinMonoid n b) = TauCeti.ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) b := by
  induction b using TauCeti.ArtinMonoid.gen_induction_on with
  | gen i => simp
  | one => simp
  | mul x y hx hy => rw [map_mul, wordLen_mul, TauCeti.ArtinMonoid.wordLen_mul, hx, hy]

@[simp, grind =]
theorem wordLen_forgetSingToArtinMonoid (n : ℕ) (x : PositiveSingularBraidMonoid n) :
    TauCeti.ArtinMonoid.wordLen (CoxeterMatrix.A (n - 1)) (forgetSingToArtinMonoid n x) =
      wordLen x := by
  induction x using induction_on with
  | one => simp
  | hsigma i => simp
  | hsing i => simp
  | hmul a b ha hb => rw [map_mul, TauCeti.ArtinMonoid.wordLen_mul, wordLen_mul, ha, hb]

/-- Canonical monoid homomorphism `PositiveSingularBraidMonoid n →* TauCeti.BraidGroup n` sending
both `sigma i` and `sing i` to `TauCeti.BraidGroup.sigma i`. -/
def toBraidGroup (n : ℕ) : PositiveSingularBraidMonoid n →* TauCeti.BraidGroup n :=
  lift
    TauCeti.BraidGroup.sigma
    TauCeti.BraidGroup.sigma
    (fun h ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm h)
    (fun h ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm h)
    (fun {i j} h ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      have hv : (i : ℕ) ≠ (j : ℕ) := fun h' ↦ hij (Fin.ext h')
      have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
      exact TauCeti.BraidGroup.sigma_mul_sigma_comm h2)
    (fun h ↦ TauCeti.BraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.sigma_braid (Or.inr h))

@[simp, grind =]
theorem toBraidGroup_sigma (n : ℕ) (i : Fin (n - 1)) :
    toBraidGroup n (sigma i) = TauCeti.BraidGroup.sigma i := rfl

@[simp, grind =]
theorem toBraidGroup_sing (n : ℕ) (i : Fin (n - 1)) :
    toBraidGroup n (sing i) = TauCeti.BraidGroup.sigma i := rfl

/-- `toBraidGroup n` factors through `forgetSingToArtinMonoid n` followed by
`TauCeti.ArtinMonoid.toArtinGroup`. -/
theorem toBraidGroup_eq_comp (n : ℕ) :
    toBraidGroup n =
      (TauCeti.ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))).comp
        (forgetSingToArtinMonoid n) := by
  apply hom_ext
  · intro i; simp [TauCeti.BraidGroup.sigma_eq_gen]
  · intro i; simp [TauCeti.BraidGroup.sigma_eq_gen]

/-- Distinct indices yield distinct positive crossing generators `sigma i`. -/
theorem sigma_injective (n : ℕ) : Function.Injective (sigma (n := n)) := by
  intro i j hij
  have h := congrArg (forgetSingToArtinMonoid n) hij
  simpa using TauCeti.ArtinMonoid.gen_injective (CoxeterMatrix.A (n - 1)) h

@[simp, grind =]
theorem sigma_inj {n : ℕ} {i j : Fin (n - 1)} : sigma i = sigma j ↔ i = j :=
  (sigma_injective n).eq_iff

/-- Distinct indices yield distinct singular crossing generators `sing i`. -/
theorem sing_injective (n : ℕ) : Function.Injective (sing (n := n)) := by
  intro i j hij
  have h := congrArg (forgetSingToArtinMonoid n) hij
  simpa using TauCeti.ArtinMonoid.gen_injective (CoxeterMatrix.A (n - 1)) h

@[simp, grind =]
theorem sing_inj {n : ℕ} {i j : Fin (n - 1)} : sing i = sing j ↔ i = j :=
  (sing_injective n).eq_iff

/-- The generator inclusion `ofGen : Gen n → PositiveSingularBraidMonoid n` is injective. -/
theorem ofGen_injective (n : ℕ) : Function.Injective (ofGen (n := n)) := by
  intro g₁ g₂ h
  cases g₁ with
  | sigma i =>
    cases g₂ with
    | sigma j => exact congrArg Gen.sigma (sigma_injective n h)
    | sing j => exact absurd h (sigma_ne_sing i j)
  | sing i =>
    cases g₂ with
    | sigma j => exact absurd h.symm (sigma_ne_sing j i)
    | sing j => exact congrArg Gen.sing (sing_injective n h)

end BraidBridges

/-! ### Length slices, counting sequence $b_k^{[n]}$, and generating series $f^{[n]}(t)$ -/

section LengthSlicesAndGeneratingSeries

/-- The finite set of all elements of `PositiveSingularBraidMonoid n` of word length `k`,
constructed as the image of length-`k` words `Fin k → Gen n` under `ofWord ∘ List.ofFn`. -/
noncomputable def lengthSlice (n k : ℕ) : Finset (PositiveSingularBraidMonoid n) := by
  classical
  exact Finset.univ.image (fun f : Fin k → Gen n ↦ ofWord (List.ofFn f))

/-- Definitional formula for `lengthSlice n k`. -/
theorem lengthSlice_def (n k : ℕ) :
    lengthSlice n k =
      @Finset.image (Fin k → Gen n) (PositiveSingularBraidMonoid n)
        (Classical.decEq (PositiveSingularBraidMonoid n))
        (fun f ↦ ofWord (List.ofFn f)) Finset.univ := by
  classical
  rfl

/-- An element `x` belongs to `lengthSlice n k` if and only if `wordLen x = k`. -/
@[simp, grind =]
theorem mem_lengthSlice_iff {n k : ℕ} {x : PositiveSingularBraidMonoid n} :
    x ∈ lengthSlice n k ↔ wordLen x = k := by
  classical
  unfold lengthSlice
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    rw [wordLen_ofWord, List.length_ofFn]
  · intro hx
    obtain ⟨w, rfl⟩ := ofWord_surjective n x
    rw [wordLen_ofWord] at hx
    subst hx
    refine ⟨fun i ↦ w[i.val], ?_⟩
    rw [List.ofFn_getElem]

@[simp, grind =]
theorem lengthSlice_zero (n : ℕ) : lengthSlice n 0 = {1} := by
  ext x
  simp only [mem_lengthSlice_iff, wordLen_eq_zero_iff, Finset.mem_singleton]

/-- The number $b_k^{[n]}$ of elements of length $k$ in the positive singular braid monoid
$SB_n^+$. -/
noncomputable def sbCount (n k : ℕ) : ℕ :=
  (lengthSlice n k).card

/-- Definitional formula for `sbCount n k`. -/
theorem sbCount_def (n k : ℕ) : sbCount n k = (lengthSlice n k).card := rfl

@[simp, grind =]
theorem sbCount_zero (n : ℕ) : sbCount n 0 = 1 := by
  rw [sbCount_def, lengthSlice_zero, Finset.card_singleton]

/-- Every element of length `1` in $SB_n^+$ is a generator `ofGen g`, so $b_1^{[n]} = 2(n - 1)$. -/
@[simp, grind =]
theorem sbCount_one (n : ℕ) : sbCount n 1 = 2 * (n - 1) := by
  classical
  rw [sbCount_def]
  have hslice : lengthSlice n 1 = Finset.univ.image (ofGen (n := n)) := by
    ext x
    simp only [mem_lengthSlice_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := ofWord_surjective n x
      rw [wordLen_ofWord, List.length_eq_one_iff] at hx
      rcases hx with ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact wordLen_ofGen g
  rw [hslice, Finset.card_image_of_injective _ (ofGen_injective n), Finset.card_univ, card_gen]

/-- The formal generating series $f^{[n]}(t) = \sum_{k \ge 0} b_k^{[n]} t^k \in \mathbb{Z}[[t]]$
of the positive singular braid monoid $SB_n^+$. -/
noncomputable def sbGeneratingSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ (sbCount n k : ℤ)

/-- Definitional formula for `sbGeneratingSeries n`. -/
theorem sbGeneratingSeries_def (n : ℕ) :
    sbGeneratingSeries n = PowerSeries.mk fun k ↦ (sbCount n k : ℤ) := rfl

@[simp, grind =]
theorem coeff_sbGeneratingSeries (n k : ℕ) :
    PowerSeries.coeff k (sbGeneratingSeries n) = (sbCount n k : ℤ) :=
  PowerSeries.coeff_mk k _

/-- The formal generating series $f^{[n]}(t) = \sum_{k \ge 0} b_k^{[n]} t^k \in \mathbb{R}[[t]]$
of the positive singular braid monoid $SB_n^+$. -/
noncomputable def sbGeneratingSeriesReal (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ (sbCount n k : ℝ)

/-- Definitional formula for `sbGeneratingSeriesReal n`. -/
theorem sbGeneratingSeriesReal_def (n : ℕ) :
    sbGeneratingSeriesReal n = PowerSeries.mk fun k ↦ (sbCount n k : ℝ) := rfl

@[simp, grind =]
theorem coeff_sbGeneratingSeriesReal (n k : ℕ) :
    PowerSeries.coeff k (sbGeneratingSeriesReal n) = (sbCount n k : ℝ) :=
  PowerSeries.coeff_mk k _

/-- `sbGeneratingSeriesReal n` is the image of `sbGeneratingSeries n` under the coercion
$\mathbb{Z} \to \mathbb{R}$. -/
theorem sbGeneratingSeriesReal_eq_map (n : ℕ) :
    sbGeneratingSeriesReal n = PowerSeries.map (Int.castRingHom ℝ) (sbGeneratingSeries n) := by
  ext k
  simp [PowerSeries.coeff_map]

/-- Transport of `sbCount n k` along a multiplicative equivalence
`e : PositiveSingularBraidMonoid n ≃* M`: the cardinality of `lengthSlice n k` equals the
cardinality of any finite set `s : Finset M` whose members are precisely the images of elements of
length `k`. -/
theorem sbCount_eq_of_mulEquiv {n k : ℕ} {M : Type*} [Monoid M]
    (e : PositiveSingularBraidMonoid n ≃* M) (s : Finset M)
    (hs : ∀ y : M, y ∈ s ↔ wordLen (e.symm y) = k) :
    sbCount n k = s.card := by
  classical
  rw [sbCount_def]
  have himg : (lengthSlice n k).image e = s := by
    ext y
    simp only [Finset.mem_image, mem_lengthSlice_iff, hs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective]

end LengthSlicesAndGeneratingSeries

/-! ### Explicit 5-relation presentation of $SB_3^+$ -/

section SB3Presentation

/-- The explicit 5-relation presentation of $SB_3^+$ on four generators
$\sigma_0, \sigma_1, x_0, x_1$ (corresponding to $\sigma_1, \sigma_2, x_1, x_2$ in 1-indexed
notation):
$\sigma_1 \sigma_0 \sigma_1 = \sigma_0 \sigma_1 \sigma_0$,
$x_1 \sigma_0 \sigma_1 = \sigma_0 \sigma_1 x_0$,
$x_0 \sigma_1 \sigma_0 = \sigma_1 \sigma_0 x_1$,
$x_0 \sigma_0 = \sigma_0 x_0$, and
$x_1 \sigma_1 = \sigma_1 x_1$. -/
inductive SB3Rel : FreeMonoid (Gen 3) → FreeMonoid (Gen 3) → Prop
  | braid :
      SB3Rel
        (FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sigma 1))
        (FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sigma 0))
  | mixed_01 :
      SB3Rel
        (FreeMonoid.of (.sing 1) * FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sigma 1))
        (FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sing 0))
  | mixed_10 :
      SB3Rel
        (FreeMonoid.of (.sing 0) * FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sigma 0))
        (FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sing 1))
  | comm_0 :
      SB3Rel
        (FreeMonoid.of (.sing 0) * FreeMonoid.of (.sigma 0))
        (FreeMonoid.of (.sigma 0) * FreeMonoid.of (.sing 0))
  | comm_1 :
      SB3Rel
        (FreeMonoid.of (.sing 1) * FreeMonoid.of (.sigma 1))
        (FreeMonoid.of (.sigma 1) * FreeMonoid.of (.sing 1))

/-- Forward homomorphism from the 5-relation presentation `PresentedMonoid SB3Rel` to
`PositiveSingularBraidMonoid 3`. -/
def sb3ToPositive : PresentedMonoid SB3Rel →* PositiveSingularBraidMonoid 3 :=
  PresentedMonoid.lift ofGen <| by
    intro a b hab
    cases hab with
    | braid =>
      simpa [map_mul, ofGen_sigma] using
        (sigma_braid (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Or.inl rfl)).symm
    | mixed_01 =>
      simpa [map_mul, ofGen_sigma, ofGen_sing] using
        (sigma_sigma_sing (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl).symm
    | mixed_10 =>
      simpa [map_mul, ofGen_sigma, ofGen_sing] using
        (sigma_succ_sigma_sing (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl).symm
    | comm_0 =>
      simpa [map_mul, ofGen_sigma, ofGen_sing] using sing_mul_sigma_self (n := 3) (0 : Fin 2)
    | comm_1 =>
      simpa [map_mul, ofGen_sigma, ofGen_sing] using sing_mul_sigma_self (n := 3) (1 : Fin 2)

/-- Backward homomorphism from `PositiveSingularBraidMonoid 3` to the 5-relation presentation
`PresentedMonoid SB3Rel`. -/
def positiveToSB3 : PositiveSingularBraidMonoid 3 →* PresentedMonoid SB3Rel :=
  lift
    (fun i ↦ PresentedMonoid.of SB3Rel (.sigma i))
    (fun i ↦ PresentedMonoid.of SB3Rel (.sing i))
    (fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> simp at h)
    (fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> simp at h)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · have hrel := PresentedMonoid.mk_eq_mk_of_rel SB3Rel.comm_0
        simpa [PresentedMonoid.of, map_mul] using hrel
      · simp at h
      · simp at h
      · have hrel := PresentedMonoid.mk_eq_mk_of_rel SB3Rel.comm_1
        simpa [PresentedMonoid.of, map_mul] using hrel)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · have hrel := PresentedMonoid.mk_eq_mk_of_rel SB3Rel.braid
        simpa [PresentedMonoid.of, map_mul] using hrel.symm
      · simp at h
      · simp at h)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · have hrel := PresentedMonoid.mk_eq_mk_of_rel SB3Rel.mixed_01
        simpa [PresentedMonoid.of, map_mul] using hrel.symm
      · simp at h
      · simp at h)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · have hrel := PresentedMonoid.mk_eq_mk_of_rel SB3Rel.mixed_10
        simpa [PresentedMonoid.of, map_mul] using hrel.symm
      · simp at h
      · simp at h)

/-- Multiplicative isomorphism identifying the explicit 5-relation presentation
`PresentedMonoid SB3Rel` with `PositiveSingularBraidMonoid 3`. -/
def sb3PresentationEquiv : PresentedMonoid SB3Rel ≃* PositiveSingularBraidMonoid 3 where
  toFun := sb3ToPositive
  invFun := positiveToSB3
  left_inv x := by
    have h : positiveToSB3.comp sb3ToPositive = MonoidHom.id (PresentedMonoid SB3Rel) := by
      apply PresentedMonoid.ext
      intro g
      cases g <;> rfl
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : sb3ToPositive.comp positiveToSB3 = MonoidHom.id (PositiveSingularBraidMonoid 3) := by
      apply hom_ext
      · intro i; rfl
      · intro i; rfl
    exact DFunLike.congr_fun h x
  map_mul' x y := sb3ToPositive.map_mul x y

@[simp, grind =]
theorem sb3PresentationEquiv_of (g : Gen 3) :
    sb3PresentationEquiv (PresentedMonoid.of SB3Rel g) = ofGen g := rfl

@[simp, grind =]
theorem sb3PresentationEquiv_symm_sigma (i : Fin 2) :
    sb3PresentationEquiv.symm (sigma i) = PresentedMonoid.of SB3Rel (.sigma i) := rfl

@[simp, grind =]
theorem sb3PresentationEquiv_symm_sing (i : Fin 2) :
    sb3PresentationEquiv.symm (sing i) = PresentedMonoid.of SB3Rel (.sing i) := rfl

@[simp, grind =]
theorem sb3PresentationEquiv_symm_of (g : Gen 3) :
    sb3PresentationEquiv.symm (ofGen g) = PresentedMonoid.of SB3Rel g := by
  cases g <;> rfl

end SB3Presentation

end Papers.arxiv_2311_00881
