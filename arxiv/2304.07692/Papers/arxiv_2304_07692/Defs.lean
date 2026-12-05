module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Topological properties of
   some classes of submodules", arXiv:2304.07692 (v1), https://arxiv.org/abs/2304.07692. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Extraordinary
public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import PaperLib.RingTheory.Submodule.Multiplication
public import PaperLib.RingTheory.Submodule.Primary
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Distinguished Submodule Classes and Radicals (Section 1)

This module formalizes Section 1 (`\label{dcsm}`, `main.tex:61-108`) of Amartya Goswami,
*Topological properties of some classes of submodules* (`arXiv:2304.07692v1`).

For a module $M$ over a commutative ring $R$, we reuse the canonical `Mathlib` and `PaperLib`
carriers `Submodule R M`, `N.colon Set.univ` (the annihilator ideal $(N : M)$ of $M / N$ in $R$),
`Submodule.primeRadical` (the prime radical $\sqrt{N}$), `IsCoatom` (maximal), `Submodule.IsPrime`
(prime), `Submodule.IsPrimary` (primary), `InfPrime` (strongly irreducible), `InfIrred`
(irreducible), `CompleteInfIrred` / `Submodule.IsCompletelyInfIrred` (completely irreducible),
`Submodule.IsPrincipal` (cyclic), and `Submodule.FG` (finitely generated), and define:

1. The prime radical alias `primeRadical` (`@Submodule.primeRadical`) together with its
   order-theoretic and idempotence API.
2. The remaining proper-submodule predicates of Definition 1.1 (`IsPrimeInter` for semiprime in the
   intersection-of-primes sense, `IsPrimeRadical` for radical $N = \sqrt{N}$, `IsExtraordinary`
   for extraordinary, `IsCompletelyIrreducible` for completely irreducible, `IsMinimalProper` for
   minimal proper, `IsMinimalAndPrime` for minimal-and-prime, and `IsMinPrime` for minimal among
   prime submodules).
3. The proper-class predicate `IsProperClass` ($M \notin \mathcal{D}(M)$) and the fifteen
   distinguished proper submodule classes (`properClass`, `maximalClass`, `primeClass`,
   `semiprimeClass`, `extraordinaryClass`, `primaryClass`, `radicalClass`,
   `stronglyIrreducibleClass`, `irreducibleClass`, `completelyIrreducibleClass`, `minimalClass`,
   `minimalAndPrimeClass`, `minPrimeClass`, `cyclicProperClass`, `fgProperClass`), together with
   their inclusion relations.

## Main declarations

- `Papers.arxiv_2304_07692.primeRadical`, `Papers.arxiv_2304_07692.IsPrimeInter`,
  `Papers.arxiv_2304_07692.IsPrimeRadical`, `Papers.arxiv_2304_07692.IsExtraordinary`,
  `Papers.arxiv_2304_07692.IsCompletelyIrreducible`,
  `Papers.arxiv_2304_07692.isCompletelyIrreducible_iff_completeInfIrred`,
  `Papers.arxiv_2304_07692.IsMinimalProper`, `Papers.arxiv_2304_07692.IsMinimalAndPrime`,
  `Papers.arxiv_2304_07692.IsMinPrime`: prime radical and Definition 1.1 submodule predicates.
- `Papers.arxiv_2304_07692.IsProperClass` and the fifteen distinguished proper classes
  `Papers.arxiv_2304_07692.properClass`, `Papers.arxiv_2304_07692.maximalClass`,
  `Papers.arxiv_2304_07692.primeClass`, `Papers.arxiv_2304_07692.semiprimeClass`,
  `Papers.arxiv_2304_07692.extraordinaryClass`, `Papers.arxiv_2304_07692.primaryClass`,
  `Papers.arxiv_2304_07692.radicalClass`, `Papers.arxiv_2304_07692.stronglyIrreducibleClass`,
  `Papers.arxiv_2304_07692.irreducibleClass`,
  `Papers.arxiv_2304_07692.completelyIrreducibleClass`, `Papers.arxiv_2304_07692.minimalClass`,
  `Papers.arxiv_2304_07692.minimalAndPrimeClass`, `Papers.arxiv_2304_07692.minPrimeClass`,
  `Papers.arxiv_2304_07692.cyclicProperClass`, `Papers.arxiv_2304_07692.fgProperClass`.
- `Papers.arxiv_2304_07692.isPrimeInter_iff_isPrimeRadical`,
  `Papers.arxiv_2304_07692.semiprimeClass_eq_radicalClass`,
  `Papers.arxiv_2304_07692.IsPrimeInter.sInf`,
  `Papers.arxiv_2304_07692.InfPrime.isExtraordinary`,
  `Papers.arxiv_2304_07692.IsPrime.infPrime_of_isPrincipal_top`: structural equivalences and
  class inclusions.

## Source correspondence

- Standing setting and $(N : M)$ (`main.tex:67-68`): `Submodule.colon`,
  `Submodule.mem_colon_univ_iff`.
- Definition 1.1 (`\label{dcsm}`, `main.tex:72-105`):
  - Maximal: `IsCoatom`, `maximalClass`.
  - Prime: `Submodule.IsPrime`, `primeClass`.
  - Semiprime (intersection of prime submodules): `IsPrimeInter`, `semiprimeClass`.
  - Extraordinary: `IsExtraordinary`, `extraordinaryClass`.
  - Primary: `Submodule.IsPrimary`, `primaryClass`.
  - Radical ($N = \sqrt{N}$): `primeRadical`, `IsPrimeRadical`, `radicalClass`,
    `isPrimeInter_iff_isPrimeRadical`, `semiprimeClass_eq_radicalClass`.
  - Strongly irreducible: `InfPrime`, `stronglyIrreducibleClass`.
  - Irreducible: `InfIrred`, `irreducibleClass`.
  - Completely irreducible: `IsCompletelyIrreducible`,
    `isCompletelyIrreducible_iff_completeInfIrred`, `completelyIrreducibleClass`.
  - Minimal: `IsMinimalProper`, `minimalClass`.
  - Minimal prime: `IsMinimalAndPrime` (`minimalAndPrimeClass`) and `IsMinPrime`
    (`minPrimeClass`).
  - Cyclic and finitely generated: `cyclicProperClass`, `fgProperClass`.
- Proper-class convention $M \notin \mathcal{D}(M)$ (`main.tex:107`): `IsProperClass`.

## Formalization notes

- In `arXiv:2304.07692v1`, Definition 1.1 bullet 9 (`main.tex:95`) contains a stray `N_1` after
  `\{N_\lambda\}_{\lambda \in \Lambda}`.
- In Definition 1.1 bullet 11 (`main.tex:99`), "minimal prime" is phrased literally as "both a
  minimal and a prime submodule" (`IsMinimalAndPrime`), while citing McCasland–Smith `[MS93]` where
  minimal prime submodules are minimal elements of the poset of prime submodules (`IsMinPrime`).
  Both predicates and their associated classes are defined here; see `Errata.lean` for the
  separation between `minimalAndPrimeClass` and `minPrimeClass` in Corollary 2.15(3).
- In Definition 1.1 bullet 4 (`main.tex:83`), extraordinary submodules are defined for arbitrary
  proper submodules $N \neq \top$ without requiring $N$ itself to be prime (so that every strongly
  irreducible submodule is extraordinary, `InfPrime.isExtraordinary`).
-/

public section

namespace Papers.arxiv_2304_07692

open Submodule

universe u v

/-! ### Prime radical and Definition 1.1 submodule predicates -/

section Predicates

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The prime radical $\sqrt{N}$ of a submodule $N \le M$, defined as the intersection of all prime
submodules of $M$ containing $N$. -/
public abbrev primeRadical := @Submodule.primeRadical

/-- Definitional unfolding of `primeRadical`. -/
theorem primeRadical_def (N : Submodule R M) :
    primeRadical N = sInf {P : Submodule R M | N ≤ P ∧ P.IsPrime} :=
  Submodule.primeRadical_def N

theorem mem_primeRadical_iff {N : Submodule R M} {x : M} :
    x ∈ primeRadical N ↔ ∀ ⦃P : Submodule R M⦄, N ≤ P → P.IsPrime → x ∈ P := by
  simp only [Submodule.mem_primeRadical_iff]

/-- Every submodule is contained in its prime radical. -/
theorem le_primeRadical (N : Submodule R M) : N ≤ primeRadical N :=
  Submodule.le_primeRadical N

/-- Taking the prime radical is monotone on submodules. -/
theorem primeRadical_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    primeRadical N₁ ≤ primeRadical N₂ :=
  Submodule.primeRadical_mono h

/-- If $P$ is a prime submodule containing $N$, then $\sqrt{N} \le P$. -/
theorem primeRadical_le_of_isPrime {N P : Submodule R M} (hNP : N ≤ P) (hP : P.IsPrime) :
    primeRadical N ≤ P :=
  Submodule.primeRadical_le_of_isPrime hNP hP

/-- The prime radical of a prime submodule equals itself. -/
theorem primeRadical_eq_self_of_isPrime {P : Submodule R M} (hP : P.IsPrime) :
    primeRadical P = P :=
  Submodule.primeRadical_eq_of_isPrime hP

/-- The prime radical operation on submodules is idempotent. -/
theorem primeRadical_idem (N : Submodule R M) :
    primeRadical (primeRadical N) = primeRadical N :=
  Submodule.primeRadical_idem N

/-- The prime radical of the improper submodule $\top$ is $\top$. -/
theorem primeRadical_top : primeRadical (⊤ : Submodule R M) = ⊤ :=
  Submodule.primeRadical_top

/-- A submodule $N \le M$ is a *prime-intersection submodule* (called *semiprime* in the
intersection-of-primes sense) if $N \neq \top$ and $N$ equals the infimum of a set of prime
submodules of $M$. -/
@[expose]
def IsPrimeInter (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ N = sInf S

/-- Definitional unfolding of `IsPrimeInter`. -/
theorem isPrimeInter_def {N : Submodule R M} :
    IsPrimeInter N = (N ≠ ⊤ ∧ ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ N = sInf S) := rfl

@[simp, grind =] theorem isPrimeInter_iff {N : Submodule R M} :
    IsPrimeInter N ↔ N ≠ ⊤ ∧ ∃ S : Set (Submodule R M), (∀ P ∈ S, P.IsPrime) ∧ N = sInf S :=
  Iff.rfl

/-- Connection between `IsPrimeInter` and `Submodule.IsPrimeIntersection`. -/
theorem isPrimeInter_iff_ne_top_and_isPrimeIntersection {N : Submodule R M} :
    IsPrimeInter N ↔ N ≠ ⊤ ∧ N.IsPrimeIntersection := by
  rw [isPrimeInter_iff, Submodule.isPrimeIntersection_iff_exists_sInf_isPrime]
  simp only [eq_comm]

/-- Every prime-intersection submodule is proper. -/
theorem IsPrimeInter.ne_top {N : Submodule R M} (hN : IsPrimeInter N) : N ≠ ⊤ := hN.1

/-- The improper submodule $\top$ is not a prime-intersection submodule. -/
theorem not_isPrimeInter_top : ¬ IsPrimeInter (⊤ : Submodule R M) := fun h ↦ h.ne_top rfl

/-- Every prime submodule is an intersection of prime submodules. -/
theorem IsPrime.isPrimeInter {P : Submodule R M} (hP : P.IsPrime) : IsPrimeInter P :=
  ⟨hP.ne_top, {P}, fun _ h ↦ h ▸ hP, sInf_singleton.symm⟩

/-- Every maximal submodule (coatom in the submodule lattice) is an intersection of prime
submodules. -/
theorem IsPrimeInter.of_isCoatom {N : Submodule R M} (hN : IsCoatom N) : IsPrimeInter N :=
  IsPrime.isPrimeInter (IsPrime.of_isCoatom hN)

/-- The infimum of any nonempty set of prime-intersection submodules is again a prime-intersection
submodule. -/
protected theorem IsPrimeInter.sInf {S : Set (Submodule R M)} (hS_ne : S.Nonempty)
    (hS : ∀ N ∈ S, IsPrimeInter N) : IsPrimeInter (sInf S) := by
  obtain ⟨N₀, hN₀⟩ := hS_ne
  refine ⟨fun htop ↦ (hS N₀ hN₀).ne_top (top_unique (htop ▸ sInf_le hN₀)),
    {P : Submodule R M | sInf S ≤ P ∧ P.IsPrime}, fun _ hP ↦ hP.2,
    le_antisymm (le_sInf fun _ hP ↦ hP.1) (le_sInf fun N hNS ↦ ?_)⟩
  obtain ⟨_, SN, hSN, rfl⟩ := hS N hNS
  exact sInf_le_sInf fun P hPSN ↦ ⟨(sInf_le hNS).trans (sInf_le hPSN), hSN P hPSN⟩

/-- A submodule $N \le M$ is a *prime-radical submodule* if $N \neq \top$ and $N = \sqrt{N}$. -/
@[expose]
def IsPrimeRadical (N : Submodule R M) : Prop := N ≠ ⊤ ∧ N = primeRadical N

/-- Definitional unfolding of `IsPrimeRadical`. -/
theorem isPrimeRadical_def {N : Submodule R M} :
    IsPrimeRadical N = (N ≠ ⊤ ∧ N = primeRadical N) := rfl

@[simp, grind =] theorem isPrimeRadical_iff {N : Submodule R M} :
    IsPrimeRadical N ↔ N ≠ ⊤ ∧ N = primeRadical N := Iff.rfl

/-- Every prime-radical submodule is proper. -/
theorem IsPrimeRadical.ne_top {N : Submodule R M} (hN : IsPrimeRadical N) : N ≠ ⊤ := hN.1

/-- The improper submodule $\top$ is not a prime-radical submodule. -/
theorem not_isPrimeRadical_top : ¬ IsPrimeRadical (⊤ : Submodule R M) := fun h ↦ h.ne_top rfl

/-- A submodule is an intersection of prime submodules if and only if it is proper and equal to its
prime radical. -/
theorem isPrimeInter_iff_isPrimeRadical {N : Submodule R M} :
    IsPrimeInter N ↔ IsPrimeRadical N := by
  rw [isPrimeInter_iff_ne_top_and_isPrimeIntersection, Submodule.isPrimeIntersection_iff,
    isPrimeRadical_iff, eq_comm]

/-- Every prime submodule is a prime-radical submodule. -/
theorem IsPrime.isPrimeRadical {P : Submodule R M} (hP : P.IsPrime) : IsPrimeRadical P :=
  ⟨hP.ne_top, (primeRadical_eq_self_of_isPrime hP).symm⟩

/-- Every maximal submodule (coatom in the submodule lattice) is a prime-radical submodule. -/
theorem IsPrimeRadical.of_isCoatom {N : Submodule R M} (hN : IsCoatom N) : IsPrimeRadical N :=
  IsPrime.isPrimeRadical (IsPrime.of_isCoatom hN)

/-- A submodule $N \le M$ is *extraordinary* if $N \neq \top$ and whenever $L$ and $K$ are
prime-intersection submodules with $L \sqcap K \le N$, one has $L \le N$ or $K \le N$. -/
@[expose]
def IsExtraordinary (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃L K : Submodule R M⦄, IsPrimeInter L → IsPrimeInter K → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N

/-- Definitional unfolding of `IsExtraordinary`. -/
theorem isExtraordinary_def {N : Submodule R M} :
    IsExtraordinary N =
      (N ≠ ⊤ ∧
        ∀ ⦃L K : Submodule R M⦄, IsPrimeInter L → IsPrimeInter K → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N) :=
  rfl

@[simp, grind =] theorem isExtraordinary_iff {N : Submodule R M} :
    IsExtraordinary N ↔
      N ≠ ⊤ ∧
        ∀ ⦃L K : Submodule R M⦄, IsPrimeInter L → IsPrimeInter K → L ⊓ K ≤ N → L ≤ N ∨ K ≤ N :=
  Iff.rfl

/-- Every extraordinary submodule is proper. -/
theorem IsExtraordinary.ne_top {N : Submodule R M} (hN : IsExtraordinary N) : N ≠ ⊤ := hN.1

/-- Every strongly irreducible (`InfPrime`) submodule is extraordinary. -/
theorem InfPrime.isExtraordinary {N : Submodule R M} (hN : InfPrime N) : IsExtraordinary N :=
  ⟨hN.ne_top, fun _ _ _ _ hLK ↦ hN.2 hLK⟩

/-- A submodule $N \le M$ is *completely irreducible* if $N \neq \top$ and whenever $N = \inf S$ for
a set $S$ of submodules of $M$, one has $N \in S$. -/
@[expose]
def IsCompletelyIrreducible (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃S : Set (Submodule R M)⦄, N = sInf S → N ∈ S

/-- Definitional unfolding of `IsCompletelyIrreducible`. -/
theorem isCompletelyIrreducible_def {N : Submodule R M} :
    IsCompletelyIrreducible N = (N ≠ ⊤ ∧ ∀ ⦃S : Set (Submodule R M)⦄, N = sInf S → N ∈ S) := rfl

@[simp, grind =] theorem isCompletelyIrreducible_iff {N : Submodule R M} :
    IsCompletelyIrreducible N ↔ N ≠ ⊤ ∧ ∀ ⦃S : Set (Submodule R M)⦄, N = sInf S → N ∈ S := Iff.rfl

/-- `IsCompletelyIrreducible` coincides with complete meet-irreducibility `CompleteInfIrred` in
the submodule lattice. -/
theorem isCompletelyIrreducible_iff_completeInfIrred {N : Submodule R M} :
    IsCompletelyIrreducible N ↔ CompleteInfIrred N :=
  ⟨fun h _ hS ↦ h.2 hS, fun h ↦ ⟨h.ne_top, fun {_} hS ↦ h _ hS⟩⟩

/-- `IsCompletelyIrreducible` coincides with `Submodule.IsCompletelyInfIrred`. -/
theorem isCompletelyIrreducible_iff_isCompletelyInfIrred {N : Submodule R M} :
    IsCompletelyIrreducible N ↔ N.IsCompletelyInfIrred := by
  rw [isCompletelyIrreducible_iff, Submodule.isCompletelyInfIrred_iff]
  exact ⟨fun h _ hS ↦ h.2 hS.symm, fun h ↦
    ⟨fun htop ↦ by simpa [htop] using h ∅ (htop ▸ sInf_empty), fun {_} hS ↦ h _ hS.symm⟩⟩

/-- Every completely irreducible submodule is proper. -/
theorem IsCompletelyIrreducible.ne_top {N : Submodule R M} (hN : IsCompletelyIrreducible N) :
    N ≠ ⊤ := hN.1

/-- If $N$ is completely irreducible and $f_i \neq N$ for every index $i$, then
$N \neq \bigsqcap_i f_i$. -/
theorem IsCompletelyIrreducible.ne_iInf {ι : Sort*} {N : Submodule R M}
    (hN : IsCompletelyIrreducible N) {f : ι → Submodule R M} (hf : ∀ i, f i ≠ N) :
    N ≠ ⨅ i, f i := by
  intro heq
  have hmem : N ∈ Set.range f := hN.2 (heq.trans (sInf_range (f := f)).symm)
  obtain ⟨i, hi⟩ := Set.mem_range.mp hmem
  exact hf i hi

/-- Characterization of complete irreducibility via arbitrary indexed intersections: $N$ is
completely irreducible if and only if $N \neq \top$ and $N \neq \bigsqcap_i f_i$ for every family
$(f_i)_{i \in \iota}$ of submodules distinct from $N$. -/
theorem isCompletelyIrreducible_iff_forall_iInf {N : Submodule R M} :
    IsCompletelyIrreducible N ↔
      N ≠ ⊤ ∧ ∀ (ι : Type v) (f : ι → Submodule R M), (∀ i, f i ≠ N) → N ≠ ⨅ i, f i := by
  refine ⟨fun hN ↦ ⟨hN.ne_top, fun _ _ hf ↦ hN.ne_iInf hf⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun {S} hS ↦ ?_⟩⟩
  by_contra hnot
  refine h ↥S Subtype.val (fun x ↦ ?_) (by rwa [← sInf_eq_iInf'])
  exact fun hx ↦ hnot (hx ▸ x.2)

/-- Every completely irreducible submodule is irreducible (`InfIrred`). -/
theorem IsCompletelyIrreducible.infIrred {N : Submodule R M} (hN : IsCompletelyIrreducible N) :
    InfIrred N :=
  (isCompletelyIrreducible_iff_completeInfIrred.mp hN).infIrred

/-- Every maximal submodule (coatom in the submodule lattice) is completely irreducible. -/
theorem IsCoatom.isCompletelyIrreducible {N : Submodule R M} (hN : IsCoatom N) :
    IsCompletelyIrreducible N := by
  refine ⟨hN.1, fun {S} hS ↦ ?_⟩
  by_contra hnot
  apply hN.1
  rw [eq_top_iff, hS]
  refine le_sInf fun L hL ↦ ?_
  have hlt : N < L := lt_of_le_of_ne (hS ▸ sInf_le hL) fun h ↦ hnot (h ▸ hL)
  exact (hN.2 L hlt).ge

/-- Every maximal submodule (coatom in the submodule lattice) is irreducible (`InfIrred`). -/
theorem IsCoatom.infIrred {N : Submodule R M} (hN : IsCoatom N) : InfIrred N :=
  (IsCoatom.isCompletelyIrreducible hN).infIrred

/-- A submodule $N \le M$ is a *minimal proper submodule* if $N \neq \top$ and $N$ is an atom in
the lattice of submodules of $M$. -/
@[expose]
def IsMinimalProper (N : Submodule R M) : Prop := N ≠ ⊤ ∧ IsAtom N

/-- Definitional unfolding of `IsMinimalProper`. -/
theorem isMinimalProper_def {N : Submodule R M} : IsMinimalProper N = (N ≠ ⊤ ∧ IsAtom N) := rfl

@[simp, grind =] theorem isMinimalProper_iff {N : Submodule R M} :
    IsMinimalProper N ↔ N ≠ ⊤ ∧ IsAtom N := Iff.rfl

/-- Every minimal proper submodule is proper. -/
theorem IsMinimalProper.ne_top {N : Submodule R M} (hN : IsMinimalProper N) : N ≠ ⊤ := hN.1

/-- Every minimal proper submodule is an atom in the submodule lattice. -/
theorem IsMinimalProper.isAtom {N : Submodule R M} (hN : IsMinimalProper N) : IsAtom N := hN.2

/-- Every minimal proper submodule is nonzero. -/
theorem IsMinimalProper.ne_bot {N : Submodule R M} (hN : IsMinimalProper N) : N ≠ ⊥ := hN.2.1

/-- A submodule $N \le M$ is *minimal and prime* if it is simultaneously a minimal proper submodule
and a prime submodule. -/
@[expose]
def IsMinimalAndPrime (N : Submodule R M) : Prop := IsMinimalProper N ∧ N.IsPrime

/-- Definitional unfolding of `IsMinimalAndPrime`. -/
theorem isMinimalAndPrime_def {N : Submodule R M} :
    IsMinimalAndPrime N = (IsMinimalProper N ∧ N.IsPrime) := rfl

@[simp, grind =] theorem isMinimalAndPrime_iff {N : Submodule R M} :
    IsMinimalAndPrime N ↔ IsMinimalProper N ∧ N.IsPrime := Iff.rfl

/-- Every minimal-and-prime submodule is a minimal proper submodule. -/
theorem IsMinimalAndPrime.isMinimalProper {N : Submodule R M} (hN : IsMinimalAndPrime N) :
    IsMinimalProper N := hN.1

/-- Every minimal-and-prime submodule is prime. -/
theorem IsMinimalAndPrime.isPrime {N : Submodule R M} (hN : IsMinimalAndPrime N) : N.IsPrime := hN.2

/-- Every minimal-and-prime submodule is proper. -/
theorem IsMinimalAndPrime.ne_top {N : Submodule R M} (hN : IsMinimalAndPrime N) : N ≠ ⊤ :=
  hN.1.ne_top

/-- A submodule $N \le M$ is a *minimal prime submodule* if it is minimal with respect to inclusion
among all prime submodules of $M$. -/
@[expose]
def IsMinPrime (N : Submodule R M) : Prop := Minimal Submodule.IsPrime N

/-- Definitional unfolding of `IsMinPrime`. -/
theorem isMinPrime_def {N : Submodule R M} : IsMinPrime N = Minimal Submodule.IsPrime N := rfl

@[simp, grind =] theorem isMinPrime_iff {N : Submodule R M} :
    IsMinPrime N ↔ Minimal Submodule.IsPrime N := Iff.rfl

/-- Every minimal prime submodule is prime. -/
theorem IsMinPrime.isPrime {N : Submodule R M} (hN : IsMinPrime N) : N.IsPrime := hN.prop

/-- Every minimal prime submodule is proper. -/
theorem IsMinPrime.ne_top {N : Submodule R M} (hN : IsMinPrime N) : N ≠ ⊤ := hN.isPrime.ne_top

/-- If $N$ is a minimal prime submodule and $P \le N$ is prime, then $P = N$. -/
theorem IsMinPrime.eq_of_le {N P : Submodule R M} (hN : IsMinPrime N) (hP : P.IsPrime)
    (hle : P ≤ N) : P = N :=
  Minimal.eq_of_le hN hP hle

end Predicates

/-! ### Distinguished proper submodule classes -/

section Classes

section Defs

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The class of all proper submodules of $M$. -/
@[expose] def properClass : Set (Submodule R M) := {N : Submodule R M | N ≠ ⊤}
/-- The class of all maximal submodules of $M$. -/
@[expose] def maximalClass : Set (Submodule R M) := {N : Submodule R M | IsCoatom N}
/-- The class of all prime submodules of $M$. -/
@[expose] def primeClass : Set (Submodule R M) := {N : Submodule R M | N.IsPrime}
/-- The class of all prime-intersection (semiprime) submodules of $M$. -/
@[expose] def semiprimeClass : Set (Submodule R M) := {N : Submodule R M | IsPrimeInter N}
/-- The class of all extraordinary submodules of $M$. -/
@[expose] def extraordinaryClass : Set (Submodule R M) := {N : Submodule R M | IsExtraordinary N}
/-- The class of all primary submodules of $M$. -/
@[expose] def primaryClass : Set (Submodule R M) := {N : Submodule R M | N.IsPrimary}
/-- The class of all prime-radical submodules of $M$. -/
@[expose] def radicalClass : Set (Submodule R M) := {N : Submodule R M | IsPrimeRadical N}
/-- The class of all strongly irreducible (`InfPrime`) submodules of $M$. -/
@[expose] def stronglyIrreducibleClass : Set (Submodule R M) := {N : Submodule R M | InfPrime N}
/-- The class of all irreducible (`InfIrred`) submodules of $M$. -/
@[expose] def irreducibleClass : Set (Submodule R M) := {N : Submodule R M | InfIrred N}
/-- The class of all completely irreducible submodules of $M$. -/
@[expose] def completelyIrreducibleClass : Set (Submodule R M) :=
  {N : Submodule R M | IsCompletelyIrreducible N}
/-- The class of all minimal proper submodules of $M$. -/
@[expose] def minimalClass : Set (Submodule R M) := {N : Submodule R M | IsMinimalProper N}
/-- The class of all submodules of $M$ that are both minimal proper and prime. -/
@[expose] def minimalAndPrimeClass : Set (Submodule R M) :=
  {N : Submodule R M | IsMinimalAndPrime N}
/-- The class of all minimal prime submodules of $M$. -/
@[expose] def minPrimeClass : Set (Submodule R M) := {N : Submodule R M | IsMinPrime N}
/-- The class of all cyclic (principal) proper submodules of $M$. -/
@[expose] def cyclicProperClass : Set (Submodule R M) := {N : Submodule R M | N ≠ ⊤ ∧ N.IsPrincipal}
/-- The class of all finitely generated proper submodules of $M$. -/
@[expose] def fgProperClass : Set (Submodule R M) := {N : Submodule R M | N ≠ ⊤ ∧ N.FG}

end Defs

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A set $D$ of submodules of $M$ is a *proper class* if it does not contain the improper
submodule $\top$. -/
@[expose]
def IsProperClass (D : Set (Submodule R M)) : Prop := (⊤ : Submodule R M) ∉ D

/-- Definitional unfolding of `IsProperClass`. -/
theorem isProperClass_def {D : Set (Submodule R M)} :
    IsProperClass D = ((⊤ : Submodule R M) ∉ D) := rfl

@[simp, grind =] theorem isProperClass_iff {D : Set (Submodule R M)} :
    IsProperClass D ↔ ∀ ⦃N : Submodule R M⦄, N ∈ D → N ≠ ⊤ :=
  ⟨fun hD _ hN htop ↦ hD (htop ▸ hN), fun h htop ↦ h htop rfl⟩

/-- Every member of a proper class of submodules is proper. -/
theorem IsProperClass.ne_top {D : Set (Submodule R M)} (hD : IsProperClass D)
    {N : Submodule R M} (hN : N ∈ D) : N ≠ ⊤ :=
  isProperClass_iff.mp hD hN

/-- Any subclass of a proper class of submodules is proper. -/
theorem IsProperClass.mono {D₁ D₂ : Set (Submodule R M)} (h : D₁ ⊆ D₂) (hD₂ : IsProperClass D₂) :
    IsProperClass D₁ :=
  fun htop ↦ hD₂ (h htop)

/-- Definitional unfolding of `properClass`. -/
theorem properClass_def : properClass R M = {N : Submodule R M | N ≠ ⊤} := rfl
/-- Definitional unfolding of `maximalClass`. -/
theorem maximalClass_def : maximalClass R M = {N : Submodule R M | IsCoatom N} := rfl
/-- Definitional unfolding of `primeClass`. -/
theorem primeClass_def : primeClass R M = {N : Submodule R M | N.IsPrime} := rfl
/-- Definitional unfolding of `semiprimeClass`. -/
theorem semiprimeClass_def : semiprimeClass R M = {N : Submodule R M | IsPrimeInter N} := rfl
/-- Definitional unfolding of `extraordinaryClass`. -/
theorem extraordinaryClass_def :
    extraordinaryClass R M = {N : Submodule R M | IsExtraordinary N} := rfl
/-- Definitional unfolding of `primaryClass`. -/
theorem primaryClass_def : primaryClass R M = {N : Submodule R M | N.IsPrimary} := rfl
/-- Definitional unfolding of `radicalClass`. -/
theorem radicalClass_def : radicalClass R M = {N : Submodule R M | IsPrimeRadical N} := rfl
/-- Definitional unfolding of `stronglyIrreducibleClass`. -/
theorem stronglyIrreducibleClass_def :
    stronglyIrreducibleClass R M = {N : Submodule R M | InfPrime N} := rfl
/-- Definitional unfolding of `irreducibleClass`. -/
theorem irreducibleClass_def : irreducibleClass R M = {N : Submodule R M | InfIrred N} := rfl
/-- Definitional unfolding of `completelyIrreducibleClass`. -/
theorem completelyIrreducibleClass_def :
    completelyIrreducibleClass R M = {N : Submodule R M | IsCompletelyIrreducible N} := rfl
/-- Definitional unfolding of `minimalClass`. -/
theorem minimalClass_def : minimalClass R M = {N : Submodule R M | IsMinimalProper N} := rfl
/-- Definitional unfolding of `minimalAndPrimeClass`. -/
theorem minimalAndPrimeClass_def :
    minimalAndPrimeClass R M = {N : Submodule R M | IsMinimalAndPrime N} := rfl
/-- Definitional unfolding of `minPrimeClass`. -/
theorem minPrimeClass_def : minPrimeClass R M = {N : Submodule R M | IsMinPrime N} := rfl
/-- Definitional unfolding of `cyclicProperClass`. -/
theorem cyclicProperClass_def :
    cyclicProperClass R M = {N : Submodule R M | N ≠ ⊤ ∧ N.IsPrincipal} := rfl
/-- Definitional unfolding of `fgProperClass`. -/
theorem fgProperClass_def : fgProperClass R M = {N : Submodule R M | N ≠ ⊤ ∧ N.FG} := rfl

@[simp, grind =] theorem mem_properClass_iff {N : Submodule R M} :
    N ∈ properClass R M ↔ N ≠ ⊤ := Iff.rfl
@[simp, grind =] theorem mem_maximalClass_iff {N : Submodule R M} :
    N ∈ maximalClass R M ↔ IsCoatom N := Iff.rfl
@[simp, grind =] theorem mem_primeClass_iff {N : Submodule R M} :
    N ∈ primeClass R M ↔ N.IsPrime := Iff.rfl
@[simp, grind =] theorem mem_semiprimeClass_iff {N : Submodule R M} :
    N ∈ semiprimeClass R M ↔ IsPrimeInter N := Iff.rfl
@[simp, grind =] theorem mem_extraordinaryClass_iff {N : Submodule R M} :
    N ∈ extraordinaryClass R M ↔ IsExtraordinary N := Iff.rfl
@[simp, grind =] theorem mem_primaryClass_iff {N : Submodule R M} :
    N ∈ primaryClass R M ↔ N.IsPrimary := Iff.rfl
@[simp, grind =] theorem mem_radicalClass_iff {N : Submodule R M} :
    N ∈ radicalClass R M ↔ IsPrimeRadical N := Iff.rfl
@[simp, grind =] theorem mem_stronglyIrreducibleClass_iff {N : Submodule R M} :
    N ∈ stronglyIrreducibleClass R M ↔ InfPrime N := Iff.rfl
@[simp, grind =] theorem mem_irreducibleClass_iff {N : Submodule R M} :
    N ∈ irreducibleClass R M ↔ InfIrred N := Iff.rfl
@[simp, grind =] theorem mem_completelyIrreducibleClass_iff {N : Submodule R M} :
    N ∈ completelyIrreducibleClass R M ↔ IsCompletelyIrreducible N := Iff.rfl
@[simp, grind =] theorem mem_minimalClass_iff {N : Submodule R M} :
    N ∈ minimalClass R M ↔ IsMinimalProper N := Iff.rfl
@[simp, grind =] theorem mem_minimalAndPrimeClass_iff {N : Submodule R M} :
    N ∈ minimalAndPrimeClass R M ↔ IsMinimalAndPrime N := Iff.rfl
@[simp, grind =] theorem mem_minPrimeClass_iff {N : Submodule R M} :
    N ∈ minPrimeClass R M ↔ IsMinPrime N := Iff.rfl
@[simp, grind =] theorem mem_cyclicProperClass_iff {N : Submodule R M} :
    N ∈ cyclicProperClass R M ↔ N ≠ ⊤ ∧ N.IsPrincipal := Iff.rfl
@[simp, grind =] theorem mem_fgProperClass_iff {N : Submodule R M} :
    N ∈ fgProperClass R M ↔ N ≠ ⊤ ∧ N.FG := Iff.rfl

/-- `properClass` is a proper class of submodules. -/
theorem isProperClass_properClass : IsProperClass (properClass R M) := fun h ↦ h rfl
/-- `maximalClass` is a proper class of submodules. -/
theorem isProperClass_maximalClass : IsProperClass (maximalClass R M) := fun h ↦ h.1 rfl
/-- `primeClass` is a proper class of submodules. -/
theorem isProperClass_primeClass : IsProperClass (primeClass R M) := not_isPrime_top
/-- `semiprimeClass` is a proper class of submodules. -/
theorem isProperClass_semiprimeClass : IsProperClass (semiprimeClass R M) := not_isPrimeInter_top
/-- `extraordinaryClass` is a proper class of submodules. -/
theorem isProperClass_extraordinaryClass : IsProperClass (extraordinaryClass R M) :=
  fun h ↦ h.ne_top rfl
/-- `primaryClass` is a proper class of submodules. -/
theorem isProperClass_primaryClass : IsProperClass (primaryClass R M) := not_isPrimary_top
/-- `radicalClass` is a proper class of submodules. -/
theorem isProperClass_radicalClass : IsProperClass (radicalClass R M) := not_isPrimeRadical_top
/-- `stronglyIrreducibleClass` is a proper class of submodules. -/
theorem isProperClass_stronglyIrreducibleClass :
    IsProperClass (stronglyIrreducibleClass R M) := not_infPrime_top
/-- `irreducibleClass` is a proper class of submodules. -/
theorem isProperClass_irreducibleClass : IsProperClass (irreducibleClass R M) := not_infIrred_top
/-- `completelyIrreducibleClass` is a proper class of submodules. -/
theorem isProperClass_completelyIrreducibleClass :
    IsProperClass (completelyIrreducibleClass R M) := fun h ↦ h.ne_top rfl
/-- `minimalClass` is a proper class of submodules. -/
theorem isProperClass_minimalClass : IsProperClass (minimalClass R M) := fun h ↦ h.ne_top rfl
/-- `minimalAndPrimeClass` is a proper class of submodules. -/
theorem isProperClass_minimalAndPrimeClass : IsProperClass (minimalAndPrimeClass R M) :=
  fun h ↦ h.ne_top rfl
/-- `minPrimeClass` is a proper class of submodules. -/
theorem isProperClass_minPrimeClass : IsProperClass (minPrimeClass R M) := fun h ↦ h.ne_top rfl
/-- `cyclicProperClass` is a proper class of submodules. -/
theorem isProperClass_cyclicProperClass : IsProperClass (cyclicProperClass R M) := fun h ↦ h.1 rfl
/-- `fgProperClass` is a proper class of submodules. -/
theorem isProperClass_fgProperClass : IsProperClass (fgProperClass R M) := fun h ↦ h.1 rfl

/-- The class of prime-intersection (semiprime) submodules coincides with the class of
prime-radical submodules. -/
theorem semiprimeClass_eq_radicalClass : semiprimeClass R M = radicalClass R M := by
  ext N
  exact isPrimeInter_iff_isPrimeRadical

/-- Every strongly irreducible submodule belongs to the class of extraordinary submodules. -/
theorem stronglyIrreducibleClass_subset_extraordinaryClass :
    stronglyIrreducibleClass R M ⊆ extraordinaryClass R M :=
  fun _ hN ↦ InfPrime.isExtraordinary hN

/-- Every cyclic proper submodule is a finitely generated proper submodule. -/
theorem cyclicProperClass_subset_fgProperClass :
    cyclicProperClass R M ⊆ fgProperClass R M := by
  rintro N ⟨hne, ⟨x, rfl⟩⟩
  exact ⟨hne, ⟨{x}, by simp⟩⟩

/-- Every maximal submodule is proper. -/
theorem maximalClass_subset_properClass : maximalClass R M ⊆ properClass R M := fun _ hN ↦ hN.1
/-- Every maximal submodule is prime. -/
theorem maximalClass_subset_primeClass : maximalClass R M ⊆ primeClass R M :=
  fun _ hN ↦ IsPrime.of_isCoatom hN
/-- Every maximal submodule is an intersection of prime submodules. -/
theorem maximalClass_subset_semiprimeClass : maximalClass R M ⊆ semiprimeClass R M :=
  fun _ hN ↦ IsPrimeInter.of_isCoatom hN
/-- Every maximal submodule is primary. -/
theorem maximalClass_subset_primaryClass : maximalClass R M ⊆ primaryClass R M :=
  fun _ hN ↦ IsPrimary.of_isCoatom hN
/-- Every maximal submodule is irreducible. -/
theorem maximalClass_subset_irreducibleClass : maximalClass R M ⊆ irreducibleClass R M :=
  fun _ hN ↦ IsCoatom.infIrred hN
/-- Every maximal submodule is completely irreducible. -/
theorem maximalClass_subset_completelyIrreducibleClass :
    maximalClass R M ⊆ completelyIrreducibleClass R M :=
  fun _ hN ↦ IsCoatom.isCompletelyIrreducible hN
/-- Every maximal submodule is equal to its prime radical. -/
theorem maximalClass_subset_radicalClass : maximalClass R M ⊆ radicalClass R M :=
  fun _ hN ↦ IsPrimeRadical.of_isCoatom hN

/-- In a cyclic module (`(⊤ : Submodule R M).IsPrincipal`), every prime submodule is strongly
irreducible (`InfPrime`). -/
theorem IsPrime.infPrime_of_isPrincipal_top [(⊤ : Submodule R M).IsPrincipal]
    {P : Submodule R M} (hP : P.IsPrime) : InfPrime P := by
  refine ⟨fun hm ↦ hP.ne_top hm.eq_top, fun {L K} hLK ↦ or_iff_not_imp_left.mpr fun hLP ↦ ?_⟩
  obtain ⟨x, hxL, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hLP
  obtain ⟨g, hg⟩ := ‹(⊤ : Submodule R M).IsPrincipal›.1
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp (hg ▸ mem_top : x ∈ span R {g})
  intro y hyK
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp (hg ▸ mem_top : y ∈ span R {g})
  have hab : a • (b • g) ∈ P := by
    apply hLK
    refine ⟨?_, K.smul_mem a hyK⟩
    rw [smul_comm a b g]
    exact L.smul_mem b hxL
  exact hP.mem_of_smul_mem hab fun ha ↦ hxP (mem_colon_univ_iff.mp ha g)

/-- In a cyclic module (`(⊤ : Submodule R M).IsPrincipal`), every maximal submodule is strongly
irreducible. -/
theorem maximalClass_subset_stronglyIrreducibleClass_of_isPrincipal_top
    [(⊤ : Submodule R M).IsPrincipal] :
    maximalClass R M ⊆ stronglyIrreducibleClass R M :=
  fun _ hN ↦ IsPrime.infPrime_of_isPrincipal_top (IsPrime.of_isCoatom hN)

/-- In a cyclic module (`(⊤ : Submodule R M).IsPrincipal`), every maximal submodule is
extraordinary. -/
theorem maximalClass_subset_extraordinaryClass_of_isPrincipal_top
    [(⊤ : Submodule R M).IsPrincipal] :
    maximalClass R M ⊆ extraordinaryClass R M :=
  maximalClass_subset_stronglyIrreducibleClass_of_isPrincipal_top.trans
    stronglyIrreducibleClass_subset_extraordinaryClass

end Classes

end Papers.arxiv_2304_07692
