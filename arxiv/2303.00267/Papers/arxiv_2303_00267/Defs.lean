module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Subtractive
public import PaperLib.Algebra.Semimodule.Primal
public import PaperLib.Algebra.Semimodule.Extraordinary

/-!
# Distinguished Subsemimodule Classes (`Dis_M`)

This module defines the seventeen distinguished classes of proper subsemimodules of a semimodule
`M` over a semiring or commutative semiring `R`, together with their membership characterizations,
properness (`⊤ ∉ D`), and inclusion hierarchy:

- **Over `[Semiring R] [AddCommMonoid M] [Module R M]`**:
  `properSubmodules`, `subtractiveSubmodules`, `strongSubmodules`, `maximalSubmodules`,
  `stronglyIrreducibleSubmodules`, `irreducibleSubmodules`, `completelyIrreducibleSubmodules`,
  `cyclicSubmodules`, `fgSubmodules`, and `minimalSubmodules`, plus the ring coincidence
  `subtractiveSubmodules_eq_properSubmodules`.
- **Over `[CommSemiring R] [AddCommMonoid M] [Module R M]`**:
  `primeSubmodules`, `primarySubmodules`, `weaklyPrimeSubmodules`, `primalSubmodules`,
  `semiprimeSubmodules`, `extraordinarySubmodules`, and `minimalPrimeSubmodules`, plus their
  properness and inclusion lemmas.

## Source correspondence

- `sass.tex` (arXiv:2303.00267v1):
  - Section `\label{prelim}`: the seventeen distinguished classes of proper subsemimodules and
    their basic inclusions.
-/

public section

namespace Papers.arxiv_2303_00267

/-! ### Distinguished classes of subsemimodules over a semiring -/

/-- The class of all proper subsemimodules of `M`. -/
def properSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤}

/-- The class of proper subtractive (`k`-)subsemimodules of `M`. -/
def subtractiveSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ N.IsSubtractive}

/-- The class of proper strong subsemimodules of `M`. -/
def strongSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ N.IsStrong}

/-- The class of maximal subsemimodules (coatoms in `Submodule R M`) of `M`. -/
def maximalSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | IsCoatom N}

/-- The class of strongly irreducible (`InfPrime`) subsemimodules of `M`. -/
def stronglyIrreducibleSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | InfPrime N}

/-- The class of irreducible (`InfIrred`) subsemimodules of `M`. -/
def irreducibleSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | InfIrred N}

/-- The class of completely irreducible (completely meet-irreducible) subsemimodules of `M`. -/
def completelyIrreducibleSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | ∀ S : Set (Submodule R M), sInf S = N → N ∈ S}

/-- The class of proper cyclic subsemimodules of `M`. -/
def cyclicSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ ∃ x : M, Submodule.span R {x} = N}

/-- The class of proper finitely generated subsemimodules of `M`. -/
def fgSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ N.FG}

/-- The class of proper minimal subsemimodules (atoms in `Submodule R M`) of `M`. -/
def minimalSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ IsAtom N}

section DistinguishedSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `properSubmodules`. -/
theorem properSubmodules_def :
    properSubmodules R M = {N : Submodule R M | N ≠ ⊤} := by rfl

/-- Membership characterization for `properSubmodules`. -/
@[simp, grind =]
theorem mem_properSubmodules_iff {N : Submodule R M} :
    N ∈ properSubmodules R M ↔ N ≠ ⊤ := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `properSubmodules`. -/
theorem top_notMem_properSubmodules : (⊤ : Submodule R M) ∉ properSubmodules R M :=
  fun h ↦ h rfl

/-- Every member of `properSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_properSubmodules {N : Submodule R M} (hN : N ∈ properSubmodules R M) :
    N ≠ ⊤ := hN

/-- Definitional unfolding of `subtractiveSubmodules`. -/
theorem subtractiveSubmodules_def :
    subtractiveSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ N.IsSubtractive} := by rfl

/-- Membership characterization for `subtractiveSubmodules`. -/
@[simp, grind =]
theorem mem_subtractiveSubmodules_iff {N : Submodule R M} :
    N ∈ subtractiveSubmodules R M ↔ N ≠ ⊤ ∧ N.IsSubtractive := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `subtractiveSubmodules`. -/
theorem top_notMem_subtractiveSubmodules : (⊤ : Submodule R M) ∉ subtractiveSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `subtractiveSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_subtractiveSubmodules {N : Submodule R M}
    (hN : N ∈ subtractiveSubmodules R M) : N ≠ ⊤ := hN.1

/-- Definitional unfolding of `strongSubmodules`. -/
theorem strongSubmodules_def :
    strongSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ N.IsStrong} := by rfl

/-- Membership characterization for `strongSubmodules`. -/
@[simp, grind =]
theorem mem_strongSubmodules_iff {N : Submodule R M} :
    N ∈ strongSubmodules R M ↔ N ≠ ⊤ ∧ N.IsStrong := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `strongSubmodules`. -/
theorem top_notMem_strongSubmodules : (⊤ : Submodule R M) ∉ strongSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `strongSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_strongSubmodules {N : Submodule R M} (hN : N ∈ strongSubmodules R M) :
    N ≠ ⊤ := hN.1

/-- Definitional unfolding of `maximalSubmodules`. -/
theorem maximalSubmodules_def :
    maximalSubmodules R M = {N : Submodule R M | IsCoatom N} := by rfl

/-- Membership characterization for `maximalSubmodules`. -/
@[simp, grind =]
theorem mem_maximalSubmodules_iff {N : Submodule R M} :
    N ∈ maximalSubmodules R M ↔ IsCoatom N := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `maximalSubmodules`. -/
theorem top_notMem_maximalSubmodules : (⊤ : Submodule R M) ∉ maximalSubmodules R M :=
  fun h ↦ h.ne_top rfl

/-- Every member of `maximalSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_maximalSubmodules {N : Submodule R M} (hN : N ∈ maximalSubmodules R M) :
    N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `stronglyIrreducibleSubmodules`. -/
theorem stronglyIrreducibleSubmodules_def :
    stronglyIrreducibleSubmodules R M = {N : Submodule R M | InfPrime N} := by rfl

/-- Membership characterization for `stronglyIrreducibleSubmodules`. -/
@[simp, grind =]
theorem mem_stronglyIrreducibleSubmodules_iff {N : Submodule R M} :
    N ∈ stronglyIrreducibleSubmodules R M ↔ InfPrime N := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `stronglyIrreducibleSubmodules`. -/
theorem top_notMem_stronglyIrreducibleSubmodules :
    (⊤ : Submodule R M) ∉ stronglyIrreducibleSubmodules R M :=
  not_infPrime_top

/-- Every member of `stronglyIrreducibleSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_stronglyIrreducibleSubmodules {N : Submodule R M}
    (hN : N ∈ stronglyIrreducibleSubmodules R M) : N ≠ ⊤ :=
  hN.ne_top

/-- Definitional unfolding of `irreducibleSubmodules`. -/
theorem irreducibleSubmodules_def :
    irreducibleSubmodules R M = {N : Submodule R M | InfIrred N} := by rfl

/-- Membership characterization for `irreducibleSubmodules`. -/
@[simp, grind =]
theorem mem_irreducibleSubmodules_iff {N : Submodule R M} :
    N ∈ irreducibleSubmodules R M ↔ InfIrred N := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `irreducibleSubmodules`. -/
theorem top_notMem_irreducibleSubmodules : (⊤ : Submodule R M) ∉ irreducibleSubmodules R M :=
  not_infIrred_top

/-- Every member of `irreducibleSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_irreducibleSubmodules {N : Submodule R M}
    (hN : N ∈ irreducibleSubmodules R M) : N ≠ ⊤ :=
  hN.ne_top

/-- Definitional unfolding of `completelyIrreducibleSubmodules`. -/
theorem completelyIrreducibleSubmodules_def :
    completelyIrreducibleSubmodules R M =
      {N : Submodule R M | ∀ S : Set (Submodule R M), sInf S = N → N ∈ S} := by rfl

/-- Membership characterization for `completelyIrreducibleSubmodules`. -/
@[simp, grind =]
theorem mem_completelyIrreducibleSubmodules_iff {N : Submodule R M} :
    N ∈ completelyIrreducibleSubmodules R M ↔
      ∀ S : Set (Submodule R M), sInf S = N → N ∈ S := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `completelyIrreducibleSubmodules`. -/
theorem top_notMem_completelyIrreducibleSubmodules :
    (⊤ : Submodule R M) ∉ completelyIrreducibleSubmodules R M :=
  fun h ↦ h ∅ sInf_empty

/-- Every member of `completelyIrreducibleSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_completelyIrreducibleSubmodules {N : Submodule R M}
    (hN : N ∈ completelyIrreducibleSubmodules R M) : N ≠ ⊤ :=
  fun htop ↦ top_notMem_completelyIrreducibleSubmodules (htop ▸ hN)

/-- Definitional unfolding of `cyclicSubmodules`. -/
theorem cyclicSubmodules_def :
    cyclicSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ ∃ x : M, Submodule.span R {x} = N} := by
  rfl

/-- Membership characterization for `cyclicSubmodules`. -/
@[simp, grind =]
theorem mem_cyclicSubmodules_iff {N : Submodule R M} :
    N ∈ cyclicSubmodules R M ↔ N ≠ ⊤ ∧ ∃ x : M, Submodule.span R {x} = N := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `cyclicSubmodules`. -/
theorem top_notMem_cyclicSubmodules : (⊤ : Submodule R M) ∉ cyclicSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `cyclicSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_cyclicSubmodules {N : Submodule R M} (hN : N ∈ cyclicSubmodules R M) :
    N ≠ ⊤ := hN.1

/-- Definitional unfolding of `fgSubmodules`. -/
theorem fgSubmodules_def :
    fgSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ N.FG} := by rfl

/-- Membership characterization for `fgSubmodules`. -/
@[simp, grind =]
theorem mem_fgSubmodules_iff {N : Submodule R M} :
    N ∈ fgSubmodules R M ↔ N ≠ ⊤ ∧ N.FG := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `fgSubmodules`. -/
theorem top_notMem_fgSubmodules : (⊤ : Submodule R M) ∉ fgSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `fgSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_fgSubmodules {N : Submodule R M} (hN : N ∈ fgSubmodules R M) :
    N ≠ ⊤ := hN.1

/-- Definitional unfolding of `minimalSubmodules`. -/
theorem minimalSubmodules_def :
    minimalSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ IsAtom N} := by rfl

/-- Membership characterization for `minimalSubmodules`. -/
@[simp, grind =]
theorem mem_minimalSubmodules_iff {N : Submodule R M} :
    N ∈ minimalSubmodules R M ↔ N ≠ ⊤ ∧ IsAtom N := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `minimalSubmodules`. -/
theorem top_notMem_minimalSubmodules : (⊤ : Submodule R M) ∉ minimalSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `minimalSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_minimalSubmodules {N : Submodule R M} (hN : N ∈ minimalSubmodules R M) :
    N ≠ ⊤ := hN.1

/-- Every proper subtractive subsemimodule belongs to `properSubmodules`. -/
theorem subtractiveSubmodules_subset_properSubmodules :
    subtractiveSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_subtractiveSubmodules hN

/-- Every proper strong subsemimodule belongs to `properSubmodules`. -/
theorem strongSubmodules_subset_properSubmodules :
    strongSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_strongSubmodules hN

/-- Every maximal subsemimodule belongs to `properSubmodules`. -/
theorem maximalSubmodules_subset_properSubmodules :
    maximalSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_maximalSubmodules hN

/-- Every strongly irreducible subsemimodule belongs to `properSubmodules`. -/
theorem stronglyIrreducibleSubmodules_subset_properSubmodules :
    stronglyIrreducibleSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_stronglyIrreducibleSubmodules hN

/-- Every irreducible subsemimodule belongs to `properSubmodules`. -/
theorem irreducibleSubmodules_subset_properSubmodules :
    irreducibleSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_irreducibleSubmodules hN

/-- Every completely irreducible subsemimodule belongs to `properSubmodules`. -/
theorem completelyIrreducibleSubmodules_subset_properSubmodules :
    completelyIrreducibleSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_completelyIrreducibleSubmodules hN

/-- Every proper cyclic subsemimodule belongs to `properSubmodules`. -/
theorem cyclicSubmodules_subset_properSubmodules :
    cyclicSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_cyclicSubmodules hN

/-- Every proper finitely generated subsemimodule belongs to `properSubmodules`. -/
theorem fgSubmodules_subset_properSubmodules :
    fgSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_fgSubmodules hN

/-- Every proper minimal subsemimodule belongs to `properSubmodules`. -/
theorem minimalSubmodules_subset_properSubmodules :
    minimalSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_minimalSubmodules hN

/-- Every proper strong subsemimodule is subtractive. -/
theorem strongSubmodules_subset_subtractiveSubmodules :
    strongSubmodules R M ⊆ subtractiveSubmodules R M :=
  fun _ ⟨hne, h⟩ ↦ ⟨hne, h.isSubtractive⟩

/-- Every maximal subsemimodule is completely irreducible. -/
theorem maximalSubmodules_subset_completelyIrreducibleSubmodules :
    maximalSubmodules R M ⊆ completelyIrreducibleSubmodules R M := by
  intro N hN S hS
  by_contra hmem
  have htop : sInf S = ⊤ := sInf_eq_top.mpr fun K hK ↦
    hN.2 K (lt_of_le_of_ne (hS ▸ sInf_le hK) (fun heq ↦ hmem (heq ▸ hK)))
  exact hN.ne_top (hS.symm.trans htop)

/-- Every completely irreducible subsemimodule is irreducible. -/
theorem completelyIrreducibleSubmodules_subset_irreducibleSubmodules :
    completelyIrreducibleSubmodules R M ⊆ irreducibleSubmodules R M := by
  intro N hN
  by_contra hnot
  rw [mem_irreducibleSubmodules_iff, not_infIrred, isMax_iff_eq_top] at hnot
  rcases hnot with rfl | ⟨L, K, hLK, hNL, hNK⟩
  · exact top_notMem_completelyIrreducibleSubmodules hN
  · have hmem : N ∈ ({L, K} : Set (Submodule R M)) := hN {L, K} (by rw [sInf_pair, hLK])
    rcases hmem with rfl | rfl
    · exact hNL.ne rfl
    · exact hNK.ne rfl

/-- Every maximal subsemimodule is irreducible. -/
theorem maximalSubmodules_subset_irreducibleSubmodules :
    maximalSubmodules R M ⊆ irreducibleSubmodules R M :=
  maximalSubmodules_subset_completelyIrreducibleSubmodules.trans
    completelyIrreducibleSubmodules_subset_irreducibleSubmodules

/-- Every strongly irreducible subsemimodule is irreducible. -/
theorem stronglyIrreducibleSubmodules_subset_irreducibleSubmodules :
    stronglyIrreducibleSubmodules R M ⊆ irreducibleSubmodules R M :=
  fun _ h ↦ h.infIrred

/-- Every proper minimal subsemimodule is cyclic. -/
theorem minimalSubmodules_subset_cyclicSubmodules :
    minimalSubmodules R M ⊆ cyclicSubmodules R M := by
  rintro N ⟨hne, hN⟩
  have hx : ∃ x ∈ N, x ≠ (0 : M) := by
    by_contra h
    push Not at h
    exact hN.ne_bot (eq_bot_iff.mpr fun x hxN ↦ (Submodule.mem_bot R).mpr (h x hxN))
  obtain ⟨x, hxN, hx0⟩ := hx
  have hlt : ⊥ < Submodule.span R {x} :=
    bot_lt_iff_ne_bot.mpr fun hbot ↦
      hx0 ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_span_singleton_self x))
  have hle : Submodule.span R {x} ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN)
  exact ⟨hne, x, (hN.le_iff_eq hlt.ne').mp hle⟩

/-- Every proper cyclic subsemimodule is finitely generated. -/
theorem cyclicSubmodules_subset_fgSubmodules :
    cyclicSubmodules R M ⊆ fgSubmodules R M :=
  fun _ ⟨hne, x, hx⟩ ↦ ⟨hne, Submodule.fg_def.mpr ⟨{x}, Set.finite_singleton x, hx⟩⟩

end DistinguishedSemiring

section DistinguishedRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a ring, every proper submodule is subtractive. -/
theorem properSubmodules_subset_subtractiveSubmodules :
    properSubmodules R M ⊆ subtractiveSubmodules R M :=
  fun N hN ↦ ⟨hN, Submodule.instIsSubtractiveOfRing N⟩

/-- Over a ring, the class of proper subtractive submodules coincides with `properSubmodules`. -/
theorem subtractiveSubmodules_eq_properSubmodules :
    subtractiveSubmodules R M = properSubmodules R M :=
  Set.Subset.antisymm subtractiveSubmodules_subset_properSubmodules
    properSubmodules_subset_subtractiveSubmodules

end DistinguishedRing

/-! ### Distinguished classes of subsemimodules over a commutative semiring -/

/-- The class of prime subsemimodules of `M`. -/
def primeSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N.IsPrime}

/-- The class of primary subsemimodules of `M`. -/
def primarySubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N.IsPrimary}

/-- The class of weakly prime subsemimodules of `M`. -/
def weaklyPrimeSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N.IsWeaklyPrime}

/-- The class of primal subsemimodules of `M`. -/
def primalSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N.IsPrimal}

/-- The class of proper semiprime (prime-intersection) subsemimodules of `M`. -/
def semiprimeSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N ≠ ⊤ ∧ N.IsPrimeIntersection}

/-- The class of extraordinary subsemimodules of `M`. -/
def extraordinarySubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | N.IsExtraordinary}

/-- The class of minimal prime subsemimodules (simultaneously minimal and prime) of `M`. -/
def minimalPrimeSubmodules (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  {N | IsAtom N ∧ N.IsPrime}

section DistinguishedCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Definitional unfolding of `primeSubmodules`. -/
theorem primeSubmodules_def :
    primeSubmodules R M = {N : Submodule R M | N.IsPrime} := by rfl

/-- Membership characterization for `primeSubmodules`. -/
@[simp, grind =]
theorem mem_primeSubmodules_iff {N : Submodule R M} :
    N ∈ primeSubmodules R M ↔ N.IsPrime := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `primeSubmodules`. -/
theorem top_notMem_primeSubmodules : (⊤ : Submodule R M) ∉ primeSubmodules R M :=
  Submodule.not_isPrime_top

/-- Every member of `primeSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_primeSubmodules {N : Submodule R M} (hN : N ∈ primeSubmodules R M) :
    N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `primarySubmodules`. -/
theorem primarySubmodules_def :
    primarySubmodules R M = {N : Submodule R M | N.IsPrimary} := by rfl

/-- Membership characterization for `primarySubmodules`. -/
@[simp, grind =]
theorem mem_primarySubmodules_iff {N : Submodule R M} :
    N ∈ primarySubmodules R M ↔ N.IsPrimary := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `primarySubmodules`. -/
theorem top_notMem_primarySubmodules : (⊤ : Submodule R M) ∉ primarySubmodules R M :=
  Submodule.not_isPrimary_top

/-- Every member of `primarySubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_primarySubmodules {N : Submodule R M} (hN : N ∈ primarySubmodules R M) :
    N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `weaklyPrimeSubmodules`. -/
theorem weaklyPrimeSubmodules_def :
    weaklyPrimeSubmodules R M = {N : Submodule R M | N.IsWeaklyPrime} := by rfl

/-- Membership characterization for `weaklyPrimeSubmodules`. -/
@[simp, grind =]
theorem mem_weaklyPrimeSubmodules_iff {N : Submodule R M} :
    N ∈ weaklyPrimeSubmodules R M ↔ N.IsWeaklyPrime := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `weaklyPrimeSubmodules`. -/
theorem top_notMem_weaklyPrimeSubmodules : (⊤ : Submodule R M) ∉ weaklyPrimeSubmodules R M :=
  Submodule.not_isWeaklyPrime_top

/-- Every member of `weaklyPrimeSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_weaklyPrimeSubmodules {N : Submodule R M}
    (hN : N ∈ weaklyPrimeSubmodules R M) : N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `primalSubmodules`. -/
theorem primalSubmodules_def :
    primalSubmodules R M = {N : Submodule R M | N.IsPrimal} := by rfl

/-- Membership characterization for `primalSubmodules`. -/
@[simp, grind =]
theorem mem_primalSubmodules_iff {N : Submodule R M} :
    N ∈ primalSubmodules R M ↔ N.IsPrimal := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `primalSubmodules`. -/
theorem top_notMem_primalSubmodules : (⊤ : Submodule R M) ∉ primalSubmodules R M :=
  fun h ↦ h.ne_top rfl

/-- Every member of `primalSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_primalSubmodules {N : Submodule R M} (hN : N ∈ primalSubmodules R M) :
    N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `semiprimeSubmodules`. -/
theorem semiprimeSubmodules_def :
    semiprimeSubmodules R M = {N : Submodule R M | N ≠ ⊤ ∧ N.IsPrimeIntersection} := by rfl

/-- Membership characterization for `semiprimeSubmodules`. -/
@[simp, grind =]
theorem mem_semiprimeSubmodules_iff {N : Submodule R M} :
    N ∈ semiprimeSubmodules R M ↔ N ≠ ⊤ ∧ N.IsPrimeIntersection := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `semiprimeSubmodules`. -/
theorem top_notMem_semiprimeSubmodules : (⊤ : Submodule R M) ∉ semiprimeSubmodules R M :=
  fun h ↦ h.1 rfl

/-- Every member of `semiprimeSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_semiprimeSubmodules {N : Submodule R M} (hN : N ∈ semiprimeSubmodules R M) :
    N ≠ ⊤ := hN.1

/-- Definitional unfolding of `extraordinarySubmodules`. -/
theorem extraordinarySubmodules_def :
    extraordinarySubmodules R M = {N : Submodule R M | N.IsExtraordinary} := by rfl

/-- Membership characterization for `extraordinarySubmodules`. -/
@[simp, grind =]
theorem mem_extraordinarySubmodules_iff {N : Submodule R M} :
    N ∈ extraordinarySubmodules R M ↔ N.IsExtraordinary := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `extraordinarySubmodules`. -/
theorem top_notMem_extraordinarySubmodules : (⊤ : Submodule R M) ∉ extraordinarySubmodules R M :=
  fun h ↦ h.ne_top rfl

/-- Every member of `extraordinarySubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_extraordinarySubmodules {N : Submodule R M}
    (hN : N ∈ extraordinarySubmodules R M) : N ≠ ⊤ := hN.ne_top

/-- Definitional unfolding of `minimalPrimeSubmodules`. -/
theorem minimalPrimeSubmodules_def :
    minimalPrimeSubmodules R M = {N : Submodule R M | IsAtom N ∧ N.IsPrime} := by rfl

/-- Membership characterization for `minimalPrimeSubmodules`. -/
@[simp, grind =]
theorem mem_minimalPrimeSubmodules_iff {N : Submodule R M} :
    N ∈ minimalPrimeSubmodules R M ↔ IsAtom N ∧ N.IsPrime := Iff.rfl

/-- The improper subsemimodule `⊤` does not belong to `minimalPrimeSubmodules`. -/
theorem top_notMem_minimalPrimeSubmodules :
    (⊤ : Submodule R M) ∉ minimalPrimeSubmodules R M :=
  fun h ↦ Submodule.not_isPrime_top h.2

/-- Every member of `minimalPrimeSubmodules` is proper (`≠ ⊤`). -/
theorem ne_top_of_mem_minimalPrimeSubmodules {N : Submodule R M}
    (hN : N ∈ minimalPrimeSubmodules R M) : N ≠ ⊤ := hN.2.ne_top

/-- Every prime subsemimodule belongs to `properSubmodules`. -/
theorem primeSubmodules_subset_properSubmodules :
    primeSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_primeSubmodules hN

/-- Every primary subsemimodule belongs to `properSubmodules`. -/
theorem primarySubmodules_subset_properSubmodules :
    primarySubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_primarySubmodules hN

/-- Every weakly prime subsemimodule belongs to `properSubmodules`. -/
theorem weaklyPrimeSubmodules_subset_properSubmodules :
    weaklyPrimeSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_weaklyPrimeSubmodules hN

/-- Every primal subsemimodule belongs to `properSubmodules`. -/
theorem primalSubmodules_subset_properSubmodules :
    primalSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_primalSubmodules hN

/-- Every proper semiprime subsemimodule belongs to `properSubmodules`. -/
theorem semiprimeSubmodules_subset_properSubmodules :
    semiprimeSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_semiprimeSubmodules hN

/-- Every extraordinary subsemimodule belongs to `properSubmodules`. -/
theorem extraordinarySubmodules_subset_properSubmodules :
    extraordinarySubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_extraordinarySubmodules hN

/-- Every minimal prime subsemimodule belongs to `properSubmodules`. -/
theorem minimalPrimeSubmodules_subset_properSubmodules :
    minimalPrimeSubmodules R M ⊆ properSubmodules R M :=
  fun _ hN ↦ ne_top_of_mem_minimalPrimeSubmodules hN

/-- Every maximal subsemimodule over a commutative semiring is prime. -/
theorem maximalSubmodules_subset_primeSubmodules :
    maximalSubmodules R M ⊆ primeSubmodules R M :=
  fun _ h ↦ Submodule.IsPrime.of_isCoatom_semiring h

/-- Every minimal prime subsemimodule is prime. -/
theorem minimalPrimeSubmodules_subset_primeSubmodules :
    minimalPrimeSubmodules R M ⊆ primeSubmodules R M :=
  fun _ h ↦ h.2

/-- Every minimal prime subsemimodule is minimal (`∈ minimalSubmodules`). -/
theorem minimalPrimeSubmodules_subset_minimalSubmodules :
    minimalPrimeSubmodules R M ⊆ minimalSubmodules R M :=
  fun _ h ↦ ⟨h.2.ne_top, h.1⟩

/-- Every extraordinary subsemimodule is prime. -/
theorem extraordinarySubmodules_subset_primeSubmodules :
    extraordinarySubmodules R M ⊆ primeSubmodules R M :=
  fun _ h ↦ h.isPrime

/-- Every prime subsemimodule is primary. -/
theorem primeSubmodules_subset_primarySubmodules :
    primeSubmodules R M ⊆ primarySubmodules R M :=
  fun _ h ↦ h.isPrimary

/-- Every prime subsemimodule is weakly prime. -/
theorem primeSubmodules_subset_weaklyPrimeSubmodules :
    primeSubmodules R M ⊆ weaklyPrimeSubmodules R M :=
  fun _ h ↦ h.isWeaklyPrime

/-- Every primary subsemimodule is primal. -/
theorem primarySubmodules_subset_primalSubmodules :
    primarySubmodules R M ⊆ primalSubmodules R M :=
  fun _ h ↦ h.isPrimal

/-- Every prime subsemimodule is primal. -/
theorem primeSubmodules_subset_primalSubmodules :
    primeSubmodules R M ⊆ primalSubmodules R M :=
  fun _ h ↦ h.isPrimal

/-- Every prime subsemimodule is proper and a prime intersection (`∈ semiprimeSubmodules`). -/
theorem primeSubmodules_subset_semiprimeSubmodules :
    primeSubmodules R M ⊆ semiprimeSubmodules R M :=
  fun _ h ↦ ⟨h.ne_top, h.isPrimeIntersection⟩

/-- Every subsemimodule that is both strongly irreducible and prime is extraordinary. -/
theorem stronglyIrreducibleSubmodules_inter_primeSubmodules_subset_extraordinarySubmodules :
    stronglyIrreducibleSubmodules R M ∩ primeSubmodules R M ⊆ extraordinarySubmodules R M :=
  fun _ ⟨hinf, hP⟩ ↦ Submodule.isExtraordinary_of_infPrime_of_isPrime hinf hP

/-- Over a commutative semiring, membership in `completelyIrreducibleSubmodules` coincides with
`Submodule.IsCompletelyInfIrred`. -/
theorem mem_completelyIrreducibleSubmodules_iff_isCompletelyInfIrred {N : Submodule R M} :
    N ∈ completelyIrreducibleSubmodules R M ↔ N.IsCompletelyInfIrred :=
  Submodule.isCompletelyInfIrred_iff.symm

end DistinguishedCommSemiring

end Papers.arxiv_2303_00267
