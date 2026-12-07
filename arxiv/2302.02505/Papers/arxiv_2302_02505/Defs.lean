module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v2), https://arxiv.org/abs/2302.02505v2. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BoxPartition.Basic
public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.Basic
public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.PrefixSum
public import PaperLib.RingTheory.Groebner.InitialIdealDim

/-!
# Definitions for Strongly Stable and Totally Symmetric Partitions and Artinian Monomial Ideals

Core mathematical definitions and foundational API for Seth Ireland's paper
*A Bijection Between Strongly Stable and Totally Symmetric Partitions* (`arXiv:2302.02505v2`),
built directly on `MultidimYoungDiagram`, `MvPolynomial`, `IsDescStronglyStable`,
`IsSymmetricIdeal`, and `ringKrullDim`.

## Main declarations

- **Partition collections and counts**:
  - `Papers.arxiv_2302_02505.partitionSet`, `Papers.arxiv_2302_02505.PartitionBox`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionSet`,
    `Papers.arxiv_2302_02505.StronglyStablePartitionBox`,
    `Papers.arxiv_2302_02505.totallySymmetricPartitionSet`,
    `Papers.arxiv_2302_02505.TotallySymmetricPartitionBox`.
  - `Papers.arxiv_2302_02505.stronglyStableCount`,
    `Papers.arxiv_2302_02505.totallySymmetricCount`,
    `Papers.arxiv_2302_02505.stronglyStableCount_eq_card_box`,
    `Papers.arxiv_2302_02505.totallySymmetricCount_eq_card_box`.
- **Artinian monomial ideal collections**:
  - `Papers.arxiv_2302_02505.isPurePower`,
    `Papers.arxiv_2302_02505.isPurePower_iff_exists_single`,
    `Papers.arxiv_2302_02505.isArtinianIdeal`,
    `Papers.arxiv_2302_02505.isArtinianIdeal_iff_forall_exists_purePower`.
  - `Papers.arxiv_2302_02505.artinianMonomialIdealSet`,
    `Papers.arxiv_2302_02505.mem_artinianMonomialIdealSet_iff`,
    `Papers.arxiv_2302_02505.stronglyStableIdealSet`,
    `Papers.arxiv_2302_02505.symmetricIdealSet`.
- **Minimal monotone generating sets**:
  - `Papers.arxiv_2302_02505.monotoneExponents`,
    `Papers.arxiv_2302_02505.increasingGenSet`,
    `Papers.arxiv_2302_02505.IncreasingGenFinset`.

## Source correspondence

Corresponds to the principal collections and definitions of
`main.tex` (`arXiv:2302.02505v2`):
- Section 2 (lines 127, 174, 206): $\mathcal{P}_d(n)$, $\tilde{\mathcal{B}}_d(n)$,
  $\tilde{\mathcal{T}}_d(n)$ (`partitionSet`, `stronglyStablePartitionSet`,
  `totallySymmetricPartitionSet`).
- Section 3 (lines 324–340): pure powers, Artinian ideals, $\mathcal{A}_d(n)$, $\mathcal{B}_d(n)$,
  $\mathcal{T}_d(n)$ (`isPurePower`, `isArtinianIdeal`,
  `isArtinianIdeal_iff_forall_exists_purePower`, `artinianMonomialIdealSet`,
  `stronglyStableIdealSet`, `symmetricIdealSet`).
- Section 5 (line 443): $F_d$ and $\mathcal{F}_d(n)$ (`monotoneExponents`, `increasingGenSet`,
  `IncreasingGenFinset`).
- Section 6 (lines 642–650): $B_d(n)$ and $T_d(n)$ (`stronglyStableCount`,
  `totallySymmetricCount`, `stronglyStableCount_eq_card_box`, `totallySymmetricCount_eq_card_box`).

## Formalization Notes

None in the definitions formalized here.
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### 1. Partition sets and box enumeration counts -/

section PartitionSets

open MultidimYoungDiagram

/-- The set $\mathcal{P}_d(n)$ of $d$-dimensional partitions whose minimal bounding hypercube box
has side length $n$. -/
@[expose]
def partitionSet (d n : ℕ) : Set (MultidimYoungDiagram d) :=
  {P | P.HasMinBoxSide n}

/-- Definitional unfolding of `partitionSet`. -/
theorem partitionSet_def (d n : ℕ) :
    partitionSet d n = {P : MultidimYoungDiagram d | P.HasMinBoxSide n} := rfl

@[simp, grind =]
theorem mem_partitionSet_iff {d n : ℕ} {P : MultidimYoungDiagram d} :
    P ∈ partitionSet d n ↔ P.HasMinBoxSide n := Iff.rfl

/-- Subtype of $d$-dimensional partitions with minimal bounding-box side length $n$. -/
abbrev PartitionBox (d n : ℕ) : Type :=
  {P : MultidimYoungDiagram d // P ∈ partitionSet d n}

/-- Constructive `Fintype` instance on `PartitionBox d n`. -/
scoped instance instFintypePartitionBox (d n : ℕ) : Fintype (PartitionBox d n) :=
  Fintype.ofEquiv {P : MultidimYoungDiagram d // P.HasMinBoxSide n}
    (Equiv.subtypeEquivRight fun _ ↦ mem_partitionSet_iff.symm)

/-- The set $\tilde{\mathcal{B}}_d(n)$ of $d$-dimensional strongly stable partitions with minimal
bounding-box side length $n$. -/
@[expose]
def stronglyStablePartitionSet (d n : ℕ) : Set (MultidimYoungDiagram d) :=
  {P | P ∈ partitionSet d n ∧ P.IsStronglyStable}

/-- Definitional unfolding of `stronglyStablePartitionSet`. -/
theorem stronglyStablePartitionSet_def (d n : ℕ) :
    stronglyStablePartitionSet d n =
      {P : MultidimYoungDiagram d | P ∈ partitionSet d n ∧ P.IsStronglyStable} := rfl

@[simp, grind =]
theorem mem_stronglyStablePartitionSet_iff {d n : ℕ} {P : MultidimYoungDiagram d} :
    P ∈ stronglyStablePartitionSet d n ↔ P.HasMinBoxSide n ∧ P.IsStronglyStable := Iff.rfl

/-- Subtype of $d$-dimensional strongly stable partitions with minimal bounding-box side
length $n$. -/
abbrev StronglyStablePartitionBox (d n : ℕ) : Type :=
  {P : MultidimYoungDiagram d // P ∈ stronglyStablePartitionSet d n}

/-- Constructive `Fintype` instance on `StronglyStablePartitionBox d n`. -/
scoped instance instFintypeStronglyStablePartitionBox (d n : ℕ) :
    Fintype (StronglyStablePartitionBox d n) :=
  Fintype.ofEquiv {P : MultidimYoungDiagram d // P.HasMinBoxSide n ∧ P.IsStronglyStable}
    (Equiv.subtypeEquivRight fun _ ↦ mem_stronglyStablePartitionSet_iff.symm)

/-- The set $\tilde{\mathcal{T}}_d(n)$ of $d$-dimensional totally symmetric partitions with minimal
bounding-box side length $n$. -/
@[expose]
def totallySymmetricPartitionSet (d n : ℕ) : Set (MultidimYoungDiagram d) :=
  {P | P ∈ partitionSet d n ∧ P.IsTotallySymmetric}

/-- Definitional unfolding of `totallySymmetricPartitionSet`. -/
theorem totallySymmetricPartitionSet_def (d n : ℕ) :
    totallySymmetricPartitionSet d n =
      {P : MultidimYoungDiagram d | P ∈ partitionSet d n ∧ P.IsTotallySymmetric} := rfl

@[simp, grind =]
theorem mem_totallySymmetricPartitionSet_iff {d n : ℕ} {P : MultidimYoungDiagram d} :
    P ∈ totallySymmetricPartitionSet d n ↔ P.HasMinBoxSide n ∧ P.IsTotallySymmetric := Iff.rfl

/-- Subtype of $d$-dimensional totally symmetric partitions with minimal bounding-box side
length $n$. -/
abbrev TotallySymmetricPartitionBox (d n : ℕ) : Type :=
  {P : MultidimYoungDiagram d // P ∈ totallySymmetricPartitionSet d n}

/-- Constructive `Fintype` instance on `TotallySymmetricPartitionBox d n`. -/
scoped instance instFintypeTotallySymmetricPartitionBox (d n : ℕ) :
    Fintype (TotallySymmetricPartitionBox d n) :=
  Fintype.ofEquiv {P : MultidimYoungDiagram d // P.HasMinBoxSide n ∧ P.IsTotallySymmetric}
    (Equiv.subtypeEquivRight fun _ ↦ mem_totallySymmetricPartitionSet_iff.symm)

end PartitionSets

section Counts

open MultidimYoungDiagram

/-- The number $B_d(n) = \sum_{k=0}^n |\tilde{\mathcal{B}}_d(k)|$ of $d$-dimensional strongly
stable partitions fitting inside an $n \times \cdots \times n$ hypercube box. -/
def stronglyStableCount (d n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Fintype.card (StronglyStablePartitionBox d k)

/-- Definitional unfolding of `stronglyStableCount`. -/
theorem stronglyStableCount_def (d n : ℕ) :
    stronglyStableCount d n =
      ∑ k ∈ Finset.range (n + 1), Fintype.card (StronglyStablePartitionBox d k) := by
  rfl

/-- The number $T_d(n) = \sum_{k=0}^n |\tilde{\mathcal{T}}_d(k)|$ of $d$-dimensional totally
symmetric partitions fitting inside an $n \times \cdots \times n$ hypercube box. -/
def totallySymmetricCount (d n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Fintype.card (TotallySymmetricPartitionBox d k)

/-- Definitional unfolding of `totallySymmetricCount`. -/
theorem totallySymmetricCount_def (d n : ℕ) :
    totallySymmetricCount d n =
      ∑ k ∈ Finset.range (n + 1), Fintype.card (TotallySymmetricPartitionBox d k) := by
  rfl

/-- `stronglyStableCount d n` equals the cardinality of strongly stable $d$-dimensional diagrams
inside the $n$-box `BoxMultidimDiagram d n`. -/
theorem stronglyStableCount_eq_card_box (d n : ℕ) :
    stronglyStableCount d n =
      Fintype.card {D : BoxMultidimDiagram d n // D.1.IsStronglyStable} := by
  rw [card_boxMultidimDiagram_filter_eq_sum IsStronglyStable n, stronglyStableCount_def]
  exact Finset.sum_congr rfl fun k _ ↦
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_stronglyStablePartitionSet_iff)

/-- `totallySymmetricCount d n` equals the cardinality of totally symmetric $d$-dimensional
diagrams inside the $n$-box `BoxMultidimDiagram d n`. -/
theorem totallySymmetricCount_eq_card_box (d n : ℕ) :
    totallySymmetricCount d n =
      Fintype.card {D : BoxMultidimDiagram d n // D.1.IsTotallySymmetric} := by
  rw [card_boxMultidimDiagram_filter_eq_sum IsTotallySymmetric n, totallySymmetricCount_def]
  exact Finset.sum_congr rfl fun k _ ↦
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_totallySymmetricPartitionSet_iff)

end Counts

/-! ### 2. Pure powers and Artinian monomial ideal sets -/

section PurePower

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- An exponent vector $\alpha \in \mathbb{N}^d$ is a *pure power* of variable $j$ if
$\alpha_i = 0$ for all $i \neq j$. -/
@[expose]
def isPurePower {d : ℕ} (α : Fin d →₀ ℕ) (j : Fin d) : Prop :=
  ∀ i : Fin d, i ≠ j → α i = 0

/-- Definitional unfolding of `isPurePower`. -/
theorem isPurePower_def {d : ℕ} (α : Fin d →₀ ℕ) (j : Fin d) :
    isPurePower α j = ∀ i : Fin d, i ≠ j → α i = 0 := rfl

@[simp, grind =]
theorem isPurePower_iff {d : ℕ} {α : Fin d →₀ ℕ} {j : Fin d} :
    isPurePower α j ↔ ∀ i : Fin d, i ≠ j → α i = 0 := Iff.rfl

/-- An exponent vector $\alpha$ is a pure power of $j$ if and only if $\alpha = k e_j$ for some
$k \in \mathbb{N}$. -/
theorem isPurePower_iff_exists_single {d : ℕ} {α : Fin d →₀ ℕ} {j : Fin d} :
    isPurePower α j ↔ ∃ k : ℕ, α = Finsupp.single j k := by
  refine ⟨fun h ↦ ⟨α j, Finsupp.ext fun i ↦ ?_⟩, fun ⟨k, hα⟩ i hi ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp
    · rw [Finsupp.single_eq_of_ne hij]
      exact h i hij
  · rw [hα, Finsupp.single_eq_of_ne hi]

/-- Every pure-power single-coordinate vector `Finsupp.single j k` satisfies `isPurePower · j`. -/
theorem isPurePower_single {d : ℕ} (j : Fin d) (k : ℕ) :
    isPurePower (Finsupp.single j k) j :=
  isPurePower_iff_exists_single.mpr ⟨k, rfl⟩

end PurePower

section ArtinianIdeals

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- An ideal $I \subset K[x_0, \dots, x_{d-1}]$ is *Artinian* if the quotient ring
$K[x_0, \dots, x_{d-1}] / I$ has Krull dimension $0$. -/
@[expose]
def isArtinianIdeal {d : ℕ} {K : Type*} [Field K] (I : Ideal (MvPolynomial (Fin d) K)) : Prop :=
  ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = 0

/-- Definitional unfolding of `isArtinianIdeal`. -/
theorem isArtinianIdeal_def {d : ℕ} {K : Type*} [Field K] (I : Ideal (MvPolynomial (Fin d) K)) :
    isArtinianIdeal I = (ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = 0) := rfl

@[simp, grind =]
theorem isArtinianIdeal_iff {d : ℕ} {K : Type*} [Field K] {I : Ideal (MvPolynomial (Fin d) K)} :
    isArtinianIdeal I ↔ ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = 0 := Iff.rfl

/-- Combinatorial characterization of Artinian monomial ideals over a field $K$: a monomial ideal
$I \subset K[x_0, \dots, x_{d-1}]$ is Artinian if and only if $I \neq \top$ and $I$ contains a
positive pure power $x_j^k$ ($k > 0$) of every variable $j$. -/
theorem isArtinianIdeal_iff_forall_exists_purePower {d : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) :
    isArtinianIdeal I ↔ I ≠ ⊤ ∧ ∀ j : Fin d, ∃ k : ℕ, 0 < k ∧ X j ^ k ∈ I := by
  have hdim :
      ringKrullDim (MvPolynomial (Fin d) K ⧸ I) =
        ⨆ (S : Finset (Fin d))
          (_ : ∀ α : Fin d →₀ ℕ, (α.support : Set (Fin d)) ⊆ S → monomial α (1 : K) ∉ I),
          (S.card : WithBot ℕ∞) :=
    ringKrullDim_quotient_eq_iSup_of_monomial fun _ hp α hα ↦ hI.mem_iff.mp hp α hα
  rw [isArtinianIdeal_iff, hdim]
  constructor
  · intro h0
    have htop : I ≠ ⊤ := by
      intro hEq
      have hbot :
          (⨆ (S : Finset (Fin d))
            (_ : ∀ α : Fin d →₀ ℕ, (α.support : Set (Fin d)) ⊆ S → monomial α (1 : K) ∉ I),
            (S.card : WithBot ℕ∞)) = ⊥ := by
        refine le_antisymm (iSup₂_le fun S hS ↦ ?_) bot_le
        exfalso
        refine hS 0 (by simp) ?_
        rw [hEq]
        exact Submodule.mem_top
      rw [hbot] at h0
      exact WithBot.bot_ne_coe h0
    refine ⟨htop, fun j ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hS : ∀ α : Fin d →₀ ℕ,
        (α.support : Set (Fin d)) ⊆ ({j} : Finset (Fin d)) → monomial α (1 : K) ∉ I := by
      intro α hα hmem
      have hpure : isPurePower α j := fun i hij ↦ by
        by_contra hne
        have hi : i ∈ ({j} : Finset (Fin d)) := hα (Finsupp.mem_support_iff.mpr hne)
        exact hij (Finset.mem_singleton.mp hi)
      obtain ⟨k, rfl⟩ := isPurePower_iff_exists_single.mp hpure
      rw [← X_pow_eq_monomial] at hmem
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [pow_zero] at hmem
        exact htop ((Ideal.eq_top_iff_one I).mpr hmem)
      · exact hno k hk hmem
    have hle : (({j} : Finset (Fin d)).card : WithBot ℕ∞) ≤ 0 :=
      h0 ▸ le_iSup₂_of_le ({j} : Finset (Fin d)) hS le_rfl
    simp only [Finset.card_singleton, Nat.cast_one] at hle
    exact absurd hle (by decide)
  · rintro ⟨htop, hpure⟩
    refine le_antisymm (iSup₂_le fun S hS ↦ ?_) ?_
    · have hSempty : S = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
        obtain ⟨k, hk, hpow⟩ := hpure j
        refine hS (Finsupp.single j k) ?_ (by rwa [← X_pow_eq_monomial])
        intro i hi
        have hij : i = j := by
          rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
          by_contra hne
          exact hi (Finsupp.single_eq_of_ne hne)
        subst hij
        exact hj
      simp [hSempty]
    · have hS0 : ∀ α : Fin d →₀ ℕ,
          (α.support : Set (Fin d)) ⊆ (∅ : Finset (Fin d)) → monomial α (1 : K) ∉ I := by
        intro α hα hmem
        have hα0 : α = 0 := Finsupp.ext fun i ↦ by
          by_contra hne
          simpa using hα (Finsupp.mem_support_iff.mpr hne)
        rw [hα0, ← one_def] at hmem
        exact htop ((Ideal.eq_top_iff_one I).mpr hmem)
      exact le_iSup₂_of_le (∅ : Finset (Fin d)) hS0 (by simp)

/-- The set $\mathcal{A}_d(n)$ of Artinian monomial ideals in $K[x_0, \dots, x_{d-1}]$ whose
minimal pure-power generators all have degree at most $n$, with at least one pure power of
degree $n$ among the minimal monomial generators. -/
@[expose]
def artinianMonomialIdealSet (K : Type*) [Field K] (d n : ℕ) :
    Set (Ideal (MvPolynomial (Fin d) K)) :=
  {I | IsMonomialIdeal I ∧ isArtinianIdeal I ∧
    (∀ j : Fin d, ∀ k : ℕ, Finsupp.single j k ∈ minimalMonomialExponents I → k ≤ n) ∧
    ∃ j : Fin d, Finsupp.single j n ∈ minimalMonomialExponents I}

/-- Definitional unfolding of `artinianMonomialIdealSet`. -/
theorem artinianMonomialIdealSet_def (K : Type*) [Field K] (d n : ℕ) :
    artinianMonomialIdealSet K d n =
      {I | IsMonomialIdeal I ∧ isArtinianIdeal I ∧
        (∀ j : Fin d, ∀ k : ℕ, Finsupp.single j k ∈ minimalMonomialExponents I → k ≤ n) ∧
        ∃ j : Fin d, Finsupp.single j n ∈ minimalMonomialExponents I} := rfl

/-- Characterization of membership in $\mathcal{A}_d(n)$ for $n > 0$: a monomial ideal $I$ belongs
to `artinianMonomialIdealSet K d n` if and only if $x_j^n \in I$ for every $j$ and some
$x_j^n$ is a minimal monomial generator of $I$. -/
theorem mem_artinianMonomialIdealSet_iff {K : Type*} [Field K] {d n : ℕ} (hn : 0 < n)
    {I : Ideal (MvPolynomial (Fin d) K)} :
    I ∈ artinianMonomialIdealSet K d n ↔
      IsMonomialIdeal I ∧ (∀ j : Fin d, X j ^ n ∈ I) ∧
        ∃ j : Fin d, Finsupp.single j n ∈ minimalMonomialExponents I := by
  constructor
  · rintro ⟨hM, hArt, hle, hex⟩
    refine ⟨hM, fun j ↦ ?_, hex⟩
    obtain ⟨_, hpure⟩ := (isArtinianIdeal_iff_forall_exists_purePower hM).mp hArt
    obtain ⟨k, _, hpow⟩ := hpure j
    have hmemU : Finsupp.single j k ∈ monomialUpperSet I := by
      rw [mem_monomialUpperSet_iff, ← X_pow_eq_monomial]
      exact hpow
    obtain ⟨α, hαmin, hαle⟩ := exists_minimalMonomialExponents_le hmemU
    have hpureα : isPurePower α j := fun i hij ↦
      Nat.eq_zero_of_le_zero ((hαle i).trans (by rw [Finsupp.single_eq_of_ne hij]))
    obtain ⟨m, rfl⟩ := isPurePower_iff_exists_single.mp hpureα
    have hmn : m ≤ n := hle j m hαmin
    rw [X_pow_eq_monomial]
    exact monomial_one_mem_of_le (Finsupp.single_mono hmn) hαmin.prop
  · rintro ⟨hM, hpow, ⟨j₀, hj₀⟩⟩
    have htop : I ≠ ⊤ := by
      intro hEq
      have h0mem : (0 : Fin d →₀ ℕ) ∈ monomialUpperSet I := by
        rw [mem_monomialUpperSet_iff, hEq]
        exact Submodule.mem_top
      have heq0 : (0 : Fin d →₀ ℕ) = Finsupp.single j₀ n := hj₀.eq_of_le h0mem bot_le
      have hval := DFunLike.congr_fun heq0 j₀
      simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at hval
      omega
    have hArt : isArtinianIdeal I :=
      (isArtinianIdeal_iff_forall_exists_purePower hM).mpr ⟨htop, fun j ↦ ⟨n, hn, hpow j⟩⟩
    refine ⟨hM, hArt, fun j k hjk ↦ ?_, ⟨j₀, hj₀⟩⟩
    by_contra hgt
    push Not at hgt
    have hmemU : Finsupp.single j n ∈ monomialUpperSet I := by
      rw [mem_monomialUpperSet_iff, ← X_pow_eq_monomial]
      exact hpow j
    have heq := hjk.eq_of_le hmemU (Finsupp.single_mono hgt.le)
    have hval := DFunLike.congr_fun heq j
    simp only [Finsupp.single_eq_same] at hval
    omega

/-- The set $\mathcal{B}_d(n)$ of descending strongly stable ideals in $\mathcal{A}_d(n)$. -/
@[expose]
def stronglyStableIdealSet (K : Type*) [Field K] (d n : ℕ) :
    Set (Ideal (MvPolynomial (Fin d) K)) :=
  {I | I ∈ artinianMonomialIdealSet K d n ∧ IsDescStronglyStable I}

/-- Definitional unfolding of `stronglyStableIdealSet`. -/
theorem stronglyStableIdealSet_def (K : Type*) [Field K] (d n : ℕ) :
    stronglyStableIdealSet K d n =
      {I | I ∈ artinianMonomialIdealSet K d n ∧ IsDescStronglyStable I} := rfl

@[simp, grind =]
theorem mem_stronglyStableIdealSet_iff {K : Type*} [Field K] {d n : ℕ}
    {I : Ideal (MvPolynomial (Fin d) K)} :
    I ∈ stronglyStableIdealSet K d n ↔
      I ∈ artinianMonomialIdealSet K d n ∧ IsDescStronglyStable I := Iff.rfl

/-- The set $\mathcal{T}_d(n)$ of symmetric monomial ideals in $\mathcal{A}_d(n)$. -/
@[expose]
def symmetricIdealSet (K : Type*) [Field K] (d n : ℕ) :
    Set (Ideal (MvPolynomial (Fin d) K)) :=
  {I | I ∈ artinianMonomialIdealSet K d n ∧ IsSymmetricIdeal I}

/-- Definitional unfolding of `symmetricIdealSet`. -/
theorem symmetricIdealSet_def (K : Type*) [Field K] (d n : ℕ) :
    symmetricIdealSet K d n =
      {I | I ∈ artinianMonomialIdealSet K d n ∧ IsSymmetricIdeal I} := rfl

@[simp, grind =]
theorem mem_symmetricIdealSet_iff {K : Type*} [Field K] {d n : ℕ}
    {I : Ideal (MvPolynomial (Fin d) K)} :
    I ∈ symmetricIdealSet K d n ↔
      I ∈ artinianMonomialIdealSet K d n ∧ IsSymmetricIdeal I := Iff.rfl

end ArtinianIdeals

/-! ### 3. Minimal monotone generating sets $\mathcal{F}_d(n)$ -/

section MonotoneGenerators

open PaperLib MvPolynomial PaperLib.MvPolynomial

/-- The set $F_d$ of weakly increasing (monotone) exponent vectors in $\mathbb{N}^d$. -/
@[expose]
def monotoneExponents (d : ℕ) : Set (Fin d →₀ ℕ) :=
  {α | Monotone (α : Fin d → ℕ)}

/-- Definitional unfolding of `monotoneExponents`. -/
theorem monotoneExponents_def (d : ℕ) :
    monotoneExponents d = {α : Fin d →₀ ℕ | Monotone (α : Fin d → ℕ)} := rfl

@[simp, grind =]
theorem mem_monotoneExponents_iff {d : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ monotoneExponents d ↔ Monotone (α : Fin d → ℕ) := Iff.rfl

/-- The set $\mathcal{F}_d(n)$ of finite antichains of monotone exponent vectors in $[0, n]^d$
(with $d > 0$) containing the pure power $n e_{d-1}$. -/
@[expose]
def increasingGenSet (d n : ℕ) : Set (Finset (Fin d →₀ ℕ)) :=
  {S | 0 < d ∧ (S : Set (Fin d →₀ ℕ)) ⊆ monotoneExponents d ∧
    IsAntichain (· ≤ ·) (S : Set (Fin d →₀ ℕ)) ∧
    (∀ h : 0 < d, Finsupp.single ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ n ∈ S) ∧
    ∀ α ∈ S, ∀ j : Fin d, α j ≤ n}

/-- Definitional unfolding of `increasingGenSet`. -/
theorem increasingGenSet_def (d n : ℕ) :
    increasingGenSet d n =
      {S : Finset (Fin d →₀ ℕ) | 0 < d ∧ (S : Set (Fin d →₀ ℕ)) ⊆ monotoneExponents d ∧
        IsAntichain (· ≤ ·) (S : Set (Fin d →₀ ℕ)) ∧
        (∀ h : 0 < d, Finsupp.single ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ n ∈ S) ∧
        ∀ α ∈ S, ∀ j : Fin d, α j ≤ n} := rfl

@[simp, grind =]
theorem mem_increasingGenSet_iff {d n : ℕ} {S : Finset (Fin d →₀ ℕ)} :
    S ∈ increasingGenSet d n ↔
      0 < d ∧ (S : Set (Fin d →₀ ℕ)) ⊆ monotoneExponents d ∧
        IsAntichain (· ≤ ·) (S : Set (Fin d →₀ ℕ)) ∧
        (∀ h : 0 < d, Finsupp.single ⟨d - 1, Nat.sub_lt h Nat.one_pos⟩ n ∈ S) ∧
        ∀ α ∈ S, ∀ j : Fin d, α j ≤ n := Iff.rfl

/-- Subtype of finite antichains in $\mathcal{F}_d(n)$. -/
abbrev IncreasingGenFinset (d n : ℕ) : Type :=
  {S : Finset (Fin d →₀ ℕ) // S ∈ increasingGenSet d n}

/-- `Fintype` instance on `IncreasingGenFinset d n`, embedding into the powerset
of `[0, n]^d`. -/
noncomputable scoped instance instFintypeIncreasingGenFinset (d n : ℕ) :
    Fintype (IncreasingGenFinset d n) := by
  let box : Finset (Fin d →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  let f : IncreasingGenFinset d n → {T : Finset (Fin d →₀ ℕ) // T ∈ box.powerset} :=
    fun S ↦ ⟨S.1, Finset.mem_powerset.mpr fun α hα ↦ by
      refine Finset.mem_map.mpr ⟨(α : Fin d → ℕ), ?_, Finsupp.equivFunOnFinite.symm_apply_apply α⟩
      exact Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (S.2.2.2.2.2 α hα j))⟩
  exact Fintype.ofInjective f fun S₁ S₂ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)

end MonotoneGenerators

end Papers.arxiv_2302_02505
