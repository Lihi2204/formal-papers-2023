module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialEuclidean.Basis

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Structured Subspaces, Standard Pattern Bases, and Derived Distributions on `se(n)`

This module formalizes the structured matrix subspaces, special Euclidean pattern subspaces
$\mathcal{B}_\Lambda \subseteq \mathfrak{se}(n)$ with standard generator bases
$\mathcal{BS}_\Lambda$, the uniform interconnection cost matrix, the Kronecker-delta Lie bracket
identities on $\mathfrak{se}(n)$ generators, and the sequence of derived distributions
$\mathcal{D}^{(i)}$ converging to the generated Lie subalgebra $\overline{\mathcal{D}}$.

## Main declarations

* `Papers.arxiv_2310_00589.structuredMatrixSubspace`: structured matrix subspace of a matrix Lie
  subalgebra prescribed by an allowed support set $\Lambda$.
* `Papers.arxiv_2310_00589.SEPattern`, `Papers.arxiv_2310_00589.seBasisEntry`,
  `Papers.arxiv_2310_00589.IsUpperSEPattern`, `Papers.arxiv_2310_00589.upperSEPattern`:
  zero-nonzero patterns $\Lambda \subseteq \mathrm{Fin}\, n \times \mathrm{Fin}(n + 1)$ and their
  upper-triangular generator filtering.
* `Papers.arxiv_2310_00589.patternBasisSet`, `Papers.arxiv_2310_00589.patternSubspace`,
  `Papers.arxiv_2310_00589.PatternBasisIdx`, `Papers.arxiv_2310_00589.patternBasis`,
  `Papers.arxiv_2310_00589.mem_patternSubspace_iff`,
  `Papers.arxiv_2310_00589.finrank_patternSubspace`: standard basis $\mathcal{BS}_\Lambda$,
  spanned subspace $\mathcal{B}_\Lambda = \mathrm{span}(\mathcal{BS}_\Lambda)$, coordinate
  characterization, and dimension formula.
* `Papers.arxiv_2310_00589.structuredMatrixSubspace_eq_patternSubspace_of_symm`,
  `Papers.arxiv_2310_00589.literal_structuredSubspace_ne_span_basis_fin_two`: agreement between
  entrywise zero-patterns and $\mathrm{span}(\mathcal{BS}_\Lambda)$ under rotation-block symmetry,
  together with the asymmetric $n = 2$ counterexample.
* `Papers.arxiv_2310_00589.uniformCostMatrix`, `Papers.arxiv_2310_00589.kroneckerDelta`,
  `Papers.arxiv_2310_00589.bracket_seRotGenLie_eq_kroneckerDelta`,
  `Papers.arxiv_2310_00589.bracket_seRotGenLie_seTransGenLie_eq_kroneckerDelta`.
* `Papers.arxiv_2310_00589.derivedDistributionStep`,
  `Papers.arxiv_2310_00589.derivedDistribution`,
  `Papers.arxiv_2310_00589.derivedLieClosure`,
  `Papers.arxiv_2310_00589.iSup_derivedDistribution_eq_lieSpan`,
  `Papers.arxiv_2310_00589.lieSpan_toSubmodule_eq_of_derivedDistribution_eq_succ`.

## Source correspondence

Formalized from `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 2.2: `structuredMatrixSubspace`.
* Section 2.2--2.3:
  `SEPattern`, `patternBasisSet`, `patternSubspace`, `patternBasis`, `mem_patternSubspace_iff`,
  `finrank_patternSubspace`.
* Section 2.3: `uniformCostMatrix`,
  `sum_uniformCostMatrix_eq_card`.
* Section 2.4: `kroneckerDelta`, `bracket_seRotGenLie_eq_kroneckerDelta`,
  `bracket_seRotGenLie_seTransGenLie_eq_kroneckerDelta`,
  `derivedDistribution_span_seTransGenLie`.
* Section 2.4: `derivedDistributionStep`,
  `derivedDistribution`, `derivedLieClosure`, `derivedLieClosure_eq_lieSpan`,
  `iSup_derivedDistribution_eq_lieSpan`.

## Formalization Notes

1. In Section 2.3, Example 3.1, Example 3.2, and Problem 2, a
   pattern $\Lambda \subseteq \{1, \dots, n\} \times \{1, \dots, n + 1\}$ lists only upper
   generator positions $(i, j)$ with $i < j$ alongside translation entries $(k, n + 1)$, and
   defines $\mathcal{B}_\Lambda = \mathrm{span}(\mathcal{BS}_\Lambda)$. Because each rotation
   generator $\tilde{\Omega}_{ij}$ has $-1$ at $(j, i)$, the literal entrywise rule in Section 2.2
   forces $B(i, j) = -B(j, i) = 0$ whenever $(j, i) \notin \Lambda$; the two descriptions agree
   when the rotation support is symmetric (`structuredMatrixSubspace_eq_patternSubspace_of_symm`)
   and differ on asymmetric upper-triangular patterns
   (`literal_structuredSubspace_ne_span_basis_fin_two`).
2. In `\label{eq:derived-distribution}`, the symbol $\oplus$ denotes subspace sum $+$ (`⊔`) rather
   than internal direct sum, since Lie brackets of elements of $\mathcal{D}^{(i - 1)}$ can belong
   to $\mathcal{D}^{(i - 1)}$.
-/

public section

namespace Papers.arxiv_2310_00589

open Matrix LieAlgebra.SpecialEuclidean PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### General structured subspaces in a matrix Lie algebra -/

section StructuredMatrixSubspace

variable {N : ℕ}

/-- The linear subspace of a matrix Lie subalgebra `𝔤 ≤ gl_N(ℝ)` consisting of matrices whose
entries vanish outside a prescribed index pattern `Λ`. -/
def structuredMatrixSubspace (𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) : Submodule ℝ 𝔤 where
  carrier := {B : 𝔤 | ∀ i j : Fin N, (i, j) ∉ Λ → B.1 i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  smul_mem' c {X} hX i j hij := by simp [hX i j hij]

theorem structuredMatrixSubspace_def (𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ))
    (Λ : Set (Fin N × Fin N)) :
    (structuredMatrixSubspace 𝔤 Λ : Set 𝔤) =
      {B : 𝔤 | ∀ i j : Fin N, (i, j) ∉ Λ → B.1 i j = 0} := by
  rfl

@[simp, grind =]
theorem mem_structuredMatrixSubspace_iff {𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ)}
    {Λ : Set (Fin N × Fin N)} {B : 𝔤} :
    B ∈ structuredMatrixSubspace 𝔤 Λ ↔ ∀ i j : Fin N, (i, j) ∉ Λ → B.1 i j = 0 := by
  rfl

/-- Enlarging the allowed support `Λ` enlarges `structuredMatrixSubspace 𝔤 Λ`. -/
theorem structuredMatrixSubspace_mono (𝔤 : LieSubalgebra ℝ (Matrix (Fin N) (Fin N) ℝ)) :
    Monotone (structuredMatrixSubspace 𝔤) :=
  fun _ _ hΛ _ hB i j hij ↦ hB i j fun hmem ↦ hij (hΛ hmem)

end StructuredMatrixSubspace

/-! ### Special Euclidean patterns, standard generator bases, and spanned subspaces -/

section SEPattern

variable {n : ℕ}

/-- A zero-nonzero interconnection pattern `Λ ⊆ Fin n × Fin (n + 1)` for structured matrices in
`LieAlgebra.SpecialEuclidean.se n`. -/
abbrev SEPattern (n : ℕ) : Type :=
  Finset (Fin n × Fin (n + 1))

/-- The matrix coordinate position `(i, j) ∈ Fin n × Fin (n + 1)` associated to an index of the
standard basis `seBasis n` of `se n`. -/
def seBasisEntry : SEBasisIdx n → Fin n × Fin (n + 1)
  | Sum.inl p => (p.1.1, p.1.2.castSucc)
  | Sum.inr k => (k, Fin.last n)

@[simp, grind =]
theorem seBasisEntry_inl (p : {p : Fin n × Fin n // p.1 < p.2}) :
    seBasisEntry (Sum.inl p) = (p.1.1, p.1.2.castSucc) := by
  rfl

@[simp, grind =]
theorem seBasisEntry_inr (k : Fin n) :
    seBasisEntry (Sum.inr k) = (k, Fin.last n) := by
  rfl

/-- Every standard basis index maps to a strictly upper matrix coordinate `i.castSucc < j`. -/
theorem castSucc_fst_lt_snd_seBasisEntry (idx : SEBasisIdx n) :
    (seBasisEntry idx).1.castSucc < (seBasisEntry idx).2 := by
  rcases idx with ⟨⟨i, j⟩, hij⟩ | k
  · exact Fin.castSucc_lt_castSucc_iff.mpr hij
  · exact Fin.castSucc_lt_last k

/-- The coordinate map `seBasisEntry` from `SEBasisIdx n` into `Fin n × Fin (n + 1)` is
injective. -/
theorem seBasisEntry_injective : Function.Injective (@seBasisEntry n) := by
  rintro (⟨⟨i₁, j₁⟩, h₁⟩ | k₁) (⟨⟨i₂, j₂⟩, h₂⟩ | k₂) h
  · rw [seBasisEntry_inl, seBasisEntry_inl, Prod.mk.injEq, Fin.castSucc_inj] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · rw [seBasisEntry_inl, seBasisEntry_inr, Prod.mk.injEq] at h
    exact (Fin.castSucc_ne_last j₁ h.2).elim
  · rw [seBasisEntry_inr, seBasisEntry_inl, Prod.mk.injEq] at h
    exact (Fin.castSucc_ne_last j₂ h.2.symm).elim
  · rw [seBasisEntry_inr, seBasisEntry_inr, Prod.mk.injEq] at h
    exact congrArg Sum.inr h.1

/-- An `SEPattern n` is upper-triangular if every entry `(i, j) ∈ Λ` lies either in the last
translation column `j = Fin.last n` or strictly above the rotation diagonal (`j = j'.castSucc` with
`i < j'`). -/
def IsUpperSEPattern (Λ : SEPattern n) : Prop :=
  ∀ p ∈ Λ, p.2 = Fin.last n ∨ ∃ j' : Fin n, p.2 = j'.castSucc ∧ p.1 < j'

theorem isUpperSEPattern_def (Λ : SEPattern n) :
    IsUpperSEPattern Λ ↔
      ∀ p ∈ Λ, p.2 = Fin.last n ∨ ∃ j' : Fin n, p.2 = j'.castSucc ∧ p.1 < j' := by
  rfl

/-- Characterization of `IsUpperSEPattern Λ` via `p.1.castSucc < p.2` in `Fin (n + 1)`. -/
@[simp, grind =]
theorem isUpperSEPattern_iff_castSucc_lt {Λ : SEPattern n} :
    IsUpperSEPattern Λ ↔ ∀ p ∈ Λ, p.1.castSucc < p.2 := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rcases h p hp with hlast | ⟨j', hj', hij⟩
    · exact hlast ▸ Fin.castSucc_lt_last p.1
    · exact hj' ▸ Fin.castSucc_lt_castSucc_iff.mpr hij
  · have hlt := h p hp
    cases hp2 : p.2 using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j' =>
      rw [hp2, Fin.castSucc_lt_castSucc_iff] at hlt
      exact Or.inr ⟨j', rfl, hlt⟩

/-- The upper-triangular generator subpattern obtained by retaining entries `(i, j) ∈ Λ` with
`i.castSucc < j`. -/
def upperSEPattern (Λ : SEPattern n) : SEPattern n :=
  Λ.filter fun p ↦ p.1.castSucc < p.2

theorem upperSEPattern_def (Λ : SEPattern n) :
    upperSEPattern Λ = Λ.filter fun p ↦ p.1.castSucc < p.2 := by
  rfl

@[simp, grind =]
theorem mem_upperSEPattern_iff {Λ : SEPattern n} {p : Fin n × Fin (n + 1)} :
    p ∈ upperSEPattern Λ ↔ p ∈ Λ ∧ p.1.castSucc < p.2 := by
  exact Finset.mem_filter

theorem seBasisEntry_mem_upperSEPattern_iff {Λ : SEPattern n} {idx : SEBasisIdx n} :
    seBasisEntry idx ∈ upperSEPattern Λ ↔ seBasisEntry idx ∈ Λ := by
  simp [castSucc_fst_lt_snd_seBasisEntry]

/-- `upperSEPattern Λ` is always an upper-triangular `SEPattern`. -/
theorem isUpperSEPattern_upperSEPattern (Λ : SEPattern n) :
    IsUpperSEPattern (upperSEPattern Λ) :=
  isUpperSEPattern_iff_castSucc_lt.mpr fun _ hp ↦ (mem_upperSEPattern_iff.mp hp).2

theorem upperSEPattern_subset (Λ : SEPattern n) : upperSEPattern Λ ⊆ Λ :=
  Finset.filter_subset _ _

@[simp]
theorem upperSEPattern_eq_self_iff {Λ : SEPattern n} :
    upperSEPattern Λ = Λ ↔ IsUpperSEPattern Λ := by
  rw [upperSEPattern_def, Finset.filter_eq_self, isUpperSEPattern_iff_castSucc_lt]

/-- Any pattern failing `IsUpperSEPattern` has strictly larger cardinality than its
`upperSEPattern` reduction. -/
theorem card_upperSEPattern_lt_of_not_isUpperSEPattern {Λ : SEPattern n}
    (hΛ : ¬ IsUpperSEPattern Λ) :
    (upperSEPattern Λ).card < Λ.card :=
  Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨upperSEPattern_subset Λ, fun heq ↦ hΛ (upperSEPattern_eq_self_iff.mp heq)⟩

/-- Coordinate characterization of submodules spanned by a subset of the standard basis `seBasis n`
of `se n`. -/
theorem mem_span_seBasis_image_iff (S : Set (SEBasisIdx n)) (X : se n) :
    X ∈ Submodule.span ℝ (seBasis n '' S) ↔ ∀ idx ∉ S, (seBasis n).repr X idx = 0 := by
  constructor
  · intro hX idx hidx
    let φ : se n →ₗ[ℝ] ℝ := (Finsupp.lapply idx).comp (seBasis n).repr.toLinearMap
    have hker : Submodule.span ℝ (seBasis n '' S) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hne : idx ≠ j := fun h ↦ hidx (h ▸ hj)
      change (seBasis n).repr (seBasis n j) idx = 0
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
    exact hker hX
  · intro hcoord
    classical
    rw [← (seBasis n).sum_repr X]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    by_cases h : idx ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, h, rfl⟩)
    · simp [hcoord idx h]

/-- Membership of a standard basis element `seBasis n idx` in the span of `seBasis n '' S`. -/
theorem seBasis_mem_span_image_iff (S : Set (SEBasisIdx n)) (idx : SEBasisIdx n) :
    seBasis n idx ∈ Submodule.span ℝ (seBasis n '' S) ↔ idx ∈ S := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ Submodule.subset_span ⟨idx, h, rfl⟩⟩
  by_contra hnot
  have hzero := (mem_span_seBasis_image_iff S (seBasis n idx)).mp hmem idx hnot
  simp at hzero

/-- The standard generator set `BS_Λ ⊆ se n` associated to a pattern `Λ : SEPattern n`, consisting
of `seRotGenLie i j` for `i < j` with `(i, j.castSucc) ∈ Λ` and `seTransGenLie k` with
`(k, Fin.last n) ∈ Λ`. -/
def patternBasisSet (Λ : SEPattern n) : Set (se n) :=
  {X : se n | ∃ i j : Fin n, i < j ∧ (i, j.castSucc) ∈ Λ ∧ seRotGenLie i j = X} ∪
    {X : se n | ∃ k : Fin n, (k, Fin.last n) ∈ Λ ∧ seTransGenLie k = X}

theorem patternBasisSet_def (Λ : SEPattern n) :
    patternBasisSet Λ =
      {X : se n | ∃ i j : Fin n, i < j ∧ (i, j.castSucc) ∈ Λ ∧ seRotGenLie i j = X} ∪
        {X : se n | ∃ k : Fin n, (k, Fin.last n) ∈ Λ ∧ seTransGenLie k = X} := by
  rfl

/-- Identification of `patternBasisSet Λ` with the image of `{idx | seBasisEntry idx ∈ Λ}` under
`seBasis n`. -/
theorem patternBasisSet_eq_image_seBasis (Λ : SEPattern n) :
    patternBasisSet Λ = seBasis n '' {idx : SEBasisIdx n | seBasisEntry idx ∈ Λ} := by
  ext X
  constructor
  · rintro (⟨i, j, hij, hmem, rfl⟩ | ⟨k, hmem, rfl⟩)
    · exact ⟨Sum.inl ⟨(i, j), hij⟩, hmem, seBasis_inl ⟨(i, j), hij⟩⟩
    · exact ⟨Sum.inr k, hmem, seBasis_inr k⟩
  · rintro ⟨⟨⟨i, j⟩, hij⟩ | k, hmem, rfl⟩
    · exact Or.inl ⟨i, j, hij, hmem, (seBasis_inl ⟨(i, j), hij⟩).symm⟩
    · exact Or.inr ⟨k, hmem, (seBasis_inr k).symm⟩

@[simp]
theorem patternBasisSet_upperSEPattern (Λ : SEPattern n) :
    patternBasisSet (upperSEPattern Λ) = patternBasisSet Λ := by
  simp only [patternBasisSet_eq_image_seBasis, seBasisEntry_mem_upperSEPattern_iff]

/-- The structured subspace `B_Λ = span ℝ (BS_Λ) ≤ se n` associated to `Λ : SEPattern n`. -/
noncomputable def patternSubspace (Λ : SEPattern n) : Submodule ℝ (se n) :=
  Submodule.span ℝ (patternBasisSet Λ)

theorem patternSubspace_def (Λ : SEPattern n) :
    patternSubspace Λ = Submodule.span ℝ (patternBasisSet Λ) := by
  rfl

theorem patternSubspace_eq_span_seBasis (Λ : SEPattern n) :
    patternSubspace Λ =
      Submodule.span ℝ (seBasis n '' {idx : SEBasisIdx n | seBasisEntry idx ∈ Λ}) := by
  rw [patternSubspace_def, patternBasisSet_eq_image_seBasis]

@[simp]
theorem patternSubspace_upperSEPattern (Λ : SEPattern n) :
    patternSubspace (upperSEPattern Λ) = patternSubspace Λ := by
  rw [patternSubspace_def, patternBasisSet_upperSEPattern, ← patternSubspace_def]

/-- Monotonicity of `patternSubspace` with respect to pattern inclusion. -/
theorem patternSubspace_mono : Monotone (@patternSubspace n) := by
  intro Λ₁ Λ₂ hΛ
  rw [patternSubspace_eq_span_seBasis, patternSubspace_eq_span_seBasis]
  exact Submodule.span_mono (Set.image_mono fun _ h ↦ hΛ h)

/-- Entrywise characterization of membership in `patternSubspace Λ` on strictly upper rotation
entries and translation column entries. -/
@[grind =]
theorem mem_patternSubspace_iff {Λ : SEPattern n} {X : se n} :
    X ∈ patternSubspace Λ ↔
      (∀ i j : Fin n, i < j → (i, j.castSucc) ∉ Λ → X.1 i.castSucc j.castSucc = 0) ∧
        (∀ k : Fin n, (k, Fin.last n) ∉ Λ → X.1 k.castSucc (Fin.last n) = 0) := by
  rw [patternSubspace_eq_span_seBasis, mem_span_seBasis_image_iff]
  refine ⟨fun h ↦ ⟨fun i j hij hnot ↦ ?_, fun k hnot ↦ ?_⟩, fun ⟨hrot, htrans⟩ idx hnot ↦ ?_⟩
  · simpa using h (Sum.inl ⟨(i, j), hij⟩) hnot
  · simpa using h (Sum.inr k) hnot
  · rcases idx with ⟨⟨i, j⟩, hij⟩ | k
    · simpa using hrot i j hij hnot
    · simpa using htrans k hnot

@[simp]
theorem seRotGenLie_mem_patternSubspace_iff {Λ : SEPattern n} {i j : Fin n} (hij : i < j) :
    seRotGenLie i j ∈ patternSubspace Λ ↔ (i, j.castSucc) ∈ Λ := by
  rw [patternSubspace_eq_span_seBasis, ← seBasis_inl ⟨(i, j), hij⟩, seBasis_mem_span_image_iff]
  rfl

@[simp]
theorem seTransGenLie_mem_patternSubspace_iff {Λ : SEPattern n} {k : Fin n} :
    seTransGenLie k ∈ patternSubspace Λ ↔ (k, Fin.last n) ∈ Λ := by
  rw [patternSubspace_eq_span_seBasis, ← seBasis_inr k, seBasis_mem_span_image_iff]
  rfl

/-- Subtype of standard basis indices active in `Λ : SEPattern n`. -/
abbrev PatternBasisIdx (Λ : SEPattern n) : Type :=
  {idx : SEBasisIdx n // seBasisEntry idx ∈ Λ}

/-- Bijection between active basis indices `PatternBasisIdx Λ` and the upper-triangular entries
`upperSEPattern Λ`. -/
def patternBasisIdxEquivUpper (Λ : SEPattern n) :
    PatternBasisIdx Λ ≃ {p : Fin n × Fin (n + 1) // p ∈ upperSEPattern Λ} where
  toFun idx := ⟨seBasisEntry idx.1,
    mem_upperSEPattern_iff.mpr ⟨idx.2, castSucc_fst_lt_snd_seBasisEntry idx.1⟩⟩
  invFun p :=
    Fin.lastCases
      (motive := fun j ↦ (p.1.1, j) ∈ upperSEPattern Λ → PatternBasisIdx Λ)
      (fun hp ↦ ⟨Sum.inr p.1.1, (mem_upperSEPattern_iff.mp hp).1⟩)
      (fun j hp ↦ ⟨Sum.inl ⟨(p.1.1, j),
        Fin.castSucc_lt_castSucc_iff.mp (mem_upperSEPattern_iff.mp hp).2⟩,
        (mem_upperSEPattern_iff.mp hp).1⟩)
      p.1.2 p.2
  left_inv idx := by
    rcases idx with ⟨⟨⟨i, j⟩, hij⟩ | k, hmem⟩
    · apply Subtype.ext
      apply seBasisEntry_injective
      change seBasisEntry (Fin.lastCases
        (motive := fun j' ↦ (i, j') ∈ upperSEPattern Λ → PatternBasisIdx Λ)
        (fun hp ↦ ⟨Sum.inr i, (mem_upperSEPattern_iff.mp hp).1⟩)
        (fun j' hp ↦ ⟨Sum.inl ⟨(i, j'),
          Fin.castSucc_lt_castSucc_iff.mp (mem_upperSEPattern_iff.mp hp).2⟩,
          (mem_upperSEPattern_iff.mp hp).1⟩)
        j.castSucc _).1 = (i, j.castSucc)
      simp [Fin.lastCases_castSucc, seBasisEntry_inl]
    · apply Subtype.ext
      apply seBasisEntry_injective
      change seBasisEntry (Fin.lastCases
        (motive := fun j' ↦ (k, j') ∈ upperSEPattern Λ → PatternBasisIdx Λ)
        (fun hp ↦ ⟨Sum.inr k, (mem_upperSEPattern_iff.mp hp).1⟩)
        (fun j' hp ↦ ⟨Sum.inl ⟨(k, j'),
          Fin.castSucc_lt_castSucc_iff.mp (mem_upperSEPattern_iff.mp hp).2⟩,
          (mem_upperSEPattern_iff.mp hp).1⟩)
        (Fin.last n) _).1 = (k, Fin.last n)
      simp [Fin.lastCases_last, seBasisEntry_inr]
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hp⟩
    cases j using Fin.lastCases with
    | last => simp [Fin.lastCases_last, seBasisEntry_inr]
    | cast j' => simp [Fin.lastCases_castSucc, seBasisEntry_inl]

/-- Linear coordinate isomorphism identifying `patternSubspace Λ` with functions on
`PatternBasisIdx Λ`. -/
noncomputable def patternCoordEquiv (Λ : SEPattern n) :
    patternSubspace Λ ≃ₗ[ℝ] (PatternBasisIdx Λ → ℝ) where
  toFun X idx := (seBasis n).repr X.1 idx.1
  invFun f :=
    ⟨∑ idx : PatternBasisIdx Λ, f idx • seBasis n idx.1, by
      rw [patternSubspace_eq_span_seBasis]
      exact Submodule.sum_mem _ fun idx _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx.1, idx.2, rfl⟩)⟩
  left_inv X := by
    apply Subtype.ext
    have hX : (X : se n) ∈
        Submodule.span ℝ (seBasis n '' {idx : SEBasisIdx n | seBasisEntry idx ∈ Λ}) :=
      patternSubspace_eq_span_seBasis Λ ▸ X.2
    rw [mem_span_seBasis_image_iff] at hX
    let g : SEBasisIdx n → se n := fun idx ↦ (seBasis n).repr X.1 idx • seBasis n idx
    have hsub : (∑ idx : PatternBasisIdx Λ, g idx.1) = ∑ idx : SEBasisIdx n, g idx := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun idx ↦ seBasisEntry idx ∈ Λ)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) g]
      refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
      have hnotL : seBasisEntry idx ∉ Λ := fun hL ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
      simp [g, hX idx hnotL]
    exact hsub.trans ((seBasis n).sum_repr X.1)
  right_inv f := by
    ext idx
    let evalIdx : se n →ₗ[ℝ] ℝ := (Finsupp.lapply idx.1).comp (seBasis n).repr.toLinearMap
    change evalIdx (∑ j : PatternBasisIdx Λ, f j • seBasis n j.1) = f idx
    rw [map_sum, Finset.sum_eq_single idx]
    · simp [evalIdx]
    · intro j _ hne
      have hne1 : j.1 ≠ idx.1 := fun h ↦ hne (Subtype.ext h)
      simp [evalIdx, Module.Basis.repr_self, hne1]
    · exact fun habs ↦ (habs (Finset.mem_univ idx)).elim
  map_add' X Y := by ext idx; simp
  map_smul' c X := by ext idx; simp

@[simp]
theorem coe_patternCoordEquiv_symm (Λ : SEPattern n) (f : PatternBasisIdx Λ → ℝ) :
    ((patternCoordEquiv Λ).symm f : se n) =
      ∑ idx : PatternBasisIdx Λ, f idx • seBasis n idx.1 := by
  rfl

/-- The standard basis of `patternSubspace Λ` indexed by `PatternBasisIdx Λ`, obtained by
restricting `seBasis n` to active pattern entries. -/
noncomputable def patternBasis (Λ : SEPattern n) :
    Module.Basis (PatternBasisIdx Λ) ℝ (patternSubspace Λ) :=
  Module.Basis.ofEquivFun (patternCoordEquiv Λ)

@[simp]
theorem coe_patternBasis (Λ : SEPattern n) (idx : PatternBasisIdx Λ) :
    (patternBasis Λ idx : se n) = seBasis n idx.1 := by
  rw [patternBasis, Module.Basis.coe_ofEquivFun, coe_patternCoordEquiv_symm,
    Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    simp [Pi.single_eq_of_ne hne]
  · exact fun habs ↦ (habs (Finset.mem_univ idx)).elim

/-- The generator set `patternBasisSet Λ` is ℝ-linearly independent in `se n`. -/
theorem linearIndepOn_patternBasisSet (Λ : SEPattern n) :
    LinearIndepOn ℝ id (patternBasisSet Λ) := by
  rw [patternBasisSet_eq_image_seBasis, Set.image_eq_range]
  exact ((seBasis n).linearIndependent.comp Subtype.val Subtype.val_injective).linearIndepOn_id

/-- For every `Λ : SEPattern n`, the dimension of `patternSubspace Λ` equals the cardinality of
`upperSEPattern Λ`. -/
theorem finrank_patternSubspace_eq_card_upperSEPattern (Λ : SEPattern n) :
    Module.finrank ℝ (patternSubspace Λ) = (upperSEPattern Λ).card := by
  rw [Module.finrank_eq_card_basis (patternBasis Λ),
    Fintype.card_congr (patternBasisIdxEquivUpper Λ), Fintype.card_coe]

/-- When `Λ` is an upper-triangular pattern (`IsUpperSEPattern Λ`), the dimension of
`patternSubspace Λ` equals `Λ.card`. -/
theorem finrank_patternSubspace {Λ : SEPattern n} (hΛ : IsUpperSEPattern Λ) :
    Module.finrank ℝ (patternSubspace Λ) = Λ.card := by
  rw [finrank_patternSubspace_eq_card_upperSEPattern, upperSEPattern_eq_self_iff.mpr hΛ]

end SEPattern

/-! ### Relationship between entrywise zero-patterns and `patternSubspace` -/

section EntrywiseComparison

variable {n : ℕ}

/-- Embedding of `Λ : SEPattern n` as a literal subset of `Fin (n + 1) × Fin (n + 1)` via
`(i, j) ↦ (i.castSucc, j)`. -/
def sePatternToMatrixSet (Λ : SEPattern n) : Set (Fin (n + 1) × Fin (n + 1)) :=
  {q | ∃ p ∈ Λ, (p.1.castSucc, p.2) = q}

@[simp, grind =]
theorem castSucc_mem_sePatternToMatrixSet_iff {Λ : SEPattern n} {i : Fin n} {j : Fin (n + 1)} :
    (i.castSucc, j) ∈ sePatternToMatrixSet Λ ↔ (i, j) ∈ Λ := by
  refine ⟨?_, fun h ↦ ⟨(i, j), h, rfl⟩⟩
  rintro ⟨⟨i', j'⟩, hp, heq⟩
  rw [Prod.mk.injEq, Fin.castSucc_inj] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact hp

@[simp]
theorem last_notMem_sePatternToMatrixSet (Λ : SEPattern n) (j : Fin (n + 1)) :
    (Fin.last n, j) ∉ sePatternToMatrixSet Λ := by
  rintro ⟨⟨i, _⟩, _, heq⟩
  exact Fin.castSucc_ne_last i (Prod.mk.injEq _ _ _ _ |>.mp heq).1

private lemma skew_entry_se (X : se n) (i j : Fin n) :
    X.1 j.castSucc i.castSucc = -X.1 i.castSucc j.castSucc := by
  have hso : (seRotBlock X.1)ᵀ = -seRotBlock X.1 :=
    (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ (seRotBlock X.1)).mp X.2.1
  simpa [Matrix.transpose_apply, seRotBlock_apply] using congrFun (congrFun hso i) j

private lemma diag_entry_se (X : se n) (i : Fin n) :
    X.1 i.castSucc i.castSucc = 0 := by
  linarith [skew_entry_se X i i]

/-- For any matrix pattern `Λ_full` agreeing with `Λ` on the first `n` rows, the literal entrywise
structured subspace is contained in `patternSubspace Λ`. -/
theorem structuredMatrixSubspace_le_patternSubspace {Λ_full : Set (Fin (n + 1) × Fin (n + 1))}
    {Λ : SEPattern n}
    (hmatch : ∀ (i : Fin n) (j : Fin (n + 1)), (i, j) ∈ Λ ↔ (i.castSucc, j) ∈ Λ_full) :
    structuredMatrixSubspace (se n) Λ_full ≤ patternSubspace Λ := by
  intro X hX
  rw [mem_patternSubspace_iff]
  exact ⟨fun i j _ hnot ↦ hX i.castSucc j.castSucc (mt (hmatch i j.castSucc).mpr hnot),
    fun k hnot ↦ hX k.castSucc (Fin.last n) (mt (hmatch k (Fin.last n)).mpr hnot)⟩

/-- If `Λ_full ⊆ Fin (n + 1) × Fin (n + 1)` matches `Λ : SEPattern n` on the first `n` rows and is
symmetric on the top-left `n × n` rotation block, then `structuredMatrixSubspace (se n) Λ_full`
coincides with `patternSubspace Λ`. -/
theorem structuredMatrixSubspace_eq_patternSubspace_of_symm
    {Λ_full : Set (Fin (n + 1) × Fin (n + 1))} {Λ : SEPattern n}
    (hmatch : ∀ (i : Fin n) (j : Fin (n + 1)), (i, j) ∈ Λ ↔ (i.castSucc, j) ∈ Λ_full)
    (hsymm : ∀ i j : Fin n,
      (i.castSucc, j.castSucc) ∈ Λ_full ↔ (j.castSucc, i.castSucc) ∈ Λ_full) :
    structuredMatrixSubspace (se n) Λ_full = patternSubspace Λ := by
  apply le_antisymm (structuredMatrixSubspace_le_patternSubspace hmatch)
  intro X hX a b hab
  rw [mem_patternSubspace_iff] at hX
  cases a using Fin.lastCases with
  | last => exact X.2.2 b
  | cast i =>
    cases b using Fin.lastCases with
    | last => exact hX.2 i (mt (hmatch i (Fin.last n)).mp hab)
    | cast j =>
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hX.1 i j hij (mt (hmatch i j.castSucc).mp hab)
      · exact diag_entry_se X i
      · have hab' : (j.castSucc, i.castSucc) ∉ Λ_full := mt (hsymm j i).mp hab
        rw [skew_entry_se X j i, hX.1 j i hji (mt (hmatch j i.castSucc).mp hab'), neg_zero]

/-- On `se 2`, the asymmetric upper-triangular pattern `Λ = {(0, 1)}` causes the literal entrywise
subspace `structuredMatrixSubspace (se 2) (sePatternToMatrixSet Λ)` to exclude `seRotGenLie 0 1`
and strictly disagree with `patternSubspace Λ`. -/
theorem literal_structuredSubspace_ne_span_basis_fin_two :
    let Λ : SEPattern 2 := {(0, (1 : Fin 2).castSucc)}
    seRotGenLie (0 : Fin 2) (1 : Fin 2) ∈ patternSubspace Λ ∧
      seRotGenLie (0 : Fin 2) (1 : Fin 2) ∉
        structuredMatrixSubspace (se 2) (sePatternToMatrixSet Λ) ∧
      structuredMatrixSubspace (se 2) (sePatternToMatrixSet Λ) ≠ patternSubspace Λ := by
  dsimp only
  let Λ : SEPattern 2 := {(0, (1 : Fin 2).castSucc)}
  have hmem : seRotGenLie (0 : Fin 2) (1 : Fin 2) ∈ patternSubspace Λ := by
    rw [seRotGenLie_mem_patternSubspace_iff (by decide : (0 : Fin 2) < 1)]
    exact Finset.mem_singleton_self _
  have hnotmem : seRotGenLie (0 : Fin 2) (1 : Fin 2) ∉
      structuredMatrixSubspace (se 2) (sePatternToMatrixSet Λ) := by
    intro hcontra
    have hnotL : ((1 : Fin 2).castSucc, (0 : Fin 2).castSucc) ∉ sePatternToMatrixSet Λ := by
      rw [castSucc_mem_sePatternToMatrixSet_iff]
      decide
    have hval := hcontra (1 : Fin 2).castSucc (0 : Fin 2).castSucc hnotL
    have heval : (seRotGenLie (0 : Fin 2) (1 : Fin 2)).1
        (1 : Fin 2).castSucc (0 : Fin 2).castSucc = -1 := by
      rw [coe_seRotGenLie, seRotGenMat_def, affineLieMatrix_castSucc_castSucc, seRotGen_apply]
      norm_num
    linarith
  exact ⟨hmem, hnotmem, fun heq ↦ hnotmem (heq ▸ hmem)⟩

end EntrywiseComparison

/-! ### Uniform interconnection cost matrix -/

section UniformCost

variable {n : ℕ}

/-- The `(n + 1) × (n + 1)` uniform cost matrix assigning unit cost `1` to off-diagonal entries in
rows `0, ..., n - 1` and `0` on the diagonal and last row. -/
def uniformCostMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ i ≠ Fin.last n then 1 else 0

theorem uniformCostMatrix_def (n : ℕ) :
    uniformCostMatrix n = Matrix.of fun i j ↦ if i ≠ j ∧ i ≠ Fin.last n then 1 else 0 := by
  rfl

@[simp, grind =]
theorem uniformCostMatrix_apply (i j : Fin (n + 1)) :
    uniformCostMatrix n i j = if i ≠ j ∧ i ≠ Fin.last n then 1 else 0 := by
  rfl

theorem uniformCostMatrix_diag (i : Fin (n + 1)) :
    uniformCostMatrix n i i = 0 := by
  simp

theorem uniformCostMatrix_last_row (j : Fin (n + 1)) :
    uniformCostMatrix n (Fin.last n) j = 0 := by
  simp

/-- For any upper-triangular pattern `Λ`, summing `uniformCostMatrix n` over `Λ` recovers the
pattern cardinality `Λ.card`. -/
theorem sum_uniformCostMatrix_eq_card {Λ : SEPattern n} (hΛ : IsUpperSEPattern Λ) :
    (∑ p ∈ Λ, uniformCostMatrix n p.1.castSucc p.2) = (Λ.card : ℝ) := by
  rw [isUpperSEPattern_iff_castSucc_lt] at hΛ
  have hterm : ∀ p ∈ Λ, uniformCostMatrix n p.1.castSucc p.2 = 1 := fun p hp ↦ by
    simp [ne_of_lt (hΛ p hp), Fin.castSucc_ne_last]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

end UniformCost

/-! ### Kronecker-delta Lie bracket identities and derived distributions -/

section DerivedDistributions

/-- Real-valued Kronecker delta indicator on a type with decidable equality. -/
def kroneckerDelta {α : Type*} [DecidableEq α] (i j : α) : ℝ :=
  if i = j then 1 else 0

theorem kroneckerDelta_def {α : Type*} [DecidableEq α] (i j : α) :
    kroneckerDelta i j = if i = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem kroneckerDelta_self {α : Type*} [DecidableEq α] (i : α) :
    kroneckerDelta i i = 1 := by
  simp [kroneckerDelta]

theorem kroneckerDelta_of_ne {α : Type*} [DecidableEq α] {i j : α} (h : i ≠ j) :
    kroneckerDelta i j = 0 := by
  simp [kroneckerDelta, h]

@[simp]
theorem kroneckerDelta_smul {α M : Type*} [DecidableEq α] [AddCommMonoid M] [Module ℝ M]
    (i j : α) (x : M) :
    kroneckerDelta i j • x = if i = j then x else 0 := by
  by_cases h : i = j <;> simp [kroneckerDelta, h]

/-- Kronecker-delta expansion of the Lie bracket of two infinitesimal rotation generators in
`se n`. -/
theorem bracket_seRotGenLie_eq_kroneckerDelta {n : ℕ} (i j k l : Fin n) :
    ⁅seRotGenLie i j, seRotGenLie k l⁆ =
      kroneckerDelta j k • seRotGenLie i l + kroneckerDelta i l • seRotGenLie j k +
        kroneckerDelta j l • seRotGenLie k i + kroneckerDelta i k • seRotGenLie l j := by
  simp only [kroneckerDelta_smul, bracket_seRotGenLie]

/-- Kronecker-delta expansion of the mixed Lie bracket of a rotation generator and a translation
generator in `se n`. -/
theorem bracket_seRotGenLie_seTransGenLie_eq_kroneckerDelta {n : ℕ} (i j k : Fin n) :
    ⁅seRotGenLie i j, seTransGenLie k⁆ =
      kroneckerDelta j k • seTransGenLie i - kroneckerDelta i k • seTransGenLie j := by
  simp only [kroneckerDelta_smul, bracket_seRotGenLie_seTransGenLie]

section GeneralLieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- One-step derived distribution `D ⊔ span ℝ {⁅X, Y⁆ | X, Y ∈ D}` of a subspace `D` of a real Lie
algebra `L`. -/
noncomputable def derivedDistributionStep (D : Submodule ℝ L) : Submodule ℝ L :=
  D ⊔ Submodule.span ℝ {Z : L | ∃ X ∈ D, ∃ Y ∈ D, ⁅X, Y⁆ = Z}

theorem derivedDistributionStep_def (D : Submodule ℝ L) :
    derivedDistributionStep D =
      D ⊔ Submodule.span ℝ {Z : L | ∃ X ∈ D, ∃ Y ∈ D, ⁅X, Y⁆ = Z} := by
  rfl

theorem le_derivedDistributionStep (D : Submodule ℝ L) :
    D ≤ derivedDistributionStep D :=
  le_sup_left

theorem lie_mem_derivedDistributionStep {D : Submodule ℝ L} {X Y : L}
    (hX : X ∈ D) (hY : Y ∈ D) :
    ⁅X, Y⁆ ∈ derivedDistributionStep D :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩)

theorem derivedDistributionStep_mono : Monotone (@derivedDistributionStep L _ _) := by
  intro D₁ D₂ hD
  refine sup_le (hD.trans le_sup_left) (le_trans (Submodule.span_mono ?_) le_sup_right)
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  exact ⟨X, hD hX, Y, hD hY, rfl⟩

/-- The `i`-th derived distribution `D^{(i)}` of an initial subspace `D₀ ≤ L`, defined recursively
by `D^{(0)} = D₀` and `D^{(i + 1)} = derivedDistributionStep D^{(i)}`. -/
noncomputable def derivedDistribution (D₀ : Submodule ℝ L) : ℕ → Submodule ℝ L
  | 0 => D₀
  | i + 1 => derivedDistributionStep (derivedDistribution D₀ i)

@[simp]
theorem derivedDistribution_zero (D₀ : Submodule ℝ L) :
    derivedDistribution D₀ 0 = D₀ := by
  rfl

@[simp]
theorem derivedDistribution_succ (D₀ : Submodule ℝ L) (i : ℕ) :
    derivedDistribution D₀ (i + 1) = derivedDistributionStep (derivedDistribution D₀ i) := by
  rfl

theorem lie_mem_derivedDistribution_succ {D₀ : Submodule ℝ L} {i : ℕ} {X Y : L}
    (hX : X ∈ derivedDistribution D₀ i) (hY : Y ∈ derivedDistribution D₀ i) :
    ⁅X, Y⁆ ∈ derivedDistribution D₀ (i + 1) :=
  lie_mem_derivedDistributionStep hX hY

/-- The sequence of derived distributions `i ↦ derivedDistribution D₀ i` is monotone increasing. -/
theorem derivedDistribution_mono (D₀ : Submodule ℝ L) :
    Monotone (derivedDistribution D₀) :=
  monotone_nat_of_le_succ fun i ↦ le_derivedDistributionStep (derivedDistribution D₀ i)

/-- Every derived distribution `derivedDistribution D₀ i` is contained in the Lie subalgebra
generated by `D₀`. -/
theorem derivedDistribution_le_lieSpan (D₀ : Submodule ℝ L) (i : ℕ) :
    derivedDistribution D₀ i ≤ (LieSubalgebra.lieSpan ℝ L (D₀ : Set L)).toSubmodule := by
  induction i with
  | zero => exact fun x hx ↦ LieSubalgebra.subset_lieSpan hx
  | succ i ih =>
    rw [derivedDistribution_succ, derivedDistributionStep_def]
    refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    exact (LieSubalgebra.lieSpan ℝ L (D₀ : Set L)).lie_mem (ih hX) (ih hY)

/-- The Lie subalgebra `D̄` obtained as the increasing union (supremum) of all derived
distributions `derivedDistribution D₀ i`. -/
noncomputable def derivedLieClosure (D₀ : Submodule ℝ L) : LieSubalgebra ℝ L where
  toSubmodule := ⨆ i : ℕ, derivedDistribution D₀ i
  lie_mem' {X Y} hX hY := by
    have hdir := (derivedDistribution_mono D₀).directed_le
    change X ∈ ⨆ i : ℕ, derivedDistribution D₀ i at hX
    change Y ∈ ⨆ i : ℕ, derivedDistribution D₀ i at hY
    change ⁅X, Y⁆ ∈ ⨆ i : ℕ, derivedDistribution D₀ i
    rw [Submodule.mem_iSup_of_directed _ hdir] at hX hY ⊢
    rcases hX with ⟨i, hi⟩
    rcases hY with ⟨j, hj⟩
    exact ⟨max i j + 1, lie_mem_derivedDistribution_succ
      (derivedDistribution_mono D₀ (le_max_left i j) hi)
      (derivedDistribution_mono D₀ (le_max_right i j) hj)⟩

@[simp]
theorem toSubmodule_derivedLieClosure (D₀ : Submodule ℝ L) :
    (derivedLieClosure D₀).toSubmodule = ⨆ i : ℕ, derivedDistribution D₀ i := by
  rfl

theorem mem_derivedLieClosure_iff {D₀ : Submodule ℝ L} {X : L} :
    X ∈ derivedLieClosure D₀ ↔ ∃ i : ℕ, X ∈ derivedDistribution D₀ i :=
  Submodule.mem_iSup_of_directed _ (derivedDistribution_mono D₀).directed_le

/-- The Lie closure `derivedLieClosure D₀` constructed via derived distributions equals
`LieSubalgebra.lieSpan ℝ L D₀`. -/
theorem derivedLieClosure_eq_lieSpan (D₀ : Submodule ℝ L) :
    derivedLieClosure D₀ = LieSubalgebra.lieSpan ℝ L (D₀ : Set L) := by
  apply le_antisymm
  · rw [← LieSubalgebra.toSubmodule_le_toSubmodule, toSubmodule_derivedLieClosure]
    exact iSup_le (derivedDistribution_le_lieSpan D₀)
  · rw [LieSubalgebra.lieSpan_le]
    exact fun _ hx ↦ mem_derivedLieClosure_iff.mpr ⟨0, hx⟩

/-- The supremum of all derived distributions `⨆ i, derivedDistribution D₀ i` equals the underlying
submodule of `LieSubalgebra.lieSpan ℝ L D₀`. -/
theorem iSup_derivedDistribution_eq_lieSpan (D₀ : Submodule ℝ L) :
    (⨆ i : ℕ, derivedDistribution D₀ i) =
      (LieSubalgebra.lieSpan ℝ L (D₀ : Set L)).toSubmodule := by
  rw [← toSubmodule_derivedLieClosure, derivedLieClosure_eq_lieSpan]

private lemma derivedDistribution_add_eq_of_eq_succ {D₀ : Submodule ℝ L} {k : ℕ}
    (hstab : derivedDistribution D₀ k = derivedDistribution D₀ (k + 1)) (d : ℕ) :
    derivedDistribution D₀ (k + d) = derivedDistribution D₀ k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, derivedDistribution_succ, ih, ← derivedDistribution_succ, hstab]

/-- If `derivedDistribution D₀` stabilizes at step `k` (`D^{(k)} = D^{(k + 1)}`), then
`derivedDistribution D₀ m = derivedDistribution D₀ k` for all `m ≥ k`. -/
theorem derivedDistribution_eq_of_le_of_eq_succ {D₀ : Submodule ℝ L} {k m : ℕ}
    (hstab : derivedDistribution D₀ k = derivedDistribution D₀ (k + 1)) (hkm : k ≤ m) :
    derivedDistribution D₀ m = derivedDistribution D₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact derivedDistribution_add_eq_of_eq_succ hstab d

/-- If `derivedDistribution D₀ k = derivedDistribution D₀ (k + 1)`, then the generated Lie
subalgebra `LieSubalgebra.lieSpan ℝ L D₀` already equals `derivedDistribution D₀ k` as a
submodule. -/
theorem lieSpan_toSubmodule_eq_of_derivedDistribution_eq_succ {D₀ : Submodule ℝ L} {k : ℕ}
    (hstab : derivedDistribution D₀ k = derivedDistribution D₀ (k + 1)) :
    (LieSubalgebra.lieSpan ℝ L (D₀ : Set L)).toSubmodule = derivedDistribution D₀ k := by
  rw [← iSup_derivedDistribution_eq_lieSpan]
  refine le_antisymm (iSup_le fun i ↦ ?_) (le_iSup (derivedDistribution D₀) k)
  rcases le_or_gt i k with hik | hki
  · exact derivedDistribution_mono D₀ hik
  · rw [derivedDistribution_eq_of_le_of_eq_succ hstab (Nat.le_of_lt hki)]

end GeneralLieAlgebra

/-- Because pure translation generators commute pairwise (`[E_{i(n+1)}, E_{j(n+1)}] = 0`), any
subspace spanned by translation generators in `se n` has constant derived distributions. -/
theorem derivedDistribution_span_seTransGenLie {n : ℕ} (T : Set (Fin n)) (i : ℕ) :
    derivedDistribution (Submodule.span ℝ (seTransGenLie '' T)) i =
      Submodule.span ℝ (seTransGenLie '' T) := by
  let D₀ : Submodule ℝ (se n) := Submodule.span ℝ (seTransGenLie '' T)
  have hstep : derivedDistribution D₀ 0 = derivedDistribution D₀ 1 := by
    apply le_antisymm (le_derivedDistributionStep D₀)
    rw [derivedDistributionStep_def]
    refine sup_le le_rfl (Submodule.span_le.mpr ?_)
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    have hcomm : ∀ a ∈ seTransGenLie '' T, ∀ Z ∈ D₀, ⁅a, Z⁆ = 0 := by
      rintro _ ⟨p, _, rfl⟩ Z hZ
      have hle : D₀ ≤ LinearMap.ker (LieAlgebra.ad ℝ (se n) (seTransGenLie p)) := by
        rw [Submodule.span_le]
        rintro _ ⟨q, _, rfl⟩
        simp [LieAlgebra.ad_apply]
      exact hle hZ
    let φ : se n →ₗ[ℝ] se n :=
      { toFun := fun Z ↦ ⁅Z, Y⁆
        map_add' := fun a b ↦ add_lie a b Y
        map_smul' := fun c a ↦ smul_lie c a Y }
    have hleX : D₀ ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr fun a ha ↦ hcomm a ha Y hY
    have hzero : ⁅X, Y⁆ = 0 := hleX hX
    exact hzero ▸ D₀.zero_mem
  simpa [D₀] using derivedDistribution_eq_of_le_of_eq_succ hstep (Nat.zero_le i)

end DerivedDistributions

end Papers.arxiv_2310_00589
