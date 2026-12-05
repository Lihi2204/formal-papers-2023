module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Zixuan Xu, "Essential Covers of the Hypercube require many Hyperplanes",
arXiv:2310.05775, https://arxiv.org/abs/2310.05775 (DOI: 10.1017/s0963548324000257). Original
paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_05775/README.md. -/

public import PaperLib.Combinatorics.SignCube
public import PaperLib.Probability.Combinatorics.MagnitudeSpread

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Structured Matrix Decomposition for Hyperplane Covers of the Sign Hypercube

This module formalizes the structured matrix decomposition predicate
`SignCube.HasStructuredDecomposition` and the greedy column-elimination proof that every
`k × n` real matrix with `n ≥ 2`, row support sizes at most `2 * k`, and
`k ≤ 10^(-2) * n^(2/3) / (log n)^(2/3)` admits such a decomposition, together with its
specialization to essential covers of the sign hypercube $\{\pm 1\}^n$ and a concrete
non-vacuity witness on a sparse `2 × 1000000` matrix.

## Main declarations

- `SignCube.HasStructuredDecomposition`, `SignCube.hasStructuredDecomposition_def`,
  `SignCube.hasStructuredDecomposition_iff`, and projection accessors
  `SignCube.HasStructuredDecomposition.disjoint_K₁_K₂`, `disjoint_K₁_K₃`, `disjoint_K₂_K₃`,
  `union_K_eq_univ`, `disjoint_N₁_N₂`, `union_N_eq_univ`, `N₁_nonempty`, `K₁_N₁_zero`,
  `exists_rescaled_K₂`, `K₃_magnitudes`.
- `SignCube.exists_structuredDecomposition_of_rowSupport_le`: general decomposition theorem for
  matrices with `2 ≤ n`, row supports of size at most `2 * k`, and
  `k ≤ 10^(-2) * n^(2/3) / (log n)^(2/3)`.
- `SignCube.exists_structuredDecomposition_of_isEssentialCover`: matrix decomposition proposition
  for essential covers of $\{\pm 1\}^n$.
- `SignCube.exists_structuredDecomposition_witness`: concrete `2 × 1000000` non-vacuity witness
  instantiating `SignCube.exists_structuredDecomposition_of_rowSupport_le`.

## Source correspondence

Formalizes Proposition `\label{prop:decomposition}` (`outline.tex`)
and Section `\label{sec:decompose}` (`decompose.tex`):

- `SignCube.HasStructuredDecomposition`,
  `SignCube.exists_structuredDecomposition_of_isEssentialCover`:
  `\label{prop:decomposition}`, deduced from the general row-support formulation
  `SignCube.exists_structuredDecomposition_of_rowSupport_le` via
  `SignCube.card_rowSupport_le_two_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SignCube

open PaperLib

/-! ### Structured Matrix Decomposition Predicate and API -/

section Predicate

/-- A structured decomposition of a `k × n` real matrix `V` into a row partition
`K₁ ⊔ K₂ ⊔ K₃ = Finset.univ` and a column partition `N₁ ⊔ N₂ = Finset.univ` with `N₁` nonempty
such that: (1) every entry in `K₁ × N₁` is `0`; (2) the rows in `K₂` restricted to `N₁` can be
rescaled by nonzero scalars to a matrix `V'` with unit `ℓ₂`-norm rows and column `ℓ₁`-norms at most
`(60 * Real.log n) ^ (-(1 / 2 : ℝ))`; and (3) every row in `K₃` restricted to `N₁` has at least
`Nat.ceil (10 * Real.log n)` distinct base-10 magnitudes. -/
def HasStructuredDecomposition {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (K₁ K₂ K₃ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)) : Prop :=
  Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧ K₁ ∪ K₂ ∪ K₃ = Finset.univ ∧
    Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧ N₁.Nonempty ∧
    (∀ i ∈ K₁, ∀ j ∈ N₁, V i j = 0) ∧
    (∃ (c : Fin k → ℝ) (V' : Matrix K₂ N₁ ℝ),
      (∀ i ∈ K₂, c i ≠ 0) ∧
      (∀ (i : K₂) (j : N₁), V' i j = c i.1 * V i.1 j.1) ∧
      (∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1) ∧
      (∀ j : N₁, ∑ i : K₂, |V' i j| ≤ (60 * Real.log n) ^ (-(1 / 2 : ℝ)))) ∧
    (∀ i ∈ K₃, Nat.ceil (10 * Real.log n) ≤ (Real.magnitudeSet (V i) N₁).card)

/-- Definitional unfolding of `SignCube.HasStructuredDecomposition`. -/
lemma hasStructuredDecomposition_def {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (K₁ K₂ K₃ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)) :
    HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂ =
      (Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧ K₁ ∪ K₂ ∪ K₃ = Finset.univ ∧
        Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧ N₁.Nonempty ∧
        (∀ i ∈ K₁, ∀ j ∈ N₁, V i j = 0) ∧
        (∃ (c : Fin k → ℝ) (V' : Matrix K₂ N₁ ℝ),
          (∀ i ∈ K₂, c i ≠ 0) ∧
          (∀ (i : K₂) (j : N₁), V' i j = c i.1 * V i.1 j.1) ∧
          (∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1) ∧
          (∀ j : N₁, ∑ i : K₂, |V' i j| ≤ (60 * Real.log n) ^ (-(1 / 2 : ℝ)))) ∧
        (∀ i ∈ K₃, Nat.ceil (10 * Real.log n) ≤ (Real.magnitudeSet (V i) N₁).card)) := rfl

/-- Expanded characterization of `SignCube.HasStructuredDecomposition`. -/
@[simp, grind =]
lemma hasStructuredDecomposition_iff {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (K₁ K₂ K₃ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)) :
    HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂ ↔
      Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧ K₁ ∪ K₂ ∪ K₃ = Finset.univ ∧
        Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧ N₁.Nonempty ∧
        (∀ i ∈ K₁, ∀ j ∈ N₁, V i j = 0) ∧
        (∃ (c : Fin k → ℝ) (V' : Matrix K₂ N₁ ℝ),
          (∀ i ∈ K₂, c i ≠ 0) ∧
          (∀ (i : K₂) (j : N₁), V' i j = c i.1 * V i.1 j.1) ∧
          (∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1) ∧
          (∀ j : N₁, ∑ i : K₂, |V' i j| ≤ (60 * Real.log n) ^ (-(1 / 2 : ℝ)))) ∧
        (∀ i ∈ K₃, Nat.ceil (10 * Real.log n) ≤ (Real.magnitudeSet (V i) N₁).card) :=
  Iff.rfl

/-- `K₁` and `K₂` are disjoint in a structured decomposition. -/
lemma HasStructuredDecomposition.disjoint_K₁_K₂ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) : Disjoint K₁ K₂ := h.1

/-- `K₁` and `K₃` are disjoint in a structured decomposition. -/
lemma HasStructuredDecomposition.disjoint_K₁_K₃ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) : Disjoint K₁ K₃ := h.2.1

/-- `K₂` and `K₃` are disjoint in a structured decomposition. -/
lemma HasStructuredDecomposition.disjoint_K₂_K₃ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) : Disjoint K₂ K₃ := h.2.2.1

/-- The row parts `K₁`, `K₂`, `K₃` cover all row indices `Fin k`. -/
lemma HasStructuredDecomposition.union_K_eq_univ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) :
    K₁ ∪ K₂ ∪ K₃ = Finset.univ := h.2.2.2.1

/-- `N₁` and `N₂` are disjoint in a structured decomposition. -/
lemma HasStructuredDecomposition.disjoint_N₁_N₂ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) : Disjoint N₁ N₂ := h.2.2.2.2.1

/-- The column parts `N₁`, `N₂` cover all column indices `Fin n`. -/
lemma HasStructuredDecomposition.union_N_eq_univ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) :
    N₁ ∪ N₂ = Finset.univ := h.2.2.2.2.2.1

/-- The retained column block `N₁` is nonempty. -/
lemma HasStructuredDecomposition.N₁_nonempty {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) : N₁.Nonempty := h.2.2.2.2.2.2.1

/-- Every entry of `V` in `K₁ × N₁` vanishes. -/
lemma HasStructuredDecomposition.K₁_N₁_zero {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) :
    ∀ i ∈ K₁, ∀ j ∈ N₁, V i j = 0 := h.2.2.2.2.2.2.2.1

/-- Existence of nonzero row rescalings on `K₂` producing unit-`ℓ₂`-norm rows and bounded
column `ℓ₁`-norms on `K₂ × N₁`. -/
lemma HasStructuredDecomposition.exists_rescaled_K₂ {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) :
    ∃ (c : Fin k → ℝ) (V' : Matrix K₂ N₁ ℝ),
      (∀ i ∈ K₂, c i ≠ 0) ∧
      (∀ (i : K₂) (j : N₁), V' i j = c i.1 * V i.1 j.1) ∧
      (∀ i : K₂, ∑ j : N₁, V' i j ^ 2 = 1) ∧
      (∀ j : N₁, ∑ i : K₂, |V' i j| ≤ (60 * Real.log n) ^ (-(1 / 2 : ℝ))) :=
  h.2.2.2.2.2.2.2.2.1

/-- Every row in `K₃` has at least `Nat.ceil (10 * Real.log n)` distinct base-10 magnitudes
over `N₁`. -/
lemma HasStructuredDecomposition.K₃_magnitudes {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {K₁ K₂ K₃ : Finset (Fin k)} {N₁ N₂ : Finset (Fin n)}
    (h : HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂) :
    ∀ i ∈ K₃, Nat.ceil (10 * Real.log n) ≤ (Real.magnitudeSet (V i) N₁).card :=
  h.2.2.2.2.2.2.2.2.2

end Predicate

/-! ### Greedy Column-Elimination Algorithm and Potential Analysis -/

section Algorithm

private noncomputable def K₁Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (A : Finset (Fin n)) : Finset (Fin k) :=
  by classical exact Finset.univ.filter (fun i ↦ ∀ j ∈ A, V i j = 0)

private noncomputable def K₃Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) : Finset (Fin k) :=
  by
    classical
    exact (Finset.univ \ K₁Set V A).filter
      (fun i ↦ T ≤ (Real.magnitudeSet (V i) A).card)

private noncomputable def K₂Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) : Finset (Fin k) :=
  Finset.univ \ (K₁Set V A ∪ K₃Set V T A)

private noncomputable def magCount {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n))
    (m : ℤ) : ℕ :=
  by classical exact (A.filter (fun j ↦ v j ≠ 0 ∧ Real.magnitude (v j) = m)).card

private noncomputable def activeSupportCard {n : ℕ} (v : Fin n → ℝ)
    (A : Finset (Fin n)) : ℕ :=
  by classical exact (A.filter (fun j ↦ v j ≠ 0)).card

private noncomputable def entryWeight {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) (i : Fin k) (j : Fin n) : ℝ :=
  by
    classical
    exact if i ∈ K₂Set V T A ∧ j ∈ A ∧ V i j ≠ 0 then
      10 / Real.sqrt (magCount (V i) A (Real.magnitude (V i j)))
    else 0

private noncomputable def colWeight {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) (j : Fin n) : ℝ :=
  ∑ i ∈ K₂Set V T A, entryWeight V T A i j

private lemma mem_K₁Set_iff {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {A : Finset (Fin n)} {i : Fin k} :
    i ∈ K₁Set V A ↔ ∀ j ∈ A, V i j = 0 := by
  classical simp [K₁Set]

private lemma mem_K₃Set_iff {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {T : ℕ} {A : Finset (Fin n)} {i : Fin k} :
    i ∈ K₃Set V T A ↔ i ∉ K₁Set V A ∧ T ≤ (Real.magnitudeSet (V i) A).card := by
  classical simp [K₃Set]

private lemma mem_K₂Set_iff {k n : ℕ} {V : Fin k → Fin n → ℝ}
    {T : ℕ} {A : Finset (Fin n)} {i : Fin k} :
    i ∈ K₂Set V T A ↔ i ∉ K₁Set V A ∧ (Real.magnitudeSet (V i) A).card < T := by
  classical
  simp only [K₂Set, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
    mem_K₃Set_iff, not_or, not_and, not_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

private lemma disjoint_K₁Set_K₂Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) : Disjoint (K₁Set V A) (K₂Set V T A) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  exact (mem_K₂Set_iff.mp hi2).1 hi1

private lemma disjoint_K₁Set_K₃Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) : Disjoint (K₁Set V A) (K₃Set V T A) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi3
  exact (mem_K₃Set_iff.mp hi3).1 hi1

private lemma disjoint_K₂Set_K₃Set {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) : Disjoint (K₂Set V T A) (K₃Set V T A) := by
  rw [Finset.disjoint_left]
  intro i hi2 hi3
  have hlt := (mem_K₂Set_iff.mp hi2).2
  have hle := (mem_K₃Set_iff.mp hi3).2
  omega

private lemma union_KSets_eq_univ {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) :
    K₁Set V A ∪ K₂Set V T A ∪ K₃Set V T A = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases h1 : i ∈ K₁Set V A
  · left; left; exact h1
  · by_cases h3 : T ≤ (Real.magnitudeSet (V i) A).card
    · right; exact mem_K₃Set_iff.mpr ⟨h1, h3⟩
    · left; right; exact mem_K₂Set_iff.mpr ⟨h1, Nat.lt_of_not_le h3⟩

private lemma entryWeight_eq_zero_of_notMem {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) {i : Fin k} (hi : i ∉ K₂Set V T A) (j : Fin n) :
    entryWeight V T A i j = 0 := by
  classical
  simp [entryWeight, hi]

private lemma entryWeight_eq_zero_of_eq_zero {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) {i : Fin k} {j : Fin n} (hv : V i j = 0) :
    entryWeight V T A i j = 0 := by
  classical
  simp [entryWeight, hv]

private lemma entryWeight_eq_of_mem {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) {i : Fin k} {j : Fin n}
    (hi : i ∈ K₂Set V T A) (hj : j ∈ A) (hv : V i j ≠ 0) :
    entryWeight V T A i j = 10 / Real.sqrt (magCount (V i) A (Real.magnitude (V i j))) := by
  classical
  simp [entryWeight, hi, hj, hv]

private lemma colWeight_eq_sum_univ {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) (j : Fin n) :
    colWeight V T A j = ∑ i : Fin k, entryWeight V T A i j := by
  rw [colWeight]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  exact entryWeight_eq_zero_of_notMem V T A hi j

private noncomputable def eliminateCols {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) (A : Finset (Fin n)) : Finset (Fin n) :=
  by
    classical
    exact if h : ∃ j ∈ A, B < colWeight V T A j then
      eliminateCols V T B (A.erase (Classical.choose h))
    else A
termination_by A.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

private lemma eliminateCols_pos {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) {A : Finset (Fin n)} (h : ∃ j ∈ A, B < colWeight V T A j) :
    eliminateCols V T B A = eliminateCols V T B (A.erase (Classical.choose h)) := by
  conv_lhs => rw [eliminateCols]
  exact dite_eq_left h

private lemma eliminateCols_neg {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) {A : Finset (Fin n)} (h : ¬ ∃ j ∈ A, B < colWeight V T A j) :
    eliminateCols V T B A = A := by
  conv_lhs => rw [eliminateCols]
  exact dite_eq_right h

private lemma eliminateCols_subset {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) (A : Finset (Fin n)) :
    eliminateCols V T B A ⊆ A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases h : ∃ j ∈ A, B < colWeight V T A j
    · rw [eliminateCols_pos V T B h]
      have hcard : (A.erase (Classical.choose h)).card < m := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1
      exact (ih _ hcard _ rfl).trans (Finset.erase_subset _ _)
    · rw [eliminateCols_neg V T B h]

private lemma colWeight_le_of_mem_eliminateCols {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) (A : Finset (Fin n)) :
    ∀ j ∈ eliminateCols V T B A, colWeight V T (eliminateCols V T B A) j ≤ B := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases h : ∃ j ∈ A, B < colWeight V T A j
    · rw [eliminateCols_pos V T B h]
      have hcard : (A.erase (Classical.choose h)).card < m := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1
      exact ih _ hcard _ rfl
    · rw [eliminateCols_neg V T B h]
      push Not at h
      exact h

private noncomputable def rowCost {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) (A : Finset (Fin n)) (i : Fin k) : ℝ :=
  by
    classical
    exact if h : ∃ j ∈ A, B < colWeight V T A j then
      entryWeight V T A i (Classical.choose h) +
        rowCost V T B (A.erase (Classical.choose h)) i
    else 0
termination_by A.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (Classical.choose_spec h).1

private lemma rowCost_pos {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) {A : Finset (Fin n)} (h : ∃ j ∈ A, B < colWeight V T A j)
    (i : Fin k) :
    rowCost V T B A i =
      entryWeight V T A i (Classical.choose h) +
        rowCost V T B (A.erase (Classical.choose h)) i := by
  conv_lhs => rw [rowCost]
  exact dite_eq_left h

private lemma rowCost_neg {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) {A : Finset (Fin n)} (h : ¬ ∃ j ∈ A, B < colWeight V T A j)
    (i : Fin k) :
    rowCost V T B A i = 0 := by
  conv_lhs => rw [rowCost]
  exact dite_eq_right h

private lemma mul_card_sdiff_eliminateCols_le_sum_rowCost {k n : ℕ}
    (V : Fin k → Fin n → ℝ) (T : ℕ) (B : ℝ) (A : Finset (Fin n)) :
    B * ((A \ eliminateCols V T B A).card : ℝ) ≤ ∑ i : Fin k, rowCost V T B A i := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases h : ∃ j ∈ A, B < colWeight V T A j
    · let j := Classical.choose h
      have hjA : j ∈ A := (Classical.choose_spec h).1
      have hjB : B < colWeight V T A j := (Classical.choose_spec h).2
      let A' := A.erase j
      have hcard : A'.card < m := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hjA
      have hih := ih _ hcard A' rfl
      rw [eliminateCols_pos V T B h]
      let N := eliminateCols V T B A'
      have hNsub : N ⊆ A' := eliminateCols_subset V T B A'
      have hjN : j ∉ N := fun hj ↦ Finset.notMem_erase j A (hNsub hj)
      have hsdiff : A \ N = insert j (A' \ N) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, A']
        constructor
        · rintro ⟨hxA, hxN⟩
          by_cases hxj : x = j
          · left; exact hxj
          · right; exact ⟨⟨hxj, hxA⟩, hxN⟩
        · rintro (rfl | ⟨⟨_, hxA⟩, hxN⟩)
          · exact ⟨hjA, hjN⟩
          · exact ⟨hxA, hxN⟩
      have hj_not : j ∉ A' \ N := fun hx ↦
        Finset.notMem_erase j A (Finset.mem_sdiff.mp hx).1
      have hcard_eq : (A \ N).card = (A' \ N).card + 1 := by
        rw [hsdiff, Finset.card_insert_of_notMem hj_not]
      have hsum_cost : ∑ i : Fin k, rowCost V T B A i =
          colWeight V T A j + ∑ i : Fin k, rowCost V T B A' i := by
        have hpt : ∀ i : Fin k,
            rowCost V T B A i = entryWeight V T A i j + rowCost V T B A' i :=
          fun i ↦ rowCost_pos V T B h i
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib,
          colWeight_eq_sum_univ]
      rw [hcard_eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, hsum_cost]
      exact add_le_add hjB.le hih
    · rw [eliminateCols_neg V T B h, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero,
        mul_zero]
      have hzero : ∀ i : Fin k, rowCost V T B A i = 0 := fun i ↦ rowCost_neg V T B h i
      simp [hzero]

private noncomputable def rowBudget {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ m ∈ Real.magnitudeSet v A,
    10 * ∑ s ∈ Finset.Icc 1 (magCount v A m), (Real.sqrt (s : ℝ))⁻¹

private lemma rowBudget_nonneg {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n)) :
    0 ≤ rowBudget v A := by
  rw [rowBudget]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)

private lemma magCount_eq_zero_of_notMem {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n))
    {m : ℤ} (hm : m ∉ Real.magnitudeSet v A) : magCount v A m = 0 := by
  classical
  rw [magCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj hmem
  exact hm (Real.mem_magnitudeSet_iff.mpr ⟨j, hj, hmem.1, hmem.2⟩)

private lemma rowBudget_erase_eq_entryWeight_add {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) {i : Fin k} {j : Fin n}
    (hi : i ∈ K₂Set V T A) (hj : j ∈ A) (hv : V i j ≠ 0) :
    rowBudget (V i) A =
      entryWeight V T A i j + rowBudget (V i) (A.erase j) := by
  classical
  let m₀ : ℤ := Real.magnitude (V i j)
  let A' : Finset (Fin n) := A.erase j
  have hm₀ : m₀ ∈ Real.magnitudeSet (V i) A :=
    Real.mem_magnitudeSet_iff.mpr ⟨j, hj, hv, rfl⟩
  have hsub : Real.magnitudeSet (V i) A' ⊆ Real.magnitudeSet (V i) A :=
    Real.magnitudeSet_mono (V i) (Finset.erase_subset j A)
  have hA'_sum : rowBudget (V i) A' =
      ∑ m ∈ Real.magnitudeSet (V i) A,
        10 * ∑ s ∈ Finset.Icc 1 (magCount (V i) A' m), (Real.sqrt (s : ℝ))⁻¹ := by
    rw [rowBudget]
    refine Finset.sum_subset hsub fun m _ hm' ↦ ?_
    rw [magCount_eq_zero_of_notMem (V i) A' hm']
    simp
  have hcount_ne : ∀ m : ℤ, m ≠ m₀ → magCount (V i) A' m = magCount (V i) A m := by
    intro m hm
    simp only [magCount, A']
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxA⟩, hvx⟩
      exact ⟨hxA, hvx⟩
    · rintro ⟨hxA, hvx⟩
      refine ⟨⟨?_, hxA⟩, hvx⟩
      rintro rfl
      exact hm hvx.2.symm
  have hfilt_m₀ : A'.filter (fun x ↦ V i x ≠ 0 ∧ Real.magnitude (V i x) = m₀) =
      (A.filter (fun x ↦ V i x ≠ 0 ∧ Real.magnitude (V i x) = m₀)).erase j := by
    ext x
    simp only [A', Finset.mem_filter, Finset.mem_erase]
    tauto
  have hj_mem_filt : j ∈ A.filter (fun x ↦ V i x ≠ 0 ∧ Real.magnitude (V i x) = m₀) :=
    Finset.mem_filter.mpr ⟨hj, hv, rfl⟩
  have ha_pos : 1 ≤ magCount (V i) A m₀ :=
    Finset.card_pos.mpr ⟨j, hj_mem_filt⟩
  have hcount_m₀ : magCount (V i) A' m₀ = magCount (V i) A m₀ - 1 := by
    rw [magCount, hfilt_m₀, Finset.card_erase_of_mem hj_mem_filt, magCount]
  have hterm_m₀ :
      10 * ∑ s ∈ Finset.Icc 1 (magCount (V i) A m₀), (Real.sqrt (s : ℝ))⁻¹ =
        entryWeight V T A i j +
          10 * ∑ s ∈ Finset.Icc 1 (magCount (V i) A' m₀), (Real.sqrt (s : ℝ))⁻¹ := by
    let a := magCount (V i) A m₀
    have hIcc : Finset.Icc 1 a = insert a (Finset.Icc 1 (a - 1)) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have ha_notMem : a ∉ Finset.Icc 1 (a - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hcount_m₀]
    change 10 * ∑ s ∈ Finset.Icc 1 a, (Real.sqrt (s : ℝ))⁻¹ =
      entryWeight V T A i j +
        10 * ∑ s ∈ Finset.Icc 1 (a - 1), (Real.sqrt (s : ℝ))⁻¹
    rw [hIcc, Finset.sum_insert ha_notMem, mul_add,
      entryWeight_eq_of_mem V T A hi hj hv, div_eq_mul_inv]
  rw [rowBudget, hA'_sum, ← Finset.add_sum_erase _ _ hm₀,
    ← Finset.add_sum_erase (Real.magnitudeSet (V i) A) _ hm₀, hterm_m₀]
  have hrest : ∑ m ∈ (Real.magnitudeSet (V i) A).erase m₀,
      10 * ∑ s ∈ Finset.Icc 1 (magCount (V i) A m), (Real.sqrt (s : ℝ))⁻¹ =
      ∑ m ∈ (Real.magnitudeSet (V i) A).erase m₀,
        10 * ∑ s ∈ Finset.Icc 1 (magCount (V i) A' m), (Real.sqrt (s : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hcount_ne m (Finset.ne_of_mem_erase hm)]
  rw [hrest, add_assoc]

private lemma rowBudget_erase_of_eq_zero {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n))
    {j : Fin n} (hv : v j = 0) :
    rowBudget v (A.erase j) = rowBudget v A := by
  classical
  have hmagSet : Real.magnitudeSet v (A.erase j) = Real.magnitudeSet v A := by
    ext m
    simp only [Real.mem_magnitudeSet_iff, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨_, hxA⟩, hvx, rfl⟩
      exact ⟨x, hxA, hvx, rfl⟩
    · rintro ⟨x, hxA, hvx, rfl⟩
      refine ⟨x, ⟨?_, hxA⟩, hvx, rfl⟩
      rintro rfl
      exact hvx hv
  have hcount : ∀ m : ℤ, magCount v (A.erase j) m = magCount v A m := by
    intro m
    simp only [magCount]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hxA⟩, hvx⟩
      exact ⟨hxA, hvx⟩
    · rintro ⟨hxA, hvx⟩
      refine ⟨⟨?_, hxA⟩, hvx⟩
      rintro rfl
      exact hvx.1 hv
  rw [rowBudget, rowBudget, hmagSet]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hcount m]

private lemma rowCost_le_rowBudget_of_card_lt {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (B : ℝ) (A : Finset (Fin n)) (i : Fin k)
    (hcard_lt : (Real.magnitudeSet (V i) A).card < T) :
    rowCost V T B A i ≤ rowBudget (V i) A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases h : ∃ j ∈ A, B < colWeight V T A j
    · let j := Classical.choose h
      have hjA : j ∈ A := (Classical.choose_spec h).1
      let A' := A.erase j
      have hcard_erase : A'.card < m := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hjA
      have hmag_lt : (Real.magnitudeSet (V i) A').card < T :=
        lt_of_le_of_lt (Real.card_magnitudeSet_mono (V i) (Finset.erase_subset j A)) hcard_lt
      have hih := ih _ hcard_erase A' hmag_lt rfl
      rw [rowCost_pos V T B h i]
      by_cases hv : V i j = 0
      · rw [entryWeight_eq_zero_of_eq_zero V T A hv, zero_add,
          ← rowBudget_erase_of_eq_zero (V i) A hv]
        exact hih
      · have hi1 : i ∉ K₁Set V A := by
          intro hi1
          exact hv (mem_K₁Set_iff.mp hi1 j hjA)
        have hi2 : i ∈ K₂Set V T A := mem_K₂Set_iff.mpr ⟨hi1, hcard_lt⟩
        rw [rowBudget_erase_eq_entryWeight_add V T A hi2 hjA hv]
        exact add_le_add le_rfl hih
    · rw [rowCost_neg V T B h i]
      exact rowBudget_nonneg (V i) A

private lemma ten_mul_sum_inv_sqrt_Icc_le (a : ℕ) :
    10 * ∑ s ∈ Finset.Icc 1 a, (Real.sqrt (s : ℝ))⁻¹ ≤ 20 * Real.sqrt (a : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hIcc : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have ha_notMem : a + 1 ∉ Finset.Icc 1 a := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert ha_notMem, mul_add]
    let x : ℝ := Real.sqrt ((a + 1 : ℕ) : ℝ)
    let y : ℝ := Real.sqrt (a : ℝ)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
    have hy_le_x : y ≤ x := Real.sqrt_le_sqrt (by norm_cast; omega)
    have hdiff_sq : (x - y) * (x + y) = 1 := by
      have hx2 : x ^ 2 = ((a + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      have hy2 : y ^ 2 = (a : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [hx2, hy2, show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by norm_cast]
    have hstep : 10 * x⁻¹ ≤ 20 * (x - y) := by
      calc
        10 * x⁻¹ = 10 * ((x - y) * (x + y)) * x⁻¹ := by rw [hdiff_sq, mul_one]
        _ ≤ 10 * ((x - y) * (2 * x)) * x⁻¹ := by
          gcongr
          linarith
        _ = 20 * (x - y) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          field_simp [hx_ne]
          ring
    change 10 * x⁻¹ + 10 * ∑ s ∈ Finset.Icc 1 a, (Real.sqrt (s : ℝ))⁻¹ ≤ 20 * x
    linarith [ih, hstep]

private lemma sum_magCount_eq_activeSupportCard {n : ℕ} (v : Fin n → ℝ)
    (A : Finset (Fin n)) :
    ∑ m ∈ Real.magnitudeSet v A, magCount v A m = activeSupportCard v A := by
  classical
  let supp : Finset (Fin n) := A.filter (fun j ↦ v j ≠ 0)
  have hsupp_eq : supp.card = activeSupportCard v A := rfl
  rw [← hsupp_eq]
  have hmaps : ∀ j ∈ supp, Real.magnitude (v j) ∈ Real.magnitudeSet v A := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Real.mem_magnitudeSet_iff.mpr ⟨j, hj'.1, hj'.2, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [magCount]
  congr 1
  ext j
  simp only [supp, Finset.mem_filter]
  tauto

private lemma rowBudget_le {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n)) {S : ℕ}
    (hS : (Real.magnitudeSet v A).card ≤ S) :
    rowBudget v A ≤ 20 * Real.sqrt (S : ℝ) * Real.sqrt (activeSupportCard v A : ℝ) := by
  let M := Real.magnitudeSet v A
  have h1 : rowBudget v A ≤ ∑ m ∈ M, 20 * Real.sqrt (magCount v A m : ℝ) := by
    rw [rowBudget]
    exact Finset.sum_le_sum fun m _ ↦ ten_mul_sum_inv_sqrt_Icc_le (magCount v A m)
  have h2 : ∑ m ∈ M, 20 * Real.sqrt (magCount v A m : ℝ) =
      20 * ∑ m ∈ M, (1 : ℝ) * Real.sqrt (magCount v A m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcs : (∑ m ∈ M, (1 : ℝ) * Real.sqrt (magCount v A m : ℝ)) ^ 2 ≤
      (∑ _m ∈ M, (1 : ℝ) ^ 2) * (∑ m ∈ M, (Real.sqrt (magCount v A m : ℝ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq M _ _
  have hsq1 : ∑ _m ∈ M, (1 : ℝ) ^ 2 = (M.card : ℝ) := by simp
  have hsq2 : ∑ m ∈ M, (Real.sqrt (magCount v A m : ℝ)) ^ 2 =
      (activeSupportCard v A : ℝ) := by
    have hterm : ∀ m ∈ M, (Real.sqrt (magCount v A m : ℝ)) ^ 2 = (magCount v A m : ℝ) :=
      fun m _ ↦ Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_magCount_eq_activeSupportCard v A]
  rw [hsq1, hsq2] at hcs
  have hcs' : (∑ m ∈ M, (1 : ℝ) * Real.sqrt (magCount v A m : ℝ)) ^ 2 ≤
      (S : ℝ) * (activeSupportCard v A : ℝ) := by
    refine hcs.trans ?_
    gcongr
  have hsqrt : ∑ m ∈ M, (1 : ℝ) * Real.sqrt (magCount v A m : ℝ) ≤
      Real.sqrt ((S : ℝ) * (activeSupportCard v A : ℝ)) :=
    Real.le_sqrt_of_sq_le hcs'
  rw [Real.sqrt_mul (by positivity)] at hsqrt
  calc
    rowBudget v A ≤ ∑ m ∈ M, 20 * Real.sqrt (magCount v A m : ℝ) := h1
    _ = 20 * ∑ m ∈ M, (1 : ℝ) * Real.sqrt (magCount v A m : ℝ) := h2
    _ ≤ 20 * (Real.sqrt (S : ℝ) * Real.sqrt (activeSupportCard v A : ℝ)) := by gcongr
    _ = 20 * Real.sqrt (S : ℝ) * Real.sqrt (activeSupportCard v A : ℝ) := by ring

private lemma rowCost_le {k n : ℕ} (V : Fin k → Fin n → ℝ) (T : ℕ) (B : ℝ)
    (A : Finset (Fin n)) (i : Fin k) :
    rowCost V T B A i ≤
      20 * Real.sqrt ((T - 1 : ℕ) : ℝ) * Real.sqrt (activeSupportCard (V i) A : ℝ) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hlt : (Real.magnitudeSet (V i) A).card < T
    · have hS : (Real.magnitudeSet (V i) A).card ≤ T - 1 := by omega
      exact (rowCost_le_rowBudget_of_card_lt V T B A i hlt).trans (rowBudget_le (V i) A hS)
    · have hi_notMem : i ∉ K₂Set V T A := fun hi2 ↦ hlt (mem_K₂Set_iff.mp hi2).2
      by_cases h : ∃ j ∈ A, B < colWeight V T A j
      · let j := Classical.choose h
        have hjA : j ∈ A := (Classical.choose_spec h).1
        let A' := A.erase j
        have hcard_erase : A'.card < m := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem hjA
        have hih := ih _ hcard_erase A' rfl
        rw [rowCost_pos V T B h i, entryWeight_eq_zero_of_notMem V T A hi_notMem j, zero_add]
        have hsupp_mono : activeSupportCard (V i) A' ≤ activeSupportCard (V i) A := by
          classical
          exact Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.erase_subset j A))
        refine hih.trans ?_
        gcongr
      · rw [rowCost_neg V T B h i]
        positivity

private lemma abs_rescaled_entry_le_entryWeight {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (T : ℕ) (A : Finset (Fin n)) {i : Fin k} (hi : i ∈ K₂Set V T A) {j : Fin n}
    (hj : j ∈ A) :
    |(Real.sqrt (∑ j' ∈ A, V i j' ^ 2))⁻¹ * V i j| ≤ entryWeight V T A i j := by
  by_cases hv : V i j = 0
  · rw [hv, mul_zero, abs_zero, entryWeight_eq_zero_of_eq_zero V T A hv]
  · let m : ℤ := Real.magnitude (V i j)
    let F : Finset (Fin n) :=
      by classical exact A.filter (fun j' ↦ V i j' ≠ 0 ∧ Real.magnitude (V i j') = m)
    have hF_card : F.card = magCount (V i) A m := by
      classical rfl
    have hjF : j ∈ F := by
      classical
      exact Finset.mem_filter.mpr ⟨hj, hv, rfl⟩
    have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨j, hjF⟩
    have hF_sub : F ⊆ A := by
      classical
      exact Finset.filter_subset _ A
    have hF_term : ∀ j' ∈ F, ((10 : ℝ) ^ m) ^ 2 ≤ V i j' ^ 2 := by
      intro j' hj'
      have hj'_spec : j' ∈ A ∧ V i j' ≠ 0 ∧ Real.magnitude (V i j') = m := by
        classical exact Finset.mem_filter.mp hj'
      have hmag : (10 : ℝ) ^ m ≤ |V i j'| := by
        rw [← hj'_spec.2.2]
        exact ((Real.hasMagnitude_iff _ _).mp (Real.magnitude_spec hj'_spec.2.1)).1
      rw [← sq_abs (V i j')]
      exact sq_le_sq' (by linarith [show (0 : ℝ) < (10 : ℝ) ^ m by positivity]) hmag
    have hsum_ge : (F.card : ℝ) * ((10 : ℝ) ^ m) ^ 2 ≤ ∑ j' ∈ A, V i j' ^ 2 := by
      calc
        (F.card : ℝ) * ((10 : ℝ) ^ m) ^ 2
            = ∑ _j' ∈ F, ((10 : ℝ) ^ m) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ j' ∈ F, V i j' ^ 2 := Finset.sum_le_sum hF_term
        _ ≤ ∑ j' ∈ A, V i j' ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ sq_nonneg _
    have hsqrt_ge : Real.sqrt (F.card : ℝ) * (10 : ℝ) ^ m ≤
        Real.sqrt (∑ j' ∈ A, V i j' ^ 2) := by
      have h10_pos : 0 ≤ (10 : ℝ) ^ m := by positivity
      calc
        Real.sqrt (F.card : ℝ) * (10 : ℝ) ^ m
            = Real.sqrt (F.card : ℝ) * Real.sqrt (((10 : ℝ) ^ m) ^ 2) := by
              rw [Real.sqrt_sq h10_pos]
        _ = Real.sqrt ((F.card : ℝ) * ((10 : ℝ) ^ m) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ ≤ Real.sqrt (∑ j' ∈ A, V i j' ^ 2) := Real.sqrt_le_sqrt hsum_ge
    have hdenom_pos : 0 < Real.sqrt (F.card : ℝ) * (10 : ℝ) ^ m :=
      mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hF_pos)) (by positivity)
    have hinv_le : (Real.sqrt (∑ j' ∈ A, V i j' ^ 2))⁻¹ ≤
        (Real.sqrt (F.card : ℝ) * (10 : ℝ) ^ m)⁻¹ :=
      inv_anti₀ hdenom_pos hsqrt_ge
    have hv_lt : |V i j| < 10 * (10 : ℝ) ^ m := by
      have hlt : |V i j| < (10 : ℝ) ^ (m + 1) :=
        ((Real.hasMagnitude_iff _ _).mp (Real.magnitude_spec hv)).2
      rwa [zpow_add_one₀ (by norm_num), mul_comm] at hlt
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      entryWeight_eq_of_mem V T A hi hj hv, ← hF_card]
    calc
      (Real.sqrt (∑ j' ∈ A, V i j' ^ 2))⁻¹ * |V i j|
          ≤ (Real.sqrt (F.card : ℝ) * (10 : ℝ) ^ m)⁻¹ * (10 * (10 : ℝ) ^ m) := by
            gcongr
      _ = 10 / Real.sqrt (F.card : ℝ) := by
            have h10_ne : (10 : ℝ) ^ m ≠ 0 := by positivity
            have hsq_ne : Real.sqrt (F.card : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr (by exact_mod_cast hF_pos)).ne'
            field_simp [h10_ne, hsq_ne]

end Algorithm

/-! ### Main Decomposition Theorems and Non-Vacuity Witness -/

section MainTheorems

private lemma log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [Real.sqrt_eq_rpow]
    conv_lhs =>
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]

private lemma rpow_three_halves_bound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (k : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log n) ^ (2 / 3 : ℝ)) :
    (k : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) / Real.log n := by
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le hn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hpow : (k : ℝ) ^ (3 / 2 : ℝ) ≤
      ((10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log n) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hk (by norm_num)
  have hdiv : ((10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log n) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      ((10 : ℝ) ^ (-2 : ℤ)) ^ (3 / 2 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) /
        ((Real.log n) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  have hconst : ((10 : ℝ) ^ (-2 : ℤ)) ^ (3 / 2 : ℝ) = (1 / 1000 : ℝ) := by
    rw [show (10 : ℝ) ^ (-2 : ℤ) = (1 / 10 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn_pow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul hn_nonneg]
    norm_num
  have hlog_pow : ((Real.log n) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = Real.log n := by
    rw [← Real.rpow_mul hlog_pos.le]
    norm_num
  rw [hdiv, hconst, hn_pow, hlog_pow] at hpow
  exact hpow

/-- Any `k × n` real matrix `V` with `2 ≤ n`, row support sizes at most `2 * k`, and
`k ≤ 10^(-2) * n^(2/3) / (log n)^(2/3)` admits a structured matrix decomposition
`SignCube.HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂`. -/
theorem exists_structuredDecomposition_of_rowSupport_le {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (hn : 2 ≤ n) (hsupp : ∀ i : Fin k, (BooleanCube.rowSupport V i).card ≤ 2 * k)
    (hk : (k : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log n) ^ (2 / 3 : ℝ)) :
    ∃ (K₁ K₂ K₃ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)),
      HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂ := by
  let T : ℕ := Nat.ceil (10 * Real.log n)
  let B : ℝ := (60 * Real.log n) ^ (-(1 / 2 : ℝ))
  let N₁ : Finset (Fin n) := eliminateCols V T B Finset.univ
  let N₂ : Finset (Fin n) := Finset.univ \ N₁
  let K₁ : Finset (Fin k) := K₁Set V N₁
  let K₂ : Finset (Fin k) := K₂Set V T N₁
  let K₃ : Finset (Fin k) := K₃Set V T N₁
  have hlog_pos : 0 < Real.log (n : ℝ) := log_pos_of_two_le hn
  have hB_eq : B = (Real.sqrt (60 * Real.log n))⁻¹ := by
    simp only [B]
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hB_pos : 0 < B := by
    rw [hB_eq]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hT_pos : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
  have hT_sub_lt : ((T - 1 : ℕ) : ℝ) < 10 * Real.log n := by
    have hceil_lt : (T : ℝ) < 10 * Real.log n + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub hT_pos, Nat.cast_one]
    linarith
  have hN₁_nonempty : N₁.Nonempty := by
    have hcost_bound : ∀ i : Fin k,
        rowCost V T B Finset.univ i ≤
          30 * Real.sqrt (k : ℝ) * Real.sqrt (10 * Real.log n) := by
      intro i
      have hrc := rowCost_le V T B Finset.univ i
      have hact_le : activeSupportCard (V i) Finset.univ ≤ 2 * k := by
        have hsub : activeSupportCard (V i) Finset.univ ≤ (BooleanCube.rowSupport V i).card := by
          classical
          refine Finset.card_le_card fun j hj ↦ ?_
          exact BooleanCube.mem_rowSupport_iff.mpr (Finset.mem_filter.mp hj).2
        exact hsub.trans (hsupp i)
      have hact_sqrt : Real.sqrt (activeSupportCard (V i) Finset.univ : ℝ) ≤
          Real.sqrt 2 * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hact_le)
      have hT_sqrt : Real.sqrt ((T - 1 : ℕ) : ℝ) ≤ Real.sqrt (10 * Real.log n) :=
        Real.sqrt_le_sqrt hT_sub_lt.le
      have h20_le : 20 * Real.sqrt 2 ≤ 30 := by
        have hsq : (20 * Real.sqrt 2) ^ 2 ≤ 30 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
      calc
        rowCost V T B Finset.univ i
            ≤ 20 * Real.sqrt ((T - 1 : ℕ) : ℝ) *
                Real.sqrt (activeSupportCard (V i) Finset.univ : ℝ) := hrc
        _ ≤ 20 * Real.sqrt (10 * Real.log n) * (Real.sqrt 2 * Real.sqrt (k : ℝ)) := by
              gcongr
        _ = (20 * Real.sqrt 2) * Real.sqrt (k : ℝ) * Real.sqrt (10 * Real.log n) := by ring
        _ ≤ 30 * Real.sqrt (k : ℝ) * Real.sqrt (10 * Real.log n) := by gcongr
    have hsum_cost : ∑ i : Fin k, rowCost V T B Finset.univ i ≤
        30 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (10 * Real.log n) := by
      calc
        ∑ i : Fin k, rowCost V T B Finset.univ i
            ≤ ∑ _i : Fin k, (30 * Real.sqrt (k : ℝ) * Real.sqrt (10 * Real.log n)) :=
              Finset.sum_le_sum fun i _ ↦ hcost_bound i
        _ = 30 * ((k : ℝ) * Real.sqrt (k : ℝ)) * Real.sqrt (10 * Real.log n) := by
              simp [nsmul_eq_mul]
              ring
        _ = 30 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (10 * Real.log n) := by
              rw [← rpow_three_halves_eq_mul_sqrt (by positivity)]
    have hN₂_mul := mul_card_sdiff_eliminateCols_le_sum_rowCost V T B Finset.univ
    have hN₂_le_prod : (N₂.card : ℝ) ≤
        30 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (10 * Real.log n) *
          Real.sqrt (60 * Real.log n) := by
      have hN₂_mul' : (N₂.card : ℝ) * B ≤ ∑ i : Fin k, rowCost V T B Finset.univ i := by
        simpa [N₂, N₁, mul_comm] using hN₂_mul
      have hdiv := (le_div_iff₀ hB_pos).mpr hN₂_mul'
      have hinv : B⁻¹ = Real.sqrt (60 * Real.log n) := by
        rw [hB_eq, inv_inv]
      rw [div_eq_mul_inv, hinv] at hdiv
      calc
        (N₂.card : ℝ) ≤ (∑ i : Fin k, rowCost V T B Finset.univ i) *
            Real.sqrt (60 * Real.log n) := hdiv
        _ ≤ (30 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (10 * Real.log n)) *
              Real.sqrt (60 * Real.log n) := by gcongr
        _ = 30 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (10 * Real.log n) *
              Real.sqrt (60 * Real.log n) := by ring
    have hsqrt_prod : Real.sqrt (10 * Real.log n) * Real.sqrt (60 * Real.log n) =
        Real.sqrt 600 * Real.log n := by
      rw [← Real.sqrt_mul (by positivity),
        show (10 * Real.log n) * (60 * Real.log n) = 600 * (Real.log n) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_pos.le]
    have h750 : 30 * Real.sqrt 600 < 750 := by
      have hsq : (30 * Real.sqrt 600) ^ 2 < 750 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hk32 := rpow_three_halves_bound hn hk
    have hN₂_lt_n : (N₂.card : ℝ) < (n : ℝ) := by
      calc
        (N₂.card : ℝ) ≤ (30 * Real.sqrt 600) * ((k : ℝ) ^ (3 / 2 : ℝ) * Real.log n) := by
          rw [mul_assoc (30 * (k : ℝ) ^ (3 / 2 : ℝ)), hsqrt_prod] at hN₂_le_prod
          linarith
        _ ≤ 750 * ((k : ℝ) ^ (3 / 2 : ℝ) * Real.log n) := by gcongr
        _ ≤ 750 * (((1 / 1000 : ℝ) * (n : ℝ) / Real.log n) * Real.log n) := by gcongr
        _ = (3 / 4 : ℝ) * (n : ℝ) := by
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
          field_simp [hlog_ne]
          norm_num
        _ < (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          linarith
    have hN₂_card_lt : N₂.card < n := by exact_mod_cast hN₂_lt_n
    have hsplit : N₁.card + N₂.card = n := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N₁)
      simpa [N₂, Finset.card_univ, Fintype.card_fin, add_comm] using hsum
    exact Finset.card_pos.mp (by omega)
  refine ⟨K₁, K₂, K₃, N₁, N₂, ?_⟩
  rw [hasStructuredDecomposition_iff]
  refine ⟨disjoint_K₁Set_K₂Set V T N₁, disjoint_K₁Set_K₃Set V T N₁,
    disjoint_K₂Set_K₃Set V T N₁, union_KSets_eq_univ V T N₁,
    disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ N₁), hN₁_nonempty, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact mem_K₁Set_iff.mp hi j hj
  · let c : Fin k → ℝ := fun i ↦ (Real.sqrt (∑ j ∈ N₁, V i j ^ 2))⁻¹
    let V' : Matrix K₂ N₁ ℝ := Matrix.of fun (i : K₂) (j : N₁) ↦ c i.1 * V i.1 j.1
    have hrow_pos : ∀ i ∈ K₂, 0 < ∑ j ∈ N₁, V i j ^ 2 := by
      intro i hi
      have hi1 : i ∉ K₁ := (mem_K₂Set_iff.mp hi).1
      have hex : ∃ j ∈ N₁, V i j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hi1 (mem_K₁Set_iff.mpr hall)
      obtain ⟨j₀, hj₀, hvj₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hvj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (V i j)) hj₀)
    refine ⟨c, V', ?_, fun i j ↦ rfl, ?_, ?_⟩
    · intro i hi
      exact (inv_pos.mpr (Real.sqrt_pos.mpr (hrow_pos i hi))).ne'
    · intro i
      have hS_pos : 0 < ∑ j ∈ N₁, V i.1 j ^ 2 := hrow_pos i.1 i.2
      have hsum_eq : ∑ j : N₁, V' i j ^ 2 = c i.1 ^ 2 * ∑ j ∈ N₁, V i.1 j ^ 2 := by
        have hterm : ∀ j : N₁, V' i j ^ 2 = c i.1 ^ 2 * V i.1 j.1 ^ 2 := fun j ↦ by
          simp only [V', Matrix.of_apply]
          ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_coe_sort N₁ (fun j ↦ V i.1 j ^ 2)
      rw [hsum_eq]
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hS_pos.le, inv_mul_cancel₀ hS_pos.ne']
    · intro j
      have hpt : ∀ i : K₂, |V' i j| ≤ entryWeight V T N₁ i.1 j.1 := fun i ↦
        abs_rescaled_entry_le_entryWeight V T N₁ i.2 j.2
      calc
        ∑ i : K₂, |V' i j| ≤ ∑ i : K₂, entryWeight V T N₁ i.1 j.1 :=
          Finset.sum_le_sum fun i _ ↦ hpt i
        _ = colWeight V T N₁ j.1 := Finset.sum_coe_sort K₂ (fun i ↦ entryWeight V T N₁ i j.1)
        _ ≤ B := colWeight_le_of_mem_eliminateCols V T B Finset.univ j.1 j.2
  · intro i hi
    exact (mem_K₃Set_iff.mp hi).2

/-- Matrix decomposition proposition: for `n ≥ 2`, if hyperplanes
`⟨v i, x⟩ = μ i` (`i : Fin k`) form an essential cover of $\{\pm 1\}^n$ with
`k ≤ 10^(-2) * n^(2/3) / (log n)^(2/3)`, then the coefficient matrix `v` admits a structured
matrix decomposition `SignCube.HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂`. -/
theorem exists_structuredDecomposition_of_isEssentialCover {k n : ℕ}
    (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ) (hn : 2 ≤ n)
    (hcov : IsEssentialCover v μ)
    (hk : (k : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * (n : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log n) ^ (2 / 3 : ℝ)) :
    ∃ (K₁ K₂ K₃ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)),
      HasStructuredDecomposition v K₁ K₂ K₃ N₁ N₂ :=
  exists_structuredDecomposition_of_rowSupport_le v hn
    (fun i ↦ (card_rowSupport_le_two_mul hcov i).trans_eq (by simp)) hk

private lemma log_ten_pow_six_lt_fourteen : Real.log ((1000000 : ℕ) : ℝ) < 14 := by
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : ((1000000 : ℕ) : ℝ) < Real.exp 14 := by
    have hnum : ((1000000 : ℕ) : ℝ) < (2.7 : ℝ) ^ 14 := by norm_num
    have hpow_lt : (2.7 : ℝ) ^ 14 < (Real.exp 1) ^ 14 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    have hexp14 : (Real.exp 1) ^ 14 = Real.exp 14 := by
      rw [← Real.exp_nat_mul]
      norm_num
    exact hnum.trans (hpow_lt.trans_eq hexp14)
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hpow

/-- Concrete non-vacuity witness for `SignCube.exists_structuredDecomposition_of_rowSupport_le`
on a sparse nonzero `2 × 1000000` matrix (`k = 2`, `n = 10^6`). -/
theorem exists_structuredDecomposition_witness :
    ∃ (V : Fin 2 → Fin 1000000 → ℝ),
      (∀ i : Fin 2, V i ≠ 0) ∧
      (∀ i : Fin 2, (BooleanCube.rowSupport V i).card ≤ 2 * 2) ∧
      ((2 : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) ∧
      ∃ (K₁ K₂ K₃ : Finset (Fin 2)) (N₁ N₂ : Finset (Fin 1000000)),
        HasStructuredDecomposition V K₁ K₂ K₃ N₁ N₂ := by
  let V : Fin 2 → Fin 1000000 → ℝ := fun i j ↦
    if j.1 < 4 then (if i = 1 ∧ j.1 = 1 then -1 else 1) else 0
  have hne : ∀ i : Fin 2, V i ≠ 0 := by
    intro i h0
    have hi0 := congrFun h0 0
    fin_cases i <;> simp [V] at hi0
  have hsupp : ∀ i : Fin 2, (BooleanCube.rowSupport V i).card ≤ 2 * 2 := by
    intro i
    let S : Finset (Fin 1000000) := {0, 1, 2, 3}
    have hsub : BooleanCube.rowSupport V i ⊆ S := by
      intro j hj
      have hvj : V i j ≠ 0 := BooleanCube.mem_rowSupport_iff.mp hj
      have hj4 : j.1 < 4 := by
        by_contra hge
        exact hvj (by simp [V, hge])
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
      rcases hj_cases with h0 | h1 | h2 | h3
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext h1
      · right; right; left; exact Fin.ext h2
      · right; right; right; exact Fin.ext h3
    have hcardS : S.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    exact (Finset.card_le_card hsub).trans hcardS
  have hk : (2 : ℝ) ≤ (10 : ℝ) ^ (-2 : ℤ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
      (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
    have hlog_gt1 : 1 ≤ Real.log ((1000000 : ℕ) : ℝ) := by
      have hexp_lt : Real.exp 1 < ((1000000 : ℕ) : ℝ) :=
        Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_lt.le
    have hlog_pos : 0 < Real.log ((1000000 : ℕ) : ℝ) := by linarith
    have hlog_pow_le : (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) ≤ 14 := by
      calc
        (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
            ≤ (Real.log ((1000000 : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog_gt1 (by norm_num)
        _ = Real.log ((1000000 : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ 14 := log_ten_pow_six_lt_fourteen.le
    have hpow_n : ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 10000 := by
      rw [show ((1000000 : ℕ) : ℝ) = (100 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnum_eq : (10 : ℝ) ^ (-2 : ℤ) * ((1000000 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = 100 := by
      rw [hpow_n]
      norm_num
    rw [hnum_eq]
    have hlog_pow_pos : 0 < (Real.log ((1000000 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_pos_of_pos hlog_pos _
    rw [le_div_iff₀ hlog_pow_pos]
    linarith
  exact ⟨V, hne, hsupp, hk,
    exists_structuredDecomposition_of_rowSupport_le V (by norm_num) hsupp hk⟩

end MainTheorems

end SignCube
