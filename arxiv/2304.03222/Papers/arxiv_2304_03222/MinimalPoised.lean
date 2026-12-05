module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2304_03222.Preliminaries
public import Papers.arxiv_2304_03222.QuadraticInterpolation

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Minimal Poised Sets for the Generalized Simplex Hessian

This module formalizes the sample set for uniform generalized simplex Hessian (GSH) computation,
minimal poised sets for the GSH, the `n + 1` canonical direction matrices `E_ℓ` and structured
families `U_ℓ = S E_ℓ`, cardinality reduction to `(n + 1)(n + 2) / 2`, affine and permutation
invariance of minimal poised sets, the 2nd canonical minimal poised set in `ℝ²`, and a 6-point set
in `ℝ²` that is poised for quadratic interpolation yet cannot be realized as a minimal poised set
for the GSH at the origin, following Hare, Jarry-Bolduc, and Planiden, *A matrix algebra approach
to approximate Hessians* (`arXiv:2304.03222`).

## Main declarations

- **Sample set for GSH computation**: `gshSampleSet`, `gshSampleSet_def`, `mem_gshSampleSet_iff`,
  `self_mem_gshSampleSet`, `add_colVec_left_mem_gshSampleSet`, `add_colVec_right_mem_gshSampleSet`,
  `add_colVec_add_colVec_mem_gshSampleSet`, `gshSampleSet_eq_image_add`,
  `card_gshSampleSet_eq_zero`, `gshSampleSet_mul_left`, `gshSampleSet_zero_mul_left`,
  `colVec_mul_permMatrix`, `gshSampleSet_mul_permMatrix`, `card_gshSampleSet_le`, and
  `simplexHessianUnif_congr_on_gshSampleSet`.
- **Minimal poised sets for the GSH**: `isUnit_iff_rank_eq_fin`, `IsMinimalPoisedGSH`,
  `isMinimalPoisedGSH_def`, `isMinimalPoisedGSH_iff`, `isMinimalPoisedGSH_translate_iff`.
- **Canonical matrices `E_ℓ`, structured families `U_ℓ`, and Proposition 5.1**:
  `canonicalMinMatrix`, `canonicalMinMatrix_mul_self`, `isUnit_canonicalMinMatrix`,
  `rank_canonicalMinMatrix`, `inv_canonicalMinMatrix`, `minimalDirMatrix`,
  `colVec_minimalDirMatrix_some_self`, `colVec_minimalDirMatrix_some_ne`, `rank_minimalDirMatrix`,
  `gshSampleSet_minimalDirMatrix_some`, `gshSampleSet_self_eq_union`,
  `gshSampleSet_minimalDirMatrix_some_eq_union`, `card_gshSampleSet_minimalDirMatrix_le`,
  `card_gshSampleSet_minimalDirMatrix_eq`, `isMinimalPoisedGSH_minimalDirMatrix`, and
  `isMinimalPoisedGSH_canonicalMinMatrix`.
- **Invariance and planar examples**: `isMinimalPoisedGSH_mul_iff`, `isMinimalPoisedGSH_smul_iff`,
  `gshSampleSet_canonicalMinMatrix_fin2`, `nonMinGSHSixSet`, `card_nonMinGSHSixSet`,
  `isPoisedQuadraticInterp_nonMinGSHSixSet`, and `not_exists_isMinimalPoisedGSH_nonMinGSHSixSet`.

## Source correspondence

From `main.tex`, Section `\label{sec:qishc}` (lines 835–1007):
- Set for GSH computation (lines 839–843): `gshSampleSet`, `card_gshSampleSet_le`,
  `simplexHessianUnif_congr_on_gshSampleSet`.
- Definition `\label{df:minimalGSH}` (lines 845–847): `IsMinimalPoisedGSH`.
- Proposition `\label{prop:reducingfe}` and eqs. `\eqref{eq:listofpoints}`–
  `\eqref{eq:listofpointsu0}` (lines 853–889): `minimalDirMatrix`, `gshSampleSet_self_eq_union`,
  `gshSampleSet_minimalDirMatrix_some_eq_union`, `card_gshSampleSet_minimalDirMatrix_le`,
  `card_gshSampleSet_minimalDirMatrix_eq`, `isMinimalPoisedGSH_minimalDirMatrix`.
- Definition `\label{def:canminset}` (lines 892–900): `canonicalMinMatrix`,
  `isMinimalPoisedGSH_canonicalMinMatrix`.
- Proposition `\label{prop:invmatrix}` and scalar corollary (lines 904–910):
  `isMinimalPoisedGSH_mul_iff`, `isMinimalPoisedGSH_smul_iff`.
- Example (lines 911–921, Figure `\ref{fig:canset}`): `gshSampleSet_canonicalMinMatrix_fin2`.
- Example `\label{ex:nonminGSH}` (lines 985–1000): `nonMinGSHSixSet`,
  `isPoisedQuadraticInterp_nonMinGSHSixSet`, `not_exists_isMinimalPoisedGSH_nonMinGSHSixSet`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_03222

/-! ### 1. Sample set for uniform GSH computation -/

section GSHSampleSet

/-- The finite set `\mathcal{S}(x₀; S, \overline{T})` of all distinct sample points used in the
computation of `simplexHessianUnif f x₀ S Tbar`. -/
noncomputable def gshSampleSet {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image fun p : Option (Fin m) × Option (Fin k) ↦
    x₀ + p.1.elim 0 (colVec S) + p.2.elim 0 (colVec Tbar)

/-- Definitional unfolding of `gshSampleSet`. -/
theorem gshSampleSet_def {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    gshSampleSet x₀ S Tbar = Finset.univ.image fun p : Option (Fin m) × Option (Fin k) ↦
      x₀ + p.1.elim 0 (colVec S) + p.2.elim 0 (colVec Tbar) := by rfl

/-- Membership characterization of `gshSampleSet x₀ S Tbar`. -/
@[simp, grind =]
theorem mem_gshSampleSet_iff {n m k : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin m) ℝ} {Tbar : Matrix (Fin n) (Fin k) ℝ} :
    y ∈ gshSampleSet x₀ S Tbar ↔
      y = x₀ ∨ (∃ i : Fin m, y = x₀ + colVec S i) ∨
        (∃ j : Fin k, y = x₀ + colVec Tbar j) ∨
        (∃ (i : Fin m) (j : Fin k), y = x₀ + colVec S i + colVec Tbar j) := by
  rw [gshSampleSet_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, -, rfl⟩
    rcases a with _ | i <;> rcases b with _ | j
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl ⟨j, by simp⟩))
    · exact Or.inr (Or.inl ⟨i, by simp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact ⟨(none, none), Finset.mem_univ _, by simp⟩
    · exact ⟨(some i, none), Finset.mem_univ _, by simp⟩
    · exact ⟨(none, some j), Finset.mem_univ _, by simp⟩
    · exact ⟨(some i, some j), Finset.mem_univ _, rfl⟩

/-- The base point `x₀` belongs to `gshSampleSet x₀ S Tbar`. -/
theorem self_mem_gshSampleSet {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    x₀ ∈ gshSampleSet x₀ S Tbar := mem_gshSampleSet_iff.mpr (Or.inl rfl)

/-- Each shifted first-stage point `x₀ + colVec S i` belongs to `gshSampleSet x₀ S Tbar`. -/
theorem add_colVec_left_mem_gshSampleSet {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) (i : Fin m) :
    x₀ + colVec S i ∈ gshSampleSet x₀ S Tbar := mem_gshSampleSet_iff.mpr (Or.inr (Or.inl ⟨i, rfl⟩))

/-- Each shifted second-stage point `x₀ + colVec Tbar j` belongs to `gshSampleSet x₀ S Tbar`. -/
theorem add_colVec_right_mem_gshSampleSet {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    x₀ + colVec Tbar j ∈ gshSampleSet x₀ S Tbar :=
  mem_gshSampleSet_iff.mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))

/-- Each doubly shifted point `x₀ + colVec S i + colVec Tbar j` lies in `gshSampleSet`. -/
theorem add_colVec_add_colVec_mem_gshSampleSet {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    x₀ + colVec S i + colVec Tbar j ∈ gshSampleSet x₀ S Tbar :=
  mem_gshSampleSet_iff.mpr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩)))

/-- Translation identity: `gshSampleSet x₀ S Tbar = (gshSampleSet 0 S Tbar).image (x₀ + ·)`. -/
theorem gshSampleSet_eq_image_add {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    gshSampleSet x₀ S Tbar = (gshSampleSet 0 S Tbar).image (fun y ↦ x₀ + y) := by
  rw [gshSampleSet_def, gshSampleSet_def, Finset.image_image]
  congr 1; funext ⟨a, b⟩; simp [add_assoc]

/-- The cardinality of `gshSampleSet x₀ S Tbar` is independent of the base point `x₀`. -/
theorem card_gshSampleSet_eq_zero {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    (gshSampleSet x₀ S Tbar).card = (gshSampleSet 0 S Tbar).card := by
  rw [gshSampleSet_eq_image_add, Finset.card_image_of_injective _ (add_right_injective x₀)]

/-- Linear transformation identity for `gshSampleSet` under left multiplication by `N`. -/
theorem gshSampleSet_mul_left {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    gshSampleSet (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N x₀) (N * S) (N * Tbar) =
      (gshSampleSet x₀ S Tbar).image (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N) := by
  rw [gshSampleSet_def, gshSampleSet_def, Finset.image_image]
  congr 1; funext ⟨a, b⟩
  rcases a with _ | i <;> rcases b with _ | j <;> simp [colVec_mul_eq_toEuclideanCLM]

/-- Origin specialization of `gshSampleSet_mul_left`. -/
theorem gshSampleSet_zero_mul_left {n m k : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    gshSampleSet 0 (N * S) (N * Tbar) =
      (gshSampleSet 0 S Tbar).image (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N) := by
  simpa using gshSampleSet_mul_left (0 : EuclideanSpace ℝ (Fin n)) N S Tbar

/-- Right multiplication by `σ.permMatrix ℝ` reindexes the columns of `S` by `σ.symm`. -/
theorem colVec_mul_permMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    colVec (S * σ.permMatrix ℝ) j = colVec S (σ.symm j) := by
  ext i; rw [colVec_apply, colVec_apply]
  change (S.row i ᵥ* σ.permMatrix ℝ) j = S i (σ.symm j); rw [Matrix.vecMul_permMatrix]; rfl

/-- Column-permutation invariance of `gshSampleSet`. -/
theorem gshSampleSet_mul_permMatrix {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ)
    (σ₁ : Equiv.Perm (Fin m)) (σ₂ : Equiv.Perm (Fin k)) :
    gshSampleSet x₀ (S * σ₁.permMatrix ℝ) (Tbar * σ₂.permMatrix ℝ) = gshSampleSet x₀ S Tbar := by
  ext y; simp only [mem_gshSampleSet_iff, colVec_mul_permMatrix]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨σ₁.symm i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨σ₂.symm j, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨σ₁.symm i, σ₂.symm j, rfl⟩))
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨σ₁ i, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨σ₂ j, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨σ₁ i, σ₂ j, by simp⟩))

/-- Cardinality upper bound: `(gshSampleSet x₀ S Tbar).card ≤ (m + 1) * (k + 1)`. -/
theorem card_gshSampleSet_le {n m k : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    (gshSampleSet x₀ S Tbar).card ≤ (m + 1) * (k + 1) := by
  rw [gshSampleSet_def]; exact Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])

/-- Locality of the uniform GSH: if `f` and `g` agree on `gshSampleSet x₀ S Tbar`, then
`simplexHessianUnif f x₀ S Tbar = simplexHessianUnif g x₀ S Tbar`. -/
theorem simplexHessianUnif_congr_on_gshSampleSet {n m k : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin m) ℝ} {Tbar : Matrix (Fin n) (Fin k) ℝ}
    (hfg : ∀ y ∈ gshSampleSet x₀ S Tbar, f y = g y) :
    simplexHessianUnif f x₀ S Tbar = simplexHessianUnif g x₀ S Tbar := by
  rw [simplexHessianUnif_eq_pinv_mul_pinv, simplexHessianUnif_eq_pinv_mul_pinv]
  congr 2; ext i j; simp only [Matrix.of_apply]
  rw [hfg _ (add_colVec_add_colVec_mem_gshSampleSet x₀ S Tbar i j),
    hfg _ (add_colVec_left_mem_gshSampleSet x₀ S Tbar i),
    hfg _ (add_colVec_right_mem_gshSampleSet x₀ S Tbar j), hfg _ (self_mem_gshSampleSet x₀ S Tbar)]

end GSHSampleSet

/-! ### 2. Minimal poised sets for the GSH and square-matrix full-rank bridge -/

section MinimalPoisedDef

/-- A square real `n × n` matrix is a unit if and only if it has full rank `n`. -/
theorem isUnit_iff_rank_eq_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : IsUnit A ↔ A.rank = n := by
  refine ⟨fun hA ↦ by simpa using Matrix.rank_of_isUnit A hA, fun hrank ↦ ?_⟩
  exact ⟨⟨A, A.pinv, mul_pinv_eq_one_of_rank_eq_card hrank,
    pinv_mul_eq_one_of_rank_eq_card hrank⟩, rfl⟩

/-- `gshSampleSet x₀ S Tbar` is a **minimal poised set for the GSH** at `x₀` if `S` and `Tbar` are
full-rank `n × n` matrices and `gshSampleSet x₀ S Tbar` has `(n + 1) * (n + 2) / 2` points. -/
def IsMinimalPoisedGSH {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S Tbar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.rank = n ∧ Tbar.rank = n ∧ (gshSampleSet x₀ S Tbar).card = (n + 1) * (n + 2) / 2

/-- Definitional equivalence for `IsMinimalPoisedGSH`. -/
theorem isMinimalPoisedGSH_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S Tbar : Matrix (Fin n) (Fin n) ℝ) :
    IsMinimalPoisedGSH x₀ S Tbar ↔
      S.rank = n ∧ Tbar.rank = n ∧ (gshSampleSet x₀ S Tbar).card = (n + 1) * (n + 2) / 2 := by rfl

/-- Logical characterization of `IsMinimalPoisedGSH`. -/
@[simp, grind =]
theorem isMinimalPoisedGSH_iff {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {S Tbar : Matrix (Fin n) (Fin n) ℝ} :
    IsMinimalPoisedGSH x₀ S Tbar ↔
      S.rank = n ∧ Tbar.rank = n ∧ (gshSampleSet x₀ S Tbar).card = (n + 1) * (n + 2) / 2 := by rfl

/-- Being a minimal poised set for the GSH is independent of the base point `x₀`. -/
theorem isMinimalPoisedGSH_translate_iff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S Tbar : Matrix (Fin n) (Fin n) ℝ) :
    IsMinimalPoisedGSH x₀ S Tbar ↔ IsMinimalPoisedGSH 0 S Tbar := by
  simp only [isMinimalPoisedGSH_iff, card_gshSampleSet_eq_zero]

end MinimalPoisedDef

/-! ### 3. Canonical matrices `E_ℓ`, structured families `U_ℓ`, and Proposition 5.1 -/

section CanonicalMinimalSets

/-- The `ℓ`-th canonical minimal direction matrix `E_ℓ ∈ ℝ^{n × n}` indexed by `Option (Fin n)`:
`none` gives `E₀ = 1`, and `some l` gives `E_l` with `l`-th column `-e_l` and `j`-th column
`e_j - e_l` for `j ≠ l`. -/
def canonicalMinMatrix {n : ℕ} (ℓ : Option (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  match ℓ with
  | none => 1
  | some l => Matrix.of fun i j ↦ if i = l then (-1 : ℝ) else if i = j then 1 else 0

/-- For `ℓ = none`, `canonicalMinMatrix none = 1`. -/
@[simp]
theorem canonicalMinMatrix_none {n : ℕ} : canonicalMinMatrix (n := n) none = 1 := by rfl

/-- Definitional matrix formula for `canonicalMinMatrix (some l)`. -/
theorem canonicalMinMatrix_some_def {n : ℕ} (l : Fin n) :
    canonicalMinMatrix (some l) =
      Matrix.of fun i j ↦ if i = l then (-1 : ℝ) else if i = j then 1 else 0 := by rfl

/-- Entrywise formula for `canonicalMinMatrix (some l)`. -/
@[simp, grind =]
theorem canonicalMinMatrix_some_apply {n : ℕ} (l i j : Fin n) :
    canonicalMinMatrix (some l) i j = if i = l then (-1 : ℝ) else if i = j then 1 else 0 := by rfl

/-- Every canonical minimal direction matrix `E_ℓ` is an involution: `E_ℓ * E_ℓ = 1`. -/
theorem canonicalMinMatrix_mul_self {n : ℕ} (ℓ : Option (Fin n)) :
    canonicalMinMatrix ℓ * canonicalMinMatrix ℓ = 1 := by
  cases ℓ with
  | none => simp
  | some l =>
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    rcases eq_or_ne i l with rfl | hil
    · simp only [canonicalMinMatrix_some_apply, ↓reduceIte, neg_mul, one_mul,
        Finset.sum_neg_distrib]
      rcases eq_or_ne i k with rfl | hik
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp
      · have hsplit :
            ∑ j : Fin n, (if j = i then (-1 : ℝ) else if j = k then 1 else 0) =
              (-1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (if j = k then (1 : ℝ) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, add_right_inj]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [hsplit, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
          (fun hk ↦ (hk (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)).elim)]
        simp [hik]
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hil, Ne.symm hji]) (by simp)]; simp [hil]

/-- Every canonical minimal direction matrix `E_ℓ` is invertible. -/
theorem isUnit_canonicalMinMatrix {n : ℕ} (ℓ : Option (Fin n)) : IsUnit (canonicalMinMatrix ℓ) :=
  ⟨⟨canonicalMinMatrix ℓ, canonicalMinMatrix ℓ,
    canonicalMinMatrix_mul_self ℓ, canonicalMinMatrix_mul_self ℓ⟩, rfl⟩

/-- Every canonical minimal direction matrix `E_ℓ` has full rank `n`. -/
theorem rank_canonicalMinMatrix {n : ℕ} (ℓ : Option (Fin n)) : (canonicalMinMatrix ℓ).rank = n :=
  (isUnit_iff_rank_eq_fin _).mp (isUnit_canonicalMinMatrix ℓ)

/-- Every canonical minimal direction matrix `E_ℓ` is its own inverse. -/
theorem inv_canonicalMinMatrix {n : ℕ} (ℓ : Option (Fin n)) :
    (canonicalMinMatrix ℓ)⁻¹ = canonicalMinMatrix ℓ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_canonicalMinMatrix ℓ)
  calc (canonicalMinMatrix ℓ)⁻¹
      = ((canonicalMinMatrix ℓ)⁻¹ * canonicalMinMatrix ℓ) * canonicalMinMatrix ℓ := by
        rw [Matrix.mul_assoc, canonicalMinMatrix_mul_self, Matrix.mul_one]
    _ = canonicalMinMatrix ℓ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- The structured second-stage direction matrix `U_ℓ = S * E_ℓ` associated with `S` and
`ℓ : Option (Fin n)`. -/
def minimalDirMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := S * canonicalMinMatrix ℓ

/-- Definitional unfolding of `minimalDirMatrix`. -/
theorem minimalDirMatrix_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    minimalDirMatrix S ℓ = S * canonicalMinMatrix ℓ := by rfl

/-- For `ℓ = none`, `minimalDirMatrix S none = S`. -/
@[simp]
theorem minimalDirMatrix_none {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    minimalDirMatrix S none = S := by
  rw [minimalDirMatrix_def, canonicalMinMatrix_none, Matrix.mul_one]

/-- For `ℓ = some l`, the `l`-th column of `minimalDirMatrix S (some l)` equals `-colVec S l`. -/
theorem colVec_minimalDirMatrix_some_self {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    colVec (minimalDirMatrix S (some l)) l = -colVec S l := by
  ext i
  rw [colVec_apply, minimalDirMatrix_def, Matrix.mul_apply, PiLp.neg_apply, colVec_apply,
    Finset.sum_eq_single l (fun r _ hrl ↦ by simp [hrl]) (by simp)]; simp

/-- For `ℓ = some l` and `j ≠ l`, the `j`-th column of `minimalDirMatrix S (some l)` equals
`colVec S j - colVec S l`. -/
theorem colVec_minimalDirMatrix_some_ne {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {l j : Fin n}
    (hjl : j ≠ l) : colVec (minimalDirMatrix S (some l)) j = colVec S j - colVec S l := by
  ext i
  rw [colVec_apply, minimalDirMatrix_def, Matrix.mul_apply, PiLp.sub_apply, colVec_apply,
    colVec_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    Finset.sum_eq_single j (fun r hr hrj ↦ by simp [(Finset.mem_erase.mp hr).1, hrj])
      (fun hj ↦ (hj (Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ j⟩)).elim)]
  simp only [canonicalMinMatrix_some_apply, ↓reduceIte, hjl]; ring

/-- `minimalDirMatrix S ℓ` has the same rank as `S`. -/
theorem rank_minimalDirMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    (minimalDirMatrix S ℓ).rank = S.rank := by
  rw [minimalDirMatrix_def]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_canonicalMinMatrix ℓ))

/-- Shift identity relating the `some l` sample set to the `none` sample set shifted by `-sˡ`:
`gshSampleSet x₀ S (minimalDirMatrix S (some l)) = gshSampleSet (x₀ - colVec S l) S S`. -/
theorem gshSampleSet_minimalDirMatrix_some {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    gshSampleSet x₀ S (minimalDirMatrix S (some l)) = gshSampleSet (x₀ - colVec S l) S S := by
  ext y; simp only [mem_gshSampleSet_iff]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inl ⟨l, by abel⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, l, by abel⟩))
    · rcases eq_or_ne j l with rfl | hjl
      · rw [colVec_minimalDirMatrix_some_self]; exact Or.inl (by abel)
      · rw [colVec_minimalDirMatrix_some_ne S hjl]; exact Or.inr (Or.inl ⟨j, by abel⟩)
    · rcases eq_or_ne j l with rfl | hjl
      · rw [colVec_minimalDirMatrix_some_self]; exact Or.inr (Or.inl ⟨i, by abel⟩)
      · rw [colVec_minimalDirMatrix_some_ne S hjl]; exact Or.inr (Or.inr (Or.inr ⟨i, j, by abel⟩))
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨l, by rw [colVec_minimalDirMatrix_some_self]; abel⟩))
    · rcases eq_or_ne i l with rfl | hil
      · exact Or.inl (by abel)
      · exact Or.inr (Or.inr (Or.inl ⟨i, by rw [colVec_minimalDirMatrix_some_ne S hil]; abel⟩))
    · rcases eq_or_ne j l with rfl | hjl
      · exact Or.inl (by abel)
      · exact Or.inr (Or.inr (Or.inl ⟨j, by rw [colVec_minimalDirMatrix_some_ne S hjl]; abel⟩))
    · rcases eq_or_ne j l with rfl | hjl
      · exact Or.inr (Or.inl ⟨i, by abel⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨i, j, by rw [colVec_minimalDirMatrix_some_ne S hjl]; abel⟩))

/-- Exact four-part set decomposition of `gshSampleSet x₀ S S` (`ℓ = none`, eq. `(26)`). -/
theorem gshSampleSet_self_eq_union {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    gshSampleSet x₀ S S =
      {x₀} ∪ Finset.univ.image (fun i : Fin n ↦ x₀ + colVec S i) ∪
        Finset.univ.image (fun i : Fin n ↦ x₀ + (2 : ℝ) • colVec S i) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).image
          (fun p ↦ x₀ + colVec S p.1 + colVec S p.2) := by
  ext y
  simp only [mem_gshSampleSet_iff, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr ⟨i, j, hij, rfl⟩
      · exact Or.inl (Or.inr ⟨i, by rw [two_smul, add_assoc]⟩)
      · exact Or.inr ⟨j, i, hji, by abel⟩
  · rintro (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, i, by rw [two_smul, add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))

/-- Exact five-part set decomposition of `gshSampleSet x₀ S (minimalDirMatrix S (some l))`
(eq. `(25)`). -/
theorem gshSampleSet_minimalDirMatrix_some_eq_union {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    gshSampleSet x₀ S (minimalDirMatrix S (some l)) =
      {x₀} ∪ Finset.univ.image (fun i : Fin n ↦ x₀ + colVec S i) ∪
        {x₀ - colVec S l} ∪
        (Finset.univ.filter (fun i : Fin n ↦ i ≠ l)).image
          (fun i ↦ x₀ + colVec S i - colVec S l) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2 ∧ p.1 ≠ l ∧ p.2 ≠ l)).image
          (fun p ↦ x₀ + colVec S p.1 + colVec S p.2 - colVec S l) := by
  ext y; rw [gshSampleSet_minimalDirMatrix_some]
  simp only [mem_gshSampleSet_iff, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr rfl))
    · rcases eq_or_ne i l with rfl | hil
      · exact Or.inl (Or.inl (Or.inl (Or.inl (by abel))))
      · exact Or.inl (Or.inr ⟨i, hil, by abel⟩)
    · rcases eq_or_ne j l with rfl | hjl
      · exact Or.inl (Or.inl (Or.inl (Or.inl (by abel))))
      · exact Or.inl (Or.inr ⟨j, hjl, by abel⟩)
    · rcases eq_or_ne i l with rfl | hil
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, by abel⟩)))
      · rcases eq_or_ne j l with rfl | hjl
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by abel⟩)))
        · rcases le_total i j with hij | hji
          · exact Or.inr ⟨i, j, ⟨hij, hil, hjl⟩, by abel⟩
          · exact Or.inr ⟨j, i, ⟨hji, hjl, hil⟩, by abel⟩
  · rintro ((((rfl | ⟨i, rfl⟩) | rfl) | ⟨i, -, rfl⟩) | ⟨i, j, -, rfl⟩)
    · exact Or.inr (Or.inl ⟨l, by abel⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, l, by abel⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, by abel⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, by abel⟩))

private def liftDir {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  Fin.cases 0 (colVec S) a

private def upperTriParam {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) : EuclideanSpace ℝ (Fin n) :=
  liftDir S p.1.1 + liftDir S p.1.2

private lemma image_upperTriParam_eq_gshSampleSet {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Finset.univ.image (upperTriParam S) = gshSampleSet 0 S S := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_gshSampleSet_iff, zero_add]
  constructor
  · rintro ⟨⟨⟨a, b⟩, -⟩, rfl⟩
    dsimp [upperTriParam, liftDir]
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inl ⟨j, by simp⟩))
    · exact Or.inr (Or.inl ⟨i, by simp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))
  · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, rfl⟩)
    · exact ⟨⟨(0, 0), le_rfl⟩, by simp [upperTriParam, liftDir]⟩
    · exact ⟨⟨(0, i.succ), Fin.zero_le _⟩, by simp [upperTriParam, liftDir]⟩
    · exact ⟨⟨(0, j.succ), Fin.zero_le _⟩, by simp [upperTriParam, liftDir]⟩
    · rcases le_total i j with hij | hji
      · exact ⟨⟨(i.succ, j.succ), Fin.succ_le_succ_iff.mpr hij⟩, by simp [upperTriParam, liftDir]⟩
      · exact ⟨⟨(j.succ, i.succ), Fin.succ_le_succ_iff.mpr hji⟩,
          by simp [upperTriParam, liftDir, add_comm]⟩

private lemma liftDir_one_apply {n : ℕ} (a : Fin (n + 1)) (r : Fin n) :
    liftDir (1 : Matrix (Fin n) (Fin n) ℝ) a r = if a = r.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp [liftDir, eq_comm, Fin.succ_ne_zero]
  · simp [liftDir, Fin.succ_inj, eq_comm]

private lemma injective_upperTriParam_one {n : ℕ} :
    Function.Injective (upperTriParam (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq; dsimp only at h₁ h₂
  have hcoord : ∀ r : Fin n,
      (if a₁ = r.succ then (1 : ℝ) else 0) + (if b₁ = r.succ then 1 else 0) =
        (if a₂ = r.succ then 1 else 0) + (if b₂ = r.succ then 1 else 0) := fun r ↦ by
    simpa only [upperTriParam, PiLp.add_apply, liftDir_one_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v r) heq
  have hor : ∀ r : Fin n, (a₁ = r.succ ∨ b₁ = r.succ) ↔ (a₂ = r.succ ∨ b₂ = r.succ) := fun r ↦ by
    have hiff : ∀ x y : Fin (n + 1), (x = r.succ ∨ y = r.succ) ↔
        (if x = r.succ then (1 : ℝ) else 0) + (if y = r.succ then 1 else 0) ≠ 0 := fun x y ↦ by
      by_cases hx : x = r.succ <;> by_cases hy : y = r.succ <;> simp [hx, hy]
    rw [hiff, hiff, hcoord r]
  have hand : ∀ r : Fin n, (a₁ = r.succ ∧ b₁ = r.succ) ↔ (a₂ = r.succ ∧ b₂ = r.succ) := fun r ↦ by
    have hiff : ∀ x y : Fin (n + 1), (x = r.succ ∧ y = r.succ) ↔
        (if x = r.succ then (1 : ℝ) else 0) + (if y = r.succ then 1 else 0) = 2 := fun x y ↦ by
      by_cases hx : x = r.succ <;> by_cases hy : y = r.succ <;> simp [hx, hy]; norm_num
    rw [hiff, hiff, hcoord r]
  have heq_pair : a₁ = a₂ ∧ b₁ = b₂ := by
    rcases eq_or_lt_of_le h₁ with rfl | hlt
    · rcases Fin.eq_zero_or_eq_succ a₁ with rfl | ⟨i, rfl⟩
      · have h0 : ∀ x : Fin (n + 1), (∀ r : Fin n, x ≠ r.succ) → x = 0 := fun x hx ↦ by
          rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨r, rfl⟩
          · rfl
          · exact (hx r rfl).elim
        refine ⟨(h0 a₂ fun r ha ↦ ?_).symm, (h0 b₂ fun r hb ↦ ?_).symm⟩
        · rcases (hor r).mpr (Or.inl ha) with h | h <;> exact Fin.succ_ne_zero r h.symm
        · rcases (hor r).mpr (Or.inr hb) with h | h <;> exact Fin.succ_ne_zero r h.symm
      · obtain ⟨ha, hb⟩ := (hand i).mp ⟨rfl, rfl⟩; exact ⟨ha.symm, hb.symm⟩
    · rcases Fin.eq_zero_or_eq_succ b₁ with hb0 | ⟨j, rfl⟩
      · exact (not_lt_of_ge (Fin.zero_le a₁) (hb0 ▸ hlt)).elim
      · rcases Fin.eq_zero_or_eq_succ a₁ with rfl | ⟨i, rfl⟩
        · have hj_or := (hor j).mp (Or.inr rfl)
          have hj_not_and : ¬ (a₂ = j.succ ∧ b₂ = j.succ) := fun h ↦
            Fin.succ_ne_zero j ((hand j).mpr h).1.symm
          have hsub : ∀ x : Fin (n + 1), (x = a₂ ∨ x = b₂) → x = 0 ∨ x = j.succ := fun x hx ↦ by
            rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨r, rfl⟩
            · exact Or.inl rfl
            · rcases (hor r).mpr (by rcases hx with rfl | rfl <;> tauto) with h | h
              · exact (Fin.succ_ne_zero r h.symm).elim
              · exact Or.inr h.symm
          rcases hsub a₂ (Or.inl rfl) with ha0 | haj <;>
            rcases hsub b₂ (Or.inr rfl) with hb0 | hbj
          · rcases hj_or with h | h <;> exact (Fin.succ_ne_zero j (by simp_all)).elim
          · exact ⟨ha0.symm, hbj.symm⟩
          · exact (not_lt_of_ge (hb0 ▸ haj ▸ h₂) (Fin.succ_pos j)).elim
          · exact (hj_not_and ⟨haj, hbj⟩).elim
        · rcases (hor i).mp (Or.inl rfl) with ha | hb <;>
            rcases (hor j).mp (Or.inr rfl) with ha' | hb'
          · exact (hlt.ne (ha.symm.trans ha')).elim
          · exact ⟨ha.symm, hb'.symm⟩
          · exact (not_lt_of_ge (ha' ▸ hb ▸ h₂) hlt).elim
          · exact (hlt.ne (hb.symm.trans hb')).elim
  exact Subtype.ext (Prod.ext heq_pair.1 heq_pair.2)

private lemma card_gshSampleSet_minimalDirMatrix_eq_zero {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    (gshSampleSet x₀ S (minimalDirMatrix S ℓ)).card = (gshSampleSet 0 S S).card := by
  cases ℓ with
  | none => rw [minimalDirMatrix_none, card_gshSampleSet_eq_zero]
  | some l => rw [gshSampleSet_minimalDirMatrix_some, card_gshSampleSet_eq_zero]

/-- **Cardinality upper bound for structured GSH sample sets**: `gshSampleSet x₀ S
(minimalDirMatrix S ℓ)` contains at most `(n + 1) * (n + 2) / 2` distinct points for any square
matrix `S ∈ ℝ^{n × n}`. -/
theorem card_gshSampleSet_minimalDirMatrix_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (ℓ : Option (Fin n)) :
    (gshSampleSet x₀ S (minimalDirMatrix S ℓ)).card ≤ (n + 1) * (n + 2) / 2 := by
  rw [card_gshSampleSet_minimalDirMatrix_eq_zero, ← image_upperTriParam_eq_gshSampleSet]
  exact Finset.card_image_le.trans_eq (by simpa using card_upperTriIdx (n + 1))

private lemma injective_toEuclideanCLM_of_isUnit {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsUnit N) : Function.Injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N) := by
  obtain ⟨u, rfl⟩ := hN
  refine Function.LeftInverse.injective
    (g := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (↑(u⁻¹))) fun y ↦ ?_
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (↑(u⁻¹)) *
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (u : Matrix _ _ ℝ)) y = y
  rw [← map_mul, Units.inv_mul, map_one, one_apply_eq_self]

/-- **Exact cardinality for full-rank structured GSH sample sets**: if `S ∈ ℝ^{n × n}` has full
rank `n`, then `gshSampleSet x₀ S (minimalDirMatrix S ℓ)` has exactly `(n + 1) * (n + 2) / 2`
distinct points. -/
theorem card_gshSampleSet_minimalDirMatrix_eq {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    (gshSampleSet x₀ S (minimalDirMatrix S ℓ)).card = (n + 1) * (n + 2) / 2 := by
  have himg : gshSampleSet 0 S S =
      (gshSampleSet 0 (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).image
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) S) := by
    simpa [Matrix.mul_one] using
      gshSampleSet_zero_mul_left S (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [card_gshSampleSet_minimalDirMatrix_eq_zero, himg, Finset.card_image_of_injective _
    (injective_toEuclideanCLM_of_isUnit ((isUnit_iff_rank_eq_fin S).mpr hS)),
    ← image_upperTriParam_eq_gshSampleSet, Finset.card_image_of_injective _
    injective_upperTriParam_one]
  simpa using card_upperTriIdx (n + 1)

/-- Whenever `S` has full rank `n`, `gshSampleSet x₀ S (minimalDirMatrix S ℓ)` is a minimal poised
set for the GSH at `x₀`. -/
theorem isMinimalPoisedGSH_minimalDirMatrix {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.rank = n) (ℓ : Option (Fin n)) :
    IsMinimalPoisedGSH x₀ S (minimalDirMatrix S ℓ) :=
  ⟨hS, (rank_minimalDirMatrix S ℓ).trans hS, card_gshSampleSet_minimalDirMatrix_eq x₀ hS ℓ⟩

/-- Each `ℓ`-th canonical minimal poised set `gshSampleSet x₀ 1 (canonicalMinMatrix ℓ)` is a
minimal poised set for the GSH at `x₀`. -/
theorem isMinimalPoisedGSH_canonicalMinMatrix {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (ℓ : Option (Fin n)) :
    IsMinimalPoisedGSH x₀ 1 (canonicalMinMatrix ℓ) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by simp
  simpa [minimalDirMatrix_def, Matrix.one_mul] using isMinimalPoisedGSH_minimalDirMatrix x₀ h1 ℓ

end CanonicalMinimalSets

/-! ### 4. Invariance under invertible maps, permutations, and scaling -/

section Invariance

private lemma isUnit_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsUnit (σ.permMatrix ℝ) := by
  refine ⟨⟨σ.permMatrix ℝ, (σ⁻¹).permMatrix ℝ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  · rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- **Linear and column-permutation invariance of minimal poised GSH sets**: multiplying `S` and
`Tbar` on the left by an invertible matrix `N` and on the right by permutation matrices preserves
`IsMinimalPoisedGSH`. -/
theorem isMinimalPoisedGSH_mul_iff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S Tbar : Matrix (Fin n) (Fin n) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : IsUnit N)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsMinimalPoisedGSH x₀ (N * S * σ₁.permMatrix ℝ) (N * Tbar * σ₂.permMatrix ℝ) ↔
      IsMinimalPoisedGSH x₀ S Tbar := by
  have hNdet := (Matrix.isUnit_iff_isUnit_det _).mp hN
  have hrank : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      (N * A * σ.permMatrix ℝ).rank = A.rank := fun A σ ↦ by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_permMatrix σ)),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hNdet]
  have hcard :
      (gshSampleSet x₀ (N * S * σ₁.permMatrix ℝ) (N * Tbar * σ₂.permMatrix ℝ)).card =
        (gshSampleSet x₀ S Tbar).card := by
    rw [gshSampleSet_mul_permMatrix, card_gshSampleSet_eq_zero, gshSampleSet_zero_mul_left,
      Finset.card_image_of_injective _ (injective_toEuclideanCLM_of_isUnit hN),
      ← card_gshSampleSet_eq_zero x₀]
  simp only [isMinimalPoisedGSH_iff, hrank, hcard]

/-- Nonzero scalar rescaling and right column permutations preserve `IsMinimalPoisedGSH`. -/
theorem isMinimalPoisedGSH_smul_iff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S Tbar : Matrix (Fin n) (Fin n) ℝ) {β : ℝ} (hβ : β ≠ 0)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsMinimalPoisedGSH x₀ (β • S * σ₁.permMatrix ℝ) (β • Tbar * σ₂.permMatrix ℝ) ↔
      IsMinimalPoisedGSH x₀ S Tbar := by
  have hN : IsUnit (β • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨⟨β • 1, β⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ, one_smul,
        Matrix.mul_one],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul,
        Matrix.mul_one]⟩, rfl⟩
  simpa [Matrix.smul_mul, Matrix.one_mul] using isMinimalPoisedGSH_mul_iff x₀ S Tbar hN σ₁ σ₂

end Invariance

/-! ### 5. Planar benchmark configurations in `ℝ²` -/

section PlanarExamples

private lemma fin2_eq_iff (y v : EuclideanSpace ℝ (Fin 2)) : y = v ↔ y 0 = v 0 ∧ y 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-- The 2nd canonical minimal poised set in `ℝ²` at the origin equals
`{(0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (2, -1)}`. -/
theorem gshSampleSet_canonicalMinMatrix_fin2 :
    gshSampleSet (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (canonicalMinMatrix (some (1 : Fin 2))) =
      {WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1],
       WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, -1]} := by
  have heq := gshSampleSet_minimalDirMatrix_some (0 : EuclideanSpace ℝ (Fin 2))
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Fin 2)
  rw [minimalDirMatrix_def, Matrix.one_mul] at heq
  rw [heq]; ext y
  simp only [mem_gshSampleSet_iff, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton,
    fin2_eq_iff, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, colVec_apply,
    Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num; tauto

/-- Six-point sample set in `ℝ²` consisting of the origin, four signed coordinate unit vectors, and
`(-1, -1)`: `{(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (-1, -1)}`. -/
noncomputable def nonMinGSHSixSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
   WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, -1]}

/-- Definitional unfolding of `nonMinGSHSixSet`. -/
theorem nonMinGSHSixSet_def :
    nonMinGSHSixSet =
      {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
       WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![-1, -1]} := by
  rfl

/-- `nonMinGSHSixSet` contains `6` distinct points in `ℝ²`. -/
theorem card_nonMinGSHSixSet : nonMinGSHSixSet.card = 6 := by
  rw [nonMinGSHSixSet_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, fin2_eq_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; norm_num)

/-- `nonMinGSHSixSet` is poised for quadratic interpolation in `ℝ²`. -/
theorem isPoisedQuadraticInterp_nonMinGSHSixSet : IsPoisedQuadraticInterp nonMinGSHSixSet := by
  rw [isPoisedQuadraticInterp_iff]
  refine ⟨card_nonMinGSHSixSet, fun α₀ α H hH hzero ↦ ?_⟩
  have hexpand : ∀ x₀ x₁ : ℝ, quadraticEval α₀ α H (WithLp.toLp 2 ![x₀, x₁]) =
      α₀ + α 0 * x₀ + α 1 * x₁ + (1 / 2) * H 0 0 * x₀ ^ 2 + H 0 1 * x₀ * x₁ +
        (1 / 2) * H 1 1 * x₁ ^ 2 := fun x₀ x₁ ↦ by
    have h10 : H 1 0 = H 0 1 := hH.apply 0 1
    rw [quadraticEval_eq_dotProduct]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.mulVec, dotProduct, h10]; ring
  have hp0 := hzero (WithLp.toLp 2 ![0, 0]) (by rw [nonMinGSHSixSet_def]; simp)
  have hp1 := hzero (WithLp.toLp 2 ![1, 0]) (by rw [nonMinGSHSixSet_def]; simp)
  have hp2 := hzero (WithLp.toLp 2 ![0, 1]) (by rw [nonMinGSHSixSet_def]; simp)
  have hp3 := hzero (WithLp.toLp 2 ![-1, 0]) (by rw [nonMinGSHSixSet_def]; simp)
  have hp4 := hzero (WithLp.toLp 2 ![0, -1]) (by rw [nonMinGSHSixSet_def]; simp)
  have hp5 := hzero (WithLp.toLp 2 ![-1, -1]) (by rw [nonMinGSHSixSet_def]; simp)
  rw [hexpand] at hp0 hp1 hp2 hp3 hp4 hp5
  have hH10 : H 1 0 = 0 := (hH.apply 0 1).trans (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · ext i; fin_cases i <;> (simp only [PiLp.zero_apply, Fin.zero_eta, Fin.mk_one]; linarith)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.zero_apply, Fin.zero_eta, Fin.mk_one]; first | exact hH10 | linarith)

private lemma mem_nonMinGSHSixSet_iff_coords (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ nonMinGSHSixSet ↔
      (y 0 = 0 ∧ y 1 = 0) ∨ (y 0 = 1 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 1 = 1) ∨
        (y 0 = -1 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 1 = -1) ∨ (y 0 = -1 ∧ y 1 = -1) := by
  rw [nonMinGSHSixSet_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, fin2_eq_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]

private lemma nonMinGSHSixSet_add_compat {s t : EuclideanSpace ℝ (Fin 2)}
    (ht : t ∈ nonMinGSHSixSet) (ht0 : t ≠ 0) (hst : s + t ∈ nonMinGSHSixSet) :
    ((s 0 = 1 ∧ s 1 = 0) → (t 0 = -1 ∧ t 1 = 0) ∨ (t 0 = -1 ∧ t 1 = -1)) ∧
    ((s 0 = 0 ∧ s 1 = 1) → (t 0 = 0 ∧ t 1 = -1) ∨ (t 0 = -1 ∧ t 1 = -1)) ∧
    ((s 0 = -1 ∧ s 1 = 0) → (t 0 = 1 ∧ t 1 = 0) ∨ (t 0 = 0 ∧ t 1 = -1)) ∧
    ((s 0 = 0 ∧ s 1 = -1) → (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = -1 ∧ t 1 = 0)) ∧
    ((s 0 = -1 ∧ s 1 = -1) → (t 0 = 1 ∧ t 1 = 0) ∨ (t 0 = 0 ∧ t 1 = 1)) := by
  have ht_ne : ¬ (t 0 = 0 ∧ t 1 = 0) := fun h ↦ ht0 ((fin2_eq_iff t 0).mpr h)
  rw [mem_nonMinGSHSixSet_iff_coords] at ht hst; simp only [PiLp.add_apply] at hst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨hs0', hs1'⟩
    rcases ht with ⟨ht0', ht1'⟩ | ⟨ht0', ht1'⟩ | ⟨ht0', ht1'⟩ | ⟨ht0', ht1'⟩ |
      ⟨ht0', ht1'⟩ | ⟨ht0', ht1'⟩
    · exact (ht_ne ⟨ht0', ht1'⟩).elim
    all_goals
      first
      | exact Or.inl ⟨ht0', ht1'⟩
      | exact Or.inr ⟨ht0', ht1'⟩
      | (rcases hst with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
          linarith)

private lemma colVec_fin2_ne_zero_and_ne {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.rank = 2) :
    colVec A 0 ≠ 0 ∧ colVec A 1 ≠ 0 ∧ colVec A 0 ≠ colVec A 1 := by
  have hdet : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_iff_rank_eq_fin A).mpr hA))
  rw [Matrix.det_fin_two] at hdet
  refine ⟨fun h ↦ hdet ?_, fun h ↦ hdet ?_, fun h ↦ hdet ?_⟩ <;>
    (obtain ⟨h0, h1⟩ := (fin2_eq_iff _ _).mp h; simp only [colVec_apply, PiLp.zero_apply] at h0 h1
     rw [h0, h1]; ring)

/-- Although poised for quadratic interpolation, `nonMinGSHSixSet` cannot be expressed as a minimal
poised set for the GSH at the origin. -/
theorem not_exists_isMinimalPoisedGSH_nonMinGSHSixSet :
    ¬ ∃ S Tbar : Matrix (Fin 2) (Fin 2) ℝ,
      IsMinimalPoisedGSH 0 S Tbar ∧ gshSampleSet 0 S Tbar = nonMinGSHSixSet := by
  rintro ⟨S, Tbar, hmin, hset⟩
  obtain ⟨hS, hT, -⟩ := isMinimalPoisedGSH_iff.mp hmin
  obtain ⟨hs0_ne, hs1_ne, hs_ne⟩ := colVec_fin2_ne_zero_and_ne hS
  obtain ⟨ht0_ne, ht1_ne, ht_ne⟩ := colVec_fin2_ne_zero_and_ne hT
  have hs_mem : ∀ i : Fin 2, colVec S i ∈ nonMinGSHSixSet := fun i ↦ by rw [← hset]; simp
  have ht_mem : ∀ j : Fin 2, colVec Tbar j ∈ nonMinGSHSixSet := fun j ↦ by rw [← hset]; simp
  have hst_mem : ∀ i j : Fin 2, colVec S i + colVec Tbar j ∈ nonMinGSHSixSet := fun i j ↦ by
    rw [← hset]; simpa using add_colVec_add_colVec_mem_gshSampleSet 0 S Tbar i j
  have hc00 := nonMinGSHSixSet_add_compat (ht_mem 0) ht0_ne (hst_mem 0 0)
  have hc01 := nonMinGSHSixSet_add_compat (ht_mem 1) ht1_ne (hst_mem 0 1)
  have hc10 := nonMinGSHSixSet_add_compat (ht_mem 0) ht0_ne (hst_mem 1 0)
  have hc11 := nonMinGSHSixSet_add_compat (ht_mem 1) ht1_ne (hst_mem 1 1)
  have hs_diff : ¬ (colVec S 0 0 = colVec S 1 0 ∧ colVec S 0 1 = colVec S 1 1) :=
    fun h ↦ hs_ne ((fin2_eq_iff _ _).mpr h)
  have ht_diff : ¬ (colVec Tbar 0 0 = colVec Tbar 1 0 ∧ colVec Tbar 0 1 = colVec Tbar 1 1) :=
    fun h ↦ ht_ne ((fin2_eq_iff _ _).mpr h)
  rcases (mem_nonMinGSHSixSet_iff_coords _).mp (hs_mem 0) with h0 | h0 | h0 | h0 | h0 | h0
  · exact hs0_ne ((fin2_eq_iff _ 0).mpr h0)
  all_goals
    rcases (mem_nonMinGSHSixSet_iff_coords _).mp (hs_mem 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exact hs1_ne ((fin2_eq_iff _ 0).mpr h1)
    all_goals
      first
      | exact hs_diff ⟨h0.1.trans h1.1.symm, h0.2.trans h1.2.symm⟩
      | (have hA0 := by first | exact hc00.1 h0 | exact hc00.2.1 h0 | exact hc00.2.2.1 h0 |
          exact hc00.2.2.2.1 h0 | exact hc00.2.2.2.2 h0
         have hA1 := by first | exact hc01.1 h0 | exact hc01.2.1 h0 | exact hc01.2.2.1 h0 |
          exact hc01.2.2.2.1 h0 | exact hc01.2.2.2.2 h0
         have hB0 := by first | exact hc10.1 h1 | exact hc10.2.1 h1 | exact hc10.2.2.1 h1 |
          exact hc10.2.2.2.1 h1 | exact hc10.2.2.2.2 h1
         have hB1 := by first | exact hc11.1 h1 | exact hc11.2.1 h1 | exact hc11.2.2.1 h1 |
          exact hc11.2.2.2.1 h1 | exact hc11.2.2.2.2 h1
         rcases hA0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;> rcases hB0 with ⟨c0, d0⟩ | ⟨c0, d0⟩
         all_goals first
           | linarith
           | (rcases hA1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hB1 with ⟨c1, d1⟩ | ⟨c1, d1⟩
              all_goals first | linarith | exact ht_diff ⟨by linarith, by linarith⟩))

end PlanarExamples

end Papers.arxiv_2304_03222
