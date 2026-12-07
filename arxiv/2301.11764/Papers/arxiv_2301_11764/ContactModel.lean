module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Diploid Bead Indexing, Contact Count Matrices, and Power-Law Distance System

This module formalizes the distance-based mathematical model for diploid 3D genome reconstruction
from partially phased Hi-C data in Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas,
*3D genome reconstruction from partially phased Hi-C data* (`arXiv:2301.11764v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.firstHomologIndex`, `Papers.arxiv_2301_11764.secondHomologIndex`,
  `Papers.arxiv_2301_11764.beadLocus`: indexing of the two homologous beads `x_i` (`z_i`) and
  `y_i` (`z_{n+i}`) in `Fin (2 * n)` and projection back to the genomic locus in `Fin n`.
* `Papers.arxiv_2301_11764.diploidBeadSeq`, `Papers.arxiv_2301_11764.beadCoordMatrix`:
  combined `2n`-bead sequence `(x_1, …, x_n, y_1, …, y_n)` in `ℝ³` and `m × 3` coordinate matrix.
* `Papers.arxiv_2301_11764.IsLocusPartition`, `Papers.arxiv_2301_11764.ambiguousCountMatrix`,
  `Papers.arxiv_2301_11764.partiallyAmbiguousCountMatrix`: locus partition `U ⊔ A` and contact
  count matrices `C^A`, `C^P` aggregated from `C^U`.
* `Papers.arxiv_2301_11764.beadDist`, `Papers.arxiv_2301_11764.powerLawUnambiguous`,
  `Papers.arxiv_2301_11764.SatisfiesFullContactSystem`: power-law relation
  `c^U_{i,j} = γ d_{i,j}^α` and the full partially phased contact system with noiseless
  consistency, rigid-motion invariance, homolog-swap invariance on `A`, and positive-scaling
  covariance.

## Source correspondence

* Section 2.1, Figure 1, and
  Figure 2: diploid bead sequence, locus partition, and contact count
  matrices `C^U`, `C^A`, `C^P`.
* Section 2.2: power-law relation and partially phased contact system.

## Formalization Notes

None. Distinct-locus (`i ≠ j`) and bead non-coincidence guards are stated explicitly where negative
exponents `‖z_i - z_j‖^α` (`α < 0`) appear.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

/-! ### §2.1 Contact count matrices and diploid bead indexing -/

/-- Index in `Fin (2 * n)` of the first-homolog bead `x_i` (`z_i`) at genomic locus `i`. -/
abbrev firstHomologIndex {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  Fin.cast (two_mul n).symm (Fin.castAdd n i)

/-- Index in `Fin (2 * n)` of the second-homolog bead `y_i` (`z_{n + i}`) at genomic locus `i`. -/
abbrev secondHomologIndex {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  Fin.cast (two_mul n).symm (Fin.natAdd n i)

@[simp, grind =] theorem val_firstHomologIndex {n : ℕ} (i : Fin n) :
    (firstHomologIndex i).1 = i.1 := rfl

@[simp, grind =] theorem val_secondHomologIndex {n : ℕ} (i : Fin n) :
    (secondHomologIndex i).1 = n + i.1 := rfl

/-- `firstHomologIndex` is injective. -/
theorem firstHomologIndex_injective {n : ℕ} :
    Function.Injective (firstHomologIndex (n := n)) := fun _ _ h ↦
  Fin.ext (by simpa [Fin.ext_iff] using h)

/-- `secondHomologIndex` is injective. -/
theorem secondHomologIndex_injective {n : ℕ} :
    Function.Injective (secondHomologIndex (n := n)) := fun _ _ h ↦
  Fin.ext (by simpa [Fin.ext_iff] using h)

/-- First-homolog bead indices and second-homolog bead indices are disjoint. -/
theorem firstHomologIndex_ne_secondHomologIndex {n : ℕ} (i j : Fin n) :
    firstHomologIndex i ≠ secondHomologIndex j := fun h ↦ by
  have hv := congr_arg Fin.val h
  simp only [val_firstHomologIndex, val_secondHomologIndex] at hv
  omega

/-- Underlying genomic locus in `Fin n` of a bead index `k : Fin (2 * n)`. -/
def beadLocus {n : ℕ} (k : Fin (2 * n)) : Fin n :=
  if hk : k.1 < n then ⟨k.1, hk⟩ else ⟨k.1 - n, by omega⟩

/-- Definitional unfolding of `beadLocus`. -/
theorem beadLocus_def {n : ℕ} (k : Fin (2 * n)) :
    beadLocus k = if hk : k.1 < n then ⟨k.1, hk⟩ else ⟨k.1 - n, by omega⟩ := by rfl

@[simp, grind =] theorem beadLocus_firstHomologIndex {n : ℕ} (i : Fin n) :
    beadLocus (firstHomologIndex i) = i := by simp [beadLocus, i.2]

@[simp, grind =] theorem beadLocus_secondHomologIndex {n : ℕ} (i : Fin n) :
    beadLocus (secondHomologIndex i) = i := by ext; simp [beadLocus]

/-- Combined `2n`-bead sequence `(x_1, …, x_n, y_1, …, y_n)` in `ℝ³` associated to homologous
chromosome configurations `x, y : Fin n → EuclideanSpace ℝ (Fin 3)`. -/
def diploidBeadSeq {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (k : Fin (2 * n)) : EuclideanSpace ℝ (Fin 3) :=
  if hk : k.1 < n then x ⟨k.1, hk⟩ else y ⟨k.1 - n, by omega⟩

/-- Definitional unfolding of `diploidBeadSeq`. -/
theorem diploidBeadSeq_def {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (k : Fin (2 * n)) :
    diploidBeadSeq x y k =
      if hk : k.1 < n then x ⟨k.1, hk⟩ else y ⟨k.1 - n, by omega⟩ := by rfl

@[simp, grind =] theorem diploidBeadSeq_castAdd {n : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    diploidBeadSeq x y (firstHomologIndex i) = x i := by simp [diploidBeadSeq, i.2]

@[simp, grind =] theorem diploidBeadSeq_natAdd {n : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    diploidBeadSeq x y (secondHomologIndex i) = y i := by simp [diploidBeadSeq]

/-- Characterization of pairwise distinctness of all `2n` beads in `diploidBeadSeq x y`. -/
theorem injective_diploidBeadSeq_iff {n : ℕ} {x y : Fin n → EuclideanSpace ℝ (Fin 3)} :
    Function.Injective (diploidBeadSeq x y) ↔
      Function.Injective x ∧ Function.Injective y ∧ ∀ i j : Fin n, x i ≠ y j := by
  refine ⟨fun hinj ↦
    ⟨fun i j hij ↦ firstHomologIndex_injective (hinj (by simpa using hij)),
     fun i j hij ↦ secondHomologIndex_injective (hinj (by simpa using hij)),
     fun i j hij ↦ firstHomologIndex_ne_secondHomologIndex i j (hinj (by simpa using hij))⟩, ?_⟩
  rintro ⟨hx, hy, hxy⟩ a b hab
  by_cases ha : a.1 < n <;> by_cases hb : b.1 < n <;>
    simp only [diploidBeadSeq, ha, hb, ↓reduceDIte] at hab
  · exact Fin.ext (by simpa [Fin.ext_iff] using hx hab)
  · exact False.elim (hxy _ _ hab)
  · exact False.elim (hxy _ _ hab.symm)
  · have hv : a.1 - n = b.1 - n := by simpa [Fin.ext_iff] using hy hab
    exact Fin.ext (by omega)

/-- The `m × 3` coordinate matrix `Z = [z_1, …, z_m]ᵀ ∈ ℝ^{m × 3}` of `z`. -/
def beadCoordMatrix {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun i c ↦ (z i).ofLp c

/-- Definitional unfolding of `beadCoordMatrix`. -/
theorem beadCoordMatrix_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    beadCoordMatrix z = Matrix.of fun i c ↦ (z i).ofLp c := by rfl

@[simp, grind =] theorem beadCoordMatrix_apply {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3))
    (i : Fin m) (c : Fin 3) : beadCoordMatrix z i c = (z i).ofLp c := by rfl

/-- Predicate stating that unambiguous loci `U` and ambiguous loci `A` partition `Fin n`. -/
def IsLocusPartition {n : ℕ} (U A : Finset (Fin n)) : Prop :=
  Disjoint U A ∧ U ∪ A = Finset.univ

/-- Definitional unfolding of `IsLocusPartition`. -/
theorem isLocusPartition_def {n : ℕ} (U A : Finset (Fin n)) :
    IsLocusPartition U A ↔ Disjoint U A ∧ U ∪ A = Finset.univ := Iff.rfl

@[simp, grind =] theorem isLocusPartition_iff {n : ℕ} {U A : Finset (Fin n)} :
    IsLocusPartition U A ↔ Disjoint U A ∧ ∀ i : Fin n, i ∈ U ∨ i ∈ A := by
  rw [IsLocusPartition, Finset.eq_univ_iff_forall]; simp only [Finset.mem_union]

/-- Every locus in `Fin n` belongs to `U` or `A` under `IsLocusPartition U A`. -/
theorem IsLocusPartition.mem_or_mem {n : ℕ} {U A : Finset (Fin n)}
    (h : IsLocusPartition U A) (i : Fin n) : i ∈ U ∨ i ∈ A := (isLocusPartition_iff.mp h).2 i

/-- An unambiguous locus in `U` does not belong to `A` under `IsLocusPartition U A`. -/
theorem IsLocusPartition.not_mem_of_mem_left {n : ℕ} {U A : Finset (Fin n)}
    (h : IsLocusPartition U A) {i : Fin n} (hi : i ∈ U) : i ∉ A := Finset.disjoint_left.mp h.1 hi

/-- In a locus partition `(U, A)`, `A` is the complement of `U`. -/
theorem IsLocusPartition.eq_compl_right {n : ℕ} {U A : Finset (Fin n)}
    (h : IsLocusPartition U A) : A = Uᶜ := by
  ext i; simp only [Finset.mem_compl]
  exact ⟨fun hiA hiU ↦ h.not_mem_of_mem_left hiU hiA, fun hiU ↦ (h.mem_or_mem i).resolve_left hiU⟩

/-- In a locus partition `(U, A)`, `U` is the complement of `A`. -/
theorem IsLocusPartition.eq_compl_left {n : ℕ} {U A : Finset (Fin n)}
    (h : IsLocusPartition U A) : U = Aᶜ := by rw [h.eq_compl_right, compl_compl]

/-- Ambiguous `n × n` contact count matrix `C^A` aggregated from `C^U` via
`c^A_{i,j} = c^U_{i,j} + c^U_{i,j+n} + c^U_{i+n,j} + c^U_{i+n,j+n}`. -/
def ambiguousCountMatrix {n : ℕ} (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    CU (firstHomologIndex i) (firstHomologIndex j) +
      CU (firstHomologIndex i) (secondHomologIndex j) +
      CU (secondHomologIndex i) (firstHomologIndex j) +
      CU (secondHomologIndex i) (secondHomologIndex j)

/-- Definitional unfolding of `ambiguousCountMatrix`. -/
theorem ambiguousCountMatrix_def {n : ℕ} (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ambiguousCountMatrix CU = Matrix.of fun i j ↦
      CU (firstHomologIndex i) (firstHomologIndex j) +
        CU (firstHomologIndex i) (secondHomologIndex j) +
        CU (secondHomologIndex i) (firstHomologIndex j) +
        CU (secondHomologIndex i) (secondHomologIndex j) := by rfl

@[simp, grind =] theorem ambiguousCountMatrix_apply {n : ℕ}
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i j : Fin n) :
    ambiguousCountMatrix CU i j =
      CU (firstHomologIndex i) (firstHomologIndex j) +
        CU (firstHomologIndex i) (secondHomologIndex j) +
        CU (secondHomologIndex i) (firstHomologIndex j) +
        CU (secondHomologIndex i) (secondHomologIndex j) := by rfl

/-- Partially ambiguous `2n × n` contact count matrix `C^P` aggregated from `C^U` via
`c^P_{k,j} = c^U_{k,j} + c^U_{k,j+n}`. -/
def partiallyAmbiguousCountMatrix {n : ℕ} (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun k j ↦ CU k (firstHomologIndex j) + CU k (secondHomologIndex j)

/-- Definitional unfolding of `partiallyAmbiguousCountMatrix`. -/
theorem partiallyAmbiguousCountMatrix_def {n : ℕ} (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    partiallyAmbiguousCountMatrix CU =
      Matrix.of fun k j ↦ CU k (firstHomologIndex j) + CU k (secondHomologIndex j) := by rfl

@[simp, grind =] theorem partiallyAmbiguousCountMatrix_apply {n : ℕ}
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (k : Fin (2 * n)) (j : Fin n) :
    partiallyAmbiguousCountMatrix CU k j =
      CU k (firstHomologIndex j) + CU k (secondHomologIndex j) := by rfl

/-- Decomposition of each ambiguous count `c^A_{i,j}` as the sum of the two partially ambiguous
counts `c^P_{i,j} + c^P_{i+n,j}`. -/
theorem ambiguousCountMatrix_apply_eq_add_partiallyAmbiguous {n : ℕ}
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (i j : Fin n) :
    ambiguousCountMatrix CU i j =
      partiallyAmbiguousCountMatrix CU (firstHomologIndex i) j +
        partiallyAmbiguousCountMatrix CU (secondHomologIndex i) j := by
  simp only [ambiguousCountMatrix_apply, partiallyAmbiguousCountMatrix_apply]; ring

/-- Additivity of `ambiguousCountMatrix`. -/
theorem ambiguousCountMatrix_add {n : ℕ} (CU₁ CU₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ambiguousCountMatrix (CU₁ + CU₂) = ambiguousCountMatrix CU₁ + ambiguousCountMatrix CU₂ := by
  ext i j; simp only [ambiguousCountMatrix_apply, Matrix.add_apply]; ring

/-- Scalar homogeneity of `ambiguousCountMatrix`. -/
theorem ambiguousCountMatrix_smul {n : ℕ} (c : ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    ambiguousCountMatrix (c • CU) = c • ambiguousCountMatrix CU := by
  ext i j; simp only [ambiguousCountMatrix_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Additivity of `partiallyAmbiguousCountMatrix`. -/
theorem partiallyAmbiguousCountMatrix_add {n : ℕ}
    (CU₁ CU₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    partiallyAmbiguousCountMatrix (CU₁ + CU₂) =
      partiallyAmbiguousCountMatrix CU₁ + partiallyAmbiguousCountMatrix CU₂ := by
  ext k j; simp only [partiallyAmbiguousCountMatrix_apply, Matrix.add_apply]; ring

/-- Scalar homogeneity of `partiallyAmbiguousCountMatrix`. -/
theorem partiallyAmbiguousCountMatrix_smul {n : ℕ} (c : ℝ)
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    partiallyAmbiguousCountMatrix (c • CU) = c • partiallyAmbiguousCountMatrix CU := by
  ext k j; simp only [partiallyAmbiguousCountMatrix_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Symmetry of `C^U` implies symmetry of `C^A`. -/
theorem isSymm_ambiguousCountMatrix {n : ℕ} {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hCU : CU.IsSymm) : (ambiguousCountMatrix CU).IsSymm := by
  rw [Matrix.IsSymm.ext_iff] at hCU ⊢; intro i j
  simp only [ambiguousCountMatrix_apply, hCU (firstHomologIndex j) (firstHomologIndex i),
    hCU (firstHomologIndex j) (secondHomologIndex i),
    hCU (secondHomologIndex j) (firstHomologIndex i),
    hCU (secondHomologIndex j) (secondHomologIndex i)]; ring

/-! ### §2.2 Power-law contact model and full partially phased distance system -/

/-- Pairwise Euclidean distance `d_{i,j} = ‖z_i - z_j‖` between beads `i` and `j`. -/
noncomputable def beadDist {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i j : Fin m) : ℝ :=
  ‖z i - z j‖

/-- Definitional unfolding of `beadDist`. -/
theorem beadDist_def {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i j : Fin m) :
    beadDist z i j = ‖z i - z j‖ := by rfl

@[simp, grind =] theorem beadDist_self {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    beadDist z i i = 0 := by simp [beadDist]

/-- Symmetry of pairwise bead distance. -/
theorem beadDist_comm {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i j : Fin m) :
    beadDist z i j = beadDist z j i := norm_sub_rev (z i) (z j)

/-- Unambiguous power-law contact count matrix `c^U_{i,j} = γ d_{i,j}^α` for `i ≠ j` (and `0` on
the diagonal `i = j`). -/
noncomputable def powerLawUnambiguous {m : ℕ} (γ α : ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else γ * (beadDist z i j) ^ α

/-- Definitional unfolding of `powerLawUnambiguous`. -/
theorem powerLawUnambiguous_def {m : ℕ} (γ α : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    powerLawUnambiguous γ α z =
      Matrix.of fun i j ↦ if i = j then 0 else γ * (beadDist z i j) ^ α := by rfl

@[simp, grind =] theorem powerLawUnambiguous_apply_self {m : ℕ} (γ α : ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) (i : Fin m) :
    powerLawUnambiguous γ α z i i = 0 := by simp [powerLawUnambiguous]

/-- Off-diagonal evaluation `c^U_{i,j} = γ ‖z_i - z_j‖^α` for `i ≠ j`. -/
theorem powerLawUnambiguous_apply_of_ne {m : ℕ} (γ α : ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) {i j : Fin m} (hij : i ≠ j) :
    powerLawUnambiguous γ α z i j = γ * ‖z i - z j‖ ^ α := by
  simp [powerLawUnambiguous, beadDist, hij]

/-- Every power-law unambiguous contact matrix is symmetric. -/
theorem isSymm_powerLawUnambiguous {m : ℕ} (γ α : ℝ) (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (powerLawUnambiguous γ α z).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [powerLawUnambiguous_apply_of_ne γ α z hij,
      powerLawUnambiguous_apply_of_ne γ α z (Ne.symm hij), norm_sub_rev]

/-- Scaling all bead coordinates by `s > 0` scales `powerLawUnambiguous` by `s^α`. -/
theorem powerLawUnambiguous_smul_coords {m : ℕ} (γ α : ℝ) {s : ℝ} (hs : 0 < s)
    (z : Fin m → EuclideanSpace ℝ (Fin 3)) :
    powerLawUnambiguous γ α (fun i ↦ s • z i) = s ^ α • powerLawUnambiguous γ α z := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp only [powerLawUnambiguous_apply_of_ne _ _ _ hij, Matrix.smul_apply, smul_eq_mul,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg _)]; ring

/-- The full partially phased power-law contact system relating `(C^A, C^P, C^U)` to homologous
bead positions `(x, y)` on distinct locus pairs across `U` and `A`, with explicit bead
non-coincidence guards so negative exponents `‖u - v‖^α` never evaluate at zero distance. -/
def SatisfiesFullContactSystem {n : ℕ} (α : ℝ) (U A : Finset (Fin n))
    (CA : Matrix (Fin n) (Fin n) ℝ) (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
      CA i j = ‖x i - x j‖ ^ α + ‖x i - y j‖ ^ α + ‖y i - x j‖ ^ α + ‖y i - y j‖ ^ α) ∧
  (∀ i ∈ U, ∀ j ∈ A, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
      CP (firstHomologIndex i) j = ‖x i - x j‖ ^ α + ‖x i - y j‖ ^ α ∧
      CP (secondHomologIndex i) j = ‖y i - x j‖ ^ α + ‖y i - y j‖ ^ α) ∧
  (∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
      CU (firstHomologIndex i) (firstHomologIndex j) = ‖x i - x j‖ ^ α ∧
      CU (firstHomologIndex i) (secondHomologIndex j) = ‖x i - y j‖ ^ α ∧
      CU (secondHomologIndex i) (firstHomologIndex j) = ‖y i - x j‖ ^ α ∧
      CU (secondHomologIndex i) (secondHomologIndex j) = ‖y i - y j‖ ^ α)

/-- Definitional unfolding of `SatisfiesFullContactSystem`. -/
theorem satisfiesFullContactSystem_def {n : ℕ} (α : ℝ) (U A : Finset (Fin n))
    (CA : Matrix (Fin n) (Fin n) ℝ) (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesFullContactSystem α U A CA CP CU x y ↔
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
          CA i j = ‖x i - x j‖ ^ α + ‖x i - y j‖ ^ α + ‖y i - x j‖ ^ α + ‖y i - y j‖ ^ α) ∧
      (∀ i ∈ U, ∀ j ∈ A, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
          CP (firstHomologIndex i) j = ‖x i - x j‖ ^ α + ‖x i - y j‖ ^ α ∧
          CP (secondHomologIndex i) j = ‖y i - x j‖ ^ α + ‖y i - y j‖ ^ α) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j ∧
          CU (firstHomologIndex i) (firstHomologIndex j) = ‖x i - x j‖ ^ α ∧
          CU (firstHomologIndex i) (secondHomologIndex j) = ‖x i - y j‖ ^ α ∧
          CU (secondHomologIndex i) (firstHomologIndex j) = ‖y i - x j‖ ^ α ∧
          CU (secondHomologIndex i) (secondHomologIndex j) = ‖y i - y j‖ ^ α) := Iff.rfl

/-- Noiseless consistency: for any diploid configuration `(x, y)` with pairwise distinct beads,
the unit-scale power-law contact matrices `(C^A, C^P, C^U)` satisfy `SatisfiesFullContactSystem`. -/
theorem satisfiesFullContactSystem_powerLaw {n : ℕ} (α : ℝ) (U A : Finset (Fin n))
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective (diploidBeadSeq x y)) :
    let CU := powerLawUnambiguous 1 α (diploidBeadSeq x y)
    SatisfiesFullContactSystem α U A
      (ambiguousCountMatrix CU) (partiallyAmbiguousCountMatrix CU) CU x y := by
  obtain ⟨hx, hy, hxy⟩ := injective_diploidBeadSeq_iff.mp hinj
  have hP : ∀ {i j : Fin n}, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j :=
    fun {i j} hij ↦ ⟨hx.ne hij, hxy i j, (hxy j i).symm, hy.ne hij⟩
  have h11 : ∀ {i j : Fin n}, i ≠ j → powerLawUnambiguous 1 α (diploidBeadSeq x y)
      (firstHomologIndex i) (firstHomologIndex j) = ‖x i - x j‖ ^ α := fun hij ↦ by
    rw [powerLawUnambiguous_apply_of_ne _ _ _ (firstHomologIndex_injective.ne hij)]; simp
  have h12 : ∀ i j : Fin n, powerLawUnambiguous 1 α (diploidBeadSeq x y)
      (firstHomologIndex i) (secondHomologIndex j) = ‖x i - y j‖ ^ α := fun i j ↦ by
    rw [powerLawUnambiguous_apply_of_ne _ _ _ (firstHomologIndex_ne_secondHomologIndex i j)]; simp
  have h21 : ∀ i j : Fin n, powerLawUnambiguous 1 α (diploidBeadSeq x y)
      (secondHomologIndex i) (firstHomologIndex j) = ‖y i - x j‖ ^ α := fun i j ↦ by
    rw [powerLawUnambiguous_apply_of_ne _ _ _ (firstHomologIndex_ne_secondHomologIndex j i).symm]
    simp
  have h22 : ∀ {i j : Fin n}, i ≠ j → powerLawUnambiguous 1 α (diploidBeadSeq x y)
      (secondHomologIndex i) (secondHomologIndex j) = ‖y i - y j‖ ^ α := fun hij ↦ by
    rw [powerLawUnambiguous_apply_of_ne _ _ _ (secondHomologIndex_injective.ne hij)]; simp
  refine ⟨fun i _ j _ hij ↦ ?_, fun i _ j _ hij ↦ ?_, fun i _ j _ hij ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP hij
    exact ⟨h1, h2, h3, h4, by simp [ambiguousCountMatrix_apply, h11 hij, h12, h21, h22 hij]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP hij
    exact ⟨h1, h2, h3, h4, by simp [partiallyAmbiguousCountMatrix_apply, h11 hij, h12],
      by simp [partiallyAmbiguousCountMatrix_apply, h21, h22 hij]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hP hij
    exact ⟨h1, h2, h3, h4, h11 hij, h12 i j, h21 i j, h22 hij⟩

/-- Rigid-motion invariance of `SatisfiesFullContactSystem` under any Euclidean isometry of `ℝ³`. -/
theorem satisfiesFullContactSystem_comp_isometryEquiv_iff {n : ℕ} (α : ℝ)
    (U A : Finset (Fin n)) (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    SatisfiesFullContactSystem α U A CA CP CU (g ∘ x) (g ∘ y) ↔
      SatisfiesFullContactSystem α U A CA CP CU x y := by
  have hnorm : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖g u - g v‖ = ‖u - v‖ := fun u v ↦ by
    simp only [← dist_eq_norm, g.dist_eq]
  simp only [SatisfiesFullContactSystem, Function.comp_apply, g.injective.ne_iff, hnorm]

/-- Homolog-swapped first coordinate sequence exchanging `(x_i, y_i) ↦ (y_i, x_i)` on `S`. -/
def swapHomologFirst {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  if i ∈ S then y i else x i

/-- Homolog-swapped second coordinate sequence exchanging `(x_i, y_i) ↦ (y_i, x_i)` on `S`. -/
def swapHomologSecond {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  if i ∈ S then x i else y i

@[simp, grind =] theorem swapHomologFirst_idem {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    swapHomologFirst S (swapHomologFirst S x y) (swapHomologSecond S x y) = x := by
  ext i c; by_cases hi : i ∈ S <;> simp [swapHomologFirst, swapHomologSecond, hi]

@[simp, grind =] theorem swapHomologSecond_idem {n : ℕ} (S : Finset (Fin n))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    swapHomologSecond S (swapHomologFirst S x y) (swapHomologSecond S x y) = y := by
  ext i c; by_cases hi : i ∈ S <;> simp [swapHomologFirst, swapHomologSecond, hi]

private theorem satisfiesFullContactSystem_swapHomologs_imp {n : ℕ} {α : ℝ}
    {U A S : Finset (Fin n)} {CA : Matrix (Fin n) (Fin n) ℝ}
    {CP : Matrix (Fin (2 * n)) (Fin n) ℝ} {CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hUA : Disjoint U A) (hSA : S ⊆ A)
    (hSys : SatisfiesFullContactSystem α U A CA CP CU x y) :
    SatisfiesFullContactSystem α U A CA CP CU
      (swapHomologFirst S x y) (swapHomologSecond S x y) := by
  obtain ⟨hAA, hUA_eq, hUU⟩ := hSys
  have hnotS : ∀ {i : Fin n}, i ∈ U → i ∉ S := fun hiU hiS ↦
    Finset.disjoint_left.mp hUA hiU (hSA hiS)
  refine ⟨fun i hiA j hjA hij ↦ ?_, fun i hiU j hjA hij ↦ ?_, fun i hiU j hjU hij ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, hEq⟩ := hAA i hiA j hjA hij
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;>
      simp only [swapHomologFirst, swapHomologSecond, hiS, hjS, ↓reduceIte]
    · exact ⟨h4, h3, h2, h1, by rw [hEq]; ring⟩
    · exact ⟨h3, h4, h1, h2, by rw [hEq]; ring⟩
    · exact ⟨h2, h1, h4, h3, by rw [hEq]; ring⟩
    · exact ⟨h1, h2, h3, h4, hEq⟩
  · obtain ⟨h1, h2, h3, h4, hP1, hP2⟩ := hUA_eq i hiU j hjA hij
    by_cases hjS : j ∈ S <;>
      simp only [swapHomologFirst, swapHomologSecond, hnotS hiU, hjS, ↓reduceIte]
    · exact ⟨h2, h1, h4, h3, by rw [hP1]; ring, by rw [hP2]; ring⟩
    · exact ⟨h1, h2, h3, h4, hP1, hP2⟩
  · simpa only [swapHomologFirst, swapHomologSecond, hnotS hiU, hnotS hjU, ↓reduceIte] using
      hUU i hiU j hjU hij

/-- Homolog-swap invariance on `A`: exchanging `(x_j, y_j) ↦ (y_j, x_j)` on any `S ⊆ A` disjoint
from `U` preserves `SatisfiesFullContactSystem`. -/
theorem satisfiesFullContactSystem_swapHomologs_iff {n : ℕ} (α : ℝ)
    {U A S : Finset (Fin n)} (hUA : Disjoint U A) (hSA : S ⊆ A)
    (CA : Matrix (Fin n) (Fin n) ℝ) (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesFullContactSystem α U A CA CP CU
      (swapHomologFirst S x y) (swapHomologSecond S x y) ↔
      SatisfiesFullContactSystem α U A CA CP CU x y := by
  refine ⟨fun h ↦ ?_, satisfiesFullContactSystem_swapHomologs_imp hUA hSA⟩
  have h' := satisfiesFullContactSystem_swapHomologs_imp hUA hSA h
  rwa [swapHomologFirst_idem, swapHomologSecond_idem] at h'

/-- Positive-scaling covariance of `SatisfiesFullContactSystem`. -/
theorem satisfiesFullContactSystem_smul_coords {n : ℕ} (α : ℝ) {s : ℝ} (hs : 0 < s)
    (U A : Finset (Fin n)) (CA : Matrix (Fin n) (Fin n) ℝ)
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ) (CU : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hSys : SatisfiesFullContactSystem α U A CA CP CU x y) :
    SatisfiesFullContactSystem α U A (s ^ α • CA) (s ^ α • CP) (s ^ α • CU)
      (fun i ↦ s • x i) (fun i ↦ s • y i) := by
  obtain ⟨hAA, hUA, hUU⟩ := hSys
  have hne : ∀ {u v : EuclideanSpace ℝ (Fin 3)}, u ≠ v → s • u ≠ s • v := fun huv hEq ↦
    huv (smul_right_injective _ hs.ne' hEq)
  have hrpow : ∀ u v : EuclideanSpace ℝ (Fin 3),
      ‖s • u - s • v‖ ^ α = s ^ α * ‖u - v‖ ^ α := fun u v ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg _)]
  refine ⟨fun i hiA j hjA hij ↦ ?_, fun i hiU j hjA hij ↦ ?_, fun i hiU j hjU hij ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, hEq⟩ := hAA i hiA j hjA hij
    exact ⟨hne h1, hne h2, hne h3, hne h4,
      by simp only [Matrix.smul_apply, smul_eq_mul, hrpow, hEq]; ring⟩
  · obtain ⟨h1, h2, h3, h4, hP1, hP2⟩ := hUA i hiU j hjA hij
    refine ⟨hne h1, hne h2, hne h3, hne h4, ?_, ?_⟩ <;>
      (simp only [Matrix.smul_apply, smul_eq_mul, hrpow, hP1, hP2]; ring)
  · obtain ⟨h1, h2, h3, h4, hU1, hU2, hU3, hU4⟩ := hUU i hiU j hjU hij
    refine ⟨hne h1, hne h2, hne h3, hne h4, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.smul_apply, smul_eq_mul, hrpow, hU1, hU2, hU3, hU4]

end Papers.arxiv_2301_11764
