module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v1), https://arxiv.org/abs/2301.11764v1, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2301_11764.ReconstructionObjectives

/-!
# Symmetry-Breaking Clustering Objective and Contiguous Chunk Decomposition

This module formalizes the fourth stage of the SNLC diploid 3D genome reconstruction framework —
the homolog-separating polymer clustering objective, its exact parameterization by `±1` sign
vectors fixed to `+1` on unambiguous loci `U`, the inner-product weight reduction, and the
decomposition of consecutive genomic edges into independent contiguous ambiguous chunks — from
Cifuentes, Draisma, Henriksson, Korchmaros, and Kubjas, *3D genome reconstruction from partially
phased Hi-C data* (`arXiv:2301.11764v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.adjacentBeadCost`, `Papers.arxiv_2301_11764.clusteringObjective`,
  `Papers.arxiv_2301_11764.clusteringObjective_comp_isometryEquiv`: pairwise squared-distance
  polymer cost `g_{i,j}(x, y) = ‖x_i - x_j‖^2 + ‖y_i - y_j‖^2` and global consecutive-locus
  clustering objective with nonnegativity and rigid-motion invariance.
* `Papers.arxiv_2301_11764.IsHomologSwapAssignment`,
  `Papers.arxiv_2301_11764.IsClusteringSignVec`,
  `Papers.arxiv_2301_11764.signedX`, `Papers.arxiv_2301_11764.signedY`,
  `Papers.arxiv_2301_11764.isHomologSwapAssignment_iff_exists_signVec`,
  `Papers.arxiv_2301_11764.signVec_unique_of_ne`: homolog-swap assignments relative to local
  estimates `(xBar, yBar)`, preservation of `localOptimizationObjective`, and exact bijective
  parameterization by sign vectors `s : Fin n → ℝ` with `s_i ∈ {1, -1}` and `s_i = 1` on `U`.
* `Papers.arxiv_2301_11764.clusteringWeight`, `Papers.arxiv_2301_11764.edgeWeight`,
  `Papers.arxiv_2301_11764.norm_sq_sub_adjacentBeadCost_signed`,
  `Papers.arxiv_2301_11764.adjacentBeadCost_signed_sub_signed`: inner-product weights
  `w_{i,j} = ⟪xBar_i - yBar_i, xBar_j - yBar_j⟫_ℝ` and exact quadratic-to-Ising reduction of
  `adjacentBeadCost` on signed homolog coordinates.
* `Papers.arxiv_2301_11764.chunkBoundary`, `Papers.arxiv_2301_11764.chunkEdges`,
  `Papers.arxiv_2301_11764.chunkCost`, `Papers.arxiv_2301_11764.chunkWeightSum`,
  `Papers.arxiv_2301_11764.clusteringObjective_eq_sum_chunkCost`,
  `Papers.arxiv_2301_11764.chunkCost_signed_sub_signed`: sorted unambiguous boundary sequence
  `0 = i_0 ≤ i_1 < ⋯ < i_L ≤ i_{L+1} = n - 1`, pairwise-disjoint edge partition into `L + 1`
  contiguous chunks, and chunk-wise cost decomposition.

## Source correspondence

* Section 4.4:
  `adjacentBeadCost`, `clusteringObjective`, `IsHomologSwapAssignment`, `IsClusteringSignVec`,
  `signedX`, `signedY`, `clusteringWeight`, `chunkBoundary`, `chunkCost`, `chunkWeightSum`, and
  `clusteringObjective_eq_sum_chunkCost`.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

/-! ### §4.4 Clustering objective, homolog-swap assignments, and sign parameterization -/

/-- Left locus `⟨e.1, _⟩ : Fin n` of consecutive locus-pair edge `e : Fin (n - 1)`. -/
abbrev leftAdjLocus {n : ℕ} (e : Fin (n - 1)) : Fin n := ⟨e.1, by omega⟩

/-- Right locus `⟨e.1 + 1, _⟩ : Fin n` of consecutive locus-pair edge `e : Fin (n - 1)`. -/
abbrev rightAdjLocus {n : ℕ} (e : Fin (n - 1)) : Fin n := ⟨e.1 + 1, by omega⟩

@[simp, grind =] theorem val_leftAdjLocus {n : ℕ} (e : Fin (n - 1)) :
    (leftAdjLocus e).1 = e.1 := rfl

@[simp, grind =] theorem val_rightAdjLocus {n : ℕ} (e : Fin (n - 1)) :
    (rightAdjLocus e).1 = e.1 + 1 := rfl

/-- Pairwise squared-distance polymer cost `g_{i,j}(x, y) = ‖x_i - x_j‖^2 + ‖y_i - y_j‖^2`. -/
noncomputable def adjacentBeadCost {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (i j : Fin n) : ℝ := ‖x i - x j‖ ^ 2 + ‖y i - y j‖ ^ 2

/-- Definitional unfolding of `adjacentBeadCost`. -/
theorem adjacentBeadCost_def {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    adjacentBeadCost x y i j = ‖x i - x j‖ ^ 2 + ‖y i - y j‖ ^ 2 := by rfl

@[simp, grind =] theorem adjacentBeadCost_apply {n : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    adjacentBeadCost x y i j = ‖x i - x j‖ ^ 2 + ‖y i - y j‖ ^ 2 := by rfl

/-- Nonnegativity of `adjacentBeadCost`. -/
theorem adjacentBeadCost_nonneg {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    0 ≤ adjacentBeadCost x y i j := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Global clustering objective `∑_{i=0}^{n-2} (‖x_i - x_{i+1}‖^2 + ‖y_i - y_{i+1}‖^2)`. -/
noncomputable def clusteringObjective {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ e : Fin (n - 1), adjacentBeadCost x y (leftAdjLocus e) (rightAdjLocus e)

/-- Definitional unfolding of `clusteringObjective`. -/
theorem clusteringObjective_def {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    clusteringObjective x y =
      ∑ e : Fin (n - 1), adjacentBeadCost x y (leftAdjLocus e) (rightAdjLocus e) := by rfl

/-- Nonnegativity of `clusteringObjective`. -/
theorem clusteringObjective_nonneg {n : ℕ} (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ clusteringObjective x y := Finset.sum_nonneg fun _ _ ↦ adjacentBeadCost_nonneg x y _ _

/-- Rigid-motion invariance of `clusteringObjective` under any Euclidean isometry of `ℝ³`. -/
@[simp, grind =] theorem clusteringObjective_comp_isometryEquiv {n : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    clusteringObjective (g ∘ x) (g ∘ y) = clusteringObjective x y := by
  have hnorm : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖g u - g v‖ = ‖u - v‖ := fun u v ↦ by
    simp only [← dist_eq_norm, g.dist_eq]
  simp only [clusteringObjective_def, adjacentBeadCost_apply, Function.comp_apply, hnorm]

/-- Homolog-swap assignment `(x, y)` relative to local estimates `(xBar, yBar)` keeping
unambiguous loci `i ∈ U` fixed and choosing `(x_i, y_i) ∈ {(xBar_i, yBar_i), (yBar_i, xBar_i)}`
at every locus. -/
def IsHomologSwapAssignment {n : ℕ} (U : Finset (Fin n))
    (xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i ∈ U, x i = xBar i ∧ y i = yBar i) ∧
    (∀ i : Fin n, (x i = xBar i ∧ y i = yBar i) ∨ (x i = yBar i ∧ y i = xBar i))

/-- Definitional unfolding of `IsHomologSwapAssignment`. -/
theorem isHomologSwapAssignment_def {n : ℕ} (U : Finset (Fin n))
    (xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    IsHomologSwapAssignment U xBar yBar x y ↔
      (∀ i ∈ U, x i = xBar i ∧ y i = yBar i) ∧
        (∀ i : Fin n, (x i = xBar i ∧ y i = yBar i) ∨ (x i = yBar i ∧ y i = xBar i)) := Iff.rfl

/-- Reflexivity of `IsHomologSwapAssignment`: `(xBar, yBar)` is a valid unswapped assignment. -/
theorem isHomologSwapAssignment_self {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) :
    IsHomologSwapAssignment U xBar yBar xBar yBar :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩

/-- Unambiguous coordinates are fixed under `IsHomologSwapAssignment`. -/
theorem IsHomologSwapAssignment.eq_of_mem {n : ℕ} {U : Finset (Fin n)}
    {xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hCfg : IsHomologSwapAssignment U xBar yBar x y) {i : Fin n} (hi : i ∈ U) :
    x i = xBar i ∧ y i = yBar i := hCfg.1 i hi

/-- Every locus either retains `(xBar_i, yBar_i)` or swaps to `(yBar_i, xBar_i)` under
`IsHomologSwapAssignment`. -/
theorem IsHomologSwapAssignment.eq_or_swap {n : ℕ} {U : Finset (Fin n)}
    {xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hCfg : IsHomologSwapAssignment U xBar yBar x y) (i : Fin n) :
    (x i = xBar i ∧ y i = yBar i) ∨ (x i = yBar i ∧ y i = xBar i) := hCfg.2 i

/-- Every homolog-swap assignment relative to `(xBar, yBar)` preserves
`localOptimizationObjective`. -/
theorem localOptimizationObjective_eq_of_isHomologSwapAssignment {n : ℕ} (U A : Finset (Fin n))
    (CP : Matrix (Fin (2 * n)) (Fin n) ℝ)
    {xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hCfg : IsHomologSwapAssignment U xBar yBar x y) :
    localOptimizationObjective U A CP x y = localOptimizationObjective U A CP xBar yBar :=
  localOptimizationObjective_eq_of_pointwise_swap U A CP xBar yBar x y hCfg.1 fun j _ ↦ hCfg.2 j

/-- Sign vector `s_i ∈ {1, -1}` with `s_i = 1` on unambiguous loci `i ∈ U`. -/
def IsClusteringSignVec {n : ℕ} (U : Finset (Fin n)) (s : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, s i = 1 ∨ s i = -1) ∧ (∀ i ∈ U, s i = 1)

/-- Definitional unfolding of `IsClusteringSignVec`. -/
theorem isClusteringSignVec_def {n : ℕ} (U : Finset (Fin n)) (s : Fin n → ℝ) :
    IsClusteringSignVec U s ↔ (∀ i : Fin n, s i = 1 ∨ s i = -1) ∧ (∀ i ∈ U, s i = 1) := Iff.rfl

/-- Every entry of a clustering sign vector belongs to `{1, -1}`. -/
theorem IsClusteringSignVec.eq_one_or_eq_neg_one {n : ℕ} {U : Finset (Fin n)} {s : Fin n → ℝ}
    (hs : IsClusteringSignVec U s) (i : Fin n) : s i = 1 ∨ s i = -1 := hs.1 i

/-- Every unambiguous locus `i ∈ U` has sign `s i = 1` under `IsClusteringSignVec U s`. -/
theorem IsClusteringSignVec.eq_one_of_mem {n : ℕ} {U : Finset (Fin n)} {s : Fin n → ℝ}
    (hs : IsClusteringSignVec U s) {i : Fin n} (hi : i ∈ U) : s i = 1 := hs.2 i hi

/-- Signed first-homolog coordinate `x_i(s) = (xBar_i + yBar_i)/2 + s_i (xBar_i - yBar_i)/2`. -/
noncomputable def signedX {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (s : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (xBar i + yBar i) + s i • ((1 / 2 : ℝ) • (xBar i - yBar i))

/-- Signed second-homolog coordinate `y_i(s) = (xBar_i + yBar_i)/2 - s_i (xBar_i - yBar_i)/2`. -/
noncomputable def signedY {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (s : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (xBar i + yBar i) - s i • ((1 / 2 : ℝ) • (xBar i - yBar i))

/-- Definitional unfolding of `signedX`. -/
theorem signedX_def {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (s : Fin n → ℝ) (i : Fin n) :
    signedX xBar yBar s i =
      (1 / 2 : ℝ) • (xBar i + yBar i) + s i • ((1 / 2 : ℝ) • (xBar i - yBar i)) := by rfl

/-- Definitional unfolding of `signedY`. -/
theorem signedY_def {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (s : Fin n → ℝ) (i : Fin n) :
    signedY xBar yBar s i =
      (1 / 2 : ℝ) • (xBar i + yBar i) - s i • ((1 / 2 : ℝ) • (xBar i - yBar i)) := by rfl

/-- Evaluation `signedX xBar yBar s i = xBar i` when `s i = 1`. -/
theorem signedX_of_eq_one {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : Fin n → ℝ} {i : Fin n} (hs : s i = 1) : signedX xBar yBar s i = xBar i := by
  rw [signedX_def, hs, one_smul]; ext c; simp; ring

/-- Evaluation `signedY xBar yBar s i = yBar i` when `s i = 1`. -/
theorem signedY_of_eq_one {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : Fin n → ℝ} {i : Fin n} (hs : s i = 1) : signedY xBar yBar s i = yBar i := by
  rw [signedY_def, hs, one_smul]; ext c; simp; ring

/-- Evaluation `signedX xBar yBar s i = yBar i` when `s i = -1`. -/
theorem signedX_of_eq_neg_one {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : Fin n → ℝ} {i : Fin n} (hs : s i = -1) : signedX xBar yBar s i = yBar i := by
  rw [signedX_def, hs, neg_one_smul]; ext c; simp; ring

/-- Evaluation `signedY xBar yBar s i = xBar i` when `s i = -1`. -/
theorem signedY_of_eq_neg_one {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {s : Fin n → ℝ} {i : Fin n} (hs : s i = -1) : signedY xBar yBar s i = xBar i := by
  rw [signedY_def, hs, neg_one_smul]; ext c; simp; ring

@[simp, grind =] theorem signedX_ones {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) :
    signedX xBar yBar (fun _ ↦ (1 : ℝ)) = xBar :=
  funext fun _ ↦ signedX_of_eq_one xBar yBar rfl

@[simp, grind =] theorem signedY_ones {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) :
    signedY xBar yBar (fun _ ↦ (1 : ℝ)) = yBar :=
  funext fun _ ↦ signedY_of_eq_one xBar yBar rfl

/-- Any clustering sign vector `s` induces a homolog-swap assignment `(signedX s, signedY s)`. -/
theorem isHomologSwapAssignment_signed {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {s : Fin n → ℝ}
    (hs : IsClusteringSignVec U s) :
    IsHomologSwapAssignment U xBar yBar (signedX xBar yBar s) (signedY xBar yBar s) := by
  refine ⟨fun i hi ↦ ⟨signedX_of_eq_one xBar yBar (hs.2 i hi),
    signedY_of_eq_one xBar yBar (hs.2 i hi)⟩, fun i ↦ ?_⟩
  rcases hs.1 i with h1 | hm1
  · exact Or.inl ⟨signedX_of_eq_one xBar yBar h1, signedY_of_eq_one xBar yBar h1⟩
  · exact Or.inr ⟨signedX_of_eq_neg_one xBar yBar hm1, signedY_of_eq_neg_one xBar yBar hm1⟩

/-- Exact parameterization of `IsHomologSwapAssignment` by `IsClusteringSignVec`. -/
theorem isHomologSwapAssignment_iff_exists_signVec {n : ℕ} (U : Finset (Fin n))
    (xBar yBar x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    IsHomologSwapAssignment U xBar yBar x y ↔
      ∃ s : Fin n → ℝ, IsClusteringSignVec U s ∧
        x = signedX xBar yBar s ∧ y = signedY xBar yBar s := by
  constructor
  · intro hCfg
    classical
    let s : Fin n → ℝ := fun i ↦ if x i = xBar i ∧ y i = yBar i then 1 else -1
    have hs : IsClusteringSignVec U s :=
      ⟨fun i ↦ by dsimp [s]; split_ifs <;> simp,
       fun i hi ↦ by dsimp [s]; rw [ite_eq_left_iff]; exact fun h ↦ False.elim (h (hCfg.1 i hi))⟩
    refine ⟨s, hs, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · by_cases h : x i = xBar i ∧ y i = yBar i
      · rw [signedX_of_eq_one xBar yBar (by simp [s, h]), h.1]
      · rw [signedX_of_eq_neg_one xBar yBar (by simp [s, h]), ((hCfg.2 i).resolve_left h).1]
    · by_cases h : x i = xBar i ∧ y i = yBar i
      · rw [signedY_of_eq_one xBar yBar (by simp [s, h]), h.2]
      · rw [signedY_of_eq_neg_one xBar yBar (by simp [s, h]), ((hCfg.2 i).resolve_left h).2]
  · rintro ⟨s, hs, rfl, rfl⟩
    exact isHomologSwapAssignment_signed xBar yBar hs

/-- Injectivity of the sign parameterization `s ↦ signedX xBar yBar s` when homologous beads are
distinct at every ambiguous locus `i ∉ U`. -/
theorem signVec_unique_of_ne {n : ℕ} {U : Finset (Fin n)}
    {xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)} (hNe : ∀ i ∉ U, xBar i ≠ yBar i)
    {s₁ s₂ : Fin n → ℝ} (hs₁ : IsClusteringSignVec U s₁) (hs₂ : IsClusteringSignVec U s₂)
    (hx : signedX xBar yBar s₁ = signedX xBar yBar s₂) : s₁ = s₂ := by
  ext i
  by_cases hi : i ∈ U
  · rw [hs₁.2 i hi, hs₂.2 i hi]
  · have hxi := congr_fun hx i
    rcases hs₁.1 i with h1 | hm1 <;> rcases hs₂.1 i with g1 | gm1
    · rw [h1, g1]
    · rw [signedX_of_eq_one xBar yBar h1, signedX_of_eq_neg_one xBar yBar gm1] at hxi
      exact False.elim (hNe i hi hxi)
    · rw [signedX_of_eq_neg_one xBar yBar hm1, signedX_of_eq_one xBar yBar g1] at hxi
      exact False.elim (hNe i hi hxi.symm)
    · rw [hm1, gm1]

/-- Inner-product weight `w_{i,j} = ⟪xBar_i - yBar_i, xBar_j - yBar_j⟫_ℝ`. -/
noncomputable def clusteringWeight {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (i j : Fin n) : ℝ := ⟪xBar i - yBar i, xBar j - yBar j⟫

/-- Definitional unfolding of `clusteringWeight`. -/
theorem clusteringWeight_def {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (i j : Fin n) : clusteringWeight xBar yBar i j = ⟪xBar i - yBar i, xBar j - yBar j⟫ := by rfl

@[simp, grind =] theorem clusteringWeight_apply {n : ℕ}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) :
    clusteringWeight xBar yBar i j = ⟪xBar i - yBar i, xBar j - yBar j⟫ := by rfl

/-- Adjacent inner-product weight `w_{e, e+1}` along edge `e : Fin (n - 1)`. -/
noncomputable abbrev edgeWeight {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : Fin (n - 1)) : ℝ := clusteringWeight xBar yBar (leftAdjLocus e) (rightAdjLocus e)

/-- Definitional unfolding of `edgeWeight`. -/
theorem edgeWeight_def {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (e : Fin (n - 1)) :
    edgeWeight xBar yBar e =
      ⟪xBar (leftAdjLocus e) - yBar (leftAdjLocus e),
        xBar (rightAdjLocus e) - yBar (rightAdjLocus e)⟫ := by rfl

/-- Exact algebraic identity relating `adjacentBeadCost` on `(signedX s, signedY s)` to
`w_{i,j} s_i s_j` for `s_i, s_j ∈ {1, -1}`. -/
theorem norm_sq_sub_adjacentBeadCost_signed {n : ℕ}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {s : Fin n → ℝ} {i j : Fin n}
    (hsi : s i = 1 ∨ s i = -1) (hsj : s j = 1 ∨ s j = -1) :
    ‖xBar i‖ ^ 2 + ‖yBar i‖ ^ 2 + ‖xBar j‖ ^ 2 + ‖yBar j‖ ^ 2 -
        adjacentBeadCost (signedX xBar yBar s) (signedY xBar yBar s) i j =
      4 * ⟪(1 / 2 : ℝ) • (xBar i + yBar i), (1 / 2 : ℝ) • (xBar j + yBar j)⟫ +
        clusteringWeight xBar yBar i j * s i * s j := by
  have hMean : 4 * ⟪(1 / 2 : ℝ) • (xBar i + yBar i), (1 / 2 : ℝ) • (xBar j + yBar j)⟫ =
      ⟪xBar i, xBar j⟫ + ⟪xBar i, yBar j⟫ + ⟪yBar i, xBar j⟫ + ⟪yBar i, yBar j⟫ := by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_to_real]
    ring
  have hDiff : clusteringWeight xBar yBar i j =
      ⟪xBar i, xBar j⟫ - ⟪xBar i, yBar j⟫ - ⟪yBar i, xBar j⟫ + ⟪yBar i, yBar j⟫ := by
    simp only [clusteringWeight_apply, inner_sub_left, inner_sub_right]
    ring
  rcases hsi with hi1 | him1 <;> rcases hsj with hj1 | hjm1
  · rw [adjacentBeadCost_apply, signedX_of_eq_one xBar yBar hi1, signedY_of_eq_one xBar yBar hi1,
      signedX_of_eq_one xBar yBar hj1, signedY_of_eq_one xBar yBar hj1,
      norm_sub_sq_real, norm_sub_sq_real, hMean, hDiff, hi1, hj1]
    ring
  · rw [adjacentBeadCost_apply, signedX_of_eq_one xBar yBar hi1, signedY_of_eq_one xBar yBar hi1,
      signedX_of_eq_neg_one xBar yBar hjm1, signedY_of_eq_neg_one xBar yBar hjm1,
      norm_sub_sq_real, norm_sub_sq_real, hMean, hDiff, hi1, hjm1]
    ring
  · rw [adjacentBeadCost_apply, signedX_of_eq_neg_one xBar yBar him1,
      signedY_of_eq_neg_one xBar yBar him1, signedX_of_eq_one xBar yBar hj1,
      signedY_of_eq_one xBar yBar hj1, norm_sub_sq_real, norm_sub_sq_real,
      hMean, hDiff, him1, hj1]
    ring
  · rw [adjacentBeadCost_apply, signedX_of_eq_neg_one xBar yBar him1,
      signedY_of_eq_neg_one xBar yBar him1, signedX_of_eq_neg_one xBar yBar hjm1,
      signedY_of_eq_neg_one xBar yBar hjm1, norm_sub_sq_real, norm_sub_sq_real,
      hMean, hDiff, him1, hjm1]
    ring

/-- Cost difference between two sign vectors `s₁, s₂` on locus pair `(i, j)` equals the opposite
difference of weighted sign products `w_{i,j} s_i s_j`. -/
theorem adjacentBeadCost_signed_sub_signed {n : ℕ}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {s₁ s₂ : Fin n → ℝ} {i j : Fin n}
    (hs₁i : s₁ i = 1 ∨ s₁ i = -1) (hs₁j : s₁ j = 1 ∨ s₁ j = -1)
    (hs₂i : s₂ i = 1 ∨ s₂ i = -1) (hs₂j : s₂ j = 1 ∨ s₂ j = -1) :
    adjacentBeadCost (signedX xBar yBar s₁) (signedY xBar yBar s₁) i j -
        adjacentBeadCost (signedX xBar yBar s₂) (signedY xBar yBar s₂) i j =
      clusteringWeight xBar yBar i j * s₂ i * s₂ j -
        clusteringWeight xBar yBar i j * s₁ i * s₁ j := by
  linarith [norm_sq_sub_adjacentBeadCost_signed xBar yBar hs₁i hs₁j,
    norm_sq_sub_adjacentBeadCost_signed xBar yBar hs₂i hs₂j]

/-! ### Contiguous chunk decomposition -/

private theorem uEmb_val_le {n : ℕ} {U : Finset (Fin n)} {a b : Fin U.card} (hab : a.1 ≤ b.1) :
    (U.orderEmbOfFin rfl a).1 ≤ (U.orderEmbOfFin rfl b).1 :=
  Fin.le_def.mp ((U.orderEmbOfFin rfl).monotone (Fin.le_def.mpr hab))

/-- Chunk boundary sequence `i_0 = 0`, `(i_1, …, i_L) = U.sort (· ≤ ·)`, `i_{L+1} = n - 1`. -/
def chunkBoundary {n : ℕ} (U : Finset (Fin n)) (m : Fin (U.card + 2)) : ℕ :=
  if m.1 = 0 then 0
  else if hm : m.1 - 1 < U.card then (U.orderEmbOfFin rfl ⟨m.1 - 1, hm⟩).1
  else n - 1

/-- Definitional unfolding of `chunkBoundary`. -/
theorem chunkBoundary_def {n : ℕ} (U : Finset (Fin n)) (m : Fin (U.card + 2)) :
    chunkBoundary U m =
      if m.1 = 0 then 0
      else if hm : m.1 - 1 < U.card then (U.orderEmbOfFin rfl ⟨m.1 - 1, hm⟩).1
      else n - 1 := by rfl

@[simp, grind =] theorem chunkBoundary_zero {n : ℕ} (U : Finset (Fin n)) :
    chunkBoundary U 0 = 0 := by rfl

@[simp, grind =] theorem chunkBoundary_last {n : ℕ} (U : Finset (Fin n)) :
    chunkBoundary U (Fin.last (U.card + 1)) = n - 1 := by simp [chunkBoundary]

/-- Evaluation of `chunkBoundary U ⟨r + 1, _⟩` at the `r`-th unambiguous locus in `U`. -/
theorem chunkBoundary_succ_of_lt {n : ℕ} (U : Finset (Fin n)) {r : ℕ} (hr : r < U.card) :
    chunkBoundary U ⟨r + 1, by omega⟩ = (U.orderEmbOfFin rfl ⟨r, hr⟩).1 := by
  simp [chunkBoundary, hr]

/-- Identification of `chunkBoundary U ⟨r + 1, _⟩` with `(U.sort (· ≤ ·))[r]`. -/
theorem chunkBoundary_eq_getElem_sort {n : ℕ} (U : Finset (Fin n)) {r : ℕ} (hr : r < U.card) :
    chunkBoundary U ⟨r + 1, by omega⟩ =
      ((U.sort (· ≤ ·))[r]'(by rw [Finset.length_sort]; exact hr)).1 := by
  rw [chunkBoundary_succ_of_lt U hr, Finset.orderEmbOfFin_apply]; rfl

/-- Monotonicity of `chunkBoundary U`. -/
theorem chunkBoundary_monotone {n : ℕ} (U : Finset (Fin n)) : Monotone (chunkBoundary U) := by
  intro a b hab
  have hab_val : a.1 ≤ b.1 := Fin.le_def.mp hab
  by_cases ha0 : a.1 = 0
  · simp [chunkBoundary, ha0]
  · have hb0 : b.1 ≠ 0 := by omega
    by_cases hbu : b.1 - 1 < U.card
    · have hau : a.1 - 1 < U.card := by omega
      simp only [chunkBoundary, ha0, hb0, hau, hbu, ↓reduceIte, ↓reduceDIte]
      exact uEmb_val_le (by dsimp; omega)
    · by_cases hau : a.1 - 1 < U.card
      · simp only [chunkBoundary, ha0, hb0, hau, hbu, ↓reduceIte, ↓reduceDIte]
        have hlt := (U.orderEmbOfFin rfl ⟨a.1 - 1, hau⟩).2
        omega
      · simp [chunkBoundary, ha0, hb0, hau, hbu]

/-- Edges `e : Fin (n - 1)` falling inside `[a, b)`. -/
def chunkEdgeRange (n a b : ℕ) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun e : Fin (n - 1) ↦ a ≤ e.1 ∧ e.1 < b)

/-- Definitional unfolding of `chunkEdgeRange`. -/
theorem chunkEdgeRange_def (n a b : ℕ) :
    chunkEdgeRange n a b = Finset.univ.filter (fun e : Fin (n - 1) ↦ a ≤ e.1 ∧ e.1 < b) := by rfl

@[simp, grind =] theorem mem_chunkEdgeRange {n a b : ℕ} {e : Fin (n - 1)} :
    e ∈ chunkEdgeRange n a b ↔ a ≤ e.1 ∧ e.1 < b := by simp [chunkEdgeRange]

/-- Edges belonging to the `ℓ`-th contiguous chunk `[i_ℓ, i_{ℓ+1})`. -/
def chunkEdges {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1)) : Finset (Fin (n - 1)) :=
  chunkEdgeRange n (chunkBoundary U ℓ.castSucc) (chunkBoundary U ℓ.succ)

/-- Definitional unfolding of `chunkEdges`. -/
theorem chunkEdges_def {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1)) :
    chunkEdges U ℓ = chunkEdgeRange n (chunkBoundary U ℓ.castSucc) (chunkBoundary U ℓ.succ) := by
  rfl

@[simp, grind =] theorem mem_chunkEdges {n : ℕ} {U : Finset (Fin n)} {ℓ : Fin (U.card + 1)}
    {e : Fin (n - 1)} :
    e ∈ chunkEdges U ℓ ↔ chunkBoundary U ℓ.castSucc ≤ e.1 ∧ e.1 < chunkBoundary U ℓ.succ := by
  rw [chunkEdges_def, mem_chunkEdgeRange]

/-- Cost `G_ℓ(x, y) = ∑_{i = i_ℓ}^{i_{ℓ+1} - 1} g_{i, i+1}(x, y)` of chunk `ℓ`. -/
noncomputable def chunkCost {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ e ∈ chunkEdges U ℓ, adjacentBeadCost x y (leftAdjLocus e) (rightAdjLocus e)

/-- Definitional unfolding of `chunkCost`. -/
theorem chunkCost_def {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    chunkCost U ℓ x y =
      ∑ e ∈ chunkEdges U ℓ, adjacentBeadCost x y (leftAdjLocus e) (rightAdjLocus e) := by rfl

/-- Weighted sign sum `∑_{i = i_ℓ}^{i_{ℓ+1} - 1} w_{i, i+1} s_i s_{i+1}` on chunk `ℓ`. -/
noncomputable def chunkWeightSum {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (s : Fin n → ℝ) : ℝ :=
  ∑ e ∈ chunkEdges U ℓ, edgeWeight xBar yBar e * s (leftAdjLocus e) * s (rightAdjLocus e)

/-- Definitional unfolding of `chunkWeightSum`. -/
theorem chunkWeightSum_def {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (s : Fin n → ℝ) :
    chunkWeightSum U ℓ xBar yBar s =
      ∑ e ∈ chunkEdges U ℓ,
        edgeWeight xBar yBar e * s (leftAdjLocus e) * s (rightAdjLocus e) := by rfl

private theorem exists_interval_of_monotone :
    ∀ (M : ℕ) (b : Fin (M + 1) → ℕ), Monotone b →
      ∀ m : ℕ, b 0 ≤ m → m < b (Fin.last M) → ∃ ℓ : Fin M, b ℓ.castSucc ≤ m ∧ m < b ℓ.succ
  | 0, b, _, m, h0, hlast => by
      have hEq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← hEq] at hlast
      omega
  | M + 1, b, hb, m, h0, hlast => by
      by_cases hm : m < b ⟨M, by omega⟩
      · obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := exists_interval_of_monotone M (fun r ↦ b r.castSucc)
          (fun x y hxy ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hxy)) m h0 hm
        exact ⟨ℓ.castSucc, hℓ₁, hℓ₂⟩
      · exact ⟨Fin.last M, le_of_not_gt hm, hlast⟩

/-- Pairwise disjointness of the edge sets `chunkEdges U ℓ` across `ℓ : Fin (U.card + 1)`. -/
theorem pairwiseDisjoint_chunkEdges {n : ℕ} (U : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin (U.card + 1))) : Set (Fin (U.card + 1))).PairwiseDisjoint
      (chunkEdges U) := by
  intro ℓ₁ _ ℓ₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_chunkEdges] at he₁ he₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := chunkBoundary_monotone U (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · have h := chunkBoundary_monotone U (Fin.succ_le_castSucc_iff.mpr hgt)
    omega

/-- Exhaustiveness of `chunkEdges U`: their union over `ℓ : Fin (U.card + 1)` covers all
`Fin (n - 1)` consecutive-locus edges. -/
theorem biUnion_chunkEdges_eq_univ {n : ℕ} (U : Finset (Fin n)) :
    Finset.univ.biUnion (chunkEdges U) = (Finset.univ : Finset (Fin (n - 1))) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_chunkEdges]
  exact exists_interval_of_monotone (U.card + 1) (chunkBoundary U) (chunkBoundary_monotone U)
    e.1 (by simp) (by simp [e.2])

/-- Exact contiguous-chunk decomposition `clusteringObjective x y = ∑_{ℓ=0}^L chunkCost U ℓ x y`. -/
theorem clusteringObjective_eq_sum_chunkCost {n : ℕ} (U : Finset (Fin n))
    (x y : Fin n → EuclideanSpace ℝ (Fin 3)) :
    clusteringObjective x y = ∑ ℓ : Fin (U.card + 1), chunkCost U ℓ x y := by
  rw [clusteringObjective_def, ← biUnion_chunkEdges_eq_univ U,
    Finset.sum_biUnion (pairwiseDisjoint_chunkEdges U)]
  simp only [chunkCost_def]

/-- Chunk-level cost difference between two `±1` sign vectors equals the opposite difference of
`chunkWeightSum`. -/
theorem chunkCost_signed_sub_signed {n : ℕ} (U : Finset (Fin n)) (ℓ : Fin (U.card + 1))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {s₁ s₂ : Fin n → ℝ}
    (hs₁ : ∀ i : Fin n, s₁ i = 1 ∨ s₁ i = -1) (hs₂ : ∀ i : Fin n, s₂ i = 1 ∨ s₂ i = -1) :
    chunkCost U ℓ (signedX xBar yBar s₁) (signedY xBar yBar s₁) -
        chunkCost U ℓ (signedX xBar yBar s₂) (signedY xBar yBar s₂) =
      chunkWeightSum U ℓ xBar yBar s₂ - chunkWeightSum U ℓ xBar yBar s₁ := by
  simp only [chunkCost_def, chunkWeightSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦
    adjacentBeadCost_signed_sub_signed xBar yBar (hs₁ _) (hs₁ _) (hs₂ _) (hs₂ _)

end Papers.arxiv_2301_11764
