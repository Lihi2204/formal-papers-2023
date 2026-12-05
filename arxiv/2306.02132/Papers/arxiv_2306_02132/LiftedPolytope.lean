module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhen Li, Yang Tang, Yongqing Fan, and
Tingwen Huang, "Formation Control with Unknown Directions and General Coupling Coefficients",
arXiv:2306.02132 (v1), https://arxiv.org/abs/2306.02132v1. Original paper copyright (c) 2023
Zhen Li, Yang Tang, Yongqing Fan, and Tingwen Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Convex.Polar
public import Papers.arxiv_2306_02132.Crosspolytope

import TauCeti.Analysis.Convex.Combination

/-!
# Lifted Zero-Sum Crosspolytope Sections and Dot-Product Polarity

This module formalizes the lifted planar zero-sum crosspolytope section
$\overline{\mathcal{P}}_{2N}$ and dot-product polar contraction results from `arXiv:2306.02132v1`
(Section II.A, Section III.A, and Appendices B and F), building on
`Papers.arxiv_2306_02132.Crosspolytope` and `LinearMap.oneSidedPolar`.

## Main declarations

- `liftedOnesVec`, `liftedZeroSumHyperplane`, `liftedZeroSumCrosspolytope`, `liftedDiffHalfVec`,
  `liftedDiffHalfVertices`, `liftedZeroSumCrosspolytope_eq_convexHull`,
  `isPolytope_liftedZeroSumCrosspolytope`, `extremePoints_liftedZeroSumCrosspolytope`,
  `mem_smul_liftedZeroSumCrosspolytope_iff`: lifted section $\overline{\mathcal{P}}_{2N}$, lifted
  half-difference vertices $\overline{\mathcal{V}}$, convex hull, polytopality, extreme points, and
  nonnegative dilation characterization.
- `dotProductPolar`, `dotProductPolar_crosspolytope`, `smul_dotProductPolar_crosspolytope_subset`,
  `smul_dotProductPolar_crosspolytope_fin_subset`: dot-product polar via `LinearMap.oneSidedPolar`,
  hypercube duality $\mathcal{P}_N^\circ = [-1, 1]^N$, and step-size contraction
  $h \mathcal{P}_{2N}^\circ \subseteq \mathcal{P}_{2N}$ for $h \in (0, 1 / (2N)]$.

## Source correspondence

Source file: `P2a.tex` (`arXiv:2306.02132v1`).

- `\label{S21}` (polar definition, p. 2): `dotProductPolar`, `dotProductPolar_def`,
  `mem_dotProductPolar_iff`.
- `\label{lemma2}`, `\label{appendix2}`: `liftedOnesVec`, `liftedZeroSumHyperplane`,
  `liftedZeroSumCrosspolytope`, `liftedDiffHalfVec`, `liftedDiffHalfVertices`,
  `liftedDiffHalfVertices_eq_slice_diffHalfVertices`, `liftedZeroSumCrosspolytope_eq_convexHull`,
  `isPolytope_liftedZeroSumCrosspolytope`, `extremePoints_liftedZeroSumCrosspolytope`,
  `mem_smul_liftedZeroSumCrosspolytope_iff`.
- `\label{proposition3}`, `\label{appendix6}`: `dotProductPolar_crosspolytope`,
  `smul_dotProductPolar_crosspolytope_subset`, `smul_dotProductPolar_crosspolytope_fin_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02132

open Finset Function Set Convex Matrix PaperLib.Matrix
open scoped Pointwise

/-! ### Lifted planar zero-sum crosspolytope section $\overline{\mathcal{P}}_{2N}$ -/

section LiftedZeroSumCrosspolytope

/-- The lifted slice-indicator vector $\mathbf{1}_\iota \otimes e_2^j$ on
$\iota \times \mathrm{Fin}\,2$. -/
@[expose] noncomputable def liftedOnesVec (ι : Type*) (j : Fin 2) : ι × Fin 2 → ℝ :=
  fun ia ↦ if ia.2 = j then 1 else 0

/-- Definitional unfolding of `liftedOnesVec`. -/
theorem liftedOnesVec_def (ι : Type*) (j : Fin 2) :
    liftedOnesVec ι j = fun ia ↦ if ia.2 = j then 1 else 0 := rfl

@[simp, grind =]
theorem liftedOnesVec_apply (ι : Type*) (j : Fin 2) (ia : ι × Fin 2) :
    liftedOnesVec ι j ia = if ia.2 = j then 1 else 0 := rfl

@[simp, grind =]
theorem liftedOnesVec_dotProduct {ι : Type*} [Fintype ι] (j : Fin 2) (x : ι × Fin 2 → ℝ) :
    liftedOnesVec ι j ⬝ᵥ x = ∑ i : ι, x (i, j) := by
  rw [dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single j] <;> simp +contextual

/-- The lifted zero-sum subspace $\overline{\mathcal{H}} = \{x : \iota \times \mathrm{Fin}\,2 \to
\mathbb{R} \mid \forall j : \mathrm{Fin}\,2,\; (\mathbf{1}_\iota \otimes e_2^j) \cdot x = 0\}$. -/
@[expose] def liftedZeroSumHyperplane (ι : Type*) [Fintype ι] : Set (ι × Fin 2 → ℝ) :=
  {x | ∀ j : Fin 2, liftedOnesVec ι j ⬝ᵥ x = 0}

/-- Definitional unfolding of `liftedZeroSumHyperplane`. -/
theorem liftedZeroSumHyperplane_def (ι : Type*) [Fintype ι] :
    liftedZeroSumHyperplane ι = {x | ∀ j : Fin 2, liftedOnesVec ι j ⬝ᵥ x = 0} := rfl

@[simp, grind =]
theorem mem_liftedZeroSumHyperplane_iff {ι : Type*} [Fintype ι] {x : ι × Fin 2 → ℝ} :
    x ∈ liftedZeroSumHyperplane ι ↔ ∀ j : Fin 2, ∑ i : ι, x (i, j) = 0 := by
  simp [liftedZeroSumHyperplane]

/-- The lifted zero-sum subspace is convex. -/
theorem convex_liftedZeroSumHyperplane (ι : Type*) [Fintype ι] :
    Convex ℝ (liftedZeroSumHyperplane ι) := by
  intro x hx y hy a b _ _ _
  rw [mem_liftedZeroSumHyperplane_iff] at hx hy ⊢
  intro j; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx j, hy j]

/-- The origin belongs to `liftedZeroSumHyperplane ι`. -/
theorem zero_mem_liftedZeroSumHyperplane (ι : Type*) [Fintype ι] :
    (0 : ι × Fin 2 → ℝ) ∈ liftedZeroSumHyperplane ι := by simp

/-- `liftedZeroSumHyperplane ι` is closed under addition. -/
theorem add_mem_liftedZeroSumHyperplane {ι : Type*} [Fintype ι] {x y : ι × Fin 2 → ℝ}
    (hx : x ∈ liftedZeroSumHyperplane ι) (hy : y ∈ liftedZeroSumHyperplane ι) :
    x + y ∈ liftedZeroSumHyperplane ι := by
  rw [mem_liftedZeroSumHyperplane_iff] at hx hy ⊢
  intro j; simp [Finset.sum_add_distrib, hx j, hy j]

/-- `liftedZeroSumHyperplane ι` is closed under scalar multiplication. -/
theorem smul_mem_liftedZeroSumHyperplane {ι : Type*} [Fintype ι] (c : ℝ) {x : ι × Fin 2 → ℝ}
    (hx : x ∈ liftedZeroSumHyperplane ι) : c • x ∈ liftedZeroSumHyperplane ι := by
  rw [mem_liftedZeroSumHyperplane_iff] at hx ⊢
  intro j; simp [← Finset.mul_sum, hx j]

/-- The lifted zero-sum crosspolytope section $\overline{\mathcal{P}}_{2\iota} =
\mathcal{P}_{\iota \times \mathrm{Fin}\,2} \cap \overline{\mathcal{H}}$. -/
@[expose] def liftedZeroSumCrosspolytope (ι : Type*) [Fintype ι] : Set (ι × Fin 2 → ℝ) :=
  crosspolytope (ι × Fin 2) ∩ liftedZeroSumHyperplane ι

/-- Definitional unfolding of `liftedZeroSumCrosspolytope`. -/
theorem liftedZeroSumCrosspolytope_def (ι : Type*) [Fintype ι] :
    liftedZeroSumCrosspolytope ι = crosspolytope (ι × Fin 2) ∩ liftedZeroSumHyperplane ι := rfl

@[simp, grind =]
theorem mem_liftedZeroSumCrosspolytope_iff {ι : Type*} [Fintype ι] {x : ι × Fin 2 → ℝ} :
    x ∈ liftedZeroSumCrosspolytope ι ↔ vecNormL1 x ≤ 1 ∧ ∀ j : Fin 2, ∑ i : ι, x (i, j) = 0 := by
  simp [liftedZeroSumCrosspolytope]

/-- The lifted zero-sum crosspolytope section is convex. -/
theorem convex_liftedZeroSumCrosspolytope (ι : Type*) [Fintype ι] :
    Convex ℝ (liftedZeroSumCrosspolytope ι) :=
  (convex_crosspolytope (ι × Fin 2)).inter (convex_liftedZeroSumHyperplane ι)

/-- The origin belongs to `liftedZeroSumCrosspolytope ι`. -/
theorem zero_mem_liftedZeroSumCrosspolytope (ι : Type*) [Fintype ι] :
    (0 : ι × Fin 2 → ℝ) ∈ liftedZeroSumCrosspolytope ι := by simp

/-- `liftedZeroSumCrosspolytope ι` is symmetric under negation. -/
theorem neg_mem_liftedZeroSumCrosspolytope {ι : Type*} [Fintype ι] {x : ι × Fin 2 → ℝ}
    (hx : x ∈ liftedZeroSumCrosspolytope ι) : -x ∈ liftedZeroSumCrosspolytope ι := by
  obtain ⟨h1, h2⟩ := mem_liftedZeroSumCrosspolytope_iff.mp hx
  exact mem_liftedZeroSumCrosspolytope_iff.mpr ⟨by simpa using h1, fun j ↦ by simp [h2 j]⟩

/-- The lifted half-difference vector $\overline{e}_{p,q,j} = \frac{1}{2}(e_p - e_q) \otimes e_2^j$
on $\iota \times \mathrm{Fin}\,2$. -/
@[expose] noncomputable def liftedDiffHalfVec {ι : Type*} [DecidableEq ι] (p q : ι) (j : Fin 2) :
    ι × Fin 2 → ℝ :=
  fun ia ↦ if ia.2 = j then diffHalfVec p q ia.1 else 0

/-- Definitional unfolding of `liftedDiffHalfVec`. -/
theorem liftedDiffHalfVec_def {ι : Type*} [DecidableEq ι] (p q : ι) (j : Fin 2) :
    liftedDiffHalfVec p q j = fun ia ↦ if ia.2 = j then diffHalfVec p q ia.1 else 0 := rfl

@[simp, grind =]
theorem liftedDiffHalfVec_self {ι : Type*} [DecidableEq ι] (p : ι) (j : Fin 2) :
    liftedDiffHalfVec p p j = 0 := by ext ia; simp [liftedDiffHalfVec]

@[simp, grind =]
theorem neg_liftedDiffHalfVec {ι : Type*} [DecidableEq ι] (p q : ι) (j : Fin 2) :
    -liftedDiffHalfVec p q j = liftedDiffHalfVec q p j := by
  ext ia
  dsimp [liftedDiffHalfVec]
  split_ifs with h
  · exact congrFun (neg_diffHalfVec p q) ia.1
  · simp

@[simp, grind =]
theorem liftedDiffHalfVec_apply {ι : Type*} [DecidableEq ι] (p q : ι) (j : Fin 2)
    (ia : ι × Fin 2) :
    liftedDiffHalfVec p q j ia = if ia.2 = j then diffHalfVec p q ia.1 else 0 := rfl

/-- For distinct indices $p \ne q$ and $j \in \mathrm{Fin}\,2$, `liftedDiffHalfVec p q j` has unit
$\ell_1$ norm. -/
theorem vecNormL1_liftedDiffHalfVec_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι}
    (hpq : p ≠ q) (j : Fin 2) :
    vecNormL1 (liftedDiffHalfVec p q j) = 1 := by
  rw [vecNormL1_prod_right, Finset.sum_eq_single j]
  · simpa using vecNormL1_diffHalfVec_of_ne hpq
  · intro k _ hkj
    simp only [liftedDiffHalfVec_apply, hkj, ↓reduceIte]
    exact vecNormL1_zero
  · simp

/-- Every lifted half-difference vector lies in `liftedZeroSumCrosspolytope ι`. -/
theorem liftedDiffHalfVec_mem_liftedZeroSumCrosspolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (j : Fin 2) :
    liftedDiffHalfVec p q j ∈ liftedZeroSumCrosspolytope ι := by
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · refine mem_liftedZeroSumCrosspolytope_iff.mpr
      ⟨(vecNormL1_liftedDiffHalfVec_of_ne hpq j).le, ?_⟩
    intro k; by_cases hkj : k = j <;> simp [hkj]

/-- The lifted half-difference vertex set
$\overline{\mathcal{V}} = \{\frac{1}{2}(e_p - e_q) \otimes e_2^j \mid p \ne q,\;
j \in \mathrm{Fin}\,2\}$. -/
@[expose] def liftedDiffHalfVertices (ι : Type*) [DecidableEq ι] : Set (ι × Fin 2 → ℝ) :=
  {w | ∃ p q : ι, p ≠ q ∧ ∃ j : Fin 2, w = liftedDiffHalfVec p q j}

/-- Definitional unfolding of `liftedDiffHalfVertices`. -/
theorem liftedDiffHalfVertices_def (ι : Type*) [DecidableEq ι] :
    liftedDiffHalfVertices ι =
      {w | ∃ p q : ι, p ≠ q ∧ ∃ j : Fin 2, w = liftedDiffHalfVec p q j} := rfl

@[simp, grind =]
theorem mem_liftedDiffHalfVertices_iff {ι : Type*} [DecidableEq ι] {w : ι × Fin 2 → ℝ} :
    w ∈ liftedDiffHalfVertices ι ↔
      ∃ p q : ι, p ≠ q ∧ ∃ j : Fin 2, w = liftedDiffHalfVec p q j := Iff.rfl

/-- Equivalence of `liftedDiffHalfVertices ι` with coordinate-slice embeddings of vectors in
`diffHalfVertices ι`. -/
theorem liftedDiffHalfVertices_eq_slice_diffHalfVertices (ι : Type*) [DecidableEq ι] :
    liftedDiffHalfVertices ι =
      {w | ∃ v ∈ diffHalfVertices ι, ∃ j : Fin 2, w = fun ia ↦ if ia.2 = j then v ia.1 else 0} := by
  ext w
  simp only [mem_liftedDiffHalfVertices_iff, mem_diffHalfVertices_iff, Set.mem_ofPred_eq,
    liftedDiffHalfVec_def]
  exact ⟨fun ⟨p, q, hpq, j, hw⟩ ↦ ⟨diffHalfVec p q, ⟨p, q, hpq, rfl⟩, j, hw⟩,
    fun ⟨_, ⟨p, q, hpq, rfl⟩, j, hw⟩ ↦ ⟨p, q, hpq, j, hw⟩⟩

/-- For $p \ne q$ and $j \in \mathrm{Fin}\,2$, `liftedDiffHalfVec p q j` belongs to
`liftedDiffHalfVertices ι`. -/
theorem liftedDiffHalfVec_mem_liftedDiffHalfVertices {ι : Type*} [DecidableEq ι] {p q : ι}
    (hpq : p ≠ q) (j : Fin 2) :
    liftedDiffHalfVec p q j ∈ liftedDiffHalfVertices ι := ⟨p, q, hpq, j, rfl⟩

/-- `liftedDiffHalfVertices ι` is symmetric under negation. -/
theorem neg_mem_liftedDiffHalfVertices {ι : Type*} [DecidableEq ι] {w : ι × Fin 2 → ℝ}
    (hw : w ∈ liftedDiffHalfVertices ι) : -w ∈ liftedDiffHalfVertices ι := by
  obtain ⟨p, q, hpq, j, rfl⟩ := hw
  exact ⟨q, p, hpq.symm, j, neg_liftedDiffHalfVec p q j⟩

/-- Every lifted half-difference vertex lies in `liftedZeroSumCrosspolytope ι`. -/
theorem liftedDiffHalfVertices_subset_liftedZeroSumCrosspolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    liftedDiffHalfVertices ι ⊆ liftedZeroSumCrosspolytope ι := by
  rintro _ ⟨p, q, -, j, rfl⟩; exact liftedDiffHalfVec_mem_liftedZeroSumCrosspolytope p q j

private noncomputable def sliceLinearMap (ι : Type*) (j : Fin 2) :
    (ι → ℝ) →ₗ[ℝ] (ι × Fin 2 → ℝ) where
  toFun v ia := if ia.2 = j then v ia.1 else 0
  map_add' _ _ := by ext ia; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext ia; dsimp; split_ifs <;> simp

private lemma sliceLinearMap_mem_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (j : Fin 2) {u : ι → ℝ} (hu : u ∈ zeroSumCrosspolytope ι) :
    sliceLinearMap ι j u ∈ convexHull ℝ (liftedDiffHalfVertices ι) := by
  rw [zeroSumCrosspolytope_eq_convexHull] at hu
  have himg : sliceLinearMap ι j u ∈ (sliceLinearMap ι j) '' convexHull ℝ (diffHalfVertices ι) :=
    ⟨u, hu, rfl⟩
  rw [(sliceLinearMap ι j).image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨p, q, hpq, rfl⟩ := mem_diffHalfVertices_iff.mp hv
  exact liftedDiffHalfVec_mem_liftedDiffHalfVertices hpq j

/-- On any finite index type $\iota$ with at least two elements, the lifted zero-sum crosspolytope
section $\overline{\mathcal{P}}_{2\iota}$ equals the convex hull of the lifted half-difference
vertices $\overline{\mathcal{V}}$. -/
theorem liftedZeroSumCrosspolytope_eq_convexHull (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    liftedZeroSumCrosspolytope ι = convexHull ℝ (liftedDiffHalfVertices ι) := by
  refine Subset.antisymm ?_
    (convexHull_min liftedDiffHalfVertices_subset_liftedZeroSumCrosspolytope
      (convex_liftedZeroSumCrosspolytope ι))
  set C : Set (ι × Fin 2 → ℝ) := convexHull ℝ (liftedDiffHalfVertices ι)
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  have h0 : (0 : ι × Fin 2 → ℝ) ∈ C := by
    simpa using sliceLinearMap_mem_convexHull (ι := ι) 0 (zero_mem_zeroSumCrosspolytope ι)
  intro x hx
  obtain ⟨hx_norm, hx_sum⟩ := mem_liftedZeroSumCrosspolytope_iff.mp hx
  let slice : Fin 2 → (ι → ℝ) := fun j i ↦ x (i, j)
  let w : Fin 2 → ℝ := fun j ↦ vecNormL1 (slice j)
  let u : Fin 2 → (ι → ℝ) := fun j ↦ if w j = 0 then 0 else (w j)⁻¹ • slice j
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w j :=
    fun j _ ↦ vecNormL1_nonneg (slice j)
  have hw_sum : ∑ j : Fin 2, w j ≤ 1 := by
    simpa only [w, slice, ← vecNormL1_prod_right] using hx_norm
  have hu_mem : ∀ j : Fin 2, u j ∈ zeroSumCrosspolytope ι := fun j ↦ by
    dsimp [u]; split_ifs with hwj
    · exact zero_mem_zeroSumCrosspolytope ι
    · have hwj_pos : 0 < w j := lt_of_le_of_ne (vecNormL1_nonneg (slice j)) (Ne.symm hwj)
      refine mem_zeroSumCrosspolytope_iff.mpr ⟨?_, by simp [← Finset.mul_sum, slice, hx_sum j]⟩
      rw [vecNormL1_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwj_pos.le), inv_mul_cancel₀ hwj]
  have hwu_eq : ∀ j : Fin 2, w j • u j = slice j := fun j ↦ by
    dsimp [u]; split_ifs with hwj
    · rw [hwj, zero_smul]; exact (vecNormL1_eq_zero_iff.mp hwj).symm
    · exact smul_inv_smul₀ hwj (slice j)
  have hx_decomp : ∑ j : Fin 2, w j • sliceLinearMap ι j (u j) = x := by
    ext ⟨i, k⟩; rw [Fin.sum_univ_two]; fin_cases k
    · simpa [sliceLinearMap, slice] using congrFun (hwu_eq 0) i
    · simpa [sliceLinearMap, slice] using congrFun (hwu_eq 1) i
  rw [← hx_decomp]
  exact hconv.sum_mem_of_zero_mem h0 hw_nonneg hw_sum
    fun j _ ↦ sliceLinearMap_mem_convexHull j (hu_mem j)

private lemma coe_finset_liftedDiffHalfVertices (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (((Finset.univ.offDiag ×ˢ (Finset.univ : Finset (Fin 2))).image
        fun pqj : (ι × ι) × Fin 2 ↦ liftedDiffHalfVec pqj.1.1 pqj.1.2 pqj.2) :
      Set (ι × Fin 2 → ℝ)) = liftedDiffHalfVertices ι := by
  ext w; simp [liftedDiffHalfVertices, Prod.exists, eq_comm]

/-- The lifted zero-sum crosspolytope section in $\mathbb{R}^{\iota \times \mathrm{Fin}\,2}$ is a
convex polytope. -/
theorem isPolytope_liftedZeroSumCrosspolytope (ι : Type*) [Fintype ι] :
    IsPolytope (liftedZeroSumCrosspolytope ι) := by
  classical
  rcases subsingleton_or_nontrivial ι with hSub | hNontriv
  · have heq : liftedZeroSumCrosspolytope ι = {0} := by
      ext x; simp only [mem_liftedZeroSumCrosspolytope_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hx ↦ by simp [hx]⟩
      ext ⟨i, j⟩
      have hsingle : ∑ k : ι, x (k, j) = x (i, j) :=
        Finset.sum_eq_single i (fun k _ hki ↦ False.elim (hki (Subsingleton.elim k i))) (by simp)
      simp only [Pi.zero_apply]; linarith [hsum j]
    exact heq ▸ isPolytope_singleton 0
  · exact ⟨(Finset.univ.offDiag ×ˢ (Finset.univ : Finset (Fin 2))).image
      fun pqj : (ι × ι) × Fin 2 ↦ liftedDiffHalfVec pqj.1.1 pqj.1.2 pqj.2,
      by rw [coe_finset_liftedDiffHalfVertices, liftedZeroSumCrosspolytope_eq_convexHull]⟩

/-- On any finite index type $\iota$ with at least two elements, the extreme points of the lifted
zero-sum crosspolytope section $\overline{\mathcal{P}}_{2\iota}$ are precisely the lifted
half-difference vertices $\overline{\mathcal{V}}$. -/
theorem extremePoints_liftedZeroSumCrosspolytope (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] :
    (liftedZeroSumCrosspolytope ι).extremePoints ℝ = liftedDiffHalfVertices ι := by
  refine Subset.antisymm
    (liftedZeroSumCrosspolytope_eq_convexHull ι ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨p, q, hpq, j, rfl⟩
  refine mem_extremePoints_iff_left.mpr ⟨liftedDiffHalfVec_mem_liftedZeroSumCrosspolytope p q j, ?_⟩
  intro x hx y hy hseg
  obtain ⟨hx_norm, hx_sum⟩ := mem_liftedZeroSumCrosspolytope_iff.mp hx
  obtain ⟨hy_norm, -⟩ := mem_liftedZeroSumCrosspolytope_iff.mp hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hpq_prod : (p, j) ≠ (q, j) := fun h ↦ hpq (Prod.mk.inj h).1
  have hcomb_pq : a * (x (p, j) - x (q, j)) + b * (y (p, j) - y (q, j)) = 1 := by
    have hp := congrFun hcomb (p, j); have hq := congrFun hcomb (q, j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftedDiffHalfVec_apply, ↓reduceIte,
      diffHalfVec_apply, hpq, hpq.symm] at hp hq
    linarith
  obtain ⟨hx_diff, hx_zero⟩ :=
    sub_eq_one_and_eq_zero_off_pair hpq_prod hx_norm hy_norm ha hb hab hcomb_pq
  have hx_add : x (p, j) + x (q, j) = 0 := by
    have hsdiff := Finset.sum_sdiff (s₁ := ({p, q} : Finset ι)) (s₂ := Finset.univ)
      (f := fun i ↦ x (i, j)) (Finset.subset_univ _)
    have hrest : ∑ i ∈ Finset.univ \ ({p, q} : Finset ι), x (i, j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hx_zero (i, j) (fun h ↦ hi.2.1 (Prod.mk.inj h).1) (fun h ↦ hi.2.2 (Prod.mk.inj h).1)
    rw [Finset.sum_pair hpq, hrest, zero_add] at hsdiff; linarith [hx_sum j]
  ext ⟨i, k⟩
  by_cases hkj : k = j
  · subst hkj
    rcases eq_or_ne i p with rfl | hip
    · simp [diffHalfVec_apply, hpq]; linarith
    · rcases eq_or_ne i q with rfl | hiq
      · simp [diffHalfVec_apply, hpq.symm]; linarith
      · simp [diffHalfVec_apply, hip, hiq, hx_zero (i, k) (fun h ↦ hip (Prod.mk.inj h).1)
          (fun h ↦ hiq (Prod.mk.inj h).1)]
  · simp [hkj, hx_zero (i, k) (fun h ↦ hkj (Prod.mk.inj h).2) (fun h ↦ hkj (Prod.mk.inj h).2)]

/-- Scaling characterization of the lifted zero-sum crosspolytope section: for any $c \ge 0$,
$x \in c \cdot \mathrm{conv}(\overline{\mathcal{V}})$ holds if and only if $\|x\|_1 \le c$ and
$x \in \overline{\mathcal{H}}$. -/
theorem mem_smul_liftedZeroSumCrosspolytope_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {c : ℝ} (hc : 0 ≤ c) {x : ι × Fin 2 → ℝ} :
    x ∈ c • convexHull ℝ (liftedDiffHalfVertices ι) ↔
      vecNormL1 x ≤ c ∧ x ∈ liftedZeroSumHyperplane ι := by
  rw [← liftedZeroSumCrosspolytope_eq_convexHull]
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [Set.zero_smul_set ⟨0, zero_mem_liftedZeroSumCrosspolytope ι⟩, Set.mem_zero]
    exact ⟨fun hx ↦ by simp [hx],
      fun ⟨hnorm, _⟩ ↦ vecNormL1_eq_zero_iff.mp (le_antisymm hnorm (vecNormL1_nonneg x))⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', liftedZeroSumCrosspolytope_def,
      Set.mem_inter_iff, mem_crosspolytope_iff, vecNormL1_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, smul_mem_liftedZeroSumHyperplane c⁻¹⟩
    simpa [smul_smul, mul_inv_cancel₀ hc_pos.ne'] using smul_mem_liftedZeroSumHyperplane c h

end LiftedZeroSumCrosspolytope

/-! ### Dot-product polar and contraction into the crosspolytope -/

section DotProductPolar

/-- The one-sided dot-product polar $\mathcal{P}^\circ = \{x \in \mathbb{R}^\alpha \mid \forall y
\in \mathcal{P},\; x \cdot y \le 1\}$ of a subset $\mathcal{P} \subseteq \mathbb{R}^\alpha$,
defined via the canonical bilinear pairing `dotProductBilin ℝ ℝ` and `LinearMap.oneSidedPolar`. -/
@[expose] def dotProductPolar {α : Type*} [Fintype α] (P : Set (α → ℝ)) : Set (α → ℝ) :=
  (dotProductBilin ℝ ℝ).oneSidedPolar P

/-- Definitional unfolding of `dotProductPolar`. -/
theorem dotProductPolar_def {α : Type*} [Fintype α] (P : Set (α → ℝ)) :
    dotProductPolar P = (dotProductBilin ℝ ℝ).oneSidedPolar P := rfl

@[simp, grind =]
theorem mem_dotProductPolar_iff {α : Type*} [Fintype α] {P : Set (α → ℝ)} {x : α → ℝ} :
    x ∈ dotProductPolar P ↔ ∀ y ∈ P, x ⬝ᵥ y ≤ 1 := by
  simp [dotProductPolar, dotProduct_comm]

/-- The origin belongs to every dot-product polar `dotProductPolar P`. -/
theorem zero_mem_dotProductPolar {α : Type*} [Fintype α] (P : Set (α → ℝ)) :
    (0 : α → ℝ) ∈ dotProductPolar P :=
  (dotProductBilin ℝ ℝ).zero_mem_oneSidedPolar P

/-- The dot-product polar `dotProductPolar P` is convex for every subset `P`. -/
theorem convex_dotProductPolar {α : Type*} [Fintype α] (P : Set (α → ℝ)) :
    Convex ℝ (dotProductPolar P) :=
  (dotProductBilin ℝ ℝ).convex_oneSidedPolar P

/-- `dotProductPolar` reverses inclusion: $P \subseteq Q \implies Q^\circ \subseteq P^\circ$. -/
theorem dotProductPolar_antitone {α : Type*} [Fintype α] :
    Antitone (dotProductPolar (α := α)) :=
  (dotProductBilin ℝ ℝ).oneSidedPolar_antitone

@[simp, grind =]
theorem dotProductPolar_convexHull {α : Type*} [Fintype α] (P : Set (α → ℝ)) :
    dotProductPolar (convexHull ℝ P) = dotProductPolar P :=
  (dotProductBilin ℝ ℝ).oneSidedPolar_convexHull P

/-- Positive dilation inversion for `dotProductPolar`: $(c P)^\circ = c^{-1} P^\circ$ for
$c > 0$. -/
theorem dotProductPolar_smul {α : Type*} [Fintype α] {c : ℝ} (hc : 0 < c) (P : Set (α → ℝ)) :
    dotProductPolar (c • P) = c⁻¹ • dotProductPolar P :=
  (dotProductBilin ℝ ℝ).oneSidedPolar_smul hc P

/-- The dot-product polar of the unit crosspolytope in $\mathbb{R}^\alpha$ is the unit hypercube
$[-1, 1]^\alpha = \{x : \alpha \to \mathbb{R} \mid \forall m,\; |x_m| \le 1\}$. -/
theorem dotProductPolar_crosspolytope {α : Type*} [Fintype α] :
    dotProductPolar (crosspolytope α) = {x : α → ℝ | ∀ m : α, |x m| ≤ 1} := by
  classical
  ext x
  simp only [mem_dotProductPolar_iff, Set.mem_ofPred_eq]
  constructor
  · intro hx m
    have hpos : x m ≤ 1 := by simpa using hx (Pi.single m (1 : ℝ)) (by simp)
    have hneg : -1 ≤ x m := by
      have h := hx (Pi.single m (-1 : ℝ)) (by simp)
      simp only [dotProduct_single, mul_neg, mul_one] at h; linarith
    exact abs_le.mpr ⟨hneg, hpos⟩
  · intro hx y hy
    calc x ⬝ᵥ y = ∑ m, x m * y m := rfl
      _ ≤ ∑ m, |x m * y m| := Finset.sum_le_sum fun m _ ↦ le_abs_self _
      _ = ∑ m, |x m| * |y m| := by simp_rw [abs_mul]
      _ ≤ ∑ m, 1 * |y m| :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hx m) (abs_nonneg (y m))
      _ = vecNormL1 y := by simp [vecNormL1_real_eq]
      _ ≤ 1 := mem_crosspolytope_iff.mp hy

/-- For a nonempty finite index type $\iota$ and step size $h \in (0, 1 / (2 |\iota|)]$, scaling the
dot-product polar of $\mathcal{P}_{\iota \times \mathrm{Fin}\,2}$ by $h$ maps it inside
$\mathcal{P}_{\iota \times \mathrm{Fin}\,2}$. -/
theorem smul_dotProductPolar_crosspolytope_subset {ι : Type*} [Fintype ι] [Nonempty ι] {h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1 / (2 * (Fintype.card ι : ℝ)))) :
    h • dotProductPolar (crosspolytope (ι × Fin 2)) ⊆ crosspolytope (ι × Fin 2) := by
  obtain ⟨hh_pos, hh_le⟩ := hh
  have hcard_pos : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos; positivity
  have hh_mul_le : h * (2 * (Fintype.card ι : ℝ)) ≤ 1 := (le_div_iff₀ hcard_pos).mp hh_le
  rintro _ ⟨x, hx, rfl⟩
  rw [dotProductPolar_crosspolytope] at hx
  rw [mem_crosspolytope_iff, vecNormL1_smul, Real.norm_of_nonneg hh_pos.le]
  have hsum_le : vecNormL1 x ≤ 2 * (Fintype.card ι : ℝ) := by
    calc vecNormL1 x = ∑ m : ι × Fin 2, |x m| := vecNormL1_real_eq x
      _ ≤ ∑ _ : ι × Fin 2, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hx m
      _ = 2 * (Fintype.card ι : ℝ) := by simp [Fintype.card_prod]; ring
  exact (mul_le_mul_of_nonneg_left hsum_le hh_pos.le).trans hh_mul_le

/-- Specialization of `smul_dotProductPolar_crosspolytope_subset` to `Fin N` ($N \ne 0$): for
$h \in (0, 1 / (2N)]$, $h \mathcal{P}_{2N}^\circ \subseteq \mathcal{P}_{2N}$. -/
theorem smul_dotProductPolar_crosspolytope_fin_subset {N : ℕ} [NeZero N] {h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1 / (2 * (N : ℝ)))) :
    h • dotProductPolar (crosspolytope (Fin N × Fin 2)) ⊆ crosspolytope (Fin N × Fin 2) :=
  smul_dotProductPolar_crosspolytope_subset (by simpa using hh)

end DotProductPolar

end Papers.arxiv_2306_02132
