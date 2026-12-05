module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minho Kim, "Algebraic Characterization of
   the Voronoi Cell Structure of the $A_n$ Lattice", arXiv:2304.10186 (v1),
   https://arxiv.org/abs/2304.10186v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10186.HyperRhombusDecomp
public import PaperLib.Geometry.Convex.Polytope.NormalCone

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Faces, Boundary Structure, and Cube Projection of the $A_n$ Voronoi Cell

Formalizes Section 6.2 (`p.tex:1123-1470`) and the vertex-first projection section
(`p.tex:1493-1608`) of `arXiv:2304.10186v1`:
1. Unit-cube projection, zonotope identity, polytopality, and `unitCubeFace` projections.
2. Hyper-rhombus theorem for all $k$-faces ($2 \le k \le n - 1$) and facet form
   `xiVec n i +ᵥ rhombCell n {i, j}`.
3. `lem:rhomb.face`: bisector/`supportFaceSet` characterizations and `groupG2 n` roof tiling.
4. `lem:rhomb.vert`: `groupG2 n ⊓ groupG3 n = ⊥` and the `n` cells around `-xiVec n (Fin.last n)`.
5. `n * (n + 1)` boundary facets via `facetShiftPerm n i j`, frontier of `voronoiCellAn n 0`,
   and unique factorization `symmMatrixGroup (n + 1) = circularShiftGroup (n + 1) * G₃ * G₂`.

## Formalization Notes
See `README.md#formalization-notes` for the repaired shift index in `facetShiftPerm`
(`(i - j) mod (n + 1) - 1` replacing `i - j - 1`) and complement indexing of `unitCubeFace`.
-/

public section

open Finset Function MeasureTheory Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_10186

/-! ### 0. File-local helpers -/

private lemma one_le_of_fin_ne {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) : 1 ≤ n := by
  rcases n with _ | m
  · exact absurd (Fin.ext (by omega) : i = j) hne
  · exact Nat.succ_le_succ (Nat.zero_le m)

private lemma zero_mem_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ rhombCell n J :=
  rhombCell_def n J ▸ Convex.zero_mem_zonotope _ _

private lemma xiVec_mem_rhombCell {n : ℕ} {J : Finset (Fin (n + 1))} {k : Fin (n + 1)}
    (hk : k ∉ J) : xiVec n k ∈ rhombCell n J :=
  rhombCell_def n J ▸ Convex.apply_mem_zonotope (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩)

private lemma rhombCell_coord_eq_of_mem {n : ℕ} {J : Finset (Fin (n + 1))} {a b : Fin (n + 1)}
    (ha : a ∈ J) (hb : b ∈ J) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ rhombCell n J) :
    w a = w b := by
  obtain ⟨t, _, rfl⟩ := mem_rhombCell_iff.mp hw
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnot := (Finset.mem_sdiff.mp hk).2
  have hak : a ≠ k := fun h ↦ hnot (h ▸ ha)
  have hbk : b ≠ k := fun h ↦ hnot (h ▸ hb)
  simp [PiLp.smul_apply, smul_eq_mul, xiVec_apply, hak, hbk]

private lemma permToLinearIsometry_image_vadd {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin (n + 1))) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    permToLinearIsometry σ '' (a +ᵥ S) =
      permToLinearIsometry σ a +ᵥ (permToLinearIsometry σ '' S) := by
  ext y; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨(by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (map_add _ _ _).symm⟩),
    (by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨a + z, ⟨z, hz, rfl⟩, map_add _ _ _⟩)⟩

private lemma inner_single_sub_single {n : ℕ} (i j : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)⟫ = x i - x j := by
  rw [inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

private lemma gl_mul_image {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    matrixLinearMap ((A * B : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' S =
      matrixLinearMap (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ''
        (matrixLinearMap (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' S) := by
  rw [Set.image_image]; ext x; simp [Units.val_mul]

private lemma matrixLinearMap_of_permGLHom {n : ℕ} {M : Matrix.GeneralLinearGroup (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (h : permGLHom n σ = M) :
    (matrixLinearMap (M : Matrix (Fin n) (Fin n) ℝ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = permToLinearIsometry σ := by
  rw [← h, permGLHom_coe, matrixLinearMap_permMatrix_eq]

private lemma affineDim_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (S : Set E) : Convex.affineDim (x₀ +ᵥ S) = Convex.affineDim S := by
  let e := AffineEquiv.constVAdd ℝ E x₀
  have himg : e '' S = x₀ +ᵥ S := by ext; rfl
  rw [← himg, Convex.affineDim_image_affineEquiv]

private lemma xiVec_sub_eq_one_left {n : ℕ} {i j a : Fin (n + 1)}
    (h : xiVec n a i - xiVec n a j = 1) : i = a := by
  by_contra hia; rw [xiVec_apply, xiVec_apply] at h
  simp only [hia, ↓reduceIte] at h; split_ifs at h <;> linarith

private lemma neg_xiVec_sub_eq_one_right {n : ℕ} {i j b : Fin (n + 1)}
    (h : (-xiVec n b) i - (-xiVec n b) j = 1) : j = b := by
  by_contra hjb; simp only [PiLp.neg_apply, xiVec_apply, hjb, ↓reduceIte] at h
  split_ifs at h <;> linarith

private lemma exists_lt_pair_of_perm_ne {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)} (hne : π₁ ≠ π₂) :
    ∃ r₀ : Fin m, r₀ < π₂.symm (π₁ r₀) ∧ r₀ < π₁.symm (π₂ r₀) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun r ↦ π₁ r ≠ π₂ r
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hS ↦ hne (Equiv.ext fun r ↦ by
    by_contra hr; have hm : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    rw [hS] at hm; exact Finset.notMem_empty r hm)
  let r₀ := S.min' hSne
  have hr₀ : π₁ r₀ ≠ π₂ r₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hlt_eq : ∀ q < r₀, π₁ q = π₂ q := fun q hq ↦ by_contra fun hqne ↦
    not_le_of_gt hq (S.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqne⟩))
  have step (α β : Equiv.Perm (Fin m)) (h : α r₀ ≠ β r₀)
      (heq : ∀ q < r₀, α q = β q) : r₀ < β.symm (α r₀) := by_contra fun hle ↦ by
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | he
    · exact hlt.ne (α.injective (by simpa using heq _ hlt))
    · exact h (by simpa using congrArg β he)
  exact ⟨r₀, step π₁ π₂ hr₀ hlt_eq, step π₂ π₁ hr₀.symm fun q hq ↦ (hlt_eq q hq).symm⟩

/-! ### 1. Projection of unit cube and zonotope identity (`p.tex:1493-1608`) -/

section UnitCubeProjection

private lemma matrixLinearMap_xiMatrix_eq_sum (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    matrixLinearMap (xiMatrix n) x = ∑ j : Fin (n + 1), x j • xiVec n j := by
  ext i; rw [matrixLinearMap_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, xiMatrix_apply, xiVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma matrixLinearMap_xiMatrix_single (n : ℕ) (j : Fin (n + 1)) :
    matrixLinearMap (xiMatrix n) (EuclideanSpace.single j (1 : ℝ)) = xiVec n j := by
  rw [matrixLinearMap_xiMatrix_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma sum_smul_xiVec_eq_self {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ EuclideanSpace.zeroSumHyperplane (n + 1)) :
    ∑ j : Fin (n + 1), x j • xiVec n j = x := by
  rw [← matrixLinearMap_xiMatrix_eq_sum, matrixLinearMap_xiMatrix_eq_self hx]

/-- **Vertex-first cube projection (`p.tex:1493-1530`)**: `voronoiCellAn n 0` is the image of
`EuclideanSpace.unitCube (n + 1)` under `matrixLinearMap (xiMatrix n)`. -/
theorem voronoiCellAn_zero_eq_xiMatrix_image_unitCube (n : ℕ) :
    voronoiCellAn n 0 = matrixLinearMap (xiMatrix n) '' EuclideanSpace.unitCube (n + 1) := by
  rw [voronoiCellAn_zero_eq_iUnion_fundSimplex n, EuclideanSpace.unitCube_eq_iUnion_kuhnSimplex,
    Set.image_iUnion]
  refine Set.iUnion_congr fun σ ↦ ?_
  rw [← permToLinearIsometry_def, ← matrixLinearMap_permMatrix_eq, Set.image_image,
    fundSimplex_eq_xiMatrix_image_kuhnSimplex, Set.image_image]
  ext x; simp only [Set.mem_image]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [← matrixLinearMap_mul, ← matrixLinearMap_mul, permMatrix_mul_xiMatrix_comm,
    matrixLinearMap_mul, matrixLinearMap_permMatrix_eq]

/-- **Zonotope identity (`p.tex:1538-1552`)**: `voronoiCellAn n 0` is the zonotope generated by
the columns `{ξ₀, …, ξₙ}` of `Ξ`. -/
theorem voronoiCellAn_zero_eq_zonotope (n : ℕ) :
    voronoiCellAn n 0 = Convex.zonotope Finset.univ (xiVec n) := by
  rw [voronoiCellAn_zero_eq_xiMatrix_image_unitCube]; ext x
  simp only [Set.mem_image, EuclideanSpace.mem_unitCube_iff, Set.mem_Icc,
    Convex.mem_zonotope_iff, Finset.mem_univ, true_implies]
  exact ⟨(by rintro ⟨y, hy, rfl⟩; exact ⟨fun j ↦ y j, hy,
      (matrixLinearMap_xiMatrix_eq_sum n y).symm⟩),
    (by rintro ⟨c, hc, rfl⟩; exact ⟨WithLp.toLp 2 c, hc, matrixLinearMap_xiMatrix_eq_sum n _⟩)⟩

/-- `voronoiCellAn n 0` is a convex polytope. -/
theorem isPolytope_voronoiCellAn_zero (n : ℕ) : Convex.IsPolytope (voronoiCellAn n 0) :=
  voronoiCellAn_zero_eq_zonotope n ▸ Convex.isPolytope_zonotope Finset.univ (xiVec n)

/-- `voronoiCellAn n 0` is convex. -/
theorem convex_voronoiCellAn_zero (n : ℕ) : Convex ℝ (voronoiCellAn n 0) :=
  (isPolytope_voronoiCellAn_zero n).convex

/-- `voronoiCellAn n 0` is compact. -/
theorem isCompact_voronoiCellAn_zero (n : ℕ) : IsCompact (voronoiCellAn n 0) :=
  (isPolytope_voronoiCellAn_zero n).isCompact

/-- `0` lies in `voronoiCellAn n 0`. -/
theorem zero_mem_voronoiCellAn_zero (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ voronoiCellAn n 0 :=
  voronoiCellAn_zero_eq_zonotope n ▸ Convex.zero_mem_zonotope Finset.univ (xiVec n)

/-- Every column `xiVec n j` belongs to `voronoiCellAn n 0`. -/
theorem xiVec_mem_voronoiCellAn_zero (n : ℕ) (j : Fin (n + 1)) :
    xiVec n j ∈ voronoiCellAn n 0 :=
  voronoiCellAn_zero_eq_zonotope n ▸ Convex.apply_mem_zonotope (Finset.mem_univ j)

/-- The vector span of `voronoiCellAn n 0` equals `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem vectorSpan_voronoiCellAn_zero (n : ℕ) :
    vectorSpan ℝ (voronoiCellAn n 0) = EuclideanSpace.zeroSumHyperplane (n + 1) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Submodule.sub_mem _ (voronoiCellAn_zero_iff_sub_le_one.mp hx).1
      (voronoiCellAn_zero_iff_sub_le_one.mp hy).1
  · intro z hz; rw [← sum_smul_xiVec_eq_self hz]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (z j) ?_
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (xiVec_mem_voronoiCellAn_zero n j)
      (zero_mem_voronoiCellAn_zero n)

/-- The affine dimension of `voronoiCellAn n 0` is `n`. -/
theorem affineDim_voronoiCellAn_zero (n : ℕ) : Convex.affineDim (voronoiCellAn n 0) = n := by
  rw [Convex.affineDim_def, vectorSpan_voronoiCellAn_zero, finrank_zeroSumHyperplane]

/-- **Cube-vertex projection (`p.tex:1531-1536`)**: for `1 ≤ n`, the extreme points of
`voronoiCellAn n 0` are the `Ξ`-images of `{0, 1}^{n+1} \ {0, 𝟏}`. -/
theorem extremePoints_voronoiCellAn_zero_eq_xiMatrix_image {n : ℕ} (hn : 1 ≤ n) :
    (voronoiCellAn n 0).extremePoints ℝ =
      matrixLinearMap (xiMatrix n) '' {v : EuclideanSpace ℝ (Fin (n + 1)) |
        (∀ i, v i = 0 ∨ v i = 1) ∧ v ≠ 0 ∧ v ≠ allOnesVec (n + 1)} := by
  classical
  rw [extremePoints_voronoiCellAn_zero hn]; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨S, hSne, hSuniv, rfl⟩
    let v : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i ↦ if i ∈ S then 1 else 0
    refine ⟨v, ⟨fun i ↦ by dsimp [v]; split_ifs <;> simp, ?_, ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := hSne; intro h0
      exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) h0) (by simp [v, hj])
    · intro h1; apply hSuniv; ext j; simp only [Finset.mem_univ, iff_true]; by_contra hj
      exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) h1) (by simp [v, hj])
    · rw [matrixLinearMap_xiMatrix_eq_sum]; simp [v]
  · rintro ⟨v, ⟨hv01, hv0, hv1⟩, rfl⟩
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ v i = 1
    refine ⟨S, ?_, ?_, ?_⟩
    · by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe; apply hv0; ext i
      rcases hv01 i with h | h
      · exact h.trans (by simp)
      · exact absurd (hSe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) (Finset.notMem_empty i)
    · intro hSu; apply hv1; ext i; rw [allOnesVec_apply]
      have hi : i ∈ S := hSu ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    · rw [matrixLinearMap_xiMatrix_eq_sum]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        rcases hv01 i with h | h
        · simp [h]
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi).symm.trans
          (Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, one_smul])

/-- General `J` projection: `rhombCell n J = matrixLinearMap (xiMatrix n) '' unitCubeFace`. -/
theorem rhombCell_eq_xiMatrix_image_unitCubeFace_finset (n : ℕ) (J : Finset (Fin (n + 1))) :
    rhombCell n J = matrixLinearMap (xiMatrix n) '' unitCubeFace (n + 1) J := by
  classical
  ext x; rw [mem_rhombCell_iff, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ if i ∈ J then 0 else t i),
      mem_unitCubeFace_iff.mpr ⟨fun i hi ↦ by simp [hi, ht i hi], fun i hi ↦ by simp [hi]⟩, ?_⟩
    rw [matrixLinearMap_xiMatrix_eq_sum, ← Finset.sum_sdiff (Finset.subset_univ J)]
    have h1 : ∑ i ∈ J, (if i ∈ J then (0 : ℝ) else t i) • xiVec n i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hi]
    have h2 : ∑ i ∈ Finset.univ \ J, (if i ∈ J then (0 : ℝ) else t i) • xiVec n i =
        ∑ i ∈ Finset.univ \ J, t i • xiVec n i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
    rw [h2, h1, add_zero]
  · rintro ⟨y, hy, rfl⟩; rw [mem_unitCubeFace_iff] at hy
    refine ⟨fun i ↦ y i, fun i hi ↦ hy.1 i hi, ?_⟩
    have hJ0 : ∑ i ∈ J, y i • xiVec n i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hy.2 i hi, zero_smul]
    rw [matrixLinearMap_xiMatrix_eq_sum, ← Finset.sum_sdiff (Finset.subset_univ J),
      hJ0, add_zero]

/-- **Cube-face projection (`p.tex:1560-1589`)**: each composing hyper-rhombus `rhombCell n {j}`
is the `Ξ`-projection of `unitCubeFace (n + 1) {j}`. -/
theorem rhombCell_eq_xiMatrix_image_unitCubeFace (n : ℕ) (j : Fin (n + 1)) :
    rhombCell n {j} = matrixLinearMap (xiMatrix n) '' unitCubeFace (n + 1) {j} :=
  rhombCell_eq_xiMatrix_image_unitCubeFace_finset n {j}

/-- **Dual cube-face projection (`p.tex:1591-1608`)**: `xiVec n j +ᵥ rhombCell n {j}` is the
`Ξ`-projection of `EuclideanSpace.single j 1 +ᵥ unitCubeFace (n + 1) {j}`. -/
theorem xiVec_vadd_rhombCell_eq_xiMatrix_image_unitCubeFace (n : ℕ) (j : Fin (n + 1)) :
    xiVec n j +ᵥ rhombCell n {j} =
      matrixLinearMap (xiMatrix n) ''
        (EuclideanSpace.single j (1 : ℝ) +ᵥ unitCubeFace (n + 1) {j}) := by
  rw [rhombCell_eq_xiMatrix_image_unitCubeFace]; ext x
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  exact ⟨(by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
             exact ⟨_, ⟨y, hy, rfl⟩, by rw [map_add, matrixLinearMap_xiMatrix_single,
               add_comm (xiVec n j)]⟩),
    (by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, hy, rfl⟩, by rw [map_add, matrixLinearMap_xiMatrix_single]⟩)⟩

end UnitCubeProjection

/-! ### 2. Hyper-rhombus theorem for all $k$-faces of $V(0)$ (`p.tex:1123-1135`) -/

section VoronoiKFaces

private lemma areCongruent_vadd_local {E : Type*} [NormedAddCommGroup E] (a : E) (S : Set E) :
    S.AreCongruent (a +ᵥ S) :=
  Set.AreCongruent.of_isometry (Isometry.of_dist_eq fun _ _ ↦ by simp) (add_right_injective a)

private lemma isKFace_vadd_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (P F : Set E) (k : ℕ) :
    Convex.IsKFace (x₀ +ᵥ P) k (x₀ +ᵥ F) ↔ Convex.IsKFace P k F := by
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E x₀
  have he (S : Set E) : e '' S = x₀ +ᵥ S := by ext; rfl
  have ha (S : Set E) : e.toAffineEquiv '' S = x₀ +ᵥ S := by ext; rfl
  rw [Convex.isKFace_iff, Convex.isKFace_iff, Convex.isFace_iff, Convex.isFace_iff]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun ⟨hne, hdim⟩ ↦ ?_, fun ⟨hne, hdim⟩ ↦ ?_⟩
  · have hb := h.image_continuousAffineEquiv e.symm
    rwa [← he, ← he, ← Set.image_comp, ← Set.image_comp,
      show (e.symm ∘ e : E → E) = id from funext e.symm_apply_apply,
      Set.image_id, Set.image_id] at hb
  · rw [← he, ← he]; exact h.image_continuousAffineEquiv e
  · exact ⟨by obtain ⟨_, x, hx, rfl⟩ := hne; exact ⟨x, hx⟩,
      by rwa [← ha, Convex.affineDim_image_affineEquiv] at hdim⟩
  · exact ⟨by obtain ⟨x, hx⟩ := hne; exact ⟨x₀ +ᵥ x, Set.vadd_mem_vadd_set hx⟩,
      by rw [← ha, Convex.affineDim_image_affineEquiv]; exact hdim⟩

/-- Translation preserves the `IsHyperRhombus k` property. -/
theorem IsHyperRhombus.vadd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ {k : ℕ} {P : Set E} (x₀ : E),
      IsHyperRhombus k P → IsHyperRhombus k (x₀ +ᵥ P)
  | 0, _, _, hP => (isHyperRhombus_zero_iff.mp hP).elim
  | 1, _, x₀, hP => by
    rw [isHyperRhombus_one_iff, isParallelepiped_iff] at hP ⊢
    obtain ⟨y₀, v, hli, rfl⟩ := hP; exact ⟨x₀ + y₀, v, hli, by rw [vadd_vadd]⟩
  | 2, _, x₀, hP => by
    rw [isHyperRhombus_two_iff] at hP ⊢
    obtain ⟨y₀, v, hli, hnorm, rfl⟩ := hP; exact ⟨x₀ + y₀, v, hli, hnorm, by rw [vadd_vadd]⟩
  | m + 3, P, x₀, hP => by
    rw [isHyperRhombus_succ_succ_succ_iff] at hP ⊢; rcases hP with ⟨hpar, hfaces, hcong⟩
    have hback (S : Set E) : S = x₀ +ᵥ ((-x₀) +ᵥ S) := by simp
    refine ⟨?_, fun F hF ↦ ?_, fun F₁ F₂ hF₁ hF₂ ↦ ?_⟩
    · rw [isParallelepiped_iff] at hpar ⊢
      obtain ⟨y₀, v, hli, rfl⟩ := hpar; exact ⟨x₀ + y₀, v, hli, by rw [vadd_vadd]⟩
    · rw [hback F] at hF ⊢; rw [isKFace_vadd_iff] at hF
      exact IsHyperRhombus.vadd x₀ (hfaces _ hF)
    · rw [hback F₁] at hF₁; rw [hback F₂] at hF₂; rw [isKFace_vadd_iff] at hF₁ hF₂
      exact (areCongruent_vadd_local (-x₀) F₁).trans
        ((hcong _ _ hF₁ hF₂).trans (areCongruent_vadd_local (-x₀) F₂).symm)

private lemma exists_dual_eq_vadd_rhombCell_of_isFace_voronoiCellAn_zero {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hF : Convex.IsFace (voronoiCellAn n 0) F) (hFne : F.Nonempty) :
    ∃ φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      F = (∑ i ∈ Convex.zonotopePosIndices Finset.univ (xiVec n) φ, xiVec n i) +ᵥ
        rhombCell n (Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ)ᶜ := by
  rw [Convex.isFace_iff, voronoiCellAn_zero_eq_zonotope] at hF
  obtain ⟨φ, hF_eq⟩ := Convex.exists_eq_translate_zonotope_of_isExposed hF hFne; refine ⟨φ, ?_⟩
  have hcomp : Finset.univ \ (Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ)ᶜ =
      Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ := by ext i; simp
  rw [hF_eq, rhombCell_def, hcomp]; ext x
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h ▸ add_comm _ _⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h ▸ add_comm _ _⟩⟩

private lemma zonotopeZeroIndices_compl_nonempty_of_ne {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hF_eq : F = (∑ i ∈ Convex.zonotopePosIndices Finset.univ (xiVec n) φ, xiVec n i) +ᵥ
      rhombCell n (Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ)ᶜ)
    (hFP : F ≠ voronoiCellAn n 0) :
    (Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ)ᶜ.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hJ
  have hT : Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ = Finset.univ := by
    simpa [Finset.compl_eq_empty_iff] using hJ
  have hP : Convex.zonotopePosIndices Finset.univ (xiVec n) φ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      linarith [(Convex.mem_zonotopeZeroIndices_iff.mp (hT ▸ Finset.mem_univ i)).2,
        (Convex.mem_zonotopePosIndices_iff.mp hi).2]
  exact hFP (by rw [hF_eq, hP, Finset.sum_empty, zero_vadd, rhombCell_def, hJ,
    Finset.sdiff_empty, voronoiCellAn_zero_eq_zonotope])

/-- Every nonempty proper face of `voronoiCellAn n 0` is a translate of `rhombCell n J` for some
nonempty `J : Finset (Fin (n + 1))`. -/
theorem exists_translate_rhombCell_of_isFace_voronoiCellAn_zero {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hF : Convex.IsFace (voronoiCellAn n 0) F) (hFne : F.Nonempty) (hFP : F ≠ voronoiCellAn n 0) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (J : Finset (Fin (n + 1))),
      J.Nonempty ∧ F = x₀ +ᵥ rhombCell n J := by
  classical
  obtain ⟨φ, hF_eq⟩ := exists_dual_eq_vadd_rhombCell_of_isFace_voronoiCellAn_zero hF hFne
  exact ⟨_, _, zonotopeZeroIndices_compl_nonempty_of_ne φ hF_eq hFP, hF_eq⟩

/-- **All $k$-faces are hyper-rhombi (`p.tex:1123-1135`)**: for `2 ≤ k ≤ n - 1` (requiring
`3 ≤ n`), every $k$-dimensional face of `voronoiCellAn n 0` is a $k$-dimensional hyper-rhombus. -/
theorem isHyperRhombus_of_isKFace_voronoiCellAn_zero {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 1)
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hF : Convex.IsKFace (voronoiCellAn n 0) k F) :
    IsHyperRhombus k F := by
  obtain ⟨hface, hFne, hFdim⟩ := Convex.isKFace_iff.mp hF
  have hFP : F ≠ voronoiCellAn n 0 := fun h ↦ by
    rw [h, affineDim_voronoiCellAn_zero] at hFdim; omega
  obtain ⟨x₀, J, hJ, rfl⟩ :=
    exists_translate_rhombCell_of_isFace_voronoiCellAn_zero hface hFne hFP
  have hdim_eq : Convex.affineDim (rhombCell n J) = k := by
    rwa [← affineDim_vadd x₀ (rhombCell n J)]
  rw [affineDim_rhombCell n hJ] at hdim_eq
  have hrhomb := isHyperRhombus_rhombCell n hJ (by omega)
  rw [hdim_eq] at hrhomb; exact hrhomb.vadd x₀

/-- Every facet of `voronoiCellAn n 0` has the form `xiVec n i +ᵥ rhombCell n {i, j}` for some
`i ≠ j`. -/
theorem exists_xiVec_vadd_rhombCell_pair_of_isFacet_voronoiCellAn_zero {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hF : Convex.IsFacet (voronoiCellAn n 0) F) :
    ∃ i j : Fin (n + 1), i ≠ j ∧ F = xiVec n i +ᵥ rhombCell n {i, j} := by
  classical
  obtain ⟨hface, hFne, hFP, hdim⟩ := Convex.isFacet_iff.mp hF
  rw [affineDim_voronoiCellAn_zero] at hdim
  obtain ⟨φ, hF_eq⟩ := exists_dual_eq_vadd_rhombCell_of_isFace_voronoiCellAn_zero hface hFne
  have hTc_ne := zonotopeZeroIndices_compl_nonempty_of_ne φ hF_eq hFP
  set T := Convex.zonotopeZeroIndices Finset.univ (xiVec n) φ
  set P := Convex.zonotopePosIndices Finset.univ (xiVec n) φ
  have hFdim : Convex.affineDim F = n + 1 - Tᶜ.card := by
    rw [hF_eq, affineDim_vadd, affineDim_rhombCell n hTc_ne]
  have hTc_le : Tᶜ.card ≤ n + 1 := by simpa using Finset.card_le_univ Tᶜ
  obtain ⟨i, j, hij, hTc_eq⟩ := Finset.card_eq_two.mp (by omega : Tᶜ.card = 2)
  have hnotT {k : Fin (n + 1)} (hk : k ∈ Tᶜ) : φ (xiVec n k) ≠ 0 := fun h0 ↦
    Finset.mem_compl.mp hk (Convex.mem_zonotopeZeroIndices_iff.mpr ⟨Finset.mem_univ k, h0⟩)
  have hi_ne0 : φ (xiVec n i) ≠ 0 := hnotT (hTc_eq ▸ Finset.mem_insert_self i {j})
  have hsum_phi : φ (xiVec n i) + φ (xiVec n j) = 0 := by
    have h0 : ∑ k ∈ Finset.univ, φ (xiVec n k) = 0 := by
      rw [← map_sum, sum_xiVec_eq_zero, map_zero]
    have hsub : ∑ k ∈ Tᶜ, φ (xiVec n k) = ∑ k ∈ Finset.univ, φ (xiVec n k) :=
      Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
        (Convex.mem_zonotopeZeroIndices_iff.mp (Finset.notMem_compl.mp hk)).2
    rw [← hsub, hTc_eq, Finset.sum_pair hij] at h0; exact h0
  have hP_sub : ∀ k ∈ P, k = i ∨ k = j := fun k hk ↦ by
    have hkT : k ∉ T := fun h ↦ by linarith [(Convex.mem_zonotopeZeroIndices_iff.mp h).2,
      (Convex.mem_zonotopePosIndices_iff.mp hk).2]
    have hk_Tc := Finset.mem_compl.mpr hkT
    rwa [hTc_eq, Finset.mem_insert, Finset.mem_singleton] at hk_Tc
  have hP_sing {a b : Fin (n + 1)} (hab : ∀ k ∈ P, k = a ∨ k = b) (ha : 0 < φ (xiVec n a))
      (hb : φ (xiVec n b) < 0) : P = {a} := by
    ext k; simp only [P, Convex.mem_zonotopePosIndices_iff, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun hk ↦ (hab k (Convex.mem_zonotopePosIndices_iff.mpr
      ⟨Finset.mem_univ k, hk⟩)).resolve_right fun h ↦ by subst h; linarith, fun h ↦ h ▸ ha⟩
  rcases lt_or_gt_of_ne hi_ne0 with hi_neg | hi_pos
  · exact ⟨j, i, hij.symm, by rw [hF_eq, hP_sing (fun k hk ↦ (hP_sub k hk).symm)
      (by linarith) hi_neg, Finset.sum_singleton, hTc_eq, Finset.pair_comm]⟩
  · exact ⟨i, j, hij, by rw [hF_eq, hP_sing hP_sub hi_pos (by linarith),
      Finset.sum_singleton, hTc_eq]⟩

end VoronoiKFaces

/-! ### 3. Hyper-rhombic roof facets (`lem:rhomb.face`, `p.tex:1221-1298`) -/

section RhombicRoofFace

/-- Bisecting hyperplane characterization of `xiVec n i +ᵥ rhombCell n {i, j}` for `i ≠ j`. -/
theorem facet_eq_inter_bisector {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    xiVec n i +ᵥ rhombCell n {i, j} = {x ∈ voronoiCellAn n 0 | x i - x j = 1} := by
  ext x; rw [Set.mem_vadd_set, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [vadd_eq_add]
    have hmemV : xiVec n i + y ∈ voronoiCellAn n 0 := by
      have hsub : rhombCell n {i, j} ⊆ rhombCell n {i} := rhombCell_def n {i, j} ▸
        rhombCell_def n {i} ▸ Convex.zonotope_mono (Finset.sdiff_subset_sdiff Finset.Subset.rfl
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j})))
      exact voronoiCellAn_zero_eq_iUnion_xiVec_vadd_rhombCell n ▸
        Set.mem_iUnion.mpr ⟨i, ⟨y, hsub hy, rfl⟩⟩
    have hy_eq := rhombCell_coord_eq_of_mem (Finset.mem_insert_self i {j})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hy
    refine ⟨hmemV, ?_⟩; simp only [PiLp.add_apply, xiVec_apply, hne.symm, ↓reduceIte]; linarith
  · rintro ⟨hxV, hxeq⟩; obtain ⟨hxSum, hxBnd⟩ := voronoiCellAn_zero_iff_sub_le_one.mp hxV
    refine ⟨x - xiVec n i, mem_rhombCell_iff.mpr ⟨fun k ↦ x k - x j,
      fun k _ ↦ ⟨by linarith [hxBnd i k], hxBnd k j⟩, ?_⟩, by rw [vadd_eq_add]; abel⟩
    have hsum_univ : ∑ k : Fin (n + 1), (x k - x j) • xiVec n k = x := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_xiVec_eq_zero,
        smul_zero, sub_zero]
      exact sum_smul_xiVec_eq_self hxSum
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (x k - x j) • xiVec n k) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k ↦ (x k - x j) • xiVec n k)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)] at hsum_univ
    have hcomp : (Finset.univ.erase i).erase j = Finset.univ \ {i, j} := by
      ext k; simp [Finset.mem_erase, and_comm]
    rw [hxeq, one_smul, sub_self, zero_smul, zero_add, hcomp] at hsum_univ
    exact eq_sub_of_add_eq' hsum_univ

/-- Supporting-face characterization of `xiVec n i +ᵥ rhombCell n {i, j}` for `i ≠ j`. -/
theorem facet_eq_supportFaceSet {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    xiVec n i +ᵥ rhombCell n {i, j} =
      Convex.supportFaceSet (voronoiCellAn n 0)
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) := by
  rw [facet_eq_inter_bisector hne]; ext x; rw [Set.mem_ofPred_eq, Convex.mem_supportFaceSet_iff]
  constructor
  · rintro ⟨hxV, hxeq⟩; refine ⟨hxV, fun y hyV ↦ ?_⟩
    rw [inner_single_sub_single, inner_single_sub_single, hxeq]
    exact (voronoiCellAn_zero_iff_sub_le_one.mp hyV).2 i j
  · rintro ⟨hxV, hmax⟩
    refine ⟨hxV, le_antisymm ((voronoiCellAn_zero_iff_sub_le_one.mp hxV).2 i j) ?_⟩
    have h1 := hmax (xiVec n i) (xiVec_mem_voronoiCellAn_zero n i)
    rw [inner_single_sub_single, inner_single_sub_single] at h1
    have hxi_diff : xiVec n i i - xiVec n i j = 1 := by simp [xiVec_apply, hne.symm]
    linarith

/-- For `i ≠ j` (hence `1 ≤ n`), `xiVec n i +ᵥ rhombCell n {i, j}` is a facet of
`voronoiCellAn n 0`. -/
theorem isFacet_xiVec_vadd_rhombCell_pair {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    Convex.IsFacet (voronoiCellAn n 0) (xiVec n i +ᵥ rhombCell n {i, j}) := by
  have hn1 : 1 ≤ n := one_le_of_fin_ne hne
  have hdim : Convex.affineDim (xiVec n i +ᵥ rhombCell n {i, j}) = n - 1 := by
    rw [affineDim_vadd, affineDim_rhombCell n (Finset.insert_nonempty i {j}),
      Finset.card_pair hne]; omega
  rw [Convex.isFacet_iff_finrank_vectorSpan, ← Convex.affineDim_def, ← Convex.affineDim_def,
    hdim, affineDim_voronoiCellAn_zero]
  exact ⟨facet_eq_supportFaceSet hne ▸ Convex.isFace_supportFaceSet _ _,
    ⟨xiVec n i, ⟨0, zero_mem_rhombCell n {i, j}, by simp⟩⟩, by omega⟩

/-- For `2 ≤ n` and `i ≠ j`, `xiVec n i +ᵥ rhombCell n {i, j}` is an `(n - 1)`-dimensional
hyper-rhombus. -/
theorem isHyperRhombus_xiVec_vadd_rhombCell_pair {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)}
    (hne : i ≠ j) : IsHyperRhombus (n - 1) (xiVec n i +ᵥ rhombCell n {i, j}) := by
  have hrhomb := isHyperRhombus_rhombCell n (Finset.insert_nonempty i {j})
    (by rw [Finset.card_pair hne]; exact hn)
  rw [Finset.card_pair hne, show n + 1 - 2 = n - 1 by omega] at hrhomb
  exact hrhomb.vadd (xiVec n i)

private lemma mem_image_embedMiddlePerm_fundRoof_iff {m : ℕ} (π : Equiv.Perm (Fin m))
    {x : EuclideanSpace ℝ (Fin (m + 2))} :
    x ∈ permToLinearIsometry (embedMiddlePerm (n := m + 1) π) '' fundRoof (m + 1) ↔
      x ∈ EuclideanSpace.zeroSumHyperplane (m + 2) ∧
        Antitone (fun i : Fin (m + 2) ↦ x (embedMiddlePerm (n := m + 1) π i)) ∧
        x 0 - x (Fin.last (m + 1)) = 1 := by
  let τ := embedMiddlePerm (n := m + 1) π
  have hinv : x ∈ permToLinearIsometry τ '' fundRoof (m + 1) ↔
      permToLinearIsometry τ⁻¹ x ∈ fundRoof (m + 1) := by
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨permToLinearIsometry τ⁻¹ x, hx, ?_⟩⟩
    · have h : permToLinearIsometry τ⁻¹ (permToLinearIsometry τ y) = y := by
        ext i; simp [permToLinearIsometry_apply, show τ⁻¹.symm = τ from rfl]
      rwa [← hyx, h]
    · ext i; simp [permToLinearIsometry_apply, show τ⁻¹.symm = τ from rfl]
  have hcoord (i : Fin (m + 2)) : permToLinearIsometry τ⁻¹ x i = x (τ i) := by
    simp [permToLinearIsometry_apply, show τ⁻¹.symm = τ from rfl]
  rw [hinv, fundRoof_eq_inter_hyperplane, Set.mem_ofPred_eq, mem_fundSimplex_iff]
  simp only [hcoord]
  rw [embedMiddlePerm_zero (n := m + 1) π, embedMiddlePerm_last (n := m + 1) π]
  have hsum : (permToLinearIsometry τ⁻¹ x ∈ EuclideanSpace.zeroSumHyperplane (m + 2)) ↔
      (x ∈ EuclideanSpace.zeroSumHyperplane (m + 2)) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff, EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp_rw [hcoord]; rw [Equiv.sum_comp τ fun i ↦ x i]
  rw [hsum]
  exact ⟨fun ⟨⟨h1, h2, _⟩, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨⟨h1, h2, by linarith⟩, h4⟩⟩

/-- **First part of `lem:rhomb.face` (`p.tex:1221-1244`)**: for `1 ≤ n`,
`xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}` is the union of the `(n - 1)!` images of `fundRoof n`
under `groupG2 n`. -/
theorem xiVec_zero_vadd_rhombCell_zero_last_eq_iUnion_groupG2 {n : ℕ} (hn : 1 ≤ n) :
    xiVec n 0 +ᵥ rhombCell n {0, Fin.last n} =
      ⋃ M : groupG2 n,
        matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n := by
  rcases n with _ | m; · omega
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) :=
    Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
  rw [facet_eq_inter_bisector hne]; ext x
  rw [Set.mem_ofPred_eq, Set.mem_iUnion, voronoiCellAn_zero_iff_sub_le_one]
  constructor
  · rintro ⟨⟨hxSum, hxBnd⟩, hxeq⟩
    let f : Fin m → ℝ := fun r ↦ x r.castSucc.succ
    let π := Tuple.sortDesc f
    refine ⟨⟨permGLHom (m + 2) (embedMiddlePerm (n := m + 1) π), mem_groupG2_iff.mpr ⟨π, rfl⟩⟩,
      ?_⟩
    dsimp only; rw [permGLHom_coe, matrixLinearMap_permMatrix_eq]
    refine (mem_image_embedMiddlePerm_fundRoof_iff (m := m) π).mpr
      ⟨hxSum, fun i₁ i₂ hi ↦ ?_, hxeq⟩
    dsimp only
    rcases eq_or_ne i₁ 0 with rfl | h10
    · rw [embedMiddlePerm_zero]
      linarith [hxBnd (embedMiddlePerm (n := m + 1) π i₂) (Fin.last _)]
    · rcases eq_or_ne i₂ (Fin.last (m + 1)) with rfl | h2l
      · rw [embedMiddlePerm_last]; linarith [hxBnd 0 (embedMiddlePerm (n := m + 1) π i₁)]
      · have : 0 < i₁.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h10)
        have : i₂.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₂.isLt)
          (Fin.val_ne_of_ne h2l)
        let q₁ : Fin m := ⟨i₁.1 - 1, by omega⟩; let q₂ : Fin m := ⟨i₂.1 - 1, by omega⟩
        rw [show i₁ = q₁.castSucc.succ from Fin.ext (by dsimp [q₁]; omega),
          show i₂ = q₂.castSucc.succ from Fin.ext (by dsimp [q₂]; omega),
          embedMiddlePerm_castSucc_succ, embedMiddlePerm_castSucc_succ]
        exact Tuple.antitone_sortDesc f (Fin.mk_le_mk.mpr (by have : i₁.1 ≤ i₂.1 := hi; omega))
  · rintro ⟨M, hxM⟩; obtain ⟨π, hπ⟩ := mem_groupG2_iff.mp M.2
    rw [matrixLinearMap_of_permGLHom hπ] at hxM
    have hxM' := (mem_image_embedMiddlePerm_fundRoof_iff (m := m) π).mp hxM
    refine ⟨⟨hxM'.1, fun a b ↦ ?_⟩, hxM'.2.2⟩
    let τ := embedMiddlePerm (n := m + 1) π
    have ha : x a ≤ x 0 := by simpa [τ] using hxM'.2.1 (Fin.zero_le (τ.symm a))
    have hb : x (Fin.last (m + 1)) ≤ x b := by simpa [τ] using hxM'.2.1 (Fin.le_last (τ.symm b))
    linarith [hxM'.2.2]

/-- `fundRoof n` is contained in `xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}` for `1 ≤ n`. -/
theorem fundRoof_subset_zero_last_facet {n : ℕ} (hn : 1 ≤ n) :
    fundRoof n ⊆ xiVec n 0 +ᵥ rhombCell n {0, Fin.last n} :=
  (xiVec_zero_vadd_rhombCell_zero_last_eq_iUnion_groupG2 hn).symm ▸
    fun _ hx ↦ Set.mem_iUnion.mpr ⟨1, by simpa using hx⟩

private lemma fundVertex_one_eq_xiVec_zero {n : ℕ} (hn : 1 ≤ n) :
    fundVertex n ⟨1, by omega⟩ = xiVec n 0 := by
  ext k; rw [fundVertex_apply, xiVec_apply]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  by_cases hk0 : k = 0
  · subst hk0; simp only [Fin.val_zero, zero_lt_one, ↓reduceIte]
    rw [Nat.cast_sub (by omega : 1 ≤ n + 1)]; push_cast; field_simp [hpos]
  · have hk1 : ¬ (k : ℕ) < 1 := Nat.not_lt.mpr (Fin.pos_iff_ne_zero.mpr hk0)
    simp [hk1, hk0]; ring

private lemma fundVertex_last_eq_neg_xiVec_last (n : ℕ) :
    fundVertex n (Fin.last n) = -xiVec n (Fin.last n) := by
  ext k; rw [fundVertex_apply, PiLp.neg_apply, xiVec_apply]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  by_cases hkl : k = Fin.last n
  · subst hkl; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, neg_sub]
    field_simp [hpos]; ring
  · have hklt : (k : ℕ) < n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (Fin.val_ne_of_ne hkl)
    simp only [Fin.val_last, hklt, ↓reduceIte, hkl, zero_sub, neg_neg]
    rw [Nat.cast_sub (by omega : n ≤ n + 1)]; push_cast; field_simp [hpos]; ring

private lemma xiVec_zero_mem_fundRoof {n : ℕ} (hn : 1 ≤ n) : xiVec n 0 ∈ fundRoof n :=
  fundVertex_one_eq_xiVec_zero hn ▸ fundRoof_def n ▸
    subset_convexHull ℝ _ ⟨⟨1, by omega⟩, by rw [Set.mem_ofPred_eq]; exact Nat.zero_lt_one, rfl⟩

private lemma neg_xiVec_last_mem_fundRoof {n : ℕ} (hn : 1 ≤ n) :
    -xiVec n (Fin.last n) ∈ fundRoof n :=
  fundVertex_last_eq_neg_xiVec_last n ▸ fundRoof_def n ▸
    subset_convexHull ℝ _ ⟨Fin.last n, by rw [Set.mem_ofPred_eq, Fin.val_last]; omega, rfl⟩

/-- Uniqueness in `lem:rhomb.face`: for `1 ≤ n`, `xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}` is the
unique facet of `voronoiCellAn n 0` containing `fundRoof n`. -/
theorem eq_zero_last_facet_of_isFacet_of_fundRoof_subset {n : ℕ} (hn : 1 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hF : Convex.IsFacet (voronoiCellAn n 0) F)
    (hsub : fundRoof n ⊆ F) : F = xiVec n 0 +ᵥ rhombCell n {0, Fin.last n} := by
  obtain ⟨i, j, hij, rfl⟩ := exists_xiVec_vadd_rhombCell_pair_of_isFacet_voronoiCellAn_zero hF
  have hbis : ∀ x ∈ fundRoof n, x i - x j = 1 := fun x hx ↦
    ((facet_eq_inter_bisector hij).subset (hsub hx)).2
  rw [xiVec_sub_eq_one_left (hbis _ (xiVec_zero_mem_fundRoof hn)),
    neg_xiVec_sub_eq_one_right (hbis _ (neg_xiVec_last_mem_fundRoof hn))]

private lemma strictAnti_of_mem_intrinsicInterior_fundRoof {m : ℕ} (π : Equiv.Perm (Fin m))
    {y : EuclideanSpace ℝ (Fin (m + 2))}
    (hy : y ∈ intrinsicInterior ℝ
      (permToLinearIsometry (embedMiddlePerm (n := m + 1) π) '' fundRoof (m + 1))) :
    StrictAnti (fun r : Fin m ↦ y ((π r).castSucc.succ)) := by
  let τ := embedMiddlePerm (n := m + 1) π
  let S := permToLinearIsometry τ '' fundRoof (m + 1)
  have hy_mem := (mem_image_embedMiddlePerm_fundRoof_iff π).mp (intrinsicInterior_subset hy)
  intro r₁ r₂ hr
  have hanti : y ((π r₂).castSucc.succ) ≤ y ((π r₁).castSucc.succ) := by
    simpa [τ] using hy_mem.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hr.le))
  refine lt_of_le_of_ne hanti fun heq ↦ ?_; dsimp only at heq
  have hxi_mem (r : Fin m) : xiVec (m + 1) ((π r).castSucc.succ) ∈ vectorSpan ℝ S := by
    have hv1 : fundVertex (m + 1) r.succ.castSucc ∈ fundRoof (m + 1) :=
      fundRoof_def (m + 1) ▸ subset_convexHull ℝ _ ⟨r.succ.castSucc, by simp, rfl⟩
    have hv2 : fundVertex (m + 1) r.succ.succ ∈ fundRoof (m + 1) :=
      fundRoof_def (m + 1) ▸ subset_convexHull ℝ _ ⟨r.succ.succ, by simp, rfl⟩
    have hdiff := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem (permToLinearIsometry τ) hv2)
      (Set.mem_image_of_mem (permToLinearIsometry τ) hv1)
    rw [vsub_eq_sub, ← map_sub, fundVertex_succ_sub_castSucc, permToLinearIsometry_xiVec] at hdiff
    simpa [τ] using hdiff
  let d : EuclideanSpace ℝ (Fin (m + 2)) :=
    EuclideanSpace.single ((π r₂).castSucc.succ) (1 : ℝ) -
      EuclideanSpace.single ((π r₁).castSucc.succ) (1 : ℝ)
  have hd_dir : d ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan, show d = xiVec (m + 1) ((π r₂).castSucc.succ) -
        xiVec (m + 1) ((π r₁).castSucc.succ) by ext i; simp [d, xiVec_apply, PiLp.sub_apply]]
    exact Submodule.sub_mem _ (hxi_mem r₂) (hxi_mem r₁)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hd_dir)
  let t : ℝ := δ / 2; have htpos : 0 < t := half_pos hδpos
  have htanti := ((mem_image_embedMiddlePerm_fundRoof_iff π).mp (hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; exact half_lt_self hδpos))).2.1
    (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hr.le))
  simp only [embedMiddlePerm_castSucc_succ] at htanti
  have hne_idx : (π r₂).castSucc.succ ≠ (π r₁).castSucc.succ := fun h ↦
    hr.ne' (π.injective (Fin.castSucc_injective _ (Fin.succ_injective _ h)))
  have hy1 : (y + t • d) ((π r₁).castSucc.succ) = y ((π r₁).castSucc.succ) - t := by
    simp [d, hne_idx]; ring
  have hy2 : (y + t • d) ((π r₂).castSucc.succ) = y ((π r₂).castSucc.succ) + t := by
    simp [d, hne_idx.symm]
  rw [hy1, hy2] at htanti; linarith

/-- **Disjoint relative interiors in `lem:rhomb.face`**: distinct elements of `groupG2 n` map
`fundRoof n` to sets with pairwise disjoint intrinsic interiors. -/
theorem disjoint_interior_facet_groupG2_fundRoof {n : ℕ} (hn : 1 ≤ n) {M₁ M₂ : groupG2 n}
    (hne : M₁ ≠ M₂) :
    Disjoint
      (intrinsicInterior ℝ
        (matrixLinearMap ((M₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n))
      (intrinsicInterior ℝ
        (matrixLinearMap ((M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n)) := by
  rcases n with _ | m; · omega
  obtain ⟨π₁, hπ₁⟩ := mem_groupG2_iff.mp M₁.2; obtain ⟨π₂, hπ₂⟩ := mem_groupG2_iff.mp M₂.2
  have hπne : π₁ ≠ π₂ := fun h ↦ hne (Subtype.ext (by rw [← hπ₁, ← hπ₂, h]))
  rw [matrixLinearMap_of_permGLHom hπ₁, matrixLinearMap_of_permGLHom hπ₂, Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨r₀, h2lt, h1lt⟩ := exists_lt_pair_of_perm_ne hπne
  linarith [by simpa using strictAnti_of_mem_intrinsicInterior_fundRoof π₂ hy₂ h2lt,
    by simpa using strictAnti_of_mem_intrinsicInterior_fundRoof π₁ hy₁ h1lt]

/-- All `(n - 1)!` simplices in `xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}` are congruent to
`fundRoof n`. -/
theorem areCongruent_groupG2_fundRoof (n : ℕ) (M : groupG2 n) :
    Set.AreCongruent (fundRoof n)
      (matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n) := by
  obtain ⟨π, hπ⟩ := mem_groupG2_iff.mp M.2; rw [matrixLinearMap_of_permGLHom hπ]
  exact Set.AreCongruent.of_isometry (permToLinearIsometry (embedMiddlePerm π)).isometry
    (permToLinearIsometry (embedMiddlePerm π)).injective

/-- **Shared edge in `lem:rhomb.face` (`p.tex:1246, 1293-1297`)**: for `1 ≤ n`, the intersection
of the `(n - 1)!` images of `fundRoof n` under `groupG2 n` equals
`segment ℝ (xiVec n 0) (-xiVec n (Fin.last n))`. -/
theorem iInter_groupG2_image_fundRoof_eq_segment {n : ℕ} (hn : 1 ≤ n) :
    (⋂ M : groupG2 n,
      matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n) =
      segment ℝ (xiVec n 0) (-xiVec n (Fin.last n)) := by
  rcases n with _ | m; · omega
  ext x; rw [Set.mem_iInter]
  constructor
  · intro hx
    have hx1 : x ∈ fundRoof (m + 1) := by simpa using hx ⟨1, OneMemClass.one_mem _⟩
    rw [fundRoof_eq_inter_hyperplane, Set.mem_ofPred_eq, mem_fundSimplex_iff] at hx1
    rcases hx1 with ⟨⟨hxSum, hxAnti, _⟩, hxeq⟩
    rcases m with _ | p
    · have h0 : x 0 + x 1 = 0 := by
        simpa [Fin.sum_univ_two] using (EuclideanSpace.mem_zeroSumHyperplane_iff x).mp hxSum
      have hlast : Fin.last (0 + 1) = 1 := rfl; rw [hlast] at hxeq
      rw [show x = xiVec 1 0 from by ext i; fin_cases i <;> simp [xiVec_apply] <;> linarith]
      exact left_mem_segment ℝ _ _
    · have hxrev := hx ⟨permGLHom (p + 3) (embedMiddlePerm (n := p + 2) Fin.revPerm),
        mem_groupG2_iff.mpr ⟨Fin.revPerm, rfl⟩⟩
      dsimp only at hxrev; rw [permGLHom_coe, matrixLinearMap_permMatrix_eq] at hxrev
      have hxrev' := (mem_image_embedMiddlePerm_fundRoof_iff (m := p + 1) Fin.revPerm).mp hxrev
      let c : ℝ := x (0 : Fin (p + 1)).castSucc.succ
      have hmid : ∀ r : Fin (p + 1), x r.castSucc.succ = c := fun r ↦ by
        have hle := hxAnti (Fin.succ_le_succ_iff.mpr
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.zero_le r)))
        have hge := hxrev'.2.1 (Fin.succ_le_succ_iff.mpr
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last (Fin.rev r))))
        simp only [embedMiddlePerm_castSucc_succ, Fin.revPerm_apply,
          Fin.rev_last, Fin.rev_rev] at hge
        exact le_antisymm hle hge
      have hsum_all : x 0 + ((p : ℝ) + 1) * c + x (Fin.last (p + 2)) = 0 := by
        have hs := (EuclideanSpace.mem_zeroSumHyperplane_iff x).mp hxSum
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hs
        have hms : ∑ r : Fin (p + 1), x r.castSucc.succ = ((p : ℝ) + 1) * c := by
          rw [Finset.sum_congr rfl fun r _ ↦ hmid r, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
        have hl : (Fin.last (p + 1)).succ = Fin.last (p + 2) := rfl; rw [hms, hl] at hs; linarith
      let t : ℝ := c - x (Fin.last (p + 2))
      have hcle : x (Fin.last (p + 2)) ≤ c := hxAnti (Fin.le_last _)
      have hle0 : c ≤ x 0 := hxAnti (Fin.zero_le _)
      rw [segment_eq_image']; refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      have hc : (2 * t - 1) * ((p : ℝ) + 3)⁻¹ = c := by
        have hpos : ((p : ℝ) + 3) ≠ 0 := by positivity
        rw [← show ((p : ℝ) + 3) * c = 2 * t - 1 by dsimp [t]; linarith]; field_simp [hpos]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
        smul_eq_mul, xiVec_apply]
      rw [show ((p + 1 + 1 : ℕ) : ℝ) + 1 = (p : ℝ) + 3 by push_cast; ring,
        show ((if k = 0 then (1 : ℝ) else 0) - ((p : ℝ) + 3)⁻¹) +
          t * (-((if k = Fin.last (p + 2) then 1 else 0) - ((p : ℝ) + 3)⁻¹) -
            ((if k = 0 then (1 : ℝ) else 0) - ((p : ℝ) + 3)⁻¹)) =
          (if k = 0 then 1 - t else 0) - (if k = Fin.last (p + 2) then t else 0) +
            (2 * t - 1) * ((p : ℝ) + 3)⁻¹ by split_ifs <;> ring, hc]
      by_cases hk0 : k = 0
      · subst hk0
        have hne_l : (0 : Fin (p + 3)) ≠ Fin.last (p + 2) :=
          Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
        simp only [hne_l, ↓reduceIte]; dsimp [t]; linarith
      · by_cases hkl : k = Fin.last (p + 2)
        · subst hkl; simp only [hk0, ↓reduceIte]; dsimp [t]; linarith
        · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
          have hklt : k.1 < p + 2 :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (Fin.val_ne_of_ne hkl)
          let r : Fin (p + 1) := ⟨k.1 - 1, by omega⟩
          simp only [hk0, hkl, ↓reduceIte, sub_zero, zero_add]
          rw [← show r.castSucc.succ = k from Fin.ext (by dsimp [r]; omega), hmid r]
  · intro hx M; obtain ⟨π, hπ⟩ := mem_groupG2_iff.mp M.2; rw [matrixLinearMap_of_permGLHom hπ]
    refine ⟨x, ?_, ?_⟩
    · rw [fundRoof_def]; exact (convex_convexHull ℝ _).segment_subset
        (fundRoof_def (m + 1) ▸ xiVec_zero_mem_fundRoof hn)
        (fundRoof_def (m + 1) ▸ neg_xiVec_last_mem_fundRoof (Nat.succ_pos m)) hx
    · rw [segment_eq_image'] at hx; obtain ⟨t, _, rfl⟩ := hx
      simp [map_add, map_smul, map_sub, map_neg, permToLinearIsometry_xiVec]

end RhombicRoofFace

/-! ### 4. Vertex neighborhood of $-\xi_{n+1}$ (`lem:rhomb.vert`, `p.tex:1304-1360`) -/

section VertexNeighborhood

private lemma circularShiftPerm_apply_fin (n : ℕ) (j : ℤ) (i : Fin (n + 1)) :
    circularShiftPerm (n + 1) j i = i + j • (1 : Fin (n + 1)) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, circularShiftPerm_add, Equiv.Perm.mul_apply, ih,
      circularShiftPerm_succ, zpow_one, finRotate_apply, add_zsmul, one_zsmul]; abel
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), circularShiftPerm_add, Equiv.Perm.mul_apply, ih,
      circularShiftPerm_succ, zpow_neg_one, Equiv.Perm.inv_def, finRotate_symm_apply,
      sub_eq_add_neg, add_zsmul, neg_one_zsmul, neg_zsmul]; abel

private lemma nsmul_one_val {n : ℕ} :
    ∀ k : ℕ, ((k • (1 : Fin (n + 1)) : Fin (n + 1)) : ℕ) = k % (n + 1)
  | 0 => by simp
  | k + 1 => by
    rw [add_nsmul, one_nsmul, Fin.val_add, nsmul_one_val k,
      show ((1 : Fin (n + 1)) : ℕ) = 1 % (n + 1) from Fin.val_ofNat _ 1,
      Nat.add_mod_mod, Nat.mod_add_mod]

private lemma circularShiftPerm_eq_of_zsmul_eq {n : ℕ} {j₁ j₂ : ℤ}
    (hj : j₁ • (1 : Fin (n + 1)) = j₂ • (1 : Fin (n + 1))) :
    circularShiftPerm (n + 1) j₁ = circularShiftPerm (n + 1) j₂ :=
  Equiv.ext fun i ↦ by rw [circularShiftPerm_apply_fin, circularShiftPerm_apply_fin, hj]

private lemma groupG3_elem_image_zero_last_facet {m : ℕ} (j : ℤ) :
    matrixLinearMap ((permGLHom (m + 2) (embedUpperPerm (circularShiftPerm (m + 1) j)) :
      Matrix.GeneralLinearGroup (Fin (m + 2)) ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) ''
        (xiVec (m + 1) 0 +ᵥ rhombCell (m + 1) {0, Fin.last (m + 1)}) =
      xiVec (m + 1) (circularShiftPerm (m + 1) j 0).castSucc +ᵥ
        rhombCell (m + 1) {(circularShiftPerm (m + 1) j 0).castSucc, Fin.last (m + 1)} := by
  rw [permGLHom_coe, matrixLinearMap_permMatrix_eq, permToLinearIsometry_image_vadd,
    permToLinearIsometry_xiVec, permToLinearIsometry_image_rhombCell,
    Finset.image_insert, Finset.image_singleton,
    show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
    embedUpperPerm_castSucc, embedUpperPerm_last]

/-- `groupG2 n ⊓ groupG3 n = ⊥` (`p.tex:1338`). -/
theorem groupG2_inf_groupG3_eq_bot (n : ℕ) : groupG2 n ⊓ groupG3 n = ⊥ := by
  rw [eq_bot_iff]; intro M ⟨hM2, hM3⟩; rw [Subgroup.mem_bot]
  rcases n with _ | m
  · obtain ⟨σ, rfl⟩ := mem_groupG2_iff.mp hM2
    rw [show embedMiddlePerm (n := 0) σ = 1 from Equiv.ext fun x ↦ Fin.ext (by omega), map_one]
  · obtain ⟨σ, hσ⟩ := mem_groupG2_iff.mp hM2; obtain ⟨j, hj⟩ := mem_groupG3_iff.mp hM3
    have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 2)) ↦ p 0)
      (permGLHom_injective (m + 2) (hσ.trans hj.symm))
    rw [embedMiddlePerm_zero, show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
      embedUpperPerm_castSucc] at h0
    have hz : j • (1 : Fin (m + 1)) = 0 := by
      have h := (Fin.castSucc_injective (m + 1) h0).symm
      rwa [circularShiftPerm_apply_fin, zero_add] at h
    have heu : embedUpperPerm (1 : Equiv.Perm (Fin (m + 1))) = 1 :=
      Equiv.ext fun i ↦ by induction i using Fin.lastCases <;> simp
    rw [← hj, circularShiftPerm_eq_of_zsmul_eq (hz.trans (zero_zsmul _).symm),
      circularShiftPerm_zero_shift, heu, map_one]

/-- Explicit action of `groupG3 n` on `xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}`
(`p.tex:1350`). -/
theorem groupG3_image_zero_last_facet_eq {n : ℕ} (hn : 1 ≤ n) :
    Set.range (fun M : groupG3 n ↦
      matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n})) =
      Set.range (fun k : Fin n ↦ xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}) := by
  rcases n with _ | m; · omega
  ext F; simp only [Set.mem_range]
  constructor
  · rintro ⟨M, rfl⟩; obtain ⟨j, hj⟩ := mem_groupG3_iff.mp M.2
    exact ⟨circularShiftPerm (m + 1) j 0,
      by rw [← hj]; exact (groupG3_elem_image_zero_last_facet j).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨permGLHom (m + 2) (embedUpperPerm (circularShiftPerm (m + 1) (k : ℤ))),
      mem_groupG3_iff.mpr ⟨(k : ℤ), rfl⟩⟩, ?_⟩
    have h0 : circularShiftPerm (m + 1) (k : ℤ) 0 = k := Fin.ext (by
      rw [circularShiftPerm_apply_fin, zero_add, natCast_zsmul, nsmul_one_val,
        Nat.mod_eq_of_lt k.isLt])
    dsimp only; rw [groupG3_elem_image_zero_last_facet, h0]

/-- Distinct `k : Fin n` give distinct facets `xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc,
Fin.last n}`. -/
theorem injective_facet_castSucc_last (n : ℕ) :
    Function.Injective fun k : Fin n ↦
      xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n} := by
  intro k₁ k₂ heq; dsimp only at heq
  have h1 : xiVec n k₁.castSucc ∈ xiVec n k₁.castSucc +ᵥ rhombCell n {k₁.castSucc, Fin.last n} :=
    ⟨0, zero_mem_rhombCell n {k₁.castSucc, Fin.last n}, by simp⟩
  rw [heq, facet_eq_inter_bisector (Fin.castSucc_lt_last k₂).ne, Set.mem_ofPred_eq] at h1
  exact Fin.castSucc_injective n (xiVec_sub_eq_one_left h1.2).symm

/-- Distinct elements of `groupG3 n` give distinct images of
`xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}`. -/
theorem injective_groupG3_image_zero_last_facet {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective fun M : groupG3 n ↦
      matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}) := by
  rcases n with _ | m; · omega
  intro M₁ M₂ heq; dsimp only at heq
  obtain ⟨j₁, hj₁⟩ := mem_groupG3_iff.mp M₁.2; obtain ⟨j₂, hj₂⟩ := mem_groupG3_iff.mp M₂.2
  rw [← hj₁, ← hj₂, groupG3_elem_image_zero_last_facet j₁,
    groupG3_elem_image_zero_last_facet j₂] at heq
  have hc0 := injective_facet_castSucc_last (m + 1) heq
  rw [circularShiftPerm_apply_fin, circularShiftPerm_apply_fin, zero_add, zero_add] at hc0
  exact Subtype.ext (by rw [← hj₁, ← hj₂, circularShiftPerm_eq_of_zsmul_eq hc0])

/-- `-xiVec n (Fin.last n)` belongs to `xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc,
Fin.last n}` for every `k : Fin n` (`p.tex:1352-1359`). -/
theorem neg_xiVec_last_mem_facet_castSucc_last {n : ℕ} (k : Fin n) :
    -xiVec n (Fin.last n) ∈ xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n} := by
  rw [Set.mem_vadd_set]
  refine ⟨-xiVec n (Fin.last n) - xiVec n k.castSucc,
    mem_rhombCell_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩,
    by rw [vadd_eq_add]; abel⟩
  simp only [one_smul]; have hsum := sum_xiVec_eq_zero n
  rw [← Finset.add_sum_erase Finset.univ (xiVec n) (Finset.mem_univ (Fin.last n)),
    ← Finset.add_sum_erase _ (xiVec n)
      (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne, Finset.mem_univ _⟩)] at hsum
  have hcomp : (Finset.univ.erase (Fin.last n)).erase k.castSucc =
      Finset.univ \ {k.castSucc, Fin.last n} := by ext r; simp [Finset.mem_erase, and_comm]
  rw [hcomp] at hsum; exact eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_right hsum)

/-- Each cell `xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}` (`k : Fin n`) is a
facet of `rhombCell n {Fin.last n}` (`p.tex:1313-1315`). -/
theorem isFacet_rhombCell_last_castSucc_last {n : ℕ} (k : Fin n) :
    Convex.IsFacet (rhombCell n {Fin.last n})
      (xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}) := by
  have hne : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
  have hsub : xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n} ⊆
      rhombCell n {Fin.last n} := fun x hx ↦ by
    rw [facet_eq_inter_bisector hne, Set.mem_ofPred_eq, voronoiCellAn_zero_iff_sub_le_one] at hx
    exact (mem_rhombCell_singleton_iff (Fin.last n)).mpr
      ⟨hx.1.1, fun r ↦ ⟨by linarith [hx.1.2 k.castSucc r, hx.2], hx.1.2 r (Fin.last n)⟩⟩
  have hsupp : xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n} =
      Convex.supportFaceSet (rhombCell n {Fin.last n})
        (EuclideanSpace.single k.castSucc (1 : ℝ) - EuclideanSpace.single (Fin.last n) 1) := by
    ext x; rw [Convex.mem_supportFaceSet_iff, facet_eq_inter_bisector hne, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxV, hxeq⟩; refine ⟨hsub ((facet_eq_inter_bisector hne).symm ▸ ⟨hxV, hxeq⟩),
        fun y hy ↦ ?_⟩
      rw [inner_single_sub_single, inner_single_sub_single, hxeq]
      exact ((mem_rhombCell_singleton_iff (Fin.last n)).mp hy).2 k.castSucc |>.2
    · rintro ⟨hxR, hmax⟩
      have hxV : x ∈ voronoiCellAn n 0 :=
        voronoiCellAn_zero_eq_iUnion_rhombCell n ▸ Set.mem_iUnion.mpr ⟨Fin.last n, hxR⟩
      have h1 := hmax (xiVec n k.castSucc)
        (hsub ⟨0, zero_mem_rhombCell n {k.castSucc, Fin.last n}, by simp⟩)
      rw [inner_single_sub_single, inner_single_sub_single] at h1
      have hxi_diff : xiVec n k.castSucc k.castSucc - xiVec n k.castSucc (Fin.last n) = 1 := by
        simp [xiVec_apply, hne.symm]
      exact ⟨hxV, le_antisymm
        (((mem_rhombCell_singleton_iff (Fin.last n)).mp hxR).2 k.castSucc).2 (by linarith)⟩
  have hdimF : Convex.affineDim (xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}) =
      n - 1 := by
    rw [affineDim_vadd, affineDim_rhombCell n (Finset.insert_nonempty _ _),
      Finset.card_pair hne]; omega
  have hdimR : Convex.affineDim (rhombCell n {Fin.last n}) = n := by
    rw [affineDim_rhombCell n (Finset.singleton_nonempty _), Finset.card_singleton]; omega
  have hkpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  rw [Convex.isFacet_iff_finrank_vectorSpan, ← Convex.affineDim_def, ← Convex.affineDim_def,
    hdimF, hdimR]
  exact ⟨hsupp ▸ Convex.isFace_supportFaceSet _ _,
    ⟨xiVec n k.castSucc, ⟨0, zero_mem_rhombCell n _, by simp⟩⟩, by omega⟩

/-- **Part (ii) of `lem:rhomb.vert` (`p.tex:1313-1315`)**: the facets of
`rhombCell n {Fin.last n}` adjacent to `-xiVec n (Fin.last n)` are precisely
`xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}` for `k : Fin n`. -/
theorem isFacet_rhombCell_last_mem_neg_xiVec_last_iff (n : ℕ)
    {F : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    (Convex.IsFacet (rhombCell n {Fin.last n}) F ∧ -xiVec n (Fin.last n) ∈ F) ↔
      ∃ k : Fin n, F = xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n} := by
  classical
  constructor
  · rintro ⟨hF, hmem⟩
    have hdim := hF.finrank_vectorSpan
    rw [← Convex.affineDim_def, ← Convex.affineDim_def,
      affineDim_rhombCell n (Finset.singleton_nonempty _), Finset.card_singleton] at hdim
    have hn1 : 1 ≤ n := by omega
    have hF' : Convex.IsKFace ((0 : EuclideanSpace ℝ (Fin (n + 1))) +ᵥ
        rhombCell n {Fin.last n}) (n - 1) F := by
      rw [zero_vadd, Convex.isKFace_iff]; exact ⟨hF.isFace, hF.nonempty, by omega⟩
    obtain ⟨y₀, i₀, hi₀, rfl⟩ := exists_translate_rhombCell_of_isKFace_vadd
      (Finset.singleton_nonempty (Fin.last n)) (by rw [Finset.card_singleton]; omega) hF'
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.notMem_singleton.mp hi₀)
    refine ⟨k, ?_⟩
    have hF_sub : y₀ +ᵥ rhombCell n {k.castSucc, Fin.last n} ⊆ rhombCell n {Fin.last n} :=
      hF.isFace.subset
    have hy0_mem : y₀ ∈ rhombCell n {Fin.last n} :=
      hF_sub ⟨0, zero_mem_rhombCell n {k.castSucc, Fin.last n}, by simp⟩
    have hy0 := (mem_rhombCell_singleton_iff (Fin.last n)).mp hy0_mem
    have hy0_other : ∀ r : Fin n, r ≠ k → y₀ r.castSucc = y₀ (Fin.last n) := fun r hrk ↦ by
      have hr_not : r.castSucc ∉ ({k.castSucc, Fin.last n} : Finset (Fin (n + 1))) := by
        simp [Fin.castSucc_inj, hrk, (Fin.castSucc_lt_last r).ne]
      have hr_mem : y₀ + xiVec n r.castSucc ∈ rhombCell n {Fin.last n} :=
        hF_sub ⟨xiVec n r.castSucc, xiVec_mem_rhombCell hr_not, by rfl⟩
      have hmemr := ((mem_rhombCell_singleton_iff (Fin.last n)).mp hr_mem).2 r.castSucc
      simp only [PiLp.add_apply, xiVec_apply, ↓reduceIte,
        (Fin.castSucc_lt_last r).ne'] at hmemr
      linarith [(hy0.2 r.castSucc).1]
    obtain ⟨w, hw, hwy⟩ := Set.mem_vadd_set.mp hmem
    have hdiff_w := rhombCell_coord_eq_of_mem (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hw
    have hkeq := congrArg
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z k.castSucc - z (Fin.last n)) hwy
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, xiVec_apply,
      (Fin.castSucc_lt_last k).ne, ↓reduceIte] at hkeq
    have hyk : y₀ k.castSucc = y₀ (Fin.last n) + 1 := by linarith
    have hsum := (EuclideanSpace.mem_zeroSumHyperplane_iff y₀).mp hy0.1
    rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at hsum
    have hrest : ∑ r ∈ Finset.univ.erase k, y₀ r.castSucc =
        ((n - 1 : ℕ) : ℝ) * y₀ (Fin.last n) := by
      rw [Finset.sum_congr rfl fun r hr ↦ hy0_other r (Finset.mem_erase.mp hr).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, hyk, Nat.cast_sub hn1, Nat.cast_one] at hsum
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hyl : y₀ (Fin.last n) = -((n : ℝ) + 1)⁻¹ := by field_simp [hpos]; linarith
    have hy_eq : y₀ = xiVec n k.castSucc := by
      ext i; induction i using Fin.lastCases with
      | last => simp [xiVec_apply, (Fin.castSucc_lt_last k).ne', hyl]
      | cast r =>
        by_cases hrk : r = k
        · subst hrk; simp [xiVec_apply, hyk, hyl]; ring
        · simp [xiVec_apply, Fin.castSucc_inj, hrk, hy0_other r hrk, hyl]
    rw [hy_eq]
  · rintro ⟨k, rfl⟩
    exact ⟨isFacet_rhombCell_last_castSucc_last k, neg_xiVec_last_mem_facet_castSucc_last k⟩

/-- Pairwise disjointness of intrinsic interiors of the `n` hyper-rhombic facets around
`-xiVec n (Fin.last n)` (`lem:rhomb.vert`). -/
theorem disjoint_intrinsicInterior_facet_castSucc_last {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    Disjoint
      (intrinsicInterior ℝ (xiVec n k₁.castSucc +ᵥ rhombCell n {k₁.castSucc, Fin.last n}))
      (intrinsicInterior ℝ (xiVec n k₂.castSucc +ᵥ rhombCell n {k₂.castSucc, Fin.last n})) :=
  Convex.disjoint_intrinsicInterior_of_isFace_ne
    (isFacet_xiVec_vadd_rhombCell_pair (Fin.castSucc_lt_last k₁).ne).isFace
    (isFacet_xiVec_vadd_rhombCell_pair (Fin.castSucc_lt_last k₂).ne).isFace
    (fun heq ↦ hne (injective_facet_castSucc_last n heq))

/-- Pairwise disjointness of intrinsic interiors for the `groupG3 n` orbit of
`xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}`. -/
theorem disjoint_intrinsicInterior_groupG3_zero_last_facet {n : ℕ} (hn : 1 ≤ n)
    {M₁ M₂ : groupG3 n} (hne : M₁ ≠ M₂) :
    Disjoint
      (intrinsicInterior ℝ
        (matrixLinearMap ((M₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n})))
      (intrinsicInterior ℝ
        (matrixLinearMap ((M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ''
          (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}))) := by
  have hface (M : groupG3 n) : Convex.IsFace (voronoiCellAn n 0)
      (matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ''
          (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n})) := by
    have hmem : matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}) ∈
        Set.range (fun k : Fin n ↦ xiVec n k.castSucc +ᵥ rhombCell n {k.castSucc, Fin.last n}) :=
      (groupG3_image_zero_last_facet_eq hn).symm ▸ ⟨M, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    rw [← hk]; exact (isFacet_xiVec_vadd_rhombCell_pair (Fin.castSucc_lt_last k).ne).isFace
  exact Convex.disjoint_intrinsicInterior_of_isFace_ne (hface M₁) (hface M₂)
    (fun heq ↦ hne (injective_groupG3_image_zero_last_facet hn heq))

end VertexNeighborhood

/-! ### 5. Boundary facets and group factorization (`p.tex:1368-1470`) -/

section BoundaryFacetsAndGroupFactorization

/-- Explicit permutation mapping `(0, Fin.last n)` to `(i, j)` for `i ≠ j` (`p.tex:1388-1396`,
using the corrected `(i - j) mod (n + 1) - 1` shift). -/
def facetShiftPerm (n : ℕ) (i j : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  circularShiftPerm (n + 1) ((j : ℕ) + 1) *
    embedUpperPerm (circularShiftPerm n ((((i : ℕ) + n + 1 - (j : ℕ)) % (n + 1) : ℤ) - 1))

/-- Definitional unfolding of `facetShiftPerm`. -/
theorem facetShiftPerm_def (n : ℕ) (i j : Fin (n + 1)) :
    facetShiftPerm n i j =
      circularShiftPerm (n + 1) ((j : ℕ) + 1) *
        embedUpperPerm
          (circularShiftPerm n ((((i : ℕ) + n + 1 - (j : ℕ)) % (n + 1) : ℤ) - 1)) := by rfl

/-- `facetShiftPerm n i j` sends `Fin.last n` to `j`. -/
@[simp]
theorem facetShiftPerm_last (n : ℕ) (i j : Fin (n + 1)) :
    facetShiftPerm n i j (Fin.last n) = j := by
  rw [facetShiftPerm_def, Equiv.Perm.mul_apply, embedUpperPerm_last,
    circularShiftPerm_apply_fin, add_comm ((j : ℕ) : ℤ) 1, add_zsmul, one_zsmul, ← add_assoc,
    Fin.last_add_one, zero_add, natCast_zsmul]
  exact Fin.ext (by rw [nsmul_one_val, Nat.mod_eq_of_lt j.isLt])

/-- For `i ≠ j`, `facetShiftPerm n i j` sends `0` to `i`. -/
@[simp]
theorem facetShiftPerm_zero {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    facetShiftPerm n i j 0 = i := by
  rcases n with _ | m
  · exact absurd (Fin.ext (by omega) : i = j) hne
  let d : Fin (m + 2) := i - j
  have hd_pos : 0 < (d : ℕ) := Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hd_eq : (d : ℕ) = ((i : ℕ) + (m + 1) + 1 - (j : ℕ)) % (m + 2) := by
    rw [Fin.val_sub]; exact congrArg (· % (m + 2)) (by have := j.isLt; omega)
  have hexp : (((((i : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1 - (j : ℕ)) %
      (((m + 1 : ℕ) : ℤ) + 1) : ℤ) - 1) = (((d : ℕ) - 1 : ℕ) : ℤ) := by
    have hle : (j : ℕ) ≤ (i : ℕ) + (m + 1) + 1 := by have := j.isLt; omega
    have hsub : (((i : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1 - (j : ℕ)) =
        (((i : ℕ) + (m + 1) + 1 - (j : ℕ) : ℕ) : ℤ) := by omega
    rw [hsub, show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega,
      ← Int.natCast_emod, ← hd_eq, Nat.cast_sub hd_pos, Nat.cast_one]
  rw [facetShiftPerm_def, Equiv.Perm.mul_apply,
    show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, embedUpperPerm_castSucc, hexp]
  have hinner : (circularShiftPerm (m + 1) (((d : ℕ) - 1 : ℕ) : ℤ) 0).castSucc =
      ⟨(d : ℕ) - 1, by omega⟩ := Fin.ext (by
    rw [Fin.val_castSucc, circularShiftPerm_apply_fin, zero_add, natCast_zsmul, nsmul_one_val,
      Nat.mod_eq_of_lt (by omega)])
  rw [hinner, circularShiftPerm_apply_fin, add_comm ((j : ℕ) : ℤ) 1, add_zsmul, one_zsmul,
    ← add_assoc, show (⟨(d : ℕ) - 1, by omega⟩ : Fin (m + 2)) + 1 = d from Fin.ext (by
      rw [Fin.val_add, show ((1 : Fin (m + 2)) : ℕ) = 1 % (m + 2) from Fin.val_ofNat _ 1,
        Nat.add_mod_mod, Fin.val_mk, Nat.mod_eq_of_lt (by omega)]; omega),
    show ((j : ℕ) : ℤ) • (1 : Fin (m + 2)) = j from Fin.ext (by
      rw [natCast_zsmul, nsmul_one_val, Nat.mod_eq_of_lt j.isLt])]
  exact sub_add_cancel i j

/-- **Property (1) of boundary facets (`p.tex:1384-1396`)**: `facetShiftPerm n i j` maps
`xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}` onto `xiVec n i +ᵥ rhombCell n {i, j}` for `i ≠ j`. -/
theorem facetShiftPerm_image_zero_last_facet {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    matrixLinearMap (permMatrix (n + 1) (facetShiftPerm n i j)) ''
        (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}) =
      xiVec n i +ᵥ rhombCell n {i, j} := by
  rw [matrixLinearMap_permMatrix_eq, permToLinearIsometry_image_vadd,
    permToLinearIsometry_xiVec, permToLinearIsometry_image_rhombCell,
    Finset.image_insert, Finset.image_singleton, facetShiftPerm_zero hne, facetShiftPerm_last]

/-- **Property (2) of boundary facets (`p.tex:1398-1400`)**: every point in
`xiVec n i +ᵥ rhombCell n {i, j}` (`i ≠ j`) lies on the Voronoi bisecting hyperplane of the
nearest neighbor root `e_i - e_j ∈ anLattice n`. -/
theorem inner_root_eq_one_of_mem_facet {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ xiVec n i +ᵥ rhombCell n {i, j}) :
    ⟪x, EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)⟫ = 1 := by
  rw [facet_eq_inter_bisector hne, Set.mem_ofPred_eq] at hx
  rw [inner_single_sub_single]; exact hx.2

/-- **Property (3) — coset decomposition (`p.tex:1401-1403`)**: for `i ≠ j`,
`xiVec n i +ᵥ rhombCell n {i, j}` is the union of the `(n - 1)!` images of `fundRoof n` under
the left coset `permGLHom (n + 1) (facetShiftPerm n i j) * groupG2 n`. -/
theorem xiVec_vadd_rhombCell_pair_eq_iUnion_coset_groupG2 {n : ℕ} {i j : Fin (n + 1)}
    (hne : i ≠ j) :
    xiVec n i +ᵥ rhombCell n {i, j} =
      ⋃ M : groupG2 n,
        matrixLinearMap (((permGLHom (n + 1) (facetShiftPerm n i j) * M :
          Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ''
          fundRoof n := by
  rw [← facetShiftPerm_image_zero_last_facet hne,
    xiVec_zero_vadd_rhombCell_zero_last_eq_iUnion_groupG2 (one_le_of_fin_ne hne),
    Set.image_iUnion]
  exact Set.iUnion_congr fun M ↦ by rw [gl_mul_image, permGLHom_coe]

/-- **Property (3) — conjugate decomposition (`p.tex:1401-1403`)**: for `i ≠ j`,
`xiVec n i +ᵥ rhombCell n {i, j}` is the union of the `(n - 1)!` images of the base roof
`g '' fundRoof n` under the conjugates `g * M * g⁻¹` (`M : groupG2 n`). -/
theorem xiVec_vadd_rhombCell_pair_eq_iUnion_conjugate_groupG2 {n : ℕ} {i j : Fin (n + 1)}
    (hne : i ≠ j) :
    xiVec n i +ᵥ rhombCell n {i, j} =
      ⋃ M : groupG2 n,
        matrixLinearMap (((permGLHom (n + 1) (facetShiftPerm n i j) * M *
          (permGLHom (n + 1) (facetShiftPerm n i j))⁻¹ :
          Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ''
          (matrixLinearMap (permMatrix (n + 1) (facetShiftPerm n i j)) '' fundRoof n) := by
  rw [xiVec_vadd_rhombCell_pair_eq_iUnion_coset_groupG2 hne]
  refine Set.iUnion_congr fun M ↦ ?_
  rw [← permGLHom_coe (n + 1) (facetShiftPerm n i j), ← gl_mul_image,
    show (permGLHom (n + 1) (facetShiftPerm n i j) * M *
        (permGLHom (n + 1) (facetShiftPerm n i j))⁻¹) *
        permGLHom (n + 1) (facetShiftPerm n i j) =
      permGLHom (n + 1) (facetShiftPerm n i j) * M by group]

/-- **Shared edge of the `(n - 1)!` roof pieces (`p.tex:1401-1403, 1455-1467`)**: their
intersection is `segment ℝ (xiVec n i) (-xiVec n j)`. -/
theorem iInter_coset_groupG2_image_fundRoof_eq_segment {n : ℕ} {i j : Fin (n + 1)} (hne : i ≠ j) :
    (⋂ M : groupG2 n,
      matrixLinearMap (((permGLHom (n + 1) (facetShiftPerm n i j) * M :
        Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ''
        fundRoof n) =
      segment ℝ (xiVec n i) (-xiVec n j) := by
  let e := permToLinearIsometry (facetShiftPerm n i j)
  have himg (M : groupG2 n) :
      matrixLinearMap (((permGLHom (n + 1) (facetShiftPerm n i j) * M :
        Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ''
        fundRoof n =
      e '' (matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundRoof n) := by
    rw [gl_mul_image, permGLHom_coe, matrixLinearMap_permMatrix_eq]
  simp_rw [himg]; rw [← Set.image_iInter e.bijective,
    iInter_groupG2_image_fundRoof_eq_segment (one_le_of_fin_ne hne)]
  ext y; simp only [Set.mem_image, segment_eq_image']
  exact ⟨(by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by simp [e, facetShiftPerm_zero hne]⟩),
    (by rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, by simp [e, facetShiftPerm_zero hne]⟩)⟩

/-- Distinct pairs `(i, j)` with `i ≠ j` yield distinct facets
`xiVec n i +ᵥ rhombCell n {i, j}`. -/
theorem injective_xiVec_vadd_rhombCell_pair (n : ℕ) :
    Function.Injective fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ↦
      xiVec n p.1.1 +ᵥ rhombCell n {p.1.1, p.1.2} := by
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq; dsimp only at *
  have hi : xiVec n i₁ ∈ xiVec n i₂ +ᵥ rhombCell n {i₂, j₂} :=
    heq ▸ ⟨0, zero_mem_rhombCell n {i₁, j₁}, by simp⟩
  have hj : -xiVec n j₁ ∈ xiVec n i₂ +ᵥ rhombCell n {i₂, j₂} := by
    rw [← heq, facet_eq_inter_bisector h₁, Set.mem_ofPred_eq]
    refine ⟨?_, by simp [xiVec_apply, h₁]⟩
    have hsum : -xiVec n j₁ = ∑ k ∈ Finset.univ \ {j₁}, xiVec n k := by
      have h0 := sum_xiVec_eq_zero n
      rw [← Finset.add_sum_erase Finset.univ (xiVec n) (Finset.mem_univ j₁),
        ← Finset.sdiff_singleton_eq_erase] at h0
      exact (eq_neg_of_add_eq_zero_right h0).symm
    rw [hsum, voronoiCellAn_zero_eq_zonotope]
    exact Convex.zonotope_mono Finset.sdiff_subset (Convex.sum_mem_zonotope _ (xiVec n))
  rw [facet_eq_inter_bisector h₂, Set.mem_ofPred_eq] at hi hj
  exact Subtype.ext (Prod.ext (xiVec_sub_eq_one_left hi.2).symm
    (neg_xiVec_sub_eq_one_right hj.2).symm)

/-- Distinct facets of `voronoiCellAn n 0` have pairwise disjoint intrinsic interiors. -/
theorem disjoint_intrinsicInterior_facet_pair {n : ℕ} {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint
      (intrinsicInterior ℝ (xiVec n i₁ +ᵥ rhombCell n {i₁, j₁}))
      (intrinsicInterior ℝ (xiVec n i₂ +ᵥ rhombCell n {i₂, j₂})) :=
  Convex.disjoint_intrinsicInterior_of_isFace_ne
    (isFacet_xiVec_vadd_rhombCell_pair h₁).isFace (isFacet_xiVec_vadd_rhombCell_pair h₂).isFace
    fun heq ↦ hne (congrArg Subtype.val
      (injective_xiVec_vadd_rhombCell_pair n (a₁ := ⟨(i₁, j₁), h₁⟩) (a₂ := ⟨(i₂, j₂), h₂⟩) heq))

/-- **Exact count of facets of $V(0)$ (`p.tex:1374-1380`)**: `voronoiCellAn n 0` has
`n * (n + 1)` facets. -/
theorem ncard_facets_voronoiCellAn_zero (n : ℕ) :
    {F : Set (EuclideanSpace ℝ (Fin (n + 1))) | Convex.IsFacet (voronoiCellAn n 0) F}.ncard =
      n * (n + 1) := by
  classical
  let Pfin := (Finset.univ : Finset (Fin (n + 1))).offDiag
  let Ffin := Pfin.image fun p ↦ xiVec n p.1 +ᵥ rhombCell n {p.1, p.2}
  have hset : {F : Set (EuclideanSpace ℝ (Fin (n + 1))) | Convex.IsFacet (voronoiCellAn n 0) F} =
      (Ffin : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    ext F; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Pfin,
      Finset.mem_offDiag, Finset.mem_univ, true_and, Ffin]
    exact ⟨fun hF ↦ let ⟨i, j, hij, h⟩ :=
        exists_xiVec_vadd_rhombCell_pair_of_isFacet_voronoiCellAn_zero hF; ⟨(i, j), hij, h.symm⟩,
      fun ⟨⟨_, _⟩, hij, h⟩ ↦ h ▸ isFacet_xiVec_vadd_rhombCell_pair hij⟩
  have hinj : Set.InjOn (fun p : Fin (n + 1) × Fin (n + 1) ↦
      xiVec n p.1 +ᵥ rhombCell n {p.1, p.2}) (Pfin : Set (Fin (n + 1) × Fin (n + 1))) :=
    fun p₁ hp₁ p₂ hp₂ heq ↦ congrArg Subtype.val (injective_xiVec_vadd_rhombCell_pair n
      (a₁ := ⟨p₁, (Finset.mem_offDiag.mp hp₁).2.2⟩)
      (a₂ := ⟨p₂, (Finset.mem_offDiag.mp hp₂).2.2⟩) heq)
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  change Pfin.card = n * (n + 1)
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.add_mul, one_mul,
    Nat.add_sub_cancel]

/-- **Boundary of $V(0)$ (`p.tex:1374-1380, 1425-1427`)**: inside
`EuclideanSpace.zeroSumHyperplane (n + 1)`, the frontier of `voronoiCellAn n 0` equals the union
of the `n * (n + 1)` hyper-rhombic facets `xiVec n i +ᵥ rhombCell n {i, j}` (`i ≠ j`). -/
theorem frontier_subspacePreimage_voronoiCellAn_zero (n : ℕ) :
    frontier (subspacePreimage n (voronoiCellAn n 0)) =
      ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≠ j),
        subspacePreimage n (xiVec n i +ᵥ rhombCell n {i, j}) := by
  have hcl : IsClosed (subspacePreimage n (voronoiCellAn n 0)) :=
    subspacePreimage_def n (voronoiCellAn n 0) ▸
      (isCompact_voronoiCellAn_zero n).isClosed.preimage continuous_subtype_val
  let U : Set (EuclideanSpace.zeroSumHyperplane (n + 1)) :=
    {y | ∀ i j : Fin (n + 1), (y : EuclideanSpace ℝ (Fin (n + 1))) i -
      (y : EuclideanSpace ℝ (Fin (n + 1))) j < 1}
  have hint : interior (subspacePreimage n (voronoiCellAn n 0)) = U := by
    ext y; constructor
    · intro hy i j
      have hy_mem := voronoiCellAn_zero_iff_sub_le_one.mp
        (mem_subspacePreimage_iff.mp (interior_subset hy))
      refine lt_of_le_of_ne (hy_mem.2 i j) fun heq ↦ ?_
      have hij : i ≠ j := fun h ↦ by subst h; norm_num at heq
      obtain ⟨V, hVsub, hVopen, hyV⟩ := mem_interior.mp hy
      obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hVopen y hyV
      let d : EuclideanSpace ℝ (Fin (n + 1)) :=
        EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
      have hd_mem : d ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
        rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
        simp [d, PiLp.sub_apply, PiLp.single_apply, Finset.sum_sub_distrib]
      have hd_norm : ‖d‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [PiLp.norm_single, PiLp.norm_single]; norm_num)
      let z : EuclideanSpace.zeroSumHyperplane (n + 1) := y + (r / 4) • ⟨d, hd_mem⟩
      have hz_ball : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; change ‖(r / 4) • d‖ < r
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
      have hz_bnd := (voronoiCellAn_zero_iff_sub_le_one.mp
        (mem_subspacePreimage_iff.mp (hVsub (hrball hz_ball)))).2 i j
      have hzd : z.1 i - z.1 j = (y.1 i - y.1 j) + r / 2 := by
        change (y.1 i + (r / 4) * d i) - (y.1 j + (r / 4) * d j) = _
        simp [d, hij, hij.symm]; ring
      linarith
    · intro hy
      have hUopen : IsOpen U := (show U = ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
          {z : EuclideanSpace.zeroSumHyperplane (n + 1) |
            (z : EuclideanSpace ℝ (Fin (n + 1))) i -
              (z : EuclideanSpace ℝ (Fin (n + 1))) j < 1} by ext z; simp [U]) ▸
        isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_lt
          (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub
            ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)) continuous_const
      exact mem_interior.mpr ⟨U, fun z hz ↦ mem_subspacePreimage_iff.mpr
        (voronoiCellAn_zero_iff_sub_le_one.mpr ⟨z.2, fun i j ↦ (hz i j).le⟩), hUopen, hy⟩
  rw [frontier, hcl.closure_eq, hint]; ext y
  simp only [Set.mem_sdiff, mem_subspacePreimage_iff, Set.mem_ofPred_eq, U, not_forall, not_lt,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hyV, i, j, hij⟩
    have heq := le_antisymm ((voronoiCellAn_zero_iff_sub_le_one.mp hyV).2 i j) hij
    have hne : i ≠ j := fun h ↦ by subst h; norm_num at heq
    exact ⟨i, j, hne, (facet_eq_inter_bisector hne).symm ▸ ⟨hyV, heq⟩⟩
  · rintro ⟨i, j, hne, hyF⟩
    rw [facet_eq_inter_bisector hne, Set.mem_ofPred_eq] at hyF; exact ⟨hyF.1, i, j, hyF.2.ge⟩

private lemma exists_embedUpperPerm_of_last_eq {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))}
    (hlast : τ (Fin.last n) = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), embedUpperPerm σ = τ := by
  have hmem (k : Fin n) : (τ k.castSucc : ℕ) < n :=
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (τ k.castSucc).isLt) fun heq ↦
      (Fin.castSucc_lt_last k).ne (τ.injective ((Fin.ext (by simp [heq])).trans hlast.symm))
  refine ⟨Equiv.ofBijective (fun k ↦ ⟨(τ k.castSucc : ℕ), hmem k⟩)
      (Finite.injective_iff_bijective.mp fun a b h ↦ Fin.castSucc_injective n
        (τ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))), Equiv.ext fun i ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => rw [embedUpperPerm_last, hlast]
  | cast k => rw [embedUpperPerm_castSucc]; exact Fin.ext rfl

private lemma exists_embedMiddlePerm_of_zero_last_eq {m : ℕ} {τ : Equiv.Perm (Fin (m + 2))}
    (h0 : τ 0 = 0) (hlast : τ (Fin.last (m + 1)) = Fin.last (m + 1)) :
    ∃ σ : Equiv.Perm (Fin m), embedMiddlePerm (n := m + 1) σ = τ := by
  have hpos (r : Fin m) : 0 < (τ r.castSucc.succ : ℕ) :=
    Nat.pos_of_ne_zero fun heq ↦ Fin.succ_ne_zero _ (τ.injective ((Fin.ext heq).trans h0.symm))
  have hlt (r : Fin m) : (τ r.castSucc.succ : ℕ) - 1 < m := by
    have hle := Nat.lt_succ_iff.mp (τ r.castSucc.succ).isLt
    have hne : (τ r.castSucc.succ : ℕ) ≠ m + 1 := fun heq ↦ by
      have hv := congrArg Fin.val (τ.injective ((Fin.ext (by simpa using heq)).trans hlast.symm))
      have := r.isLt; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv; omega
    have := hpos r; have := r.isLt; omega
  let f : Fin m → Fin m := fun r ↦ ⟨(τ r.castSucc.succ : ℕ) - 1, hlt r⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have ha := hpos a; have hb := hpos b; have hv := congrArg (Fin.val : Fin m → ℕ) h
    exact Fin.castSucc_injective _ (Fin.succ_injective _
      (τ.injective (Fin.ext (by dsimp [f] at hv; omega))))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Equiv.ext fun i ↦ ?_⟩
  induction i using Fin.cases with
  | zero => rw [embedMiddlePerm_zero, h0]
  | succ q =>
    induction q using Fin.lastCases with
    | last =>
      have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hl, embedMiddlePerm_last, hlast]
    | cast r =>
      rw [embedMiddlePerm_castSucc_succ]
      exact Fin.ext (by have := hpos r; simp [f]; omega)

/-- `groupG2 n ≤ groupG1 n`. -/
theorem groupG2_le_groupG1 (n : ℕ) : groupG2 n ≤ groupG1 n := by
  intro M hM; obtain ⟨σ, rfl⟩ := mem_groupG2_iff.mp hM
  obtain ⟨τ, hτ⟩ := exists_embedUpperPerm_of_last_eq (embedMiddlePerm_last σ)
  exact mem_groupG1_iff.mpr ⟨τ, congrArg (permGLHom (n + 1)) hτ⟩

/-- `groupG3 n ≤ groupG1 n`. -/
theorem groupG3_le_groupG1 (n : ℕ) : groupG3 n ≤ groupG1 n := fun _ hM ↦
  let ⟨j, hj⟩ := mem_groupG3_iff.mp hM; mem_groupG1_iff.mpr ⟨circularShiftPerm n j, hj⟩

/-- `circularShiftGroup (n + 1) ⊓ groupG1 n = ⊥` (`p.tex:1093`). -/
theorem circularShiftGroup_inf_groupG1_eq_bot (n : ℕ) :
    circularShiftGroup (n + 1) ⊓ groupG1 n = ⊥ := by
  rw [eq_bot_iff]; intro M ⟨hC, hG1⟩; rw [Subgroup.mem_bot]
  obtain ⟨j, hj⟩ := mem_circularShiftGroup_iff.mp hC; obtain ⟨σ, hσ⟩ := mem_groupG1_iff.mp hG1
  have hlast := congrArg (fun p : Equiv.Perm (Fin (n + 1)) ↦ p (Fin.last n))
    (permGLHom_injective (n + 1) (hj.trans hσ.symm))
  rw [embedUpperPerm_last, circularShiftPerm_apply_fin] at hlast
  have hz : j • (1 : Fin (n + 1)) = (0 : ℤ) • (1 : Fin (n + 1)) := by
    have := congrArg (fun x ↦ -Fin.last n + x) hlast; simpa [neg_add_cancel_left] using this
  rw [← hj, circularShiftPerm_eq_of_zsmul_eq hz, circularShiftPerm_zero_shift, map_one]

/-- `circularShiftGroup (n + 1) ⊓ groupG2 n ⊓ groupG3 n = ⊥` (`p.tex:1414`). -/
theorem circularShiftGroup_inf_groupG2_inf_groupG3_eq_bot (n : ℕ) :
    circularShiftGroup (n + 1) ⊓ groupG2 n ⊓ groupG3 n = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨⟨hC, hG2⟩, _⟩ ↦
    (circularShiftGroup_inf_groupG1_eq_bot n).le ⟨hC, groupG2_le_groupG1 n hG2⟩

/-- Stronger subgroup disjointness: `circularShiftGroup (n + 1) ⊓ (groupG2 n ⊔ groupG3 n) = ⊥`. -/
theorem circularShiftGroup_inf_sup_groupG2_groupG3_eq_bot (n : ℕ) :
    circularShiftGroup (n + 1) ⊓ (groupG2 n ⊔ groupG3 n) = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hC, h23⟩ ↦ (circularShiftGroup_inf_groupG1_eq_bot n).le
    ⟨hC, sup_le (groupG2_le_groupG1 n) (groupG3_le_groupG1 n) h23⟩

/-- **Unique group factorization bijection (`p.tex:1419-1424`)**:
`circularShiftGroup (n + 1) × groupG3 n × groupG2 n ≃ symmMatrixGroup (n + 1)` via
`(c, g₃, g₂) ↦ c * (g₃ * g₂)`. -/
noncomputable def symmMatrixGroupEquivFactorization (n : ℕ) :
    circularShiftGroup (n + 1) × groupG3 n × groupG2 n ≃ symmMatrixGroup (n + 1) := by
  let f : circularShiftGroup (n + 1) × groupG3 n × groupG2 n → symmMatrixGroup (n + 1) :=
    fun p ↦ ⟨p.1.1 * (p.2.1.1 * p.2.2.1), by
      obtain ⟨_, hj1⟩ := mem_circularShiftGroup_iff.mp p.1.2
      obtain ⟨_, hj3⟩ := mem_groupG3_iff.mp p.2.1.2; obtain ⟨_, hσ2⟩ := mem_groupG2_iff.mp p.2.2.2
      exact (symmMatrixGroup (n + 1)).mul_mem (mem_symmMatrixGroup_iff.mpr ⟨_, hj1⟩)
        ((symmMatrixGroup (n + 1)).mul_mem (mem_symmMatrixGroup_iff.mpr ⟨_, hj3⟩)
          (mem_symmMatrixGroup_iff.mpr ⟨_, hσ2⟩))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨c₁, g₃₁, g₂₁⟩ ⟨c₂, g₃₂, g₂₂⟩ heq
    have hmul : c₁.1 * (g₃₁.1 * g₂₁.1) = c₂.1 * (g₃₂.1 * g₂₂.1) := congrArg Subtype.val heq
    have hG1 (g₃ : groupG3 n) (g₂ : groupG2 n) : g₃.1 * g₂.1 ∈ groupG1 n :=
      (groupG1 n).mul_mem (groupG3_le_groupG1 n g₃.2) (groupG2_le_groupG1 n g₂.2)
    have hC_eq : c₂.1⁻¹ * c₁.1 = (g₃₂.1 * g₂₂.1) * (g₃₁.1 * g₂₁.1)⁻¹ :=
      eq_mul_inv_of_mul_eq (by rw [mul_assoc, hmul, inv_mul_cancel_left])
    have hC_one : c₂.1⁻¹ * c₁.1 = 1 := (circularShiftGroup_inf_groupG1_eq_bot n).le
      ⟨(circularShiftGroup (n + 1)).mul_mem ((circularShiftGroup (n + 1)).inv_mem c₂.2) c₁.2, by
        rw [hC_eq]; exact (groupG1 n).mul_mem (hG1 g₃₂ g₂₂) ((groupG1 n).inv_mem (hG1 g₃₁ g₂₁))⟩
    have hc_eq : c₁ = c₂ := Subtype.ext (inv_mul_eq_one.mp hC_one).symm; subst hc_eq
    have h32 : g₃₁.1 * g₂₁.1 = g₃₂.1 * g₂₂.1 := mul_left_cancel hmul
    have h3_eq : g₃₂.1⁻¹ * g₃₁.1 = g₂₂.1 * g₂₁.1⁻¹ :=
      eq_mul_inv_of_mul_eq (by rw [mul_assoc, h32, inv_mul_cancel_left])
    have h3_one : g₃₂.1⁻¹ * g₃₁.1 = 1 := (groupG2_inf_groupG3_eq_bot n).le
      ⟨by rw [h3_eq]; exact (groupG2 n).mul_mem g₂₂.2 ((groupG2 n).inv_mem g₂₁.2),
        (groupG3 n).mul_mem ((groupG3 n).inv_mem g₃₂.2) g₃₁.2⟩
    have hg3_eq : g₃₁ = g₃₂ := Subtype.ext (inv_mul_eq_one.mp h3_one).symm; subst hg3_eq
    have hg2_eq : g₂₁ = g₂₂ := Subtype.ext (mul_left_cancel h32); subst hg2_eq; rfl
  · rintro ⟨M, hM⟩; obtain ⟨σ, rfl⟩ := mem_symmMatrixGroup_iff.mp hM
    rcases n with _ | m
    · have hσ1 : σ = 1 := Equiv.ext fun x ↦ Fin.ext (by omega); subst hσ1
      exact ⟨(⟨1, OneMemClass.one_mem _⟩, ⟨1, OneMemClass.one_mem _⟩,
        ⟨1, OneMemClass.one_mem _⟩), Subtype.ext (by simp [f])⟩
    · let i := σ 0; let j := σ (Fin.last (m + 1))
      have hij : i ≠ j := fun h ↦ absurd (σ.injective h)
        (fun h0 ↦ by have hv := congrArg Fin.val h0; simp at hv)
      let g := facetShiftPerm (m + 1) i j; let τ := g⁻¹ * σ
      have hτ0 : τ 0 = 0 := by
        change g.symm (σ 0) = 0; rw [show σ 0 = i from rfl, ← facetShiftPerm_zero hij]
        exact g.symm_apply_apply 0
      have hτlast : τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
        change g.symm (σ (Fin.last (m + 1))) = Fin.last (m + 1)
        rw [show σ (Fin.last (m + 1)) = j from rfl, ← facetShiftPerm_last (m + 1) i j]
        exact g.symm_apply_apply (Fin.last (m + 1))
      obtain ⟨π, hπ⟩ := exists_embedMiddlePerm_of_zero_last_eq hτ0 hτlast
      let d : ℤ := ((((i : ℕ) + (m + 1) + 1 - (j : ℕ)) % (m + 1 + 1) : ℤ) - 1)
      refine ⟨(⟨permGLHom (m + 2) (circularShiftPerm (m + 2) ((j : ℕ) + 1)),
          mem_circularShiftGroup_iff.mpr ⟨(j : ℕ) + 1, rfl⟩⟩,
        ⟨permGLHom (m + 2) (embedUpperPerm (circularShiftPerm (m + 1) d)),
          mem_groupG3_iff.mpr ⟨d, rfl⟩⟩,
        ⟨permGLHom (m + 2) (embedMiddlePerm (n := m + 1) π),
          mem_groupG2_iff.mpr ⟨π, rfl⟩⟩), Subtype.ext ?_⟩
      dsimp only [f]; rw [← map_mul, ← map_mul]; refine congrArg (permGLHom (m + 2)) ?_
      rw [← mul_assoc]; change g * embedMiddlePerm (n := m + 1) π = σ; rw [hπ]; simp [τ]

@[simp]
theorem symmMatrixGroupEquivFactorization_apply (n : ℕ)
    (p : circularShiftGroup (n + 1) × groupG3 n × groupG2 n) :
    (symmMatrixGroupEquivFactorization n p : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) =
      p.1.1 * (p.2.1.1 * p.2.2.1) := by rfl

/-- **Group product factorization (`p.tex:1423`)**: `symmMatrixGroup (n + 1)` equals the
product `circularShiftGroup (n + 1) * (groupG3 n * groupG2 n)`. -/
theorem symmMatrixGroup_eq_mul_circularShiftGroup_groupG3_groupG2 (n : ℕ) :
    (symmMatrixGroup (n + 1) : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)) =
      (circularShiftGroup (n + 1) : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)) *
        ((groupG3 n : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ)) *
          (groupG2 n : Set (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ))) := by
  ext M; simp only [Set.mem_mul, SetLike.mem_coe]
  constructor
  · intro hM
    obtain ⟨⟨c, g₃, g₂⟩, hfac⟩ := (symmMatrixGroupEquivFactorization n).surjective ⟨M, hM⟩
    have hval := congrArg Subtype.val hfac; rw [symmMatrixGroupEquivFactorization_apply] at hval
    exact ⟨c.1, c.2, g₃.1 * g₂.1, ⟨g₃.1, g₃.2, g₂.1, g₂.2, rfl⟩, hval⟩
  · rintro ⟨c, hc, _, ⟨g₃, hg₃, g₂, hg₂, rfl⟩, rfl⟩
    simpa using (symmMatrixGroupEquivFactorization n (⟨c, hc⟩, ⟨g₃, hg₃⟩, ⟨g₂, hg₂⟩)).2

end BoundaryFacetsAndGroupFactorization

end Papers.arxiv_2304_10186
