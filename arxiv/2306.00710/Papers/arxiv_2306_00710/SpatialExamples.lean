module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio V. Difonzo, "Set-Valued Analysis of
Generalized Barycentric Coordinates and Their Geometric Properties", arXiv:2306.00710 (v1),
https://arxiv.org/abs/2306.00710. Original paper copyright (c) 2023 Fabio V. Difonzo, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2306_00710.PlanarExamples

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

/-!
# Three-Dimensional Polytope Examples: Pyramid and Rectangular Prism

Formalizes Example 3.7 (`\label{ex:pyrR3}`, lines 297–308) of Fabio V. Difonzo, *Set-Valued
Analysis of Generalized Barycentric Coordinates and Their Geometric Properties*
(`arXiv:2306.00710v1`): segment representation of $\Lambda(p)$ for the 3D square pyramid ($d = 3,
n = 5$) and kernel-span vs. $8$-vertex extreme-point structure of $\Lambda(p)$ for the 8-vertex 3D
rectangular prism ($d = 3, n = 8$).

## Main declarations

- `Papers.arxiv_2306_00710.pyramidInteriorPoint`,
  `Papers.arxiv_2306_00710.pyramidInteriorPoint_mem_interior_vertexPolytope`,
  `Papers.arxiv_2306_00710.gbcSet_pyramidMatrix_pyramidInteriorPoint`.
- `Papers.arxiv_2306_00710.prismMatrix`, `Papers.arxiv_2306_00710.vertexPolytope_prismMatrix`,
  `Papers.arxiv_2306_00710.injective_transpose_prismMatrix`,
  `Papers.arxiv_2306_00710.column_mem_extremePoints_prismMatrix`,
  `Papers.arxiv_2306_00710.finrank_ker_gbcMatrix_prismMatrix`,
  `Papers.arxiv_2306_00710.prismPaperZeroSet`, `Papers.arxiv_2306_00710.prismEightZeroSet`,
  `Papers.arxiv_2306_00710.card_prismPaperZeroSet`,
  `Papers.arxiv_2306_00710.card_prismEightZeroSet`,
  `Papers.arxiv_2306_00710.affineIndependent_prismPaperZeroSet`,
  `Papers.arxiv_2306_00710.affineIndependent_prismEightZeroSet`,
  `Papers.arxiv_2306_00710.prismTestPoint`,
  `Papers.arxiv_2306_00710.prismTestPoint_mem_interior_vertexPolytope`,
  `Papers.arxiv_2306_00710.simplicialCoords_prismPaperZeroSet_mem_extremePoints`,
  `Papers.arxiv_2306_00710.simplicialCoords_prismEightZeroSet_mem_extremePoints`,
  `Papers.arxiv_2306_00710.span_prismPaperZeroSet_diff_eq_ker`,
  `Papers.arxiv_2306_00710.finrank_vectorSpan_gbcSet_prismMatrix_prismTestPoint`,
  `Papers.arxiv_2306_00710.simplicialCoords_prism_1246_notMem_convexHull_paper`,
  `Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_ne_convexHull_paper`,
  `Papers.arxiv_2306_00710.extremePoints_gbcSet_prismMatrix_prismTestPoint`,
  `Papers.arxiv_2306_00710.ncard_extremePoints_gbcSet_prismMatrix_prismTestPoint`,
  `Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_eq_convexHull_eight`.

## Source correspondence

Source: `setValuedAnalysisBC_3.tex` (`arXiv:2306.00710v1`,
Section 3, lines 297–308).

- 3D square pyramid (lines 298–302): `Papers.arxiv_2306_00710.pyramidInteriorPoint`,
  `Papers.arxiv_2306_00710.pyramidInteriorPoint_mem_interior_vertexPolytope`,
  `Papers.arxiv_2306_00710.gbcSet_pyramidMatrix_pyramidInteriorPoint`.
- 8-vertex 3D rectangular prism (lines 303–308): `Papers.arxiv_2306_00710.prismMatrix`,
  `Papers.arxiv_2306_00710.prismPaperZeroSet`,
  `Papers.arxiv_2306_00710.prismEightZeroSet`, `Papers.arxiv_2306_00710.prismTestPoint`,
  `Papers.arxiv_2306_00710.span_prismPaperZeroSet_diff_eq_ker`,
  `Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_ne_convexHull_paper`,
  `Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_eq_convexHull_eight`.

## Formalization Notes

- **Example 3.7 (`\label{ex:pyrR3}`, lines 303–308, `arXiv:2306.00710v1`)**: On
  `Papers.arxiv_2306_00710.prismMatrix`
  at `Papers.arxiv_2306_00710.prismTestPoint`, the differences of $I = \{1235, 1236, 1237, 1238,
  1245\}$ span
  $\ker [V; \mathbf{1}^\top]$ (`Papers.arxiv_2306_00710.span_prismPaperZeroSet_diff_eq_ker`), but
  $\sigma_{1246}$
  lies outside their convex hull
  (`Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_ne_convexHull_paper`),
  and $\Lambda(p)$ has $8$ extreme points
  (`Papers.arxiv_2306_00710.gbcSet_prismMatrix_prismTestPoint_eq_convexHull_eight`).
-/

public section

open Function Matrix Set Finset
open scoped Affine BigOperators

namespace Papers.arxiv_2306_00710

open Convex

/-! ### 1. 3D square pyramid and 8-vertex 3D rectangular prism -/

section PyramidAndPrism

/-- Interior test point `(1/3, 1/4, 1/4)` of `vertexPolytope pyramidMatrix`. -/
noncomputable def pyramidInteriorPoint : Fin 3 → ℝ := ![1 / 3, 1 / 4, 1 / 4]
theorem pyramidInteriorPoint_def : pyramidInteriorPoint = ![1 / 3, 1 / 4, 1 / 4] := by rfl
@[simp, grind =] theorem pyramidInteriorPoint_apply (i : Fin 3) :
    pyramidInteriorPoint i = ![1 / 3, 1 / 4, 1 / 4] i := by rfl

/-- `pyramidInteriorPoint` belongs to `interior (vertexPolytope pyramidMatrix)`. -/
theorem pyramidInteriorPoint_mem_interior_vertexPolytope :
    pyramidInteriorPoint ∈ interior (vertexPolytope pyramidMatrix) := by
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
          continuous_const)))
  refine interior_maximal (fun q hq ↦ ?_) hU_open (by norm_num [U])
  rcases hq with ⟨hq0, hq1, hq2, hqsum⟩
  let w : Fin 5 → ℝ := ![1 - q 0 - q 1 - q 2, q 0, 0, q 1, q 2]
  exact (isFeasibleGbc_iff.mpr ⟨⟨funext fun i ↦ by fin_cases i <;> simp [w],
    by simp [Fin.sum_univ_five, w]; ring⟩, fun j ↦ by fin_cases j <;> simp [w] <;> linarith⟩ :
    IsFeasibleGbc pyramidMatrix q w).mem_vertexPolytope

/-- Segment representation of `gbcSet pyramidMatrix pyramidInteriorPoint`. -/
theorem gbcSet_pyramidMatrix_pyramidInteriorPoint :
    AffineIndependent ℝ
        (fun j : {j : Fin 5 // j ∉ ({2} : Finset (Fin 5))} ↦ pyramidMatrix.transpose j.1) ∧
      AffineIndependent ℝ
        (fun j : {j : Fin 5 // j ∉ ({3} : Finset (Fin 5))} ↦ pyramidMatrix.transpose j.1) ∧
      simplicialCoords pyramidMatrix {2} pyramidInteriorPoint ≠
        simplicialCoords pyramidMatrix {3} pyramidInteriorPoint ∧
      gbcSet pyramidMatrix pyramidInteriorPoint = convexHull ℝ
        {simplicialCoords pyramidMatrix {2} pyramidInteriorPoint,
          simplicialCoords pyramidMatrix {3} pyramidInteriorPoint} := by
  have haff : ∀ i : Fin 5, i = 2 ∨ i = 3 → AffineIndependent ℝ
      (fun j : {j : Fin 5 // j ∉ ({i} : Finset (Fin 5))} ↦ pyramidMatrix.transpose j.1) := by
    intro i hi; rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot,
      Submodule.eq_bot_iff]; intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff] at hz
    rcases hz with ⟨⟨hVz, hsum⟩, hzZ⟩
    have h0 := congr_fun hVz 0; have h1 := congr_fun hVz 1; have h2 := congr_fun hVz 2
    simp only [pyramidMatrix_mulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply] at h0 h1 h2; rw [Fin.sum_univ_five] at hsum
    have hzi := hzZ i (Finset.mem_singleton_self i)
    ext j; rcases hi with rfl | rfl <;> (fin_cases j <;> (simp at hzi ⊢; linarith))
  have haff2 := haff 2 (Or.inl rfl); have haff3 := haff 3 (Or.inr rfl)
  have hσ2 : (![1 / 6, 1 / 3, 0, 1 / 4, 1 / 4] : Fin 5 → ℝ) =
      simplicialCoords pyramidMatrix {2} pyramidInteriorPoint :=
    eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) haff2
      (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp,
        by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩)
  have hσ3 : (![5 / 12, 1 / 12, 1 / 4, 0, 1 / 4] : Fin 5 → ℝ) =
      simplicialCoords pyramidMatrix {3} pyramidInteriorPoint :=
    eq_simplicialCoords_of_isSimplicialSol (by decide) (by decide) haff3
      (isSimplicialSol_iff.mpr ⟨⟨funext fun k ↦ by fin_cases k <;> simp; norm_num,
        by norm_num [Fin.sum_univ_five]⟩, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp⟩)
  have hne : simplicialCoords pyramidMatrix {2} pyramidInteriorPoint ≠
      simplicialCoords pyramidMatrix {3} pyramidInteriorPoint := fun heq ↦ by
    have h := congr_fun (hσ2.trans (heq.trans hσ3.symm)) 2; norm_num at h
  exact ⟨haff2, haff3, hne, gbcSet_eq_convexHull_of_finrank_ker_eq_one_of_extremePoints_ne
    finrank_ker_gbcMatrix_pyramidMatrix
    (simplicialCoords_mem_extremePoints_gbcSet (by decide) (by decide) haff2
      (hσ2 ▸ fun j ↦ by fin_cases j <;> norm_num))
    (simplicialCoords_mem_extremePoints_gbcSet (by decide) (by decide) haff3
      (hσ3 ▸ fun j ↦ by fin_cases j <;> norm_num)) hne⟩

/-- The `3 × 8` vertex matrix of `[0, 1]³ ⊆ ℝ³`. -/
def prismMatrix : Matrix (Fin 3) (Fin 8) ℝ := Matrix.of fun
  | ⟨0, _⟩, j => ![0, 1, 1, 0, 0, 1, 1, 0] j | ⟨1, _⟩, j => ![0, 0, 1, 1, 0, 0, 1, 1] j
  | ⟨2, _⟩, j => ![0, 0, 0, 0, 1, 1, 1, 1] j
theorem prismMatrix_def : prismMatrix = Matrix.of fun
  | (⟨0, _⟩ : Fin 3), j => (![0, 1, 1, 0, 0, 1, 1, 0] : Fin 8 → ℝ) j
  | ⟨1, _⟩, j => ![0, 0, 1, 1, 0, 0, 1, 1] j | ⟨2, _⟩, j => ![0, 0, 0, 0, 1, 1, 1, 1] j := by rfl
@[simp, grind =] theorem prismMatrix_zero (j : Fin 8) :
    prismMatrix 0 j = ![0, 1, 1, 0, 0, 1, 1, 0] j := by rfl
@[simp, grind =] theorem prismMatrix_one (j : Fin 8) :
    prismMatrix 1 j = ![0, 0, 1, 1, 0, 0, 1, 1] j := by rfl
@[simp, grind =] theorem prismMatrix_two (j : Fin 8) :
    prismMatrix 2 j = ![0, 0, 0, 0, 1, 1, 1, 1] j := by rfl
@[simp, grind =] theorem prismMatrix_mulVec_apply (w : Fin 8 → ℝ) (i : Fin 3) :
    (prismMatrix *ᵥ w) i =
      ![w 1 + w 2 + w 5 + w 6, w 2 + w 3 + w 6 + w 7, w 4 + w 5 + w 6 + w 7] i := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, add_assoc]

private def prismTrilinearCoords (q : Fin 3 → ℝ) : Fin 8 → ℝ :=
  ![(1 - q 0) * (1 - q 1) * (1 - q 2), q 0 * (1 - q 1) * (1 - q 2),
    q 0 * q 1 * (1 - q 2), (1 - q 0) * q 1 * (1 - q 2),
    (1 - q 0) * (1 - q 1) * q 2, q 0 * (1 - q 1) * q 2,
    q 0 * q 1 * q 2, (1 - q 0) * q 1 * q 2]

/-- `vertexPolytope prismMatrix` equals the 3D unit cube `Set.Icc (0 : Fin 3 → ℝ) 1`. -/
theorem vertexPolytope_prismMatrix : vertexPolytope prismMatrix = Set.Icc (0 : Fin 3 → ℝ) 1 := by
  rw [vertexPolytope_def]
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_Icc 0 1)) fun q hq ↦ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨fun i ↦ by fin_cases j <;> fin_cases i <;> simp,
      fun i ↦ by fin_cases j <;> fin_cases i <;> simp⟩
  · have h0a : 0 ≤ q 0 := hq.1 0; have h1a : 0 ≤ q 1 := hq.1 1; have h2a : 0 ≤ q 2 := hq.1 2
    have h0b : 0 ≤ 1 - q 0 := sub_nonneg.mpr (hq.2 0)
    have h1b : 0 ≤ 1 - q 1 := sub_nonneg.mpr (hq.2 1)
    have h2b : 0 ≤ 1 - q 2 := sub_nonneg.mpr (hq.2 2)
    rw [← vertexPolytope_def]
    refine (isFeasibleGbc_iff.mpr ⟨⟨funext fun i ↦ by
        fin_cases i <;> (simp [prismTrilinearCoords]; ring),
      by simp [Fin.sum_univ_eight, prismTrilinearCoords]; ring⟩, fun j ↦ ?_⟩ :
      IsFeasibleGbc prismMatrix q (prismTrilinearCoords q)).mem_vertexPolytope
    fin_cases j <;> dsimp [prismTrilinearCoords] <;> positivity

/-- All `8` columns of `prismMatrix` are pairwise distinct. -/
theorem injective_transpose_prismMatrix : Function.Injective prismMatrix.transpose := by
  intro i j h; have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
  fin_cases i <;> fin_cases j <;> simp at h0 h1 h2 ⊢

/-- All `8` columns of `prismMatrix` are extreme points of `vertexPolytope prismMatrix`. -/
theorem column_mem_extremePoints_prismMatrix (j : Fin 8) :
    prismMatrix.transpose j ∈ (vertexPolytope prismMatrix).extremePoints ℝ := by
  rw [vertexPolytope_prismMatrix, mem_extremePoints_iff_left]
  refine ⟨⟨fun i ↦ by fin_cases j <;> fin_cases i <;> simp,
      fun i ↦ by fin_cases j <;> fin_cases i <;> simp⟩,
    fun x hx y hy ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
  ext i; have hi := congr_fun heq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply] at hi
  have hx0 : 0 ≤ x i := hx.1 i; have hx1 : x i ≤ 1 := hx.2 i
  have hy0 : 0 ≤ y i := hy.1 i; have hy1 : y i ≤ 1 := hy.2 i
  fin_cases j <;> fin_cases i <;> simp_all <;> nlinarith

/-- The `5` zero-index sets on `Fin 8` corresponding to `I = {1235, 1236, 1237, 1238, 1245}`. -/
def prismPaperZeroSet : Fin 5 → Finset (Fin 8) :=
  ![{3, 5, 6, 7}, {3, 4, 6, 7}, {3, 4, 5, 7}, {3, 4, 5, 6}, {2, 5, 6, 7}]
theorem prismPaperZeroSet_def : prismPaperZeroSet =
    ![{3, 5, 6, 7}, {3, 4, 6, 7}, {3, 4, 5, 7}, {3, 4, 5, 6}, {2, 5, 6, 7}] := by rfl

/-- Complete `8`-simplex zero-index family `{1235, 1236, 1237, 1238, 1245, 1246, 1247, 1248}`. -/
def prismEightZeroSet : Fin 8 → Finset (Fin 8) :=
  ![{3, 5, 6, 7}, {3, 4, 6, 7}, {3, 4, 5, 7}, {3, 4, 5, 6},
    {2, 5, 6, 7}, {2, 4, 6, 7}, {2, 4, 5, 7}, {2, 4, 5, 6}]
theorem prismEightZeroSet_def : prismEightZeroSet =
    ![{3, 5, 6, 7}, {3, 4, 6, 7}, {3, 4, 5, 7}, {3, 4, 5, 6},
      {2, 5, 6, 7}, {2, 4, 6, 7}, {2, 4, 5, 7}, {2, 4, 5, 6}] := by rfl

private lemma prismPaperZeroSet_eq_eight (k : Fin 5) :
    prismPaperZeroSet k = prismEightZeroSet ⟨k.1, by omega⟩ := by fin_cases k <;> rfl

/-- Every zero-index set `prismEightZeroSet k` (`k : Fin 8`) has cardinality `4`. -/
theorem card_prismEightZeroSet (k : Fin 8) : (prismEightZeroSet k).card = 4 := by
  fin_cases k <;> decide

/-- Every zero-index set `prismPaperZeroSet k` (`k : Fin 5`) has cardinality `4`. -/
theorem card_prismPaperZeroSet (k : Fin 5) : (prismPaperZeroSet k).card = 4 :=
  prismPaperZeroSet_eq_eight k ▸ card_prismEightZeroSet _

/-- For every `k : Fin 8`, `{Vᵀ j : j ∉ prismEightZeroSet k}` is affinely independent in `ℝ³`. -/
theorem affineIndependent_prismEightZeroSet (k : Fin 8) :
    AffineIndependent ℝ
      (fun j : {j : Fin 8 // j ∉ prismEightZeroSet k} ↦ prismMatrix.transpose j.1) := by
  rw [affineIndependent_compl_iff_ker_simplicialSquareMatrix_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, simplicialSquareMatrix_mulVec_eq_zero_iff] at hz
  rcases hz with ⟨⟨hVz, hsum⟩, hzZ⟩
  have h0 := congr_fun hVz 0; have h1 := congr_fun hVz 1; have h2 := congr_fun hVz 2
  simp only [prismMatrix_mulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.zero_apply] at h0 h1 h2; rw [Fin.sum_univ_eight] at hsum
  fin_cases k <;>
    (simp only [prismEightZeroSet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hzZ
     rcases hzZ with ⟨hz1, hz2, hz3, hz4⟩
     ext j; fin_cases j <;>
       (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]; linarith))

/-- For every `k : Fin 5`, `{Vᵀ j : j ∉ prismPaperZeroSet k}` is affinely independent in `ℝ³`. -/
theorem affineIndependent_prismPaperZeroSet (k : Fin 5) :
    AffineIndependent ℝ
      (fun j : {j : Fin 8 // j ∉ prismPaperZeroSet k} ↦ prismMatrix.transpose j.1) := by
  rw [prismPaperZeroSet_eq_eight]; exact affineIndependent_prismEightZeroSet _

/-- The kernel of `(gbcMatrix prismMatrix).mulVecLin` has dimension `4` (`= 8 - 3 - 1`). -/
theorem finrank_ker_gbcMatrix_prismMatrix :
    Module.finrank ℝ (LinearMap.ker (gbcMatrix prismMatrix).mulVecLin) = 4 := by
  have hbij := (bijective_simplicialSquareMatrix_iff_affineIndependent_compl (by decide)
    (card_prismEightZeroSet 0)).mpr (affineIndependent_prismEightZeroSet 0)
  refine (finrank_ker_gbcMatrix_eq_iff_surjective prismMatrix (by decide)).mpr fun y ↦ ?_
  obtain ⟨σ, hσ⟩ := hbij.2 (Sum.elim y 0)
  exact ⟨σ, funext fun r ↦ by simpa [Matrix.mulVecLin_apply] using congr_fun hσ (Sum.inl r)⟩

/-- Interior test point `(1/2, 1/4, 1/10)` of `vertexPolytope prismMatrix`. -/
noncomputable def prismTestPoint : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 10]
theorem prismTestPoint_def : prismTestPoint = ![1 / 2, 1 / 4, 1 / 10] := by rfl
@[simp, grind =] theorem prismTestPoint_apply (i : Fin 3) :
    prismTestPoint i = ![1 / 2, 1 / 4, 1 / 10] i := by rfl

/-- `prismTestPoint = (1/2, 1/4, 1/10)` lies in `interior (vertexPolytope prismMatrix)`. -/
theorem prismTestPoint_mem_interior_vertexPolytope :
    prismTestPoint ∈ interior (vertexPolytope prismMatrix) := by
  rw [vertexPolytope_prismMatrix, mem_interior]
  refine ⟨Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1,
    fun q hq ↦ ⟨fun i ↦ (hq i trivial).1.le, fun i ↦ (hq i trivial).2.le⟩,
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, fun i _ ↦ ?_⟩
  fin_cases i <;> simp <;> norm_num

private noncomputable def prismEightCoords : Fin 8 → Fin 8 → ℝ
  | ⟨0, _⟩ => ![2 / 5, 1 / 4, 1 / 4, 0, 1 / 10, 0, 0, 0]
  | ⟨1, _⟩ => ![1 / 2, 3 / 20, 1 / 4, 0, 0, 1 / 10, 0, 0]
  | ⟨2, _⟩ => ![1 / 2, 1 / 4, 3 / 20, 0, 0, 0, 1 / 10, 0]
  | ⟨3, _⟩ => ![2 / 5, 7 / 20, 3 / 20, 0, 0, 0, 0, 1 / 10]
  | ⟨4, _⟩ => ![3 / 20, 1 / 2, 0, 1 / 4, 1 / 10, 0, 0, 0]
  | ⟨5, _⟩ => ![1 / 4, 2 / 5, 0, 1 / 4, 0, 1 / 10, 0, 0]
  | ⟨6, _⟩ => ![7 / 20, 2 / 5, 0, 3 / 20, 0, 0, 1 / 10, 0]
  | ⟨7, _⟩ => ![1 / 4, 1 / 2, 0, 3 / 20, 0, 0, 0, 1 / 10]

private lemma eq_simplicialCoords_prismEightZeroSet (k : Fin 8) :
    prismEightCoords k = simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint := by
  refine eq_simplicialCoords_of_isSimplicialSol (by decide) (card_prismEightZeroSet k)
    (affineIndependent_prismEightZeroSet k) (isSimplicialSol_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩)
  · ext i; fin_cases k <;> fin_cases i <;> simp [prismEightCoords] <;> norm_num
  · fin_cases k <;> simp [Fin.sum_univ_eight, prismEightCoords] <;> norm_num
  · intro j hj; fin_cases k <;> fin_cases j <;> simp_all [prismEightZeroSet, prismEightCoords]

private lemma nonneg_prismEightCoords (k : Fin 8) : 0 ≤ prismEightCoords k := fun j ↦ by
  fin_cases k <;> fin_cases j <;> simp [prismEightCoords] <;> norm_num

private lemma prismEightCoords_eq_zero_iff (k j : Fin 8) :
    prismEightCoords k j = 0 ↔ j ∈ prismEightZeroSet k := by
  fin_cases k <;> fin_cases j <;> simp [prismEightCoords, prismEightZeroSet]

private lemma injective_prismEightCoords : Function.Injective prismEightCoords := fun a b h ↦ by
  have hZ : prismEightZeroSet a = prismEightZeroSet b :=
    Finset.ext fun j ↦ by rw [← prismEightCoords_eq_zero_iff, ← prismEightCoords_eq_zero_iff, h]
  fin_cases a <;> fin_cases b <;> revert hZ <;> decide

/-- For every `k : Fin 8`, `simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint` is
componentwise nonnegative and an extreme point of `gbcSet prismMatrix prismTestPoint`. -/
theorem simplicialCoords_prismEightZeroSet_mem_extremePoints (k : Fin 8) :
    0 ≤ simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint ∧
      simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint ∈
        (gbcSet prismMatrix prismTestPoint).extremePoints ℝ := by
  have hnn : 0 ≤ simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint :=
    eq_simplicialCoords_prismEightZeroSet k ▸ nonneg_prismEightCoords k
  exact ⟨hnn, simplicialCoords_mem_extremePoints_gbcSet (by decide) (card_prismEightZeroSet k)
    (affineIndependent_prismEightZeroSet k) hnn⟩

/-- For every `k : Fin 5`, `simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint` is
componentwise nonnegative and an extreme point of `gbcSet prismMatrix prismTestPoint`. -/
theorem simplicialCoords_prismPaperZeroSet_mem_extremePoints (k : Fin 5) :
    0 ≤ simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint ∧
      simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint ∈
        (gbcSet prismMatrix prismTestPoint).extremePoints ℝ :=
  prismPaperZeroSet_eq_eight k ▸ simplicialCoords_prismEightZeroSet_mem_extremePoints _

/-- At `prismTestPoint`, the `4` differences over `prismPaperZeroSet` are linearly independent and
span `LinearMap.ker (gbcMatrix prismMatrix).mulVecLin`. -/
theorem span_prismPaperZeroSet_diff_eq_ker :
    let d : Fin 4 → Fin 8 → ℝ := fun k ↦
      simplicialCoords prismMatrix (prismPaperZeroSet k.succ) prismTestPoint -
        simplicialCoords prismMatrix (prismPaperZeroSet 0) prismTestPoint
    LinearIndependent ℝ d ∧
      Submodule.span ℝ (Set.range d) = LinearMap.ker (gbcMatrix prismMatrix).mulVecLin := by
  let d : Fin 4 → Fin 8 → ℝ := fun k ↦
    simplicialCoords prismMatrix (prismPaperZeroSet k.succ) prismTestPoint -
      simplicialCoords prismMatrix (prismPaperZeroSet 0) prismTestPoint
  have hd_eq : ∀ k : Fin 4, d k = prismEightCoords ⟨k.1 + 1, by omega⟩ - prismEightCoords 0 :=
    fun k ↦ by fin_cases k <;>
      simp [d, prismPaperZeroSet_eq_eight, ← eq_simplicialCoords_prismEightZeroSet]
  have hli : LinearIndependent ℝ d := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
    have h5 := congr_fun hc 5; have h6 := congr_fun hc 6
    have h7 := congr_fun hc 7; have h3 := congr_fun hc 3
    simp only [Fin.sum_univ_four, hd_eq, prismEightCoords, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h5 h6 h7 h3
    fin_cases k <;> (simp at h5 h6 h7 h3 ⊢; linarith)
  have hle : Submodule.span ℝ (Set.range d) ≤ LinearMap.ker (gbcMatrix prismMatrix).mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
      gbcMatrix_mulVec_simplicialCoords (by decide) (card_prismPaperZeroSet k.succ)
        (affineIndependent_prismPaperZeroSet k.succ) prismTestPoint,
      gbcMatrix_mulVec_simplicialCoords (by decide) (card_prismPaperZeroSet 0)
        (affineIndependent_prismPaperZeroSet 0) prismTestPoint, sub_self]
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range d)) = 4 := by
    simpa using finrank_span_eq_card hli
  exact ⟨hli,
    Submodule.eq_of_le_of_finrank_eq hle (hfin.trans finrank_ker_gbcMatrix_prismMatrix.symm)⟩

/-- At `prismTestPoint`, `gbcSet prismMatrix prismTestPoint` has affine dimension `4`. -/
theorem finrank_vectorSpan_gbcSet_prismMatrix_prismTestPoint :
    Module.finrank ℝ (vectorSpan ℝ (gbcSet prismMatrix prismTestPoint)) = 4 := by
  have hker_le : LinearMap.ker (gbcMatrix prismMatrix).mulVecLin ≤
      vectorSpan ℝ (gbcSet prismMatrix prismTestPoint) := by
    rw [← span_prismPaperZeroSet_diff_eq_ker.2, Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact vsub_mem_vectorSpan ℝ
      (extremePoints_subset (simplicialCoords_prismPaperZeroSet_mem_extremePoints k.succ).2)
      (extremePoints_subset (simplicialCoords_prismPaperZeroSet_mem_extremePoints 0).2)
  rw [le_antisymm (vectorSpan_gbcSet_le_ker prismMatrix prismTestPoint) hker_le,
    finrank_ker_gbcMatrix_prismMatrix]

/-- Simplex `1246` (`Z = {2, 4, 6, 7}`) yields an extreme point of `gbcSet` at `prismTestPoint`
outside the convex hull of `prismPaperZeroSet`. -/
theorem simplicialCoords_prism_1246_notMem_convexHull_paper :
    AffineIndependent ℝ
        (fun j : {j : Fin 8 // j ∉ ({2, 4, 6, 7} : Finset (Fin 8))} ↦ prismMatrix.transpose j.1) ∧
      simplicialCoords prismMatrix {2, 4, 6, 7} prismTestPoint ∈
        (gbcSet prismMatrix prismTestPoint).extremePoints ℝ ∧
      simplicialCoords prismMatrix {2, 4, 6, 7} prismTestPoint ∉ convexHull ℝ
        (Set.range fun k : Fin 5 ↦
          simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint) := by
  have hZ5 : ({2, 4, 6, 7} : Finset (Fin 8)) = prismEightZeroSet 5 := rfl
  refine ⟨hZ5 ▸ affineIndependent_prismEightZeroSet 5,
    hZ5 ▸ (simplicialCoords_prismEightZeroSet_mem_extremePoints 5).2, fun hmem ↦ ?_⟩
  let φ : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := 4 • LinearMap.proj 3 + 10 • LinearMap.proj 5
  have hsub : convexHull ℝ (Set.range fun k : Fin 5 ↦
      simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint) ⊆
      {w : Fin 8 → ℝ | φ w ≤ 1} := by
    refine convexHull_min ?_ ((convex_Iic 1).linear_preimage φ)
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [prismPaperZeroSet_eq_eight, ← eq_simplicialCoords_prismEightZeroSet]
    fin_cases k <;> simp [φ, prismEightCoords]
  have hle : φ (prismEightCoords 5) ≤ 1 := by
    rw [eq_simplicialCoords_prismEightZeroSet 5, ← hZ5]; exact hsub hmem
  simp [φ, prismEightCoords] at hle; norm_num at hle

/-- Discrepancy at `prismTestPoint`: `gbcSet prismMatrix prismTestPoint` is not equal to the convex
hull of the `5` simplicial coordinate vectors indexed by `prismPaperZeroSet`. -/
theorem gbcSet_prismMatrix_prismTestPoint_ne_convexHull_paper :
    gbcSet prismMatrix prismTestPoint ≠ convexHull ℝ
      (Set.range fun k : Fin 5 ↦
        simplicialCoords prismMatrix (prismPaperZeroSet k) prismTestPoint) := by
  intro heq; obtain ⟨-, hext, hnot⟩ := simplicialCoords_prism_1246_notMem_convexHull_paper
  exact hnot (heq ▸ extremePoints_subset hext)

private lemma mem_range_prismEightZeroSet_of_feasible_simplicial {Z : Finset (Fin 8)}
    (hZ : Z.card = 4)
    (hfeas : IsFeasibleGbc prismMatrix prismTestPoint
      (simplicialCoords prismMatrix Z prismTestPoint)) :
    ∃ k : Fin 8, Z = prismEightZeroSet k := by
  let w := simplicialCoords prismMatrix Z prismTestPoint
  have h0 := congr_fun hfeas.mulVec_eq 0; have h1 := congr_fun hfeas.mulVec_eq 1
  have h2 := congr_fun hfeas.mulVec_eq 2; have hsum := hfeas.sum_eq_one
  simp only [prismMatrix_mulVec_apply, prismTestPoint_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2; rw [Fin.sum_univ_eight] at hsum
  have hnn := fun i : Fin 8 ↦ hfeas.apply_nonneg i
  have hw0_pos : 0 < w 0 := by linarith [hnn 2, hnn 5, hnn 6, hnn 7]
  have hw1_pos : 0 < w 1 := by linarith [hnn 3, hnn 4, hnn 6, hnn 7]
  have hw23_pos : 0 < w 2 + w 3 := by linarith [hnn 4, hnn 5]
  have h0_not : (0 : Fin 8) ∉ Z := fun h ↦ hw0_pos.ne' (simplicialCoords_apply_of_mem _ Z _ h)
  have h1_not : (1 : Fin 8) ∉ Z := fun h ↦ hw1_pos.ne' (simplicialCoords_apply_of_mem _ Z _ h)
  let A : Finset (Fin 8) := {2, 3}; let B : Finset (Fin 8) := {4, 5, 6, 7}
  have hsub : Z ⊆ A ∪ B := fun j hj ↦ by fin_cases j <;> simp_all [A, B]
  have hdisj : Disjoint (Z ∩ A) (Z ∩ B) :=
    Disjoint.mono inf_le_right inf_le_right (by decide : Disjoint A B)
  have hunion : (Z ∩ A) ∪ (Z ∩ B) = Z := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hA_ne : Z ∩ A ≠ A := fun heq ↦ by
    have hmem : ∀ i ∈ A, w i = 0 := fun i hi ↦
      simplicialCoords_apply_of_mem prismMatrix Z prismTestPoint (Finset.mem_inter.mp (heq ▸ hi)).1
    linarith [hmem 2 (by decide), hmem 3 (by decide)]
  have hB_ne : Z ∩ B ≠ B := fun heq ↦ by
    have hmem : ∀ i ∈ B, w i = 0 := fun i hi ↦
      simplicialCoords_apply_of_mem prismMatrix Z prismTestPoint (Finset.mem_inter.mp (heq ▸ hi)).1
    change w 4 + w 5 + w 6 + w 7 = 1 / 10 at h2
    linarith [hmem 4 (by decide), hmem 5 (by decide), hmem 6 (by decide), hmem 7 (by decide)]
  have hA_lt : (Z ∩ A).card < 2 := (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hA_ne⟩)).trans_eq (by decide)
  have hB_lt : (Z ∩ B).card < 4 := (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hB_ne⟩)).trans_eq (by decide)
  have hcards : (Z ∩ A).card + (Z ∩ B).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hZ]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (Z ∩ A).card = 1)
  have ha_mem : a ∈ A := Finset.inter_subset_right (ha ▸ Finset.mem_singleton_self a)
  have hsdiff_card : (B \ (Z ∩ B)).card = 1 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]
    have : B.card = 4 := by decide
    omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsdiff_card
  have hb_mem : b ∈ B := (Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)).1
  have hZB_eq : Z ∩ B = B.erase b := Finset.ext fun x ↦
    ⟨fun hx ↦ Finset.mem_erase.mpr ⟨fun hxb ↦ by
      subst hxb; exact (Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self x)).2 hx,
      Finset.inter_subset_right hx⟩,
     fun hx ↦ by
       rcases Finset.mem_erase.mp hx with ⟨hxb, hxB⟩; by_contra hxZB
       exact hxb (Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨hxB, hxZB⟩))⟩
  have hZ_eq : Z = {a} ∪ B.erase b := by rw [← hunion, ha, hZB_eq]
  simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha_mem
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb_mem
  rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨0, hZ_eq.trans (by decide)⟩ | exact ⟨1, hZ_eq.trans (by decide)⟩
      | exact ⟨2, hZ_eq.trans (by decide)⟩ | exact ⟨3, hZ_eq.trans (by decide)⟩
      | exact ⟨4, hZ_eq.trans (by decide)⟩ | exact ⟨5, hZ_eq.trans (by decide)⟩
      | exact ⟨6, hZ_eq.trans (by decide)⟩ | exact ⟨7, hZ_eq.trans (by decide)⟩

/-- Exact extreme-point characterization at `prismTestPoint` over `prismEightZeroSet`. -/
theorem extremePoints_gbcSet_prismMatrix_prismTestPoint :
    (gbcSet prismMatrix prismTestPoint).extremePoints ℝ =
      Set.range (fun k : Fin 8 ↦ simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint)
    := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_)
    (Set.range_subset_iff.mpr fun k ↦ (simplicialCoords_prismEightZeroSet_mem_extremePoints k).2)
  obtain ⟨Z, hZ, haff, rfl, hnn⟩ := (mem_extremePoints_gbcSet_iff_exists_simplicialCoords
    (by decide) finrank_ker_gbcMatrix_prismMatrix).mp hw
  obtain ⟨k, rfl⟩ := mem_range_prismEightZeroSet_of_feasible_simplicial hZ
    (isFeasibleGbc_iff_gbcMatrix.mpr
      ⟨gbcMatrix_mulVec_simplicialCoords (by decide) hZ haff prismTestPoint, hnn⟩)
  exact ⟨k, rfl⟩

/-- `gbcSet prismMatrix prismTestPoint` has `8` extreme points. -/
theorem ncard_extremePoints_gbcSet_prismMatrix_prismTestPoint :
    ((gbcSet prismMatrix prismTestPoint).extremePoints ℝ).ncard = 8 := by
  have hinj : Function.Injective
      (fun k : Fin 8 ↦ simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint) :=
    fun a b h ↦ injective_prismEightCoords ((eq_simplicialCoords_prismEightZeroSet a).trans
      (h.trans (eq_simplicialCoords_prismEightZeroSet b).symm))
  rw [extremePoints_gbcSet_prismMatrix_prismTestPoint, Set.ncard_range_of_injective hinj,
    Nat.card_fin]

/-- Sharp repaired convex-hull theorem on `prismMatrix` at `prismTestPoint`. -/
theorem gbcSet_prismMatrix_prismTestPoint_eq_convexHull_eight :
    gbcSet prismMatrix prismTestPoint = convexHull ℝ
      (Set.range fun k : Fin 8 ↦
        simplicialCoords prismMatrix (prismEightZeroSet k) prismTestPoint) := by
  rw [← extremePoints_gbcSet_prismMatrix_prismTestPoint,
    (isCompact_gbcSet prismMatrix prismTestPoint).convexHull_extremePoints
      (convex_gbcSet prismMatrix prismTestPoint)]
end PyramidAndPrism

end Papers.arxiv_2306_00710
