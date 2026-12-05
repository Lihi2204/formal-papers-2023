module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Similarity of
   Triangles and Intercept Theorem in Elamite Mathematics", arXiv:2310.06997 (v1),
   https://arxiv.org/abs/2310.06997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TriangleSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Similarity of Triangles, Thales's Intercept Theorem, and Transversals

Formalization of Sections 2–5 of Nasser Heydari and Kazuo Muroi, *Similarity of Triangles and
Intercept Theorem in Elamite Mathematics* (`arXiv:2310.06997v1`):
- **Section 2** (`Similarity.tex`, lines 206–240; Figures 1-1 and 1): triangle similarity via
  side-length proportionality (`similar_triangle_side_ratio_eq`), congruence as similarity with
  unit ratio (`congruent_triangle_iff_similar_unit_ratio`), angle-angle-angle equivalence
  (`similar_triangle_aaa_iff`), side-angle-side similarity (`similar_triangle_sas`), similarity of
  equilateral triangles (`equilateral_triangles_similar`), and non-similarity of general isosceles
  triangles (`exists_non_similar_isosceles_triangles`).
- **Section 3** (`Similarity.tex`, lines 241–261; Figure 2): the dichotomy between the two intercept
  configurations (`intercept_two_configurations`), Thales's intercept theorem
  (`thales_intercept_theorem`), and its parallel converse (`intercept_parallel_converse`).
- **Section 4** (`Similarity.tex`, lines 262–288; Figures 3 and 5 left): non-transversal lines
  through a vertex or along a side (`non_transversal_through_vertex`, `non_transversal_along_side`),
  and proportionality of parallel triangle transversals (`triangle_transversal_proportional`).
- **Section 5** (`Similarity.tex`, lines 289–308; Figure 4): indirect surveying measurement of
  river widths and tree or pyramid heights (`intercept_indirect_measurement`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_06997

open scoped Affine EuclideanGeometry
open AffineSubspace EuclideanGeometry

section Similarity

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- **Section 2 (Ratio of similarity)**: If two non-degenerate triangles `![A, B, C]` and
`![A', B', C']` are similar, then the ratio of similarity `k = dist A B / dist A' B'` is positive
and equals both `dist A C / dist A' C'` and `dist B C / dist B' C'`. -/
theorem similar_triangle_side_ratio_eq {A B C A' B' C' : P}
    (hsim : Similar ![A, B, C] ![A', B', C'])
    (hAB' : A' ≠ B') (hAC' : A' ≠ C') (hBC' : B' ≠ C') :
    let k := dist A B / dist A' B'
    0 < k ∧ dist A B / dist A' B' = dist A C / dist A' C' ∧
      dist A B / dist A' B' = dist B C / dist B' C' := by
  obtain ⟨r, hr, hab, hac, hbc⟩ := (similar_triangle_iff_exists_ratio A B C A' B' C').mp hsim
  have hdAB' : dist A' B' ≠ 0 := dist_ne_zero.mpr hAB'
  have hdAC' : dist A' C' ≠ 0 := dist_ne_zero.mpr hAC'
  have hdBC' : dist B' C' ≠ 0 := dist_ne_zero.mpr hBC'
  have hkAB : dist A B / dist A' B' = r := by rw [hab, mul_div_cancel_right₀ r hdAB']
  have hkAC : dist A C / dist A' C' = r := by rw [hac, mul_div_cancel_right₀ r hdAC']
  have hkBC : dist B C / dist B' C' = r := by rw [hbc, mul_div_cancel_right₀ r hdBC']
  dsimp only
  refine ⟨hkAB.symm ▸ hr, hkAB.trans hkAC.symm, hkAB.trans hkBC.symm⟩

/-- **Section 2 (Congruence as unit-ratio similarity)**: Two triangles with `A' ≠ B'` are congruent
if and only if they are similar with scaling coefficient `1` (`dist A B = dist A' B'`). -/
theorem congruent_triangle_iff_similar_unit_ratio {A B C A' B' C' : P} (hAB' : A' ≠ B') :
    Congruent ![A, B, C] ![A', B', C'] ↔
      (Similar ![A, B, C] ![A', B', C'] ∧ dist A B = dist A' B') :=
  congruent_triangle_iff_similar_one hAB'

/-- **Section 2 (Angle-Angle-Angle similarity)**: Two non-collinear triangles are similar if and
only if all three pairs of corresponding interior angles are equal. -/
theorem similar_triangle_aaa_iff {A B C A' B' C' : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hnc' : ¬Collinear ℝ ({A', B', C'} : Set P)) :
    Similar ![A, B, C] ![A', B', C'] ↔
      (∠ B A C = ∠ B' A' C' ∧ ∠ A B C = ∠ A' B' C' ∧ ∠ A C B = ∠ A' C' B') :=
  similar_triangle_iff_angle_eq hnc hnc'

/-- **Section 2 (Side-Angle-Side similarity)**: If two sides are proportional by a positive ratio
`k > 0` and the included angles are equal, then the triangles are similar. -/
theorem similar_triangle_sas {A B C A' B' C' : P} {k : ℝ} (hk : 0 < k)
    (hA : ∠ B A C = ∠ B' A' C')
    (hAB : dist A B = k * dist A' B') (hAC : dist A C = k * dist A' C') :
    Similar ![A, B, C] ![A', B', C'] :=
  similar_triangle_of_eq_angle_of_dist_ratio hk hA hAB hAC

/-- **Section 2 (Equilateral triangles)**: Any two non-degenerate equilateral triangles are
similar. -/
theorem equilateral_triangles_similar {A B C A' B' C' : P}
    (hAB : A ≠ B) (hAB' : A' ≠ B')
    (heq : dist A B = dist B C ∧ dist B C = dist C A)
    (heq' : dist A' B' = dist B' C' ∧ dist B' C' = dist C' A') :
    Similar ![A, B, C] ![A', B', C'] := by
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAB' : 0 < dist A' B' := dist_pos.mpr hAB'
  let k := dist A B / dist A' B'
  have hk : 0 < k := div_pos hdAB hdAB'
  refine (similar_triangle_iff_exists_ratio A B C A' B' C').mpr ⟨k, hk, ?_, ?_, ?_⟩
  · dsimp only [k]
    rw [div_mul_cancel₀ _ hdAB'.ne']
  · have hAC : dist A C = dist A B := by rw [dist_comm, ← heq.2, ← heq.1]
    have hAC' : dist A' C' = dist A' B' := by rw [dist_comm, ← heq'.2, ← heq'.1]
    dsimp only [k]
    rw [hAC, hAC', div_mul_cancel₀ _ hdAB'.ne']
  · dsimp only [k]
    rw [← heq.1, ← heq'.1, div_mul_cancel₀ _ hdAB'.ne']

private lemma not_collinear_fin2 {A B C : EuclideanSpace ℝ (Fin 2)}
    (hdet : (B 0 - A 0) * (C 1 - A 1) ≠ (B 1 - A 1) * (C 0 - A 0)) :
    ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hp⟩ := hcol
  obtain ⟨tA, htA⟩ := hp A (by simp)
  obtain ⟨tB, htB⟩ := hp B (by simp)
  obtain ⟨tC, htC⟩ := hp C (by simp)
  have hA0 : A 0 = tA * v 0 + p₀ 0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) htA
  have hA1 : A 1 = tA * v 1 + p₀ 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) htA
  have hB0 : B 0 = tB * v 0 + p₀ 0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) htB
  have hB1 : B 1 = tB * v 1 + p₀ 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) htB
  have hC0 : C 0 = tC * v 0 + p₀ 0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) htC
  have hC1 : C 1 = tC * v 1 + p₀ 1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) htC
  apply hdet
  rw [hA0, hA1, hB0, hB1, hC0, hC1]
  ring

/-- **Section 2 (General isosceles triangles need not be similar)**: Explicit counterexample in
`EuclideanSpace ℝ (Fin 2)` given by `![(0, 0), (1, 0), (1/2, 1)]` and
`![(0, 0), (1, 0), (1/2, 2)]`. -/
theorem exists_non_similar_isosceles_triangles :
    ∃ (A B C A' B' C' : EuclideanSpace ℝ (Fin 2)),
      ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬Collinear ℝ ({A', B', C'} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist A C = dist B C ∧ dist A' C' = dist B' C' ∧
      ¬Similar ![A, B, C] ![A', B', C'] := by
  let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1]
  let C' : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 2]
  have hdAB : dist A B = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [A, B, Real.dist_eq]
  have hdAC_sq : dist A C ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    norm_num [A, C, Real.dist_eq]
  have hdBC_sq : dist B C ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    norm_num [B, C, Real.dist_eq]
  have hdAC'_sq : dist A C' ^ 2 = 17 / 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    norm_num [A, C', Real.dist_eq]
  have hdBC'_sq : dist B C' ^ 2 = 17 / 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    norm_num [B, C', Real.dist_eq]
  have hAC_eq_BC : dist A C = dist B C := by
    nlinarith [dist_nonneg (x := A) (y := C), dist_nonneg (x := B) (y := C)]
  have hAC'_eq_BC' : dist A C' = dist B C' := by
    nlinarith [dist_nonneg (x := A) (y := C'), dist_nonneg (x := B) (y := C')]
  have hnc : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_fin2 (by norm_num [A, B, C])
  have hnc' : ¬Collinear ℝ ({A, B, C'} : Set (EuclideanSpace ℝ (Fin 2))) :=
    not_collinear_fin2 (by norm_num [A, B, C'])
  refine ⟨A, B, C, A, B, C', hnc, hnc', hAC_eq_BC, hAC'_eq_BC', ?_⟩
  intro hsim
  obtain ⟨k, _, hab, hac, _⟩ := (similar_triangle_iff_exists_ratio A B C A B C').mp hsim
  rw [hdAB] at hab
  have hk1 : k = 1 := by linarith
  rw [hk1, one_mul] at hac
  have hsq : dist A C ^ 2 = dist A C' ^ 2 := by rw [hac]
  linarith

end Similarity

section Intercept

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma sbtv_of_neg_scale {O X Y : P} {α : ℝ}
    (hXO : X ≠ O) (hYO : Y ≠ O) (hα : α < 0) (hYX : Y -ᵥ O = α • (X -ᵥ O)) :
    Sbtw ℝ X O Y := by
  refine ⟨⟨1 / (1 - α), ?_, ?_⟩, hXO.symm, hYO.symm⟩
  · have hpos : 0 < 1 - α := by linarith
    refine ⟨div_nonneg zero_le_one hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith
  · have hne : 1 - α ≠ 0 := by linarith
    have hYX' : Y -ᵥ X = (α - 1) • (X -ᵥ O) := by
      have hsub : Y -ᵥ X = (Y -ᵥ O) - (X -ᵥ O) := (vsub_sub_vsub_cancel_right Y X O).symm
      rw [hsub, hYX, sub_smul, one_smul]
    rw [AffineMap.lineMap_apply, hYX', smul_smul]
    have hcoef : 1 / (1 - α) * (α - 1) = -1 := by
      field_simp [hne]
      ring
    rw [hcoef, neg_one_smul, neg_vsub_eq_vsub_rev, vsub_vadd]

private lemma not_sbtv_of_pos_scale {O X Y : P} {α : ℝ}
    (hXO : X ≠ O) (hα : 0 < α) (hYX : Y -ᵥ O = α • (X -ᵥ O)) :
    ¬Sbtw ℝ X O Y := by
  rintro ⟨⟨t, ⟨ht0, ht1⟩, hline⟩, _, _⟩
  have hYX' : Y -ᵥ X = (α - 1) • (X -ᵥ O) := by
    have hsub : Y -ᵥ X = (Y -ᵥ O) - (X -ᵥ O) := (vsub_sub_vsub_cancel_right Y X O).symm
    rw [hsub, hYX, sub_smul, one_smul]
  rw [AffineMap.lineMap_apply, hYX', smul_smul] at hline
  have hvec : (t * (α - 1) + 1) • (X -ᵥ O) = 0 := by
    have h1 : ((t * (α - 1)) • (X -ᵥ O) +ᵥ X) -ᵥ O = 0 := vsub_eq_zero_iff_eq.mpr hline
    rw [vadd_vsub_assoc] at h1
    rwa [add_smul, one_smul]
  have hcoef : t * (α - 1) + 1 = 0 :=
    (smul_eq_zero.mp hvec).resolve_right (vsub_ne_zero.mpr hXO)
  have ht_mul : t * (1 - α) = 1 := by linarith
  by_cases h1α : 0 ≤ 1 - α
  · have hle : t * (1 - α) ≤ 1 * (1 - α) := mul_le_mul_of_nonneg_right ht1 h1α
    linarith
  · push Not at h1α
    have hle : t * (1 - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h1α.le
    linarith

/-- **Section 3 (Two configurations of the intercept theorem, Figure 2)**: Given lines `L₁, L₂`
meeting at `O` and parallel subspaces `L'₁ ∥ L'₂` avoiding `O` with `A ∈ L₁ ∩ L'₁`,
`B ∈ L₁ ∩ L'₂`, `C ∈ L₂ ∩ L'₁`, `D ∈ L₂ ∩ L'₂`, either:
- Case (1) (`O` lies strictly between `L'₁` and `L'₂`, Figure 2 right):
  `Sbtw ℝ A O B ∧ Sbtw ℝ C O D`, or
- Case (2) (`O` does not lie between `L'₁` and `L'₂`, Figure 2 left):
  `¬Sbtw ℝ A O B ∧ ¬Sbtw ℝ C O D`. -/
theorem intercept_two_configurations {L₁ L₂ L'₁ L'₂ : AffineSubspace ℝ P} {O A B C D : P}
    (hdim₁ : Module.finrank ℝ L₁.direction = 1)
    (hdim₂ : Module.finrank ℝ L₂.direction = 1)
    (hO₁ : O ∈ L₁) (hO₂ : O ∈ L₂)
    (hpar : L'₁ ∥ L'₂)
    (hOn₁ : O ∉ L'₁) (hOn₂ : O ∉ L'₂)
    (hA₁ : A ∈ L₁) (hA'₁ : A ∈ L'₁)
    (hB₁ : B ∈ L₁) (hB'₂ : B ∈ L'₂)
    (hC₂ : C ∈ L₂) (hC'₁ : C ∈ L'₁)
    (hD₂ : D ∈ L₂) (hD'₂ : D ∈ L'₂) :
    (Sbtw ℝ A O B ∧ Sbtw ℝ C O D) ∨ (¬Sbtw ℝ A O B ∧ ¬Sbtw ℝ C O D) := by
  have hAO : A ≠ O := fun h ↦ hOn₁ (h ▸ hA'₁)
  have hBO : B ≠ O := fun h ↦ hOn₂ (h ▸ hB'₂)
  have hCO : C ≠ O := fun h ↦ hOn₁ (h ▸ hC'₁)
  have hDO : D ≠ O := fun h ↦ hOn₂ (h ▸ hD'₂)
  obtain ⟨α, hα, hAB, hCD⟩ := intercept_theorem_scale hdim₁ hdim₂ hO₁ hO₂ hpar hOn₁ hOn₂
    hA₁ hA'₁ hB₁ hB'₂ hC₂ hC'₁ hD₂ hD'₂
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · exact Or.inl ⟨sbtv_of_neg_scale hAO hBO hneg hAB, sbtv_of_neg_scale hCO hDO hneg hCD⟩
  · exact Or.inr ⟨not_sbtv_of_pos_scale hAO hpos hAB, not_sbtv_of_pos_scale hCO hpos hCD⟩

/-- **Section 3 (Thales's intercept theorem, Figure 2)**: In the intercept configuration with
`A ≠ C`, `dist O A / dist O B = dist O C / dist O D = dist A C / dist B D` and
`Similar ![A, O, C] ![B, O, D]`. -/
theorem thales_intercept_theorem {L₁ L₂ L'₁ L'₂ : AffineSubspace ℝ P} {O A B C D : P}
    (hdim₁ : Module.finrank ℝ L₁.direction = 1)
    (hdim₂ : Module.finrank ℝ L₂.direction = 1)
    (hO₁ : O ∈ L₁) (hO₂ : O ∈ L₂)
    (hpar : L'₁ ∥ L'₂)
    (hOn₁ : O ∉ L'₁) (hOn₂ : O ∉ L'₂)
    (hA₁ : A ∈ L₁) (hA'₁ : A ∈ L'₁)
    (hB₁ : B ∈ L₁) (hB'₂ : B ∈ L'₂)
    (hC₂ : C ∈ L₂) (hC'₁ : C ∈ L'₁)
    (hD₂ : D ∈ L₂) (hD'₂ : D ∈ L'₂)
    (hAC : A ≠ C) :
    dist O A / dist O B = dist O C / dist O D ∧
      dist O A / dist O B = dist A C / dist B D ∧
      Similar ![A, O, C] ![B, O, D] :=
  intercept_theorem hdim₁ hdim₂ hO₁ hO₂ hpar hOn₁ hOn₂
    hA₁ hA'₁ hB₁ hB'₂ hC₂ hC'₁ hD₂ hD'₂ hAC

/-- **Section 3 (Converse to the intercept theorem)**: If `B -ᵥ O = α • (A -ᵥ O)` and
`D -ᵥ O = α • (C -ᵥ O)` with `α ≠ 0`, then `line[ℝ, A, C] ∥ line[ℝ, B, D]`. -/
theorem intercept_parallel_converse {O A B C D : P} {α : ℝ} (hα : α ≠ 0)
    (hAB : B -ᵥ O = α • (A -ᵥ O)) (hCD : D -ᵥ O = α • (C -ᵥ O)) :
    line[ℝ, A, C] ∥ line[ℝ, B, D] :=
  similar_triangle_of_intercept hα hAB hCD

end Intercept

section Transversals

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

private lemma line_eq_of_mem_of_ne {X Y Z : P} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hZ : Z ∈ line[ℝ, X, Y]) :
    line[ℝ, X, Y] = line[ℝ, X, Z] := by
  refine (eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ X Y)
    (left_mem_affineSpan_pair ℝ X Z)).mpr ?_
  have hle : line[ℝ, X, Z] ≤ line[ℝ, X, Y] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ X Y) hZ
  have hdimXY : Module.finrank ℝ (line[ℝ, X, Y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hXY)
  have hdimXZ : Module.finrank ℝ (line[ℝ, X, Z]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hXZ)
  have hfin : FiniteDimensional ℝ (line[ℝ, X, Y]).direction :=
    Module.finite_of_finrank_pos (by omega)
  exact (Submodule.eq_of_le_of_finrank_eq (direction_le hle)
    (hdimXZ.trans hdimXY.symm)).symm

/-- **Section 4 (Non-transversal line through a vertex, Figure 3 right)**: A line `L` passing
through vertex `A` of a non-collinear triangle `A, B, C` cannot meet both open sides `(A, B)` and
`(A, C)`. -/
theorem non_transversal_through_vertex {A B C D E : P} {L : AffineSubspace ℝ P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hdimL : Module.finrank ℝ L.direction = 1)
    (hAL : A ∈ L) (hDL : D ∈ L) (hEL : E ∈ L)
    (hADB : Sbtw ℝ A D B) (hAEC : Sbtw ℝ A E C) : False := by
  have hAB_eq_AD : line[ℝ, A, B] = line[ℝ, A, D] :=
    line_eq_of_mem_of_ne (ne₁₂_of_not_collinear hnc) hADB.2.1.symm hADB.1.mem_affineSpan
  have hAC_eq_AE : line[ℝ, A, C] = line[ℝ, A, E] :=
    line_eq_of_mem_of_ne (ne₁₃_of_not_collinear hnc) hAEC.2.1.symm hAEC.1.mem_affineSpan
  have hfinL : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_pos (by omega)
  have hAD_eq_L : line[ℝ, A, D] = L := by
    refine (eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ A D) hAL).mpr ?_
    have hle : line[ℝ, A, D] ≤ L := affineSpan_pair_le_of_mem_of_mem hAL hDL
    have hdimAD : Module.finrank ℝ (line[ℝ, A, D]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hADB.2.1.symm)
    exact Submodule.eq_of_le_of_finrank_eq (direction_le hle) (hdimAD.trans hdimL.symm)
  have hAE_eq_L : line[ℝ, A, E] = L := by
    refine (eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ A E) hAL).mpr ?_
    have hle : line[ℝ, A, E] ≤ L := affineSpan_pair_le_of_mem_of_mem hAL hEL
    have hdimAE : Module.finrank ℝ (line[ℝ, A, E]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hAEC.2.1.symm)
    exact Submodule.eq_of_le_of_finrank_eq (direction_le hle) (hdimAE.trans hdimL.symm)
  have hC_AB : C ∈ line[ℝ, A, B] := by
    rw [hAB_eq_AD, hAD_eq_L, ← hAE_eq_L, ← hAC_eq_AE]
    exact right_mem_affineSpan_pair ℝ A C
  have hcol : Collinear ℝ ({C, A, B} : Set P) := collinear_insert_of_mem_affineSpan_pair hC_AB
  have hset : ({C, A, B} : Set P) = {A, B, C} := by ext; simp [or_left_comm, or_comm]
  exact hnc (hset ▸ hcol)

/-- **Section 4 (Non-transversal line along a side, Figure 3 middle)**: The line extending side
`AB` of a non-collinear triangle `A, B, C` cannot meet the open side `(A, C)`. -/
theorem non_transversal_along_side {A B C E : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hAEC : Sbtw ℝ A E C) :
    E ∉ line[ℝ, A, B] := by
  intro hE_AB
  have hAB_eq_AE : line[ℝ, A, B] = line[ℝ, A, E] :=
    line_eq_of_mem_of_ne (ne₁₂_of_not_collinear hnc) hAEC.2.1.symm hE_AB
  have hAC_eq_AE : line[ℝ, A, C] = line[ℝ, A, E] :=
    line_eq_of_mem_of_ne (ne₁₃_of_not_collinear hnc) hAEC.2.1.symm hAEC.1.mem_affineSpan
  have hC_AB : C ∈ line[ℝ, A, B] := by
    rw [hAB_eq_AE, ← hAC_eq_AE]
    exact right_mem_affineSpan_pair ℝ A C
  have hcol : Collinear ℝ ({C, A, B} : Set P) := collinear_insert_of_mem_affineSpan_pair hC_AB
  have hset : ({C, A, B} : Set P) = {A, B, C} := by ext; simp [or_left_comm, or_comm]
  exact hnc (hset ▸ hcol)

private lemma dist_add_dist_of_wbtw {X Y Z : P} (h : Wbtw ℝ X Y Z) :
    dist X Y + dist Y Z = dist X Z := by
  obtain ⟨t, ⟨ht0, ht1⟩, hline⟩ := h
  have hYX : Y -ᵥ X = t • (Z -ᵥ X) := by
    rw [← hline, AffineMap.lineMap_apply, vadd_vsub]
  have hZY : Z -ᵥ Y = (1 - t) • (Z -ᵥ X) := by
    have hsub : Z -ᵥ Y = (Z -ᵥ X) - (Y -ᵥ X) := (vsub_sub_vsub_cancel_right Z Y X).symm
    rw [hsub, hYX, sub_smul, one_smul]
  have hdXY : dist X Y = t * dist X Z := by
    rw [dist_comm X Y, dist_eq_norm_vsub V Y X, hYX, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0, dist_comm X Z, dist_eq_norm_vsub V Z X]
  have hdYZ : dist Y Z = (1 - t) * dist X Z := by
    rw [dist_comm Y Z, dist_eq_norm_vsub V Z Y, hZY, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1), dist_comm X Z, dist_eq_norm_vsub V Z X]
  rw [hdXY, hdYZ]
  ring

/-- **Section 4 (Transversal of a triangle, Figure 5 left)**: In a non-collinear triangle
`A, B, C`, if a line parallel to `BC` meets the open sides `(A, B)` and `(A, C)` at `D` and `E`,
then `Similar ![A, D, E] ![A, B, C]`,
`dist A D / dist A B = dist A E / dist A C = dist D E / dist B C`, and
`dist A D / dist D B = dist A E / dist E C`. -/
theorem triangle_transversal_proportional {A B C D E : P}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set P))
    (hADB : Sbtw ℝ A D B) (hAEC : Sbtw ℝ A E C)
    (hpar : line[ℝ, D, E] ∥ line[ℝ, B, C]) :
    Similar ![A, D, E] ![A, B, C] ∧
      dist A D / dist A B = dist A E / dist A C ∧
      dist A D / dist A B = dist D E / dist B C ∧
      dist A D / dist D B = dist A E / dist E C := by
  obtain ⟨hsim, hr1, hr2⟩ := triangle_transversal_similar hnc
    hADB.1.mem_affineSpan hAEC.1.mem_affineSpan hpar
  refine ⟨hsim, hr1, hr2, ?_⟩
  have hdAB : dist A B ≠ 0 := dist_ne_zero.mpr (ne₁₂_of_not_collinear hnc)
  have hdAC : dist A C ≠ 0 := dist_ne_zero.mpr (ne₁₃_of_not_collinear hnc)
  have hdDB : dist D B ≠ 0 := dist_ne_zero.mpr hADB.2.2
  have hdEC : dist E C ≠ 0 := dist_ne_zero.mpr hAEC.2.2
  have hsumAB : dist A D + dist D B = dist A B := dist_add_dist_of_wbtw hADB.1
  have hsumAC : dist A E + dist E C = dist A C := dist_add_dist_of_wbtw hAEC.1
  have hcross : dist A D * dist A C = dist A E * dist A B :=
    (div_eq_div_iff hdAB hdAC).mp hr1
  rw [← hsumAB, ← hsumAC] at hcross
  exact (div_eq_div_iff hdDB hdEC).mpr (by linarith)

end Transversals

section Applications

/-- **Section 5 (Indirect surveying measurement via Thales's intercept theorem, Figure 4)**:
In a planar right-triangle surveying configuration in `EuclideanSpace ℝ (Fin 2)` (river width or
tree/pyramid height `x > 0` at base distance `c > 0`, sighted from the origin across a parallel
reference segment of height `a > 0` at distance `b > 0`), `x = a * c / b`. -/
theorem intercept_indirect_measurement {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (hsight : (!₂[b, a] : EuclideanSpace ℝ (Fin 2)) ∈
      line[ℝ, (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), (!₂[c, x] : EuclideanSpace ℝ (Fin 2))]) :
    x = a * c / b := by
  let O : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let B₁ : EuclideanSpace ℝ (Fin 2) := !₂[b, 0]
  let P₁ : EuclideanSpace ℝ (Fin 2) := !₂[b, a]
  let B₂ : EuclideanSpace ℝ (Fin 2) := !₂[c, 0]
  let P₂ : EuclideanSpace ℝ (Fin 2) := !₂[c, x]
  have hB₂O : B₂ ≠ O := by
    intro h
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [B₂, O] at h0
    linarith
  have hP₂O : P₂ ≠ O := by
    intro h
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [P₂, O] at h0
    linarith
  have hP₁B₁ : P₁ ≠ B₁ := by
    intro h
    have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp [P₁, B₁] at h1
    linarith
  have hdim₁ : Module.finrank ℝ (line[ℝ, O, B₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hB₂O.symm)
  have hdim₂ : Module.finrank ℝ (line[ℝ, O, P₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hP₂O.symm)
  have hvec_par : B₂ -ᵥ P₂ = (x / a) • (B₁ -ᵥ P₁) := by
    ext i
    fin_cases i
    · simp [P₁, B₁, P₂, B₂]
    · simp [P₁, B₁, P₂, B₂]
      field_simp [ha.ne']
  have hpar : line[ℝ, B₁, P₁] ∥ line[ℝ, B₂, P₂] := by
    refine parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
    · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair, hvec_par]
      refine Submodule.span_singleton_eq_span_singleton.mpr ?_
      exact ⟨Units.mk0 (x / a) (div_ne_zero hx.ne' ha.ne'), rfl⟩
    · constructor
      · intro h
        have hmem : B₁ ∈ line[ℝ, B₁, P₁] := left_mem_affineSpan_pair ℝ B₁ P₁
        rw [h] at hmem
        exact False.elim (Set.notMem_empty B₁ hmem)
      · intro h
        have hmem : B₂ ∈ line[ℝ, B₂, P₂] := left_mem_affineSpan_pair ℝ B₂ P₂
        rw [h] at hmem
        exact False.elim (Set.notMem_empty B₂ hmem)
  have hOn₁ : O ∉ line[ℝ, B₁, P₁] := by
    intro hO
    have hdir : O -ᵥ B₁ ∈ (line[ℝ, B₁, P₁]).direction :=
      vsub_mem_direction hO (left_mem_affineSpan_pair ℝ B₁ P₁)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨t, ht⟩ := hdir
    have ht0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
    simp [O, B₁, P₁] at ht0
    linarith
  have hOn₂ : O ∉ line[ℝ, B₂, P₂] := by
    intro hO
    have hdir : O -ᵥ B₂ ∈ (line[ℝ, B₂, P₂]).direction :=
      vsub_mem_direction hO (left_mem_affineSpan_pair ℝ B₂ P₂)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨t, ht⟩ := hdir
    have ht0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
    simp [O, B₂, P₂] at ht0
    linarith
  have hB₁_L₁ : B₁ ∈ line[ℝ, O, B₂] := by
    have hdir : B₂ -ᵥ O ∈ (line[ℝ, O, B₂]).direction :=
      vsub_mem_direction (right_mem_affineSpan_pair ℝ O B₂) (left_mem_affineSpan_pair ℝ O B₂)
    have hmem := vadd_mem_of_mem_direction ((line[ℝ, O, B₂]).direction.smul_mem (b / c) hdir)
      (left_mem_affineSpan_pair ℝ O B₂)
    have heq : (b / c) • (B₂ -ᵥ O) +ᵥ O = B₁ := by
      ext i
      fin_cases i
      · simp [O, B₂, B₁]
        field_simp [hc.ne']
      · simp [O, B₂, B₁]
    rwa [heq] at hmem
  obtain ⟨_, hr2, _⟩ := thales_intercept_theorem hdim₁ hdim₂
    (left_mem_affineSpan_pair ℝ O B₂) (left_mem_affineSpan_pair ℝ O P₂)
    hpar hOn₁ hOn₂
    hB₁_L₁ (left_mem_affineSpan_pair ℝ B₁ P₁)
    (right_mem_affineSpan_pair ℝ O B₂) (left_mem_affineSpan_pair ℝ B₂ P₂)
    hsight (right_mem_affineSpan_pair ℝ B₁ P₁)
    (right_mem_affineSpan_pair ℝ O P₂) (right_mem_affineSpan_pair ℝ B₂ P₂)
    hP₁B₁.symm
  have hdOB₁ : dist O B₁ = b := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [O, B₁, Real.dist_eq, Real.sqrt_sq hb.le]
  have hdOB₂ : dist O B₂ = c := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [O, B₂, Real.dist_eq, Real.sqrt_sq hc.le]
  have hdB₁P₁ : dist B₁ P₁ = a := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [B₁, P₁, Real.dist_eq, Real.sqrt_sq ha.le]
  have hdB₂P₂ : dist B₂ P₂ = x := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [B₂, P₂, Real.dist_eq, Real.sqrt_sq hx.le]
  rw [hdOB₁, hdOB₂, hdB₁P₁, hdB₂P₂] at hr2
  have hcross : b * x = a * c := (div_eq_div_iff hc.ne' hx.ne').mp hr2
  exact (eq_div_iff hb.ne').mpr (by linarith)

end Applications

end Papers.arxiv_2310_06997
