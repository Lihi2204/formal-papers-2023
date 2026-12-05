module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.Defs
public import Papers.arxiv_2310_08919.QuadraticConicDefs
import Mathlib.Geometry.Euclidean.PerpBisector
import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Construction of a Conic Section from Five Points: Parallel Chords via Pascal's Theorem

This module formalizes the parallel-chord constructions from Subsection 5.2, Part 1
(*Construction of a conic section from five points*) of Ákos G. Horváth,
*Elementary Constructions of conic sections*, `arXiv:2310.08919v1`:

* Construction of two pairs of parallel chords `P₁P₆ ∥ P₂P₃` and `P₅Q₆ ∥ P₁P₂` from five points
  on a non-degenerate conic via Pascal's theorem (`fig:paralelchords`, lines 260–266).

## Main declarations

* `Papers.arxiv_2310_08919.parallel_chord_P6_via_pascal`: Pascal construction of the parallel
  chord `P₁P₆ ∥ P₂P₃` (`fig:paralelchords` left panel, lines 260–266).
* `Papers.arxiv_2310_08919.parallel_chord_Q6_via_pascal`: Pascal construction of the parallel
  chord `P₅Q₆ ∥ P₁P₂` (`fig:paralelchords` middle panel, lines 260–266).

## Source correspondence

* Subsection 5.2 (`hardconicconstructions_basic.tex`, lines 258–266, `fig:paralelchords`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped Matrix

public section

/-! ### Projective Conic Bridge and Line Incidence Helpers -/

private lemma det_vec3 (u v w : Fin 3 → ℝ) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

private lemma det_smul_rows (c₁ c₂ c₃ : ℝ) (v₁ v₂ v₃ : Fin 3 → ℝ) :
    Matrix.det ![c₁ • v₁, c₂ • v₂, c₃ • v₃] =
      c₁ * c₂ * c₃ * Matrix.det ![v₁, v₂, v₃] := by
  rw [det_vec3, det_vec3]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def conicMatrix (q : QuadraticConic) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![q.A, q.B / 2, q.D / 2],
    ![q.B / 2, q.C, q.E / 2],
    ![q.D / 2, q.E / 2, q.F]
  ]

private lemma conicMatrix_isSymm (q : QuadraticConic) : (conicMatrix q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conicMatrix]

private lemma conicMatrix_det (q : QuadraticConic) : (conicMatrix q).det = q.det3 / 4 := by
  rw [conicMatrix, Matrix.det_fin_three, QuadraticConic.det3_apply]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

private lemma isOnConic_conicMatrix_iff {q : QuadraticConic} {P : Plane} :
    EuclideanGeometry.IsOnConic (conicMatrix q) (EuclideanGeometry.affineToProj P) ↔
      P ∈ q.locus := by
  rw [EuclideanGeometry.isOnConic_iff, QuadraticConic.mem_locus_iff, QuadraticConic.eval_apply]
  simp only [conicMatrix, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  constructor <;> intro h <;> linarith

private lemma eval_add_smul (q : QuadraticConic) (P v : Plane) (t : ℝ) :
    q.eval (P + t • v) = q.eval P +
      t * ((2 * q.A * v 0 + q.B * v 1) * P 0 + (q.B * v 0 + 2 * q.C * v 1) * P 1 +
        (q.D * v 0 + q.E * v 1)) +
      t ^ 2 * q.asymptoteQuad v := by
  simp only [QuadraticConic.eval_apply, QuadraticConic.asymptoteQuad_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_eq_zero_of_isotropic_line {q : QuadraticConic} {A v : Plane}
    (hv : v ≠ 0) (heA : q.eval A = 0)
    (hlin : (2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
      (q.D * v 0 + q.E * v 1) = 0)
    (hquad : q.asymptoteQuad v = 0) :
    q.det3 = 0 := by
  let a : Fin 3 → ℝ := ![A 0, A 1, 1]
  let w : Fin 3 → ℝ := ![v 0, v 1, 0]
  let e : Fin 3 → ℝ := if v 1 ≠ 0 then ![1, 0, 0] else ![0, 1, 0]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a, w, e]
  have hBdet : B.det ≠ 0 := by
    by_cases hv1 : v 1 ≠ 0
    · have hd : B.det = -v 1 := by
        dsimp only [B]
        rw [Matrix.det_fin_three]
        simp [a, w, e, hv1]
      rw [hd]
      exact neg_ne_zero.mpr hv1
    · push Not at hv1
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (plane_ext h0 hv1)
      have hd : B.det = v 0 := by
        dsimp only [B]
        rw [Matrix.det_fin_three]
        simp [a, w, e, hv1]
      rw [hd]
      exact hv0
  have hBMB : (B * conicMatrix q * Bᵀ).det = 0 := by
    let α : ℝ := dotProduct a ((conicMatrix q).mulVec e)
    let β : ℝ := dotProduct w ((conicMatrix q).mulVec e)
    let γ : ℝ := dotProduct e ((conicMatrix q).mulVec e)
    have heq : B * conicMatrix q * Bᵀ =
        Matrix.of ![![0, 0, α], ![0, 0, β], ![α, β, γ]] := by
      have haa : dotProduct a ((conicMatrix q).mulVec a) = 0 := by
        rw [QuadraticConic.eval_apply] at heA
        simp only [a, conicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      have haw : dotProduct a ((conicMatrix q).mulVec w) = 0 := by
        simp only [a, w, conicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      have hww : dotProduct w ((conicMatrix q).mulVec w) = 0 := by
        rw [QuadraticConic.asymptoteQuad_apply] at hquad
        simp only [w, conicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val]
        linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [B, α, β, γ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.cons_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          conicMatrix, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at haa haw hww ⊢ <;>
        linarith
    rw [heq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    ring
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, conicMatrix_det] at hBMB
  rcases mul_eq_zero.mp hBMB with h1 | hB2
  · rcases mul_eq_zero.mp h1 with hB1 | hq4
    · exact absurd hB1 hBdet
    · linarith
  · exact absurd hB2 hBdet

private lemma asymptoteQuad_sub_ne_zero_of_isNonDegenerate {q : QuadraticConic}
    (hq : q.IsNonDegenerate) {A B : Plane} (hA : A ∈ q.locus) (hB : B ∈ q.locus)
    (hAB : A ≠ B) : q.asymptoteQuad (B - A) ≠ 0 := by
  intro hquad
  set v : Plane := B - A
  have hv : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  have heA : q.eval A = 0 := QuadraticConic.mem_locus_iff.mp hA
  have heB : q.eval (A + (1 : ℝ) • v) = 0 := by
    rw [one_smul, show A + (B - A) = B by abel]
    exact QuadraticConic.mem_locus_iff.mp hB
  rw [eval_add_smul, heA, hquad] at heB
  have hlin : (2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
      (q.D * v 0 + q.E * v 1) = 0 := by linarith
  exact (QuadraticConic.isNonDegenerate_iff q).mp hq
    (det3_eq_zero_of_isotropic_line hv heA hlin hquad)

private lemma not_mem_lineThrough_of_isNonDegenerate {q : QuadraticConic}
    (hq : q.IsNonDegenerate) {A B C : Plane}
    (hA : A ∈ q.locus) (hB : B ∈ q.locus) (hC : C ∈ q.locus)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    C ∉ lineThrough A B := by
  intro hmem
  rcases mem_lineThrough_iff.mp hmem with ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at ht
    exact hAC ht.symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_one] at ht
    exact hBC ht.symm
  set v : Plane := B - A
  have hv : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hB_eq : B = A + (1 : ℝ) • v := by simp [v]
  have hC_eq : C = A + t • v := by
    rw [ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  set lin : ℝ := (2 * q.A * v 0 + q.B * v 1) * A 0 + (q.B * v 0 + 2 * q.C * v 1) * A 1 +
    (q.D * v 0 + q.E * v 1)
  set quad : ℝ := q.asymptoteQuad v
  have heA : q.eval A = 0 := QuadraticConic.mem_locus_iff.mp hA
  have heB : lin + quad = 0 := by
    have h := QuadraticConic.mem_locus_iff.mp hB
    rw [hB_eq, eval_add_smul, heA] at h
    linarith
  have heC : t * lin + t ^ 2 * quad = 0 := by
    have h := QuadraticConic.mem_locus_iff.mp hC
    rw [hC_eq, eval_add_smul, heA] at h
    linarith
  have hquad : quad = 0 := by
    have h1 : t * (t - 1) * quad = (t * lin + t ^ 2 * quad) - t * (lin + quad) := by ring
    rw [heC, heB] at h1
    have hmul : t * (t - 1) * quad = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1' | hquad
    · rcases mul_eq_zero.mp h1' with rfl | ht1'
      · exact absurd rfl ht0
      · exact absurd (sub_eq_zero.mp ht1') ht1
    · exact hquad
  have hlin : lin = 0 := by linarith
  exact (QuadraticConic.isNonDegenerate_iff q).mp hq
    (det3_eq_zero_of_isotropic_line hv heA hlin hquad)

private lemma mem_lineThrough_iff_cross_dot_eq_zero {P Q R : Plane} (hPQ : P ≠ Q) :
    R ∈ lineThrough P Q ↔
      dotProduct (EuclideanGeometry.affineToProj P ⨯₃ EuclideanGeometry.affineToProj Q)
        (EuclideanGeometry.affineToProj R) = 0 := by
  have hdot : dotProduct (EuclideanGeometry.affineToProj P ⨯₃ EuclideanGeometry.affineToProj Q)
      (EuclideanGeometry.affineToProj R) =
      (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) := by
    simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val]
    ring
  rw [hdot, mem_lineThrough_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    ring
  · intro h
    by_cases h0 : Q 0 - P 0 ≠ 0
    · refine ⟨(R 0 - P 0) / (Q 0 - P 0), plane_ext ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]
        ring
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]
        linear_combination h
    · push Not at h0
      have h1 : Q 1 - P 1 ≠ 0 := by
        intro h1
        apply hPQ
        exact plane_ext (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h1).symm
      refine ⟨(R 1 - P 1) / (Q 1 - P 1), plane_ext ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
        linear_combination -h
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
        ring

private lemma mem_parallelLineThrough_iff_det_eq_zero {P Q S R : Plane} (hPQ : P ≠ Q) :
    R ∈ parallelLineThrough (lineThrough P Q) S ↔
      (Q 0 - P 0) * (R 1 - S 1) - (Q 1 - P 1) * (R 0 - S 0) = 0 := by
  rw [mem_parallelLineThrough_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t * (P 0 - Q 0) = R 0 - S 0 := by
      have h := congr_arg (fun x : Plane ↦ x 0) ht
      simpa [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h
    have ht1 : t * (P 1 - Q 1) = R 1 - S 1 := by
      have h := congr_arg (fun x : Plane ↦ x 1) ht
      simpa [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h
    linear_combination -(Q 0 - P 0) * ht1 + (Q 1 - P 1) * ht0
  · intro h
    by_cases h0 : Q 0 - P 0 ≠ 0
    · refine ⟨-(R 0 - S 0) / (Q 0 - P 0), plane_ext ?_ ?_⟩
      · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]
        ring
      · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h0]
        linear_combination -h
    · push Not at h0
      have h1 : Q 1 - P 1 ≠ 0 := by
        intro h1
        apply hPQ
        exact plane_ext (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h1).symm
      refine ⟨-(R 1 - S 1) / (Q 1 - P 1), plane_ext ?_ ?_⟩
      · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
        linear_combination h
      · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [h1]
        ring

private lemma eq_of_le_of_isLine {L₁ L₂ : AffineSubspace ℝ Plane}
    (hle : L₁ ≤ L₂) (h₁ : IsLine L₁) (h₂ : IsLine L₂) : L₁ = L₂ := by
  rcases h₁.nonempty with ⟨p, hp⟩
  rw [isLine_iff] at h₁ h₂
  have hdir : L₁.direction = L₂.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (h₁.trans h₂.symm)
  ext x
  constructor
  · exact fun hx ↦ hle hx
  · intro hx
    have hv : x -ᵥ p ∈ L₁.direction := by
      rw [hdir]
      exact AffineSubspace.vsub_mem_direction hx (hle hp)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp

private lemma lineThrough_inter_unique {L₁ L₂ : AffineSubspace ℝ Plane}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂) (hne : L₁ ≠ L₂)
    {P Q : Plane} (hP₁ : P ∈ L₁) (hP₂ : P ∈ L₂) (hQ₁ : Q ∈ L₁) (hQ₂ : Q ∈ L₂) :
    P = Q := by
  by_contra hPQ
  have hle₁ : lineThrough P Q ≤ L₁ := by
    rw [lineThrough_def]
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle₂ : lineThrough P Q ≤ L₂ := by
    rw [lineThrough_def]
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hl : IsLine (lineThrough P Q) := lineThrough_isLine hPQ
  exact hne ((eq_of_le_of_isLine hle₁ hl h₁).symm.trans (eq_of_le_of_isLine hle₂ hl h₂))

private lemma lineThrough_eq_parallelLineThrough {P Q S R : Plane}
    (hPQ : P ≠ Q) (hR : R ∈ parallelLineThrough (lineThrough P Q) S) (hSR : S ≠ R) :
    lineThrough S R = parallelLineThrough (lineThrough P Q) S := by
  refine eq_of_le_of_isLine ?_ (lineThrough_isLine hSR)
    (parallelLineThrough_isLine (lineThrough_isLine hPQ) S)
  rw [lineThrough_def]
  refine affineSpan_le.mpr ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact self_mem_parallelLineThrough _ _
  · exact hR

private lemma double_cross_eq_smul_of_mem_inter {A₁ A₂ B₁ B₂ X : Plane}
    (hA : A₁ ≠ A₂) (hB : B₁ ≠ B₂)
    (hXA : X ∈ lineThrough A₁ A₂) (hXB : X ∈ lineThrough B₁ B₂)
    (hne : lineThrough A₁ A₂ ≠ lineThrough B₁ B₂) :
    let u := (EuclideanGeometry.affineToProj A₁ ⨯₃ EuclideanGeometry.affineToProj A₂) ⨯₃
      (EuclideanGeometry.affineToProj B₁ ⨯₃ EuclideanGeometry.affineToProj B₂)
    u 2 ≠ 0 ∧ u = u 2 • EuclideanGeometry.affineToProj X := by
  intro u
  set p := EuclideanGeometry.affineToProj A₁ ⨯₃ EuclideanGeometry.affineToProj A₂
  set q := EuclideanGeometry.affineToProj B₁ ⨯₃ EuclideanGeometry.affineToProj B₂
  set x := EuclideanGeometry.affineToProj X
  have hp : dotProduct p x = 0 := (mem_lineThrough_iff_cross_dot_eq_zero hA).mp hXA
  have hq : dotProduct q x = 0 := (mem_lineThrough_iff_cross_dot_eq_zero hB).mp hXB
  have hux : u = u 2 • x := by
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta]
      have h0 : u 0 - u 2 * x 0 = p 1 * dotProduct q x - q 1 * dotProduct p x := by
        simp only [u, p, q, x, EuclideanGeometry.affineToProj_def, cross_apply, dotProduct,
          Fin.sum_univ_three, Matrix.cons_val]
        ring
      rw [hp, hq] at h0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · dsimp only [Fin.mk_one]
      have h1 : u 1 - u 2 * x 1 = q 0 * dotProduct p x - p 0 * dotProduct q x := by
        simp only [u, p, q, x, EuclideanGeometry.affineToProj_def, cross_apply, dotProduct,
          Fin.sum_univ_three, Matrix.cons_val]
        ring
      rw [hp, hq] at h1
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · simp [x, EuclideanGeometry.affineToProj_two]
  refine ⟨?_, hux⟩
  intro hu2
  have hu0 : u = 0 := by rw [hux, hu2, zero_smul]
  have hu0_0 : p 1 * q 2 - p 2 * q 1 = 0 := congr_fun hu0 0
  have hu0_1 : p 2 * q 0 - p 0 * q 2 = 0 := congr_fun hu0 1
  have hu0_2 : p 0 * q 1 - p 1 * q 0 = 0 := congr_fun hu0 2
  have hp01 : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    have h0' : A₁ 1 - A₂ 1 = 0 := by
      simpa [p, EuclideanGeometry.affineToProj_def, cross_apply] using h.1
    have h1' : A₂ 0 - A₁ 0 = 0 := by
      simpa [p, EuclideanGeometry.affineToProj_def, cross_apply] using h.2
    exact plane_ext (sub_eq_zero.mp h1').symm (sub_eq_zero.mp h0')
  have hq01 : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hB
    have h0' : B₁ 1 - B₂ 1 = 0 := by
      simpa [q, EuclideanGeometry.affineToProj_def, cross_apply] using h.1
    have h1' : B₂ 0 - B₁ 0 = 0 := by
      simpa [q, EuclideanGeometry.affineToProj_def, cross_apply] using h.2
    exact plane_ext (sub_eq_zero.mp h1').symm (sub_eq_zero.mp h0')
  apply hne
  ext R
  rw [mem_lineThrough_iff_cross_dot_eq_zero hA, mem_lineThrough_iff_cross_dot_eq_zero hB]
  set r := EuclideanGeometry.affineToProj R
  have hid0 : p 0 * dotProduct q r - q 0 * dotProduct p r =
      (p 0 * q 1 - p 1 * q 0) * r 1 - (p 2 * q 0 - p 0 * q 2) * r 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hid1 : p 1 * dotProduct q r - q 1 * dotProduct p r =
      -(p 0 * q 1 - p 1 * q 0) * r 0 + (p 1 * q 2 - p 2 * q 1) * r 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  rw [hu0_2, hu0_1] at hid0
  rw [hu0_2, hu0_0] at hid1
  constructor
  · intro hpr
    have hp0_mul : p 0 * dotProduct q r = 0 := by
      rw [hpr, mul_zero, sub_zero] at hid0
      linarith
    have hp1_mul : p 1 * dotProduct q r = 0 := by
      rw [hpr, mul_zero, sub_zero] at hid1
      linarith
    rcases hp01 with hp0 | hp1
    · exact (mul_eq_zero.mp hp0_mul).resolve_left hp0
    · exact (mul_eq_zero.mp hp1_mul).resolve_left hp1
  · intro hqr
    have hq0_mul : q 0 * dotProduct p r = 0 := by
      rw [hqr, mul_zero, zero_sub] at hid0
      linarith
    have hq1_mul : q 1 * dotProduct p r = 0 := by
      rw [hqr, mul_zero, zero_sub] at hid1
      linarith
    rcases hq01 with hq0 | hq1
    · exact (mul_eq_zero.mp hq0_mul).resolve_left hq0
    · exact (mul_eq_zero.mp hq1_mul).resolve_left hq1

private lemma disjoint_parallelLineThrough_of_not_mem {P Q S : Plane}
    (hPQ : P ≠ Q) (hS : S ∉ lineThrough P Q) (R : Plane) :
    ¬ (R ∈ parallelLineThrough (lineThrough P Q) S ∧ R ∈ lineThrough P Q) := by
  rintro ⟨hRpar, hRline⟩
  have h1 := (mem_parallelLineThrough_iff_det_eq_zero hPQ).mp hRpar
  have h2 := (mem_lineThrough_iff_cross_dot_eq_zero hPQ).mp hRline
  simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val] at h2
  apply hS
  rw [mem_lineThrough_iff_cross_dot_eq_zero hPQ]
  simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val]
  linarith

private lemma mem_lineThrough_of_det_affineToProj_eq_zero {X Y Z : Plane}
    (hXY : X ≠ Y)
    (hdet : Matrix.det ![EuclideanGeometry.affineToProj X,
      EuclideanGeometry.affineToProj Z, EuclideanGeometry.affineToProj Y] = 0) :
    Z ∈ lineThrough X Y := by
  rw [mem_lineThrough_iff_cross_dot_eq_zero hXY]
  simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val, det_vec3] at hdet ⊢
  linarith

private lemma exists_second_root_on_parallelLine {q : QuadraticConic}
    {S D₁ D₂ : Plane} (hS : S ∈ q.locus) (hD : D₁ ≠ D₂)
    (hasymp : q.asymptoteQuad (D₂ - D₁) ≠ 0)
    (htan : (2 * q.A * S 0 + q.B * S 1 + q.D) * (D₂ - D₁) 0 +
      (q.B * S 0 + 2 * q.C * S 1 + q.E) * (D₂ - D₁) 1 ≠ 0) :
    ∃ R : Plane, R ∈ q.locus ∧ R ≠ S ∧ R ∈ parallelLineThrough (lineThrough D₁ D₂) S := by
  set v : Plane := D₂ - D₁
  set lin : ℝ := (2 * q.A * S 0 + q.B * S 1 + q.D) * v 0 +
    (q.B * S 0 + 2 * q.C * S 1 + q.E) * v 1
  set t : ℝ := -lin / q.asymptoteQuad v
  refine ⟨S + t • v, ?_, ?_, ?_⟩
  · rw [QuadraticConic.mem_locus_iff, eval_add_smul, QuadraticConic.mem_locus_iff.mp hS]
    have hlin_eq : (2 * q.A * v 0 + q.B * v 1) * S 0 + (q.B * v 0 + 2 * q.C * v 1) * S 1 +
        (q.D * v 0 + q.E * v 1) = lin := by
      simp only [lin]
      ring
    rw [hlin_eq]
    dsimp only [t]
    field_simp [hasymp]
    ring
  · intro h
    have : t • v = 0 := sub_eq_zero.mp (by simpa using h)
    rcases smul_eq_zero.mp this with ht0 | hv0
    · exact div_ne_zero (neg_ne_zero.mpr htan) hasymp ht0
    · exact sub_ne_zero.mpr hD.symm hv0
  · rw [mem_parallelLineThrough_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    dsimp only [v]
    rw [vsub_eq_sub]
    ext <;> simp <;> ring

private lemma pascal_conic_det_zero {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {P₁ P₂ P₃ P₄ P₅ P₆ : Plane}
    (hP₁ : P₁ ∈ q.locus) (hP₂ : P₂ ∈ q.locus) (hP₃ : P₃ ∈ q.locus)
    (hP₄ : P₄ ∈ q.locus) (hP₅ : P₅ ∈ q.locus) (hP₆ : P₆ ∈ q.locus) :
    Matrix.det ![
      (EuclideanGeometry.affineToProj P₁ ⨯₃ EuclideanGeometry.affineToProj P₂) ⨯₃
        (EuclideanGeometry.affineToProj P₄ ⨯₃ EuclideanGeometry.affineToProj P₅),
      (EuclideanGeometry.affineToProj P₂ ⨯₃ EuclideanGeometry.affineToProj P₃) ⨯₃
        (EuclideanGeometry.affineToProj P₅ ⨯₃ EuclideanGeometry.affineToProj P₆),
      (EuclideanGeometry.affineToProj P₃ ⨯₃ EuclideanGeometry.affineToProj P₄) ⨯₃
        (EuclideanGeometry.affineToProj P₆ ⨯₃ EuclideanGeometry.affineToProj P₁)] = 0 := by
  have hMdet : (conicMatrix q).det ≠ 0 := by
    rw [conicMatrix_det]
    exact div_ne_zero ((QuadraticConic.isNonDegenerate_iff q).mp hq) (by norm_num)
  exact EuclideanGeometry.pascal_theorem (two_ne_zero (α := ℝ))
    (conicMatrix_isSymm q) hMdet
    (isOnConic_conicMatrix_iff.mpr hP₁) (isOnConic_conicMatrix_iff.mpr hP₂)
    (isOnConic_conicMatrix_iff.mpr hP₃) (isOnConic_conicMatrix_iff.mpr hP₄)
    (isOnConic_conicMatrix_iff.mpr hP₅) (isOnConic_conicMatrix_iff.mpr hP₆)

private lemma pascal_eliminate_X_Y {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {P₁ P₂ P₃ P₄ P₅ P₆ X Y : Plane}
    (hP₁ : P₁ ∈ q.locus) (hP₂ : P₂ ∈ q.locus) (hP₃ : P₃ ∈ q.locus)
    (hP₄ : P₄ ∈ q.locus) (hP₅ : P₅ ∈ q.locus) (hP₆ : P₆ ∈ q.locus)
    (h₁₂ : P₁ ≠ P₂) (h₄₅ : P₄ ≠ P₅) (h₃₄ : P₃ ≠ P₄) (h₆₁ : P₆ ≠ P₁)
    (hX₁₂ : X ∈ lineThrough P₁ P₂) (hX₄₅ : X ∈ lineThrough P₄ P₅)
    (hne₁ : lineThrough P₁ P₂ ≠ lineThrough P₄ P₅)
    (hY₃₄ : Y ∈ lineThrough P₃ P₄) (hY₆₁ : Y ∈ lineThrough P₆ P₁)
    (hne₃ : lineThrough P₃ P₄ ≠ lineThrough P₆ P₁) :
    Matrix.det ![EuclideanGeometry.affineToProj X,
      (EuclideanGeometry.affineToProj P₂ ⨯₃ EuclideanGeometry.affineToProj P₃) ⨯₃
        (EuclideanGeometry.affineToProj P₅ ⨯₃ EuclideanGeometry.affineToProj P₆),
      EuclideanGeometry.affineToProj Y] = 0 := by
  obtain ⟨hc₁, hu₁⟩ := double_cross_eq_smul_of_mem_inter h₁₂ h₄₅ hX₁₂ hX₄₅ hne₁
  obtain ⟨hc₃, hu₃⟩ := double_cross_eq_smul_of_mem_inter h₃₄ h₆₁ hY₃₄ hY₆₁ hne₃
  have hpascal := pascal_conic_det_zero hq hP₁ hP₂ hP₃ hP₄ hP₅ hP₆
  set c₁ := ((EuclideanGeometry.affineToProj P₁ ⨯₃ EuclideanGeometry.affineToProj P₂) ⨯₃
    (EuclideanGeometry.affineToProj P₄ ⨯₃ EuclideanGeometry.affineToProj P₅)) 2
  set c₃ := ((EuclideanGeometry.affineToProj P₃ ⨯₃ EuclideanGeometry.affineToProj P₄) ⨯₃
    (EuclideanGeometry.affineToProj P₆ ⨯₃ EuclideanGeometry.affineToProj P₁)) 2
  set u₂ := (EuclideanGeometry.affineToProj P₂ ⨯₃ EuclideanGeometry.affineToProj P₃) ⨯₃
    (EuclideanGeometry.affineToProj P₅ ⨯₃ EuclideanGeometry.affineToProj P₆)
  rw [hu₁, hu₃] at hpascal
  have h1 : Matrix.det ![c₁ • EuclideanGeometry.affineToProj X, (1 : ℝ) • u₂,
      c₃ • EuclideanGeometry.affineToProj Y] =
      c₁ * 1 * c₃ * Matrix.det ![EuclideanGeometry.affineToProj X, u₂,
        EuclideanGeometry.affineToProj Y] :=
    det_smul_rows c₁ 1 c₃ (EuclideanGeometry.affineToProj X) u₂ (EuclideanGeometry.affineToProj Y)
  simp only [one_smul, mul_one] at h1
  rw [h1] at hpascal
  exact (mul_eq_zero.mp hpascal).resolve_left (mul_ne_zero hc₁ hc₃)

/-! ### 1. Parallel Chords via Pascal's Theorem (`fig:paralelchords`) -/

/-- **Parallel chord construction (`P₆`, left panel of `fig:paralelchords`)**:
Given five pairwise distinct points `P₁, P₂, P₃, P₄, P₅` on a non-degenerate conic `q`, let `l` be
the line through `P₁` parallel to `P₂P₃`. If `X ∈ P₁P₂ ∩ P₄P₅`, `Y ∈ P₃P₄ ∩ l`, `Z ∈ P₂P₃ ∩ XY`,
and `P₆ ∈ ZP₅ ∩ l`, then `P₆` lies on `q` and `P₁P₆` is a chord parallel to `P₂P₃`. -/
theorem parallel_chord_P6_via_pascal {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {P₁ P₂ P₃ P₄ P₅ X Y Z P₆ : Plane}
    (hP₁ : P₁ ∈ q.locus) (hP₂ : P₂ ∈ q.locus) (hP₃ : P₃ ∈ q.locus)
    (hP₄ : P₄ ∈ q.locus) (hP₅ : P₅ ∈ q.locus)
    (hdistinct : [P₁, P₂, P₃, P₄, P₅].Nodup)
    (htan : (2 * q.A * P₁ 0 + q.B * P₁ 1 + q.D) * (P₃ - P₂) 0 +
      (q.B * P₁ 0 + 2 * q.C * P₁ 1 + q.E) * (P₃ - P₂) 1 ≠ 0)
    (hX₁₂ : X ∈ lineThrough P₁ P₂) (hX₄₅ : X ∈ lineThrough P₄ P₅)
    (hY₃₄ : Y ∈ lineThrough P₃ P₄)
    (hYl : Y ∈ parallelLineThrough (lineThrough P₂ P₃) P₁)
    (hZ₂₃ : Z ∈ lineThrough P₂ P₃) (hZXY : Z ∈ lineThrough X Y)
    (hP₆Z₅ : P₆ ∈ lineThrough Z P₅)
    (hP₆l : P₆ ∈ parallelLineThrough (lineThrough P₂ P₃) P₁) :
    P₆ ∈ q.locus ∧ P₆ ≠ P₁ ∧ P₆ - P₁ ∈ (lineThrough P₂ P₃).direction := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdistinct
  rcases hdistinct with ⟨⟨h₁₂, h₁₃, h₁₄, h₁₅⟩, ⟨h₂₃, h₂₄, h₂₅⟩, ⟨h₃₄, h₃₅⟩, h₄₅, -⟩
  set l := parallelLineThrough (lineThrough P₂ P₃) P₁
  have hl_line : IsLine l := parallelLineThrough_isLine (lineThrough_isLine h₂₃) P₁
  have hP₁_not_23 : P₁ ∉ lineThrough P₂ P₃ :=
    not_mem_lineThrough_of_isNonDegenerate hq hP₂ hP₃ hP₁ h₂₃ (Ne.symm h₁₂) (Ne.symm h₁₃)
  have hP₅_not_23 : P₅ ∉ lineThrough P₂ P₃ :=
    not_mem_lineThrough_of_isNonDegenerate hq hP₂ hP₃ hP₅ h₂₃ h₂₅ h₃₅
  have hZ_not_l : Z ∉ l := fun hZl ↦
    disjoint_parallelLineThrough_of_not_mem h₂₃ hP₁_not_23 Z ⟨hZl, hZ₂₃⟩
  have hZP₅_ne_l : lineThrough Z P₅ ≠ l := fun h ↦ hZ_not_l (h ▸ left_mem_lineThrough Z P₅)
  have hZP₅_ne : Z ≠ P₅ := fun h ↦ hP₅_not_23 (h ▸ hZ₂₃)
  have hasymp : q.asymptoteQuad (P₃ - P₂) ≠ 0 :=
    asymptoteQuad_sub_ne_zero_of_isNonDegenerate hq hP₂ hP₃ h₂₃
  obtain ⟨P₆', hP₆'_locus, hP₆'_ne_P₁, hP₆'_mem_l⟩ :=
    exists_second_root_on_parallelLine hP₁ h₂₃ hasymp htan
  have hP₆'_eq : P₆' = P₆ := by
    by_cases hP₅₆' : P₅ = P₆'
    · subst hP₅₆'
      exact lineThrough_inter_unique (lineThrough_isLine hZP₅_ne) hl_line hZP₅_ne_l
        (right_mem_lineThrough Z P₅) hP₆'_mem_l hP₆Z₅ hP₆l
    · have hl_eq : lineThrough P₆' P₁ = l := by
        rw [lineThrough_def, Set.pair_comm, ← lineThrough_def]
        exact lineThrough_eq_parallelLineThrough h₂₃ hP₆'_mem_l (Ne.symm hP₆'_ne_P₁)
      have hne_12_45 : lineThrough P₁ P₂ ≠ lineThrough P₄ P₅ := fun h ↦
        not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₂ hP₄ h₁₂ h₁₄ h₂₄
          (h ▸ left_mem_lineThrough P₄ P₅)
      have hne_34_61 : lineThrough P₃ P₄ ≠ lineThrough P₆' P₁ := by
        intro h
        have hP₃_l : P₃ ∈ l := by rw [← hl_eq, ← h]; exact left_mem_lineThrough P₃ P₄
        have hP₂_l : P₂ ∈ l := by
          have hv_mem : P₂ -ᵥ P₃ ∈ l.direction := by
            have hdir_eq : l.direction = (lineThrough P₂ P₃).direction := by
              dsimp only [l]
              rw [parallelLineThrough_def, AffineSubspace.direction_mk']
            rw [hdir_eq]
            exact AffineSubspace.vsub_mem_direction
              (left_mem_lineThrough P₂ P₃) (right_mem_lineThrough P₂ P₃)
          simpa using AffineSubspace.vadd_mem_of_mem_direction hv_mem hP₃_l
        have hP₂_13 : P₂ ∈ lineThrough P₁ P₃ := by
          rw [lineThrough_eq_parallelLineThrough h₂₃ hP₃_l h₁₃]
          exact hP₂_l
        exact not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₃ hP₂ h₁₃ h₁₂ (Ne.symm h₂₃) hP₂_13
      set u₂ := (EuclideanGeometry.affineToProj P₂ ⨯₃ EuclideanGeometry.affineToProj P₃) ⨯₃
        (EuclideanGeometry.affineToProj P₅ ⨯₃ EuclideanGeometry.affineToProj P₆')
      have hdet_X_u2_Y : Matrix.det ![EuclideanGeometry.affineToProj X, u₂,
          EuclideanGeometry.affineToProj Y] = 0 :=
        pascal_eliminate_X_Y hq hP₁ hP₂ hP₃ hP₄ hP₅ hP₆'_locus h₁₂ h₄₅ h₃₄ hP₆'_ne_P₁
          hX₁₂ hX₄₅ hne_12_45 hY₃₄ (hl_eq.symm ▸ hYl) hne_34_61
      have hu₂_2 : u₂ 2 ≠ 0 := by
        intro hu₂_zero
        have hP₅_l : P₅ ∈ l := by
          rw [mem_parallelLineThrough_iff_det_eq_zero h₂₃]
          have h2 : u₂ 2 = (P₂ 1 - P₃ 1) * (P₆' 0 - P₅ 0) - (P₃ 0 - P₂ 0) * (P₅ 1 - P₆' 1) := by
            simp only [u₂, EuclideanGeometry.affineToProj_def, cross_apply, Matrix.cons_val]
            ring
          have hP₆'_det := (mem_parallelLineThrough_iff_det_eq_zero h₂₃).mp hP₆'_mem_l
          linarith
        have hP₆'_15 : P₆' ∈ lineThrough P₁ P₅ :=
          (lineThrough_eq_parallelLineThrough h₂₃ hP₅_l h₁₅).symm ▸ hP₆'_mem_l
        exact not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₅ hP₆'_locus h₁₅
          (Ne.symm hP₆'_ne_P₁) hP₅₆' hP₆'_15
      let Z' : Plane := mkPlane (u₂ 0 / u₂ 2) (u₂ 1 / u₂ 2)
      have hu₂_eq : u₂ = u₂ 2 • EuclideanGeometry.affineToProj Z' := by
        ext i; fin_cases i <;>
          simp [Z', EuclideanGeometry.affineToProj_def, mul_div_cancel₀ _ hu₂_2]
      have hZ'_23 : Z' ∈ lineThrough P₂ P₃ := by
        rw [mem_lineThrough_iff_cross_dot_eq_zero h₂₃]
        have horth : dotProduct (EuclideanGeometry.affineToProj P₂ ⨯₃
            EuclideanGeometry.affineToProj P₃) u₂ = 0 := by
          simp only [u₂, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring
        rw [hu₂_eq, dotProduct_smul, smul_eq_mul] at horth
        exact (mul_eq_zero.mp horth).resolve_left hu₂_2
      have hZ'_56 : Z' ∈ lineThrough P₅ P₆' := by
        rw [mem_lineThrough_iff_cross_dot_eq_zero hP₅₆']
        have horth : dotProduct (EuclideanGeometry.affineToProj P₅ ⨯₃
            EuclideanGeometry.affineToProj P₆') u₂ = 0 := by
          simp only [u₂, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring
        rw [hu₂_eq, dotProduct_smul, smul_eq_mul] at horth
        exact (mul_eq_zero.mp horth).resolve_left hu₂_2
      have hXY : X ≠ Y := by
        intro hXY_eq
        have hX_l : X ∈ l := hXY_eq ▸ hYl
        have hX_ne_P₁ : X ≠ P₁ := by
          intro h
          apply hP₁_not_23
          have hZ_eq_P₁ : Z = P₁ := by
            have hZXY' : Z ∈ lineThrough P₁ P₁ := by
              have h1 := hZXY
              rw [hXY_eq] at h1
              rw [← hXY_eq, h] at h1
              exact h1
            rcases mem_lineThrough_iff.mp hZXY' with ⟨t, ht⟩
            simpa [AffineMap.lineMap_apply] using ht
          exact hZ_eq_P₁ ▸ hZ₂₃
        have h12_eq_l : lineThrough P₁ P₂ = l := by
          have h1 : lineThrough P₁ X = lineThrough P₁ P₂ :=
            eq_of_le_of_isLine (by
              rw [lineThrough_def, affineSpan_le]
              intro w hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw1 | hw2
              · rw [hw1]; exact left_mem_lineThrough P₁ P₂
              · rw [hw2]; exact hX₁₂)
              (lineThrough_isLine (Ne.symm hX_ne_P₁)) (lineThrough_isLine h₁₂)
          rw [← h1]
          exact lineThrough_eq_parallelLineThrough h₂₃ hX_l (Ne.symm hX_ne_P₁)
        exact disjoint_parallelLineThrough_of_not_mem h₂₃ hP₁_not_23 P₂
          ⟨show P₂ ∈ l from h12_eq_l ▸ right_mem_lineThrough P₁ P₂, left_mem_lineThrough P₂ P₃⟩
      have hZ'_XY : Z' ∈ lineThrough X Y := by
        refine mem_lineThrough_of_det_affineToProj_eq_zero hXY ?_
        rw [hu₂_eq] at hdet_X_u2_Y
        have h1 := det_smul_rows 1 (u₂ 2) 1 (EuclideanGeometry.affineToProj X)
          (EuclideanGeometry.affineToProj Z') (EuclideanGeometry.affineToProj Y)
        simp only [one_smul, one_mul, mul_one] at h1
        rw [h1] at hdet_X_u2_Y
        exact (mul_eq_zero.mp hdet_X_u2_Y).resolve_left hu₂_2
      have h23_ne_XY : lineThrough P₂ P₃ ≠ lineThrough X Y := fun h ↦
        disjoint_parallelLineThrough_of_not_mem h₂₃ hP₁_not_23 Y
          ⟨hYl, h ▸ right_mem_lineThrough X Y⟩
      have hZ'_eq_Z : Z' = Z :=
        lineThrough_inter_unique (lineThrough_isLine h₂₃) (lineThrough_isLine hXY) h23_ne_XY
          hZ'_23 hZ'_XY hZ₂₃ hZXY
      have hZ_56 : Z ∈ lineThrough P₅ P₆' := hZ'_eq_Z ▸ hZ'_56
      have hP₆'_Z5 : P₆' ∈ lineThrough Z P₅ := by
        have h56_eq_Z5 : lineThrough Z P₅ = lineThrough P₅ P₆' :=
          eq_of_le_of_isLine (by
            rw [lineThrough_def, affineSpan_le]
            intro w hw
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with hw1 | hw2
            · rw [hw1]; exact hZ_56
            · rw [hw2]; exact left_mem_lineThrough P₅ P₆')
            (lineThrough_isLine hZP₅_ne) (lineThrough_isLine hP₅₆')
        rw [h56_eq_Z5]
        exact right_mem_lineThrough P₅ P₆'
      exact lineThrough_inter_unique (lineThrough_isLine hZP₅_ne) hl_line hZP₅_ne_l
        hP₆'_Z5 hP₆'_mem_l hP₆Z₅ hP₆l
  refine ⟨hP₆'_eq ▸ hP₆'_locus, hP₆'_eq ▸ hP₆'_ne_P₁, ?_⟩
  have hmem := hP₆l
  rw [mem_parallelLineThrough_iff, vsub_eq_sub] at hmem
  exact hmem

/-- **Parallel chord construction (`Q₆`, middle panel of `fig:paralelchords`)**:
Given five pairwise distinct points `P₁, P₂, P₃, P₄, P₅` on a non-degenerate conic `q`, let `k` be
the line through `P₅` parallel to `P₁P₂`. If `X ∈ P₁P₂ ∩ P₄P₅`, `V ∈ P₂P₃ ∩ k`, `U ∈ P₃P₄ ∩ VX`,
and `Q₆ ∈ P₁U ∩ k`, then `Q₆` lies on `q` and `P₅Q₆` is a chord parallel to `P₁P₂`. -/
theorem parallel_chord_Q6_via_pascal {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {P₁ P₂ P₃ P₄ P₅ X V U Q₆ : Plane}
    (hP₁ : P₁ ∈ q.locus) (hP₂ : P₂ ∈ q.locus) (hP₃ : P₃ ∈ q.locus)
    (hP₄ : P₄ ∈ q.locus) (hP₅ : P₅ ∈ q.locus)
    (hdistinct : [P₁, P₂, P₃, P₄, P₅].Nodup)
    (htan : (2 * q.A * P₅ 0 + q.B * P₅ 1 + q.D) * (P₂ - P₁) 0 +
      (q.B * P₅ 0 + 2 * q.C * P₅ 1 + q.E) * (P₂ - P₁) 1 ≠ 0)
    (hX₁₂ : X ∈ lineThrough P₁ P₂) (hX₄₅ : X ∈ lineThrough P₄ P₅)
    (hV₂₃ : V ∈ lineThrough P₂ P₃)
    (hVk : V ∈ parallelLineThrough (lineThrough P₁ P₂) P₅)
    (hU₃₄ : U ∈ lineThrough P₃ P₄) (hUVX : U ∈ lineThrough V X)
    (hQ₆₁U : Q₆ ∈ lineThrough P₁ U)
    (hQ₆k : Q₆ ∈ parallelLineThrough (lineThrough P₁ P₂) P₅) :
    Q₆ ∈ q.locus ∧ Q₆ ≠ P₅ ∧ Q₆ - P₅ ∈ (lineThrough P₁ P₂).direction := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdistinct
  rcases hdistinct with ⟨⟨h₁₂, h₁₃, h₁₄, h₁₅⟩, ⟨h₂₃, h₂₄, h₂₅⟩, ⟨h₃₄, h₃₅⟩, h₄₅, -⟩
  set k := parallelLineThrough (lineThrough P₁ P₂) P₅
  have hk_line : IsLine k := parallelLineThrough_isLine (lineThrough_isLine h₁₂) P₅
  have hP₅_not_12 : P₅ ∉ lineThrough P₁ P₂ :=
    not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₂ hP₅ h₁₂ h₁₅ h₂₅
  have hP₁_not_34 : P₁ ∉ lineThrough P₃ P₄ :=
    not_mem_lineThrough_of_isNonDegenerate hq hP₃ hP₄ hP₁ h₃₄ (Ne.symm h₁₃) (Ne.symm h₁₄)
  have hV_ne_X : V ≠ X := fun hVX ↦
    disjoint_parallelLineThrough_of_not_mem h₁₂ hP₅_not_12 X ⟨hVX ▸ hVk, hX₁₂⟩
  by_cases hUV : U = V
  · have h₂₃_ne_₃₄ : lineThrough P₂ P₃ ≠ lineThrough P₃ P₄ := fun h ↦
      not_mem_lineThrough_of_isNonDegenerate hq hP₂ hP₃ hP₄ h₂₃ h₂₄ h₃₄
        (h ▸ right_mem_lineThrough P₃ P₄)
    have hU_eq_P₃ : U = P₃ :=
      lineThrough_inter_unique (lineThrough_isLine h₂₃) (lineThrough_isLine h₃₄) h₂₃_ne_₃₄
        (hUV ▸ hV₂₃) hU₃₄ (right_mem_lineThrough P₂ P₃) (left_mem_lineThrough P₃ P₄)
    have hP₃_k : P₃ ∈ k := hU_eq_P₃ ▸ hUV ▸ hVk
    have h₁₃_ne_k : lineThrough P₁ P₃ ≠ k := fun h ↦
      disjoint_parallelLineThrough_of_not_mem h₁₂ hP₅_not_12 P₁
        ⟨show P₁ ∈ k from h ▸ left_mem_lineThrough P₁ P₃, left_mem_lineThrough P₁ P₂⟩
    have hQ₆_eq_P₃ : Q₆ = P₃ :=
      lineThrough_inter_unique (lineThrough_isLine h₁₃) hk_line h₁₃_ne_k
        (hU_eq_P₃ ▸ hQ₆₁U) hQ₆k (right_mem_lineThrough P₁ P₃) hP₃_k
    subst hQ₆_eq_P₃
    exact ⟨hP₃, h₃₅, mem_parallelLineThrough_iff.mp hP₃_k⟩
  · have hU_not_k : U ∉ k := by
      intro hUk
      have hVU_eq_k : lineThrough V U = k :=
        eq_of_le_of_isLine (by
          rw [lineThrough_def, affineSpan_le]
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw1 | hw2
          · rw [hw1]; exact hVk
          · rw [hw2]; exact hUk) (lineThrough_isLine (Ne.symm hUV)) hk_line
      have hVU_eq_VX : lineThrough V U = lineThrough V X :=
        eq_of_le_of_isLine (by
          rw [lineThrough_def, affineSpan_le]
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw1 | hw2
          · rw [hw1]; exact left_mem_lineThrough V X
          · rw [hw2]; exact hUVX) (lineThrough_isLine (Ne.symm hUV)) (lineThrough_isLine hV_ne_X)
      exact disjoint_parallelLineThrough_of_not_mem h₁₂ hP₅_not_12 X
        ⟨show X ∈ k from (hVU_eq_k ▸ hVU_eq_VX) ▸ right_mem_lineThrough V X, hX₁₂⟩
    have h₁U_ne_k : lineThrough P₁ U ≠ k := fun h ↦ hU_not_k (h ▸ right_mem_lineThrough P₁ U)
    have h₁U_ne : P₁ ≠ U := fun h ↦ hP₁_not_34 (h ▸ hU₃₄)
    have hasymp : q.asymptoteQuad (P₂ - P₁) ≠ 0 :=
      asymptoteQuad_sub_ne_zero_of_isNonDegenerate hq hP₁ hP₂ h₁₂
    obtain ⟨Q₆', hQ₆'_locus, hQ₆'_ne_P₅, hQ₆'_mem_k⟩ :=
      exists_second_root_on_parallelLine hP₅ h₁₂ hasymp htan
    have hQ₆'_eq : Q₆' = Q₆ := by
      by_cases hP₁₆' : P₁ = Q₆'
      · subst hP₁₆'
        exact lineThrough_inter_unique (lineThrough_isLine h₁U_ne) hk_line h₁U_ne_k
          (left_mem_lineThrough P₁ U) hQ₆'_mem_k hQ₆₁U hQ₆k
      · have hk_eq : lineThrough P₅ Q₆' = k :=
          lineThrough_eq_parallelLineThrough h₁₂ hQ₆'_mem_k (Ne.symm hQ₆'_ne_P₅)
        have hne_12_45 : lineThrough P₁ P₂ ≠ lineThrough P₄ P₅ := fun h ↦
          not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₂ hP₄ h₁₂ h₁₄ h₂₄
            (h ▸ left_mem_lineThrough P₄ P₅)
        have hne_23_56 : lineThrough P₂ P₃ ≠ lineThrough P₅ Q₆' := fun h ↦
          disjoint_parallelLineThrough_of_not_mem h₁₂ hP₅_not_12 P₂
            ⟨by
              have hP₂_56 : P₂ ∈ lineThrough P₅ Q₆' := h ▸ left_mem_lineThrough P₂ P₃
              rwa [hk_eq] at hP₂_56,
             right_mem_lineThrough P₁ P₂⟩
        obtain ⟨hc₁, hu₁⟩ := double_cross_eq_smul_of_mem_inter h₁₂ h₄₅ hX₁₂ hX₄₅ hne_12_45
        obtain ⟨hc₂, hu₂⟩ := double_cross_eq_smul_of_mem_inter h₂₃ (Ne.symm hQ₆'_ne_P₅) hV₂₃
          (hk_eq.symm ▸ hVk) hne_23_56
        have hpascal := pascal_conic_det_zero hq hP₁ hP₂ hP₃ hP₄ hP₅ hQ₆'_locus
        set u₃ := (EuclideanGeometry.affineToProj P₃ ⨯₃ EuclideanGeometry.affineToProj P₄) ⨯₃
          (EuclideanGeometry.affineToProj Q₆' ⨯₃ EuclideanGeometry.affineToProj P₁)
        have hdet_X_V_u3 : Matrix.det ![EuclideanGeometry.affineToProj X,
            EuclideanGeometry.affineToProj V, u₃] = 0 := by
          set c₁ := ((EuclideanGeometry.affineToProj P₁ ⨯₃ EuclideanGeometry.affineToProj P₂) ⨯₃
            (EuclideanGeometry.affineToProj P₄ ⨯₃ EuclideanGeometry.affineToProj P₅)) 2
          set c₂ := ((EuclideanGeometry.affineToProj P₂ ⨯₃ EuclideanGeometry.affineToProj P₃) ⨯₃
            (EuclideanGeometry.affineToProj P₅ ⨯₃ EuclideanGeometry.affineToProj Q₆')) 2
          rw [hu₁, hu₂] at hpascal
          have h1 := det_smul_rows c₁ c₂ 1
            (EuclideanGeometry.affineToProj X) (EuclideanGeometry.affineToProj V) u₃
          simp only [one_smul, mul_one] at h1
          rw [h1] at hpascal
          exact (mul_eq_zero.mp hpascal).resolve_left (mul_ne_zero hc₁ hc₂)
        have hu₃_2 : u₃ 2 ≠ 0 := by
          intro hu₃_zero
          have hpar_34_61 : (P₄ 0 - P₃ 0) * (P₁ 1 - Q₆' 1) -
              (P₄ 1 - P₃ 1) * (P₁ 0 - Q₆' 0) = 0 := by
            have h2 : u₃ 2 = (P₃ 1 - P₄ 1) * (P₁ 0 - Q₆' 0) -
                (P₄ 0 - P₃ 0) * (Q₆' 1 - P₁ 1) := by
              simp only [u₃, EuclideanGeometry.affineToProj_def, cross_apply, Matrix.cons_val]; ring
            linarith
          have hpar_VX_61 : (X 0 - V 0) * (P₁ 1 - Q₆' 1) -
              (X 1 - V 1) * (P₁ 0 - Q₆' 0) = 0 := by
            have hd : Matrix.det ![EuclideanGeometry.affineToProj X,
                EuclideanGeometry.affineToProj V, u₃] =
                u₃ 0 * (X 1 - V 1) - u₃ 1 * (X 0 - V 0) := by
              rw [det_vec3]
              simp only [EuclideanGeometry.affineToProj_def, Matrix.cons_val, hu₃_zero]; ring
            have hc_ne : (P₃ 0 * P₄ 1 - P₃ 1 * P₄ 0) +
                ((P₄ 0 - P₃ 0) * P₁ 1 - (P₄ 1 - P₃ 1) * P₁ 0) ≠ 0 := by
              intro hc0; apply hP₁_not_34
              rw [mem_lineThrough_iff_cross_dot_eq_zero h₃₄]
              simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct,
                Fin.sum_univ_three, Matrix.cons_val]; linarith
            have hid : u₃ 0 * (X 1 - V 1) - u₃ 1 * (X 0 - V 0) =
                ((P₃ 0 * P₄ 1 - P₃ 1 * P₄ 0) +
                  ((P₄ 0 - P₃ 0) * P₁ 1 - (P₄ 1 - P₃ 1) * P₁ 0)) *
                  ((X 0 - V 0) * (P₁ 1 - Q₆' 1) - (X 1 - V 1) * (P₁ 0 - Q₆' 0)) -
                ((X 0 - V 0) * P₁ 1 - (X 1 - V 1) * P₁ 0) *
                  ((P₄ 0 - P₃ 0) * (P₁ 1 - Q₆' 1) - (P₄ 1 - P₃ 1) * (P₁ 0 - Q₆' 0)) := by
              simp only [u₃, EuclideanGeometry.affineToProj_def, cross_apply, Matrix.cons_val]; ring
            rw [hd, hid, hpar_34_61, mul_zero, sub_zero] at hdet_X_V_u3
            exact (mul_eq_zero.mp hdet_X_V_u3).resolve_left hc_ne
          have hX_34 : X ∈ lineThrough P₃ P₄ := by
            rw [mem_lineThrough_iff_cross_dot_eq_zero h₃₄]
            have hU34 := (mem_lineThrough_iff_cross_dot_eq_zero h₃₄).mp hU₃₄
            have hUVX' := (mem_lineThrough_iff_cross_dot_eq_zero hV_ne_X).mp hUVX
            simp only [EuclideanGeometry.affineToProj_def, cross_apply, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val] at hU34 hUVX' ⊢
            have hU34_det : (P₄ 0 - P₃ 0) * (U 1 - P₃ 1) - (P₄ 1 - P₃ 1) * (U 0 - P₃ 0) = 0 := by
              linarith
            have hUVX_det : (X 0 - V 0) * (U 1 - V 1) - (X 1 - V 1) * (U 0 - V 0) = 0 := by
              linarith
            have hpar_XU_61 : (X 0 - U 0) * (P₁ 1 - Q₆' 1) -
                (X 1 - U 1) * (P₁ 0 - Q₆' 0) = 0 := by
              by_cases hVX0 : X 0 - V 0 ≠ 0
              · apply mul_left_cancel₀ hVX0
                linear_combination (X 0 - U 0) * hpar_VX_61 + (P₁ 0 - Q₆' 0) * hUVX_det
              · push Not at hVX0
                have hVX1 : X 1 - V 1 ≠ 0 := fun h ↦
                  hV_ne_X (plane_ext (sub_eq_zero.mp hVX0).symm (sub_eq_zero.mp h).symm)
                apply mul_left_cancel₀ hVX1
                linear_combination (X 1 - U 1) * hpar_VX_61 + (P₁ 1 - Q₆' 1) * hUVX_det
            by_cases h0 : P₁ 0 - Q₆' 0 ≠ 0
            · have h1 : (P₄ 0 - P₃ 0) * (X 1 - U 1) - (P₄ 1 - P₃ 1) * (X 0 - U 0) = 0 := by
                apply mul_left_cancel₀ h0
                linear_combination (X 0 - U 0) * hpar_34_61 - (P₄ 0 - P₃ 0) * hpar_XU_61
              linear_combination hU34_det + h1
            · push Not at h0
              have h1 : P₁ 1 - Q₆' 1 ≠ 0 := fun h1 ↦
                hP₁₆' (plane_ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1))
              have h2 : (P₄ 0 - P₃ 0) * (X 1 - U 1) - (P₄ 1 - P₃ 1) * (X 0 - U 0) = 0 := by
                apply mul_left_cancel₀ h1
                linear_combination (X 1 - U 1) * hpar_34_61 - (P₄ 1 - P₃ 1) * hpar_XU_61
              linear_combination hU34_det + h2
          have h34_ne_45 : lineThrough P₃ P₄ ≠ lineThrough P₄ P₅ := fun h ↦
            not_mem_lineThrough_of_isNonDegenerate hq hP₃ hP₄ hP₅ h₃₄ h₃₅ h₄₅
              (h ▸ right_mem_lineThrough P₄ P₅)
          have hX_eq_P₄ : X = P₄ :=
            lineThrough_inter_unique (lineThrough_isLine h₃₄) (lineThrough_isLine h₄₅) h34_ne_45
              hX_34 hX₄₅ (right_mem_lineThrough P₃ P₄) (left_mem_lineThrough P₄ P₅)
          exact not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₂ hP₄ h₁₂ h₁₄ h₂₄ (hX_eq_P₄ ▸ hX₁₂)
        let U' : Plane := mkPlane (u₃ 0 / u₃ 2) (u₃ 1 / u₃ 2)
        have hu₃_eq : u₃ = u₃ 2 • EuclideanGeometry.affineToProj U' := by
          ext i; fin_cases i <;>
            simp [U', EuclideanGeometry.affineToProj_def, mul_div_cancel₀ _ hu₃_2]
        have hU'_34 : U' ∈ lineThrough P₃ P₄ := by
          rw [mem_lineThrough_iff_cross_dot_eq_zero h₃₄]
          have horth : dotProduct (EuclideanGeometry.affineToProj P₃ ⨯₃
              EuclideanGeometry.affineToProj P₄) u₃ = 0 := by
            simp only [u₃, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring
          rw [hu₃_eq, dotProduct_smul, smul_eq_mul] at horth
          exact (mul_eq_zero.mp horth).resolve_left hu₃_2
        have hU'_61 : U' ∈ lineThrough Q₆' P₁ := by
          rw [mem_lineThrough_iff_cross_dot_eq_zero (Ne.symm hP₁₆')]
          have horth : dotProduct (EuclideanGeometry.affineToProj Q₆' ⨯₃
              EuclideanGeometry.affineToProj P₁) u₃ = 0 := by
            simp only [u₃, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring
          rw [hu₃_eq, dotProduct_smul, smul_eq_mul] at horth
          exact (mul_eq_zero.mp horth).resolve_left hu₃_2
        have hU'_VX : U' ∈ lineThrough V X := by
          refine mem_lineThrough_of_det_affineToProj_eq_zero hV_ne_X ?_
          rw [hu₃_eq] at hdet_X_V_u3
          have h1 := det_smul_rows 1 1 (u₃ 2) (EuclideanGeometry.affineToProj X)
            (EuclideanGeometry.affineToProj V) (EuclideanGeometry.affineToProj U')
          simp only [one_smul, one_mul, mul_one] at h1
          rw [h1] at hdet_X_V_u3
          have h2 : Matrix.det ![EuclideanGeometry.affineToProj V,
              EuclideanGeometry.affineToProj U', EuclideanGeometry.affineToProj X] =
              Matrix.det ![EuclideanGeometry.affineToProj X,
                EuclideanGeometry.affineToProj V, EuclideanGeometry.affineToProj U'] := by
            rw [det_vec3, det_vec3]; ring
          rw [h2]
          exact (mul_eq_zero.mp hdet_X_V_u3).resolve_left hu₃_2
        have h34_ne_VX : lineThrough P₃ P₄ ≠ lineThrough V X := by
          intro h
          have hX_34 : X ∈ lineThrough P₃ P₄ := h ▸ right_mem_lineThrough V X
          have h34_ne_45 : lineThrough P₃ P₄ ≠ lineThrough P₄ P₅ := fun h' ↦
            not_mem_lineThrough_of_isNonDegenerate hq hP₃ hP₄ hP₅ h₃₄ h₃₅ h₄₅
              (h' ▸ right_mem_lineThrough P₄ P₅)
          have hX_eq_P₄ : X = P₄ :=
            lineThrough_inter_unique (lineThrough_isLine h₃₄) (lineThrough_isLine h₄₅) h34_ne_45
              hX_34 hX₄₅ (right_mem_lineThrough P₃ P₄) (left_mem_lineThrough P₄ P₅)
          exact not_mem_lineThrough_of_isNonDegenerate hq hP₁ hP₂ hP₄ h₁₂ h₁₄ h₂₄ (hX_eq_P₄ ▸ hX₁₂)
        have hU'_eq_U : U' = U :=
          lineThrough_inter_unique (lineThrough_isLine h₃₄) (lineThrough_isLine hV_ne_X) h34_ne_VX
            hU'_34 hU'_VX hU₃₄ hUVX
        have hU_61 : U ∈ lineThrough Q₆' P₁ := hU'_eq_U ▸ hU'_61
        have hQ₆'_1U : Q₆' ∈ lineThrough P₁ U := by
          have h1U_eq_61 : lineThrough P₁ U = lineThrough Q₆' P₁ :=
            eq_of_le_of_isLine (by
              rw [lineThrough_def, affineSpan_le]
              intro w hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw1 | hw2
              · rw [hw1]; exact right_mem_lineThrough Q₆' P₁
              · rw [hw2]; exact hU_61) (lineThrough_isLine h₁U_ne)
              (lineThrough_isLine (Ne.symm hP₁₆'))
          rw [h1U_eq_61]
          exact left_mem_lineThrough Q₆' P₁
        exact lineThrough_inter_unique (lineThrough_isLine h₁U_ne) hk_line h₁U_ne_k
          hQ₆'_1U hQ₆'_mem_k hQ₆₁U hQ₆k
    refine ⟨hQ₆'_eq ▸ hQ₆'_locus, hQ₆'_eq ▸ hQ₆'_ne_P₅, ?_⟩
    have hmem := hQ₆k
    rw [mem_parallelLineThrough_iff, vsub_eq_sub] at hmem
    exact hmem

/-! ### 2. Concrete Non-Vacuity Witnesses -/

private lemma mkPlane_mem_lineThrough_rat {x₁ y₁ x₂ y₂ x y : ℝ} (t : ℝ)
    (hx : x = x₁ + t * (x₂ - x₁)) (hy : y = y₁ + t * (y₂ - y₁)) :
    mkPlane x y ∈ lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂) := by
  rw [mem_lineThrough_iff]
  refine ⟨t, ?_⟩
  rw [AffineMap.lineMap_apply]
  ext <;> simp [hx, hy] <;> ring

private lemma mkPlane_ne_of_zero {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ :=
  fun heq ↦ h (by simpa using congrArg (fun p ↦ p 0) heq)

private lemma mkPlane_ne_of_one {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ :=
  fun heq ↦ h (by simpa using congrArg (fun p ↦ p 1) heq)

/-- Concrete non-vacuity witness for `parallel_chord_P6_via_pascal` on the unit circle
`x^2 + y^2 - 1 = 0` with five rational points `P₁ = (-4/5, 3/5)`, `P₂ = (-3/5, 4/5)`,
`P₃ = (3/5, 4/5)`, `P₄ = (1, 0)`, `P₅ = (-3/5, -4/5)`. -/
theorem parallel_chord_P6_via_pascal_nonvacuous :
    ∃ (q : QuadraticConic) (P₁ P₂ P₃ P₄ P₅ X Y Z P₆ : Plane),
      q.IsNonDegenerate ∧
      P₁ ∈ q.locus ∧ P₂ ∈ q.locus ∧ P₃ ∈ q.locus ∧ P₄ ∈ q.locus ∧ P₅ ∈ q.locus ∧
      [P₁, P₂, P₃, P₄, P₅].Nodup ∧
      (2 * q.A * P₁ 0 + q.B * P₁ 1 + q.D) * (P₃ - P₂) 0 +
        (q.B * P₁ 0 + 2 * q.C * P₁ 1 + q.E) * (P₃ - P₂) 1 ≠ 0 ∧
      X ∈ lineThrough P₁ P₂ ∧ X ∈ lineThrough P₄ P₅ ∧
      Y ∈ lineThrough P₃ P₄ ∧
      Y ∈ parallelLineThrough (lineThrough P₂ P₃) P₁ ∧
      Z ∈ lineThrough P₂ P₃ ∧ Z ∈ lineThrough X Y ∧
      P₆ ∈ lineThrough Z P₅ ∧
      P₆ ∈ parallelLineThrough (lineThrough P₂ P₃) P₁ := by
  let q : QuadraticConic := ⟨1, 0, 1, 0, 0, -1⟩
  let P₁ : Plane := mkPlane (-4 / 5) (3 / 5)
  let P₂ : Plane := mkPlane (-3 / 5) (4 / 5)
  let P₃ : Plane := mkPlane (3 / 5) (4 / 5)
  let P₄ : Plane := mkPlane 1 0
  let P₅ : Plane := mkPlane (-3 / 5) (-4 / 5)
  let X : Plane := mkPlane (-19 / 5) (-12 / 5)
  let Y : Plane := mkPlane (7 / 10) (3 / 5)
  let Z : Plane := mkPlane 1 (4 / 5)
  let P₆ : Plane := mkPlane (4 / 5) (3 / 5)
  have hq : q.IsNonDegenerate := by
    rw [QuadraticConic.isNonDegenerate_iff, QuadraticConic.det3_apply]; norm_num [q]
  have hnodup : [P₁, P₂, P₃, P₄, P₅].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num),
      mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num)⟩,
      ⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num),
      mkPlane_ne_of_one (by norm_num)⟩,
      ⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num)⟩,
      mkPlane_ne_of_zero (by norm_num)⟩
  have hpar_mem : ∀ x₀ y₀ x₁ y₁ x₂ y₂ x y : ℝ,
      (∃ t : ℝ, x - x₀ = t * (x₂ - x₁) ∧ y - y₀ = t * (y₂ - y₁)) →
      mkPlane x y ∈ parallelLineThrough (lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂))
        (mkPlane x₀ y₀) := by
    rintro x₀ y₀ x₁ y₁ x₂ y₂ x y ⟨t, hx, hy⟩
    rw [mem_parallelLineThrough_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub]
    ext <;> simp [hx, hy] <;> ring
  exact ⟨q, P₁, P₂, P₃, P₄, P₅, X, Y, Z, P₆, hq,
    by simp [q, P₁]; norm_num, by simp [q, P₂]; norm_num, by simp [q, P₃]; norm_num,
    by norm_num [q, P₄], by simp [q, P₅]; norm_num, hnodup,
    by simp [q, P₁, P₂, P₃]; norm_num,
    mkPlane_mem_lineThrough_rat (-15) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat 3 (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (1 / 4) (by norm_num) (by norm_num),
    hpar_mem _ _ _ _ _ _ _ _ ⟨5 / 4, by norm_num, by norm_num⟩,
    mkPlane_mem_lineThrough_rat (4 / 3) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (16 / 15) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (1 / 8) (by norm_num) (by norm_num),
    hpar_mem _ _ _ _ _ _ _ _ ⟨4 / 3, by norm_num, by norm_num⟩⟩

/-- Concrete non-vacuity witness for `parallel_chord_Q6_via_pascal` on the same unit circle
`x^2 + y^2 - 1 = 0` and five rational points. -/
theorem parallel_chord_Q6_via_pascal_nonvacuous :
    ∃ (q : QuadraticConic) (P₁ P₂ P₃ P₄ P₅ X V U Q₆ : Plane),
      q.IsNonDegenerate ∧
      P₁ ∈ q.locus ∧ P₂ ∈ q.locus ∧ P₃ ∈ q.locus ∧ P₄ ∈ q.locus ∧ P₅ ∈ q.locus ∧
      [P₁, P₂, P₃, P₄, P₅].Nodup ∧
      (2 * q.A * P₅ 0 + q.B * P₅ 1 + q.D) * (P₂ - P₁) 0 +
        (q.B * P₅ 0 + 2 * q.C * P₅ 1 + q.E) * (P₂ - P₁) 1 ≠ 0 ∧
      X ∈ lineThrough P₁ P₂ ∧ X ∈ lineThrough P₄ P₅ ∧
      V ∈ lineThrough P₂ P₃ ∧
      V ∈ parallelLineThrough (lineThrough P₁ P₂) P₅ ∧
      U ∈ lineThrough P₃ P₄ ∧ U ∈ lineThrough V X ∧
      Q₆ ∈ lineThrough P₁ U ∧
      Q₆ ∈ parallelLineThrough (lineThrough P₁ P₂) P₅ := by
  let q : QuadraticConic := ⟨1, 0, 1, 0, 0, -1⟩
  let P₁ : Plane := mkPlane (-4 / 5) (3 / 5)
  let P₂ : Plane := mkPlane (-3 / 5) (4 / 5)
  let P₃ : Plane := mkPlane (3 / 5) (4 / 5)
  let P₄ : Plane := mkPlane 1 0
  let P₅ : Plane := mkPlane (-3 / 5) (-4 / 5)
  let X : Plane := mkPlane (-19 / 5) (-12 / 5)
  let V : Plane := mkPlane 1 (4 / 5)
  let U : Plane := mkPlane (7 / 10) (3 / 5)
  let Q₆ : Plane := mkPlane (4 / 5) (3 / 5)
  have hq : q.IsNonDegenerate := by
    rw [QuadraticConic.isNonDegenerate_iff, QuadraticConic.det3_apply]; norm_num [q]
  have hnodup : [P₁, P₂, P₃, P₄, P₅].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num),
      mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num)⟩,
      ⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num),
      mkPlane_ne_of_one (by norm_num)⟩,
      ⟨mkPlane_ne_of_zero (by norm_num), mkPlane_ne_of_zero (by norm_num)⟩,
      mkPlane_ne_of_zero (by norm_num)⟩
  have hpar_mem : ∀ x₀ y₀ x₁ y₁ x₂ y₂ x y : ℝ,
      (∃ t : ℝ, x - x₀ = t * (x₂ - x₁) ∧ y - y₀ = t * (y₂ - y₁)) →
      mkPlane x y ∈ parallelLineThrough (lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂))
        (mkPlane x₀ y₀) := by
    rintro x₀ y₀ x₁ y₁ x₂ y₂ x y ⟨t, hx, hy⟩
    rw [mem_parallelLineThrough_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub]
    ext <;> simp [hx, hy] <;> ring
  exact ⟨q, P₁, P₂, P₃, P₄, P₅, X, V, U, Q₆, hq,
    by simp [q, P₁]; norm_num, by simp [q, P₂]; norm_num, by simp [q, P₃]; norm_num,
    by norm_num [q, P₄], by simp [q, P₅]; norm_num, hnodup,
    by simp [q, P₅, P₁, P₂]; norm_num,
    mkPlane_mem_lineThrough_rat (-15) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat 3 (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (4 / 3) (by norm_num) (by norm_num),
    hpar_mem _ _ _ _ _ _ _ _ ⟨8, by norm_num, by norm_num⟩,
    mkPlane_mem_lineThrough_rat (1 / 4) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (1 / 16) (by norm_num) (by norm_num),
    mkPlane_mem_lineThrough_rat (16 / 15) (by norm_num) (by norm_num),
    hpar_mem _ _ _ _ _ _ _ _ ⟨7, by norm_num, by norm_num⟩⟩

end

end Papers.arxiv_2310_08919
