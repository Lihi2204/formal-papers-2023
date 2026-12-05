module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin,
"Segre's theorem on ovals in Desarguesian projective planes", arXiv:2301.05171,
https://arxiv.org/abs/2301.05171 (Irish Math. Soc. Bull. 91 (2023) 37-47,
DOI: 10.33232/bims.0091.37.47). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.Desargues

/-!
# The Desargues Configuration and Tan's Determinant Proof (arXiv:2301.05171, Section 2)

Formalization of Section 2 of Patrick J. Browne, Steven T. Dougherty, and Padraig Ó Catháin,
*Segre's theorem on ovals in Desarguesian projective planes* (`arXiv:2301.05171`,
`Segre.tex`, lines 267–333): triangles and perspectivity from a
point, Tan's coordinate determinant proof of Desargues' theorem in `PG₂(K)`, and Example 14 over
any field with `(2 : K) ≠ 0` together with a `ZMod 3` specialization. The coordinate-free theorem
`Configuration.ofField.desargues` is provided by
`PaperLib.Combinatorics.Configuration.Desargues`.

## Main declarations

- `Papers.«arxiv-2301.05171».desargues_side_det`,
  `Papers.«arxiv-2301.05171».desargues_side_det_eq_zero_iff`: Tan's side-line determinant formula
  and vanishing equivalence.
- `Papers.«arxiv-2301.05171».desargues_axis_matrix_mulVec_ones`: nullspace witness `![1, 1, 1]`
  and determinant vanishing for Tan's intersection-point column matrix over any `[CommRing K]`.
- `Papers.«arxiv-2301.05171».desargues_theorem_standard_frame`: standard-frame Desargues theorem
  with unique side intersections `x₁₂ = [t₁:-t₂:0]`, `x₁₃ = [-t₁:0:t₃]`, `x₂₃ = [0:t₂:-t₃]`.
- `Papers.«arxiv-2301.05171».desarguesExampleP₁`, `Papers.«arxiv-2301.05171».desarguesExampleP₂`,
  `Papers.«arxiv-2301.05171».desarguesExampleP₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideP₁₂`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideP₁₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideP₂₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleQ₁`, `Papers.«arxiv-2301.05171».desarguesExampleQ₂`,
  `Papers.«arxiv-2301.05171».desarguesExampleQ₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideQ₁₂`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideQ₁₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleSideQ₂₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleInter₁₂`,
  `Papers.«arxiv-2301.05171».desarguesExampleInter₁₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleInter₂₃`,
  `Papers.«arxiv-2301.05171».desarguesExampleCenter`: vertices, side lines,
  side intersections, and center/axis of Example 14.
- `Papers.«arxiv-2301.05171».desarguesExample_sideP₁₂_mem_param`,
  `Papers.«arxiv-2301.05171».desarguesExample_sideQ₁₂_mem_param`,
  `Papers.«arxiv-2301.05171».desarguesExample_sideQ₁₂_mem_affine`,
  `Papers.«arxiv-2301.05171».desarguesExample_sideQ₁₂_param_eq_affine`: parametric side points.
- `Papers.«arxiv-2301.05171».desarguesExample_complete`,
  `Papers.«arxiv-2301.05171».isTriangle_desarguesExampleQ_iff_two_ne_zero`,
  `Papers.«arxiv-2301.05171».desarguesExample_zmodThree`: full Example 14 verification,
  `(2 : K) ≠ 0` sharpness, and `PG₂(𝔽₃)` specialization.

## Source correspondence

- `Segre.tex`, Section 2, Definition 12 (lines 281–286): `Configuration.IsTriangle`,
  `Configuration.InPerspectiveFromPoint`, `Configuration.InPerspective`.
- `Segre.tex`, Section 2, Theorem 13 (Desargues' theorem, lines 300–315):
  `Configuration.ofField.desargues`,
  `Papers.«arxiv-2301.05171».desargues_side_det`,
  `Papers.«arxiv-2301.05171».desargues_side_det_eq_zero_iff`,
  `Papers.«arxiv-2301.05171».desargues_axis_matrix_mulVec_ones`,
  `Papers.«arxiv-2301.05171».desargues_theorem_standard_frame`.
- `Segre.tex`, Section 2, Example 14 (lines 319–332): the `desarguesExample*` definitions,
  parametric line lemmas, `Papers.«arxiv-2301.05171».desarguesExample_complete`,
  `Papers.«arxiv-2301.05171».isTriangle_desarguesExampleQ_iff_two_ne_zero`, and
  `Papers.«arxiv-2301.05171».desarguesExample_zmodThree`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05171

open Configuration Configuration.ofField
open scoped LinearAlgebra.Projectivization Matrix

/-! ### Tan's Coordinate Determinant Proof of Desargues' Theorem -/

section TansDeterminantProof

/-- Determinant identity for Tan's side-line matrix (`Segre.tex`, lines 311–312): the determinant
with rows `(x₁, x₂, x₃)`, `(1 + t₁, 1, 1)`, and `(1, 1 + t₂, 1)` equals
`-(t₂ * x₁ + t₁ * x₂ - (t₁ * t₂ + t₁ + t₂) * x₃)`. -/
theorem desargues_side_det {K : Type*} [CommRing K] (x₁ x₂ x₃ t₁ t₂ : K) :
    Matrix.det (Matrix.of ![![x₁, x₂, x₃], ![1 + t₁, 1, 1], ![1, 1 + t₂, 1]]) =
      -(t₂ * x₁ + t₁ * x₂ - (t₁ * t₂ + t₁ + t₂) * x₃) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Vanishing of Tan's side-line determinant is equivalent to the linear equation
`t₂ * x₁ + t₁ * x₂ - (t₁ * t₂ + t₁ + t₂) * x₃ = 0` (`Segre.tex`, lines 311–312). -/
theorem desargues_side_det_eq_zero_iff {K : Type*} [CommRing K] (x₁ x₂ x₃ t₁ t₂ : K) :
    Matrix.det (Matrix.of ![![x₁, x₂, x₃], ![1 + t₁, 1, 1], ![1, 1 + t₂, 1]]) = 0 ↔
      t₂ * x₁ + t₁ * x₂ - (t₁ * t₂ + t₁ + t₂) * x₃ = 0 := by
  rw [desargues_side_det, neg_eq_zero]

/-- Tan's axis matrix with columns `(t₁, -t₂, 0)`, `(0, t₂, -t₃)`, `(-t₁, 0, t₃)` annihilates
`![1, 1, 1]` on the right and has determinant `0` over any `[CommRing K]` (`Segre.tex`,
lines 313–314). -/
theorem desargues_axis_matrix_mulVec_ones {K : Type*} [CommRing K] (t₁ t₂ t₃ : K) :
    (Matrix.of ![![t₁, 0, -t₁], ![-t₂, t₂, 0], ![0, -t₃, t₃]]).mulVec ![1, 1, 1] = 0 ∧
      Matrix.det (Matrix.of ![![t₁, 0, -t₁], ![-t₂, t₂, 0], ![0, -t₃, t₃]]) = 0 := by
  constructor
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma dotProduct_fin3 {K : Type*} [Field K] (u v : Fin 3 → K) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mem_mk_of_dot3 {K : Type*} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0) :
    Projectivization.mk K u hu ∈ Projectivization.mk K v hv := by
  rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3]; exact h

/-- **Desargues' theorem in the standard projective frame** (`Segre.tex`, lines 308–315): for
`p₁ = [1:0:0]`, `p₂ = [0:1:0]`, `p₃ = [0:0:1]`, center `c = [1:1:1]`, and any triangle
`s₁ = [1+t₁:1:1]`, `s₂ = [1:1+t₂:1]`, `s₃ = [1:1:1+t₃]`, the triangles `(p₁, p₂, p₃)` and
`(s₁, s₂, s₃)` are in perspective from `c`, corresponding sides are distinct, the unique
side-intersection points are `x₁₂ = [t₁:-t₂:0]`, `x₁₃ = [-t₁:0:t₃]`, `x₂₃ = [0:t₂:-t₃]`, and
`x₁₂, x₁₃, x₂₃` are collinear. -/
theorem desargues_theorem_standard_frame {K : Type*} [Field K] {t₁ t₂ t₃ : K}
    (hs : IsTriangle (ℙ K (Fin 3 → K))
      (Projectivization.mk K ![1 + t₁, 1, 1] (by intro h; simpa using congr_fun h 1))
      (Projectivization.mk K ![1, 1 + t₂, 1] (by intro h; simpa using congr_fun h 0))
      (Projectivization.mk K ![1, 1, 1 + t₃] (by intro h; simpa using congr_fun h 0))) :
    let mkPt (v : Fin 3 → K) (hv : v ≠ 0) : ℙ K (Fin 3 → K) := Projectivization.mk K v hv
    let p₁ := mkPt ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
    let p₂ := mkPt ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
    let p₃ := mkPt ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
    let c := mkPt ![1, 1, 1] (by intro h; simpa using congr_fun h 0)
    let s₁ := mkPt ![1 + t₁, 1, 1] (by intro h; simpa using congr_fun h 1)
    let s₂ := mkPt ![1, 1 + t₂, 1] (by intro h; simpa using congr_fun h 0)
    let s₃ := mkPt ![1, 1, 1 + t₃] (by intro h; simpa using congr_fun h 0)
    let lp₁₂ := mkPt ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
    let lp₁₃ := mkPt ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
    let lp₂₃ := mkPt ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
    let ls₁₂ := mkPt ![t₂, t₁, -(t₁ * t₂ + t₁ + t₂)] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) (by
          ext k; fin_cases k <;> simp [show t₁ = 0 by simpa using congr_fun h0 1,
            show t₂ = 0 by simpa using congr_fun h0 0])))
    let ls₁₃ := mkPt ![t₃, -(t₁ * t₃ + t₁ + t₃), t₁] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) (by
          ext k; fin_cases k <;> simp [show t₁ = 0 by simpa using congr_fun h0 2,
            show t₃ = 0 by simpa using congr_fun h0 0])))
    let ls₂₃ := mkPt ![-(t₂ * t₃ + t₂ + t₃), t₃, t₂] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) (by
          ext k; fin_cases k <;> simp [show t₂ = 0 by simpa using congr_fun h0 2,
            show t₃ = 0 by simpa using congr_fun h0 1])))
    let x₁₂ := mkPt ![t₁, -t₂, 0] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) (by
          ext k; fin_cases k <;> simp [show t₁ = 0 by simpa using congr_fun h0 0,
            show t₂ = 0 from neg_eq_zero.mp (by simpa using congr_fun h0 1)])))
    let x₁₃ := mkPt ![-t₁, 0, t₃] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) (by
          have ht₁ : t₁ = 0 := neg_eq_zero.mp (by simpa using congr_fun h0 0)
          ext k; fin_cases k <;> simp [ht₁, show t₃ = 0 by simpa using congr_fun h0 2])))
    let x₂₃ := mkPt ![0, t₂, -t₃] (by
      intro h0; exact hs ((collinearTriple_mk_iff_det_eq_zero _ _ _).mpr <|
        Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) (by
          ext k; fin_cases k <;> simp [show t₂ = 0 by simpa using congr_fun h0 1,
            show t₃ = 0 from neg_eq_zero.mp (by simpa using congr_fun h0 2)])))
    IsTriangle (ℙ K (Fin 3 → K)) p₁ p₂ p₃ ∧
      InPerspectiveFromPoint (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ c ∧
      (p₁ ∈ lp₁₂ ∧ p₂ ∈ lp₁₂) ∧ (p₁ ∈ lp₁₃ ∧ p₃ ∈ lp₁₃) ∧ (p₂ ∈ lp₂₃ ∧ p₃ ∈ lp₂₃) ∧
      (s₁ ∈ ls₁₂ ∧ s₂ ∈ ls₁₂) ∧ (s₁ ∈ ls₁₃ ∧ s₃ ∈ ls₁₃) ∧ (s₂ ∈ ls₂₃ ∧ s₃ ∈ ls₂₃) ∧
      lp₁₂ ≠ ls₁₂ ∧ lp₁₃ ≠ ls₁₃ ∧ lp₂₃ ≠ ls₂₃ ∧
      (∀ x, x ∈ lp₁₂ ∧ x ∈ ls₁₂ ↔ x = x₁₂) ∧
      (∀ x, x ∈ lp₁₃ ∧ x ∈ ls₁₃ ↔ x = x₁₃) ∧
      (∀ x, x ∈ lp₂₃ ∧ x ∈ ls₂₃ ↔ x = x₂₃) ∧
      CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
  intro mkPt p₁ p₂ p₃ c s₁ s₂ s₃ lp₁₂ lp₁₃ lp₂₃ ls₁₂ ls₁₃ ls₂₃ x₁₂ x₁₃ x₂₃
  let _ := ofField.projectivePlane K
  have hpersp : InPerspectiveFromPoint (ℙ K (Fin 3 → K)) p₁ p₂ p₃ s₁ s₂ s₃ c := by
    refine ⟨⟨mkPt ![0, 1, -1] (by intro h; simpa using congr_fun h 1), ?_, ?_, ?_⟩,
      ⟨mkPt ![1, 0, -1] (by intro h; simpa using congr_fun h 0), ?_, ?_, ?_⟩,
      ⟨mkPt ![1, -1, 0] (by intro h; simpa using congr_fun h 0), ?_, ?_, ?_⟩⟩ <;>
      exact mem_mk_of_dot3 _ _ (by simp)
  have hs₁₂₁ : s₁ ∈ ls₁₂ := mem_mk_of_dot3 _ _ (by
    have hdet : Matrix.det (Matrix.of ![![1 + t₁, 1, 1], ![1 + t₁, 1, 1], ![1, 1 + t₂, 1]]) = 0 :=
      Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
    have heq := (desargues_side_det_eq_zero_iff (1 + t₁) 1 1 t₁ t₂).mp hdet
    simp; linear_combination heq)
  have hs₁₂₂ : s₂ ∈ ls₁₂ := mem_mk_of_dot3 _ _ (by
    have hdet : Matrix.det (Matrix.of ![![1, 1 + t₂, 1], ![1 + t₁, 1, 1], ![1, 1 + t₂, 1]]) = 0 :=
      Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    have heq := (desargues_side_det_eq_zero_iff 1 (1 + t₂) 1 t₁ t₂).mp hdet
    simp; linear_combination heq)
  have hs₁₃₁ : s₁ ∈ ls₁₃ := mem_mk_of_dot3 _ _ (by simp; ring)
  have hs₁₃₃ : s₃ ∈ ls₁₃ := mem_mk_of_dot3 _ _ (by simp; ring)
  have hs₂₃₂ : s₂ ∈ ls₂₃ := mem_mk_of_dot3 _ _ (by simp; ring)
  have hs₂₃₃ : s₃ ∈ ls₂₃ := mem_mk_of_dot3 _ _ (by simp; ring)
  have hd₁₂ : lp₁₂ ≠ ls₁₂ := fun heq ↦ by
    have hmem : s₁ ∈ lp₁₂ := heq ▸ hs₁₂₁
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3] at hmem; simp at hmem
  have hd₁₃ : lp₁₃ ≠ ls₁₃ := fun heq ↦ by
    have hmem : s₁ ∈ lp₁₃ := heq ▸ hs₁₃₁
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3] at hmem; simp at hmem
  have hd₂₃ : lp₂₃ ≠ ls₂₃ := fun heq ↦ by
    have hmem : s₂ ∈ lp₂₃ := heq ▸ hs₂₃₂
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3] at hmem; simp at hmem
  have hx₁₂ : x₁₂ ∈ lp₁₂ ∧ x₁₂ ∈ ls₁₂ :=
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp; ring)⟩
  have hx₁₃ : x₁₃ ∈ lp₁₃ ∧ x₁₃ ∈ ls₁₃ :=
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp; ring)⟩
  have hx₂₃ : x₂₃ ∈ lp₂₃ ∧ x₂₃ ∈ ls₂₃ :=
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp; ring)⟩
  have hcol : CollinearTriple (ℙ K (Fin 3 → K)) x₁₂ x₁₃ x₂₃ := by
    refine CollinearTriple.swap₂₃ ?_
    rw [collinearTriple_mk_iff_det_eq_zero]
    let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![t₁, 0, -t₁], ![-t₂, t₂, 0], ![0, -t₃, t₃]]
    have hM_det : M.det = 0 := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mp
      ⟨![1, 1, 1], by intro h; simpa using congr_fun h 0,
        (desargues_axis_matrix_mulVec_ones t₁ t₂ t₃).1⟩
    have hMT : Mᵀ = Matrix.of ![![t₁, -t₂, 0], ![0, t₂, -t₃], ![-t₁, 0, t₃]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    simpa [hMT] using (Matrix.det_transpose M).trans hM_det
  exact ⟨isTriangle_stdBasis K, hpersp,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨mem_mk_of_dot3 _ _ (by simp), mem_mk_of_dot3 _ _ (by simp)⟩,
    ⟨hs₁₂₁, hs₁₂₂⟩, ⟨hs₁₃₁, hs₁₃₃⟩, ⟨hs₂₃₂, hs₂₃₃⟩, hd₁₂, hd₁₃, hd₂₃,
    fun x ↦ ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₁₂ hx.1 hx₁₂.1 hx.2 hx₁₂.2, fun h ↦ h ▸ hx₁₂⟩,
    fun x ↦ ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₁₃ hx.1 hx₁₃.1 hx.2 hx₁₃.2, fun h ↦ h ▸ hx₁₃⟩,
    fun x ↦ ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₂₃ hx.1 hx₂₃.1 hx.2 hx₂₃.2, fun h ↦ h ▸ hx₂₃⟩,
    hcol⟩

end TansDeterminantProof

/-! ### Section 2, Example 14 (`Segre.tex`, lines 319–332) -/

section Example14

/-- First vertex `p₁ = [1 : 0 : 0]` of the base triangle in Example 14. -/
def desarguesExampleP₁ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleP₁_def (K : Type*) [Field K] : desarguesExampleP₁ K =
    Projectivization.mk K ![1, 0, 0] (by intro h; simpa using congr_fun h 0) := rfl
/-- Second vertex `p₂ = [0 : 1 : 0]` of the base triangle in Example 14. -/
def desarguesExampleP₂ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
private lemma desarguesExampleP₂_def (K : Type*) [Field K] : desarguesExampleP₂ K =
    Projectivization.mk K ![0, 1, 0] (by intro h; simpa using congr_fun h 1) := rfl
/-- Third vertex `p₃ = [0 : 0 : 1]` of the base triangle in Example 14. -/
def desarguesExampleP₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
private lemma desarguesExampleP₃_def (K : Type*) [Field K] : desarguesExampleP₃ K =
    Projectivization.mk K ![0, 0, 1] (by intro h; simpa using congr_fun h 2) := rfl
/-- Side line `ℓ₁₂ = [0 : 0 : 1]` (`x₃ = 0`) through `p₁` and `p₂` in Example 14. -/
def desarguesExampleSideP₁₂ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 0, 1] (by intro h; simpa using congr_fun h 2)
private lemma desarguesExampleSideP₁₂_def (K : Type*) [Field K] : desarguesExampleSideP₁₂ K =
    Projectivization.mk K ![0, 0, 1] (by intro h; simpa using congr_fun h 2) := rfl
/-- Side line `ℓ₁₃ = [0 : 1 : 0]` (`x₂ = 0`) through `p₁` and `p₃` in Example 14. -/
def desarguesExampleSideP₁₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 0] (by intro h; simpa using congr_fun h 1)
private lemma desarguesExampleSideP₁₃_def (K : Type*) [Field K] : desarguesExampleSideP₁₃ K =
    Projectivization.mk K ![0, 1, 0] (by intro h; simpa using congr_fun h 1) := rfl
/-- Side line `ℓ₂₃ = [1 : 0 : 0]` (`x₁ = 0`) through `p₂` and `p₃` in Example 14. -/
def desarguesExampleSideP₂₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 0] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleSideP₂₃_def (K : Type*) [Field K] : desarguesExampleSideP₂₃ K =
    Projectivization.mk K ![1, 0, 0] (by intro h; simpa using congr_fun h 0) := rfl
/-- First vertex `P₁ = [-1 : 1 : 1]` of the perspective triangle in Example 14. -/
def desarguesExampleQ₁ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![-1, 1, 1] (by intro h; simpa using congr_fun h 1)
private lemma desarguesExampleQ₁_def (K : Type*) [Field K] : desarguesExampleQ₁ K =
    Projectivization.mk K ![-1, 1, 1] (by intro h; simpa using congr_fun h 1) := rfl
/-- Second vertex `P₂ = [1 : -1 : 1]` of the perspective triangle in Example 14. -/
def desarguesExampleQ₂ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, -1, 1] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleQ₂_def (K : Type*) [Field K] : desarguesExampleQ₂ K =
    Projectivization.mk K ![1, -1, 1] (by intro h; simpa using congr_fun h 0) := rfl
/-- Third vertex `P₃ = [1 : 1 : -1]` of the perspective triangle in Example 14. -/
def desarguesExampleQ₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 1, -1] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleQ₃_def (K : Type*) [Field K] : desarguesExampleQ₃ K =
    Projectivization.mk K ![1, 1, -1] (by intro h; simpa using congr_fun h 0) := rfl
/-- Side line `L₁₂ = [1 : 1 : 0]` (`x₁ + x₂ = 0`) through `P₁` and `P₂` in Example 14. -/
def desarguesExampleSideQ₁₂ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 1, 0] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleSideQ₁₂_def (K : Type*) [Field K] : desarguesExampleSideQ₁₂ K =
    Projectivization.mk K ![1, 1, 0] (by intro h; simpa using congr_fun h 0) := rfl
/-- Side line `L₁₃ = [1 : 0 : 1]` (`x₁ + x₃ = 0`) through `P₁` and `P₃` in Example 14. -/
def desarguesExampleSideQ₁₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 0, 1] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleSideQ₁₃_def (K : Type*) [Field K] : desarguesExampleSideQ₁₃ K =
    Projectivization.mk K ![1, 0, 1] (by intro h; simpa using congr_fun h 0) := rfl
/-- Side line `L₂₃ = [0 : 1 : 1]` (`x₂ + x₃ = 0`) through `P₂` and `P₃` in Example 14. -/
def desarguesExampleSideQ₂₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, 1] (by intro h; simpa using congr_fun h 1)
private lemma desarguesExampleSideQ₂₃_def (K : Type*) [Field K] : desarguesExampleSideQ₂₃ K =
    Projectivization.mk K ![0, 1, 1] (by intro h; simpa using congr_fun h 1) := rfl
/-- Intersection point `x₁₂ = [1 : -1 : 0]` of `ℓ₁₂` and `L₁₂` in Example 14. -/
def desarguesExampleInter₁₂ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, -1, 0] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleInter₁₂_def (K : Type*) [Field K] : desarguesExampleInter₁₂ K =
    Projectivization.mk K ![1, -1, 0] (by intro h; simpa using congr_fun h 0) := rfl
/-- Intersection point `x₁₃ = [-1 : 0 : 1]` of `ℓ₁₃` and `L₁₃` in Example 14. -/
def desarguesExampleInter₁₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![-1, 0, 1] (by intro h; simpa using congr_fun h 2)
private lemma desarguesExampleInter₁₃_def (K : Type*) [Field K] : desarguesExampleInter₁₃ K =
    Projectivization.mk K ![-1, 0, 1] (by intro h; simpa using congr_fun h 2) := rfl
/-- Intersection point `x₂₃ = [0 : 1 : -1]` of `ℓ₂₃` and `L₂₃` in Example 14. -/
def desarguesExampleInter₂₃ (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![0, 1, -1] (by intro h; simpa using congr_fun h 1)
private lemma desarguesExampleInter₂₃_def (K : Type*) [Field K] : desarguesExampleInter₂₃ K =
    Projectivization.mk K ![0, 1, -1] (by intro h; simpa using congr_fun h 1) := rfl
/-- Center of perspectivity `[1 : 1 : 1]` (also the axis line `x + y + z = 0`) in Example 14. -/
def desarguesExampleCenter (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  Projectivization.mk K ![1, 1, 1] (by intro h; simpa using congr_fun h 0)
private lemma desarguesExampleCenter_def (K : Type*) [Field K] : desarguesExampleCenter K =
    Projectivization.mk K ![1, 1, 1] (by intro h; simpa using congr_fun h 0) := rfl

/-- Every point `[1 : t : 0]` lies on the side line `ℓ₁₂ = [0 : 0 : 1]` (`Segre.tex`, line 321). -/
theorem desarguesExample_sideP₁₂_mem_param (K : Type*) [Field K] (t : K) :
    Projectivization.mk K ![1, t, 0] (by intro h; simpa using congr_fun h 0) ∈
      desarguesExampleSideP₁₂ K :=
  mem_mk_of_dot3 _ _ (by simp)

/-- Over any field with `(2 : K) ≠ 0`, every parametric point `[-1 + t : 1 - t : 1 + t]` lies on
the side line `L₁₂ = [1 : 1 : 0]` (`Segre.tex`, line 325). -/
theorem desarguesExample_sideQ₁₂_mem_param (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (t : K) :
    Projectivization.mk K ![-1 + t, 1 - t, 1 + t] (by
      intro h; exact h2 (by
        have h0 : -1 + t = 0 := congr_fun h 0
        have h2' : 1 + t = 0 := congr_fun h 2
        linear_combination h2' - h0)) ∈
      desarguesExampleSideQ₁₂ K :=
  mem_mk_of_dot3 _ _ (by simp)

/-- Every parametric point `[1 : -1 : t]` lies on the side line `L₁₂ = [1 : 1 : 0]` (`Segre.tex`,
line 325). -/
theorem desarguesExample_sideQ₁₂_mem_affine (K : Type*) [Field K] (t : K) :
    Projectivization.mk K ![1, -1, t] (by intro h; simpa using congr_fun h 0) ∈
      desarguesExampleSideQ₁₂ K :=
  mem_mk_of_dot3 _ _ (by simp)

/-- Away from `t = 1`, the two parametrizations of `L₁₂` in `Segre.tex`, line 325, agree via
`[-1 + t : 1 - t : 1 + t] = [1 : -1 : (1 + t) / (t - 1)]`. -/
theorem desarguesExample_sideQ₁₂_param_eq_affine (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    {t : K} (ht : t ≠ 1) :
    Projectivization.mk K ![-1 + t, 1 - t, 1 + t] (by
      intro h; exact h2 (by
        have h0 : -1 + t = 0 := congr_fun h 0
        have h2' : 1 + t = 0 := congr_fun h 2
        linear_combination h2' - h0)) =
      Projectivization.mk K ![1, -1, (1 + t) / (t - 1)]
        (by intro h; simpa using congr_fun h 0) := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨t - 1, ?_⟩
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  ext i
  fin_cases i
  · dsimp; ring
  · dsimp; ring
  · dsimp; field_simp [hsub]

/-- **Complete verification of Example 14** (`Segre.tex`, lines 319–332) over any field `K` with
`(2 : K) ≠ 0`: both triples form triangles in perspective from `[1:1:1]`, all side incidences
and side distinctnesses hold, the unique side intersections are `x₁₂ = [1:-1:0]`,
`x₁₃ = [-1:0:1]`, `x₂₃ = [0:1:-1]`, the column matrix of these intersections has determinant `0`,
and all three intersections lie on the axis line `[1:1:1]` (`x + y + z = 0`) and are collinear. -/
theorem desarguesExample_complete (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    IsTriangle (ℙ K (Fin 3 → K))
      (desarguesExampleP₁ K) (desarguesExampleP₂ K) (desarguesExampleP₃ K) ∧
    IsTriangle (ℙ K (Fin 3 → K))
      (desarguesExampleQ₁ K) (desarguesExampleQ₂ K) (desarguesExampleQ₃ K) ∧
    InPerspectiveFromPoint (ℙ K (Fin 3 → K))
      (desarguesExampleP₁ K) (desarguesExampleP₂ K) (desarguesExampleP₃ K)
      (desarguesExampleQ₁ K) (desarguesExampleQ₂ K) (desarguesExampleQ₃ K)
      (desarguesExampleCenter K) ∧
    (desarguesExampleP₁ K ∈ desarguesExampleSideP₁₂ K ∧
      desarguesExampleP₂ K ∈ desarguesExampleSideP₁₂ K) ∧
    (desarguesExampleP₁ K ∈ desarguesExampleSideP₁₃ K ∧
      desarguesExampleP₃ K ∈ desarguesExampleSideP₁₃ K) ∧
    (desarguesExampleP₂ K ∈ desarguesExampleSideP₂₃ K ∧
      desarguesExampleP₃ K ∈ desarguesExampleSideP₂₃ K) ∧
    (desarguesExampleQ₁ K ∈ desarguesExampleSideQ₁₂ K ∧
      desarguesExampleQ₂ K ∈ desarguesExampleSideQ₁₂ K) ∧
    (desarguesExampleQ₁ K ∈ desarguesExampleSideQ₁₃ K ∧
      desarguesExampleQ₃ K ∈ desarguesExampleSideQ₁₃ K) ∧
    (desarguesExampleQ₂ K ∈ desarguesExampleSideQ₂₃ K ∧
      desarguesExampleQ₃ K ∈ desarguesExampleSideQ₂₃ K) ∧
    desarguesExampleSideP₁₂ K ≠ desarguesExampleSideQ₁₂ K ∧
    desarguesExampleSideP₁₃ K ≠ desarguesExampleSideQ₁₃ K ∧
    desarguesExampleSideP₂₃ K ≠ desarguesExampleSideQ₂₃ K ∧
    (∀ x, x ∈ desarguesExampleSideP₁₂ K ∧ x ∈ desarguesExampleSideQ₁₂ K ↔
      x = desarguesExampleInter₁₂ K) ∧
    (∀ x, x ∈ desarguesExampleSideP₁₃ K ∧ x ∈ desarguesExampleSideQ₁₃ K ↔
      x = desarguesExampleInter₁₃ K) ∧
    (∀ x, x ∈ desarguesExampleSideP₂₃ K ∧ x ∈ desarguesExampleSideQ₂₃ K ↔
      x = desarguesExampleInter₂₃ K) ∧
    Matrix.det (Matrix.of ![![(1 : K), 0, -1], ![-1, 1, 0], ![0, -1, 1]]) = 0 ∧
    desarguesExampleInter₁₂ K ∈ desarguesExampleCenter K ∧
    desarguesExampleInter₁₃ K ∈ desarguesExampleCenter K ∧
    desarguesExampleInter₂₃ K ∈ desarguesExampleCenter K ∧
    CollinearTriple (ℙ K (Fin 3 → K))
      (desarguesExampleInter₁₂ K) (desarguesExampleInter₁₃ K) (desarguesExampleInter₂₃ K) := by
  let _ := ofField.projectivePlane K
  obtain ⟨htp, htq, hpersp, hp₁₂, hp₁₃, hp₂₃, hq₁₂, hq₁₃, hq₂₃, hd₁₂, hd₁₃, hd₂₃,
    hx₁₂, hx₁₃, hx₂₃, hx₁₂c, hx₁₃c, hx₂₃c, hcol⟩ := desargues_witness_of_two_ne_zero K h2
  refine ⟨htp, htq, hpersp, hp₁₂, hp₁₃, hp₂₃, hq₁₂, hq₁₃, hq₂₃, hd₁₂, hd₁₃, hd₂₃, ?_, ?_, ?_,
    (desargues_axis_matrix_mulVec_ones (1 : K) 1 1).2, hx₁₂c, hx₁₃c, hx₂₃c, hcol⟩
  · exact fun x ↦
      ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₁₂ hx.1 hx₁₂.1 hx.2 hx₁₂.2, fun h ↦ h ▸ hx₁₂⟩
  · exact fun x ↦
      ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₁₃ hx.1 hx₁₃.1 hx.2 hx₁₃.2, fun h ↦ h ▸ hx₁₃⟩
  · exact fun x ↦
      ⟨fun hx ↦ PartialLinear.eq_of_ne_line hd₂₃ hx.1 hx₂₃.1 hx.2 hx₂₃.2, fun h ↦ h ▸ hx₂₃⟩

/-- Sharpness of `(2 : K) ≠ 0` in Example 14: the second triple `([-1:1:1], [1:-1:1], [1:1:-1])`
forms a triangle if and only if `(2 : K) ≠ 0` (in characteristic `2`, all three points coincide
with `[1:1:1]`). -/
theorem isTriangle_desarguesExampleQ_iff_two_ne_zero (K : Type*) [Field K] :
    IsTriangle (ℙ K (Fin 3 → K))
        (desarguesExampleQ₁ K) (desarguesExampleQ₂ K) (desarguesExampleQ₃ K) ↔ (2 : K) ≠ 0 := by
  rw [desarguesExampleQ₁_def, desarguesExampleQ₂_def, desarguesExampleQ₃_def,
    isTriangle_mk_iff_det_ne_zero, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [show (-1 : K) * -1 * -1 - -1 * 1 * 1 - 1 * 1 * -1 + 1 * 1 * 1 + 1 * 1 * 1 -
    1 * -1 * 1 = 2 * 2 by ring, mul_ne_zero_iff, and_self]

/-- Finite-field specialization of Example 14 on `PG₂(𝔽₃)` (order `3`). -/
theorem desarguesExample_zmodThree :
    IsTriangle (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (desarguesExampleP₁ (ZMod 3)) (desarguesExampleP₂ (ZMod 3)) (desarguesExampleP₃ (ZMod 3)) ∧
    IsTriangle (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (desarguesExampleQ₁ (ZMod 3)) (desarguesExampleQ₂ (ZMod 3)) (desarguesExampleQ₃ (ZMod 3)) ∧
    InPerspectiveFromPoint (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (desarguesExampleP₁ (ZMod 3)) (desarguesExampleP₂ (ZMod 3)) (desarguesExampleP₃ (ZMod 3))
      (desarguesExampleQ₁ (ZMod 3)) (desarguesExampleQ₂ (ZMod 3)) (desarguesExampleQ₃ (ZMod 3))
      (desarguesExampleCenter (ZMod 3)) ∧
    desarguesExampleInter₁₂ (ZMod 3) ∈ desarguesExampleCenter (ZMod 3) ∧
    desarguesExampleInter₁₃ (ZMod 3) ∈ desarguesExampleCenter (ZMod 3) ∧
    desarguesExampleInter₂₃ (ZMod 3) ∈ desarguesExampleCenter (ZMod 3) ∧
    CollinearTriple (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (desarguesExampleInter₁₂ (ZMod 3))
      (desarguesExampleInter₁₃ (ZMod 3))
      (desarguesExampleInter₂₃ (ZMod 3)) := by
  obtain ⟨htp, htq, hpersp, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hx₁, hx₂, hx₃, hcol⟩ := desarguesExample_complete (ZMod 3) (by decide)
  exact ⟨htp, htq, hpersp, hx₁, hx₂, hx₃, hcol⟩

end Example14

end Papers.arxiv_2301_05171

end
