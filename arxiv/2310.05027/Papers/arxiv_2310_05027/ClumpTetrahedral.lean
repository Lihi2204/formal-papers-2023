module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Ostanin, Vasileios Angelidakis, Timo
   Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart, "Rigid Clumps in the MercuryDPM
   Particle Dynamics Code", arXiv:2310.05027, https://arxiv.org/abs/2310.05027. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import PaperLib.Dynamics.RigidBody.TetrahedralInertia

/-!
# Rigid Clumps: Tetrahedral Mesh Summation and Tonon's Inertia Formula

Lean 4 formalization of the tetrahedral mesh inertia theory (Section 3.3.3, `(eq11)`–`(eq23)`)
from Ostanin et al., *Rigid Clumps in the MercuryDPM Particle Dynamics Code*
(`arXiv:2310.05027`):

1. **Tetrahedral summation & Tonon's inertia tensor (`(eq11)`–`(eq23)`)**: bridges to
   `Dynamics.tetCentroid`, `Dynamics.tetDet4x4`, `Dynamics.tetSignedVolDet`,
   `Dynamics.surfaceSignedVolume`, `Dynamics.surfaceSignedFirstMoment`, and
   `Dynamics.surfaceSignedInertiaTensor`; explicit expanded matrix `tononDirectInertia` matching
   `Dynamics.tononInertiaMatrix` and Lebesgue integrals over affine $3$-simplices; repaired
   normalized surface center of mass `surfaceCOM` with apex-independence, translation
   equivariance, single-tetrahedron / continuous-simplex match, closed-surface Steiner identity,
   nested-cavity subtraction, double-sweep cancellation, and verification of the Tonon (2004)
   $b' \leftrightarrow c'$ bugfix on an asymmetric simplex.
2. **Errata witnesses**: compiling nondegenerate counterexamples documenting the two Section 3.3.3
   source discrepancies below.

## Main declarations

- **Sec. 3.3.3 definitions & bridges**: `surfaceCOM`, `surfaceCOM_def`, `surfaceCOM_apply`,
  `surfaceMass`, `surfaceMass_def`, `tononDirectInertia`, `tononDirectInertia_def`,
  `tononDirectInertia_apply`, `tononDirectInertia_eq_tononInertiaMatrix`, `tetVolDet_pos_iff`,
  `tononComponents_eq_integral`, `tononDirectInertia_eq_setInertiaTensor`, `surfaceCOM_eq`,
  `surfaceSignedVolume_add_const`, `surfaceSignedFirstMoment_add_const`, `surfaceCOM_add_const`,
  `surfaceCOM_tetFaces`, `surfaceCOM_simplex_eq_setCOM`, `surfaceSignedInertiaTensor_shift`,
  `surface_apex_indep`, `surface_nestedCavity_sub`, `surface_doubleSweep_cancel`,
  `tonon2004_bugfix_witness`.
- **Sec. 3.3.3 errata witnesses**: `erratum_eq12_sign_counterexample`,
  `erratum_eq13_unnormalized_counterexample`.

## Source correspondence

- `paper_arxiv.tex`, Section 3.3.3 (`(eq11)`–`(eq23)`, lines
  281–391): tetrahedral centroid, homogeneous $4 \times 4$ determinant, surface summation for
  mass/COM/TOI, coordinate shift to COM, Tonon's expanded formulas, and $b' \leftrightarrow c'$ fix.
  (Source line 352 prints `\ref{eq8}` where `(eq17)` is intended.)

## Formalization Notes

1. **Sec. 3.3.3 (`(eq12)`, line 302 prose sign)**: the text states that $V_j$ from `(eq12)` has
   a negative sign when $(\mathbf{a}_3 - \mathbf{a}_2) \times (\mathbf{a}_4 - \mathbf{a}_2)$
   points into the half-space containing $\mathbf{a}_1$. In fact,
   `tetDet4x4 a = (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1))`, so `0 < tetSignedVolDet a`
   precisely when that cross product points into the half-space containing $\mathbf{a}_1$
   (`tetVolDet_pos_iff`, `erratum_eq12_sign_counterexample`).
2. **Sec. 3.3.3 (`(eq13)`, line 307 missing normalization)**: `(eq13)` writes
   $\mathbf{x}_c = \sum \mathbf{c}_j V_j$ without dividing by $\sum V_j$, which equals the first
   moment rather than the center of mass and fails translation equivariance whenever
   $\sum V_j \ne 1$ (`erratum_eq13_unnormalized_counterexample`; repaired by `surfaceCOM`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2310_05027

open EuclideanGeometry MeasureTheory
open scoped Matrix

/-! ### 1. Tetrahedral Mesh Summation and Tonon's Inertia Formula -/

section TetrahedralMesh

/-- Normalized center of mass `(surfaceSignedVolume faces pos O)⁻¹ • surfaceSignedFirstMoment
faces pos O` of a triangulated surface `faces` with vertex positions `pos` and apex `O`. -/
def surfaceCOM {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Dynamics.surfaceSignedVolume faces pos O)⁻¹ • Dynamics.surfaceSignedFirstMoment faces pos O

/-- Definitional unfolding of `surfaceCOM`. -/
theorem surfaceCOM_def {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) :
    surfaceCOM faces pos O =
      (Dynamics.surfaceSignedVolume faces pos O)⁻¹ •
        Dynamics.surfaceSignedFirstMoment faces pos O :=
  rfl

/-- Coordinate `k` of `surfaceCOM faces pos O`. -/
@[simp, grind =]
theorem surfaceCOM_apply {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) (k : Fin 3) :
    surfaceCOM faces pos O k =
      (Dynamics.surfaceSignedVolume faces pos O)⁻¹ *
        Dynamics.surfaceSignedFirstMoment faces pos O k :=
  rfl

/-- Total mass `ρ * surfaceSignedVolume faces pos O` enclosed by a triangulated surface. -/
def surfaceMass {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) : ℝ :=
  ρ * Dynamics.surfaceSignedVolume faces pos O

/-- Definitional unfolding of `surfaceMass`. -/
theorem surfaceMass_def {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) :
    surfaceMass ρ faces pos O = ρ * Dynamics.surfaceSignedVolume faces pos O :=
  rfl

/-- Direct expanded $3 \times 3$ tetrahedral inertia matrix with diagonal `(a, b, c)` and
off-diagonals `(-c', -b', -a')` from the explicit vertex-coordinate polynomial expressions. -/
def tononDirectInertia (ρ V : ℝ) (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let x := fun i : Fin 4 ↦ p i 0
  let y := fun i : Fin 4 ↦ p i 1
  let z := fun i : Fin 4 ↦ p i 2
  let a := V * (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2 + y 0 * y 2 + y 1 * y 2 + y 2 ^ 2 + y 0 * y 3
    + y 1 * y 3 + y 2 * y 3 + y 3 ^ 2 + z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 + z 0 * z 2 + z 1 * z 2
    + z 2 ^ 2 + z 0 * z 3 + z 1 * z 3 + z 2 * z 3 + z 3 ^ 2) / 10
  let b := V * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 0 * x 2 + x 1 * x 2 + x 2 ^ 2 + x 0 * x 3
    + x 1 * x 3 + x 2 * x 3 + x 3 ^ 2 + z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 + z 0 * z 2 + z 1 * z 2
    + z 2 ^ 2 + z 0 * z 3 + z 1 * z 3 + z 2 * z 3 + z 3 ^ 2) / 10
  let c := V * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + x 0 * x 2 + x 1 * x 2 + x 2 ^ 2 + x 0 * x 3
    + x 1 * x 3 + x 2 * x 3 + x 3 ^ 2 + y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2 + y 0 * y 2 + y 1 * y 2
    + y 2 ^ 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 3 ^ 2) / 10
  let a' := V * (2 * y 0 * z 0 + y 1 * z 0 + y 2 * z 0 + y 3 * z 0 + y 0 * z 1 + 2 * y 1 * z 1
    + y 2 * z 1 + y 3 * z 1 + y 0 * z 2 + y 1 * z 2 + 2 * y 2 * z 2 + y 3 * z 2 + y 0 * z 3
    + y 1 * z 3 + y 2 * z 3 + 2 * y 3 * z 3) / 20
  let b' := V * (2 * x 0 * z 0 + x 1 * z 0 + x 2 * z 0 + x 3 * z 0 + x 0 * z 1 + 2 * x 1 * z 1
    + x 2 * z 1 + x 3 * z 1 + x 0 * z 2 + x 1 * z 2 + 2 * x 2 * z 2 + x 3 * z 2 + x 0 * z 3
    + x 1 * z 3 + x 2 * z 3 + 2 * x 3 * z 3) / 20
  let c' := V * (2 * x 0 * y 0 + x 1 * y 0 + x 2 * y 0 + x 3 * y 0 + x 0 * y 1 + 2 * x 1 * y 1
    + x 2 * y 1 + x 3 * y 1 + x 0 * y 2 + x 1 * y 2 + 2 * x 2 * y 2 + x 3 * y 2 + x 0 * y 3
    + x 1 * y 3 + x 2 * y 3 + 2 * x 3 * y 3) / 20
  Matrix.of fun r s : Fin 3 ↦ match r, s with
    | 0, 0 => ρ * a
    | 1, 1 => ρ * b
    | 2, 2 => ρ * c
    | 0, 1 | 1, 0 => -(ρ * c')
    | 0, 2 | 2, 0 => -(ρ * b')
    | 1, 2 | 2, 1 => -(ρ * a')

/-- Definitional unfolding of `tononDirectInertia`. -/
theorem tononDirectInertia_def (ρ V : ℝ) (p : Fin 4 → Fin 3 → ℝ) :
    tononDirectInertia ρ V p =
      Matrix.of fun r s : Fin 3 ↦ match r, s with
        | 0, 0 => ρ * Dynamics.tononA V p
        | 1, 1 => ρ * Dynamics.tononB V p
        | 2, 2 => ρ * Dynamics.tononC V p
        | 0, 1 | 1, 0 => -(ρ * Dynamics.tononC' V p)
        | 0, 2 | 2, 0 => -(ρ * Dynamics.tononB' V p)
        | 1, 2 | 2, 1 => -(ρ * Dynamics.tononA' V p) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [tononDirectInertia, Matrix.of_apply, Dynamics.tononA_eq, Dynamics.tononB_eq,
      Dynamics.tononC_eq, Dynamics.tononA'_eq, Dynamics.tononB'_eq, Dynamics.tononC'_eq]

/-- Entry `(r, s)` of `tononDirectInertia ρ V p`. -/
@[simp, grind =]
theorem tononDirectInertia_apply (ρ V : ℝ) (p : Fin 4 → Fin 3 → ℝ) (r s : Fin 3) :
    tononDirectInertia ρ V p r s = match r, s with
      | 0, 0 => ρ * Dynamics.tononA V p
      | 1, 1 => ρ * Dynamics.tononB V p
      | 2, 2 => ρ * Dynamics.tononC V p
      | 0, 1 | 1, 0 => -(ρ * Dynamics.tononC' V p)
      | 0, 2 | 2, 0 => -(ρ * Dynamics.tononB' V p)
      | 1, 2 | 2, 1 => -(ρ * Dynamics.tononA' V p) := by
  rw [tononDirectInertia_def]; rfl

/-- Exact match between the expanded matrix `tononDirectInertia` and
`Dynamics.tononInertiaMatrix`. -/
theorem tononDirectInertia_eq_tononInertiaMatrix (ρ V : ℝ) (p : Fin 4 → Fin 3 → ℝ) :
    tononDirectInertia ρ V p = Dynamics.tononInertiaMatrix ρ V p := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [tononDirectInertia_apply, Dynamics.tononInertiaMatrix_apply]

/-- Repaired sign criterion for the homogeneous $4 \times 4$ signed volume
`Dynamics.tetSignedVolDet`: it is positive if and only if `(a 2 - a 1) ⨯₃ (a 3 - a 1)` points
into the half-space containing `a 0`. -/
theorem tetVolDet_pos_iff (a : Fin 4 → Fin 3 → ℝ) :
    0 < Dynamics.tetSignedVolDet a ↔ 0 < (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) := by
  rw [Dynamics.tetSignedVolDet_def, Dynamics.tetDet4x4_eq_dotProduct_cross]
  constructor <;> intro h <;> linarith

private lemma integrableOn_coord_sq_simplex
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (k : Fin 3) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k ^ 2) σ.closedSimplex :=
  ((PiLp.continuous_apply 2 _ k).pow 2).continuousOn.integrableOn_compact
    σ.isCompact_closedSimplex

/-- Exact correspondence between Tonon's six polynomial moments `tononA`–`tononC'` and Lebesgue
integrals over any affine $3$-simplex `σ.closedSimplex`. -/
theorem tononComponents_eq_integral
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    let V := volume.real σ.closedSimplex
    let a := fun i : Fin 4 ↦ (σ.points i).ofLp
    Dynamics.tononA V a = (∫ x in σ.closedSimplex, x 1 ^ 2 + x 2 ^ 2) ∧
    Dynamics.tononB V a = (∫ x in σ.closedSimplex, x 0 ^ 2 + x 2 ^ 2) ∧
    Dynamics.tononC V a = (∫ x in σ.closedSimplex, x 0 ^ 2 + x 1 ^ 2) ∧
    Dynamics.tononA' V a = (∫ x in σ.closedSimplex, x 1 * x 2) ∧
    Dynamics.tononB' V a = (∫ x in σ.closedSimplex, x 0 * x 2) ∧
    Dynamics.tononC' V a = (∫ x in σ.closedSimplex, x 0 * x 1) := by
  intro V a
  have hcoord : ∀ p q : Fin 3,
      V * Dynamics.tononSymmQuadSum (fun i ↦ a i p) (fun i ↦ a i q) / 20 =
        ∫ x in σ.closedSimplex, x p * x q := fun p q ↦ by
    simpa [V, a] using (Dynamics.setIntegral_closedSimplex_coord_mul σ p q).symm
  have hsq : ∀ k : Fin 3,
      V * Dynamics.tononSymmQuadSum (fun i ↦ a i k) (fun i ↦ a i k) / 20 =
        ∫ x in σ.closedSimplex, x k ^ 2 := fun k ↦ by simpa [sq] using hcoord k k
  refine ⟨?_, ?_, ?_, (Dynamics.tononA'_def V a).trans (hcoord 1 2),
      (Dynamics.tononB'_def V a).trans (hcoord 0 2),
      (Dynamics.tononC'_def V a).trans (hcoord 0 1)⟩ <;>
    simp only [Dynamics.tononA_def, Dynamics.tononB_def, Dynamics.tononC_def, mul_add, add_div,
      hsq] <;>
    exact (integral_add (integrableOn_coord_sq_simplex σ _)
      (integrableOn_coord_sq_simplex σ _)).symm

/-- Exact equality between `tononDirectInertia` and the continuous Lebesgue inertia tensor
`Dynamics.setInertiaTensor` over any affine $3$-simplex `σ.closedSimplex`. -/
theorem tononDirectInertia_eq_setInertiaTensor (ρ : ℝ)
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tononDirectInertia ρ (volume.real σ.closedSimplex) (fun i ↦ (σ.points i).ofLp) =
      Dynamics.setInertiaTensor ρ σ.closedSimplex := by
  rw [tononDirectInertia_eq_tononInertiaMatrix, Dynamics.tononInertiaMatrix_eq_integral]
  ext r s; rw [Matrix.of_apply, Dynamics.setInertiaTensor_apply]

/-- Apex-independence of the repaired center of mass `surfaceCOM` on any closed oriented
triangulated surface. -/
theorem surfaceCOM_eq {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (pos : ι → Fin 3 → ℝ) (O₁ O₂ : Fin 3 → ℝ) :
    surfaceCOM faces pos O₁ = surfaceCOM faces pos O₂ := by
  rw [surfaceCOM_def, surfaceCOM_def,
    Dynamics.surfaceSignedVolume_eq hclosed pos O₁ O₂,
    Dynamics.surfaceSignedFirstMoment_eq hclosed pos O₁ O₂]

/-- Translation invariance of `Dynamics.surfaceSignedVolume` on any closed oriented triangulated
surface. -/
theorem surfaceSignedVolume_add_const {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (pos : ι → Fin 3 → ℝ) (v O : Fin 3 → ℝ) :
    Dynamics.surfaceSignedVolume faces (fun i ↦ pos i + v) O =
      Dynamics.surfaceSignedVolume faces pos O := by
  rw [Dynamics.surfaceSignedVolume_eq hclosed (fun i ↦ pos i + v) O (O + v)]
  simp only [Dynamics.surfaceSignedVolume_def]; congr 1
  refine List.map_congr_left fun f _ ↦ ?_
  rw [show Dynamics.triOriginTet (fun i ↦ pos i + v) (O + v) f =
      fun k ↦ Dynamics.triOriginTet pos O f k + v by ext k r; fin_cases k <;> rfl,
    signedTetVolume_add_const]

/-- Translation behavior of `Dynamics.surfaceSignedFirstMoment` on any closed oriented triangulated
surface: translating all vertices by `v` adds `surfaceSignedVolume • v`. -/
theorem surfaceSignedFirstMoment_add_const {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (pos : ι → Fin 3 → ℝ) (v O : Fin 3 → ℝ) :
    Dynamics.surfaceSignedFirstMoment faces (fun i ↦ pos i + v) O =
      Dynamics.surfaceSignedFirstMoment faces pos O +
        Dynamics.surfaceSignedVolume faces pos O • v := by
  rw [Dynamics.surfaceSignedFirstMoment_eq hclosed (fun i ↦ pos i + v) O (O + v)]
  simp only [Dynamics.surfaceSignedFirstMoment_def, Dynamics.surfaceSignedVolume_def]
  have hmap : (faces.map fun f ↦
        signedTetVolume (Dynamics.triOriginTet pos O f) •
          Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) +
        signedTetVolume (Dynamics.triOriginTet pos O f) • v).sum =
      (faces.map fun f ↦ signedTetVolume (Dynamics.triOriginTet pos O f) •
          Dynamics.tetCentroid (Dynamics.triOriginTet pos O f)).sum +
        (faces.map fun f ↦ signedTetVolume (Dynamics.triOriginTet pos O f)).sum • v := by
    clear hclosed
    induction faces with
    | nil => simp
    | cons f fs ih => simp only [List.map_cons, List.sum_cons, add_smul] at ih ⊢; rw [ih]; abel
  rw [← hmap]; congr 1
  exact List.map_congr_left fun f _ ↦ by
    rw [show Dynamics.triOriginTet (fun i ↦ pos i + v) (O + v) f =
        fun k ↦ Dynamics.triOriginTet pos O f k + v by ext k r; fin_cases k <;> rfl,
      signedTetVolume_add_const, Dynamics.tetCentroid_add_const, smul_add]

/-- Translation equivariance of the repaired `surfaceCOM` on any closed oriented triangulated
surface with nonzero enclosed signed volume. -/
theorem surfaceCOM_add_const {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (pos : ι → Fin 3 → ℝ) (v O : Fin 3 → ℝ)
    (hV : Dynamics.surfaceSignedVolume faces pos O ≠ 0) :
    surfaceCOM faces (fun i ↦ pos i + v) O = surfaceCOM faces pos O + v := by
  rw [surfaceCOM_def, surfaceSignedVolume_add_const hclosed,
    surfaceSignedFirstMoment_add_const hclosed, smul_add, smul_smul, inv_mul_cancel₀ hV, one_smul]
  rfl

/-- On the outward boundary of any single nondegenerate tetrahedron `P`, `surfaceCOM` recovers
`Dynamics.tetCentroid P`. -/
theorem surfaceCOM_tetFaces {P : Fin 4 → Fin 3 → ℝ} (hV : signedTetVolume P ≠ 0)
    (O : Fin 3 → ℝ) :
    surfaceCOM (List.ofFn tetFaceVertices) P O = Dynamics.tetCentroid P := by
  rw [surfaceCOM_def, Dynamics.surfaceSignedVolume_tetFaces,
    Dynamics.surfaceSignedFirstMoment_tetFaces, smul_smul, inv_mul_cancel₀ hV, one_smul]

/-- For any affine $3$-simplex `σ` in `ℝ^3`, `surfaceCOM` over its outward boundary faces equals
`(Dynamics.setCOM σ.closedSimplex).ofLp`. -/
theorem surfaceCOM_simplex_eq_setCOM (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (O : Fin 3 → ℝ) :
    surfaceCOM (List.ofFn tetFaceVertices) (fun i ↦ (σ.points i).ofLp) O =
      (Dynamics.setCOM σ.closedSimplex).ofLp := by
  have hV_ne : signedTetVolume (fun i ↦ (σ.points i).ofLp) ≠ 0 := fun h0 ↦
    Dynamics.det_coordLinear_ne_zero σ (by
      rw [Dynamics.det_coordLinear_eq_neg_tetDet4x4,
        Dynamics.tetDet4x4_eq_neg_six_signedTetVolume, h0]; simp)
  have hvol_pos : volume.real σ.closedSimplex ≠ 0 := by
    rw [← Dynamics.abs_signedTetVolume_eq_volume_real σ]; exact abs_ne_zero.mpr hV_ne
  rw [surfaceCOM_tetFaces hV_ne O, Dynamics.setCOM_def, Dynamics.setIntegral_closedSimplex_id,
    smul_smul, inv_mul_cancel₀ hvol_pos, one_smul]

private lemma tononInertiaMatrix_sub_const_apply (ρ V : ℝ) (P : Fin 4 → Fin 3 → ℝ)
    (c : Fin 3 → ℝ) (r s : Fin 3) :
    Dynamics.tononInertiaMatrix ρ V (fun k ↦ P k - c) r s =
      Dynamics.tononInertiaMatrix ρ V P r s +
        Dynamics.pointInertiaMatrix (ρ * V) c r s -
        (if r = s then
          2 * ρ * V * ((∑ k : Fin 3, Dynamics.tetCentroid P k * c k) -
            Dynamics.tetCentroid P r * c s)
        else
          -(ρ * V * (Dynamics.tetCentroid P r * c s + c r * Dynamics.tetCentroid P s))) := by
  have hquad (u v : Fin 3) :
      Dynamics.tononSymmQuadSum (fun k ↦ P k u - c u) (fun k ↦ P k v - c v) =
        Dynamics.tononSymmQuadSum (fun k ↦ P k u) (fun k ↦ P k v) -
          20 * Dynamics.tetCentroid P u * c v - 20 * c u * Dynamics.tetCentroid P v +
          20 * (c u * c v) := by
    simp only [Dynamics.tononSymmQuadSum_eq_expanded, Dynamics.tetCentroid_apply]; ring
  fin_cases r <;> fin_cases s <;>
    simp only [Dynamics.tononInertiaMatrix_apply_eq_symmQuadSum, Dynamics.pointInertiaMatrix_apply,
      Fin.sum_univ_three, dotProduct, Pi.sub_apply, hquad] <;>
    split_ifs with h <;>
    first | exact absurd h (by decide) | ring

private lemma list_sum_map_add {α : Type*} (L : List α) (g h : α → ℝ) :
    (L.map fun x ↦ g x + h x).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (g h : α → ℝ) :
    (L.map fun x ↦ g x - h x).sum = (L.map g).sum - (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul {α : Type*} (L : List α) (α₀ : ℝ) (g : α → ℝ) :
    (L.map fun x ↦ α₀ * g x).sum = α₀ * (L.map g).sum := by
  induction L with | nil => simp | cons x xs ih => simp [ih, mul_add]

/-- **Closed-surface Steiner parallel-axis theorem for tetrahedral meshes**: shifting vertices to
the center of mass `c = surfaceCOM faces pos O` splits the origin inertia tensor into the
centroidal inertia tensor plus `Dynamics.pointInertiaMatrix (surfaceMass ρ faces pos O) c`. -/
theorem surfaceSignedInertiaTensor_shift {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (hV : Dynamics.surfaceSignedVolume faces pos O ≠ 0) :
    let c := surfaceCOM faces pos O
    Dynamics.surfaceSignedInertiaTensor ρ faces pos O =
      Dynamics.surfaceSignedInertiaTensor ρ faces (fun i ↦ pos i - c) 0 +
        Dynamics.pointInertiaMatrix (surfaceMass ρ faces pos O) c := by
  intro c
  rw [Dynamics.surfaceSignedInertiaTensor_eq hclosed ρ (fun i ↦ pos i - c) 0 (O - c)]
  have htet (f : Fin 3 → ι) :
      Dynamics.triOriginTet (fun i ↦ pos i - c) (O - c) f =
        fun k ↦ Dynamics.triOriginTet pos O f k - c := by ext k r; fin_cases k <;> rfl
  have hvol_eq (f : Fin 3 → ι) :
      signedTetVolume (Dynamics.triOriginTet (fun i ↦ pos i - c) (O - c) f) =
        signedTetVolume (Dynamics.triOriginTet pos O f) := by
    rw [htet f]; simp [sub_eq_add_neg]
  have hc_sum (k : Fin 3) :
      (faces.map fun f ↦ signedTetVolume (Dynamics.triOriginTet pos O f) *
          Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) k).sum =
        Dynamics.surfaceSignedVolume faces pos O * c k := by
    have h1 : (faces.map fun f ↦ signedTetVolume (Dynamics.triOriginTet pos O f) *
          Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) k).sum =
        Dynamics.surfaceSignedFirstMoment faces pos O k := by
      rw [Dynamics.surfaceSignedFirstMoment_def]; clear hclosed hV c htet hvol_eq
      induction faces with
      | nil => simp
      | cons f fs ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    rw [h1]; change Dynamics.surfaceSignedFirstMoment faces pos O k =
      Dynamics.surfaceSignedVolume faces pos O * surfaceCOM faces pos O k
    rw [surfaceCOM_apply]; field_simp [hV]
  ext r s
  have hsum_entry : ∀ (L : List (Fin 3 → ι)) (F : (Fin 3 → ι) → Matrix (Fin 3) (Fin 3) ℝ),
      (L.map F).sum r s = (L.map fun f ↦ F f r s).sum := fun L F ↦ by
    induction L with | nil => simp | cons x xs ih => simp [ih]
  have hterm : ∀ f ∈ faces,
      Dynamics.tononInertiaMatrix ρ
          (signedTetVolume (Dynamics.triOriginTet (fun i ↦ pos i - c) (O - c) f))
          (Dynamics.triOriginTet (fun i ↦ pos i - c) (O - c) f) r s =
        Dynamics.tononInertiaMatrix ρ (signedTetVolume (Dynamics.triOriginTet pos O f))
            (Dynamics.triOriginTet pos O f) r s +
          Dynamics.pointInertiaMatrix (ρ * signedTetVolume (Dynamics.triOriginTet pos O f)) c r s -
          (if r = s then
            2 * ρ * signedTetVolume (Dynamics.triOriginTet pos O f) *
              ((∑ k : Fin 3, Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) k * c k) -
                Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) r * c s)
          else
            -(ρ * signedTetVolume (Dynamics.triOriginTet pos O f) *
              (Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) r * c s +
                c r * Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) s))) := fun f _ ↦ by
    rw [hvol_eq f, htet f, tononInertiaMatrix_sub_const_apply]
  rw [Matrix.add_apply, Dynamics.surfaceSignedInertiaTensor_def,
    Dynamics.surfaceSignedInertiaTensor_def, hsum_entry, hsum_entry,
    List.map_congr_left hterm, list_sum_map_sub, list_sum_map_add, ← hsum_entry,
    ← Dynamics.surfaceSignedInertiaTensor_def]
  have hlin_pt : (faces.map fun f ↦ Dynamics.pointInertiaMatrix
        (ρ * signedTetVolume (Dynamics.triOriginTet pos O f)) c r s).sum =
      Dynamics.pointInertiaMatrix (surfaceMass ρ faces pos O) c r s := by
    simp_rw [Dynamics.pointInertiaMatrix_apply, surfaceMass_def]
    rw [← show (faces.map fun f ↦ signedTetVolume (Dynamics.triOriginTet pos O f)).sum =
      Dynamics.surfaceSignedVolume faces pos O from rfl,
      List.map_congr_left fun f _ ↦ show ρ * _ * _ =
        (ρ * (if r = s then c ⬝ᵥ c - c r * c s else -(c r * c s))) *
          signedTetVolume (Dynamics.triOriginTet pos O f) by split_ifs <;> ring,
      list_sum_map_mul]
    split_ifs <;> ring
  rw [hlin_pt]
  let M (k : Fin 3) (f : Fin 3 → ι) : ℝ :=
    signedTetVolume (Dynamics.triOriginTet pos O f) *
      Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) k
  have hcross : (faces.map fun f ↦
      if r = s then
        2 * ρ * signedTetVolume (Dynamics.triOriginTet pos O f) *
          ((∑ k : Fin 3, Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) k * c k) -
            Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) r * c s)
      else
        -(ρ * signedTetVolume (Dynamics.triOriginTet pos O f) *
          (Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) r * c s +
            c r * Dynamics.tetCentroid (Dynamics.triOriginTet pos O f) s))).sum =
      2 * Dynamics.pointInertiaMatrix (surfaceMass ρ faces pos O) c r s := by
    simp only [Dynamics.pointInertiaMatrix_apply, surfaceMass_def]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, Fin.sum_univ_three, dotProduct]
      rw [List.map_congr_left fun f _ ↦ show _ = (2 * ρ * c 0) * M 0 f +
          (2 * ρ * c 1) * M 1 f + (2 * ρ * c 2) * M 2 f - (2 * ρ * c r) * M r f by
        dsimp [M]; ring, list_sum_map_sub, list_sum_map_add, list_sum_map_add,
        list_sum_map_mul, list_sum_map_mul, list_sum_map_mul, list_sum_map_mul,
        hc_sum 0, hc_sum 1, hc_sum 2, hc_sum r]
      ring
    · simp only [hrs, ↓reduceIte, zero_sub]
      rw [List.map_congr_left fun f _ ↦ show _ = -(ρ * c s) * M r f - (ρ * c r) * M s f by
        dsimp [M]; ring, list_sum_map_sub, list_sum_map_mul, list_sum_map_mul,
        hc_sum r, hc_sum s]
      ring
  rw [hcross]; ring

/-- Apex-`O` invariance summary for volume, mass, first moment, center of mass, and inertia tensor
on any closed oriented triangulated surface. -/
theorem surface_apex_indep {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O₁ O₂ : Fin 3 → ℝ) :
    Dynamics.surfaceSignedVolume faces pos O₁ = Dynamics.surfaceSignedVolume faces pos O₂ ∧
    surfaceMass ρ faces pos O₁ = surfaceMass ρ faces pos O₂ ∧
    Dynamics.surfaceSignedFirstMoment faces pos O₁ =
      Dynamics.surfaceSignedFirstMoment faces pos O₂ ∧
    surfaceCOM faces pos O₁ = surfaceCOM faces pos O₂ ∧
    Dynamics.surfaceSignedInertiaTensor ρ faces pos O₁ =
      Dynamics.surfaceSignedInertiaTensor ρ faces pos O₂ :=
  ⟨Dynamics.surfaceSignedVolume_eq hclosed pos O₁ O₂,
   by rw [surfaceMass_def, surfaceMass_def, Dynamics.surfaceSignedVolume_eq hclosed pos O₁ O₂],
   Dynamics.surfaceSignedFirstMoment_eq hclosed pos O₁ O₂,
   surfaceCOM_eq hclosed pos O₁ O₂,
   Dynamics.surfaceSignedInertiaTensor_eq hclosed ρ pos O₁ O₂⟩

/-- **Nested-cavity subtraction**: appending an orientation-reversed inner surface `inner` subtracts
its signed volume, mass, first moment, and inertia tensor from `outer`, and gives the weighted
center-of-mass difference formula when `V_out ≠ V_in`. -/
theorem surface_nestedCavity_sub {ι : Type*} (ρ : ℝ) (outer inner : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    let mesh := outer ++ inner.map fun f ↦ ![f 0, f 2, f 1]
    Dynamics.surfaceSignedVolume mesh pos O =
      Dynamics.surfaceSignedVolume outer pos O - Dynamics.surfaceSignedVolume inner pos O ∧
    surfaceMass ρ mesh pos O = surfaceMass ρ outer pos O - surfaceMass ρ inner pos O ∧
    Dynamics.surfaceSignedFirstMoment mesh pos O =
      Dynamics.surfaceSignedFirstMoment outer pos O -
        Dynamics.surfaceSignedFirstMoment inner pos O ∧
    Dynamics.surfaceSignedInertiaTensor ρ mesh pos O =
      Dynamics.surfaceSignedInertiaTensor ρ outer pos O -
        Dynamics.surfaceSignedInertiaTensor ρ inner pos O ∧
    (Dynamics.surfaceSignedVolume outer pos O ≠ Dynamics.surfaceSignedVolume inner pos O →
      surfaceCOM mesh pos O =
        (Dynamics.surfaceSignedVolume outer pos O - Dynamics.surfaceSignedVolume inner pos O)⁻¹ •
          (Dynamics.surfaceSignedFirstMoment outer pos O -
            Dynamics.surfaceSignedFirstMoment inner pos O)) := by
  intro mesh
  have hV := Dynamics.surfaceSignedVolume_append_flip outer inner pos O
  have hF := Dynamics.surfaceSignedFirstMoment_append_flip outer inner pos O
  refine ⟨hV, ?_, hF, Dynamics.surfaceSignedInertiaTensor_append_flip ρ outer inner pos O, ?_⟩
  · rw [surfaceMass_def, surfaceMass_def, surfaceMass_def, hV]; ring
  · intro _
    rw [surfaceCOM_def, hV, hF]

/-- **Double-sweep self-cancellation**: appending a surface to its orientation-reversed copy
cancels signed volume, mass, first moment, center of mass, and inertia tensor identically. -/
theorem surface_doubleSweep_cancel {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    let mesh := faces ++ faces.map fun f ↦ ![f 0, f 2, f 1]
    Dynamics.surfaceSignedVolume mesh pos O = 0 ∧
    surfaceMass ρ mesh pos O = 0 ∧
    Dynamics.surfaceSignedFirstMoment mesh pos O = 0 ∧
    surfaceCOM mesh pos O = 0 ∧
    Dynamics.surfaceSignedInertiaTensor ρ mesh pos O = 0 := by
  intro mesh
  have hV := Dynamics.surfaceSignedVolume_self_cancel faces pos O
  have hF := Dynamics.surfaceSignedFirstMoment_self_cancel faces pos O
  refine ⟨hV, ?_, hF, ?_, Dynamics.surfaceSignedInertiaTensor_self_cancel ρ faces pos O⟩
  · rw [surfaceMass_def, hV, mul_zero]
  · rw [surfaceCOM_def, hF, smul_zero]

private lemma affineIndependent_of_det_ne_zero (P : Fin 4 → Fin 3 → ℝ)
    (hdet : Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] ≠ 0) :
    AffineIndependent ℝ (fun i : Fin 4 ↦ WithLp.toLp 2 (P i)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro c hc i
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![P 1 - P 0, P 2 - P 0, P 3 - P 0]
  let v : Fin 3 → ℝ := ![c ⟨1, by decide⟩, c ⟨2, by decide⟩, c ⟨3, by decide⟩]
  have hMv : Mᵀ *ᵥ v = 0 := by
    ext k
    have hck := congrFun (congrArg WithLp.ofLp hc) k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hck
    have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [huniv] at hck
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, v, mul_comm, add_assoc] using hck
  have hdetv : M.det • v = 0 := by
    have h1 := congrArg (fun u ↦ Matrix.adjugate Mᵀ *ᵥ u) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.mulVec_zero] at h1
    rwa [show (M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v = M.det • v by
      ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]] at h1
  have hv0 : v = 0 := (smul_eq_zero.mp hdetv).resolve_left hdet
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact congrFun hv0 0
  · exact congrFun hv0 1
  · exact congrFun hv0 2

/-- **Verification of the Tonon (2004) $b' \leftrightarrow c'$ bugfix**: on the asymmetric
tetrahedron `![0, ![1, 0, 0], ![0, 2, 0], ![0, 0, 3]]` (of unit volume `1`), `tononDirectInertia`
with `(0, 1) = -c'`, `(0, 2) = -b'`, `(1, 2) = -a'` matches the Lebesgue inertia integral over
`σ.closedSimplex`, whereas swapping `b'` and `c'` produces a strictly different matrix whenever
`ρ ≠ 0`. -/
theorem tonon2004_bugfix_witness (ρ : ℝ) :
    let P : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 2, 0], ![0, 0, 3]]
    ∃ σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ i, (σ.points i).ofLp = P i) ∧
      volume.real σ.closedSimplex = 1 ∧
      Dynamics.tononB' 1 P = 3 / 20 ∧
      Dynamics.tononC' 1 P = 1 / 10 ∧
      tononDirectInertia ρ (volume.real σ.closedSimplex) (fun i ↦ (σ.points i).ofLp) =
        Dynamics.setInertiaTensor ρ σ.closedSimplex ∧
      (ρ ≠ 0 →
        Matrix.of (fun r s : Fin 3 ↦ match r, s with
          | 0, 0 => ρ * Dynamics.tononA 1 P
          | 1, 1 => ρ * Dynamics.tononB 1 P
          | 2, 2 => ρ * Dynamics.tononC 1 P
          | 0, 1 | 1, 0 => -(ρ * Dynamics.tononB' 1 P)
          | 0, 2 | 2, 0 => -(ρ * Dynamics.tononC' 1 P)
          | 1, 2 | 2, 1 => -(ρ * Dynamics.tononA' 1 P)) ≠
        Dynamics.setInertiaTensor ρ σ.closedSimplex) := by
  intro P
  have hdet_val : Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] = 6 := by
    rw [show Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] =
      Matrix.det (Matrix.of ![P 1 - P 0, P 2 - P 0, P 3 - P 0]) from rfl, Matrix.det_fin_three]
    dsimp [P]; norm_num
  let σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
    ⟨fun i ↦ WithLp.toLp 2 (P i), affineIndependent_of_det_ne_zero P (by rw [hdet_val]; norm_num)⟩
  have hpts : ∀ i, (σ.points i).ofLp = P i := fun _ ↦ rfl
  have hvol : volume.real σ.closedSimplex = 1 := by
    rw [← Dynamics.abs_signedTetVolume_eq_volume_real σ]; simp_rw [hpts]
    rw [signedTetVolume_def, hdet_val]; norm_num
  have hb' : Dynamics.tononB' 1 P = 3 / 20 := by rw [Dynamics.tononB'_eq]; dsimp [P]; norm_num
  have hc' : Dynamics.tononC' 1 P = 1 / 10 := by rw [Dynamics.tononC'_eq]; dsimp [P]; norm_num
  refine ⟨σ, hpts, hvol, hb', hc', tononDirectInertia_eq_setInertiaTensor ρ σ, fun hρ heq ↦ ?_⟩
  have h01 := congrFun (congrFun heq 0) 1
  rw [← tononDirectInertia_eq_setInertiaTensor ρ σ] at h01
  simp only [hpts, hvol, Matrix.of_apply, tononDirectInertia_apply] at h01
  rw [hb', hc'] at h01
  exact hρ (by linarith)

end TetrahedralMesh

/-! ### 2. Section 3.3.3 Errata Counterexamples -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`(eq12)` prose sign)**: on the nondegenerate right-handed
tetrahedron `a = ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]`, the face normal
`(a 2 - a 1) ⨯₃ (a 3 - a 1) = ![0, 0, 1]` points into the half-space containing `a 0`
(`(a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) = 1 > 0`), yet `Dynamics.tetSignedVolDet a = 1 / 6`
is strictly positive rather than negative. -/
theorem erratum_eq12_sign_counterexample :
    let a : Fin 4 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]
    AffineIndependent ℝ (fun i : Fin 4 ↦ WithLp.toLp 2 (a i)) ∧
    (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) = 1 ∧
    0 < (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) ∧
    Dynamics.tetSignedVolDet a = 1 / 6 ∧
    0 < Dynamics.tetSignedVolDet a := by
  intro a
  have hdet : Matrix.det ![a 1 - a 0, a 2 - a 0, a 3 - a 0] ≠ 0 := by
    rw [show Matrix.det ![a 1 - a 0, a 2 - a 0, a 3 - a 0] =
      Matrix.det (Matrix.of ![a 1 - a 0, a 2 - a 0, a 3 - a 0]) from rfl, Matrix.det_fin_three]
    dsimp [a]; norm_num
  have hdot : (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) = 1 := by
    simp [a, dotProduct, Fin.sum_univ_three, cross_apply]
  have hvol : Dynamics.tetSignedVolDet a = 1 / 6 := by
    rw [Dynamics.tetSignedVolDet_def, Dynamics.tetDet4x4_eq_dotProduct_cross, hdot]; norm_num
  exact ⟨affineIndependent_of_det_ne_zero a hdet, hdot, by linarith, hvol, by linarith⟩

/-- **Erratum 2 counterexample (`(eq13)` missing division by total volume)**: on the closed
boundary `List.ofFn tetFaceVertices` of the scaled corner tetrahedron
`P = ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]]` of signed volume `4 / 3 ≠ 1`, the
unnormalized sum `surfaceSignedFirstMoment` differs from `Dynamics.tetCentroid P` and fails
translation equivariance when shifted by `v = ![1, 0, 0]`, whereas the normalized `surfaceCOM`
recovers `Dynamics.tetCentroid P` and is translation-equivariant. -/
theorem erratum_eq13_unnormalized_counterexample (O : Fin 3 → ℝ) :
    let P : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![2, 0, 0], ![0, 2, 0], ![0, 0, 2]]
    let faces : List (Fin 3 → Fin 4) := List.ofFn tetFaceVertices
    let v : Fin 3 → ℝ := ![1, 0, 0]
    IsClosedTriSurface faces ∧
    Dynamics.surfaceSignedVolume faces P O = 4 / 3 ∧
    Dynamics.surfaceSignedFirstMoment faces P O ≠ Dynamics.tetCentroid P ∧
    Dynamics.surfaceSignedFirstMoment faces (fun i ↦ P i + v) O ≠
      Dynamics.surfaceSignedFirstMoment faces P O + v ∧
    surfaceCOM faces P O = Dynamics.tetCentroid P ∧
    surfaceCOM faces (fun i ↦ P i + v) O = surfaceCOM faces P O + v := by
  intro P faces v
  have hvolP : signedTetVolume P = 4 / 3 := by
    rw [signedTetVolume_def, show Matrix.det ![P 1 - P 0, P 2 - P 0, P 3 - P 0] =
      Matrix.det (Matrix.of ![P 1 - P 0, P 2 - P 0, P 3 - P 0]) from rfl, Matrix.det_fin_three]
    dsimp [P]; norm_num
  have hV : Dynamics.surfaceSignedVolume faces P O = 4 / 3 := by
    rw [Dynamics.surfaceSignedVolume_tetFaces, hvolP]
  have hF : Dynamics.surfaceSignedFirstMoment faces P O =
      (4 / 3 : ℝ) • Dynamics.tetCentroid P := by
    rw [Dynamics.surfaceSignedFirstMoment_tetFaces, hvolP]
  refine ⟨isClosedTriSurface_tetFaces, hV, fun heq ↦ ?_, fun heq ↦ ?_,
    surfaceCOM_tetFaces (by rw [hvolP]; norm_num) O,
    surfaceCOM_add_const isClosedTriSurface_tetFaces P v O (by rw [hV]; norm_num)⟩
  · have h0 := congrFun heq 0
    rw [hF] at h0; simp only [Pi.smul_apply, smul_eq_mul, Dynamics.tetCentroid_apply, P] at h0
    norm_num at h0
  · have h0 := congrFun heq 0
    rw [surfaceSignedFirstMoment_add_const isClosedTriSurface_tetFaces, hV] at h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v] at h0
    dsimp [faces] at h0; linarith

end ErrataCounterexamples

end Papers.arxiv_2310_05027

end
