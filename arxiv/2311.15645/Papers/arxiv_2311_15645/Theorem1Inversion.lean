module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szilasi, "Hagge configurations and a
   projective generalization of inversion", arXiv:2311.15645 (v1),
   https://arxiv.org/abs/2311.15645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Papers.arxiv_2311_15645.ProjectiveInvolution

/-!
# Theorem 1: Hagge Circle Configurations via Euclidean Inversion

This module formalizes Theorem 1 and its synthetic proof from Section 1 and Section 2 of
Zoltán Szilasi, *"Hagge configurations and a projective generalization of inversion"*
(`arXiv:2311.15645v1`):

* **Projective closure of Euclidean circles and perpendicular bisectors**:
  `sphereConicMatrix`, `isOnConic_sphereConicMatrix_affineToProj_iff`, `perpBisectorCovector`,
  and `dotProduct_perpBisectorCovector_affineToProj_eq_zero_iff`.
* **Action of Euclidean inversion of pole `D`**:
  - `det_affineToProj_inversion`: scaling of planar area determinants from `D` under
    `EuclideanGeometry.inversion D R`.
  - `det_affineToProj_inversion_eq_zero_of_collinear`: collinearity of `{D, A', X'}`,
    `{D, B', Y'}`, `{D, C', Z'}`.
  - `dotProduct_perpBisectorCovector_inversion_eq_zero` and
    `det_affineToProj_inversion_eq_zero_of_mem_sphere`: every circle passing through `D` (minus
    `{D}`) maps under inversion of pole `D` to a line not passing through `D`, yielding the
    collinearity of `{A', B', W'}`, `{A', C', V'}`, `{B', C', U'}` and the alignment of
    `U', V', W', X', Y', Z'` on the image line `Σ'`.
  - `arePencilInvolutionPairs_of_inversion`: cross-ratio and involution preservation under
    inversion between `Σ'` and `Σ`.
* **Theorem 1** (`theorem1_hagge_circle_projective`, `theorem1_hagge_circle_euclidean`):
  The lines `UX`, `VY`, `WZ` in Hagge's circle configuration are concurrent.
* **Concrete non-vacuity witness** (`theorem1_hagge_circle_witness`):
  Explicit rational configuration in `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of
  Theorem 1 with concurrency point `(27/4, 49/4)`.
-/

public section

namespace Papers.arxiv_2311_15645

open Matrix EuclideanGeometry Affine AffineSubspace
open scoped Affine EuclideanSpace Matrix

section CircleAndInversionGeometry

/-- Symmetric `3 × 3` matrix representing a Euclidean circle
`S : Sphere (EuclideanSpace ℝ (Fin 2))` as a projective conic in the projective closure `ℙ²(ℝ)`. -/
def sphereConicMatrix (S : Sphere (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, 0, -S.center 0],
      ![0, 1, -S.center 1],
      ![-S.center 0, -S.center 1, S.center 0 ^ 2 + S.center 1 ^ 2 - S.radius ^ 2]]

theorem sphereConicMatrix_def (S : Sphere (EuclideanSpace ℝ (Fin 2))) :
    sphereConicMatrix S =
      Matrix.of
        ![![1, 0, -S.center 0],
          ![0, 1, -S.center 1],
          ![-S.center 0, -S.center 1, S.center 0 ^ 2 + S.center 1 ^ 2 - S.radius ^ 2]] := by rfl

/-- `sphereConicMatrix S` is symmetric. -/
theorem sphereConicMatrix_isSymm (S : Sphere (EuclideanSpace ℝ (Fin 2))) :
    (sphereConicMatrix S).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `sphereConicMatrix S` equals `-S.radius ^ 2`. -/
theorem sphereConicMatrix_det (S : Sphere (EuclideanSpace ℝ (Fin 2))) :
    (sphereConicMatrix S).det = -S.radius ^ 2 := by
  rw [sphereConicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- `sphereConicMatrix S` is nondegenerate whenever `S.radius ≠ 0`. -/
theorem sphereConicMatrix_det_ne_zero {S : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hR : S.radius ≠ 0) : (sphereConicMatrix S).det ≠ 0 := by
  rw [sphereConicMatrix_det]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hR)

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_euclideanFin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Evaluating the quadratic form of `sphereConicMatrix S` on `affineToProj p` gives
`dist p S.center ^ 2 - S.radius ^ 2`. -/
theorem dotProduct_sphereConicMatrix_affineToProj (S : Sphere (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (affineToProj p) ((sphereConicMatrix S).mulVec (affineToProj p)) =
      dist p S.center ^ 2 - S.radius ^ 2 := by
  rw [dist_sq_euclideanFin2, sphereConicMatrix_def]
  simp only [affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val]
  ring

/-- An affine point `p ∈ ℝ²` lies on a circle `S` with `0 ≤ S.radius` if and only if its projective
embedding `affineToProj p` lies on `sphereConicMatrix S`. -/
theorem isOnConic_sphereConicMatrix_affineToProj_iff {S : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hR : 0 ≤ S.radius) (p : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (sphereConicMatrix S) (affineToProj p) ↔ p ∈ S := by
  rw [isOnConic_iff, dotProduct_sphereConicMatrix_affineToProj, sub_eq_zero,
    mem_sphere, ← sq_eq_sq₀ dist_nonneg hR]

/-- Homogeneous line covector representing the perpendicular bisector `perpBisector D Q` in
`EuclideanSpace ℝ (Fin 2)`. -/
def perpBisectorCovector (D Q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![2 * (Q 0 - D 0), 2 * (Q 1 - D 1), D 0 ^ 2 + D 1 ^ 2 - Q 0 ^ 2 - Q 1 ^ 2]

theorem perpBisectorCovector_def (D Q : EuclideanSpace ℝ (Fin 2)) :
    perpBisectorCovector D Q =
      ![2 * (Q 0 - D 0), 2 * (Q 1 - D 1), D 0 ^ 2 + D 1 ^ 2 - Q 0 ^ 2 - Q 1 ^ 2] := by rfl

/-- Pairing `perpBisectorCovector D Q` with `affineToProj p` equals
`dist p D ^ 2 - dist p Q ^ 2`. -/
theorem dotProduct_perpBisectorCovector_affineToProj (D Q p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (perpBisectorCovector D Q) (affineToProj p) =
      dist p D ^ 2 - dist p Q ^ 2 := by
  rw [dist_sq_euclideanFin2, dist_sq_euclideanFin2, perpBisectorCovector_def,
    dotProduct_affineToProj]
  simp only [Matrix.cons_val]
  ring

/-- An affine point `p` lies on `perpBisector D Q` if and only if
`dotProduct (perpBisectorCovector D Q) (affineToProj p) = 0`. -/
theorem dotProduct_perpBisectorCovector_affineToProj_eq_zero_iff
    (D Q p : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (perpBisectorCovector D Q) (affineToProj p) = 0 ↔
      p ∈ perpBisector D Q := by
  rw [dotProduct_perpBisectorCovector_affineToProj, sub_eq_zero,
    mem_perpBisector_iff_dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg]

/-- When `Q ≠ D`, `D` does not lie on `perpBisector D Q`, so
`dotProduct (perpBisectorCovector D Q) (affineToProj D) ≠ 0`. -/
theorem dotProduct_perpBisectorCovector_center_ne_zero {D Q : EuclideanSpace ℝ (Fin 2)}
    (hQD : Q ≠ D) :
    dotProduct (perpBisectorCovector D Q) (affineToProj D) ≠ 0 := by
  rw [dotProduct_perpBisectorCovector_affineToProj, dist_self, zero_pow two_ne_zero, zero_sub,
    neg_ne_zero]
  exact pow_ne_zero 2 (dist_ne_zero.mpr hQD.symm)

/-- When `Q ≠ D`, `perpBisectorCovector D Q ≠ 0`. -/
theorem perpBisectorCovector_ne_zero {D Q : EuclideanSpace ℝ (Fin 2)} (hQD : Q ≠ D) :
    perpBisectorCovector D Q ≠ 0 := fun h0 ↦
  dotProduct_perpBisectorCovector_center_ne_zero hQD (by simp [h0])

/-- If three points in `ℙ²(ℝ)` lie on a nonzero line `l`, they are collinear
(`Matrix.det ![p₁, p₂, p₃] = 0`). -/
theorem det_eq_zero_of_dotProduct_line_eq_zero {l p₁ p₂ p₃ : Fin 3 → ℝ} (hl : l ≠ 0)
    (h₁ : dotProduct l p₁ = 0) (h₂ : dotProduct l p₂ = 0) (h₃ : dotProduct l p₃ = 0) :
    Matrix.det ![p₁, p₂, p₃] = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at h₁ h₂ h₃
  have hl0 : l 0 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      (p₂ 1 * p₃ 2 - p₂ 2 * p₃ 1) * h₁ -
      (p₁ 1 * p₃ 2 - p₁ 2 * p₃ 1) * h₂ +
      (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) * h₃
  have hl1 : l 1 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      -(p₂ 0 * p₃ 2 - p₂ 2 * p₃ 0) * h₁ +
      (p₁ 0 * p₃ 2 - p₁ 2 * p₃ 0) * h₂ -
      (p₁ 0 * p₂ 2 - p₁ 2 * p₂ 0) * h₃
  have hl2 : l 2 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      (p₂ 0 * p₃ 1 - p₂ 1 * p₃ 0) * h₁ -
      (p₁ 0 * p₃ 1 - p₁ 1 * p₃ 0) * h₂ +
      (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * h₃
  by_contra hdet
  exact hl (by
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hl0).resolve_right hdet
    · exact (mul_eq_zero.mp hl1).resolve_right hdet
    · exact (mul_eq_zero.mp hl2).resolve_right hdet)

/-- Under Euclidean inversion `inversion D R`, the homogeneous area determinant from the pole `D`
scales by `(R / dist P₁ D) ^ 2 * (R / dist P₂ D) ^ 2`. -/
theorem det_affineToProj_inversion (D P₁ P₂ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Matrix.det ![affineToProj D, affineToProj (inversion D R P₁), affineToProj (inversion D R P₂)] =
      (R / dist P₁ D) ^ 2 * (R / dist P₂ D) ^ 2 *
        Matrix.det ![affineToProj D, affineToProj P₁, affineToProj P₂] := by
  rw [det_affineToProj, det_affineToProj]
  simp only [inversion, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, add_sub_cancel_right]
  ring

/-- Inversion of pole `D` preserves collinearity of triples passing through `D`
(`hagge_en.tex`, Section 2, line 90: `{D, A', X'}`, `{D, B', Y'}`, `{D, C', Z'}` are collinear). -/
theorem det_affineToProj_inversion_eq_zero_of_collinear {D A X : EuclideanSpace ℝ (Fin 2)}
    (R : ℝ) (hcol : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Matrix.det ![affineToProj D, affineToProj (inversion D R A), affineToProj (inversion D R X)] =
      0 := by
  rw [det_affineToProj_inversion]
  have hset : ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))) = {D, A, X} := by
    ext x; simp [or_left_comm]
  have hDAX : Collinear ℝ ({D, A, X} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ hcol
  rw [(affineToProj_det_eq_zero_iff_collinear D A X).mpr hDAX, mul_zero]

/-- If `D` does not lie on the line `PQ` (`¬ Collinear ℝ {P, Q, D}`), then for `R ≠ 0` the images
`P' = inversion D R P` and `Q' = inversion D R Q` are not collinear with `D`. -/
theorem det_affineToProj_inversion_ne_zero_of_not_collinear {D P Q : EuclideanSpace ℝ (Fin 2)}
    {R : ℝ} (hR : R ≠ 0)
    (hnot : ¬ Collinear ℝ ({P, Q, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Matrix.det ![affineToProj D, affineToProj (inversion D R P), affineToProj (inversion D R Q)] ≠
      0 := by
  have hDPQ : ¬ Collinear ℝ ({D, P, Q} : Set (EuclideanSpace ℝ (Fin 2))) := fun h ↦
    hnot (by
      have hset : ({P, Q, D} : Set (EuclideanSpace ℝ (Fin 2))) = {D, P, Q} := by
        ext x; simp [or_comm, or_left_comm]
      rwa [hset])
  have hdet : Matrix.det ![affineToProj D, affineToProj P, affineToProj Q] ≠ 0 :=
    fun h0 ↦ hDPQ ((affineToProj_det_eq_zero_iff_collinear D P Q).mp h0)
  have hPD : P ≠ D := fun h ↦ by subst h; apply hdet; rw [det_affineToProj]; ring
  have hQD : Q ≠ D := fun h ↦ by subst h; apply hdet; rw [det_affineToProj]; ring
  rw [det_affineToProj_inversion]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hPD)))
      (pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hQD))))
    hdet

/-- Every point `P ∈ S \ {D}` on a circle `S` passing through `D` maps under `inversion D R`
(`R ≠ 0`) to a point on the perpendicular bisector line
`perpBisectorCovector D (inversion D R S.center)`. -/
theorem dotProduct_perpBisectorCovector_inversion_eq_zero
    {S : Sphere (EuclideanSpace ℝ (Fin 2))} {D P : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : R ≠ 0) (hD : D ∈ S) (hP : P ∈ S) (hPD : P ≠ D) :
    dotProduct (perpBisectorCovector D (inversion D R S.center))
      (affineToProj (inversion D R P)) = 0 := by
  have hcD : S.center ≠ D := fun hc ↦ by
    have hrad : S.radius = 0 := (by simpa [mem_sphere, hc] using hD : 0 = S.radius).symm
    have : P = D := by simpa [mem_sphere, hc, hrad] using hP
    exact hPD this
  rw [dotProduct_perpBisectorCovector_affineToProj_eq_zero_iff,
    inversion_mem_perpBisector_inversion_iff hR hPD hcD]
  have hrD : dist D S.center = S.radius := hD
  have hrP : dist P S.center = S.radius := hP
  rw [hrP, ← hrD, dist_comm]

/-- A point `P ≠ D` lies on a circle `S` passing through `D` (with `S.center ≠ D`) if and only if
its inverse `inversion D R P` (`R ≠ 0`) lies on the image line
`perpBisectorCovector D (inversion D R S.center)`. -/
theorem dotProduct_perpBisectorCovector_inversion_eq_zero_iff
    {S : Sphere (EuclideanSpace ℝ (Fin 2))} {D P : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : R ≠ 0) (hD : D ∈ S) (hcD : S.center ≠ D) (hPD : P ≠ D) :
    dotProduct (perpBisectorCovector D (inversion D R S.center))
      (affineToProj (inversion D R P)) = 0 ↔ P ∈ S := by
  rw [dotProduct_perpBisectorCovector_affineToProj_eq_zero_iff,
    inversion_mem_perpBisector_inversion_iff hR hPD hcD, mem_sphere]
  have hrD : dist S.center D = S.radius := by rw [dist_comm]; exact hD
  rw [hrD]

/-- If three points `P, Q, U ∈ S \ {D}` lie on a circle `S` passing through `D`, then their images
`P', Q', U'` under `inversion D R` (`R ≠ 0`) are collinear
(`hagge_en.tex`, Section 2, line 90: `{A', B', W'}`, `{A', C', V'}`, `{B', C', U'}` are
collinear). -/
theorem det_affineToProj_inversion_eq_zero_of_mem_sphere
    {S : Sphere (EuclideanSpace ℝ (Fin 2))} {D P Q U : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : R ≠ 0) (hD : D ∈ S)
    (hP : P ∈ S) (hQ : Q ∈ S) (hU : U ∈ S)
    (hPD : P ≠ D) (hQD : Q ≠ D) (hUD : U ≠ D) :
    Matrix.det ![affineToProj (inversion D R P),
      affineToProj (inversion D R Q), affineToProj (inversion D R U)] = 0 := by
  have hcD : S.center ≠ D := fun hc ↦ by
    have hrad : S.radius = 0 := (by simpa [mem_sphere, hc] using hD : 0 = S.radius).symm
    exact hPD (by simpa [mem_sphere, hc, hrad] using hP)
  have hinv_ne : inversion D R S.center ≠ D := by
    rw [ne_eq, inversion_eq_center hR]
    exact hcD
  exact det_eq_zero_of_dotProduct_line_eq_zero
    (perpBisectorCovector_ne_zero hinv_ne)
    (dotProduct_perpBisectorCovector_inversion_eq_zero hR hD hP hPD)
    (dotProduct_perpBisectorCovector_inversion_eq_zero hR hD hQ hQD)
    (dotProduct_perpBisectorCovector_inversion_eq_zero hR hD hU hUD)

/-- **Inversion Preserves Pencil Involution Pairs** (`hagge_en.tex`, Section 2, line 90):
For six points `U, V, W, X, Y, Z ∈ ℝ² \ {D}` and `R ≠ 0`, if their images
`U', V', W', X', Y', Z'` under `inversion D R` form pencil involution pairs from `D`, then
`U, V, W, X, Y, Z` form pencil involution pairs from `D`. -/
theorem arePencilInvolutionPairs_of_inversion
    {D U V W X Y Z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : R ≠ 0)
    (hU : U ≠ D) (hV : V ≠ D) (hW : W ≠ D) (hX : X ≠ D) (hY : Y ≠ D) (hZ : Z ≠ D)
    (hinv : ArePencilInvolutionPairs (affineToProj D)
      (affineToProj (inversion D R U)) (affineToProj (inversion D R X))
      (affineToProj (inversion D R V)) (affineToProj (inversion D R Y))
      (affineToProj (inversion D R W)) (affineToProj (inversion D R Z))) :
    ArePencilInvolutionPairs (affineToProj D)
      (affineToProj U) (affineToProj X)
      (affineToProj V) (affineToProj Y)
      (affineToProj W) (affineToProj Z) := by
  rw [arePencilInvolutionPairs_iff, ← sub_eq_zero] at hinv ⊢
  simp only [det_affineToProj_inversion] at hinv
  set lU := (R / dist U D) ^ 2
  set lV := (R / dist V D) ^ 2
  set lW := (R / dist W D) ^ 2
  set lX := (R / dist X D) ^ 2
  set lY := (R / dist Y D) ^ 2
  set lZ := (R / dist Z D) ^ 2
  have hlU : lU ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hU))
  have hlV : lV ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hV))
  have hlW : lW ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hW))
  have hlX : lX ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hX))
  have hlY : lY ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hY))
  have hlZ : lZ ≠ 0 := pow_ne_zero 2 (div_ne_zero hR (dist_ne_zero.mpr hZ))
  have hcoef : lU * lV * lW ^ 2 * lX * lY * lZ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hlU hlV) (pow_ne_zero 2 hlW)) hlX) hlY) (pow_ne_zero 2 hlZ)
  have hfac :
      (lU * lV * lW ^ 2 * lX * lY * lZ ^ 2) *
        (Matrix.det ![affineToProj D, affineToProj U, affineToProj W] *
          Matrix.det ![affineToProj D, affineToProj V, affineToProj Z] *
          (Matrix.det ![affineToProj D, affineToProj X, affineToProj W] *
            Matrix.det ![affineToProj D, affineToProj Y, affineToProj Z]) -
        Matrix.det ![affineToProj D, affineToProj U, affineToProj Z] *
          Matrix.det ![affineToProj D, affineToProj V, affineToProj W] *
          (Matrix.det ![affineToProj D, affineToProj X, affineToProj Z] *
            Matrix.det ![affineToProj D, affineToProj Y, affineToProj W])) = 0 := by
    linear_combination hinv
  exact (mul_eq_zero.mp hfac).resolve_left hcoef

/-- Two distinct affine points `P ≠ Q` in `ℝ²` have non-vanishing homogeneous cross product
`affineToProj P ⨯₃ affineToProj Q ≠ 0`. -/
theorem affineToProj_crossProduct_ne_zero_of_ne {P Q : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) :
    affineToProj P ⨯₃ affineToProj Q ≠ 0 := by
  intro h0
  apply hPQ
  apply affineToProj_injective
  ext i; fin_cases i
  · have h1 := congrFun h0 1
    simp only [Fin.zero_eta, Fin.isValue, affineToProj_def, cross_apply,
      Matrix.cons_val, Pi.zero_apply] at h1 ⊢
    linarith
  · have h0' := congrFun h0 0
    simp only [Fin.mk_one, Fin.isValue, affineToProj_def, cross_apply,
      Matrix.cons_val, Pi.zero_apply] at h0' ⊢
    linarith
  · simp

end CircleAndInversionGeometry

section Theorem1Proof

/-- **Theorem 1 (Projective Closure Form)** (`hagge_en.tex`, Theorem 1, lines 54–56, and Section 2,
lines 86–95):
Let `ABC` be a triangle in the Euclidean plane, `D` a point not lying on the side lines of `ABC`,
and `Σ` a circle passing through `D` (and distinct from the circles `BCD`, `ACD`, `ABD`). If
`Σ \ {D}` meets the circles `BCD`, `ACD`, `ABD` at `U`, `V`, `W` and meets the lines `AD`, `BD`,
`CD` at `X`, `Y`, `Z`, respectively, then the lines `UX`, `VY`, `WZ` are concurrent in the
projective closure of the Euclidean plane. -/
theorem theorem1_hagge_circle_projective
    {A B C D U V W X Y Z : EuclideanSpace ℝ (Fin 2)}
    {Sigma S_BCD S_ACD S_ABD : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hABD : ¬ Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCD : ¬ Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCAD : ¬ Collinear ℝ ({C, A, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hDSigma : D ∈ Sigma)
    (hUSigma : U ∈ Sigma) (hVSigma : V ∈ Sigma) (hWSigma : W ∈ Sigma)
    (hXSigma : X ∈ Sigma) (hYSigma : Y ∈ Sigma) (hZSigma : Z ∈ Sigma)
    (hUD : U ≠ D) (hVD : V ≠ D) (hWD : W ≠ D)
    (hXD : X ≠ D) (hYD : Y ≠ D) (hZD : Z ≠ D)
    (hB_BCD : B ∈ S_BCD) (hC_BCD : C ∈ S_BCD) (hD_BCD : D ∈ S_BCD) (hU_BCD : U ∈ S_BCD)
    (hA_ACD : A ∈ S_ACD) (hC_ACD : C ∈ S_ACD) (hD_ACD : D ∈ S_ACD) (hV_ACD : V ∈ S_ACD)
    (hA_ABD : A ∈ S_ABD) (hB_ABD : B ∈ S_ABD) (hD_ABD : D ∈ S_ABD) (hW_ABD : W ∈ S_ABD)
    (hADX : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBDY : Collinear ℝ ({B, D, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCDZ : Collinear ℝ ({C, D, Z} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnotBC : ¬ (B ∈ Sigma ∧ C ∈ Sigma))
    (hnotAC : ¬ (A ∈ Sigma ∧ C ∈ Sigma))
    (hnotAB : ¬ (A ∈ Sigma ∧ B ∈ Sigma)) :
    AreConcurrent
      (affineToProj U ⨯₃ affineToProj X)
      (affineToProj V ⨯₃ affineToProj Y)
      (affineToProj W ⨯₃ affineToProj Z) := by
  have hAD : A ≠ D := fun h ↦ hABD <|
    (affineToProj_det_eq_zero_iff_collinear A B D).mp (by rw [h, det_affineToProj]; ring)
  have hBD : B ≠ D := fun h ↦ hBCD <|
    (affineToProj_det_eq_zero_iff_collinear B C D).mp (by rw [h, det_affineToProj]; ring)
  have hCD : C ≠ D := fun h ↦ hCAD <|
    (affineToProj_det_eq_zero_iff_collinear C A D).mp (by rw [h, det_affineToProj]; ring)
  have hcSigmaD : Sigma.center ≠ D := fun hc ↦ by
    have hrad : Sigma.radius = 0 :=
      (by simpa [mem_sphere, hc] using hDSigma : 0 = Sigma.radius).symm
    exact hUD (by simpa [mem_sphere, hc, hrad] using hUSigma)
  have hradSigma_pos : 0 ≤ Sigma.radius := by
    rw [← mem_sphere.mp hDSigma]; exact dist_nonneg
  have hradSigma_ne : Sigma.radius ≠ 0 := by
    rw [← mem_sphere.mp hDSigma]; exact dist_ne_zero.mpr hcSigmaD.symm
  let A' := inversion D 1 A
  let B' := inversion D 1 B
  let C' := inversion D 1 C
  let U' := inversion D 1 U
  let V' := inversion D 1 V
  let W' := inversion D 1 W
  let X' := inversion D 1 X
  let Y' := inversion D 1 Y
  let Z' := inversion D 1 Z
  let l := perpBisectorCovector D (inversion D 1 Sigma.center)
  have hinv_cD : inversion D 1 Sigma.center ≠ D := by
    rw [ne_eq, inversion_eq_center one_ne_zero]; exact hcSigmaD
  have hlD : dotProduct l (affineToProj D) ≠ 0 :=
    dotProduct_perpBisectorCovector_center_ne_zero hinv_cD
  have hlU : dotProduct l (affineToProj U') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hUSigma hUD
  have hlV : dotProduct l (affineToProj V') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hVSigma hVD
  have hlW : dotProduct l (affineToProj W') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hWSigma hWD
  have hlX : dotProduct l (affineToProj X') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hXSigma hXD
  have hlY : dotProduct l (affineToProj Y') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hYSigma hYD
  have hlZ : dotProduct l (affineToProj Z') = 0 :=
    dotProduct_perpBisectorCovector_inversion_eq_zero one_ne_zero hDSigma hZSigma hZD
  have hBCU : Matrix.det ![affineToProj B', affineToProj C', affineToProj U'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_mem_sphere one_ne_zero hD_BCD hB_BCD hC_BCD hU_BCD
      hBD hCD hUD
  have hACV : Matrix.det ![affineToProj A', affineToProj C', affineToProj V'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_mem_sphere one_ne_zero hD_ACD hA_ACD hC_ACD hV_ACD
      hAD hCD hVD
  have hABW : Matrix.det ![affineToProj A', affineToProj B', affineToProj W'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_mem_sphere one_ne_zero hD_ABD hA_ABD hB_ABD hW_ABD
      hAD hBD hWD
  have hDAX : Matrix.det ![affineToProj D, affineToProj A', affineToProj X'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_collinear 1 hADX
  have hDBY : Matrix.det ![affineToProj D, affineToProj B', affineToProj Y'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_collinear 1 hBDY
  have hDCZ : Matrix.det ![affineToProj D, affineToProj C', affineToProj Z'] = 0 :=
    det_affineToProj_inversion_eq_zero_of_collinear 1 hCDZ
  have hdetDBC : Matrix.det ![affineToProj D, affineToProj B', affineToProj C'] ≠ 0 :=
    det_affineToProj_inversion_ne_zero_of_not_collinear one_ne_zero hBCD
  have hdetDCA : Matrix.det ![affineToProj D, affineToProj C', affineToProj A'] ≠ 0 :=
    det_affineToProj_inversion_ne_zero_of_not_collinear one_ne_zero hCAD
  have hdetDAB : Matrix.det ![affineToProj D, affineToProj A', affineToProj B'] ≠ 0 :=
    det_affineToProj_inversion_ne_zero_of_not_collinear one_ne_zero hABD
  have hcross_ne_of_det : ∀ {u v w : Fin 3 → ℝ}, Matrix.det ![u, v, w] ≠ 0 →
      v ⨯₃ w ≠ 0 ∧ u ⨯₃ v ≠ 0 ∧ u ⨯₃ w ≠ 0 := fun {u v w} hdet ↦ by
    refine ⟨fun h ↦ hdet ?_, fun h ↦ hdet ?_, fun h ↦ hdet ?_⟩
    · have : Matrix.det ![u, v, w] = dotProduct u (v ⨯₃ w) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero]
    · have : Matrix.det ![u, v, w] = dotProduct w (u ⨯₃ v) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero]
    · have : Matrix.det ![u, v, w] = -dotProduct v (u ⨯₃ w) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero, neg_zero]
  have hBCl : (affineToProj B' ⨯₃ affineToProj C') ⨯₃ l ≠ 0 := by
    refine double_cross_line_ne_zero (hcross_ne_of_det hdetDBC).1 ?_
    by_contra hboth; push Not at hboth
    exact hnotBC
      ⟨(dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hBD).mp hboth.1,
       (dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hCD).mp hboth.2⟩
  have hACl : (affineToProj A' ⨯₃ affineToProj C') ⨯₃ l ≠ 0 := by
    have hAC_ne : affineToProj A' ⨯₃ affineToProj C' ≠ 0 := by
      intro h0; apply (hcross_ne_of_det hdetDCA).1
      have hswap : affineToProj C' ⨯₃ affineToProj A' = -(affineToProj A' ⨯₃ affineToProj C') := by
        ext i; fin_cases i <;> simp [cross_apply]; ring
      rw [hswap, h0, neg_zero]
    refine double_cross_line_ne_zero hAC_ne ?_
    by_contra hboth; push Not at hboth
    exact hnotAC
      ⟨(dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hAD).mp hboth.1,
       (dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hCD).mp hboth.2⟩
  have hABl : (affineToProj A' ⨯₃ affineToProj B') ⨯₃ l ≠ 0 := by
    refine double_cross_line_ne_zero (hcross_ne_of_det hdetDAB).1 ?_
    by_contra hboth; push Not at hboth
    exact hnotAB
      ⟨(dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hAD).mp hboth.1,
       (dotProduct_perpBisectorCovector_inversion_eq_zero_iff
          one_ne_zero hDSigma hcSigmaD hBD).mp hboth.2⟩
  have hDAl : (affineToProj D ⨯₃ affineToProj A') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det hdetDAB).2.1 (Or.inl hlD)
  have hDBl : (affineToProj D ⨯₃ affineToProj B') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det hdetDBC).2.1 (Or.inl hlD)
  have hDCl : (affineToProj D ⨯₃ affineToProj C') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det hdetDCA).2.1 (Or.inl hlD)
  have hinv_line : ArePencilInvolutionPairs (affineToProj D)
      (affineToProj U') (affineToProj X')
      (affineToProj V') (affineToProj Y')
      (affineToProj W') (affineToProj Z') :=
    desargues_involution_theorem hBCl hACl hABl hDAl hDBl hDCl
      hlU hlV hlW hlX hlY hlZ hBCU hACV hABW hDAX hDBY hDCZ
  have hinv_circle : ArePencilInvolutionPairs (affineToProj D)
      (affineToProj U) (affineToProj X)
      (affineToProj V) (affineToProj Y)
      (affineToProj W) (affineToProj Z) :=
    arePencilInvolutionPairs_of_inversion one_ne_zero hUD hVD hWD hXD hYD hZD hinv_line
  exact concurrent_chords_of_conic_involution (two_ne_zero : (2 : ℝ) ≠ 0)
    (sphereConicMatrix_isSymm Sigma)
    (sphereConicMatrix_det_ne_zero hradSigma_ne)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos D).mpr hDSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos U).mpr hUSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos V).mpr hVSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos W).mpr hWSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos X).mpr hXSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos Y).mpr hYSigma)
    ((isOnConic_sphereConicMatrix_affineToProj_iff hradSigma_pos Z).mpr hZSigma)
    (affineToProj_crossProduct_ne_zero_of_ne hUD)
    (affineToProj_crossProduct_ne_zero_of_ne hVD)
    (affineToProj_crossProduct_ne_zero_of_ne hWD)
    (affineToProj_crossProduct_ne_zero_of_ne hXD)
    (affineToProj_crossProduct_ne_zero_of_ne hYD)
    (affineToProj_crossProduct_ne_zero_of_ne hZD)
    hinv_circle

/-- **Theorem 1 (Euclidean Plane Concurrency Form)** (`hagge_en.tex`, Theorem 1, lines 54–56):
Under the hypotheses of Theorem 1, whenever the lines `UX` and `VY` are non-parallel, there exists
an affine point `P ∈ ℝ²` lying on all three lines `UX`, `VY`, `WZ` (so `{U, X, P}`, `{V, Y, P}`,
and `{W, Z, P}` are each collinear). -/
theorem theorem1_hagge_circle_euclidean
    {A B C D U V W X Y Z : EuclideanSpace ℝ (Fin 2)}
    {Sigma S_BCD S_ACD S_ABD : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hABD : ¬ Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCD : ¬ Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCAD : ¬ Collinear ℝ ({C, A, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hDSigma : D ∈ Sigma)
    (hUSigma : U ∈ Sigma) (hVSigma : V ∈ Sigma) (hWSigma : W ∈ Sigma)
    (hXSigma : X ∈ Sigma) (hYSigma : Y ∈ Sigma) (hZSigma : Z ∈ Sigma)
    (hUD : U ≠ D) (hVD : V ≠ D) (hWD : W ≠ D)
    (hXD : X ≠ D) (hYD : Y ≠ D) (hZD : Z ≠ D)
    (hB_BCD : B ∈ S_BCD) (hC_BCD : C ∈ S_BCD) (hD_BCD : D ∈ S_BCD) (hU_BCD : U ∈ S_BCD)
    (hA_ACD : A ∈ S_ACD) (hC_ACD : C ∈ S_ACD) (hD_ACD : D ∈ S_ACD) (hV_ACD : V ∈ S_ACD)
    (hA_ABD : A ∈ S_ABD) (hB_ABD : B ∈ S_ABD) (hD_ABD : D ∈ S_ABD) (hW_ABD : W ∈ S_ABD)
    (hADX : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBDY : Collinear ℝ ({B, D, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCDZ : Collinear ℝ ({C, D, Z} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnotBC : ¬ (B ∈ Sigma ∧ C ∈ Sigma))
    (hnotAC : ¬ (A ∈ Sigma ∧ C ∈ Sigma))
    (hnotAB : ¬ (A ∈ Sigma ∧ B ∈ Sigma))
    (hnp : ((affineToProj U ⨯₃ affineToProj X) ⨯₃ (affineToProj V ⨯₃ affineToProj Y)) 2 ≠ 0) :
    ∃ P : EuclideanSpace ℝ (Fin 2),
      Collinear ℝ ({U, X, P} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Collinear ℝ ({V, Y, P} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Collinear ℝ ({W, Z, P} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hconc := theorem1_hagge_circle_projective hABD hBCD hCAD hDSigma
    hUSigma hVSigma hWSigma hXSigma hYSigma hZSigma hUD hVD hWD hXD hYD hZD
    hB_BCD hC_BCD hD_BCD hU_BCD hA_ACD hC_ACD hD_ACD hV_ACD hA_ABD hB_ABD hD_ABD hW_ABD
    hADX hBDY hCDZ hnotBC hnotAC hnotAB
  rw [areConcurrent_iff, det_eq_zero_iff_concurrent_affine hnp] at hconc
  obtain ⟨P, h1, h2, h3⟩ := hconc
  have hdet_dot : ∀ u v w : Fin 3 → ℝ, Matrix.det ![u, v, w] = dotProduct (u ⨯₃ v) w := by
    intro u v w; rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  refine ⟨P, ?_, ?_, ?_⟩ <;>
    rw [← affineToProj_det_eq_zero_iff_collinear, hdet_dot] <;>
    assumption

end Theorem1Proof

section Theorem1Witness

/-- Concrete non-vacuity witness for Theorem 1 in `EuclideanSpace ℝ (Fin 2)` with rational
coordinates:
`D = (0, 0)`, `A = (2, 4)`, `B = (6/5, 8/5)`, `C = (-1, 3)`,
`Σ` centered at `(0, 5)` of radius `5`,
`U = (-45/41, 5/41)`, `V = (3, 1)`, `W = (0, 10)`,
`X = (4, 8)`, `Y = (24/5, 32/5)`, `Z = (-3, 9)`,
whose chord lines `UX`, `VY`, `WZ` concur at `P = (27/4, 49/4)`. -/
theorem theorem1_hagge_circle_witness :
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let A : EuclideanSpace ℝ (Fin 2) := !₂[2, 4]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[6 / 5, 8 / 5]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-1, 3]
    let U : EuclideanSpace ℝ (Fin 2) := !₂[-45 / 41, 5 / 41]
    let V : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
    let W : EuclideanSpace ℝ (Fin 2) := !₂[0, 10]
    let X : EuclideanSpace ℝ (Fin 2) := !₂[4, 8]
    let Y : EuclideanSpace ℝ (Fin 2) := !₂[24 / 5, 32 / 5]
    let Z : EuclideanSpace ℝ (Fin 2) := !₂[-3, 9]
    let P : EuclideanSpace ℝ (Fin 2) := !₂[27 / 4, 49 / 4]
    let Sigma : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[0, 5], 5⟩
    let S_BCD : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[-5 / 13, 20 / 13], Real.sqrt (425 / 169)⟩
    let S_ACD : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[1, 2], Real.sqrt 5⟩
    let S_ABD : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨!₂[-5, 5], Real.sqrt 50⟩
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({C, A, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    D ∈ Sigma ∧ U ∈ Sigma ∧ V ∈ Sigma ∧ W ∈ Sigma ∧ X ∈ Sigma ∧ Y ∈ Sigma ∧ Z ∈ Sigma ∧
    U ≠ D ∧ V ≠ D ∧ W ≠ D ∧ X ≠ D ∧ Y ≠ D ∧ Z ≠ D ∧
    B ∈ S_BCD ∧ C ∈ S_BCD ∧ D ∈ S_BCD ∧ U ∈ S_BCD ∧
    A ∈ S_ACD ∧ C ∈ S_ACD ∧ D ∈ S_ACD ∧ V ∈ S_ACD ∧
    A ∈ S_ABD ∧ B ∈ S_ABD ∧ D ∈ S_ABD ∧ W ∈ S_ABD ∧
    Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Collinear ℝ ({B, D, Y} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Collinear ℝ ({C, D, Z} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ (B ∈ Sigma ∧ C ∈ Sigma) ∧
    ¬ (A ∈ Sigma ∧ C ∈ Sigma) ∧
    ¬ (A ∈ Sigma ∧ B ∈ Sigma) ∧
    ((affineToProj U ⨯₃ affineToProj X) ⨯₃ (affineToProj V ⨯₃ affineToProj Y)) 2 ≠ 0 ∧
    Collinear ℝ ({U, X, P} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Collinear ℝ ({V, Y, P} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Collinear ℝ ({W, Z, P} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    AreConcurrent
      (affineToProj U ⨯₃ affineToProj X)
      (affineToProj V ⨯₃ affineToProj Y)
      (affineToProj W ⨯₃ affineToProj Z) := by
  dsimp only
  have hmem_sq : ∀ (c p : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r →
      (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 →
      p ∈ (⟨c, r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := fun c p r hr hp ↦ by
    rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, dist_sq_euclideanFin2]
    simpa using hp
  have hmem_sqrt : ∀ (c p : EuclideanSpace ℝ (Fin 2)) (s : ℝ), 0 ≤ s →
      (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = s →
      p ∈ (⟨c, Real.sqrt s⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := fun c p s hs hp ↦
    hmem_sq c p (Real.sqrt s) (Real.sqrt_nonneg s) (by rwa [Real.sq_sqrt hs])
  have hnot_mem : ∀ (p : EuclideanSpace ℝ (Fin 2)),
      (p 0 - 0) ^ 2 + (p 1 - 5) ^ 2 ≠ 5 ^ 2 →
      p ∉ (⟨!₂[0, 5], 5⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := fun p hne hp ↦ hne (by
    have hsq : dist p !₂[0, 5] ^ 2 = 5 ^ 2 := by rw [mem_sphere.mp hp]
    rw [dist_sq_euclideanFin2] at hsq
    simpa using hsq)
  have hB_not : !₂[(6 : ℝ) / 5, 8 / 5] ∉ (⟨!₂[0, 5], 5⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hnot_mem _ (by norm_num)
  have hA_not : !₂[(2 : ℝ), 4] ∉ (⟨!₂[0, 5], 5⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) :=
    hnot_mem _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_,
    hmem_sq _ _ 5 (by norm_num) (by norm_num), hmem_sq _ _ 5 (by norm_num) (by norm_num),
    hmem_sq _ _ 5 (by norm_num) (by norm_num), hmem_sq _ _ 5 (by norm_num) (by norm_num),
    hmem_sq _ _ 5 (by norm_num) (by norm_num), hmem_sq _ _ 5 (by norm_num) (by norm_num),
    hmem_sq _ _ 5 (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_,
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    hmem_sqrt _ _ _ (by norm_num) (by norm_num), hmem_sqrt _ _ _ (by norm_num) (by norm_num),
    ?_, ?_, ?_,
    fun h ↦ hB_not h.1, fun h ↦ hA_not h.1, fun h ↦ hA_not h.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at this
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at this
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h; norm_num at this
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at this
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at this
  · intro h; have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h; norm_num at this
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · simp [affineToProj_def, cross_apply]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj]; norm_num
  · rw [areConcurrent_iff, det_row3]
    simp [affineToProj_def, cross_apply]
    norm_num

end Theorem1Witness

end Papers.arxiv_2311_15645
