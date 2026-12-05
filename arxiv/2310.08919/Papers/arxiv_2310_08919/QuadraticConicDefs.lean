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

/-!
# General Quadratic Conic Equation and Axial Affinities

This module provides the shared bivariate quadratic conic carrier `QuadraticConic` (diameters,
conjugate directions, center, asymptotes, symmetry axes) and general axial (skew) affinities used
across Section 5 of Ákos G. Horváth, *Elementary Constructions of conic sections*,
`arXiv:2310.08919v1`.

## Main declarations

* `Papers.arxiv_2310_08919.QuadraticConic`: bivariate quadratic equation
  `A * x^2 + B * x * y + C * y^2 + D * x + E * y + F = 0` on `Plane`, with `eval`, `locus`,
  `discriminant`, `det3`, `IsNonDegenerate`, `IsEllipse`, `IsParabola`, `IsHyperbola`, `center`,
  `diameter`, `IsConjugateDirections`, `asymptoteQuad`, `IsAsymptote`, and `IsSymmetryAxis`.
* `Papers.arxiv_2310_08919.lineLinear`: affine line defined by `a * x + b * y + c = 0`.
* `Papers.arxiv_2310_08919.reflectAcross`: orthogonal reflection across a nonempty affine
  subspace.
* `Papers.arxiv_2310_08919.axialAffinity`: invertible axial (skew) affinity fixing an axis line
  `l` pointwise and translating along `w` proportionally to signed normal coordinate
  `n ∈ l.directionᗮ` (with `1 + ⟪w, n⟫ ≠ 0`), specializing to a shear when `w ∈ l.direction`.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### General Quadratic Conic Equation and Diameter API -/

/-- Coefficients of a general bivariate quadratic equation
`A * x^2 + B * x * y + C * y^2 + D * x + E * y + F = 0` on `Plane`. -/
@[ext]
structure QuadraticConic where
  /-- Coefficient of `x^2`. -/
  A : ℝ
  /-- Coefficient of `x * y`. -/
  B : ℝ
  /-- Coefficient of `y^2`. -/
  C : ℝ
  /-- Coefficient of `x`. -/
  D : ℝ
  /-- Coefficient of `y`. -/
  E : ℝ
  /-- Constant term. -/
  F : ℝ

/-- Evaluate the quadratic polynomial of `q` at `P : Plane`. -/
def QuadraticConic.eval (q : QuadraticConic) (P : Plane) : ℝ :=
  q.A * (P 0) ^ 2 + q.B * (P 0) * (P 1) + q.C * (P 1) ^ 2 +
    q.D * (P 0) + q.E * (P 1) + q.F

theorem QuadraticConic.eval_def (q : QuadraticConic) :
    q.eval = fun P ↦ q.A * (P 0) ^ 2 + q.B * (P 0) * (P 1) + q.C * (P 1) ^ 2 +
      q.D * (P 0) + q.E * (P 1) + q.F := by
  unfold QuadraticConic.eval; rfl

@[simp]
theorem QuadraticConic.eval_apply (q : QuadraticConic) (P : Plane) :
    q.eval P = q.A * (P 0) ^ 2 + q.B * (P 0) * (P 1) + q.C * (P 1) ^ 2 +
      q.D * (P 0) + q.E * (P 1) + q.F := by
  unfold QuadraticConic.eval; rfl

/-- Zero locus `{P : Plane | q.eval P = 0}` of a quadratic conic `q`. -/
def QuadraticConic.locus (q : QuadraticConic) : Set Plane :=
  {P | q.eval P = 0}

theorem QuadraticConic.locus_def (q : QuadraticConic) :
    q.locus = {P | q.eval P = 0} := by
  unfold QuadraticConic.locus; rfl

@[simp]
theorem QuadraticConic.mem_locus_iff {q : QuadraticConic} {P : Plane} :
    P ∈ q.locus ↔ q.eval P = 0 := by
  unfold QuadraticConic.locus; rfl

/-- Quadratic discriminant `B^2 - 4 * A * C` of `q`. -/
def QuadraticConic.discriminant (q : QuadraticConic) : ℝ :=
  q.B ^ 2 - 4 * q.A * q.C

theorem QuadraticConic.discriminant_def (q : QuadraticConic) :
    q.discriminant = q.B ^ 2 - 4 * q.A * q.C := by
  unfold QuadraticConic.discriminant; rfl

@[simp]
theorem QuadraticConic.discriminant_apply (q : QuadraticConic) :
    q.discriminant = q.B ^ 2 - 4 * q.A * q.C := by
  unfold QuadraticConic.discriminant; rfl

/-- Scaled `3 × 3` symmetric matrix determinant `4 * det M₃` governing non-degeneracy of `q`. -/
def QuadraticConic.det3 (q : QuadraticConic) : ℝ :=
  4 * q.A * q.C * q.F + q.B * q.D * q.E - q.A * q.E ^ 2 - q.C * q.D ^ 2 - q.F * q.B ^ 2

theorem QuadraticConic.det3_def (q : QuadraticConic) :
    q.det3 = 4 * q.A * q.C * q.F + q.B * q.D * q.E -
      q.A * q.E ^ 2 - q.C * q.D ^ 2 - q.F * q.B ^ 2 := by
  unfold QuadraticConic.det3; rfl

@[simp]
theorem QuadraticConic.det3_apply (q : QuadraticConic) :
    q.det3 = 4 * q.A * q.C * q.F + q.B * q.D * q.E -
      q.A * q.E ^ 2 - q.C * q.D ^ 2 - q.F * q.B ^ 2 := by
  unfold QuadraticConic.det3; rfl

/-- A quadratic conic is non-degenerate when its `3 × 3` symmetric determinant is nonzero. -/
def QuadraticConic.IsNonDegenerate (q : QuadraticConic) : Prop :=
  q.det3 ≠ 0

theorem QuadraticConic.isNonDegenerate_def (q : QuadraticConic) :
    q.IsNonDegenerate ↔ q.det3 ≠ 0 := by
  unfold QuadraticConic.IsNonDegenerate; rfl

@[simp]
theorem QuadraticConic.isNonDegenerate_iff (q : QuadraticConic) :
    q.IsNonDegenerate ↔ q.det3 ≠ 0 := by
  unfold QuadraticConic.IsNonDegenerate; rfl

/-- A quadratic conic is an ellipse when it is non-degenerate and `B^2 - 4 * A * C < 0`. -/
def QuadraticConic.IsEllipse (q : QuadraticConic) : Prop :=
  q.IsNonDegenerate ∧ q.discriminant < 0

theorem QuadraticConic.isEllipse_def (q : QuadraticConic) :
    q.IsEllipse ↔ q.IsNonDegenerate ∧ q.discriminant < 0 := by
  unfold QuadraticConic.IsEllipse; rfl

@[simp]
theorem QuadraticConic.isEllipse_iff (q : QuadraticConic) :
    q.IsEllipse ↔ q.IsNonDegenerate ∧ q.discriminant < 0 := by
  unfold QuadraticConic.IsEllipse; rfl

/-- A quadratic conic is a parabola when it is non-degenerate and `B^2 - 4 * A * C = 0`. -/
def QuadraticConic.IsParabola (q : QuadraticConic) : Prop :=
  q.IsNonDegenerate ∧ q.discriminant = 0

theorem QuadraticConic.isParabola_def (q : QuadraticConic) :
    q.IsParabola ↔ q.IsNonDegenerate ∧ q.discriminant = 0 := by
  unfold QuadraticConic.IsParabola; rfl

@[simp]
theorem QuadraticConic.isParabola_iff (q : QuadraticConic) :
    q.IsParabola ↔ q.IsNonDegenerate ∧ q.discriminant = 0 := by
  unfold QuadraticConic.IsParabola; rfl

/-- A quadratic conic is a hyperbola when it is non-degenerate and `0 < B^2 - 4 * A * C`. -/
def QuadraticConic.IsHyperbola (q : QuadraticConic) : Prop :=
  q.IsNonDegenerate ∧ 0 < q.discriminant

theorem QuadraticConic.isHyperbola_def (q : QuadraticConic) :
    q.IsHyperbola ↔ q.IsNonDegenerate ∧ 0 < q.discriminant := by
  unfold QuadraticConic.IsHyperbola; rfl

@[simp]
theorem QuadraticConic.isHyperbola_iff (q : QuadraticConic) :
    q.IsHyperbola ↔ q.IsNonDegenerate ∧ 0 < q.discriminant := by
  unfold QuadraticConic.IsHyperbola; rfl

/-- Center `O` of a central quadratic conic (`q.discriminant ≠ 0`), solving
`2 * A * x + B * y + D = 0` and `B * x + 2 * C * y + E = 0`. -/
noncomputable def QuadraticConic.center (q : QuadraticConic) : Plane :=
  mkPlane ((2 * q.C * q.D - q.B * q.E) / q.discriminant)
    ((2 * q.A * q.E - q.B * q.D) / q.discriminant)

theorem QuadraticConic.center_def (q : QuadraticConic) :
    q.center = mkPlane ((2 * q.C * q.D - q.B * q.E) / q.discriminant)
      ((2 * q.A * q.E - q.B * q.D) / q.discriminant) := by
  unfold QuadraticConic.center; rfl

@[simp]
theorem QuadraticConic.center_apply_zero (q : QuadraticConic) :
    q.center 0 = (2 * q.C * q.D - q.B * q.E) / q.discriminant := by
  rw [QuadraticConic.center_def, mkPlane_apply_zero]

@[simp]
theorem QuadraticConic.center_apply_one (q : QuadraticConic) :
    q.center 1 = (2 * q.A * q.E - q.B * q.D) / q.discriminant := by
  rw [QuadraticConic.center_def, mkPlane_apply_one]

/-- Affine subspace `{P : Plane | a * P 0 + b * P 1 + c = 0}` defined by a linear equation. -/
def lineLinear (a b c : ℝ) : AffineSubspace ℝ Plane where
  carrier := {P | a * P 0 + b * P 1 + c = 0}
  smul_vsub_vadd_mem' r p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change a * (r • (p₁ -ᵥ p₂) +ᵥ p₃) 0 + b * (r • (p₁ -ᵥ p₂) +ᵥ p₃) 1 + c = 0
    change a * p₁ 0 + b * p₁ 1 + c = 0 at hp₁
    change a * p₂ 0 + b * p₂ 1 + c = 0 at hp₂
    change a * p₃ 0 + b * p₃ 1 + c = 0 at hp₃
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    linear_combination r * hp₁ - r * hp₂ + hp₃

theorem lineLinear_def (a b c : ℝ) :
    (lineLinear a b c : Set Plane) = {P | a * P 0 + b * P 1 + c = 0} := by
  unfold lineLinear; rfl

@[simp]
theorem mem_lineLinear_iff {a b c : ℝ} {P : Plane} :
    P ∈ lineLinear a b c ↔ a * P 0 + b * P 1 + c = 0 := by
  unfold lineLinear; rfl

/-- Diameter of `q` conjugate to the chord direction `v`. -/
def QuadraticConic.diameter (q : QuadraticConic) (v : Plane) : AffineSubspace ℝ Plane :=
  lineLinear (2 * q.A * v 0 + q.B * v 1) (q.B * v 0 + 2 * q.C * v 1) (q.D * v 0 + q.E * v 1)

theorem QuadraticConic.diameter_def (q : QuadraticConic) (v : Plane) :
    q.diameter v =
      lineLinear (2 * q.A * v 0 + q.B * v 1) (q.B * v 0 + 2 * q.C * v 1)
        (q.D * v 0 + q.E * v 1) := by
  unfold QuadraticConic.diameter; rfl

@[simp]
theorem QuadraticConic.mem_diameter_iff {q : QuadraticConic} {v P : Plane} :
    P ∈ q.diameter v ↔
      (2 * q.A * v 0 + q.B * v 1) * P 0 + (q.B * v 0 + 2 * q.C * v 1) * P 1 +
        (q.D * v 0 + q.E * v 1) = 0 := by
  rw [QuadraticConic.diameter_def, mem_lineLinear_iff]

/-- Two directions `v` and `v'` are conjugate with respect to `q`. -/
def QuadraticConic.IsConjugateDirections (q : QuadraticConic) (v v' : Plane) : Prop :=
  2 * q.A * v 0 * v' 0 + q.B * (v 0 * v' 1 + v 1 * v' 0) + 2 * q.C * v 1 * v' 1 = 0

theorem QuadraticConic.isConjugateDirections_def (q : QuadraticConic) (v v' : Plane) :
    q.IsConjugateDirections v v' ↔
      2 * q.A * v 0 * v' 0 + q.B * (v 0 * v' 1 + v 1 * v' 0) + 2 * q.C * v 1 * v' 1 = 0 := by
  unfold QuadraticConic.IsConjugateDirections; rfl

@[simp]
theorem QuadraticConic.isConjugateDirections_iff {q : QuadraticConic} {v v' : Plane} :
    q.IsConjugateDirections v v' ↔
      2 * q.A * v 0 * v' 0 + q.B * (v 0 * v' 1 + v 1 * v' 0) + 2 * q.C * v 1 * v' 1 = 0 := by
  unfold QuadraticConic.IsConjugateDirections; rfl

/-- Homogeneous quadratic form `A * v₀^2 + B * v₀ * v₁ + C * v₁^2` determining asymptotes. -/
def QuadraticConic.asymptoteQuad (q : QuadraticConic) (v : Plane) : ℝ :=
  q.A * (v 0) ^ 2 + q.B * (v 0) * (v 1) + q.C * (v 1) ^ 2

theorem QuadraticConic.asymptoteQuad_def (q : QuadraticConic) :
    q.asymptoteQuad = fun v ↦ q.A * (v 0) ^ 2 + q.B * (v 0) * (v 1) + q.C * (v 1) ^ 2 := by
  unfold QuadraticConic.asymptoteQuad; rfl

@[simp]
theorem QuadraticConic.asymptoteQuad_apply (q : QuadraticConic) (v : Plane) :
    q.asymptoteQuad v = q.A * (v 0) ^ 2 + q.B * (v 0) * (v 1) + q.C * (v 1) ^ 2 := by
  unfold QuadraticConic.asymptoteQuad; rfl

/-- A line `L` is an asymptote of `q` when `q` is a hyperbola, `L` passes through `q.center`,
and every direction vector `v ∈ L.direction` satisfies `q.asymptoteQuad v = 0`. -/
def QuadraticConic.IsAsymptote (q : QuadraticConic) (L : AffineSubspace ℝ Plane) : Prop :=
  q.IsHyperbola ∧ IsLine L ∧ q.center ∈ L ∧ ∀ v ∈ L.direction, q.asymptoteQuad v = 0

theorem QuadraticConic.isAsymptote_def (q : QuadraticConic) (L : AffineSubspace ℝ Plane) :
    q.IsAsymptote L ↔
      q.IsHyperbola ∧ IsLine L ∧ q.center ∈ L ∧ ∀ v ∈ L.direction, q.asymptoteQuad v = 0 := by
  unfold QuadraticConic.IsAsymptote; rfl

@[simp]
theorem QuadraticConic.isAsymptote_iff {q : QuadraticConic} {L : AffineSubspace ℝ Plane} :
    q.IsAsymptote L ↔
      q.IsHyperbola ∧ IsLine L ∧ q.center ∈ L ∧ ∀ v ∈ L.direction, q.asymptoteQuad v = 0 := by
  unfold QuadraticConic.IsAsymptote; rfl

/-- Orthogonal reflection of a point `P` across a nonempty affine subspace `t` of `Plane`. -/
noncomputable def reflectAcross (t : AffineSubspace ℝ Plane) [Nonempty t] (P : Plane) : Plane :=
  2 • affineProj t P - P

theorem reflectAcross_def (t : AffineSubspace ℝ Plane) [Nonempty t] :
    reflectAcross t = fun P ↦ 2 • affineProj t P - P := by
  unfold reflectAcross; rfl

@[simp]
theorem reflectAcross_apply (t : AffineSubspace ℝ Plane) [Nonempty t] (P : Plane) :
    reflectAcross t P = 2 • affineProj t P - P := by
  unfold reflectAcross; rfl

/-- A line `t` is a symmetry axis of `q` when orthogonal reflection across `t` preserves
`q.eval` (and hence `q.locus`). -/
def QuadraticConic.IsSymmetryAxis (q : QuadraticConic) (t : AffineSubspace ℝ Plane) : Prop :=
  ∃ ht : IsLine t, ∀ P : Plane,
    have : Nonempty t := ht.nonempty.to_subtype
    q.eval (reflectAcross t P) = q.eval P

theorem QuadraticConic.isSymmetryAxis_def (q : QuadraticConic) (t : AffineSubspace ℝ Plane) :
    q.IsSymmetryAxis t ↔ ∃ ht : IsLine t, ∀ P : Plane,
      have : Nonempty t := ht.nonempty.to_subtype
      q.eval (reflectAcross t P) = q.eval P := by
  unfold QuadraticConic.IsSymmetryAxis; rfl

/-! ### General Axial (Skew) Affinity -/

private lemma inner_sub_proj_of_orth {l : AffineSubspace ℝ Plane} [Nonempty l]
    {n : Plane} (hn : n ∈ l.directionᗮ) (P : Plane) (p₀ : Plane) (hp₀ : p₀ ∈ l) :
    ⟪P - affineProj l P, n⟫ = ⟪P - p₀, n⟫ := by
  have h1 : P - p₀ = (P - affineProj l P) + (affineProj l P - p₀) := by abel
  have h2 : affineProj l P - p₀ ∈ l.direction :=
    AffineSubspace.vsub_mem_direction (affineProj_mem l P) hp₀
  rw [h1, inner_add_left, Submodule.inner_right_of_mem_orthogonal h2 hn, add_zero]

/-- General invertible axial (skew) affinity with axis `l`, normal vector `n ∈ l.directionᗮ`,
and displacement vector `w` satisfying `1 + ⟪w, n⟫ ≠ 0`:
`P ↦ P + ⟪P - affineProj l P, n⟫ • w`.
It fixes every point of `l`, preserves lines and conics, and specializes to a shear when
`w ∈ l.direction` (where `⟪w, n⟫ = 0`). -/
noncomputable def axialAffinity (l : AffineSubspace ℝ Plane) [Nonempty l]
    (w n : Plane) (hn : n ∈ l.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0) : Plane ≃ᵃ[ℝ] Plane where
  toFun P := P + ⟪P - affineProj l P, n⟫ • w
  invFun P := P - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w
  left_inv P := by
    dsimp only
    have hP0 := affineProj_mem l P
    have hinner : ⟪P + ⟪P - affineProj l P, n⟫ • w - affineProj l (P + ⟪P - affineProj l P, n⟫ • w),
        n⟫ = (1 + ⟪w, n⟫) * ⟪P - affineProj l P, n⟫ := by
      rw [inner_sub_proj_of_orth hn _ (affineProj l P) hP0]
      have hsub : P + ⟪P - affineProj l P, n⟫ • w - affineProj l P =
          (P - affineProj l P) + ⟪P - affineProj l P, n⟫ • w := by abel
      rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      ring
    rw [hinner, mul_div_cancel_left₀ _ hdet]
    abel
  right_inv P := by
    dsimp only
    have hP0 := affineProj_mem l P
    have hinner : ⟪P - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w -
        affineProj l (P - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w), n⟫ =
        ⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫) := by
      rw [inner_sub_proj_of_orth hn _ (affineProj l P) hP0]
      have hsub : P - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w - affineProj l P =
          (P - affineProj l P) - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w := by abel
      rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      field_simp [hdet]
      ring
    rw [hinner]
    abel
  linear :=
    { toFun := fun v ↦ v + ⟪v, n⟫ • w
      invFun := fun v ↦ v - (⟪v, n⟫ / (1 + ⟪w, n⟫)) • w
      map_add' := fun v₁ v₂ ↦ by rw [inner_add_left]; module
      map_smul' := fun r v ↦ by
        simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply]; module
      left_inv := fun v ↦ by
        dsimp only
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        have h : (⟪v, n⟫ + ⟪v, n⟫ * ⟪w, n⟫) / (1 + ⟪w, n⟫) = ⟪v, n⟫ := by
          field_simp [hdet]
        rw [h]; abel
      right_inv := fun v ↦ by
        dsimp only
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        have h : ⟪v, n⟫ - ⟪v, n⟫ / (1 + ⟪w, n⟫) * ⟪w, n⟫ = ⟪v, n⟫ / (1 + ⟪w, n⟫) := by
          field_simp [hdet]; ring
        rw [h]; abel }
  map_vadd' P v := by
    simp only [vadd_eq_add, Equiv.coe_fn_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hP0 := affineProj_mem l P
    rw [inner_sub_proj_of_orth hn (v + P) (affineProj l P) hP0]
    have hsub : v + P - affineProj l P = v + (P - affineProj l P) := by abel
    rw [hsub, inner_add_left]
    module

@[simp]
theorem axialAffinity_apply (l : AffineSubspace ℝ Plane) [Nonempty l]
    (w n : Plane) (hn : n ∈ l.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0) (P : Plane) :
    axialAffinity l w n hn hdet P = P + ⟪P - affineProj l P, n⟫ • w := by
  unfold axialAffinity; rfl

@[simp]
theorem axialAffinity_symm_apply (l : AffineSubspace ℝ Plane) [Nonempty l]
    (w n : Plane) (hn : n ∈ l.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0) (P : Plane) :
    (axialAffinity l w n hn hdet).symm P =
      P - (⟪P - affineProj l P, n⟫ / (1 + ⟪w, n⟫)) • w := by
  unfold axialAffinity; rfl

theorem axialAffinity_apply_of_mem {l : AffineSubspace ℝ Plane} [Nonempty l]
    (w n : Plane) (hn : n ∈ l.directionᗮ) (hdet : 1 + ⟪w, n⟫ ≠ 0) {P : Plane} (hP : P ∈ l) :
    axialAffinity l w n hn hdet P = P := by
  simp [affineProj_eq_self_of_mem hP]

end

end Papers.arxiv_2310_08919
