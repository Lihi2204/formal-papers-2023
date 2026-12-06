module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang,
"Geometry-informed dynamic mode decomposition in origami dynamics", arXiv:2303.04323 (v1),
https://arxiv.org/abs/2303.04323v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Kresling Origami 3D Kinematics

This module formalizes the three-dimensional Euclidean geometry and kinematic constraint equations
of a single Kresling origami unit cell in `EuclideanSpace ℝ (Fin 3)`, together with its
planar reflection chirality duality and the concrete experimental and numerical cell designs from
Li, Miyazawa, Yamaguchi, Kevrekidis, and Yang (`arXiv:2303.04323v1`).

## Main declarations

* `Papers.arxiv_2303_04323.KreslingDesign`, `Papers.arxiv_2303_04323.KreslingDesign.Admissible`,
  `Papers.arxiv_2303_04323.KreslingDesign.mirror`: geometric design record `(N, R, h₀, θ₀)`,
  admissibility
  predicate (`3 ≤ N`, `0 < R`, `0 < h₀`), and chiral sign reversal `θ₀ ↦ -θ₀`.
* `Papers.arxiv_2303_04323.KreslingDesign.bottomVertex`,
  `Papers.arxiv_2303_04323.KreslingDesign.topVertex`,
  `Papers.arxiv_2303_04323.KreslingDesign.baseChordMidpoint`,
  `Papers.arxiv_2303_04323.KreslingDesign.radialBisector`: 3D polygonal cylinder vertices,
  bottom-chord
  midpoints, and unit radial bisectors in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2303_04323.KreslingDesign.height`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseLengthA`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseLengthB`,
  `Papers.arxiv_2303_04323.KreslingDesign.inwardProjection`,
  `Papers.arxiv_2303_04323.KreslingDesign.foldingAngle`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseVerticalAngleA`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseVerticalAngleB`,
  `Papers.arxiv_2303_04323.KreslingDesign.geomParamVec`: kinematic variables `(h, a, b, Ψ, α, β)`
  and the
  10-dimensional geometric parameter vector `g` bundling `(h, a, b, Ψ, α, β, sin α, cos α, sin β,
  cos β)`.
* `Papers.arxiv_2303_04323.KreslingDesign.topVertex_sub_bottomVertex_coord2`,
  `Papers.arxiv_2303_04323.KreslingDesign.dist_topVertex_bottomVertex_succ`,
  `Papers.arxiv_2303_04323.KreslingDesign.dist_topVertex_bottomVertex`,
  `Papers.arxiv_2303_04323.KreslingDesign.inner_baseChordMidpoint_sub_topVertex_radialBisector`,
  `Papers.arxiv_2303_04323.KreslingDesign.tan_foldingAngle_eq`,
  `Papers.arxiv_2303_04323.KreslingDesign.cos_creaseVerticalAngleA`,
  `Papers.arxiv_2303_04323.KreslingDesign.sin_creaseVerticalAngleA`,
  `Papers.arxiv_2303_04323.KreslingDesign.cos_creaseVerticalAngleB`,
  `Papers.arxiv_2303_04323.KreslingDesign.sin_creaseVerticalAngleB`: exact 3D Euclidean
  derivations of the
  height, valley/mountain crease lengths, facet dihedral folding angle, and vertical crease angles.
* `Papers.arxiv_2303_04323.reflectXZ`, `Papers.arxiv_2303_04323.reflectXZ_bottomVertex`,
  `Papers.arxiv_2303_04323.reflectXZ_topVertex`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseLengthA_mirror`,
  `Papers.arxiv_2303_04323.KreslingDesign.creaseLengthB_mirror`,
  `Papers.arxiv_2303_04323.KreslingDesign.foldingAngle_mirror`: linear isometry across the
  `xz`-plane
  interchanging opposite chiralities and swapping crease branches `a ↔ b`.
* `Papers.arxiv_2303_04323.chainCellDesign`, `Papers.arxiv_2303_04323.dualCellDesign`,
  `Papers.arxiv_2303_04323.admissible_chainCellDesign`,
  `Papers.arxiv_2303_04323.admissible_dualCellDesign`,
  `Papers.arxiv_2303_04323.inwardProjection_pos_chainCellDesign`,
  `Papers.arxiv_2303_04323.foldingAngle_mem_Ioo_chainCellDesign`,
  `Papers.arxiv_2303_04323.creaseLengthA_lt_creaseLengthB_chainCellDesign`: concrete cell
  parameters for the
  origami chain (`N = 6`, `R = 36 mm`, `h₀ = 30 mm`, `θ₀ = 70°`) and dual origami structure
  (`N = 6`, `R = 36 mm`, `h₀ = 50 mm`, `θ₀ = 70°`) together with reference equilibrium properties.

## Source correspondence

* `arXiv:2303.04323v1`:
  - Section II (, Eqs. (1)–(4), Fig. 1(a)–(b)): `KreslingDesign`, `bottomVertex`,
    `topVertex`, `baseChordMidpoint`, `radialBisector`, `height`, `creaseLengthA`, `creaseLengthB`,
    `inwardProjection`, `foldingAngle`, `creaseVerticalAngleA`, `creaseVerticalAngleB`,
    `geomParamVec`, `topVertex_sub_bottomVertex_coord2`, `dist_topVertex_bottomVertex_succ`,
    `dist_topVertex_bottomVertex`, `inner_baseChordMidpoint_sub_topVertex_radialBisector`,
    `tan_foldingAngle_eq`, `cos_creaseVerticalAngleA`, `sin_creaseVerticalAngleA`,
    `cos_creaseVerticalAngleB`, `sin_creaseVerticalAngleB`.
  - Section III & Appendix A (Table I and dual origami experimental parameters):
    `chainCellDesign`, `dualCellDesign`, `admissible_chainCellDesign`, `admissible_dualCellDesign`,
    `inwardProjection_pos_chainCellDesign`, `foldingAngle_mem_Ioo_chainCellDesign`,
    `creaseLengthA_lt_creaseLengthB_chainCellDesign`.
  - Opposite-chirality reflection symmetry (Fig. 2(a) & Fig. 4(a)): `KreslingDesign.mirror`,
    `reflectXZ`, `reflectXZ_bottomVertex`, `reflectXZ_topVertex`, `creaseLengthA_mirror`,
    `creaseLengthB_mirror`, `foldingAngle_mirror`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_04323

/-! ### Private Euclidean & Trigonometric Helpers -/

private lemma fin3_ext_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  ext i
  fin_cases i <;> assumption

private lemma inner_fin3_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private lemma dist_fin3_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, add_assoc]

private lemma chord_sq_eq (R α β : ℝ) :
    (R * Real.cos α - R * Real.cos β) ^ 2 + (R * Real.sin α - R * Real.sin β) ^ 2 =
      4 * R ^ 2 * Real.sin ((α - β) / 2) ^ 2 := by
  have hcos : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
  have hsub := Real.cos_sub α β
  have hα := Real.sin_sq_add_cos_sq α
  have hβ := Real.sin_sq_add_cos_sq β
  calc
    (R * Real.cos α - R * Real.cos β) ^ 2 + (R * Real.sin α - R * Real.sin β) ^ 2
      = R ^ 2 * ((Real.sin α ^ 2 + Real.cos α ^ 2) + (Real.sin β ^ 2 + Real.cos β ^ 2) -
          2 * (Real.cos α * Real.cos β + Real.sin α * Real.sin β)) := by ring
    _ = R ^ 2 * (1 + 1 - 2 * Real.cos (α - β)) := by rw [hα, hβ, hsub]
    _ = 4 * R ^ 2 * Real.sin ((α - β) / 2) ^ 2 := by rw [hcos]; ring

private lemma crease_cos_arccos (h a : ℝ) (ha : 0 < a) (hle : |h| ≤ a) :
    Real.cos (Real.arccos (h / a)) = h / a := by
  have hbounds := abs_le.mp hle
  refine Real.cos_arccos ?_ ?_
  · rw [le_div_iff₀ ha, neg_one_mul]; exact hbounds.1
  · rw [div_le_one ha]; exact hbounds.2

private lemma crease_sin_arccos_sq (h a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hsq : a ^ 2 = h ^ 2 + s ^ 2) :
    Real.sin (Real.arccos (h / a)) = s / a := by
  rw [Real.sin_arccos, show 1 - (h / a) ^ 2 = (a ^ 2 - h ^ 2) / a ^ 2 by field_simp [ha.ne']]
  rw [show a ^ 2 - h ^ 2 = s ^ 2 by linarith, Real.sqrt_div (sq_nonneg s),
    Real.sqrt_sq hs, Real.sqrt_sq ha.le]

private lemma sq_add_four_sq_pos_iff (a b : ℝ) : 0 < a ^ 2 + 4 * b ^ 2 ↔ a ≠ 0 ∨ b ≠ 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hcon
    rw [not_or, not_ne_iff, not_ne_iff] at hcon
    rw [hcon.1, hcon.2] at h
    norm_num at h
  · rintro (ha | hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (mul_pos (by norm_num) (sq_pos_of_ne_zero hb))

private lemma cos_sub_add_cos_add (γ δ : ℝ) :
    Real.cos (γ - δ) + Real.cos (γ + δ) = 2 * Real.cos γ * Real.cos δ := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma sin_sub_add_sin_add (γ δ : ℝ) :
    Real.sin (γ - δ) + Real.sin (γ + δ) = 2 * Real.sin γ * Real.cos δ := by
  rw [Real.sin_sub, Real.sin_add]; ring

/-! ### Kresling Unit Cell Design and Chirality Mirror -/

/-- Geometric design parameters `(N, R, h₀, θ₀)` of a single Kresling origami unit cell with
regular `N`-gonal cross-section of circumradius `R`, initial height `h₀`, and initial twist angle
`θ₀` encoding chirality. -/
@[ext]
structure KreslingDesign where
  /-- Number of vertices `N` of each regular polygonal base. -/
  numVertices : ℕ
  /-- Circumradius `R` of the regular polygonal bases. -/
  radius : ℝ
  /-- Initial height `h₀` of the undeformed unit cell. -/
  initialHeight : ℝ
  /-- Initial relative twist angle `θ₀` encoding chirality. -/
  initialTwist : ℝ

namespace KreslingDesign

section Design

/-- Admissibility conditions for a nondegenerate Kresling origami cell: at least `3` polygon
vertices, strictly positive circumradius, and strictly positive initial height. -/
@[expose] def Admissible (d : KreslingDesign) : Prop :=
  3 ≤ d.numVertices ∧ 0 < d.radius ∧ 0 < d.initialHeight

/-- Definitional characterization of `KreslingDesign.Admissible`. -/
theorem admissible_def (d : KreslingDesign) :
    d.Admissible ↔ 3 ≤ d.numVertices ∧ 0 < d.radius ∧ 0 < d.initialHeight := by
  have _ := d.numVertices; exact Iff.rfl

/-- An admissible Kresling cell has at least `3` base vertices. -/
theorem Admissible.three_le_numVertices {d : KreslingDesign} (hd : d.Admissible) :
    3 ≤ d.numVertices := hd.1

/-- An admissible Kresling cell has strictly positive vertex count. -/
theorem Admissible.numVertices_pos {d : KreslingDesign} (hd : d.Admissible) :
    0 < d.numVertices := lt_of_lt_of_le (by decide) hd.1

/-- An admissible Kresling cell has nonzero vertex count. -/
theorem Admissible.numVertices_ne_zero {d : KreslingDesign} (hd : d.Admissible) :
    d.numVertices ≠ 0 := hd.numVertices_pos.ne'

/-- An admissible Kresling cell has strictly positive circumradius. -/
theorem Admissible.radius_pos {d : KreslingDesign} (hd : d.Admissible) : 0 < d.radius := hd.2.1

/-- An admissible Kresling cell has nonzero circumradius. -/
theorem Admissible.radius_ne_zero {d : KreslingDesign} (hd : d.Admissible) :
    d.radius ≠ 0 := hd.2.1.ne'

/-- An admissible Kresling cell has strictly positive initial height. -/
theorem Admissible.initialHeight_pos {d : KreslingDesign} (hd : d.Admissible) :
    0 < d.initialHeight := hd.2.2

/-- Opposite-chirality mirror design obtained by negating the initial twist angle `θ₀ ↦ -θ₀`. -/
@[expose] def mirror (d : KreslingDesign) : KreslingDesign :=
  ⟨d.numVertices, d.radius, d.initialHeight, -d.initialTwist⟩

/-- Definitional unfolding of `KreslingDesign.mirror`. -/
theorem mirror_def (d : KreslingDesign) :
    d.mirror = ⟨d.numVertices, d.radius, d.initialHeight, -d.initialTwist⟩ := rfl

@[simp] theorem mirror_numVertices (d : KreslingDesign) :
    d.mirror.numVertices = d.numVertices := rfl

@[simp] theorem mirror_radius (d : KreslingDesign) : d.mirror.radius = d.radius := rfl

@[simp] theorem mirror_initialHeight (d : KreslingDesign) :
    d.mirror.initialHeight = d.initialHeight := rfl

@[simp] theorem mirror_initialTwist (d : KreslingDesign) :
    d.mirror.initialTwist = -d.initialTwist := rfl

/-- Mirroring twice returns the original Kresling design. -/
@[simp] theorem mirror_mirror (d : KreslingDesign) : d.mirror.mirror = d := by
  ext <;> simp [mirror_def d]

/-- Chirality reversal preserves admissibility. -/
@[simp] theorem admissible_mirror_iff (d : KreslingDesign) :
    d.mirror.Admissible ↔ d.Admissible := by have _ := d.numVertices; exact Iff.rfl

end Design

/-! ### 3D Euclidean Cylinder Embedding -/

section Geometry

/-- The `j`-th vertex of the bottom regular `N`-gon in the horizontal plane `z = 0`. -/
@[expose] noncomputable def bottomVertex (d : KreslingDesign) (j : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![d.radius * Real.cos (2 * Real.pi * j / d.numVertices),
      d.radius * Real.sin (2 * Real.pi * j / d.numVertices), 0]

/-- Definitional unfolding of `KreslingDesign.bottomVertex`. -/
theorem bottomVertex_def (d : KreslingDesign) (j : ℤ) :
    d.bottomVertex j = WithLp.toLp 2
      ![d.radius * Real.cos (2 * Real.pi * j / d.numVertices),
        d.radius * Real.sin (2 * Real.pi * j / d.numVertices), 0] := rfl

@[simp] theorem bottomVertex_zero (d : KreslingDesign) (j : ℤ) :
    d.bottomVertex j 0 = d.radius * Real.cos (2 * Real.pi * j / d.numVertices) := rfl

@[simp] theorem bottomVertex_one (d : KreslingDesign) (j : ℤ) :
    d.bottomVertex j 1 = d.radius * Real.sin (2 * Real.pi * j / d.numVertices) := rfl

@[simp] theorem bottomVertex_two (d : KreslingDesign) (j : ℤ) : d.bottomVertex j 2 = 0 := rfl

/-- Every bottom polygon vertex lies at Euclidean norm `R` from the origin when `0 ≤ R`. -/
theorem norm_bottomVertex (d : KreslingDesign) (hr : 0 ≤ d.radius) (j : ℤ) :
    ‖d.bottomVertex j‖ = d.radius := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [bottomVertex_zero, bottomVertex_one, bottomVertex_two, Real.norm_eq_abs, sq_abs,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * j / d.numVertices)
  have hsq :
      (d.radius * Real.cos (2 * Real.pi * j / d.numVertices)) ^ 2 +
        (d.radius * Real.sin (2 * Real.pi * j / d.numVertices)) ^ 2 = d.radius ^ 2 := by
    linear_combination d.radius ^ 2 * h1
  rw [hsq, Real.sqrt_sq hr]

/-- The `j`-th vertex of the top regular `N`-gon under axial compression `δu` and relative
rotational displacement `δφ`. -/
@[expose] noncomputable def topVertex (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![d.radius * Real.cos
        (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices),
      d.radius * Real.sin
        (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices),
      d.initialHeight - δu]

/-- Definitional unfolding of `KreslingDesign.topVertex`. -/
theorem topVertex_def (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    d.topVertex δu δφ j = WithLp.toLp 2
      ![d.radius * Real.cos
          (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices),
        d.radius * Real.sin
          (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices),
        d.initialHeight - δu] := rfl

@[simp] theorem topVertex_zero (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    d.topVertex δu δφ j 0 = d.radius * Real.cos
      (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices) := rfl

@[simp] theorem topVertex_one (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    d.topVertex δu δφ j 1 = d.radius * Real.sin
      (2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices) := rfl

@[simp] theorem topVertex_two (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    d.topVertex δu δφ j 2 = d.initialHeight - δu := rfl

/-- Midpoint of the `j`-th bottom polygon edge connecting `bottomVertex j` and
`bottomVertex (j + 1)`. -/
@[expose] noncomputable def baseChordMidpoint (d : KreslingDesign) (j : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (d.bottomVertex j + d.bottomVertex (j + 1))

/-- Definitional unfolding of `KreslingDesign.baseChordMidpoint`. -/
theorem baseChordMidpoint_def (d : KreslingDesign) (j : ℤ) :
    d.baseChordMidpoint j = (1 / 2 : ℝ) • (d.bottomVertex j + d.bottomVertex (j + 1)) := rfl

@[simp] theorem baseChordMidpoint_two (d : KreslingDesign) (j : ℤ) :
    d.baseChordMidpoint j 2 = 0 := by
  simp [baseChordMidpoint_def d]

/-- Outward horizontal unit vector bisecting the `j`-th bottom polygon edge. -/
@[expose] noncomputable def radialBisector (d : KreslingDesign) (j : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices),
      Real.sin (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices), 0]

/-- Definitional unfolding of `KreslingDesign.radialBisector`. -/
theorem radialBisector_def (d : KreslingDesign) (j : ℤ) :
    d.radialBisector j = WithLp.toLp 2
      ![Real.cos (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices),
        Real.sin (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices), 0] := rfl

@[simp] theorem radialBisector_zero (d : KreslingDesign) (j : ℤ) :
    d.radialBisector j 0 =
      Real.cos (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices) := rfl

@[simp] theorem radialBisector_one (d : KreslingDesign) (j : ℤ) :
    d.radialBisector j 1 =
      Real.sin (2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices) := rfl

@[simp] theorem radialBisector_two (d : KreslingDesign) (j : ℤ) :
    d.radialBisector j 2 = 0 := rfl

/-- Every radial bisector vector has unit Euclidean norm. -/
theorem norm_radialBisector (d : KreslingDesign) (j : ℤ) : ‖d.radialBisector j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [radialBisector_zero d, radialBisector_one d, radialBisector_two d,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The radial bisector lies in the horizontal plane and is orthogonal to the vertical axis. -/
theorem inner_radialBisector_vertical (d : KreslingDesign) (j : ℤ) :
    ⟪d.radialBisector j, EuclideanSpace.single 2 1⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [radialBisector_two d]

/-- The base chord midpoint equals `R * cos (π / N)` times the outward radial bisector. -/
theorem baseChordMidpoint_eq_smul_radialBisector (d : KreslingDesign) (j : ℤ) :
    d.baseChordMidpoint j =
      (d.radius * Real.cos (Real.pi / d.numVertices)) • d.radialBisector j := by
  set δ : ℝ := Real.pi / d.numVertices
  generalize hγ : 2 * Real.pi * (j : ℝ) / d.numVertices + δ = γ
  have hα : 2 * Real.pi * (j : ℝ) / d.numVertices = γ - δ := by rw [← hγ]; ring
  have hβ : 2 * Real.pi * ((j + 1 : ℤ) : ℝ) / d.numVertices = γ + δ := by
    rw [← hγ]; dsimp [δ]; push_cast; ring
  rw [fin3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) * (d.bottomVertex j 0 + d.bottomVertex (j + 1) 0) =
      (d.radius * Real.cos δ) * d.radialBisector j 0
    simp only [bottomVertex_zero, radialBisector_zero]
    rw [show 2 * Real.pi * (j : ℝ) / d.numVertices + Real.pi / d.numVertices = γ from hγ,
      hα, hβ, show d.radius * Real.cos (γ - δ) + d.radius * Real.cos (γ + δ) =
        d.radius * (Real.cos (γ - δ) + Real.cos (γ + δ)) by ring, cos_sub_add_cos_add]
    ring
  · change (1 / 2 : ℝ) * (d.bottomVertex j 1 + d.bottomVertex (j + 1) 1) =
      (d.radius * Real.cos δ) * d.radialBisector j 1
    simp only [bottomVertex_one, radialBisector_one]
    rw [show 2 * Real.pi * (j : ℝ) / d.numVertices + Real.pi / d.numVertices = γ from hγ,
      hα, hβ, show d.radius * Real.sin (γ - δ) + d.radius * Real.sin (γ + δ) =
        d.radius * (Real.sin (γ - δ) + Real.sin (γ + δ)) by ring, sin_sub_add_sin_add]
    ring
  · simp [baseChordMidpoint_two]

end Geometry

/-! ### Kinematic Variables (Height, Crease Lengths, Angles, and Parameter Vector) -/

section KinematicVariables

/-- Deformed height `h(δu) = h₀ - δu` of the Kresling unit cell. -/
@[expose] def height (d : KreslingDesign) (δu : ℝ) : ℝ := d.initialHeight - δu

/-- Definitional unfolding of `KreslingDesign.height`. -/
theorem height_def (d : KreslingDesign) (δu : ℝ) : d.height δu = d.initialHeight - δu := rfl

@[simp]
theorem height_zero (d : KreslingDesign) : d.height 0 = d.initialHeight := sub_zero d.initialHeight

/-- Strict positivity of deformed height when compression `δu < h₀`. -/
theorem height_pos_of_lt {d : KreslingDesign} {δu : ℝ} (h : δu < d.initialHeight) :
    0 < d.height δu := sub_pos.mpr h

/-- Nonnegativity of deformed height when compression `δu ≤ h₀`. -/
theorem height_nonneg_of_le {d : KreslingDesign} {δu : ℝ} (h : δu ≤ d.initialHeight) :
    0 ≤ d.height δu := sub_nonneg.mpr h

/-- At `δu = 0`, an admissible design has strictly positive height. -/
theorem Admissible.height_zero_pos {d : KreslingDesign} (hd : d.Admissible) : 0 < d.height 0 := by
  simpa using hd.initialHeight_pos

@[simp]
theorem height_mirror (d : KreslingDesign) (δu : ℝ) : d.mirror.height δu = d.height δu := rfl

/-- Length `a(δu, δφ)` of the first crease line connecting top vertex `j` to bottom vertex
`j + 1`. -/
@[expose] noncomputable def creaseLengthA (d : KreslingDesign) (δu δφ : ℝ) : ℝ :=
  Real.sqrt ((d.initialHeight - δu) ^ 2 +
    4 * d.radius ^ 2 * Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2)

/-- Definitional unfolding of `KreslingDesign.creaseLengthA`. -/
theorem creaseLengthA_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthA δu δφ = Real.sqrt ((d.initialHeight - δu) ^ 2 + 4 * d.radius ^ 2 *
      Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2) := rfl

/-- Nonnegativity of `creaseLengthA`. -/
theorem creaseLengthA_nonneg (d : KreslingDesign) (δu δφ : ℝ) :
    0 ≤ d.creaseLengthA δu δφ := by rw [creaseLengthA_def d]; exact Real.sqrt_nonneg _

/-- Squared length identity for `creaseLengthA`. -/
theorem creaseLengthA_sq (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthA δu δφ ^ 2 = d.height δu ^ 2 + 4 * d.radius ^ 2 *
      Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ^ 2 := by
  rw [creaseLengthA_def d, Real.sq_sqrt (by positivity), height_def d]

/-- The absolute cell height never exceeds the crease length `a`. -/
theorem abs_height_le_creaseLengthA (d : KreslingDesign) (δu δφ : ℝ) :
    |d.height δu| ≤ d.creaseLengthA δu δφ := by
  rw [← Real.sqrt_sq_eq_abs, creaseLengthA_def d, height_def d]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- `creaseLengthA` is strictly positive whenever the cell height is nonzero. -/
theorem creaseLengthA_pos_of_height_ne_zero (d : KreslingDesign) {δu : ℝ} (δφ : ℝ)
    (hh : d.height δu ≠ 0) : 0 < d.creaseLengthA δu δφ := by
  rw [creaseLengthA_def d]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (by positivity))

/-- Exact positivity characterization of `creaseLengthA`. -/
theorem creaseLengthA_pos_iff (d : KreslingDesign) (δu δφ : ℝ) :
    0 < d.creaseLengthA δu δφ ↔ d.height δu ≠ 0 ∨
      d.radius * Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) ≠ 0 := by
  rw [creaseLengthA_def d, Real.sqrt_pos, ← height_def d, mul_assoc, ← mul_pow]
  exact sq_add_four_sq_pos_iff _ _

/-- At the reference configuration `δu = 0`, an admissible design has positive `creaseLengthA`. -/
theorem Admissible.creaseLengthA_zero_pos {d : KreslingDesign} (hd : d.Admissible) (δφ : ℝ) :
    0 < d.creaseLengthA 0 δφ :=
  d.creaseLengthA_pos_of_height_ne_zero δφ (by simp [height, hd.initialHeight_pos.ne'])

/-- Length `b(δu, δφ)` of the second crease line connecting top vertex `j` to bottom vertex `j`. -/
@[expose] noncomputable def creaseLengthB (d : KreslingDesign) (δu δφ : ℝ) : ℝ :=
  Real.sqrt ((d.initialHeight - δu) ^ 2 +
    4 * d.radius ^ 2 * Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2)

/-- Definitional unfolding of `KreslingDesign.creaseLengthB`. -/
theorem creaseLengthB_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthB δu δφ = Real.sqrt ((d.initialHeight - δu) ^ 2 + 4 * d.radius ^ 2 *
      Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2) := rfl

/-- Nonnegativity of `creaseLengthB`. -/
theorem creaseLengthB_nonneg (d : KreslingDesign) (δu δφ : ℝ) :
    0 ≤ d.creaseLengthB δu δφ := by rw [creaseLengthB_def d]; exact Real.sqrt_nonneg _

/-- Squared length identity for `creaseLengthB`. -/
theorem creaseLengthB_sq (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseLengthB δu δφ ^ 2 = d.height δu ^ 2 + 4 * d.radius ^ 2 *
      Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ^ 2 := by
  rw [creaseLengthB_def d, Real.sq_sqrt (by positivity), height_def d]

/-- The absolute cell height never exceeds the crease length `b`. -/
theorem abs_height_le_creaseLengthB (d : KreslingDesign) (δu δφ : ℝ) :
    |d.height δu| ≤ d.creaseLengthB δu δφ := by
  rw [← Real.sqrt_sq_eq_abs, creaseLengthB_def d, height_def d]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- `creaseLengthB` is strictly positive whenever the cell height is nonzero. -/
theorem creaseLengthB_pos_of_height_ne_zero (d : KreslingDesign) {δu : ℝ} (δφ : ℝ)
    (hh : d.height δu ≠ 0) : 0 < d.creaseLengthB δu δφ := by
  rw [creaseLengthB_def d]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hh) (by positivity))

/-- Exact positivity characterization of `creaseLengthB`. -/
theorem creaseLengthB_pos_iff (d : KreslingDesign) (δu δφ : ℝ) :
    0 < d.creaseLengthB δu δφ ↔ d.height δu ≠ 0 ∨
      d.radius * Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) ≠ 0 := by
  rw [creaseLengthB_def d, Real.sqrt_pos, ← height_def d, mul_assoc, ← mul_pow]
  exact sq_add_four_sq_pos_iff _ _

/-- At the reference configuration `δu = 0`, an admissible design has positive `creaseLengthB`. -/
theorem Admissible.creaseLengthB_zero_pos {d : KreslingDesign} (hd : d.Admissible) (δφ : ℝ) :
    0 < d.creaseLengthB 0 δφ :=
  d.creaseLengthB_pos_of_height_ne_zero δφ (by simp [height, hd.initialHeight_pos.ne'])

/-- Horizontal inward radial projection `R [cos(π / N) - cos(δφ + θ₀)]` of the triangular facet
altitude from the top vertex to the bottom chord midpoint. -/
@[expose] noncomputable def inwardProjection (d : KreslingDesign) (δφ : ℝ) : ℝ :=
  d.radius * (Real.cos (Real.pi / d.numVertices) - Real.cos (δφ + d.initialTwist))

/-- Definitional unfolding of `KreslingDesign.inwardProjection`. -/
theorem inwardProjection_def (d : KreslingDesign) (δφ : ℝ) :
    d.inwardProjection δφ =
      d.radius * (Real.cos (Real.pi / d.numVertices) - Real.cos (δφ + d.initialTwist)) := rfl

/-- Positivity characterization of `inwardProjection` for positive radius `0 < R`. -/
theorem inwardProjection_pos_iff {d : KreslingDesign} (hr : 0 < d.radius) (δφ : ℝ) :
    0 < d.inwardProjection δφ ↔
      Real.cos (δφ + d.initialTwist) < Real.cos (Real.pi / d.numVertices) := by
  rw [inwardProjection, mul_pos_iff_of_pos_left hr, sub_pos]

/-- Facet folding angle `Ψ(δu, δφ) = arctan (h / inwardProjection)` between the horizontal base
plane and the triangular facet. -/
@[expose] noncomputable def foldingAngle (d : KreslingDesign) (δu δφ : ℝ) : ℝ :=
  Real.arctan (d.height δu / d.inwardProjection δφ)

/-- Definitional unfolding of `KreslingDesign.foldingAngle`. -/
theorem foldingAngle_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.foldingAngle δu δφ = Real.arctan (d.height δu / d.inwardProjection δφ) := rfl

/-- The folding angle `Ψ` always lies in `(-π / 2, π / 2)`. -/
theorem foldingAngle_mem_Ioo (d : KreslingDesign) (δu δφ : ℝ) :
    d.foldingAngle δu δφ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [foldingAngle_def d]; exact Real.arctan_mem_Ioo _

/-- The folding angle `Ψ` is strictly positive when both `h` and the inward radial projection are
strictly positive. -/
theorem foldingAngle_pos {d : KreslingDesign} {δu δφ : ℝ} (hh : 0 < d.height δu)
    (hp : 0 < d.inwardProjection δφ) : 0 < d.foldingAngle δu δφ :=
  Real.arctan_pos.mpr (div_pos hh hp)

/-- The folding angle `Ψ` is nonnegative when `0 ≤ h` and the inward radial projection is
positive. -/
theorem foldingAngle_nonneg {d : KreslingDesign} {δu δφ : ℝ} (hh : 0 ≤ d.height δu)
    (hp : 0 < d.inwardProjection δφ) : 0 ≤ d.foldingAngle δu δφ :=
  Real.arctan_nonneg.mpr (div_nonneg hh hp.le)

/-- Angle `α(δu, δφ) = arccos (h / a)` between crease line `a` and the vertical direction. -/
@[expose] noncomputable def creaseVerticalAngleA (d : KreslingDesign) (δu δφ : ℝ) : ℝ :=
  Real.arccos (d.height δu / d.creaseLengthA δu δφ)

/-- Definitional unfolding of `KreslingDesign.creaseVerticalAngleA`. -/
theorem creaseVerticalAngleA_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseVerticalAngleA δu δφ = Real.arccos (d.height δu / d.creaseLengthA δu δφ) := rfl

/-- Nonnegativity of `creaseVerticalAngleA`. -/
theorem creaseVerticalAngleA_nonneg (d : KreslingDesign) (δu δφ : ℝ) :
    0 ≤ d.creaseVerticalAngleA δu δφ := by
  rw [creaseVerticalAngleA_def d]; exact Real.arccos_nonneg _

/-- Upper bound `α ≤ π` for `creaseVerticalAngleA`. -/
theorem creaseVerticalAngleA_le_pi (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseVerticalAngleA δu δφ ≤ Real.pi := by
  rw [creaseVerticalAngleA_def d]; exact Real.arccos_le_pi _

/-- When `0 ≤ h` and `0 < a`, the vertical crease angle `α` lies in `[0, π / 2]`. -/
theorem creaseVerticalAngleA_mem_Icc_of_nonneg (d : KreslingDesign) (δu δφ : ℝ)
    (hh : 0 ≤ d.height δu) (ha : 0 < d.creaseLengthA δu δφ) :
    d.creaseVerticalAngleA δu δφ ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨d.creaseVerticalAngleA_nonneg δu δφ, Real.arccos_le_pi_div_two.mpr (div_nonneg hh ha.le)⟩

/-- Angle `β(δu, δφ) = arccos (h / b)` between crease line `b` and the vertical direction. -/
@[expose] noncomputable def creaseVerticalAngleB (d : KreslingDesign) (δu δφ : ℝ) : ℝ :=
  Real.arccos (d.height δu / d.creaseLengthB δu δφ)

/-- Definitional unfolding of `KreslingDesign.creaseVerticalAngleB`. -/
theorem creaseVerticalAngleB_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseVerticalAngleB δu δφ = Real.arccos (d.height δu / d.creaseLengthB δu δφ) := rfl

/-- Nonnegativity of `creaseVerticalAngleB`. -/
theorem creaseVerticalAngleB_nonneg (d : KreslingDesign) (δu δφ : ℝ) :
    0 ≤ d.creaseVerticalAngleB δu δφ := by
  rw [creaseVerticalAngleB_def d]; exact Real.arccos_nonneg _

/-- Upper bound `β ≤ π` for `creaseVerticalAngleB`. -/
theorem creaseVerticalAngleB_le_pi (d : KreslingDesign) (δu δφ : ℝ) :
    d.creaseVerticalAngleB δu δφ ≤ Real.pi := by
  rw [creaseVerticalAngleB_def d]; exact Real.arccos_le_pi _

/-- When `0 ≤ h` and `0 < b`, the vertical crease angle `β` lies in `[0, π / 2]`. -/
theorem creaseVerticalAngleB_mem_Icc_of_nonneg (d : KreslingDesign) (δu δφ : ℝ)
    (hh : 0 ≤ d.height δu) (hb : 0 < d.creaseLengthB δu δφ) :
    d.creaseVerticalAngleB δu δφ ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨d.creaseVerticalAngleB_nonneg δu δφ, Real.arccos_le_pi_div_two.mpr (div_nonneg hh hb.le)⟩

/-- Ten-component geometric parameter vector `(h, a, b, Ψ, α, β, sin α, cos α, sin β, cos β)`
augmented into the giDMD control library. -/
@[expose] noncomputable def geomParamVec (d : KreslingDesign) (δu δφ : ℝ) :
    EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 ![d.height δu, d.creaseLengthA δu δφ, d.creaseLengthB δu δφ,
    d.foldingAngle δu δφ, d.creaseVerticalAngleA δu δφ, d.creaseVerticalAngleB δu δφ,
    Real.sin (d.creaseVerticalAngleA δu δφ), Real.cos (d.creaseVerticalAngleA δu δφ),
    Real.sin (d.creaseVerticalAngleB δu δφ), Real.cos (d.creaseVerticalAngleB δu δφ)]

/-- Definitional unfolding of `KreslingDesign.geomParamVec`. -/
theorem geomParamVec_def (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ = WithLp.toLp 2 ![d.height δu, d.creaseLengthA δu δφ,
      d.creaseLengthB δu δφ, d.foldingAngle δu δφ, d.creaseVerticalAngleA δu δφ,
      d.creaseVerticalAngleB δu δφ, Real.sin (d.creaseVerticalAngleA δu δφ),
      Real.cos (d.creaseVerticalAngleA δu δφ), Real.sin (d.creaseVerticalAngleB δu δφ),
      Real.cos (d.creaseVerticalAngleB δu δφ)] := rfl

@[simp] theorem geomParamVec_zero (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 0 = d.height δu := rfl

@[simp] theorem geomParamVec_one (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 1 = d.creaseLengthA δu δφ := rfl

@[simp] theorem geomParamVec_two (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 2 = d.creaseLengthB δu δφ := rfl

@[simp] theorem geomParamVec_three (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 3 = d.foldingAngle δu δφ := rfl

@[simp] theorem geomParamVec_four (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 4 = d.creaseVerticalAngleA δu δφ := rfl

@[simp] theorem geomParamVec_five (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 5 = d.creaseVerticalAngleB δu δφ := rfl

@[simp] theorem geomParamVec_six (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 6 = Real.sin (d.creaseVerticalAngleA δu δφ) := rfl

@[simp] theorem geomParamVec_seven (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 7 = Real.cos (d.creaseVerticalAngleA δu δφ) := rfl

@[simp] theorem geomParamVec_eight (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 8 = Real.sin (d.creaseVerticalAngleB δu δφ) := rfl

@[simp] theorem geomParamVec_nine (d : KreslingDesign) (δu δφ : ℝ) :
    d.geomParamVec δu δφ 9 = Real.cos (d.creaseVerticalAngleB δu δφ) := rfl

end KinematicVariables

/-! ### Main 3D Euclidean Geometry Theorems -/

section MainKinematics

/-- The vertical coordinate difference between any top vertex and any bottom vertex equals the
deformed cell height `h = h₀ - δu`. -/
theorem topVertex_sub_bottomVertex_coord2 (d : KreslingDesign) (δu δφ : ℝ) (j k : ℤ) :
    (d.topVertex δu δφ j - d.bottomVertex k) 2 = d.height δu := by simp [height_def d]

/-- The 3D Euclidean distance between top vertex `j` and bottom vertex `j + 1` equals
`creaseLengthA d δu δφ`. -/
theorem dist_topVertex_bottomVertex_succ (d : KreslingDesign) (hd : d.Admissible)
    (δu δφ : ℝ) (j : ℤ) :
    dist (d.topVertex δu δφ j) (d.bottomVertex (j + 1)) = d.creaseLengthA δu δφ := by
  have hN : (d.numVertices : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.numVertices_ne_zero
  rw [dist_fin3_eq, creaseLengthA]
  simp only [topVertex_zero, topVertex_one, topVertex_two, bottomVertex_zero, bottomVertex_one,
    bottomVertex_two, sub_zero]
  rw [chord_sq_eq]
  have hang :
      ((2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices) -
        2 * Real.pi * ((j + 1 : ℤ) : ℝ) / d.numVertices) / 2 =
      δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices) := by
    push_cast; field_simp [hN]; ring
  rw [hang, add_comm]

/-- The 3D Euclidean distance between top vertex `j` and bottom vertex `j` equals
`creaseLengthB d δu δφ`. -/
theorem dist_topVertex_bottomVertex (d : KreslingDesign) (hd : d.Admissible)
    (δu δφ : ℝ) (j : ℤ) :
    dist (d.topVertex δu δφ j) (d.bottomVertex j) = d.creaseLengthB δu δφ := by
  have hN : (d.numVertices : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.numVertices_ne_zero
  rw [dist_fin3_eq, creaseLengthB]
  simp only [topVertex_zero, topVertex_one, topVertex_two, bottomVertex_zero, bottomVertex_one,
    bottomVertex_two, sub_zero]
  rw [chord_sq_eq]
  have hang :
      ((2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices) -
        2 * Real.pi * j / d.numVertices) / 2 =
      δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices) := by
    field_simp [hN]; ring
  rw [hang, add_comm]

/-- The inward radial projection of `baseChordMidpoint j - topVertex δu δφ j` along
`radialBisector j` equals `R [cos (π / N) - cos (δφ + θ₀)]`. -/
theorem inner_baseChordMidpoint_sub_topVertex_radialBisector (d : KreslingDesign)
    (δu δφ : ℝ) (j : ℤ) :
    ⟪d.baseChordMidpoint j - d.topVertex δu δφ j, d.radialBisector j⟫_ℝ =
      d.inwardProjection δφ := by
  have hmid : ⟪d.baseChordMidpoint j, d.radialBisector j⟫_ℝ =
      d.radius * Real.cos (Real.pi / d.numVertices) := by
    rw [baseChordMidpoint_eq_smul_radialBisector, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_radialBisector, one_pow, mul_one]
  have htop : ⟪d.topVertex δu δφ j, d.radialBisector j⟫_ℝ =
      d.radius * Real.cos (δφ + d.initialTwist) := by
    rw [inner_fin3_eq]
    simp only [topVertex_zero, topVertex_one, topVertex_two, radialBisector_zero,
      radialBisector_one, radialBisector_two, mul_zero, add_zero]
    set γ : ℝ := 2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices
    have hang : 2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices =
        γ + (δφ + d.initialTwist) := by dsimp [γ]; ring
    rw [hang]
    calc
      d.radius * Real.cos (γ + (δφ + d.initialTwist)) * Real.cos γ +
          d.radius * Real.sin (γ + (δφ + d.initialTwist)) * Real.sin γ
        = d.radius * (Real.cos (γ + (δφ + d.initialTwist)) * Real.cos γ +
            Real.sin (γ + (δφ + d.initialTwist)) * Real.sin γ) := by ring
      _ = d.radius * Real.cos ((γ + (δφ + d.initialTwist)) - γ) := by rw [← Real.cos_sub]
      _ = d.radius * Real.cos (δφ + d.initialTwist) := by rw [add_sub_cancel_left]
  rw [inner_sub_left, hmid, htop, inwardProjection, mul_sub]

/-- Exact 3D dihedral tangent identity for the folding angle `Ψ`: when the inward radial
projection is nonzero, `tan Ψ` equals the vertical facet altitude divided by the inward horizontal
facet projection. -/
theorem tan_foldingAngle_eq (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ)
    (hp : d.inwardProjection δφ ≠ 0) :
    Real.tan (d.foldingAngle δu δφ) =
      ⟪d.topVertex δu δφ j - d.baseChordMidpoint j, EuclideanSpace.single 2 1⟫_ℝ /
        ⟪d.baseChordMidpoint j - d.topVertex δu δφ j, d.radialBisector j⟫_ℝ := by
  have hvert : ⟪d.topVertex δu δφ j - d.baseChordMidpoint j, EuclideanSpace.single 2 1⟫_ℝ =
      d.height δu := by rw [EuclideanSpace.inner_single_right]; simp [height]
  have hhoriz : ⟪d.baseChordMidpoint j - d.topVertex δu δφ j, d.radialBisector j⟫_ℝ =
      d.inwardProjection δφ :=
    d.inner_baseChordMidpoint_sub_topVertex_radialBisector δu δφ j
  have hmul : Real.tan (d.foldingAngle δu δφ) * d.inwardProjection δφ = d.height δu := by
    rw [foldingAngle, Real.tan_arctan, div_mul_cancel₀ _ hp]
  rw [hvert, hhoriz]; exact eq_div_of_mul_eq hp hmul

/-- Cosine of the vertical crease angle `α`: `cos α = h / a` whenever `0 < a`. -/
theorem cos_creaseVerticalAngleA (d : KreslingDesign) (δu δφ : ℝ)
    (ha : 0 < d.creaseLengthA δu δφ) :
    Real.cos (d.creaseVerticalAngleA δu δφ) = d.height δu / d.creaseLengthA δu δφ :=
  crease_cos_arccos _ _ ha (d.abs_height_le_creaseLengthA δu δφ)

/-- Sine of the vertical crease angle `α`: `sin α = 2 R |sin(δφ / 2 + θ₀ / 2 - π / (2 N))| / a`
whenever `0 ≤ R` and `0 < a`. -/
theorem sin_creaseVerticalAngleA (d : KreslingDesign) (δu δφ : ℝ)
    (hr : 0 ≤ d.radius) (ha : 0 < d.creaseLengthA δu δφ) :
    Real.sin (d.creaseVerticalAngleA δu δφ) =
      2 * d.radius * |Real.sin (δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices))| /
        d.creaseLengthA δu δφ := by
  refine crease_sin_arccos_sq _ _ _ ha (by positivity) ?_
  rw [d.creaseLengthA_sq δu δφ, mul_pow, mul_pow, sq_abs]; ring

/-- Cosine of the vertical crease angle `β`: `cos β = h / b` whenever `0 < b`. -/
theorem cos_creaseVerticalAngleB (d : KreslingDesign) (δu δφ : ℝ)
    (hb : 0 < d.creaseLengthB δu δφ) :
    Real.cos (d.creaseVerticalAngleB δu δφ) = d.height δu / d.creaseLengthB δu δφ :=
  crease_cos_arccos _ _ hb (d.abs_height_le_creaseLengthB δu δφ)

/-- Sine of the vertical crease angle `β`: `sin β = 2 R |sin(δφ / 2 + θ₀ / 2 + π / (2 N))| / b`
whenever `0 ≤ R` and `0 < b`. -/
theorem sin_creaseVerticalAngleB (d : KreslingDesign) (δu δφ : ℝ)
    (hr : 0 ≤ d.radius) (hb : 0 < d.creaseLengthB δu δφ) :
    Real.sin (d.creaseVerticalAngleB δu δφ) =
      2 * d.radius * |Real.sin (δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices))| /
        d.creaseLengthB δu δφ := by
  refine crease_sin_arccos_sq _ _ _ hb (by positivity) ?_
  rw [d.creaseLengthB_sq δu δφ, mul_pow, mul_pow, sq_abs]; ring

end MainKinematics

/-! ### Chirality Duality of Kinematic Quantities -/

section MirrorKinematics

/-- Negating the chirality (`θ₀ ↦ -θ₀`) and relative twist (`δφ ↦ -δφ`) swaps `creaseLengthA`
into `creaseLengthB`. -/
@[simp] theorem creaseLengthA_mirror (d : KreslingDesign) (δu δφ : ℝ) :
    d.mirror.creaseLengthA δu (-δφ) = d.creaseLengthB δu δφ := by
  rw [creaseLengthA, creaseLengthB]
  simp only [mirror_initialHeight, mirror_radius, mirror_initialTwist, mirror_numVertices]
  rw [show -δφ / 2 + -d.initialTwist / 2 - Real.pi / (2 * (d.numVertices : ℝ)) =
      -(δφ / 2 + d.initialTwist / 2 + Real.pi / (2 * d.numVertices)) by ring,
    Real.sin_neg, neg_sq]

/-- Negating the chirality (`θ₀ ↦ -θ₀`) and relative twist (`δφ ↦ -δφ`) swaps `creaseLengthB`
into `creaseLengthA`. -/
@[simp] theorem creaseLengthB_mirror (d : KreslingDesign) (δu δφ : ℝ) :
    d.mirror.creaseLengthB δu (-δφ) = d.creaseLengthA δu δφ := by
  rw [creaseLengthB, creaseLengthA]
  simp only [mirror_initialHeight, mirror_radius, mirror_initialTwist, mirror_numVertices]
  rw [show -δφ / 2 + -d.initialTwist / 2 + Real.pi / (2 * (d.numVertices : ℝ)) =
      -(δφ / 2 + d.initialTwist / 2 - Real.pi / (2 * d.numVertices)) by ring,
    Real.sin_neg, neg_sq]

/-- Chirality reversal leaves the inward horizontal radial projection invariant under
`δφ ↦ -δφ`. -/
@[simp] theorem inwardProjection_mirror (d : KreslingDesign) (δφ : ℝ) :
    d.mirror.inwardProjection (-δφ) = d.inwardProjection δφ := by
  rw [inwardProjection, inwardProjection]
  simp only [mirror_radius, mirror_numVertices, mirror_initialTwist]
  rw [show -δφ + -d.initialTwist = -(δφ + d.initialTwist) by ring, Real.cos_neg]

/-- Chirality reversal leaves the facet folding angle `Ψ` invariant under `δφ ↦ -δφ`. -/
@[simp] theorem foldingAngle_mirror (d : KreslingDesign) (δu δφ : ℝ) :
    d.mirror.foldingAngle δu (-δφ) = d.foldingAngle δu δφ := by
  rw [foldingAngle, foldingAngle, height_mirror d, inwardProjection_mirror d]

/-- Chirality reversal swaps the vertical crease angles `α ↔ β` under `δφ ↦ -δφ`. -/
@[simp] theorem creaseVerticalAngleA_mirror (d : KreslingDesign) (δu δφ : ℝ) :
    d.mirror.creaseVerticalAngleA δu (-δφ) = d.creaseVerticalAngleB δu δφ := by
  rw [creaseVerticalAngleA, creaseVerticalAngleB, height_mirror d, creaseLengthA_mirror d]

/-- Chirality reversal swaps the vertical crease angles `β ↔ α` under `δφ ↦ -δφ`. -/
@[simp] theorem creaseVerticalAngleB_mirror (d : KreslingDesign) (δu δφ : ℝ) :
    d.mirror.creaseVerticalAngleB δu (-δφ) = d.creaseVerticalAngleA δu δφ := by
  rw [creaseVerticalAngleB, creaseVerticalAngleA, height_mirror d, creaseLengthB_mirror d]

end MirrorKinematics

end KreslingDesign

/-! ### 3D Reflection Isometry Across the `xz`-Plane -/

section Reflection

/-- Orthogonal reflection `(x, y, z) ↦ (x, -y, z)` across the `xz`-plane in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def reflectXZ :
    EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, -x 1, x 2]
  map_add' x y := by rw [fin3_ext_iff]; exact ⟨rfl, neg_add (x 1) (y 1), rfl⟩
  map_smul' r x := by rw [fin3_ext_iff]; exact ⟨rfl, (mul_neg r (x 1)).symm, rfl⟩
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]

/-- Definitional unfolding of `reflectXZ`. -/
theorem reflectXZ_def (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZ x = WithLp.toLp 2 ![x 0, -x 1, x 2] := rfl

@[simp] theorem reflectXZ_zero (x : EuclideanSpace ℝ (Fin 3)) : reflectXZ x 0 = x 0 := rfl

@[simp] theorem reflectXZ_one (x : EuclideanSpace ℝ (Fin 3)) : reflectXZ x 1 = -x 1 := rfl

@[simp] theorem reflectXZ_two (x : EuclideanSpace ℝ (Fin 3)) : reflectXZ x 2 = x 2 := rfl

/-- `reflectXZ` is an involution on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem reflectXZ_reflectXZ (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXZ (reflectXZ x) = x := by
  rw [fin3_ext_iff]; simp

/-- Reflection across the `xz`-plane sends the `j`-th bottom vertex of `d` to the `(-j)`-th
bottom vertex of `d.mirror`. -/
theorem reflectXZ_bottomVertex (d : KreslingDesign) (j : ℤ) :
    reflectXZ (d.bottomVertex j) = d.mirror.bottomVertex (-j) := by
  have hang : 2 * Real.pi * -(j : ℝ) / d.numVertices = -(2 * Real.pi * j / d.numVertices) := by ring
  rw [fin3_ext_iff]
  refine ⟨?_, ?_, by simp⟩
  · simp only [reflectXZ_zero, KreslingDesign.bottomVertex_zero, KreslingDesign.mirror_radius,
      KreslingDesign.mirror_numVertices, Int.cast_neg]
    rw [hang, Real.cos_neg]
  · simp only [reflectXZ_one, KreslingDesign.bottomVertex_one, KreslingDesign.mirror_radius,
      KreslingDesign.mirror_numVertices, Int.cast_neg]
    rw [hang, Real.sin_neg, mul_neg]

/-- Reflection across the `xz`-plane sends the `j`-th top vertex of `d` at `(δu, δφ)` to the
`(-j - 1)`-th top vertex of `d.mirror` at `(δu, -δφ)`. -/
theorem reflectXZ_topVertex (d : KreslingDesign) (δu δφ : ℝ) (j : ℤ) :
    reflectXZ (d.topVertex δu δφ j) = d.mirror.topVertex δu (-δφ) (-j - 1) := by
  have hang :
      2 * Real.pi * ((-j - 1 : ℤ) : ℝ) / d.numVertices + -d.initialTwist + -δφ +
        Real.pi / d.numVertices =
      -(2 * Real.pi * j / d.numVertices + d.initialTwist + δφ + Real.pi / d.numVertices) := by
    push_cast; ring
  rw [fin3_ext_iff]
  refine ⟨?_, ?_, by simp⟩
  · simp only [reflectXZ_zero, KreslingDesign.topVertex_zero, KreslingDesign.mirror_radius,
      KreslingDesign.mirror_numVertices, KreslingDesign.mirror_initialTwist]
    rw [hang, Real.cos_neg]
  · simp only [reflectXZ_one, KreslingDesign.topVertex_one, KreslingDesign.mirror_radius,
      KreslingDesign.mirror_numVertices, KreslingDesign.mirror_initialTwist]
    rw [hang, Real.sin_neg, mul_neg]

/-- Reflection across the `xz`-plane maps the `j`-th radial bisector of `d` to the `(-j - 1)`-th
radial bisector of `d.mirror`. -/
theorem reflectXZ_radialBisector (d : KreslingDesign) (j : ℤ) :
    reflectXZ (d.radialBisector j) = d.mirror.radialBisector (-j - 1) := by
  have hang :
      2 * Real.pi * ((-j - 1 : ℤ) : ℝ) / d.numVertices + Real.pi / d.numVertices =
        -(2 * Real.pi * j / d.numVertices + Real.pi / d.numVertices) := by
    push_cast; ring
  rw [fin3_ext_iff]
  refine ⟨?_, ?_, by simp⟩
  · simp only [reflectXZ_zero, KreslingDesign.radialBisector_zero,
      KreslingDesign.mirror_numVertices]
    rw [hang, Real.cos_neg]
  · simp only [reflectXZ_one, KreslingDesign.radialBisector_one,
      KreslingDesign.mirror_numVertices]
    rw [hang, Real.sin_neg]

/-- Reflection across the `xz`-plane maps the `j`-th base chord midpoint of `d` to the
`(-j - 1)`-th base chord midpoint of `d.mirror`. -/
theorem reflectXZ_baseChordMidpoint (d : KreslingDesign) (j : ℤ) :
    reflectXZ (d.baseChordMidpoint j) = d.mirror.baseChordMidpoint (-j - 1) := by
  rw [KreslingDesign.baseChordMidpoint_def d, KreslingDesign.baseChordMidpoint_def,
    map_smul, map_add, reflectXZ_bottomVertex, reflectXZ_bottomVertex]
  rw [show -(j + 1) = -j - 1 by omega, show -j - 1 + 1 = -j by omega, add_comm]

end Reflection

/-! ### Concrete Paper Configurations (Origami Chain & Dual Origami Structure) -/

section PaperInstances

/-- Design parameters for the single origami unit cell and topological origami chain from Table I:
`N = 6`, `R = 36 mm`, `h₀ = 30 mm`, and `θ₀ = 70°` (`70 * π / 180` radians). -/
@[expose] noncomputable def chainCellDesign : KreslingDesign :=
  ⟨6, 36 / 1000, 30 / 1000, 70 * Real.pi / 180⟩

/-- Design parameters for the dual Kresling origami structure (hexagonal cross-section `N = 6`,
`R = 36 mm`, `h₀ = 50 mm`, `θ₀ = 70°`). -/
@[expose] noncomputable def dualCellDesign : KreslingDesign :=
  ⟨6, 36 / 1000, 50 / 1000, 70 * Real.pi / 180⟩

/-- The origami chain cell design satisfies all admissibility conditions. -/
theorem admissible_chainCellDesign : chainCellDesign.Admissible :=
  ⟨by decide, by norm_num [chainCellDesign], by norm_num [chainCellDesign]⟩

/-- The dual origami cell design satisfies all admissibility conditions. -/
theorem admissible_dualCellDesign : dualCellDesign.Admissible :=
  ⟨by decide, by norm_num [dualCellDesign], by norm_num [dualCellDesign]⟩

private lemma inwardProjection_pos_of_six_seventy {R h₀ : ℝ} (hR : 0 < R) :
    0 < (KreslingDesign.mk 6 R h₀ (70 * Real.pi / 180)).inwardProjection 0 := by
  rw [KreslingDesign.inwardProjection_pos_iff hR]
  simp only [Nat.cast_ofNat, zero_add]
  have hpi := Real.pi_pos
  exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
    (by linarith : Real.pi / 6 < 70 * Real.pi / 180)

/-- At equilibrium (`δφ = 0`), the inward facet radial projection of `chainCellDesign` is
strictly positive. -/
theorem inwardProjection_pos_chainCellDesign : 0 < chainCellDesign.inwardProjection 0 :=
  inwardProjection_pos_of_six_seventy (by norm_num [chainCellDesign])

/-- At equilibrium (`δφ = 0`), the inward facet radial projection of `dualCellDesign` is
strictly positive. -/
theorem inwardProjection_pos_dualCellDesign : 0 < dualCellDesign.inwardProjection 0 :=
  inwardProjection_pos_of_six_seventy (by norm_num [dualCellDesign])

/-- At equilibrium (`δu = 0`, `δφ = 0`), the folding angle `Ψ₀` of `chainCellDesign` lies in the
open interval `(0, π / 2)`. -/
theorem foldingAngle_mem_Ioo_chainCellDesign :
    chainCellDesign.foldingAngle 0 0 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨KreslingDesign.foldingAngle_pos (by norm_num [KreslingDesign.height, chainCellDesign])
    inwardProjection_pos_chainCellDesign, Real.arctan_lt_pi_div_two _⟩

/-- At equilibrium (`δu = 0`, `δφ = 0`), the folding angle `Ψ₀` of `dualCellDesign` lies in the
open interval `(0, π / 2)`. -/
theorem foldingAngle_mem_Ioo_dualCellDesign :
    dualCellDesign.foldingAngle 0 0 ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨KreslingDesign.foldingAngle_pos (by norm_num [KreslingDesign.height, dualCellDesign])
    inwardProjection_pos_dualCellDesign, Real.arctan_lt_pi_div_two _⟩

private lemma creaseLengthA_lt_creaseLengthB_of_six_seventy {R h₀ : ℝ} (hR : 0 < R) :
    (KreslingDesign.mk 6 R h₀ (70 * Real.pi / 180)).creaseLengthA 0 0 <
      (KreslingDesign.mk 6 R h₀ (70 * Real.pi / 180)).creaseLengthB 0 0 := by
  rw [KreslingDesign.creaseLengthA_def, KreslingDesign.creaseLengthB_def]
  simp only [Nat.cast_ofNat]
  have hpi := Real.pi_pos
  rw [show (0 : ℝ) / 2 + 70 * Real.pi / 180 / 2 - Real.pi / (2 * 6) = Real.pi / 9 by ring,
    show (0 : ℝ) / 2 + 70 * Real.pi / 180 / 2 + Real.pi / (2 * 6) = 5 * Real.pi / 18 by ring]
  have hsinA_pos : 0 < Real.sin (Real.pi / 9) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_lt : Real.sin (Real.pi / 9) < Real.sin (5 * Real.pi / 18) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsq_lt : Real.sin (Real.pi / 9) ^ 2 < Real.sin (5 * Real.pi / 18) ^ 2 :=
    sq_lt_sq' (by linarith) hsin_lt
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  linarith [mul_lt_mul_of_pos_left hsq_lt (by positivity : 0 < 4 * R ^ 2)]

/-- At equilibrium (`δu = 0`, `δφ = 0`), crease length `a₀` is strictly shorter than `b₀` for
`chainCellDesign`. -/
theorem creaseLengthA_lt_creaseLengthB_chainCellDesign :
    chainCellDesign.creaseLengthA 0 0 < chainCellDesign.creaseLengthB 0 0 :=
  creaseLengthA_lt_creaseLengthB_of_six_seventy (by norm_num [chainCellDesign])

/-- At equilibrium (`δu = 0`, `δφ = 0`), crease length `a₀` is strictly shorter than `b₀` for
`dualCellDesign`. -/
theorem creaseLengthA_lt_creaseLengthB_dualCellDesign :
    dualCellDesign.creaseLengthA 0 0 < dualCellDesign.creaseLengthB 0 0 :=
  creaseLengthA_lt_creaseLengthB_of_six_seventy (by norm_num [dualCellDesign])

end PaperInstances

end Papers.arxiv_2303_04323
