module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Item Geometry, Rotation Constraints, and Separating Hyperplanes

This module formalizes under standard Lean axioms the planar geometric kinematics, orthogonal
rotation constraints, rectangular convex hulls, shelf containment constraints, and binary-switched
separating hyperplane collision-avoidance constraints for stowing rectangular items in a 2D
bookshelf.

## Main declarations

* `Papers.arxiv_2312_13472.planarVec`: explicit coordinate constructor `(x, y)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2312_13472.bookShelf`: closed rectangular shelf `[0, W] × [0, H]` in
  `EuclideanSpace ℝ (Fin 2)`, with convexity, compactness, and interior characterizations.
* `Papers.arxiv_2312_13472.rotMat`, `Papers.arxiv_2312_13472.IsProperRotation`,
  `Papers.arxiv_2312_13472.IsRightSideUp`: planar rotation matrices, the `SO(2)` orthogonality
  and unit-determinant predicate `Rᵀ * R = 1 ∧ R.det = 1`, exact trigonometric parameterization
  `isProperRotation_iff_exists_rotMat`, upright orientation constraint `0 ≤ R 0 0`, and unique
  angle recovery on `[-(π / 2), π / 2]`.
* `Papers.arxiv_2312_13472.rectOffset`, `Papers.arxiv_2312_13472.itemVertex`,
  `Papers.arxiv_2312_13472.itemVertexLinearMap`, `Papers.arxiv_2312_13472.rectVertex`,
  `Papers.arxiv_2312_13472.bodyRect`, `Papers.arxiv_2312_13472.itemShape`: rigid-body vertex
  kinematics `x + R h_k`, joint `ℝ`-linearity in `(x, R)`, centroid recovery, body-frame and
  world-frame rectangular item shapes, and exact convex-hull representations over the four corners.
* `Papers.arxiv_2312_13472.VerticesInShelf`,
  `Papers.arxiv_2312_13472.itemShape_subset_bookShelf_iff`: equivalence between containment of
  the entire rectangular item in the shelf and containment of its four vertices.
* `Papers.arxiv_2312_13472.IsUnitNormal`,
  `Papers.arxiv_2312_13472.IsSeparatedByHyperplane`,
  `Papers.arxiv_2312_13472.AreRectsSeparated`: unit-normal constraint `⟪a, a⟫_ℝ = 1`,
  binary-switched separating hyperplane inequalities with clearance margin `(1 - z) * δ`, exact
  four-vertex reduction for rectangular shapes, minimal Euclidean distance `2 * δ ≤ ‖p₁ - p₂‖`
  under `z = 0`, and geometric Hahn–Banach characterizations for both disjoint interiors (`z = 1`)
  and disjoint compact shapes (`z = 0, δ > 0`), plus concrete shelf benchmark witnesses.

## Source correspondence

* Section III-A (`sect_task_planning.tex`, lines 3–28), Equations (1)–(4): rigid-body vertex
  kinematics (`itemVertex`, `rectVertex`, `itemVertexLinearMap`), shelf vertex containment
  (`bookShelf`, `VerticesInShelf`, `itemShape_subset_bookShelf_iff`), `SO(2)` rotation constraint
  (`rotMat`, `IsProperRotation`, `isProperRotation_iff_exists_rotMat`), and right-side-up angle
  constraint (`IsRightSideUp`, `isRightSideUp_rotMat_iff_mem_Icc`,
  `isProperRotation_and_isRightSideUp_iff_existsUnique`).
* Section III-A (`sect_task_planning.tex`, lines 30–36), Equation (5): unit-normal constraint
  (`IsUnitNormal`), binary-switched separating hyperplanes with clearance parameter `δ`
  (`IsSeparatedByHyperplane`, `AreRectsSeparated`,
  `isSeparatedByHyperplane_itemShape_iff_areRectsSeparated`), minimal Euclidean separation bound
  (`two_mul_delta_le_norm_sub_of_separated_zero`), and exact convex separation equivalences
  (`disjoint_interior_iff_exists_separated_one`, `disjoint_iff_exists_pos_delta_separated_zero`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13472

open scoped Matrix InnerProductSpace

/-! ### Section 1: Planar Euclidean Vectors and Bookshelf Region -/

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ k : Fin 4, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  simp [Fin.forall_fin_succ]

/-- Explicit planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `planarVec`. -/
theorem planarVec_def (x y : ℝ) : planarVec x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem planarVec_apply_zero (x y : ℝ) : planarVec x y 0 = x := rfl
@[simp, grind =] theorem planarVec_apply_one (x y : ℝ) : planarVec x y 1 = y := rfl

private theorem ext_planar {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i <;> assumption

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` equals `planarVec` of its two coordinates. -/
theorem eq_planarVec (p : EuclideanSpace ℝ (Fin 2)) : p = planarVec (p 0) (p 1) :=
  ext_planar rfl rfl

@[simp, grind =]
theorem planarVec_inj {x₁ y₁ x₂ y₂ : ℝ} :
    planarVec x₁ y₁ = planarVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩

@[simp, grind =] theorem planarVec_zero_zero : planarVec 0 0 = 0 := ext_planar rfl rfl

@[simp, grind =]
theorem planarVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ + planarVec x₂ y₂ = planarVec (x₁ + x₂) (y₁ + y₂) := ext_planar rfl rfl

@[simp, grind =]
theorem planarVec_neg (x y : ℝ) : -planarVec x y = planarVec (-x) (-y) := ext_planar rfl rfl

@[simp, grind =]
theorem planarVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarVec x₁ y₁ - planarVec x₂ y₂ = planarVec (x₁ - x₂) (y₁ - y₂) := ext_planar rfl rfl

@[simp, grind =]
theorem planarVec_smul (c x y : ℝ) :
    c • planarVec x y = planarVec (c * x) (c * y) := ext_planar rfl rfl

private theorem inner_planar_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp, grind =]
theorem inner_planarVec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarVec x₁ y₁, planarVec x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_planar_eq]; simp

private theorem norm_sq_planar_eq (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_planar_eq]; ring

@[simp, grind =]
theorem norm_sq_planarVec (x y : ℝ) : ‖planarVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_planar_eq]; simp

private theorem toEuclideanCLM_coord_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  change (A *ᵥ v.ofLp) 0 = A 0 0 * v 0 + A 0 1 * v 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem toEuclideanCLM_coord_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  change (A *ᵥ v.ofLp) 1 = A 1 0 * v 0 + A 1 1 * v 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `Matrix.toEuclideanCLM` on `planarVec x y` in explicit planar coordinates. -/
@[grind =]
theorem toEuclideanCLM_planarVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (planarVec x y) =
      planarVec (A 0 0 * x + A 0 1 * y) (A 1 0 * x + A 1 1 * y) :=
  ext_planar (by simp [toEuclideanCLM_coord_zero]) (by simp [toEuclideanCLM_coord_one])

private theorem box_eq_homeomorph_preimage (s₀ s₁ : Set ℝ) :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s₀ ∧ p 1 ∈ s₁} =
      (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)) ⁻¹' (Set.univ.pi ![s₀, s₁]) := by
  ext p; simp [Fin.forall_fin_two]; rfl

/-- The 2D rectangular bookshelf region `[0, W] × [0, H]` in `EuclideanSpace ℝ (Fin 2)`. -/
def bookShelf (W H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 W ∧ p 1 ∈ Set.Icc 0 H}

/-- Definitional unfolding of `bookShelf`. -/
theorem bookShelf_def (W H : ℝ) :
    bookShelf W H = {p | p 0 ∈ Set.Icc 0 W ∧ p 1 ∈ Set.Icc 0 H} := rfl

@[simp, grind =]
theorem mem_bookShelf_iff {W H : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ bookShelf W H ↔ p 0 ∈ Set.Icc 0 W ∧ p 1 ∈ Set.Icc 0 H := Iff.rfl

/-- The bookshelf region `bookShelf W H` is convex. -/
theorem convex_bookShelf (W H : ℝ) : Convex ℝ (bookShelf W H) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_bookShelf_iff, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  refine ⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩
  · calc
      a * p 0 + b * q 0 ≤ (a + b) * W := by nlinarith
      _ = W := by rw [hab, one_mul]
  · calc
      a * p 1 + b * q 1 ≤ (a + b) * H := by nlinarith
      _ = H := by rw [hab, one_mul]

/-- The bookshelf region `bookShelf W H` is closed. -/
theorem isClosed_bookShelf (W H : ℝ) : IsClosed (bookShelf W H) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- The bookshelf region `bookShelf W H` is compact. -/
theorem isCompact_bookShelf (W H : ℝ) : IsCompact (bookShelf W H) := by
  rw [bookShelf_def, box_eq_homeomorph_preimage]
  refine (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isCompact_preimage.mpr ?_
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- `bookShelf W H` is nonempty if and only if `0 ≤ W` and `0 ≤ H`. -/
theorem bookShelf_nonempty_iff {W H : ℝ} : (bookShelf W H).Nonempty ↔ 0 ≤ W ∧ 0 ≤ H := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨hW, hH⟩ ↦ ⟨planarVec 0 0, by simp [hW, hH]⟩⟩
  simp only [mem_bookShelf_iff, Set.mem_Icc] at hp
  exact ⟨hp.1.1.trans hp.1.2, hp.2.1.trans hp.2.2⟩

/-- The topological interior of `bookShelf W H` is the open rectangle `(0, W) × (0, H)`. -/
theorem interior_bookShelf (W H : ℝ) :
    interior (bookShelf W H) = {p | p 0 ∈ Set.Ioo 0 W ∧ p 1 ∈ Set.Ioo 0 H} := by
  rw [bookShelf_def, box_eq_homeomorph_preimage, box_eq_homeomorph_preimage,
    ← (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).preimage_interior, interior_pi_set Set.finite_univ]
  ext p; simp [Fin.forall_fin_two, interior_Icc]

/-- The interior of `bookShelf W H` is nonempty if and only if `0 < W` and `0 < H`. -/
theorem interior_bookShelf_nonempty_iff {W H : ℝ} :
    (interior (bookShelf W H)).Nonempty ↔ 0 < W ∧ 0 < H := by
  rw [interior_bookShelf]
  constructor
  · rintro ⟨p, hp⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hp
    exact ⟨hp.1.1.trans hp.1.2, hp.2.1.trans hp.2.2⟩
  · rintro ⟨hW, hH⟩
    refine ⟨planarVec (W / 2) (H / 2), ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, planarVec_apply_zero, planarVec_apply_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Section 2: Planar Rotation Matrices, `SO(2)` Orthogonality, and Upright Orientation -/

/-- Planar counterclockwise rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional unfolding of `rotMat`. -/
theorem rotMat_def (θ : ℝ) :
    rotMat θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

@[simp, grind =] theorem rotMat_zero_zero (θ : ℝ) : rotMat θ 0 0 = Real.cos θ := rfl
@[simp, grind =] theorem rotMat_zero_one (θ : ℝ) : rotMat θ 0 1 = -Real.sin θ := rfl
@[simp, grind =] theorem rotMat_one_zero (θ : ℝ) : rotMat θ 1 0 = Real.sin θ := rfl
@[simp, grind =] theorem rotMat_one_one (θ : ℝ) : rotMat θ 1 1 = Real.cos θ := rfl

@[simp, grind =]
theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle addition homomorphism `rotMat (θ₁ + θ₂) = rotMat θ₁ * rotMat θ₂`. -/
theorem rotMat_add (θ₁ θ₂ : ℝ) : rotMat (θ₁ + θ₂) = rotMat θ₁ * rotMat θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Negating the rotation angle transposes the rotation matrix. -/
theorem rotMat_neg (θ : ℝ) : rotMat (-θ) = (rotMat θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transpose of `rotMat θ` equals `rotMat (-θ)`. -/
theorem rotMat_transpose (θ : ℝ) : (rotMat θ)ᵀ = rotMat (-θ) := (rotMat_neg θ).symm

/-- Relative rotation identity `(rotMat θ₁)ᵀ * rotMat θ₂ = rotMat (θ₂ - θ₁)`. -/
theorem rotMat_transpose_mul_rotMat (θ₁ θ₂ : ℝ) :
    (rotMat θ₁)ᵀ * rotMat θ₂ = rotMat (θ₂ - θ₁) := by
  rw [rotMat_transpose, ← rotMat_add]; ring_nf

@[simp, grind =]
theorem rotMat_transpose_mul_self (θ : ℝ) : (rotMat θ)ᵀ * rotMat θ = 1 := by
  rw [rotMat_transpose_mul_rotMat, sub_self, rotMat_zero]

@[simp, grind =]
theorem rotMat_mul_transpose_self (θ : ℝ) : rotMat θ * (rotMat θ)ᵀ = 1 := by
  rw [rotMat_transpose, ← rotMat_add, add_neg_cancel, rotMat_zero]

@[simp, grind =]
theorem det_rotMat (θ : ℝ) : (rotMat θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat_zero_zero, rotMat_one_one, rotMat_zero_one, rotMat_one_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

@[simp, grind =]
theorem trace_rotMat (θ : ℝ) : (rotMat θ).trace = 2 * Real.cos θ := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- `rotMat θ` acts as a Euclidean isometry on `EuclideanSpace ℝ (Fin 2)`. -/
@[grind =]
theorem norm_toEuclideanCLM_rotMat (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat θ) v‖ = ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_planar_eq, norm_sq_planar_eq, toEuclideanCLM_coord_zero, toEuclideanCLM_coord_one]
    simp only [rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one]
    calc
      (Real.cos θ * v 0 + -Real.sin θ * v 1) ^ 2 +
          (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (rotMat θ) v), norm_nonneg v]

/-- Proper planar rotation constraint `Rᵀ * R = 1 ∧ R.det = 1` defining `SO(2)`. -/
def IsProperRotation (R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Rᵀ * R = 1 ∧ R.det = 1

/-- Definitional unfolding of `IsProperRotation`. -/
theorem isProperRotation_def (R : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProperRotation R = (Rᵀ * R = 1 ∧ R.det = 1) := rfl

@[simp, grind =]
theorem isProperRotation_iff {R : Matrix (Fin 2) (Fin 2) ℝ} :
    IsProperRotation R ↔ Rᵀ * R = 1 ∧ R.det = 1 := Iff.rfl

/-- The `2 × 2` identity matrix satisfies `IsProperRotation`. -/
theorem isProperRotation_one : IsProperRotation 1 := by simp

/-- `IsProperRotation` is closed under matrix multiplication. -/
theorem IsProperRotation.mul {R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : IsProperRotation R₁) (h₂ : IsProperRotation R₂) :
    IsProperRotation (R₁ * R₂) := by
  refine ⟨?_, by rw [Matrix.det_mul, h₁.2, h₂.2, mul_one]⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ᵀ R₁ R₂, h₁.1,
    Matrix.one_mul, h₂.1]

/-- Right-orthogonality `R * Rᵀ = 1` follows from `IsProperRotation R`. -/
theorem IsProperRotation.mul_transpose_self {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsProperRotation R) : R * Rᵀ = 1 := mul_eq_one_comm.mp h.1

/-- `IsProperRotation` is closed under matrix transposition. -/
theorem IsProperRotation.transpose {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsProperRotation R) : IsProperRotation Rᵀ :=
  ⟨by simpa using h.mul_transpose_self, by rw [Matrix.det_transpose, h.2]⟩

/-- Every rotation matrix `rotMat θ` satisfies `IsProperRotation`. -/
theorem isProperRotation_rotMat (θ : ℝ) : IsProperRotation (rotMat θ) :=
  ⟨rotMat_transpose_mul_self θ, det_rotMat θ⟩

/-- Entrywise characterization of `2 × 2` proper rotations:
`R 1 1 = R 0 0`, `R 0 1 = -R 1 0`, and `R 0 0 ^ 2 + R 1 0 ^ 2 = 1`. -/
theorem isProperRotation_iff_entries {R : Matrix (Fin 2) (Fin 2) ℝ} :
    IsProperRotation R ↔ R 1 1 = R 0 0 ∧ R 0 1 = -R 1 0 ∧ R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
  constructor
  · rintro ⟨horth, hdet⟩
    have h00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 0) 0
    have h11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun horth 1) 1
    have hd : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    have hsum : (R 1 1 - R 0 0) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h11, h01, hsq⟩
    refine ⟨?_, by rw [Matrix.det_fin_two, h11, h01]; nlinarith⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h01] <;> nlinarith

/-- Exact trigonometric parameterization of `SO(2)`: a `2 × 2` real matrix satisfies
`IsProperRotation` if and only if it equals `rotMat θ` for some angle `θ : ℝ`. -/
theorem isProperRotation_iff_exists_rotMat {R : Matrix (Fin 2) (Fin 2) ℝ} :
    IsProperRotation R ↔ ∃ θ : ℝ, R = rotMat θ := by
  constructor
  · intro hR
    obtain ⟨h11, h01, hsq⟩ := isProperRotation_iff_entries.mp hR
    have hc_le : -1 ≤ R 0 0 ∧ R 0 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hcos : Real.cos (Real.arccos (R 0 0)) = R 0 0 := Real.cos_arccos hc_le.1 hc_le.2
    by_cases hs : 0 ≤ R 1 0
    · refine ⟨Real.arccos (R 0 0), ?_⟩
      have hsin : Real.sin (Real.arccos (R 0 0)) = R 1 0 := by
        rw [Real.sin_arccos, show 1 - R 0 0 ^ 2 = R 1 0 ^ 2 by linarith, Real.sqrt_sq hs]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01]
    · push Not at hs
      refine ⟨-Real.arccos (R 0 0), ?_⟩
      have hsin : Real.sin (Real.arccos (R 0 0)) = -R 1 0 := by
        rw [Real.sin_arccos, show 1 - R 0 0 ^ 2 = (-R 1 0) ^ 2 by nlinarith,
          Real.sqrt_sq (by linarith)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01]
  · rintro ⟨θ, rfl⟩
    exact isProperRotation_rotMat θ

/-- Every `IsProperRotation` matrix preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem IsProperRotation.norm_toEuclideanCLM {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R v‖ = ‖v‖ := by
  obtain ⟨θ, rfl⟩ := isProperRotation_iff_exists_rotMat.mp hR
  exact norm_toEuclideanCLM_rotMat θ v

/-- Every `IsProperRotation` matrix preserves the Euclidean inner product on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem IsProperRotation.inner_toEuclideanCLM {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : IsProperRotation R) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) R u, Matrix.toEuclideanCLM (𝕜 := ℝ) R v⟫_ℝ = ⟪u, v⟫_ℝ := by
  obtain ⟨θ, rfl⟩ := isProperRotation_iff_exists_rotMat.mp hR
  rw [inner_planar_eq, inner_planar_eq, toEuclideanCLM_coord_zero, toEuclideanCLM_coord_one,
    toEuclideanCLM_coord_zero, toEuclideanCLM_coord_one]
  simp only [rotMat_zero_zero, rotMat_zero_one, rotMat_one_zero, rotMat_one_one]
  calc
    (Real.cos θ * u 0 + -Real.sin θ * u 1) * (Real.cos θ * v 0 + -Real.sin θ * v 1) +
        (Real.sin θ * u 0 + Real.cos θ * u 1) * (Real.sin θ * v 0 + Real.cos θ * v 1) =
      (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (u 0 * v 0 + u 1 * v 1) := by ring
    _ = u 0 * v 0 + u 1 * v 1 := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Right-side-up constraint `0 ≤ R 0 0` preventing upside-down item orientations. -/
def IsRightSideUp (R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := 0 ≤ R 0 0

/-- Definitional unfolding of `IsRightSideUp`. -/
theorem isRightSideUp_def (R : Matrix (Fin 2) (Fin 2) ℝ) : IsRightSideUp R = (0 ≤ R 0 0) := rfl

@[simp, grind =]
theorem isRightSideUp_iff {R : Matrix (Fin 2) (Fin 2) ℝ} : IsRightSideUp R ↔ 0 ≤ R 0 0 := Iff.rfl

/-- The `2 × 2` identity matrix satisfies `IsRightSideUp`. -/
theorem isRightSideUp_one : IsRightSideUp 1 := by simp

/-- `rotMat θ` satisfies `IsRightSideUp` if and only if `0 ≤ Real.cos θ`. -/
@[grind =]
theorem isRightSideUp_rotMat_iff {θ : ℝ} : IsRightSideUp (rotMat θ) ↔ 0 ≤ Real.cos θ := Iff.rfl

/-- Principal-angle characterization of `IsRightSideUp`: for `θ ∈ [-π, π]`, `rotMat θ` is
right-side-up if and only if `θ ∈ [-(π / 2), π / 2]`. -/
theorem isRightSideUp_rotMat_iff_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    IsRightSideUp (rotMat θ) ↔ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [isRightSideUp_rotMat_iff]
  refine ⟨fun hcos ↦ ⟨?_, ?_⟩, Real.cos_nonneg_of_mem_Icc⟩
  · by_contra hlt; push Not at hlt
    have hneg : Real.cos (-θ) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos, hθ.1])
    rw [Real.cos_neg] at hneg; linarith
  · by_contra hgt; push Not at hgt
    have hneg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos, hθ.2])
    linarith

/-- `rotMat` is injective on the upright angle interval `[-(π / 2), π / 2]`. -/
theorem injOn_rotMat_Icc : Set.InjOn rotMat (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun _ hθ₁ _ hθ₂ hEq ↦ Real.injOn_sin hθ₁ hθ₂ (by simpa using congr_fun (congr_fun hEq 1) 0)

/-- On `[-(π / 2), π / 2]`, `rotMat θ = 1` holds if and only if `θ = 0`. -/
theorem rotMat_eq_one_iff_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    rotMat θ = 1 ↔ θ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rotMat_zero⟩
  exact injOn_rotMat_Icc hθ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (h.trans rotMat_zero.symm)

/-- A `2 × 2` real matrix is a right-side-up proper rotation if and only if it is parameterized
by a unique angle `θ ∈ [-(π / 2), π / 2]`. -/
theorem isProperRotation_and_isRightSideUp_iff_existsUnique {R : Matrix (Fin 2) (Fin 2) ℝ} :
    IsProperRotation R ∧ IsRightSideUp R ↔
      ∃! θ, θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧ R = rotMat θ := by
  constructor
  · rintro ⟨hR, hup⟩
    obtain ⟨h11, h01, hsq⟩ := isProperRotation_iff_entries.mp hR
    rw [isRightSideUp_iff] at hup
    have hs_le : -1 ≤ R 1 0 ∧ R 1 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    refine ⟨Real.arcsin (R 1 0), ⟨Real.arcsin_mem_Icc (R 1 0), ?_⟩, ?_⟩
    · have hsin : Real.sin (Real.arcsin (R 1 0)) = R 1 0 := Real.sin_arcsin hs_le.1 hs_le.2
      have hcos : Real.cos (Real.arcsin (R 1 0)) = R 0 0 := by
        rw [Real.cos_arcsin, show 1 - R 1 0 ^ 2 = R 0 0 ^ 2 by linarith, Real.sqrt_sq hup]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01]
    · rintro θ ⟨hθ, rfl⟩
      exact (Real.arcsin_sin hθ.1 hθ.2).symm
  · rintro ⟨θ, ⟨hθ, rfl⟩, -⟩
    exact ⟨isProperRotation_rotMat θ,
      isRightSideUp_rotMat_iff.mpr (Real.cos_nonneg_of_mem_Icc hθ)⟩

/-! ### Section 3: Rigid-Body Vertex Kinematics, Rectangular Shapes, and Shelf Containment -/

/-- The four body-frame corner offsets `(-w/2, -h/2)`, `(w/2, -h/2)`, `(w/2, h/2)`, `(-w/2, h/2)`
of a centered rectangle of width `w` and height `h`. -/
noncomputable def rectOffset (w h : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec (-(w / 2)) (-(h / 2)), planarVec (w / 2) (-(h / 2)),
    planarVec (w / 2) (h / 2), planarVec (-(w / 2)) (h / 2)]

/-- Definitional unfolding of `rectOffset`. -/
theorem rectOffset_def (w h : ℝ) :
    rectOffset w h =
      ![planarVec (-(w / 2)) (-(h / 2)), planarVec (w / 2) (-(h / 2)),
        planarVec (w / 2) (h / 2), planarVec (-(w / 2)) (h / 2)] := rfl

@[simp, grind =]
theorem rectOffset_zero (w h : ℝ) : rectOffset w h 0 = planarVec (-(w / 2)) (-(h / 2)) := rfl

@[simp, grind =]
theorem rectOffset_one (w h : ℝ) : rectOffset w h 1 = planarVec (w / 2) (-(h / 2)) := rfl

@[simp, grind =]
theorem rectOffset_two (w h : ℝ) : rectOffset w h 2 = planarVec (w / 2) (h / 2) := rfl

@[simp, grind =]
theorem rectOffset_three (w h : ℝ) : rectOffset w h 3 = planarVec (-(w / 2)) (h / 2) := rfl

/-- The four body-frame corner offsets sum to zero because the rectangle is centered at `0`. -/
@[simp, grind =]
theorem sum_rectOffset (w h : ℝ) : ∑ k : Fin 4, rectOffset w h k = 0 := by
  rw [Fin.sum_univ_four]
  exact ext_planar (by simp) (by simp)

/-- All four corner offsets lie at squared Euclidean distance `(w / 2) ^ 2 + (h / 2) ^ 2` from `0`.
-/
@[simp]
theorem norm_sq_rectOffset (w h : ℝ) (k : Fin 4) :
    ‖rectOffset w h k‖ ^ 2 = (w / 2) ^ 2 + (h / 2) ^ 2 := by
  revert k; rw [forall_fin_four]; simp

/-- Rigid-body point kinematics mapping a body-frame offset `offset` under centroid `x` and
orientation matrix `R` to `x + R offset` in world coordinates. -/
noncomputable def itemVertex (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (offset : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + Matrix.toEuclideanCLM (𝕜 := ℝ) R offset

/-- Definitional unfolding of `itemVertex`. -/
theorem itemVertex_def (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (offset : EuclideanSpace ℝ (Fin 2)) :
    itemVertex x R offset = x + Matrix.toEuclideanCLM (𝕜 := ℝ) R offset := rfl

@[simp, grind =]
theorem itemVertex_zero_offset (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    itemVertex x R 0 = x := by simp [itemVertex]

@[simp, grind =]
theorem itemVertex_one_rot (x offset : EuclideanSpace ℝ (Fin 2)) :
    itemVertex x 1 offset = x + offset := by simp [itemVertex]

@[simp, grind =]
theorem itemVertex_coord_zero (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (offset : EuclideanSpace ℝ (Fin 2)) :
    itemVertex x R offset 0 = x 0 + (R 0 0 * offset 0 + R 0 1 * offset 1) := by
  simp [itemVertex, toEuclideanCLM_coord_zero]

@[simp, grind =]
theorem itemVertex_coord_one (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (offset : EuclideanSpace ℝ (Fin 2)) :
    itemVertex x R offset 1 = x 1 + (R 1 0 * offset 0 + R 1 1 * offset 1) := by
  simp [itemVertex, toEuclideanCLM_coord_one]

/-- For a fixed body-frame offset vector, the world-frame point `itemVertex x R offset` depends
`ℝ`-linearly on the pair `(x, R)`. -/
noncomputable def itemVertexLinearMap (offset : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := itemVertex p.1 p.2 offset
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, itemVertex_def, map_add, add_apply]; abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, itemVertex_def, map_smul, smul_apply,
      RingHom.id_apply, smul_add]

/-- Definitional unfolding of `itemVertexLinearMap`. -/
theorem itemVertexLinearMap_def (offset : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) :
    itemVertexLinearMap offset p = itemVertex p.1 p.2 offset := rfl

@[simp, grind =]
theorem itemVertexLinearMap_apply (offset : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) :
    itemVertexLinearMap offset p = itemVertex p.1 p.2 offset := rfl

/-- For fixed pose `(x, R)`, `itemVertex x R` is an `ℝ`-affine map in the body-frame point. -/
noncomputable def itemVertexAffineMap (x : EuclideanSpace ℝ (Fin 2))
    (R : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) x).toAffineMap.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) R).toLinearMap.toAffineMap

/-- Definitional unfolding of `itemVertexAffineMap`. -/
theorem itemVertexAffineMap_def (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    itemVertexAffineMap x R =
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) x).toAffineMap.comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) R).toLinearMap.toAffineMap := rfl

@[simp, grind =]
theorem itemVertexAffineMap_apply (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    itemVertexAffineMap x R q = itemVertex x R q := by
  simp [itemVertexAffineMap, itemVertex, vadd_eq_add]

/-- World-frame coordinates of the `k`-th corner of a rectangle with centroid `x`, orientation
matrix `R`, width `w`, and height `h`. -/
noncomputable def rectVertex (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  itemVertex x R (rectOffset w h k)

/-- Definitional unfolding of `rectVertex`. -/
theorem rectVertex_def (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) (k : Fin 4) :
    rectVertex x R w h k = itemVertex x R (rectOffset w h k) := rfl

@[grind =]
theorem rectVertex_apply (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) (k : Fin 4) :
    rectVertex x R w h k = itemVertex x R (rectOffset w h k) := rfl

/-- Sum of the four world-frame rectangle vertices equals `4 • x`. -/
theorem sum_rectVertex (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) (w h : ℝ) :
    ∑ k : Fin 4, rectVertex x R w h k = (4 : ℝ) • x := by
  simp_rw [rectVertex_def, itemVertex_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← map_sum, sum_rectOffset, map_zero, add_zero]
  ext i; simp [nsmul_eq_mul]

/-- The arithmetic average of the four world-frame vertices recovers the item centroid `x`. -/
theorem centroid_rectVertex (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) : (1 / 4 : ℝ) • ∑ k : Fin 4, rectVertex x R w h k = x := by
  rw [sum_rectVertex, smul_smul]; norm_num

/-- Centered body-frame rectangle `[-(w / 2), w / 2] × [-(h / 2), h / 2]`. -/
def bodyRect (w h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Set.Icc (-(w / 2)) (w / 2) ∧ q 1 ∈ Set.Icc (-(h / 2)) (h / 2)}

/-- Definitional unfolding of `bodyRect`. -/
theorem bodyRect_def (w h : ℝ) :
    bodyRect w h =
      {q | q 0 ∈ Set.Icc (-(w / 2)) (w / 2) ∧ q 1 ∈ Set.Icc (-(h / 2)) (h / 2)} := rfl

@[simp, grind =]
theorem mem_bodyRect_iff {w h : ℝ} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ bodyRect w h ↔
      q 0 ∈ Set.Icc (-(w / 2)) (w / 2) ∧ q 1 ∈ Set.Icc (-(h / 2)) (h / 2) := Iff.rfl

/-- `bodyRect w h` is convex for all `w` and `h`. -/
theorem convex_bodyRect (w h : ℝ) : Convex ℝ (bodyRect w h) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_bodyRect_iff, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc
      -(w / 2) = (a + b) * -(w / 2) := by rw [hab, one_mul]
      _ ≤ a * p 0 + b * q 0 := by nlinarith
  · calc
      a * p 0 + b * q 0 ≤ (a + b) * (w / 2) := by nlinarith
      _ = w / 2 := by rw [hab, one_mul]
  · calc
      -(h / 2) = (a + b) * -(h / 2) := by rw [hab, one_mul]
      _ ≤ a * p 1 + b * q 1 := by nlinarith
  · calc
      a * p 1 + b * q 1 ≤ (a + b) * (h / 2) := by nlinarith
      _ = h / 2 := by rw [hab, one_mul]

/-- `bodyRect w h` is closed. -/
theorem isClosed_bodyRect (w h : ℝ) : IsClosed (bodyRect w h) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- `bodyRect w h` is compact. -/
theorem isCompact_bodyRect (w h : ℝ) : IsCompact (bodyRect w h) := by
  rw [bodyRect_def, box_eq_homeomorph_preimage]
  refine (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).isCompact_preimage.mpr ?_
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- The origin belongs to `bodyRect w h` whenever `0 ≤ w` and `0 ≤ h`. -/
theorem zero_mem_bodyRect {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ bodyRect w h := by
  simp only [mem_bodyRect_iff, Set.mem_Icc, PiLp.zero_apply]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `bodyRect w h` is nonempty whenever `0 ≤ w` and `0 ≤ h`. -/
theorem bodyRect_nonempty {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) : (bodyRect w h).Nonempty :=
  ⟨0, zero_mem_bodyRect hw hh⟩

/-- Every corner offset `rectOffset w h k` lies in `bodyRect w h` when `0 ≤ w` and `0 ≤ h`. -/
theorem rectOffset_mem_bodyRect {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (k : Fin 4) :
    rectOffset w h k ∈ bodyRect w h := by
  revert k; rw [forall_fin_four]
  simp only [rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
    mem_bodyRect_iff, Set.mem_Icc, planarVec_apply_zero, planarVec_apply_one]
  exact ⟨⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩,
    ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩,
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩⟩

private theorem exists_unit_weight_symm_half {L u : ℝ} (hL : 0 ≤ L)
    (hu : u ∈ Set.Icc (-(L / 2)) (L / 2)) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ 1) ∧ (1 - α) * (-(L / 2)) + α * (L / 2) = u := by
  rw [Set.mem_Icc] at hu
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by linarith⟩
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    refine ⟨(u + L / 2) / L, ⟨div_nonneg (by linarith) hL, (div_le_one hLpos).mpr (by linarith)⟩,
      by field_simp [hL0]; ring⟩

/-- For `0 ≤ w` and `0 ≤ h`, the centered body-frame rectangle `bodyRect w h` equals the convex
hull of its four corner offsets `rectOffset w h`. -/
theorem bodyRect_eq_convexHull_rectOffset {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    bodyRect w h = convexHull ℝ (Set.range (rectOffset w h)) := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨α, ⟨hα0, hα1⟩, hq0⟩ := exists_unit_weight_symm_half hw hq.1
    obtain ⟨β, ⟨hβ0, hβ1⟩, hq1⟩ := exists_unit_weight_symm_half hh hq.2
    let wt : Fin 4 → ℝ :=
      ![(1 - α) * (1 - β), α * (1 - β), α * β, (1 - α) * β]
    refine mem_convexHull_of_exists_fintype wt (rectOffset w h) ?_ ?_
      (fun k ↦ Set.mem_range_self k) ?_
    · rw [forall_fin_four]
      exact ⟨mul_nonneg (by linarith) (by linarith), mul_nonneg (by linarith) (by linarith),
        mul_nonneg (by linarith) (by linarith), mul_nonneg (by linarith) (by linarith)⟩
    · rw [Fin.sum_univ_four]; simp [wt]; ring
    · rw [Fin.sum_univ_four]
      apply ext_planar
      · simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rectOffset_zero, rectOffset_one,
          rectOffset_two, rectOffset_three, planarVec_apply_zero]
        linear_combination hq0
      · simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rectOffset_zero, rectOffset_one,
          rectOffset_two, rectOffset_three, planarVec_apply_one]
        linear_combination hq1
  · refine convexHull_min ?_ (convex_bodyRect w h)
    rintro _ ⟨k, rfl⟩; exact rectOffset_mem_bodyRect hw hh k

/-- The topological interior of `bodyRect w h` is `(-(w / 2), w / 2) × (-(h / 2), h / 2)`. -/
theorem interior_bodyRect (w h : ℝ) :
    interior (bodyRect w h) =
      {q | q 0 ∈ Set.Ioo (-(w / 2)) (w / 2) ∧ q 1 ∈ Set.Ioo (-(h / 2)) (h / 2)} := by
  rw [bodyRect_def, box_eq_homeomorph_preimage, box_eq_homeomorph_preimage,
    ← (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).preimage_interior, interior_pi_set Set.finite_univ]
  ext q; simp [Fin.forall_fin_two, interior_Icc]

/-- World-frame rectangular item shape obtained by rigidly transforming `bodyRect w h` by centroid
`x` and orientation matrix `R`. -/
noncomputable def itemShape (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun q ↦ itemVertex x R q) '' bodyRect w h

/-- Definitional unfolding of `itemShape`. -/
theorem itemShape_def (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) (w h : ℝ) :
    itemShape x R w h = (fun q ↦ itemVertex x R q) '' bodyRect w h := rfl

@[simp, grind =]
theorem mem_itemShape_iff {x : EuclideanSpace ℝ (Fin 2)} {R : Matrix (Fin 2) (Fin 2) ℝ}
    {w h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ itemShape x R w h ↔ ∃ q ∈ bodyRect w h, itemVertex x R q = p := Iff.rfl

/-- For `0 ≤ w` and `0 ≤ h`, `itemShape x R w h` equals the convex hull of its four corners
`rectVertex x R w h`. -/
theorem itemShape_eq_convexHull_rectVertex (x : EuclideanSpace ℝ (Fin 2))
    (R : Matrix (Fin 2) (Fin 2) ℝ) {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    itemShape x R w h = convexHull ℝ (Set.range (rectVertex x R w h)) := by
  have hfun : (fun q ↦ itemVertex x R q) = ⇑(itemVertexAffineMap x R) := by ext q i; simp
  rw [itemShape_def, bodyRect_eq_convexHull_rectOffset hw hh, hfun,
    AffineMap.image_convexHull, ← Set.range_comp]
  rfl

/-- `itemShape x R w h` is convex. -/
theorem convex_itemShape (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) : Convex ℝ (itemShape x R w h) := by
  have hfun : (fun q ↦ itemVertex x R q) = ⇑(itemVertexAffineMap x R) := by ext q i; simp
  rw [itemShape_def, hfun]
  exact (convex_bodyRect w h).affine_image (itemVertexAffineMap x R)

/-- `itemShape x R w h` is compact. -/
theorem isCompact_itemShape (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) : IsCompact (itemShape x R w h) :=
  (isCompact_bodyRect w h).image
    (continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous)

/-- `itemShape x R w h` is closed. -/
theorem isClosed_itemShape (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (w h : ℝ) : IsClosed (itemShape x R w h) :=
  (isCompact_itemShape x R w h).isClosed

/-- The centroid `x` belongs to `itemShape x R w h` whenever `0 ≤ w` and `0 ≤ h`. -/
theorem mem_itemShape_self (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) : x ∈ itemShape x R w h :=
  ⟨0, zero_mem_bodyRect hw hh, itemVertex_zero_offset x R⟩

/-- `itemShape x R w h` is nonempty whenever `0 ≤ w` and `0 ≤ h`. -/
theorem itemShape_nonempty (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) : (itemShape x R w h).Nonempty :=
  ⟨x, mem_itemShape_self x R hw hh⟩

/-- Each world-frame corner `rectVertex x R w h k` lies in `itemShape x R w h` when `0 ≤ w, h`. -/
theorem rectVertex_mem_itemShape (x : EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    {w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) (k : Fin 4) :
    rectVertex x R w h k ∈ itemShape x R w h :=
  ⟨rectOffset w h k, rectOffset_mem_bodyRect hw hh k, rfl⟩

/-- Under upright orientation `R = 1`, `itemShape x 1 w h` is the axis-aligned rectangle
`[x 0 - w / 2, x 0 + w / 2] × [x 1 - h / 2, x 1 + h / 2]`. -/
theorem itemShape_one_eq_Icc (x : EuclideanSpace ℝ (Fin 2)) (w h : ℝ) :
    itemShape x 1 w h =
      {p | p 0 ∈ Set.Icc (x 0 - w / 2) (x 0 + w / 2) ∧
        p 1 ∈ Set.Icc (x 1 - h / 2) (x 1 + h / 2)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [mem_bodyRect_iff, Set.mem_Icc] at hq
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, itemVertex_one_rot, PiLp.add_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hp
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hp
    refine ⟨p - x, ?_, by simp⟩
    simp only [mem_bodyRect_iff, Set.mem_Icc, PiLp.sub_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private noncomputable def itemVertexHomeomorph (x : EuclideanSpace ℝ (Fin 2))
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsProperRotation R) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun q := itemVertex x R q
  invFun p := Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ (p - x)
  left_inv q := by
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) R q) = q := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ * Matrix.toEuclideanCLM (𝕜 := ℝ) R) q = q
      rw [← map_mul, hR.1, map_one]; rfl
    simp [itemVertex, hmul]
  right_inv p := by
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℝ) R
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ (p - x)) = p - x := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) R * Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ) (p - x) = p - x
      rw [← map_mul, hR.mul_transpose_self, map_one]; rfl
    dsimp only
    rw [itemVertex_def, hmul, add_sub_cancel]
  continuous_toFun := continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous
  continuous_invFun :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Rᵀ).continuous.comp (continuous_id.sub continuous_const)

/-- For `0 < w`, `0 < h`, and `IsProperRotation R`, the centroid `x` lies in
`interior (itemShape x R w h)`. -/
theorem mem_interior_itemShape_self (x : EuclideanSpace ℝ (Fin 2))
    {R : Matrix (Fin 2) (Fin 2) ℝ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hR : IsProperRotation R) : x ∈ interior (itemShape x R w h) := by
  have himg : interior (itemShape x R w h) =
      itemVertexHomeomorph x hR '' interior (bodyRect w h) :=
    ((itemVertexHomeomorph x hR).image_interior (bodyRect w h)).symm
  rw [himg]
  refine ⟨0, ?_, itemVertex_zero_offset x R⟩
  rw [interior_bodyRect]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, PiLp.zero_apply]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `0 < w`, `0 < h`, and `IsProperRotation R`, `interior (itemShape x R w h)` is nonempty. -/
theorem interior_itemShape_nonempty (x : EuclideanSpace ℝ (Fin 2))
    {R : Matrix (Fin 2) (Fin 2) ℝ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (hR : IsProperRotation R) : (interior (itemShape x R w h)).Nonempty :=
  ⟨x, mem_interior_itemShape_self x hw hh hR⟩

/-- Vertex-level shelf containment constraint requiring all four corners to lie in
`bookShelf W H`. -/
def VerticesInShelf (W H : ℝ) (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k : Fin 4, v k ∈ bookShelf W H

/-- Definitional unfolding of `VerticesInShelf`. -/
theorem verticesInShelf_def (W H : ℝ) (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    VerticesInShelf W H v = (∀ k : Fin 4, v k ∈ bookShelf W H) := rfl

@[simp, grind =]
theorem verticesInShelf_iff {W H : ℝ} {v : Fin 4 → EuclideanSpace ℝ (Fin 2)} :
    VerticesInShelf W H v ↔ ∀ k : Fin 4, v k ∈ bookShelf W H := Iff.rfl

/-- Exact shelf containment equivalence: for `0 ≤ w` and `0 ≤ h`,
`itemShape x R w h ⊆ bookShelf W H` if and only if its four corners satisfy
`VerticesInShelf W H (rectVertex x R w h)`. -/
theorem itemShape_subset_bookShelf_iff {x : EuclideanSpace ℝ (Fin 2)}
    {R : Matrix (Fin 2) (Fin 2) ℝ} {w h W H : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    itemShape x R w h ⊆ bookShelf W H ↔ VerticesInShelf W H (rectVertex x R w h) := by
  rw [itemShape_eq_convexHull_rectVertex x R hw hh, (convex_bookShelf W H).convexHull_subset_iff,
    Set.range_subset_iff, verticesInShelf_iff]

/-- Explicit coordinate characterization of shelf containment for an upright (`R = 1`) item. -/
theorem verticesInShelf_one_iff {x : EuclideanSpace ℝ (Fin 2)} {w h W H : ℝ}
    (hw : 0 ≤ w) (hh : 0 ≤ h) :
    VerticesInShelf W H (rectVertex x 1 w h) ↔
      0 ≤ x 0 - w / 2 ∧ x 0 + w / 2 ≤ W ∧ 0 ≤ x 1 - h / 2 ∧ x 1 + h / 2 ≤ H := by
  rw [verticesInShelf_iff, forall_fin_four]
  simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
    itemVertex_one_rot, mem_bookShelf_iff, Set.mem_Icc, PiLp.add_apply, planarVec_apply_zero,
    planarVec_apply_one]
  constructor
  · rintro ⟨h0, _, h2, _⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hxW, hy0, hyH⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-! ### Section 4: Separating Hyperplane Constraints, Clearance Margin, and Hahn–Banach -/

/-- Unit-normal constraint `⟪a, a⟫_ℝ = 1` for separating hyperplanes. -/
def IsUnitNormal (a : EuclideanSpace ℝ (Fin 2)) : Prop := ⟪a, a⟫_ℝ = 1

/-- Definitional unfolding of `IsUnitNormal`. -/
theorem isUnitNormal_def (a : EuclideanSpace ℝ (Fin 2)) : IsUnitNormal a = (⟪a, a⟫_ℝ = 1) := rfl

@[simp, grind =]
theorem isUnitNormal_iff {a : EuclideanSpace ℝ (Fin 2)} : IsUnitNormal a ↔ ⟪a, a⟫_ℝ = 1 := Iff.rfl

/-- `IsUnitNormal a` is equivalent to `‖a‖ = 1`. -/
theorem isUnitNormal_iff_norm_eq_one {a : EuclideanSpace ℝ (Fin 2)} :
    IsUnitNormal a ↔ ‖a‖ = 1 := by
  rw [isUnitNormal_iff, real_inner_self_eq_norm_sq]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg a], fun h ↦ by rw [h, one_pow]⟩

/-- `IsUnitNormal a` is equivalent to the dot-product normalization `a.ofLp ⬝ᵥ a.ofLp = 1`. -/
theorem isUnitNormal_iff_dotProduct {a : EuclideanSpace ℝ (Fin 2)} :
    IsUnitNormal a ↔ a.ofLp ⬝ᵥ a.ofLp = 1 := by
  rw [isUnitNormal_iff, inner_planar_eq]; simp [dotProduct, Fin.sum_univ_two]

/-- Coordinate characterization `a 0 ^ 2 + a 1 ^ 2 = 1` of `IsUnitNormal a`. -/
theorem isUnitNormal_iff_coords {a : EuclideanSpace ℝ (Fin 2)} :
    IsUnitNormal a ↔ a 0 ^ 2 + a 1 ^ 2 = 1 := by
  rw [isUnitNormal_iff, inner_planar_eq]; ring_nf

/-- A unit normal vector is nonzero. -/
theorem IsUnitNormal.ne_zero {a : EuclideanSpace ℝ (Fin 2)} (ha : IsUnitNormal a) : a ≠ 0 := by
  rintro rfl; simp [IsUnitNormal] at ha

/-- Negating a unit normal vector preserves `IsUnitNormal`. -/
theorem IsUnitNormal.neg {a : EuclideanSpace ℝ (Fin 2)} (ha : IsUnitNormal a) :
    IsUnitNormal (-a) := by simpa [IsUnitNormal] using ha

/-- Normalizing any nonzero vector `v` by `‖v‖⁻¹` produces a unit normal vector. -/
theorem isUnitNormal_norm_inv_smul {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsUnitNormal (‖v‖⁻¹ • v) := by
  rw [isUnitNormal_iff_norm_eq_one, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Binary-switched separating hyperplane predicate between two planar sets `S₁` and `S₂`, with
unit normal `a`, offset `b`, clearance parameter `δ`, and collision indicator `z`. -/
def IsSeparatedByHyperplane (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) : Prop :=
  IsUnitNormal a ∧
    (∀ p₁ ∈ S₁, ⟪a, p₁⟫_ℝ ≤ b - (1 - z) * δ) ∧
    (∀ p₂ ∈ S₂, b + (1 - z) * δ ≤ ⟪a, p₂⟫_ℝ)

/-- Definitional unfolding of `IsSeparatedByHyperplane`. -/
theorem isSeparatedByHyperplane_def (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) :
    IsSeparatedByHyperplane S₁ S₂ a b δ z =
      (IsUnitNormal a ∧
        (∀ p₁ ∈ S₁, ⟪a, p₁⟫_ℝ ≤ b - (1 - z) * δ) ∧
        (∀ p₂ ∈ S₂, b + (1 - z) * δ ≤ ⟪a, p₂⟫_ℝ)) := rfl

@[simp, grind =]
theorem isSeparatedByHyperplane_iff {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2)} {b δ z : ℝ} :
    IsSeparatedByHyperplane S₁ S₂ a b δ z ↔
      IsUnitNormal a ∧
        (∀ p₁ ∈ S₁, ⟪a, p₁⟫_ℝ ≤ b - (1 - z) * δ) ∧
        (∀ p₂ ∈ S₂, b + (1 - z) * δ ≤ ⟪a, p₂⟫_ℝ) := Iff.rfl

/-- Vertex-level separating hyperplane predicate checking the four corners of two rectangles. -/
def AreRectsSeparated (x₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁ h₁ : ℝ) (x₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : Matrix (Fin 2) (Fin 2) ℝ) (w₂ h₂ : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) : Prop :=
  IsUnitNormal a ∧
    (∀ k : Fin 4, ⟪a, rectVertex x₁ R₁ w₁ h₁ k⟫_ℝ ≤ b - (1 - z) * δ) ∧
    (∀ k : Fin 4, b + (1 - z) * δ ≤ ⟪a, rectVertex x₂ R₂ w₂ h₂ k⟫_ℝ)

/-- Definitional unfolding of `AreRectsSeparated`. -/
theorem areRectsSeparated_def (x₁ : EuclideanSpace ℝ (Fin 2)) (R₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (w₁ h₁ : ℝ) (x₂ : EuclideanSpace ℝ (Fin 2)) (R₂ : Matrix (Fin 2) (Fin 2) ℝ) (w₂ h₂ : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) :
    AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ z =
      (IsUnitNormal a ∧
        (∀ k : Fin 4, ⟪a, rectVertex x₁ R₁ w₁ h₁ k⟫_ℝ ≤ b - (1 - z) * δ) ∧
        (∀ k : Fin 4, b + (1 - z) * δ ≤ ⟪a, rectVertex x₂ R₂ w₂ h₂ k⟫_ℝ)) := rfl

@[simp, grind =]
theorem areRectsSeparated_iff {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁ h₁ : ℝ} {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} {b δ z : ℝ} :
    AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ z ↔
      IsUnitNormal a ∧
        (∀ k : Fin 4, ⟪a, rectVertex x₁ R₁ w₁ h₁ k⟫_ℝ ≤ b - (1 - z) * δ) ∧
        (∀ k : Fin 4, b + (1 - z) * δ ≤ ⟪a, rectVertex x₂ R₂ w₂ h₂ k⟫_ℝ) := Iff.rfl

private theorem convex_halfspace_le (a : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | ⟪a, p⟫_ℝ ≤ c} := by
  intro p hp q hq u v hu hv huv
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    u * ⟪a, p⟫_ℝ + v * ⟪a, q⟫_ℝ ≤ (u + v) * c := by nlinarith
    _ = c := by rw [huv, one_mul]

private theorem convex_halfspace_ge (a : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | c ≤ ⟪a, p⟫_ℝ} := by
  intro p hp q hq u v hu hv huv
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    c = (u + v) * c := by rw [huv, one_mul]
    _ ≤ u * ⟪a, p⟫_ℝ + v * ⟪a, q⟫_ℝ := by nlinarith

/-- Exact four-vertex reduction: for nonnegative item dimensions, hyperplane separation of the full
rectangular bodies `itemShape x₁ R₁ w₁ h₁` and `itemShape x₂ R₂ w₂ h₂` is equivalent to
`AreRectsSeparated`. -/
theorem isSeparatedByHyperplane_itemShape_iff_areRectsSeparated
    {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ} {w₁ h₁ : ℝ}
    {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hh₁ : 0 ≤ h₁) (hw₂ : 0 ≤ w₂) (hh₂ : 0 ≤ h₂)
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) :
    IsSeparatedByHyperplane (itemShape x₁ R₁ w₁ h₁) (itemShape x₂ R₂ w₂ h₂) a b δ z ↔
      AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ z := by
  have h₁ : (∀ p₁ ∈ itemShape x₁ R₁ w₁ h₁, ⟪a, p₁⟫_ℝ ≤ b - (1 - z) * δ) ↔
      ∀ k : Fin 4, ⟪a, rectVertex x₁ R₁ w₁ h₁ k⟫_ℝ ≤ b - (1 - z) * δ := by
    change itemShape x₁ R₁ w₁ h₁ ⊆ {p | ⟪a, p⟫_ℝ ≤ b - (1 - z) * δ} ↔
      ∀ k : Fin 4, rectVertex x₁ R₁ w₁ h₁ k ∈ {p | ⟪a, p⟫_ℝ ≤ b - (1 - z) * δ}
    rw [itemShape_eq_convexHull_rectVertex x₁ R₁ hw₁ hh₁,
      (convex_halfspace_le a (b - (1 - z) * δ)).convexHull_subset_iff, Set.range_subset_iff]
  have h₂ : (∀ p₂ ∈ itemShape x₂ R₂ w₂ h₂, b + (1 - z) * δ ≤ ⟪a, p₂⟫_ℝ) ↔
      ∀ k : Fin 4, b + (1 - z) * δ ≤ ⟪a, rectVertex x₂ R₂ w₂ h₂ k⟫_ℝ := by
    change itemShape x₂ R₂ w₂ h₂ ⊆ {p | b + (1 - z) * δ ≤ ⟪a, p⟫_ℝ} ↔
      ∀ k : Fin 4, rectVertex x₂ R₂ w₂ h₂ k ∈ {p | b + (1 - z) * δ ≤ ⟪a, p⟫_ℝ}
    rw [itemShape_eq_convexHull_rectVertex x₂ R₂ hw₂ hh₂,
      (convex_halfspace_ge a (b + (1 - z) * δ)).convexHull_subset_iff, Set.range_subset_iff]
  rw [isSeparatedByHyperplane_iff, areRectsSeparated_iff, h₁, h₂]

/-- Swapping `S₁` and `S₂` is accommodated by negating `(a, b)` to `(-a, -b)`. -/
theorem IsSeparatedByHyperplane.symm {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {a : EuclideanSpace ℝ (Fin 2)} {b δ z : ℝ}
    (h : IsSeparatedByHyperplane S₁ S₂ a b δ z) :
    IsSeparatedByHyperplane S₂ S₁ (-a) (-b) δ z :=
  ⟨h.1.neg, fun p₂ hp₂ ↦ by rw [inner_neg_left]; linarith [h.2.2 p₂ hp₂],
    fun p₁ hp₁ ↦ by rw [inner_neg_left]; linarith [h.2.1 p₁ hp₁]⟩

/-- Symmetric equivalence of `IsSeparatedByHyperplane` under `(S₁, S₂, a, b) ↔ (S₂, S₁, -a, -b)`. -/
theorem isSeparatedByHyperplane_comm_iff (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) (b δ z : ℝ) :
    IsSeparatedByHyperplane S₁ S₂ a b δ z ↔ IsSeparatedByHyperplane S₂ S₁ (-a) (-b) δ z :=
  ⟨IsSeparatedByHyperplane.symm, fun h ↦ by simpa using h.symm⟩

/-- Symmetry of `AreRectsSeparated` under swapping the two rectangles and negating `(a, b)`. -/
theorem AreRectsSeparated.symm {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ}
    {w₁ h₁ : ℝ} {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} {b δ z : ℝ}
    (h : AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ z) :
    AreRectsSeparated x₂ R₂ w₂ h₂ x₁ R₁ w₁ h₁ (-a) (-b) δ z :=
  ⟨h.1.neg, fun k ↦ by rw [inner_neg_left]; linarith [h.2.2 k],
    fun k ↦ by rw [inner_neg_left]; linarith [h.2.1 k]⟩

/-- Minimal Euclidean distance theorem under `z = 0`: when two sets are separated with collision
variable `z = 0` and clearance parameter `δ`, every `p₁ ∈ S₁` and `p₂ ∈ S₂` satisfies
`2 * δ ≤ ‖p₁ - p₂‖`. -/
theorem two_mul_delta_le_norm_sub_of_separated_zero
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {a : EuclideanSpace ℝ (Fin 2)} {b δ : ℝ}
    (hsep : IsSeparatedByHyperplane S₁ S₂ a b δ 0) :
    ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, 2 * δ ≤ ‖p₁ - p₂‖ := by
  intro p₁ hp₁ p₂ hp₂
  have hnorm : ‖a‖ = 1 := isUnitNormal_iff_norm_eq_one.mp hsep.1
  have hdiff : 2 * δ ≤ ⟪a, p₂ - p₁⟫_ℝ := by
    rw [inner_sub_right]; linarith [hsep.2.1 p₁ hp₁, hsep.2.2 p₂ hp₂]
  calc
    2 * δ ≤ ⟪a, p₂ - p₁⟫_ℝ := hdiff
    _ ≤ ‖a‖ * ‖p₂ - p₁‖ := real_inner_le_norm a (p₂ - p₁)
    _ = ‖p₁ - p₂‖ := by rw [hnorm, one_mul, norm_sub_rev]

/-- When `z = 0` and `0 < δ`, `IsSeparatedByHyperplane S₁ S₂ a b δ 0` guarantees `Disjoint S₁ S₂`.
-/
theorem disjoint_of_separated_zero_of_pos
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {a : EuclideanSpace ℝ (Fin 2)} {b δ : ℝ}
    (hsep : IsSeparatedByHyperplane S₁ S₂ a b δ 0) (hδ : 0 < δ) :
    Disjoint S₁ S₂ := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hdist := two_mul_delta_le_norm_sub_of_separated_zero hsep p hp₁ p hp₂
  simp only [sub_self, norm_zero] at hdist; linarith

/-- Minimal Euclidean distance `2 * δ ≤ ‖p₁ - p₂‖` between full rectangular shapes from vertex
separation `AreRectsSeparated` at `z = 0`. -/
theorem two_mul_delta_le_norm_sub_of_areRectsSeparated_zero
    {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ} {w₁ h₁ : ℝ}
    {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hh₁ : 0 ≤ h₁) (hw₂ : 0 ≤ w₂) (hh₂ : 0 ≤ h₂)
    {a : EuclideanSpace ℝ (Fin 2)} {b δ : ℝ}
    (hsep : AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ 0) :
    ∀ p₁ ∈ itemShape x₁ R₁ w₁ h₁, ∀ p₂ ∈ itemShape x₂ R₂ w₂ h₂, 2 * δ ≤ ‖p₁ - p₂‖ :=
  two_mul_delta_le_norm_sub_of_separated_zero
    ((isSeparatedByHyperplane_itemShape_iff_areRectsSeparated hw₁ hh₁ hw₂ hh₂ a b δ 0).mpr hsep)

/-- Exact Hahn–Banach separating hyperplane theorem for non-overlapping interiors (`z = 1`,
boundary contact allowed): for convex planar sets `S₁` and `S₂` with nonempty interiors,
`interior S₁` and `interior S₂` are disjoint if and only if there exist `a` and `b` satisfying
`IsSeparatedByHyperplane S₁ S₂ a b δ 1`. -/
theorem disjoint_interior_iff_exists_separated_one
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv₁ : Convex ℝ S₁) (hconv₂ : Convex ℝ S₂)
    (hint₁ : (interior S₁).Nonempty) (hint₂ : (interior S₂).Nonempty) (δ : ℝ) :
    Disjoint (interior S₁) (interior S₂) ↔ ∃ a b, IsSeparatedByHyperplane S₁ S₂ a b δ 1 := by
  constructor
  · intro hdisj
    obtain ⟨f, u, hf₁, hf₂⟩ :=
      geometric_hahn_banach_open hconv₁.interior isOpen_interior hconv₂.interior hdisj
    have hf_ne : f ≠ 0 := by
      obtain ⟨p₁, hp₁⟩ := hint₁
      obtain ⟨p₂, hp₂⟩ := hint₂
      intro hf0
      linarith [show (0 : ℝ) < u by simpa [hf0] using hf₁ p₁ hp₁,
        show u ≤ (0 : ℝ) by simpa [hf0] using hf₂ p₂ hp₂]
    have hS₁ : ∀ p₁ ∈ S₁, f p₁ ≤ u := fun p₁ hp₁ ↦
      closure_minimal (s := interior S₁) (t := {x | f x ≤ u}) (fun x hx ↦ (hf₁ x hx).le)
        (isClosed_Iic.preimage f.continuous)
        (by simpa [hconv₁.closure_interior_eq_closure_of_nonempty_interior hint₁] using
          subset_closure hp₁)
    have hS₂ : ∀ p₂ ∈ S₂, u ≤ f p₂ := fun p₂ hp₂ ↦
      closure_minimal (s := interior S₂) (t := {x | u ≤ f x}) (fun x hx ↦ hf₂ x hx)
        (isClosed_Ici.preimage f.continuous)
        (by simpa [hconv₂.closure_interior_eq_closure_of_nonempty_interior hint₂] using
          subset_closure hp₂)
    let v : EuclideanSpace ℝ (Fin 2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
    have hv_ne : v ≠ 0 := fun hv0 ↦
      hf_ne ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.map_eq_zero_iff.mp hv0)
    have hv_pos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv_ne)
    refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹ * u, isUnitNormal_norm_inv_smul hv_ne, ?_, ?_⟩
    · intro p₁ hp₁
      rw [inner_smul_left, RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply]
      linarith [mul_le_mul_of_nonneg_left (hS₁ p₁ hp₁) hv_pos.le]
    · intro p₂ hp₂
      rw [inner_smul_left, RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply]
      linarith [mul_le_mul_of_nonneg_left (hS₂ p₂ hp₂) hv_pos.le]
  · rintro ⟨a, b, ha, h₁, h₂⟩
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp₁
    have hnorm : ‖a‖ = 1 := isUnitNormal_iff_norm_eq_one.mp ha
    let q : EuclideanSpace ℝ (Fin 2) := p + (ε / 2) • a
    have hq_mem : q ∈ S₁ := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnorm,
        mul_one, abs_of_pos (by linarith)]
      linarith
    have hqp : ⟪a, q⟫_ℝ = ⟪a, p⟫_ℝ + ε / 2 := by
      rw [show q = p + (ε / 2) • a from rfl, inner_add_right, inner_smul_right,
        isUnitNormal_iff.mp ha, mul_one]
    linarith [h₁ q hq_mem, h₂ p (interior_subset hp₂)]

/-- Specialization of `disjoint_interior_iff_exists_separated_one` to positive-area rectangular
items with proper rotations. -/
theorem disjoint_interior_itemShape_iff_exists_areRectsSeparated_one
    {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ} {w₁ h₁ : ℝ}
    {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    (hw₁ : 0 < w₁) (hh₁ : 0 < h₁) (hw₂ : 0 < w₂) (hh₂ : 0 < h₂)
    (hR₁ : IsProperRotation R₁) (hR₂ : IsProperRotation R₂) (δ : ℝ) :
    Disjoint (interior (itemShape x₁ R₁ w₁ h₁)) (interior (itemShape x₂ R₂ w₂ h₂)) ↔
      ∃ a b, AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ 1 := by
  rw [disjoint_interior_iff_exists_separated_one (convex_itemShape x₁ R₁ w₁ h₁)
    (convex_itemShape x₂ R₂ w₂ h₂) (interior_itemShape_nonempty x₁ hw₁ hh₁ hR₁)
    (interior_itemShape_nonempty x₂ hw₂ hh₂ hR₂) δ]
  simp_rw [isSeparatedByHyperplane_itemShape_iff_areRectsSeparated hw₁.le hh₁.le hw₂.le hh₂.le]

/-- Exact Hahn–Banach strong separation theorem (`z = 0`, positive clearance `δ > 0`): for
nonempty compact convex sets `S₁` and `S₂` in `EuclideanSpace ℝ (Fin 2)`, `S₁` and `S₂` are
disjoint if and only if there exist `a`, `b`, and `δ > 0` satisfying
`IsSeparatedByHyperplane S₁ S₂ a b δ 0`. -/
theorem disjoint_iff_exists_pos_delta_separated_zero
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv₁ : Convex ℝ S₁) (hcomp₁ : IsCompact S₁) (hne₁ : S₁.Nonempty)
    (hconv₂ : Convex ℝ S₂) (hcomp₂ : IsCompact S₂) (hne₂ : S₂.Nonempty) :
    Disjoint S₁ S₂ ↔ ∃ a b, ∃ δ > 0, IsSeparatedByHyperplane S₁ S₂ a b δ 0 := by
  constructor
  · intro hdisj
    obtain ⟨f, u, v, hf₁, huv, hf₂⟩ :=
      geometric_hahn_banach_compact_closed hconv₁ hcomp₁ hconv₂ hcomp₂.isClosed hdisj
    have hf_ne : f ≠ 0 := by
      obtain ⟨p₁, hp₁⟩ := hne₁
      obtain ⟨p₂, hp₂⟩ := hne₂
      intro hf0
      linarith [show (0 : ℝ) < u by simpa [hf0] using hf₁ p₁ hp₁,
        show v < (0 : ℝ) by simpa [hf0] using hf₂ p₂ hp₂]
    let w : EuclideanSpace ℝ (Fin 2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
    have hw_ne : w ≠ 0 := fun hw0 ↦
      hf_ne ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.map_eq_zero_iff.mp hw0)
    have hw_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne)
    refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹ * ((u + v) / 2), ‖w‖⁻¹ * ((v - u) / 2),
      mul_pos hw_pos (by linarith), isUnitNormal_norm_inv_smul hw_ne, ?_, ?_⟩
    · intro p₁ hp₁
      rw [inner_smul_left, RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply]
      linarith [mul_le_mul_of_nonneg_left (hf₁ p₁ hp₁).le hw_pos.le]
    · intro p₂ hp₂
      rw [inner_smul_left, RCLike.conj_to_real, InnerProductSpace.toDual_symm_apply]
      linarith [mul_le_mul_of_nonneg_left (hf₂ p₂ hp₂).le hw_pos.le]
  · rintro ⟨a, b, δ, hδ, hsep⟩
    exact disjoint_of_separated_zero_of_pos hsep hδ

/-- Specialization of `disjoint_iff_exists_pos_delta_separated_zero` to rectangular item shapes. -/
theorem disjoint_itemShape_iff_exists_pos_delta_areRectsSeparated_zero
    {x₁ : EuclideanSpace ℝ (Fin 2)} {R₁ : Matrix (Fin 2) (Fin 2) ℝ} {w₁ h₁ : ℝ}
    {x₂ : EuclideanSpace ℝ (Fin 2)} {R₂ : Matrix (Fin 2) (Fin 2) ℝ} {w₂ h₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hh₁ : 0 ≤ h₁) (hw₂ : 0 ≤ w₂) (hh₂ : 0 ≤ h₂) :
    Disjoint (itemShape x₁ R₁ w₁ h₁) (itemShape x₂ R₂ w₂ h₂) ↔
      ∃ a b, ∃ δ > 0, AreRectsSeparated x₁ R₁ w₁ h₁ x₂ R₂ w₂ h₂ a b δ 0 := by
  rw [disjoint_iff_exists_pos_delta_separated_zero
    (convex_itemShape x₁ R₁ w₁ h₁) (isCompact_itemShape x₁ R₁ w₁ h₁)
    (itemShape_nonempty x₁ R₁ hw₁ hh₁)
    (convex_itemShape x₂ R₂ w₂ h₂) (isCompact_itemShape x₂ R₂ w₂ h₂)
    (itemShape_nonempty x₂ R₂ hw₂ hh₂)]
  simp_rw [isSeparatedByHyperplane_itemShape_iff_areRectsSeparated hw₁ hh₁ hw₂ hh₂]

/-- Horizontal separation helper for two upright (`R = 1`) rectangular items along `planarVec 1 0`.
-/
theorem areRectsSeparated_one_horizontal {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {w₁ h₁ w₂ h₂ δ z : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hx : x₁ 0 + w₁ / 2 + (1 - z) * δ ≤ x₂ 0 - w₂ / 2 - (1 - z) * δ) :
    AreRectsSeparated x₁ 1 w₁ h₁ x₂ 1 w₂ h₂ (planarVec 1 0)
      ((x₁ 0 + w₁ / 2 + (x₂ 0 - w₂ / 2)) / 2) δ z := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [forall_fin_four]
    simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
      itemVertex_one_rot, inner_planar_eq, planarVec_apply_zero, planarVec_apply_one,
      PiLp.add_apply, one_mul, zero_mul, add_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [forall_fin_four]
    simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
      itemVertex_one_rot, inner_planar_eq, planarVec_apply_zero, planarVec_apply_one,
      PiLp.add_apply, one_mul, zero_mul, add_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Section 5: Non-Degenerate Shelf Benchmark Witnesses and Hypothesis Sharpness -/

/-- Exact rational `3-4-5` proper rotation matrix `[[4/5, -3/5], [3/5, 4/5]]`. -/
noncomputable def pythagoreanRotMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(4 / 5 : ℝ), -(3 / 5 : ℝ)], ![(3 / 5 : ℝ), (4 / 5 : ℝ)]]

/-- Definitional unfolding of `pythagoreanRotMat`. -/
theorem pythagoreanRotMat_def :
    pythagoreanRotMat =
      Matrix.of ![![(4 / 5 : ℝ), -(3 / 5 : ℝ)], ![(3 / 5 : ℝ), (4 / 5 : ℝ)]] := rfl

@[simp, grind =] theorem pythagoreanRotMat_zero_zero : pythagoreanRotMat 0 0 = 4 / 5 := rfl
@[simp, grind =] theorem pythagoreanRotMat_zero_one : pythagoreanRotMat 0 1 = -(3 / 5) := rfl
@[simp, grind =] theorem pythagoreanRotMat_one_zero : pythagoreanRotMat 1 0 = 3 / 5 := rfl
@[simp, grind =] theorem pythagoreanRotMat_one_one : pythagoreanRotMat 1 1 = 4 / 5 := rfl

/-- `pythagoreanRotMat` is a genuine non-identity right-side-up proper rotation. -/
theorem isProperRotation_pythagoreanRotMat :
    IsProperRotation pythagoreanRotMat ∧ IsRightSideUp pythagoreanRotMat ∧
      pythagoreanRotMat ≠ 1 := by
  refine ⟨isProperRotation_iff_entries.mpr ⟨rfl, by norm_num, by norm_num⟩,
    by norm_num [IsRightSideUp], ?_⟩
  intro h
  have h10 : pythagoreanRotMat 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :=
    congr_fun (congr_fun h 1) 0
  norm_num at h10

/-- Benchmark witness (a): two genuinely rotated (`R₁ ≠ 1`, `R₂ ≠ 1`, `R₁ ≠ R₂`), right-side-up
positive-area rectangular books stowed inside `bookShelf 10 10` and strictly separated at `z = 0`
with positive clearance `δ = 3 / 2`, guaranteeing pairwise Euclidean distance at least `3`. -/
theorem rotated_books_strictly_separated_in_shelf :
    let x₁ := planarVec 2 3
    let R₁ := pythagoreanRotMat
    let x₂ := planarVec 7 3
    let R₂ := pythagoreanRotMatᵀ
    IsProperRotation R₁ ∧ IsRightSideUp R₁ ∧ R₁ ≠ 1 ∧
      IsProperRotation R₂ ∧ IsRightSideUp R₂ ∧ R₂ ≠ 1 ∧ R₁ ≠ R₂ ∧
      itemShape x₁ R₁ 1 2 ⊆ bookShelf 10 10 ∧
      itemShape x₂ R₂ 1 2 ⊆ bookShelf 10 10 ∧
      IsSeparatedByHyperplane (itemShape x₁ R₁ 1 2) (itemShape x₂ R₂ 1 2)
        (planarVec 1 0) (9 / 2) (3 / 2) 0 ∧
      Disjoint (itemShape x₁ R₁ 1 2) (itemShape x₂ R₂ 1 2) ∧
      ∀ p₁ ∈ itemShape x₁ R₁ 1 2, ∀ p₂ ∈ itemShape x₂ R₂ 1 2, 3 ≤ ‖p₁ - p₂‖ := by
  obtain ⟨hR₁, hup₁, hne₁⟩ := isProperRotation_pythagoreanRotMat
  have hR₂ : IsProperRotation pythagoreanRotMatᵀ := hR₁.transpose
  have hup₂ : IsRightSideUp pythagoreanRotMatᵀ := by norm_num [IsRightSideUp]
  have hne₂ : pythagoreanRotMatᵀ ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01
  have hne₁₂ : pythagoreanRotMat ≠ pythagoreanRotMatᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; norm_num at h01
  have hsub₁ : itemShape (planarVec 2 3) pythagoreanRotMat 1 2 ⊆ bookShelf 10 10 := by
    rw [itemShape_subset_bookShelf_iff (by norm_num) (by norm_num), verticesInShelf_iff,
      forall_fin_four]
    simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
      mem_bookShelf_iff, Set.mem_Icc, itemVertex_coord_zero, itemVertex_coord_one,
      planarVec_apply_zero, planarVec_apply_one, pythagoreanRotMat_zero_zero,
      pythagoreanRotMat_zero_one, pythagoreanRotMat_one_zero, pythagoreanRotMat_one_one]
    norm_num
  have hsub₂ : itemShape (planarVec 7 3) pythagoreanRotMatᵀ 1 2 ⊆ bookShelf 10 10 := by
    rw [itemShape_subset_bookShelf_iff (by norm_num) (by norm_num), verticesInShelf_iff,
      forall_fin_four]
    simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
      mem_bookShelf_iff, Set.mem_Icc, itemVertex_coord_zero, itemVertex_coord_one,
      planarVec_apply_zero, planarVec_apply_one, Matrix.transpose_apply,
      pythagoreanRotMat_zero_zero, pythagoreanRotMat_zero_one, pythagoreanRotMat_one_zero,
      pythagoreanRotMat_one_one]
    norm_num
  have hare : AreRectsSeparated (planarVec 2 3) pythagoreanRotMat 1 2
      (planarVec 7 3) pythagoreanRotMatᵀ 1 2 (planarVec 1 0) (9 / 2) (3 / 2) 0 := by
    refine ⟨by simp, ?_, ?_⟩
    · rw [forall_fin_four]
      simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
        inner_planar_eq, itemVertex_coord_zero, itemVertex_coord_one, planarVec_apply_zero,
        planarVec_apply_one, pythagoreanRotMat_zero_zero, pythagoreanRotMat_zero_one]
      norm_num
    · rw [forall_fin_four]
      simp only [rectVertex_def, rectOffset_zero, rectOffset_one, rectOffset_two, rectOffset_three,
        inner_planar_eq, itemVertex_coord_zero, itemVertex_coord_one, planarVec_apply_zero,
        planarVec_apply_one, Matrix.transpose_apply, pythagoreanRotMat_zero_zero,
        pythagoreanRotMat_one_zero]
      norm_num
  have hsep : IsSeparatedByHyperplane (itemShape (planarVec 2 3) pythagoreanRotMat 1 2)
      (itemShape (planarVec 7 3) pythagoreanRotMatᵀ 1 2) (planarVec 1 0) (9 / 2) (3 / 2) 0 :=
    (isSeparatedByHyperplane_itemShape_iff_areRectsSeparated
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _).mpr hare
  refine ⟨hR₁, hup₁, hne₁, hR₂, hup₂, hne₂, hne₁₂, hsub₁, hsub₂, hsep,
    disjoint_of_separated_zero_of_pos hsep (by norm_num), fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  linarith [two_mul_delta_le_norm_sub_of_separated_zero hsep p₁ hp₁ p₂ hp₂]

/-- Benchmark witness (b): two adjacent upright books inside `bookShelf 10 10` in boundary contact
at `z = 1` — their shapes share a boundary point (`(S₁ ∩ S₂).Nonempty`) while their interiors
remain disjoint and separated by `x = 2`. -/
theorem adjacent_books_boundary_contact_in_shelf :
    let S₁ := itemShape (planarVec 1 2) 1 2 4
    let S₂ := itemShape (planarVec 3 2) 1 2 4
    S₁ ⊆ bookShelf 10 10 ∧
      S₂ ⊆ bookShelf 10 10 ∧
      (S₁ ∩ S₂).Nonempty ∧
      IsSeparatedByHyperplane S₁ S₂ (planarVec 1 0) 2 1 1 ∧
      Disjoint (interior S₁) (interior S₂) := by
  have hsub₁ : itemShape (planarVec 1 2) 1 2 4 ⊆ bookShelf 10 10 := by
    rw [itemShape_subset_bookShelf_iff (by norm_num) (by norm_num),
      verticesInShelf_one_iff (by norm_num) (by norm_num)]
    norm_num
  have hsub₂ : itemShape (planarVec 3 2) 1 2 4 ⊆ bookShelf 10 10 := by
    rw [itemShape_subset_bookShelf_iff (by norm_num) (by norm_num),
      verticesInShelf_one_iff (by norm_num) (by norm_num)]
    norm_num
  have htouch :
      (itemShape (planarVec 1 2) 1 2 4 ∩ itemShape (planarVec 3 2) 1 2 4).Nonempty := by
    refine ⟨planarVec 2 2, ?_, ?_⟩ <;> rw [itemShape_one_eq_Icc] <;> norm_num
  have hare : AreRectsSeparated (planarVec 1 2) 1 2 4 (planarVec 3 2) 1 2 4
      (planarVec 1 0) 2 1 1 := by
    convert areRectsSeparated_one_horizontal
      (x₁ := planarVec 1 2) (x₂ := planarVec 3 2)
      (w₁ := 2) (h₁ := 4) (w₂ := 2) (h₂ := 4) (δ := 1) (z := 1)
      (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  have hsep : IsSeparatedByHyperplane (itemShape (planarVec 1 2) 1 2 4)
      (itemShape (planarVec 3 2) 1 2 4) (planarVec 1 0) 2 1 1 :=
    (isSeparatedByHyperplane_itemShape_iff_areRectsSeparated
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _).mpr hare
  have hdisj : Disjoint (interior (itemShape (planarVec 1 2) 1 2 4))
      (interior (itemShape (planarVec 3 2) 1 2 4)) :=
    (disjoint_interior_itemShape_iff_exists_areRectsSeparated_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isProperRotation_one isProperRotation_one 1).mpr ⟨planarVec 1 0, 2, hare⟩
  exact ⟨hsub₁, hsub₂, htouch, hsep, hdisj⟩

/-- Sharpness of `IsUnitNormal` (c): without the unit-normal constraint `IsUnitNormal a`, the
degenerate vector `a = 0` with `b = 0` trivially satisfies both half-space inequalities at `z = 1`
even for two identical overlapping positive-area books, whereas enforcing `IsUnitNormal a` rules
out every candidate separating hyperplane. -/
theorem unit_normal_constraint_sharp_on_overlapping_books (δ : ℝ) :
    let S := itemShape (planarVec 2 2) 1 2 4
    (∀ p₁ ∈ S, ⟪(0 : EuclideanSpace ℝ (Fin 2)), p₁⟫_ℝ ≤ 0 - (1 - 1) * δ) ∧
      (∀ p₂ ∈ S, 0 + (1 - 1) * δ ≤ ⟪(0 : EuclideanSpace ℝ (Fin 2)), p₂⟫_ℝ) ∧
      ¬ Disjoint (interior S) (interior S) ∧
      ¬ ∃ a b, IsSeparatedByHyperplane S S a b δ 1 := by
  intro S
  have hint : (interior S).Nonempty :=
    interior_itemShape_nonempty (planarVec 2 2) (by norm_num) (by norm_num) isProperRotation_one
  have hnot_disj : ¬ Disjoint (interior S) (interior S) := by
    rw [disjoint_self, Set.bot_eq_empty]
    exact hint.ne_empty
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, hnot_disj, ?_⟩
  rw [← disjoint_interior_iff_exists_separated_one
    (convex_itemShape (planarVec 2 2) 1 2 4) (convex_itemShape (planarVec 2 2) 1 2 4)
    hint hint δ]
  exact hnot_disj

end Papers.arxiv_2312_13472
