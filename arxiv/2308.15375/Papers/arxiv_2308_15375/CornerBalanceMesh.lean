module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Polygonal Corner-Cell Meshes and Unnormalized Simple Corner Balance (SCB) Discretization

This module formalizes in Lean with standard Lean axioms the backward-Euler semi-discrete BTE,
polygonal and 2D Cartesian rectangular simple corner balance (SCB) meshes, and the unnormalized SCB
scheme (corner balance, operator form, and intra-cell conservation) from Joseph M. Coale and
Dmitriy Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on
Moment Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
(`arXiv:2308.15375v1`, Section 5).

## Main declarations

- **Semi-discrete BTE**: `Papers.arxiv_2308_15375.projDir2D`,
  `Papers.arxiv_2308_15375.SatisfiesSemiDiscreteBTE`,
  `Papers.arxiv_2308_15375.SatisfiesSemiDiscreteBTE.eq_with_inner_gradient`,
  `Papers.arxiv_2308_15375.satisfiesSemiDiscreteBTE_const_relaxation`.
- **Polygonal & 2D rectangular SCB meshes**:
  `Papers.arxiv_2308_15375.CornerCellMesh`,
  `Papers.arxiv_2308_15375.CornerCellMesh.IsWellFormed`,
  `Papers.arxiv_2308_15375.CornerCellMesh.HasConformingInterfaces`,
  `Papers.arxiv_2308_15375.CornerCellMesh.HasConformingInterfaces.neighborMinus_eq_some_iff`,
  `Papers.arxiv_2308_15375.CornerCellMesh.HasConformingInterfaces.inner_edgeVecMinus_eq_neg`,
  `Papers.arxiv_2308_15375.CornerCellMesh.HasConformingInterfaces.lenMinus_eq_lenPlus`,
  `Papers.arxiv_2308_15375.rectCornerCellMesh`,
  `Papers.arxiv_2308_15375.isWellFormed_rectCornerCellMesh`,
  `Papers.arxiv_2308_15375.hasConformingInterfaces_rectCornerCellMesh`,
  `Papers.arxiv_2308_15375.rectCornerCellMesh_neighborPlus_zero_eq_some_iff`.
- **Unnormalized SCB scheme & conservation (Eq. (44)–Eq. (50))**:
  `Papers.arxiv_2308_15375.scbInternalHalfPlus`, `Papers.arxiv_2308_15375.scbInternalHalfMinus`,
  `Papers.arxiv_2308_15375.scbUpstreamPlus`, `Papers.arxiv_2308_15375.scbUpstreamMinus`,
  `Papers.arxiv_2308_15375.SatisfiesSCBCornerEq`, `Papers.arxiv_2308_15375.SatisfiesSCBScheme`,
  `Papers.arxiv_2308_15375.scbTimeMatrix`, `Papers.arxiv_2308_15375.transportRowWith`,
  `Papers.arxiv_2308_15375.transportRowWith_eq_sum`,
  `Papers.arxiv_2308_15375.scbTransportMatrix`,
  `Papers.arxiv_2308_15375.scbSourceVec`, `Papers.arxiv_2308_15375.SatisfiesSCBOp`,
  `Papers.arxiv_2308_15375.satisfiesSCBScheme_iff_satisfiesSCBOp`,
  `Papers.arxiv_2308_15375.sum_scbInternalHalf_streaming_eq_zero`,
  `Papers.arxiv_2308_15375.sum_corner_scb_eq_cell_balance`.

## Source correspondence

Corresponds to `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`,
Section 5: Eq. (43), and Eq. (50)).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

/-! ### 1. Semi-Discrete Backward-Euler Discrete-Ordinates BTE -/

section SemiDiscreteBTE

/-- Orthogonal projection of a 3D direction vector `Ω ∈ ℝ³` onto the 2D plane `ℝ²`. -/
@[expose] noncomputable def projDir2D (Ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ Ω.ofLp ⟨j.1, by omega⟩

@[simp, grind =]
theorem projDir2D_apply (Ω : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) :
    (projDir2D Ω) j = Ω ⟨j.1, by omega⟩ := by rfl

/-- Projecting onto `ℝ²` does not increase Euclidean norm. -/
theorem norm_projDir2D_le (Ω : EuclideanSpace ℝ (Fin 3)) : ‖projDir2D Ω‖ ≤ ‖Ω‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [projDir2D_apply, Real.norm_eq_abs, sq_abs]
  have h0 : (Ω ⟨(0 : Fin 2).1, by omega⟩) ^ 2 = (Ω 0) ^ 2 := rfl
  have h1 : (Ω ⟨(1 : Fin 2).1, by omega⟩) ^ 2 = (Ω 1) ^ 2 := rfl
  have h2 : 0 ≤ (Ω 2) ^ 2 := sq_nonneg (Ω 2); linarith

/-- Semi-continuous backward-Euler discrete-ordinates multigroup BTE (Eq. (43)). -/
def SatisfiesSemiDiscreteBTE {G M : ℕ} (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → EuclideanSpace ℝ (Fin 2) → ℝ)
    (I_prev I_curr : Fin G → Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  0 < c ∧ 0 < dt ∧
    ∀ (g : Fin G) (m : Fin M), ∀ r ∈ Γ,
      DifferentiableAt ℝ (I_curr g m) r ∧
        (1 / (c * dt)) * (I_curr g m r - I_prev g m r) +
          fderiv ℝ (I_curr g m) r (Ω₂ m) + κ g r * I_curr g m r = κ g r * B g r

@[simp, grind =]
theorem satisfiesSemiDiscreteBTE_iff {G M : ℕ} {c dt : ℝ}
    {Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)} {κ B : Fin G → EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_prev I_curr : Fin G → Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} :
    SatisfiesSemiDiscreteBTE c dt Ω₂ κ B I_prev I_curr Γ ↔
      0 < c ∧ 0 < dt ∧ ∀ (g : Fin G) (m : Fin M), ∀ r ∈ Γ,
        DifferentiableAt ℝ (I_curr g m) r ∧
          (1 / (c * dt)) * (I_curr g m r - I_prev g m r) +
            fderiv ℝ (I_curr g m) r (Ω₂ m) + κ g r * I_curr g m r = κ g r * B g r := Iff.rfl

/-- Under `SatisfiesSemiDiscreteBTE`, `fderiv ℝ (I_curr g m) r (Ω₂ m)` equals
`⟪Ω₂ m, gradient (I_curr g m) r⟫_ℝ`. -/
theorem SatisfiesSemiDiscreteBTE.eq_with_inner_gradient {G M : ℕ} {c dt : ℝ}
    {Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)} {κ B : Fin G → EuclideanSpace ℝ (Fin 2) → ℝ}
    {I_prev I_curr : Fin G → Fin M → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : SatisfiesSemiDiscreteBTE c dt Ω₂ κ B I_prev I_curr Γ)
    (g : Fin G) (m : Fin M) {r : EuclideanSpace ℝ (Fin 2)} (hr : r ∈ Γ) :
    (1 / (c * dt)) * (I_curr g m r - I_prev g m r) +
      ⟪Ω₂ m, gradient (I_curr g m) r⟫_ℝ + κ g r * I_curr g m r = κ g r * B g r := by
  obtain ⟨_, _, hpt⟩ := h; obtain ⟨_, heq⟩ := hpt g m r hr
  have hgrad : ⟪Ω₂ m, gradient (I_curr g m) r⟫_ℝ = fderiv ℝ (I_curr g m) r (Ω₂ m) := by
    rw [real_inner_comm]
    simpa only [InnerProductSpace.toDual_apply_apply] using
      congrArg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ φ (Ω₂ m))
        (toDual_gradient (f := I_curr g m) (x := r))
  linarith

/-- Spatially uniform relaxation solution `(I_prev + c * dt * κ * B) / (1 + c * dt * κ)` to the
semi-discrete backward-Euler BTE. -/
theorem satisfiesSemiDiscreteBTE_const_relaxation {G M : ℕ} {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → ℝ) (hκ : ∀ g, 0 ≤ κ g) (B : Fin G → ℝ)
    (I_prev : Fin G → Fin M → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    let I_curr : Fin G → Fin M → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun g m _ ↦ (I_prev g m + c * dt * κ g * B g) / (1 + c * dt * κ g)
    SatisfiesSemiDiscreteBTE c dt Ω₂ (fun g _ ↦ κ g) (fun g _ ↦ B g)
      (fun g m _ ↦ I_prev g m) I_curr Γ := by
  refine ⟨hc, hdt, fun g m r _ ↦ ⟨differentiableAt_const _, ?_⟩⟩
  have hden : 0 < 1 + c * dt * κ g := by
    have hmul : 0 ≤ c * dt * κ g := mul_nonneg (mul_pos hc hdt).le (hκ g); linarith
  have hden_ne : 1 + c * dt * κ g ≠ 0 := hden.ne'
  have hcdt_ne : c * dt ≠ 0 := (mul_pos hc hdt).ne'
  have hfderiv : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      (I_prev g m + c * dt * κ g * B g) / (1 + c * dt * κ g)) r (Ω₂ m) = 0 := by
    change fderiv ℝ (Function.const _ ((I_prev g m + c * dt * κ g * B g) / (1 + c * dt * κ g)))
      r (Ω₂ m) = 0
    rw [fderiv_const]; simp
  dsimp only; rw [hfderiv]; field_simp [hden_ne, hcdt_ne]; ring

end SemiDiscreteBTE

/-! ### 2. Polygonal and 2D Rectangular Simple Corner Balance (SCB) Meshes -/

section Mesh

/-- Two-dimensional polygonal spatial mesh decomposed into `X` cells and `C` corners per cell
(Fig. 1), with outer edges `α ±` and intra-cell half-edges `α ± 1/2`. -/
@[ext]
structure CornerCellMesh (X C : ℕ) where
  /-- Area `S_{i, α}` of corner `α` in cell `i`. -/
  area : Fin X → Fin C → ℝ
  /-- Length `ℓ_{i, α+}` of the outer `+` edge of corner `α` in cell `i`. -/
  lenPlus : Fin X → Fin C → ℝ
  /-- Length `ℓ_{i, α-}` of the outer `-` edge of corner `α` in cell `i`. -/
  lenMinus : Fin X → Fin C → ℝ
  /-- Length `ℓ_{i, α+1/2}` of the internal `+1/2` half-edge of corner `α` in cell `i`. -/
  lenHalfPlus : Fin X → Fin C → ℝ
  /-- Length `ℓ_{i, α-1/2}` of the internal `-1/2` half-edge of corner `α` in cell `i`. -/
  lenHalfMinus : Fin X → Fin C → ℝ
  /-- Outward unit normal `n_{i, α+}` on the outer `+` edge of corner `α` in cell `i`. -/
  normalPlus : Fin X → Fin C → EuclideanSpace ℝ (Fin 2)
  /-- Outward unit normal `n_{i, α-}` on the outer `-` edge of corner `α` in cell `i`. -/
  normalMinus : Fin X → Fin C → EuclideanSpace ℝ (Fin 2)
  /-- Outward unit normal `n_{i, α+1/2}` on the internal `+1/2` half-edge of corner `α`. -/
  normalHalfPlus : Fin X → Fin C → EuclideanSpace ℝ (Fin 2)
  /-- Outward unit normal `n_{i, α-1/2}` on the internal `-1/2` half-edge of corner `α`. -/
  normalHalfMinus : Fin X → Fin C → EuclideanSpace ℝ (Fin 2)
  /-- Counterclockwise intra-cell corner permutation `α ↦ α + 1`. -/
  nextCorner : Fin C ≃ Fin C
  /-- Clockwise intra-cell corner permutation `α ↦ α - 1`. -/
  prevCorner : Fin C ≃ Fin C
  /-- Adjacent `(cell, corner)` across the outer `+` edge (`none` on domain boundary). -/
  neighborPlus : Fin X → Fin C → Option (Fin X × Fin C)
  /-- Adjacent `(cell, corner)` across the outer `-` edge (`none` on domain boundary). -/
  neighborMinus : Fin X → Fin C → Option (Fin X × Fin C)

namespace CornerCellMesh

variable {X C : ℕ} (mesh : CornerCellMesh X C)

/-- Directed outer `+` edge vector `\boldsymbol{\ell}_{i,\alpha+}`. -/
@[expose] noncomputable def edgeVecPlus (i : Fin X) (α : Fin C) : EuclideanSpace ℝ (Fin 2) :=
  mesh.lenPlus i α • mesh.normalPlus i α

/-- Directed outer `-` edge vector `\boldsymbol{\ell}_{i,\alpha-}`. -/
@[expose] noncomputable def edgeVecMinus (i : Fin X) (α : Fin C) : EuclideanSpace ℝ (Fin 2) :=
  mesh.lenMinus i α • mesh.normalMinus i α

/-- Directed internal `+1/2` half-edge vector `\boldsymbol{\ell}_{i,\alpha+1/2}`. -/
@[expose] noncomputable def edgeVecHalfPlus (i : Fin X) (α : Fin C) : EuclideanSpace ℝ (Fin 2) :=
  mesh.lenHalfPlus i α • mesh.normalHalfPlus i α

/-- Directed internal `-1/2` half-edge vector `\boldsymbol{\ell}_{i,\alpha-1/2}`. -/
@[expose] noncomputable def edgeVecHalfMinus (i : Fin X) (α : Fin C) : EuclideanSpace ℝ (Fin 2) :=
  mesh.lenHalfMinus i α • mesh.normalHalfMinus i α

theorem edgeVecPlus_def (i : Fin X) (α : Fin C) :
    mesh.edgeVecPlus i α = mesh.lenPlus i α • mesh.normalPlus i α := by rfl

theorem edgeVecMinus_def (i : Fin X) (α : Fin C) :
    mesh.edgeVecMinus i α = mesh.lenMinus i α • mesh.normalMinus i α := by rfl

/-- Total area `S_{i,c} = \sum_\alpha S_{i,\alpha}` of cell `i`. -/
def cellArea (i : Fin X) : ℝ := ∑ α : Fin C, mesh.area i α

theorem cellArea_def (i : Fin X) : mesh.cellArea i = ∑ α : Fin C, mesh.area i α := by rfl

/-- Geometric well-formedness for a polygonal `CornerCellMesh`: positive areas/lengths, unit
normals, inverse intra-cell corner cycling, antisymmetric shared intra-cell half-edges, and closed
corner boundaries (`\sum \boldsymbol{\ell} = 0`). -/
structure IsWellFormed : Prop where
  area_pos : ∀ i α, 0 < mesh.area i α
  lenPlus_pos : ∀ i α, 0 < mesh.lenPlus i α
  lenMinus_pos : ∀ i α, 0 < mesh.lenMinus i α
  lenHalfPlus_pos : ∀ i α, 0 < mesh.lenHalfPlus i α
  lenHalfMinus_pos : ∀ i α, 0 < mesh.lenHalfMinus i α
  norm_normalPlus : ∀ i α, ‖mesh.normalPlus i α‖ = 1
  norm_normalMinus : ∀ i α, ‖mesh.normalMinus i α‖ = 1
  norm_normalHalfPlus : ∀ i α, ‖mesh.normalHalfPlus i α‖ = 1
  norm_normalHalfMinus : ∀ i α, ‖mesh.normalHalfMinus i α‖ = 1
  prevCorner_eq_symm : mesh.prevCorner = mesh.nextCorner.symm
  edgeVecHalfMinus_nextCorner :
    ∀ i α, mesh.edgeVecHalfMinus i (mesh.nextCorner α) = - mesh.edgeVecHalfPlus i α
  edgeVec_sum_zero :
    ∀ i α, mesh.edgeVecPlus i α + mesh.edgeVecMinus i α +
      mesh.edgeVecHalfPlus i α + mesh.edgeVecHalfMinus i α = 0

/-- Every cell of a well-formed mesh with `0 < C` has strictly positive area. -/
theorem IsWellFormed.cellArea_pos (hw : mesh.IsWellFormed) [NeZero C] (i : Fin X) :
    0 < mesh.cellArea i :=
  Finset.sum_pos (fun α _ ↦ hw.area_pos i α) Finset.univ_nonempty

/-- Conforming inter-cell interface geometry for a `CornerCellMesh`: outer `+` and `-`
neighbor pointers across interior interfaces are mutual inverses, and shared interface edge vectors
are opposite (`\boldsymbol{\ell}_{i',\alpha'-} = -\boldsymbol{\ell}_{i,\alpha+}`). -/
structure HasConformingInterfaces : Prop where
  neighborPlus_symm : ∀ (i : Fin X) (α : Fin C) (i' : Fin X) (α' : Fin C),
    mesh.neighborPlus i α = some (i', α') ↔ mesh.neighborMinus i' α' = some (i, α)
  edgeVecMinus_eq_neg_edgeVecPlus : ∀ (i : Fin X) (α : Fin C) (i' : Fin X) (α' : Fin C),
    mesh.neighborPlus i α = some (i', α') → mesh.edgeVecMinus i' α' = -mesh.edgeVecPlus i α

@[simp]
theorem HasConformingInterfaces.neighborMinus_eq_some_iff {mesh : CornerCellMesh X C}
    (hc : mesh.HasConformingInterfaces) (i' : Fin X) (α' : Fin C) (i : Fin X) (α : Fin C) :
    mesh.neighborMinus i' α' = some (i, α) ↔ mesh.neighborPlus i α = some (i', α') :=
  (hc.neighborPlus_symm i α i' α').symm

theorem HasConformingInterfaces.inner_edgeVecMinus_eq_neg {mesh : CornerCellMesh X C}
    (hc : mesh.HasConformingInterfaces) (v : EuclideanSpace ℝ (Fin 2))
    {i : Fin X} {α : Fin C} {i' : Fin X} {α' : Fin C}
    (hnp : mesh.neighborPlus i α = some (i', α')) :
    ⟪v, mesh.edgeVecMinus i' α'⟫_ℝ = -⟪v, mesh.edgeVecPlus i α⟫_ℝ := by
  rw [hc.edgeVecMinus_eq_neg_edgeVecPlus i α i' α' hnp, inner_neg_right]

theorem HasConformingInterfaces.lenMinus_eq_lenPlus {mesh : CornerCellMesh X C}
    (hc : mesh.HasConformingInterfaces) (hw : mesh.IsWellFormed)
    {i : Fin X} {α : Fin C} {i' : Fin X} {α' : Fin C}
    (hnp : mesh.neighborPlus i α = some (i', α')) :
    mesh.lenMinus i' α' = mesh.lenPlus i α := by
  have hnorm : ‖mesh.edgeVecMinus i' α'‖ = ‖mesh.edgeVecPlus i α‖ := by
    rw [hc.edgeVecMinus_eq_neg_edgeVecPlus i α i' α' hnp, norm_neg]
  rw [edgeVecMinus_def, edgeVecPlus_def, norm_smul, norm_smul,
    hw.norm_normalMinus i' α', hw.norm_normalPlus i α, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (hw.lenMinus_pos i' α'), abs_of_pos (hw.lenPlus_pos i α)] at hnorm
  exact hnorm

end CornerCellMesh

/-- Standard 2D Cartesian first basis vector `e_x = (1, 0)`. -/
@[expose] noncomputable def unitVecX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
/-- Standard 2D Cartesian second basis vector `e_y = (0, 1)`. -/
@[expose] noncomputable def unitVecY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

lemma norm_unitVecX : ‖unitVecX‖ = 1 := by simp [unitVecX, PiLp.norm_single]
lemma norm_unitVecY : ‖unitVecY‖ = 1 := by simp [unitVecY, PiLp.norm_single]

/-- Counterclockwise cyclic corner permutation on a 4-corner rectangular cell. -/
@[expose] def rectNextCorner : Fin 4 ≃ Fin 4 where
  toFun α := ⟨(α.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  invFun α := ⟨(α.1 + 3) % 4, Nat.mod_lt _ (by decide)⟩
  left_inv α := by fin_cases α <;> rfl
  right_inv α := by fin_cases α <;> rfl

/-- Clockwise cyclic corner permutation on a 4-corner rectangular cell. -/
@[expose] def rectPrevCorner : Fin 4 ≃ Fin 4 := rectNextCorner.symm

@[simp, grind =]
theorem rectPrevCorner_eq_symm : rectPrevCorner = rectNextCorner.symm := by rfl

/-- Outward unit normal on the outer `+` edge of each corner of a 2D rectangular cell. -/
@[expose] noncomputable def rectNormalPlus : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => unitVecX | 1 => unitVecY | 2 => -unitVecX | 3 => -unitVecY

/-- Outward unit normal on the outer `-` edge of each corner of a 2D rectangular cell. -/
@[expose] noncomputable def rectNormalMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => -unitVecY | 1 => unitVecX | 2 => unitVecY | 3 => -unitVecX

/-- Outward unit normal on the internal `+1/2` half-edge of each rectangular corner. -/
@[expose] noncomputable def rectNormalHalfPlus : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => unitVecY | 1 => -unitVecX | 2 => -unitVecY | 3 => unitVecX

/-- Outward unit normal on the internal `-1/2` half-edge of each rectangular corner. -/
@[expose] noncomputable def rectNormalHalfMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => -unitVecX | 1 => -unitVecY | 2 => unitVecX | 3 => unitVecY

/-- Edge length schedule `(dy/2, dx/2, dy/2, dx/2)` for `+` and `-1/2` rectangular corner edges. -/
@[expose] noncomputable def rectLenX (dx dy : ℝ) : Fin 4 → ℝ
  | 0 => dy / 2 | 1 => dx / 2 | 2 => dy / 2 | 3 => dx / 2

/-- Edge length schedule `(dx/2, dy/2, dx/2, dy/2)` for `-` and `+1/2` rectangular corner edges. -/
@[expose] noncomputable def rectLenY (dx dy : ℝ) : Fin 4 → ℝ
  | 0 => dx / 2 | 1 => dy / 2 | 2 => dx / 2 | 3 => dy / 2

/-- Inter-cell neighbor across the outer `+` edge on an `Nx × Ny` Cartesian rectangular grid. -/
def rectNeighborPlus (Nx Ny : ℕ) (i : Fin (Nx * Ny)) (α : Fin 4) :
    Option (Fin (Nx * Ny) × Fin 4) :=
  let (ix, iy) := finProdFinEquiv.symm i
  match α with
  | 0 => if hx : ix.1 + 1 < Nx then some (finProdFinEquiv (⟨ix.1 + 1, hx⟩, iy), 3) else none
  | 1 => if hy : iy.1 + 1 < Ny then some (finProdFinEquiv (ix, ⟨iy.1 + 1, hy⟩), 0) else none
  | 2 => if _ : 0 < ix.1 then
      some (finProdFinEquiv (⟨ix.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ix.2⟩, iy), 1) else none
  | 3 => if _ : 0 < iy.1 then
      some (finProdFinEquiv (ix, ⟨iy.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) iy.2⟩), 2) else none

/-- Inter-cell neighbor across the outer `-` edge on an `Nx × Ny` Cartesian rectangular grid. -/
def rectNeighborMinus (Nx Ny : ℕ) (i : Fin (Nx * Ny)) (α : Fin 4) :
    Option (Fin (Nx * Ny) × Fin 4) :=
  let (ix, iy) := finProdFinEquiv.symm i
  match α with
  | 0 => if _ : 0 < iy.1 then
      some (finProdFinEquiv (ix, ⟨iy.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) iy.2⟩), 1) else none
  | 1 => if hx : ix.1 + 1 < Nx then some (finProdFinEquiv (⟨ix.1 + 1, hx⟩, iy), 2) else none
  | 2 => if hy : iy.1 + 1 < Ny then some (finProdFinEquiv (ix, ⟨iy.1 + 1, hy⟩), 3) else none
  | 3 => if _ : 0 < ix.1 then
      some (finProdFinEquiv (⟨ix.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ix.2⟩, iy), 0) else none

/-- Two-dimensional `Nx × Ny` Cartesian rectangular mesh with `4` corners of area `dx * dy / 4`
per cell (Fig. 1). -/
@[expose]
noncomputable def rectCornerCellMesh (Nx Ny : ℕ) (dx dy : ℝ) : CornerCellMesh (Nx * Ny) 4 where
  area := fun _ _ ↦ dx * dy / 4
  lenPlus := fun _ α ↦ rectLenX dx dy α
  lenMinus := fun _ α ↦ rectLenY dx dy α
  lenHalfPlus := fun _ α ↦ rectLenY dx dy α
  lenHalfMinus := fun _ α ↦ rectLenX dx dy α
  normalPlus := fun _ α ↦ rectNormalPlus α
  normalMinus := fun _ α ↦ rectNormalMinus α
  normalHalfPlus := fun _ α ↦ rectNormalHalfPlus α
  normalHalfMinus := fun _ α ↦ rectNormalHalfMinus α
  nextCorner := rectNextCorner
  prevCorner := rectPrevCorner
  neighborPlus := rectNeighborPlus Nx Ny
  neighborMinus := rectNeighborMinus Nx Ny

/-- On any `Nx × Ny` rectangular SCB mesh with `0 < dx` and `0 < dy`, all geometric
well-formedness axioms hold unconditionally. -/
theorem isWellFormed_rectCornerCellMesh (Nx Ny : ℕ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    (rectCornerCellMesh Nx Ny dx dy).IsWellFormed where
  area_pos _ _ := by simp only [rectCornerCellMesh]; positivity
  lenPlus_pos _ α := by fin_cases α <;> simp only [rectCornerCellMesh, rectLenX] <;> positivity
  lenMinus_pos _ α := by fin_cases α <;> simp only [rectCornerCellMesh, rectLenY] <;> positivity
  lenHalfPlus_pos _ α := by fin_cases α <;> simp only [rectCornerCellMesh, rectLenY] <;> positivity
  lenHalfMinus_pos _ α := by
    fin_cases α <;> simp only [rectCornerCellMesh, rectLenX] <;> positivity
  norm_normalPlus _ α := by
    fin_cases α <;>
      simp only [rectCornerCellMesh, rectNormalPlus, norm_neg, norm_unitVecX, norm_unitVecY]
  norm_normalMinus _ α := by
    fin_cases α <;>
      simp only [rectCornerCellMesh, rectNormalMinus, norm_neg, norm_unitVecX, norm_unitVecY]
  norm_normalHalfPlus _ α := by
    fin_cases α <;>
      simp only [rectCornerCellMesh, rectNormalHalfPlus, norm_neg, norm_unitVecX, norm_unitVecY]
  norm_normalHalfMinus _ α := by
    fin_cases α <;>
      simp only [rectCornerCellMesh, rectNormalHalfMinus, norm_neg, norm_unitVecX, norm_unitVecY]
  prevCorner_eq_symm := rfl
  edgeVecHalfMinus_nextCorner i α := by
    fin_cases α <;>
      simp only [CornerCellMesh.edgeVecHalfMinus, CornerCellMesh.edgeVecHalfPlus,
        rectCornerCellMesh, rectNextCorner, Equiv.coe_fn_mk, rectLenX, rectLenY,
        rectNormalHalfMinus, rectNormalHalfPlus, smul_neg] <;> abel_nf
  edgeVec_sum_zero i α := by
    fin_cases α <;>
      simp only [CornerCellMesh.edgeVecPlus, CornerCellMesh.edgeVecMinus,
        CornerCellMesh.edgeVecHalfPlus, CornerCellMesh.edgeVecHalfMinus, rectCornerCellMesh,
        rectLenX, rectLenY, rectNormalPlus, rectNormalMinus, rectNormalHalfPlus,
        rectNormalHalfMinus, smul_neg] <;> abel_nf

/-- Every `Nx × Ny` rectangular SCB mesh has conforming inter-cell interfaces (`neighborPlus` and
`neighborMinus` are mutual inverses and shared interface edge vectors are opposite). -/
theorem hasConformingInterfaces_rectCornerCellMesh (Nx Ny : ℕ) (dx dy : ℝ) :
    (rectCornerCellMesh Nx Ny dx dy).HasConformingInterfaces where
  neighborPlus_symm i α i' α' := by
    obtain ⟨⟨ix, iy⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨ix', iy'⟩, rfl⟩ := finProdFinEquiv.surjective i'
    have hix := ix.isLt; have hiy := iy.isLt; have hix' := ix'.isLt; have hiy' := iy'.isLt
    fin_cases α <;> fin_cases α' <;>
      simp only [rectCornerCellMesh, rectNeighborPlus, rectNeighborMinus,
        finProdFinEquiv.symm_apply_apply] <;>
      split_ifs <;>
      simp only [Option.some.injEq, Prod.mk.injEq, finProdFinEquiv.apply_eq_iff_eq,
        Fin.ext_iff, Fin.isValue, iff_self, iff_false, false_iff, not_and] <;>
      omega
  edgeVecMinus_eq_neg_edgeVecPlus i α i' α' hnp := by
    obtain ⟨⟨ix, iy⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases α <;> fin_cases α' <;>
      simp only [rectCornerCellMesh, rectNeighborPlus, finProdFinEquiv.symm_apply_apply] at hnp <;>
      split_ifs at hnp <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at hnp <;>
      try exact absurd hnp.2 (by decide)
    all_goals
      simp only [CornerCellMesh.edgeVecMinus, CornerCellMesh.edgeVecPlus, rectCornerCellMesh,
        rectLenX, rectLenY, rectNormalMinus, rectNormalPlus, smul_neg, neg_neg]

@[simp, grind =]
theorem rectCornerCellMesh_cellArea (Nx Ny : ℕ) (dx dy : ℝ) (i : Fin (Nx * Ny)) :
    (rectCornerCellMesh Nx Ny dx dy).cellArea i = dx * dy := by
  simp only [CornerCellMesh.cellArea, rectCornerCellMesh, Fin.sum_univ_four]; ring

/-- Interior vs boundary characterization on `rectCornerCellMesh` at corner `0` (right face). -/
theorem rectCornerCellMesh_neighborPlus_zero_eq_some_iff (Nx Ny : ℕ) (dx dy : ℝ)
    (i : Fin (Nx * Ny)) :
    ((rectCornerCellMesh Nx Ny dx dy).neighborPlus i 0).isSome ↔
      (finProdFinEquiv.symm i).1.1 + 1 < Nx := by
  have hdef : (rectCornerCellMesh Nx Ny dx dy).neighborPlus i 0 =
      if hx : (finProdFinEquiv.symm i).1.1 + 1 < Nx then
        some (finProdFinEquiv (⟨(finProdFinEquiv.symm i).1.1 + 1, hx⟩,
          (finProdFinEquiv.symm i).2), 3)
      else none := rfl
  rw [hdef]
  by_cases h : (finProdFinEquiv.symm i).1.1 + 1 < Nx
  · simp
  · simp

@[simp, grind =]
theorem rectCornerCellMesh_neighborPlus_singleCell (dx dy : ℝ) (i : Fin (1 * 1)) (α : Fin 4) :
    (rectCornerCellMesh 1 1 dx dy).neighborPlus i α = none := by
  have hix : (finProdFinEquiv.symm i).1 = 0 := Subsingleton.elim _ _
  have hiy : (finProdFinEquiv.symm i).2 = 0 := Subsingleton.elim _ _
  fin_cases α <;> simp [rectCornerCellMesh, rectNeighborPlus, hix, hiy]

@[simp, grind =]
theorem rectCornerCellMesh_neighborMinus_singleCell (dx dy : ℝ) (i : Fin (1 * 1)) (α : Fin 4) :
    (rectCornerCellMesh 1 1 dx dy).neighborMinus i α = none := by
  have hix : (finProdFinEquiv.symm i).1 = 0 := Subsingleton.elim _ _
  have hiy : (finProdFinEquiv.symm i).2 = 0 := Subsingleton.elim _ _
  fin_cases α <;> simp [rectCornerCellMesh, rectNeighborMinus, hix, hiy]

end Mesh

/-! ### 3. Unnormalized SCB Scheme, Matrix Form, and Intra-Cell Conservation -/

section UnnormalizedSCB

variable {G M X C : ℕ}

/-- Intra-cell half-edge intensity on the `+1/2` edge (Eq. (48)). -/
noncomputable def scbInternalHalfPlus (mesh : CornerCellMesh X C)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    ℝ := (1 / 2 : ℝ) * (I (g, m, i, α) + I (g, m, i, mesh.nextCorner α))

/-- Intra-cell half-edge intensity on the `-1/2` edge (Eq. (48)). -/
noncomputable def scbInternalHalfMinus (mesh : CornerCellMesh X C)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    ℝ := (1 / 2 : ℝ) * (I (g, m, i, α) + I (g, m, i, mesh.prevCorner α))

theorem scbInternalHalfPlus_def (mesh : CornerCellMesh X C)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbInternalHalfPlus mesh I g m i α =
      (1 / 2 : ℝ) * (I (g, m, i, α) + I (g, m, i, mesh.nextCorner α)) := by rfl

theorem scbInternalHalfMinus_def (mesh : CornerCellMesh X C)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbInternalHalfMinus mesh I g m i α =
      (1 / 2 : ℝ) * (I (g, m, i, α) + I (g, m, i, mesh.prevCorner α)) := by rfl

@[simp, grind =]
theorem scbInternalHalfMinus_nextCorner (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbInternalHalfMinus mesh I g m i (mesh.nextCorner α) =
      scbInternalHalfPlus mesh I g m i α := by
  simp only [scbInternalHalfMinus, scbInternalHalfPlus, hw.prevCorner_eq_symm,
    Equiv.symm_apply_apply]; ring

/-- Upstream value on the outer `+` edge (Eq. (49)). -/
noncomputable def scbUpstreamPlus (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (I_inPlus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : ℝ :=
  if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then I (g, m, i, α)
  else match mesh.neighborPlus i α with
    | some (i', α') => I (g, m, i', α') | none => I_inPlus g m i α

/-- Upstream value on the outer `-` edge (Eq. (49)). -/
noncomputable def scbUpstreamMinus (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : ℝ :=
  if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then I (g, m, i, α)
  else match mesh.neighborMinus i α with
    | some (i'', α'') => I (g, m, i'', α'') | none => I_inMinus g m i α

theorem scbUpstreamPlus_def (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (I_inPlus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbUpstreamPlus mesh Ω₂ I I_inPlus g m i α =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then I (g, m, i, α)
       else match mesh.neighborPlus i α with
         | some (i', α') => I (g, m, i', α') | none => I_inPlus g m i α) := by rfl

theorem scbUpstreamMinus_def (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbUpstreamMinus mesh Ω₂ I I_inMinus g m i α =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then I (g, m, i, α)
       else match mesh.neighborMinus i α with
         | some (i'', α'') => I (g, m, i'', α'') | none => I_inMinus g m i α) := by rfl

/-- Single-corner SCB balance equation (Eq. (44)). -/
def SatisfiesSCBCornerEq (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_prev I_curr I_plus I_minus I_half_plus I_half_minus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : Prop :=
  (mesh.area i α / (c * dt)) * (I_curr g m i α - I_prev g m i α) +
    (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * I_plus g m i α +
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * I_minus g m i α +
      ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * I_half_plus g m i α +
      ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * I_half_minus g m i α) +
    κ g i * I_curr g m i α * mesh.area i α = κ g i * B g i * mesh.area i α

@[simp, grind =]
theorem satisfiesSCBCornerEq_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_prev I_curr I_plus I_minus I_half_plus I_half_minus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    SatisfiesSCBCornerEq mesh c dt Ω₂ κ B I_prev I_curr I_plus I_minus I_half_plus I_half_minus
        g m i α ↔
      (mesh.area i α / (c * dt)) * (I_curr g m i α - I_prev g m i α) +
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * I_plus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * I_minus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * I_half_plus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * I_half_minus g m i α) +
        κ g i * I_curr g m i α * mesh.area i α = κ g i * B g i * mesh.area i α := by rfl

/-- Full unnormalized SCB system (Eq. (44) with Eq. (48) and Eq. (49)). -/
def SatisfiesSCBScheme (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) : Prop :=
  ∀ g m i α,
    SatisfiesSCBCornerEq mesh c dt Ω₂ κ B
      (fun g m i α ↦ I_prev (g, m, i, α)) (fun g m i α ↦ I_curr (g, m, i, α))
      (scbUpstreamPlus mesh Ω₂ I_curr I_inPlus) (scbUpstreamMinus mesh Ω₂ I_curr I_inMinus)
      (scbInternalHalfPlus mesh I_curr) (scbInternalHalfMinus mesh I_curr) g m i α

@[simp, grind =]
theorem satisfiesSCBScheme_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr ↔
      ∀ g m i α,
        SatisfiesSCBCornerEq mesh c dt Ω₂ κ B
          (fun g m i α ↦ I_prev (g, m, i, α)) (fun g m i α ↦ I_curr (g, m, i, α))
          (scbUpstreamPlus mesh Ω₂ I_curr I_inPlus)
          (scbUpstreamMinus mesh Ω₂ I_curr I_inMinus)
          (scbInternalHalfPlus mesh I_curr) (scbInternalHalfMinus mesh I_curr) g m i α := by rfl

/-- Diagonal SCB time-derivative matrix `\mathcal{T}^n` (Eq. (50)). -/
noncomputable def scbTimeMatrix (mesh : CornerCellMesh X C) (c dt : ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.diagonal fun p ↦ mesh.area p.2.2.1 p.2.2.2 / (c * dt)

@[simp, grind =]
theorem scbTimeMatrix_mulVec (mesh : CornerCellMesh X C) (c dt : ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (scbTimeMatrix (G := G) (M := M) mesh c dt *ᵥ v) p =
      (mesh.area p.2.2.1 p.2.2.2 / (c * dt)) * v p := by
  simp [scbTimeMatrix, Matrix.mulVec_diagonal]

/-- Generalized linear row evaluation for SCB/NBTE transport operators. -/
noncomputable def transportRowWith (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ)
    (coefPlus coefMinus : Fin G → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) : ℝ :=
  let cPlus := ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ
  let cMinus := ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ
  (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then cPlus * v (g, m, i, α)
   else match mesh.neighborPlus i α with
     | some (i', α') => cPlus * (coefPlus g i α * v (g, m, i', α')) | none => 0) +
  (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then cMinus * v (g, m, i, α)
   else match mesh.neighborMinus i α with
     | some (i'', α'') => cMinus * (coefMinus g i α * v (g, m, i'', α'')) | none => 0) +
  ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
    ((1 / 2 : ℝ) * (v (g, m, i, α) + v (g, m, i, mesh.nextCorner α))) +
  ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
    ((1 / 2 : ℝ) * (v (g, m, i, α) + v (g, m, i, mesh.prevCorner α))) +
  κ g i * mesh.area i α * v (g, m, i, α)

theorem transportRowWith_def (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ)
    (coefPlus coefMinus : Fin G → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α v =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * v (g, m, i, α)
       else match mesh.neighborPlus i α with
         | some (i', α') => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (coefPlus g i α * v (g, m, i', α'))
         | none => 0) +
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * v (g, m, i, α)
       else match mesh.neighborMinus i α with
         | some (i'', α'') =>
             ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * (coefMinus g i α * v (g, m, i'', α''))
         | none => 0) +
      ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
        ((1 / 2 : ℝ) * (v (g, m, i, α) + v (g, m, i, mesh.nextCorner α))) +
      ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
        ((1 / 2 : ℝ) * (v (g, m, i, α) + v (g, m, i, mesh.prevCorner α))) +
      κ g i * mesh.area i α * v (g, m, i, α) := by rfl

theorem transportRowWith_eq_sum (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ)
    (coefPlus coefMinus : Fin G → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    ∑ q : Fin G × Fin M × Fin X × Fin C,
        transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α (Pi.single q (1 : ℝ)) * v q =
      transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α v := by
  have hrow_add : ∀ a b, transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α (a + b) =
      transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α a +
        transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α b := by
    intro a b; dsimp only [transportRowWith]
    by_cases hp : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hm : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases mesh.neighborPlus i α <;> cases mesh.neighborMinus i α <;> simp [hp, hm] <;> ring
  have hrow_smul : ∀ (s : ℝ) a, transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α (s • a) =
      s * transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α a := by
    intro s a; dsimp only [transportRowWith]
    by_cases hp : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hm : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases mesh.neighborPlus i α <;> cases mesh.neighborMinus i α <;> simp [hp, hm] <;> ring
  have hrow_zero : transportRowWith mesh Ω₂ κ coefPlus coefMinus g m i α 0 = 0 := by
    simpa using hrow_smul 0 0
  have hv : v = ∑ q : Fin G × Fin M × Fin X × Fin C, v q • Pi.single q (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_rhs => rw [hv]; clear hv
  induction (Finset.univ : Finset (Fin G × Fin M × Fin X × Fin C)) using Finset.induction_on with
  | empty => simp [hrow_zero]
  | insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, hrow_add, ih, hrow_smul]; ring

/-- Unnormalized SCB transport operator matrix `\mathcal{L}_h^n` (Eq. (50)). -/
noncomputable def scbTransportMatrix (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.of fun r q ↦
    let (g, m, i, α) := r
    transportRowWith mesh Ω₂ κ (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) g m i α (Pi.single q (1 : ℝ))

@[simp, grind =]
theorem scbTransportMatrix_mulVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (scbTransportMatrix mesh Ω₂ κ *ᵥ v) p =
      (if 0 ≤ ⟪Ω₂ p.2.1, mesh.normalPlus p.2.2.1 p.2.2.2⟫_ℝ then
          ⟪Ω₂ p.2.1, mesh.edgeVecPlus p.2.2.1 p.2.2.2⟫_ℝ * v p
        else match mesh.neighborPlus p.2.2.1 p.2.2.2 with
          | some (i', α') => ⟪Ω₂ p.2.1, mesh.edgeVecPlus p.2.2.1 p.2.2.2⟫_ℝ * v (p.1, p.2.1, i', α')
          | none => 0) +
      (if 0 ≤ ⟪Ω₂ p.2.1, mesh.normalMinus p.2.2.1 p.2.2.2⟫_ℝ then
          ⟪Ω₂ p.2.1, mesh.edgeVecMinus p.2.2.1 p.2.2.2⟫_ℝ * v p
        else match mesh.neighborMinus p.2.2.1 p.2.2.2 with
          | some (i'', α'') =>
              ⟪Ω₂ p.2.1, mesh.edgeVecMinus p.2.2.1 p.2.2.2⟫_ℝ * v (p.1, p.2.1, i'', α'')
          | none => 0) +
      ⟪Ω₂ p.2.1, mesh.edgeVecHalfPlus p.2.2.1 p.2.2.2⟫_ℝ *
        scbInternalHalfPlus mesh v p.1 p.2.1 p.2.2.1 p.2.2.2 +
      ⟪Ω₂ p.2.1, mesh.edgeVecHalfMinus p.2.2.1 p.2.2.2⟫_ℝ *
        scbInternalHalfMinus mesh v p.1 p.2.1 p.2.2.1 p.2.2.2 +
      κ p.1 p.2.2.1 * mesh.area p.2.2.1 p.2.2.2 * v p := by
  rcases p with ⟨g, m, i, α⟩
  have hmul : (scbTransportMatrix mesh Ω₂ κ *ᵥ v) (g, m, i, α) =
      ∑ q, transportRowWith mesh Ω₂ κ (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
        g m i α (Pi.single q (1 : ℝ)) * v q := by
    simp [scbTransportMatrix, Matrix.mulVec, dotProduct]
  rw [hmul, transportRowWith_eq_sum]
  simp only [transportRowWith, one_mul, scbInternalHalfPlus, scbInternalHalfMinus]; rfl

/-- Right-hand side source vector `\mathbf{Q}_h^n` (Eq. (50)). -/
noncomputable def scbSourceVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ :=
  fun p ↦
    let (g, m, i, α) := p
    κ g i * B g i * mesh.area i α -
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then 0
       else match mesh.neighborPlus i α with
         | some _ => 0 | none => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * I_inPlus g m i α) -
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then 0
       else match mesh.neighborMinus i α with
         | some _ => 0 | none => ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * I_inMinus g m i α)

@[simp, grind =]
theorem scbSourceVec_apply (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    scbSourceVec mesh Ω₂ κ B I_inPlus I_inMinus (g, m, i, α) =
      κ g i * B g i * mesh.area i α -
        (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then 0
         else match mesh.neighborPlus i α with
           | some _ => 0 | none => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * I_inPlus g m i α) -
        (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then 0
         else match mesh.neighborMinus i α with
           | some _ => 0 | none => ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * I_inMinus g m i α) := by rfl

/-- Operator form of the unnormalized SCB scheme (Eq. (50)). -/
def SatisfiesSCBOp (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) : Prop :=
  scbTimeMatrix mesh c dt *ᵥ (I_curr - I_prev) + scbTransportMatrix mesh Ω₂ κ *ᵥ I_curr =
    scbSourceVec mesh Ω₂ κ B I_inPlus I_inMinus

@[simp, grind =]
theorem satisfiesSCBOp_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesSCBOp mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr ↔
      scbTimeMatrix mesh c dt *ᵥ (I_curr - I_prev) +
        scbTransportMatrix mesh Ω₂ κ *ᵥ I_curr =
          scbSourceVec mesh Ω₂ κ B I_inPlus I_inMinus := by rfl

/-- Equivalence between cornerwise SCB (Eq. (44)–Eq. (49)) and Eq. (50). -/
theorem satisfiesSCBScheme_iff_satisfiesSCBOp (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr ↔
      SatisfiesSCBOp mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr := by
  rw [satisfiesSCBScheme_iff, satisfiesSCBOp_iff, funext_iff]
  constructor
  · intro h p; rcases p with ⟨g, m, i, α⟩; have hgm := h g m i α
    simp only [SatisfiesSCBCornerEq, scbUpstreamPlus, scbUpstreamMinus] at hgm
    simp only [Pi.add_apply, scbTimeMatrix_mulVec, Pi.sub_apply, scbTransportMatrix_mulVec,
      scbSourceVec_apply]
    by_cases hp : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hm : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases hnp : mesh.neighborPlus i α <;> cases hnm : mesh.neighborMinus i α <;>
      simp only [hp, hm, ↓reduceIte, hnp, hnm] at hgm ⊢ <;> linarith
  · intro h g m i α; have hp := h (g, m, i, α)
    simp only [Pi.add_apply, scbTimeMatrix_mulVec, Pi.sub_apply, scbTransportMatrix_mulVec,
      scbSourceVec_apply] at hp
    simp only [SatisfiesSCBCornerEq, scbUpstreamPlus, scbUpstreamMinus]
    by_cases hpc : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hmc : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases hnp : mesh.neighborPlus i α <;> cases hnm : mesh.neighborMinus i α <;>
      simp only [hpc, hmc, ↓reduceIte, hnp, hnm] at hp ⊢ <;> linarith

/-- **Intra-Cell Corner Conservation**: summing internal half-edge streaming terms over all
corners `α : Fin C` in cell `i` cancels identically to `0`. -/
theorem sum_scbInternalHalf_streaming_eq_zero (mesh : CornerCellMesh X C)
    (hw : mesh.IsWellFormed) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2))
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) :
    ∑ α : Fin C,
      (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh I g m i α +
        ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I g m i α) = 0 := by
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I g m i α =
        ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i (mesh.nextCorner α)⟫_ℝ *
          scbInternalHalfMinus mesh I g m i (mesh.nextCorner α) :=
    (Equiv.sum_comp mesh.nextCorner
      (fun β ↦ ⟪Ω₂ m, mesh.edgeVecHalfMinus i β⟫_ℝ * scbInternalHalfMinus mesh I g m i β)).symm
  rw [hshift]
  simp only [hw.edgeVecHalfMinus_nextCorner, inner_neg_right,
    scbInternalHalfMinus_nextCorner mesh hw, neg_mul, Finset.sum_neg_distrib]; ring

/-- Summing corner SCB equations over `α : Fin C` yields the cell balance equation. -/
theorem sum_corner_scb_eq_cell_balance (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed)
    {c dt : ℝ} (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (h : SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr)
    (g : Fin G) (m : Fin M) (i : Fin X) :
    ∑ α : Fin C, (mesh.area i α / (c * dt)) * (I_curr (g, m, i, α) - I_prev (g, m, i, α)) +
      ∑ α : Fin C,
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α) +
      κ g i * ∑ α : Fin C, I_curr (g, m, i, α) * mesh.area i α =
      κ g i * B g i * mesh.cellArea i := by
  have hsum : ∑ α : Fin C,
      ((mesh.area i α / (c * dt)) * (I_curr (g, m, i, α) - I_prev (g, m, i, α)) +
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh I_curr g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I_curr g m i α) +
        κ g i * I_curr (g, m, i, α) * mesh.area i α) =
      ∑ α : Fin C, κ g i * B g i * mesh.area i α := Finset.sum_congr rfl fun α _ ↦ h g m i α
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hint := sum_scbInternalHalf_streaming_eq_zero mesh hw Ω₂ I_curr g m i
  have hsplit :
      ∑ α : Fin C,
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh I_curr g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I_curr g m i α) =
      ∑ α : Fin C,
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α) +
      ∑ α : Fin C,
        (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh I_curr g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I_curr g m i α) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
  rw [hsplit, hint, add_zero] at hsum
  have hkappa : ∑ α : Fin C, κ g i * I_curr (g, m, i, α) * mesh.area i α =
      κ g i * ∑ α : Fin C, I_curr (g, m, i, α) * mesh.area i α := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
  have hrhs : ∑ α : Fin C, κ g i * B g i * mesh.area i α = κ g i * B g i * mesh.cellArea i := by
    rw [CornerCellMesh.cellArea_def, Finset.mul_sum]
  rw [hkappa, hrhs] at hsum; exact hsum

end UnnormalizedSCB

attribute [nolint defsWithUnderscore] projDir2D SatisfiesSemiDiscreteBTE CornerCellMesh.area
  CornerCellMesh.lenPlus CornerCellMesh.lenMinus CornerCellMesh.lenHalfPlus
  CornerCellMesh.lenHalfMinus CornerCellMesh.normalPlus CornerCellMesh.normalMinus
  CornerCellMesh.normalHalfPlus CornerCellMesh.normalHalfMinus CornerCellMesh.nextCorner
  CornerCellMesh.prevCorner CornerCellMesh.neighborPlus CornerCellMesh.neighborMinus
  CornerCellMesh.edgeVecPlus CornerCellMesh.edgeVecMinus CornerCellMesh.edgeVecHalfPlus
  CornerCellMesh.edgeVecHalfMinus CornerCellMesh.cellArea unitVecX unitVecY rectNextCorner
  rectPrevCorner rectNormalPlus rectNormalMinus rectNormalHalfPlus rectNormalHalfMinus rectLenX
  rectLenY rectNeighborPlus rectNeighborMinus rectCornerCellMesh scbInternalHalfPlus
  scbInternalHalfMinus scbUpstreamPlus scbUpstreamMinus SatisfiesSCBCornerEq SatisfiesSCBScheme
  scbTimeMatrix transportRowWith scbTransportMatrix scbSourceVec SatisfiesSCBOp

end Papers.arxiv_2308_15375
