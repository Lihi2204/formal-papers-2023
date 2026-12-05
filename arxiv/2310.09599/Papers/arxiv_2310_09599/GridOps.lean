module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Spatial Grid Operators, Compact Differences, and `DiscreteL2Space` Bridges (`arXiv:2310.09599`)

Formalization of the definitions in Section 2.1 and Section 5.1 of Zhang and Fu
(`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`): uniform spatial meshes, Dirichlet (`V^0`) and
periodic (`V^p`) grid spaces, fourth-order compact difference operators (Dirichlet and periodic),
discrete inner products and norms, and bridges to `NumericalAnalysis.DiscreteL2Space`.

Norm properties, spectral equivalences (`lem:cpmpact1`, `lemp:cpmpact1`), summation-by-parts
positivity of `-Λ_κ`, and repaired inverse inequalities (`lem:inverse`) live in
`GridNorms.lean` and `GridSpectral.lean`.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators InnerProductSpace

/-! ### 1. Grid Coordinates and Boundary / Periodic Subspaces -/

section GridSpaces

variable {Nx Ny : ℕ}

/-- Uniform spatial grid step size `L / N`. -/
noncomputable def gridStep (L : ℝ) (N : ℕ) : ℝ := L / (N : ℝ)
theorem gridStep_def (L : ℝ) (N : ℕ) : gridStep L N = L / (N : ℝ) := by unfold gridStep; rfl
@[simp, grind =] theorem gridStep_apply (L : ℝ) (N : ℕ) : gridStep L N = L / (N : ℝ) :=
  gridStep_def L N
theorem gridStep_pos {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N) : 0 < gridStep L N :=
  gridStep_def L N ▸ div_pos hL (Nat.cast_pos.mpr hN)

/-- Spatial grid coordinate `i * (L / N)`. -/
noncomputable def gridCoord (L : ℝ) (N : ℕ) (i : ℕ) : ℝ := (i : ℝ) * gridStep L N
theorem gridCoord_def (L : ℝ) (N : ℕ) (i : ℕ) : gridCoord L N i = (i : ℝ) * gridStep L N := by
  unfold gridCoord; rfl
@[simp, grind =] theorem gridCoord_apply (L : ℝ) (N : ℕ) (i : ℕ) :
    gridCoord L N i = (i : ℝ) * gridStep L N := gridCoord_def L N i
theorem gridCoord_zero (L : ℝ) (N : ℕ) : gridCoord L N 0 = 0 := by simp
theorem gridCoord_last {L : ℝ} {N : ℕ} (hN : N ≠ 0) : gridCoord L N N = L := by
  rw [gridCoord_def, gridStep_def]; exact mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hN)

/-- Grid function space `\mathcal{V}_\kappa` on `(Nx + 1) × (Ny + 1)` nodes. -/
abbrev GridFun (Nx Ny : ℕ) := Fin (Nx + 1) × Fin (Ny + 1) → ℝ

/-- Homogeneous Dirichlet subspace predicate `w ∈ \mathcal{V}^0_\kappa`, vanishing on
`\partial \omega_\kappa` (`i = 0`, `i = Nx`, `j = 0`, or `j = Ny`). -/
def IsZeroBoundary (w : GridFun Nx Ny) : Prop :=
  ∀ p : Fin (Nx + 1) × Fin (Ny + 1), (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → w p = 0

@[simp, grind =] theorem isZeroBoundary_iff (w : GridFun Nx Ny) : IsZeroBoundary w ↔
    ∀ p : Fin (Nx + 1) × Fin (Ny + 1),
      (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → w p = 0 := Iff.rfl
theorem isZeroBoundary_apply {w : GridFun Nx Ny} (hw : IsZeroBoundary w)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) (hp : p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) :
    w p = 0 := hw p hp
theorem isZeroBoundary_zero : IsZeroBoundary (0 : GridFun Nx Ny) := fun _ _ ↦ rfl
section
variable {w q : GridFun Nx Ny}
theorem isZeroBoundary_add (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    IsZeroBoundary (w + q) := fun p hp ↦ by simp [hw p hp, hq p hp]
theorem isZeroBoundary_neg (hw : IsZeroBoundary w) :
    IsZeroBoundary (-w) := fun p hp ↦ by simp [hw p hp]
theorem isZeroBoundary_sub (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    IsZeroBoundary (w - q) := fun p hp ↦ by simp [hw p hp, hq p hp]
theorem isZeroBoundary_smul (r : ℝ) (hw : IsZeroBoundary w) :
    IsZeroBoundary (r • w) := fun p hp ↦ by simp [hw p hp]
theorem isZeroBoundary_of_eq_on_boundary (h : ∀ p : Fin (Nx + 1) × Fin (Ny + 1),
      (p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny) → w p = q p) :
    IsZeroBoundary (w - q) := fun p hp ↦ by simp [h p hp]
theorem isZeroBoundary_apply_zero_left (hw : IsZeroBoundary w) (j : Fin (Ny + 1)) :
    w (0, j) = 0 := hw (0, j) (Or.inl rfl)
theorem isZeroBoundary_apply_last_left (hw : IsZeroBoundary w) (j : Fin (Ny + 1)) :
    w (Fin.last Nx, j) = 0 := hw (Fin.last Nx, j) (Or.inr (Or.inl rfl))
theorem isZeroBoundary_apply_zero_right (hw : IsZeroBoundary w) (i : Fin (Nx + 1)) :
    w (i, 0) = 0 := hw (i, 0) (Or.inr (Or.inr (Or.inl rfl)))
theorem isZeroBoundary_apply_last_right (hw : IsZeroBoundary w) (i : Fin (Nx + 1)) :
    w (i, Fin.last Ny) = 0 := hw (i, Fin.last Ny) (Or.inr (Or.inr (Or.inr rfl)))
end

/-- Periodic grid function subspace predicate `w ∈ \mathcal{V}^p_\kappa`. -/
def IsPeriodicGrid (w : GridFun Nx Ny) : Prop :=
  (∀ j : Fin (Ny + 1), w (0, j) = w (Fin.last Nx, j)) ∧
    (∀ i : Fin (Nx + 1), w (i, 0) = w (i, Fin.last Ny))

@[simp, grind =] theorem isPeriodicGrid_iff (w : GridFun Nx Ny) : IsPeriodicGrid w ↔
    (∀ j : Fin (Ny + 1), w (0, j) = w (Fin.last Nx, j)) ∧
      (∀ i : Fin (Nx + 1), w (i, 0) = w (i, Fin.last Ny)) := Iff.rfl
theorem isPeriodicGrid_x {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) (j : Fin (Ny + 1)) :
    w (0, j) = w (Fin.last Nx, j) := hw.1 j
theorem isPeriodicGrid_y {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) (i : Fin (Nx + 1)) :
    w (i, 0) = w (i, Fin.last Ny) := hw.2 i
theorem isPeriodicGrid_zero : IsPeriodicGrid (0 : GridFun Nx Ny) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
section
variable {w q : GridFun Nx Ny}
theorem isPeriodicGrid_add (hw : IsPeriodicGrid w) (hq : IsPeriodicGrid q) :
    IsPeriodicGrid (w + q) := ⟨fun j ↦ by simp [hw.1 j, hq.1 j], fun i ↦ by simp [hw.2 i, hq.2 i]⟩
theorem isPeriodicGrid_neg (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (-w) := ⟨fun j ↦ by simp [hw.1 j], fun i ↦ by simp [hw.2 i]⟩
theorem isPeriodicGrid_sub (hw : IsPeriodicGrid w) (hq : IsPeriodicGrid q) :
    IsPeriodicGrid (w - q) := ⟨fun j ↦ by simp [hw.1 j, hq.1 j], fun i ↦ by simp [hw.2 i, hq.2 i]⟩
theorem isPeriodicGrid_smul (r : ℝ) (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (r • w) := ⟨fun j ↦ by simp [hw.1 j], fun i ↦ by simp [hw.2 i]⟩
end

/-- Zero-out boundary nodes of `w`, keeping only interior nodes `1 ≤ i ≤ Nx - 1, 1 ≤ j ≤ Ny - 1`. -/
noncomputable def interiorMask (w : GridFun Nx Ny) : GridFun Nx Ny :=
  fun p ↦ if p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny then 0 else w p
@[simp, grind =] theorem interiorMask_apply (w : GridFun Nx Ny) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    interiorMask w p = if p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny then 0 else w p := by
  unfold interiorMask; rfl
theorem isZeroBoundary_interiorMask (w : GridFun Nx Ny) : IsZeroBoundary (interiorMask w) :=
  fun p hp ↦ by rw [interiorMask_apply, ite_eq_left_iff]; exact fun h ↦ (h hp).elim
theorem interiorMask_eq_self {w : GridFun Nx Ny} (hw : IsZeroBoundary w) : interiorMask w = w := by
  ext p; rw [interiorMask_apply]; split_ifs with hp; · exact (hw p hp).symm
  · rfl

/-- Boundary trace of `w`, defined as `w - interiorMask w`. -/
noncomputable def boundaryMask (w : GridFun Nx Ny) : GridFun Nx Ny := w - interiorMask w
theorem boundaryMask_def (w : GridFun Nx Ny) :
    boundaryMask w = w - interiorMask w := by unfold boundaryMask; rfl
@[simp, grind =] theorem boundaryMask_apply (w : GridFun Nx Ny) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    boundaryMask w p = if p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny then w p else 0 := by
  rw [boundaryMask_def, Pi.sub_apply, interiorMask_apply]; split_ifs <;> simp

end GridSpaces

/-! ### 2. Dirichlet Difference and Compact Operators -/

section DirichletOps

variable {Nx Ny : ℕ}

/-- Forward first-order difference quotient `d_{κ,x} w_{i + 1/2, j}` along `x`. -/
noncomputable def diffX (hx : ℝ) (w : GridFun Nx Ny) (i : Fin Nx) (j : Fin (Ny + 1)) : ℝ :=
  (w (i.succ, j) - w (i.castSucc, j)) / hx
section
variable (hx r : ℝ) (w q : GridFun Nx Ny) (i : Fin Nx) (j : Fin (Ny + 1))
@[simp, grind =] theorem diffX_apply :
    diffX hx w i j = (w (i.succ, j) - w (i.castSucc, j)) / hx := by unfold diffX; rfl
theorem diffX_zero : diffX hx (0 : GridFun Nx Ny) i j = 0 := by simp
theorem diffX_add : diffX hx (w + q) i j = diffX hx w i j + diffX hx q i j := by
  simp only [diffX_apply, Pi.add_apply]; ring
theorem diffX_sub : diffX hx (w - q) i j = diffX hx w i j - diffX hx q i j := by
  simp only [diffX_apply, Pi.sub_apply]; ring
theorem diffX_smul : diffX hx (r • w) i j = r * diffX hx w i j := by
  simp only [diffX_apply, Pi.smul_apply, smul_eq_mul]; ring
end
theorem diffX_zero_boundary_y {hx : ℝ} {w : GridFun Nx Ny} (hw : IsZeroBoundary w) (i : Fin Nx) :
    diffX hx w i 0 = 0 ∧ diffX hx w i (Fin.last Ny) = 0 := by
  simp [isZeroBoundary_apply_zero_right hw, isZeroBoundary_apply_last_right hw]

/-- Forward first-order difference quotient `d_{κ,y} w_{i, j + 1/2}` along `y`. -/
noncomputable def diffY (hy : ℝ) (w : GridFun Nx Ny) (i : Fin (Nx + 1)) (j : Fin Ny) : ℝ :=
  (w (i, j.succ) - w (i, j.castSucc)) / hy
section
variable (hy r : ℝ) (w q : GridFun Nx Ny) (i : Fin (Nx + 1)) (j : Fin Ny)
@[simp, grind =] theorem diffY_apply :
    diffY hy w i j = (w (i, j.succ) - w (i, j.castSucc)) / hy := by unfold diffY; rfl
theorem diffY_zero : diffY hy (0 : GridFun Nx Ny) i j = 0 := by simp
theorem diffY_add : diffY hy (w + q) i j = diffY hy w i j + diffY hy q i j := by
  simp only [diffY_apply, Pi.add_apply]; ring
theorem diffY_sub : diffY hy (w - q) i j = diffY hy w i j - diffY hy q i j := by
  simp only [diffY_apply, Pi.sub_apply]; ring
theorem diffY_smul : diffY hy (r • w) i j = r * diffY hy w i j := by
  simp only [diffY_apply, Pi.smul_apply, smul_eq_mul]; ring
end
theorem diffY_zero_boundary_x {hy : ℝ} {w : GridFun Nx Ny} (hw : IsZeroBoundary w) (j : Fin Ny) :
    diffY hy w 0 j = 0 ∧ diffY hy w (Fin.last Nx) j = 0 := by
  simp [isZeroBoundary_apply_zero_left hw, isZeroBoundary_apply_last_left hw]

/-- Second-order centered difference `d^2_{κ,x} w` along `x`, extended by `0` at `i = 0, Nx`. -/
noncomputable def diff2X (hx : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  if h1 : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx then
    (w (⟨p.1.1 + 1, by omega⟩, p.2) - 2 * w p + w (⟨p.1.1 - 1, by omega⟩, p.2)) / hx ^ 2
  else 0
section
variable (hx r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem diff2X_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    diff2X hx w p = if h1 : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx then
      (w (⟨p.1.1 + 1, by omega⟩, p.2) - 2 * w p + w (⟨p.1.1 - 1, by omega⟩, p.2)) / hx ^ 2
    else 0 := by unfold diff2X; rfl
theorem diff2X_apply_interior {i : Fin (Nx + 1)} (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 ≤ Nx)
    (j : Fin (Ny + 1)) : diff2X hx w (i, j) =
      (w (⟨i.1 + 1, by omega⟩, j) - 2 * w (i, j) + w (⟨i.1 - 1, by omega⟩, j)) / hx ^ 2 := by
  simp only [diff2X_apply, hi1, hi2, and_self, ↓reduceDIte]
@[simp] theorem diff2X_zero : diff2X hx (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [diff2X_apply]; split_ifs <;> simp
@[simp] theorem diff2X_add : diff2X hx (w + q) = diff2X hx w + diff2X hx q := by
  ext p; simp only [diff2X_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] theorem diff2X_sub : diff2X hx (w - q) = diff2X hx w - diff2X hx q := by
  ext p; simp only [diff2X_apply, Pi.sub_apply]; split_ifs <;> ring
@[simp] theorem diff2X_smul : diff2X hx (r • w) = r • diff2X hx w := by
  ext p; simp only [diff2X_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
end
theorem diff2X_eq_diffX_sub {hx : ℝ} (w : GridFun Nx Ny) {i : Fin (Nx + 1)} (hi1 : 1 ≤ i.1)
    (hi2 : i.1 + 1 ≤ Nx) (j : Fin (Ny + 1)) : diff2X hx w (i, j) =
      (diffX hx w ⟨i.1, by omega⟩ j - diffX hx w ⟨i.1 - 1, by omega⟩ j) / hx := by
  rw [diff2X_apply_interior hx w hi1 hi2 j, diffX_apply, diffX_apply,
    show (⟨i.1, by omega⟩ : Fin Nx).succ = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp),
    show (⟨i.1, by omega⟩ : Fin Nx).castSucc = i from Fin.ext (by simp),
    show (⟨i.1 - 1, by omega⟩ : Fin Nx).succ = i from Fin.ext (by simp; omega),
    show (⟨i.1 - 1, by omega⟩ : Fin Nx).castSucc = ⟨i.1 - 1, by omega⟩ from Fin.ext (by simp)]
  ring

/-- Second-order centered difference `d^2_{κ,y} w` along `y`, extended by `0` at `j = 0, Ny`. -/
noncomputable def diff2Y (hy : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  if h1 : 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
    (w (p.1, ⟨p.2.1 + 1, by omega⟩) - 2 * w p + w (p.1, ⟨p.2.1 - 1, by omega⟩)) / hy ^ 2
  else 0
section
variable (hy r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem diff2Y_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    diff2Y hy w p = if h1 : 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
      (w (p.1, ⟨p.2.1 + 1, by omega⟩) - 2 * w p + w (p.1, ⟨p.2.1 - 1, by omega⟩)) / hy ^ 2
    else 0 := by unfold diff2Y; rfl
theorem diff2Y_apply_interior (i : Fin (Nx + 1)) {j : Fin (Ny + 1)} (hj1 : 1 ≤ j.1)
    (hj2 : j.1 + 1 ≤ Ny) : diff2Y hy w (i, j) =
      (w (i, ⟨j.1 + 1, by omega⟩) - 2 * w (i, j) + w (i, ⟨j.1 - 1, by omega⟩)) / hy ^ 2 := by
  simp only [diff2Y_apply, hj1, hj2, and_self, ↓reduceDIte]
@[simp] theorem diff2Y_zero : diff2Y hy (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [diff2Y_apply]; split_ifs <;> simp
@[simp] theorem diff2Y_add : diff2Y hy (w + q) = diff2Y hy w + diff2Y hy q := by
  ext p; simp only [diff2Y_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] theorem diff2Y_sub : diff2Y hy (w - q) = diff2Y hy w - diff2Y hy q := by
  ext p; simp only [diff2Y_apply, Pi.sub_apply]; split_ifs <;> ring
@[simp] theorem diff2Y_smul : diff2Y hy (r • w) = r • diff2Y hy w := by
  ext p; simp only [diff2Y_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
end
theorem diff2Y_eq_diffY_sub {hy : ℝ} (w : GridFun Nx Ny) (i : Fin (Nx + 1)) {j : Fin (Ny + 1)}
    (hj1 : 1 ≤ j.1) (hj2 : j.1 + 1 ≤ Ny) : diff2Y hy w (i, j) =
      (diffY hy w i ⟨j.1, by omega⟩ - diffY hy w i ⟨j.1 - 1, by omega⟩) / hy := by
  rw [diff2Y_apply_interior hy w i hj1 hj2, diffY_apply, diffY_apply,
    show (⟨j.1, by omega⟩ : Fin Ny).succ = ⟨j.1 + 1, by omega⟩ from Fin.ext (by simp),
    show (⟨j.1, by omega⟩ : Fin Ny).castSucc = j from Fin.ext (by simp),
    show (⟨j.1 - 1, by omega⟩ : Fin Ny).succ = j from Fin.ext (by simp; omega),
    show (⟨j.1 - 1, by omega⟩ : Fin Ny).castSucc = ⟨j.1 - 1, by omega⟩ from Fin.ext (by simp)]
  ring

/-- Compact fourth-order average operator `\mathcal{A}_{\kappa,x}` along `x`. -/
noncomputable def compactX (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  if h1 : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx then
    (w (⟨p.1.1 - 1, by omega⟩, p.2) + 10 * w p + w (⟨p.1.1 + 1, by omega⟩, p.2)) / 12
  else w p
section
variable (r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem compactX_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactX w p = if h1 : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx then
      (w (⟨p.1.1 - 1, by omega⟩, p.2) + 10 * w p + w (⟨p.1.1 + 1, by omega⟩, p.2)) / 12
    else w p := by unfold compactX; rfl
theorem compactX_apply_interior {i : Fin (Nx + 1)} (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 ≤ Nx)
    (j : Fin (Ny + 1)) : compactX w (i, j) =
      (w (⟨i.1 - 1, by omega⟩, j) + 10 * w (i, j) + w (⟨i.1 + 1, by omega⟩, j)) / 12 := by
  simp only [compactX_apply, hi1, hi2, and_self, ↓reduceDIte]
@[simp] theorem compactX_zero : compactX (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [compactX_apply]; split_ifs <;> simp
@[simp] theorem compactX_add : compactX (w + q) = compactX w + compactX q := by
  ext p; simp only [compactX_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] theorem compactX_sub : compactX (w - q) = compactX w - compactX q := by
  ext p; simp only [compactX_apply, Pi.sub_apply]; split_ifs <;> ring
@[simp] theorem compactX_smul : compactX (r • w) = r • compactX w := by
  ext p; simp only [compactX_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
end
theorem compactX_eq_add_diff2X {hx : ℝ} (hhx : hx ≠ 0) (w : GridFun Nx Ny) {i : Fin (Nx + 1)}
    (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 ≤ Nx) (j : Fin (Ny + 1)) :
    compactX w (i, j) = w (i, j) + hx ^ 2 / 12 * diff2X hx w (i, j) := by
  rw [compactX_apply_interior w hi1 hi2 j, diff2X_apply_interior hx w hi1 hi2 j]
  field_simp [hhx]; ring
theorem isZeroBoundary_compactX {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    IsZeroBoundary (compactX w) := fun p hp ↦ by
  rw [compactX_apply]; split_ifs with h1
  · have hy : p.2.1 = 0 ∨ p.2.1 = Ny := by omega
    simp [hw (⟨p.1.1 - 1, by omega⟩, p.2) (Or.inr (Or.inr hy)), hw p hp,
      hw (⟨p.1.1 + 1, by omega⟩, p.2) (Or.inr (Or.inr hy))]
  · exact hw p hp

/-- Compact fourth-order average operator `\mathcal{A}_{\kappa,y}` along `y`. -/
noncomputable def compactY (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  if h1 : 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
    (w (p.1, ⟨p.2.1 - 1, by omega⟩) + 10 * w p + w (p.1, ⟨p.2.1 + 1, by omega⟩)) / 12
  else w p
section
variable (r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem compactY_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactY w p = if h1 : 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
      (w (p.1, ⟨p.2.1 - 1, by omega⟩) + 10 * w p + w (p.1, ⟨p.2.1 + 1, by omega⟩)) / 12
    else w p := by unfold compactY; rfl
theorem compactY_apply_interior (i : Fin (Nx + 1)) {j : Fin (Ny + 1)} (hj1 : 1 ≤ j.1)
    (hj2 : j.1 + 1 ≤ Ny) : compactY w (i, j) =
      (w (i, ⟨j.1 - 1, by omega⟩) + 10 * w (i, j) + w (i, ⟨j.1 + 1, by omega⟩)) / 12 := by
  simp only [compactY_apply, hj1, hj2, and_self, ↓reduceDIte]
@[simp] theorem compactY_zero : compactY (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [compactY_apply]; split_ifs <;> simp
@[simp] theorem compactY_add : compactY (w + q) = compactY w + compactY q := by
  ext p; simp only [compactY_apply, Pi.add_apply]; split_ifs <;> ring
@[simp] theorem compactY_sub : compactY (w - q) = compactY w - compactY q := by
  ext p; simp only [compactY_apply, Pi.sub_apply]; split_ifs <;> ring
@[simp] theorem compactY_smul : compactY (r • w) = r • compactY w := by
  ext p; simp only [compactY_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem compactX_compactY_comm : compactX (compactY w) = compactY (compactX w) := by
  ext ⟨i, j⟩; simp only [compactX_apply, compactY_apply]; split_ifs <;> ring
end
theorem compactY_eq_add_diff2Y {hy : ℝ} (hhy : hy ≠ 0) (w : GridFun Nx Ny) (i : Fin (Nx + 1))
    {j : Fin (Ny + 1)} (hj1 : 1 ≤ j.1) (hj2 : j.1 + 1 ≤ Ny) :
    compactY w (i, j) = w (i, j) + hy ^ 2 / 12 * diff2Y hy w (i, j) := by
  rw [compactY_apply_interior w i hj1 hj2, diff2Y_apply_interior hy w i hj1 hj2]
  field_simp [hhy]; ring
theorem isZeroBoundary_compactY {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    IsZeroBoundary (compactY w) := fun p hp ↦ by
  rw [compactY_apply]; split_ifs with h1
  · have hx : p.1.1 = 0 ∨ p.1.1 = Nx := by omega
    have hbd : ∀ q : Fin (Nx + 1) × Fin (Ny + 1), q.1 = p.1 → w q = 0 := fun q hq ↦
      hw q (by rcases hx with h | h <;> [exact Or.inl (hq ▸ h); exact Or.inr (Or.inl (hq ▸ h))])
    simp [hbd _ rfl, hbd (p.1, ⟨p.2.1 - 1, by omega⟩) rfl, hbd (p.1, ⟨p.2.1 + 1, by omega⟩) rfl]
  · exact hw p hp

/-- Two-dimensional compact average operator
`\mathcal{A}_\kappa := \mathcal{A}_{\kappa,x} \mathcal{A}_{\kappa,y}`. -/
noncomputable def compactOp (w : GridFun Nx Ny) : GridFun Nx Ny := compactX (compactY w)
section
variable (r : ℝ) (w q : GridFun Nx Ny)
theorem compactOp_def : compactOp w = compactX (compactY w) := by unfold compactOp; rfl
@[simp, grind =] theorem compactOp_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactOp w p = compactX (compactY w) p := by rw [compactOp_def]
theorem compactOp_eq_compactY_compactX : compactOp w = compactY (compactX w) := by
  rw [compactOp_def, compactX_compactY_comm]
@[simp] theorem compactOp_zero : compactOp (0 : GridFun Nx Ny) = 0 := by simp [compactOp_def]
@[simp] theorem compactOp_add : compactOp (w + q) = compactOp w + compactOp q := by
  simp [compactOp_def]
@[simp] theorem compactOp_sub : compactOp (w - q) = compactOp w - compactOp q := by
  simp [compactOp_def]
@[simp] theorem compactOp_smul : compactOp (r • w) = r • compactOp w := by simp [compactOp_def]
end
theorem isZeroBoundary_compactOp {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    IsZeroBoundary (compactOp w) := isZeroBoundary_compactX (isZeroBoundary_compactY hw)

/-- Compact Laplacian operator `\Lambda_\kappa := \mathcal{A}_{\kappa,x} d^2_{\kappa,y} +`
`\mathcal{A}_{\kappa,y} d^2_{\kappa,x}`. -/
noncomputable def compactLaplacian (hx hy : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny :=
  compactX (diff2Y hy w) + compactY (diff2X hx w)
section
variable (hx hy r : ℝ) (w q : GridFun Nx Ny)
theorem compactLaplacian_def :
    compactLaplacian hx hy w = compactX (diff2Y hy w) + compactY (diff2X hx w) := by
  unfold compactLaplacian; rfl
@[simp, grind =] theorem compactLaplacian_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactLaplacian hx hy w p = compactX (diff2Y hy w) p + compactY (diff2X hx w) p := by
  rw [compactLaplacian_def, Pi.add_apply]
@[simp] theorem compactLaplacian_zero : compactLaplacian hx hy (0 : GridFun Nx Ny) = 0 := by
  simp [compactLaplacian_def]
@[simp] theorem compactLaplacian_add :
    compactLaplacian hx hy (w + q) = compactLaplacian hx hy w + compactLaplacian hx hy q := by
  simp only [compactLaplacian_def, diff2Y_add, compactX_add, diff2X_add, compactY_add]; abel
@[simp] theorem compactLaplacian_sub :
    compactLaplacian hx hy (w - q) = compactLaplacian hx hy w - compactLaplacian hx hy q := by
  simp only [compactLaplacian_def, diff2Y_sub, compactX_sub, diff2X_sub, compactY_sub]; abel
@[simp] theorem compactLaplacian_smul :
    compactLaplacian hx hy (r • w) = r • compactLaplacian hx hy w := by
  simp [compactLaplacian_def, smul_add]
end

end DirichletOps

/-! ### 3. Periodic Difference and Compact Operators -/

section PeriodicOps

variable {Nx Ny : ℕ}

/-- Periodic predecessor index wrapping `{1, ..., N}` cyclically (`0` matches `N`). -/
def wrapPred (N : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  if i.1 = 0 then ⟨if N ≤ 1 then N else N - 1, by split_ifs <;> omega⟩
  else if i.1 = 1 then Fin.last N else ⟨i.1 - 1, by omega⟩
theorem wrapPred_def (N : ℕ) (i : Fin (N + 1)) : wrapPred N i =
    if i.1 = 0 then ⟨if N ≤ 1 then N else N - 1, by split_ifs <;> omega⟩
    else if i.1 = 1 then Fin.last N else ⟨i.1 - 1, by omega⟩ := by unfold wrapPred; rfl
@[simp] theorem wrapPred_zero (N : ℕ) : wrapPred N 0 = wrapPred N (Fin.last N) := by
  rw [wrapPred_def, wrapPred_def]; rcases N with _ | _ | k <;> ext <;> simp
theorem wrapPred_interior {N : ℕ} {i : Fin (N + 1)} (hi2 : 2 ≤ i.1) :
    wrapPred N i = ⟨i.1 - 1, by omega⟩ := by
  rw [wrapPred_def]; simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]
theorem wrapPred_one {N : ℕ} (hN : 1 ≤ N) :
    wrapPred N ⟨1, by omega⟩ = Fin.last N := by rw [wrapPred_def]; simp

/-- Periodic successor index wrapping `{1, ..., N}` cyclically (`0` matches `N`). -/
def wrapSucc (N : ℕ) (i : Fin (N + 1)) : Fin (N + 1) :=
  if hN : i.1 = N then ⟨if 1 ≤ N then 1 else 0, by split_ifs <;> omega⟩
  else if h0 : i.1 = 0 then ⟨if 1 ≤ N then 1 else 0, by split_ifs <;> omega⟩
  else ⟨i.1 + 1, by omega⟩
theorem wrapSucc_def (N : ℕ) (i : Fin (N + 1)) : wrapSucc N i =
    if hN : i.1 = N then ⟨if 1 ≤ N then 1 else 0, by split_ifs <;> omega⟩
    else if h0 : i.1 = 0 then ⟨if 1 ≤ N then 1 else 0, by split_ifs <;> omega⟩
    else ⟨i.1 + 1, by omega⟩ := by unfold wrapSucc; rfl
@[simp] theorem wrapSucc_zero (N : ℕ) : wrapSucc N 0 = wrapSucc N (Fin.last N) := by
  rw [wrapSucc_def, wrapSucc_def]; rcases N with _ | k <;> ext <;> simp
theorem wrapSucc_interior {N : ℕ} {i : Fin (N + 1)} (hi1 : 1 ≤ i.1) (hiN : i.1 + 1 ≤ N) :
    wrapSucc N i = ⟨i.1 + 1, by omega⟩ := by
  rw [wrapSucc_def]; simp [show i.1 ≠ N by omega, show i.1 ≠ 0 by omega]

private lemma apply_wrapPred_interior {N : ℕ} (f : Fin (N + 1) → ℝ)
    (hper : f 0 = f (Fin.last N)) {i : Fin (N + 1)} (hi1 : 1 ≤ i.1) :
    f (wrapPred N i) = f ⟨i.1 - 1, by omega⟩ := by
  by_cases hi : i.1 = 1
  · rw [show wrapPred N i = Fin.last N by rw [wrapPred_def]; simp [hi],
      show (⟨i.1 - 1, by omega⟩ : Fin (N + 1)) = 0 by ext; simp [hi], hper]
  · rw [wrapPred_interior (by omega)]

/-- Periodic second-order centered difference `d^2_{κ,x} w` along `x`. -/
noncomputable def diff2XPer (hx : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  (w (wrapSucc Nx p.1, p.2) - 2 * w p + w (wrapPred Nx p.1, p.2)) / hx ^ 2
section
variable (hx r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem diff2XPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) : diff2XPer hx w p =
    (w (wrapSucc Nx p.1, p.2) - 2 * w p + w (wrapPred Nx p.1, p.2)) / hx ^ 2 := by
  unfold diff2XPer; rfl
@[simp] theorem diff2XPer_zero : diff2XPer hx (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem diff2XPer_add : diff2XPer hx (w + q) = diff2XPer hx w + diff2XPer hx q := by
  ext p; simp only [diff2XPer_apply, Pi.add_apply]; ring
@[simp] theorem diff2XPer_sub : diff2XPer hx (w - q) = diff2XPer hx w - diff2XPer hx q := by
  ext p; simp only [diff2XPer_apply, Pi.sub_apply]; ring
@[simp] theorem diff2XPer_smul : diff2XPer hx (r • w) = r • diff2XPer hx w := by
  ext p; simp only [diff2XPer_apply, Pi.smul_apply, smul_eq_mul]; ring
end
theorem isPeriodicGrid_diff2XPer (hx : ℝ) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (diff2XPer hx w) :=
  ⟨fun j ↦ by simp only [diff2XPer_apply, wrapSucc_zero, wrapPred_zero, hw.1 j],
   fun i ↦ by simp only [diff2XPer_apply, hw.2 (wrapSucc Nx i), hw.2 i, hw.2 (wrapPred Nx i)]⟩
theorem diff2XPer_eq_diff2X_interior (hx : ℝ) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w)
    {i : Fin (Nx + 1)} (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 ≤ Nx) (j : Fin (Ny + 1)) :
    diff2XPer hx w (i, j) = diff2X hx w (i, j) := by
  rw [diff2XPer_apply, diff2X_apply_interior hx w hi1 hi2 j, wrapSucc_interior hi1 hi2,
    apply_wrapPred_interior (fun k ↦ w (k, j)) (hw.1 j) hi1]

/-- Periodic second-order centered difference `d^2_{κ,y} w` along `y`. -/
noncomputable def diff2YPer (hy : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  (w (p.1, wrapSucc Ny p.2) - 2 * w p + w (p.1, wrapPred Ny p.2)) / hy ^ 2
section
variable (hy r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem diff2YPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) : diff2YPer hy w p =
    (w (p.1, wrapSucc Ny p.2) - 2 * w p + w (p.1, wrapPred Ny p.2)) / hy ^ 2 := by
  unfold diff2YPer; rfl
@[simp] theorem diff2YPer_zero : diff2YPer hy (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem diff2YPer_add : diff2YPer hy (w + q) = diff2YPer hy w + diff2YPer hy q := by
  ext p; simp only [diff2YPer_apply, Pi.add_apply]; ring
@[simp] theorem diff2YPer_sub : diff2YPer hy (w - q) = diff2YPer hy w - diff2YPer hy q := by
  ext p; simp only [diff2YPer_apply, Pi.sub_apply]; ring
@[simp] theorem diff2YPer_smul : diff2YPer hy (r • w) = r • diff2YPer hy w := by
  ext p; simp only [diff2YPer_apply, Pi.smul_apply, smul_eq_mul]; ring
end
theorem isPeriodicGrid_diff2YPer (hy : ℝ) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (diff2YPer hy w) :=
  ⟨fun j ↦ by simp only [diff2YPer_apply, hw.1 (wrapSucc Ny j), hw.1 j, hw.1 (wrapPred Ny j)],
   fun i ↦ by simp only [diff2YPer_apply, wrapSucc_zero, wrapPred_zero, hw.2 i]⟩
theorem diff2YPer_eq_diff2Y_interior (hy : ℝ) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w)
    (i : Fin (Nx + 1)) {j : Fin (Ny + 1)} (hj1 : 1 ≤ j.1) (hj2 : j.1 + 1 ≤ Ny) :
    diff2YPer hy w (i, j) = diff2Y hy w (i, j) := by
  rw [diff2YPer_apply, diff2Y_apply_interior hy w i hj1 hj2, wrapSucc_interior hj1 hj2,
    apply_wrapPred_interior (fun k ↦ w (i, k)) (hw.2 i) hj1]

/-- Periodic compact average operator `\mathcal{A}_{\kappa,x}` along `x`. -/
noncomputable def compactXPer (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  (w (wrapPred Nx p.1, p.2) + 10 * w p + w (wrapSucc Nx p.1, p.2)) / 12
section
variable (r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem compactXPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) : compactXPer w p =
    (w (wrapPred Nx p.1, p.2) + 10 * w p + w (wrapSucc Nx p.1, p.2)) / 12 := by
  unfold compactXPer; rfl
@[simp] theorem compactXPer_zero : compactXPer (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem compactXPer_add : compactXPer (w + q) = compactXPer w + compactXPer q := by
  ext p; simp only [compactXPer_apply, Pi.add_apply]; ring
@[simp] theorem compactXPer_sub : compactXPer (w - q) = compactXPer w - compactXPer q := by
  ext p; simp only [compactXPer_apply, Pi.sub_apply]; ring
@[simp] theorem compactXPer_smul : compactXPer (r • w) = r • compactXPer w := by
  ext p; simp only [compactXPer_apply, Pi.smul_apply, smul_eq_mul]; ring
end
theorem isPeriodicGrid_compactXPer {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (compactXPer w) :=
  ⟨fun j ↦ by simp only [compactXPer_apply, wrapPred_zero, wrapSucc_zero, hw.1 j],
   fun i ↦ by simp only [compactXPer_apply, hw.2 (wrapPred Nx i), hw.2 i, hw.2 (wrapSucc Nx i)]⟩
theorem compactXPer_eq_compactX_interior {w : GridFun Nx Ny} (hw : IsPeriodicGrid w)
    {i : Fin (Nx + 1)} (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 ≤ Nx) (j : Fin (Ny + 1)) :
    compactXPer w (i, j) = compactX w (i, j) := by
  rw [compactXPer_apply, compactX_apply_interior w hi1 hi2 j, wrapSucc_interior hi1 hi2,
    apply_wrapPred_interior (fun k ↦ w (k, j)) (hw.1 j) hi1]

/-- Periodic compact average operator `\mathcal{A}_{\kappa,y}` along `y`. -/
noncomputable def compactYPer (w : GridFun Nx Ny) : GridFun Nx Ny := fun p ↦
  (w (p.1, wrapPred Ny p.2) + 10 * w p + w (p.1, wrapSucc Ny p.2)) / 12
section
variable (r : ℝ) (w q : GridFun Nx Ny)
@[simp, grind =] theorem compactYPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) : compactYPer w p =
    (w (p.1, wrapPred Ny p.2) + 10 * w p + w (p.1, wrapSucc Ny p.2)) / 12 := by
  unfold compactYPer; rfl
@[simp] theorem compactYPer_zero : compactYPer (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem compactYPer_add : compactYPer (w + q) = compactYPer w + compactYPer q := by
  ext p; simp only [compactYPer_apply, Pi.add_apply]; ring
@[simp] theorem compactYPer_sub : compactYPer (w - q) = compactYPer w - compactYPer q := by
  ext p; simp only [compactYPer_apply, Pi.sub_apply]; ring
@[simp] theorem compactYPer_smul : compactYPer (r • w) = r • compactYPer w := by
  ext p; simp only [compactYPer_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem compactXPer_compactYPer_comm :
    compactXPer (compactYPer w) = compactYPer (compactXPer w) := by
  ext ⟨i, j⟩; simp only [compactXPer_apply, compactYPer_apply]; ring
end
theorem isPeriodicGrid_compactYPer {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (compactYPer w) :=
  ⟨fun j ↦ by simp only [compactYPer_apply, hw.1 (wrapPred Ny j), hw.1 j, hw.1 (wrapSucc Ny j)],
   fun i ↦ by simp only [compactYPer_apply, wrapPred_zero, wrapSucc_zero, hw.2 i]⟩
theorem compactYPer_eq_compactY_interior {w : GridFun Nx Ny} (hw : IsPeriodicGrid w)
    (i : Fin (Nx + 1)) {j : Fin (Ny + 1)} (hj1 : 1 ≤ j.1) (hj2 : j.1 + 1 ≤ Ny) :
    compactYPer w (i, j) = compactY w (i, j) := by
  rw [compactYPer_apply, compactY_apply_interior w i hj1 hj2, wrapSucc_interior hj1 hj2,
    apply_wrapPred_interior (fun k ↦ w (i, k)) (hw.2 i) hj1]

/-- Two-dimensional periodic compact average operator `\mathcal{A}_\kappa`. -/
noncomputable def compactOpPer (w : GridFun Nx Ny) : GridFun Nx Ny := compactXPer (compactYPer w)
section
variable (r : ℝ) (w q : GridFun Nx Ny)
theorem compactOpPer_def : compactOpPer w = compactXPer (compactYPer w) := by
  unfold compactOpPer; rfl
@[simp, grind =] theorem compactOpPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactOpPer w p = compactXPer (compactYPer w) p := by rw [compactOpPer_def]
theorem compactOpPer_eq_compactYPer_compactXPer :
    compactOpPer w = compactYPer (compactXPer w) := by
  rw [compactOpPer_def, compactXPer_compactYPer_comm]
@[simp] theorem compactOpPer_zero : compactOpPer (0 : GridFun Nx Ny) = 0 := by
  simp [compactOpPer_def]
@[simp] theorem compactOpPer_add : compactOpPer (w + q) = compactOpPer w + compactOpPer q := by
  simp [compactOpPer_def]
@[simp] theorem compactOpPer_sub : compactOpPer (w - q) = compactOpPer w - compactOpPer q := by
  simp [compactOpPer_def]
@[simp] theorem compactOpPer_smul : compactOpPer (r • w) = r • compactOpPer w := by
  simp [compactOpPer_def]
end
theorem isPeriodicGrid_compactOpPer {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (compactOpPer w) := isPeriodicGrid_compactXPer (isPeriodicGrid_compactYPer hw)

/-- Periodic compact Laplacian `\Lambda_\kappa`. -/
noncomputable def compactLaplacianPer (hx hy : ℝ) (w : GridFun Nx Ny) : GridFun Nx Ny :=
  compactXPer (diff2YPer hy w) + compactYPer (diff2XPer hx w)
section
variable (hx hy r : ℝ) (w q : GridFun Nx Ny)
theorem compactLaplacianPer_def :
    compactLaplacianPer hx hy w = compactXPer (diff2YPer hy w) + compactYPer (diff2XPer hx w) := by
  unfold compactLaplacianPer; rfl
@[simp, grind =] theorem compactLaplacianPer_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    compactLaplacianPer hx hy w p =
      compactXPer (diff2YPer hy w) p + compactYPer (diff2XPer hx w) p := by
  rw [compactLaplacianPer_def, Pi.add_apply]
@[simp] theorem compactLaplacianPer_zero :
    compactLaplacianPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [compactLaplacianPer_def]
@[simp] theorem compactLaplacianPer_add : compactLaplacianPer hx hy (w + q) =
    compactLaplacianPer hx hy w + compactLaplacianPer hx hy q := by
  simp only [compactLaplacianPer_def, diff2YPer_add, compactXPer_add, diff2XPer_add,
    compactYPer_add]; abel
@[simp] theorem compactLaplacianPer_sub : compactLaplacianPer hx hy (w - q) =
    compactLaplacianPer hx hy w - compactLaplacianPer hx hy q := by
  simp only [compactLaplacianPer_def, diff2YPer_sub, compactXPer_sub, diff2XPer_sub,
    compactYPer_sub]; abel
@[simp] theorem compactLaplacianPer_smul :
    compactLaplacianPer hx hy (r • w) = r • compactLaplacianPer hx hy w := by
  simp [compactLaplacianPer_def, smul_add]
end
theorem isPeriodicGrid_compactLaplacianPer (hx hy : ℝ) {w : GridFun Nx Ny}
    (hw : IsPeriodicGrid w) : IsPeriodicGrid (compactLaplacianPer hx hy w) :=
  isPeriodicGrid_add (isPeriodicGrid_compactXPer (isPeriodicGrid_diff2YPer hy hw))
    (isPeriodicGrid_compactYPer (isPeriodicGrid_diff2XPer hx hw))

end PeriodicOps

/-! ### 4. Discrete Inner Products, Norms, and `DiscreteL2Space` Bridges -/

section NormsAndBridges

open NumericalAnalysis (DiscreteL2Space)

variable {Nx Ny : ℕ}

/-- Discrete interior `L^2` inner product `(w, q)_\kappa` on `\omega_\kappa`. -/
noncomputable def innerH (hx hy : ℝ) (w q : GridFun Nx Ny) : ℝ :=
  hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
    w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
      q (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)
theorem innerH_def (hx hy : ℝ) (w q : GridFun Nx Ny) : innerH hx hy w q =
    hx * hy * ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
      w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
        q (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by unfold innerH; rfl

/-- One-dimensional trapezoidal weight: `1/2` at endpoints `0` and `N`, `1` in the interior. -/
noncomputable def trapWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i.1 = 0 ∨ i.1 = N then (1 / 2 : ℝ) else 1
@[simp, grind =] theorem trapWeight_apply (N : ℕ) (i : Fin (N + 1)) :
    trapWeight N i = if i.1 = 0 ∨ i.1 = N then (1 / 2 : ℝ) else 1 := by unfold trapWeight; rfl
theorem trapWeight_nonneg (N : ℕ) (i : Fin (N + 1)) : 0 ≤ trapWeight N i := by
  rw [trapWeight_apply]; split_ifs <;> norm_num
theorem trapWeight_le_one (N : ℕ) (i : Fin (N + 1)) : trapWeight N i ≤ 1 := by
  rw [trapWeight_apply]; split_ifs <;> norm_num

/-- Discrete trapezoidal inner product `\langle w, q \rangle_\kappa` on `\bar{\omega}_\kappa`. -/
noncomputable def innerTrapez (hx hy : ℝ) (w q : GridFun Nx Ny) : ℝ :=
  hx * hy * ∑ i : Fin (Nx + 1), ∑ j : Fin (Ny + 1),
    trapWeight Nx i * trapWeight Ny j * w (i, j) * q (i, j)
theorem innerTrapez_def (hx hy : ℝ) (w q : GridFun Nx Ny) : innerTrapez hx hy w q =
    hx * hy * ∑ i : Fin (Nx + 1), ∑ j : Fin (Ny + 1),
      trapWeight Nx i * trapWeight Ny j * w (i, j) * q (i, j) := by unfold innerTrapez; rfl

/-- Discrete interior `L^2` norm `\|w\|_\kappa = \sqrt{(w, w)_\kappa}`. -/
noncomputable def normH (hx hy : ℝ) (w : GridFun Nx Ny) : ℝ := Real.sqrt (innerH hx hy w w)
theorem normH_def (hx hy : ℝ) (w : GridFun Nx Ny) :
    normH hx hy w = Real.sqrt (innerH hx hy w w) := by unfold normH; rfl

/-- Discrete trapezoidal norm `\interleave w \interleave_\kappa`. -/
noncomputable def normTrapez (hx hy : ℝ) (w : GridFun Nx Ny) : ℝ :=
  Real.sqrt (innerTrapez hx hy w w)
theorem normTrapez_def (hx hy : ℝ) (w : GridFun Nx Ny) :
    normTrapez hx hy w = Real.sqrt (innerTrapez hx hy w w) := by unfold normTrapez; rfl

/-- Discrete compact operator norm `\|w\|_{\mathcal{A},\kappa}`. -/
noncomputable def normA (hx hy : ℝ) (w : GridFun Nx Ny) : ℝ :=
  Real.sqrt (innerH hx hy (compactOp w) w)
theorem normA_def (hx hy : ℝ) (w : GridFun Nx Ny) :
    normA hx hy w = Real.sqrt (innerH hx hy (compactOp w) w) := by unfold normA; rfl

/-- Discrete maximum norm `\|w\|_{\kappa,\infty} = \max_{p} |w_p|`. -/
noncomputable def normInf (w : GridFun Nx Ny) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |w p|)
theorem normInf_def (w : GridFun Nx Ny) :
    normInf w = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |w p|) := by unfold normInf; rfl

/-- Periodic discrete `L^2` inner product `(w, q)_\kappa` over `1 ≤ i ≤ Nx, 1 ≤ j ≤ Ny`. -/
noncomputable def innerPer (hx hy : ℝ) (w q : GridFun Nx Ny) : ℝ :=
  hx * hy * ∑ p : Fin Nx × Fin Ny,
    w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
      q (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)
theorem innerPer_def (hx hy : ℝ) (w q : GridFun Nx Ny) : innerPer hx hy w q =
    hx * hy * ∑ p : Fin Nx × Fin Ny,
      w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
        q (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by unfold innerPer; rfl

/-- Periodic discrete `L^2` norm `\|w\|_\kappa = \sqrt{(w, w)_\kappa}`. -/
noncomputable def normPer (hx hy : ℝ) (w : GridFun Nx Ny) : ℝ := Real.sqrt (innerPer hx hy w w)
theorem normPer_def (hx hy : ℝ) (w : GridFun Nx Ny) :
    normPer hx hy w = Real.sqrt (innerPer hx hy w w) := by unfold normPer; rfl

/-- Periodic discrete compact norm `\|w\|_{\mathcal{A},\kappa}`. -/
noncomputable def normAPer (hx hy : ℝ) (w : GridFun Nx Ny) : ℝ :=
  Real.sqrt (innerPer hx hy (compactOpPer w) w)
theorem normAPer_def (hx hy : ℝ) (w : GridFun Nx Ny) :
    normAPer hx hy w = Real.sqrt (innerPer hx hy (compactOpPer w) w) := by unfold normAPer; rfl

/-- Embed interior nodes `(i + 1, j + 1)` into `DiscreteL2Space`. -/
noncomputable def toInteriorL2 (hx hy : ℝ) (w : GridFun Nx Ny) :
    DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy) :=
  ⟨fun p ↦ w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)⟩

/-- Extend an element of interior `DiscreteL2Space` by `0` on `\partial\omega_\kappa`. -/
noncomputable def fromInteriorL2 (hx hy : ℝ)
    (v : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy)) : GridFun Nx Ny := fun p ↦
  if h : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx ∧ 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
    v (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩)
  else 0

section
variable (hx hy r : ℝ) (w q : GridFun Nx Ny)
variable (u v : DiscreteL2Space (Fin (Nx - 1) × Fin (Ny - 1)) (hx * hy))
@[simp, grind =] theorem toInteriorL2_apply (p : Fin (Nx - 1) × Fin (Ny - 1)) :
    toInteriorL2 hx hy w p = w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by
  unfold toInteriorL2; exact DiscreteL2Space.mk_apply _ p
@[simp, grind =] theorem fromInteriorL2_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    fromInteriorL2 hx hy v p =
      if h : 1 ≤ p.1.1 ∧ p.1.1 + 1 ≤ Nx ∧ 1 ≤ p.2.1 ∧ p.2.1 + 1 ≤ Ny then
        v (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩)
      else 0 := by unfold fromInteriorL2; rfl
theorem isZeroBoundary_fromInteriorL2 : IsZeroBoundary (fromInteriorL2 hx hy v) := fun p hp ↦ by
  rw [fromInteriorL2_apply, dite_eq_right_iff]; intro h; omega
@[simp] theorem toInteriorL2_fromInteriorL2 : toInteriorL2 hx hy (fromInteriorL2 hx hy v) = v := by
  ext ⟨i, j⟩; rw [toInteriorL2_apply, fromInteriorL2_apply]; split_ifs with h
  · exact congrArg v (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
  · exfalso; exact h ⟨by simp, by dsimp; omega, by simp, by dsimp; omega⟩
theorem fromInteriorL2_toInteriorL2 {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    fromInteriorL2 hx hy (toInteriorL2 hx hy w) = w := by
  ext p; rw [fromInteriorL2_apply]; split_ifs with hp
  · rw [toInteriorL2_apply]; congr 1; ext <;> dsimp <;> omega
  · exact (hw p (by omega)).symm
@[simp] theorem toInteriorL2_zero : toInteriorL2 hx hy (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem toInteriorL2_add :
    toInteriorL2 hx hy (w + q) = toInteriorL2 hx hy w + toInteriorL2 hx hy q := by ext p; simp
@[simp] theorem toInteriorL2_sub :
    toInteriorL2 hx hy (w - q) = toInteriorL2 hx hy w - toInteriorL2 hx hy q := by ext p; simp
@[simp] theorem toInteriorL2_smul :
    toInteriorL2 hx hy (r • w) = r • toInteriorL2 hx hy w := by ext p; simp
@[simp] theorem fromInteriorL2_zero :
    fromInteriorL2 (Nx := Nx) (Ny := Ny) hx hy 0 = 0 := by
  ext p; rw [fromInteriorL2_apply]; split_ifs <;> simp
@[simp] theorem fromInteriorL2_add :
    fromInteriorL2 hx hy (u + v) = fromInteriorL2 hx hy u + fromInteriorL2 hx hy v := by
  ext p; simp only [Pi.add_apply, fromInteriorL2_apply]; split_ifs <;> simp
@[simp] theorem fromInteriorL2_sub :
    fromInteriorL2 hx hy (u - v) = fromInteriorL2 hx hy u - fromInteriorL2 hx hy v := by
  ext p; simp only [Pi.sub_apply, fromInteriorL2_apply]; split_ifs <;> simp
@[simp] theorem fromInteriorL2_smul :
    fromInteriorL2 hx hy (r • u) = r • fromInteriorL2 hx hy u := by
  ext p; simp only [Pi.smul_apply, smul_eq_mul, fromInteriorL2_apply]; split_ifs <;> simp
theorem inner_toInteriorL2_eq_innerH [Fact (0 < hx * hy)] :
    ⟪toInteriorL2 hx hy w, toInteriorL2 hx hy q⟫_ℝ = innerH hx hy w q := by
  rw [DiscreteL2Space.inner_eq_sum, innerH_def]; simp only [toInteriorL2_apply]
theorem norm_toInteriorL2_eq_normH [Fact (0 < hx * hy)] :
    ‖toInteriorL2 hx hy w‖ = normH hx hy w := by
  rw [normH_def, ← inner_toInteriorL2_eq_innerH hx hy w w, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
end

/-- Embed periodic nodes `(i + 1, j + 1)` into `DiscreteL2Space`. -/
noncomputable def toPeriodicL2 (hx hy : ℝ) (w : GridFun Nx Ny) :
    DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy) :=
  ⟨fun p ↦ w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)⟩

/-- Extend an element of periodic `DiscreteL2Space` to `GridFun Nx Ny` wrapping `0` to `last`. -/
noncomputable def fromPeriodicL2 (hx hy : ℝ) [NeZero Nx] [NeZero Ny]
    (v : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy)) : GridFun Nx Ny := fun p ↦
  v (⟨if p.1.1 = 0 then Nx - 1 else p.1.1 - 1, have := NeZero.pos Nx; by split_ifs <;> omega⟩,
     ⟨if p.2.1 = 0 then Ny - 1 else p.2.1 - 1, have := NeZero.pos Ny; by split_ifs <;> omega⟩)

section
variable (hx hy r : ℝ) (w q : GridFun Nx Ny)
variable (u v : DiscreteL2Space (Fin Nx × Fin Ny) (hx * hy))
@[simp, grind =] theorem toPeriodicL2_apply (p : Fin Nx × Fin Ny) :
    toPeriodicL2 hx hy w p = w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) := by
  unfold toPeriodicL2; exact DiscreteL2Space.mk_apply _ p
@[simp] theorem toPeriodicL2_zero : toPeriodicL2 hx hy (0 : GridFun Nx Ny) = 0 := by ext p; simp
@[simp] theorem toPeriodicL2_add :
    toPeriodicL2 hx hy (w + q) = toPeriodicL2 hx hy w + toPeriodicL2 hx hy q := by ext p; simp
@[simp] theorem toPeriodicL2_sub :
    toPeriodicL2 hx hy (w - q) = toPeriodicL2 hx hy w - toPeriodicL2 hx hy q := by ext p; simp
@[simp] theorem toPeriodicL2_smul :
    toPeriodicL2 hx hy (r • w) = r • toPeriodicL2 hx hy w := by ext p; simp
theorem inner_toPeriodicL2_eq_innerPer [Fact (0 < hx * hy)] :
    ⟪toPeriodicL2 hx hy w, toPeriodicL2 hx hy q⟫_ℝ = innerPer hx hy w q := by
  rw [DiscreteL2Space.inner_eq_sum, innerPer_def]; simp only [toPeriodicL2_apply]
theorem norm_toPeriodicL2_eq_normPer [Fact (0 < hx * hy)] :
    ‖toPeriodicL2 hx hy w‖ = normPer hx hy w := by
  rw [normPer_def, ← inner_toPeriodicL2_eq_innerPer hx hy w w, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
variable [NeZero Nx] [NeZero Ny]
@[simp, grind =] theorem fromPeriodicL2_apply (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    fromPeriodicL2 hx hy v p =
      v (⟨if p.1.1 = 0 then Nx - 1 else p.1.1 - 1, have := NeZero.pos Nx; by split_ifs <;> omega⟩,
         ⟨if p.2.1 = 0 then Ny - 1 else p.2.1 - 1,
            have := NeZero.pos Ny; by split_ifs <;> omega⟩) := by unfold fromPeriodicL2; rfl
theorem isPeriodicGrid_fromPeriodicL2 : IsPeriodicGrid (fromPeriodicL2 hx hy v) :=
  ⟨fun _ ↦ by
      simp only [fromPeriodicL2_apply, Fin.val_zero, ↓reduceIte, Fin.val_last, NeZero.ne Nx],
   fun _ ↦ by
      simp only [fromPeriodicL2_apply, Fin.val_zero, ↓reduceIte, Fin.val_last, NeZero.ne Ny]⟩
@[simp] theorem toPeriodicL2_fromPeriodicL2 : toPeriodicL2 hx hy (fromPeriodicL2 hx hy v) = v := by
  ext p; rw [toPeriodicL2_apply, fromPeriodicL2_apply]
  exact congrArg v (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
theorem fromPeriodicL2_toPeriodicL2 {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    fromPeriodicL2 hx hy (toPeriodicL2 hx hy w) = w := by
  ext ⟨i, j⟩; rw [fromPeriodicL2_apply, toPeriodicL2_apply]
  have hNx := NeZero.pos Nx; have hNy := NeZero.pos Ny
  have hi : (⟨(if i.1 = 0 then Nx - 1 else i.1 - 1) + 1, by split_ifs <;> omega⟩ : Fin (Nx + 1)) =
      if i.1 = 0 then Fin.last Nx else i := by split_ifs <;> ext <;> simp [Fin.val_last] <;> omega
  have hj : (⟨(if j.1 = 0 then Ny - 1 else j.1 - 1) + 1, by split_ifs <;> omega⟩ : Fin (Ny + 1)) =
      if j.1 = 0 then Fin.last Ny else j := by split_ifs <;> ext <;> simp [Fin.val_last] <;> omega
  rw [hi, hj]; by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · rw [show i = 0 from Fin.ext hi0, show j = 0 from Fin.ext hj0]; simp [hw.1 0, hw.2 (Fin.last Nx)]
  · rw [show i = 0 from Fin.ext hi0]; simp [hj0, hw.1 j]
  · rw [show j = 0 from Fin.ext hj0]; simp [hi0, hw.2 i]
  · simp [hi0, hj0]
@[simp] theorem fromPeriodicL2_zero :
    fromPeriodicL2 (Nx := Nx) (Ny := Ny) hx hy 0 = 0 := by ext p; simp [fromPeriodicL2_apply]
@[simp] theorem fromPeriodicL2_add :
    fromPeriodicL2 hx hy (u + v) = fromPeriodicL2 hx hy u + fromPeriodicL2 hx hy v := by
  ext p; simp [fromPeriodicL2_apply]
@[simp] theorem fromPeriodicL2_sub :
    fromPeriodicL2 hx hy (u - v) = fromPeriodicL2 hx hy u - fromPeriodicL2 hx hy v := by
  ext p; simp [fromPeriodicL2_apply]
@[simp] theorem fromPeriodicL2_smul :
    fromPeriodicL2 hx hy (r • u) = r • fromPeriodicL2 hx hy u := by
  ext p; simp [fromPeriodicL2_apply]
end

end NormsAndBridges

end Papers.arxiv_2310_09599
