module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutian Tao, Eftychios Sifakis, "A Symmetric
   Multigrid-Preconditioned Krylov Subspace Solver for Stokes Equations", arXiv:2312.10615,
   https://arxiv.org/abs/2312.10615, DOI: https://doi.org/10.1016/j.camwa.2024.08.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Staggered MAC Domain, Coarsening, and DOF Partition

This module formalizes the marker-and-cell (MAC) staggered finite difference grid, cell-based
domain classification, multigrid cell-label coarsening, boundary/interior degree-of-freedom
partition $V_1 \sqcup V_2$, 2D staggered differential operators and their interior commutation
identities, and 2D multigrid restriction stencils under standard Lean axioms.

## Main declarations

- `CellLabel`, `DofStatus`, `CellIdx`, `FaceIdx`, `GridDof`: discrete MAC cell labels
  (`dirichlet`, `exterior`, `interior`), variable classifications (`dirichlet`, `active`,
  `inactive`), cell indices $\mathbb{Z}^d$, and face indices.
- `pressureStatus`, `velocityStatus`, `dofStatus`: classification of pressure variables at cell
  centers and velocity variables at cell faces from cell labels.
- `fineChildCell`, `coarsenCellLabel`, `coarsenCellLabel_channel_closing`: $2^d$-to-1 cell
  coarsening rule and the 1-cell channel closing phenomenon where a coarse cell containing any
  Dirichlet fine cell becomes Dirichlet even when sibling cells are interior.
- `isBoundaryProximalCell`, `isBoundaryDof`, `isInteriorDof`, `active_mem_V1_or_V2`,
  `not_isBoundaryDof_and_isInteriorDof`: partition of active degrees of freedom into
  boundary-proximal set $V_1$ (smoothed by symmetric Vanka) and interior set $V_2$ (smoothed by
  symmetric distributive relaxation).
- `macGradX`, `macGradY`, `macDiv`, `macLaplacian2D`, `macDiv_macGrad`,
  `macLaplacian2D_macGradX`, `macLaplacian2D_macGradY`: 2D MAC staggered gradient, divergence, and
  5-point Laplacian operators together with their exact interior discrete commutation identities
  $\nabla \cdot^h \nabla^h = \Delta^h$ and $\Delta^h \nabla^h = \nabla^h \Delta^h$.
- `macRestrictP2D`, `macRestrictU2D`, `macRestrictV2D`, `macRestrictP2D_const`,
  `macRestrictU2D_const`, `macRestrictV2D_const`: 2D MAC restriction stencils for cell-centered
  pressure and face-centered velocity components and their partition-of-unity properties.

## Source correspondence

- `MGPSQMR.tex`, Section 2, Eq. (2),
  Fig. 1, Fig. 2, and Fig. 3:
  2D/3D MAC staggered grid layout and restriction/prolongation stencils.
- `MGPSQMR.tex`, Section 3.1, Eq. (6): discrete commutation $\nabla\cdot^h\nabla^h = \Delta^h$ and
  $\Delta^h\nabla^h = \nabla^h\Delta^h$ in the interior region.
- `MGPSQMR.tex`, Section 3.3 and Section 5, Fig. 5: cell-based domain classification,
  coarsening rule, and $V_1 \sqcup V_2$ partition of degrees of freedom.
- `MGPSQMR.tex`, Section 6.1.3: closing of 1-cell-wide interior
  channels upon coarsening (`coarsenCellLabel_channel_closing`).
- Primary source identifier: `arXiv:2312.10615` (`v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10615

/-! ### Cell Labels, Grid Indices, and Variable Status Classification -/

/-- Discrete cell label in the staggered MAC domain representation:
Dirichlet boundary cell (`dirichlet`), exterior inactive cell (`exterior`), or fluid interior
cell (`interior`). -/
inductive CellLabel where
  | dirichlet
  | exterior
  | interior
  deriving DecidableEq, Repr

/-- Status of a pressure or velocity variable induced by adjacent cell labels:
fixed Dirichlet boundary value (`dirichlet`), active degree of freedom solved in the linear
system (`active`), or inactive variable excluded from the solve (`inactive`). -/
inductive DofStatus where
  | dirichlet
  | active
  | inactive
  deriving DecidableEq, Repr

/-- Cell index in a $d$-dimensional Cartesian staggered MAC grid $\mathbb{Z}^d$. -/
abbrev CellIdx (d : ℕ) := Fin d → ℤ

/-- Face index `(a, c)` in a $d$-dimensional Cartesian staggered MAC grid, representing the lower
face of cell `c` orthogonal to coordinate axis `a`, separating `c - Pi.single a 1` and `c`. -/
abbrev FaceIdx (d : ℕ) := Fin d × (Fin d → ℤ)

/-- Degree-of-freedom index on a $d$-dimensional staggered MAC grid: either a cell-centered
pressure variable or a face-centered velocity variable. -/
inductive GridDof (d : ℕ) where
  | pressure (c : CellIdx d)
  | velocity (f : FaceIdx d)
  deriving DecidableEq

/-- Status of a cell-centered pressure variable at cell `c`: active iff `c` is an interior cell,
and inactive otherwise. -/
def pressureStatus {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) : DofStatus :=
  match label c with
  | .interior => .active
  | _ => .inactive

/-- Unapplied definitional equation for `pressureStatus`. -/
theorem pressureStatus_def {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    pressureStatus label c =
      match label c with
      | .interior => .active
      | _ => .inactive := by
  unfold pressureStatus
  rfl

/-- A cell-centered pressure variable is active iff the cell is labeled `.interior`. -/
@[simp]
theorem pressureStatus_eq_active_iff {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    pressureStatus label c = .active ↔ label c = .interior := by
  cases h : label c <;> simp [pressureStatus, h]

/-- A cell-centered pressure variable is inactive iff the cell is not labeled `.interior`. -/
@[simp]
theorem pressureStatus_eq_inactive_iff {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    pressureStatus label c = .inactive ↔ label c ≠ .interior := by
  cases h : label c <;> simp [pressureStatus, h]

/-- A cell-centered pressure variable is never classified as `.dirichlet`. -/
@[simp]
theorem pressureStatus_ne_dirichlet {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    pressureStatus label c ≠ .dirichlet := by
  cases h : label c <;> simp [pressureStatus, h]

/-- Status of a face-centered velocity variable at `f = (a, c)` separating `c - Pi.single a 1`
and `c`: Dirichlet if either incident cell is Dirichlet, active if neither is Dirichlet and at
least one is interior (covering both interior-interior and interior-exterior Neumann faces), and
inactive if both incident cells are exterior. -/
def velocityStatus {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) : DofStatus :=
  let l₁ := label (f.2 - Pi.single f.1 1)
  let l₂ := label f.2
  if l₁ = .dirichlet ∨ l₂ = .dirichlet then .dirichlet
  else if l₁ = .interior ∨ l₂ = .interior then .active
  else .inactive

/-- Unapplied definitional equation for `velocityStatus`. -/
theorem velocityStatus_def {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    velocityStatus label f =
      let l₁ := label (f.2 - Pi.single f.1 1)
      let l₂ := label f.2
      if l₁ = .dirichlet ∨ l₂ = .dirichlet then .dirichlet
      else if l₁ = .interior ∨ l₂ = .interior then .active
      else .inactive := by
  unfold velocityStatus
  rfl

/-- A face velocity is classified as `.dirichlet` iff at least one of its two incident cells is
labeled `.dirichlet`. -/
@[simp]
theorem velocityStatus_eq_dirichlet_iff {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    velocityStatus label f = .dirichlet ↔
      label (f.2 - Pi.single f.1 1) = .dirichlet ∨ label f.2 = .dirichlet := by
  unfold velocityStatus
  dsimp only
  cases h₁ : label (f.2 - Pi.single f.1 1) <;> cases h₂ : label f.2 <;> simp

/-- A face velocity is classified as `.active` iff neither incident cell is `.dirichlet` and at
least one incident cell is `.interior`. -/
@[simp]
theorem velocityStatus_eq_active_iff {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    velocityStatus label f = .active ↔
      (label (f.2 - Pi.single f.1 1) ≠ .dirichlet ∧ label f.2 ≠ .dirichlet) ∧
        (label (f.2 - Pi.single f.1 1) = .interior ∨ label f.2 = .interior) := by
  unfold velocityStatus
  dsimp only
  cases h₁ : label (f.2 - Pi.single f.1 1) <;> cases h₂ : label f.2 <;> simp

/-- A face velocity is classified as `.inactive` iff both incident cells are `.exterior`. -/
@[simp]
theorem velocityStatus_eq_inactive_iff {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    velocityStatus label f = .inactive ↔
      label (f.2 - Pi.single f.1 1) = .exterior ∧ label f.2 = .exterior := by
  unfold velocityStatus
  dsimp only
  cases h₁ : label (f.2 - Pi.single f.1 1) <;> cases h₂ : label f.2 <;> simp

/-- Every face between two `.interior` cells has an active velocity variable. -/
theorem velocityStatus_active_of_interior_interior {d : ℕ} (label : CellIdx d → CellLabel)
    (f : FaceIdx d) (h₁ : label (f.2 - Pi.single f.1 1) = .interior)
    (h₂ : label f.2 = .interior) :
    velocityStatus label f = .active := by
  simp [h₁, h₂]

/-- Every Neumann face separating one `.interior` cell and one `.exterior` cell has an active
velocity variable. -/
theorem velocityStatus_active_of_interior_exterior {d : ℕ} (label : CellIdx d → CellLabel)
    (f : FaceIdx d)
    (hIE : (label (f.2 - Pi.single f.1 1) = .interior ∧ label f.2 = .exterior) ∨
      (label (f.2 - Pi.single f.1 1) = .exterior ∧ label f.2 = .interior)) :
    velocityStatus label f = .active := by
  rcases hIE with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

/-- Classification of a general grid degree of freedom (cell pressure or face velocity). -/
def dofStatus {d : ℕ} (label : CellIdx d → CellLabel) : GridDof d → DofStatus
  | .pressure c => pressureStatus label c
  | .velocity f => velocityStatus label f

/-- Unapplied definitional equation for `dofStatus`. -/
theorem dofStatus_def {d : ℕ} (label : CellIdx d → CellLabel) :
    dofStatus label = fun
      | .pressure c => pressureStatus label c
      | .velocity f => velocityStatus label f := by
  unfold dofStatus
  rfl

/-- Evaluation of `dofStatus` on a pressure variable. -/
@[simp]
theorem dofStatus_pressure {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    dofStatus label (.pressure c) = pressureStatus label c := by
  unfold dofStatus
  rfl

/-- Evaluation of `dofStatus` on a velocity variable. -/
@[simp]
theorem dofStatus_velocity {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    dofStatus label (.velocity f) = velocityStatus label f := by
  unfold dofStatus
  rfl

/-! ### Multigrid Cell-Label Coarsening and 1-Cell Channel Closing -/

/-- Fine child cell indexed by binary offset `δ : Fin d → Fin 2` inside coarse cell `C`. -/
def fineChildCell {d : ℕ} (C : CellIdx d) (δ : Fin d → Fin 2) : CellIdx d :=
  fun a ↦ 2 * C a + (δ a : ℤ)

/-- Unapplied definitional equation for `fineChildCell`. -/
theorem fineChildCell_def {d : ℕ} (C : CellIdx d) (δ : Fin d → Fin 2) :
    fineChildCell C δ = fun a ↦ 2 * C a + (δ a : ℤ) := by
  unfold fineChildCell
  rfl

/-- Coordinatewise evaluation of `fineChildCell`. -/
@[simp]
theorem fineChildCell_apply {d : ℕ} (C : CellIdx d) (δ : Fin d → Fin 2) (a : Fin d) :
    fineChildCell C δ a = 2 * C a + (δ a : ℤ) := by
  unfold fineChildCell
  rfl

/-- Distinct `(C, δ)` pairs index disjoint fine cells. -/
theorem fineChildCell_injective {d : ℕ} {C₁ C₂ : CellIdx d} {δ₁ δ₂ : Fin d → Fin 2}
    (h : fineChildCell C₁ δ₁ = fineChildCell C₂ δ₂) :
    C₁ = C₂ ∧ δ₁ = δ₂ := by
  refine ⟨funext fun a ↦ ?_, funext fun a ↦ ?_⟩
  · have ha := congrFun h a
    simp only [fineChildCell_apply] at ha
    have h1 := (δ₁ a).isLt
    have h2 := (δ₂ a).isLt
    omega
  · have ha := congrFun h a
    simp only [fineChildCell_apply] at ha
    have h1 := (δ₁ a).isLt
    have h2 := (δ₂ a).isLt
    ext
    omega

/-- Multigrid coarsening rule for cell labels: a coarse cell `C` is labeled `.dirichlet` if any
enclosed fine child cell is `.dirichlet`, otherwise `.interior` if any enclosed fine child cell
is `.interior`, and `.exterior` if all $2^d$ enclosed fine child cells are `.exterior`. -/
def coarsenCellLabel {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d) :
    CellLabel :=
  if ∃ δ, label (fineChildCell C δ) = .dirichlet then .dirichlet
  else if ∃ δ, label (fineChildCell C δ) = .interior then .interior
  else .exterior

/-- Unapplied definitional equation for `coarsenCellLabel`. -/
theorem coarsenCellLabel_def {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d) :
    coarsenCellLabel label C =
      if ∃ δ, label (fineChildCell C δ) = .dirichlet then .dirichlet
      else if ∃ δ, label (fineChildCell C δ) = .interior then .interior
      else .exterior := by
  unfold coarsenCellLabel
  rfl

/-- A coarsened cell is `.dirichlet` iff at least one of its $2^d$ fine children is `.dirichlet`. -/
@[simp]
theorem coarsenCellLabel_eq_dirichlet_iff {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d) :
    coarsenCellLabel label C = .dirichlet ↔ ∃ δ, label (fineChildCell C δ) = .dirichlet := by
  unfold coarsenCellLabel
  split_ifs with h1 h2 <;> simp_all

/-- A coarsened cell is `.interior` iff none of its fine children is `.dirichlet` and at least one
fine child is `.interior`. -/
@[simp]
theorem coarsenCellLabel_eq_interior_iff {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d) :
    coarsenCellLabel label C = .interior ↔
      (∀ δ, label (fineChildCell C δ) ≠ .dirichlet) ∧
        ∃ δ, label (fineChildCell C δ) = .interior := by
  unfold coarsenCellLabel
  split_ifs with h1 h2 <;> simp_all

/-- A coarsened cell is `.exterior` iff every one of its $2^d$ fine children is `.exterior`. -/
@[simp]
theorem coarsenCellLabel_eq_exterior_iff {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d) :
    coarsenCellLabel label C = .exterior ↔ ∀ δ, label (fineChildCell C δ) = .exterior := by
  unfold coarsenCellLabel
  split_ifs with h1 h2
  · simp only [false_iff, not_forall]
    rcases h1 with ⟨δ, hδ⟩
    exact ⟨δ, by simp [hδ]⟩
  · simp only [false_iff, not_forall]
    rcases h2 with ⟨δ, hδ⟩
    exact ⟨δ, by simp [hδ]⟩
  · simp only [true_iff]
    intro δ
    cases hδ : label (fineChildCell C δ)
    · exact False.elim (h1 ⟨δ, hδ⟩)
    · rfl
    · exact False.elim (h2 ⟨δ, hδ⟩)

/-- If all $2^d$ fine children of `C` are `.dirichlet`, then
`coarsenCellLabel label C = .dirichlet`. -/
theorem coarsenCellLabel_of_forall_dirichlet {d : ℕ} (label : CellIdx d → CellLabel)
    (C : CellIdx d) (h : ∀ δ, label (fineChildCell C δ) = .dirichlet) :
    coarsenCellLabel label C = .dirichlet :=
  (coarsenCellLabel_eq_dirichlet_iff label C).mpr ⟨fun _ ↦ 0, h _⟩

/-- If all $2^d$ fine children of `C` are `.interior`, then
`coarsenCellLabel label C = .interior`. -/
theorem coarsenCellLabel_of_forall_interior {d : ℕ} (label : CellIdx d → CellLabel)
    (C : CellIdx d) (h : ∀ δ, label (fineChildCell C δ) = .interior) :
    coarsenCellLabel label C = .interior := by
  rw [coarsenCellLabel_eq_interior_iff]
  refine ⟨fun δ ↦ by simp [h δ], ⟨fun _ ↦ 0, h _⟩⟩

/-- If all $2^d$ fine children of `C` are `.exterior`, then
`coarsenCellLabel label C = .exterior`. -/
theorem coarsenCellLabel_of_forall_exterior {d : ℕ} (label : CellIdx d → CellLabel)
    (C : CellIdx d) (h : ∀ δ, label (fineChildCell C δ) = .exterior) :
    coarsenCellLabel label C = .exterior :=
  (coarsenCellLabel_eq_exterior_iff label C).mpr h

/-- Uniform-block preservation: if every fine child of `C` has label `l`, then the coarsened
cell `C` retains label `l`. -/
theorem coarsenCellLabel_const {d : ℕ} (label : CellIdx d → CellLabel) (C : CellIdx d)
    (l : CellLabel) (h : ∀ δ, label (fineChildCell C δ) = l) :
    coarsenCellLabel label C = l := by
  cases l
  · exact coarsenCellLabel_of_forall_dirichlet label C h
  · exact coarsenCellLabel_of_forall_exterior label C h
  · exact coarsenCellLabel_of_forall_interior label C h

/-- If any fine child of `C` is `.dirichlet`, the coarsened cell `C` is `.dirichlet`. -/
theorem coarsenCellLabel_eq_dirichlet_of_child {d : ℕ} (label : CellIdx d → CellLabel)
    (C : CellIdx d) (δ : Fin d → Fin 2)
    (hDir : label (fineChildCell C δ) = .dirichlet) :
    coarsenCellLabel label C = .dirichlet :=
  (coarsenCellLabel_eq_dirichlet_iff label C).mpr ⟨δ, hDir⟩

/-- **1-cell channel closing theorem** (Section 6.1.3): along a 1-cell-wide interior fluid strip
`c a = 0` bounded by Dirichlet walls (`c a ≠ 0`), every coarse cell `C` with `C a = 0` encloses
both an `.interior` fine child (`δ a = 0`) and a `.dirichlet` fine child (`δ a = 1`), and
coarsens to `.dirichlet`, closing the channel on the coarse grid. -/
theorem coarsenCellLabel_channel_closing {d : ℕ} (a : Fin d) (C : CellIdx d) (hCa : C a = 0) :
    let label : CellIdx d → CellLabel := fun c ↦ if c a = 0 then .interior else .dirichlet
    (∃ δ, label (fineChildCell C δ) = .interior) ∧
      (∃ δ, label (fineChildCell C δ) = .dirichlet) ∧
      coarsenCellLabel label C = .dirichlet := by
  dsimp only
  refine ⟨⟨fun _ ↦ 0, ?_⟩, ⟨fun _ ↦ 1, ?_⟩, ?_⟩
  · simp [hCa]
  · simp [hCa]
  · exact coarsenCellLabel_eq_dirichlet_of_child _ C (fun _ ↦ 1) (by simp [hCa])

/-! ### Boundary vs. Interior DOF Partition $V_1 \sqcup V_2$ -/

/-- A cell `c` is boundary-proximal if `c` itself or at least one axis-adjacent neighbor
`c ± Pi.single a 1` is not labeled `.interior`. -/
def isBoundaryProximalCell {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) : Prop :=
  label c ≠ .interior ∨
    ∃ a : Fin d, label (c + Pi.single a 1) ≠ .interior ∨ label (c - Pi.single a 1) ≠ .interior

/-- Unapplied definitional equation for `isBoundaryProximalCell`. -/
theorem isBoundaryProximalCell_def {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    isBoundaryProximalCell label c =
      (label c ≠ .interior ∨
        ∃ a : Fin d,
          label (c + Pi.single a 1) ≠ .interior ∨ label (c - Pi.single a 1) ≠ .interior) := by
  unfold isBoundaryProximalCell
  rfl

/-- Characterization of non-boundary-proximal cells: `c` and all of its axis-adjacent neighbors
are labeled `.interior`. -/
theorem not_isBoundaryProximalCell_iff {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    ¬ isBoundaryProximalCell label c ↔
      label c = .interior ∧
        ∀ a : Fin d,
          label (c + Pi.single a 1) = .interior ∧ label (c - Pi.single a 1) = .interior := by
  unfold isBoundaryProximalCell
  push Not
  rfl

/-- Boundary degree-of-freedom set $V_1$ (smoothed by symmetric Vanka relaxation): active degrees
of freedom incident to at least one boundary-proximal cell. -/
def isBoundaryDof {d : ℕ} (label : CellIdx d → CellLabel) (dof : GridDof d) : Prop :=
  dofStatus label dof = .active ∧
    match dof with
    | .pressure c => isBoundaryProximalCell label c
    | .velocity f =>
        isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∨
          isBoundaryProximalCell label f.2

/-- Unapplied definitional equation for `isBoundaryDof`. -/
theorem isBoundaryDof_def {d : ℕ} (label : CellIdx d → CellLabel) (dof : GridDof d) :
    isBoundaryDof label dof =
      (dofStatus label dof = .active ∧
        match dof with
        | .pressure c => isBoundaryProximalCell label c
        | .velocity f =>
            isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∨
              isBoundaryProximalCell label f.2) := by
  unfold isBoundaryDof
  rfl

/-- Membership of a pressure variable in $V_1$. -/
@[simp]
theorem isBoundaryDof_pressure_iff {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    isBoundaryDof label (.pressure c) ↔
      label c = .interior ∧ isBoundaryProximalCell label c := by
  simp [isBoundaryDof]

/-- Membership of a velocity variable in $V_1$. -/
@[simp]
theorem isBoundaryDof_velocity_iff {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    isBoundaryDof label (.velocity f) ↔
      velocityStatus label f = .active ∧
        (isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∨
          isBoundaryProximalCell label f.2) := by
  simp [isBoundaryDof]

/-- Interior degree-of-freedom set $V_2$ (smoothed by symmetric distributive relaxation): active
degrees of freedom whose incident cells are all non-boundary-proximal. -/
def isInteriorDof {d : ℕ} (label : CellIdx d → CellLabel) (dof : GridDof d) : Prop :=
  dofStatus label dof = .active ∧
    match dof with
    | .pressure c => ¬ isBoundaryProximalCell label c
    | .velocity f =>
        ¬ isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∧
          ¬ isBoundaryProximalCell label f.2

/-- Unapplied definitional equation for `isInteriorDof`. -/
theorem isInteriorDof_def {d : ℕ} (label : CellIdx d → CellLabel) (dof : GridDof d) :
    isInteriorDof label dof =
      (dofStatus label dof = .active ∧
        match dof with
        | .pressure c => ¬ isBoundaryProximalCell label c
        | .velocity f =>
            ¬ isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∧
              ¬ isBoundaryProximalCell label f.2) := by
  unfold isInteriorDof
  rfl

/-- Membership of a pressure variable in $V_2$. -/
@[simp]
theorem isInteriorDof_pressure_iff {d : ℕ} (label : CellIdx d → CellLabel) (c : CellIdx d) :
    isInteriorDof label (.pressure c) ↔
      label c = .interior ∧ ¬ isBoundaryProximalCell label c := by
  simp [isInteriorDof]

/-- Membership of a velocity variable in $V_2$. -/
@[simp]
theorem isInteriorDof_velocity_iff {d : ℕ} (label : CellIdx d → CellLabel) (f : FaceIdx d) :
    isInteriorDof label (.velocity f) ↔
      velocityStatus label f = .active ∧
        ¬ isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∧
        ¬ isBoundaryProximalCell label f.2 := by
  simp [isInteriorDof]

/-- Every active degree of freedom belongs to either $V_1$ or $V_2$. -/
theorem active_mem_V1_or_V2 {d : ℕ} (label : CellIdx d → CellLabel) (dof : GridDof d)
    (hAct : dofStatus label dof = .active) :
    isBoundaryDof label dof ∨ isInteriorDof label dof := by
  cases dof with
  | pressure c =>
    by_cases hB : isBoundaryProximalCell label c
    · exact Or.inl ⟨hAct, hB⟩
    · exact Or.inr ⟨hAct, hB⟩
  | velocity f =>
    by_cases hB :
        isBoundaryProximalCell label (f.2 - Pi.single f.1 1) ∨
          isBoundaryProximalCell label f.2
    · exact Or.inl ⟨hAct, hB⟩
    · exact Or.inr ⟨hAct, not_or.mp hB⟩

/-- The boundary set $V_1$ and interior set $V_2$ are disjoint. -/
theorem not_isBoundaryDof_and_isInteriorDof {d : ℕ} (label : CellIdx d → CellLabel)
    (dof : GridDof d) :
    ¬ (isBoundaryDof label dof ∧ isInteriorDof label dof) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  cases dof with
  | pressure c => exact h2 h1
  | velocity f =>
    rcases h1 with h1 | h1
    · exact h2.1 h1
    · exact h2.2 h1

/-- Every pressure degree of freedom in $V_2$ sits in an `.interior` cell whose axis-adjacent
neighbors are all `.interior`. -/
theorem isInteriorDof_pressure_all_neighbors_interior {d : ℕ} (label : CellIdx d → CellLabel)
    (c : CellIdx d) (hV2 : isInteriorDof label (.pressure c)) :
    label c = .interior ∧
      ∀ a : Fin d, label (c + Pi.single a 1) = .interior ∧ label (c - Pi.single a 1) = .interior :=
  (not_isBoundaryProximalCell_iff label c).mp hV2.2

/-- Every velocity degree of freedom in $V_2$ separates two `.interior` cells whose axis-adjacent
neighbors are all `.interior`. -/
theorem isInteriorDof_velocity_all_neighbors_interior {d : ℕ} (label : CellIdx d → CellLabel)
    (f : FaceIdx d) (hV2 : isInteriorDof label (.velocity f)) :
    (label (f.2 - Pi.single f.1 1) = .interior ∧
      ∀ a : Fin d,
        label (f.2 - Pi.single f.1 1 + Pi.single a 1) = .interior ∧
          label (f.2 - Pi.single f.1 1 - Pi.single a 1) = .interior) ∧
      (label f.2 = .interior ∧
        ∀ a : Fin d,
          label (f.2 + Pi.single a 1) = .interior ∧ label (f.2 - Pi.single a 1) = .interior) :=
  ⟨(not_isBoundaryProximalCell_iff label (f.2 - Pi.single f.1 1)).mp hV2.2.1,
    (not_isBoundaryProximalCell_iff label f.2).mp hV2.2.2⟩

/-! ### 2D MAC Staggered Differential Operators and Interior Commutation -/

/-- 2D MAC staggered $x$-derivative `(∂_x^h p)(i, j) = (p(i, j) - p(i - 1, j)) / h` mapping
cell-centered pressure `p` to vertical-face horizontal velocity `u`. -/
def macGradX {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) : R :=
  (p (f.1, f.2) - p (f.1 - 1, f.2)) / h

/-- Unapplied definitional equation for `macGradX`. -/
theorem macGradX_def {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) :
    macGradX h p = fun f ↦ (p (f.1, f.2) - p (f.1 - 1, f.2)) / h := by
  unfold macGradX
  rfl

/-- Pointwise evaluation of `macGradX`. -/
@[simp]
theorem macGradX_apply {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (i j : ℤ) :
    macGradX h p (i, j) = (p (i, j) - p (i - 1, j)) / h := by
  unfold macGradX
  rfl

/-- 2D MAC staggered $y$-derivative `(∂_y^h p)(i, j) = (p(i, j) - p(i, j - 1)) / h` mapping
cell-centered pressure `p` to horizontal-face vertical velocity `v`. -/
def macGradY {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) : R :=
  (p (f.1, f.2) - p (f.1, f.2 - 1)) / h

/-- Unapplied definitional equation for `macGradY`. -/
theorem macGradY_def {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) :
    macGradY h p = fun f ↦ (p (f.1, f.2) - p (f.1, f.2 - 1)) / h := by
  unfold macGradY
  rfl

/-- Pointwise evaluation of `macGradY`. -/
@[simp]
theorem macGradY_apply {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (i j : ℤ) :
    macGradY h p (i, j) = (p (i, j) - p (i, j - 1)) / h := by
  unfold macGradY
  rfl

/-- 2D MAC staggered divergence
`(∇ ·^h (u, v))(i, j) = (u(i + 1, j) - u(i, j)) / h + (v(i, j + 1) - v(i, j)) / h` mapping
staggered face velocities `(u, v)` to cell-centered scalar fields. -/
def macDiv {R : Type*} [Field R] (h : R) (u v : ℤ × ℤ → R) (c : ℤ × ℤ) : R :=
  (u (c.1 + 1, c.2) - u (c.1, c.2)) / h + (v (c.1, c.2 + 1) - v (c.1, c.2)) / h

/-- Unapplied definitional equation for `macDiv`. -/
theorem macDiv_def {R : Type*} [Field R] (h : R) (u v : ℤ × ℤ → R) :
    macDiv h u v = fun c ↦
      (u (c.1 + 1, c.2) - u (c.1, c.2)) / h + (v (c.1, c.2 + 1) - v (c.1, c.2)) / h := by
  unfold macDiv
  rfl

/-- Pointwise evaluation of `macDiv`. -/
@[simp]
theorem macDiv_apply {R : Type*} [Field R] (h : R) (u v : ℤ × ℤ → R) (i j : ℤ) :
    macDiv h u v (i, j) = (u (i + 1, j) - u (i, j)) / h + (v (i, j + 1) - v (i, j)) / h := by
  unfold macDiv
  rfl

/-- 2D 5-point finite difference Laplacian
`(Δ^h φ)(i, j) = (φ(i + 1, j) + φ(i - 1, j) + φ(i, j + 1) + φ(i, j - 1) - 4 φ(i, j)) / h^2`. -/
def macLaplacian2D {R : Type*} [Field R] (h : R) (φ : ℤ × ℤ → R) (x : ℤ × ℤ) : R :=
  (φ (x.1 + 1, x.2) + φ (x.1 - 1, x.2) + φ (x.1, x.2 + 1) + φ (x.1, x.2 - 1) -
    4 * φ (x.1, x.2)) / h ^ 2

/-- Unapplied definitional equation for `macLaplacian2D`. -/
theorem macLaplacian2D_def {R : Type*} [Field R] (h : R) (φ : ℤ × ℤ → R) :
    macLaplacian2D h φ = fun x ↦
      (φ (x.1 + 1, x.2) + φ (x.1 - 1, x.2) + φ (x.1, x.2 + 1) + φ (x.1, x.2 - 1) -
        4 * φ (x.1, x.2)) / h ^ 2 := by
  unfold macLaplacian2D
  rfl

/-- Pointwise evaluation of `macLaplacian2D`. -/
@[simp]
theorem macLaplacian2D_apply {R : Type*} [Field R] (h : R) (φ : ℤ × ℤ → R) (i j : ℤ) :
    macLaplacian2D h φ (i, j) =
      (φ (i + 1, j) + φ (i - 1, j) + φ (i, j + 1) + φ (i, j - 1) - 4 * φ (i, j)) / h ^ 2 := by
  unfold macLaplacian2D
  rfl

/-- Discrete identity $\nabla \cdot^h \nabla^h p = \Delta^h p$ on the 2D MAC grid (Eq. (6)). -/
theorem macDiv_macGrad {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (c : ℤ × ℤ) :
    macDiv h (macGradX h p) (macGradY h p) c = macLaplacian2D h p c := by
  rcases c with ⟨i, j⟩
  simp only [macDiv_apply, macGradX_apply, macGradY_apply, macLaplacian2D_apply,
    add_sub_cancel_right]
  ring

/-- Discrete commutation $\Delta^h (\partial_x^h p) = \partial_x^h (\Delta^h p)$ on the 2D MAC
grid (Eq. (6)). -/
theorem macLaplacian2D_macGradX {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) :
    macLaplacian2D h (macGradX h p) f = macGradX h (macLaplacian2D h p) f := by
  rcases f with ⟨i, j⟩
  simp only [macLaplacian2D_apply, macGradX_apply, add_sub_cancel_right, sub_add_cancel]
  ring

/-- Discrete commutation $\Delta^h (\partial_y^h p) = \partial_y^h (\Delta^h p)$ on the 2D MAC
grid (Eq. (6)). -/
theorem macLaplacian2D_macGradY {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) :
    macLaplacian2D h (macGradY h p) f = macGradY h (macLaplacian2D h p) f := by
  rcases f with ⟨i, j⟩
  simp only [macLaplacian2D_apply, macGradY_apply, add_sub_cancel_right, sub_add_cancel]
  ring

/-- Exact vanishing of the $(1, 2)$ $x$-momentum block of the right-distributed operator
$\mathbf{L}\mathbf{M}$ in Eq. (6): $-\eta \Delta^h (-\partial_x^h \tilde{p}) +
\partial_x^h (-\eta \Delta^h \tilde{p}) = 0$. -/
theorem macDistributiveTopRightX {R : Type*} [Field R] (η h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) :
    -η * macLaplacian2D h (fun x ↦ -macGradX h p x) f +
      macGradX h (fun c ↦ -η * macLaplacian2D h p c) f = 0 := by
  rcases f with ⟨i, j⟩
  simp only [macLaplacian2D_apply, macGradX_apply, add_sub_cancel_right, sub_add_cancel]
  ring

/-- Exact vanishing of the $(1, 2)$ $y$-momentum block of the right-distributed operator
$\mathbf{L}\mathbf{M}$ in Eq. (6): $-\eta \Delta^h (-\partial_y^h \tilde{p}) +
\partial_y^h (-\eta \Delta^h \tilde{p}) = 0$. -/
theorem macDistributiveTopRightY {R : Type*} [Field R] (η h : R) (p : ℤ × ℤ → R) (f : ℤ × ℤ) :
    -η * macLaplacian2D h (fun x ↦ -macGradY h p x) f +
      macGradY h (fun c ↦ -η * macLaplacian2D h p c) f = 0 := by
  rcases f with ⟨i, j⟩
  simp only [macLaplacian2D_apply, macGradY_apply, add_sub_cancel_right, sub_add_cancel]
  ring

/-- Exact $(2, 2)$ continuity block of $\mathbf{L}\mathbf{M}$ in Eq. (6):
$-\nabla \cdot^h (-\nabla^h \tilde{p}) = \Delta^h \tilde{p}$. -/
theorem macDistributiveBottomRight {R : Type*} [Field R] (h : R) (p : ℤ × ℤ → R) (c : ℤ × ℤ) :
    -macDiv h (fun f ↦ -macGradX h p f) (fun f ↦ -macGradY h p f) c = macLaplacian2D h p c := by
  rcases c with ⟨i, j⟩
  simp only [macDiv_apply, macGradX_apply, macGradY_apply, macLaplacian2D_apply,
    add_sub_cancel_right]
  ring

/-! ### 2D MAC Multigrid Restriction Stencils -/

/-- 2D MAC restriction operator on cell-centered pressure `p` (Fig. 3b): uniform $1/4$ average
over the four fine child cells `(2 * I + a, 2 * J + b)` for `a, b ∈ {0, 1}`. -/
def macRestrictP2D {R : Type*} [Field R] (p : ℤ × ℤ → R) (I J : ℤ) : R :=
  (p (2 * I, 2 * J) + p (2 * I + 1, 2 * J) +
    p (2 * I, 2 * J + 1) + p (2 * I + 1, 2 * J + 1)) / 4

/-- Unapplied definitional equation for `macRestrictP2D`. -/
theorem macRestrictP2D_def {R : Type*} [Field R] (p : ℤ × ℤ → R) :
    macRestrictP2D p = fun I J ↦
      (p (2 * I, 2 * J) + p (2 * I + 1, 2 * J) +
        p (2 * I, 2 * J + 1) + p (2 * I + 1, 2 * J + 1)) / 4 := by
  unfold macRestrictP2D
  rfl

/-- Pointwise evaluation of `macRestrictP2D`. -/
@[simp]
theorem macRestrictP2D_apply {R : Type*} [Field R] (p : ℤ × ℤ → R) (I J : ℤ) :
    macRestrictP2D p I J =
      (p (2 * I, 2 * J) + p (2 * I + 1, 2 * J) +
        p (2 * I, 2 * J + 1) + p (2 * I + 1, 2 * J + 1)) / 4 := by
  unfold macRestrictP2D
  rfl

/-- 2D MAC restriction operator on horizontal velocity `u` (Fig. 3a): 12-point stencil with
weights `{1/32, 2/32, 1/32; 3/32, 6/32, 3/32; 3/32, 6/32, 3/32; 1/32, 2/32, 1/32}` across fine
columns `2 * I - 1, 2 * I, 2 * I + 1` and fine rows `2 * J - 1, 2 * J, 2 * J + 1, 2 * J + 2`. -/
def macRestrictU2D {R : Type*} [Field R] (u : ℤ × ℤ → R) (I J : ℤ) : R :=
  (1 * u (2 * I - 1, 2 * J + 2) + 2 * u (2 * I, 2 * J + 2) + 1 * u (2 * I + 1, 2 * J + 2) +
    3 * u (2 * I - 1, 2 * J + 1) + 6 * u (2 * I, 2 * J + 1) + 3 * u (2 * I + 1, 2 * J + 1) +
    3 * u (2 * I - 1, 2 * J) + 6 * u (2 * I, 2 * J) + 3 * u (2 * I + 1, 2 * J) +
    1 * u (2 * I - 1, 2 * J - 1) + 2 * u (2 * I, 2 * J - 1) + 1 * u (2 * I + 1, 2 * J - 1)) / 32

/-- Unapplied definitional equation for `macRestrictU2D`. -/
theorem macRestrictU2D_def {R : Type*} [Field R] (u : ℤ × ℤ → R) :
    macRestrictU2D u = fun I J ↦
      (1 * u (2 * I - 1, 2 * J + 2) + 2 * u (2 * I, 2 * J + 2) + 1 * u (2 * I + 1, 2 * J + 2) +
        3 * u (2 * I - 1, 2 * J + 1) + 6 * u (2 * I, 2 * J + 1) + 3 * u (2 * I + 1, 2 * J + 1) +
        3 * u (2 * I - 1, 2 * J) + 6 * u (2 * I, 2 * J) + 3 * u (2 * I + 1, 2 * J) +
        1 * u (2 * I - 1, 2 * J - 1) + 2 * u (2 * I, 2 * J - 1) + 1 * u (2 * I + 1, 2 * J - 1)) /
        32 := by
  unfold macRestrictU2D
  rfl

/-- Pointwise evaluation of `macRestrictU2D`. -/
@[simp]
theorem macRestrictU2D_apply {R : Type*} [Field R] (u : ℤ × ℤ → R) (I J : ℤ) :
    macRestrictU2D u I J =
      (1 * u (2 * I - 1, 2 * J + 2) + 2 * u (2 * I, 2 * J + 2) + 1 * u (2 * I + 1, 2 * J + 2) +
        3 * u (2 * I - 1, 2 * J + 1) + 6 * u (2 * I, 2 * J + 1) + 3 * u (2 * I + 1, 2 * J + 1) +
        3 * u (2 * I - 1, 2 * J) + 6 * u (2 * I, 2 * J) + 3 * u (2 * I + 1, 2 * J) +
        1 * u (2 * I - 1, 2 * J - 1) + 2 * u (2 * I, 2 * J - 1) + 1 * u (2 * I + 1, 2 * J - 1)) /
        32 := by
  unfold macRestrictU2D
  rfl

/-- 2D MAC restriction operator on vertical velocity `v` (symmetric counterpart to Fig. 3a on
horizontal faces): 12-point stencil across fine columns `2 * I - 1, 2 * I, 2 * I + 1, 2 * I + 2`
and fine rows `2 * J - 1, 2 * J, 2 * J + 1`. -/
def macRestrictV2D {R : Type*} [Field R] (v : ℤ × ℤ → R) (I J : ℤ) : R :=
  (1 * v (2 * I - 1, 2 * J + 1) + 3 * v (2 * I, 2 * J + 1) +
    3 * v (2 * I + 1, 2 * J + 1) + 1 * v (2 * I + 2, 2 * J + 1) +
    2 * v (2 * I - 1, 2 * J) + 6 * v (2 * I, 2 * J) +
    6 * v (2 * I + 1, 2 * J) + 2 * v (2 * I + 2, 2 * J) +
    1 * v (2 * I - 1, 2 * J - 1) + 3 * v (2 * I, 2 * J - 1) +
    3 * v (2 * I + 1, 2 * J - 1) + 1 * v (2 * I + 2, 2 * J - 1)) / 32

/-- Unapplied definitional equation for `macRestrictV2D`. -/
theorem macRestrictV2D_def {R : Type*} [Field R] (v : ℤ × ℤ → R) :
    macRestrictV2D v = fun I J ↦
      (1 * v (2 * I - 1, 2 * J + 1) + 3 * v (2 * I, 2 * J + 1) +
        3 * v (2 * I + 1, 2 * J + 1) + 1 * v (2 * I + 2, 2 * J + 1) +
        2 * v (2 * I - 1, 2 * J) + 6 * v (2 * I, 2 * J) +
        6 * v (2 * I + 1, 2 * J) + 2 * v (2 * I + 2, 2 * J) +
        1 * v (2 * I - 1, 2 * J - 1) + 3 * v (2 * I, 2 * J - 1) +
        3 * v (2 * I + 1, 2 * J - 1) + 1 * v (2 * I + 2, 2 * J - 1)) / 32 := by
  unfold macRestrictV2D
  rfl

/-- Pointwise evaluation of `macRestrictV2D`. -/
@[simp]
theorem macRestrictV2D_apply {R : Type*} [Field R] (v : ℤ × ℤ → R) (I J : ℤ) :
    macRestrictV2D v I J =
      (1 * v (2 * I - 1, 2 * J + 1) + 3 * v (2 * I, 2 * J + 1) +
        3 * v (2 * I + 1, 2 * J + 1) + 1 * v (2 * I + 2, 2 * J + 1) +
        2 * v (2 * I - 1, 2 * J) + 6 * v (2 * I, 2 * J) +
        6 * v (2 * I + 1, 2 * J) + 2 * v (2 * I + 2, 2 * J) +
        1 * v (2 * I - 1, 2 * J - 1) + 3 * v (2 * I, 2 * J - 1) +
        3 * v (2 * I + 1, 2 * J - 1) + 1 * v (2 * I + 2, 2 * J - 1)) / 32 := by
  unfold macRestrictV2D
  rfl

/-- Partition of unity for the 2D pressure restriction operator `macRestrictP2D`. -/
theorem macRestrictP2D_const {R : Type*} [Field R] (h32 : (32 : R) ≠ 0) (I J : ℤ) :
    macRestrictP2D (fun _ ↦ (1 : R)) I J = 1 := by
  have h4 : (4 : R) ≠ 0 := by
    intro h40
    apply h32
    calc
      (32 : R) = 4 * 8 := by norm_num
      _ = 0 := by rw [h40, zero_mul]
  simp only [macRestrictP2D_apply]
  have hsum : (1 : R) + 1 + 1 + 1 = 4 := by norm_num
  rw [hsum, div_self h4]

/-- Partition of unity for the 2D horizontal velocity restriction operator `macRestrictU2D`. -/
theorem macRestrictU2D_const {R : Type*} [Field R] (h32 : (32 : R) ≠ 0) (I J : ℤ) :
    macRestrictU2D (fun _ ↦ (1 : R)) I J = 1 := by
  simp only [macRestrictU2D_apply]
  have hsum :
      (1 : R) * 1 + 2 * 1 + 1 * 1 +
        3 * 1 + 6 * 1 + 3 * 1 +
        3 * 1 + 6 * 1 + 3 * 1 +
        1 * 1 + 2 * 1 + 1 * 1 = 32 := by
    norm_num
  rw [hsum, div_self h32]

/-- Partition of unity for the 2D vertical velocity restriction operator `macRestrictV2D`. -/
theorem macRestrictV2D_const {R : Type*} [Field R] (h32 : (32 : R) ≠ 0) (I J : ℤ) :
    macRestrictV2D (fun _ ↦ (1 : R)) I J = 1 := by
  simp only [macRestrictV2D_apply]
  have hsum :
      (1 : R) * 1 + 3 * 1 + 3 * 1 + 1 * 1 +
        2 * 1 + 6 * 1 + 6 * 1 + 2 * 1 +
        1 * 1 + 3 * 1 + 3 * 1 + 1 * 1 = 32 := by
    norm_num
  rw [hsum, div_self h32]

end Papers.arxiv_2312_10615
