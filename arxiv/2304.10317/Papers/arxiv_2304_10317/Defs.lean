module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Kumar Danisetty, Santhosh Reddy
   Mylaram, Pawan Kumar, "Adaptive Consensus Optimization Method for GANs", arXiv:2304.10317
   (v1), https://arxiv.org/abs/2304.10317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.SmoothZeroSum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Adaptive Consensus Optimization Method (ACOM) (`arXiv:2304.10317v1`)

Shared mathematical carriers and update operators for S. K. Danisetty, S. R. Mylaram, and P. Kumar,
*Adaptive Consensus Optimization Method for GANs* (`arXiv:2304.10317v1`):

- **Sections 1–2**: min-max local saddle points (`IsMinMaxLocalSaddlePt`, Eq. `\eqref{minmax}`),
  smooth two-player local Nash equilibria (`IsTwoPlayerLocalNashEq`), simultaneous gradient vector
  fields (`twoPlayerVectorField`), mixed Hessians (`hessianYX`), general two-player block Jacobians
  (`twoPlayerJacobian`), and Euler fixed-point maps (`eulerStepMap`).
- **Table 1 & Section 3**: coordinate gradients (`gradXVec`, `gradYVec`),
  update steps (`gdaStepX`, `sgaStepX`, `conOptStepX`, `ogdaStepX`, `cgdResolvent`, `cgdStepX`,
  `IsAcomImplicitUpdate`), and first-order Taylor gradient updates (`acomGradUpdateX`,
  `acomGradUpdateY`, Eqs. `\eqref{updatex}`–`\eqref{updatey}`).
- **Algorithm 1**: discrete-time iterate (`AcomIterate`), single iteration step
  (`acomStep`), and trajectory (`acomTrajectory`).

## Main declarations

- `IsMinMaxLocalSaddlePt`, `IsTwoPlayerLocalNashEq`, `twoPlayerVectorField`, `hessianYX`,
  `twoPlayerJacobian`, `eulerStepMap`.
- `gradXVec`, `gradYVec`, `gdaStepX`, `sgaStepX`, `conOptStepX`, `ogdaStepX`, `cgdResolvent`,
  `cgdStepX`, `IsAcomImplicitUpdate`, `acomGradUpdateX`, `acomGradUpdateY`.
- `AcomIterate`, `AcomIterate.init`, `acomStep`, `acomTrajectory`.

## Source correspondence

- `paper_arxiv.tex:5` (`\eqref{minmax}`): `IsMinMaxLocalSaddlePt`.
- `paper_arxiv.tex:28-45`: `gdaStepX`, `sgaStepX`, `conOptStepX`,
  `ogdaStepX`, `cgdResolvent`, `cgdStepX`, `IsAcomImplicitUpdate`.
- `paper_arxiv.tex:60-81`: `IsTwoPlayerLocalNashEq`, `twoPlayerVectorField`, `hessianYX`,
  `twoPlayerJacobian`.
- `paper_arxiv.tex:126-128`: `eulerStepMap`.
- `paper_arxiv.tex:131-147` (`\eqref{updatex}`, `\eqref{updatey}`): `acomGradUpdateX`,
  `acomGradUpdateY`.
- `paper_arxiv.tex:407-454`: `AcomIterate`, `acomStep`, `acomTrajectory`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix
open scoped Topology Gradient

/-! ### Sections 1–2: Smooth Two-Player Games, Min-Max Saddle Points, and Euler Steps -/

/-- Local min-max saddle point `(x, y)` of `\min_x \max_y f(x, y)`: `x` locally minimizes
`x' ↦ f(x', y)` and `y` locally maximizes `y' ↦ f(x, y')`. -/
def IsMinMaxLocalSaddlePt {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLocalMin (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ f (x, y')) y

theorem isMinMaxLocalSaddlePt_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinMaxLocalSaddlePt f x y =
      (IsLocalMin (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ f (x, y')) y) := by rfl

@[simp] theorem isMinMaxLocalSaddlePt_iff {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinMaxLocalSaddlePt f x y ↔
      IsLocalMin (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ f (x, y')) y := by rfl

/-- Local Nash equilibrium `(x, y)` of a smooth two-player game `(f, g)` where player 1 locally
maximizes `x' ↦ f(x', y)` and player 2 locally maximizes `y' ↦ g(x, y')`. -/
def IsTwoPlayerLocalNashEq {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ g (x, y')) y

theorem isTwoPlayerLocalNashEq_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsTwoPlayerLocalNashEq f g x y =
      (IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ g (x, y')) y) := by rfl

@[simp] theorem isTwoPlayerLocalNashEq_iff {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    IsTwoPlayerLocalNashEq f g x y ↔
      IsLocalMax (fun x' ↦ f (x', y)) x ∧ IsLocalMax (fun y' ↦ g (x, y')) y := by rfl

/-- Simultaneous gradient vector field `V(x, y) = (∇_x f(x, y), ∇_y g(x, y))` of a two-player
game `(f, g)`. -/
noncomputable def twoPlayerVectorField {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (∇ (fun x' ↦ f (x', p.2)) p.1, ∇ (fun y' ↦ g (p.1, y')) p.2)

theorem twoPlayerVectorField_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    twoPlayerVectorField f g p =
      (∇ (fun x' ↦ f (x', p.2)) p.1, ∇ (fun y' ↦ g (p.1, y')) p.2) := by rfl

@[simp] theorem twoPlayerVectorField_fst {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (twoPlayerVectorField f g p).1 = ∇ (fun x' ↦ f (x', p.2)) p.1 := by rfl

@[simp] theorem twoPlayerVectorField_snd {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (twoPlayerVectorField f g p).2 = ∇ (fun y' ↦ g (p.1, y')) p.2 := by rfl

/-- Mixed second-derivative matrix `D_{yx}^2 g(x, y)` of size `n × m`. -/
noncomputable def hessianYX {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦
    fderiv ℝ (fderiv ℝ g) (x, y)
      (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)

theorem hessianYX_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessianYX g x y = Matrix.of fun j i ↦
      fderiv ℝ (fderiv ℝ g) (x, y)
        (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0) := by rfl

@[simp] theorem hessianYX_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    hessianYX g x y j i =
      fderiv ℝ (fderiv ℝ g) (x, y)
        (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0) := by rfl

/-- Block Jacobian `V'(x, y) = [[D_{xx}^2 f, D_{xy}^2 f], [D_{yx}^2 g, D_{yy}^2 g]]` of a smooth
two-player game `(f, g)`. -/
noncomputable def twoPlayerJacobian {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (GameTheory.hessianXX f x y)
    (GameTheory.hessianXY f x y)
    (hessianYX g x y)
    (GameTheory.hessianYY g x y)

theorem twoPlayerJacobian_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    twoPlayerJacobian f g x y =
      Matrix.fromBlocks
        (GameTheory.hessianXX f x y)
        (GameTheory.hessianXY f x y)
        (hessianYX g x y)
        (GameTheory.hessianYY g x y) := by rfl

/-- Euler fixed-point map `p ↦ p + h • G p`. -/
def eulerStepMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (h : ℝ) (p : E) : E :=
  p + h • G p

theorem eulerStepMap_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (h : ℝ) : eulerStepMap G h = fun p ↦ p + h • G p := by rfl

@[simp] theorem eulerStepMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (h : ℝ) (p : E) : eulerStepMap G h p = p + h • G p := by rfl

/-! ### Simultaneous Game Update Rules and First-Order Taylor Gradient Updates -/

/-- Coordinate vector of partial derivatives `∇_x f(x, y)` in `Fin m → ℝ`. -/
noncomputable def gradXVec {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  (∇ (fun x' ↦ f (x', y)) x).ofLp

theorem gradXVec_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradXVec f x y = (∇ (fun x' ↦ f (x', y)) x).ofLp := by rfl

@[simp] theorem gradXVec_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    gradXVec f x y i = (∇ (fun x' ↦ f (x', y)) x).ofLp i := by rfl

/-- Coordinate vector of partial derivatives `∇_y g(x, y)` in `Fin n → ℝ`. -/
noncomputable def gradYVec {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  (∇ (fun y' ↦ g (x, y')) y).ofLp

theorem gradYVec_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradYVec g x y = (∇ (fun y' ↦ g (x, y')) y).ofLp := by rfl

@[simp] theorem gradYVec_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradYVec g x y j = (∇ (fun y' ↦ g (x, y')) y).ofLp j := by rfl

/-- Gradient Descent-Ascent (GDA) `x`-step `Δx = -∇_x f(x, y)`. -/
noncomputable def gdaStepX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  -gradXVec f x y

theorem gdaStepX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gdaStepX f x y = -gradXVec f x y := by rfl

/-- Symplectic Gradient Adjustment (SGA) `x`-step `Δx = -∇_x f - γ D_{xy}^2 f ∇_y f`. -/
noncomputable def sgaStepX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y)

theorem sgaStepX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    sgaStepX f γ x y =
      -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y) := by rfl

/-- Consensus Optimization (ConOpt) `x`-step
`Δx = -∇_x f - γ D_{xy}^2 f ∇_y f - γ D_{xx}^2 f ∇_x f`. -/
noncomputable def conOptStepX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y) -
    γ • (GameTheory.hessianXX f x y *ᵥ gradXVec f x y)

theorem conOptStepX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    conOptStepX f γ x y =
      -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y) -
        γ • (GameTheory.hessianXX f x y *ᵥ gradXVec f x y) := by rfl

/-- Optimistic Gradient Descent-Ascent (OGDA) `x`-step
`Δx = -∇_x f - γ D_{xy}^2 f ∇_y f + γ D_{xx}^2 f ∇_x f`. -/
noncomputable def ogdaStepX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y) +
    γ • (GameTheory.hessianXX f x y *ᵥ gradXVec f x y)

theorem ogdaStepX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ogdaStepX f γ x y =
      -gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y) +
        γ • (GameTheory.hessianXX f x y *ᵥ gradXVec f x y) := by rfl

/-- Competitive Gradient Descent (CGD) resolvent matrix `I + η^2 D_{xy}^2 f (D_{xy}^2 f)ᵀ`. -/
noncomputable def cgdResolvent {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) +
    η ^ 2 • (GameTheory.hessianXY f x y * (GameTheory.hessianXY f x y)ᵀ)

theorem cgdResolvent_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    cgdResolvent f η x y =
      (1 : Matrix (Fin m) (Fin m) ℝ) +
        η ^ 2 • (GameTheory.hessianXY f x y * (GameTheory.hessianXY f x y)ᵀ) := by rfl

/-- Competitive Gradient Descent (CGD) `x`-step
`Δx = -(I + η^2 D_{xy}^2 f (D_{xy}^2 f)ᵀ)⁻¹ (∇_x f - γ D_{xy}^2 f ∇_y f)`. -/
noncomputable def cgdStepX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  -((cgdResolvent f η x y)⁻¹ *ᵥ
    (gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y)))

theorem cgdStepX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ) (γ η : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    cgdStepX f γ η x y =
      -((cgdResolvent f η x y)⁻¹ *ᵥ
        (gradXVec f x y - γ • (GameTheory.hessianXY f x y *ᵥ gradYVec f x y))) := by rfl

/-- Implicit ACOM `x`-update equation `Δx = -∇_x f(x, y) - D_{xx}^2 f(x, y) Δx`. -/
def IsAcomImplicitUpdate {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) : Prop :=
  Δx = -gradXVec f x y - GameTheory.hessianXX f x y *ᵥ Δx

theorem isAcomImplicitUpdate_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) :
    IsAcomImplicitUpdate f x y Δx =
      (Δx = -gradXVec f x y - GameTheory.hessianXX f x y *ᵥ Δx) := by rfl

/-- First-order Taylor gradient update in `x`: `D_t^x = ∇_x f(x, y) + D_{xx}^2 f(x, y) Δx`. -/
noncomputable def acomGradUpdateX {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) :
    Fin m → ℝ :=
  gradXVec f x y + GameTheory.hessianXX f x y *ᵥ Δx

theorem acomGradUpdateX_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) :
    acomGradUpdateX f x y Δx = gradXVec f x y + GameTheory.hessianXX f x y *ᵥ Δx := by rfl

@[simp] theorem acomGradUpdateX_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δx : Fin m → ℝ) (i : Fin m) :
    acomGradUpdateX f x y Δx i =
      gradXVec f x y i + (GameTheory.hessianXX f x y *ᵥ Δx) i := by rfl

@[simp] theorem acomGradUpdateX_zero {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    acomGradUpdateX f x y 0 = gradXVec f x y := by
  simp [acomGradUpdateX]

/-- First-order Taylor gradient update in `y`: `D_t^y = ∇_y g(x, y) + D_{yy}^2 g(x, y) Δy`. -/
noncomputable def acomGradUpdateY {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δy : Fin n → ℝ) :
    Fin n → ℝ :=
  gradYVec g x y + GameTheory.hessianYY g x y *ᵥ Δy

theorem acomGradUpdateY_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δy : Fin n → ℝ) :
    acomGradUpdateY g x y Δy = gradYVec g x y + GameTheory.hessianYY g x y *ᵥ Δy := by rfl

@[simp] theorem acomGradUpdateY_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (Δy : Fin n → ℝ) (j : Fin n) :
    acomGradUpdateY g x y Δy j =
      gradYVec g x y j + (GameTheory.hessianYY g x y *ᵥ Δy) j := by rfl

@[simp] theorem acomGradUpdateY_zero {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    acomGradUpdateY g x y 0 = gradYVec g x y := by
  simp [acomGradUpdateY]

/-! ### Bias-Corrected ACOM-Adam Discrete-Time Iterate and Trajectory -/

/-- Complete state `(x, xPrev, y, yPrev, mx, vx, my, vy, step)` of the bias-corrected ACOM
iteration at discrete step `t`. -/
@[ext]
structure AcomIterate (m n : ℕ) where
  /-- Current first-player iterate `x_t ∈ ℝ^m`. -/
  x : EuclideanSpace ℝ (Fin m)
  /-- Previous first-player iterate `x_{t-1} ∈ ℝ^m`. -/
  xPrev : EuclideanSpace ℝ (Fin m)
  /-- Current second-player iterate `y_t ∈ ℝ^n`. -/
  y : EuclideanSpace ℝ (Fin n)
  /-- Previous second-player iterate `y_{t-1} ∈ ℝ^n`. -/
  yPrev : EuclideanSpace ℝ (Fin n)
  /-- First moment vector `m_t^x` for `x`. -/
  mx : Fin m → ℝ
  /-- Second moment vector `v_t^x` for `x`. -/
  vx : Fin m → ℝ
  /-- First moment vector `m_t^y` for `y`. -/
  my : Fin n → ℝ
  /-- Second moment vector `v_t^y` for `y`. -/
  vy : Fin n → ℝ
  /-- Current timestep counter `t : ℕ`. -/
  step : ℕ

namespace AcomIterate

/-- Initial state at `(x₀, y₀)` with `xPrev = x₀`, `yPrev = y₀`, zero moments, and step `0`. -/
def init {m n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) : AcomIterate m n where
  x := x₀
  xPrev := x₀
  y := y₀
  yPrev := y₀
  mx := 0
  vx := 0
  my := 0
  vy := 0
  step := 0

@[simp] theorem init_x {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).x = x₀ := by rfl

@[simp] theorem init_xPrev {m n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).xPrev = x₀ := by rfl

@[simp] theorem init_y {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).y = y₀ := by rfl

@[simp] theorem init_yPrev {m n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).yPrev = y₀ := by rfl

@[simp] theorem init_mx {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).mx = 0 := by rfl

@[simp] theorem init_vx {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).vx = 0 := by rfl

@[simp] theorem init_my {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).my = 0 := by rfl

@[simp] theorem init_vy {m n : ℕ} (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).vy = 0 := by rfl

@[simp] theorem init_step {m n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (init x₀ y₀).step = 0 := by rfl

end AcomIterate

/-- Single bias-corrected iteration step with learning rate `α`, moment decay rates `β₁, β₂`,
and numerical stability constant `ε`. -/
noncomputable def acomStep {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) : AcomIterate m n :=
  let t' : ℕ := s.step + 1
  let Δx : Fin m → ℝ := (s.x - s.xPrev).ofLp
  let dx : Fin m → ℝ := acomGradUpdateX f s.x s.y Δx
  let mx' : Fin m → ℝ := fun i ↦ β₁ * s.mx i + (1 - β₁) * dx i
  let vx' : Fin m → ℝ := fun i ↦ β₂ * s.vx i + (1 - β₂) * (dx i) ^ 2
  let mxHat : Fin m → ℝ := fun i ↦ mx' i / (1 - β₁ ^ t')
  let vxHat : Fin m → ℝ := fun i ↦ vx' i / (1 - β₂ ^ t')
  let Δy : Fin n → ℝ := (s.y - s.yPrev).ofLp
  let dy : Fin n → ℝ := acomGradUpdateY f s.x s.y Δy
  let my' : Fin n → ℝ := fun j ↦ β₁ * s.my j + (1 - β₁) * dy j
  let vy' : Fin n → ℝ := fun j ↦ β₂ * s.vy j + (1 - β₂) * (dy j) ^ 2
  let myHat : Fin n → ℝ := fun j ↦ my' j / (1 - β₁ ^ t')
  let vyHat : Fin n → ℝ := fun j ↦ vy' j / (1 - β₂ ^ t')
  { x := WithLp.toLp 2 (fun i ↦ s.x.ofLp i - α * mxHat i / (Real.sqrt (vxHat i) + ε))
    xPrev := s.x
    y := WithLp.toLp 2 (fun j ↦ s.y.ofLp j - α * myHat j / (Real.sqrt (vyHat j) + ε))
    yPrev := s.y
    mx := mx'
    vx := vx'
    my := my'
    vy := vy'
    step := t' }

@[simp] theorem acomStep_step {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) :
    (acomStep f α β₁ β₂ ε s).step = s.step + 1 := by rfl

@[simp] theorem acomStep_xPrev {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) :
    (acomStep f α β₁ β₂ ε s).xPrev = s.x := by rfl

@[simp] theorem acomStep_yPrev {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) :
    (acomStep f α β₁ β₂ ε s).yPrev = s.y := by rfl

@[simp] theorem acomStep_mx {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (i : Fin m) :
    (acomStep f α β₁ β₂ ε s).mx i =
      β₁ * s.mx i + (1 - β₁) * acomGradUpdateX f s.x s.y (s.x - s.xPrev).ofLp i := by rfl

@[simp] theorem acomStep_vx {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (i : Fin m) :
    (acomStep f α β₁ β₂ ε s).vx i =
      β₂ * s.vx i + (1 - β₂) * (acomGradUpdateX f s.x s.y (s.x - s.xPrev).ofLp i) ^ 2 := by rfl

@[simp] theorem acomStep_my {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (j : Fin n) :
    (acomStep f α β₁ β₂ ε s).my j =
      β₁ * s.my j + (1 - β₁) * acomGradUpdateY f s.x s.y (s.y - s.yPrev).ofLp j := by rfl

@[simp] theorem acomStep_vy {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (j : Fin n) :
    (acomStep f α β₁ β₂ ε s).vy j =
      β₂ * s.vy j + (1 - β₂) * (acomGradUpdateY f s.x s.y (s.y - s.yPrev).ofLp j) ^ 2 := by rfl

@[simp] theorem acomStep_x_ofLp {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (i : Fin m) :
    (acomStep f α β₁ β₂ ε s).x.ofLp i =
      s.x.ofLp i -
        α * ((acomStep f α β₁ β₂ ε s).mx i / (1 - β₁ ^ (s.step + 1))) /
          (Real.sqrt ((acomStep f α β₁ β₂ ε s).vx i / (1 - β₂ ^ (s.step + 1))) + ε) := by rfl

@[simp] theorem acomStep_y_ofLp {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (s : AcomIterate m n) (j : Fin n) :
    (acomStep f α β₁ β₂ ε s).y.ofLp j =
      s.y.ofLp j -
        α * ((acomStep f α β₁ β₂ ε s).my j / (1 - β₁ ^ (s.step + 1))) /
          (Real.sqrt ((acomStep f α β₁ β₂ ε s).vy j / (1 - β₂ ^ (s.step + 1))) + ε) := by rfl

/-- Discrete-time rollout `t ↦ (acomStep f α β₁ β₂ ε)^[t] (AcomIterate.init x₀ y₀)`. -/
noncomputable def acomTrajectory {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : AcomIterate m n :=
  (acomStep f α β₁ β₂ ε)^[t] (AcomIterate.init x₀ y₀)

theorem acomTrajectory_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    acomTrajectory f α β₁ β₂ ε x₀ y₀ t =
      (acomStep f α β₁ β₂ ε)^[t] (AcomIterate.init x₀ y₀) := by rfl

@[simp] theorem acomTrajectory_zero {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) :
    acomTrajectory f α β₁ β₂ ε x₀ y₀ 0 = AcomIterate.init x₀ y₀ := by rfl

theorem acomTrajectory_succ {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (α β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    acomTrajectory f α β₁ β₂ ε x₀ y₀ (t + 1) =
      acomStep f α β₁ β₂ ε (acomTrajectory f α β₁ β₂ ε x₀ y₀ t) :=
  Function.iterate_succ_apply' (acomStep f α β₁ β₂ ε) t (AcomIterate.init x₀ y₀)

end Papers.arxiv_2304_10317
