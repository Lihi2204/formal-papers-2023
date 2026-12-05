module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared Algebraic Vectors and Matrices for 1-D and 2-D Rotating Shallow Water MHD

This module defines the shared conservative, primitive, equilibrium, and augmented vector and
matrix operators for the one-dimensional and two-dimensional magnetic rotating shallow water
(MRSW) equations in Alina Chertock, Alexander Kurganov, Michael Redle, and Vladimir Zeitlin,
*Divergence-Free Flux Globalization Based Well-Balanced Path-Conservative Central-Upwind Schemes
for Rotating Shallow Water Magnetohydrodynamics* (`arXiv:2312.02881v1`), under standard Lean
axioms:

1. **Planar rotation and Coriolis parameter**: quarter-turn rotation `perpVec` on `Fin 2 → ℝ` and
   beta-plane Coriolis profile `coriolisBetaPlane` (`f(y) = f_c + β y`).
2. **Conservative, primitive, equilibrium, and augmented state vectors**: five-component
   conservative vector `mrswState` (`(h, h u, h v, h a, h b)` on `Fin 5 → ℝ`), primitive
   extractors `depthH`, `velU`, `velV`, `magA`, `magB`, standard basis vector `e2Vec1D`, 1-D
   augmented state `augState1D` on `Fin 6 → ℝ`, and 2-D augmented state `augState2D` on
   `Fin 7 → ℝ`.
3. **1-D and 2-D physical fluxes, Godunov–Powell matrices, sources, and equilibrium matrices**:
   `flux1D`, `powellMatrix1D`, `source1D`, `equilVec1D`, `equilMatrix1D`, `augFlux1D`, and their
   2-D directional counterparts `flux2DX`, `flux2DY`, `powellMatrix2DX`, `powellMatrix2DY`,
   `source2DX`, `source2DY`, `equilVec2DX`, `equilVec2DY`, `equilMatrix2DX`, `equilMatrix2DY`,
   `augFlux2DX`, and `augFlux2DY`.

## Main declarations

- Planar helpers: `Papers.«arxiv-2312.02881».perpVec`,
  `Papers.«arxiv-2312.02881».coriolisBetaPlane`.
- State vectors and extractors: `Papers.«arxiv-2312.02881».mrswState`,
  `Papers.«arxiv-2312.02881».depthH`, `Papers.«arxiv-2312.02881».momU`,
  `Papers.«arxiv-2312.02881».momV`, `Papers.«arxiv-2312.02881».magFluxA`,
  `Papers.«arxiv-2312.02881».magFluxB`, `Papers.«arxiv-2312.02881».velU`,
  `Papers.«arxiv-2312.02881».velV`, `Papers.«arxiv-2312.02881».magA`,
  `Papers.«arxiv-2312.02881».magB`, `Papers.«arxiv-2312.02881».augState1D`,
  `Papers.«arxiv-2312.02881».augState2D`, `Papers.«arxiv-2312.02881».e2Vec1D`.
- 1-D operators: `Papers.«arxiv-2312.02881».flux1D`, `Papers.«arxiv-2312.02881».powellMatrix1D`,
  `Papers.«arxiv-2312.02881».source1D`, `Papers.«arxiv-2312.02881».equilVec1D`,
  `Papers.«arxiv-2312.02881».equilMatrix1D`, `Papers.«arxiv-2312.02881».augFlux1D`.
- 2-D operators: `Papers.«arxiv-2312.02881».flux2DX`, `Papers.«arxiv-2312.02881».flux2DY`,
  `Papers.«arxiv-2312.02881».powellMatrix2DX`, `Papers.«arxiv-2312.02881».powellMatrix2DY`,
  `Papers.«arxiv-2312.02881».source2DX`, `Papers.«arxiv-2312.02881».source2DY`,
  `Papers.«arxiv-2312.02881».equilVec2DX`, `Papers.«arxiv-2312.02881».equilVec2DY`,
  `Papers.«arxiv-2312.02881».equilMatrix2DX`, `Papers.«arxiv-2312.02881».equilMatrix2DY`,
  `Papers.«arxiv-2312.02881».augFlux2DX`, `Papers.«arxiv-2312.02881».augFlux2DY`.

## Source correspondence

- `main-v.tex` (`arXiv:2312.02881v1`):
  `\label{sec1}` (`\label{1.1}`, lines 208–224), `\label{sec21}` (`\label{2.6}`, `\label{2.7}`,
  `\label{2.15}`, lines 354–446), and `\label{sec31}` (`\label{3.5}`, `\label{3.6}`,
  `\label{3.15}`, lines 716–802).
-/

public section

namespace Papers.arxiv_2312_02881

/-! ### Planar Rotation and Beta-Plane Coriolis Parameter -/

/-- Counterclockwise quarter-turn rotation $(w_0, w_1)^\top \mapsto (-w_1, w_0)^\top$ on
`Fin 2 → ℝ`. -/
def perpVec (w : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -w 1
  | 1 => w 0

theorem perpVec_def (w : Fin 2 → ℝ) :
    perpVec w = fun i : Fin 2 ↦ match i with | 0 => -w 1 | 1 => w 0 := by rfl

@[simp, grind =] theorem perpVec_zero (w : Fin 2 → ℝ) : perpVec w 0 = -w 1 := by rfl
@[simp, grind =] theorem perpVec_one (w : Fin 2 → ℝ) : perpVec w 1 = w 0 := by rfl

/-- Beta-plane Coriolis parameter $f(y) = f_c + \beta y$, reducing to the $f$-plane approximation
when $\beta = 0$. -/
def coriolisBetaPlane (fc β y : ℝ) : ℝ := fc + β * y

theorem coriolisBetaPlane_def (fc β : ℝ) :
    coriolisBetaPlane fc β = fun y ↦ fc + β * y := by rfl

@[simp, grind =]
theorem coriolisBetaPlane_apply (fc β y : ℝ) : coriolisBetaPlane fc β y = fc + β * y := by rfl

/-! ### Five-, Six-, and Seven-Component State Vectors -/

/-- Five-component vector constructor on `Fin 5 → ℝ`. -/
def vec5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : Fin 5 → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄

theorem vec5_def (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    vec5 x₀ x₁ x₂ x₃ x₄ = fun i : Fin 5 ↦
      match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ := by rfl

@[simp, grind =] theorem vec5_zero (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 0 = x₀ := by rfl
@[simp, grind =] theorem vec5_one (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 1 = x₁ := by rfl
@[simp, grind =] theorem vec5_two (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 2 = x₂ := by rfl
@[simp, grind =] theorem vec5_three (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 3 = x₃ := by rfl
@[simp, grind =] theorem vec5_four (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 4 = x₄ := by rfl

/-- Conservative MRSW state vector $\bm U = (h, h u, h v, h a, h b)^\top$ constructed from fluid
thickness $h$, velocities $(u, v)$, and magnetic field components $(a, b)$. -/
def mrswState (h u v a b : ℝ) : Fin 5 → ℝ :=
  vec5 h (h * u) (h * v) (h * a) (h * b)

theorem mrswState_def (h u v a b : ℝ) :
    mrswState h u v a b = vec5 h (h * u) (h * v) (h * a) (h * b) := by rfl

@[simp, grind =] theorem mrswState_zero (h u v a b : ℝ) : mrswState h u v a b 0 = h := by rfl
@[simp, grind =] theorem mrswState_one (h u v a b : ℝ) : mrswState h u v a b 1 = h * u := by rfl
@[simp, grind =] theorem mrswState_two (h u v a b : ℝ) : mrswState h u v a b 2 = h * v := by rfl
@[simp, grind =] theorem mrswState_three (h u v a b : ℝ) :
    mrswState h u v a b 3 = h * a := by rfl
@[simp, grind =] theorem mrswState_four (h u v a b : ℝ) : mrswState h u v a b 4 = h * b := by rfl

/-- Fluid depth component $h = U_0$ of a conservative MRSW state `U : Fin 5 → ℝ`. -/
def depthH (U : Fin 5 → ℝ) : ℝ := U 0

/-- Zonal momentum component $h u = U_1$ of a conservative MRSW state `U : Fin 5 → ℝ`. -/
def momU (U : Fin 5 → ℝ) : ℝ := U 1

/-- Meridional momentum component $h v = U_2$ of a conservative MRSW state `U : Fin 5 → ℝ`. -/
def momV (U : Fin 5 → ℝ) : ℝ := U 2

/-- Zonal magnetic flux component $h a = U_3$ of a conservative MRSW state `U : Fin 5 → ℝ`. -/
def magFluxA (U : Fin 5 → ℝ) : ℝ := U 3

/-- Meridional magnetic flux component $h b = U_4$ of a conservative MRSW state `U : Fin 5 → ℝ`. -/
def magFluxB (U : Fin 5 → ℝ) : ℝ := U 4

/-- Zonal velocity $u = (h u) / h$ extracted from a conservative MRSW state `U : Fin 5 → ℝ`. -/
noncomputable def velU (U : Fin 5 → ℝ) : ℝ := U 1 / U 0

/-- Meridional velocity $v = (h v) / h$ extracted from a conservative MRSW state
`U : Fin 5 → ℝ`. -/
noncomputable def velV (U : Fin 5 → ℝ) : ℝ := U 2 / U 0

/-- Zonal magnetic field $a = (h a) / h$ extracted from a conservative MRSW state
`U : Fin 5 → ℝ`. -/
noncomputable def magA (U : Fin 5 → ℝ) : ℝ := U 3 / U 0

/-- Meridional magnetic field $b = (h b) / h$ extracted from a conservative MRSW state
`U : Fin 5 → ℝ`. -/
noncomputable def magB (U : Fin 5 → ℝ) : ℝ := U 4 / U 0

@[simp, grind =] theorem depthH_apply (U : Fin 5 → ℝ) : depthH U = U 0 := by rfl
@[simp, grind =] theorem momU_apply (U : Fin 5 → ℝ) : momU U = U 1 := by rfl
@[simp, grind =] theorem momV_apply (U : Fin 5 → ℝ) : momV U = U 2 := by rfl
@[simp, grind =] theorem magFluxA_apply (U : Fin 5 → ℝ) : magFluxA U = U 3 := by rfl
@[simp, grind =] theorem magFluxB_apply (U : Fin 5 → ℝ) : magFluxB U = U 4 := by rfl
@[simp, grind =] theorem velU_apply (U : Fin 5 → ℝ) : velU U = U 1 / U 0 := by rfl
@[simp, grind =] theorem velV_apply (U : Fin 5 → ℝ) : velV U = U 2 / U 0 := by rfl
@[simp, grind =] theorem magA_apply (U : Fin 5 → ℝ) : magA U = U 3 / U 0 := by rfl
@[simp, grind =] theorem magB_apply (U : Fin 5 → ℝ) : magB U = U 4 / U 0 := by rfl

/-- Standard second unit vector $\bm e_2 = (0, 1, 0, 0, 0)^\top$ on `Fin 5 → ℝ`. -/
def e2Vec1D : Fin 5 → ℝ := vec5 0 1 0 0 0

theorem e2Vec1D_def : e2Vec1D = vec5 0 1 0 0 0 := by rfl

@[simp, grind =] theorem e2Vec1D_zero : e2Vec1D 0 = 0 := by rfl
@[simp, grind =] theorem e2Vec1D_one : e2Vec1D 1 = 1 := by rfl
@[simp, grind =] theorem e2Vec1D_two : e2Vec1D 2 = 0 := by rfl
@[simp, grind =] theorem e2Vec1D_three : e2Vec1D 3 = 0 := by rfl
@[simp, grind =] theorem e2Vec1D_four : e2Vec1D 4 = 0 := by rfl

/-- Six-component 1-D augmented state $\bm W = (\bm U, B)^\top$ on `Fin 6 → ℝ`. -/
def augState1D (U : Fin 5 → ℝ) (B : ℝ) : Fin 6 → ℝ
  | 0 => U 0
  | 1 => U 1
  | 2 => U 2
  | 3 => U 3
  | 4 => U 4
  | 5 => B

theorem augState1D_def (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B = fun i : Fin 6 ↦ match i with
      | 0 => U 0 | 1 => U 1 | 2 => U 2 | 3 => U 3 | 4 => U 4 | 5 => B := by rfl

@[simp, grind =] theorem augState1D_zero (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 0 = U 0 := by rfl
@[simp, grind =] theorem augState1D_one (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 1 = U 1 := by rfl
@[simp, grind =] theorem augState1D_two (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 2 = U 2 := by rfl
@[simp, grind =] theorem augState1D_three (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 3 = U 3 := by rfl
@[simp, grind =] theorem augState1D_four (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 4 = U 4 := by rfl
@[simp, grind =] theorem augState1D_five (U : Fin 5 → ℝ) (B : ℝ) :
    augState1D U B 5 = B := by rfl

/-- Conservative 5-component projection of a 1-D augmented state `W : Fin 6 → ℝ`. -/
def baseState1D (W : Fin 6 → ℝ) : Fin 5 → ℝ :=
  vec5 (W 0) (W 1) (W 2) (W 3) (W 4)

@[simp, grind =] theorem baseState1D_apply (W : Fin 6 → ℝ) (i : Fin 5) :
    baseState1D W i = W ⟨i.1, by omega⟩ := by
  fin_cases i <;> rfl

@[simp, grind =] theorem baseState1D_augState1D (U : Fin 5 → ℝ) (B : ℝ) :
    baseState1D (augState1D U B) = U := by
  ext i; fin_cases i <;> rfl

/-- Seven-component 2-D augmented state $\bm W = (\bm U, A, B)^\top$ on `Fin 7 → ℝ`. -/
def augState2D (U : Fin 5 → ℝ) (A B : ℝ) : Fin 7 → ℝ
  | 0 => U 0
  | 1 => U 1
  | 2 => U 2
  | 3 => U 3
  | 4 => U 4
  | 5 => A
  | 6 => B

theorem augState2D_def (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B = fun i : Fin 7 ↦ match i with
      | 0 => U 0 | 1 => U 1 | 2 => U 2 | 3 => U 3 | 4 => U 4 | 5 => A | 6 => B := by rfl

@[simp, grind =] theorem augState2D_zero (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 0 = U 0 := by rfl
@[simp, grind =] theorem augState2D_one (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 1 = U 1 := by rfl
@[simp, grind =] theorem augState2D_two (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 2 = U 2 := by rfl
@[simp, grind =] theorem augState2D_three (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 3 = U 3 := by rfl
@[simp, grind =] theorem augState2D_four (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 4 = U 4 := by rfl
@[simp, grind =] theorem augState2D_five (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 5 = A := by rfl
@[simp, grind =] theorem augState2D_six (U : Fin 5 → ℝ) (A B : ℝ) :
    augState2D U A B 6 = B := by rfl

/-- Conservative 5-component projection of a 2-D augmented state `W : Fin 7 → ℝ`. -/
def baseState2D (W : Fin 7 → ℝ) : Fin 5 → ℝ :=
  vec5 (W 0) (W 1) (W 2) (W 3) (W 4)

@[simp, grind =] theorem baseState2D_apply (W : Fin 7 → ℝ) (i : Fin 5) :
    baseState2D W i = W ⟨i.1, by omega⟩ := by
  fin_cases i <;> rfl

@[simp, grind =] theorem baseState2D_augState2D (U : Fin 5 → ℝ) (A B : ℝ) :
    baseState2D (augState2D U A B) = U := by
  ext i; fin_cases i <;> rfl

/-! ### 1-D Fluxes, Godunov–Powell Matrix, Sources, and Equilibrium Matrix -/

/-- Meridional physical flux $\bm F(\bm U)$ (identical to the 2-D $y$-flux $\bm F^y(\bm U)$):
$$\bm F(\bm U) = \left(h v,\; h u v - h a b,\; h v^2 + \frac{g}{2} h^2 - h b^2,\;
  h a v - h b u,\; 0\right)^\top.$$ -/
noncomputable def flux1D (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 (U 2)
    (U 1 * U 2 / U 0 - U 3 * U 4 / U 0)
    (U 2 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 4 ^ 2 / U 0)
    (U 3 * U 2 / U 0 - U 1 * U 4 / U 0)
    0

theorem flux1D_def (g : ℝ) (U : Fin 5 → ℝ) :
    flux1D g U = vec5 (U 2)
      (U 1 * U 2 / U 0 - U 3 * U 4 / U 0)
      (U 2 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 4 ^ 2 / U 0)
      (U 3 * U 2 / U 0 - U 1 * U 4 / U 0)
      0 := by rfl

@[simp, grind =] theorem flux1D_zero (g : ℝ) (U : Fin 5 → ℝ) : flux1D g U 0 = U 2 := by rfl
@[simp, grind =] theorem flux1D_one (g : ℝ) (U : Fin 5 → ℝ) :
    flux1D g U 1 = U 1 * U 2 / U 0 - U 3 * U 4 / U 0 := by rfl
@[simp, grind =] theorem flux1D_two (g : ℝ) (U : Fin 5 → ℝ) :
    flux1D g U 2 = U 2 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 4 ^ 2 / U 0 := by rfl
@[simp, grind =] theorem flux1D_three (g : ℝ) (U : Fin 5 → ℝ) :
    flux1D g U 3 = U 3 * U 2 / U 0 - U 1 * U 4 / U 0 := by rfl
@[simp, grind =] theorem flux1D_four (g : ℝ) (U : Fin 5 → ℝ) : flux1D g U 4 = 0 := by rfl

/-- 1-D (and 2-D $y$-directional) Godunov–Powell nonconservative matrix $Q(\bm U) = Q^y(\bm U)$
whose fifth column is $(0, -a, -b, -u, -v)^\top$ and whose other columns vanish. -/
noncomputable def powellMatrix1D (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 4 => -(U 3 / U 0)
    | 2, 4 => -(U 4 / U 0)
    | 3, 4 => -(U 1 / U 0)
    | 4, 4 => -(U 2 / U 0)
    | _, _ => 0

theorem powellMatrix1D_def (U : Fin 5 → ℝ) :
    powellMatrix1D U = Matrix.of fun i j ↦
      match i, j with
      | 1, 4 => -(U 3 / U 0)
      | 2, 4 => -(U 4 / U 0)
      | 3, 4 => -(U 1 / U 0)
      | 4, 4 => -(U 2 / U 0)
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem powellMatrix1D_mulVec (U dU : Fin 5 → ℝ) :
    (powellMatrix1D U).mulVec dU =
      vec5 0 (-(U 3 / U 0) * dU 4) (-(U 4 / U 0) * dU 4)
        (-(U 1 / U 0) * dU 4) (-(U 2 / U 0) * dU 4) := by
  ext i
  fin_cases i <;>
    simp [powellMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- 1-D geometric and Coriolis source vector
$\bm S(\bm U) = (0, f h v, -f h u - g h Z_y, 0, 0)^\top$. -/
def source1D (g f dZy : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 0 (f * U 2) (-f * U 1 - g * U 0 * dZy) 0 0

theorem source1D_def (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U = vec5 0 (f * U 2) (-f * U 1 - g * U 0 * dZy) 0 0 := by rfl

@[simp, grind =] theorem source1D_zero (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U 0 = 0 := by rfl
@[simp, grind =] theorem source1D_one (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U 1 = f * U 2 := by rfl
@[simp, grind =] theorem source1D_two (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U 2 = -f * U 1 - g * U 0 * dZy := by rfl
@[simp, grind =] theorem source1D_three (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U 3 = 0 := by rfl
@[simp, grind =] theorem source1D_four (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source1D g f dZy U 4 = 0 := by rfl

/-- 1-D (and 2-D $y$-directional) equilibrium variable vector $\bm E = (h v, u, E, a, h b)^\top$. -/
def equilVec1D (hv u E a hb : ℝ) : Fin 5 → ℝ := vec5 hv u E a hb

theorem equilVec1D_def (hv u E a hb : ℝ) : equilVec1D hv u E a hb = vec5 hv u E a hb := by rfl

@[simp, grind =] theorem equilVec1D_zero (hv u E a hb : ℝ) : equilVec1D hv u E a hb 0 = hv := by rfl
@[simp, grind =] theorem equilVec1D_one (hv u E a hb : ℝ) : equilVec1D hv u E a hb 1 = u := by rfl
@[simp, grind =] theorem equilVec1D_two (hv u E a hb : ℝ) : equilVec1D hv u E a hb 2 = E := by rfl
@[simp, grind =] theorem equilVec1D_three (hv u E a hb : ℝ) : equilVec1D hv u E a hb 3 = a := by rfl
@[simp, grind =] theorem equilVec1D_four (hv u E a hb : ℝ) : equilVec1D hv u E a hb 4 = hb := by rfl

/-- 1-D (and 2-D $y$-directional) equilibrium transformation matrix $M(\bm U) = M^y(\bm U)$:
$$M(\bm U) = \begin{pmatrix}
  1 & 0 & 0 & 0 & 0 \\
  u & h v & 0 & -h b & 0 \\
  v & 0 & h & 0 & 0 \\
  a & -h b & 0 & h v & 0 \\
  0 & 0 & 0 & 0 & v
\end{pmatrix}.$$ -/
noncomputable def equilMatrix1D (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 0 => U 1 / U 0
    | 1, 1 => U 2
    | 1, 3 => -U 4
    | 2, 0 => U 2 / U 0
    | 2, 2 => U 0
    | 3, 0 => U 3 / U 0
    | 3, 1 => -U 4
    | 3, 3 => U 2
    | 4, 4 => U 2 / U 0
    | _, _ => 0

theorem equilMatrix1D_def (U : Fin 5 → ℝ) :
    equilMatrix1D U = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => U 1 / U 0
      | 1, 1 => U 2
      | 1, 3 => -U 4
      | 2, 0 => U 2 / U 0
      | 2, 2 => U 0
      | 3, 0 => U 3 / U 0
      | 3, 1 => -U 4
      | 3, 3 => U 2
      | 4, 4 => U 2 / U 0
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem equilMatrix1D_mulVec (U dE : Fin 5 → ℝ) :
    (equilMatrix1D U).mulVec dE =
      vec5 (dE 0)
        (U 1 / U 0 * dE 0 + U 2 * dE 1 - U 4 * dE 3)
        (U 2 / U 0 * dE 0 + U 0 * dE 2)
        (U 3 / U 0 * dE 0 - U 4 * dE 1 + U 2 * dE 3)
        (U 2 / U 0 * dE 4) := by
  ext i
  fin_cases i <;>
    simp [equilMatrix1D, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- 1-D augmented global flux $\bm H(\bm W) = (\bm K, v B)^\top$ on `Fin 6 → ℝ`. -/
def augFlux1D (K : Fin 5 → ℝ) (v B : ℝ) : Fin 6 → ℝ :=
  augState1D K (v * B)

theorem augFlux1D_def (K : Fin 5 → ℝ) (v B : ℝ) : augFlux1D K v B = augState1D K (v * B) := by rfl

@[simp, grind =] theorem augFlux1D_zero (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 0 = K 0 := by rfl
@[simp, grind =] theorem augFlux1D_one (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 1 = K 1 := by rfl
@[simp, grind =] theorem augFlux1D_two (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 2 = K 2 := by rfl
@[simp, grind =] theorem augFlux1D_three (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 3 = K 3 := by rfl
@[simp, grind =] theorem augFlux1D_four (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 4 = K 4 := by rfl
@[simp, grind =] theorem augFlux1D_five (K : Fin 5 → ℝ) (v B : ℝ) :
    augFlux1D K v B 5 = v * B := by rfl

/-! ### 2-D Directional Fluxes, Godunov–Powell Matrices, Sources, and Equilibrium Matrices -/

/-- Zonal physical flux $\bm F^x(\bm U)$:
$$\bm F^x(\bm U) = \left(h u,\; h u^2 + \frac{g}{2} h^2 - h a^2,\; h u v - h a b,\; 0,\;
  h b u - h a v\right)^\top.$$ -/
noncomputable def flux2DX (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 (U 1)
    (U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 3 ^ 2 / U 0)
    (U 1 * U 2 / U 0 - U 3 * U 4 / U 0)
    0
    (U 4 * U 1 / U 0 - U 3 * U 2 / U 0)

theorem flux2DX_def (g : ℝ) (U : Fin 5 → ℝ) :
    flux2DX g U = vec5 (U 1)
      (U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 3 ^ 2 / U 0)
      (U 1 * U 2 / U 0 - U 3 * U 4 / U 0)
      0
      (U 4 * U 1 / U 0 - U 3 * U 2 / U 0) := by rfl

@[simp, grind =] theorem flux2DX_zero (g : ℝ) (U : Fin 5 → ℝ) : flux2DX g U 0 = U 1 := by rfl
@[simp, grind =] theorem flux2DX_one (g : ℝ) (U : Fin 5 → ℝ) :
    flux2DX g U 1 = U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2 - U 3 ^ 2 / U 0 := by rfl
@[simp, grind =] theorem flux2DX_two (g : ℝ) (U : Fin 5 → ℝ) :
    flux2DX g U 2 = U 1 * U 2 / U 0 - U 3 * U 4 / U 0 := by rfl
@[simp, grind =] theorem flux2DX_three (g : ℝ) (U : Fin 5 → ℝ) : flux2DX g U 3 = 0 := by rfl
@[simp, grind =] theorem flux2DX_four (g : ℝ) (U : Fin 5 → ℝ) :
    flux2DX g U 4 = U 4 * U 1 / U 0 - U 3 * U 2 / U 0 := by rfl

/-- Meridional physical flux $\bm F^y(\bm U)$, coinciding with `flux1D`. -/
noncomputable def flux2DY (g : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ := flux1D g U

theorem flux2DY_def (g : ℝ) (U : Fin 5 → ℝ) : flux2DY g U = flux1D g U := by rfl

@[simp, grind =] theorem flux2DY_apply (g : ℝ) (U : Fin 5 → ℝ) (i : Fin 5) :
    flux2DY g U i = flux1D g U i := by rfl

/-- 2-D $x$-directional Godunov–Powell matrix $Q^x(\bm U)$ whose fourth column is
$(0, -a, -b, -u, -v)^\top$ and whose other columns vanish. -/
noncomputable def powellMatrix2DX (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 3 => -(U 3 / U 0)
    | 2, 3 => -(U 4 / U 0)
    | 3, 3 => -(U 1 / U 0)
    | 4, 3 => -(U 2 / U 0)
    | _, _ => 0

theorem powellMatrix2DX_def (U : Fin 5 → ℝ) :
    powellMatrix2DX U = Matrix.of fun i j ↦
      match i, j with
      | 1, 3 => -(U 3 / U 0)
      | 2, 3 => -(U 4 / U 0)
      | 3, 3 => -(U 1 / U 0)
      | 4, 3 => -(U 2 / U 0)
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem powellMatrix2DX_mulVec (U dU : Fin 5 → ℝ) :
    (powellMatrix2DX U).mulVec dU =
      vec5 0 (-(U 3 / U 0) * dU 3) (-(U 4 / U 0) * dU 3)
        (-(U 1 / U 0) * dU 3) (-(U 2 / U 0) * dU 3) := by
  ext i
  fin_cases i <;>
    simp [powellMatrix2DX, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- 2-D $y$-directional Godunov–Powell matrix $Q^y(\bm U)$, coinciding with `powellMatrix1D`. -/
noncomputable def powellMatrix2DY (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  powellMatrix1D U

theorem powellMatrix2DY_def (U : Fin 5 → ℝ) : powellMatrix2DY U = powellMatrix1D U := by rfl

@[simp, grind =]
theorem powellMatrix2DY_mulVec (U dU : Fin 5 → ℝ) :
    (powellMatrix2DY U).mulVec dU = (powellMatrix1D U).mulVec dU := by rfl

/-- 2-D $x$-directional source vector $\bm S^x(\bm U) = (0, f h v - g h Z_x, 0, 0, 0)^\top$. -/
def source2DX (g f dZx : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 0 (f * U 2 - g * U 0 * dZx) 0 0 0

theorem source2DX_def (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U = vec5 0 (f * U 2 - g * U 0 * dZx) 0 0 0 := by rfl

@[simp, grind =] theorem source2DX_zero (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U 0 = 0 := by rfl
@[simp, grind =] theorem source2DX_one (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U 1 = f * U 2 - g * U 0 * dZx := by rfl
@[simp, grind =] theorem source2DX_two (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U 2 = 0 := by rfl
@[simp, grind =] theorem source2DX_three (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U 3 = 0 := by rfl
@[simp, grind =] theorem source2DX_four (g f dZx : ℝ) (U : Fin 5 → ℝ) :
    source2DX g f dZx U 4 = 0 := by rfl

/-- 2-D $y$-directional source vector $\bm S^y(\bm U) = (0, 0, -f h u - g h Z_y, 0, 0)^\top$. -/
def source2DY (g f dZy : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  vec5 0 0 (-f * U 1 - g * U 0 * dZy) 0 0

theorem source2DY_def (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U = vec5 0 0 (-f * U 1 - g * U 0 * dZy) 0 0 := by rfl

@[simp, grind =] theorem source2DY_zero (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U 0 = 0 := by rfl
@[simp, grind =] theorem source2DY_one (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U 1 = 0 := by rfl
@[simp, grind =] theorem source2DY_two (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U 2 = -f * U 1 - g * U 0 * dZy := by rfl
@[simp, grind =] theorem source2DY_three (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U 3 = 0 := by rfl
@[simp, grind =] theorem source2DY_four (g f dZy : ℝ) (U : Fin 5 → ℝ) :
    source2DY g f dZy U 4 = 0 := by rfl

/-- 2-D $x$-directional equilibrium variable vector $\bm E^x = (h u, E^x, v, h a, b)^\top$. -/
def equilVec2DX (hu Ex v ha b : ℝ) : Fin 5 → ℝ := vec5 hu Ex v ha b

theorem equilVec2DX_def (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b = vec5 hu Ex v ha b := by rfl

@[simp, grind =] theorem equilVec2DX_zero (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b 0 = hu := by rfl
@[simp, grind =] theorem equilVec2DX_one (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b 1 = Ex := by rfl
@[simp, grind =] theorem equilVec2DX_two (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b 2 = v := by rfl
@[simp, grind =] theorem equilVec2DX_three (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b 3 = ha := by rfl
@[simp, grind =] theorem equilVec2DX_four (hu Ex v ha b : ℝ) :
    equilVec2DX hu Ex v ha b 4 = b := by rfl

/-- 2-D $y$-directional equilibrium variable vector $\bm E^y = (h v, u, E^y, a, h b)^\top$. -/
def equilVec2DY (hv u Ey a hb : ℝ) : Fin 5 → ℝ := equilVec1D hv u Ey a hb

theorem equilVec2DY_def (hv u Ey a hb : ℝ) :
    equilVec2DY hv u Ey a hb = equilVec1D hv u Ey a hb := by rfl

@[simp, grind =] theorem equilVec2DY_apply (hv u Ey a hb : ℝ) (i : Fin 5) :
    equilVec2DY hv u Ey a hb i = equilVec1D hv u Ey a hb i := by rfl

/-- 2-D $x$-directional equilibrium transformation matrix $M^x(\bm U)$:
$$M^x(\bm U) = \begin{pmatrix}
  1 & 0 & 0 & 0 & 0 \\
  u & h & 0 & 0 & 0 \\
  v & 0 & h u & 0 & -h a \\
  0 & 0 & 0 & u & 0 \\
  b & 0 & -h a & 0 & h u
\end{pmatrix}.$$ -/
noncomputable def equilMatrix2DX (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 0 => U 1 / U 0
    | 1, 1 => U 0
    | 2, 0 => U 2 / U 0
    | 2, 2 => U 1
    | 2, 4 => -U 3
    | 3, 3 => U 1 / U 0
    | 4, 0 => U 4 / U 0
    | 4, 2 => -U 3
    | 4, 4 => U 1
    | _, _ => 0

theorem equilMatrix2DX_def (U : Fin 5 → ℝ) :
    equilMatrix2DX U = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => U 1 / U 0
      | 1, 1 => U 0
      | 2, 0 => U 2 / U 0
      | 2, 2 => U 1
      | 2, 4 => -U 3
      | 3, 3 => U 1 / U 0
      | 4, 0 => U 4 / U 0
      | 4, 2 => -U 3
      | 4, 4 => U 1
      | _, _ => 0 := by rfl

@[simp, grind =]
theorem equilMatrix2DX_mulVec (U dE : Fin 5 → ℝ) :
    (equilMatrix2DX U).mulVec dE =
      vec5 (dE 0)
        (U 1 / U 0 * dE 0 + U 0 * dE 1)
        (U 2 / U 0 * dE 0 + U 1 * dE 2 - U 3 * dE 4)
        (U 1 / U 0 * dE 3)
        (U 4 / U 0 * dE 0 - U 3 * dE 2 + U 1 * dE 4) := by
  ext i
  fin_cases i <;>
    simp [equilMatrix2DX, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

/-- 2-D $y$-directional equilibrium transformation matrix $M^y(\bm U)$, coinciding with
`equilMatrix1D`. -/
noncomputable def equilMatrix2DY (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  equilMatrix1D U

theorem equilMatrix2DY_def (U : Fin 5 → ℝ) : equilMatrix2DY U = equilMatrix1D U := by rfl

@[simp, grind =]
theorem equilMatrix2DY_mulVec (U dE : Fin 5 → ℝ) :
    (equilMatrix2DY U).mulVec dE = (equilMatrix1D U).mulVec dE := by rfl

/-- 2-D $x$-directional augmented global flux
$\bm H^x(\bm W) = (\bm K^x, u A - (h b) u_y, u B + (h b) u_y)^\top$ on `Fin 7 → ℝ`. -/
def augFlux2DX (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) : Fin 7 → ℝ :=
  augState2D Kx (u * A - hb * uy) (u * B + hb * uy)

theorem augFlux2DX_def (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B = augState2D Kx (u * A - hb * uy) (u * B + hb * uy) := by rfl

@[simp, grind =] theorem augFlux2DX_zero (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 0 = Kx 0 := by rfl
@[simp, grind =] theorem augFlux2DX_one (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 1 = Kx 1 := by rfl
@[simp, grind =] theorem augFlux2DX_two (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 2 = Kx 2 := by rfl
@[simp, grind =] theorem augFlux2DX_three (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 3 = Kx 3 := by rfl
@[simp, grind =] theorem augFlux2DX_four (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 4 = Kx 4 := by rfl
@[simp, grind =] theorem augFlux2DX_five (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 5 = u * A - hb * uy := by rfl
@[simp, grind =] theorem augFlux2DX_six (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 6 = u * B + hb * uy := by rfl

/-- 2-D $y$-directional augmented global flux
$\bm H^y(\bm W) = (\bm K^y, v A + (h a) v_x, v B - (h a) v_x)^\top$ on `Fin 7 → ℝ`. -/
def augFlux2DY (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) : Fin 7 → ℝ :=
  augState2D Ky (v * A + ha * vx) (v * B - ha * vx)

theorem augFlux2DY_def (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B = augState2D Ky (v * A + ha * vx) (v * B - ha * vx) := by rfl

@[simp, grind =] theorem augFlux2DY_zero (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 0 = Ky 0 := by rfl
@[simp, grind =] theorem augFlux2DY_one (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 1 = Ky 1 := by rfl
@[simp, grind =] theorem augFlux2DY_two (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 2 = Ky 2 := by rfl
@[simp, grind =] theorem augFlux2DY_three (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 3 = Ky 3 := by rfl
@[simp, grind =] theorem augFlux2DY_four (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 4 = Ky 4 := by rfl
@[simp, grind =] theorem augFlux2DY_five (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 5 = v * A + ha * vx := by rfl
@[simp, grind =] theorem augFlux2DY_six (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 6 = v * B - ha * vx := by rfl

/-- Pointwise cancellation of the velocity-gradient cross terms in the sum of the sixth and
seventh components of $\bm H^x(\bm W)$. -/
theorem augFlux2DX_five_add_six (Kx : Fin 5 → ℝ) (u hb uy A B : ℝ) :
    augFlux2DX Kx u hb uy A B 5 + augFlux2DX Kx u hb uy A B 6 = u * (A + B) := by
  simp; ring

/-- Pointwise cancellation of the velocity-gradient cross terms in the sum of the sixth and
seventh components of $\bm H^y(\bm W)$. -/
theorem augFlux2DY_five_add_six (Ky : Fin 5 → ℝ) (v ha vx A B : ℝ) :
    augFlux2DY Ky v ha vx A B 5 + augFlux2DY Ky v ha vx A B 6 = v * (A + B) := by
  simp; ring

end Papers.arxiv_2312_02881
