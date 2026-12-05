module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Mémin, Long Li, Noé Lahaye, Gilles
   Tissot, Bertrand Chapron, "Linear wave solutions of a stochastic shallow water model",
   arXiv:2304.10183 (v1), https://arxiv.org/abs/2304.10183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stochastic Rotating Shallow Water Waves

Foundational 2D planar vector/matrix calculus operators, the stochastic transport operator
$\mathbb{D}_t$ under location uncertainty (LU), the nonlinear and linearized rotating shallow
water systems (RSW-LU), nondimensional Rossby and Burger parameters, and energy densities
for Mémin, Li, Lahaye, Tissot, and Chapron (2023).

## Main declarations

- `Papers.arxiv_2304_10183.Vec2`, `Mat2`, `Mat3C`: planar vectors and $2 \times 2$ / $3 \times 3$
  complex matrices.
- `Papers.arxiv_2304_10183.perp2`, `cross2`, `normSq2`, `outer2`, `frobeniusInner2`: planar
  orthogonal rotation, scalar cross product, squared norm, outer product, and Frobenius product.
- `Papers.arxiv_2304_10183.pdX`, `pdY`, `grad2`, `perpGrad2`, `div2`, `curl2`, `matDiv2`,
  `diffOp2`: planar partial derivatives, gradients, skew-gradients, divergence, curl, and tensor
  diffusion operators.
- `Papers.arxiv_2304_10183.stoTransportDrift`, `IsStochTransported`: drift operator and
  Itô-process formulation of the stochastic transport operator $\mathbb{D}_t \Theta$.
- `Papers.arxiv_2304_10183.IsNonlinearRSWLUPointwise`, `IsLinearizedRSWLUPointwise`: governing
  equations of nonlinear and linearized RSW-LU.
- `Papers.arxiv_2304_10183.rossbyRadius`, `burgerNumber`, `nonlinearEnergyDensity`,
  `linearEnergyDensity`, `perturbationEnergyDensity`: nondimensional parameters and energy
  densities.

## Source correspondence

- `rswlu_wave_arxiv.tex`, Section 2 (`eqs:sto-transp`,
  `eq:noise`, `eq:a`, `eqs:rswlu`, `eq:moment`, `eq:mass`, `eq:incomp`, `eq:energy`, lines
  180–214), Section 3 (`eq. 3.8`, line 271), Section 4 (`eqs:rswlu-linear`,
  `total-energy-linear-sys`, lines 305–319), Section 4.4 (line 738), Section 5 (`eqs:omega-h`,
  line 782).
-/

public section

namespace Papers.arxiv_2304_10183

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Planar Vectors and Matrix Algebra -/

/-- Two-dimensional horizontal Euclidean vector `[x, y]ᵀ`. -/
abbrev Vec2 := Fin 2 → ℝ

/-- Real `2 × 2` planar matrix (e.g., quadratic variation tensor `a(x, t)`). -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Complex `3 × 3` matrix for planar wave dispersion operators `L(ω)`. -/
abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ

/-- Counterclockwise orthogonal rotation `u⊥ = [-v, u]ᵀ` for `u = [u, v]ᵀ`
(`rswlu_wave_arxiv.tex`, line 211). -/
def perp2 (u : Vec2) : Vec2 := ![-u 1, u 0]

theorem perp2_def (u : Vec2) : perp2 u = ![-u 1, u 0] := by unfold perp2; rfl

@[simp]
theorem perp2_zero (u : Vec2) : perp2 u 0 = -u 1 := by unfold perp2; rfl

@[simp]
theorem perp2_one (u : Vec2) : perp2 u 1 = u 0 := by unfold perp2; rfl

@[simp]
theorem perp2_perp2 (u : Vec2) : perp2 (perp2 u) = -u := by
  ext i
  fin_cases i <;> simp [perp2]

theorem dotProduct_perp2_self (u : Vec2) : dotProduct (perp2 u) u = 0 := by
  simp [dotProduct, Fin.sum_univ_two, perp2]
  ring

theorem dotProduct_self_perp2 (u : Vec2) : dotProduct u (perp2 u) = 0 := by
  simp [dotProduct, Fin.sum_univ_two, perp2]
  ring

theorem perp2_add (u v : Vec2) : perp2 (u + v) = perp2 u + perp2 v := by
  ext i
  fin_cases i <;> simp [perp2]; ring

theorem perp2_neg (u : Vec2) : perp2 (-u) = -perp2 u := by
  ext i
  fin_cases i <;> simp [perp2]

theorem perp2_smul (c : ℝ) (u : Vec2) : perp2 (c • u) = c • perp2 u := by
  ext i
  fin_cases i <;> simp [perp2]

/-- Squared Euclidean norm `|u|² = u₀² + u₁²` on `Vec2`. -/
def normSq2 (u : Vec2) : ℝ := u 0 ^ 2 + u 1 ^ 2

theorem normSq2_def (u : Vec2) : normSq2 u = u 0 ^ 2 + u 1 ^ 2 := by unfold normSq2; rfl

@[simp]
theorem normSq2_zero : normSq2 0 = 0 := by
  simp [normSq2]

theorem normSq2_nonneg (u : Vec2) : 0 ≤ normSq2 u := by
  unfold normSq2
  positivity

theorem normSq2_eq_zero {u : Vec2} : normSq2 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq2 at h
    have h0_nn : 0 ≤ u 0 ^ 2 := sq_nonneg (u 0)
    have h1_nn : 0 ≤ u 1 ^ 2 := sq_nonneg (u 1)
    have h0 : u 0 ^ 2 = 0 := by linarith
    have h1 : u 1 ^ 2 = 0 := by linarith
    ext i
    fin_cases i
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
  · rintro rfl
    exact normSq2_zero

theorem normSq2_eq_dotProduct (u : Vec2) : normSq2 u = dotProduct u u := by
  simp [normSq2, dotProduct, Fin.sum_univ_two, sq]

@[simp]
theorem normSq2_perp2 (u : Vec2) : normSq2 (perp2 u) = normSq2 u := by
  simp [normSq2, perp2]
  ring

/-- Scalar 2D cross product `a × b = a₀ b₁ - a₁ b₀` (`rswlu_wave_arxiv.tex`, line 367). -/
def cross2 (a b : Vec2) : ℝ := a 0 * b 1 - a 1 * b 0

theorem cross2_def (a b : Vec2) : cross2 a b = a 0 * b 1 - a 1 * b 0 := by unfold cross2; rfl

theorem cross2_eq_perp2_dot (a b : Vec2) : cross2 a b = dotProduct (perp2 a) b := by
  simp [cross2, perp2, dotProduct, Fin.sum_univ_two]
  ring

theorem cross2_eq_neg_dot_perp2 (a b : Vec2) : cross2 a b = -dotProduct a (perp2 b) := by
  simp [cross2, perp2, dotProduct, Fin.sum_univ_two]
  ring

@[simp]
theorem cross2_self (a : Vec2) : cross2 a a = 0 := by
  simp [cross2]
  ring

theorem cross2_skew (a b : Vec2) : cross2 a b = -cross2 b a := by
  simp [cross2]
  ring

theorem cross2_smul_left (c : ℝ) (a b : Vec2) : cross2 (c • a) b = c * cross2 a b := by
  simp [cross2]
  ring

theorem cross2_smul_right (c : ℝ) (a b : Vec2) : cross2 a (c • b) = c * cross2 a b := by
  simp [cross2]
  ring

theorem cross2_add_left (a₁ a₂ b : Vec2) :
    cross2 (a₁ + a₂) b = cross2 a₁ b + cross2 a₂ b := by
  simp [cross2]
  ring

theorem cross2_add_right (a b₁ b₂ : Vec2) :
    cross2 a (b₁ + b₂) = cross2 a b₁ + cross2 a b₂ := by
  simp [cross2]
  ring

/-- Rank-one outer product `a bᵀ` in `Mat2`. -/
def outer2 (a b : Vec2) : Mat2 := Matrix.of fun i j ↦ a i * b j

@[simp]
theorem outer2_apply (a b : Vec2) (i j : Fin 2) : outer2 a b i j = a i * b j := by
  unfold outer2; rfl

theorem outer2_transpose_self (a : Vec2) : (outer2 a a)ᵀ = outer2 a a := by
  ext i j
  simp [outer2, mul_comm]

theorem outer2_mulVec (a b v : Vec2) : (outer2 a b).mulVec v = dotProduct b v • a := by
  ext i
  simp [outer2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem dotProduct_outer2_mulVec (a b u v : Vec2) :
    dotProduct u ((outer2 a b).mulVec v) = dotProduct u a * dotProduct b v := by
  rw [outer2_mulVec]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Frobenius inner product `[A, B]_F = Tr(Aᵀ B)` on `2 × 2` real matrices
(`rswlu_wave_arxiv.tex`, line 782). -/
def frobeniusInner2 (A B : Mat2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j

theorem frobeniusInner2_def (A B : Mat2) :
    frobeniusInner2 A B = ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j := by
  unfold frobeniusInner2; rfl

theorem frobeniusInner2_eq_trace (A B : Mat2) :
    frobeniusInner2 A B = Matrix.trace (Aᵀ * B) := by
  simp [frobeniusInner2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem frobeniusInner2_symm (A B : Mat2) : frobeniusInner2 A B = frobeniusInner2 B A := by
  simp only [frobeniusInner2]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

@[simp]
theorem frobeniusInner2_zero_left (B : Mat2) : frobeniusInner2 0 B = 0 := by
  simp [frobeniusInner2]

@[simp]
theorem frobeniusInner2_zero_right (A : Mat2) : frobeniusInner2 A 0 = 0 := by
  simp [frobeniusInner2]

theorem frobeniusInner2_smul_right (c : ℝ) (A B : Mat2) :
    frobeniusInner2 A (c • B) = c * frobeniusInner2 A B := by
  simp [frobeniusInner2, Fin.sum_univ_two]
  ring

/-! ### 2. Planar Differential Operators and Vector Calculus Identities -/

/-- Horizontal `x`-partial derivative `∂_x f(x)` via `fderiv ℝ f x ![1, 0]`. -/
noncomputable def pdX (f : Vec2 → ℝ) (x : Vec2) : ℝ := fderiv ℝ f x ![1, 0]

/-- Horizontal `y`-partial derivative `∂_y f(x)` via `fderiv ℝ f x ![0, 1]`. -/
noncomputable def pdY (f : Vec2 → ℝ) (x : Vec2) : ℝ := fderiv ℝ f x ![0, 1]

theorem pdX_def (f : Vec2 → ℝ) (x : Vec2) : pdX f x = fderiv ℝ f x ![1, 0] := by
  unfold pdX; rfl

theorem pdY_def (f : Vec2 → ℝ) (x : Vec2) : pdY f x = fderiv ℝ f x ![0, 1] := by
  unfold pdY; rfl

/-- Horizontal gradient `∇f = [∂_x f, ∂_y f]ᵀ` (`rswlu_wave_arxiv.tex`, line 211). -/
noncomputable def grad2 (f : Vec2 → ℝ) (x : Vec2) : Vec2 := ![pdX f x, pdY f x]

/-- Orthogonal gradient `∇⊥ f = [-∂_y f, ∂_x f]ᵀ` (`rswlu_wave_arxiv.tex`, line 211). -/
noncomputable def perpGrad2 (f : Vec2 → ℝ) (x : Vec2) : Vec2 := perp2 (grad2 f x)

theorem grad2_def (f : Vec2 → ℝ) (x : Vec2) : grad2 f x = ![pdX f x, pdY f x] := by
  unfold grad2; rfl

theorem perpGrad2_def (f : Vec2 → ℝ) (x : Vec2) : perpGrad2 f x = perp2 (grad2 f x) := by
  unfold perpGrad2; rfl

@[simp]
theorem grad2_zero (f : Vec2 → ℝ) (x : Vec2) : grad2 f x 0 = pdX f x := by
  unfold grad2; rfl

@[simp]
theorem grad2_one (f : Vec2 → ℝ) (x : Vec2) : grad2 f x 1 = pdY f x := by
  unfold grad2; rfl

@[simp]
theorem perpGrad2_zero (f : Vec2 → ℝ) (x : Vec2) : perpGrad2 f x 0 = -pdY f x := by
  unfold perpGrad2; simp

@[simp]
theorem perpGrad2_one (f : Vec2 → ℝ) (x : Vec2) : perpGrad2 f x 1 = pdX f x := by
  unfold perpGrad2; simp

theorem perpGrad2_dot_grad2 (f : Vec2 → ℝ) (x : Vec2) :
    dotProduct (perpGrad2 f x) (grad2 f x) = 0 := by
  unfold perpGrad2
  exact dotProduct_perp2_self (grad2 f x)

/-- Planar divergence `∇ · u = ∂_x u₀ + ∂_y u₁` (`rswlu_wave_arxiv.tex`, line 65). -/
noncomputable def div2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  pdX (fun y ↦ u y 0) x + pdY (fun y ↦ u y 1) x

/-- Planar scalar curl / relative vorticity `∇ × u = ∂_x u₁ - ∂_y u₀`
(`rswlu_wave_arxiv.tex`, line 782). -/
noncomputable def curl2 (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  pdX (fun y ↦ u y 1) x - pdY (fun y ↦ u y 0) x

theorem div2_def (u : Vec2 → Vec2) (x : Vec2) :
    div2 u x = pdX (fun y ↦ u y 0) x + pdY (fun y ↦ u y 1) x := by
  unfold div2; rfl

theorem curl2_def (u : Vec2 → Vec2) (x : Vec2) :
    curl2 u x = pdX (fun y ↦ u y 1) x - pdY (fun y ↦ u y 0) x := by
  unfold curl2; rfl

theorem div2_perp2 (u : Vec2 → Vec2) (x : Vec2) :
    div2 (fun y ↦ perp2 (u y)) x = -curl2 u x := by
  have hneg : pdX (fun y ↦ -u y 1) x = -pdX (fun y ↦ u y 1) x := by
    simp [pdX]
  simp only [div2, curl2, perp2_zero, perp2_one, hneg]
  ring

theorem curl2_perp2 (u : Vec2 → Vec2) (x : Vec2) :
    curl2 (fun y ↦ perp2 (u y)) x = div2 u x := by
  have hneg : pdY (fun y ↦ -u y 1) x = -pdY (fun y ↦ u y 1) x := by
    simp [pdY]
  simp only [div2, curl2, perp2_zero, perp2_one, hneg]
  ring

/-- Row-wise divergence `(∇ · a)_i = ∂_x a_{i,0} + ∂_y a_{i,1}` of a `2 × 2` tensor field
(`rswlu_wave_arxiv.tex`, line 185). -/
noncomputable def matDiv2 (a : Vec2 → Mat2) (x : Vec2) : Vec2 :=
  ![pdX (fun y ↦ a y 0 0) x + pdY (fun y ↦ a y 0 1) x,
    pdX (fun y ↦ a y 1 0) x + pdY (fun y ↦ a y 1 1) x]

theorem matDiv2_def (a : Vec2 → Mat2) (x : Vec2) :
    matDiv2 a x =
      ![pdX (fun y ↦ a y 0 0) x + pdY (fun y ↦ a y 0 1) x,
        pdX (fun y ↦ a y 1 0) x + pdY (fun y ↦ a y 1 1) x] := by
  unfold matDiv2; rfl

@[simp]
theorem matDiv2_zero (a : Vec2 → Mat2) (x : Vec2) :
    matDiv2 a x 0 = pdX (fun y ↦ a y 0 0) x + pdY (fun y ↦ a y 0 1) x := by
  unfold matDiv2; rfl

@[simp]
theorem matDiv2_one (a : Vec2 → Mat2) (x : Vec2) :
    matDiv2 a x 1 = pdX (fun y ↦ a y 1 0) x + pdY (fun y ↦ a y 1 1) x := by
  unfold matDiv2; rfl

/-- Anisotropic diffusion operator `∇ · (a ∇f)` (`rswlu_wave_arxiv.tex`, line 185). -/
noncomputable def diffOp2 (a : Vec2 → Mat2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  div2 (fun y ↦ (a y).mulVec (grad2 f y)) x

theorem diffOp2_def (a : Vec2 → Mat2) (f : Vec2 → ℝ) (x : Vec2) :
    diffOp2 a f x = div2 (fun y ↦ (a y).mulVec (grad2 f y)) x := by
  unfold diffOp2; rfl

/-- Componentwise anisotropic vector diffusion `∇ · (a ∇u)` (`rswlu_wave_arxiv.tex`, line 223). -/
noncomputable def vecDiffOp2 (a : Vec2 → Mat2) (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  ![diffOp2 a (fun y ↦ u y 0) x, diffOp2 a (fun y ↦ u y 1) x]

theorem vecDiffOp2_def (a : Vec2 → Mat2) (u : Vec2 → Vec2) (x : Vec2) :
    vecDiffOp2 a u x = ![diffOp2 a (fun y ↦ u y 0) x, diffOp2 a (fun y ↦ u y 1) x] := by
  unfold vecDiffOp2; rfl

@[simp]
theorem vecDiffOp2_zero (a : Vec2 → Mat2) (u : Vec2 → Vec2) (x : Vec2) :
    vecDiffOp2 a u x 0 = diffOp2 a (fun y ↦ u y 0) x := by
  unfold vecDiffOp2; rfl

@[simp]
theorem vecDiffOp2_one (a : Vec2 → Mat2) (u : Vec2 → Vec2) (x : Vec2) :
    vecDiffOp2 a u x 1 = diffOp2 a (fun y ↦ u y 1) x := by
  unfold vecDiffOp2; rfl

/-- Scalar advection `(v · ∇)f` (`rswlu_wave_arxiv.tex`, line 68). -/
noncomputable def advectScalar2 (v : Vec2 → Vec2) (f : Vec2 → ℝ) (x : Vec2) : ℝ :=
  dotProduct (v x) (grad2 f x)

theorem advectScalar2_def (v : Vec2 → Vec2) (f : Vec2 → ℝ) (x : Vec2) :
    advectScalar2 v f x = dotProduct (v x) (grad2 f x) := by
  unfold advectScalar2; rfl

/-- Vector advection `(v · ∇)u` (`rswlu_wave_arxiv.tex`, line 223). -/
noncomputable def advectVec2 (v u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  ![advectScalar2 v (fun y ↦ u y 0) x, advectScalar2 v (fun y ↦ u y 1) x]

theorem advectVec2_def (v u : Vec2 → Vec2) (x : Vec2) :
    advectVec2 v u x = ![advectScalar2 v (fun y ↦ u y 0) x, advectScalar2 v (fun y ↦ u y 1) x] := by
  unfold advectVec2; rfl

@[simp]
theorem advectVec2_zero (v u : Vec2 → Vec2) (x : Vec2) :
    advectVec2 v u x 0 = advectScalar2 v (fun y ↦ u y 0) x := by
  unfold advectVec2; rfl

@[simp]
theorem advectVec2_one (v u : Vec2 → Vec2) (x : Vec2) :
    advectVec2 v u x 1 = advectScalar2 v (fun y ↦ u y 1) x := by
  unfold advectVec2; rfl

/-- Gradient matrix `(∇u)_{i,j} = ∂_{x_i} u_j` (`rswlu_wave_arxiv.tex`, line 778). -/
noncomputable def gradMat2 (u : Vec2 → Vec2) (x : Vec2) : Mat2 :=
  Matrix.of fun i j ↦ if i = 0 then pdX (fun y ↦ u y j) x else pdY (fun y ↦ u y j) x

theorem gradMat2_def (u : Vec2 → Vec2) (x : Vec2) :
    gradMat2 u x =
      Matrix.of fun i j ↦ if i = 0 then pdX (fun y ↦ u y j) x else pdY (fun y ↦ u y j) x := by
  unfold gradMat2; rfl

@[simp]
theorem gradMat2_apply (u : Vec2 → Vec2) (x : Vec2) (i j : Fin 2) :
    gradMat2 u x i j = if i = 0 then pdX (fun y ↦ u y j) x else pdY (fun y ↦ u y j) x := by
  unfold gradMat2; rfl

/-- Skew-gradient matrix `(∇⊥ u)_{i,j} = (∇⊥)_i u_j` (`rswlu_wave_arxiv.tex`, line 778). -/
noncomputable def perpGradMat2 (u : Vec2 → Vec2) (x : Vec2) : Mat2 :=
  Matrix.of fun i j ↦ if i = 0 then -pdY (fun y ↦ u y j) x else pdX (fun y ↦ u y j) x

theorem perpGradMat2_def (u : Vec2 → Vec2) (x : Vec2) :
    perpGradMat2 u x =
      Matrix.of fun i j ↦ if i = 0 then -pdY (fun y ↦ u y j) x else pdX (fun y ↦ u y j) x := by
  unfold perpGradMat2; rfl

@[simp]
theorem perpGradMat2_apply (u : Vec2 → Vec2) (x : Vec2) (i j : Fin 2) :
    perpGradMat2 u x i j = if i = 0 then -pdY (fun y ↦ u y j) x else pdX (fun y ↦ u y j) x := by
  unfold perpGradMat2; rfl

/-- Orthogonal alignment `[∇⊥ u, ∇u]_F = 0` for any planar vector field `u`
(`rswlu_wave_arxiv.tex`, line 805). -/
@[simp]
theorem frobeniusInner2_perpGradMat2_gradMat2 (u : Vec2 → Vec2) (x : Vec2) :
    frobeniusInner2 (perpGradMat2 u x) (gradMat2 u x) = 0 := by
  simp [frobeniusInner2, perpGradMat2, gradMat2, Fin.sum_univ_two]
  ring

private lemma fderiv_pdX_apply {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x w : Vec2) :
    fderiv ℝ (pdX f) x w = fderiv ℝ (fderiv ℝ f) x w ![1, 0] := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y ![1, 0])
      (fderiv ℝ f x ∘SL 0 + (fderiv ℝ (fderiv ℝ f) x).flip ![1, 0]) x :=
    h1.hasFDerivAt.clm_apply (hasFDerivAt_const (![1, 0] : Vec2) x)
  have h3 := congrFun (congrArg DFunLike.coe h2.fderiv) w
  have hpd : pdX f = fun y ↦ fderiv ℝ f y ![1, 0] := funext (pdX_def f)
  rw [hpd]
  simpa using h3

private lemma fderiv_pdY_apply {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x w : Vec2) :
    fderiv ℝ (pdY f) x w = fderiv ℝ (fderiv ℝ f) x w ![0, 1] := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y ![0, 1])
      (fderiv ℝ f x ∘SL 0 + (fderiv ℝ (fderiv ℝ f) x).flip ![0, 1]) x :=
    h1.hasFDerivAt.clm_apply (hasFDerivAt_const (![0, 1] : Vec2) x)
  have h3 := congrFun (congrArg DFunLike.coe h2.fderiv) w
  have hpd : pdY f = fun y ↦ fderiv ℝ f y ![0, 1] := funext (pdY_def f)
  rw [hpd]
  simpa using h3

/-- Schwarz symmetry of mixed second partial derivatives `∂_x ∂_y f = ∂_y ∂_x f` for `C²`
planar functions. -/
theorem pdX_pdY_comm {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    pdX (pdY f) x = pdY (pdX f) x := by
  rw [pdX, pdY, fderiv_pdY_apply hf, fderiv_pdX_apply hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq ![1, 0] ![0, 1]

/-- Incompressibility of streamfunction flows: `∇ · (∇⊥ f) = 0` for `C²` scalar fields `f`. -/
theorem div2_perpGrad2 {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    div2 (perpGrad2 f) x = 0 := by
  have hneg : pdX (fun y ↦ -pdY f y) x = -pdX (pdY f) x := by
    simp [pdX]
  simp only [div2, perpGrad2_zero, perpGrad2_one, hneg]
  rw [pdX_pdY_comm hf x]
  ring

/-- Irrotationality of gradients: `∇ × (∇f) = 0` for `C²` scalar fields `f`. -/
theorem curl2_grad2 {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    curl2 (grad2 f) x = 0 := by
  simp only [curl2, grad2_zero, grad2_one]
  rw [pdX_pdY_comm hf x]
  ring

/-! ### 3. Stochastic Transport Operator and RSW-LU Systems -/

/-- Drift part `(u - ½ ∇ · a) · ∇Θ - ½ ∇ · (a ∇Θ)` of the stochastic transport operator `𝔻_t Θ`
(`rswlu_wave_arxiv.tex`, eq. `eqs:sto-transp`, line 185). -/
noncomputable def stoTransportDrift (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (Θ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  advectScalar2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) Θ x - (1 / 2 : ℝ) * diffOp2 a Θ x

theorem stoTransportDrift_def (u : Vec2 → Vec2) (a : Vec2 → Mat2) (Θ : Vec2 → ℝ) (x : Vec2) :
    stoTransportDrift u a Θ x =
      advectScalar2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) Θ x -
        (1 / 2 : ℝ) * diffOp2 a Θ x := by
  unfold stoTransportDrift; rfl

/-- Vector-valued stochastic transport drift `(𝔻_t^{drift} w)_i = 𝔻_t^{drift}(w_i)`
(`rswlu_wave_arxiv.tex`, eq. `eq:moment`, line 202). -/
noncomputable def stoTransportVecDrift (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (w : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  ![stoTransportDrift u a (fun y ↦ w y 0) x, stoTransportDrift u a (fun y ↦ w y 1) x]

theorem stoTransportVecDrift_def (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (w : Vec2 → Vec2) (x : Vec2) :
    stoTransportVecDrift u a w x =
      ![stoTransportDrift u a (fun y ↦ w y 0) x, stoTransportDrift u a (fun y ↦ w y 1) x] := by
  unfold stoTransportVecDrift; rfl

@[simp]
theorem stoTransportVecDrift_zero (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (w : Vec2 → Vec2) (x : Vec2) :
    stoTransportVecDrift u a w x 0 = stoTransportDrift u a (fun y ↦ w y 0) x := by
  unfold stoTransportVecDrift; rfl

@[simp]
theorem stoTransportVecDrift_one (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (w : Vec2 → Vec2) (x : Vec2) :
    stoTransportVecDrift u a w x 1 = stoTransportDrift u a (fun y ↦ w y 1) x := by
  unfold stoTransportVecDrift; rfl

/-- Pointwise Itô-process formulation of the homogeneous stochastic transport equation
`𝔻_t Θ = 0` driven by a scalar Brownian motion `W` (`rswlu_wave_arxiv.tex`, eq. `eqs:sto-transp`):
`Θ_t(x)` is an Itô process with drift `-stoTransportDrift u a Θ x` and diffusion
`-(σ_t(x) · ∇Θ_t(x))`. -/
def IsStochTransported {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (u : ℝ≥0 → Ω → Vec2 → Vec2) (σ : ℝ≥0 → Ω → Vec2 → Vec2)
    (a : ℝ≥0 → Ω → Vec2 → Mat2) (Θ : ℝ≥0 → Ω → Vec2 → ℝ) (x : Vec2) : Prop :=
  IsItoProcess ℱ W P (fun t ω ↦ Θ t ω x)
    (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (Θ t ω) x)
    (fun t ω ↦ -advectScalar2 (σ t ω) (Θ t ω) x)

theorem isStochTransported_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {u : ℝ≥0 → Ω → Vec2 → Vec2} {σ : ℝ≥0 → Ω → Vec2 → Vec2}
    {a : ℝ≥0 → Ω → Vec2 → Mat2} {Θ : ℝ≥0 → Ω → Vec2 → ℝ} {x : Vec2} :
    IsStochTransported ℱ W P u σ a Θ x ↔
      IsItoProcess ℱ W P (fun t ω ↦ Θ t ω x)
        (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (Θ t ω) x)
        (fun t ω ↦ -advectScalar2 (σ t ω) (Θ t ω) x) := by
  unfold IsStochTransported; rfl

/-- Pointwise Itô-process formulation of the nonlinear RSW-LU system
(`rswlu_wave_arxiv.tex`, eqs. `eq:moment`–`eq:incomp`, lines 200–206), with total water
thickness `h = H + η` over a flat bottom `H`. -/
def IsNonlinearRSWLUPointwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (f₀ g H : ℝ) (u : ℝ≥0 → Ω → Vec2 → Vec2) (η : ℝ≥0 → Ω → Vec2 → ℝ)
    (σ : ℝ≥0 → Ω → Vec2 → Vec2) (a : ℝ≥0 → Ω → Vec2 → Mat2) (x : Vec2) : Prop :=
  (∀ i : Fin 2,
    IsItoProcess ℱ W P (fun t ω ↦ u t ω x i)
      (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ u t ω y i) x -
        f₀ * perp2 (u t ω x) i - g * grad2 (η t ω) x i)
      (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ u t ω y i) x)) ∧
  IsItoProcess ℱ W P (fun t ω ↦ H + η t ω x)
    (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ H + η t ω y) x -
      (H + η t ω x) * div2 (u t ω) x)
    (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ H + η t ω y) x) ∧
  (∀ t ω, div2 (σ t ω) x = 0 ∧ div2 (matDiv2 (a t ω)) x = 0)

theorem isNonlinearRSWLUPointwise_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {f₀ g H : ℝ} {u : ℝ≥0 → Ω → Vec2 → Vec2} {η : ℝ≥0 → Ω → Vec2 → ℝ}
    {σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2} {x : Vec2} :
    IsNonlinearRSWLUPointwise ℱ W P f₀ g H u η σ a x ↔
      (∀ i : Fin 2,
        IsItoProcess ℱ W P (fun t ω ↦ u t ω x i)
          (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ u t ω y i) x -
            f₀ * perp2 (u t ω x) i - g * grad2 (η t ω) x i)
          (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ u t ω y i) x)) ∧
      IsItoProcess ℱ W P (fun t ω ↦ H + η t ω x)
        (fun t ω ↦ -stoTransportDrift (u t ω) (a t ω) (fun y ↦ H + η t ω y) x -
          (H + η t ω x) * div2 (u t ω) x)
        (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ H + η t ω y) x) ∧
      (∀ t ω, div2 (σ t ω) x = 0 ∧ div2 (matDiv2 (a t ω)) x = 0) := by
  unfold IsNonlinearRSWLUPointwise; rfl

/-- Pointwise Itô-process formulation of the linearized RSW-LU system around rest `(0, H)` with
spatially divergence-free quadratic variation (`rswlu_wave_arxiv.tex`, eqs. `eqs:rswlu-linear`,
lines 305–318). -/
def IsLinearizedRSWLUPointwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (f₀ g H : ℝ) (u : ℝ≥0 → Ω → Vec2 → Vec2) (η : ℝ≥0 → Ω → Vec2 → ℝ)
    (σ : ℝ≥0 → Ω → Vec2 → Vec2) (a : ℝ≥0 → Ω → Vec2 → Mat2) (x : Vec2) : Prop :=
  (∀ i : Fin 2,
    IsItoProcess ℱ W P (fun t ω ↦ u t ω x i)
      (fun t ω ↦ -f₀ * perp2 (u t ω x) i - g * grad2 (η t ω) x i +
        (1 / 2 : ℝ) * diffOp2 (a t ω) (fun y ↦ u t ω y i) x)
      (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ u t ω y i) x)) ∧
  IsItoProcess ℱ W P (fun t ω ↦ η t ω x)
    (fun t ω ↦ -H * div2 (u t ω) x + (1 / 2 : ℝ) * diffOp2 (a t ω) (η t ω) x)
    (fun t ω ↦ -advectScalar2 (σ t ω) (η t ω) x) ∧
  (∀ t ω, div2 (σ t ω) x = 0 ∧ matDiv2 (a t ω) x = 0)

theorem isLinearizedRSWLUPointwise_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {f₀ g H : ℝ} {u : ℝ≥0 → Ω → Vec2 → Vec2} {η : ℝ≥0 → Ω → Vec2 → ℝ}
    {σ : ℝ≥0 → Ω → Vec2 → Vec2} {a : ℝ≥0 → Ω → Vec2 → Mat2} {x : Vec2} :
    IsLinearizedRSWLUPointwise ℱ W P f₀ g H u η σ a x ↔
      (∀ i : Fin 2,
        IsItoProcess ℱ W P (fun t ω ↦ u t ω x i)
          (fun t ω ↦ -f₀ * perp2 (u t ω x) i - g * grad2 (η t ω) x i +
            (1 / 2 : ℝ) * diffOp2 (a t ω) (fun y ↦ u t ω y i) x)
          (fun t ω ↦ -advectScalar2 (σ t ω) (fun y ↦ u t ω y i) x)) ∧
      IsItoProcess ℱ W P (fun t ω ↦ η t ω x)
        (fun t ω ↦ -H * div2 (u t ω) x + (1 / 2 : ℝ) * diffOp2 (a t ω) (η t ω) x)
        (fun t ω ↦ -advectScalar2 (σ t ω) (η t ω) x) ∧
      (∀ t ω, div2 (σ t ω) x = 0 ∧ matDiv2 (a t ω) x = 0) := by
  unfold IsLinearizedRSWLUPointwise; rfl

/-- Rossby deformation radius `L_d = √(g H) / f₀` (`rswlu_wave_arxiv.tex`, line 271). -/
noncomputable def rossbyRadius (g H f₀ : ℝ) : ℝ := Real.sqrt (g * H) / f₀

theorem rossbyRadius_def (g H f₀ : ℝ) : rossbyRadius g H f₀ = Real.sqrt (g * H) / f₀ := by
  unfold rossbyRadius; rfl

/-- Burger number `Bu = (L_d / L)²` (`rswlu_wave_arxiv.tex`, eq. 3.8, line 271). -/
noncomputable def burgerNumber (g H f₀ L : ℝ) : ℝ := (rossbyRadius g H f₀ / L) ^ 2

theorem burgerNumber_def (g H f₀ L : ℝ) :
    burgerNumber g H f₀ L = (rossbyRadius g H f₀ / L) ^ 2 := by
  unfold burgerNumber; rfl

theorem burgerNumber_eq (g H f₀ L : ℝ) (hgH : 0 ≤ g * H) :
    burgerNumber g H f₀ L = g * H / (f₀ ^ 2 * L ^ 2) := by
  unfold burgerNumber rossbyRadius
  rw [div_div, div_pow, Real.sq_sqrt hgH, mul_pow]

/-- Nonlinear shallow water mechanical energy density `½ ρ (h |u|² + g h²)`
(`rswlu_wave_arxiv.tex`, eq. `eq:energy`, line 208). -/
noncomputable def nonlinearEnergyDensity (ρ g : ℝ) (u : Vec2) (h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ * (h * normSq2 u + g * h ^ 2)

theorem nonlinearEnergyDensity_def (ρ g : ℝ) (u : Vec2) (h : ℝ) :
    nonlinearEnergyDensity ρ g u h = (1 / 2 : ℝ) * ρ * (h * normSq2 u + g * h ^ 2) := by
  unfold nonlinearEnergyDensity; rfl

/-- Linearized shallow water total energy density `½ ρ (H |u|² + g (H + η)²)`
(`rswlu_wave_arxiv.tex`, eq. `total-energy-linear-sys`, line 316). -/
noncomputable def linearEnergyDensity (ρ g H : ℝ) (u : Vec2) (η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ * (H * normSq2 u + g * (H + η) ^ 2)

theorem linearEnergyDensity_def (ρ g H : ℝ) (u : Vec2) (η : ℝ) :
    linearEnergyDensity ρ g H u η = (1 / 2 : ℝ) * ρ * (H * normSq2 u + g * (H + η) ^ 2) := by
  unfold linearEnergyDensity; rfl

/-- Linearized shallow water perturbation energy density `½ ρ (H |u|² + g η²)`
(`rswlu_wave_arxiv.tex`, line 738). -/
noncomputable def perturbationEnergyDensity (ρ g H : ℝ) (u : Vec2) (η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ * (H * normSq2 u + g * η ^ 2)

theorem perturbationEnergyDensity_def (ρ g H : ℝ) (u : Vec2) (η : ℝ) :
    perturbationEnergyDensity ρ g H u η = (1 / 2 : ℝ) * ρ * (H * normSq2 u + g * η ^ 2) := by
  unfold perturbationEnergyDensity; rfl

theorem perturbationEnergyDensity_nonneg {ρ g H : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g) (hH : 0 ≤ H)
    (u : Vec2) (η : ℝ) : 0 ≤ perturbationEnergyDensity ρ g H u η := by
  unfold perturbationEnergyDensity
  have hu := normSq2_nonneg u
  have hη : 0 ≤ η ^ 2 := sq_nonneg η
  positivity

end Papers.arxiv_2304_10183
