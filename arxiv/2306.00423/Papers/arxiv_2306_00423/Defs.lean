module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RestrictedAdditiveSchwarz
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import PaperLib.NumericalAnalysis.SummationByParts.PeriodicSAT
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Field-Aligned Anisotropic Diffusion SBP-SAT Discretizations

Core continuous and semi-discrete/fully-discrete definitions for the paper *A provably stable
numerical method for the anisotropic diffusion equation in confined magnetic fields*
(`arXiv:2306.00423v4`), constructed directly on canonical `Mathlib` and `PaperLib` carriers
(`Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.kronecker`, `IsFSBPOperator`, `sbpBoundaryOp`,
`eFirst`, `eLast`, `Matrix.energyNorm`, `Matrix.weightedOpNorm`).

## Main definitions

- `Papers.arxiv_2306_00423`:
  - Continuous operators & norms: `diffTensor3D`, `gradParallel`, `gradPerp`, `contL2Inner`,
    `contL2NormSq`, `contL2Norm`, `contL2Inner3D`, `contL2NormSq3D`, `contL2Norm3D`.
  - 1D second-derivative SBP predicates: `IsSecondDerivSBP`, `IsCompatibleSecondDerivSBP`,
    `compatibleSecondDerivOp`.
  - 2D Kronecker grid operators & norms: `scaledWeight1D`, `Hx2d`, `Hy2d`, `H2d`, `Ih2d`, `Dx2d`,
    `Dxx2d`, `Dy2d`, `Dyy2d`, `normH`, `normL2`.
  - Boundary projection operators: `B1x1D`, `Bnx1D`, `Bx1D`, `E1y1D`, `Eny1D`, `B1x2d`, `Bnx2d`,
    `Bx2d`, `B1y2d`, `Bny2d`, `By2d`, `E1y2d`, `Eny2d`.
  - Perpendicular & parallel operators and split scheme: `satXMat`, `satXVec`, `satYMat`, `perpMat`,
    `perpAction`, `paraMat`, `IsSplitStep`.

## References

- `main.tex` (§2–§3, `eq:ADE`–`eq:Fully Discrete stage 2.2`).
-/

public section

namespace Papers.arxiv_2306_00423

open NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Continuous 3D Field-Aligned Tensor and $L^2(\Omega)$ Norms -/

section ContinuousDefs

/-- Continuous 3D field-aligned diffusion tensor
$\mathbf{K} = \kappa_\perp I_3 + (\kappa_\parallel - \kappa_\perp)
\mathbf{B}\mathbf{B}^T/\|\mathbf{B}\|^2$ from `main.tex:182`. -/
noncomputable def diffTensor3D (κPerp κPara : ℝ) (B : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  κPerp • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ((κPara - κPerp) / (B ⬝ᵥ B)) • Matrix.vecMulVec B B

/-- Parallel projection $\nabla_\parallel g = \mathbf{B}(\mathbf{B}\cdot g)/\|\mathbf{B}\|^2$
from `main.tex:186`. -/
noncomputable def gradParallel (B g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((B ⬝ᵥ g) / (B ⬝ᵥ B)) • B

/-- Perpendicular projection $\nabla_\perp g = g - \nabla_\parallel g$. -/
noncomputable def gradPerp (B g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  g - gradParallel B g

/-- Continuous 2D $L^2(\Omega)$ inner product
$\int_{x_L}^{x_R}\int_{y_L}^{y_R} u(x,y)v(x,y)\,dy\,dx$
on $\Omega = [x_L, x_R] \times [y_L, y_R]$ (Appendix D, `main.tex:1753`). -/
noncomputable def contL2Inner (xL xR yL yR : ℝ) (u v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in xL..xR, ∫ y in yL..yR, u x y * v x y

/-- Squared continuous 2D $L^2(\Omega)$ norm $\|u\|_{L^2(\Omega)}^2$. -/
noncomputable def contL2NormSq (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  contL2Inner xL xR yL yR u u

/-- Continuous 2D $L^2(\Omega)$ norm $\|u\|_{L^2(\Omega)} = \sqrt{\|u\|_{L^2(\Omega)}^2}$. -/
noncomputable def contL2Norm (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (contL2NormSq xL xR yL yR u)

/-- Continuous 3D $L^2(\Omega)$ inner product
$\int_{x_L}^{x_R}\int_{y_L}^{y_R}\int_{z_L}^{z_R} u(x,y,z)v(x,y,z)\,dz\,dy\,dx$
on $\Omega = [x_L, x_R] \times [y_L, y_R] \times [z_L, z_R]$ (`main.tex:223`). -/
noncomputable def contL2Inner3D (xL xR yL yR zL zR : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, u x y z * v x y z

/-- Squared continuous 3D $L^2(\Omega)$ norm $\|u\|_{L^2(\Omega)}^2$ from `main.tex:223`. -/
noncomputable def contL2NormSq3D (xL xR yL yR zL zR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  contL2Inner3D xL xR yL yR zL zR u u

/-- Continuous 3D $L^2(\Omega)$ norm $\|u\|_{L^2(\Omega)} = \sqrt{\|u\|_{L^2(\Omega)}^2}$. -/
noncomputable def contL2Norm3D (xL xR yL yR zL zR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (contL2NormSq3D xL xR yL yR zL zR u)

theorem diffTensor3D_def (κPerp κPara : ℝ) (B : Fin 3 → ℝ) :
    diffTensor3D κPerp κPara B =
      κPerp • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ((κPara - κPerp) / (B ⬝ᵥ B)) • Matrix.vecMulVec B B := by rfl

@[simp, grind =]
theorem diffTensor3D_apply (κPerp κPara : ℝ) (B : Fin 3 → ℝ) (i j : Fin 3) :
    diffTensor3D κPerp κPara B i j =
      (if i = j then κPerp else 0) + ((κPara - κPerp) / (B ⬝ᵥ B)) * (B i * B j) := by
  simp [diffTensor3D_def, Matrix.one_apply, Matrix.vecMulVec_apply]

theorem gradParallel_def (B g : Fin 3 → ℝ) :
    gradParallel B g = ((B ⬝ᵥ g) / (B ⬝ᵥ B)) • B := by rfl

@[grind =]
theorem gradParallel_apply (B g : Fin 3 → ℝ) (i : Fin 3) :
    gradParallel B g i = ((B ⬝ᵥ g) / (B ⬝ᵥ B)) * B i := by rfl

theorem gradPerp_def (B g : Fin 3 → ℝ) :
    gradPerp B g = g - gradParallel B g := by rfl

@[grind =]
theorem gradPerp_apply (B g : Fin 3 → ℝ) (i : Fin 3) :
    gradPerp B g i = g i - gradParallel B g i := by rfl

theorem contL2Inner_def (xL xR yL yR : ℝ) (u v : ℝ → ℝ → ℝ) :
    contL2Inner xL xR yL yR u v = ∫ x in xL..xR, ∫ y in yL..yR, u x y * v x y := by rfl

theorem contL2NormSq_def (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    contL2NormSq xL xR yL yR u = contL2Inner xL xR yL yR u u := by rfl

theorem contL2Norm_def (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    contL2Norm xL xR yL yR u = Real.sqrt (contL2NormSq xL xR yL yR u) := by rfl

theorem contL2Norm_nonneg (xL xR yL yR : ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ contL2Norm xL xR yL yR u := by
  rw [contL2Norm_def]
  exact Real.sqrt_nonneg _

theorem contL2Inner3D_def (xL xR yL yR zL zR : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    contL2Inner3D xL xR yL yR zL zR u v =
      ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, u x y z * v x y z := by rfl

theorem contL2NormSq3D_def (xL xR yL yR zL zR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    contL2NormSq3D xL xR yL yR zL zR u = contL2Inner3D xL xR yL yR zL zR u u := by rfl

theorem contL2Norm3D_def (xL xR yL yR zL zR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    contL2Norm3D xL xR yL yR zL zR u = Real.sqrt (contL2NormSq3D xL xR yL yR zL zR u) := by rfl

theorem contL2Norm3D_nonneg (xL xR yL yR zL zR : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ contL2Norm3D xL xR yL yR zL zR u := by
  rw [contL2Norm3D_def]
  exact Real.sqrt_nonneg _

end ContinuousDefs

/-! ### 1D Second-Derivative and Fully Compatible SBP Operators -/

section SecondDerivSBP

/-- 1D second-derivative summation-by-parts operator predicate from `main.tex:306-308`:
$H D_{xx}^{(\kappa)} = -M^{(\kappa)} + B K D_x$ where $H = \mathrm{diag}(hx)$ has positive
diagonal weights, $B = \mathrm{diag}(-1, 0, \dots, 0, 1)$, $K = \mathrm{diag}(\kappa)$, and
$M^{(\kappa)}$ is symmetric positive semidefinite. -/
def IsSecondDerivSBP {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 < hx i) ∧ M.PosSemidef ∧
    Matrix.diagonal hx * Dxx = -M + sbpBoundaryOp n * Matrix.diagonal κ * Dx

/-- Fully compatible 1D second-derivative SBP operator predicate from `main.tex:311-313`:
$M^{(\kappa)} = D_x^T (K H) D_x + R_x^{(\kappa)}$ with $R_x^{(\kappa)}$ symmetric positive
semidefinite. -/
def IsCompatibleSecondDerivSBP {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSecondDerivSBP Dx Dxx hx κ M ∧ R.PosSemidef ∧
    M = Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R

theorem isSecondDerivSBP_def {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSecondDerivSBP Dx Dxx hx κ M =
      ((∀ i, 0 < hx i) ∧ M.PosSemidef ∧
        Matrix.diagonal hx * Dxx = -M + sbpBoundaryOp n * Matrix.diagonal κ * Dx) := by rfl

@[grind =]
theorem isSecondDerivSBP_iff {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSecondDerivSBP Dx Dxx hx κ M ↔
      (∀ i, 0 < hx i) ∧ M.PosSemidef ∧
        Matrix.diagonal hx * Dxx = -M + sbpBoundaryOp n * Matrix.diagonal κ * Dx := by
  rw [isSecondDerivSBP_def]

theorem isCompatibleSecondDerivSBP_def {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M R : Matrix (Fin n) (Fin n) ℝ) :
    IsCompatibleSecondDerivSBP Dx Dxx hx κ M R =
      (IsSecondDerivSBP Dx Dxx hx κ M ∧ R.PosSemidef ∧
        M = Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R) := by rfl

@[grind =]
theorem isCompatibleSecondDerivSBP_iff {n : ℕ} (Dx Dxx : Matrix (Fin n) (Fin n) ℝ)
    (hx κ : Fin n → ℝ) (M R : Matrix (Fin n) (Fin n) ℝ) :
    IsCompatibleSecondDerivSBP Dx Dxx hx κ M R ↔
      IsSecondDerivSBP Dx Dxx hx κ M ∧ R.PosSemidef ∧
        M = Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R := by
  rw [isCompatibleSecondDerivSBP_def]

/-- Canonical compatible second-derivative operator `Dxx` built from a 1D diagonal weight
vector `hx`, first-derivative matrix `Dx`, diffusion profile `κ`, and symmetric positive
semidefinite remainder `R`. -/
noncomputable def compatibleSecondDerivOp {n : ℕ} (hx κ : Fin n → ℝ)
    (Dx R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (hx i)⁻¹) *
    (-(Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R) +
      sbpBoundaryOp n * Matrix.diagonal κ * Dx)

theorem compatibleSecondDerivOp_def {n : ℕ} (hx κ : Fin n → ℝ)
    (Dx R : Matrix (Fin n) (Fin n) ℝ) :
    compatibleSecondDerivOp hx κ Dx R =
      Matrix.diagonal (fun i ↦ (hx i)⁻¹) *
        (-(Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R) +
          sbpBoundaryOp n * Matrix.diagonal κ * Dx) := by rfl

/-- `compatibleSecondDerivOp` satisfies `IsCompatibleSecondDerivSBP` whenever all weights are
positive, diffusion values are nonnegative, and `R.PosSemidef`. -/
theorem isCompatibleSecondDerivSBP_compatibleSecondDerivOp {n : ℕ} {hx κ : Fin n → ℝ}
    {Dx R : Matrix (Fin n) (Fin n) ℝ} (hhx : ∀ i, 0 < hx i) (hκ : ∀ i, 0 ≤ κ i)
    (hR : R.PosSemidef) :
    IsCompatibleSecondDerivSBP Dx (compatibleSecondDerivOp hx κ Dx R) hx κ
      (Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R) R := by
  have hKH : (Matrix.diagonal (fun i ↦ κ i * hx i)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ mul_nonneg (hκ i) (hhx i).le
  have hM : (Dxᵀ * Matrix.diagonal (fun i ↦ κ i * hx i) * Dx + R).PosSemidef :=
    (hKH.conjTranspose_mul_mul_same Dx).add hR
  have hdiag :
      Matrix.diagonal hx * Matrix.diagonal (fun i ↦ (hx i)⁻¹) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    exact mul_inv_cancel₀ (hhx i).ne'
  rw [isCompatibleSecondDerivSBP_iff, isSecondDerivSBP_iff]
  refine ⟨⟨hhx, hM, ?_⟩, hR, rfl⟩
  rw [compatibleSecondDerivOp_def, ← Matrix.mul_assoc, hdiag, Matrix.one_mul]

end SecondDerivSBP

/-! ### 2D Kronecker Operators, Norms, and Boundary Projectors -/

section Grid2DAndNorms

/-- Scaled 1D quadrature matrix $H_x = \Delta x\,\mathrm{diag}(h_x)$. -/
def scaledWeight1D {n : ℕ} (dx : ℝ) (hx : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ dx * hx i)

theorem scaledWeight1D_def {n : ℕ} (dx : ℝ) (hx : Fin n → ℝ) :
    scaledWeight1D dx hx = Matrix.diagonal (fun i ↦ dx * hx i) := by rfl

@[simp, grind =]
theorem scaledWeight1D_apply {n : ℕ} (dx : ℝ) (hx : Fin n → ℝ) (i j : Fin n) :
    scaledWeight1D dx hx i j = if i = j then dx * hx i else 0 := by
  simp [scaledWeight1D_def, Matrix.diagonal_apply]

/-- When `0 < dx` and `∀ i, 0 < hx i`, `scaledWeight1D dx hx` is positive definite. -/
theorem scaledWeight1D_posDef {n : ℕ} {dx : ℝ} {hx : Fin n → ℝ}
    (hdx : 0 < dx) (hhx : ∀ i, 0 < hx i) : (scaledWeight1D dx hx).PosDef := by
  rw [scaledWeight1D_def]
  exact Matrix.PosDef.diagonal fun i ↦ mul_pos hdx (hhx i)

/-- Lifted $x$-quadrature matrix $\mathbf{H}_x = H_x \otimes I_{n_y}$ (`main.tex:329`). -/
def Hx2d {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  scaledWeight1D dx hx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- Lifted $y$-quadrature matrix $\mathbf{H}_y = I_{n_x} \otimes H_y$ (`main.tex:330`). -/
def Hy2d (nx : ℕ) {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ scaledWeight1D dy hy

/-- Full 2D SBP quadrature matrix $\mathbf{H} = H_x \otimes H_y$ (`main.tex:338`). -/
def H2d {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  scaledWeight1D dx hx ⊗ₖ scaledWeight1D dy hy

/-- Riemann-sum $l_2$ weight matrix $\mathbf{I}_h = \Delta x \Delta y (I_{n_x} \otimes I_{n_y})$
(`main.tex:342`). -/
def Ih2d (dx dy : ℝ) (nx ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (dx * dy) • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)

/-- Lifted 2D $x$-derivative $\mathbf{D}_x = D_x \otimes I_{n_y}$ (`main.tex:329`). -/
def Dx2d {nx : ℕ} (Dx : Matrix (Fin nx) (Fin nx) ℝ) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Dx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- Lifted 2D second $x$-derivative $\mathbf{D}_{xx} = D_{xx} \otimes I_{n_y}$ (`main.tex:329`). -/
def Dxx2d {nx : ℕ} (Dxx : Matrix (Fin nx) (Fin nx) ℝ) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Dxx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- Lifted 2D $y$-derivative $\mathbf{D}_y = I_{n_x} \otimes D_y$ (`main.tex:330`). -/
def Dy2d (nx : ℕ) {ny : ℕ} (Dy : Matrix (Fin ny) (Fin ny) ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Dy

/-- Lifted 2D second $y$-derivative $\mathbf{D}_{yy} = I_{n_x} \otimes D_{yy}$ (`main.tex:330`). -/
def Dyy2d (nx : ℕ) {ny : ℕ} (Dyy : Matrix (Fin ny) (Fin ny) ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Dyy

theorem Hx2d_def {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (ny : ℕ) :
    Hx2d dx hx ny = scaledWeight1D dx hx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

theorem Hy2d_def (nx : ℕ) {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) :
    Hy2d nx dy hy = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ scaledWeight1D dy hy := by rfl

theorem H2d_def {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) :
    H2d dx dy hx hy = scaledWeight1D dx hx ⊗ₖ scaledWeight1D dy hy := by rfl

theorem Ih2d_def (dx dy : ℝ) (nx ny : ℕ) :
    Ih2d dx dy nx ny = (dx * dy) • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) := by rfl

theorem Dx2d_def {nx : ℕ} (Dx : Matrix (Fin nx) (Fin nx) ℝ) (ny : ℕ) :
    Dx2d Dx ny = Dx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

theorem Dxx2d_def {nx : ℕ} (Dxx : Matrix (Fin nx) (Fin nx) ℝ) (ny : ℕ) :
    Dxx2d Dxx ny = Dxx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

theorem Dy2d_def (nx : ℕ) {ny : ℕ} (Dy : Matrix (Fin ny) (Fin ny) ℝ) :
    Dy2d nx Dy = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Dy := by rfl

theorem Dyy2d_def (nx : ℕ) {ny : ℕ} (Dyy : Matrix (Fin ny) (Fin ny) ℝ) :
    Dyy2d nx Dyy = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Dyy := by rfl

@[simp, grind =]
theorem H2d_apply {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (a b : Fin nx × Fin ny) :
    H2d dx dy hx hy a b =
      if a = b then (dx * hx a.1) * (dy * hy a.2) else 0 := by
  rw [H2d_def, Matrix.kronecker_apply, scaledWeight1D_apply, scaledWeight1D_apply]
  by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
    simp [Prod.ext_iff, ha, hb]

theorem H2d_eq_diagonal {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) :
    H2d dx dy hx hy =
      Matrix.diagonal (fun a : Fin nx × Fin ny ↦ (dx * hx a.1) * (dy * hy a.2)) := by
  ext a b
  rw [H2d_apply, Matrix.diagonal_apply]

theorem Hx2d_posDef {nx ny : ℕ} {dx : ℝ} {hx : Fin nx → ℝ}
    (hdx : 0 < dx) (hhx : ∀ i, 0 < hx i) : (Hx2d dx hx ny).PosDef := by
  rw [Hx2d_def]
  exact (scaledWeight1D_posDef hdx hhx).kronecker Matrix.PosDef.one

theorem Hy2d_posDef {nx ny : ℕ} {dy : ℝ} {hy : Fin ny → ℝ}
    (hdy : 0 < dy) (hhy : ∀ j, 0 < hy j) : (Hy2d nx dy hy).PosDef := by
  rw [Hy2d_def]
  exact Matrix.PosDef.one.kronecker (scaledWeight1D_posDef hdy hhy)

theorem H2d_posDef {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j) :
    (H2d dx dy hx hy).PosDef := by
  rw [H2d_def]
  exact (scaledWeight1D_posDef hdx hhx).kronecker (scaledWeight1D_posDef hdy hhy)

theorem Ih2d_posDef {nx ny : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    (Ih2d dx dy nx ny).PosDef := by
  rw [Ih2d_def]
  exact Matrix.PosDef.one.smul (mul_pos hdx hdy)

theorem Hx2d_mul_Hy2d {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) :
    Hx2d dx hx ny * Hy2d nx dy hy = H2d dx dy hx hy := by
  rw [Hx2d_def, Hy2d_def, H2d_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem Hy2d_mul_Hx2d {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) :
    Hy2d nx dy hy * Hx2d dx hx ny = H2d dx dy hx hy := by
  rw [Hx2d_def, Hy2d_def, H2d_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Discrete $\mathbf{H}$-norm $\|\mathbf{u}\|_H = \sqrt{\mathbf{u}^T \mathbf{H} \mathbf{u}}$
using `Matrix.energyNorm` (`main.tex:348`). -/
noncomputable def normH {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  H.energyNorm (WithLp.toLp 2 u)

/-- Discrete $l_2$-norm $\|\mathbf{u}\|_{l_2} = \sqrt{\mathbf{u}^T \mathbf{I}_h \mathbf{u}}$
(`main.tex:350`). -/
noncomputable def normL2 {nx ny : ℕ} (dx dy : ℝ) (u : Fin nx × Fin ny → ℝ) : ℝ :=
  (Ih2d dx dy nx ny).energyNorm (WithLp.toLp 2 u)

theorem normH_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (u : ι → ℝ) :
    normH H u = H.energyNorm (WithLp.toLp 2 u) := by rfl

theorem normL2_def {nx ny : ℕ} (dx dy : ℝ) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy u = (Ih2d dx dy nx ny).energyNorm (WithLp.toLp 2 u) := by rfl

theorem normH_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (u : ι → ℝ) : 0 ≤ normH H u := by
  rw [normH_def]
  exact Matrix.energyNorm_nonneg H _

theorem normL2_nonneg {nx ny : ℕ} (dx dy : ℝ) (u : Fin nx × Fin ny → ℝ) :
    0 ≤ normL2 dx dy u := by
  rw [normL2_def]
  exact Matrix.energyNorm_nonneg (Ih2d dx dy nx ny) _

theorem normH_sq_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (u : ι → ℝ) :
    normH H u ^ 2 = u ⬝ᵥ (H *ᵥ u) := by
  rw [normH_def, Matrix.energyNorm_def, RCLike.re_to_real]
  have hinner :
      ⟪WithLp.toLp 2 u, H.toEuclideanLin (WithLp.toLp 2 u)⟫ = u ⬝ᵥ (H *ᵥ u) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.inner_toEuclideanCLM H (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  rw [hinner]
  exact Real.sq_sqrt (hH.dotProduct_mulVec_nonneg u)

theorem normL2_sq_eq_dotProduct {nx ny : ℕ} {dx dy : ℝ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy u ^ 2 = u ⬝ᵥ (Ih2d dx dy nx ny *ᵥ u) := by
  have hI : (Ih2d dx dy nx ny).PosSemidef := by
    rw [Ih2d_def]
    exact Matrix.PosSemidef.one.smul (mul_nonneg hdx hdy)
  rw [normL2_def]
  exact normH_sq_eq_dotProduct hI u

theorem normL2_eq_sqrt_mul_euclideanNorm {nx ny : ℕ} {dx dy : ℝ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy u = Real.sqrt (dx * dy) * ‖WithLp.toLp 2 u‖ := by
  rw [normL2_def, Matrix.energyNorm_def, RCLike.re_to_real]
  have hinner :
      ⟪WithLp.toLp 2 u, (Ih2d dx dy nx ny).toEuclideanLin (WithLp.toLp 2 u)⟫ =
        u ⬝ᵥ (Ih2d dx dy nx ny *ᵥ u) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.inner_toEuclideanCLM (Ih2d dx dy nx ny) (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  rw [hinner, Ih2d_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Real.sqrt_mul (mul_nonneg hdx hdy)]
  have hnorm : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- 1D left-endpoint projection $B_{1x} = e_1 e_1^T$ (`main.tex:372`). -/
def B1x1D (nx : ℕ) (hnx : 0 < nx) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.vecMulVec (eFirst nx hnx) (eFirst nx hnx)

/-- 1D right-endpoint projection $B_{n_x} = e_{n_x} e_{n_x}^T$ (`main.tex:372`). -/
def Bnx1D (nx : ℕ) (hnx : 0 < nx) : Matrix (Fin nx) (Fin nx) ℝ :=
  Matrix.vecMulVec (eLast nx hnx) (eLast nx hnx)

/-- 1D signed boundary matrix $B_x = B_{n_x} - B_{1x}$ (`main.tex:1576`). -/
def Bx1D (nx : ℕ) (hnx : 0 < nx) : Matrix (Fin nx) (Fin nx) ℝ :=
  Bnx1D nx hnx - B1x1D nx hnx

/-- 1D periodic left-jump matrix $E_1 = e_1 e_1^T - e_1 e_{n_y}^T$ (`main.tex:377`). -/
def E1y1D (ny : ℕ) (hny : 0 < ny) : Matrix (Fin ny) (Fin ny) ℝ :=
  Matrix.vecMulVec (eFirst ny hny) (eFirst ny hny - eLast ny hny)

/-- 1D periodic right-jump matrix $E_{n_y} = e_{n_y} e_{n_y}^T - e_{n_y} e_1^T$ (`main.tex:378`). -/
def Eny1D (ny : ℕ) (hny : 0 < ny) : Matrix (Fin ny) (Fin ny) ℝ :=
  Matrix.vecMulVec (eLast ny hny) (eLast ny hny - eFirst ny hny)

theorem B1x1D_def (nx : ℕ) (hnx : 0 < nx) :
    B1x1D nx hnx = Matrix.vecMulVec (eFirst nx hnx) (eFirst nx hnx) := by rfl

theorem Bnx1D_def (nx : ℕ) (hnx : 0 < nx) :
    Bnx1D nx hnx = Matrix.vecMulVec (eLast nx hnx) (eLast nx hnx) := by rfl

theorem Bx1D_def (nx : ℕ) (hnx : 0 < nx) :
    Bx1D nx hnx = Bnx1D nx hnx - B1x1D nx hnx := by rfl

theorem E1y1D_def (ny : ℕ) (hny : 0 < ny) :
    E1y1D ny hny = Matrix.vecMulVec (eFirst ny hny) (eFirst ny hny - eLast ny hny) := by rfl

theorem Eny1D_def (ny : ℕ) (hny : 0 < ny) :
    Eny1D ny hny = Matrix.vecMulVec (eLast ny hny) (eLast ny hny - eFirst ny hny) := by rfl

/-- 2D left $x$-boundary projector $\mathbf{B}_{1x} = B_{1x} \otimes I_{n_y}$ (`main.tex:392`). -/
def B1x2d (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  B1x1D nx hnx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- 2D right $x$-boundary projector $\mathbf{B}_{n_x} = B_{n_x} \otimes I_{n_y}$
(`main.tex:392`). -/
def Bnx2d (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Bnx1D nx hnx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- 2D signed $x$-boundary projector $\mathbf{B}_x = \mathbf{B}_{n_x} - \mathbf{B}_{1x}$
(`main.tex:1576`). -/
def Bx2d (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Bnx2d nx hnx ny - B1x2d nx hnx ny

/-- 2D bottom $y$-boundary projector $\mathbf{B}_{1y} = I_{n_x} \otimes B_{1y}$
(`main.tex:392`). -/
def B1y2d (nx ny : ℕ) (hny : 0 < ny) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ B1x1D ny hny

/-- 2D top $y$-boundary projector $\mathbf{B}_{n_y} = I_{n_x} \otimes B_{n_y}$ (`main.tex:392`). -/
def Bny2d (nx ny : ℕ) (hny : 0 < ny) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Bnx1D ny hny

/-- 2D signed $y$-boundary projector $\mathbf{B}_y = \mathbf{B}_{n_y} - \mathbf{B}_{1y}$
(`main.tex:1576`). -/
def By2d (nx ny : ℕ) (hny : 0 < ny) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Bny2d nx ny hny - B1y2d nx ny hny

/-- 2D periodic bottom-jump matrix $\mathbf{E}_{1y} = I_{n_x} \otimes E_1$ (`main.tex:393`). -/
def E1y2d (nx ny : ℕ) (hny : 0 < ny) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ E1y1D ny hny

/-- 2D periodic top-jump matrix $\mathbf{E}_{n_y} = I_{n_x} \otimes E_{n_y}$ (`main.tex:393`). -/
def Eny2d (nx ny : ℕ) (hny : 0 < ny) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Eny1D ny hny

theorem B1x2d_def (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    B1x2d nx hnx ny = B1x1D nx hnx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

theorem Bnx2d_def (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Bnx2d nx hnx ny = Bnx1D nx hnx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

theorem Bx2d_def (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Bx2d nx hnx ny = Bnx2d nx hnx ny - B1x2d nx hnx ny := by rfl

theorem B1y2d_def (nx ny : ℕ) (hny : 0 < ny) :
    B1y2d nx ny hny = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ B1x1D ny hny := by rfl

theorem Bny2d_def (nx ny : ℕ) (hny : 0 < ny) :
    Bny2d nx ny hny = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Bnx1D ny hny := by rfl

theorem By2d_def (nx ny : ℕ) (hny : 0 < ny) :
    By2d nx ny hny = Bny2d nx ny hny - B1y2d nx ny hny := by rfl

theorem E1y2d_def (nx ny : ℕ) (hny : 0 < ny) :
    E1y2d nx ny hny = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ E1y1D ny hny := by rfl

theorem Eny2d_def (nx ny : ℕ) (hny : 0 < ny) :
    Eny2d nx ny hny = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Eny1D ny hny := by rfl

theorem Bx1D_eq_sbpBoundaryOp {n : ℕ} (hn : 2 ≤ n) :
    Bx1D n (by omega) = sbpBoundaryOp n := by
  rw [Bx1D_def, Bnx1D_def, B1x1D_def, sbpBoundaryOp_eq_vecMulVec_sub (by omega)]

theorem Bx1D_transpose (n : ℕ) (hn : 0 < n) : (Bx1D n hn)ᵀ = Bx1D n hn := by
  ext i j
  simp only [Matrix.transpose_apply, Bx1D_def, Bnx1D_def, B1x1D_def, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  ring

theorem Bx2d_eq_kronecker (nx : ℕ) (hnx : 0 < nx) (ny : ℕ) :
    Bx2d nx hnx ny = Bx1D nx hnx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by
  ext a b
  simp [Bx2d_def, Bnx2d_def, B1x2d_def, Bx1D_def]
  ring

theorem Bx2d_eq_sbpBoundaryOp_kronecker {nx : ℕ} (hnx : 2 ≤ nx) (ny : ℕ) :
    Bx2d nx (by omega) ny = sbpBoundaryOp nx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) := by
  rw [Bx2d_eq_kronecker, Bx1D_eq_sbpBoundaryOp hnx]

theorem By2d_eq_kronecker (nx ny : ℕ) (hny : 0 < ny) :
    By2d nx ny hny = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Bx1D ny hny := by
  ext a b
  simp [By2d_def, Bny2d_def, B1y2d_def, Bx1D_def]
  ring

theorem By2d_eq_kronecker_sbpBoundaryOp {nx ny : ℕ} (hny : 2 ≤ ny) :
    By2d nx ny (by omega) = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ sbpBoundaryOp ny := by
  rw [By2d_eq_kronecker, Bx1D_eq_sbpBoundaryOp hny]

theorem E1y1D_add_Eny1D (ny : ℕ) (hny : 0 < ny) :
    E1y1D ny hny + Eny1D ny hny =
      Matrix.vecMulVec (eFirst ny hny - eLast ny hny) (eFirst ny hny - eLast ny hny) := by
  ext i j
  simp only [Matrix.add_apply, E1y1D_def, Eny1D_def, Matrix.vecMulVec_apply, Pi.sub_apply]
  ring

theorem E1y1D_sub_Eny1D (ny : ℕ) (hny : 0 < ny) :
    E1y1D ny hny - Eny1D ny hny =
      Matrix.vecMulVec (eFirst ny hny + eLast ny hny) (eFirst ny hny - eLast ny hny) := by
  ext i j
  simp only [Matrix.sub_apply, E1y1D_def, Eny1D_def, Matrix.vecMulVec_apply, Pi.add_apply,
    Pi.sub_apply]
  ring

end Grid2DAndNorms

/-! ### SAT Perpendicular Operator, Parallel Operator, and Split-Form Step -/

section DiscreteOperators

/-- Linear matrix part of $\mathbf{SAT}_x$ (`main.tex:416`) acting on $(\mathbf{u} - \mathbf{g})$:
$\tau_{x,0}\mathbf{H}_x^{-1}\mathbf{B}_x(\kappa_\perp\mathbf{H}_x^{-1})\mathbf{B}_x +
\tau_{x,1}\mathbf{H}_x^{-1}(\kappa_\perp\mathbf{H}_x\mathbf{D}_x)^T\mathbf{H}_x^{-1}
\mathbf{B}_x$. -/
noncomputable def satXMat {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx) (ny : ℕ)
    (Dx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  τx0 • ((Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny * (κPerp • (Hx2d dx hx ny)⁻¹) * Bx2d nx hnx ny) +
    τx1 • ((Hx2d dx hx ny)⁻¹ * (κPerp • (Hx2d dx hx ny * Dx2d Dx ny))ᵀ *
      (Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny)

/-- Vector action of $\mathbf{SAT}_x$ (`main.tex:416`) including boundary data $\mathbf{g}$. -/
noncomputable def satXVec {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx) (ny : ℕ)
    (Dx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ)
    (u g : Fin nx × Fin ny → ℝ) : Fin nx × Fin ny → ℝ :=
  satXMat dx hx hnx ny Dx κPerp τx0 τx1 *ᵥ (u - g)

/-- Periodic $y$-direction $\mathbf{SAT}_y$ matrix (`main.tex:419`):
$\tau_{y,0}\mathbf{H}_y^{-1}(\mathbf{E}_{1y}+\mathbf{E}_{n_y}) +
\tau_{y,1}\mathbf{H}_y^{-1}\kappa_\perp\mathbf{D}_y^T(\mathbf{E}_{1y}-\mathbf{E}_{n_y}) +
\tau_{y,2}\mathbf{H}_y^{-1}(\mathbf{E}_{1y}-\mathbf{E}_{n_y})\kappa_\perp\mathbf{D}_y$. -/
noncomputable def satYMat (nx : ℕ) {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) (hny : 0 < ny)
    (Dy : Matrix (Fin ny) (Fin ny) ℝ) (κPerp τy0 τy1 τy2 : ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  τy0 • ((Hy2d nx dy hy)⁻¹ * (E1y2d nx ny hny + Eny2d nx ny hny)) +
    τy1 • ((Hy2d nx dy hy)⁻¹ *
      (κPerp • ((Dy2d nx Dy)ᵀ * (E1y2d nx ny hny - Eny2d nx ny hny)))) +
    τy2 • ((Hy2d nx dy hy)⁻¹ * ((E1y2d nx ny hny - Eny2d nx ny hny) * (κPerp • Dy2d nx Dy)))

/-- Semi-discrete perpendicular diffusion operator matrix $\mathbf{P}_\perp$ (`main.tex:409`)
for homogeneous boundary data $\mathbf{g} = 0$. -/
noncomputable def perpMat {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Dxx2d Dxx ny + Dyy2d nx Dyy +
    satXMat dx hx hnx ny Dx κPerp τx0 τx1 +
    satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2

/-- Semi-discrete perpendicular diffusion operator action with general Dirichlet data
$\mathbf{g}$ (`main.tex:409, 416, 419`). -/
noncomputable def perpAction {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) (u g : Fin nx × Fin ny → ℝ) :
    Fin nx × Fin ny → ℝ :=
  (Dxx2d Dxx ny + Dyy2d nx Dyy) *ᵥ u +
    satXVec dx hx hnx ny Dx κPerp τx0 τx1 u g +
    satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2 *ᵥ u

/-- Discrete parallel penalty operator $\mathbf{P}_\parallel = -\tau_\parallel\kappa_\parallel
\mathbf{H}^{-1}(\mathbf{I} - \frac{1}{2}[\mathbf{P}_f + \mathbf{P}_b])$ (`main.tex:545`). -/
noncomputable def paraMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (τPara κPara : ℝ) (Pf Pb : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(τPara * κPara) • (H⁻¹ * ((1 : Matrix ι ι ℝ) - (1 / 2 : ℝ) • (Pf + Pb)))

/-- One time step of the split fully-discrete scheme (`main.tex:636-646`):
Stage 1 solves $(\mathbf{I} - \theta\Delta t\mathbf{P}_\perp)\mathbf{u}^{l+1/2} =
(\mathbf{I} + (1 - \theta)\Delta t\mathbf{P}_\perp)\mathbf{u}^l + \theta\Delta t\mathbf{F}^l +
(1 - \theta)\Delta t\mathbf{F}^{l+1/2}$,
Stage 2 solves $\mathbf{u}^{l+1} = \mathbf{u}^{l+1/2} -
\Delta t\tau_\parallel\kappa_\parallel \mathbf{H}^{-1}(\mathbf{u}^{l+1} -
\frac{1}{2}(\mathbf{P}_f\mathbf{u}^{l+1/2} + \mathbf{P}_b\mathbf{u}^{l+1/2}))$. -/
def IsSplitStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Pperp Pf Pb : Matrix ι ι ℝ) (θ dt τPara κPara : ℝ)
    (u_l u_half u_next F_l F_half : ι → ℝ) : Prop :=
  (1 - (θ * dt) • Pperp) *ᵥ u_half =
      (1 + ((1 - θ) * dt) • Pperp) *ᵥ u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half ∧
    u_next = u_half - (dt * τPara * κPara) •
      (H⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)))

theorem satXMat_def {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx) (ny : ℕ)
    (Dx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ) :
    satXMat dx hx hnx ny Dx κPerp τx0 τx1 =
      τx0 • ((Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny * (κPerp • (Hx2d dx hx ny)⁻¹) * Bx2d nx hnx ny) +
        τx1 • ((Hx2d dx hx ny)⁻¹ * (κPerp • (Hx2d dx hx ny * Dx2d Dx ny))ᵀ *
          (Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny) := by rfl

theorem satXVec_def {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx) (ny : ℕ)
    (Dx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ)
    (u g : Fin nx × Fin ny → ℝ) :
    satXVec dx hx hnx ny Dx κPerp τx0 τx1 u g =
      satXMat dx hx hnx ny Dx κPerp τx0 τx1 *ᵥ (u - g) := by rfl

@[simp, grind =]
theorem satXVec_zero_right {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx) (ny : ℕ)
    (Dx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ)
    (u : Fin nx × Fin ny → ℝ) :
    satXVec dx hx hnx ny Dx κPerp τx0 τx1 u 0 =
      satXMat dx hx hnx ny Dx κPerp τx0 τx1 *ᵥ u := by
  simp [satXVec_def]

theorem satYMat_def (nx : ℕ) {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) (hny : 0 < ny)
    (Dy : Matrix (Fin ny) (Fin ny) ℝ) (κPerp τy0 τy1 τy2 : ℝ) :
    satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2 =
      τy0 • ((Hy2d nx dy hy)⁻¹ * (E1y2d nx ny hny + Eny2d nx ny hny)) +
        τy1 • ((Hy2d nx dy hy)⁻¹ *
          (κPerp • ((Dy2d nx Dy)ᵀ * (E1y2d nx ny hny - Eny2d nx ny hny)))) +
        τy2 • ((Hy2d nx dy hy)⁻¹ *
          ((E1y2d nx ny hny - Eny2d nx ny hny) * (κPerp • Dy2d nx Dy))) := by rfl

theorem perpMat_def {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) :
    perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 =
      Dxx2d Dxx ny + Dyy2d nx Dyy +
        satXMat dx hx hnx ny Dx κPerp τx0 τx1 +
        satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2 := by rfl

theorem perpAction_def {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) (u g : Fin nx × Fin ny → ℝ) :
    perpAction dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 u g =
      (Dxx2d Dxx ny + Dyy2d nx Dyy) *ᵥ u +
        satXVec dx hx hnx ny Dx κPerp τx0 τx1 u g +
        satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2 *ᵥ u := by rfl

@[simp, grind =]
theorem perpAction_zero_right {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) (u : Fin nx × Fin ny → ℝ) :
    perpAction dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 u 0 =
      perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 *ᵥ u := by
  simp [perpAction_def, perpMat_def, Matrix.add_mulVec, add_assoc]

theorem paraMat_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (τPara κPara : ℝ) (Pf Pb : Matrix ι ι ℝ) :
    paraMat H τPara κPara Pf Pb =
      -(τPara * κPara) • (H⁻¹ * ((1 : Matrix ι ι ℝ) - (1 / 2 : ℝ) • (Pf + Pb))) := by rfl

theorem isSplitStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Pperp Pf Pb : Matrix ι ι ℝ) (θ dt τPara κPara : ℝ)
    (u_l u_half u_next F_l F_half : ι → ℝ) :
    IsSplitStep H Pperp Pf Pb θ dt τPara κPara u_l u_half u_next F_l F_half =
      ((1 - (θ * dt) • Pperp) *ᵥ u_half =
          (1 + ((1 - θ) * dt) • Pperp) *ᵥ u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half ∧
        u_next = u_half - (dt * τPara * κPara) •
          (H⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half)))) := by rfl

@[grind =]
theorem isSplitStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H Pperp Pf Pb : Matrix ι ι ℝ) (θ dt τPara κPara : ℝ)
    (u_l u_half u_next F_l F_half : ι → ℝ) :
    IsSplitStep H Pperp Pf Pb θ dt τPara κPara u_l u_half u_next F_l F_half ↔
      (1 - (θ * dt) • Pperp) *ᵥ u_half =
          (1 + ((1 - θ) * dt) • Pperp) *ᵥ u_l + (θ * dt) • F_l + ((1 - θ) * dt) • F_half ∧
        u_next = u_half - (dt * τPara * κPara) •
          (H⁻¹ *ᵥ (u_next - (1 / 2 : ℝ) • (Pf *ᵥ u_half + Pb *ᵥ u_half))) := by
  rw [isSplitStep_def]

end DiscreteOperators

end Papers.arxiv_2306_00423
