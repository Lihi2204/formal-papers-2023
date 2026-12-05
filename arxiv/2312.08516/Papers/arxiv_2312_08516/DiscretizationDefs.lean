module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v1, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2312_08516.Defs

/-!
# Mesh, Quasi-Polynomial `FHBVM(k, s)`, and Matrix Mittag-Leffler Definitions

Defines the piecewise discretization, shifted orthonormal Jacobi basis, Gauss–Jacobi quadrature,
Fractional Hamiltonian Boundary Value Method (`FHBVM(k, s)`), and matrix Mittag-Leffler carriers
for `arXiv:2312.08516v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.08516».gradedStep`, `Papers.«arxiv-2312.08516».gradedNode`,
  `Papers.«arxiv-2312.08516».meshKernelShift`, `Papers.«arxiv-2312.08516».localRestriction`,
  `Papers.«arxiv-2312.08516».exactMemoryTerm`.
- `Papers.«arxiv-2312.08516».fhbvmWeight`, `Papers.«arxiv-2312.08516».fhbvmBasisPoly`,
  `Papers.«arxiv-2312.08516».fhbvmBasisRL`, `Papers.«arxiv-2312.08516».fhbvmMemoryKernel`,
  `Papers.«arxiv-2312.08516».fhbvmQuadNode`, `Papers.«arxiv-2312.08516».fhbvmQuadWeight`,
  `Papers.«arxiv-2312.08516».fhbvmEvalMat`, `Papers.«arxiv-2312.08516».fhbvmIntegralMat`,
  `Papers.«arxiv-2312.08516».fhbvmWeightDiag`.
- `Papers.«arxiv-2312.08516».fhbvmMemoryApprox`, `Papers.«arxiv-2312.08516».fhbvmQuasiPoly`,
  `Papers.«arxiv-2312.08516».fhbvmNodalUpdate`, `Papers.«arxiv-2312.08516».IsFHBVMStageSolution`,
  `Papers.«arxiv-2312.08516».fhbvmVarMemoryApprox`, `Papers.«arxiv-2312.08516».fhbvmVarQuasiPoly`,
  `Papers.«arxiv-2312.08516».fhbvmVarNodalUpdate`,
  `Papers.«arxiv-2312.08516».IsFHBVMVariationalStageSolution`.
- `Papers.«arxiv-2312.08516».matrixMittagLefflerPartial`,
  `Papers.«arxiv-2312.08516».matrixMittagLefflerOne`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v1`):
  - `\label{tn}`, `\label{T}`, `\label{hn}`, `\label{rT}`, `\label{yn}`, `\label{Phin}`,
    `\label{ynG}`: `gradedStep`, `gradedNode`, `meshKernelShift`, `localRestriction`,
    `exactMemoryTerm`.
  - `\label{sign}`, `\label{gammaj}`, `\label{finc}`, `\label{finch}`, `\label{Jjaell}`,
    `\label{vform}`, `\label{ytn}`, `\label{fhbvm}`, `\label{sigmaT}`, `\label{Psin}`,
    `\label{Gammaj}`, `\label{Thenc}`, `\label{Thench}`, `\label{vform1}`, `\label{Psitn}`,
    `\label{PsiT}`: `fhbvmWeight`, `fhbvmBasisPoly`, `fhbvmBasisRL`, `fhbvmMemoryKernel`,
    `fhbvmQuadNode`, `fhbvmQuadWeight`, `fhbvmEvalMat`, `fhbvmIntegralMat`, `fhbvmWeightDiag`,
    `fhbvmMemoryApprox`, `fhbvmQuasiPoly`, `fhbvmNodalUpdate`, `IsFHBVMStageSolution`,
    `fhbvmVarMemoryApprox`, `fhbvmVarQuasiPoly`, `fhbvmVarNodalUpdate`,
    `IsFHBVMVariationalStageSolution`.
  - `\label{hPhi}`: `matrixMittagLefflerPartial`, `matrixMittagLefflerOne`.

## Formalization notes

See `README.md#formalization-notes` for formalization notes on the summation subscript in
`G_{n-1}^\alpha` (lines 535 and 547) and the step-size exponent in the Section 4 fixed-point
display (line 683).
-/

public section

namespace Papers.arxiv_2312_08516

open Finset MeasureTheory Polynomial Set
open scoped Kronecker Topology

/-! ### Graded and Uniform Meshes and Piecewise Memory Terms -/

/-- Step size $h_{n+1} = r^n h_1$ on the $n$-th subinterval $[t_n, t_{n+1}]$ (`0`-indexed `n : ℕ`,
recovering a uniform mesh when $r = 1$ and $h_1 = T / N$). -/
def gradedStep (h₁ r : ℝ) (n : ℕ) : ℝ := r ^ n * h₁

/-- Definitional unfolding of `gradedStep`. -/
lemma gradedStep_def (h₁ r : ℝ) (n : ℕ) : gradedStep h₁ r n = r ^ n * h₁ := by rfl

@[simp, grind =] theorem gradedStep_zero (h₁ r : ℝ) : gradedStep h₁ r 0 = h₁ := by
  simp [gradedStep]

@[simp, grind =] theorem gradedStep_one_ratio (h : ℝ) (n : ℕ) : gradedStep h 1 n = h := by
  simp [gradedStep]

/-- Mesh node $t_n = \sum_{\nu = 0}^{n - 1} h_{\nu + 1}$ with $t_0 = 0$. -/
def gradedNode (h₁ r : ℝ) (n : ℕ) : ℝ := ∑ ν ∈ range n, gradedStep h₁ r ν

/-- Definitional unfolding of `gradedNode`. -/
lemma gradedNode_def (h₁ r : ℝ) (n : ℕ) :
    gradedNode h₁ r n = ∑ ν ∈ range n, gradedStep h₁ r ν := by rfl

@[simp, grind =] theorem gradedNode_zero (h₁ r : ℝ) : gradedNode h₁ r 0 = 0 := by
  simp [gradedNode]

@[simp, grind =] theorem gradedNode_succ (h₁ r : ℝ) (n : ℕ) :
    gradedNode h₁ r (n + 1) = gradedNode h₁ r n + gradedStep h₁ r n := by
  simp [gradedNode, Finset.sum_range_succ]

@[simp, grind =] theorem gradedNode_one_ratio (h : ℝ) (n : ℕ) :
    gradedNode h 1 n = (n : ℝ) * h := by
  simp [gradedNode, gradedStep]

/-- Division-free kernel shift $\sum_{j=0}^{d-1} r^j + c r^d$, which equals
$\frac{r^d - 1}{r - 1} + c r^d$ for $r \neq 1$ and $d + c$ for $r = 1$. -/
def meshKernelShift (r : ℝ) (d : ℕ) (c : ℝ) : ℝ :=
  (∑ j ∈ range d, r ^ j) + c * r ^ d

/-- Definitional unfolding of `meshKernelShift`. -/
lemma meshKernelShift_def (r : ℝ) (d : ℕ) (c : ℝ) :
    meshKernelShift r d c = (∑ j ∈ range d, r ^ j) + c * r ^ d := by rfl

@[simp, grind =] theorem meshKernelShift_one (d : ℕ) (c : ℝ) :
    meshKernelShift 1 d c = (d : ℝ) + c := by
  simp [meshKernelShift]

/-- Closed-form geometric-series formula for `meshKernelShift` when $r \neq 1$. -/
theorem meshKernelShift_of_ne_one {r : ℝ} (hr : r ≠ 1) (d : ℕ) (c : ℝ) :
    meshKernelShift r d c = (r ^ d - 1) / (r - 1) + c * r ^ d := by
  rw [meshKernelShift_def, geom_sum_eq hr]

/-- Local restriction $g_{n+1}(x) = g(t_n + x)$ on the subinterval $[t_n, t_{n+1}]$. -/
def localRestriction {F : Type*} (g : ℝ → F) (h₁ r : ℝ) (n : ℕ) (x : ℝ) : F :=
  g (gradedNode h₁ r n + x)

@[simp, grind =] theorem localRestriction_apply {F : Type*} (g : ℝ → F)
    (h₁ r : ℝ) (n : ℕ) (x : ℝ) :
    localRestriction g h₁ r n x = g (gradedNode h₁ r n + x) := by rfl

/-- Exact fractional memory term $G_n^\alpha(c, \rho_\ell)$ on the $n$-th subinterval
$[t_n, t_{n+1}]$ (`0`-indexed `n : ℕ`, summing over prior subintervals $\nu \in \{0, \dots, n-1\}$
with the true local history $y_\nu(\tau h_\nu)$). -/
noncomputable def exactMemoryTerm {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range n,
    (gradedStep h₁ r ν) ^ α •
      ∫ τ in Ioo (0 : ℝ) 1,
        (meshKernelShift r (n - ν) c - τ) ^ (α - 1) •
          f (localRestriction y h₁ r ν (τ * gradedStep h₁ r ν))

/-- Definitional unfolding of `exactMemoryTerm`. -/
lemma exactMemoryTerm_def {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (c : ℝ) :
    exactMemoryTerm α h₁ r f y ρ n c =
      ρ + (Real.Gamma α)⁻¹ • ∑ ν ∈ range n,
        (gradedStep h₁ r ν) ^ α •
          ∫ τ in Ioo (0 : ℝ) 1,
            (meshKernelShift r (n - ν) c - τ) ^ (α - 1) •
              f (localRestriction y h₁ r ν (τ * gradedStep h₁ r ν)) := by rfl

@[simp, grind =] theorem exactMemoryTerm_zero {m : ℕ} (α h₁ r : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (ρ : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    exactMemoryTerm α h₁ r f y ρ 0 c = ρ := by
  simp [exactMemoryTerm]

/-! ### Shifted Jacobi Basis, Gauss–Jacobi Quadrature, and FHBVM$(k, s)$ -/

/-- Normalized weight function $\omega(x) = \alpha (1 - x)^{\alpha - 1}$ on $[0, 1]$. -/
noncomputable def fhbvmWeight (α x : ℝ) : ℝ := α * (1 - x) ^ (α - 1)

/-- Definitional unfolding of `fhbvmWeight`. -/
lemma fhbvmWeight_def (α : ℝ) : fhbvmWeight α = fun x ↦ α * (1 - x) ^ (α - 1) := by rfl

@[simp, grind =] theorem fhbvmWeight_apply (α x : ℝ) :
    fhbvmWeight α x = α * (1 - x) ^ (α - 1) := by rfl

/-- Scaled and shifted Jacobi basis polynomial
$P_j(x) = \sqrt{\frac{2j + \alpha}{\alpha}} P_j^{(\alpha - 1, 0)}(2x - 1)$ on $[0, 1]$. -/
noncomputable def fhbvmBasisPoly (α : ℝ) (j : ℕ) : ℝ[X] :=
  C (Real.sqrt ((2 * (j : ℝ) + α) / α)) *
    (jacobiPoly ℝ (α - 1) 0 j).comp (C 2 * X - 1)

/-- Definitional unfolding of `fhbvmBasisPoly`. -/
lemma fhbvmBasisPoly_def (α : ℝ) (j : ℕ) :
    fhbvmBasisPoly α j =
      C (Real.sqrt ((2 * (j : ℝ) + α) / α)) *
        (jacobiPoly ℝ (α - 1) 0 j).comp (C 2 * X - 1) := by rfl

@[simp, grind =] theorem eval_fhbvmBasisPoly (α : ℝ) (j : ℕ) (x : ℝ) :
    (fhbvmBasisPoly α j).eval x =
      Real.sqrt ((2 * (j : ℝ) + α) / α) *
        (jacobiPoly ℝ (α - 1) 0 j).eval (2 * x - 1) := by
  simp [fhbvmBasisPoly, eval_comp]

/-- Riemann–Liouville fractional integral $(I^\alpha P_j)(c)$ of the $j$-th shifted Jacobi basis
polynomial. -/
noncomputable def fhbvmBasisRL (α : ℝ) (j : ℕ) (c : ℝ) : ℝ :=
  riemannLiouvilleIntegral α 0 (fun τ ↦ (fhbvmBasisPoly α j).eval τ) c

/-- Definitional unfolding of `fhbvmBasisRL`. -/
lemma fhbvmBasisRL_def (α : ℝ) (j : ℕ) (c : ℝ) :
    fhbvmBasisRL α j c =
      riemannLiouvilleIntegral α 0 (fun τ ↦ (fhbvmBasisPoly α j).eval τ) c := by rfl

@[simp, grind =] theorem fhbvmBasisRL_zero_arg (α : ℝ) (j : ℕ) :
    fhbvmBasisRL α j 0 = 0 := by
  simp [fhbvmBasisRL]

/-- Memory kernel integral $J_j^\alpha(x) = \frac{1}{\Gamma(\alpha)} \int_0^1 (x - \tau)^{\alpha-1}
P_j(\tau)\,\mathrm{d}\tau$. -/
noncomputable def fhbvmMemoryKernel (α : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (Real.Gamma α)⁻¹ * ∫ τ in Ioo (0 : ℝ) 1, (x - τ) ^ (α - 1) * (fhbvmBasisPoly α j).eval τ

/-- Definitional unfolding of `fhbvmMemoryKernel`. -/
lemma fhbvmMemoryKernel_def (α : ℝ) (j : ℕ) (x : ℝ) :
    fhbvmMemoryKernel α j x =
      (Real.Gamma α)⁻¹ *
        ∫ τ in Ioo (0 : ℝ) 1, (x - τ) ^ (α - 1) * (fhbvmBasisPoly α j).eval τ := by rfl

/-- Shifted Gauss–Jacobi quadrature node $c_i \in (0, 1)$, zero of $P_k(x)$. -/
noncomputable def fhbvmQuadNode (α : ℝ) (k : ℕ) (i : Fin k) : ℝ :=
  (1 + jacobiZero (α - 1) 0 k i) / 2

/-- Definitional unfolding of `fhbvmQuadNode`. -/
lemma fhbvmQuadNode_def (α : ℝ) (k : ℕ) (i : Fin k) :
    fhbvmQuadNode α k i = (1 + jacobiZero (α - 1) 0 k i) / 2 := by rfl

/-- Shifted Gauss–Jacobi quadrature weight $b_i = \frac{\alpha}{2^\alpha} w_i$ on $[0, 1]$
associated with $\omega(x) = \alpha(1 - x)^{\alpha - 1}$. -/
noncomputable def fhbvmQuadWeight (α : ℝ) (k : ℕ) (i : Fin k) : ℝ :=
  (α / (2 : ℝ) ^ α) * gaussJacobiWeight (α - 1) 0 k i

/-- Definitional unfolding of `fhbvmQuadWeight`. -/
lemma fhbvmQuadWeight_def (α : ℝ) (k : ℕ) (i : Fin k) :
    fhbvmQuadWeight α k i = (α / (2 : ℝ) ^ α) * gaussJacobiWeight (α - 1) 0 k i := by rfl

/-- Basis evaluation matrix $\mathcal{P}_s \in \mathbb{R}^{k \times s}$ with entries
$(\mathcal{P}_s)_{i, j} = P_j(c_i)$. -/
noncomputable def fhbvmEvalMat (α : ℝ) (k s : ℕ) : Matrix (Fin k) (Fin s) ℝ :=
  Matrix.of fun i j ↦ (fhbvmBasisPoly α j.val).eval (fhbvmQuadNode α k i)

@[simp, grind =] theorem fhbvmEvalMat_apply (α : ℝ) (k s : ℕ) (i : Fin k) (j : Fin s) :
    fhbvmEvalMat α k s i j = (fhbvmBasisPoly α j.val).eval (fhbvmQuadNode α k i) := by rfl

/-- Fractional basis integral matrix $\mathcal{I}_s^\alpha \in \mathbb{R}^{k \times s}$ with entries
$(\mathcal{I}_s^\alpha)_{i, j} = (I^\alpha P_j)(c_i)$. -/
noncomputable def fhbvmIntegralMat (α : ℝ) (k s : ℕ) : Matrix (Fin k) (Fin s) ℝ :=
  Matrix.of fun i j ↦ fhbvmBasisRL α j.val (fhbvmQuadNode α k i)

@[simp, grind =] theorem fhbvmIntegralMat_apply (α : ℝ) (k s : ℕ) (i : Fin k) (j : Fin s) :
    fhbvmIntegralMat α k s i j = fhbvmBasisRL α j.val (fhbvmQuadNode α k i) := by rfl

/-- Diagonal quadrature weight matrix $\Omega = \mathrm{diag}(b_1, \dots, b_k) \in
\mathbb{R}^{k \times k}$. -/
noncomputable def fhbvmWeightDiag (α : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (fhbvmQuadWeight α k)

/-- Definitional unfolding of `fhbvmWeightDiag`. -/
lemma fhbvmWeightDiag_def (α : ℝ) (k : ℕ) :
    fhbvmWeightDiag α k = Matrix.diagonal (fhbvmQuadWeight α k) := by rfl

@[simp, grind =] theorem fhbvmWeightDiag_apply_self (α : ℝ) (k : ℕ) (i : Fin k) :
    fhbvmWeightDiag α k i i = fhbvmQuadWeight α k i :=
  Matrix.diagonal_apply_eq _ i

/-- Discrete memory approximation $\phi_n^\alpha(c, \rho_\ell)$ on the $n$-th subinterval
$[t_n, t_{n+1}]$ constructed from prior Fourier–Jacobi coefficient blocks $\gamma^\nu$. -/
noncomputable def fhbvmMemoryApprox {m s : ℕ} (α h₁ r : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (γHist : ℕ → Fin s → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ρ + ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α •
    ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n - ν) c) • γHist ν j

/-- Definitional unfolding of `fhbvmMemoryApprox`. -/
lemma fhbvmMemoryApprox_def {m s : ℕ} (α h₁ r : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (γHist : ℕ → Fin s → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (c : ℝ) :
    fhbvmMemoryApprox α h₁ r ρ γHist n c =
      ρ + ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α •
        ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n - ν) c) •
          γHist ν j := by rfl

@[simp, grind =] theorem fhbvmMemoryApprox_zero {m s : ℕ} (α h₁ r : ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) (γHist : ℕ → Fin s → EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    fhbvmMemoryApprox α h₁ r ρ γHist 0 c = ρ := by
  simp [fhbvmMemoryApprox]

/-- Local quasi-polynomial state approximation $\sigma_{n+1}(c h_{n+1}) = \phi_n^\alpha(c) +
h_{n+1}^\alpha \sum_{j=0}^{s-1} (I^\alpha P_j)(c) \gamma_j^n$ for $c \in [0, 1]$. -/
noncomputable def fhbvmQuasiPoly {m s : ℕ} (α hStep : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin m)) (γ : Fin s → EuclideanSpace ℝ (Fin m))
    (c : ℝ) : EuclideanSpace ℝ (Fin m) :=
  φ c + hStep ^ α • ∑ j : Fin s, fhbvmBasisRL α j.val c • γ j

@[simp, grind =] theorem fhbvmQuasiPoly_apply {m s : ℕ} (α hStep : ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin m)) (γ : Fin s → EuclideanSpace ℝ (Fin m))
    (c : ℝ) :
    fhbvmQuasiPoly α hStep φ γ c =
      φ c + hStep ^ α • ∑ j : Fin s, fhbvmBasisRL α j.val c • γ j := by rfl

/-- Nodal FHBVM$(k, s)$ state update $\phi_n^\alpha(1) + \frac{h_{n+1}^\alpha}{\Gamma(\alpha + 1)}
\gamma_0^n$ at $t_{n+1}$. -/
noncomputable def fhbvmNodalUpdate {m s : ℕ} [NeZero s] (α hStep : ℝ)
    (φOne : EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  φOne + (hStep ^ α / Real.Gamma (α + 1)) • γ ⟨0, NeZero.pos s⟩

@[simp, grind =] theorem fhbvmNodalUpdate_apply {m s : ℕ} [NeZero s] (α hStep : ℝ)
    (φOne : EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) :
    fhbvmNodalUpdate α hStep φOne γ =
      φOne + (hStep ^ α / Real.Gamma (α + 1)) • γ ⟨0, NeZero.pos s⟩ := by rfl

/-- Right-hand side map of the discrete `FHBVM(k, s)` stage system on a single subinterval of step
length `hStep`: $\gamma_j = \sum_{i=1}^k b_i P_j(c_i) f\big(\phi(c_i) + h^\alpha \sum_{r=0}^{s-1}
(I^\alpha P_r)(c_i) \gamma_r\big)$. -/
noncomputable def fhbvmStageRHS {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) (j : Fin s) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
    f (φ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r)

@[simp, grind =] theorem fhbvmStageRHS_apply {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) (j : Fin s) :
    fhbvmStageRHS α k s hStep f φ γ j =
      ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
        f (φ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • γ r) := by rfl

/-- Solution predicate for the `FHBVM(k, s)` nonlinear Fourier–Jacobi stage equation on a step
(Definition 1). -/
def IsFHBVMStageSolution {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : Fin k → EuclideanSpace ℝ (Fin m))
    (γ : Fin s → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ j : Fin s, γ j = fhbvmStageRHS α k s hStep f φ γ j

@[simp, grind =] theorem isFHBVMStageSolution_iff {m : ℕ} {α : ℝ} {k s : ℕ} {hStep : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {φ : Fin k → EuclideanSpace ℝ (Fin m)}
    {γ : Fin s → EuclideanSpace ℝ (Fin m)} :
    IsFHBVMStageSolution α k s hStep f φ γ ↔
      ∀ j : Fin s, γ j = fhbvmStageRHS α k s hStep f φ γ j := by rfl

/-- Flattens a block vector $v : \mathrm{Fin}\ r \to \mathrm{EuclideanSpace}\ \mathbb{R}\
(\mathrm{Fin}\ m)$ into `(Fin r × Fin m) → ℝ` for Kronecker-product matrix equations. -/
def flattenBlockVec {r m : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) :
    Fin r × Fin m → ℝ :=
  fun p ↦ (v p.1).ofLp p.2

@[simp, grind =] theorem flattenBlockVec_apply {r m : ℕ}
    (v : Fin r → EuclideanSpace ℝ (Fin m)) (i : Fin r) (l : Fin m) :
    flattenBlockVec v (i, l) = (v i).ofLp l := by rfl

/-- Discrete variational memory matrix $\Theta_n^\alpha(c, \rho_\ell) \in \mathbb{R}^{m \times m}$
built from prior variational Fourier–Jacobi blocks $\Gamma^\nu$. -/
noncomputable def fhbvmVarMemoryApprox {m s : ℕ} (α h₁ r : ℝ)
    (ΓHist : ℕ → Fin s → Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α •
    ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n - ν) c) • ΓHist ν j

/-- Definitional unfolding of `fhbvmVarMemoryApprox`. -/
lemma fhbvmVarMemoryApprox_def {m s : ℕ} (α h₁ r : ℝ)
    (ΓHist : ℕ → Fin s → Matrix (Fin m) (Fin m) ℝ)
    (n : ℕ) (c : ℝ) :
    fhbvmVarMemoryApprox α h₁ r ΓHist n c =
      1 + ∑ ν ∈ range n, (gradedStep h₁ r ν) ^ α •
        ∑ j : Fin s, fhbvmMemoryKernel α j.val (meshKernelShift r (n - ν) c) •
          ΓHist ν j := by rfl

@[simp, grind =] theorem fhbvmVarMemoryApprox_zero {m s : ℕ} (α h₁ r : ℝ)
    (ΓHist : ℕ → Fin s → Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    fhbvmVarMemoryApprox α h₁ r ΓHist 0 c = 1 := by
  simp [fhbvmVarMemoryApprox]

/-- Local quasi-polynomial variational matrix approximation $\Psi_{n+1}(c h_{n+1}) =
\Theta_n^\alpha(c) + h_{n+1}^\alpha \sum_{j=0}^{s-1} (I^\alpha P_j)(c) \Gamma_j^n$. -/
noncomputable def fhbvmVarQuasiPoly {m s : ℕ} (α hStep : ℝ)
    (Θ : ℝ → Matrix (Fin m) (Fin m) ℝ) (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Θ c + hStep ^ α • ∑ j : Fin s, fhbvmBasisRL α j.val c • Γ j

@[simp, grind =] theorem fhbvmVarQuasiPoly_apply {m s : ℕ} (α hStep : ℝ)
    (Θ : ℝ → Matrix (Fin m) (Fin m) ℝ) (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) :
    fhbvmVarQuasiPoly α hStep Θ Γ c =
      Θ c + hStep ^ α • ∑ j : Fin s, fhbvmBasisRL α j.val c • Γ j := by rfl

/-- Nodal FHBVM$(k, s)$ variational matrix update $\Theta_n^\alpha(1) +
\frac{h_{n+1}^\alpha}{\Gamma(\alpha + 1)} \Gamma_0^n$ at $t_{n+1}$. -/
noncomputable def fhbvmVarNodalUpdate {m s : ℕ} [NeZero s] (α hStep : ℝ)
    (ΘOne : Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ΘOne + (hStep ^ α / Real.Gamma (α + 1)) • Γ ⟨0, NeZero.pos s⟩

@[simp, grind =] theorem fhbvmVarNodalUpdate_apply {m s : ℕ} [NeZero s] (α hStep : ℝ)
    (ΘOne : Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) :
    fhbvmVarNodalUpdate α hStep ΘOne Γ =
      ΘOne + (hStep ^ α / Real.Gamma (α + 1)) • Γ ⟨0, NeZero.pos s⟩ := by rfl

/-- Right-hand side map of the discrete `FHBVM(k, s)` linear variational stage system on a step. -/
noncomputable def fhbvmVarStageRHS {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (J : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Θ : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) (j : Fin s) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
    (J i * (Θ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • Γ r))

@[simp, grind =] theorem fhbvmVarStageRHS_apply {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (J : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Θ : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) (j : Fin s) :
    fhbvmVarStageRHS α k s hStep J Θ Γ j =
      ∑ i : Fin k, (fhbvmEvalMat α k s i j * fhbvmQuadWeight α k i) •
        (J i * (Θ i + hStep ^ α • ∑ r : Fin s, fhbvmIntegralMat α k s i r • Γ r)) := by rfl

/-- Solution predicate for the `FHBVM(k, s)` linear variational stage equation on a step. -/
def IsFHBVMVariationalStageSolution {m : ℕ} (α : ℝ) (k s : ℕ) (hStep : ℝ)
    (J : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Θ : Fin k → Matrix (Fin m) (Fin m) ℝ)
    (Γ : Fin s → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ j : Fin s, Γ j = fhbvmVarStageRHS α k s hStep J Θ Γ j

@[simp, grind =] theorem isFHBVMVariationalStageSolution_iff {m : ℕ} {α : ℝ} {k s : ℕ}
    {hStep : ℝ} {J : Fin k → Matrix (Fin m) (Fin m) ℝ}
    {Θ : Fin k → Matrix (Fin m) (Fin m) ℝ}
    {Γ : Fin s → Matrix (Fin m) (Fin m) ℝ} :
    IsFHBVMVariationalStageSolution α k s hStep J Θ Γ ↔
      ∀ j : Fin s, Γ j = fhbvmVarStageRHS α k s hStep J Θ Γ j := by rfl

/-! ### Matrix Mittag-Leffler Function and Partial-Sum Approximations -/

/-- Degree-$J$ truncated matrix Mittag-Leffler sum $\sum_{j=0}^J \frac{M^j}{\Gamma(\alpha j + 1)}$
used to approximate $E_\alpha(L T^\alpha)$ in the simplified semilinear shooting-Newton method. -/
noncomputable def matrixMittagLefflerPartial {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (J : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j ∈ range (J + 1), (Real.Gamma (α * (j : ℝ) + 1))⁻¹ • M ^ j

/-- Definitional unfolding of `matrixMittagLefflerPartial`. -/
lemma matrixMittagLefflerPartial_def {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (J : ℕ) :
    matrixMittagLefflerPartial α M J =
      ∑ j ∈ range (J + 1), (Real.Gamma (α * (j : ℝ) + 1))⁻¹ • M ^ j := by rfl

@[simp, grind =] theorem matrixMittagLefflerPartial_zero {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixMittagLefflerPartial α M 0 = 1 := by
  simp [matrixMittagLefflerPartial]

/-- One-parameter matrix Mittag-Leffler function $E_\alpha(M) = \sum_{j=0}^\infty
\frac{M^j}{\Gamma(\alpha j + 1)}$, defined via the Banach algebra of continuous linear maps on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def matrixMittagLefflerOne {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm
    (∑' j : ℕ, (Real.Gamma (α * (j : ℝ) + 1))⁻¹ •
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j)

/-- Definitional unfolding of `matrixMittagLefflerOne`. -/
lemma matrixMittagLefflerOne_def {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixMittagLefflerOne α M =
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm
        (∑' j : ℕ, (Real.Gamma (α * (j : ℝ) + 1))⁻¹ •
          (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j) := by rfl

@[simp, grind =] theorem toEuclideanCLM_matrixMittagLefflerOne {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (matrixMittagLefflerOne α M) =
      ∑' j : ℕ, (Real.Gamma (α * (j : ℝ) + 1))⁻¹ •
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j := by
  rw [matrixMittagLefflerOne_def]
  exact (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _

@[simp, grind =] theorem matrixMittagLefflerOne_zero {m : ℕ} (α : ℝ) :
    matrixMittagLefflerOne α (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  apply EquivLike.injective e
  change e (matrixMittagLefflerOne α 0) = e 1
  rw [toEuclideanCLM_matrixMittagLefflerOne, map_zero, map_one, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

end Papers.arxiv_2312_08516
