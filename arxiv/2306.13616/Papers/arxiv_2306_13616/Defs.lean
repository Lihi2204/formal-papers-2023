module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Exponential

/-!
# Core Definitions for Generalized Kuramoto-Sakaguchi Chimera Dynamics

This module defines the canonical mathematical objects for the generalized Kuramoto-Sakaguchi
oscillator model on unit spheres in $\mathbb{R}^M$ and $\mathbb{C}^M$ and its two-population
network formulation (`arXiv:2306.13616v1`):

1. **Matrix action and phase-lag coupling matrices**:
   - `Papers.arxiv_2306_13616.applyMat`: action of an $M \times M$ matrix over
     $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ on `EuclideanSpace 𝕜 (Fin M)`.
   - `Papers.arxiv_2306_13616.evenCouplingMatrix`: isoclinic block-rotation matrix in even
     real dimension $M = 2p$ with phase-lag angle $\alpha$.
   - `Papers.arxiv_2306_13616.oddCouplingMatrix`: block-rotation matrix in odd real dimension
     $M = 2p + 1$ fixing the $M$-axis and rotating the orthogonal hyperplane $M^\perp$ by $\alpha$.
   - `Papers.arxiv_2306_13616.complexCouplingMatrix`: scalar phase-rotation matrix
     $e^{-i\alpha} I_M$ on $\mathbb{C}^M$.
2. **Microscopic and macroscopic generalized Kuramoto-Sakaguchi dynamics**:
   - `Papers.arxiv_2306_13616.kuramotoOrderParamVec`: center-of-mass order parameter vector
     $\mathbf{m} = \frac{1}{N}\sum_{k=1}^N \mathbf{x}_k$.
   - `Papers.arxiv_2306_13616.microVectorField`: spherical oscillator vector field
     $-\langle \mathbf{g}, \mathbf{x}\rangle \mathbf{x} + \mathbf{g}$.
   - `Papers.arxiv_2306_13616.realOrderScale`: Tanaka's real dimension hypergeometric factor
     $h(s, M) = \frac{M - 1}{M} \, {}_2F_1(\frac{1}{2}, 1; \frac{M + 2}{2}; s)$.
   - `Papers.arxiv_2306_13616.wsVectorFieldReal` and
     `Papers.arxiv_2306_13616.wsVectorFieldComplex`: single-population macroscopic
     Watanabe-Strogatz vector fields.
   - `Papers.arxiv_2306_13616.twoPopComplexRHS` and
     `Papers.arxiv_2306_13616.twoPopRealRHS`: two-population coupled Watanabe-Strogatz vector
     fields with intra-population weight $\mu$ and inter-population weight $\nu$.
3. **Generalized Watanabe-Strogatz transformation, Poisson kernels, and invariants**:
   - `Papers.arxiv_2306_13616.wsPolarFactor` ($H(\mathbf{b})^{1/2}$) and
     `Papers.arxiv_2306_13616.mobiusTransformVec`.
   - `Papers.arxiv_2306_13616.poissonKernel1D`,
     `Papers.arxiv_2306_13616.complexPoissonKernel`, and
     `Papers.arxiv_2306_13616.realPoissonKernel`.
   - `Papers.arxiv_2306_13616.complexConservedC1`,
     `Papers.arxiv_2306_13616.complexConservedC2`,
     `Papers.arxiv_2306_13616.realConservedC1`, and
     `Papers.arxiv_2306_13616.realConservedC2`.

## Source correspondence

Formalizes the core definitions of `IOPLaTeXGuidelines.tex`
(Eqs. `eq:KS_phase`, `eq:Poisson_kernel`, `eq:COM`, `eq:Tanaka_WS`, `eq:WS_dynamics_Tanaka`,
`eq:order_real`, `eq:order_complex`, `eq:one_pop_governing`,
`eq:WS_complex_two_pop_governing`, `eq:sym1`, `eq:sym2`, `eq:normalized_Poisson`,
`eq:higher_poisson`, `eq:higher_poisson_real`, `eq:WS_two_population_real`, `eq:con1_real`,
`eq:con2_real`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_13616

open scoped Matrix InnerProductSpace

/-! ### Matrix action on Euclidean space -/

/-- Action of an $M \times M$ matrix over $\mathbb{K}$ on `EuclideanSpace 𝕜 (Fin M)`. -/
noncomputable def applyMat {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    EuclideanSpace 𝕜 (Fin M) :=
  WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))

/-- Definitional unfolding of `applyMat`. -/
theorem applyMat_def {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat A x = WithLp.toLp 2 (A.mulVec (WithLp.ofLp x)) :=
  rfl

/-- Coordinate evaluation of `applyMat`. -/
@[simp]
theorem applyMat_apply {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) (i : Fin M) :
    applyMat A x i = ∑ j : Fin M, A i j * x j :=
  rfl

/-- Action of the identity matrix fixes every vector. -/
@[simp]
theorem applyMat_one {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (1 : Matrix (Fin M) (Fin M) 𝕜) x = x := by
  ext i
  simp [Matrix.one_apply]

/-- Matrix multiplication composes under `applyMat`. -/
@[simp]
theorem applyMat_mul {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A B : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (A * B) x = applyMat A (applyMat B x) := by
  ext i
  simp only [applyMat_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Scalar multiplication commutes with `applyMat`. -/
@[simp]
theorem applyMat_smul {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (c : 𝕜) (A : Matrix (Fin M) (Fin M) 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (c • A) x = c • applyMat A x := by
  ext i
  simp [Finset.mul_sum, mul_assoc]

/-- `applyMat` is additive in the vector argument. -/
@[simp]
theorem applyMat_add {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (x y : EuclideanSpace 𝕜 (Fin M)) :
    applyMat A (x + y) = applyMat A x + applyMat A y := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

/-- `applyMat` is linear with respect to scalar multiplication of the vector. -/
@[simp]
theorem applyMat_smul_vec {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (c : 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    applyMat A (c • x) = c • applyMat A x := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

/-- Adjoint identity for `applyMat` with respect to `inner 𝕜`. -/
theorem inner_applyMat_left {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (x y : EuclideanSpace 𝕜 (Fin M)) :
    inner 𝕜 (applyMat A x) y = inner 𝕜 x (applyMat Aᴴ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, applyMat_apply, Matrix.conjTranspose_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Coupling matrices (`sec:BF`) -/

/-- The $2 \times 2$ phase-lag rotation block
$\begin{pmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{pmatrix}$. -/
noncomputable def evenRotBlock (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
    else (if j = 0 then Real.sin α else Real.cos α)

/-- Definitional unfolding of `evenRotBlock`. -/
theorem evenRotBlock_def (α : ℝ) :
    evenRotBlock α = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
      else (if j = 0 then Real.sin α else Real.cos α) :=
  rfl

/-- Entry evaluation of `evenRotBlock`. -/
@[simp]
theorem evenRotBlock_apply (α : ℝ) (i j : Fin 2) :
    evenRotBlock α i j =
      if i = 0 then (if j = 0 then Real.cos α else -Real.sin α)
      else (if j = 0 then Real.sin α else Real.cos α) :=
  rfl

/-- Isoclinic block-diagonal rotation coupling matrix in even real dimension $M = 2p$. -/
noncomputable def evenCouplingMatrix (p : ℕ) (α : ℝ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
      else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
    else 0

/-- Definitional unfolding of `evenCouplingMatrix`. -/
theorem evenCouplingMatrix_def (p : ℕ) (α : ℝ) :
    evenCouplingMatrix p α = Matrix.of fun i j ↦
      if i.val / 2 = j.val / 2 then
        if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
        else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
      else 0 :=
  rfl

/-- Entry evaluation of `evenCouplingMatrix`. -/
@[simp]
theorem evenCouplingMatrix_apply (p : ℕ) (α : ℝ) (i j : Fin (2 * p)) :
    evenCouplingMatrix p α i j =
      if i.val / 2 = j.val / 2 then
        if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
        else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
      else 0 :=
  rfl

/-- Block-diagonal rotation coupling matrix in odd real dimension $M = 2p + 1$, fixing the
$M$-axis (index $2p$) and rotating the orthogonal hyperplane $M^\perp$ isoclinically by $\alpha$. -/
noncomputable def oddCouplingMatrix (p : ℕ) (α : ℝ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 2 * p ∧ j.val < 2 * p then
      if i.val / 2 = j.val / 2 then
        if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
        else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
      else 0
    else if i.val = 2 * p ∧ j.val = 2 * p then 1
    else 0

/-- Definitional unfolding of `oddCouplingMatrix`. -/
theorem oddCouplingMatrix_def (p : ℕ) (α : ℝ) :
    oddCouplingMatrix p α = Matrix.of fun i j ↦
      if i.val < 2 * p ∧ j.val < 2 * p then
        if i.val / 2 = j.val / 2 then
          if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
          else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
        else 0
      else if i.val = 2 * p ∧ j.val = 2 * p then 1
      else 0 :=
  rfl

/-- Entry evaluation of `oddCouplingMatrix`. -/
@[simp]
theorem oddCouplingMatrix_apply (p : ℕ) (α : ℝ) (i j : Fin (2 * p + 1)) :
    oddCouplingMatrix p α i j =
      if i.val < 2 * p ∧ j.val < 2 * p then
        if i.val / 2 = j.val / 2 then
          if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos α else -Real.sin α)
          else (if j.val % 2 = 0 then Real.sin α else Real.cos α)
        else 0
      else if i.val = 2 * p ∧ j.val = 2 * p then 1
      else 0 :=
  rfl

/-- Complex phase-lag coupling matrix $\mathbf{K} = e^{-i\alpha} I_M$ on $\mathbb{C}^M$. -/
noncomputable def complexCouplingMatrix (M : ℕ) (α : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Complex.exp (-Complex.I * (α : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional unfolding of `complexCouplingMatrix`. -/
theorem complexCouplingMatrix_def (M : ℕ) (α : ℝ) :
    complexCouplingMatrix M α =
      Complex.exp (-Complex.I * (α : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) :=
  rfl

/-- Action of `complexCouplingMatrix` scales every vector by $e^{-i\alpha}$. -/
@[simp]
theorem applyMat_complexCouplingMatrix {M : ℕ} (α : ℝ)
    (ψ : EuclideanSpace ℂ (Fin M)) :
    applyMat (complexCouplingMatrix M α) ψ =
      Complex.exp (-Complex.I * (α : ℂ)) • ψ := by
  simp [complexCouplingMatrix_def]

/-! ### Order parameters, vector fields, and Watanabe-Strogatz transformations -/

/-- Vector Kuramoto order parameter $\mathbf{m} = \frac{1}{N}\sum_{k=1}^N \mathbf{x}_k$
(`eq:COM`, `eq:order_parameter_complex`). -/
noncomputable def kuramotoOrderParamVec {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (x : Fin N → EuclideanSpace 𝕜 (Fin M)) : EuclideanSpace 𝕜 (Fin M) :=
  ((N : 𝕜)⁻¹) • ∑ k : Fin N, x k

/-- Definitional unfolding of `kuramotoOrderParamVec`. -/
theorem kuramotoOrderParamVec_def {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ}
    (x : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    kuramotoOrderParamVec x = ((N : 𝕜)⁻¹) • ∑ k : Fin N, x k :=
  rfl

/-- Microscopic spherical Kuramoto-Sakaguchi vector field
$-\langle \mathbf{g}, \mathbf{x} \rangle \mathbf{x} + \mathbf{g}$ (`eq:micro_two_pop`). -/
noncomputable def microVectorField {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (g x : EuclideanSpace 𝕜 (Fin M)) : EuclideanSpace 𝕜 (Fin M) :=
  -(inner 𝕜 g x) • x + g

/-- Definitional unfolding of `microVectorField`. -/
theorem microVectorField_def {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (g x : EuclideanSpace 𝕜 (Fin M)) :
    microVectorField g x = -(inner 𝕜 g x) • x + g :=
  rfl

/-- Tanaka's real-space order-parameter scaling factor
$h(s, M) = \frac{M - 1}{M} \, {}_2F_1(\frac{1}{2}, 1; \frac{M + 2}{2}; s)$ (`eq:order_real`). -/
noncomputable def realOrderScale (s : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) - 1) / (M : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 : ℝ) (((M : ℝ) + 2) / 2) s

/-- Definitional unfolding of `realOrderScale`. -/
theorem realOrderScale_def (s : ℝ) (M : ℕ) :
    realOrderScale s M =
      ((M : ℝ) - 1) / (M : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 : ℝ) (((M : ℝ) + 2) / 2) s :=
  rfl

/-- Value of `realOrderScale` at $s = 0$ is $(M - 1) / M$. -/
@[simp]
theorem realOrderScale_zero (M : ℕ) :
    realOrderScale 0 M = ((M : ℝ) - 1) / (M : ℝ) := by
  simp [realOrderScale_def]

/-- Single-population macroscopic Watanabe-Strogatz vector field on $\mathbb{R}^M$
(`eq:one_pop_governing`). -/
noncomputable def wsVectorFieldReal {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (ψ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  realOrderScale (‖ψ‖ ^ 2) M • microVectorField (applyMat K ψ) ψ

/-- Definitional unfolding of `wsVectorFieldReal`. -/
theorem wsVectorFieldReal_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (ψ : EuclideanSpace ℝ (Fin M)) :
    wsVectorFieldReal K ψ =
      realOrderScale (‖ψ‖ ^ 2) M • microVectorField (applyMat K ψ) ψ :=
  rfl

/-- Single-population macroscopic Watanabe-Strogatz vector field on $\mathbb{C}^M$
(`sec:BF`). -/
noncomputable def wsVectorFieldComplex {M : ℕ} (α : ℝ)
    (ψ : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  microVectorField (applyMat (complexCouplingMatrix M α) ψ) ψ

/-- Definitional unfolding of `wsVectorFieldComplex`. -/
theorem wsVectorFieldComplex_def {M : ℕ} (α : ℝ)
    (ψ : EuclideanSpace ℂ (Fin M)) :
    wsVectorFieldComplex α ψ =
      microVectorField (applyMat (complexCouplingMatrix M α) ψ) ψ :=
  rfl

/-- Two-population macroscopic Watanabe-Strogatz vector field on $\mathbb{C}^M$
(`eq:WS_complex_two_pop_governing`), evaluated for a population $\boldsymbol{\psi}_a$ coupled to
$\boldsymbol{\psi}_b$ with intra-population weight $\mu$, inter-population weight $\nu$, and
phase lag $\alpha$. -/
noncomputable def twoPopComplexRHS {M : ℕ} (μ ν α : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) :=
  let g := (μ : ℂ) • applyMat (complexCouplingMatrix M α) ψ₁ +
    (ν : ℂ) • applyMat (complexCouplingMatrix M α) ψ₂
  microVectorField g ψ₁

/-- Definitional unfolding of `twoPopComplexRHS`. -/
theorem twoPopComplexRHS_def {M : ℕ} (μ ν α : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M)) :
    twoPopComplexRHS μ ν α ψ₁ ψ₂ =
      microVectorField
        ((μ : ℂ) • applyMat (complexCouplingMatrix M α) ψ₁ +
          (ν : ℂ) • applyMat (complexCouplingMatrix M α) ψ₂)
        ψ₁ :=
  rfl

/-- Two-population macroscopic Watanabe-Strogatz vector field on $\mathbb{R}^M$
(`eq:WS_two_population_real`). -/
noncomputable def twoPopRealRHS {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (μ ν : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  let g := (μ * realOrderScale (‖ψ₁‖ ^ 2) M) • applyMat K ψ₁ +
    (ν * realOrderScale (‖ψ₂‖ ^ 2) M) • applyMat K ψ₂
  microVectorField g ψ₁

/-- Definitional unfolding of `twoPopRealRHS`. -/
theorem twoPopRealRHS_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (μ ν : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin M)) :
    twoPopRealRHS K μ ν ψ₁ ψ₂ =
      microVectorField
        ((μ * realOrderScale (‖ψ₁‖ ^ 2) M) • applyMat K ψ₁ +
          (ν * realOrderScale (‖ψ₂‖ ^ 2) M) • applyMat K ψ₂)
        ψ₁ :=
  rfl

/-- Vector linear fractional (generalized Watanabe-Strogatz) transformation
$M_{\mathbf{A}, \mathbf{b}}(\mathbf{x}_0) = \frac{\mathbf{A}\mathbf{x}_0 + \mathbf{b}}
{\langle \mathbf{b}, \mathbf{A}\mathbf{x}_0\rangle + 1}$ (`eq:Tanaka_WS`). -/
noncomputable def mobiusTransformVec {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (b x₀ : EuclideanSpace 𝕜 (Fin M)) :
    EuclideanSpace 𝕜 (Fin M) :=
  (inner 𝕜 b (applyMat A x₀) + 1)⁻¹ • (applyMat A x₀ + b)

/-- Definitional unfolding of `mobiusTransformVec`. -/
theorem mobiusTransformVec_def {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) 𝕜) (b x₀ : EuclideanSpace 𝕜 (Fin M)) :
    mobiusTransformVec A b x₀ =
      (inner 𝕜 b (applyMat A x₀) + 1)⁻¹ • (applyMat A x₀ + b) :=
  rfl

/-- Positive Hermitian square root $\mathbf{H}(\mathbf{b})^{1/2}$ of
$\mathbf{H}(\mathbf{b}) = (1 - \|\mathbf{b}\|^2)I_M + \mathbf{b}\mathbf{b}^\dagger$ for
$\|\mathbf{b}\| < 1$ (`Sec:review`, line 220). -/
noncomputable def wsPolarFactor {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) : Matrix (Fin M) (Fin M) 𝕜 :=
  if b = 0 then 1
  else
    let s : 𝕜 := algebraMap ℝ 𝕜 (Real.sqrt (1 - ‖b‖ ^ 2))
    let invN2 : 𝕜 := algebraMap ℝ 𝕜 ((‖b‖ ^ 2)⁻¹)
    s • (1 : Matrix (Fin M) (Fin M) 𝕜) +
      ((1 - s) * invN2) • Matrix.of fun i j ↦ b i * star (b j)

/-- Definitional unfolding of `wsPolarFactor`. -/
theorem wsPolarFactor_def {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) :
    wsPolarFactor b =
      if b = 0 then 1
      else
        let s : 𝕜 := algebraMap ℝ 𝕜 (Real.sqrt (1 - ‖b‖ ^ 2))
        let invN2 : 𝕜 := algebraMap ℝ 𝕜 ((‖b‖ ^ 2)⁻¹)
        s • (1 : Matrix (Fin M) (Fin M) 𝕜) +
          ((1 - s) * invN2) • Matrix.of fun i j ↦ b i * star (b j) :=
  rfl

/-- One-dimensional normalized Poisson kernel
$\frac{1}{2\pi}\frac{1 - r^2}{1 - 2r\cos\varphi + r^2}$ (`eq:Poisson_kernel`,
`eq:normalized_Poisson`). -/
noncomputable def poissonKernel1D (r φ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2))

/-- Definitional unfolding of `poissonKernel1D`. -/
theorem poissonKernel1D_def (r φ : ℝ) :
    poissonKernel1D r φ =
      (1 / (2 * Real.pi)) * ((1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)) :=
  rfl

/-- Higher-dimensional complex Poisson kernel density (up to the sphere surface-area constant
$S_{2M}$) $\frac{1 - \|\boldsymbol{\psi}\|^2}{\|\boldsymbol{\psi} - \mathbf{x}\|^{2M}}$
(`eq:higher_poisson`). -/
noncomputable def complexPoissonKernel {M : ℕ}
    (ψ x : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (1 - ‖ψ‖ ^ 2) / (‖ψ - x‖ ^ (2 * M))

/-- Definitional unfolding of `complexPoissonKernel`. -/
theorem complexPoissonKernel_def {M : ℕ}
    (ψ x : EuclideanSpace ℂ (Fin M)) :
    complexPoissonKernel ψ x = (1 - ‖ψ‖ ^ 2) / (‖ψ - x‖ ^ (2 * M)) :=
  rfl

/-- Higher-dimensional real Poisson kernel density (up to the sphere surface-area constant
$S_M$) $\frac{1 - \|\boldsymbol{\psi}\|^2}{\|\boldsymbol{\psi} - \mathbf{x}\|^M}$
(`eq:higher_poisson_real`). -/
noncomputable def realPoissonKernel {M : ℕ}
    (ψ x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 - ‖ψ‖ ^ 2) / (‖ψ - x‖ ^ M)

/-- Definitional unfolding of `realPoissonKernel`. -/
theorem realPoissonKernel_def {M : ℕ}
    (ψ x : EuclideanSpace ℝ (Fin M)) :
    realPoissonKernel ψ x = (1 - ‖ψ‖ ^ 2) / (‖ψ - x‖ ^ M) :=
  rfl

/-- First phase-difference invariant $C_1(\Theta_1, \Theta_2) = \sin(\Theta_1 - \Theta_2)$
(`eq:sym1`). -/
noncomputable def complexConservedC1 (Θ₁ Θ₂ : ℝ) : ℝ :=
  Real.sin (Θ₁ - Θ₂)

/-- Definitional unfolding of `complexConservedC1`. -/
theorem complexConservedC1_def (Θ₁ Θ₂ : ℝ) :
    complexConservedC1 Θ₁ Θ₂ = Real.sin (Θ₁ - Θ₂) :=
  rfl

/-- Second modulus-determinant invariant
$C_2(\mathbf{z}, \mathbf{w}) = (|z_1||w_2| - |z_2||w_1|)^2$ on $\mathbb{C}^2$ (`eq:sym2`). -/
noncomputable def complexConservedC2 (z w : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (‖z 0‖ * ‖w 1‖ - ‖z 1‖ * ‖w 0‖) ^ 2

/-- Definitional unfolding of `complexConservedC2`. -/
theorem complexConservedC2_def (z w : EuclideanSpace ℂ (Fin 2)) :
    complexConservedC2 z w = (‖z 0‖ * ‖w 1‖ - ‖z 1‖ * ‖w 0‖) ^ 2 :=
  rfl

/-- First real phase-difference invariant $C_1(\Theta_1, \Theta_2) = \sin(\Theta_1 - \Theta_2)$
(`eq:con1_real`). -/
noncomputable def realConservedC1 (Θ₁ Θ₂ : ℝ) : ℝ :=
  Real.sin (Θ₁ - Θ₂)

/-- Definitional unfolding of `realConservedC1`. -/
theorem realConservedC1_def (Θ₁ Θ₂ : ℝ) :
    realConservedC1 Θ₁ Θ₂ = Real.sin (Θ₁ - Θ₂) :=
  rfl

/-- Second real block-norm invariant
$C_2(\mathbf{x}, \mathbf{y}) = (\sum_{k=1}^4 x_k^2)(\sum_{k=1}^4 y_k^2) -
(\sqrt{x_1^2 + x_2^2}\sqrt{y_1^2 + y_2^2} + \sqrt{x_3^2 + x_4^2}\sqrt{y_3^2 + y_4^2})^2$
on $\mathbb{R}^4$ (`eq:con2_real`). -/
noncomputable def realConservedC2 (x y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∑ k : Fin 4, x k ^ 2) * (∑ k : Fin 4, y k ^ 2) -
    (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sqrt (y 0 ^ 2 + y 1 ^ 2) +
      Real.sqrt (x 2 ^ 2 + x 3 ^ 2) * Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 2

/-- Definitional unfolding of `realConservedC2`. -/
theorem realConservedC2_def (x y : EuclideanSpace ℝ (Fin 4)) :
    realConservedC2 x y =
      (∑ k : Fin 4, x k ^ 2) * (∑ k : Fin 4, y k ^ 2) -
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sqrt (y 0 ^ 2 + y 1 ^ 2) +
          Real.sqrt (x 2 ^ 2 + x 3 ^ 2) * Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 2 :=
  rfl

end Papers.arxiv_2306_13616
