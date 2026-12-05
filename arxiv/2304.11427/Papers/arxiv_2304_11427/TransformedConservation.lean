module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Affine

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Steady Conservation Laws and Curvilinear Reference-Domain Pullbacks

This module formalizes, under standard Lean axioms, the continuum governing equations and
curvilinear reference-domain coordinate transformations for steady inviscid conservation laws
from `arXiv:2304.11427v1`.

On physical space `Fin d → ℝ` with state space `Fin m → ℝ`, a steady system of `m` conservation
laws takes the divergence form `∇ · F(U) = S(U)` away from shock discontinuities, coupled with the
steady Rankine–Hugoniot jump condition `(F(U⁺) - F(U⁻)) n = 0` across shock hypersurfaces with
normal `n`. Under a `C²` domain diffeomorphism `Gmap : Ω₀ → Ω` with deformation gradient
`G = ∇̄ Gmap` and Jacobian determinant `g = det G ≠ 0`, the physical state, flux, and source pull
back to the reference domain `Ω₀` via
`Ū(X) = U(Gmap(X))`, `F̄(W̄; Θ) = (det Θ) F(W̄) Θ⁻ᵀ`, and `S̄(W̄; q) = q S(W̄)`.

Using Schwarz symmetry of second Fréchet derivatives and the alternating determinant structure of
cofactors, we prove the general multidimensional `C²` nonlinear Piola identity in both adjugate and
inverse-transpose cofactor forms, deduce curved-mesh free-stream preservation
`∇̄ · F̄(W₀; ∇̄ Gmap) = 0` for constant states `W₀`, establish the pointwise Piola–chain-rule
identity `∇̄ · F̄(U ∘ Gmap; ∇̄ Gmap)(X) = g(X) • (∇ · F(U))(Gmap X)`, prove the exact equivalence
between physical and reference conservation laws on open domains, establish the Nanson normal
equivalence for reference Rankine–Hugoniot jumps, and connect the affine specialization
`X ↦ p + L X` directly to `ContinuousLinearEquiv.affineFluxPullback`.

## Main declarations

* `Papers.arxiv_2304_11427.frobInner`: Frobenius inner product `A : B = ∑ i, ∑ j, A i j * B i j`
  on `m × d` real matrices, with trace characterization and positive-definiteness.
* `Papers.arxiv_2304_11427.vecGrad`, `Papers.arxiv_2304_11427.matrixDiv`,
  `Papers.arxiv_2304_11427.div_vecMul_matrix_eq_frobInner_add_dotProduct`: vector spatial
  gradient, row-wise matrix divergence, and the Leibniz weak-form divergence identity.
* `Papers.arxiv_2304_11427.IsSteadyConservationSol`,
  `Papers.arxiv_2304_11427.IsSteadyRankineHugoniot`: physical steady conservation-law solutions
  and steady Rankine–Hugoniot jump conditions across discontinuity hypersurfaces.
* `Papers.arxiv_2304_11427.defGrad`, `Papers.arxiv_2304_11427.jacobianDet`,
  `Papers.arxiv_2304_11427.IsDomainDiffeo`, `Papers.arxiv_2304_11427.quadraticShear2D`:
  reference-to-physical deformation gradient `G = ∇̄ Gmap`, Jacobian `g = det G`, `C²` domain
  diffeomorphisms `𝔾`, and concrete identity, affine, and nonlinear curvilinear 2D instantiations.
* `Papers.arxiv_2304_11427.transformedSol`, `Papers.arxiv_2304_11427.transformedFlux`,
  `Papers.arxiv_2304_11427.transformedSource`,
  `Papers.arxiv_2304_11427.transformedFlux_col_eq_affineFluxPullback`: transformed state,
  contravariant Piola flux, scaled source, adjugate identity, and `TauCeti` affine pullback bridge.
* `Papers.arxiv_2304_11427.sum_fderiv_adjugate_defGrad_eq_zero`,
  `Papers.arxiv_2304_11427.sum_fderiv_cofactor_defGrad_eq_zero`,
  `Papers.arxiv_2304_11427.matrixDiv_transformedFlux_const_eq_zero`,
  `Papers.arxiv_2304_11427.matrixDiv_transformedFlux_comp_eq`,
  `Papers.arxiv_2304_11427.IsTransformedConservationSol`,
  `Papers.arxiv_2304_11427.isTransformedConservationSol_iff_isSteadyConservationSol`,
  `Papers.arxiv_2304_11427.isSteadyRankineHugoniot_transformedFlux_iff`: multidimensional `C²`
  nonlinear Piola identities, free-stream preservation, conservation-law pullback equivalence, and
  reference Rankine–Hugoniot Nanson jump equivalence.

## Source correspondence

* `govern.tex` (`arXiv:2304.11427v1`, ):
  - Section 2.1: steady system of `m`
    inviscid conservation laws `∇ · F(U) = S(U)` on `Ω ⊆ ℝ^d` and Rankine–Hugoniot jump conditions
    at discontinuities (`frobInner`, `vecGrad`, `matrixDiv`,
    `div_vecMul_matrix_eq_frobInner_add_dotProduct`, `IsSteadyConservationSol`,
    `IsSteadyRankineHugoniot`).
  - Section 2.2:
    collection `𝔾` of reference-to-physical domain diffeomorphisms `Gmap : Ω₀ → Ω`, deformation
    gradient `G = ∇̄ Gmap` and Jacobian `g = det G`, transformed state `Ū = U ∘ Gmap`, transformed
    flux `F̄(W̄; Θ) = (det Θ) F(W̄) Θ⁻ᵀ`, transformed source `S̄(W̄; q) = q S(W̄)`, and transformed
    reference conservation law `∇̄ · F̄(Ū; G) = S̄(Ū; g)` (`defGrad`, `jacobianDet`,
    `IsDomainDiffeo`, `transformedSol`, `transformedFlux`, `transformedSource`,
    `sum_fderiv_adjugate_defGrad_eq_zero`, `sum_fderiv_cofactor_defGrad_eq_zero`,
    `matrixDiv_transformedFlux_const_eq_zero`, `matrixDiv_transformedFlux_comp_eq`,
    `IsTransformedConservationSol`, `isTransformedConservationSol_iff_isSteadyConservationSol`,
    `isSteadyRankineHugoniot_transformedFlux_iff`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Papers.arxiv_2304_11427

/-! ### Frobenius Inner Product on Rectangular Matrices -/

/-- The Frobenius (double-contraction) inner product `A : B = ∑ i, ∑ j, A i j * B i j` of two
`m × d` real matrices. -/
noncomputable def frobInner {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin d, A i j * B i j

/-- Definitional unfolding of `frobInner`. -/
theorem frobInner_def {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin d, A i j * B i j :=
  rfl

/-- Coordinate double-sum expansion of `frobInner`. -/
@[simp, grind =]
theorem frobInner_apply {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin d, A i j * B i j :=
  rfl

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (A i j) (B i j)

/-- The Frobenius inner product vanishes when the left argument is zero. -/
theorem frobInner_zero_left {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner 0 B = 0 := by
  simp

/-- The Frobenius inner product vanishes when the right argument is zero. -/
theorem frobInner_zero_right {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A 0 = 0 := by
  simp

/-- Left additivity of the Frobenius inner product. -/
theorem frobInner_add_left {m d : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the Frobenius inner product. -/
theorem frobInner_add_right {m d : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left negation invariance of the Frobenius inner product. -/
theorem frobInner_neg_left {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner (-A) B = -frobInner A B := by
  simp only [frobInner_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation invariance of the Frobenius inner product. -/
theorem frobInner_neg_right {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A (-B) = -frobInner A B := by
  simp only [frobInner_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Left subtraction linearity of the Frobenius inner product. -/
theorem frobInner_sub_left {m d : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  rw [sub_eq_add_neg, frobInner_add_left, frobInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of the Frobenius inner product. -/
theorem frobInner_sub_right {m d : ℕ} (A B₁ B₂ : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  rw [sub_eq_add_neg, frobInner_add_right, frobInner_neg_right, sub_eq_add_neg]

/-- Left scalar homogeneity of the Frobenius inner product. -/
theorem frobInner_smul_left {m d : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right scalar homogeneity of the Frobenius inner product. -/
theorem frobInner_smul_right {m d : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Trace representation `A : B = tr(Aᵀ B)` of the Frobenius inner product. -/
theorem frobInner_eq_trace_transpose_mul {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  simp only [frobInner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Trace representation `A : B = tr(A Bᵀ)` of the Frobenius inner product. -/
theorem frobInner_eq_trace_mul_transpose {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner A B = (A * Bᵀ).trace := by
  simp only [frobInner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- Adjointness of right multiplication by `Cᵀ` with respect to `frobInner`:
`(A Cᵀ) : B = A : (B C)`. -/
theorem frobInner_mul_transpose_left {m d : ℕ} (A B : Matrix (Fin m) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A * Cᵀ) B = frobInner A (B * C) := by
  rw [frobInner_eq_trace_mul_transpose, frobInner_eq_trace_mul_transpose]
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul]

/-- Nonnegativity of the self Frobenius inner product `A : A ≥ 0`. -/
theorem frobInner_self_nonneg {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Definite vanishing of the Frobenius inner product: `A : A = 0` if and only if `A = 0`. -/
theorem frobInner_self_eq_zero_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} :
    frobInner A A = 0 ↔ A = 0 := by
  rw [frobInner_apply]
  constructor
  · intro h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∑ j : Fin d, A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp h
    ext i j
    have hj : ∀ k ∈ (Finset.univ : Finset (Fin d)), A i k * A i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A i k)).mp
        (hi i (Finset.mem_univ i))
    exact mul_self_eq_zero.mp (hj j (Finset.mem_univ j))
  · rintro rfl
    simp

/-! ### Vector Gradient, Row-Wise Matrix Divergence & Leibniz Weak-Form Rule -/

/-- Spatial gradient matrix `(∇ψ(x))_{i, j} = ∂_{x_j} ψ_i(x)` of a vector-valued function
`ψ : (Fin d → ℝ) → (Fin m → ℝ)`. -/
noncomputable def vecGrad {m d : ℕ} (ψ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ ψ y i) x (Pi.single j 1)

/-- Definitional unfolding of `vecGrad`. -/
theorem vecGrad_def {m d : ℕ} (ψ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    vecGrad ψ x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ ψ y i) x (Pi.single j 1) :=
  rfl

/-- Entrywise evaluation of `vecGrad`. -/
@[simp]
theorem vecGrad_apply {m d : ℕ} (ψ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin d) :
    vecGrad ψ x i j = fderiv ℝ (fun y ↦ ψ y i) x (Pi.single j 1) :=
  rfl

/-- Local germ invariance of `vecGrad` at `x`. -/
theorem vecGrad_congr_eventuallyEq {m d : ℕ} {ψ φ : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (h : ψ =ᶠ[nhds x] φ) :
    vecGrad ψ x = vecGrad φ x := by
  ext i j
  have hi : (fun y ↦ ψ y i) =ᶠ[nhds x] fun y ↦ φ y i := h.mono fun _ hy ↦ congrFun hy i
  simp only [vecGrad_apply, hi.fderiv_eq]

/-- The spatial gradient of a constant vector field vanishes. -/
theorem vecGrad_const {m d : ℕ} (c : Fin m → ℝ) (x : Fin d → ℝ) :
    vecGrad (fun _ : Fin d → ℝ ↦ c) x = 0 := by
  ext i j
  simp

/-- The spatial gradient of the zero vector field vanishes. -/
theorem vecGrad_zero {m d : ℕ} (x : Fin d → ℝ) :
    vecGrad (0 : (Fin d → ℝ) → (Fin m → ℝ)) x = 0 :=
  vecGrad_const 0 x

/-- Negation linearity of `vecGrad`. -/
theorem vecGrad_neg {m d : ℕ} (ψ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    vecGrad (-ψ) x = -vecGrad ψ x := by
  ext i j
  simp only [vecGrad_apply, Pi.neg_apply, Matrix.neg_apply]
  change fderiv ℝ (-(fun y ↦ ψ y i)) x (Pi.single j 1) = _
  rw [fderiv_neg, neg_apply]

/-- Scalar homogeneity of `vecGrad`. -/
theorem vecGrad_smul {m d : ℕ} (c : ℝ) (ψ : (Fin d → ℝ) → (Fin m → ℝ)) (x : Fin d → ℝ) :
    vecGrad (c • ψ) x = c • vecGrad ψ x := by
  ext i j
  let g : (Fin d → ℝ) → ℝ := fun y ↦ ψ y i
  simp only [vecGrad_apply, Matrix.smul_apply]
  change fderiv ℝ (c • g) x (Pi.single j 1) = c • fderiv ℝ g x (Pi.single j 1)
  simp [fderiv_const_smul_field]

/-- Additivity of `vecGrad` for vector fields differentiable at `x`. -/
theorem vecGrad_add {m d : ℕ} {ψ φ : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    vecGrad (ψ + φ) x = vecGrad ψ x + vecGrad φ x := by
  ext i j
  have hψi : DifferentiableAt ℝ (fun y ↦ ψ y i) x := differentiableAt_pi.mp hψ i
  have hφi : DifferentiableAt ℝ (fun y ↦ φ y i) x := differentiableAt_pi.mp hφ i
  simp only [vecGrad_apply, Pi.add_apply, Matrix.add_apply]
  change fderiv ℝ ((fun y ↦ ψ y i) + fun y ↦ φ y i) x (Pi.single j 1) = _
  rw [fderiv_add hψi hφi, add_apply]

/-- Subtraction linearity of `vecGrad` for vector fields differentiable at `x`. -/
theorem vecGrad_sub {m d : ℕ} {ψ φ : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x) :
    vecGrad (ψ - φ) x = vecGrad ψ x - vecGrad φ x := by
  rw [sub_eq_add_neg, vecGrad_add hψ hφ.neg, vecGrad_neg, sub_eq_add_neg]

/-- Row-wise spatial divergence `(∇ · Φ(x))_i = ∑ j, ∂_{x_j} Φ_{i, j}(x)` of a matrix-valued flux
field `Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ`. -/
noncomputable def matrixDiv {m d : ℕ} (Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ Φ y i j) x (Pi.single j 1)

/-- Definitional unfolding of `matrixDiv`. -/
theorem matrixDiv_def {m d : ℕ} (Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    matrixDiv Φ x = fun i ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ Φ y i j) x (Pi.single j 1) :=
  rfl

/-- Componentwise evaluation of `matrixDiv`. -/
@[simp, grind =]
theorem matrixDiv_apply {m d : ℕ} (Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin m) :
    matrixDiv Φ x i = ∑ j : Fin d, fderiv ℝ (fun y ↦ Φ y i j) x (Pi.single j 1) :=
  rfl

/-- Local germ invariance of `matrixDiv` at `x`. -/
theorem matrixDiv_congr_eventuallyEq {m d : ℕ}
    {Φ Ψ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    (h : Φ =ᶠ[nhds x] Ψ) :
    matrixDiv Φ x = matrixDiv Ψ x := by
  ext i
  simp only [matrixDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : (fun y ↦ Φ y i j) =ᶠ[nhds x] fun y ↦ Ψ y i j :=
    h.mono fun _ hy ↦ congrFun (congrFun hy i) j
  rw [hij.fderiv_eq]

/-- The row-wise divergence of a constant matrix field vanishes. -/
theorem matrixDiv_const {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    matrixDiv (fun _ : Fin d → ℝ ↦ M) x = 0 := by
  ext i
  simp

/-- The row-wise divergence of the zero matrix field vanishes. -/
theorem matrixDiv_zero {m d : ℕ} (x : Fin d → ℝ) :
    matrixDiv (0 : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ) x = 0 :=
  matrixDiv_const 0 x

/-- Negation linearity of `matrixDiv`. -/
theorem matrixDiv_neg {m d : ℕ} (Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ) (x : Fin d → ℝ) :
    matrixDiv (-Φ) x = -matrixDiv Φ x := by
  ext i
  simp only [matrixDiv_apply, Pi.neg_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g : (Fin d → ℝ) → ℝ := fun y ↦ Φ y i j
  change fderiv ℝ (-g) x (Pi.single j 1) = -fderiv ℝ g x (Pi.single j 1)
  rw [fderiv_neg, neg_apply]

/-- Scalar homogeneity of `matrixDiv`. -/
theorem matrixDiv_smul {m d : ℕ} (c : ℝ) (Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    matrixDiv (c • Φ) x = c • matrixDiv Φ x := by
  ext i
  simp only [matrixDiv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g : (Fin d → ℝ) → ℝ := fun y ↦ Φ y i j
  change fderiv ℝ (c • g) x (Pi.single j 1) = c * fderiv ℝ g x (Pi.single j 1)
  simp [fderiv_const_smul_field]

/-- Entrywise differentiability extraction for a matrix-valued field under the elementwise norm. -/
private theorem differentiableAt_matrix_entry {m d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → Matrix (Fin m) (Fin d) ℝ} {x : E} (hΦ : DifferentiableAt ℝ Φ x)
    (i : Fin m) (j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ Φ y i j) x :=
  differentiableAt_pi.mp (differentiableAt_pi.mp hΦ i) j

/-- Additivity of `matrixDiv` for matrix fields differentiable at `x`. -/
theorem matrixDiv_add {m d : ℕ} {Φ Ψ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) :
    matrixDiv (Φ + Ψ) x = matrixDiv Φ x + matrixDiv Ψ x := by
  ext i
  simp only [matrixDiv_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let g₁ : (Fin d → ℝ) → ℝ := fun y ↦ Φ y i j
  let g₂ : (Fin d → ℝ) → ℝ := fun y ↦ Ψ y i j
  change fderiv ℝ (g₁ + g₂) x (Pi.single j 1) =
    fderiv ℝ g₁ x (Pi.single j 1) + fderiv ℝ g₂ x (Pi.single j 1)
  rw [fderiv_add (differentiableAt_matrix_entry hΦ i j) (differentiableAt_matrix_entry hΨ i j),
    add_apply]

/-- Subtraction linearity of `matrixDiv` for matrix fields differentiable at `x`. -/
theorem matrixDiv_sub {m d : ℕ} {Φ Ψ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ} {x : Fin d → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hΨ : DifferentiableAt ℝ Ψ x) :
    matrixDiv (Φ - Ψ) x = matrixDiv Φ x - matrixDiv Ψ x := by
  rw [sub_eq_add_neg, matrixDiv_add hΦ hΨ.neg, matrixDiv_neg, sub_eq_add_neg]

/-- **Product / Leibniz divergence rule for weak forms**: for vector test field `ψ` and matrix flux
field `Φ` differentiable at `x`,
`∇ · (ψᵀ Φ)(x) = Φ(x) : ∇ψ(x) + ψ(x) · (∇ · Φ(x))`. -/
theorem div_vecMul_matrix_eq_frobInner_add_dotProduct {m d : ℕ}
    {Φ : (Fin d → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {ψ : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hψ : DifferentiableAt ℝ ψ x) :
    ∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ i : Fin m, ψ y i * Φ y i j) x (Pi.single j 1) =
      frobInner (Φ x) (vecGrad ψ x) + dotProduct (ψ x) (matrixDiv Φ x) := by
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin m, ψ y i * Φ y i j) x (Pi.single j 1) =
        ∑ i : Fin m,
          (Φ x i j * vecGrad ψ x i j +
            ψ x i * fderiv ℝ (fun y ↦ Φ y i j) x (Pi.single j 1)) := by
    intro j
    have hsum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun y ↦ ψ y i * Φ y i j) x := fun i _ ↦
      (differentiableAt_pi.mp hψ i).mul (differentiableAt_matrix_entry hΦ i j)
    rw [fderiv_fun_sum hsum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g₁ : (Fin d → ℝ) → ℝ := fun y ↦ ψ y i
    let g₂ : (Fin d → ℝ) → ℝ := fun y ↦ Φ y i j
    have hg₁ : DifferentiableAt ℝ g₁ x := differentiableAt_pi.mp hψ i
    have hg₂ : DifferentiableAt ℝ g₂ x := differentiableAt_matrix_entry hΦ i j
    change fderiv ℝ (fun y ↦ g₁ y * g₂ y) x (Pi.single j 1) =
      g₂ x * vecGrad ψ x i j + g₁ x * fderiv ℝ g₂ x (Pi.single j 1)
    rw [fderiv_fun_mul hg₁ hg₂, add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul, vecGrad_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [dotProduct, matrixDiv_apply, Finset.mul_sum]

/-! ### Steady Conservation Laws & Steady Rankine–Hugoniot Jump Conditions -/

/-- Pointwise strong-form solution predicate for a steady system of `m` conservation laws
`∇ · F(U) = S(U)` on a physical domain `Ω ⊆ ℝ^d`. -/
def IsSteadyConservationSol {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ x ∈ Ω, matrixDiv (fun y ↦ F (U y)) x = S (U x)

/-- Definitional unfolding of `IsSteadyConservationSol`. -/
theorem isSteadyConservationSol_def {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsSteadyConservationSol F S Ω U = (∀ x ∈ Ω, matrixDiv (fun y ↦ F (U y)) x = S (U x)) :=
  rfl

/-- Pointwise characterization of `IsSteadyConservationSol`. -/
@[simp, grind =]
theorem isSteadyConservationSol_iff {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsSteadyConservationSol F S Ω U ↔ ∀ x ∈ Ω, matrixDiv (fun y ↦ F (U y)) x = S (U x) :=
  Iff.rfl

/-- Any constant state `U₀` with vanishing source `S U₀ = 0` solves the steady conservation law
`∇ · F(U) = S(U)` on every physical domain `Ω`. -/
theorem isSteadyConservationSol_const {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    {S : (Fin m → ℝ) → (Fin m → ℝ)} (Ω : Set (Fin d → ℝ)) {U₀ : Fin m → ℝ} (hS : S U₀ = 0) :
    IsSteadyConservationSol F S Ω (fun _ ↦ U₀) := by
  intro x _
  rw [matrixDiv_const, hS]

/-- Restriction of a steady conservation-law solution to a subdomain `Ω' ⊆ Ω`. -/
theorem IsSteadyConservationSol.mono {m d : ℕ} {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ}
    {S : (Fin m → ℝ) → (Fin m → ℝ)} {Ω Ω' : Set (Fin d → ℝ)} {U : (Fin d → ℝ) → (Fin m → ℝ)}
    (hsol : IsSteadyConservationSol F S Ω U) (hsub : Ω' ⊆ Ω) :
    IsSteadyConservationSol F S Ω' U :=
  fun x hx ↦ hsol x (hsub hx)

/-- Pointwise weak-form identity for a steady conservation-law solution:
`∇ · (ψᵀ F(U))(x) - F(U(x)) : ∇ψ(x) = ψ(x) · S(U(x))`. -/
theorem IsSteadyConservationSol.div_vecMul_sub_frobInner_eq {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Ω : Set (Fin d → ℝ)} {U ψ : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (hsol : IsSteadyConservationSol F S Ω U) (hx : x ∈ Ω)
    (hFU : DifferentiableAt ℝ (fun y ↦ F (U y)) x) (hψ : DifferentiableAt ℝ ψ x) :
    (∑ j : Fin d, fderiv ℝ (fun y ↦ ∑ i : Fin m, ψ y i * F (U y) i j) x (Pi.single j 1)) -
        frobInner (F (U x)) (vecGrad ψ x) =
      dotProduct (ψ x) (S (U x)) := by
  rw [div_vecMul_matrix_eq_frobInner_add_dotProduct hFU hψ, add_sub_cancel_left, hsol x hx]

/-- Steady Rankine–Hugoniot jump condition `(F(u⁺) - F(u⁻)) n = 0` across a stationary shock
hypersurface with normal vector `n : Fin d → ℝ`. -/
def IsSteadyRankineHugoniot {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (uPlus uMinus : Fin m → ℝ) (n : Fin d → ℝ) : Prop :=
  (F uPlus - F uMinus).mulVec n = 0

/-- Definitional unfolding of `IsSteadyRankineHugoniot`. -/
theorem isSteadyRankineHugoniot_def {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (uPlus uMinus : Fin m → ℝ) (n : Fin d → ℝ) :
    IsSteadyRankineHugoniot F uPlus uMinus n = ((F uPlus - F uMinus).mulVec n = 0) :=
  rfl

/-- Equality of normal fluxes `F(u⁺) n = F(u⁻) n` characterizes `IsSteadyRankineHugoniot`. -/
theorem isSteadyRankineHugoniot_iff_mulVec_eq {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ) (n : Fin d → ℝ) :
    IsSteadyRankineHugoniot F uPlus uMinus n ↔ (F uPlus).mulVec n = (F uMinus).mulVec n := by
  rw [isSteadyRankineHugoniot_def, Matrix.sub_mulVec, sub_eq_zero]

/-- A continuous state (`u⁺ = u⁻`) satisfies the steady Rankine–Hugoniot condition along any
normal `n`. -/
@[simp]
theorem isSteadyRankineHugoniot_refl {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (u : Fin m → ℝ) (n : Fin d → ℝ) :
    IsSteadyRankineHugoniot F u u n := by
  simp [IsSteadyRankineHugoniot]

/-- The steady Rankine–Hugoniot condition holds trivially for the zero normal vector. -/
@[simp]
theorem isSteadyRankineHugoniot_zero_normal {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (uPlus uMinus : Fin m → ℝ) :
    IsSteadyRankineHugoniot F uPlus uMinus 0 := by
  simp [IsSteadyRankineHugoniot]

/-- Orientation-reversal symmetry of the steady Rankine–Hugoniot jump condition under swapping
`(u⁺, u⁻)` and negating the normal `n`. -/
theorem IsSteadyRankineHugoniot.symm_neg_normal {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uPlus uMinus : Fin m → ℝ} {n : Fin d → ℝ}
    (h : IsSteadyRankineHugoniot F uPlus uMinus n) :
    IsSteadyRankineHugoniot F uMinus uPlus (-n) := by
  rw [isSteadyRankineHugoniot_iff_mulVec_eq] at h ⊢
  rw [Matrix.mulVec_neg, Matrix.mulVec_neg, h]

/-- Biconditional orientation-reversal symmetry of `IsSteadyRankineHugoniot`. -/
theorem isSteadyRankineHugoniot_swap_neg_iff {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ) (n : Fin d → ℝ) :
    IsSteadyRankineHugoniot F uMinus uPlus (-n) ↔ IsSteadyRankineHugoniot F uPlus uMinus n :=
  ⟨fun h ↦ neg_neg n ▸ h.symm_neg_normal, IsSteadyRankineHugoniot.symm_neg_normal⟩

/-- Normal-rescaling invariance of the steady Rankine–Hugoniot jump condition. -/
theorem IsSteadyRankineHugoniot.smul_normal {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uPlus uMinus : Fin m → ℝ} {n : Fin d → ℝ}
    (c : ℝ) (h : IsSteadyRankineHugoniot F uPlus uMinus n) :
    IsSteadyRankineHugoniot F uPlus uMinus (c • n) := by
  rw [IsSteadyRankineHugoniot, Matrix.mulVec_smul, h, smul_zero]

/-- Nonzero normal-rescaling equivalence for `IsSteadyRankineHugoniot`. -/
theorem isSteadyRankineHugoniot_smul_iff {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ) (n : Fin d → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    IsSteadyRankineHugoniot F uPlus uMinus (c • n) ↔
      IsSteadyRankineHugoniot F uPlus uMinus n := by
  rw [IsSteadyRankineHugoniot, IsSteadyRankineHugoniot, Matrix.mulVec_smul,
    smul_eq_zero_iff_right hc]

/-! ### Domain Diffeomorphisms `𝔾`, Deformation Gradient `G = ∇̄ Gmap` & Jacobian `g = det G` -/

/-- Reference-to-physical deformation gradient `G(X) = ∇̄ Gmap(X)` with entries
`G_{i, j}(X) = ∂_{X_j} Gmap_i(X)`. -/
noncomputable def defGrad {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun Y ↦ Gmap Y i) X (Pi.single j 1)

/-- Definitional unfolding of `defGrad`. -/
theorem defGrad_def {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) :
    defGrad Gmap X = Matrix.of fun i j ↦ fderiv ℝ (fun Y ↦ Gmap Y i) X (Pi.single j 1) :=
  rfl

/-- Entrywise evaluation of `defGrad`. -/
@[simp]
theorem defGrad_apply {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) (i j : Fin d) :
    defGrad Gmap X i j = fderiv ℝ (fun Y ↦ Gmap Y i) X (Pi.single j 1) :=
  rfl

/-- `defGrad` coincides with `vecGrad` specialized to equal domain and target dimensions. -/
theorem defGrad_eq_vecGrad {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) :
    defGrad Gmap X = vecGrad Gmap X :=
  rfl

/-- Local germ invariance of `defGrad` at `X`. -/
theorem defGrad_congr_eventuallyEq {d : ℕ} {Gmap Hmap : (Fin d → ℝ) → (Fin d → ℝ)}
    {X : Fin d → ℝ} (h : Gmap =ᶠ[nhds X] Hmap) :
    defGrad Gmap X = defGrad Hmap X :=
  vecGrad_congr_eventuallyEq h

/-- Continuous linear coordinate projection `(Fin d → ℝ) →L[ℝ] ℝ` onto index `i`. -/
private def piProj {d : ℕ} (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i

/-- Coordinate evaluation of the Fréchet derivative of a vector-valued map on `Fin d → ℝ`. -/
private theorem fderiv_pi_coord_apply {d m : ℕ} {f : (Fin d → ℝ) → (Fin m → ℝ)} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (v : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ f y i) x v = fderiv ℝ f x v i := by
  have h := ((piProj i).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) h

/-- Basis expansion of a continuous linear functional on `Fin d → ℝ`. -/
private theorem clm_apply_eq_sum_single {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (w : Fin d → ℝ) :
    L w = ∑ k : Fin d, w k * L (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Multivariate chain rule for a scalar function composed with a differentiable map on
`Fin d → ℝ`. -/
private theorem fderiv_comp_scalar_single {d : ℕ} {φ : (Fin d → ℝ) → ℝ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hφ : DifferentiableAt ℝ φ (Gmap X)) (hG : DifferentiableAt ℝ Gmap X) (l : Fin d) :
    fderiv ℝ (fun Y ↦ φ (Gmap Y)) X (Pi.single l 1) =
      ∑ r : Fin d, fderiv ℝ φ (Gmap X) (Pi.single r 1) * defGrad Gmap X r l := by
  change fderiv ℝ (φ ∘ Gmap) X (Pi.single l 1) = _
  rw [fderiv_comp X hφ hG, ContinuousLinearMap.comp_apply,
    clm_apply_eq_sum_single (fderiv ℝ φ (Gmap X))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← fderiv_pi_coord_apply hG r (Pi.single l 1), mul_comm]
  rfl

/-- The deformation gradient of the identity map is the `d × d` identity matrix. -/
@[simp]
theorem defGrad_id {d : ℕ} (X : Fin d → ℝ) :
    defGrad id X = 1 := by
  ext i j
  simp only [defGrad_apply, id_eq, Matrix.one_apply]
  have h : HasFDerivAt (piProj i) (piProj i) X := (piProj i).hasFDerivAt
  change fderiv ℝ (piProj i) X (Pi.single j 1) = if i = j then 1 else 0
  rw [h.fderiv]
  simp [piProj, Pi.single_apply]

/-- The deformation gradient of a constant map vanishes. -/
theorem defGrad_const {d : ℕ} (c : Fin d → ℝ) (X : Fin d → ℝ) :
    defGrad (fun _ : Fin d → ℝ ↦ c) X = 0 :=
  vecGrad_const c X

/-- **Chain rule for deformation gradients**:
`∇̄ (Hmap ∘ Gmap)(X) = ∇ Hmap(Gmap X) * ∇̄ Gmap(X)`. -/
theorem defGrad_comp {d : ℕ} {Hmap Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hH : DifferentiableAt ℝ Hmap (Gmap X)) (hG : DifferentiableAt ℝ Gmap X) :
    defGrad (Hmap ∘ Gmap) X = defGrad Hmap (Gmap X) * defGrad Gmap X := by
  ext i j
  simp only [defGrad_apply, Function.comp_apply, Matrix.mul_apply]
  exact fderiv_comp_scalar_single (differentiableAt_pi.mp hH i) hG j

/-- Jacobian determinant `g(X) = det(∇̄ Gmap(X))` of a domain mapping `Gmap`. -/
noncomputable def jacobianDet {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) : ℝ :=
  (defGrad Gmap X).det

/-- Definitional unfolding of `jacobianDet`. -/
theorem jacobianDet_def {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) :
    jacobianDet Gmap X = (defGrad Gmap X).det :=
  rfl

/-- Evaluation of `jacobianDet` as `(defGrad Gmap X).det`. -/
@[simp]
theorem jacobianDet_apply {d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (X : Fin d → ℝ) :
    jacobianDet Gmap X = (defGrad Gmap X).det :=
  rfl

/-- Local germ invariance of `jacobianDet` at `X`. -/
theorem jacobianDet_congr_eventuallyEq {d : ℕ} {Gmap Hmap : (Fin d → ℝ) → (Fin d → ℝ)}
    {X : Fin d → ℝ} (h : Gmap =ᶠ[nhds X] Hmap) :
    jacobianDet Gmap X = jacobianDet Hmap X := by
  rw [jacobianDet_apply, jacobianDet_apply, defGrad_congr_eventuallyEq h]

/-- The Jacobian determinant of the identity map is `1`. -/
theorem jacobianDet_id {d : ℕ} (X : Fin d → ℝ) :
    jacobianDet id X = 1 := by
  simp

/-- Multiplicativity of `jacobianDet` under composition of differentiable maps. -/
theorem jacobianDet_comp {d : ℕ} {Hmap Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hH : DifferentiableAt ℝ Hmap (Gmap X)) (hG : DifferentiableAt ℝ Gmap X) :
    jacobianDet (Hmap ∘ Gmap) X = jacobianDet Hmap (Gmap X) * jacobianDet Gmap X := by
  rw [jacobianDet_apply, defGrad_comp hH hG, Matrix.det_mul, jacobianDet_apply, jacobianDet_apply]

/-- Membership predicate for the collection `𝔾` of `C²` reference-to-physical domain
diffeomorphisms `Gmap : Ω₀ → Ω` with nonvanishing Jacobian determinant on `Ω₀`. -/
def IsDomainDiffeo {d : ℕ} (Ω₀ Ω : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  Set.BijOn Gmap Ω₀ Ω ∧ ContDiffOn ℝ 2 Gmap Ω₀ ∧ ∀ X ∈ Ω₀, jacobianDet Gmap X ≠ 0

/-- Definitional unfolding of `IsDomainDiffeo`. -/
theorem isDomainDiffeo_def {d : ℕ} (Ω₀ Ω : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsDomainDiffeo Ω₀ Ω Gmap =
      (Set.BijOn Gmap Ω₀ Ω ∧ ContDiffOn ℝ 2 Gmap Ω₀ ∧ ∀ X ∈ Ω₀, jacobianDet Gmap X ≠ 0) :=
  rfl

/-- Conjunction characterization of `IsDomainDiffeo`. -/
@[simp, grind =]
theorem isDomainDiffeo_iff {d : ℕ} (Ω₀ Ω : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsDomainDiffeo Ω₀ Ω Gmap ↔
      Set.BijOn Gmap Ω₀ Ω ∧ ContDiffOn ℝ 2 Gmap Ω₀ ∧ ∀ X ∈ Ω₀, jacobianDet Gmap X ≠ 0 :=
  Iff.rfl

/-- The identity map is a `C²` domain diffeomorphism on every reference domain `Ω₀ ⊆ ℝ^d`. -/
theorem isDomainDiffeo_id {d : ℕ} (Ω₀ : Set (Fin d → ℝ)) :
    IsDomainDiffeo Ω₀ Ω₀ id :=
  ⟨Set.bijOn_id Ω₀, contDiff_id.contDiffOn, fun X _ ↦ by simp⟩

/-- The deformation gradient of an affine equivalence `X ↦ p + L X` is the standard-basis matrix of
`L`. -/
theorem defGrad_affine_equiv {d : ℕ} (p : Fin d → ℝ) (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (X : Fin d → ℝ) :
    defGrad (fun Y ↦ p + L Y) X =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
        (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) := by
  ext i j
  have hA : HasFDerivAt (fun Y ↦ p + L Y) (L : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) X :=
    (L : (Fin d → ℝ) →L[ℝ] Fin d → ℝ).hasFDerivAt.const_add p
  have hi := ((piProj i).hasFDerivAt.comp X hA).fderiv
  simp only [defGrad_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  exact congrArg (fun M : (Fin d → ℝ) →L[ℝ] ℝ ↦ M (Pi.single j 1)) hi

/-- The Jacobian determinant of `X ↦ p + L X` equals `LinearMap.det L`. -/
theorem jacobianDet_affine_equiv {d : ℕ} (p : Fin d → ℝ) (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (X : Fin d → ℝ) :
    jacobianDet (fun Y ↦ p + L Y) X = LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) := by
  rw [jacobianDet_apply, defGrad_affine_equiv, LinearMap.det_toMatrix]

/-- Entrywise formula for the inverse deformation gradient of `X ↦ p + L X`. -/
theorem defGrad_affine_equiv_inv_apply {d : ℕ} (p : Fin d → ℝ)
    (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (X : Fin d → ℝ) (j k : Fin d) :
    (defGrad (fun Y ↦ p + L Y) X)⁻¹ j k = L.symm (Pi.single k 1) j := by
  let b := Pi.basisFun ℝ (Fin d)
  let M := LinearMap.toMatrix b b (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
  let Minv := LinearMap.toMatrix b b (L.symm : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ)
  have hmul : M * Minv = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : (L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ).comp (L.symm : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ) =
        LinearMap.id := by
      ext v
      simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hmul
  rw [defGrad_affine_equiv, hinv]
  simp [Minv, b]

/-- Every affine equivalence `X ↦ p + L X` restricts to a `C²` domain diffeomorphism from any
`Ω₀ ⊆ ℝ^d` onto its image `(fun X ↦ p + L X) '' Ω₀`. -/
theorem isDomainDiffeo_affine_image {d : ℕ} (p : Fin d → ℝ)
    (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (Ω₀ : Set (Fin d → ℝ)) :
    IsDomainDiffeo Ω₀ ((fun X ↦ p + L X) '' Ω₀) (fun X ↦ p + L X) := by
  have hinj : Set.InjOn (fun X ↦ p + L X) Ω₀ :=
    fun _ _ _ _ h ↦ L.injective (add_left_cancel h)
  refine ⟨hinj.bijOn_image, (contDiff_const.add L.contDiff).contDiffOn, fun X _ ↦ ?_⟩
  rw [jacobianDet_affine_equiv]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

/-- Nonlinear two-dimensional curvilinear quadratic shear map
`(X₀, X₁) ↦ (X₀ + c X₁², X₁)` with unit Jacobian determinant everywhere on `ℝ²`. -/
def quadraticShear2D (c : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![X 0 + c * X 1 ^ 2, X 1]

/-- Definitional unfolding of `quadraticShear2D`. -/
theorem quadraticShear2D_def (c : ℝ) (X : Fin 2 → ℝ) :
    quadraticShear2D c X = ![X 0 + c * X 1 ^ 2, X 1] :=
  rfl

/-- First coordinate of `quadraticShear2D`. -/
@[simp]
theorem quadraticShear2D_apply_zero (c : ℝ) (X : Fin 2 → ℝ) :
    quadraticShear2D c X 0 = X 0 + c * X 1 ^ 2 :=
  rfl

/-- Second coordinate of `quadraticShear2D`. -/
@[simp]
theorem quadraticShear2D_apply_one (c : ℝ) (X : Fin 2 → ℝ) :
    quadraticShear2D c X 1 = X 1 :=
  rfl

/-- Exact group-like inversion `quadraticShear2D (-c) ∘ quadraticShear2D c = id`. -/
@[simp]
theorem quadraticShear2D_comp_neg (c : ℝ) (X : Fin 2 → ℝ) :
    quadraticShear2D (-c) (quadraticShear2D c X) = X := by
  ext i
  fin_cases i <;> simp

/-- `quadraticShear2D c` is a global bijection on `Fin 2 → ℝ`. -/
theorem bijective_quadraticShear2D (c : ℝ) :
    Function.Bijective (quadraticShear2D c) :=
  ⟨fun X Y h ↦ by
      have h' := congrArg (quadraticShear2D (-c)) h
      simpa using h',
    fun y ↦ ⟨quadraticShear2D (-c) y, by simpa using quadraticShear2D_comp_neg (-c) y⟩⟩

/-- Smoothness (`C^∞`, hence `C²`) of `quadraticShear2D c` on `Fin 2 → ℝ`. -/
theorem contDiff_quadraticShear2D (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadraticShear2D c) := by
  have hp0 : ContDiff ℝ n (fun X : Fin 2 → ℝ ↦ X 0) := (piProj (d := 2) 0).contDiff
  have hp1 : ContDiff ℝ n (fun X : Fin 2 → ℝ ↦ X 1) := (piProj (d := 2) 1).contDiff
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hp0.add (contDiff_const.mul (hp1.pow 2))
  · exact hp1

/-- Explicit upper-triangular deformation gradient `[[1, 2 c X₁], [0, 1]]` of `quadraticShear2D`. -/
theorem defGrad_quadraticShear2D (c : ℝ) (X : Fin 2 → ℝ) :
    defGrad (quadraticShear2D c) X = !![1, 2 * c * X 1; 0, 1] := by
  have hp0 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y 0) (piProj (d := 2) 0) X :=
    (piProj (d := 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y 1) (piProj (d := 2) 1) X :=
    (piProj (d := 2) 1).hasFDerivAt
  have h0 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ quadraticShear2D c Y 0)
      (piProj (d := 2) 0 +
        c • ((X 1) • piProj (d := 2) 1 + (X 1) • piProj (d := 2) 1)) X := by
    have hsq : (fun Y : Fin 2 → ℝ ↦ quadraticShear2D c Y 0) =
        fun Y ↦ Y 0 + c * (Y 1 * Y 1) := by
      funext Y
      simp only [quadraticShear2D_apply_zero]
      ring
    rw [hsq]
    exact hp0.add ((hp1.mul hp1).const_mul c)
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Fin.zero_eta, defGrad_apply, h0.fderiv]
    simp [piProj]
  · simp only [defGrad_apply, h0.fderiv, piProj, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne Fin.zero_ne_one, smul_eq_mul]
    ring
  · simp [defGrad_apply, hp1.fderiv, piProj]
  · simp [defGrad_apply, hp1.fderiv, piProj]

/-- The nonlinear curvilinear map `quadraticShear2D c` has unit Jacobian determinant `1`
identically on `Fin 2 → ℝ`. -/
theorem jacobianDet_quadraticShear2D (c : ℝ) (X : Fin 2 → ℝ) :
    jacobianDet (quadraticShear2D c) X = 1 := by
  rw [jacobianDet_apply, defGrad_quadraticShear2D, Matrix.det_fin_two_of]
  ring

/-- Nonzero second spatial derivative `∂₁ ∂₁ (quadraticShear2D c)_0 = 2 c` confirming genuine
curvilinear nonlinearity for `c ≠ 0`. -/
theorem fderiv_defGrad_quadraticShear2D_ne_zero {c : ℝ} (hc : c ≠ 0) (X : Fin 2 → ℝ) :
    fderiv ℝ (fun Y ↦ defGrad (quadraticShear2D c) Y 0 1) X (Pi.single 1 1) ≠ 0 := by
  have hfn : (fun Y ↦ defGrad (quadraticShear2D c) Y 0 1) = fun Y : Fin 2 → ℝ ↦ 2 * c * Y 1 := by
    funext Y
    rw [defGrad_quadraticShear2D]
    simp
  have hp1 : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Y 1) (piProj (d := 2) 1) X :=
    (piProj (d := 2) 1).hasFDerivAt
  have hd : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ 2 * c * Y 1) ((2 * c) • piProj (d := 2) 1) X :=
    hp1.const_mul (2 * c)
  rw [hfn, hd.fderiv]
  simp only [piProj, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one]
  exact mul_ne_zero two_ne_zero hc

/-- `quadraticShear2D c` restricts to a genuine `C²` domain diffeomorphism on every reference
domain `Ω₀ ⊆ ℝ²`. -/
theorem isDomainDiffeo_quadraticShear2D_image (c : ℝ) (Ω₀ : Set (Fin 2 → ℝ)) :
    IsDomainDiffeo Ω₀ (quadraticShear2D c '' Ω₀) (quadraticShear2D c) :=
  ⟨(bijective_quadraticShear2D c).injective.injOn.bijOn_image,
    (contDiff_quadraticShear2D c).contDiffOn,
    fun X _ ↦ by rw [jacobianDet_quadraticShear2D]; exact one_ne_zero⟩

/-- `quadraticShear2D c` is a global `C²` domain diffeomorphism from `ℝ²` onto `ℝ²`. -/
theorem isDomainDiffeo_quadraticShear2D_univ (c : ℝ) :
    IsDomainDiffeo Set.univ Set.univ (quadraticShear2D c) :=
  ⟨Set.bijOn_univ.mpr (bijective_quadraticShear2D c),
    (contDiff_quadraticShear2D c).contDiffOn,
    fun X _ ↦ by rw [jacobianDet_quadraticShear2D]; exact one_ne_zero⟩

/-! ### Transformed State, Flux, Source & `TauCeti` Affine Cofactor Bridge -/

/-- Reference-domain pullback state `Ū(X) = U(Gmap(X))`. -/
def transformedSol {m d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) (X : Fin d → ℝ) : Fin m → ℝ :=
  U (Gmap X)

/-- Definitional unfolding of `transformedSol`. -/
theorem transformedSol_def {m d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) (X : Fin d → ℝ) :
    transformedSol Gmap U X = U (Gmap X) :=
  rfl

/-- Pointwise evaluation of `transformedSol`. -/
@[simp, grind =]
theorem transformedSol_apply {m d : ℕ} (Gmap : (Fin d → ℝ) → (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) (X : Fin d → ℝ) :
    transformedSol Gmap U X = U (Gmap X) :=
  rfl

/-- Pulling back along the identity domain map leaves `U` unchanged. -/
theorem transformedSol_id {m d : ℕ} (U : (Fin d → ℝ) → (Fin m → ℝ)) :
    transformedSol id U = U :=
  rfl

/-- Composition functoriality of `transformedSol`. -/
theorem transformedSol_comp {m d : ℕ} (Hmap Gmap : (Fin d → ℝ) → (Fin d → ℝ))
    (U : (Fin d → ℝ) → (Fin m → ℝ)) :
    transformedSol (Hmap ∘ Gmap) U = transformedSol Gmap (transformedSol Hmap U) :=
  rfl

/-- Contravariant Piola transformed flux `F̄(W̄; Θ) = (det Θ) F(W̄) Θ⁻ᵀ`. -/
noncomputable def transformedFlux {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (W : Fin m → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Θ.det • (F W * Θ⁻¹ᵀ)

/-- Definitional unfolding of `transformedFlux`. -/
theorem transformedFlux_def {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (W : Fin m → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) :
    transformedFlux F W Θ = Θ.det • (F W * Θ⁻¹ᵀ) :=
  rfl

/-- Entrywise expansion of `transformedFlux`. -/
@[simp]
theorem transformedFlux_apply {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (W : Fin m → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) (i : Fin m) (l : Fin d) :
    transformedFlux F W Θ i l = Θ.det * ∑ k : Fin d, F W i k * Θ⁻¹ᵀ k l := by
  simp [transformedFlux, Matrix.mul_apply]

/-- At the identity deformation gradient `Θ = 1`, the transformed flux coincides with the physical
flux `F(W)`. -/
@[simp]
theorem transformedFlux_one {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (W : Fin m → ℝ) :
    transformedFlux F W 1 = F W := by
  simp [transformedFlux]

/-- For any nonsingular deformation gradient `Θ` (`det Θ ≠ 0`), `(det Θ) • Θ⁻¹ = Θ.adjugate`. -/
private theorem det_smul_inv_eq_adjugate {d : ℕ} {Θ : Matrix (Fin d) (Fin d) ℝ} (hΘ : Θ.det ≠ 0) :
    Θ.det • Θ⁻¹ = Θ.adjugate := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hΘ, one_smul]

/-- Polynomial cofactor representation of `transformedFlux` for nonsingular `Θ`:
`F̄(W; Θ) = F(W) (adj Θ)ᵀ`. -/
theorem transformedFlux_eq_mul_adjugate_transpose {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (W : Fin m → ℝ)
    {Θ : Matrix (Fin d) (Fin d) ℝ} (hΘ : Θ.det ≠ 0) :
    transformedFlux F W Θ = F W * (Θ.adjugate)ᵀ := by
  rw [transformedFlux_def, ← det_smul_inv_eq_adjugate hΘ, Matrix.transpose_smul, Matrix.mul_smul]

/-- Frobenius inner product identity for `transformedFlux` against a reference gradient `B`:
`F̄(W; Θ) : B = (det Θ) (F(W) : (B Θ⁻¹))`. -/
theorem frobInner_transformedFlux_left {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (W : Fin m → ℝ)
    (Θ : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin m) (Fin d) ℝ) :
    frobInner (transformedFlux F W Θ) B = Θ.det * frobInner (F W) (B * Θ⁻¹) := by
  rw [transformedFlux_def, frobInner_smul_left, frobInner_mul_transpose_left]

/-- **Bridge to `TauCeti`'s `ContinuousLinearEquiv.affineFluxPullback`**: for an affine domain map
`X ↦ p + L X`, each column `j` of `transformedFlux F (U (p + L X)) (defGrad (fun Y ↦ p + L Y) X)`
coincides with `L.affineFluxPullback p (fun k x i ↦ F (U x) i k) j X`. -/
theorem transformedFlux_col_eq_affineFluxPullback {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (U : (Fin d → ℝ) → (Fin m → ℝ))
    (p : Fin d → ℝ) (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (j : Fin d) (X : Fin d → ℝ) :
    (fun i : Fin m ↦ transformedFlux F (U (p + L X)) (defGrad (fun Y ↦ p + L Y) X) i j) =
      L.affineFluxPullback p (fun k x i ↦ F (U x) i k) j X := by
  ext i
  rw [transformedFlux_apply, ContinuousLinearEquiv.affineFluxPullback_apply,
    ← jacobianDet_apply, jacobianDet_affine_equiv]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.transpose_apply,
    defGrad_affine_equiv_inv_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Entrywise form of `transformedFlux_col_eq_affineFluxPullback`. -/
theorem transformedFlux_apply_eq_affineFluxPullback {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (U : (Fin d → ℝ) → (Fin m → ℝ))
    (p : Fin d → ℝ) (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (i : Fin m) (j : Fin d)
    (X : Fin d → ℝ) :
    transformedFlux F (U (p + L X)) (defGrad (fun Y ↦ p + L Y) X) i j =
      L.affineFluxPullback p (fun k x r ↦ F (U x) r k) j X i :=
  congrFun (transformedFlux_col_eq_affineFluxPullback F U p L j X) i

/-- Jacobian-scaled reference source term `S̄(W̄; q) = q • S(W̄)`. -/
def transformedSource {m : ℕ} (S : (Fin m → ℝ) → (Fin m → ℝ)) (W : Fin m → ℝ) (q : ℝ) :
    Fin m → ℝ :=
  q • S W

/-- Definitional unfolding of `transformedSource`. -/
theorem transformedSource_def {m : ℕ} (S : (Fin m → ℝ) → (Fin m → ℝ)) (W : Fin m → ℝ) (q : ℝ) :
    transformedSource S W q = q • S W :=
  rfl

/-- Evaluation of `transformedSource`. -/
@[simp, grind =]
theorem transformedSource_apply {m : ℕ} (S : (Fin m → ℝ) → (Fin m → ℝ)) (W : Fin m → ℝ) (q : ℝ) :
    transformedSource S W q = q • S W :=
  rfl

/-- At unit Jacobian `q = 1`, `transformedSource` equals the physical source `S(W)`. -/
theorem transformedSource_one {m : ℕ} (S : (Fin m → ℝ) → (Fin m → ℝ)) (W : Fin m → ℝ) :
    transformedSource S W 1 = S W :=
  one_smul ℝ (S W)

/-- At zero Jacobian `q = 0`, `transformedSource` vanishes. -/
theorem transformedSource_zero_right {m : ℕ} (S : (Fin m → ℝ) → (Fin m → ℝ)) (W : Fin m → ℝ) :
    transformedSource S W 0 = 0 :=
  zero_smul ℝ (S W)

/-! ### Multidimensional `C²` Nonlinear Piola Identity & Reference Pullback Equivalence -/

/-- Each coordinate component of a map `C²` at `X` is `C²` at `X`. -/
private theorem contDiffAt_coord_of_contDiffAt {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (i : Fin d) :
    ContDiffAt ℝ 2 (fun Y ↦ Gmap Y i) X :=
  (piProj i).contDiff.contDiffAt.comp X hG

/-- Each entry of `defGrad Gmap` is differentiable at `X` when `Gmap` is `C²` at `X`. -/
private theorem differentiableAt_defGrad_entry {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (i j : Fin d) :
    DifferentiableAt ℝ (fun Y ↦ defGrad Gmap Y i j) X := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun Y ↦ Gmap Y i)) X :=
    ((contDiffAt_coord_of_contDiffAt hG i).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  exact hfd.clm_apply (differentiableAt_const (Pi.single j 1))

/-- Schwarz symmetry of mixed second partial derivatives for `defGrad` of a `C²` map at `X`. -/
private theorem fderiv_defGrad_comm {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (i j k : Fin d) :
    fderiv ℝ (fun Y ↦ defGrad Gmap Y i k) X (Pi.single j 1) =
      fderiv ℝ (fun Y ↦ defGrad Gmap Y i j) X (Pi.single k 1) := by
  let g : (Fin d → ℝ) → ℝ := fun Y ↦ Gmap Y i
  have hg : ContDiffAt ℝ 2 g X := contDiffAt_coord_of_contDiffAt hG i
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) X :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := hg.isSymmSndFDerivAt (by norm_num)
  have heval : ∀ a b : Fin d,
      fderiv ℝ (fun Y ↦ defGrad Gmap Y i b) X (Pi.single a 1) =
        fderiv ℝ (fderiv ℝ g) X (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    change fderiv ℝ (fun Y ↦ fderiv ℝ g Y (Pi.single b 1)) X (Pi.single a 1) = _
    rw [fderiv_clm_apply hfd (differentiableAt_const (Pi.single b 1))]
    simp
  rw [heval j k, heval k j]
  exact hsymm.eq (Pi.single j 1) (Pi.single k 1)

/-- Differentiability at `x` of a finite product of scalar functions. -/
private theorem differentiableAt_finset_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Differentiability of `jacobianDet Gmap` at `X` for `Gmap` `C²` at `X`. -/
private theorem differentiableAt_jacobianDet {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) :
    DifferentiableAt ℝ (jacobianDet Gmap) X := by
  have hfn : jacobianDet Gmap = fun Y ↦
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, defGrad Gmap Y (σ i) i := by
    funext Y
    simp only [jacobianDet_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  refine DifferentiableAt.const_mul ?_ _
  exact differentiableAt_finset_prod Finset.univ
    fun i _ ↦ differentiableAt_defGrad_entry hG (σ i) i

/-- **General multidimensional `C²` nonlinear Piola identity (adjugate form)**: for any `C²`
mapping `Gmap : (Fin d → ℝ) → (Fin d → ℝ)` at `X`, every column of `(defGrad Gmap Y).adjugate` has
zero reference divergence at `X`, without assuming invertibility of `defGrad Gmap X`. -/
theorem sum_fderiv_adjugate_defGrad_eq_zero {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (k : Fin d) :
    ∑ l : Fin d, fderiv ℝ (fun Y ↦ (defGrad Gmap Y).adjugate l k) X (Pi.single l 1) = 0 := by
  have hA : ∀ m n : Fin d, DifferentiableAt ℝ (fun Y ↦ (defGrad Gmap Y)ᵀ m n) X :=
    fun m n ↦ differentiableAt_defGrad_entry hG n m
  have hcomm : ∀ j m n : Fin d,
      fderiv ℝ (fun Y ↦ (defGrad Gmap Y)ᵀ m n) X (Pi.single j 1) =
        fderiv ℝ (fun Y ↦ (defGrad Gmap Y)ᵀ j n) X (Pi.single m 1) :=
    fun j m n ↦ fderiv_defGrad_comm hG n j m
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (fun Y ↦ (defGrad Gmap Y)ᵀ) (fun l ↦ Pi.single l (1 : ℝ)) X hA hcomm k
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hpiola
  have hfn : (fun Y ↦ (defGrad Gmap Y).adjugate l k) =
      fun Y ↦ (defGrad Gmap Y)ᵀ.adjugate k l := by
    funext Y
    exact congrFun (congrFun (Matrix.adjugate_transpose (defGrad Gmap Y)) k) l
  rw [hfn]

/-- Local germ agreement of `g(Y) (G(Y)⁻ᵀ)_{k, l}` with `(adj G(Y))_{l, k}` near a point `X` where
`Gmap` is `C²` and `jacobianDet Gmap X ≠ 0`. -/
private theorem cofactor_defGrad_eventuallyEq_adjugate {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0) (k l : Fin d) :
    (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) =ᶠ[nhds X]
      fun Y ↦ (defGrad Gmap Y).adjugate l k := by
  have hev : ∀ᶠ Y in nhds X, jacobianDet Gmap Y ≠ 0 :=
    (differentiableAt_jacobianDet hG).continuousAt.eventually_ne hdet
  filter_upwards [hev] with Y hY
  have hadj := congrFun (congrFun (det_smul_inv_eq_adjugate hY) l) k
  simpa [jacobianDet_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply] using hadj

/-- Differentiability of each cofactor entry `Y ↦ g(Y) (G(Y)⁻ᵀ)_{k, l}` at `X`. -/
private theorem differentiableAt_cofactor_defGrad {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0) (k l : Fin d) :
    DifferentiableAt ℝ (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) X := by
  have hadj : DifferentiableAt ℝ (fun Y ↦ (defGrad Gmap Y).adjugate l k) X :=
    Matrix.differentiableAt_adjugate_apply (defGrad Gmap) X (differentiableAt_defGrad_entry hG) l k
  exact (cofactor_defGrad_eventuallyEq_adjugate hG hdet k l).differentiableAt_iff.mpr hadj

/-- **General multidimensional `C²` nonlinear Piola identity (cofactor inverse-transpose form)**:
when `Gmap` is `C²` at `X` and `jacobianDet Gmap X ≠ 0`,
`∑ l, ∂_{X_l} (g(Y) (G(Y)⁻ᵀ)_{k, l})(X) = 0` for every `k : Fin d`. -/
theorem sum_fderiv_cofactor_defGrad_eq_zero {d : ℕ}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0) (k : Fin d) :
    ∑ l : Fin d, fderiv ℝ (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) X
      (Pi.single l 1) = 0 := by
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (sum_fderiv_adjugate_defGrad_eq_zero hG k)
  rw [(cofactor_defGrad_eventuallyEq_adjugate hG hdet k l).fderiv_eq]

/-- **Curved-mesh free-stream preservation**: for any constant physical state `W₀ : Fin m → ℝ` and
any `C²` mapping `Gmap` with `jacobianDet Gmap X ≠ 0`, the reference divergence of the transformed
flux `F̄(W₀; ∇̄ Gmap)` vanishes identically at `X`. -/
theorem matrixDiv_transformedFlux_const_eq_zero {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (W₀ : Fin m → ℝ)
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0) :
    matrixDiv (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y)) X = 0 := by
  ext i
  simp only [matrixDiv_apply, Pi.zero_apply]
  have hterm : ∀ l : Fin d,
      fderiv ℝ (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y) i l) X (Pi.single l 1) =
        ∑ k : Fin d, F W₀ i k *
          fderiv ℝ (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) X (Pi.single l 1) := by
    intro l
    have hfn : (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y) i l) =
        fun Y ↦ ∑ k : Fin d, F W₀ i k * (jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) := by
      funext Y
      rw [transformedFlux_apply, ← jacobianDet_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, fderiv_fun_sum fun k _ ↦
      (differentiableAt_cofactor_defGrad hG hdet k l).const_mul (F W₀ i k),
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (differentiableAt_cofactor_defGrad hG hdet k l),
      _root_.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.mul_sum, sum_fderiv_cofactor_defGrad_eq_zero hG hdet k, mul_zero]

/-- **Pointwise Piola–chain-rule pullback identity**: for `Gmap` `C²` at `X` with
`jacobianDet Gmap X ≠ 0` and composite physical flux `x ↦ F(U x)` differentiable at `Gmap X`,
`∇̄ · F̄(U ∘ Gmap; ∇̄ Gmap)(X) = g(X) • (∇ · F(U))(Gmap X)`. -/
theorem matrixDiv_transformedFlux_comp_eq {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {U : (Fin d → ℝ) → (Fin m → ℝ)}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0)
    (hFU : DifferentiableAt ℝ (fun x ↦ F (U x)) (Gmap X)) :
    matrixDiv (fun Y ↦ transformedFlux F (transformedSol Gmap U Y) (defGrad Gmap Y)) X =
      jacobianDet Gmap X • matrixDiv (fun x ↦ F (U x)) (Gmap X) := by
  have hG_diff : DifferentiableAt ℝ Gmap X := hG.differentiableAt (by norm_num)
  have hmul_inv : defGrad Gmap X * (defGrad Gmap X)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (defGrad Gmap X) (isUnit_iff_ne_zero.mpr hdet)
  ext i
  simp only [matrixDiv_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ l : Fin d,
      fderiv ℝ (fun Y ↦ transformedFlux F (transformedSol Gmap U Y) (defGrad Gmap Y) i l) X
          (Pi.single l 1) =
        ∑ k : Fin d,
          (fderiv ℝ (fun Y ↦ F (U (Gmap Y)) i k) X (Pi.single l 1) *
              (jacobianDet Gmap X * ((defGrad Gmap X)⁻¹ᵀ k l)) +
            F (U (Gmap X)) i k *
              fderiv ℝ (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) X
                (Pi.single l 1)) := by
    intro l
    have hfn : (fun Y ↦ transformedFlux F (transformedSol Gmap U Y) (defGrad Gmap Y) i l) =
        fun Y ↦ ∑ k : Fin d,
          F (U (Gmap Y)) i k * (jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) := by
      funext Y
      rw [transformedFlux_apply, transformedSol_apply, ← jacobianDet_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hFG : ∀ k : Fin d, DifferentiableAt ℝ (fun Y ↦ F (U (Gmap Y)) i k) X :=
      fun k ↦ (differentiableAt_matrix_entry hFU i k).comp X hG_diff
    have hd_prod : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ
          (fun Y ↦ F (U (Gmap Y)) i k * (jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l))) X :=
      fun k _ ↦ (hFG k).mul (differentiableAt_cofactor_defGrad hG hdet k l)
    rw [hfn, fderiv_fun_sum hd_prod, _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let g₁ : (Fin d → ℝ) → ℝ := fun Y ↦ F (U (Gmap Y)) i k
    let g₂ : (Fin d → ℝ) → ℝ := fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)
    have hg₁ : DifferentiableAt ℝ g₁ X := hFG k
    have hg₂ : DifferentiableAt ℝ g₂ X := differentiableAt_cofactor_defGrad hG hdet k l
    change fderiv ℝ (fun Y ↦ g₁ Y * g₂ Y) X (Pi.single l 1) =
      fderiv ℝ g₁ X (Pi.single l 1) * g₂ X + g₁ X * fderiv ℝ g₂ X (Pi.single l 1)
    rw [fderiv_fun_mul hg₁ hg₂, add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpiola_part :
      (∑ l : Fin d, ∑ k : Fin d, F (U (Gmap X)) i k *
        fderiv ℝ (fun Y ↦ jacobianDet Gmap Y * ((defGrad Gmap Y)⁻¹ᵀ k l)) X
          (Pi.single l 1)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, sum_fderiv_cofactor_defGrad_eq_zero hG hdet k, mul_zero]
  rw [hpiola_part, add_zero, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hchain : ∀ l : Fin d,
      fderiv ℝ (fun Y ↦ F (U (Gmap Y)) i k) X (Pi.single l 1) =
        ∑ r : Fin d,
          fderiv ℝ (fun x ↦ F (U x) i k) (Gmap X) (Pi.single r 1) * defGrad Gmap X r l :=
    fun l ↦ fderiv_comp_scalar_single (differentiableAt_matrix_entry hFU i k) hG_diff l
  simp_rw [hchain, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hkronecker : ∀ r : Fin d,
      (∑ l : Fin d,
        fderiv ℝ (fun x ↦ F (U x) i k) (Gmap X) (Pi.single r 1) * defGrad Gmap X r l *
          (jacobianDet Gmap X * ((defGrad Gmap X)⁻¹ᵀ k l))) =
        if r = k then jacobianDet Gmap X * fderiv ℝ (fun x ↦ F (U x) i k) (Gmap X) (Pi.single r 1)
        else 0 := by
    intro r
    have hfactor :
        (∑ l : Fin d,
          fderiv ℝ (fun x ↦ F (U x) i k) (Gmap X) (Pi.single r 1) * defGrad Gmap X r l *
            (jacobianDet Gmap X * ((defGrad Gmap X)⁻¹ᵀ k l))) =
          jacobianDet Gmap X * fderiv ℝ (fun x ↦ F (U x) i k) (Gmap X) (Pi.single r 1) *
            (defGrad Gmap X * (defGrad Gmap X)⁻¹) r k := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.transpose_apply]
      ring
    rw [hfactor, hmul_inv, Matrix.one_apply]
    split_ifs <;> ring
  simp_rw [hkronecker]
  simp

/-- Separate-differentiability corollary of `matrixDiv_transformedFlux_comp_eq` when `U` is
differentiable at `Gmap X` and `F` is differentiable at `U (Gmap X)`. -/
theorem matrixDiv_transformedFlux_comp_eq_of_differentiableAt {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {U : (Fin d → ℝ) → (Fin m → ℝ)}
    {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0)
    (hU : DifferentiableAt ℝ U (Gmap X)) (hF : DifferentiableAt ℝ F (U (Gmap X))) :
    matrixDiv (fun Y ↦ transformedFlux F (transformedSol Gmap U Y) (defGrad Gmap Y)) X =
      jacobianDet Gmap X • matrixDiv (fun x ↦ F (U x)) (Gmap X) :=
  matrixDiv_transformedFlux_comp_eq hG hdet (hF.comp (Gmap X) hU)

/-- Pointwise strong-form solution predicate for the transformed conservation law
`∇̄ · F̄(Ū; ∇̄ Gmap) = S̄(Ū; det(∇̄ Gmap))` on the fixed reference domain `Ω₀`. -/
def IsTransformedConservationSol {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω₀ : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (Ubar : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ X ∈ Ω₀,
    matrixDiv (fun Y ↦ transformedFlux F (Ubar Y) (defGrad Gmap Y)) X =
      transformedSource S (Ubar X) (jacobianDet Gmap X)

/-- Definitional unfolding of `IsTransformedConservationSol`. -/
theorem isTransformedConservationSol_def {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω₀ : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (Ubar : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsTransformedConservationSol F S Ω₀ Gmap Ubar =
      (∀ X ∈ Ω₀,
        matrixDiv (fun Y ↦ transformedFlux F (Ubar Y) (defGrad Gmap Y)) X =
          transformedSource S (Ubar X) (jacobianDet Gmap X)) :=
  rfl

/-- Pointwise characterization of `IsTransformedConservationSol`. -/
@[simp, grind =]
theorem isTransformedConservationSol_iff {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
    (S : (Fin m → ℝ) → (Fin m → ℝ)) (Ω₀ : Set (Fin d → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (Ubar : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsTransformedConservationSol F S Ω₀ Gmap Ubar ↔
      ∀ X ∈ Ω₀,
        matrixDiv (fun Y ↦ transformedFlux F (Ubar Y) (defGrad Gmap Y)) X =
          transformedSource S (Ubar X) (jacobianDet Gmap X) :=
  Iff.rfl

/-- Any constant state `W₀` with vanishing source `S W₀ = 0` solves the transformed conservation
law on any open reference domain `Ω₀` under a `C²` domain diffeomorphism `Gmap`. -/
theorem isTransformedConservationSol_const {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Ω₀ Ω : Set (Fin d → ℝ)} {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {W₀ : Fin m → ℝ}
    (hΩ₀ : IsOpen Ω₀) (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap) (hS : S W₀ = 0) :
    IsTransformedConservationSol F S Ω₀ Gmap (fun _ ↦ W₀) := by
  intro X hX
  have hG : ContDiffAt ℝ 2 Gmap X := hDiffeo.2.1.contDiffAt (hΩ₀.mem_nhds hX)
  rw [matrixDiv_transformedFlux_const_eq_zero F W₀ hG (hDiffeo.2.2 X hX),
    transformedSource_apply, hS, smul_zero]

/-- **Exact conservation-law pullback equivalence**: for open reference and physical domains
`Ω₀, Ω ⊆ ℝ^d`, any `C²` domain diffeomorphism `Gmap : Ω₀ → Ω` (`IsDomainDiffeo Ω₀ Ω Gmap`), and
`x ↦ F(U x)` differentiable on `Ω`, `Ū = U ∘ Gmap` satisfies the transformed reference conservation
law on `Ω₀` if and only if `U` satisfies the physical conservation law on `Ω`. -/
theorem isTransformedConservationSol_iff_isSteadyConservationSol {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Ω₀ Ω : Set (Fin d → ℝ)} {Gmap : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : (Fin d → ℝ) → (Fin m → ℝ)}
    (hΩ₀ : IsOpen Ω₀) (hΩ : IsOpen Ω) (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap)
    (hFU : DifferentiableOn ℝ (fun x ↦ F (U x)) Ω) :
    IsTransformedConservationSol F S Ω₀ Gmap (transformedSol Gmap U) ↔
      IsSteadyConservationSol F S Ω U := by
  constructor
  · intro hRef x hx
    obtain ⟨X, hX, rfl⟩ := hDiffeo.1.surjOn hx
    have hG : ContDiffAt ℝ 2 Gmap X := hDiffeo.2.1.contDiffAt (hΩ₀.mem_nhds hX)
    have hdet : jacobianDet Gmap X ≠ 0 := hDiffeo.2.2 X hX
    have hFU_at : DifferentiableAt ℝ (fun y ↦ F (U y)) (Gmap X) :=
      hFU.differentiableAt (hΩ.mem_nhds (hDiffeo.1.mapsTo hX))
    have hX_eq := hRef X hX
    rw [matrixDiv_transformedFlux_comp_eq hG hdet hFU_at, transformedSource_apply,
      transformedSol_apply] at hX_eq
    exact (smul_right_inj hdet).mp hX_eq
  · intro hPhys X hX
    have hG : ContDiffAt ℝ 2 Gmap X := hDiffeo.2.1.contDiffAt (hΩ₀.mem_nhds hX)
    have hdet : jacobianDet Gmap X ≠ 0 := hDiffeo.2.2 X hX
    have hGX : Gmap X ∈ Ω := hDiffeo.1.mapsTo hX
    have hFU_at : DifferentiableAt ℝ (fun y ↦ F (U y)) (Gmap X) :=
      hFU.differentiableAt (hΩ.mem_nhds hGX)
    rw [matrixDiv_transformedFlux_comp_eq hG hdet hFU_at, hPhys (Gmap X) hGX,
      transformedSource_apply, transformedSol_apply]

/-- Pointwise reference weak-form identity for a transformed conservation-law solution `Ū`:
`∇̄ · (ψ̄ᵀ F̄(Ū; G))(X) - F̄(Ū(X); G(X)) : ∇̄ψ̄(X) = ψ̄(X) · S̄(Ū(X); g(X))`. -/
theorem IsTransformedConservationSol.div_vecMul_sub_frobInner_eq {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Ω₀ : Set (Fin d → ℝ)} {Gmap : (Fin d → ℝ) → (Fin d → ℝ)}
    {Ubar ψbar : (Fin d → ℝ) → (Fin m → ℝ)} {X : Fin d → ℝ}
    (hsol : IsTransformedConservationSol F S Ω₀ Gmap Ubar) (hX : X ∈ Ω₀)
    (hFbar : DifferentiableAt ℝ (fun Y ↦ transformedFlux F (Ubar Y) (defGrad Gmap Y)) X)
    (hψbar : DifferentiableAt ℝ ψbar X) :
    (∑ l : Fin d, fderiv ℝ
        (fun Y ↦ ∑ i : Fin m, ψbar Y i * transformedFlux F (Ubar Y) (defGrad Gmap Y) i l) X
        (Pi.single l 1)) -
      frobInner (transformedFlux F (Ubar X) (defGrad Gmap X)) (vecGrad ψbar X) =
    dotProduct (ψbar X) (transformedSource S (Ubar X) (jacobianDet Gmap X)) := by
  rw [div_vecMul_matrix_eq_frobInner_add_dotProduct hFbar hψbar, add_sub_cancel_left, hsol X hX]

/-- **Nanson normal-flux jump relation**: contracting the transformed flux jump across a reference
interface normal `N` scales the physical normal-flux jump along `Θ⁻ᵀ N` by `det Θ`. -/
theorem transformedFlux_sub_mulVec {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ)
    (Θ : Matrix (Fin d) (Fin d) ℝ) (N : Fin d → ℝ) :
    (transformedFlux F uPlus Θ - transformedFlux F uMinus Θ).mulVec N =
      Θ.det • (F uPlus - F uMinus).mulVec (Θ⁻¹ᵀ.mulVec N) := by
  rw [transformedFlux_def, transformedFlux_def, ← smul_sub, ← Matrix.sub_mul,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- **Reference Rankine–Hugoniot Nanson jump equivalence**: for nonsingular deformation gradient
`Θ` (`det Θ ≠ 0`) and reference normal `N`, the transformed normal-flux jump vanishes if and only
if `(uPlus, uMinus)` satisfies the physical steady Rankine–Hugoniot jump condition along the
covariant normal `Θ⁻ᵀ N`. -/
theorem isSteadyRankineHugoniot_transformedFlux_iff {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ)
    {Θ : Matrix (Fin d) (Fin d) ℝ} (hΘ : Θ.det ≠ 0) (N : Fin d → ℝ) :
    (transformedFlux F uPlus Θ - transformedFlux F uMinus Θ).mulVec N = 0 ↔
      IsSteadyRankineHugoniot F uPlus uMinus (Θ⁻¹ᵀ.mulVec N) := by
  rw [transformedFlux_sub_mulVec, smul_eq_zero_iff_right hΘ, ← isSteadyRankineHugoniot_def]

/-- Predicate form of `isSteadyRankineHugoniot_transformedFlux_iff`. -/
theorem isSteadyRankineHugoniot_transformedFlux_pred_iff {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (uPlus uMinus : Fin m → ℝ)
    {Θ : Matrix (Fin d) (Fin d) ℝ} (hΘ : Θ.det ≠ 0) (N : Fin d → ℝ) :
    IsSteadyRankineHugoniot (fun W ↦ transformedFlux F W Θ) uPlus uMinus N ↔
      IsSteadyRankineHugoniot F uPlus uMinus (Θ⁻¹ᵀ.mulVec N) :=
  isSteadyRankineHugoniot_transformedFlux_iff F uPlus uMinus hΘ N

/-- Non-vacuous curvilinear benchmark instantiation: on `ℝ²` under the genuinely nonlinear
quadratic shear diffeomorphism `quadraticShear2D c`, the transformed conservation law is
unconditionally equivalent to the physical steady conservation law for every differentiable
composite flux `x ↦ F(U x)`. -/
theorem isTransformedConservationSol_quadraticShear2D_iff {m : ℕ} (c : ℝ)
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin 2) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : (Fin 2 → ℝ) → (Fin m → ℝ)}
    (hFU : Differentiable ℝ (fun x ↦ F (U x))) :
    IsTransformedConservationSol F S Set.univ (quadraticShear2D c)
        (transformedSol (quadraticShear2D c) U) ↔
      IsSteadyConservationSol F S Set.univ U :=
  isTransformedConservationSol_iff_isSteadyConservationSol isOpen_univ isOpen_univ
    (isDomainDiffeo_quadraticShear2D_univ c) hFU.differentiableOn

end Papers.arxiv_2304_11427
