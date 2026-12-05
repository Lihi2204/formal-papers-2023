module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Hongliang Mu, Patrick
   Buchfink, Rudy Geelen, Silke Glas, Boris Kramer, "Symplectic model reduction of Hamiltonian
   systems using data-driven quadratic manifolds", arXiv:2305.15490 (arXiv:2305.15490v2),
   https://arxiv.org/abs/2305.15490. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15490.Defs
public import Papers.arxiv_2305_15490.ManifoldCotangentLift
public import Papers.arxiv_2305_15490.QuadraticManifold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Blockwise-Quadratic State Approximation and the Galerkin-BQ-ROM

This module formalizes the blockwise-quadratic (BQ) state approximation, decoupled regularized
quadratic manifold learning, exact symplecticity obstruction theory, and the Galerkin-BQ
reduced-order model from Section 3.4 and Algorithm 3 of Sharma, Mu, Buchfink, Geelen, Glas, and
Kramer (`arXiv:2305.15490`, `arXiv:2305.15490v2`), verified under standard Lean axioms:

1. **Blockwise-quadratic (BQ) state approximation**: the decoupled affine-quadratic phase-space
   mapping `bqMap` (`\label{eq:gammqp}`), `C^∞` smoothness, specialization to the linear
   symplectic lift `lslMap` when the quadratic basis matrices vanish, explicit block-diagonal
   Jacobian matrix `jacobianMatrix_bqMap`, constant cotangent-lift left inverse, and global
   injectivity under column orthonormality and subspace orthogonality.
2. **Decoupled regularized representation learning**: closed-form ridge solutions for the position
   and momentum quadratic basis matrices (`\label{eq:optim_problem}` and Algorithm 3), simultaneous
   subspace orthogonality `Φᵀ V̄_q* = 0` and `Φᵀ V̄_p* = 0`, global optimality and uniqueness for
   `γ_q, γ_p > 0`, and global injectivity of the learned BQ embedding.
3. **Exact non-symplecticity characterization of `bqMap`**: explicit block congruence of the
   canonical Poisson matrix `canonicalJ n` by `jacobianMatrix (bqMap ...)`, necessary and
   sufficient characterization of `IsSymplecticMap (bqMap ...)` in terms of both the Kronecker
   derivative product `(kronDerivMatrix q̃)ᵀ (V̄_qᵀ V̄_p) kronDerivMatrix p̃ = 0` and matrix
   orthogonality `V̄_qᵀ V̄_p = 0`, sufficiency for orthogonal quadratic subspaces, and an explicit
   non-symplectic witness across every nontrivial reduced dimension `1 ≤ r < n`.
4. **Galerkin-BQ-ROM and approximate Hamiltonian structure**: the nonlinear Galerkin-BQ-ROM vector
   field `galerkinBQRomVec` (`\label{pod_based_nonlinear_Ham}`), equivalence with Galerkin residual
   orthogonality `Vᵀ r(t) = 0`, offline-precomputed reduced operators
   (`\label{eq:pod_rom_operators}` and Algorithm 3), exact block-coupled linear-quadratic form
   (`\label{eq:pod_Ham_rom}`) for separable quadratic Hamiltonians, exact Liouville phase-space
   volume preservation (identically
   zero Jacobian trace), reduction to the canonical Hamiltonian LSL-ROM when `V̄_q = V̄_p = 0`, an
   exact quadratic-residual formula for the directional derivative of `H ∘ bqMap`, and a concrete
   coupled-oscillator witness showing why the Galerkin-BQ-ROM is approximately rather than strictly
   Hamiltonian when `V̄_q, V̄_p ≠ 0`.

## Main declarations

- `Papers.«arxiv-2305.15490».bqMap`, `Papers.«arxiv-2305.15490».contDiff_bqMap`,
  `Papers.«arxiv-2305.15490».bqMap_zero_quad_eq_lslMap`,
  `Papers.«arxiv-2305.15490».jacobianMatrix_bqMap`, `Papers.«arxiv-2305.15490».bqMap_injective`
- `Papers.«arxiv-2305.15490».bq_learning_orthog_and_unique`,
  `Papers.«arxiv-2305.15490».bqMap_quadLearningSol_injective`
- `Papers.«arxiv-2305.15490».transpose_jacobian_bqMap_mul_canonicalJ_mul_jacobian`,
  `Papers.«arxiv-2305.15490».isSymplecticMap_bqMap_iff`,
  `Papers.«arxiv-2305.15490».isSymplecticMap_bqMap_iff_transpose_mul_eq_zero`,
  `Papers.«arxiv-2305.15490».isSymplecticMap_bqMap_of_ortho_quad`,
  `Papers.«arxiv-2305.15490».exists_not_isSymplecticMap_bqMap`
- `Papers.«arxiv-2305.15490».galerkinBQRomVec`,
  `Papers.«arxiv-2305.15490».galerkinBQRom_iff_galerkin_orthog`,
  `Papers.«arxiv-2305.15490».bqHrefq`, `Papers.«arxiv-2305.15490».bqHrefp`,
  `Papers.«arxiv-2305.15490».bqHq`, `Papers.«arxiv-2305.15490».bqHp`,
  `Papers.«arxiv-2305.15490».bqHqbar`, `Papers.«arxiv-2305.15490».bqHpbar`,
  `Papers.«arxiv-2305.15490».galerkinBQRomVec_sepQuadHamiltonian`
- `Papers.«arxiv-2305.15490».jacobianMatrix_galerkinBQRomVec_sepQuadHamiltonian`,
  `Papers.«arxiv-2305.15490».trace_jacobian_galerkinBQRomVec_sepQuad_eq_zero`,
  `Papers.«arxiv-2305.15490».galerkinBQRomVec_zero_quad_eq_lsl`,
  `Papers.«arxiv-2305.15490».fderiv_comp_bqMap_galerkinBQRomVec`,
  `Papers.«arxiv-2305.15490».exists_galerkinBQRom_not_conserving_fom_energy`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`), Section 3.4
  (`\label{sec:symp_quad_pod}`, lines 842–940) and Algorithm 3 (`\label{alg:pod}`, lines 961–978):
  - Equation `\eqref{eq:gammqp}` (lines 846–855): `bqMap`, `bqMap_pairQP`, `fstQ_bqMap`,
    `sndP_bqMap`, `contDiff_bqMap`, `bqMap_zero_quad_eq_lslMap`, `jacobianMatrix_bqMap`,
    `bqMap_injective`.
  - Equation `\eqref{eq:optim_problem}` and Algorithm 3 Steps 1–4 (lines 858–871, 968–971):
    `bq_learning_orthog`, `bq_learning_orthog_and_unique`, `bqMap_quadLearningSol_injective`.
  - Non-symplecticity of the BQ state approximation (line 873):
    `transpose_jacobian_bqMap_mul_canonicalJ_mul_jacobian`, `isSymplecticMap_bqMap_iff`,
    `isSymplecticMap_bqMap_iff_transpose_mul_eq_zero`, `isSymplecticMap_bqMap_of_ortho_quad`,
    `exists_not_isSymplecticMap_bqMap`.
  - Equations `\eqref{pod_based_nonlinear_Ham}`, `\eqref{eq:pod_Ham_rom}`,
    `\eqref{eq:pod_rom_operators}`, and Algorithm 3 Step 5 (lines 873–940, 972):
    `galerkinBQRomVec`, `matCLM_transpose_cotangentLiftBasis_canonicalHamVec`,
    `galerkinBQRom_iff_galerkin_orthog`, `bqHrefq`, `bqHrefp`, `bqHq`, `bqHp`, `bqHqbar`,
    `bqHpbar`, `galerkinBQRomVec_sepQuadHamiltonian`, `galerkinBQRomVec_sepQuadHamiltonian_decomp`,
    `jacobianMatrix_galerkinBQRomVec_sepQuadHamiltonian`,
    `trace_jacobian_galerkinBQRomVec_sepQuad_eq_zero`, `galerkinBQRomVec_zero_quad_eq_lsl`,
    `hamiltonian_conserved_of_galerkinBQRom_zero_quad`, `fderiv_comp_bqMap_galerkinBQRomVec`,
    `exists_galerkinBQRom_not_conserving_fom_energy`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Blockwise-quadratic (BQ) state approximation -/

section BlockwiseQuadraticMap

/-- Blockwise-quadratic (BQ) phase-space state approximation mapping
`Γ_BQ(q̃, p̃) := (q_ref + V_q q̃ + V̄_q (q̃ ⊗ q̃), p_ref + V_p p̃ + V̄_p (p̃ ⊗ p̃))`
from `ℝ^{2r}` into `ℝ^{2n}`. -/
noncomputable def bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  pairQP (quadApproxMap qRef Vq Vbarq (fstQ r yRed))
    (quadApproxMap pRef Vp Vbarp (sndP r yRed))

/-- Definitional unfolding of `bqMap`. -/
theorem bqMap_def {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    bqMap qRef pRef Vq Vp Vbarq Vbarp yRed =
      pairQP (quadApproxMap qRef Vq Vbarq (fstQ r yRed))
        (quadApproxMap pRef Vp Vbarp (sndP r yRed)) := rfl

/-- Evaluation of `bqMap` on a paired reduced state `pairQP qRed pRed`. -/
@[simp, grind =]
theorem bqMap_pairQP {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    bqMap qRef pRef Vq Vp Vbarq Vbarp (pairQP qRed pRed) =
      pairQP (quadApproxMap qRef Vq Vbarq qRed) (quadApproxMap pRef Vp Vbarp pRed) := by
  simp [bqMap_def]

/-- Position block `fstQ n (bqMap ... yRed)` of the blockwise-quadratic state approximation. -/
@[simp, grind =]
theorem fstQ_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    fstQ n (bqMap qRef pRef Vq Vp Vbarq Vbarp yRed) =
      quadApproxMap qRef Vq Vbarq (fstQ r yRed) := by
  simp [bqMap_def]

/-- Momentum block `sndP n (bqMap ... yRed)` of the blockwise-quadratic state approximation. -/
@[simp, grind =]
theorem sndP_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    sndP n (bqMap qRef pRef Vq Vp Vbarq Vbarp yRed) =
      quadApproxMap pRef Vp Vbarp (sndP r yRed) := by
  simp [bqMap_def]

/-- At the zero reduced state, `bqMap` evaluates to the reference state `pairQP qRef pRef`. -/
@[simp]
theorem bqMap_zero {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    bqMap qRef pRef Vq Vp Vbarq Vbarp 0 = pairQP qRef pRef := by
  simp [bqMap_def]

/-- Smoothness (`C^∞`) of the blockwise-quadratic state approximation `bqMap`. -/
theorem contDiff_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (bqMap qRef pRef Vq Vp Vbarq Vbarp) :=
  (pairQPCLM n).contDiff.comp
    (((contDiff_quadApproxMap qRef Vq Vbarq).comp (fstQ r).contDiff).prodMk
      ((contDiff_quadApproxMap pRef Vp Vbarp).comp (sndP r).contDiff))

/-- Everywhere Fréchet differentiability of `bqMap`. -/
theorem differentiable_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Differentiable ℝ (bqMap qRef pRef Vq Vp Vbarq Vbarp) :=
  (contDiff_bqMap qRef pRef Vq Vp Vbarq Vbarp).differentiable (by simp)

/-- When the quadratic correction matrices vanish and `Vq = Vp = Φ`, `bqMap` coincides identically
with the linear symplectic lift `lslMap (pairQP qRef pRef) (cotangentLiftBasis Φ)`. -/
theorem bqMap_zero_quad_eq_lslMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ) :
    bqMap qRef pRef Φ Φ 0 0 = lslMap (pairQP qRef pRef) (cotangentLiftBasis Φ) := by
  funext yRed
  have hy : yRed = pairQP (fstQ r yRed) (sndP r yRed) := (pairQP_fstQ_sndP yRed).symm
  rw [hy, bqMap_pairQP]
  change pairQP _ _ =
    pairQP qRef pRef + matCLM (cotangentLiftBasis Φ) (pairQP (fstQ r yRed) (sndP r yRed))
  rw [cotangentLiftBasis_def, matCLM_fromBlocks_pairQP]
  simp [quadApproxMap_def, pairQP_add]

/-- Fréchet derivative of `bqMap` at `yRed` in block-diagonal matrix operator form. -/
theorem hasFDerivAt_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    HasFDerivAt (bqMap qRef pRef Vq Vp Vbarq Vbarp)
      (matCLM
        (Matrix.fromBlocks
          (Vq + Vbarq * kronDerivMatrix (fstQ r yRed)) 0
          0 (Vp + Vbarp * kronDerivMatrix (sndP r yRed)))) yRed := by
  have hq : HasFDerivAt (fun y ↦ quadApproxMap qRef Vq Vbarq (fstQ r y))
      ((matCLM (Vq + Vbarq * kronDerivMatrix (fstQ r yRed))).comp (fstQ r)) yRed :=
    (hasFDerivAt_quadApproxMap qRef Vq Vbarq (fstQ r yRed)).comp yRed (fstQ r).hasFDerivAt
  have hp : HasFDerivAt (fun y ↦ quadApproxMap pRef Vp Vbarp (sndP r y))
      ((matCLM (Vp + Vbarp * kronDerivMatrix (sndP r yRed))).comp (sndP r)) yRed :=
    (hasFDerivAt_quadApproxMap pRef Vp Vbarp (sndP r yRed)).comp yRed (sndP r).hasFDerivAt
  have hPair := (pairQPCLM n).hasFDerivAt.comp yRed (hq.prodMk hp)
  refine hPair.congr_fderiv ?_
  ext dy k
  have hdy : dy = pairQP (fstQ r dy) (sndP r dy) := (pairQP_fstQ_sndP dy).symm
  conv_rhs => rw [hdy, matCLM_fromBlocks_pairQP]
  have hPairApply : ∀ qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      pairQPCLM n qp = pairQP qp.1 qp.2 := fun _ ↦ rfl
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hPairApply]

/-- Explicit block-diagonal Jacobian matrix of `bqMap` at `yRed`. -/
@[simp]
theorem jacobianMatrix_bqMap {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vq Vp : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    jacobianMatrix (bqMap qRef pRef Vq Vp Vbarq Vbarp) yRed =
      Matrix.fromBlocks
        (Vq + Vbarq * kronDerivMatrix (fstQ r yRed)) 0
        0 (Vp + Vbarp * kronDerivMatrix (sndP r yRed)) :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_bqMap qRef pRef Vq Vp Vbarq Vbarp yRed)

/-- Constant left-inverse identity `(cotangentLiftBasis Φ)ᵀ * D Γ_BQ|_{yRed} = I_{2r}` when
`Φᵀ Φ = I_r` and `Φᵀ V̄_q = Φᵀ V̄_p = 0`. -/
theorem transpose_cotangentLiftBasis_mul_jacobianMatrix_bqMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    (cotangentLiftBasis Φ)ᵀ *
      jacobianMatrix (bqMap qRef pRef Φ Φ Vbarq Vbarp) yRed = 1 := by
  have hq : Φᵀ * (Φ + Vbarq * kronDerivMatrix (fstQ r yRed)) = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hΦ, hOrthQ, Matrix.zero_mul, add_zero]
  have hp : Φᵀ * (Φ + Vbarp * kronDerivMatrix (sndP r yRed)) = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hΦ, hOrthP, Matrix.zero_mul, add_zero]
  rw [cotangentLiftBasis_def, jacobianMatrix_bqMap]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hq, hp]

/-- Global injectivity of `bqMap` when `V_q` and `V_p` have orthonormal columns and are orthogonal
to `V̄_q` and `V̄_p`, respectively. -/
theorem bqMap_injective {n r : ℕ} (qRef pRef : EuclideanSpace ℝ (Fin n))
    {Vq Vp : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hVp : Vpᵀ * Vp = 1)
    (hOrthQ : Vqᵀ * Vbarq = 0) (hOrthP : Vpᵀ * Vbarp = 0) :
    Function.Injective (bqMap qRef pRef Vq Vp Vbarq Vbarp) := by
  intro y₁ y₂ hEq
  have hq : fstQ r y₁ = fstQ r y₂ :=
    quadApproxMap_injective qRef hVq hOrthQ
      (by simpa [fstQ_bqMap] using congrArg (fstQ n) hEq)
  have hp : sndP r y₁ = sndP r y₂ :=
    quadApproxMap_injective pRef hVp hOrthP
      (by simpa [sndP_bqMap] using congrArg (sndP n) hEq)
  rw [← pairQP_fstQ_sndP y₁, ← pairQP_fstQ_sndP y₂, hq, hp]

end BlockwiseQuadraticMap

/-! ### 2. Decoupled regularized quadratic manifold learning -/

section DecoupledRegularizedLearning

/-- Simultaneous column-space orthogonality `Φᵀ V̄_q* = 0` and `Φᵀ V̄_p* = 0` for the decoupled
ridge-regression quadratic basis solutions at any regularization parameters `γ_q, γ_p ∈ ℝ`. -/
theorem bq_learning_orthog {n r ns : ℕ}
    (Q P : Matrix (Fin n) (Fin ns) ℝ)
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    (Wq Wp : Matrix (TauCeti.upperTriangle r) (Fin ns) ℝ) (γq γp : ℝ) :
    Φᵀ * quadLearningSol Q Φ Wq γq = 0 ∧ Φᵀ * quadLearningSol P Φ Wp γp = 0 :=
  ⟨transpose_mul_quadLearningSol_eq_zero Q hΦ Wq γq,
    transpose_mul_quadLearningSol_eq_zero P hΦ Wp γp⟩

/-- **Simultaneous orthogonality and unique global optimality for decoupled BQ learning**: when
`Φ` has orthonormal columns (`Φᵀ Φ = I_r`), reduced snapshots are obtained by linear projection
`q̃_j = Φᵀ q_j` and `p̃_j = Φᵀ p_j`, and `γ_q > 0, γ_p > 0`, the closed-form solutions
`V̄_q* = quadLearningSol Q Φ W_q γ_q` and `V̄_p* = quadLearningSol P Φ W_p γ_p` satisfy
`Φᵀ V̄_q* = 0`, `Φᵀ V̄_p* = 0` and uniquely minimize the decoupled Tikhonov-regularized Frobenius
objectives for position and momentum. -/
theorem bq_learning_orthog_and_unique {n r ns : ℕ}
    (Q P : Matrix (Fin n) (Fin ns) ℝ)
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    {qRedSnap pRedSnap : Fin ns → EuclideanSpace ℝ (Fin r)}
    (hqSnap : ∀ j, qRedSnap j = matCLM Φᵀ (matrixCol Q j))
    (hpSnap : ∀ j, pRedSnap j = matCLM Φᵀ (matrixCol P j))
    {γq γp : ℝ} (hγq : 0 < γq) (hγp : 0 < γp) :
    let Wq := quadDataMatrix qRedSnap
    let Wp := quadDataMatrix pRedSnap
    let VbarqStar := quadLearningSol Q Φ Wq γq
    let VbarpStar := quadLearningSol P Φ Wp γp
    Φᵀ * VbarqStar = 0 ∧
    Φᵀ * VbarpStar = 0 ∧
    (∀ Vbarq, regQuadLearningObj Q Φ qRedSnap γq VbarqStar ≤
        regQuadLearningObj Q Φ qRedSnap γq Vbarq ∧
      (regQuadLearningObj Q Φ qRedSnap γq Vbarq =
        regQuadLearningObj Q Φ qRedSnap γq VbarqStar ↔ Vbarq = VbarqStar)) ∧
    (∀ Vbarp, regQuadLearningObj P Φ pRedSnap γp VbarpStar ≤
        regQuadLearningObj P Φ pRedSnap γp Vbarp ∧
      (regQuadLearningObj P Φ pRedSnap γp Vbarp =
        regQuadLearningObj P Φ pRedSnap γp VbarpStar ↔ Vbarp = VbarpStar)) :=
  ⟨transpose_mul_quadLearningSol_eq_zero Q hΦ (quadDataMatrix qRedSnap) γq,
    transpose_mul_quadLearningSol_eq_zero P hΦ (quadDataMatrix pRedSnap) γp,
    fun Vbarq ↦ quadLearningSol_isUniqueMinimizer Q Φ hqSnap hγq Vbarq,
    fun Vbarp ↦ quadLearningSol_isUniqueMinimizer P Φ hpSnap hγp Vbarp⟩

/-- Global injectivity of the learned blockwise-quadratic state approximation
`bqMap qRef pRef Φ Φ (quadLearningSol Q Φ Wq γq) (quadLearningSol P Φ Wp γp)` whenever
`Φᵀ Φ = I_r`. -/
theorem bqMap_quadLearningSol_injective {n r ns : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Q P : Matrix (Fin n) (Fin ns) ℝ)
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    (Wq Wp : Matrix (TauCeti.upperTriangle r) (Fin ns) ℝ) (γq γp : ℝ) :
    Function.Injective
      (bqMap qRef pRef Φ Φ (quadLearningSol Q Φ Wq γq) (quadLearningSol P Φ Wp γp)) := by
  obtain ⟨hOq, hOp⟩ := bq_learning_orthog Q P hΦ Wq Wp γq γp
  exact bqMap_injective qRef pRef hΦ hΦ hOq hOp

end DecoupledRegularizedLearning

/-! ### 3. Exact non-symplecticity characterization of `bqMap` -/

section NonSymplecticityCharacterization

/-- Explicit block-skew-symmetric congruence of `canonicalJ n` by the Jacobian of `bqMap` under
`Φᵀ Φ = I_r`, `Φᵀ V̄_q = 0`, and `Φᵀ V̄_p = 0`: the diagonal blocks vanish, while the off-diagonal
blocks equal `±(I_r + B(q̃)ᵀ V̄_qᵀ V̄_p B(p̃))` (and its transpose). -/
theorem transpose_jacobian_bqMap_mul_canonicalJ_mul_jacobian {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    (jacobianMatrix (bqMap qRef pRef Φ Φ Vbarq Vbarp) yRed)ᵀ * canonicalJ n *
        jacobianMatrix (bqMap qRef pRef Φ Φ Vbarq Vbarp) yRed =
      Matrix.fromBlocks 0
        (1 + (kronDerivMatrix (fstQ r yRed))ᵀ * (Vbarqᵀ * Vbarp) *
          kronDerivMatrix (sndP r yRed))
        (-(1 + (kronDerivMatrix (sndP r yRed))ᵀ * (Vbarpᵀ * Vbarq) *
          kronDerivMatrix (fstQ r yRed)))
        0 := by
  let qRed := fstQ r yRed
  let pRed := sndP r yRed
  have hVbarqT : Vbarqᵀ * Φ = 0 := by
    rw [← transpose_transpose Φ, ← Matrix.transpose_mul, hOrthQ, transpose_zero]
  have hVbarpT : Vbarpᵀ * Φ = 0 := by
    rw [← transpose_transpose Φ, ← Matrix.transpose_mul, hOrthP, transpose_zero]
  have hQP : (Φ + Vbarq * kronDerivMatrix qRed)ᵀ * (Φ + Vbarp * kronDerivMatrix pRed) =
      1 + (kronDerivMatrix qRed)ᵀ * (Vbarqᵀ * Vbarp) * kronDerivMatrix pRed := by
    rw [transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hΦ]
    have h1 : Φᵀ * (Vbarp * kronDerivMatrix pRed) = 0 := by
      rw [← Matrix.mul_assoc, hOrthP, Matrix.zero_mul]
    have h2 : (kronDerivMatrix qRed)ᵀ * Vbarqᵀ * Φ = 0 := by
      rw [Matrix.mul_assoc, hVbarqT, Matrix.mul_zero]
    have h3 : (kronDerivMatrix qRed)ᵀ * Vbarqᵀ * (Vbarp * kronDerivMatrix pRed) =
        (kronDerivMatrix qRed)ᵀ * (Vbarqᵀ * Vbarp) * kronDerivMatrix pRed := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, add_zero, zero_add]
  have hPQ : (Φ + Vbarp * kronDerivMatrix pRed)ᵀ * (Φ + Vbarq * kronDerivMatrix qRed) =
      1 + (kronDerivMatrix pRed)ᵀ * (Vbarpᵀ * Vbarq) * kronDerivMatrix qRed := by
    have hT := congrArg Matrix.transpose hQP
    simpa [transpose_add, Matrix.transpose_mul, Matrix.mul_assoc] using hT
  rw [jacobianMatrix_bqMap, canonicalJ_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_zero]
  rw [hQP, hPQ]

/-- **Exact Kronecker-derivative symplecticity characterization of `bqMap`**: under
`Φᵀ Φ = I_r`, `Φᵀ V̄_q = 0`, and `Φᵀ V̄_p = 0`, `bqMap qRef pRef Φ Φ Vbarq Vbarp` is a symplectic
map if and only if `(kronDerivMatrix qRed)ᵀ * (Vbarqᵀ * Vbarp) * kronDerivMatrix pRed = 0` holds
for all reduced position and momentum states `qRed, pRed ∈ ℝ^r`. -/
theorem isSymplecticMap_bqMap_iff {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0) :
    IsSymplecticMap (bqMap qRef pRef Φ Φ Vbarq Vbarp) ↔
      ∀ qRed pRed : EuclideanSpace ℝ (Fin r),
        (kronDerivMatrix qRed)ᵀ * (Vbarqᵀ * Vbarp) * kronDerivMatrix pRed = 0 := by
  constructor
  · intro hSymp qRed pRed
    have hAt := hSymp (pairQP qRed pRed)
    rw [isSymplecticMatrix_iff,
      transpose_jacobian_bqMap_mul_canonicalJ_mul_jacobian qRef pRef hΦ hOrthQ hOrthP,
      fstQ_pairQP, sndP_pairQP, canonicalJ_def] at hAt
    ext i j
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M (Sum.inl i) (Sum.inr j)) hAt
    simpa [Matrix.fromBlocks] using hEntry
  · intro hZero yRed
    rw [isSymplecticMatrix_iff,
      transpose_jacobian_bqMap_mul_canonicalJ_mul_jacobian qRef pRef hΦ hOrthQ hOrthP,
      canonicalJ_def]
    have hUR := hZero (fstQ r yRed) (sndP r yRed)
    have hLL : (kronDerivMatrix (sndP r yRed))ᵀ * (Vbarpᵀ * Vbarq) *
        kronDerivMatrix (fstQ r yRed) = 0 := by
      have hT := congrArg Matrix.transpose hUR
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hT
    rw [hUR, hLL, add_zero]

private noncomputable def stdUnitVec {r : ℕ} (i : Fin r) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun k ↦ if k = i then 1 else 0

private lemma kronDerivMatrix_stdUnitVec_apply {r : ℕ}
    (idx idx' : TauCeti.upperTriangle r) :
    kronDerivMatrix (stdUnitVec idx.1.1) idx' idx.1.2 =
      if idx' = idx then (if idx.1.1 = idx.1.2 then 2 else 1) else 0 := by
  rw [kronDerivMatrix_apply]
  change (if idx'.1.1 = idx.1.2 then (if idx'.1.2 = idx.1.1 then (1 : ℝ) else 0) else 0) +
      (if idx'.1.2 = idx.1.2 then (if idx'.1.1 = idx.1.1 then (1 : ℝ) else 0) else 0) = _
  by_cases hEq : idx' = idx
  · subst hEq
    by_cases hDiag : idx'.1.1 = idx'.1.2
    · simp [hDiag]; norm_num
    · simp [hDiag]
  · simp only [hEq, ↓reduceIte]
    have hPairNe : ¬(idx'.1.1 = idx.1.1 ∧ idx'.1.2 = idx.1.2) := by
      intro ⟨h1, h2⟩
      apply hEq
      exact Subtype.ext (Prod.ext h1 h2)
    have hFirst :
        (if idx'.1.1 = idx.1.2 then (if idx'.1.2 = idx.1.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with ha hb
      · exfalso
        have hle1 : idx'.1.1 ≤ idx'.1.2 := idx'.2
        have hle2 : idx.1.1 ≤ idx.1.2 := idx.2
        have hij : idx.1.1 = idx.1.2 := le_antisymm hle2 (by simpa [ha, hb] using hle1)
        exact hPairNe ⟨ha.trans hij.symm, hb.trans hij⟩
      · rfl
      · rfl
    have hSecond :
        (if idx'.1.2 = idx.1.2 then (if idx'.1.1 = idx.1.1 then (1 : ℝ) else 0) else 0) = 0 := by
      split_ifs with hb ha
      · exact False.elim (hPairNe ⟨ha, hb⟩)
      · rfl
      · rfl
    rw [hFirst, hSecond, add_zero]

private lemma quad_kron_apply {r : ℕ}
    (M : Matrix (TauCeti.upperTriangle r) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) (i j : Fin r) :
    ((kronDerivMatrix qRed)ᵀ * M * kronDerivMatrix pRed) i j =
      ∑ x, ∑ y, kronDerivMatrix qRed y i * M y x * kronDerivMatrix pRed x j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

/-- **Sharp matrix-orthogonality characterization of `bqMap` symplecticity**: under `Φᵀ Φ = I_r`,
`Φᵀ V̄_q = 0`, and `Φᵀ V̄_p = 0`, `bqMap qRef pRef Φ Φ Vbarq Vbarp` is symplectic if and only if the
quadratic basis subspaces are mutually orthogonal (`V̄_qᵀ * V̄_p = 0`). -/
theorem isSymplecticMap_bqMap_iff_transpose_mul_eq_zero {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0) :
    IsSymplecticMap (bqMap qRef pRef Φ Φ Vbarq Vbarp) ↔ Vbarqᵀ * Vbarp = 0 := by
  rw [isSymplecticMap_bqMap_iff qRef pRef hΦ hOrthQ hOrthP]
  refine ⟨fun hZero ↦ ?_, fun hMat qRed pRed ↦ by rw [hMat, Matrix.mul_zero, Matrix.zero_mul]⟩
  ext idx₁ idx₂
  have hEval := congrArg (fun N : Matrix (Fin r) (Fin r) ℝ ↦ N idx₁.1.2 idx₂.1.2)
    (hZero (stdUnitVec idx₁.1.1) (stdUnitVec idx₂.1.1))
  rw [Matrix.zero_apply, quad_kron_apply] at hEval
  have hCollapse :
      (∑ x, (∑ y, kronDerivMatrix (stdUnitVec idx₁.1.1) y idx₁.1.2 *
          (Vbarqᵀ * Vbarp) y x * kronDerivMatrix (stdUnitVec idx₂.1.1) x idx₂.1.2)) =
        (if idx₁.1.1 = idx₁.1.2 then (2 : ℝ) else 1) * (Vbarqᵀ * Vbarp) idx₁ idx₂ *
          (if idx₂.1.1 = idx₂.1.2 then (2 : ℝ) else 1) := by
    simp only [kronDerivMatrix_stdUnitVec_apply]
    rw [Finset.sum_eq_single idx₂]
    · rw [Finset.sum_eq_single idx₁]
      · simp
      · intro y _ hy
        simp [hy]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ idx₁))
    · intro x _ hx
      simp [hx]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ idx₂))
  rw [hCollapse] at hEval
  have hc₁ : (if idx₁.1.1 = idx₁.1.2 then (2 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hc₂ : (if idx₂.1.1 = idx₂.1.2 then (2 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hMul1 : (if idx₁.1.1 = idx₁.1.2 then (2 : ℝ) else 1) *
      (Vbarqᵀ * Vbarp) idx₁ idx₂ = 0 :=
    (mul_eq_zero.mp hEval).resolve_right hc₂
  exact (mul_eq_zero.mp hMul1).resolve_left hc₁

/-- Sufficiency corollary: whenever `V̄_qᵀ V̄_p = 0` (for example when one quadratic matrix is zero
or when `V̄_q` and `V̄_p` have orthogonal column spaces), `bqMap` is a symplectic map. -/
theorem isSymplecticMap_bqMap_of_ortho_quad {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0)
    (hCross : Vbarqᵀ * Vbarp = 0) :
    IsSymplecticMap (bqMap qRef pRef Φ Φ Vbarq Vbarp) :=
  (isSymplecticMap_bqMap_iff_transpose_mul_eq_zero qRef pRef hΦ hOrthQ hOrthP).mpr hCross

/-- **Explicit non-symplecticity witness across every nontrivial reduced dimension `1 ≤ r < n`**:
there exist an orthonormal basis matrix `Φ ∈ ℝ^{n × r}` (`Φᵀ Φ = I_r`) and a nonzero quadratic
basis matrix `V̄ ∈ ℝ^{n × r(r+1)/2}` in the orthogonal complement (`Φᵀ V̄ = 0`) such that
`bqMap 0 0 Φ Φ V̄ V̄` fails to be a symplectic map. -/
theorem exists_not_isSymplecticMap_bqMap {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    ∃ (Φ : Matrix (Fin n) (Fin r) ℝ)
      (Vbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ),
      Φᵀ * Φ = 1 ∧
      Vbar ≠ 0 ∧
      Φᵀ * Vbar = 0 ∧
      ¬IsSymplecticMap (bqMap 0 0 Φ Φ Vbar Vbar) := by
  let Φ : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun (i : Fin n) (j : Fin r) ↦ if i.val = j.val then 1 else 0
  let j₀ : Fin r := ⟨0, hr⟩
  let idx₀ : TauCeti.upperTriangle r := ⟨(j₀, j₀), le_rfl⟩
  let iLast : Fin n := ⟨r, hrn⟩
  let Vbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ :=
    Matrix.of fun i idx ↦ if i = iLast ∧ idx = idx₀ then 1 else 0
  have hΦ : Φᵀ * Φ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    let i₁ : Fin n := ⟨j₁.val, Nat.lt_trans j₁.isLt hrn⟩
    rw [Finset.sum_eq_single i₁]
    · by_cases hEq : j₁ = j₂
      · subst hEq
        simp [Φ, i₁]
      · have hValNe : j₁.val ≠ j₂.val := fun hv ↦ hEq (Fin.ext hv)
        simp [Φ, i₁, hEq, hValNe]
    · intro i _ hi
      have hiVal : i.val ≠ j₁.val := fun hv ↦ hi (Fin.ext hv)
      simp [Φ, hiVal]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ i₁))
  have hVbarNe : Vbar ≠ 0 := by
    intro hZero
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M iLast idx₀) hZero
    simp [Vbar] at hEntry
  have hOrth : Φᵀ * Vbar = 0 := by
    ext j idx
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = iLast
    · subst hi
      have hne : r ≠ j.val := Nat.ne_of_gt j.isLt
      simp [Φ, iLast, hne]
    · simp [Vbar, hi]
  have hNotSymp : ¬IsSymplecticMap (bqMap 0 0 Φ Φ Vbar Vbar) := by
    rw [isSymplecticMap_bqMap_iff_transpose_mul_eq_zero 0 0 hΦ hOrth hOrth]
    intro hSqZero
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M idx₀ idx₀) hSqZero
    rw [Matrix.zero_apply, Matrix.mul_apply, Finset.sum_eq_single iLast] at hEntry
    · simp [Vbar] at hEntry
    · intro i _ hi
      simp [Vbar, hi]
    · intro hAbs
      exact False.elim (hAbs (Finset.mem_univ iLast))
  exact ⟨Φ, Vbar, hΦ, hVbarNe, hOrth, hNotSymp⟩

end NonSymplecticityCharacterization

/-! ### 4. Galerkin-BQ-ROM: nonlinear, separable linear-quadratic, and Hamiltonian properties -/

section GalerkinBQROM

/-- Intertwining identity `Vᵀ J_{2n} = J_{2r} Vᵀ` for the block-diagonal cotangent lift basis
`V = cotangentLiftBasis Φ`. -/
theorem transpose_cotangentLiftBasis_mul_canonicalJ {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ) :
    (cotangentLiftBasis Φ)ᵀ * canonicalJ n = canonicalJ r * (cotangentLiftBasis Φ)ᵀ := by
  conv_lhs => rw [← symplecticInv_cotangentLiftBasis]
  exact symplecticInv_mul_canonicalJ (cotangentLiftBasis Φ)

/-- General nonlinear Galerkin-BQ-ROM vector field
`f_BQ(ỹ) := J_{2r} Vᵀ ∇_y H(Γ_BQ(ỹ))` where `V = cotangentLiftBasis Φ`. -/
noncomputable def galerkinBQRomVec {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  matCLM (canonicalJ r * (cotangentLiftBasis Φ)ᵀ)
    (gradient H (bqMap qRef pRef Φ Φ Vbarq Vbarp yRed))

/-- Definitional unfolding of `galerkinBQRomVec`. -/
theorem galerkinBQRomVec_def {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp yRed =
      matCLM (canonicalJ r * (cotangentLiftBasis Φ)ᵀ)
        (gradient H (bqMap qRef pRef Φ Φ Vbarq Vbarp yRed)) := rfl

/-- Equality `Vᵀ J_{2n} ∇_y H(Γ_BQ(ỹ)) = J_{2r} Vᵀ ∇_y H(Γ_BQ(ỹ))` linking the Galerkin-projected
FOM vector field to `galerkinBQRomVec`. -/
theorem matCLM_transpose_cotangentLiftBasis_canonicalHamVec {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    matCLM (cotangentLiftBasis Φ)ᵀ
        (canonicalHamVec H (bqMap qRef pRef Φ Φ Vbarq Vbarp yRed)) =
      galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp yRed := by
  rw [canonicalHamVec_def, ← matCLM_mul_apply, transpose_cotangentLiftBasis_mul_canonicalJ,
    galerkinBQRomVec_def]

/-- **Equivalence between Galerkin residual orthogonality and the Galerkin-BQ-ROM**: under
`Φᵀ Φ = I_r`, `Φᵀ V̄_q = 0`, `Φᵀ V̄_p = 0`, and differentiability of `yRed : ℝ → ℝ^{2r}`, the
Galerkin condition `Vᵀ r(t) = 0` holds at all `t` if and only if `yRed` solves the Galerkin-BQ-ROM
ODE `deriv yRed t = galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp (yRed t)`. -/
theorem galerkinBQRom_iff_galerkin_orthog {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    {Φ : Matrix (Fin n) (Fin r) ℝ}
    {Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hΦ : Φᵀ * Φ = 1) (hOrthQ : Φᵀ * Vbarq = 0) (hOrthP : Φᵀ * Vbarp = 0)
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)} (hy : Differentiable ℝ yRed) :
    (∀ t, matCLM (cotangentLiftBasis Φ)ᵀ
        (morResidual (bqMap qRef pRef Φ Φ Vbarq Vbarp) H yRed t) = 0) ↔
      ∀ t, deriv yRed t = galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp (yRed t) := by
  refine forall_congr' fun t ↦ ?_
  have hDiffBQ : DifferentiableAt ℝ (bqMap qRef pRef Φ Φ Vbarq Vbarp) (yRed t) :=
    differentiable_bqMap qRef pRef Φ Φ Vbarq Vbarp (yRed t)
  rw [morResidual_eq_jacobian_sub H hDiffBQ (hy t), map_sub, ← matCLM_mul_apply,
    transpose_cotangentLiftBasis_mul_jacobianMatrix_bqMap qRef pRef hΦ hOrthQ hOrthP (yRed t),
    matCLM_one, ContinuousLinearMap.id_apply,
    matCLM_transpose_cotangentLiftBasis_canonicalHamVec, sub_eq_zero]

/-- Offline-precomputed reference position operator `H̃_{q_ref} := Φᵀ H_q q_ref ∈ ℝ^r` for the
separable Galerkin-BQ-ROM. -/
noncomputable def bqHrefq {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ)
    (qRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  matCLM (Φᵀ * Hq) qRef

theorem bqHrefq_def {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ)
    (qRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    bqHrefq Hq qRef Φ = matCLM (Φᵀ * Hq) qRef := rfl

/-- Offline-precomputed reference momentum operator `H̃_{p_ref} := Φᵀ H_p p_ref ∈ ℝ^r` for the
separable Galerkin-BQ-ROM. -/
noncomputable def bqHrefp {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ)
    (pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  matCLM (Φᵀ * Hp) pRef

theorem bqHrefp_def {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ)
    (pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    bqHrefp Hp pRef Φ = matCLM (Φᵀ * Hp) pRef := rfl

/-- Offline-precomputed linear position operator `H̃_q := Φᵀ H_q Φ ∈ ℝ^{r × r}` for the separable
Galerkin-BQ-ROM. -/
def bqHq {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Φᵀ * Hq * Φ

theorem bqHq_def {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    bqHq Hq Φ = Φᵀ * Hq * Φ := rfl

/-- Offline-precomputed linear momentum operator `H̃_p := Φᵀ H_p Φ ∈ ℝ^{r × r}` for the separable
Galerkin-BQ-ROM. -/
def bqHp {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Φᵀ * Hp * Φ

theorem bqHp_def {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    bqHp Hp Φ = Φᵀ * Hp * Φ := rfl

/-- Offline-precomputed quadratic position operator `H̃_{q̄} := Φᵀ H_q V̄_q ∈ ℝ^{r × r(r+1)/2}` for
the separable Galerkin-BQ-ROM. -/
def bqHqbar {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Matrix (Fin r) (TauCeti.upperTriangle r) ℝ :=
  Φᵀ * Hq * Vbarq

theorem bqHqbar_def {n r : ℕ} (Hq : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    bqHqbar Hq Φ Vbarq = Φᵀ * Hq * Vbarq := rfl

/-- Offline-precomputed quadratic momentum operator `H̃_{p̄} := Φᵀ H_p V̄_p ∈ ℝ^{r × r(r+1)/2}` for
the separable Galerkin-BQ-ROM. -/
def bqHpbar {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Matrix (Fin r) (TauCeti.upperTriangle r) ℝ :=
  Φᵀ * Hp * Vbarp

theorem bqHpbar_def {n r : ℕ} (Hp : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    bqHpbar Hp Φ Vbarp = Φᵀ * Hp * Vbarp := rfl

/-- Symmetry preservation `(bqHq Hq Φ).IsSymm` for symmetric `Hq`. -/
theorem isSymm_bqHq {n r : ℕ} {Hq : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm)
    (Φ : Matrix (Fin n) (Fin r) ℝ) : (bqHq Hq Φ).IsSymm := by
  rw [Matrix.IsSymm, bqHq_def]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hHq.eq]

/-- Symmetry preservation `(bqHp Hp Φ).IsSymm` for symmetric `Hp`. -/
theorem isSymm_bqHp {n r : ℕ} {Hp : Matrix (Fin n) (Fin n) ℝ} (hHp : Hp.IsSymm)
    (Φ : Matrix (Fin n) (Fin r) ℝ) : (bqHp Hp Φ).IsSymm := by
  rw [Matrix.IsSymm, bqHp_def]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hHp.eq]

/-- **Exact block-coupled linear-quadratic form of the separable Galerkin-BQ-ROM**: for symmetric
FOM operators `H_q` and `H_p`, `galerkinBQRomVec (sepQuadHamiltonian Hq Hp)` evaluates strictly in
terms of the six reduced operators `bqHrefq`, `bqHrefp`, `bqHq`, `bqHp`, `bqHqbar`, `bqHpbar` with
online complexity depending only on `r`. -/
theorem galerkinBQRomVec_sepQuadHamiltonian {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    galerkinBQRomVec (sepQuadHamiltonian Hq Hp) qRef pRef Φ Vbarq Vbarp (pairQP qRed pRed) =
      pairQP
        (bqHrefp Hp pRef Φ + matCLM (bqHp Hp Φ) pRed +
          matCLM (bqHpbar Hp Φ Vbarp) (nonRedundantKron pRed))
        (-bqHrefq Hq qRef Φ - matCLM (bqHq Hq Φ) qRed -
          matCLM (bqHqbar Hq Φ Vbarq) (nonRedundantKron qRed)) := by
  rw [galerkinBQRomVec_def, bqMap_pairQP, gradient_sepQuadHamiltonian hHq hHp,
    matCLM_fromBlocks_pairQP, matCLM_mul_apply, cotangentLiftBasis_def]
  have hBlockT : (Matrix.fromBlocks Φ (0 : Matrix (Fin n) (Fin r) ℝ) 0 Φ)ᵀ =
      Matrix.fromBlocks Φᵀ 0 0 Φᵀ := by
    simp [Matrix.fromBlocks_transpose]
  rw [hBlockT, matCLM_fromBlocks_pairQP]
  simp only [matCLM_zero, zero_apply, add_zero, zero_add, matCLM_canonicalJ_pairQP, pairQP_inj,
    quadApproxMap_def, map_add, ← matCLM_mul_apply, ← Matrix.mul_assoc, bqHrefp_def, bqHp_def,
    bqHpbar_def, bqHrefq_def, bqHq_def, bqHqbar_def]
  refine ⟨trivial, ?_⟩
  abel

/-- Additive decomposition of `galerkinBQRomVec (sepQuadHamiltonian Hq Hp)` into the constant
reference drift, the canonical reduced linear Hamiltonian vector field
`J_{2r} diag(H̃_q, H̃_p) ỹ`, and the off-diagonal quadratic perturbation term. -/
theorem galerkinBQRomVec_sepQuadHamiltonian_decomp {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    galerkinBQRomVec (sepQuadHamiltonian Hq Hp) qRef pRef Φ Vbarq Vbarp (pairQP qRed pRed) =
      pairQP (bqHrefp Hp pRef Φ) (-bqHrefq Hq qRef Φ) +
        matCLM (canonicalJ r * Matrix.fromBlocks (bqHq Hq Φ) 0 0 (bqHp Hp Φ))
          (pairQP qRed pRed) +
        pairQP (matCLM (bqHpbar Hp Φ Vbarp) (nonRedundantKron pRed))
          (-matCLM (bqHqbar Hq Φ Vbarq) (nonRedundantKron qRed)) := by
  rw [galerkinBQRomVec_sepQuadHamiltonian hHq hHp, matCLM_mul_apply, matCLM_fromBlocks_pairQP]
  simp only [matCLM_zero, zero_apply, add_zero, zero_add, matCLM_canonicalJ_pairQP,
    ← pairQP_add, pairQP_inj]
  refine ⟨trivial, ?_⟩
  abel

/-- Explicit block-off-diagonal Jacobian matrix of the separable Galerkin-BQ-ROM vector field:
both `r × r` diagonal blocks vanish identically because `q̃̇` depends solely on `p̃` and `p̃̇`
depends solely on `q̃`. -/
theorem jacobianMatrix_galerkinBQRomVec_sepQuadHamiltonian {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    jacobianMatrix
        (galerkinBQRomVec (sepQuadHamiltonian Hq Hp) qRef pRef Φ Vbarq Vbarp) yRed =
      Matrix.fromBlocks
        0
        (bqHp Hp Φ + bqHpbar Hp Φ Vbarp * kronDerivMatrix (sndP r yRed))
        (-(bqHq Hq Φ + bqHqbar Hq Φ Vbarq * kronDerivMatrix (fstQ r yRed)))
        0 := by
  let fq := quadApproxMap (bqHrefp Hp pRef Φ) (bqHp Hp Φ) (bqHpbar Hp Φ Vbarp)
  let fp := quadApproxMap (-bqHrefq Hq qRef Φ) (-bqHq Hq Φ) (-bqHqbar Hq Φ Vbarq)
  have hFunEq : galerkinBQRomVec (sepQuadHamiltonian Hq Hp) qRef pRef Φ Vbarq Vbarp =
      fun y ↦ pairQP (fq (sndP r y)) (fp (fstQ r y)) := by
    funext y
    conv_lhs => rw [← pairQP_fstQ_sndP y]
    rw [galerkinBQRomVec_sepQuadHamiltonian hHq hHp, pairQP_inj]
    refine ⟨rfl, ?_⟩
    simp only [fp, quadApproxMap_def, matCLM_neg, neg_apply]
    abel
  rw [hFunEq]
  have hfq : HasFDerivAt (fun y ↦ fq (sndP r y))
      ((matCLM (bqHp Hp Φ + bqHpbar Hp Φ Vbarp * kronDerivMatrix (sndP r yRed))).comp (sndP r))
      yRed :=
    (hasFDerivAt_quadApproxMap (bqHrefp Hp pRef Φ) (bqHp Hp Φ) (bqHpbar Hp Φ Vbarp)
      (sndP r yRed)).comp yRed (sndP r).hasFDerivAt
  have hfp : HasFDerivAt (fun y ↦ fp (fstQ r y))
      ((matCLM (-bqHq Hq Φ + -bqHqbar Hq Φ Vbarq * kronDerivMatrix (fstQ r yRed))).comp (fstQ r))
      yRed :=
    (hasFDerivAt_quadApproxMap (-bqHrefq Hq qRef Φ) (-bqHq Hq Φ) (-bqHqbar Hq Φ Vbarq)
      (fstQ r yRed)).comp yRed (fstQ r).hasFDerivAt
  have hPair := (pairQPCLM r).hasFDerivAt.comp yRed (hfq.prodMk hfp)
  have hNegBlock : -(bqHq Hq Φ + bqHqbar Hq Φ Vbarq * kronDerivMatrix (fstQ r yRed)) =
      -bqHq Hq Φ + -bqHqbar Hq Φ Vbarq * kronDerivMatrix (fstQ r yRed) := by
    rw [Matrix.neg_mul]
    abel
  rw [hNegBlock]
  apply jacobianMatrix_eq_of_hasFDerivAt
  refine hPair.congr_fderiv ?_
  ext dy k
  have hdy : dy = pairQP (fstQ r dy) (sndP r dy) := (pairQP_fstQ_sndP dy).symm
  conv_rhs => rw [hdy, matCLM_fromBlocks_pairQP]
  have hPairApply : ∀ qp : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r),
      pairQPCLM r qp = pairQP qp.1 qp.2 := fun _ ↦ rfl
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hPairApply]

/-- **Phase-space volume preservation (Liouville divergence-free property) of the separable
Galerkin-BQ-ROM**: for any symmetric `H_q, H_p` and arbitrary quadratic basis matrices
`V̄_q, V̄_p`, the Jacobian matrix of `galerkinBQRomVec (sepQuadHamiltonian Hq Hp)` has trace zero
everywhere on `ℝ^{2r}`. -/
theorem trace_jacobian_galerkinBQRomVec_sepQuad_eq_zero {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    (jacobianMatrix
      (galerkinBQRomVec (sepQuadHamiltonian Hq Hp) qRef pRef Φ Vbarq Vbarp) yRed).trace = 0 := by
  rw [jacobianMatrix_galerkinBQRomVec_sepQuadHamiltonian hHq hHp]
  simp [Matrix.trace, Matrix.diag]

/-- **Exact canonical Hamiltonian LSL-ROM specialization**: when `V̄_q = 0` and `V̄_p = 0`,
`galerkinBQRomVec` reduces identically to the canonical Hamiltonian vector field of
`lslReducedHamiltonian H (pairQP qRef pRef) (cotangentLiftBasis Φ)`. -/
theorem galerkinBQRomVec_zero_quad_eq_lsl {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    {yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hH : DifferentiableAt ℝ H (lslMap (pairQP qRef pRef) (cotangentLiftBasis Φ) yRed)) :
    galerkinBQRomVec H qRef pRef Φ 0 0 yRed =
      canonicalHamVec
        (lslReducedHamiltonian H (pairQP qRef pRef) (cotangentLiftBasis Φ)) yRed := by
  rw [galerkinBQRomVec_def, bqMap_zero_quad_eq_lslMap]
  exact (lsl_rom_chain (pairQP qRef pRef) (cotangentLiftBasis Φ) hH).2

/-- Exact FOM-energy conservation along trajectories of `galerkinBQRomVec` when `V̄_q = 0` and
`V̄_p = 0`. -/
theorem hamiltonian_conserved_of_galerkinBQRom_zero_quad {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hH : Differentiable ℝ H)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Φ : Matrix (Fin n) (Fin r) ℝ)
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hy : ∀ t, HasDerivAt yRed (galerkinBQRomVec H qRef pRef Φ 0 0 (yRed t)) t) (t : ℝ) :
    H (bqMap qRef pRef Φ Φ 0 0 (yRed t)) = H (bqMap qRef pRef Φ Φ 0 0 (yRed 0)) := by
  have hDiffRed : Differentiable ℝ
      (lslReducedHamiltonian H (pairQP qRef pRef) (cotangentLiftBasis Φ)) :=
    hH.comp ((contDiff_lslMap (pairQP qRef pRef) (cotangentLiftBasis Φ)).differentiable (by simp))
  have hyCan : ∀ s, HasDerivAt yRed
      (canonicalHamVec
        (lslReducedHamiltonian H (pairQP qRef pRef) (cotangentLiftBasis Φ)) (yRed s)) s := by
    intro s
    rw [← galerkinBQRomVec_zero_quad_eq_lsl qRef pRef Φ (hH _)]
    exact hy s
  simpa only [bqMap_zero_quad_eq_lslMap, lslReducedHamiltonian_apply] using
    hamiltonian_conserved_of_canonical hDiffRed hyCan t

/-- **Exact quadratic-perturbation formula for the instantaneous FOM-energy drift** along the
general Galerkin-BQ-ROM vector field: the linear subspace contributions cancel identically by
symmetry of `Φ Φᵀ`, leaving purely the difference of the quadratic manifold correction terms. -/
theorem fderiv_comp_bqMap_galerkinBQRomVec {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Φ : Matrix (Fin n) (Fin r) ℝ)
    (Vbarq Vbarp : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    {yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hH : DifferentiableAt ℝ H (bqMap qRef pRef Φ Φ Vbarq Vbarp yRed)) :
    let g := gradient H (bqMap qRef pRef Φ Φ Vbarq Vbarp yRed)
    let gq := fstQ n g
    let gp := sndP n g
    fderiv ℝ (H ∘ bqMap qRef pRef Φ Φ Vbarq Vbarp) yRed
        (galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp yRed) =
      ⟪gq, matCLM (Vbarq * kronDerivMatrix (fstQ r yRed)) (matCLM Φᵀ gp)⟫_ℝ -
        ⟪gp, matCLM (Vbarp * kronDerivMatrix (sndP r yRed)) (matCLM Φᵀ gq)⟫_ℝ := by
  intro g gq gp
  let Γ := bqMap qRef pRef Φ Φ Vbarq Vbarp
  let w := galerkinBQRomVec H qRef pRef Φ Vbarq Vbarp yRed
  have hComp : fderiv ℝ (H ∘ Γ) yRed w = ⟪g, matCLM (jacobianMatrix Γ yRed) w⟫_ℝ := by
    rw [fderiv_comp yRed hH (differentiable_bqMap qRef pRef Φ Φ Vbarq Vbarp yRed),
      ContinuousLinearMap.comp_apply, ← matCLM_jacobianMatrix, ← inner_gradient_left]
  have hgPair : g = pairQP gq gp := (pairQP_fstQ_sndP g).symm
  have hwPair : w = pairQP (matCLM Φᵀ gp) (-matCLM Φᵀ gq) := by
    change matCLM (canonicalJ r * (cotangentLiftBasis Φ)ᵀ) g = _
    rw [hgPair, matCLM_mul_apply, cotangentLiftBasis_def]
    have hBlockT : (Matrix.fromBlocks Φ (0 : Matrix (Fin n) (Fin r) ℝ) 0 Φ)ᵀ =
        Matrix.fromBlocks Φᵀ 0 0 Φᵀ := by
      simp [Matrix.fromBlocks_transpose]
    rw [hBlockT, matCLM_fromBlocks_pairQP]
    simp
  rw [hComp]
  conv_lhs =>
    rw [hgPair, hwPair, jacobianMatrix_bqMap, matCLM_fromBlocks_pairQP]
  simp only [matCLM_zero, zero_apply, zero_add, matCLM_add, add_apply,
    map_neg, inner_pairQP, inner_add_right, inner_neg_right, inner_zero_right]
  have hCancel : ⟪gq, matCLM Φ (matCLM Φᵀ gp)⟫_ℝ = ⟪gp, matCLM Φ (matCLM Φᵀ gq)⟫_ℝ := by
    rw [inner_matCLM_right Φ, inner_matCLM_right Φ, real_inner_comm]
  linarith

/-- **Approximate-Hamiltonian witness for the separable Galerkin-BQ-ROM**: for a concrete 4D
coupled canonical harmonic oscillator (`n = 2`, `r = 1`, symmetric positive-definite `H_q = H_p`),
there exist an orthonormal basis `Φ` (`Φᵀ Φ = I_1`), nonzero quadratic basis matrices
`V̄_q, V̄_p ≠ 0` satisfying `Φᵀ V̄_q = Φᵀ V̄_p = 0` (with nonzero reduced quadratic operators
`bqHqbar Hq Φ Vbarq ≠ 0` and `bqHpbar Hp Φ Vbarp ≠ 0`), and a reduced state `yRed ∈ ℝ^2` at which
the directional derivative of `sepQuadHamiltonian Hq Hp ∘ bqMap 0 0 Φ Φ Vbarq Vbarp` along
`galerkinBQRomVec` is strictly nonzero (`-72 ≠ 0`); hence no trajectory of the Galerkin-BQ-ROM
starting at `yRed` conserves the full-order Hamiltonian energy `H ∘ Γ_BQ`. -/
theorem exists_galerkinBQRom_not_conserving_fom_energy :
    ∃ (Hq Hp : Matrix (Fin 2) (Fin 2) ℝ)
      (Φ : Matrix (Fin 2) (Fin 1) ℝ)
      (Vbarq Vbarp : Matrix (Fin 2) (TauCeti.upperTriangle 1) ℝ)
      (yRed : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      Hq.IsSymm ∧
      Hp.IsSymm ∧
      Φᵀ * Φ = 1 ∧
      Vbarq ≠ 0 ∧
      Vbarp ≠ 0 ∧
      Φᵀ * Vbarq = 0 ∧
      Φᵀ * Vbarp = 0 ∧
      bqHqbar Hq Φ Vbarq ≠ 0 ∧
      bqHpbar Hp Φ Vbarp ≠ 0 ∧
      fderiv ℝ (sepQuadHamiltonian Hq Hp ∘ bqMap 0 0 Φ Φ Vbarq Vbarp) yRed
        (galerkinBQRomVec (sepQuadHamiltonian Hq Hp) 0 0 Φ Vbarq Vbarp yRed) ≠ 0 ∧
      ∀ yTraj : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
        yTraj 0 = yRed →
        (∀ t, HasDerivAt yTraj
          (galerkinBQRomVec (sepQuadHamiltonian Hq Hp) 0 0 Φ Vbarq Vbarp (yTraj t)) t) →
        ∃ t, sepQuadHamiltonian Hq Hp (bqMap 0 0 Φ Φ Vbarq Vbarp (yTraj t)) ≠
          sepQuadHamiltonian Hq Hp (bqMap 0 0 Φ Φ Vbarq Vbarp (yTraj 0)) := by
  let Hq : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let idx₀ : TauCeti.upperTriangle 1 := ⟨(0, 0), le_rfl⟩
  let Vbar : Matrix (Fin 2) (TauCeti.upperTriangle 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let qRed : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let pRed : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 2
  let yRed : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := pairQP qRed pRed
  have hIdxUnique : ∀ idx : TauCeti.upperTriangle 1, idx = idx₀ := by
    intro idx
    exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  have hSum1 : ∀ f : TauCeti.upperTriangle 1 → ℝ, (∑ idx, f idx) = f idx₀ := fun f ↦
    Finset.sum_eq_single idx₀ (fun idx _ hne ↦ False.elim (hne (hIdxUnique idx)))
      (fun hAbs ↦ False.elim (hAbs (Finset.mem_univ idx₀)))
  have hHqSymm : Hq.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hq]
  have hΦ : Φᵀ * Φ = 1 := by
    ext i j
    fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have hVbarNe : Vbar ≠ 0 := by
    intro hZero
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M 1 idx₀) hZero
    simp [Vbar] at hEntry
  have hOrth : Φᵀ * Vbar = 0 := by
    ext j idx
    fin_cases j
    simp [Φ, Vbar, Matrix.mul_apply]
  have hHqbarNe : bqHqbar Hq Φ Vbar ≠ 0 := by
    intro hZero
    have hEntry := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 idx₀) hZero
    simp [bqHqbar_def, Hq, Φ, Vbar, Matrix.mul_apply, Fin.sum_univ_two] at hEntry
  let H := sepQuadHamiltonian Hq Hq
  let Γ := bqMap 0 0 Φ Φ Vbar Vbar
  let w := galerkinBQRomVec H 0 0 Φ Vbar Vbar yRed
  have hDiffH : Differentiable ℝ H :=
    (contDiff_sepQuadHamiltonian Hq Hq).differentiable (by simp)
  have hDrift := fderiv_comp_bqMap_galerkinBQRomVec 0 0 Φ Vbar Vbar (hDiffH (Γ yRed))
  dsimp only at hDrift
  have hVal : fderiv ℝ (H ∘ Γ) yRed w = -72 := by
    rw [hDrift]
    simp only [H, yRed, bqMap_pairQP, fstQ_pairQP, sndP_pairQP,
      gradient_sepQuadHamiltonian hHqSymm hHqSymm, matCLM_fromBlocks_pairQP,
      matCLM_zero, zero_apply, add_zero, zero_add]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, quadApproxMap_def,
      PiLp.add_apply, PiLp.zero_apply, matCLM_apply, mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, kronDerivMatrix_apply, nonRedundantKron_ofLp,
      Fin.sum_univ_one, Fin.sum_univ_two, hSum1, Hq, Φ, Vbar, qRed, pRed, idx₀, Matrix.of_apply]
    norm_num
  have hNeZero : fderiv ℝ (H ∘ Γ) yRed w ≠ 0 := by
    rw [hVal]
    norm_num
  refine ⟨Hq, Hq, Φ, Vbar, Vbar, yRed, hHqSymm, hHqSymm, hΦ, hVbarNe, hVbarNe,
    hOrth, hOrth, hHqbarNe, hHqbarNe, hNeZero, ?_⟩
  intro yTraj hy0 hyDeriv
  by_contra hConst
  push Not at hConst
  have hCompDiff : DifferentiableAt ℝ (H ∘ Γ) (yTraj 0) :=
    (hDiffH (Γ (yTraj 0))).comp (yTraj 0) (differentiable_bqMap 0 0 Φ Φ Vbar Vbar (yTraj 0))
  have hyAt0 : HasDerivAt yTraj w 0 := by simpa [hy0, w, H] using hyDeriv 0
  have hTrajDeriv : HasDerivAt ((H ∘ Γ) ∘ yTraj) (fderiv ℝ (H ∘ Γ) yRed w) 0 := by
    simpa [hy0] using hCompDiff.hasFDerivAt.comp_hasDerivAt 0 hyAt0
  have hZeroDeriv : HasDerivAt ((H ∘ Γ) ∘ yTraj) 0 0 := by
    have hEqConst : (H ∘ Γ) ∘ yTraj = fun _ : ℝ ↦ H (Γ (yTraj 0)) := by
      funext t
      exact hConst t
    rw [hEqConst]
    exact hasDerivAt_const 0 (H (Γ (yTraj 0)))
  exact hNeZero (hTrajDeriv.unique hZeroDeriv)

end GalerkinBQROM

end Papers.arxiv_2305_15490
