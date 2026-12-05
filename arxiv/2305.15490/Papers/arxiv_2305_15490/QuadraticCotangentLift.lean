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

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Quadratic Manifold Cotangent Lift and Symplectic Manifold Galerkin Projection

This module formalizes the quadratic manifold cotangent lift (QMCL) state approximation, its
equivalence with the manifold cotangent lift (MCL), and the symplectic manifold Galerkin (SMG)
reduced-order model from Section 3.3 of Sharma, Mu, Buchfink, Geelen, Glas, and Kramer
(`arXiv:2305.15490`, `arXiv:2305.15490v2`) under standard Lean axioms:

1. **Quadratic manifold cotangent lift (QMCL) embedding**: the quadratic position lifting
   `qmclPos`, symmetric positive-definite reduced metric matrix `qmclMetricMatrix`, auxiliary
   reduced vector `qmclVRed`, momentum lift `qmclMomentum`, and full phase-space map `qmclMap`.
2. **QMCL as a special case of MCL**: full-column-rank immersion property `isImmersion_qmclPos`,
   identity `qmclMap_eq_mclMap` identifying `qmclMap` with `mclMap`, and immediate corollaries for
   `C¹` regularity (`contDiff_qmclMap`), symplecticity (`isSymplecticMap_qmclMap`), global
   injectivity (`qmclMap_injective`), and recovery of the linear cotangent lift when `Vqbar = 0`
   (`qmclMap_zero_quad_eq_lslMap`).
3. **Symplectic manifold Galerkin (SMG) projection and canonical Hamiltonian ROM**: the SMG
   residual-orthogonality condition `IsSMGProjected`, equivalence with the canonical reduced
   Hamiltonian ODE `deriv yRed t = canonicalHamVec (H ∘ Γ) (yRed t)` for arbitrary differentiable
   symplectic maps (`smg_projection_iff_canonicalHam`) and for `qmclMap`
   (`smg_qmcl_iff_canonicalHam`), and exact FOM energy conservation along SMG-QMCL trajectories
   (`smg_qmcl_conserves_hamiltonian`).

Offline–online separable operator projections (Section 3.3, Remark 2 and Algorithm 2) and Lyapunov
stability transfer (Section 3.3, Proposition 2) are formalized in the companion modules
`OfflineSeparableROM.lean` and `LyapunovStability.lean`.

## Main declarations

- `Papers.«arxiv-2305.15490».qmclPos`, `Papers.«arxiv-2305.15490».qmclMetricMatrix`,
  `Papers.«arxiv-2305.15490».posDef_qmclMetricMatrix`,
  `Papers.«arxiv-2305.15490».jacobian_gram_qmclPos`, `Papers.«arxiv-2305.15490».qmclVRed`,
  `Papers.«arxiv-2305.15490».qmclMomentum`, `Papers.«arxiv-2305.15490».qmclMap`
- `Papers.«arxiv-2305.15490».isImmersion_qmclPos`, `Papers.«arxiv-2305.15490».qmclMap_eq_mclMap`,
  `Papers.«arxiv-2305.15490».contDiff_qmclMap`,
  `Papers.«arxiv-2305.15490».isSymplecticMap_qmclMap`,
  `Papers.«arxiv-2305.15490».qmclMap_injective`,
  `Papers.«arxiv-2305.15490».qmclMap_zero_quad_eq_lslMap`
- `Papers.«arxiv-2305.15490».IsSMGProjected`,
  `Papers.«arxiv-2305.15490».smg_projection_iff_canonicalHam`,
  `Papers.«arxiv-2305.15490».qmclReducedHamiltonian`,
  `Papers.«arxiv-2305.15490».smg_qmcl_iff_canonicalHam`,
  `Papers.«arxiv-2305.15490».smg_qmcl_conserves_hamiltonian`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`), Section 3.3
  (`\label{sec:symp_quad_jacobian}`, lines 434–504 and 820–840):
  - `\label{eq:bqgammaQMCL}`, `\label{eq:bqgammaQMCL_emb_matrices}`, `\label{eq:quad_mnf_co_tan}`,
    `\label{eq:sympl_map}`: `qmclPos`, `qmclMetricMatrix`, `posDef_qmclMetricMatrix`,
    `isUnit_qmclMetricMatrix`, `jacobian_gram_qmclPos`, `qmclVRed`, `qmclMomentum`, `qmclMap`.
  - Proposition 4 (lines 820–838) and corollaries (lines 465–470): `isImmersion_qmclPos`,
    `contDiff_qmclPos`, `qmclMomentum_eq_mclMomentum`, `qmclMap_eq_mclMap`, `contDiff_qmclMap`,
    `isSymplecticMap_qmclMap`, `qmclMap_injective`, `qmclMap_zero_quad_eq_lslMap`.
  - Definition 1 (`\label{eq:smg_proj_mor_residual}`) and Proposition 1
    (`\label{eq:jac_based_nonlin_Ham}`, lines 472–504): `IsSMGProjected`, `smg_rom_chain`,
    `smg_projection_iff_canonicalHam`, `qmclReducedHamiltonian`, `contDiff_qmclReducedHamiltonian`,
    `smg_qmcl_iff_canonicalHam`, `smg_qmcl_conserves_hamiltonian`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix

/-! ### 1. Quadratic manifold cotangent lift (QMCL) state approximation -/

section QMCLEmbedding

/-- Generalized position component `γ_q^QMCL(q̃) := q_ref + V_q q̃ + V̄_q (q̃ ⊗ q̃)` of the
quadratic manifold cotangent lift. -/
noncomputable def qmclPos {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  quadApproxMap qRef Vq Vqbar qRed

theorem qmclPos_def {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclPos qRef Vq Vqbar qRed = quadApproxMap qRef Vq Vqbar qRed := rfl

@[simp, grind =]
theorem qmclPos_zero {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclPos qRef Vq Vqbar 0 = qRef :=
  quadApproxMap_zero qRef Vq Vqbar

/-- Smoothness (`ContDiff ℝ ⊤`) of the QMCL position mapping `qmclPos qRef Vq Vqbar`. -/
theorem contDiff_top_qmclPos {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (qmclPos qRef Vq Vqbar) :=
  contDiff_quadApproxMap qRef Vq Vqbar

/-- `C²` smoothness of the QMCL position mapping `qmclPos qRef Vq Vqbar`. -/
theorem contDiff_qmclPos {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ 2 (qmclPos qRef Vq Vqbar) :=
  (contDiff_top_qmclPos qRef Vq Vqbar).of_le (by simp)

/-- Explicit Jacobian matrix `D γ_q^QMCL|_{q̃} = V_q + V̄_q B(q̃)` of `qmclPos`. -/
@[simp]
theorem jacobianMatrix_qmclPos {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    jacobianMatrix (qmclPos qRef Vq Vqbar) qRed = Vq + Vqbar * kronDerivMatrix qRed :=
  jacobianMatrix_quadApproxMap qRef Vq Vqbar qRed

/-- Reduced `r × r` Riemannian metric (Jacobian Gram) matrix
`I_r + B(q̃)ᵀ V̄_qᵀ V̄_q B(q̃)` of the quadratic manifold cotangent lift. -/
def qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  1 + (kronDerivMatrix qRed)ᵀ * Vqbarᵀ * Vqbar * kronDerivMatrix qRed

theorem qmclMetricMatrix_def {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclMetricMatrix Vqbar qRed =
      1 + (kronDerivMatrix qRed)ᵀ * Vqbarᵀ * Vqbar * kronDerivMatrix qRed := rfl

@[simp]
theorem qmclMetricMatrix_zero_quad {n r : ℕ} (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclMetricMatrix (0 : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) qRed = 1 := by
  simp [qmclMetricMatrix_def]

@[simp]
theorem qmclMetricMatrix_zero_state {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclMetricMatrix Vqbar 0 = 1 := by
  simp [qmclMetricMatrix_def]

/-- Symmetry `(qmclMetricMatrix Vqbar qRed)ᵀ = qmclMetricMatrix Vqbar qRed` for all `Vqbar` and
`qRed`. -/
theorem isSymm_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    (qmclMetricMatrix Vqbar qRed).IsSymm := by
  rw [Matrix.IsSymm, qmclMetricMatrix_def]
  simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]

/-- For all `Vqbar` and `qRed`, `qmclMetricMatrix Vqbar qRed` is symmetric positive definite. -/
theorem posDef_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    (qmclMetricMatrix Vqbar qRed).PosDef := by
  let A : Matrix (Fin n) (Fin r) ℝ := Vqbar * kronDerivMatrix qRed
  have hEq : qmclMetricMatrix Vqbar qRed = 1 + Aᵀ * A := by
    simp only [qmclMetricMatrix_def, A, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hEq]
  have hHerm : (1 + Aᵀ * A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm, Matrix.transpose_add])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hSplit : star x ⬝ᵥ ((1 + Aᵀ * A) *ᵥ x) = x ⬝ᵥ x + (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [star_trivial, add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  rw [hSplit]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hPos : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hNonneg : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact add_pos_of_pos_of_nonneg hPos hNonneg

/-- Unconditional invertibility (`IsUnit`) of `qmclMetricMatrix Vqbar qRed`. -/
theorem isUnit_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    IsUnit (qmclMetricMatrix Vqbar qRed) :=
  (posDef_qmclMetricMatrix Vqbar qRed).isUnit

/-- Right-inverse identity for `qmclMetricMatrix Vqbar qRed`. -/
@[simp]
theorem qmclMetricMatrix_mul_inv {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclMetricMatrix Vqbar qRed * (qmclMetricMatrix Vqbar qRed)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_qmclMetricMatrix Vqbar qRed).map Matrix.detMonoidHom)

/-- Left-inverse identity for `qmclMetricMatrix Vqbar qRed`. -/
@[simp]
theorem inv_mul_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    (qmclMetricMatrix Vqbar qRed)⁻¹ * qmclMetricMatrix Vqbar qRed = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_qmclMetricMatrix Vqbar qRed).map Matrix.detMonoidHom)

/-- Under orthonormal columns `V_qᵀ V_q = I_r` and column-space orthogonality `V_qᵀ V̄_q = 0`, the
Jacobian Gram matrix `(D γ_q^QMCL|_{q̃})ᵀ (D γ_q^QMCL|_{q̃})` simplifies to
`qmclMetricMatrix Vqbar qRed`. -/
theorem jacobian_gram_qmclPos {n r : ℕ} (qRef : EuclideanSpace ℝ (Fin n))
    {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    (jacobianMatrix (qmclPos qRef Vq Vqbar) qRed)ᵀ *
        jacobianMatrix (qmclPos qRef Vq Vqbar) qRed =
      qmclMetricMatrix Vqbar qRed := by
  let B := kronDerivMatrix qRed
  have hOrthT : Vqbarᵀ * Vq = 0 := by
    rw [← transpose_transpose Vq, ← Matrix.transpose_mul, hOrth, transpose_zero]
  rw [jacobianMatrix_qmclPos, qmclMetricMatrix_def]
  calc
    (Vq + Vqbar * B)ᵀ * (Vq + Vqbar * B)
      = (Vqᵀ + Bᵀ * Vqbarᵀ) * (Vq + Vqbar * B) := by rw [Matrix.transpose_add, Matrix.transpose_mul]
    _ = Vqᵀ * Vq + (Vqᵀ * Vqbar) * B + Bᵀ * (Vqbarᵀ * Vq) + Bᵀ * Vqbarᵀ * Vqbar * B := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
    _ = 1 + Bᵀ * Vqbarᵀ * Vqbar * B := by
          rw [hVq, hOrth, hOrthT, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]

/-- Auxiliary reduced vector `ṽ(q̃, p̃) := (I_r + B(q̃)ᵀ V̄_qᵀ V̄_q B(q̃))⁻¹ p̃ ∈ ℝ^r`. -/
noncomputable def qmclVRed {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  matCLM (qmclMetricMatrix Vqbar qRed)⁻¹ pRed

theorem qmclVRed_def {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    qmclVRed Vqbar qRed pRed = matCLM (qmclMetricMatrix Vqbar qRed)⁻¹ pRed := rfl

@[simp]
theorem qmclVRed_zero_right {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclVRed Vqbar qRed 0 = 0 := by
  simp [qmclVRed_def]

@[simp]
theorem qmclVRed_zero_quad {n r : ℕ} (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    qmclVRed (0 : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) qRed pRed = pRed := by
  simp [qmclVRed_def]

/-- Generalized momentum component `Γ_p^QMCL(q̃, p̃) := p_ref + (V_q + V̄_q B(q̃)) ṽ(q̃, p̃)` of
the quadratic manifold cotangent lift. -/
noncomputable def qmclMomentum {n r : ℕ}
    (pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin n) :=
  pRef + matCLM (Vq + Vqbar * kronDerivMatrix qRed) (qmclVRed Vqbar qRed pRed)

theorem qmclMomentum_def {n r : ℕ}
    (pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    qmclMomentum pRef Vq Vqbar qRed pRed =
      pRef + matCLM (Vq + Vqbar * kronDerivMatrix qRed) (qmclVRed Vqbar qRed pRed) := rfl

@[simp]
theorem qmclMomentum_zero_right {n r : ℕ}
    (pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    qmclMomentum pRef Vq Vqbar qRed 0 = pRef := by
  simp [qmclMomentum_def]

/-- Full phase-space quadratic manifold cotangent lift (QMCL) approximation mapping
`Γ_QMCL(q̃, p̃) = (γ_q^QMCL(q̃), Γ_p^QMCL(q̃, p̃))` from `ℝ^{2r}` into `ℝ^{2n}`. -/
noncomputable def qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  pairQP (qmclPos qRef Vq Vqbar (fstQ r yRed))
    (qmclMomentum pRef Vq Vqbar (fstQ r yRed) (sndP r yRed))

theorem qmclMap_def {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclMap qRef pRef Vq Vqbar yRed =
      pairQP (qmclPos qRef Vq Vqbar (fstQ r yRed))
        (qmclMomentum pRef Vq Vqbar (fstQ r yRed) (sndP r yRed)) := rfl

@[simp, grind =]
theorem qmclMap_pairQP {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    qmclMap qRef pRef Vq Vqbar (pairQP qRed pRed) =
      pairQP (qmclPos qRef Vq Vqbar qRed) (qmclMomentum pRef Vq Vqbar qRed pRed) := by
  simp [qmclMap_def]

@[simp, grind =]
theorem fstQ_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    fstQ n (qmclMap qRef pRef Vq Vqbar yRed) = qmclPos qRef Vq Vqbar (fstQ r yRed) := by
  simp [qmclMap_def]

@[simp, grind =]
theorem sndP_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    sndP n (qmclMap qRef pRef Vq Vqbar yRed) =
      qmclMomentum pRef Vq Vqbar (fstQ r yRed) (sndP r yRed) := by
  simp [qmclMap_def]

@[simp]
theorem qmclMap_zero {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclMap qRef pRef Vq Vqbar 0 = pairQP qRef pRef := by
  rw [← pairQP_zero r, qmclMap_pairQP, qmclPos_zero, qmclMomentum_zero_right]

end QMCLEmbedding

/-! ### 2. QMCL as a special case of MCL, regularity, and symplecticity -/

section QMCLAsMCL

/-- Under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, `V_qᵀ` is a constant left inverse of
`D γ_q^QMCL|_{q̃}`. -/
theorem transpose_mul_jacobianMatrix_qmclPos {n r : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    Vqᵀ * jacobianMatrix (qmclPos qRef Vq Vqbar) qRed = 1 :=
  transpose_mul_jacobianMatrix_quadApproxMap qRef hVq hOrth qRed

/-- Under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, the quadratic position mapping
`qmclPos qRef Vq Vqbar` is an immersion (`C¹` with full column rank `r` at every reduced position
`q̃ ∈ ℝ^r`), established via the left-inverse identity `V_qᵀ D γ_q^QMCL|_{q̃} = I_r`. -/
theorem isImmersion_qmclPos {n r : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    IsImmersion (qmclPos qRef Vq Vqbar) := by
  rw [isImmersion_iff]
  refine ⟨(contDiff_top_qmclPos qRef Vq Vqbar).of_le (by simp), fun qRed ↦ ?_⟩
  let J := jacobianMatrix (qmclPos qRef Vq Vqbar) qRed
  have hLeftInv : Vqᵀ * J = 1 := transpose_mul_jacobianMatrix_qmclPos qRef hVq hOrth qRed
  have hInj : Function.Injective J.mulVec := by
    intro u v huv
    have hMul := congrArg (Vqᵀ).mulVec huv
    rwa [mulVec_mulVec, mulVec_mulVec, hLeftInv, one_mulVec, one_mulVec] at hMul
  have hRank := (Matrix.rank_eq_card_iff_mulVec_injective J).mpr hInj
  simpa [J] using hRank

/-- Explicit Moore–Penrose pseudoinverse of `D γ_q^QMCL|_{q̃}` when `V_qᵀ V_q = I_r` and
`V_qᵀ V̄_q = 0`. -/
theorem pinv_jacobian_qmclPos {n r : ℕ}
    (qRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (qRed : EuclideanSpace ℝ (Fin r)) :
    (jacobianMatrix (qmclPos qRef Vq Vqbar) qRed).pinv =
      (qmclMetricMatrix Vqbar qRed)⁻¹ * (Vq + Vqbar * kronDerivMatrix qRed)ᵀ := by
  rw [pinv_jacobian_eq_of_isImmersion (isImmersion_qmclPos qRef hVq hOrth) qRed,
    jacobian_gram_qmclPos qRef hVq hOrth qRed, jacobianMatrix_qmclPos]

/-- Under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, the QMCL momentum lift coincides with the general
MCL momentum lift `mclMomentum (qmclPos qRef Vq Vqbar) pRef`. -/
theorem qmclMomentum_eq_mclMomentum {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (qRed pRed : EuclideanSpace ℝ (Fin r)) :
    qmclMomentum pRef Vq Vqbar qRed pRed =
      mclMomentum (qmclPos qRef Vq Vqbar) pRef qRed pRed := by
  have hInvSymm : ((qmclMetricMatrix Vqbar qRed)⁻¹)ᵀ = (qmclMetricMatrix Vqbar qRed)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_qmclMetricMatrix Vqbar qRed).eq]
  rw [mclMomentum_def, pinv_jacobian_qmclPos qRef hVq hOrth qRed, Matrix.transpose_mul,
    transpose_transpose, hInvSymm, matCLM_mul_apply, ← qmclVRed_def, ← qmclMomentum_def]

/-- **QMCL as a special case of MCL**: under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`, the quadratic
manifold cotangent lift `qmclMap qRef pRef Vq Vqbar` coincides identically with the manifold
cotangent lift `mclMap (qmclPos qRef Vq Vqbar) pRef`. -/
theorem qmclMap_eq_mclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    qmclMap qRef pRef Vq Vqbar = mclMap (qmclPos qRef Vq Vqbar) pRef := by
  funext yRed
  rw [qmclMap_def, mclMap_def, qmclMomentum_eq_mclMomentum qRef pRef hVq hOrth]

/-- Continuous differentiability (`C¹`) of `qmclMap qRef pRef Vq Vqbar` deduced from its MCL
representation under `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`. -/
theorem contDiff_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    ContDiff ℝ 1 (qmclMap qRef pRef Vq Vqbar) := by
  rw [qmclMap_eq_mclMap qRef pRef hVq hOrth]
  exact contDiff_mclMap (contDiff_qmclPos qRef Vq Vqbar) (isImmersion_qmclPos qRef hVq hOrth) pRef

/-- Fréchet differentiability of `qmclMap qRef pRef Vq Vqbar` under `V_qᵀ V_q = I_r` and
`V_qᵀ V̄_q = 0`. -/
theorem differentiable_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    Differentiable ℝ (qmclMap qRef pRef Vq Vqbar) :=
  (contDiff_qmclMap qRef pRef hVq hOrth).differentiable one_ne_zero

/-- Symplecticity `(D Γ_QMCL|_{ỹ})ᵀ J_{2n} (D Γ_QMCL|_{ỹ}) = J_{2r}` of `qmclMap` at every
reduced state `ỹ ∈ ℝ^{2r}` whenever `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`. -/
theorem isSymplecticMap_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    IsSymplecticMap (qmclMap qRef pRef Vq Vqbar) := by
  rw [qmclMap_eq_mclMap qRef pRef hVq hOrth]
  exact isSymplecticMap_mclMap (contDiff_qmclPos qRef Vq Vqbar)
    (isImmersion_qmclPos qRef hVq hOrth) pRef

/-- Global injectivity of `qmclMap qRef pRef Vq Vqbar` on `ℝ^{2r}` when `V_qᵀ V_q = I_r` and
`V_qᵀ V̄_q = 0`. -/
theorem qmclMap_injective {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    Function.Injective (qmclMap qRef pRef Vq Vqbar) := by
  rw [qmclMap_eq_mclMap qRef pRef hVq hOrth]
  exact mclMap_injective_of_injective (isImmersion_qmclPos qRef hVq hOrth)
    (quadApproxMap_injective qRef hVq hOrth) pRef

/-- When the quadratic basis matrix vanishes (`Vqbar = 0`), `qmclMap qRef pRef Vq 0` reduces
identically to the linear symplectic cotangent lift `lslMap (pairQP qRef pRef)
(cotangentLiftBasis Vq)`. -/
theorem qmclMap_zero_quad_eq_lslMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclMap qRef pRef Vq 0 = lslMap (pairQP qRef pRef) (cotangentLiftBasis Vq) := by
  funext yRed
  have hy : yRed = pairQP (fstQ r yRed) (sndP r yRed) := (pairQP_fstQ_sndP yRed).symm
  rw [hy, qmclMap_pairQP, qmclPos_def, quadApproxMap_def, qmclMomentum_def, qmclVRed_zero_quad]
  simp only [matCLM_zero, zero_apply, add_zero, Matrix.zero_mul]
  change pairQP (qRef + matCLM Vq (fstQ r yRed)) (pRef + matCLM Vq (sndP r yRed)) =
    pairQP qRef pRef + matCLM (cotangentLiftBasis Vq) (pairQP (fstQ r yRed) (sndP r yRed))
  rw [cotangentLiftBasis_def, matCLM_fromBlocks_pairQP]
  simp [pairQP_add]

end QMCLAsMCL

/-! ### 3. Symplectic manifold Galerkin (SMG) projection and canonical Hamiltonian ROM -/

section SMGProjection

/-- Symplectic manifold Galerkin (SMG) projection condition requiring that the symplectic inverse of
the Jacobian of `Γ` annihilates the model-reduction residual `(D Γ|_{ỹ(t)})⁺ r(t) = 0` at every
time `t ∈ ℝ`. -/
def IsSMGProjected {n r : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) : Prop :=
  ∀ t, matCLM (symplecticInv (jacobianMatrix Γ (yRed t))) (morResidual Γ H yRed t) = 0

theorem isSMGProjected_def {n r : ℕ}
    (Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    IsSMGProjected Γ H yRed ↔
      ∀ t, matCLM (symplecticInv (jacobianMatrix Γ (yRed t))) (morResidual Γ H yRed t) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSMGProjected_iff {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)} :
    IsSMGProjected Γ H yRed ↔
      ∀ t, matCLM (symplecticInv (jacobianMatrix Γ (yRed t))) (morResidual Γ H yRed t) = 0 :=
  Iff.rfl

/-- Two-step symplectic intertwining and gradient chain-rule identity transforming
`(D Γ|_{ỹ})⁺ J_{2n} ∇_y H(Γ(ỹ))` into the canonical reduced Hamiltonian vector field
`J_{2r} ∇_{ỹ} (H ∘ Γ)(ỹ)`. -/
theorem smg_rom_chain {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hΓ : DifferentiableAt ℝ Γ yRed) (hH : DifferentiableAt ℝ H (Γ yRed)) :
    matCLM (symplecticInv (jacobianMatrix Γ yRed)) (canonicalHamVec H (Γ yRed)) =
        matCLM (canonicalJ r * (jacobianMatrix Γ yRed)ᵀ) (gradient H (Γ yRed)) ∧
      matCLM (canonicalJ r * (jacobianMatrix Γ yRed)ᵀ) (gradient H (Γ yRed)) =
        canonicalHamVec (H ∘ Γ) yRed := by
  refine ⟨?_, ?_⟩
  · rw [canonicalHamVec_def, ← matCLM_mul_apply, symplecticInv_mul_canonicalJ]
  · rw [canonicalHamVec_def, gradient_comp_eq_matCLM_transpose_jacobian hH hΓ, matCLM_mul_apply]

/-- **General SMG projection theorem**: for any differentiable symplectic map `Γ : ℝ^{2r} → ℝ^{2n}`,
differentiable FOM Hamiltonian `H`, and differentiable reduced curve `yRed : ℝ → ℝ^{2r}`, the SMG
projection condition `IsSMGProjected Γ H yRed` is equivalent to the `2r`-dimensional canonical
Hamiltonian ODE `deriv yRed t = canonicalHamVec (H ∘ Γ) (yRed t)` for all `t`. -/
theorem smg_projection_iff_canonicalHam {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hDiff : Differentiable ℝ Γ) (hSymp : IsSymplecticMap Γ)
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed) :
    IsSMGProjected Γ H yRed ↔ ∀ t, deriv yRed t = canonicalHamVec (H ∘ Γ) (yRed t) := by
  rw [isSMGProjected_iff]
  refine forall_congr' fun t ↦ ?_
  rw [morResidual_eq_jacobian_sub H (hDiff (yRed t)) (hy t), map_sub, ← matCLM_mul_apply,
    hSymp.symplecticInv_mul_self (yRed t), matCLM_one, ContinuousLinearMap.id_apply]
  obtain ⟨h1, h2⟩ := smg_rom_chain (hDiff (yRed t)) (hH (Γ (yRed t)))
  rw [h1, h2, sub_eq_zero]

/-- Exact conservation `H(Γ(yRed(t))) = H(Γ(yRed(0)))` of the FOM Hamiltonian along any
differentiable trajectory satisfying the SMG projection for a differentiable symplectic map `Γ`. -/
theorem smg_conserves_hamiltonian {n r : ℕ}
    {Γ : EuclideanSpace ℝ (Fin r ⊕ Fin r) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hDiff : Differentiable ℝ Γ) (hSymp : IsSymplecticMap Γ)
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed)
    (hSMG : IsSMGProjected Γ H yRed) (t : ℝ) :
    H (Γ (yRed t)) = H (Γ (yRed 0)) := by
  have hODE := (smg_projection_iff_canonicalHam hDiff hSymp hH hy).mp hSMG
  have hDeriv : ∀ s, HasDerivAt yRed (canonicalHamVec (H ∘ Γ) (yRed s)) s := fun s ↦ by
    rw [← hODE s]
    exact (hy s).hasDerivAt
  exact hamiltonian_conserved_of_canonical (hH.comp hDiff) hDeriv t

/-- Reduced QMCL Hamiltonian `H̃(ỹ) := H(Γ_QMCL(ỹ))` on `ℝ^{2r}`. -/
noncomputable def qmclReducedHamiltonian {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) → ℝ :=
  H ∘ qmclMap qRef pRef Vq Vqbar

theorem qmclReducedHamiltonian_def {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclReducedHamiltonian H qRef pRef Vq Vqbar = H ∘ qmclMap qRef pRef Vq Vqbar := rfl

@[simp, grind =]
theorem qmclReducedHamiltonian_apply {n r : ℕ}
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclReducedHamiltonian H qRef pRef Vq Vqbar yRed = H (qmclMap qRef pRef Vq Vqbar yRed) := rfl

/-- `C¹` smoothness of `qmclReducedHamiltonian H qRef pRef Vq Vqbar` when `H` is `C¹`,
`V_qᵀ V_q = I_r`, and `V_qᵀ V̄_q = 0`. -/
theorem contDiff_qmclReducedHamiltonian {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hH : ContDiff ℝ 1 H) (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) :
    ContDiff ℝ 1 (qmclReducedHamiltonian H qRef pRef Vq Vqbar) :=
  hH.comp (contDiff_qmclMap qRef pRef hVq hOrth)

/-- **Canonical Hamiltonian structure of the SMG-QMCL-ROM**: under `V_qᵀ V_q = I_r` and
`V_qᵀ V̄_q = 0`, the SMG projection of a canonical Hamiltonian system with `qmclMap` is equivalent
to the canonical reduced Hamiltonian system `deriv yRed t = canonicalHamVec H̃ (yRed t)` with
`H̃ = qmclReducedHamiltonian H qRef pRef Vq Vqbar`. -/
theorem smg_qmcl_iff_canonicalHam {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed) :
    IsSMGProjected (qmclMap qRef pRef Vq Vqbar) H yRed ↔
      ∀ t, deriv yRed t =
        canonicalHamVec (qmclReducedHamiltonian H qRef pRef Vq Vqbar) (yRed t) :=
  smg_projection_iff_canonicalHam (differentiable_qmclMap qRef pRef hVq hOrth)
    (isSymplecticMap_qmclMap qRef pRef hVq hOrth) hH hy

/-- Every differentiable solution `yRed` of the SMG-QMCL-ROM conserves the full-order Hamiltonian
`H (qmclMap qRef pRef Vq Vqbar (yRed t)) = H (qmclMap qRef pRef Vq Vqbar (yRed 0))` for all `t`. -/
theorem smg_qmcl_conserves_hamiltonian {n r : ℕ}
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0)
    (hH : Differentiable ℝ H) (hy : Differentiable ℝ yRed)
    (hSMG : IsSMGProjected (qmclMap qRef pRef Vq Vqbar) H yRed) (t : ℝ) :
    H (qmclMap qRef pRef Vq Vqbar (yRed t)) = H (qmclMap qRef pRef Vq Vqbar (yRed 0)) :=
  smg_conserves_hamiltonian (differentiable_qmclMap qRef pRef hVq hOrth)
    (isSymplecticMap_qmclMap qRef pRef hVq hOrth) hH hy hSMG t

end SMGProjection

end Papers.arxiv_2305_15490
