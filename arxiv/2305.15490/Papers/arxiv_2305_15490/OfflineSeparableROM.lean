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
public import Papers.arxiv_2305_15490.QuadraticCotangentLift
public import Papers.arxiv_2305_15490.QuadraticManifold

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Offline–Online Separable SMG-QMCL-ROM and Offline Basis Learning

This module formalizes the offline–online separable formulation of the symplectic manifold Galerkin
quadratic manifold cotangent lift reduced-order model (SMG-QMCL-ROM) for linear separable canonical
Hamiltonian systems and the complete offline training algorithm from Section 3.3 of Sharma, Mu,
Buchfink, Geelen, Glas, and Kramer (`arXiv:2305.15490`, `arXiv:2305.15490v2`), verified
under standard Lean axioms:

1. **Offline–online decomposition of `qmclMap`, `C^∞` regularity, and Jacobian splitting**:
   block-diagonal basis matrices `qmclBlockV` (`V ∈ ℝ^{2n × 2r}`) and `qmclBlockVbar`
   (`V̄ ∈ ℝ^{2n × r(r+1)}`), low-dimensional nonlinear coefficient maps `qmclCoeffV` (`y_V`) and
   `qmclCoeffVbar` (`y_{V̄}`), exact state splitting `qmclMap_eq_offline_decomp`, unconditional
   `C^∞` smoothness of `qmclMetricMatrix`, its inverse, `qmclCoeffV`, `qmclCoeffVbar`, and
   `qmclMap` (`contDiff_top_qmclMap`), and exact Jacobian splitting
   `jacobianMatrix_qmclMap_eq_offline_decomp`.
2. **Precomputed reduced Hamiltonian operators and separable SMG-QMCL-ROM**:
   offline projected operators `qmclHVYref`, `qmclHVV`, `qmclHVVbar`, `qmclHVbarYref`, and
   `qmclHVbarVbar` of dimensions depending solely on `r`, block-diagonal expansions and symmetry
   identities (`transpose_qmclHVVbar`), the full-order Jacobian ROM vector field
   `canonicalHamVec_qmclReducedHamiltonian_sepQuad`, the `n`-independent offline–online separable
   vector field `canonicalHamVec_qmclReducedHamiltonian_offline_decomp`, and the dynamical
   equivalence `smg_qmcl_sepQuad_iff_offline_rom`.
3. **Offline learning phase for the SMG-QMCL-ROM**:
   cotangent-lift SVD basis extraction `exists_cotangentLift_basis_of_snapshots`, reduced position
   snapshot projection `qmclReducedPosSnapshots`, regularized least-squares quadratic basis learning
   `qmclLearnedQuadBasis`, and the end-to-end guarantee `smg_qmcl_offline_learning_and_rom`
   connecting snapshot-based basis construction (`Φᵀ Φ = I_r`, `Φᵀ V̄_q = 0`, unique global
   optimality of `V̄_q`), geometric embedding properties (`C^∞`, global injectivity,
   symplecticity), the offline–online separable reduced ODE, and exact conservation of the
   full-order separable Hamiltonian along every differentiable reduced trajectory.

## Main declarations

- `Papers.«arxiv-2305.15490».qmclBlockV`, `Papers.«arxiv-2305.15490».qmclBlockVbar`,
  `Papers.«arxiv-2305.15490».qmclCoeffV`, `Papers.«arxiv-2305.15490».qmclCoeffVbar`,
  `Papers.«arxiv-2305.15490».qmclMap_eq_offline_decomp`
- `Papers.«arxiv-2305.15490».contDiff_qmclMetricMatrix`,
  `Papers.«arxiv-2305.15490».contDiff_inv_qmclMetricMatrix`,
  `Papers.«arxiv-2305.15490».contDiff_qmclCoeffV`,
  `Papers.«arxiv-2305.15490».contDiff_qmclCoeffVbar`,
  `Papers.«arxiv-2305.15490».contDiff_top_qmclMap`,
  `Papers.«arxiv-2305.15490».jacobianMatrix_qmclMap_eq_offline_decomp`
- `Papers.«arxiv-2305.15490».qmclHVYref`, `Papers.«arxiv-2305.15490».qmclHVV`,
  `Papers.«arxiv-2305.15490».qmclHVVbar`, `Papers.«arxiv-2305.15490».qmclHVbarYref`,
  `Papers.«arxiv-2305.15490».qmclHVbarVbar`, `Papers.«arxiv-2305.15490».transpose_qmclHVVbar`
- `Papers.«arxiv-2305.15490».canonicalHamVec_qmclReducedHamiltonian_sepQuad`,
  `Papers.«arxiv-2305.15490».canonicalHamVec_qmclReducedHamiltonian_offline_decomp`,
  `Papers.«arxiv-2305.15490».smg_qmcl_sepQuad_iff_offline_rom`
- `Papers.«arxiv-2305.15490».exists_cotangentLift_basis_of_snapshots`,
  `Papers.«arxiv-2305.15490».qmclReducedPosSnapshots`,
  `Papers.«arxiv-2305.15490».qmclLearnedQuadBasis`,
  `Papers.«arxiv-2305.15490».smg_qmcl_offline_learning_and_rom`,
  `Papers.«arxiv-2305.15490».smg_qmcl_learned_rom`

## Source correspondence

- `main.tex` (`arXiv:2305.15490v2`), Section 3.3
  (`\label{sec:symp_quad_jacobian}`, Remark 2, lines 506–659) and Algorithm 2
  (`\label{alg:jacobian}`, lines 943–957):
  - `\label{eq:jac_based_lin_Ham}` (lines 508–518):
    `canonicalHamVec_qmclReducedHamiltonian_sepQuad`, `smg_qmcl_sepQuad_iff_jacobian_ode`.
  - Offline–online state and Jacobian splittings (lines 520–588):
    `card_upperTriangle_sum`, `finrank_qmclCoeffVbar_space`, `qmclBlockV`, `qmclBlockVbar`,
    `qmclCoeffV`, `qmclCoeffVbar`, `qmclMap_eq_offline_decomp`, `contDiff_qmclMetricMatrix`,
    `contDiff_inv_qmclMetricMatrix`, `contDiff_qmclCoeffV`, `contDiff_qmclCoeffVbar`,
    `differentiable_qmclCoeffV`, `differentiable_qmclCoeffVbar`, `contDiff_top_qmclMap`,
    `jacobianMatrix_qmclMap_eq_offline_decomp`.
  - `\label{eq:jac_based_proj_ops}` and `\label{eq:jac_based_lin_Ham_quad_gamma}` (lines 603–656):
    `qmclHVYref`, `qmclHVYref_eq_pairQP`, `qmclHVV`, `qmclHVV_eq_fromBlocks`, `isSymm_qmclHVV`,
    `qmclHVVbar`, `qmclHVVbar_eq_fromBlocks`, `transpose_qmclHVVbar`, `qmclHVbarYref`,
    `qmclHVbarVbar`, `qmclHVbarVbar_eq_fromBlocks`, `isSymm_qmclHVbarVbar`,
    `canonicalHamVec_qmclReducedHamiltonian_offline_decomp`, `smg_qmcl_sepQuad_iff_offline_rom`.
  - Algorithm 2 (`\label{alg:jacobian}`, lines 658–659 and 943–957):
    `exists_cotangentLift_basis_of_snapshots`, `qmclReducedPosSnapshots`, `qmclLearnedQuadBasis`,
    `transpose_mul_qmclLearnedQuadBasis`, `qmclLearnedQuadBasis_isUniqueMinimizer`,
    `smg_qmcl_offline_learning_and_rom`, `smg_qmcl_learned_rom`.

-/

@[expose] public section

namespace Papers.arxiv_2305_15490

open Matrix
open scoped ContDiff Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Offline–online decomposition of `qmclMap`, smoothness, and Jacobian splitting -/

section OfflineOnlineDecomposition

/-- Cardinality `r * (r + 1)` of the doubled upper-triangular index type
`TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r` indexing the quadratic columns of `V̄`. -/
theorem card_upperTriangle_sum (r : ℕ) :
    Fintype.card (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) = r * (r + 1) := by
  rw [Fintype.card_sum, TauCeti.card_upperTriangle]
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self r
  rw [hk]
  omega

/-- Dimension `r * (r + 1)` of the Euclidean space carrying the quadratic coefficient vector
`qmclCoeffVbar`. -/
theorem finrank_qmclCoeffVbar_space (r : ℕ) :
    Module.finrank ℝ
      (EuclideanSpace ℝ (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r)) = r * (r + 1) := by
  rw [finrank_euclideanSpace, card_upperTriangle_sum]

/-- Block-diagonal linear basis matrix `V = diag(V_q, V_q) ∈ ℝ^{2n × 2r}` in the offline–online
decomposition of `qmclMap`. -/
def qmclBlockV {n r : ℕ} (Vq : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin r ⊕ Fin r) ℝ :=
  cotangentLiftBasis Vq

theorem qmclBlockV_def {n r : ℕ} (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclBlockV Vq = cotangentLiftBasis Vq := rfl

/-- When `V_q` has orthonormal columns (`V_qᵀ V_q = I_r`), `qmclBlockV Vq` is a symplectic matrix
in `Sp(2r, ℝ^{2n})`. -/
theorem isSymplecticMatrix_qmclBlockV {n r : ℕ} {Vq : Matrix (Fin n) (Fin r) ℝ}
    (hVq : Vqᵀ * Vq = 1) :
    IsSymplecticMatrix (qmclBlockV Vq) := by
  rw [qmclBlockV_def]
  exact isSymplecticMatrix_cotangentLiftBasis hVq

/-- When `V_q` has orthonormal columns (`V_qᵀ V_q = I_r`), `qmclBlockV Vq` also has orthonormal
columns `Vᵀ V = I_{2r}`. -/
theorem transpose_mul_qmclBlockV {n r : ℕ} {Vq : Matrix (Fin n) (Fin r) ℝ}
    (hVq : Vqᵀ * Vq = 1) :
    (qmclBlockV Vq)ᵀ * qmclBlockV Vq = 1 := by
  rw [qmclBlockV_def]
  exact transpose_mul_cotangentLiftBasis hVq

/-- Block-diagonal quadratic basis matrix `V̄ = diag(V̄_q, V̄_q) ∈ ℝ^{2n × r(r+1)}` indexed by
`TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r`. -/
def qmclBlockVbar {n r : ℕ} (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Matrix (Fin n ⊕ Fin n) (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) ℝ :=
  Matrix.fromBlocks Vqbar 0 0 Vqbar

theorem qmclBlockVbar_def {n r : ℕ} (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclBlockVbar Vqbar = Matrix.fromBlocks Vqbar 0 0 Vqbar := rfl

@[simp]
theorem qmclBlockVbar_zero (n r : ℕ) :
    qmclBlockVbar (0 : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) = 0 := by
  simp [qmclBlockVbar_def]

/-- Column-space orthogonality `V_qᵀ V̄_q = 0` lifts to block orthogonality `Vᵀ V̄ = 0` between
`qmclBlockV Vq` and `qmclBlockVbar Vqbar`. -/
theorem transpose_qmclBlockV_mul_qmclBlockVbar {n r : ℕ}
    {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    (hOrth : Vqᵀ * Vqbar = 0) :
    (qmclBlockV Vq)ᵀ * qmclBlockVbar Vqbar = 0 := by
  rw [qmclBlockV_def, cotangentLiftBasis_def, qmclBlockVbar_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hOrth]

/-- Low-dimensional `2r`-vector nonlinear coefficient map `y_V(q̃, p̃) := (q̃, ṽ(q̃, p̃))`
multiplying `qmclBlockV Vq`. -/
noncomputable def qmclCoeffV {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  pairQP (fstQ r yRed) (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))

theorem qmclCoeffV_def {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclCoeffV Vqbar yRed =
      pairQP (fstQ r yRed) (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)) := rfl

@[simp, grind =]
theorem fstQ_qmclCoeffV {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    fstQ r (qmclCoeffV Vqbar yRed) = fstQ r yRed := by
  simp [qmclCoeffV_def]

@[simp, grind =]
theorem sndP_qmclCoeffV {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    sndP r (qmclCoeffV Vqbar yRed) = qmclVRed Vqbar (fstQ r yRed) (sndP r yRed) := by
  simp [qmclCoeffV_def]

@[simp]
theorem qmclCoeffV_zero {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclCoeffV Vqbar 0 = 0 := by
  simp [qmclCoeffV_def]

@[simp]
theorem qmclCoeffV_zero_quad {n r : ℕ} (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclCoeffV (0 : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) yRed = yRed := by
  simp [qmclCoeffV_def]

/-- Low-dimensional `r(r+1)`-vector nonlinear coefficient map
`y_{V̄}(q̃, p̃) := (q̃ ⊗ q̃, B(q̃) ṽ(q̃, p̃))` multiplying `qmclBlockVbar Vqbar`. -/
noncomputable def qmclCoeffVbar {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) :=
  WithLp.toLp 2 (Sum.elim
    (nonRedundantKron (fstQ r yRed)).ofLp
    (matCLM (kronDerivMatrix (fstQ r yRed))
      (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))).ofLp)

theorem qmclCoeffVbar_def {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclCoeffVbar Vqbar yRed =
      WithLp.toLp 2 (Sum.elim
        (nonRedundantKron (fstQ r yRed)).ofLp
        (matCLM (kronDerivMatrix (fstQ r yRed))
          (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))).ofLp) := rfl

@[simp, grind =]
theorem qmclCoeffVbar_ofLp_inl {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) (idx : TauCeti.upperTriangle r) :
    (qmclCoeffVbar Vqbar yRed).ofLp (Sum.inl idx) =
      (nonRedundantKron (fstQ r yRed)).ofLp idx := rfl

@[simp, grind =]
theorem qmclCoeffVbar_ofLp_inr {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) (idx : TauCeti.upperTriangle r) :
    (qmclCoeffVbar Vqbar yRed).ofLp (Sum.inr idx) =
      (matCLM (kronDerivMatrix (fstQ r yRed))
        (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))).ofLp idx := rfl

@[simp]
theorem qmclCoeffVbar_zero {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclCoeffVbar Vqbar 0 = 0 := by
  ext k
  cases k <;> simp

/-- Exact offline–online decomposition
`Γ_QMCL(ỹ) = y_ref + V y_V(ỹ) + V̄ y_{V̄}(ỹ)` separating `n`-dimensional basis matrices from
`r`-dimensional nonlinear evaluations. -/
theorem qmclMap_eq_offline_decomp {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    qmclMap qRef pRef Vq Vqbar yRed =
      pairQP qRef pRef + matCLM (qmclBlockV Vq) (qmclCoeffV Vqbar yRed) +
        matCLM (qmclBlockVbar Vqbar) (qmclCoeffVbar Vqbar yRed) := by
  have hV : matCLM (qmclBlockV Vq) (qmclCoeffV Vqbar yRed) =
      pairQP (matCLM Vq (fstQ r yRed))
        (matCLM Vq (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))) := by
    rw [qmclBlockV_def, cotangentLiftBasis_def, qmclCoeffV_def, matCLM_fromBlocks_pairQP]
    simp
  have hVbar : matCLM (qmclBlockVbar Vqbar) (qmclCoeffVbar Vqbar yRed) =
      pairQP (matCLM Vqbar (nonRedundantKron (fstQ r yRed)))
        (matCLM Vqbar (matCLM (kronDerivMatrix (fstQ r yRed))
          (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)))) := by
    ext k
    cases k with
    | inl i => simp [qmclBlockVbar_def, qmclCoeffVbar_def, Matrix.fromBlocks_mulVec]
    | inr i => simp [qmclBlockVbar_def, qmclCoeffVbar_def, Matrix.fromBlocks_mulVec]
  rw [hV, hVbar, ← pairQP_add, ← pairQP_add, qmclMap_def, qmclPos_def, quadApproxMap_def,
    qmclMomentum_def, matCLM_add, add_apply, matCLM_mul_apply]
  simp only [add_assoc]

private lemma contDiff_toLp_of_coord {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {k : ℕ∞ω} {g : E → EuclideanSpace ℝ ι}
    (hg : ∀ i, ContDiff ℝ k (fun x ↦ (g x).ofLp i)) :
    ContDiff ℝ k g := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have hEq : g = fun x ↦ e (fun i ↦ (g x).ofLp i) := rfl
  rw [hEq]
  exact e.contDiff.comp (contDiff_pi.mpr hg)

private lemma contDiff_coord_of_toLp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {k : ℕ∞ω} {g : E → EuclideanSpace ℝ ι} (hg : ContDiff ℝ k g) (i : ι) :
    ContDiff ℝ k (fun x ↦ (g x).ofLp i) := by
  let p : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι ↦ ℝ) i
  exact p.contDiff.comp hg

private lemma contDiff_matCLM_vec {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] {k : ℕ∞ω}
    {M : E → Matrix κ ι ℝ} {u : E → EuclideanSpace ℝ ι}
    (hM : ContDiff ℝ k M) (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (fun x ↦ matCLM (M x) (u x)) := by
  refine contDiff_toLp_of_coord fun i ↦ ?_
  have hSum : (fun x ↦ (matCLM (M x) (u x)).ofLp i) =
      fun x ↦ ∑ j : ι, M x i j * (u x).ofLp j := by
    funext x
    simp [matCLM_apply, mulVec, dotProduct]
  rw [hSum]
  exact ContDiff.sum fun j _ ↦ ((contDiff_matrix_iff.mp hM) i j).mul (contDiff_coord_of_toLp hu j)

/-- Smoothness (`C^∞`) of `qRed ↦ qmclMetricMatrix Vqbar qRed`. -/
theorem contDiff_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (qmclMetricMatrix Vqbar) := by
  let A : EuclideanSpace ℝ (Fin r) → Matrix (Fin n) (Fin r) ℝ :=
    fun qRed ↦ Vqbar * kronDerivMatrix qRed
  have hA : ContDiff ℝ ⊤ A :=
    contDiff_matrix_iff.mpr fun i j ↦
      ContDiff.sum fun idx _ ↦
        contDiff_const.mul ((contDiff_matrix_iff.mp contDiff_kronDerivMatrix) idx j)
  refine contDiff_matrix_iff.mpr fun i j ↦ ?_
  have hEntry : (fun qRed ↦ qmclMetricMatrix Vqbar qRed i j) =
      fun qRed ↦ (1 : Matrix (Fin r) (Fin r) ℝ) i j + ∑ l : Fin n, A qRed l i * A qRed l j := by
    funext qRed
    have hEq : qmclMetricMatrix Vqbar qRed = 1 + (A qRed)ᵀ * A qRed := by
      simp only [qmclMetricMatrix_def, A, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hEq, Matrix.add_apply, Matrix.mul_apply]
    simp
  rw [hEntry]
  exact contDiff_const.add
    (ContDiff.sum fun l _ ↦ ((contDiff_matrix_iff.mp hA) l i).mul ((contDiff_matrix_iff.mp hA) l j))

/-- Smoothness (`C^∞`) of the inverse metric matrix `qRed ↦ (qmclMetricMatrix Vqbar qRed)⁻¹`. -/
theorem contDiff_inv_qmclMetricMatrix {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (fun qRed ↦ (qmclMetricMatrix Vqbar qRed)⁻¹) :=
  contDiff_matrix_inv_of_isUnit (contDiff_qmclMetricMatrix Vqbar) (isUnit_qmclMetricMatrix Vqbar)

/-- Smoothness (`C^∞`) of the auxiliary reduced vector map
`yRed ↦ qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)`. -/
theorem contDiff_qmclVRed {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (fun yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)) := by
  have hEq : (fun yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)) =
      fun yRed ↦ matCLM (qmclMetricMatrix Vqbar (fstQ r yRed))⁻¹ (sndP r yRed) := by
    funext yRed
    exact qmclVRed_def Vqbar (fstQ r yRed) (sndP r yRed)
  rw [hEq]
  exact contDiff_matCLM_vec ((contDiff_inv_qmclMetricMatrix Vqbar).comp (fstQ r).contDiff)
    (sndP r).contDiff

/-- Smoothness (`C^∞`) of the low-dimensional coefficient map `qmclCoeffV Vqbar`. -/
theorem contDiff_qmclCoeffV {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (qmclCoeffV Vqbar) := by
  refine contDiff_toLp_of_coord fun k ↦ ?_
  cases k with
  | inl i =>
    have hEq : (fun yRed ↦ (qmclCoeffV Vqbar yRed).ofLp (Sum.inl i)) =
        fun yRed ↦ (fstQ r yRed).ofLp i := by
      funext yRed
      rw [qmclCoeffV_def, pairQP_ofLp_inl]
    rw [hEq]
    exact contDiff_coord_of_toLp (fstQ r).contDiff i
  | inr i =>
    have hEq : (fun yRed ↦ (qmclCoeffV Vqbar yRed).ofLp (Sum.inr i)) =
        fun yRed ↦ (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed)).ofLp i := by
      funext yRed
      rw [qmclCoeffV_def, pairQP_ofLp_inr]
    rw [hEq]
    exact contDiff_coord_of_toLp (contDiff_qmclVRed Vqbar) i

/-- Smoothness (`C^∞`) of the low-dimensional quadratic coefficient map `qmclCoeffVbar Vqbar`. -/
theorem contDiff_qmclCoeffVbar {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (qmclCoeffVbar Vqbar) := by
  have hKron : ContDiff ℝ ⊤
      (fun yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦ nonRedundantKron (fstQ r yRed)) :=
    contDiff_nonRedundantKron.comp (fstQ r).contDiff
  have hBv : ContDiff ℝ ⊤
      (fun yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
        matCLM (kronDerivMatrix (fstQ r yRed))
          (qmclVRed Vqbar (fstQ r yRed) (sndP r yRed))) :=
    contDiff_matCLM_vec (contDiff_kronDerivMatrix.comp (fstQ r).contDiff)
      (contDiff_qmclVRed Vqbar)
  refine contDiff_toLp_of_coord fun k ↦ ?_
  cases k with
  | inl idx => exact contDiff_coord_of_toLp hKron idx
  | inr idx => exact contDiff_coord_of_toLp hBv idx

/-- Fréchet differentiability of `qmclCoeffV Vqbar`. -/
theorem differentiable_qmclCoeffV {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Differentiable ℝ (qmclCoeffV Vqbar) :=
  (contDiff_qmclCoeffV Vqbar).differentiable (by simp)

/-- Fréchet differentiability of `qmclCoeffVbar Vqbar`. -/
theorem differentiable_qmclCoeffVbar {n r : ℕ}
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Differentiable ℝ (qmclCoeffVbar Vqbar) :=
  (contDiff_qmclCoeffVbar Vqbar).differentiable (by simp)

/-- Unconditional `C^∞` smoothness of `qmclMap qRef pRef Vq Vqbar` for arbitrary matrices `Vq` and
`Vqbar`. -/
theorem contDiff_top_qmclMap {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    ContDiff ℝ ⊤ (qmclMap qRef pRef Vq Vqbar) := by
  have hEq : qmclMap qRef pRef Vq Vqbar =
      fun yRed ↦ pairQP qRef pRef + matCLM (qmclBlockV Vq) (qmclCoeffV Vqbar yRed) +
        matCLM (qmclBlockVbar Vqbar) (qmclCoeffVbar Vqbar yRed) :=
    funext (qmclMap_eq_offline_decomp qRef pRef Vq Vqbar)
  rw [hEq]
  exact (contDiff_const.add
      ((matCLM (qmclBlockV Vq)).contDiff.comp (contDiff_qmclCoeffV Vqbar))).add
    ((matCLM (qmclBlockVbar Vqbar)).contDiff.comp (contDiff_qmclCoeffVbar Vqbar))

/-- Exact offline–online decomposition of the Jacobian matrix
`D Γ_QMCL|_{ỹ} = V (D y_V|_{ỹ}) + V̄ (D y_{V̄}|_{ỹ})`. -/
theorem jacobianMatrix_qmclMap_eq_offline_decomp {n r : ℕ}
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    jacobianMatrix (qmclMap qRef pRef Vq Vqbar) yRed =
      qmclBlockV Vq * jacobianMatrix (qmclCoeffV Vqbar) yRed +
        qmclBlockVbar Vqbar * jacobianMatrix (qmclCoeffVbar Vqbar) yRed := by
  have hEq : qmclMap qRef pRef Vq Vqbar =
      fun z ↦ pairQP qRef pRef +
        ((matCLM (qmclBlockV Vq) ∘ qmclCoeffV Vqbar) z +
          (matCLM (qmclBlockVbar Vqbar) ∘ qmclCoeffVbar Vqbar) z) := by
    funext z
    rw [qmclMap_eq_offline_decomp, add_assoc]
    rfl
  have h1 : DifferentiableAt ℝ (matCLM (qmclBlockV Vq) ∘ qmclCoeffV Vqbar) yRed :=
    (matCLM (qmclBlockV Vq)).differentiableAt.comp yRed (differentiable_qmclCoeffV Vqbar yRed)
  have h2 : DifferentiableAt ℝ (matCLM (qmclBlockVbar Vqbar) ∘ qmclCoeffVbar Vqbar) yRed :=
    (matCLM (qmclBlockVbar Vqbar)).differentiableAt.comp yRed
      (differentiable_qmclCoeffVbar Vqbar yRed)
  rw [hEq, jacobianMatrix_const_add, jacobianMatrix_add h1 h2,
    jacobianMatrix_comp (matCLM (qmclBlockV Vq)).differentiableAt
      (differentiable_qmclCoeffV Vqbar yRed),
    jacobianMatrix_comp (matCLM (qmclBlockVbar Vqbar)).differentiableAt
      (differentiable_qmclCoeffVbar Vqbar yRed),
    jacobianMatrix_matCLM, jacobianMatrix_matCLM]

end OfflineOnlineDecomposition

/-! ### 2. Precomputed reduced operators and separable SMG-QMCL-ROM -/

section OfflineOnlineSeparable

/-- Offline projected reference vector `H_{V, y_ref} := Vᵀ diag(H_q, H_p) y_ref ∈ ℝ^{2r}`. -/
noncomputable def qmclHVYref {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  matCLM ((qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp) (pairQP qRef pRef)

theorem qmclHVYref_def {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclHVYref Hq Hp qRef pRef Vq =
      matCLM ((qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp) (pairQP qRef pRef) := rfl

/-- Block-coordinate expansion `H_{V, y_ref} = (V_qᵀ H_q q_ref, V_qᵀ H_p p_ref)` in `ℝ^{2r}`. -/
theorem qmclHVYref_eq_pairQP {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclHVYref Hq Hp qRef pRef Vq =
      pairQP (matCLM (Vqᵀ * Hq) qRef) (matCLM (Vqᵀ * Hp) pRef) := by
  rw [qmclHVYref_def, qmclBlockV_def, cotangentLiftBasis_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, matCLM_fromBlocks_pairQP]

/-- Offline projected linear–linear operator `H_{V, V} := Vᵀ diag(H_q, H_p) V ∈ ℝ^{2r × 2r}`. -/
def qmclHVV {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  (qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockV Vq

theorem qmclHVV_def {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclHVV Hq Hp Vq = (qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockV Vq := rfl

/-- Block-diagonal expansion `H_{V, V} = diag(V_qᵀ H_q V_q, V_qᵀ H_p V_q)`. -/
theorem qmclHVV_eq_fromBlocks {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vq : Matrix (Fin n) (Fin r) ℝ) :
    qmclHVV Hq Hp Vq = Matrix.fromBlocks (Vqᵀ * Hq * Vq) 0 0 (Vqᵀ * Hp * Vq) := by
  rw [qmclHVV_def, qmclBlockV_def, cotangentLiftBasis_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Symmetry of `qmclHVV Hq Hp Vq` whenever `H_q` and `H_p` are symmetric. -/
theorem isSymm_qmclHVV {n r : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) (Vq : Matrix (Fin n) (Fin r) ℝ) :
    (qmclHVV Hq Hp Vq).IsSymm := by
  rw [Matrix.IsSymm, qmclHVV_eq_fromBlocks, Matrix.fromBlocks_transpose, transpose_zero]
  simp only [Matrix.transpose_mul, transpose_transpose, hHq.eq, hHp.eq, Matrix.mul_assoc]

/-- Offline projected linear–quadratic cross operator
`H_{V, V̄} := Vᵀ diag(H_q, H_p) V̄ ∈ ℝ^{2r × r(r+1)}`. -/
def qmclHVVbar {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Matrix (Fin r ⊕ Fin r) (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) ℝ :=
  (qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockVbar Vqbar

theorem qmclHVVbar_def {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclHVVbar Hq Hp Vq Vqbar =
      (qmclBlockV Vq)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockVbar Vqbar := rfl

/-- Block-diagonal expansion `H_{V, V̄} = diag(V_qᵀ H_q V̄_q, V_qᵀ H_p V̄_q)`. -/
theorem qmclHVVbar_eq_fromBlocks {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclHVVbar Hq Hp Vq Vqbar =
      Matrix.fromBlocks (Vqᵀ * Hq * Vqbar) 0 0 (Vqᵀ * Hp * Vqbar) := by
  rw [qmclHVVbar_def, qmclBlockV_def, cotangentLiftBasis_def, qmclBlockVbar_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Offline projected quadratic reference vector
`H_{V̄, y_ref} := V̄ᵀ diag(H_q, H_p) y_ref ∈ ℝ^{r(r+1)}`. -/
noncomputable def qmclHVbarYref {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    EuclideanSpace ℝ (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) :=
  matCLM ((qmclBlockVbar Vqbar)ᵀ * Matrix.fromBlocks Hq 0 0 Hp) (pairQP qRef pRef)

theorem qmclHVbarYref_def {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclHVbarYref Hq Hp qRef pRef Vqbar =
      matCLM ((qmclBlockVbar Vqbar)ᵀ * Matrix.fromBlocks Hq 0 0 Hp) (pairQP qRef pRef) := rfl

/-- Offline projected quadratic–quadratic operator
`H_{V̄, V̄} := V̄ᵀ diag(H_q, H_p) V̄ ∈ ℝ^{r(r+1) × r(r+1)}`. -/
def qmclHVbarVbar {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    Matrix (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r)
      (TauCeti.upperTriangle r ⊕ TauCeti.upperTriangle r) ℝ :=
  (qmclBlockVbar Vqbar)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockVbar Vqbar

theorem qmclHVbarVbar_def {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclHVbarVbar Hq Hp Vqbar =
      (qmclBlockVbar Vqbar)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockVbar Vqbar := rfl

/-- Block-diagonal expansion `H_{V̄, V̄} = diag(V̄_qᵀ H_q V̄_q, V̄_qᵀ H_p V̄_q)`. -/
theorem qmclHVbarVbar_eq_fromBlocks {n r : ℕ} (Hq Hp : Matrix (Fin n) (Fin n) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    qmclHVbarVbar Hq Hp Vqbar =
      Matrix.fromBlocks (Vqbarᵀ * Hq * Vqbar) 0 0 (Vqbarᵀ * Hp * Vqbar) := by
  rw [qmclHVbarVbar_def, qmclBlockVbar_def]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Symmetry of `qmclHVbarVbar Hq Hp Vqbar` whenever `H_q` and `H_p` are symmetric. -/
theorem isSymm_qmclHVbarVbar {n r : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    (qmclHVbarVbar Hq Hp Vqbar).IsSymm := by
  rw [Matrix.IsSymm, qmclHVbarVbar_eq_fromBlocks, Matrix.fromBlocks_transpose, transpose_zero]
  simp only [Matrix.transpose_mul, transpose_transpose, hHq.eq, hHp.eq, Matrix.mul_assoc]

/-- When `H_q` and `H_p` are symmetric, `(qmclHVVbar Hq Hp Vq Vqbar)ᵀ` equals
`V̄ᵀ diag(H_q, H_p) V`. -/
theorem transpose_qmclHVVbar {n r : ℕ} {Hq Hp : Matrix (Fin n) (Fin n) ℝ}
    (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    (qmclHVVbar Hq Hp Vq Vqbar)ᵀ =
      (qmclBlockVbar Vqbar)ᵀ * Matrix.fromBlocks Hq 0 0 Hp * qmclBlockV Vq := by
  have hBlockSymm : (Matrix.fromBlocks Hq (0 : Matrix (Fin n) (Fin n) ℝ) 0 Hp)ᵀ =
      Matrix.fromBlocks Hq 0 0 Hp := by
    rw [Matrix.fromBlocks_transpose, hHq.eq, hHp.eq, transpose_zero]
  rw [qmclHVVbar_def, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hBlockSymm,
    Matrix.mul_assoc]

/-- Jacobian-based vector-field formula
`J_{2r} (D Γ_QMCL|_{ỹ})ᵀ diag(H_q, H_p) Γ_QMCL(ỹ)` for the reduced canonical Hamiltonian vector
field of a linear separable Hamiltonian system with symmetric `H_q, H_p`. -/
theorem canonicalHamVec_qmclReducedHamiltonian_sepQuad {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) qRef pRef Vq Vqbar) yRed =
      matCLM (canonicalJ r * (jacobianMatrix (qmclMap qRef pRef Vq Vqbar) yRed)ᵀ *
        Matrix.fromBlocks Hq 0 0 Hp) (qmclMap qRef pRef Vq Vqbar yRed) := by
  have hHdiff : DifferentiableAt ℝ (sepQuadHamiltonian Hq Hp)
      (qmclMap qRef pRef Vq Vqbar yRed) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp) _
  have hΓdiff : DifferentiableAt ℝ (qmclMap qRef pRef Vq Vqbar) yRed :=
    (contDiff_top_qmclMap qRef pRef Vq Vqbar).differentiable (by simp) yRed
  rw [qmclReducedHamiltonian_def, canonicalHamVec_def,
    gradient_comp_eq_matCLM_transpose_jacobian hHdiff hΓdiff,
    gradient_sepQuadHamiltonian hHq hHp, matCLM_mul_apply, matCLM_mul_apply]

/-- Equivalence between the SMG projection of a linear separable canonical Hamiltonian system on
`qmclMap` (with `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`) and the Jacobian-based reduced ODE
`deriv yRed t = J_{2r} (D Γ_QMCL|_{ỹ(t)})ᵀ diag(H_q, H_p) Γ_QMCL(ỹ(t))`. -/
theorem smg_qmcl_sepQuad_iff_jacobian_ode {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) (hy : Differentiable ℝ yRed) :
    IsSMGProjected (qmclMap qRef pRef Vq Vqbar) (sepQuadHamiltonian Hq Hp) yRed ↔
      ∀ t, deriv yRed t =
        matCLM (canonicalJ r * (jacobianMatrix (qmclMap qRef pRef Vq Vqbar) (yRed t))ᵀ *
          Matrix.fromBlocks Hq 0 0 Hp) (qmclMap qRef pRef Vq Vqbar (yRed t)) := by
  have hH : Differentiable ℝ (sepQuadHamiltonian Hq Hp) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp)
  rw [smg_qmcl_iff_canonicalHam qRef pRef hVq hOrth hH hy]
  refine forall_congr' fun t ↦ ?_
  rw [canonicalHamVec_qmclReducedHamiltonian_sepQuad hHq hHp]

/-- **Offline–online separable SMG-QMCL-ROM vector field**: for symmetric `H_q, H_p`, the reduced
canonical Hamiltonian vector field equals an expression involving solely precomputed
`r`-dimensional projected operators (`qmclHVYref`, `qmclHVV`, `qmclHVVbar`, `qmclHVbarYref`,
`qmclHVbarVbar`) and low-dimensional online evaluations (`qmclCoeffV`, `qmclCoeffVbar`, and their
Jacobians), with zero dependence on the full dimension `n`. -/
theorem canonicalHamVec_qmclReducedHamiltonian_offline_decomp {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) (Vq : Matrix (Fin n) (Fin r) ℝ)
    (Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ)
    (yRed : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    canonicalHamVec (qmclReducedHamiltonian (sepQuadHamiltonian Hq Hp) qRef pRef Vq Vqbar) yRed =
      matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffV Vqbar) yRed)ᵀ)
        (qmclHVYref Hq Hp qRef pRef Vq +
          matCLM (qmclHVV Hq Hp Vq) (qmclCoeffV Vqbar yRed) +
          matCLM (qmclHVVbar Hq Hp Vq Vqbar) (qmclCoeffVbar Vqbar yRed)) +
      matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffVbar Vqbar) yRed)ᵀ)
        (qmclHVbarYref Hq Hp qRef pRef Vqbar +
          matCLM (qmclHVVbar Hq Hp Vq Vqbar)ᵀ (qmclCoeffV Vqbar yRed) +
          matCLM (qmclHVbarVbar Hq Hp Vqbar) (qmclCoeffVbar Vqbar yRed)) := by
  let Hmat := Matrix.fromBlocks Hq 0 0 Hp
  let JV := jacobianMatrix (qmclCoeffV Vqbar) yRed
  let JVbar := jacobianMatrix (qmclCoeffVbar Vqbar) yRed
  rw [canonicalHamVec_qmclReducedHamiltonian_sepQuad hHq hHp,
    jacobianMatrix_qmclMap_eq_offline_decomp, qmclMap_eq_offline_decomp]
  have hMatSplit :
      canonicalJ r * (qmclBlockV Vq * JV + qmclBlockVbar Vqbar * JVbar)ᵀ * Hmat =
        (canonicalJ r * JVᵀ) * ((qmclBlockV Vq)ᵀ * Hmat) +
          (canonicalJ r * JVbarᵀ) * ((qmclBlockVbar Vqbar)ᵀ * Hmat) := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  rw [hMatSplit, matCLM_add, add_apply, matCLM_mul_apply (canonicalJ r * JVᵀ),
    matCLM_mul_apply (canonicalJ r * JVbarᵀ)]
  congr 1
  · apply congrArg _
    simp only [map_add, qmclHVYref_def, qmclHVV_def, qmclHVVbar_def, Hmat, ← matCLM_mul_apply]
  · apply congrArg _
    rw [transpose_qmclHVVbar hHq hHp]
    simp only [map_add, qmclHVbarYref_def, qmclHVbarVbar_def, Hmat, ← matCLM_mul_apply]

/-- Complete equivalence between the SMG projection of a linear separable canonical Hamiltonian
system on `qmclMap` (with `V_qᵀ V_q = I_r` and `V_qᵀ V̄_q = 0`) and the offline–online separable
SMG-QMCL-ROM differential equation. -/
theorem smg_qmcl_sepQuad_iff_offline_rom {n r : ℕ}
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    (qRef pRef : EuclideanSpace ℝ (Fin n)) {Vq : Matrix (Fin n) (Fin r) ℝ}
    {Vqbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ}
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)}
    (hVq : Vqᵀ * Vq = 1) (hOrth : Vqᵀ * Vqbar = 0) (hy : Differentiable ℝ yRed) :
    IsSMGProjected (qmclMap qRef pRef Vq Vqbar) (sepQuadHamiltonian Hq Hp) yRed ↔
      ∀ t, deriv yRed t =
        matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffV Vqbar) (yRed t))ᵀ)
          (qmclHVYref Hq Hp qRef pRef Vq +
            matCLM (qmclHVV Hq Hp Vq) (qmclCoeffV Vqbar (yRed t)) +
            matCLM (qmclHVVbar Hq Hp Vq Vqbar) (qmclCoeffVbar Vqbar (yRed t))) +
        matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffVbar Vqbar) (yRed t))ᵀ)
          (qmclHVbarYref Hq Hp qRef pRef Vqbar +
            matCLM (qmclHVVbar Hq Hp Vq Vqbar)ᵀ (qmclCoeffV Vqbar (yRed t)) +
            matCLM (qmclHVbarVbar Hq Hp Vqbar) (qmclCoeffVbar Vqbar (yRed t))) := by
  have hH : Differentiable ℝ (sepQuadHamiltonian Hq Hp) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp)
  rw [smg_qmcl_iff_canonicalHam qRef pRef hVq hOrth hH hy]
  refine forall_congr' fun t ↦ ?_
  rw [canonicalHamVec_qmclReducedHamiltonian_offline_decomp hHq hHp]

end OfflineOnlineSeparable

/-! ### 3. Offline phase for the SMG-QMCL-ROM: snapshot basis learning and ROM synthesis -/

section OfflinePhasePipeline

/-- **Cotangent-lift SVD basis extraction**: for any centered position and momentum snapshot
matrices `Q, P ∈ ℝ^{n × n_s}` and reduced dimension `r ≤ n` (for arbitrary `n` and `n_s`), the
extended snapshot matrix `extendedSnapshotMatrix γs Q P` admits a sorted rectangular orthogonal SVD
`U * Σ * Vᵀ` (`Antitone σ`, `∀ k, 0 ≤ σ k`) whose `r` leading left-singular columns
`Φ := U.submatrix id (Fin.castLE hr)` satisfy `Φᵀ * Φ = 1`,
`IsSymplecticMatrix (cotangentLiftBasis Φ)`, and
`symplecticInv (cotangentLiftBasis Φ) = (cotangentLiftBasis Φ)ᵀ`. -/
theorem exists_cotangentLift_basis_of_snapshots {n r ns : ℕ} (γs : ℝ)
    (Q P : Matrix (Fin n) (Fin ns) ℝ) (hr : r ≤ n) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin ns ⊕ Fin ns) (Fin ns ⊕ Fin ns) ℝ)
      (σ : ℕ → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin ns ⊕ Fin ns) ℝ ∧
      Antitone σ ∧
      (∀ k, 0 ≤ σ k) ∧
      extendedSnapshotMatrix γs Q P =
        U * (Matrix.of fun (j : Fin n) (i : Fin ns ⊕ Fin ns) ↦
          if (j : ℕ) = (finSumFinEquiv i : ℕ) then σ j else 0) * Vᵀ ∧
      let Φ : Matrix (Fin n) (Fin r) ℝ := U.submatrix id (Fin.castLE hr)
      Φᵀ * Φ = 1 ∧
      IsSymplecticMatrix (cotangentLiftBasis Φ) ∧
      symplecticInv (cotangentLiftBasis Φ) = (cotangentLiftBasis Φ)ᵀ := by
  obtain ⟨U, V, σ, hU, hV, hAnti, hσ, hSVD⟩ := exists_svd_extendedSnapshotMatrix γs Q P
  refine ⟨U, V, σ, hU, hV, hAnti, hσ, hSVD, ?_⟩
  intro Φ
  have hUTU : Uᵀ * U = 1 := by
    have hStar := mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hStar
  have hΦ : Φᵀ * Φ = 1 := by
    dsimp only [Φ]
    rw [Matrix.transpose_submatrix]
    have hm := Matrix.submatrix_mul_equiv Uᵀ U (Fin.castLE hr) (Equiv.refl (Fin n)) (Fin.castLE hr)
    simpa [hUTU, Matrix.submatrix_one (Fin.castLE hr) (Fin.castLE_injective hr)] using hm
  exact ⟨hΦ, isSymplecticMatrix_cotangentLiftBasis hΦ, symplecticInv_cotangentLiftBasis Φ⟩

/-- Reduced position coordinate vectors `q̃_j := Φᵀ q_j ∈ ℝ^r` (`j = 1, ..., n_s`) obtained by
projecting each column of the centered position snapshot matrix `Q ∈ ℝ^{n × n_s}` onto the linear
cotangent-lift basis `Φ ∈ ℝ^{n × r}`. -/
noncomputable def qmclReducedPosSnapshots {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (j : Fin ns) : EuclideanSpace ℝ (Fin r) :=
  matCLM Φᵀ (matrixCol Q j)

theorem qmclReducedPosSnapshots_def {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) :
    qmclReducedPosSnapshots Q Φ = fun j ↦ matCLM Φᵀ (matrixCol Q j) := rfl

@[simp, grind =]
theorem qmclReducedPosSnapshots_apply {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    (j : Fin ns) :
    qmclReducedPosSnapshots Q Φ j = matCLM Φᵀ (matrixCol Q j) := rfl

/-- Learned quadratic position basis matrix
`V̄_q := (I_n - Φ Φᵀ) Q Wᵀ (W Wᵀ + γ_q I)^{-1} ∈ ℝ^{n × r(r+1)/2}` constructed from the centered
position snapshots `Q`, linear basis `Φ`, and quadratic reduced-position data matrix
`W = quadDataMatrix (qmclReducedPosSnapshots Q Φ)`. -/
noncomputable def qmclLearnedQuadBasis {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) (γq : ℝ) :
    Matrix (Fin n) (TauCeti.upperTriangle r) ℝ :=
  quadLearningSol Q Φ (quadDataMatrix (qmclReducedPosSnapshots Q Φ)) γq

theorem qmclLearnedQuadBasis_def {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ) (γq : ℝ) :
    qmclLearnedQuadBasis Q Φ γq =
      quadLearningSol Q Φ (quadDataMatrix (qmclReducedPosSnapshots Q Φ)) γq := rfl

/-- When `Φ` has orthonormal columns (`Φᵀ * Φ = 1`), the learned quadratic position basis matrix
`qmclLearnedQuadBasis Q Φ γq` is automatically column-orthogonal to `Φ`:
`Φᵀ * qmclLearnedQuadBasis Q Φ γq = 0`. -/
theorem transpose_mul_qmclLearnedQuadBasis {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    (γq : ℝ) :
    Φᵀ * qmclLearnedQuadBasis Q Φ γq = 0 := by
  rw [qmclLearnedQuadBasis_def]
  exact transpose_mul_quadLearningSol_eq_zero Q hΦ (quadDataMatrix (qmclReducedPosSnapshots Q Φ)) γq

/-- For strictly positive Tikhonov regularization `γ_q > 0`, `qmclLearnedQuadBasis Q Φ γq` is the
unique global minimizer of the regularized position-snapshot reconstruction objective
`regQuadLearningObj Q Φ (qmclReducedPosSnapshots Q Φ) γq`. -/
theorem qmclLearnedQuadBasis_isUniqueMinimizer {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ) (Φ : Matrix (Fin n) (Fin r) ℝ)
    {γq : ℝ} (hγq : 0 < γq)
    (Vbar : Matrix (Fin n) (TauCeti.upperTriangle r) ℝ) :
    let Vqbar := qmclLearnedQuadBasis Q Φ γq
    regQuadLearningObj Q Φ (qmclReducedPosSnapshots Q Φ) γq Vqbar ≤
        regQuadLearningObj Q Φ (qmclReducedPosSnapshots Q Φ) γq Vbar ∧
      (regQuadLearningObj Q Φ (qmclReducedPosSnapshots Q Φ) γq Vbar =
        regQuadLearningObj Q Φ (qmclReducedPosSnapshots Q Φ) γq Vqbar ↔ Vbar = Vqbar) :=
  quadLearningSol_isUniqueMinimizer Q Φ (fun _ ↦ rfl) hγq Vbar

/-- **End-to-end offline learning and dynamical synthesis for the SMG-QMCL-ROM**: given centered
position snapshots `Q ∈ ℝ^{n × n_s}`, a column-orthonormal linear basis `Φ ∈ ℝ^{n × r}`
(`Φᵀ * Φ = 1`), projected reduced position snapshots `qRed j = Φᵀ q_j`, Tikhonov regularization
`γ_q > 0`, reference state `(qRef, pRef)`, and symmetric FOM operators `H_q, H_p`:
1. `cotangentLiftBasis Φ` lies in the symplectic Stiefel manifold `Sp(2r, ℝ^{2n})`;
2. the ridge-learned quadratic basis `Vqbar := quadLearningSol Q Φ (quadDataMatrix qRed) γq`
   satisfies `Φᵀ * Vqbar = 0` and uniquely globally minimizes `regQuadLearningObj Q Φ qRed γq`;
3. the resulting phase-space lift `Γ := qmclMap qRef pRef Φ Vqbar` is `C^∞` smooth, globally
   injective on `ℝ^{2r}`, and everywhere symplectic (`IsSymplecticMap Γ`);
4. along any differentiable reduced trajectory `yRed : ℝ → ℝ^{2r}`, the SMG projection condition
   `IsSMGProjected Γ (sepQuadHamiltonian Hq Hp) yRed` is equivalent to the `n`-independent
   offline–online separable differential equation assembled from the precomputed operators
   `qmclHVYref`, `qmclHVV`, `qmclHVVbar`, `qmclHVbarYref`, and `qmclHVbarVbar`, and conserves the
   full-order Hamiltonian `sepQuadHamiltonian Hq Hp` identically in time. -/
theorem smg_qmcl_offline_learning_and_rom {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ)
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    {qRed : Fin ns → EuclideanSpace ℝ (Fin r)}
    (hqRed : ∀ j, qRed j = matCLM Φᵀ (matrixCol Q j))
    {γq : ℝ} (hγq : 0 < γq)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm) :
    let Vqbar := quadLearningSol Q Φ (quadDataMatrix qRed) γq
    let Γ := qmclMap qRef pRef Φ Vqbar
    IsSymplecticMatrix (cotangentLiftBasis Φ) ∧
    Φᵀ * Vqbar = 0 ∧
    (∀ Vbar, regQuadLearningObj Q Φ qRed γq Vqbar ≤ regQuadLearningObj Q Φ qRed γq Vbar ∧
      (regQuadLearningObj Q Φ qRed γq Vbar = regQuadLearningObj Q Φ qRed γq Vqbar ↔
        Vbar = Vqbar)) ∧
    ContDiff ℝ ⊤ Γ ∧
    Function.Injective Γ ∧
    IsSymplecticMap Γ ∧
    ∀ yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r),
      Differentiable ℝ yRed →
      (IsSMGProjected Γ (sepQuadHamiltonian Hq Hp) yRed ↔
        ∀ t, deriv yRed t =
          matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffV Vqbar) (yRed t))ᵀ)
            (qmclHVYref Hq Hp qRef pRef Φ +
              matCLM (qmclHVV Hq Hp Φ) (qmclCoeffV Vqbar (yRed t)) +
              matCLM (qmclHVVbar Hq Hp Φ Vqbar) (qmclCoeffVbar Vqbar (yRed t))) +
          matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffVbar Vqbar) (yRed t))ᵀ)
            (qmclHVbarYref Hq Hp qRef pRef Vqbar +
              matCLM (qmclHVVbar Hq Hp Φ Vqbar)ᵀ (qmclCoeffV Vqbar (yRed t)) +
              matCLM (qmclHVbarVbar Hq Hp Vqbar) (qmclCoeffVbar Vqbar (yRed t)))) ∧
      (IsSMGProjected Γ (sepQuadHamiltonian Hq Hp) yRed →
        ∀ t, sepQuadHamiltonian Hq Hp (Γ (yRed t)) =
          sepQuadHamiltonian Hq Hp (Γ (yRed 0))) := by
  intro Vqbar Γ
  obtain ⟨hOrth, hOpt⟩ := quadLearningSol_orthog_and_isUniqueMinimizer Q hΦ hqRed hγq
  have hH : Differentiable ℝ (sepQuadHamiltonian Hq Hp) :=
    (contDiff_sepQuadHamiltonian Hq Hp).differentiable (by simp)
  refine ⟨isSymplecticMatrix_cotangentLiftBasis hΦ, hOrth, hOpt,
    contDiff_top_qmclMap qRef pRef Φ Vqbar, qmclMap_injective qRef pRef hΦ hOrth,
    isSymplecticMap_qmclMap qRef pRef hΦ hOrth, fun yRed hy ↦ ⟨?_, ?_⟩⟩
  · exact smg_qmcl_sepQuad_iff_offline_rom hHq hHp qRef pRef hΦ hOrth hy
  · intro hSMG t
    exact smg_qmcl_conserves_hamiltonian qRef pRef hΦ hOrth hH hy hSMG t

/-- Specialization of `smg_qmcl_offline_learning_and_rom` directly to `qmclReducedPosSnapshots Q Φ`
and `qmclLearnedQuadBasis Q Φ γq`, giving the offline–online separable ROM equivalence and exact
energy conservation for the learned quadratic manifold cotangent lift. -/
theorem smg_qmcl_learned_rom {n r ns : ℕ}
    (Q : Matrix (Fin n) (Fin ns) ℝ)
    {Φ : Matrix (Fin n) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1)
    {γq : ℝ} (hγq : 0 < γq)
    (qRef pRef : EuclideanSpace ℝ (Fin n))
    {Hq Hp : Matrix (Fin n) (Fin n) ℝ} (hHq : Hq.IsSymm) (hHp : Hp.IsSymm)
    {yRed : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin r)} (hy : Differentiable ℝ yRed) :
    let Vqbar := qmclLearnedQuadBasis Q Φ γq
    (IsSMGProjected (qmclMap qRef pRef Φ Vqbar) (sepQuadHamiltonian Hq Hp) yRed ↔
      ∀ t, deriv yRed t =
        matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffV Vqbar) (yRed t))ᵀ)
          (qmclHVYref Hq Hp qRef pRef Φ +
            matCLM (qmclHVV Hq Hp Φ) (qmclCoeffV Vqbar (yRed t)) +
            matCLM (qmclHVVbar Hq Hp Φ Vqbar) (qmclCoeffVbar Vqbar (yRed t))) +
        matCLM (canonicalJ r * (jacobianMatrix (qmclCoeffVbar Vqbar) (yRed t))ᵀ)
          (qmclHVbarYref Hq Hp qRef pRef Vqbar +
            matCLM (qmclHVVbar Hq Hp Φ Vqbar)ᵀ (qmclCoeffV Vqbar (yRed t)) +
            matCLM (qmclHVbarVbar Hq Hp Vqbar) (qmclCoeffVbar Vqbar (yRed t)))) ∧
    (IsSMGProjected (qmclMap qRef pRef Φ Vqbar) (sepQuadHamiltonian Hq Hp) yRed →
      ∀ t, sepQuadHamiltonian Hq Hp (qmclMap qRef pRef Φ Vqbar (yRed t)) =
        sepQuadHamiltonian Hq Hp (qmclMap qRef pRef Φ Vqbar (yRed 0))) := by
  have hMain := smg_qmcl_offline_learning_and_rom Q hΦ
    (qmclReducedPosSnapshots_apply Q Φ) hγq qRef pRef hHq hHp
  exact hMain.2.2.2.2.2.2 yRed hy

end OfflinePhasePipeline

end Papers.arxiv_2305_15490
