module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov
public import Papers.arxiv_2305_09361.ExtendedGlobalKrylov
public import Papers.arxiv_2305_09361.MLTISystems
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Order Reduction via Projection and Transfer-Function $h_\infty$-Norm

This module formalizes Section 3 and the Section 6 $h_\infty$-norm
(Eq. (67), line 1053) of Hamadi, Jbilou, and Ratnani, *A model reduction method for
large-scale linear multidimensional dynamical systems* (`arXiv:2305.09361v2`), under standard Lean
axioms inside `namespace Papers.arxiv_2305_09361`:

1. **General Petrov–Galerkin Projection Reduction** (Eq. (31),
   Remark 2, lines 724–744): `projReducedSystem` with `projReducedSystem_A`,
   `projReducedSystem_B`, `projReducedSystem_C`; canonical bridge `mltiSystem4ToMLTISystem` with
   transfer-function compatibility; discrete-time Petrov–Galerkin residual orthogonality
   (`projReducedSystem_petrovGalerkin`), continuous-time ODE satisfaction and residual
   orthogonality (`projReducedSystem_continuousState_hasDerivAt`), moment matching at `s = ∞`
   (`projReducedSystem_moment_match_infty`), and resolvent block interpolation
   (`projReducedSystem_resolvent_block_interp`).
2. **Classic Global Krylov Reduced Model & Proposition 3.1**:
   `classicKrylovReducedSystem`, Petrov–Galerkin residual equivalence
   (`classicKrylov_galerkin_iff`), reduced transfer formula (`classicKrylovReduced_transfer_eq`),
   exact transfer error identity (`classicKrylov_transfer_error_eq`), repaired Frobenius error
   bound (`classicKrylov_transfer_error_norm_le`), and a counterexample disproving the spurious
   `𝒱̃_m` factor in the paper's printed bound (`prop3_1_spurious_basis_counterexample`).
3. **Extended Global Krylov Reduced Model & Error Bound**: `extKrylovReducedSystem`, simplified
   input-block reduction
   (`extKrylovReducedSystem_B_eq`), reduced transfer formula (`extKrylovReduced_transfer_eq`),
   exact transfer error identity (`extKrylov_transfer_error_eq`), and Frobenius error bounds
   (`extKrylov_transfer_error_norm_le`, `extKrylov_transfer_error_norm_le_sharp`).
4. **Transfer-Function $h_\infty$-Norm** (Eq. (67), line 1053):
   `tensorTransferHInfNorm`, nonnegativity (`tensorTransferHInfNorm_nonneg`), operator-norm
   identification (`sigmaMax_psiUnfold4_eq_opNorm`), unfolded supremum identity
   (`tensorTransferHInfNorm_eq_unfold`), unit-circle invertibility from spectral assumptions
   (`isUnit_circle_of_no_unit_eigenvalue`), continuity on `[0, 2π]`
   (`continuousOn_sigmaMax_transferC`), boundedness and attainment
   (`bddAbove_tensorTransferHInfNorm`, `exists_max_tensorTransferHInfNorm`,
   `le_tensorTransferHInfNorm`), and a coupled `2 × 1 × 2 × 1` projection + $h_\infty$ witness
   (`projReduction_hInf_coupled_witness`).

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 3
(lines 600–744) and Section 6 (Eq. (67), lines 1051–1054):
* Equations (`reduMLTI`, `structtensredu`) & Remark (lines 724–744): `projReducedSystem`,
  `mltiSystem4ToMLTISystem`, `projReducedSystem_petrovGalerkin`,
  `projReducedSystem_continuousState_hasDerivAt`, `projReducedSystem_moment_match_infty`.
* Equations (`t_resi`, `redmld`, 663–669): `classicKrylovReducedSystem`,
  `classicKrylov_galerkin_iff`, `classicKrylovReduced_transfer_eq`.
* Proposition 3.1 (lines 683–708): `classicKrylov_transfer_error_eq`,
  `classicKrylov_transfer_error_norm_le`, `prop3_1_spurious_basis_counterexample`.
* Equations (`tfredumlti_ext`, `tenstruredu`, lines 709–723): `extKrylovReducedSystem`,
  `extKrylovReducedSystem_B_eq`, `extKrylovReduced_transfer_eq`, `extKrylov_transfer_error_eq`,
  `extKrylov_transfer_error_norm_le`.
* Equation (`hintennorm`, line 1053): `tensorTransferHInfNorm`, `tensorTransferHInfNorm_nonneg`,
  `sigmaMax_psiUnfold4_eq_opNorm`, `tensorTransferHInfNorm_eq_unfold`,
  `continuousOn_sigmaMax_transferC`, `exists_max_tensorTransferHInfNorm`,
  `projReduction_hInf_coupled_witness`.

## Formalization Notes

* Proposition 3.1 (line 686) inserts a spurious `𝒱̃_m` factor inside `‖C * 𝒱̃_m * (sI - A)⁻¹‖`
  (dimensionally ill-typed whenever `K₁ ≠ J₁` or `m * K₂ ≠ J₂`, and false even when dimensions
  match); formalized with the sharp factor `‖C * (sI - A)⁻¹‖` in
  `classicKrylov_transfer_error_norm_le` and refuted on a well-typed `1 × 2 × 1 × 2` system in
  `prop3_1_spurious_basis_counterexample`.
-/

public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. General Petrov–Galerkin Projection Reduction -/

/-- Orthogonal/Petrov–Galerkin reduced 4th-order MLTI system `(Vᵀ * A * V, Vᵀ * B, C * V)`. -/
def projReducedSystem {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    MLTISystem4 M₁ M₂ K₁ K₂ I₁ I₂ where
  A := Vᵀ * (sys.A * V)
  B := Vᵀ * sys.B
  C := sys.C * V

@[simp]
theorem projReducedSystem_A {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    (projReducedSystem sys V).A = Vᵀ * (sys.A * V) := by rfl

@[simp]
theorem projReducedSystem_B {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    (projReducedSystem sys V).B = Vᵀ * sys.B := by rfl

@[simp]
theorem projReducedSystem_C {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    (projReducedSystem sys V).C = sys.C * V := by rfl

section Tensor4ToTensorBridge

theorem tensor4ToTensor_mul {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ K₁ K₂ R) (B : Tensor4 K₁ K₂ I₁ I₂ R) :
    tensor4ToTensor J₁ J₂ I₁ I₂ R (A * B) =
      tensor4ToTensor J₁ J₂ K₁ K₂ R A * tensor4ToTensor K₁ K₂ I₁ I₂ R B := by
  ext p q; simp only [tensor4ToTensor_apply, Matrix.mul_apply]
  exact ((finTwoProdEquiv K₁ K₂).sum_comp _).symm

theorem tensor4ToTensor_one {J₁ J₂ : ℕ} (R : Type*) [Semiring R] :
    tensor4ToTensor J₁ J₂ J₁ J₂ R 1 = 1 := by
  classical
  ext p q; simp [Matrix.one_apply]

theorem tensor4ToTensor_transpose {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [Semiring R]
    (A : Tensor4 J₁ J₂ K₁ K₂ R) :
    tensor4ToTensor K₁ K₂ J₁ J₂ R Aᵀ = (tensor4ToTensor J₁ J₂ K₁ K₂ R A)ᵀ := by
  ext p q; simp

theorem tensor4ToTensor_inv {J₁ J₂ : ℕ} {R : Type*} [CommRing R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    tensor4ToTensor J₁ J₂ J₁ J₂ R A⁻¹ = (tensor4ToTensor J₁ J₂ J₁ J₂ R A)⁻¹ := by
  classical
  have hdef : ∀ M : Tensor4 J₁ J₂ J₁ J₂ R,
      tensor4ToTensor J₁ J₂ J₁ J₂ R M =
        M.submatrix (finTwoProdEquiv J₁ J₂) (finTwoProdEquiv J₁ J₂) := fun M ↦ by
    ext p q; simp [tensor4ToTensor_apply]
  rw [hdef A⁻¹, hdef A, Matrix.inv_submatrix_equiv]

theorem tensor4ToTensor_isUnit_iff {J₁ J₂ : ℕ} {R : Type*} [CommRing R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    IsUnit A ↔ IsUnit (tensor4ToTensor J₁ J₂ J₁ J₂ R A) := by
  classical
  have hdef : tensor4ToTensor J₁ J₂ J₁ J₂ R A =
      A.submatrix (finTwoProdEquiv J₁ J₂) (finTwoProdEquiv J₁ J₂) := by
    ext p q; simp [tensor4ToTensor_apply]
  rw [hdef]
  exact (Matrix.isUnit_submatrix_equiv (finTwoProdEquiv J₁ J₂) (finTwoProdEquiv J₁ J₂)).symm

theorem tensor4ToTensor_map {J₁ J₂ K₁ K₂ : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Tensor4 J₁ J₂ K₁ K₂ R) :
    tensor4ToTensor J₁ J₂ K₁ K₂ S (A.map f) = (tensor4ToTensor J₁ J₂ K₁ K₂ R A).map f := by
  ext p q; simp

end Tensor4ToTensorBridge

/-- Canonical lift of a 4th-order `MLTISystem4` to a general `MLTISystem ![J₁, J₂] ![K₁, K₂]
![I₁, I₂]` via `tensor4ToTensor`. -/
def mltiSystem4ToMLTISystem {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) :
    MLTISystem ![J₁, J₂] ![K₁, K₂] ![I₁, I₂] where
  A := tensor4ToTensor J₁ J₂ J₁ J₂ ℝ sys.A
  B := tensor4ToTensor J₁ J₂ K₁ K₂ ℝ sys.B
  C := tensor4ToTensor I₁ I₂ J₁ J₂ ℝ sys.C

@[simp]
theorem mltiSystem4ToMLTISystem_transfer {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (s : ℝ) :
    (mltiSystem4ToMLTISystem sys).tensorTransfer s =
      tensor4ToTensor I₁ I₂ K₁ K₂ ℝ (sys.transfer s) := by
  change tensor4ToTensor I₁ I₂ J₁ J₂ ℝ sys.C *
      (s • (1 : Matrix (MultiIdx ![J₁, J₂]) (MultiIdx ![J₁, J₂]) ℝ) -
        tensor4ToTensor J₁ J₂ J₁ J₂ ℝ sys.A)⁻¹ * tensor4ToTensor J₁ J₂ K₁ K₂ ℝ sys.B =
    tensor4ToTensor I₁ I₂ K₁ K₂ ℝ (sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ * sys.B)
  rw [← tensor4ToTensor_one, ← map_smul, ← map_sub, ← tensor4ToTensor_inv, ← tensor4ToTensor_mul,
    ← tensor4ToTensor_mul]

@[simp]
theorem mltiSystem4ToMLTISystem_transferC {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (s : ℂ) :
    (mltiSystem4ToMLTISystem sys).tensorTransferC s =
      tensor4ToTensor I₁ I₂ K₁ K₂ ℂ (sys.transferC s) := by
  change (tensor4ToTensor I₁ I₂ J₁ J₂ ℝ sys.C).map Complex.ofRealHom *
      (s • (1 : Matrix (MultiIdx ![J₁, J₂]) (MultiIdx ![J₁, J₂]) ℂ) -
        (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ sys.A).map Complex.ofRealHom)⁻¹ *
      (tensor4ToTensor J₁ J₂ K₁ K₂ ℝ sys.B).map Complex.ofRealHom =
    tensor4ToTensor I₁ I₂ K₁ K₂ ℂ (sys.C.map Complex.ofRealHom *
      (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) - sys.A.map Complex.ofRealHom)⁻¹ *
      sys.B.map Complex.ofRealHom)
  rw [← tensor4ToTensor_map, ← tensor4ToTensor_map, ← tensor4ToTensor_map, ← tensor4ToTensor_one,
    ← map_smul, ← map_sub, ← tensor4ToTensor_inv, ← tensor4ToTensor_mul, ← tensor4ToTensor_mul]

private lemma mltiSystem4ToMLTISystem_projReduced {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) (hV : Vᵀ * V = 1) :
    let V_mat := tensor4ToTensor J₁ J₂ M₁ M₂ ℝ V
    let sys_full := mltiSystem4ToMLTISystem sys
    let sys_red := mltiSystem4ToMLTISystem (projReducedSystem sys V)
    V_matᵀ * V_mat = 1 ∧
      sys_red.A = V_matᵀ * (sys_full.A * V_mat) ∧
      sys_red.B = V_matᵀ * sys_full.B ∧
      sys_red.C = sys_full.C * V_mat := by
  refine ⟨by rw [← tensor4ToTensor_transpose, ← tensor4ToTensor_mul, hV, tensor4ToTensor_one],
    ?_, ?_, ?_⟩ <;>
    simp [mltiSystem4ToMLTISystem, projReducedSystem, tensor4ToTensor_mul,
      tensor4ToTensor_transpose]

/-- Discrete-time Petrov–Galerkin residual orthogonality and output compatibility: when `Vᵀ * V = 1`
and `Xhat := discreteState (mltiSystem4ToMLTISystem (projReducedSystem sys V)) X₀ u`, the lifted
trajectory `X k := V_mat *ᵥ Xhat k` makes the discrete state residual orthogonal to `V` and matches
the reduced output. -/
theorem projReducedSystem_petrovGalerkin {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ)
    (hV : Vᵀ * V = 1) (X₀ : StateTensor ![M₁, M₂] ℝ) (u : ℕ → StateTensor ![K₁, K₂] ℝ)
    (k : ℕ) :
    let V_mat := tensor4ToTensor J₁ J₂ M₁ M₂ ℝ V
    let sys_full := mltiSystem4ToMLTISystem sys
    let sys_red := mltiSystem4ToMLTISystem (projReducedSystem sys V)
    let Xhat := discreteState sys_red X₀ u
    let X : ℕ → StateTensor ![J₁, J₂] ℝ := fun n ↦ V_mat *ᵥ Xhat n
    V_matᵀ *ᵥ (X (k + 1) - sys_full.A *ᵥ X k - sys_full.B *ᵥ u k) = 0 ∧
      discreteOutput sys_red X₀ u k = sys_full.C *ᵥ X k := by
  intro V_mat sys_full sys_red Xhat X
  obtain ⟨hVtV, hredA, hredB, hredC⟩ := mltiSystem4ToMLTISystem_projReduced sys V hV
  constructor
  · have hstep : Xhat (k + 1) = sys_red.A *ᵥ Xhat k + sys_red.B *ᵥ u k := rfl
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    dsimp only [X]
    simp only [V_mat, sys_full, sys_red, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec, hstep,
      hredA, hredB]
    abel
  · change sys_red.C *ᵥ Xhat k = sys_full.C *ᵥ (V_mat *ᵥ Xhat k)
    rw [hredC, Matrix.mulVec_mulVec]

/-- Continuous-time reduced MLTI ODE satisfaction and Petrov–Galerkin projected ODE residual
vanishing when `Vᵀ * V = 1`. -/
theorem projReducedSystem_continuousState_hasDerivAt {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ)
    (hV : Vᵀ * V = 1) (X₀ : StateTensor ![M₁, M₂] ℝ) {u : ℝ → StateTensor ![K₁, K₂] ℝ}
    (hu : Continuous u) (t : ℝ) :
    let V_mat := tensor4ToTensor J₁ J₂ M₁ M₂ ℝ V
    let sys_full := mltiSystem4ToMLTISystem sys
    let sys_red := mltiSystem4ToMLTISystem (projReducedSystem sys V)
    let Xhat := continuousState sys_red X₀ u
    let X : ℝ → StateTensor ![J₁, J₂] ℝ := fun τ ↦ V_mat *ᵥ Xhat τ
    HasDerivAt Xhat (sys_red.A *ᵥ Xhat t + sys_red.B *ᵥ u t) t ∧
      HasDerivAt X (V_mat *ᵥ (sys_red.A *ᵥ Xhat t + sys_red.B *ᵥ u t)) t ∧
      V_matᵀ *ᵥ ((V_mat *ᵥ (sys_red.A *ᵥ Xhat t + sys_red.B *ᵥ u t)) -
        sys_full.A *ᵥ X t - sys_full.B *ᵥ u t) = 0 ∧
      continuousOutput sys_red X₀ u t = sys_full.C *ᵥ X t := by
  intro V_mat sys_full sys_red Xhat X
  obtain ⟨hVtV, hredA, hredB, hredC⟩ := mltiSystem4ToMLTISystem_projReduced sys V hV
  have hd_hat := continuousState_hasDerivAt sys_red X₀ hu t
  let V_clm : StateTensor ![M₁, M₂] ℝ →L[ℝ] StateTensor ![J₁, J₂] ℝ :=
    LinearMap.toContinuousLinearMap V_mat.mulVecLin
  refine ⟨hd_hat, V_clm.hasFDerivAt.comp_hasDerivAt t hd_hat, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    dsimp only [X]
    simp only [V_mat, sys_full, sys_red, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec,
      hredA, hredB]
    abel
  · change sys_red.C *ᵥ Xhat t = sys_full.C *ᵥ (V_mat *ᵥ Xhat t)
    rw [hredC, Matrix.mulVec_mulVec]

/-- Left-multiplication linear map `Z ↦ V * Z` on 4th-order tensors, whose range is the
left-Einstein column space of `V`. -/
def leftMulLinearMap {J₁ J₂ K₁ K₂ M₁ M₂ : ℕ} (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    Tensor4 M₁ M₂ K₁ K₂ ℝ →ₗ[ℝ] Tensor4 J₁ J₂ K₁ K₂ ℝ where
  toFun Z := V * Z
  map_add' _ _ := Matrix.mul_add V _ _
  map_smul' c Z := Matrix.mul_smul V c Z

@[simp]
theorem leftMulLinearMap_apply {J₁ J₂ K₁ K₂ M₁ M₂ : ℕ} (V : Tensor4 J₁ J₂ M₁ M₂ ℝ)
    (Z : Tensor4 M₁ M₂ K₁ K₂ ℝ) :
    leftMulLinearMap V Z = V * Z := by rfl

private lemma psiUnfold4_projReducedSystem_A {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    psiUnfold4 M₁ M₂ M₁ M₂ ℝ (projReducedSystem sys V).A =
      (psiUnfold4 J₁ J₂ M₁ M₂ ℝ V)ᵀ * psiUnfold4 J₁ J₂ J₁ J₂ ℝ sys.A *
        psiUnfold4 J₁ J₂ M₁ M₂ ℝ V := by
  rw [projReducedSystem_A, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_transpose, Matrix.mul_assoc]

private lemma psiUnfold4_projReducedSystem_B {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    psiUnfold4 M₁ M₂ K₁ K₂ ℝ (projReducedSystem sys V).B =
      (psiUnfold4 J₁ J₂ M₁ M₂ ℝ V)ᵀ * psiUnfold4 J₁ J₂ K₁ K₂ ℝ sys.B := by
  rw [projReducedSystem_B, psiUnfold4_mul, psiUnfold4_transpose]

private lemma psiUnfold4_projReducedSystem_C {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) :
    psiUnfold4 I₁ I₂ M₁ M₂ ℝ (projReducedSystem sys V).C =
      psiUnfold4 I₁ I₂ J₁ J₂ ℝ sys.C * psiUnfold4 J₁ J₂ M₁ M₂ ℝ V := by
  rw [projReducedSystem_C, psiUnfold4_mul]

private lemma psiUnfold4_pow {J₁ J₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 J₁ J₂ J₁ J₂ R) :
    ∀ k : ℕ, psiUnfold4 J₁ J₂ J₁ J₂ R (A ^ k) = (psiUnfold4 J₁ J₂ J₁ J₂ R A) ^ k
  | 0 => by simpa using psiUnfold4_one J₁ J₂ R
  | k + 1 => by rw [pow_succ, pow_succ, psiUnfold4_mul, psiUnfold4_pow A k]

theorem tensorKrylovSubspace_le_range_iff_blockPosKrylovSubspace_le
    {J₁ J₂ K₁ K₂ M₁ M₂ : ℕ} (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ)
    (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) (k : ℕ) :
    tensorKrylovSubspace A B k ≤ LinearMap.range (leftMulLinearMap V) ↔
      Matrix.blockPosKrylovSubspace (psiUnfold4 J₁ J₂ J₁ J₂ ℝ A)
        (psiUnfold4 J₁ J₂ K₁ K₂ ℝ B) k ≤
        LinearMap.range (psiUnfold4 J₁ J₂ M₁ M₂ ℝ V).mulVecLin := by
  rw [Matrix.blockPosKrylovSubspace_le_iff]
  constructor
  · intro hsub j hj _ ⟨u, hu⟩
    obtain ⟨Z, hZ⟩ := hsub (pow_mul_mem_tensorKrylovSubspace A B hj)
    have hmul : (psiUnfold4 J₁ J₂ J₁ J₂ ℝ A) ^ j * psiUnfold4 J₁ J₂ K₁ K₂ ℝ B =
        psiUnfold4 J₁ J₂ M₁ M₂ ℝ V * psiUnfold4 M₁ M₂ K₁ K₂ ℝ Z := by
      rw [← psiUnfold4_pow, ← psiUnfold4_mul, ← psiUnfold4_mul, ← hZ]; rfl
    refine ⟨psiUnfold4 M₁ M₂ K₁ K₂ ℝ Z *ᵥ u, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hmul, ← hu]; rfl
  · intro hsub X hX
    rw [tensorKrylovSubspace_def] at hX
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ Submodule.smul_mem _ c hx) hX
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨Zₘ, hZₘ⟩ := Matrix.exists_eq_mul_of_range_le (hsub j hj)
    refine ⟨(psiUnfold4 M₁ M₂ K₁ K₂ ℝ).symm Zₘ, ?_⟩
    apply (psiUnfold4 J₁ J₂ K₁ K₂ ℝ).injective
    rw [leftMulLinearMap_apply, psiUnfold4_mul, (psiUnfold4 M₁ M₂ K₁ K₂ ℝ).apply_symm_apply,
      ← hZₘ, psiUnfold4_mul, psiUnfold4_pow]

/-- Exact moment matching at `s = ∞` for `projReducedSystem`: when `Vᵀ * V = 1` and
`tensorKrylovSubspace sys.A sys.B k ≤ LinearMap.range (leftMulLinearMap V)`, the full and reduced
systems match all Krylov blocks `sys.A ^ j * sys.B` and Markov blocks `sys.C * (sys.A ^ j * sys.B)`
for `j < k`. -/
theorem projReducedSystem_moment_match_infty {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) (k : ℕ)
    (hV : Vᵀ * V = 1)
    (hsub : tensorKrylovSubspace sys.A sys.B k ≤ LinearMap.range (leftMulLinearMap V)) :
    ∀ j < k,
      sys.A ^ j * sys.B = V * ((projReducedSystem sys V).A ^ j * (projReducedSystem sys V).B) ∧
      sys.C * (sys.A ^ j * sys.B) =
        (projReducedSystem sys V).C *
          ((projReducedSystem sys V).A ^ j * (projReducedSystem sys V).B) := by
  let Eₘ : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ := 1
  let Aₘ := psiUnfold4 J₁ J₂ J₁ J₂ ℝ sys.A
  let Bₘ := psiUnfold4 J₁ J₂ K₁ K₂ ℝ sys.B
  let Cₘ := psiUnfold4 I₁ I₂ J₁ J₂ ℝ sys.C
  let Vₘ := psiUnfold4 J₁ J₂ M₁ M₂ ℝ V
  have hVtVₘ : Vₘᵀ * Eₘ * Vₘ = 1 := by
    rw [Matrix.mul_one, ← psiUnfold4_transpose, ← psiUnfold4_mul, hV, psiUnfold4_one]
  have hsubₘ : Matrix.blockPosKrylovSubspace (Eₘ⁻¹ * Aₘ) (Eₘ⁻¹ * Bₘ) k ≤
      LinearMap.range Vₘ.mulVecLin := by
    simpa only [Eₘ, inv_one, Matrix.one_mul] using
      (tensorKrylovSubspace_le_range_iff_blockPosKrylovSubspace_le sys.A sys.B V k).mp hsub
  have hmom := Matrix.petrovGalerkin_moment_match_infty Eₘ Aₘ Bₘ Vₘ Vₘ k isUnit_one
    (by rw [hVtVₘ]; exact isUnit_one) hsubₘ
  have hmark := Matrix.petrovGalerkin_markov_match_infty Eₘ Aₘ Bₘ Cₘ Vₘ Vₘ k isUnit_one
    (by rw [hVtVₘ]; exact isUnit_one) hsubₘ
  intro j hj
  have h1 := hmom j hj
  have h2 := hmark j hj
  rw [hVtVₘ] at h1 h2
  simp only [Eₘ, inv_one, Matrix.one_mul] at h1 h2
  constructor
  · apply (psiUnfold4 J₁ J₂ K₁ K₂ ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_pow, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_pow,
      psiUnfold4_projReducedSystem_A, psiUnfold4_projReducedSystem_B]
    simpa [Aₘ, Bₘ, Vₘ, Matrix.mul_assoc] using h1
  · apply (psiUnfold4 I₁ I₂ K₁ K₂ ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_pow, psiUnfold4_mul, psiUnfold4_mul,
      psiUnfold4_pow, psiUnfold4_projReducedSystem_A, psiUnfold4_projReducedSystem_B,
      psiUnfold4_projReducedSystem_C]
    simpa [Aₘ, Bₘ, Cₘ, Vₘ, Matrix.mul_assoc] using h2

/-- Petrov–Galerkin resolvent and transfer-function block interpolation for `projReducedSystem`. -/
theorem projReducedSystem_resolvent_block_interp {J₁ J₂ K₁ K₂ I₁ I₂ M₁ M₂ P₁ P₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (D : Tensor4 K₁ K₂ P₁ P₂ ℝ)
    (V : Tensor4 J₁ J₂ M₁ M₂ ℝ) (s : ℝ)
    (hfull : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hred : IsUnit (s • (1 : Tensor4 M₁ M₂ M₁ M₂ ℝ) - (projReducedSystem sys V).A))
    (hV : Vᵀ * V = 1)
    (hrange : ∃ Z : Tensor4 M₁ M₂ P₁ P₂ ℝ,
      (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ * (sys.B * D) = V * Z) :
    (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ * (sys.B * D) =
      V * ((s • (1 : Tensor4 M₁ M₂ M₁ M₂ ℝ) - (projReducedSystem sys V).A)⁻¹ *
        ((projReducedSystem sys V).B * D)) ∧
      sys.transfer s * D = (projReducedSystem sys V).transfer s * D := by
  let Eₘ : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ := 1
  let Aₘ := psiUnfold4 J₁ J₂ J₁ J₂ ℝ sys.A
  let Bₘ := psiUnfold4 J₁ J₂ K₁ K₂ ℝ sys.B
  let Cₘ := psiUnfold4 I₁ I₂ J₁ J₂ ℝ sys.C
  let Dₘ := psiUnfold4 K₁ K₂ P₁ P₂ ℝ D
  let Vₘ := psiUnfold4 J₁ J₂ M₁ M₂ ℝ V
  have hVtVₘ : Vₘᵀ * Eₘ * Vₘ = 1 := by
    rw [Matrix.mul_one, ← psiUnfold4_transpose, ← psiUnfold4_mul, hV, psiUnfold4_one]
  have hfullₘ : IsUnit (s • Eₘ - Aₘ) := by
    dsimp only [Eₘ, Aₘ]
    rw [← psiUnfold4_one, ← map_smul, ← map_sub, ← psiUnfold4_isUnit_iff]
    exact hfull
  have hredₘ : IsUnit (s • (Vₘᵀ * Eₘ * Vₘ) - Vₘᵀ * Aₘ * Vₘ) := by
    rw [hVtVₘ, ← psiUnfold4_projReducedSystem_A, ← psiUnfold4_one, ← map_smul, ← map_sub,
      ← psiUnfold4_isUnit_iff]
    exact hred
  have hrangeₘ : ∃ Zₘ : Matrix (Fin (M₁ * M₂)) (Fin (P₁ * P₂)) ℝ,
      (s • Eₘ - Aₘ)⁻¹ * (Bₘ * Dₘ) = Vₘ * Zₘ := by
    obtain ⟨Z, hZ⟩ := hrange
    refine ⟨psiUnfold4 M₁ M₂ P₁ P₂ ℝ Z, ?_⟩
    rw [← psiUnfold4_mul V Z, ← hZ, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_inv, map_sub,
      map_smul, psiUnfold4_one]
  have hres := Matrix.petrovGalerkin_resolvent_block_interp Eₘ Aₘ Bₘ Dₘ Vₘ Vₘ s hfullₘ hredₘ hrangeₘ
  have htf := Matrix.petrovGalerkin_pencilTransfer_block_interp Eₘ Aₘ Bₘ Cₘ Dₘ Vₘ Vₘ s hfullₘ
    hredₘ hrangeₘ
  rw [hVtVₘ] at hres htf
  constructor
  · apply (psiUnfold4 J₁ J₂ P₁ P₂ ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_inv, map_sub, map_smul, psiUnfold4_one,
      psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_inv, map_sub, map_smul,
      psiUnfold4_one, psiUnfold4_projReducedSystem_A, psiUnfold4_projReducedSystem_B]
    simpa [Eₘ, Aₘ, Bₘ, Dₘ, Vₘ, Matrix.mul_assoc] using hres
  · apply (psiUnfold4 I₁ I₂ P₁ P₂ ℝ).injective
    change psiUnfold4 I₁ I₂ P₁ P₂ ℝ
        ((sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ * sys.B) * D) =
      psiUnfold4 I₁ I₂ P₁ P₂ ℝ
        (((projReducedSystem sys V).C *
          (s • (1 : Tensor4 M₁ M₂ M₁ M₂ ℝ) - (projReducedSystem sys V).A)⁻¹ *
          (projReducedSystem sys V).B) * D)
    simp only [psiUnfold4_mul, psiUnfold4_inv, map_sub, map_smul, psiUnfold4_one,
      psiUnfold4_projReducedSystem_A, psiUnfold4_projReducedSystem_B,
      psiUnfold4_projReducedSystem_C]
    simpa [Matrix.pencilTransfer_def, Eₘ, Aₘ, Bₘ, Cₘ, Dₘ, Vₘ, Matrix.mul_assoc] using htf

/-! ### 2. Classic Global Krylov Reduced Model & Exact Error Bound -/

private lemma circledast_sub_left {m n K₁ K₂ : ℕ} {R : Type*} [Ring R]
    (P Q : Matrix (Fin m) (Fin n) R) (J : Tensor4 K₁ K₂ K₁ K₂ R) :
    circledast (P - Q) J = circledast P J - circledast Q J := by
  rw [sub_eq_add_neg, circledast_add_left, ← neg_one_smul R Q]
  have hneg : circledast ((-1 : R) • Q) J = (-1 : R) • circledast Q J := by
    ext ⟨k₁, kp⟩ ⟨i₁, ip⟩
    rw [← finProdFinEquiv.apply_symm_apply kp, ← finProdFinEquiv.apply_symm_apply ip]
    rcases finProdFinEquiv.symm kp with ⟨r, k₂⟩
    rcases finProdFinEquiv.symm ip with ⟨s, i₂⟩
    simp
  rw [hneg, neg_one_smul, ← sub_eq_add_neg]

private lemma circledast_inv_one {m K₁ K₂ : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin m) (Fin m) R} (hP : IsUnit P) :
    (circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ R))⁻¹ =
      circledast P⁻¹ (1 : Tensor4 K₁ K₂ K₁ K₂ R) := by
  classical
  refine Matrix.inv_eq_right_inv ?_
  rw [← circledast_mul_one, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
    circledast_one_left_one]

private lemma diamondProd_sub_right' {m n J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommRing R]
    (E : Tensor4 J₁ J₂ K₁ (m * K₂) R) (F G : Tensor4 J₁ J₂ K₁ (n * K₂) R) :
    diamondProd E (F - G) = diamondProd E F - diamondProd E G := by
  rw [sub_eq_add_neg, diamondProd_add_right, ← neg_one_smul R G, diamondProd_smul_right]
  simp [sub_eq_add_neg]

private lemma rowBlockSeq_singleton_mul_left {I₁ I₂ J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor4 I₁ I₂ J₁ J₂ R) (B : Tensor4 J₁ J₂ K₁ K₂ R) :
    A * rowBlockSeq ![B] = rowBlockSeq ![A * B] := by
  rw [rowBlockSeq_mul_left]; congr 1; ext r j k; fin_cases r; rfl

private lemma norm_rowBlockSeq_singleton {J₁ J₂ K₁ K₂ : ℕ} (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ‖rowBlockSeq ![X]‖ = ‖X‖ := by
  have hsq : ‖rowBlockSeq ![X]‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← tensor4Inner_self_eq_norm_sq, ← tensor4Inner_self_eq_norm_sq]
    simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun k₁ kp ↦ ∑ j : Fin J₁ × Fin J₂,
        rowBlockSeq ![X] j (k₁, kp) * rowBlockSeq ![X] j (k₁, kp)),
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
    simp only [rowBlockSeq_apply, Matrix.cons_val_zero]
    rw [Finset.sum_comm]
    calc ∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, ∑ j : Fin J₁ × Fin J₂, X j (k₁, k₂) * X j (k₁, k₂)
        = ∑ k₁ : Fin K₁, ∑ j : Fin J₁ × Fin J₂, ∑ k₂ : Fin K₂, X j (k₁, k₂) * X j (k₁, k₂) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin J₁ × Fin J₂, ∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, X j (k₁, k₂) * X j (k₁, k₂) :=
          Finset.sum_comm
      _ = ∑ j : Fin J₁ × Fin J₂, ∑ i : Fin K₁ × Fin K₂, X j i * X j i :=
          Finset.sum_congr rfl fun j _ ↦
            (Fintype.sum_prod_type (fun i : Fin K₁ × Fin K₂ ↦ X j i * X j i)).symm
      _ = ∑ i : Fin K₁ × Fin K₂, ∑ j : Fin J₁ × Fin J₂, X j i * X j i := Finset.sum_comm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Classic tensor global Krylov reduced MLTI system `(H_m ⊛ I_K, (‖B‖ e_1) ⊛ I_K, C * 𝒱̃_m)`. -/
noncomputable def classicKrylovReducedSystem {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    MLTISystem4 K₁ (m * K₂) K₁ (1 * K₂) I₁ I₂ where
  A := circledast (globalArnoldiH sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  B := circledast (Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0)
    (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  C := sys.C * globalArnoldiBasis sys.A sys.B m

@[simp]
theorem classicKrylovReducedSystem_A {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (classicKrylovReducedSystem sys m).A =
      circledast (globalArnoldiH sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

@[simp]
theorem classicKrylovReducedSystem_B {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (classicKrylovReducedSystem sys m).B =
      circledast (Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

@[simp]
theorem classicKrylovReducedSystem_C {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (classicKrylovReducedSystem sys m).C = sys.C * globalArnoldiBasis sys.A sys.B m := by rfl

private lemma globalArnoldiBasis_mul_B_vec {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m) :
    globalArnoldiBasis A B m *
      circledast (Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖B‖ else 0)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) = rowBlockSeq ![B] := by
  change rowBlockSeq (fun r : Fin m ↦ globalArnoldiTensor A B r) *
      circledast (Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖B‖ else 0)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) = rowBlockSeq ![B]
  rw [rowBlockSeq_mul_circledast_one]; congr 1; ext s j k; fin_cases s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp only [↓reduceIte, globalArnoldiTensor_zero, Matrix.smul_apply, smul_eq_mul]
    by_cases hB : B = 0
    · simp [hB]
    · rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hB), one_mul]; rfl
  · intro r _ hr; have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h); simp [hr0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Galerkin residual condition for the classic global Krylov system:
`𝒱̃_mᵀ ⋄ (B - (s I - A) * (𝒱̃_m * (y ⊛ I_K))) = 0 ↔ (s I_m - H_m) * y = ‖B‖ e_1`. -/
theorem classicKrylov_galerkin_iff {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank ℝ (tensorKrylovSubspace sys.A sys.B m) = m)
    (s : ℝ) (y : Matrix (Fin m) (Fin 1) ℝ) :
    diamondProd (globalArnoldiBasis sys.A sys.B m)
        (rowBlockSeq ![sys.B] -
          (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A) *
            (globalArnoldiBasis sys.A sys.B m *
              circledast y (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ))) = 0 ↔
      (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m) * y =
        Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0 := by
  let V := globalArnoldiBasis sys.A sys.B m
  let H := globalArnoldiH sys.A sys.B m
  let Bₘ : Matrix (Fin m) (Fin 1) ℝ :=
    Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
  have hVV : diamondProd V V = 1 := globalArnoldiBasis_diamond_self sys.A sys.B hdim
  have hVAV : diamondProd V (sys.A * V) = H := globalArnoldi_hessenberg_sq sys.A sys.B hdim
  have h1 : diamondProd V (rowBlockSeq ![sys.B]) = Bₘ := by
    rw [(globalArnoldiBasis_mul_B_vec sys.A sys.B hm).symm, diamondProd_mul_circledast, hVV,
      Matrix.one_mul]
  have h2 : diamondProd V
      ((s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A) *
        (V * circledast y (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ))) =
      (s • (1 : Matrix (Fin m) (Fin m) ℝ) - H) * y := by
    rw [← Matrix.mul_assoc, diamondProd_mul_circledast, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, diamondProd_sub_right', diamondProd_smul_right, hVV, hVAV]
  rw [diamondProd_sub_right', h1, h2, sub_eq_zero, eq_comm]

/-- Explicit expression for the classic global Krylov reduced transfer function:
`F_m(s) = (C * 𝒱̃_m) * (((s I_m - H_m)⁻¹ * (‖B‖ e_1)) ⊛ I_K)`. -/
theorem classicKrylovReduced_transfer_eq {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) (s : ℝ)
    (hH : IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)) :
    (classicKrylovReducedSystem sys m).transfer s =
      (sys.C * globalArnoldiBasis sys.A sys.B m) *
        circledast ((s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)⁻¹ *
          Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0)
          (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
  change (classicKrylovReducedSystem sys m).C *
    (s • (1 : Tensor4 K₁ (m * K₂) K₁ (m * K₂) ℝ) - (classicKrylovReducedSystem sys m).A)⁻¹ *
    (classicKrylovReducedSystem sys m).B = _
  rw [classicKrylovReducedSystem_C, classicKrylovReducedSystem_A, classicKrylovReducedSystem_B]
  have hsub : s • (1 : Tensor4 K₁ (m * K₂) K₁ (m * K₂) ℝ) -
      circledast (globalArnoldiH sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) =
      circledast (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    rw [← circledast_one_left_one (m := m) (K₁ := K₁) (K₂ := K₂) (R := ℝ),
      ← circledast_smul_left, ← circledast_sub_left]
  rw [hsub, circledast_inv_one hH, Matrix.mul_assoc, ← circledast_mul_one]

private lemma transfer_error_factor {J₁ J₂ K₁ K₂ I₁ I₂ m : ℕ}
    (C : Tensor4 I₁ I₂ J₁ J₂ ℝ) (S_A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (hSA : IsUnit S_A)
    (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (V : Tensor4 J₁ J₂ K₁ (m * K₂) ℝ)
    (X : Matrix (Fin m) (Fin 1) ℝ) (E : Tensor4 J₁ J₂ K₁ (1 * K₂) ℝ)
    (hdiff : rowBlockSeq ![B] - S_A * (V * circledast X (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) = E) :
    C * (S_A⁻¹ * rowBlockSeq ![B]) - (C * V) * circledast X (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) =
      C * S_A⁻¹ * E := by
  have hinv : S_A⁻¹ * S_A = 1 :=
    Matrix.nonsing_inv_mul S_A ((Matrix.isUnit_iff_isUnit_det S_A).mp hSA)
  calc C * (S_A⁻¹ * rowBlockSeq ![B]) - (C * V) * circledast X (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
      = C * S_A⁻¹ * rowBlockSeq ![B] -
          C * (S_A⁻¹ * S_A) * (V * circledast X (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
        rw [hinv, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = C * S_A⁻¹ * (rowBlockSeq ![B] - S_A * (V * circledast X (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ))) := by
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = C * S_A⁻¹ * E := by rw [hdiff]

/-- Exact transfer-function error identity for the classic tensor global Krylov reduced system. -/
theorem classicKrylov_transfer_error_eq {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (hA : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hH : IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)) :
    let emT : Matrix (Fin 1) (Fin m) ℝ :=
      Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ if (c : ℕ) + 1 = m then (1 : ℝ) else 0
    let Bₘ : Matrix (Fin m) (Fin 1) ℝ :=
      Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
    rowBlockSeq ![sys.transfer s] - (classicKrylovReducedSystem sys m).transfer s =
      sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ *
        (globalArnoldiSubdiag sys.A sys.B (m - 1) •
          (rowBlockSeq ![globalArnoldiTensor sys.A sys.B m] *
            circledast (emT *
              (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)⁻¹ * Bₘ)
              (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ))) := by
  dsimp only
  let emT : Matrix (Fin 1) (Fin m) ℝ :=
    Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ if (c : ℕ) + 1 = m then (1 : ℝ) else 0
  let Bₘ : Matrix (Fin m) (Fin 1) ℝ :=
    Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
  let V := globalArnoldiBasis sys.A sys.B m
  let S_A := s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A
  let S_H := s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m
  have hS_H_inv : S_H * S_H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_H ((Matrix.isUnit_iff_isUnit_det S_H).mp hH)
  rw [show rowBlockSeq ![sys.transfer s] = sys.C * (S_A⁻¹ * rowBlockSeq ![sys.B]) by
    change rowBlockSeq ![sys.C * S_A⁻¹ * sys.B] = _
    rw [Matrix.mul_assoc, ← rowBlockSeq_singleton_mul_left, ← rowBlockSeq_singleton_mul_left],
    classicKrylovReduced_transfer_eq sys m s hH]
  refine transfer_error_factor sys.C S_A hA sys.B V (S_H⁻¹ * Bₘ) _ ?_
  have hdecomp : S_A * V =
      V * circledast S_H (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) -
        globalArnoldiSubdiag sys.A sys.B (m - 1) •
          (rowBlockSeq ![globalArnoldiTensor sys.A sys.B m] *
            circledast emT (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
    have hA_mul := (globalArnoldi_decomp sys.A sys.B m).2
    dsimp only [S_A, S_H, V, emT] at hA_mul ⊢
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hA_mul, circledast_sub_left,
      circledast_smul_left, circledast_one_left_one, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one]
    abel
  rw [← Matrix.mul_assoc, hdecomp, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc V,
    ← circledast_mul_one, ← Matrix.mul_assoc S_H, hS_H_inv, Matrix.one_mul,
    globalArnoldiBasis_mul_B_vec sys.A sys.B hm,
    Matrix.mul_assoc (rowBlockSeq ![globalArnoldiTensor sys.A sys.B m]),
    ← circledast_mul_one, ← Matrix.mul_assoc emT]
  abel

/-- Repaired Frobenius error bound for the classic tensor global Krylov reduced system
(without the spurious `𝒱̃_m` factor inside `‖C * (sI - A)⁻¹‖`). -/
theorem classicKrylov_transfer_error_norm_le {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (hA : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hH : IsUnit (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)) :
    let emT : Matrix (Fin 1) (Fin m) ℝ :=
      Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ if (c : ℕ) + 1 = m then (1 : ℝ) else 0
    let Bₘ : Matrix (Fin m) (Fin 1) ℝ :=
      Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
    ‖rowBlockSeq ![sys.transfer s] - (classicKrylovReducedSystem sys m).transfer s‖ ≤
      ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
        ‖globalArnoldiSubdiag sys.A sys.B (m - 1) •
          circledast (emT *
            (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)⁻¹ * Bₘ)
            (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)‖ := by
  dsimp only
  rw [classicKrylov_transfer_error_eq sys hm s hA hH]
  set emT : Matrix (Fin 1) (Fin m) ℝ :=
    Matrix.of fun (_ : Fin 1) (c : Fin m) ↦ if (c : ℕ) + 1 = m then (1 : ℝ) else 0
  set Bₘ : Matrix (Fin m) (Fin 1) ℝ :=
    Matrix.of fun (r : Fin m) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
  set M := circledast
    (emT * (s • (1 : Matrix (Fin m) (Fin m) ℝ) - globalArnoldiH sys.A sys.B m)⁻¹ * Bₘ)
    (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  set v := rowBlockSeq ![globalArnoldiTensor sys.A sys.B m]
  rw [(Matrix.mul_smul v _ M).symm]
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_rowBlockSeq_singleton]
    exact globalArnoldiTensor_norm_le sys.A sys.B m
  refine (norm_tensor4_mul_le _ _).trans ?_
  calc
    ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
        ‖v * (globalArnoldiSubdiag sys.A sys.B (m - 1) • M)‖
        ≤ ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
          (‖v‖ * ‖globalArnoldiSubdiag sys.A sys.B (m - 1) • M‖) := by
          gcongr; exact norm_tensor4_mul_le _ _
    _ ≤ ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
          (1 * ‖globalArnoldiSubdiag sys.A sys.B (m - 1) • M‖) := by gcongr
    _ = ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
          ‖globalArnoldiSubdiag sys.A sys.B (m - 1) • M‖ := by rw [one_mul]

private lemma sum_fin_one_two {M : Type*} [AddCommMonoid M] (f : Fin (1 * 2) → M) :
    (∑ i : Fin (1 * 2), f i) = f 0 + f 1 := Fin.sum_univ_two f

/-- Counterexample refuting the paper's printed inequality with the extra `𝒱̃_m` factor inside
`‖C * 𝒱̃_m * (sI - A)⁻¹‖`: on a well-typed `1 × 2 × 1 × 2` system at `m = 1, s = 1`, `C * 𝒱̃_1 = 0`
makes the printed RHS `0`, whereas `‖F(1) - F_1(1)‖ = 1 > 0`. -/
theorem prop3_1_spurious_basis_counterexample :
    ∃ (sys : MLTISystem4 1 2 1 2 1 2),
      IsUnit ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A) ∧
      IsUnit ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - globalArnoldiH sys.A sys.B 1) ∧
      let e1T : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of fun (_ : Fin 1) (c : Fin 1) ↦ if (c : ℕ) + 1 = 1 then (1 : ℝ) else 0
      let B₁ : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of fun (r : Fin 1) (_ : Fin 1) ↦ if (r : ℕ) = 0 then ‖sys.B‖ else 0
      ‖sys.C * globalArnoldiBasis sys.A sys.B 1 *
          ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A)⁻¹‖ *
        ‖globalArnoldiSubdiag sys.A sys.B 0 •
          ((circledast (e1T *
            ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - globalArnoldiH sys.A sys.B 1)⁻¹)
            (1 : Tensor4 1 2 1 2 ℝ)) *
            circledast B₁ (1 : Tensor4 1 2 1 2 ℝ))‖ <
      ‖rowBlockSeq ![sys.transfer 1] - (classicKrylovReducedSystem sys 1).transfer 1‖ := by
  let Aₘ : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := ![![0, 0], ![1, 0]]
  let Bₘ : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := ![![1, 0], ![0, 0]]
  let Cₘ : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := ![![0, 1], ![0, 0]]
  let SAₘ : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := ![![1, 0], ![-1, 1]]
  let SA_invₘ : Matrix (Fin (1 * 2)) (Fin (1 * 2)) ℝ := ![![1, 0], ![1, 1]]
  let sys : MLTISystem4 1 2 1 2 1 2 :=
    { A := (psiUnfold4 1 2 1 2 ℝ).symm Aₘ
      B := (psiUnfold4 1 2 1 2 ℝ).symm Bₘ
      C := (psiUnfold4 1 2 1 2 ℝ).symm Cₘ }
  have hA_psi : psiUnfold4 1 2 1 2 ℝ sys.A = Aₘ := (psiUnfold4 1 2 1 2 ℝ).apply_symm_apply Aₘ
  have hB_psi : psiUnfold4 1 2 1 2 ℝ sys.B = Bₘ := (psiUnfold4 1 2 1 2 ℝ).apply_symm_apply Bₘ
  have hC_psi : psiUnfold4 1 2 1 2 ℝ sys.C = Cₘ := (psiUnfold4 1 2 1 2 ℝ).apply_symm_apply Cₘ
  have hSA_eq : psiUnfold4 1 2 1 2 ℝ ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A) = SAₘ := by
    rw [map_sub, map_smul, psiUnfold4_one, hA_psi]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [Aₘ, SAₘ]
  have hSA_inv_eq :
      psiUnfold4 1 2 1 2 ℝ ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A)⁻¹ = SA_invₘ := by
    rw [psiUnfold4_inv, hSA_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, sum_fin_one_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [SAₘ, SA_invₘ]
  have hA_unit : IsUnit ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A) := by
    rw [psiUnfold4_isUnit_iff, hSA_eq]
    refine ⟨⟨SAₘ, SA_invₘ, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; simp only [Matrix.mul_apply, sum_fin_one_two, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp [SAₘ, SA_invₘ]
  have hB_norm : ‖sys.B‖ = 1 := by
    have hsq : ‖sys.B‖ ^ 2 = 1 := by
      rw [← tensor4Inner_self_eq_norm_sq, ← psiUnfold4_tensor4Inner, hB_psi]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        sum_fin_one_two]
      simp [Bₘ]
    nlinarith [norm_nonneg sys.B]
  have hV1_eq : globalArnoldiBasis sys.A sys.B 1 = sys.B := by
    ext j ⟨k₁, kp⟩
    have hkp : kp = finProdFinEquiv ((0 : Fin 1), kp) := Fin.ext (by simp [finProdFinEquiv])
    conv_lhs => rw [hkp]
    change rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r) j
        (k₁, finProdFinEquiv ((0 : Fin 1), kp)) = sys.B j (k₁, kp)
    rw [rowBlockSeq_apply]
    change globalArnoldiTensor sys.A sys.B 0 j (k₁, kp) = sys.B j (k₁, kp)
    rw [globalArnoldiTensor_zero, hB_norm, inv_one, one_smul]
  have hCV1 : sys.C * globalArnoldiBasis sys.A sys.B 1 = 0 := by
    rw [hV1_eq]
    apply (psiUnfold4 1 2 1 2 ℝ).injective
    rw [psiUnfold4_mul, hC_psi, hB_psi, map_zero]
    ext i j
    simp only [Matrix.mul_apply, sum_fin_one_two, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [Cₘ, Bₘ]
  have hH_eq : globalArnoldiH sys.A sys.B 1 = 0 := by
    have hdim : Module.finrank ℝ (tensorKrylovSubspace sys.A sys.B 1) = 1 := by
      rw [tensorKrylovSubspace_def]
      have hset : (fun r : ℕ ↦ sys.A ^ r * sys.B) '' Set.Iio 1 = {sys.B} := by
        ext x; simp only [Set.mem_image, Set.mem_Iio, Nat.lt_one_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨r, hr, hrx⟩ ↦ by subst hr; simpa using hrx.symm,
          fun hx ↦ ⟨0, rfl, by simpa using hx.symm⟩⟩
      rw [hset]
      exact finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hB_norm; norm_num at hB_norm)
    rw [← globalArnoldi_hessenberg_sq sys.A sys.B hdim]
    ext r c; fin_cases r; fin_cases c
    change diamondProd (rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r))
        (sys.A * rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r)) 0 0 = 0
    rw [diamondProd_apply, rowBlockSlice_rowBlockSeq, mul_rowBlockSeq, rowBlockSlice_rowBlockSeq]
    change tensor4Inner (globalArnoldiTensor sys.A sys.B 0)
      (sys.A * globalArnoldiTensor sys.A sys.B 0) = 0
    rw [globalArnoldiTensor_zero, hB_norm, inv_one, one_smul, ← psiUnfold4_tensor4Inner,
      psiUnfold4_mul, hB_psi, hA_psi]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sum_fin_one_two]
    simp [Bₘ, Aₘ]
  have hH_unit :
      IsUnit ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - globalArnoldiH sys.A sys.B 1) := by
    rw [hH_eq, sub_zero, one_smul]; exact isUnit_one
  have hred0 : (classicKrylovReducedSystem sys 1).transfer 1 = 0 := by
    change (classicKrylovReducedSystem sys 1).C *
      ((1 : ℝ) • (1 : Tensor4 1 (1 * 2) 1 (1 * 2) ℝ) -
        (classicKrylovReducedSystem sys 1).A)⁻¹ * (classicKrylovReducedSystem sys 1).B = 0
    rw [classicKrylovReducedSystem_C, hCV1, Matrix.zero_mul, Matrix.zero_mul]
  have hF_eq : sys.transfer 1 = sys.B := by
    apply (psiUnfold4 1 2 1 2 ℝ).injective
    change psiUnfold4 1 2 1 2 ℝ
        (sys.C * ((1 : ℝ) • (1 : Tensor4 1 2 1 2 ℝ) - sys.A)⁻¹ * sys.B) =
      psiUnfold4 1 2 1 2 ℝ sys.B
    rw [psiUnfold4_mul, psiUnfold4_mul, hC_psi, hB_psi, hSA_inv_eq]
    ext i j
    simp only [Matrix.mul_apply, sum_fin_one_two]
    fin_cases i <;> fin_cases j <;> simp [Cₘ, SA_invₘ, Bₘ]
  refine ⟨sys, hA_unit, hH_unit, ?_⟩
  simp only [hCV1, norm_zero, zero_mul, hred0, sub_zero, norm_rowBlockSeq_singleton,
    hF_eq, hB_norm, zero_lt_one]

/-! ### 3. Extended Global Krylov Reduced Model & Error Bound -/

/-- Extended tensor global Krylov reduced MLTI system
`(T_m ⊛ I_K, (𝒱̃_{2m}ᵀ ⋄ B) ⊛ I_K, C * 𝒱̃_{2m})`. -/
noncomputable def extKrylovReducedSystem {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    MLTISystem4 K₁ (2 * m * K₂) K₁ (1 * K₂) I₁ I₂ where
  A := circledast (tegaT sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  B := circledast (diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
    (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  C := sys.C * tegaBasis sys.A sys.B m

@[simp]
theorem extKrylovReducedSystem_A {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (extKrylovReducedSystem sys m).A =
      circledast (tegaT sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

@[simp]
theorem extKrylovReducedSystem_B {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (extKrylovReducedSystem sys m).B =
      circledast (diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by rfl

@[simp]
theorem extKrylovReducedSystem_C {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) :
    (extKrylovReducedSystem sys m).C = sys.C * tegaBasis sys.A sys.B m := by rfl

private lemma tegaBasis_diamond_self_pos {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ} (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    diamondProd (tegaBasis A B m) (tegaBasis A B m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact tegaBasis_diamond_self A B hω (fun r hr ↦ hh r (Nat.lt_succ_of_lt hr))

/-- Under non-breakdown, the input tensor of `extKrylovReducedSystem` simplifies to
`(ω₁₁ e_1^{(2m)}) ⊛ I_K` and `|B|₂ = 𝒱̃_{2m} * B_m`. -/
theorem extKrylovReducedSystem_B_eq {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) {m : ℕ} (hm : 0 < m)
    (hω : 0 < tegaOmega sys.A sys.B 0 0 ∧ 0 < tegaOmega sys.A sys.B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock sys.A sys.B r 0 0 ∧ 0 < tegaHSubBlock sys.A sys.B r 1 1) :
    (extKrylovReducedSystem sys m).B =
      circledast (Matrix.of fun (r : Fin (2 * m)) (_ : Fin 1) ↦
        if (r : ℕ) = 0 then tegaOmega sys.A sys.B 0 0 else 0)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) ∧
      rowBlockSeq ![sys.B] = tegaBasis sys.A sys.B m * (extKrylovReducedSystem sys m).B := by
  let Bₑ : Matrix (Fin (2 * m)) (Fin 1) ℝ := Matrix.of fun (r : Fin (2 * m)) (_ : Fin 1) ↦
    if (r : ℕ) = 0 then tegaOmega sys.A sys.B 0 0 else 0
  have hB0 : sys.B = tegaOmega sys.A sys.B 0 0 • rowBlockSlice (tegaPair sys.A sys.B 0) 0 := by
    have hqr := globalQR2_mul (W := rowBlock2 sys.B (sys.A⁻¹ * sys.B))
      (by rw [← tegaOmega_def]; exact hω.1) (by rw [← tegaOmega_def]; exact hω.2)
    rw [← tegaOmega_def] at hqr
    rw [← tegaPair_zero_eq] at hqr
    have hs0 := congrArg (rowBlockSlice · 0) hqr
    have hlhs : rowBlockSlice (rowBlock2 sys.B (sys.A⁻¹ * sys.B)) 0 = sys.B := by ext j k; simp
    have hrhs : rowBlockSlice (tegaPair sys.A sys.B 0 *
        circledast (tegaOmega sys.A sys.B) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) 0 =
        tegaOmega sys.A sys.B 0 0 • rowBlockSlice (tegaPair sys.A sys.B 0) 0 := by
      conv_lhs => rw [← rowBlockSeq_rowBlockSlice (tegaPair sys.A sys.B 0),
        rowBlockSeq_mul_circledast_one, rowBlockSlice_rowBlockSeq]
      rw [Fin.sum_univ_two]
      have h10 : tegaOmega sys.A sys.B 1 0 = 0 := by
        rw [tegaOmega_def]; exact globalQR2R_one_zero _
      rw [h10, zero_smul, add_zero]
    rw [hlhs, hrhs] at hs0
    exact hs0
  have hmul : tegaBasis sys.A sys.B m * circledast Bₑ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) =
      rowBlockSeq ![sys.B] := by
    rw [tegaBasis_def, rowBlockSeq_mul_circledast_one]
    congr 1
    ext s j k
    fin_cases s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [Bₑ, Matrix.of_apply, ↓reduceIte]
      exact (congrFun (congrFun hB0 j) k).symm
    · intro r _ hr
      have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [Bₑ, hr0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hdiam : diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]) = Bₑ := by
    rw [← hmul, diamondProd_mul_circledast, tegaBasis_diamond_self_pos sys.A sys.B hm hω hh,
      Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [extKrylovReducedSystem_B, hdiam]
  · rw [extKrylovReducedSystem_B, hdiam, hmul]

/-- Explicit transfer-function formula for the extended global Krylov reduced model. -/
theorem extKrylovReduced_transfer_eq {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (m : ℕ) (s : ℝ)
    (hT : IsUnit (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)) :
    (extKrylovReducedSystem sys m).transfer s =
      (sys.C * tegaBasis sys.A sys.B m) *
        circledast ((s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
          diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
          (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
  change (extKrylovReducedSystem sys m).C *
    (s • (1 : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) -
      (extKrylovReducedSystem sys m).A)⁻¹ * (extKrylovReducedSystem sys m).B = _
  rw [extKrylovReducedSystem_C, extKrylovReducedSystem_A, extKrylovReducedSystem_B]
  have hsub : s • (1 : Tensor4 K₁ (2 * m * K₂) K₁ (2 * m * K₂) ℝ) -
      circledast (tegaT sys.A sys.B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) =
      circledast (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)
        (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    rw [← circledast_one_left_one (m := 2 * m) (K₁ := K₁) (K₂ := K₂) (R := ℝ),
      ← circledast_smul_left, ← circledast_sub_left]
  rw [hsub, circledast_inv_one hT, Matrix.mul_assoc, ← circledast_mul_one]

/-- Exact transfer-function error identity for the extended tensor global Krylov reduced model. -/
theorem extKrylov_transfer_error_eq {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (hA : IsUnit sys.A) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (hω : 0 < tegaOmega sys.A sys.B 0 0 ∧ 0 < tegaOmega sys.A sys.B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock sys.A sys.B r 0 0 ∧ 0 < tegaHSubBlock sys.A sys.B r 1 1)
    (hsA : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hsT : IsUnit (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)) :
    rowBlockSeq ![sys.transfer s] - (extKrylovReducedSystem sys m).transfer s =
      sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹ *
        (tegaPair sys.A sys.B m *
          circledast (tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ *
            (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
            diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
            (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
  let V := tegaBasis sys.A sys.B m
  let Bₑ := diamondProd V (rowBlockSeq ![sys.B])
  let S_A := s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A
  let S_T := s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m
  have hS_T_inv : S_T * S_T⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_T ((Matrix.isUnit_iff_isUnit_det S_T).mp hsT)
  have hB_rec : V * circledast Bₑ (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) = rowBlockSeq ![sys.B] :=
    (extKrylovReducedSystem_B_eq sys hm hω hh).2.symm
  rw [show rowBlockSeq ![sys.transfer s] = sys.C * (S_A⁻¹ * rowBlockSeq ![sys.B]) by
    change rowBlockSeq ![sys.C * S_A⁻¹ * sys.B] = _
    rw [Matrix.mul_assoc, ← rowBlockSeq_singleton_mul_left, ← rowBlockSeq_singleton_mul_left],
    extKrylovReduced_transfer_eq sys m s hsT]
  refine transfer_error_factor sys.C S_A hsA sys.B V (S_T⁻¹ * Bₑ) _ ?_
  have hdecomp : S_A * V =
      V * circledast S_T (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) -
        tegaPair sys.A sys.B m *
          circledast (tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ)
            (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    have hA_mul := (tega_decomp hA sys.B hω hh).2 hm
    dsimp only [S_A, S_T, V] at hA_mul ⊢
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hA_mul, circledast_sub_left,
      circledast_smul_left, circledast_one_left_one, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one]
    abel
  rw [← Matrix.mul_assoc, hdecomp, Matrix.sub_mul, Matrix.mul_assoc V,
    ← circledast_mul_one, ← Matrix.mul_assoc S_T, hS_T_inv, Matrix.one_mul, hB_rec,
    Matrix.mul_assoc (tegaPair sys.A sys.B m), ← circledast_mul_one,
    ← Matrix.mul_assoc (tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ)]
  abel

/-- Frobenius norm of a non-breakdown 2-block TEGA basis tensor `𝒱_{m+1}` is `√2`. -/
theorem norm_tegaPair_eq_sqrt_two {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    ‖tegaPair A B m‖ = Real.sqrt 2 := by
  have hdiam : diamondProd (tegaPair A B m) (tegaPair A B m) = 1 := by
    simpa using tegaPair_diamond A B hω hh m m le_rfl le_rfl
  have hsq := norm_sq_rowBlockSeq_mul_circledast hdiam (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [circledast_one_left_one, Matrix.mul_one] at hsq
  have hn : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    simpa using congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℝ))
  rw [hn, Real.sq_sqrt (by norm_num)] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp
    (by rw [hsq, Real.sq_sqrt (by norm_num)])

/-- Frobenius error bound for the extended tensor global Krylov reduced model using
`‖𝒱_{m+1}‖ = √2`. -/
theorem extKrylov_transfer_error_norm_le {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (hA : IsUnit sys.A) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (hω : 0 < tegaOmega sys.A sys.B 0 0 ∧ 0 < tegaOmega sys.A sys.B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock sys.A sys.B r 0 0 ∧ 0 < tegaHSubBlock sys.A sys.B r 1 1)
    (hsA : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hsT : IsUnit (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)) :
    ‖rowBlockSeq ![sys.transfer s] - (extKrylovReducedSystem sys m).transfer s‖ ≤
      ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
        (Real.sqrt 2 *
          ‖circledast (tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ *
            (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
            diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
            (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)‖) := by
  rw [extKrylov_transfer_error_eq sys hA hm s hω hh hsA hsT]
  set M := circledast (tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ *
    (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
    diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B]))
    (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)
  refine (norm_tensor4_mul_le _ _).trans ?_
  calc
    ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ * ‖tegaPair sys.A sys.B m * M‖
        ≤ ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
          (‖tegaPair sys.A sys.B m‖ * ‖M‖) := by gcongr; exact norm_tensor4_mul_le _ _
    _ = ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ * (Real.sqrt 2 * ‖M‖) := by
          rw [norm_tegaPair_eq_sqrt_two sys.A sys.B hω hh]

/-- Sharp Frobenius error bound for the extended tensor global Krylov reduced model using the
`diamondProd`-orthonormality of `𝒱_{m+1}`. -/
theorem extKrylov_transfer_error_norm_le_sharp {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) (hA : IsUnit sys.A) {m : ℕ} (hm : 0 < m) (s : ℝ)
    (hω : 0 < tegaOmega sys.A sys.B 0 0 ∧ 0 < tegaOmega sys.A sys.B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock sys.A sys.B r 0 0 ∧ 0 < tegaHSubBlock sys.A sys.B r 1 1)
    (hsA : IsUnit (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A))
    (hsT : IsUnit (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)) :
    ‖rowBlockSeq ![sys.transfer s] - (extKrylovReducedSystem sys m).transfer s‖ ≤
      ‖sys.C * (s • (1 : Tensor4 J₁ J₂ J₁ J₂ ℝ) - sys.A)⁻¹‖ *
        ‖tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ *
          (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
          diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B])‖ := by
  rw [extKrylov_transfer_error_eq sys hA hm s hω hh hsA hsT]
  set P := tegaTSubBlock sys.A sys.B m * (tegaE m)ᵀ *
    (s • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - tegaT sys.A sys.B m)⁻¹ *
    diamondProd (tegaBasis sys.A sys.B m) (rowBlockSeq ![sys.B])
  have hdiam : diamondProd (tegaPair sys.A sys.B m) (tegaPair sys.A sys.B m) = 1 := by
    simpa using tegaPair_diamond sys.A sys.B hω hh m m le_rfl le_rfl
  have hnorm : ‖tegaPair sys.A sys.B m * circledast P (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)‖ = ‖P‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_rowBlockSeq_mul_circledast hdiam P)
  exact (norm_tensor4_mul_le _ _).trans_eq (by rw [hnorm])

/-! ### 4. Transfer-Function $h_\infty$-Norm -/

/-- The MLTI transfer-function $h_\infty$-norm:
`‖F(·)‖_∞ = sup_{θ ∈ [0, 2π]} σ_max(Ψ(F(e^{i θ})))`. -/
noncomputable def tensorTransferHInfNorm {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) : ℝ :=
  sSup ((fun θ : ℝ ↦ (Matrix.toEuclideanLin
    (psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0) ''
      Set.Icc (0 : ℝ) (2 * Real.pi))

/-- Nonnegativity of `tensorTransferHInfNorm`. -/
theorem tensorTransferHInfNorm_nonneg {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) :
    0 ≤ tensorTransferHInfNorm sys :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ LinearMap.singularValues_nonneg _ 0

/-- Identification of the largest singular value of `Ψ(T)` with its Euclidean operator norm. -/
theorem sigmaMax_psiUnfold4_eq_opNorm {I₁ I₂ K₁ K₂ : ℕ} (T : Tensor4 I₁ I₂ K₁ K₂ ℂ) :
    (Matrix.toEuclideanLin (psiUnfold4 I₁ I₂ K₁ K₂ ℂ T)).singularValues 0 =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (psiUnfold4 I₁ I₂ K₁ K₂ ℂ T))‖ :=
  (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
    (Matrix.toEuclideanLin (psiUnfold4 I₁ I₂ K₁ K₂ ℂ T))).symm

/-- Unfolded characterization of `tensorTransferHInfNorm` via the matrix transfer function
`Ψ(C) (e^{iθ} I - Ψ(A))⁻¹ Ψ(B)` and the Euclidean operator norm. -/
theorem tensorTransferHInfNorm_eq_unfold {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) :
    tensorTransferHInfNorm sys =
      sSup ((fun θ : ℝ ↦ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.pencilTransfer 1
          (psiUnfold4 J₁ J₂ J₁ J₂ ℂ (sys.A.map Complex.ofRealHom))
          (psiUnfold4 J₁ J₂ K₁ K₂ ℂ (sys.B.map Complex.ofRealHom))
          (psiUnfold4 I₁ I₂ J₁ J₂ ℂ (sys.C.map Complex.ofRealHom))
          (Complex.exp (Complex.I * θ))))‖) '' Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  unfold tensorTransferHInfNorm; congr 1; ext y; simp only [Set.mem_image]
  constructor <;> rintro ⟨θ, hθ, rfl⟩ <;> refine ⟨θ, hθ, ?_⟩ <;>
    rw [sigmaMax_psiUnfold4_eq_opNorm, psiUnfold4_transferC, Matrix.pencilTransfer_def]

/-- Characterization of tensor eigenvalues of `tensor4ToTensor sys.A` as spectrum membership of
`Ψ(sys.A)`. -/
theorem isTensorEigenvalue_tensor4ToTensor_iff_mem_spectrum {J₁ J₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (μ : ℂ) :
    IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ A) μ ↔
      μ ∈ spectrum ℂ ((psiUnfold4 J₁ J₂ J₁ J₂ ℝ A).map Complex.ofRealHom) := by
  rw [isTensorEigenvalue_iff_mem_spectrum, spectrum.mem_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← tensor4ToTensor_map, ← tensor4ToTensor_one ℂ, ← map_smul, ← map_sub,
    ← tensor4ToTensor_isUnit_iff, psiUnfold4_isUnit_iff, map_sub, map_smul, psiUnfold4_one]
  have hmap : psiUnfold4 J₁ J₂ J₁ J₂ ℂ (A.map Complex.ofRealHom) =
      (psiUnfold4 J₁ J₂ J₁ J₂ ℝ A).map Complex.ofRealHom := by
    ext p q; simp [psiUnfold4_apply]
  rw [hmap]

/-- If `sys.A` (lifted to `Tensor ![J₁, J₂] ![J₁, J₂] ℝ`) has no eigenvalues on the unit circle,
then `e^{iθ} I - A` is invertible for every `θ ∈ [0, 2π]`. -/
theorem isUnit_circle_of_no_unit_eigenvalue {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (hspec : ∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ sys.A) μ → ‖μ‖ ≠ 1) :
    ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) -
        sys.A.map Complex.ofRealHom) := by
  intro θ _
  have hnorm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hnot : ¬ IsTensorEigenvalue (tensor4ToTensor J₁ J₂ J₁ J₂ ℝ sys.A)
      (Complex.exp (Complex.I * θ)) := fun he ↦ hspec _ he hnorm
  rw [isTensorEigenvalue_iff_mem_spectrum, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, not_not] at hnot
  rw [tensor4ToTensor_isUnit_iff]
  simpa [map_sub, map_smul, tensor4ToTensor_one, tensor4ToTensor_map] using hnot

private lemma continuousAt_matrix_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ : Matrix n n ℂ} (hM₀ : IsUnit M₀) :
    ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) M₀ := by
  obtain ⟨u, hu⟩ := hM₀
  have h : ContinuousAt (fun M : Matrix n n ℂ ↦ Ring.inverse M) M₀ :=
    hu ▸ NormedRing.inverse_continuousAt u
  exact h.congr (Filter.Eventually.of_forall fun M ↦ (Matrix.nonsing_inv_eq_ringInverse M).symm)

/-- Continuity on `[0, 2π]` of the frequency response `θ ↦ σ_max(Ψ(F(e^{i θ})))` whenever
`e^{iθ} I - A` is invertible for all `θ ∈ [0, 2π]`. -/
theorem continuousOn_sigmaMax_transferC {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (hunit : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) -
        sys.A.map Complex.ofRealHom)) :
    ContinuousOn (fun θ : ℝ ↦ (Matrix.toEuclideanLin
      (psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0)
      (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  let Aₘ := psiUnfold4 J₁ J₂ J₁ J₂ ℂ (sys.A.map Complex.ofRealHom)
  let Bₘ := psiUnfold4 J₁ J₂ K₁ K₂ ℂ (sys.B.map Complex.ofRealHom)
  let Cₘ := psiUnfold4 I₁ I₂ J₁ J₂ ℂ (sys.C.map Complex.ofRealHom)
  let transferCLM : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin (K₁ * K₂)) →L[ℂ] EuclideanSpace ℂ (Fin (I₁ * I₂))) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Cₘ * M * Bₘ))
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul, map_add]; ext x; simp
      map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; ext x; simp }
  have htr_cont : Continuous transferCLM := LinearMap.continuous_of_finiteDimensional transferCLM
  have heq : (fun θ : ℝ ↦ (Matrix.toEuclideanLin
      (psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0) =
      fun θ : ℝ ↦ ‖transferCLM (Complex.exp (Complex.I * θ) • 1 - Aₘ)⁻¹‖ := by
    ext θ; rw [sigmaMax_psiUnfold4_eq_opNorm, psiUnfold4_transferC]; rfl
  rw [heq]
  intro θ hθ
  have hUₘ : IsUnit (Complex.exp (Complex.I * θ) •
      (1 : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ) - Aₘ) := by
    rw [← psiUnfold4_one, ← map_smul, ← map_sub, ← psiUnfold4_isUnit_iff]; exact hunit θ hθ
  have hθ_exp : ContinuousAt (fun t : ℝ ↦ Complex.exp (Complex.I * t)) θ :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  have hθ_pencil : ContinuousAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * t) •
        (1 : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ) - Aₘ) θ :=
    (hθ_exp.smul continuousAt_const).sub continuousAt_const
  have hθ_inv : ContinuousAt
      (fun t : ℝ ↦ (Complex.exp (Complex.I * t) •
        (1 : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ) - Aₘ)⁻¹) θ :=
    ContinuousAt.comp (g := fun M : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℂ ↦ M⁻¹)
      (continuousAt_matrix_inv_of_isUnit hUₘ) hθ_pencil
  exact (htr_cont.continuousAt.comp hθ_inv).norm.continuousWithinAt

/-- Boundedness of the unit-circle singular-value image defining `tensorTransferHInfNorm`. -/
theorem bddAbove_tensorTransferHInfNorm {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (hunit : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) -
        sys.A.map Complex.ofRealHom)) :
    BddAbove ((fun θ : ℝ ↦ (Matrix.toEuclideanLin
      (psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_sigmaMax_transferC sys hunit)).bddAbove

/-- Pointwise upper bound: for every `θ ∈ [0, 2π]`, `σ_max(Ψ(F(e^{iθ}))) ≤ ‖F‖_∞`. -/
theorem le_tensorTransferHInfNorm {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (hunit : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) -
        sys.A.map Complex.ofRealHom))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (Matrix.toEuclideanLin
      (psiUnfold4 I₁ I₂ K₁ K₂ ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0 ≤
      tensorTransferHInfNorm sys :=
  le_csSup (bddAbove_tensorTransferHInfNorm sys hunit) ⟨θ, hθ, rfl⟩

/-- Attainment of the $h_\infty$-norm: when `e^{iθ} I - A` is invertible on `[0, 2π]`, there exists
`θ₀ ∈ [0, 2π]` attaining `tensorTransferHInfNorm sys`. -/
theorem exists_max_tensorTransferHInfNorm {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (hunit : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 J₁ J₂ J₁ J₂ ℂ) -
        sys.A.map Complex.ofRealHom)) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      tensorTransferHInfNorm sys = (Matrix.toEuclideanLin
        (psiUnfold4 I₁ I₂ K₁ K₂ ℂ
          (sys.transferC (Complex.exp (Complex.I * θ₀))))).singularValues 0 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (Matrix.toEuclideanLin
          (psiUnfold4 I₁ I₂ K₁ K₂ ℂ
            (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0 ≤
          (Matrix.toEuclideanLin
            (psiUnfold4 I₁ I₂ K₁ K₂ ℂ
              (sys.transferC (Complex.exp (Complex.I * θ₀))))).singularValues 0 := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuousOn_sigmaMax_transferC sys hunit)
  refine ⟨θ₀, hθ₀, le_antisymm (csSup_le (hne.image _) ?_)
    (le_tensorTransferHInfNorm sys hunit hθ₀), fun θ hθ ↦ hmax hθ⟩
  rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ

/-! ### 5. Coupled `2 × 1 × 2 × 1` Witness Combining Projection Reduction and $h_\infty$ Evaluation
-/

private lemma psiUnfold4_map_ofReal {J₁ J₂ K₁ K₂ : ℕ} (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    psiUnfold4 J₁ J₂ K₁ K₂ ℂ (X.map Complex.ofRealHom) =
      (psiUnfold4 J₁ J₂ K₁ K₂ ℝ X).map Complex.ofRealHom := by
  ext p q; simp

private lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_I_mul_sub_real_ge (θ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) :
    1 - r ≤ ‖Complex.exp (Complex.I * θ) - (r : ℂ)‖ := by
  have htri := norm_sub_norm_le (Complex.exp (Complex.I * θ)) (r : ℂ)
  rw [norm_exp_I_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at htri
  exact htri

private lemma exp_I_mul_sub_ne_zero (θ : ℝ) {r : ℝ} (hr : r ≠ 1) (hr0 : 0 ≤ r) :
    Complex.exp (Complex.I * θ) - (r : ℂ) ≠ 0 := by
  intro h0; have hnorm := norm_exp_I_mul θ
  rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at hnorm
  exact hr hnorm

private lemma sigmaMax_oneByOne_complex (z : ℂ) :
    (Matrix.toEuclideanLin (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ z)).singularValues 0 =
      ‖z‖ := by
  let T : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of fun (_ : Fin 1) _ ↦ z))
  rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]; change ‖T‖ = ‖z‖
  have hnorm_apply : ∀ x : EuclideanSpace ℂ (Fin 1), ‖T x‖ = ‖z‖ * ‖x‖ := fun x ↦ by
    have hx : ‖x‖ = ‖x 0‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    have hTx : ‖T x‖ = ‖z * x 0‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hTx, norm_mul, hx]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg z) fun x ↦ (hnorm_apply x).le) ?_
  let e0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have he0 : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e0]
  simpa [hnorm_apply, he0] using T.le_opNorm e0

private lemma sum_fin_two_one {M : Type*} [AddCommMonoid M] (f : Fin (2 * 1) → M) :
    (∑ i : Fin (2 * 1), f i) = f 0 + f 1 := Fin.sum_univ_two f

private lemma sum_fin_one_one {M : Type*} [AddCommMonoid M] (f : Fin (1 * 1) → M) :
    (∑ i : Fin (1 * 1), f i) = f 0 := Fin.sum_univ_one f

private lemma psiUnfold4_oneByOne_circledast (P : Matrix (Fin 1) (Fin 1) ℝ) :
    psiUnfold4 1 1 1 1 ℝ (circledast P (1 : Tensor4 1 1 1 1 ℝ)) = P := by
  have hP : P = (P 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hP, circledast_smul_left, circledast_one_left_one, map_smul, psiUnfold4_one]

/-- Coupled `2 × 1 × 2 × 1` witness combining orthogonal projection reduction (`Vᵀ * V = 1`),
order-`1` classic global Krylov equivalence, zeroth Markov moment matching, exact unit-circle
invertibility, and exact $h_\infty$-norm evaluation (`‖F‖_∞ = 8 / 3`, `‖F_red‖_∞ = 2`). -/
theorem projReduction_hInf_coupled_witness :
    ∃ (sys : MLTISystem4 2 1 1 1 1 1) (V : Tensor4 2 1 1 1 ℝ),
      Vᵀ * V = 1 ∧
      tensorKrylovSubspace sys.A sys.B 1 ≤ LinearMap.range (leftMulLinearMap V) ∧
      (∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 1 2 1 ℝ sys.A) μ → ‖μ‖ < 1) ∧
      projReducedSystem sys V = classicKrylovReducedSystem sys 1 ∧
      sys.C * sys.B = (projReducedSystem sys V).C * (projReducedSystem sys V).B ∧
      tensorTransferHInfNorm sys = 8 / 3 ∧
      tensorTransferHInfNorm (projReducedSystem sys V) = 2 := by
  let Aₘ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := ![![1 / 2, 0], ![1 / 4, 1 / 4]]
  let Bₘ : Matrix (Fin (2 * 1)) (Fin (1 * 1)) ℝ := ![![1], ![0]]
  let Cₘ : Matrix (Fin (1 * 1)) (Fin (2 * 1)) ℝ := ![![1, 1]]
  let sys : MLTISystem4 2 1 1 1 1 1 :=
    { A := (psiUnfold4 2 1 2 1 ℝ).symm Aₘ
      B := (psiUnfold4 2 1 1 1 ℝ).symm Bₘ
      C := (psiUnfold4 1 1 2 1 ℝ).symm Cₘ }
  let V : Tensor4 2 1 1 1 ℝ := sys.B
  have hA_psi : psiUnfold4 2 1 2 1 ℝ sys.A = Aₘ := (psiUnfold4 2 1 2 1 ℝ).apply_symm_apply Aₘ
  have hB_psi : psiUnfold4 2 1 1 1 ℝ sys.B = Bₘ := (psiUnfold4 2 1 1 1 ℝ).apply_symm_apply Bₘ
  have hC_psi : psiUnfold4 1 1 2 1 ℝ sys.C = Cₘ := (psiUnfold4 1 1 2 1 ℝ).apply_symm_apply Cₘ
  have hVV : Vᵀ * V = 1 := by
    apply (psiUnfold4 1 1 1 1 ℝ).injective
    rw [psiUnfold4_mul, psiUnfold4_transpose, psiUnfold4_one, show V = sys.B from rfl, hB_psi]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_one, Matrix.one_apply]
    fin_cases i; fin_cases j; simp [Bₘ]
  have hB_norm : ‖sys.B‖ = 1 := by
    have hsq : ‖sys.B‖ ^ 2 = 1 := by
      rw [← tensor4Inner_self_eq_norm_sq, ← psiUnfold4_tensor4Inner, hB_psi]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        sum_fin_two_one, sum_fin_one_one]
      simp [Bₘ]
    nlinarith [norm_nonneg sys.B]
  have hsub : tensorKrylovSubspace sys.A sys.B 1 ≤ LinearMap.range (leftMulLinearMap V) := by
    rw [tensorKrylovSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩; obtain rfl : r = 0 := Nat.lt_one_iff.mp hr; exact ⟨1, by simp [V]⟩
  have heig : ∀ μ : ℂ, IsTensorEigenvalue (tensor4ToTensor 2 1 2 1 ℝ sys.A) μ → ‖μ‖ < 1 := by
    intro μ hμ
    rw [isTensorEigenvalue_tensor4ToTensor_iff_mem_spectrum, hA_psi,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv0, hAv⟩ := hμ
    have hv0' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    have hr0 : (1 / 2 : ℂ) = μ ∨ v 0 = 0 := by
      have h0 := congrFun hAv 0
      simp only [Matrix.mulVec, dotProduct, sum_fin_two_one, Matrix.map_apply] at h0
      simpa [Aₘ] using h0
    have hr1 : (1 / 4 : ℂ) * v 0 + (1 / 4 : ℂ) * v 1 = μ * v 1 := by
      have h1 := congrFun hAv 1
      simp only [Matrix.mulVec, dotProduct, sum_fin_two_one, Matrix.map_apply] at h1
      simpa [Aₘ] using h1
    rcases eq_or_ne (v 0) 0 with hvz | hvnz
    · have hv1nz : v 1 ≠ 0 := hv0'.resolve_left (not_not.mpr hvz)
      rw [hvz, mul_zero, zero_add] at hr1
      have hμ : μ = 1 / 4 := eq_of_sub_eq_zero ((mul_eq_zero.mp
        (by linear_combination -hr1 : (μ - 1 / 4) * v 1 = 0)).resolve_right hv1nz)
      rw [hμ]; norm_num
    · have hμ : μ = 1 / 2 := (hr0.resolve_right hvnz).symm; rw [hμ]; norm_num
  have hunit_sys : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 2 1 2 1 ℂ) -
        sys.A.map Complex.ofRealHom) :=
    isUnit_circle_of_no_unit_eigenvalue sys fun μ hμ ↦ (heig μ hμ).ne
  have hproj_eq_ck : projReducedSystem sys V = classicKrylovReducedSystem sys 1 := by
    have hV1 : globalArnoldiBasis sys.A sys.B 1 = V := by
      ext j ⟨k₁, kp⟩
      have hkp : kp = finProdFinEquiv ((0 : Fin 1), kp) := Fin.ext (by simp [finProdFinEquiv])
      conv_lhs => rw [hkp]
      change rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r) j
          (k₁, finProdFinEquiv ((0 : Fin 1), kp)) = V j (k₁, kp)
      rw [rowBlockSeq_apply]; change globalArnoldiTensor sys.A sys.B 0 j (k₁, kp) = V j (k₁, kp)
      rw [globalArnoldiTensor_zero, hB_norm, inv_one, one_smul]
    have hdim1 : Module.finrank ℝ (tensorKrylovSubspace sys.A sys.B 1) = 1 := by
      rw [tensorKrylovSubspace_def]
      have hset : (fun r : ℕ ↦ sys.A ^ r * sys.B) '' Set.Iio 1 = {sys.B} := by
        ext x; simp only [Set.mem_image, Set.mem_Iio, Nat.lt_one_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨r, hr, hrx⟩ ↦ by subst hr; simpa using hrx.symm,
          fun hx ↦ ⟨0, rfl, by simpa using hx.symm⟩⟩
      rw [hset]
      exact finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hB_norm; norm_num at hB_norm)
    have hH1 : globalArnoldiH sys.A sys.B 1 = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      rw [← globalArnoldi_hessenberg_sq sys.A sys.B hdim1]; ext r c; fin_cases r; fin_cases c
      change diamondProd (rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r))
          (sys.A * rowBlockSeq (fun r : Fin 1 ↦ globalArnoldiTensor sys.A sys.B r)) 0 0 = 1 / 2
      rw [diamondProd_apply, rowBlockSlice_rowBlockSeq, mul_rowBlockSeq, rowBlockSlice_rowBlockSeq]
      change tensor4Inner (globalArnoldiTensor sys.A sys.B 0)
        (sys.A * globalArnoldiTensor sys.A sys.B 0) = 1 / 2
      rw [globalArnoldiTensor_zero, hB_norm, inv_one, one_smul, ← psiUnfold4_tensor4Inner,
        psiUnfold4_mul, hB_psi, hA_psi]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        sum_fin_two_one, sum_fin_one_one]; simp [Bₘ, Aₘ]
    ext1
    · apply (psiUnfold4 1 1 1 1 ℝ).injective
      rw [projReducedSystem_A, classicKrylovReducedSystem_A, psiUnfold4_mul, psiUnfold4_mul,
        psiUnfold4_transpose, show V = sys.B from rfl, hB_psi, hA_psi,
        psiUnfold4_oneByOne_circledast, hH1]
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_one]
      fin_cases i; fin_cases j; simp [Aₘ, Bₘ]
    · apply (psiUnfold4 1 1 1 1 ℝ).injective
      rw [projReducedSystem_B, classicKrylovReducedSystem_B, psiUnfold4_mul, psiUnfold4_transpose,
        show V = sys.B from rfl, hB_psi, psiUnfold4_oneByOne_circledast, hB_norm]
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_one]
      fin_cases i; fin_cases j; simp [Bₘ]
    · rw [projReducedSystem_C, classicKrylovReducedSystem_C, hV1]
  have hmom0 : sys.C * sys.B = (projReducedSystem sys V).C * (projReducedSystem sys V).B := by
    simpa using (projReducedSystem_moment_match_infty sys V 1 hVV hsub 0 zero_lt_one).2
  have hF_eval : ∀ θ : ℝ,
      (Matrix.toEuclideanLin
        (psiUnfold4 1 1 1 1 ℂ (sys.transferC (Complex.exp (Complex.I * θ))))).singularValues 0 =
        ‖Complex.exp (Complex.I * θ)‖ /
          (‖Complex.exp (Complex.I * θ) - 1 / 2‖ * ‖Complex.exp (Complex.I * θ) - 1 / 4‖) := by
    intro θ; let z := Complex.exp (Complex.I * θ)
    have hz1 : z - 2⁻¹ ≠ 0 := by
      simpa using exp_I_mul_sub_ne_zero θ (r := 1 / 2) (by norm_num) (by norm_num)
    have hz2 : z - 4⁻¹ ≠ 0 := by
      simpa using exp_I_mul_sub_ne_zero θ (r := 1 / 4) (by norm_num) (by norm_num)
    let SAₘ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ := z • 1 - Aₘ.map Complex.ofRealHom
    let invₘ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      ![![(z - 1 / 2)⁻¹, 0], ![(1 / 4 : ℂ) * (z - 1 / 2)⁻¹ * (z - 1 / 4)⁻¹, (z - 1 / 4)⁻¹]]
    have hinv : SAₘ⁻¹ = invₘ := by
      refine Matrix.inv_eq_right_inv ?_; ext i j
      simp only [SAₘ, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.map_apply, sum_fin_two_one]
      fin_cases i <;> fin_cases j
      · simp [Aₘ, invₘ, hz1]
      · simp [Aₘ, invₘ]
      · suffices -(4⁻¹) * (z - 2⁻¹)⁻¹ +
            (z - 4⁻¹) * (4⁻¹ * (z - 2⁻¹)⁻¹ * (z - 4⁻¹)⁻¹) = 0 by simpa [Aₘ, invₘ] using this
        rw [show (z - 4⁻¹) * (4⁻¹ * (z - 2⁻¹)⁻¹ * (z - 4⁻¹)⁻¹) =
          4⁻¹ * (z - 2⁻¹)⁻¹ * ((z - 4⁻¹) * (z - 4⁻¹)⁻¹) by ring, mul_inv_cancel₀ hz2]; ring
      · simp [Aₘ, invₘ, hz2]
    have htf_psi : psiUnfold4 1 1 1 1 ℂ (sys.transferC z) =
        Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ z / ((z - 1 / 2) * (z - 1 / 4)) := by
      rw [psiUnfold4_transferC, psiUnfold4_map_ofReal, psiUnfold4_map_ofReal,
        psiUnfold4_map_ofReal, hA_psi, hB_psi, hC_psi]
      change Cₘ.map Complex.ofRealHom * SAₘ⁻¹ * Bₘ.map Complex.ofRealHom = _
      rw [hinv]; ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, sum_fin_two_one]
      fin_cases i; fin_cases j
      suffices (z - 2⁻¹)⁻¹ + 4⁻¹ * (z - 2⁻¹)⁻¹ * (z - 4⁻¹)⁻¹ = z / ((z - 2⁻¹) * (z - 4⁻¹)) by
        simpa [Cₘ, Bₘ, invₘ] using this
      rw [eq_div_iff (mul_ne_zero hz1 hz2)]
      calc ((z - 2⁻¹)⁻¹ + 4⁻¹ * (z - 2⁻¹)⁻¹ * (z - 4⁻¹)⁻¹) * ((z - 2⁻¹) * (z - 4⁻¹))
          = ((z - 2⁻¹) * (z - 2⁻¹)⁻¹) * (z - 4⁻¹) +
              4⁻¹ * ((z - 2⁻¹) * (z - 2⁻¹)⁻¹) * ((z - 4⁻¹) * (z - 4⁻¹)⁻¹) := by ring
        _ = z := by rw [mul_inv_cancel₀ hz1, mul_inv_cancel₀ hz2]; ring
    rw [htf_psi, sigmaMax_oneByOne_complex, norm_div, norm_mul]
  have hInf_sys : tensorTransferHInfNorm sys = 8 / 3 := by
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [hF_eval θ, norm_exp_I_mul]
      have h1 := norm_exp_I_mul_sub_real_ge θ (r := 1 / 2) (by norm_num)
      have h2 := norm_exp_I_mul_sub_real_ge θ (r := 1 / 4) (by norm_num)
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · have h0 := le_tensorTransferHInfNorm sys hunit_sys ⟨le_rfl, Real.two_pi_pos.le⟩
      rw [hF_eval 0] at h0
      have hval0 : ‖Complex.exp (Complex.I * (0 : ℝ))‖ /
          (‖Complex.exp (Complex.I * (0 : ℝ)) - 1 / 2‖ *
            ‖Complex.exp (Complex.I * (0 : ℝ)) - 1 / 4‖) = 8 / 3 := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_one]; norm_num
      linarith [h0, hval0]
  let Aredₘ : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ := ![![1 / 2]]
  let Bredₘ : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ := ![![1]]
  let Credₘ : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ := ![![1]]
  have hred_mats : psiUnfold4 1 1 1 1 ℝ (projReducedSystem sys V).A = Aredₘ ∧
      psiUnfold4 1 1 1 1 ℝ (projReducedSystem sys V).B = Bredₘ ∧
      psiUnfold4 1 1 1 1 ℝ (projReducedSystem sys V).C = Credₘ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [projReducedSystem_A, psiUnfold4_mul, psiUnfold4_mul, psiUnfold4_transpose,
        show V = sys.B from rfl, hB_psi, hA_psi]
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_one]
      fin_cases i; fin_cases j; simp [Aₘ, Bₘ, Aredₘ]
    · rw [projReducedSystem_B, psiUnfold4_mul, psiUnfold4_transpose,
        show V = sys.B from rfl, hB_psi]
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_two_one]
      fin_cases i; fin_cases j; simp [Bₘ, Bredₘ]
    · rw [projReducedSystem_C, psiUnfold4_mul, show V = sys.B from rfl, hB_psi, hC_psi]
      ext i j; simp only [Matrix.mul_apply, sum_fin_two_one]; fin_cases i; fin_cases j
      simp [Cₘ, Bₘ, Credₘ]
  have hunit_red : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsUnit (Complex.exp (Complex.I * θ) • (1 : Tensor4 1 1 1 1 ℂ) -
        (projReducedSystem sys V).A.map Complex.ofRealHom) := by
    intro θ _
    rw [psiUnfold4_isUnit_iff, map_sub, map_smul, psiUnfold4_one, psiUnfold4_map_ofReal,
      hred_mats.1]
    have hz : Complex.exp (Complex.I * θ) - 2⁻¹ ≠ 0 := by
      simpa using exp_I_mul_sub_ne_zero θ (r := 1 / 2) (by norm_num) (by norm_num)
    let M : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ := ![![Complex.exp (Complex.I * θ) - 1 / 2]]
    let N : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ := ![![(Complex.exp (Complex.I * θ) - 1 / 2)⁻¹]]
    refine ⟨⟨M, N, ?_, ?_⟩, ?_⟩ <;>
      · ext i j; simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.map_apply, sum_fin_one_one]
        fin_cases i; fin_cases j; simp [M, N, Aredₘ, hz]
  have hFred_eval : ∀ θ : ℝ,
      (Matrix.toEuclideanLin (psiUnfold4 1 1 1 1 ℂ
        ((projReducedSystem sys V).transferC (Complex.exp (Complex.I * θ))))).singularValues 0 =
        ‖(Complex.exp (Complex.I * θ) - 1 / 2)⁻¹‖ := by
    intro θ; let z := Complex.exp (Complex.I * θ)
    have hz : z - 2⁻¹ ≠ 0 := by
      simpa [z] using exp_I_mul_sub_ne_zero θ (r := 1 / 2) (by norm_num) (by norm_num)
    let S_redₘ : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ := z • 1 - Aredₘ.map Complex.ofRealHom
    let inv_redₘ : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ := ![![(z - 1 / 2)⁻¹]]
    have hinv : S_redₘ⁻¹ = inv_redₘ := by
      refine Matrix.inv_eq_right_inv ?_; ext i j
      simp only [S_redₘ, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.map_apply, sum_fin_one_one]
      fin_cases i; fin_cases j; simp [Aredₘ, inv_redₘ, hz]
    have htf_psi : psiUnfold4 1 1 1 1 ℂ ((projReducedSystem sys V).transferC z) =
        Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (z - 1 / 2)⁻¹ := by
      rw [psiUnfold4_transferC, psiUnfold4_map_ofReal, psiUnfold4_map_ofReal,
        psiUnfold4_map_ofReal, hred_mats.1, hred_mats.2.1, hred_mats.2.2]
      change Credₘ.map Complex.ofRealHom * S_redₘ⁻¹ * Bredₘ.map Complex.ofRealHom = _
      rw [hinv]; ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, sum_fin_one_one]
      fin_cases i; fin_cases j; simp [Bredₘ, Credₘ, inv_redₘ]
    rw [htf_psi, sigmaMax_oneByOne_complex]
  have hInf_red : tensorTransferHInfNorm (projReducedSystem sys V) = 2 := by
    have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [hFred_eval θ, norm_inv]
      have h := norm_exp_I_mul_sub_real_ge θ (r := 1 / 2) (by norm_num)
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    · have h0 := le_tensorTransferHInfNorm (projReducedSystem sys V) hunit_red
        ⟨le_rfl, Real.two_pi_pos.le⟩
      rw [hFred_eval 0] at h0
      have hval0 : ‖(Complex.exp (Complex.I * (0 : ℝ)) - 1 / 2)⁻¹‖ = 2 := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_inv]; norm_num
      linarith [h0, hval0]
  exact ⟨sys, V, hVV, hsub, heig, hproj_eq_ck, hmom0, hInf_sys, hInf_red⟩

end Papers.arxiv_2305_09361
