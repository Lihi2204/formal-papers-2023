module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v2), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_06718.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Immersion and Invariance Observer Gain, Ideal PDE Benchmark, and Integral Approximation

Augmented plant dynamics, off-the-manifold and scaled estimation errors, observer gain $\psi(x, u)$,
ideal PDE disturbance-observer benchmark, Hadamard coordinate-slice decomposition, and
approximation integral $\beta(x, \hat{x}, u)$ with partial Jacobians and Leibniz integral rule for
`arXiv:2309.06718v2`, proved under standard Lean axioms.

## Main declarations

* **Augmented plant, immersion manifold, estimation errors, gain $\psi$, and ideal PDE DOB**:
  `IsAugmentedPlantTrajectory`, `isAugmentedPlantTrajectory_def`, `isAugmentedPlantTrajectory_iff`,
  `immersionManifold`, `immersionManifold_def`, `mem_immersionManifold_iff`,
  `disturbanceEstError`, `disturbanceEstError_def`, `disturbanceEstError_apply`,
  `scaledEstError`, `scaledEstError_def`, `scaledEstError_apply`,
  `disturbanceEstError_eq_smul_scaledEstError`,
  `mem_immersionManifold_iff_disturbanceEstError_eq_zero`,
  `stateEstError`, `stateEstError_def`, `stateEstError_apply`, `stateEstError_self`,
  `iidobKappa`, `iidobKappa_def`, `iidobOmega`, `iidobOmega_def`, `iidobChi`, `iidobChi_def`,
  `iidobPsi`, `iidobPsi_def`, `gamma_le_iidobPsi`, `iidobPsi_pos`, `contDiff_iidobPsi`,
  `IsIdealPDEDOBTrajectory`, `isIdealPDEDOBTrajectory_def`, `isIdealPDEDOBTrajectory_iff`,
  `idealPDEDOB_lyapunov_deriv_le`, `idealPDEDOB_globallyUUB`.
* **Hadamard coordinate decomposition**:
  `coordSlice`, `coordSlice_def`, `coordSlice_apply`, `coordSlice_self`, `contDiff_coordSlice`,
  `IsHadamardDecomposition`, `isHadamardDecomposition_def`, `isHadamardDecomposition_iff`,
  `canonicalHadamardDelta`, `canonicalHadamardDelta_def`,
  `isHadamardDecomposition_canonicalHadamardDelta`.
* **Approximation integral $\beta(x, \hat{x}, u)$ and partial Jacobians**:
  `iidobBeta`, `iidobBeta_def`, `iidobBeta_apply`, `iidobBeta_apply_eq_mul_integral_unit`,
  `contDiff_iidobBeta`, `iidobBetaJacX`, `iidobBetaJacX_def`, `iidobBetaJacX_apply`,
  `iidobBetaJacXHat`, `iidobBetaJacXHat_def`, `iidobBetaJacXHat_apply`,
  `iidobBetaJacU`, `iidobBetaJacU_def`, `iidobBetaJacU_apply`,
  `hasDerivWithinAt_iidobBeta_comp`, `iidobBetaJacX_eq_diagonal`, `continuous_iidobBetaJacX`,
  `contDiff_iidobBetaJacX`, `iidobApproxError`, `iidobApproxError_def`, `iidobApproxError_self`,
  `iidobDeltaMat`, `iidobDeltaMat_def`, `iidobDeltaMat_apply`,
  `iidobBetaJacX_eq_sub_sum_deltaMat`, `iidobBetaJacXHat_apply_eq_integral`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`), Section III
(`\label{sec:dob}`, lines 226–433):
* Augmented plant `\label{eqnsys}` (eqs. (7a)–(7b)), time-varying manifold $\mathcal{M}(t)$
  (line 241), disturbance error `\label{ed}` (eq. (8)), scaled error `\label{eqz}` (eq. (9)), state
  error `\label{definitione}` (eq. (12)): `IsAugmentedPlantTrajectory`, `immersionManifold`,
  `disturbanceEstError`, `scaledEstError`, `stateEstError`.
* Observer gain `\label{psi}` (eq. (11)) and ideal PDE DOB benchmark `\label{pde3}` (eq. (12'),
  lines 271–276): `iidobPsi`, `contDiff_iidobPsi`, `idealPDEDOB_lyapunov_deriv_le`,
  `idealPDEDOB_globallyUUB`.
* Coordinate-slice Hadamard factorization `\label{hi}` (eq. (12''), lines 279–288): `coordSlice`,
  `IsHadamardDecomposition`, `canonicalHadamardDelta`,
  `isHadamardDecomposition_canonicalHadamardDelta`.
* Approximation integral `\label{dob:beta}` (eq. (13c)), diagonal partial Jacobian
  `\label{partialbetahat}` (eq. (15)), PDE approximation error $e_\psi$ (line 332), Hadamard
  decomposition `\label{pabetaapprox}` (eq. (16)), and Remark 4 Leibniz rule (lines 417–420):
  `iidobBeta`, `contDiff_iidobBeta`, `iidobBetaJacX_eq_diagonal`, `iidobApproxError`,
  `iidobDeltaMat`, `iidobBetaJacX_eq_sub_sum_deltaMat`, `iidobBetaJacXHat_apply_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### Internal Calculus and Norm Helpers -/

section PrivateHelpers

private def obsMatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

private def obsProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma obs_euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma obs_matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma obs_contDiff_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {F : E → EuclideanSpace ℝ (Fin n)} :
    ContDiff ℝ r F ↔ ∀ i : Fin n, ContDiff ℝ r (fun x ↦ (F x).ofLp i) := by
  refine ⟨fun hF i ↦ (obsProjCLM i).contDiff.comp hF, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ obs_euclideanSpace_eq_sum_single (F x)]
  exact ContDiff.sum fun i _ ↦ (hcoord i).smul contDiff_const

private lemma obs_contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  refine ⟨fun hM i j ↦ (obsMatrixEntryCLM i j).contDiff.comp hM, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ obs_matrix_eq_sum_smul_single (M x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma obs_contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m k : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} {N : E → Matrix (Fin m) (Fin k) ℝ}
    (hM : ContDiff ℝ r M) (hN : ContDiff ℝ r N) :
    ContDiff ℝ r (fun x ↦ M x * N x) := by
  rw [obs_contDiff_matrix_iff]; intro i j
  change ContDiff ℝ r (fun x ↦ ∑ a : Fin m, M x i a * N x a j)
  exact ContDiff.sum fun a _ ↦
    (obs_contDiff_matrix_iff.mp hM i a).mul (obs_contDiff_matrix_iff.mp hN a j)

private lemma obs_hasDerivWithinAt_comp₂ {k m n : ℕ}
    {F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin k)} {x' : EuclideanSpace ℝ (Fin k)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t, u t))
    (hx : HasDerivWithinAt x x' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ F (x τ, u τ))
      (matMulVec (jacobianMat (fun y ↦ F (y, u t)) (x t)) x' +
        matMulVec (jacobianMat (fun w ↦ F (x t, w)) (u t)) u') s t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t (HasDerivWithinAt.prodMk hx hu)
  have hx1 : fderiv ℝ (fun y ↦ F (y, u t)) (x t) x' = fderiv ℝ F (x t, u t) (x', 0) :=
    congrArg (· x') (hF.hasFDerivAt.comp (x t)
      ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (u t) (x t)))).fderiv
  have hu1 : fderiv ℝ (fun w ↦ F (x t, w)) (u t) u' = fderiv ℝ F (x t, u t) (0, u') :=
    congrArg (· u') (hF.hasFDerivAt.comp (u t)
      ((hasFDerivAt_const (𝕜 := ℝ) (x t) (u t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (u t)))).fderiv
  refine hcomp.congr_deriv ?_
  rw [matMulVec_jacobianMat_eq_fderiv, matMulVec_jacobianMat_eq_fderiv, hx1, hu1, ← map_add]
  congr 1; ext <;> simp

private lemma obs_hasDerivWithinAt_comp₃ {n m k : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin k)}
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {x' xHat' : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)} {s : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t, xHat t, u t)) (hx : HasDerivWithinAt x x' s t)
    (hxHat : HasDerivWithinAt xHat xHat' s t) (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun τ ↦ F (x τ, xHat τ, u τ))
      (matMulVec (jacobianMat (fun y ↦ F (y, xHat t, u t)) (x t)) x' +
        matMulVec (jacobianMat (fun yHat ↦ F (x t, yHat, u t)) (xHat t)) xHat' +
        matMulVec (jacobianMat (fun w ↦ F (x t, xHat t, w)) (u t)) u') s t := by
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t
    (HasDerivWithinAt.prodMk hx (HasDerivWithinAt.prodMk hxHat hu))
  have h1 : fderiv ℝ (fun y ↦ F (y, xHat t, u t)) (x t) x' =
      fderiv ℝ F (x t, xHat t, u t) (x', 0, 0) :=
    congrArg (· x') (hF.hasFDerivAt.comp (x t) ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (xHat t, u t) (x t)))).fderiv
  have h2 : fderiv ℝ (fun yHat ↦ F (x t, yHat, u t)) (xHat t) xHat' =
      fderiv ℝ F (x t, xHat t, u t) (0, xHat', 0) :=
    congrArg (· xHat') (hF.hasFDerivAt.comp (xHat t) ((hasFDerivAt_const (𝕜 := ℝ) (x t)
      (xHat t)).prodMk ((hasFDerivAt_id (𝕜 := ℝ) (xHat t)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (u t) (xHat t))))).fderiv
  have h3 : fderiv ℝ (fun w ↦ F (x t, xHat t, w)) (u t) u' =
      fderiv ℝ F (x t, xHat t, u t) (0, 0, u') :=
    congrArg (· u') (hF.hasFDerivAt.comp (u t) ((hasFDerivAt_const (𝕜 := ℝ) (x t) (u t)).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) (xHat t) (u t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (u t))))).fderiv
  refine hcomp.congr_deriv ?_
  rw [matMulVec_jacobianMat_eq_fderiv, matMulVec_jacobianMat_eq_fderiv,
    matMulVec_jacobianMat_eq_fderiv, h1, h2, h3, ← map_add, ← map_add]
  congr 1; ext <;> simp

private lemma obs_young_div_sq {a b η r : ℝ} (hη : 0 < η) (hr : r ≠ 0) :
    a * (b / |r|) ≤ η / 2 * a ^ 2 + b ^ 2 / (2 * η * r ^ 2) := by
  have hrpos : 0 < |r| := abs_pos.mpr hr
  have hden : 0 < 2 * η * |r| ^ 2 := by positivity
  rw [← sq_abs r]
  have hident : η / 2 * a ^ 2 + b ^ 2 / (2 * η * |r| ^ 2) - a * (b / |r|) =
      (η * |r| * a - b) ^ 2 / (2 * η * |r| ^ 2) := by field_simp [hη.ne', hrpos.ne']; ring
  linarith [div_nonneg (sq_nonneg (η * |r| * a - b)) hden.le]

end PrivateHelpers

/-! ### Helper Theorems Shared With Observer Stability -/

section SharedObserverHelpers

/-- Derivative identity $\frac{d}{d\tau}\left(\frac{1}{2}\|z(\tau)\|^2\right) = \langle z(t),
\dot{z}(t) \rangle$ along `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_half_norm_sq {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {z' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ‖z τ‖ ^ 2) ⟪z t, z'⟫ s t := by
  have hsq : HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2) (⟪z t, z'⟫ + ⟪z', z t⟫) s t := by
    simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hz hz
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [real_inner_comm z' (z t)]; ring)

end SharedObserverHelpers

/-! ### 1. Augmented Plant, Estimation Errors, Gain $\psi$, and Ideal PDE DOB Benchmark -/

section AugmentedPlantAndGain

/-- Trajectory predicate for the integrator-augmented disturbed control-affine plant:
$\dot{x}(t) = f(x(t)) + g(x(t)) u(t) + p(x(t)) w(t)$ and $\dot{u}(t) = v(t)$ along `Set.Ici 0`. -/
def IsAugmentedPlantTrajectory {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t ∈ Set.Ici 0,
    HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t) ∧
  (∀ t ∈ Set.Ici 0, HasDerivWithinAt u (v t) (Set.Ici 0) t)

/-- Definitional unfolding of `IsAugmentedPlantTrajectory`. -/
theorem isAugmentedPlantTrajectory_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAugmentedPlantTrajectory f g p w x u v =
      ((∀ t ∈ Set.Ici 0,
        HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt u (v t) (Set.Ici 0) t)) := rfl

@[simp, grind =]
theorem isAugmentedPlantTrajectory_iff {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u v : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAugmentedPlantTrajectory f g p w x u v ↔
      (∀ t ∈ Set.Ici 0,
        HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt u (v t) (Set.Ici 0) t) := Iff.rfl

/-- State derivative accessor along `[0, ∞)` for `IsAugmentedPlantTrajectory`. -/
theorem IsAugmentedPlantTrajectory.hasDerivWithinAt_x {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsAugmentedPlantTrajectory f g p w x u v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t :=
  h.1 t ht

/-- Control-input derivative accessor along `[0, ∞)` for `IsAugmentedPlantTrajectory`. -/
theorem IsAugmentedPlantTrajectory.hasDerivWithinAt_u {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsAugmentedPlantTrajectory f g p w x u v) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (v t) (Set.Ici 0) t :=
  h.2 t ht

/-- Continuity of the state trajectory `x` on `Set.Ici 0`. -/
theorem IsAugmentedPlantTrajectory.continuousOn_x {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsAugmentedPlantTrajectory f g p w x u v) : ContinuousOn x (Set.Ici 0) :=
  fun _ ht ↦ (h.1 _ ht).continuousWithinAt

/-- Continuity of the augmented control trajectory `u` on `Set.Ici 0`. -/
theorem IsAugmentedPlantTrajectory.continuousOn_u {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    (h : IsAugmentedPlantTrajectory f g p w x u v) : ContinuousOn u (Set.Ici 0) :=
  fun _ ht ↦ (h.2 _ ht).continuousWithinAt

/-- Time-varying immersion manifold
$\mathcal{M}(t) = \{(x, \hat{x}, u) : \xi(t) + \beta(x, \hat{x}, u) - p(x) w(t) = 0\}$. -/
def immersionManifold {n m l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {q | ξ t + β q.1 q.2.1 q.2.2 - totalDisturbance p w q.1 t = 0}

/-- Definitional unfolding of `immersionManifold`. -/
theorem immersionManifold_def {n m l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    immersionManifold p w ξ β t =
      {q | ξ t + β q.1 q.2.1 q.2.2 - totalDisturbance p w q.1 t = 0} := rfl

@[simp, grind =]
theorem mem_immersionManifold_iff {n m l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    q ∈ immersionManifold p w ξ β t ↔
      ξ t + β q.1 q.2.1 q.2.2 - totalDisturbance p w q.1 t = 0 := Iff.rfl

/-- Total disturbance estimation error $e_d = \hat{d} - d$. -/
def disturbanceEstError {n : ℕ} (dHat d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  dHat - d

/-- Definitional unfolding of `disturbanceEstError`. -/
theorem disturbanceEstError_def {n : ℕ} (dHat d : EuclideanSpace ℝ (Fin n)) :
    disturbanceEstError dHat d = dHat - d := rfl

@[simp, grind =]
theorem disturbanceEstError_apply {n : ℕ} (dHat d : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (disturbanceEstError dHat d).ofLp i = dHat.ofLp i - d.ofLp i := rfl

/-- Scaled off-the-manifold disturbance estimation error $z = r^{-1} (\xi + \beta - d)$. -/
def scaledEstError {n : ℕ} (ξ β d : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  r⁻¹ • (ξ + β - d)

/-- Definitional unfolding of `scaledEstError`. -/
theorem scaledEstError_def {n : ℕ} (ξ β d : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    scaledEstError ξ β d r = r⁻¹ • (ξ + β - d) := rfl

@[simp, grind =]
theorem scaledEstError_apply {n : ℕ} (ξ β d : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    (scaledEstError ξ β d r).ofLp i = r⁻¹ * (ξ.ofLp i + β.ofLp i - d.ofLp i) := rfl

/-- Reconstruction of the disturbance estimation error $e_d = r z$ whenever $r \ne 0$. -/
theorem disturbanceEstError_eq_smul_scaledEstError {n : ℕ}
    (ξ β d : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    disturbanceEstError (ξ + β) d = r • scaledEstError ξ β d r := by
  rw [disturbanceEstError_def, scaledEstError_def, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- Membership in `immersionManifold` holds iff the total disturbance estimation error vanishes. -/
theorem mem_immersionManifold_iff_disturbanceEstError_eq_zero {n m l : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (x, xHat, u) ∈ immersionManifold p w ξ β t ↔
      disturbanceEstError (ξ t + β x xHat u) (totalDisturbance p w x t) = 0 := Iff.rfl

/-- State estimation error $e = \hat{x} - x$. -/
def stateEstError {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  xHat - x

/-- Definitional unfolding of `stateEstError`. -/
theorem stateEstError_def {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) :
    stateEstError x xHat = xHat - x := rfl

@[simp, grind =]
theorem stateEstError_apply {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (stateEstError x xHat).ofLp i = xHat.ofLp i - x.ofLp i := rfl

@[simp, grind =]
theorem stateEstError_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : stateEstError x x = 0 :=
  sub_self x

/-- Scaled-error exponential decay rate $\kappa = \gamma - \frac{n}{2 c} - \theta$. -/
def iidobKappa (γ c θ : ℝ) (n : ℕ) : ℝ := γ - (n : ℝ) / (2 * c) - θ

/-- Definitional unfolding of `iidobKappa`. -/
theorem iidobKappa_def (γ c θ : ℝ) (n : ℕ) : iidobKappa γ c θ n = γ - (n : ℝ) / (2 * c) - θ := rfl

/-- Residual disturbance-variation constant $\omega = (\omega_1^2 + l \omega_0^2 + l \omega_0^4) /
(2 \eta)$. -/
def iidobOmega (η ω₀ ω₁ : ℝ) (l : ℕ) : ℝ :=
  (ω₁ ^ 2 + (l : ℝ) * ω₀ ^ 2 + (l : ℝ) * ω₀ ^ 4) / (2 * η)

/-- Definitional unfolding of `iidobOmega`. -/
theorem iidobOmega_def (η ω₀ ω₁ : ℝ) (l : ℕ) :
    iidobOmega η ω₀ ω₁ l = (ω₁ ^ 2 + (l : ℝ) * ω₀ ^ 2 + (l : ℝ) * ω₀ ^ 4) / (2 * η) := rfl

/-- Nonnegativity of `iidobOmega` when `0 ≤ η`. -/
theorem iidobOmega_nonneg {η : ℝ} (hη : 0 ≤ η) (ω₀ ω₁ : ℝ) (l : ℕ) :
    0 ≤ iidobOmega η ω₀ ω₁ l := by rw [iidobOmega_def]; positivity

/-- Strict positivity of `iidobOmega` when `0 < η` and `0 < ω₁`. -/
theorem iidobOmega_pos {η ω₁ : ℝ} (hη : 0 < η) (hω₁ : 0 < ω₁) (ω₀ : ℝ) (l : ℕ) :
    0 < iidobOmega η ω₀ ω₁ l := by
  rw [iidobOmega_def]
  have hnum : 0 < ω₁ ^ 2 + (l : ℝ) * ω₀ ^ 2 + (l : ℝ) * ω₀ ^ 4 := by
    linarith [sq_pos_of_pos hω₁, show 0 ≤ (l : ℝ) * ω₀ ^ 2 by positivity,
      show 0 ≤ (l : ℝ) * ω₀ ^ 4 by positivity]
  positivity

/-- Augmented Lyapunov decay rate
$\chi = \min\{\min\{2 \kappa - \frac{1}{2 k_2}, 2 k_1\}, \theta\}$. -/
def iidobChi (κ k₁ k₂ θ : ℝ) : ℝ := min (min (2 * κ - 1 / (2 * k₂)) (2 * k₁)) θ

/-- Definitional unfolding of `iidobChi`. -/
theorem iidobChi_def (κ k₁ k₂ θ : ℝ) :
    iidobChi κ k₁ k₂ θ = min (min (2 * κ - 1 / (2 * k₂)) (2 * k₁)) θ := rfl

/-- Nonlinear scalar observer gain $\psi(x, u)$ dominating total-disturbance time variations. -/
def iidobPsi {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (η γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  η / 2 * (‖p x‖ ^ 2 + ∑ i : Fin l,
    (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
      ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2)) + γ

/-- Definitional unfolding of `iidobPsi`. -/
theorem iidobPsi_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (η γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobPsi f g p η γ x u = η / 2 * (‖p x‖ ^ 2 + ∑ i : Fin l,
      (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
        ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2)) + γ := rfl

/-- Lower bound `γ ≤ iidobPsi f g p η γ x u` whenever `0 ≤ η`. -/
theorem gamma_le_iidobPsi {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) {η : ℝ} (hη : 0 ≤ η) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    γ ≤ iidobPsi f g p η γ x u := by
  rw [iidobPsi_def]
  have hsum : 0 ≤ ∑ i : Fin l,
      (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
        ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [show 0 ≤ η / 2 * (‖p x‖ ^ 2 + ∑ i : Fin l,
    (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
      ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2)) by positivity]

/-- Strict positivity of `iidobPsi f g p η γ x u` when `0 ≤ η` and `0 < γ`. -/
theorem iidobPsi_pos {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 < iidobPsi f g p η γ x u :=
  lt_of_lt_of_le hγ (gamma_le_iidobPsi f g p hη γ x u)

/-- Joint $C^1$ smoothness of `(x, u) ↦ iidobPsi f g p η γ x u` when `f, g` are $C^1$ and `p` is
$C^2$ (smooth globally, including at vanishing points of `p` and its partial Jacobians). -/
theorem contDiff_iidobPsi {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p) (η γ : ℝ) :
    ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        iidobPsi f g p η γ q.1 q.2) := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have hctrl : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      controlAffineRHS f g q.1 q.2) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        controlAffineRHS f g q.1 q.2) = fun q ↦ f q.1 + matMulVec (g q.1) q.2 :=
      funext fun q ↦ controlAffineRHS_def f g q.1 q.2
    rw [heq]
    exact (hf.comp contDiff_fst).add (contDiff_matMulVec (hg.comp contDiff_fst) contDiff_snd)
  have hjac : ∀ i : Fin l, ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ jacobianMat (fun y ↦ matCol (p y) i) q.1) := fun i ↦ by
    have h2 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
    exact (contDiff_jacobianMat (r := 1) (h2.symm ▸ contDiff_matCol hp i)).comp contDiff_fst
  have hsum : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ∑ i : Fin l, (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) q.1)
          (controlAffineRHS f g q.1 q.2)‖ ^ 2 +
        ‖jacobianMat (fun y ↦ matCol (p y) i) q.1 * p q.1‖ ^ 2)) :=
    ContDiff.sum fun i _ ↦ (contDiff_euclidean_norm_sq (contDiff_matMulVec (hjac i) hctrl)).add
      (contDiff_frobenius_norm_sq (obs_contDiff_matrix_mul (hjac i) (hp1.comp contDiff_fst)))
  exact (contDiff_const.mul ((contDiff_frobenius_norm_sq (hp1.comp contDiff_fst)).add hsum)).add
    contDiff_const

/-- Disturbance-dissipation bound using the quadratic gain term `iidobPsi` against the total
disturbance time derivative along any trajectory (shared by both ideal PDE DOB and IIDOB). -/
theorem disturbance_dissipation_le {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    {η ω₀ ω₁ r : ℝ} (hη : 0 < η) (hω₀ : 0 ≤ ω₀) (hr : r ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w w' : EuclideanSpace ℝ (Fin l)) (hw : ‖w‖ ≤ ω₀) (hw' : ‖w'‖ ≤ ω₁)
    (z : EuclideanSpace ℝ (Fin n)) :
    -(η / 2 * (‖p x‖ ^ 2 + ∑ i : Fin l,
        (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
          ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2))) * ‖z‖ ^ 2 +
      ⟪z, -(r⁻¹ • (matMulVec (p x) w' + ∑ i : Fin l, w.ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
          (controlAffineRHS f g x u + matMulVec (p x) w)))⟫ ≤
      iidobOmega η ω₀ ω₁ l / r ^ 2 := by
  set D := matMulVec (p x) w' + ∑ i : Fin l, w.ofLp i •
    matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
      (controlAffineRHS f g x u + matMulVec (p x) w)
  have hinner : ⟪z, -(r⁻¹ • D)⟫ ≤ ‖z‖ * (‖D‖ / |r|) := by
    calc ⟪z, -(r⁻¹ • D)⟫ ≤ ‖z‖ * ‖-(r⁻¹ • D)‖ := real_inner_le_norm z _
      _ = ‖z‖ * (‖D‖ / |r|) := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm ‖D‖]
  have hD_norm : ‖D‖ ≤ ‖p x‖ * ω₁ + ∑ i : Fin l,
      (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ * ω₀ +
        ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ * ω₀ ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_matMulVec_le (p x) w').trans
      (mul_le_mul_of_nonneg_left hw' (norm_nonneg _))) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)))
    let Ji := jacobianMat (fun y ↦ matCol (p y) i) x
    have hwi : |w.ofLp i| ≤ ω₀ := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w i).trans hw
    rw [matMulVec_add, ← matMulVec_mul, norm_smul, Real.norm_eq_abs]
    calc |w.ofLp i| * ‖matMulVec Ji (controlAffineRHS f g x u) + matMulVec (Ji * p x) w‖
        ≤ ω₀ * (‖matMulVec Ji (controlAffineRHS f g x u)‖ + ‖matMulVec (Ji * p x) w‖) :=
          mul_le_mul hwi (norm_add_le _ _) (norm_nonneg _) hω₀
      _ ≤ ω₀ * (‖matMulVec Ji (controlAffineRHS f g x u)‖ + ‖Ji * p x‖ * ω₀) :=
          mul_le_mul_of_nonneg_left (add_le_add_right ((norm_matMulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) _) hω₀
      _ = ‖matMulVec Ji (controlAffineRHS f g x u)‖ * ω₀ + ‖Ji * p x‖ * ω₀ ^ 2 := by ring
  have hzD : ⟪z, -(r⁻¹ • D)⟫ ≤ (‖p x‖ * ‖z‖) * (ω₁ / |r|) + ∑ i : Fin l,
      ((‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ * ‖z‖) *
        (ω₀ / |r|) + (‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ * ‖z‖) * (ω₀ ^ 2 / |r|)) := by
    refine hinner.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hD_norm (abs_pos.mpr hr).le) (norm_nonneg z)).trans_eq ?_)
    rw [add_div, mul_add, Finset.sum_div, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcomb := add_le_add (obs_young_div_sq (a := ‖p x‖ * ‖z‖) (b := ω₁) hη hr)
    (Finset.sum_le_sum (s := Finset.univ) fun i : Fin l ↦ fun _ ↦ add_le_add
      (obs_young_div_sq (a := ‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
        (controlAffineRHS f g x u)‖ * ‖z‖) (b := ω₀) hη hr)
      (obs_young_div_sq (a := ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ * ‖z‖)
        (b := ω₀ ^ 2) hη hr))
  have hrew : η / 2 * (‖p x‖ * ‖z‖) ^ 2 + ω₁ ^ 2 / (2 * η * r ^ 2) + ∑ i : Fin l,
      (η / 2 * (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
          (controlAffineRHS f g x u)‖ * ‖z‖) ^ 2 + ω₀ ^ 2 / (2 * η * r ^ 2) +
        (η / 2 * (‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ * ‖z‖) ^ 2 +
          (ω₀ ^ 2) ^ 2 / (2 * η * r ^ 2))) =
      η / 2 * (‖p x‖ ^ 2 + ∑ i : Fin l,
        (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (controlAffineRHS f g x u)‖ ^ 2 +
          ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2)) * ‖z‖ ^ 2 +
        iidobOmega η ω₀ ω₁ l / r ^ 2 := by
    rw [iidobOmega_def, div_div]
    have hsp : ∀ i : Fin l, η / 2 * (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
        (controlAffineRHS f g x u)‖ * ‖z‖) ^ 2 + ω₀ ^ 2 / (2 * η * r ^ 2) +
        (η / 2 * (‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ * ‖z‖) ^ 2 +
          (ω₀ ^ 2) ^ 2 / (2 * η * r ^ 2)) =
        η / 2 * (‖matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
          (controlAffineRHS f g x u)‖ ^ 2 + ‖jacobianMat (fun y ↦ matCol (p y) i) x * p x‖ ^ 2) *
            ‖z‖ ^ 2 + (ω₀ ^ 2 / (2 * η * r ^ 2) + ω₀ ^ 4 / (2 * η * r ^ 2)) := fun _ ↦ by ring
    simp_rw [hsp]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- Trajectory predicate for the ideal PDE-based I&I disturbance observer
$\dot{\xi} = -\frac{\partial \delta}{\partial x}(f(x) + g(x) u + \xi + \delta(x, u)) -
\frac{\partial \delta}{\partial u} v$ coupled to `IsAugmentedPlantTrajectory`. -/
def IsIdealPDEDOBTrajectory {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAugmentedPlantTrajectory f g p w x u v ∧
    ∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
      (-matMulVec (jacobianMat (fun y ↦ δ (y, u t)) (x t))
          (f (x t) + matMulVec (g (x t)) (u t) + ξ t + δ (x t, u t)) -
        matMulVec (jacobianMat (fun w_u ↦ δ (x t, w_u)) (u t)) (v t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsIdealPDEDOBTrajectory`. -/
theorem isIdealPDEDOBTrajectory_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsIdealPDEDOBTrajectory f g p w δ x u v ξ = (IsAugmentedPlantTrajectory f g p w x u v ∧
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
        (-matMulVec (jacobianMat (fun y ↦ δ (y, u t)) (x t))
            (f (x t) + matMulVec (g (x t)) (u t) + ξ t + δ (x t, u t)) -
          matMulVec (jacobianMat (fun w_u ↦ δ (x t, w_u)) (u t)) (v t)) (Set.Ici 0) t) := rfl

@[simp, grind =]
theorem isIdealPDEDOBTrajectory_iff {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsIdealPDEDOBTrajectory f g p w δ x u v ξ ↔ IsAugmentedPlantTrajectory f g p w x u v ∧
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt ξ
        (-matMulVec (jacobianMat (fun y ↦ δ (y, u t)) (x t))
            (f (x t) + matMulVec (g (x t)) (u t) + ξ t + δ (x t, u t)) -
          matMulVec (jacobianMat (fun w_u ↦ δ (x t, w_u)) (u t)) (v t)) (Set.Ici 0) t := Iff.rfl

/-- Subtype of all trajectories of `IsIdealPDEDOBTrajectory`. -/
def IdealPDEDOBTrajectorySubtype {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : Type :=
  {q : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m)) ×
      (ℝ → EuclideanSpace ℝ (Fin m)) × (ℝ → EuclideanSpace ℝ (Fin n)) //
    IsIdealPDEDOBTrajectory f g p w δ q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Lyapunov dissipation inequality for the ideal PDE-based disturbance observer: when
$\frac{\partial \delta}{\partial x} = \psi(x, u) I_n$, $V(t) = \frac{1}{2} \|e_d(t)\|^2$ satisfies
$\dot{V}(t) \le -\gamma \|e_d(t)\|^2 + \omega$ along `[0, ∞)`. -/
theorem idealPDEDOB_lyapunov_deriv_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {η γ ω₀ ω₁ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hδ : ContDiff ℝ 1 δ)
    (hpde : ∀ y w_u,
      jacobianMat (fun z ↦ δ (z, w_u)) y =
        iidobPsi f g p η γ y w_u • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hη : 0 < η) (hp : ContDiff ℝ 2 p) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (htraj : IsIdealPDEDOBTrajectory f g p w δ x u v ξ) {t : ℝ} (ht : 0 ≤ t) :
    let ed : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      disturbanceEstError (ξ s + δ (x s, u s)) (totalDisturbance p w (x s) s)
    let ed' : EuclideanSpace ℝ (Fin n) :=
      -iidobPsi f g p η γ (x t) (u t) • ed t -
        (matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
          matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
            (disturbedControlAffineRHS f g p w (x t) (u t) t))
    HasDerivWithinAt ed ed' (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖ed s‖ ^ 2) ⟪ed t, ed'⟫ (Set.Ici 0) t ∧
      ⟪ed t, ed'⟫ ≤ -γ * ‖ed t‖ ^ 2 + iidobOmega η ω₀ ω₁ l := by
  intro ed ed'
  have hδd := obs_hasDerivWithinAt_comp₂ ((hδ.differentiable one_ne_zero) (x t, u t))
    (htraj.1.hasDerivWithinAt_x ht) (htraj.1.hasDerivWithinAt_u ht)
  have hdd := hasDerivWithinAt_totalDisturbance
    (((hp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero) (x t))
    (htraj.1.hasDerivWithinAt_x ht) (hw.hasDerivWithinAt ht)
  have hed : HasDerivWithinAt ed ed' (Set.Ici 0) t := by
    refine (((htraj.2 t ht).add hδd).sub hdd).congr_deriv ?_
    simp only [ed', ed, disturbanceEstError_def, disturbedControlAffineRHS_def,
      totalDisturbance_def]
    rw [hpde (x t) (u t)]
    simp only [smul_matMulVec, matMulVec_one, neg_smul, smul_add, smul_sub]; abel
  refine ⟨hed, hasDerivWithinAt_half_norm_sq hed, ?_⟩
  have hdiss := disturbance_dissipation_le f g p hη hw.omega0_pos.le one_ne_zero (x t) (u t)
    (w t) (derivWithin w (Set.Ici 0) t) (hw.norm_le ht) (hw.norm_derivWithin_le ht) (ed t)
  rw [one_pow, div_one, inv_one, one_smul] at hdiss
  have hsplit : ⟪ed t, ed'⟫ = -iidobPsi f g p η γ (x t) (u t) * ‖ed t‖ ^ 2 +
      ⟪ed t, -(matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (controlAffineRHS f g (x t) (u t) + matMulVec (p (x t)) (w t)))⟫ := by
    change ⟪ed t, -iidobPsi f g p η γ (x t) (u t) • ed t - _⟫ = _
    rw [disturbedControlAffineRHS_eq_add_totalDisturbance, totalDisturbance_def,
      sub_eq_add_neg, inner_add_right, neg_smul, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, neg_mul]
  rw [hsplit, iidobPsi_def]; linarith

/-- Explicit exponential bound and global uniform ultimate boundedness of the disturbance
estimation error for the ideal PDE-based disturbance observer when
$\frac{\partial \delta}{\partial x} = \psi(x, u) I_n$. -/
theorem idealPDEDOB_globallyUUB {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {η γ ω₀ ω₁ : ℝ} (hδ : ContDiff ℝ 1 δ)
    (hpde : ∀ y w_u,
      jacobianMat (fun z ↦ δ (z, w_u)) y =
        iidobPsi f g p η γ y w_u • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hη : 0 < η) (hγ : 0 < γ) (hp : ContDiff ℝ 2 p) (hw : SatisfiesDisturbanceBound w ω₀ ω₁) :
    let edOf (q : IdealPDEDOBTrajectorySubtype f g p w δ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
      disturbanceEstError (q.1.2.2.2 t + δ (q.1.1 t, q.1.2.1 t)) (totalDisturbance p w (q.1.1 t) t)
    (∀ (q : IdealPDEDOBTrajectorySubtype f g p w δ), ∀ t ≥ 0,
      ‖edOf q t‖ ≤ Real.sqrt (‖edOf q 0‖ ^ 2 * Real.exp (-2 * γ * t) +
        iidobOmega η ω₀ ω₁ l / γ)) ∧
    IsGloballyUUB (fun q ↦ ‖edOf q 0‖) edOf ∧
    ∀ q : IdealPDEDOBTrajectorySubtype f g p w δ,
      IsUltimatelyBounded (edOf q) (Real.sqrt (iidobOmega η ω₀ ω₁ l / γ)) := by
  intro edOf
  have hbound : ∀ (q : IdealPDEDOBTrajectorySubtype f g p w δ), ∀ t ≥ 0,
      ‖edOf q t‖ ≤ Real.sqrt (‖edOf q 0‖ ^ 2 * Real.exp (-2 * γ * t) +
        iidobOmega η ω₀ ω₁ l / γ) := by
    intro q t ht
    have hstep := fun s (hs : s ∈ Set.Ici 0) ↦
      idealPDEDOB_lyapunov_deriv_le hδ hpde hη hp hw q.2 (t := s) hs
    have hV := (le_affine_exp_const_of_hasDerivWithinAt_Ici (μ := 2 * γ)
      (c := iidobOmega η ω₀ ω₁ l) (by positivity) (iidobOmega_nonneg hη.le ω₀ ω₁ l)
      (fun s hs ↦ (hstep s hs).2.1) (fun s hs ↦ by linarith [(hstep s hs).2.2]) ht).2
    refine Real.le_sqrt_of_sq_le ?_
    have hdiv : iidobOmega η ω₀ ω₁ l / (2 * γ) = (iidobOmega η ω₀ ω₁ l / γ) / 2 := by ring
    have hexp : -(2 * γ) * t = -2 * γ * t := by ring
    rw [hdiv, hexp] at hV; linarith
  have huub := isGloballyUUB_of_sqrt_exp_bound (initNorm := fun q ↦ ‖edOf q 0‖) (err := edOf)
    (μ := 2 * γ) (B := iidobOmega η ω₀ ω₁ l / γ) (by positivity)
    (div_nonneg (iidobOmega_nonneg hη.le ω₀ ω₁ l) hγ.le) (fun q ↦ norm_nonneg _)
    (fun q t ht ↦ by simpa only [neg_mul] using hbound q t ht)
  exact ⟨hbound, huub.1, huub.2⟩

end AugmentedPlantAndGain

/-! ### 2. Hadamard Coordinate Decomposition -/

section HadamardDecomposition

/-- $i$-th coordinate-slice vector $(\hat{x}_1, \dots, \hat{x}_{i-1}, x_i, \hat{x}_{i+1}, \dots,
\hat{x}_n)$ replacing the $i$-th coordinate of `xHat` with `x.ofLp i`. -/
def coordSlice {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update xHat.ofLp i (x.ofLp i))

/-- Definitional unfolding of `coordSlice`. -/
theorem coordSlice_def {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice x xHat i = WithLp.toLp 2 (Function.update xHat.ofLp i (x.ofLp i)) := rfl

@[simp, grind =]
theorem coordSlice_apply {n : ℕ} (x xHat : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    (coordSlice x xHat i).ofLp j = Function.update xHat.ofLp i (x.ofLp i) j := rfl

@[simp, grind =]
theorem coordSlice_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice x x i = x := by ext j; simp [coordSlice_apply]

/-- Smoothness of `(x, xHat) ↦ coordSlice x xHat i` at arbitrary regularity `r`. -/
theorem contDiff_coordSlice {n : ℕ} (r : ℕ∞ω) (i : Fin n) :
    ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ coordSlice p.1 p.2 i) := by
  rw [obs_contDiff_euclidean_iff]; intro j
  by_cases hji : j = i
  · subst hji
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (coordSlice p.1 p.2 j).ofLp j) = fun p ↦ p.1.ofLp j := funext fun p ↦ by simp
    rw [heq]; exact (obsProjCLM j).contDiff.comp contDiff_fst
  · have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (coordSlice p.1 p.2 i).ofLp j) = fun p ↦ p.2.ofLp j := funext fun p ↦ by simp [hji]
    rw [heq]; exact (obsProjCLM j).contDiff.comp contDiff_snd

/-- Coordinate-slice Hadamard decomposition predicate: continuous scalar factors `δ i j` satisfying
$\psi(\mathrm{coordSlice}(x, \hat{x}, i), u) - \psi(x, u) = -\sum_{j=1}^n \delta_{i j}(x, \hat{x},
u) e_j$. -/
def IsHadamardDecomposition {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ i j : Fin n, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ δ i j q.1 q.2.1 q.2.2)) ∧
  ∀ (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n),
    ψ (coordSlice x xHat i) u - ψ x u =
      -∑ j : Fin n, δ i j x xHat u * (stateEstError x xHat).ofLp j

/-- Definitional unfolding of `IsHadamardDecomposition`. -/
theorem isHadamardDecomposition_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsHadamardDecomposition ψ δ =
      ((∀ i j : Fin n, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ δ i j q.1 q.2.1 q.2.2)) ∧
      ∀ (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n),
        ψ (coordSlice x xHat i) u - ψ x u =
          -∑ j : Fin n, δ i j x xHat u * (stateEstError x xHat).ofLp j) := rfl

@[simp, grind =]
theorem isHadamardDecomposition_iff {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    IsHadamardDecomposition ψ δ ↔
      (∀ i j : Fin n, Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ δ i j q.1 q.2.1 q.2.2)) ∧
      ∀ (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n),
        ψ (coordSlice x xHat i) u - ψ x u =
          -∑ j : Fin n, δ i j x xHat u * (stateEstError x xHat).ofLp j := Iff.rfl

/-- Canonical averaged-derivative Hadamard factors $\delta_{i j}(x, \hat{x}, u)$ associated with a
scalar gain $\psi(x, u)$. -/
def canonicalHadamardDelta {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (i j : Fin n)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if j = i then 0 else -∫ s in (0 : ℝ)..1,
    fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x)) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `canonicalHadamardDelta`. -/
theorem canonicalHadamardDelta_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (i j : Fin n)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    canonicalHadamardDelta ψ i j x xHat u = if j = i then 0 else -∫ s in (0 : ℝ)..1,
      fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x))
        (EuclideanSpace.single j 1) := rfl

/-- Every jointly $C^1$ function $\psi(x, u)$ admits `canonicalHadamardDelta ψ` as a continuous
`IsHadamardDecomposition`. -/
theorem isHadamardDecomposition_canonicalHadamardDelta {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2)) :
    IsHadamardDecomposition ψ (canonicalHadamardDelta ψ) := by
  let P := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  constructor
  · intro i j
    by_cases hji : j = i
    · have heq : (fun q : P ↦ canonicalHadamardDelta ψ i j q.1 q.2.1 q.2.2) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [canonicalHadamardDelta_def, hji]
      rw [heq]; exact continuous_const
    · have hψ_on : ContDiffOn ℝ ((0 : ℕ∞ω) + 1)
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ p.1 p.2) Set.univ := by
        simpa using hψ.contDiffOn
      have hpart : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          fderiv ℝ (fun y ↦ ψ y p.2) p.1 (EuclideanSpace.single j 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
          (continuousOn_univ.mp (hψ_on.fderiv_partial_of_isOpen isOpen_univ).continuousOn)
      have hcs : Continuous (fun r : P × ℝ ↦ coordSlice r.1.1 r.1.2.1 i) :=
        (contDiff_coordSlice 0 i).continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have hF : ContDiffOn ℝ (0 : ℕ∞) (fun r : P × ℝ ↦
          fderiv ℝ (fun y ↦ ψ y r.1.2.2) (r.1.1 + r.2 • (coordSlice r.1.1 r.1.2.1 i - r.1.1))
            (EuclideanSpace.single j 1)) Set.univ :=
        contDiffOn_zero.mpr (hpart.comp (((continuous_fst.comp continuous_fst).add
          (continuous_snd.smul (hcs.sub (continuous_fst.comp continuous_fst)))).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))).continuousOn
      have hint_cont : Continuous (fun q : P ↦ ∫ s : unitInterval, (1 : ℝ) •
          fderiv ℝ (fun y ↦ ψ y q.2.2) (q.1 + (s : ℝ) • (coordSlice q.1 q.2.1 i - q.1))
            (EuclideanSpace.single j 1)) :=
        (contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn
          (MeasureTheory.integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF
          fun _ _ _ ↦ Set.mem_univ _)).continuous
      have heq : (fun q : P ↦ canonicalHadamardDelta ψ i j q.1 q.2.1 q.2.2) = fun q ↦
          -∫ s : unitInterval, (1 : ℝ) • fderiv ℝ (fun y ↦ ψ y q.2.2)
            (q.1 + (s : ℝ) • (coordSlice q.1 q.2.1 i - q.1)) (EuclideanSpace.single j 1) :=
        funext fun _ ↦ by
          simp [canonicalHadamardDelta_def, hji, TauCeti.intervalIntegral_eq_integral_unitInterval]
      rw [heq]; exact hint_cont.neg
  · intro x xHat u i
    let g : ℝ → ℝ := fun s ↦ ψ (x + s • (coordSlice x xHat i - x)) u
    have hψu : ContDiff ℝ 1 (fun y ↦ ψ y u) := hψ.comp (contDiff_id.prodMk contDiff_const)
    have hgd : ∀ s : ℝ, HasDerivAt g
        (fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x))
          (coordSlice x xHat i - x)) s := fun s ↦
      ((hψu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const (coordSlice x xHat i - x)).const_add x)
    have hcont_fd : Continuous fun s : ℝ ↦
        fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x)) :=
      (hψu.fderiv_right (m := 0) (by norm_num)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hgd s)
      ((hcont_fd.clm_apply continuous_const).intervalIntegrable 0 1)
    have hg01 : g 1 - g 0 = ψ (coordSlice x xHat i) u - ψ x u := by simp [g]
    rw [← hg01, ← hftc]
    have hv : coordSlice x xHat i - x = ∑ j : Fin n,
        (if j = i then 0 else (stateEstError x xHat).ofLp j) • EuclideanSpace.single j 1 := by
      conv_lhs => rw [obs_euclideanSpace_eq_sum_single (coordSlice x xHat i - x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hfun : (fun s : ℝ ↦ fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x))
          (coordSlice x xHat i - x)) = fun s ↦
        ∑ j : Fin n, (if j = i then 0 else (stateEstError x xHat).ofLp j) *
          fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x))
            (EuclideanSpace.single j 1) := by
      funext s
      let Ls := fderiv ℝ (fun y ↦ ψ y u) (x + s • (coordSlice x xHat i - x))
      change Ls (coordSlice x xHat i - x) = ∑ j : Fin n,
        (if j = i then 0 else (stateEstError x xHat).ofLp j) * Ls (EuclideanSpace.single j 1)
      rw [hv, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
      (((hcont_fd.clm_apply continuous_const).intervalIntegrable 0 1).const_mul _),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, canonicalHadamardDelta_def]
    by_cases hji : j = i <;> simp [hji]; ring

end HadamardDecomposition

/-! ### 3. Approximation Integral $\beta(x, \hat{x}, u)$ and Partial Jacobians -/

section BetaAndJacobians

/-- Coordinate-slice integral $\beta(x, \hat{x}, u) \in \mathbb{R}^n$ whose $i$-th component
integrates $\tau \mapsto \psi(\hat{x}_1, \dots, \tau, \dots, \hat{x}_n, u)$ from $0$ to $x_i$. -/
def iidobBeta {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∫ τ in (0 : ℝ)..(x.ofLp i),
    ψ (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u

/-- Definitional unfolding of `iidobBeta`. -/
theorem iidobBeta_def {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBeta ψ x xHat u = WithLp.toLp 2 fun i ↦ ∫ τ in (0 : ℝ)..(x.ofLp i),
      ψ (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u := rfl

@[simp, grind =]
theorem iidobBeta_apply {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (iidobBeta ψ x xHat u).ofLp i = ∫ τ in (0 : ℝ)..(x.ofLp i),
      ψ (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u := rfl

/-- Rescaled `[0, 1]` integral representation of `(iidobBeta ψ x xHat u).ofLp i`, valid for all
signs of `x.ofLp i` (including `x.ofLp i = 0`). -/
theorem iidobBeta_apply_eq_mul_integral_unit {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (iidobBeta ψ x xHat u).ofLp i = x.ofLp i * ∫ s in (0 : ℝ)..1,
      ψ (WithLp.toLp 2 (Function.update xHat.ofLp i (s * x.ofLp i))) u := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun τ ↦ ψ (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u) (x.ofLp i)
  rw [zero_mul, one_mul, smul_eq_mul] at h; rw [iidobBeta_apply, h.symm]

private lemma obs_contDiff_update_tau {n : ℕ} (r : ℕ∞ω) (i : Fin n) :
    ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      WithLp.toLp 2 (Function.update p.1.ofLp i p.2)) := by
  rw [obs_contDiff_euclidean_iff]; intro k
  by_cases hki : k = i
  · subst hki
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (WithLp.toLp 2 (Function.update p.1.ofLp k p.2)).ofLp k) = fun p ↦ p.2 :=
      funext fun _ ↦ by simp
    rw [heq]; exact contDiff_snd
  · have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (WithLp.toLp 2 (Function.update p.1.ofLp i p.2)).ofLp k) = fun p ↦ p.1.ofLp k :=
      funext fun _ ↦ by simp [hki]
    rw [heq]; exact (obsProjCLM k).contDiff.comp contDiff_fst

/-- Joint $C^1$ smoothness of `(x, xHat, u) ↦ iidobBeta ψ x xHat u` whenever `(x, u) ↦ ψ x u` is
$C^1$. -/
theorem contDiff_iidobBeta {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2)) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ iidobBeta ψ q.1 q.2.1 q.2.2) := by
  let Q := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  rw [obs_contDiff_euclidean_iff]; intro i
  have hF : ContDiff ℝ (1 : ℕ∞) (fun p : Q × ℝ ↦
      ψ (WithLp.toLp 2 (Function.update p.1.2.1.ofLp i (p.2 * p.1.1.ofLp i))) p.1.2.2) :=
    hψ.comp (((obs_contDiff_update_tau 1 i).comp
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.mul ((obsProjCLM i).contDiff.comp (contDiff_fst.comp contDiff_fst))))).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hint : ContDiff ℝ 1 (fun q : Q ↦ ∫ s : unitInterval, (1 : ℝ) •
      ψ (WithLp.toLp 2 (Function.update q.2.1.ofLp i ((s : ℝ) * q.1.ofLp i))) q.2.2) :=
    contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (MeasureTheory.integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF.contDiffOn
      fun _ _ _ ↦ Set.mem_univ _)
  have heq : (fun q : Q ↦ (iidobBeta ψ q.1 q.2.1 q.2.2).ofLp i) = fun q ↦
      q.1.ofLp i * ∫ s : unitInterval, (1 : ℝ) •
        ψ (WithLp.toLp 2 (Function.update q.2.1.ofLp i ((s : ℝ) * q.1.ofLp i))) q.2.2 := by
    funext q
    rw [iidobBeta_apply_eq_mul_integral_unit, TauCeti.intervalIntegral_eq_integral_unitInterval]
    simp only [one_smul]
  rw [heq]; exact ((obsProjCLM i).contDiff.comp contDiff_fst).mul hint

/-- Partial Jacobian matrix $\frac{\partial \beta}{\partial x}(x, \hat{x}, u)$. -/
def iidobBetaJacX {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun y ↦ iidobBeta ψ y xHat u) x

/-- Definitional unfolding of `iidobBetaJacX`. -/
theorem iidobBetaJacX_def {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBetaJacX ψ x xHat u = jacobianMat (fun y ↦ iidobBeta ψ y xHat u) x := rfl

@[simp, grind =]
theorem iidobBetaJacX_apply {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    iidobBetaJacX ψ x xHat u i j =
      (fderiv ℝ (fun y ↦ iidobBeta ψ y xHat u) x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Partial Jacobian matrix $\frac{\partial \beta}{\partial \hat{x}}(x, \hat{x}, u)$. -/
def iidobBetaJacXHat {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMat (fun yHat ↦ iidobBeta ψ x yHat u) xHat

/-- Definitional unfolding of `iidobBetaJacXHat`. -/
theorem iidobBetaJacXHat_def {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBetaJacXHat ψ x xHat u = jacobianMat (fun yHat ↦ iidobBeta ψ x yHat u) xHat := rfl

@[simp, grind =]
theorem iidobBetaJacXHat_apply {n m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    iidobBetaJacXHat ψ x xHat u i j =
      (fderiv ℝ (fun yHat ↦ iidobBeta ψ x yHat u) xHat (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Partial Jacobian matrix $\frac{\partial \beta}{\partial u}(x, \hat{x}, u)$. -/
def iidobBetaJacU {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  jacobianMat (fun w ↦ iidobBeta ψ x xHat w) u

/-- Definitional unfolding of `iidobBetaJacU`. -/
theorem iidobBetaJacU_def {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBetaJacU ψ x xHat u = jacobianMat (fun w ↦ iidobBeta ψ x xHat w) u := rfl

@[simp, grind =]
theorem iidobBetaJacU_apply {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    iidobBetaJacU ψ x xHat u i j =
      (fderiv ℝ (fun w ↦ iidobBeta ψ x xHat w) u (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Three-variable chain rule for `iidobBeta ψ` along `HasDerivWithinAt` trajectories on
`Set.Ici 0`. -/
theorem hasDerivWithinAt_iidobBeta_comp {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {x' xHat' : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    (hx : HasDerivWithinAt x x' (Set.Ici 0) t) (hxHat : HasDerivWithinAt xHat xHat' (Set.Ici 0) t)
    (hu : HasDerivWithinAt u u' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ iidobBeta ψ (x s) (xHat s) (u s))
      (matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) x' +
        matMulVec (iidobBetaJacXHat ψ (x t) (xHat t) (u t)) xHat' +
        matMulVec (iidobBetaJacU ψ (x t) (xHat t) (u t)) u') (Set.Ici 0) t :=
  obs_hasDerivWithinAt_comp₃ (F := fun q ↦ iidobBeta ψ q.1 q.2.1 q.2.2)
    (((contDiff_iidobBeta hψ).differentiable one_ne_zero) (x t, xHat t, u t)) hx hxHat hu

/-- Fundamental Theorem of Calculus formula for the partial Jacobian
$\frac{\partial \beta}{\partial x}(x, \hat{x}, u) = \mathrm{diag}_i[\psi(\mathrm{coordSlice}(x,
\hat{x}, i), u)]$. -/
theorem iidobBetaJacX_eq_diagonal {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBetaJacX ψ x xHat u = Matrix.diagonal fun i ↦ ψ (coordSlice x xHat i) u := by
  have hslice_c : ContDiff ℝ 1 (fun y ↦ iidobBeta ψ y xHat u) :=
    (contDiff_iidobBeta hψ).comp (contDiff_id.prodMk (contDiff_const (c := (xHat, u))))
  have hdiff := (hslice_c.differentiable one_ne_zero) x
  ext i j
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ (iidobBeta ψ (x + s • EuclideanSpace.single j 1) xHat u).ofLp i)
      (iidobBetaJacX ψ x xHat u i j) 0 :=
    (obsProjCLM i).hasFDerivAt.comp_hasDerivAt 0
      (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
  by_cases hij : i = j
  · subst hij
    have hcont : Continuous (fun τ : ℝ ↦ ψ (WithLp.toLp 2 (Function.update xHat.ofLp i τ)) u) :=
      hψ.continuous.comp (((obs_contDiff_update_tau 0 i).continuous.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)
    have hftc : HasDerivAt (fun τ : ℝ ↦ ∫ r in (0 : ℝ)..τ,
        ψ (WithLp.toLp 2 (Function.update xHat.ofLp i r)) u)
        (ψ (coordSlice x xHat i) u) (x.ofLp i) := by
      simpa [coordSlice_def] using (hcont.integral_hasStrictDerivAt 0 (x.ofLp i)).hasDerivAt
    have hcoord : HasDerivAt (fun s : ℝ ↦ x.ofLp i + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp i)
    have hcomp2 : HasDerivAt
        (fun s : ℝ ↦ (iidobBeta ψ (x + s • EuclideanSpace.single i 1) xHat u).ofLp i)
        (ψ (coordSlice x xHat i) u) 0 := by
      have hc := (hftc.comp_of_eq (0 : ℝ) hcoord (add_zero _).symm).congr_deriv (mul_one _)
      exact hc.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [iidobBeta_apply, Function.comp_apply])
    simpa [Matrix.diagonal_apply_eq] using hcomp.unique hcomp2
  · have heq : (fun s : ℝ ↦ (iidobBeta ψ (x + s • EuclideanSpace.single j 1) xHat u).ofLp i) =
        fun _ ↦ (iidobBeta ψ x xHat u).ofLp i := funext fun _ ↦ by simp [iidobBeta_apply, hij]
    simpa [Matrix.diagonal_apply_ne _ hij] using
      hcomp.unique (heq ▸ hasDerivAt_const (0 : ℝ) ((iidobBeta ψ x xHat u).ofLp i))

/-- Joint $C^r$ smoothness of `iidobBetaJacX ψ` when `(x, u) ↦ ψ x u` is $C^r$ with `1 ≤ r`. -/
theorem contDiff_iidobBetaJacX {n m : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2)) :
    ContDiff ℝ r (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ iidobBetaJacX ψ q.1 q.2.1 q.2.2) := by
  have hψ1 := hψ.of_le hr
  rw [obs_contDiff_matrix_iff]; intro i j
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ iidobBetaJacX ψ q.1 q.2.1 q.2.2 i j) =
      fun q ↦ if i = j then ψ (coordSlice q.1 q.2.1 i) q.2.2 else 0 :=
    funext fun q ↦ by rw [iidobBetaJacX_eq_diagonal hψ1]; simp [Matrix.diagonal_apply]
  rw [heq]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact hψ.comp (((contDiff_coordSlice r j).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd))
  · simp only [hij, ↓reduceIte]; exact contDiff_const

/-- Continuity of `iidobBetaJacX ψ` on the product space when `ψ` is jointly $C^1$. -/
theorem continuous_iidobBetaJacX {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m) ↦ iidobBetaJacX ψ q.1 q.2.1 q.2.2) :=
  (contDiff_iidobBetaJacX le_rfl hψ).continuous

/-- PDE approximation error $e_\psi(x, \hat{x}, u) = \left\|\psi(x, u) I_n -
\frac{\partial \beta}{\partial x}(x, \hat{x}, u)\right\|_F$. -/
def iidobApproxError {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖ψ x u • (1 : Matrix (Fin n) (Fin n) ℝ) - iidobBetaJacX ψ x xHat u‖

/-- Definitional unfolding of `iidobApproxError`. -/
theorem iidobApproxError_def {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobApproxError ψ x xHat u =
      ‖ψ x u • (1 : Matrix (Fin n) (Fin n) ℝ) - iidobBetaJacX ψ x xHat u‖ := rfl

@[simp, grind =]
theorem iidobApproxError_self {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobApproxError ψ x x u = 0 := by
  rw [iidobApproxError_def, iidobBetaJacX_eq_diagonal hψ]
  have heq : ψ x u • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun i : Fin n ↦ ψ (coordSlice x x i) u := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, sub_self, norm_zero]

/-- $j$-th diagonal Hadamard perturbation matrix $\Delta_j(x, \hat{x}, u)$. -/
def iidobDeltaMat {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (j : Fin n) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ δ i j x xHat u

/-- Definitional unfolding of `iidobDeltaMat`. -/
theorem iidobDeltaMat_def {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (j : Fin n) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobDeltaMat δ j x xHat u = Matrix.diagonal fun i ↦ δ i j x xHat u := rfl

@[simp, grind =]
theorem iidobDeltaMat_apply {n m : ℕ}
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (j : Fin n) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r c : Fin n) :
    iidobDeltaMat δ j x xHat u r c = if r = c then δ r j x xHat u else 0 :=
  Matrix.diagonal_apply _ r c

/-- Hadamard expansion $\frac{\partial \beta}{\partial x}(x, \hat{x}, u) = \psi(x, u) I_n -
\sum_{j=1}^n e_j \Delta_j$. -/
theorem iidobBetaJacX_eq_sub_sum_deltaMat {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    (hδ : IsHadamardDecomposition ψ δ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    iidobBetaJacX ψ x xHat u = ψ x u • (1 : Matrix (Fin n) (Fin n) ℝ) -
      ∑ j : Fin n, (stateEstError x xHat).ofLp j • iidobDeltaMat δ j x xHat u := by
  rw [iidobBetaJacX_eq_diagonal hψ]; ext i k
  by_cases hik : i = k
  · subst hik
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.sum_apply, iidobDeltaMat_apply, ↓reduceIte, smul_eq_mul, mul_one,
      eq_add_of_sub_eq (hδ.2 x xHat u i)]
    linarith [show ∑ j : Fin n, δ i j x xHat u * (stateEstError x xHat).ofLp j =
      ∑ j : Fin n, (stateEstError x xHat).ofLp j * δ i j x xHat u from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  · simp [Matrix.sum_apply, hik]

/-- Leibniz integral rule for the entries of $\frac{\partial \beta}{\partial \hat{x}}$:
$(\frac{\partial \beta}{\partial \hat{x}})_{i j} = \int_0^{x_i} \frac{\partial}{\partial \hat{x}_j}
\psi(\hat{x}_1, \dots, \tau, \dots, \hat{x}_n, u)\, d\tau$. -/
theorem iidobBetaJacXHat_apply_eq_integral {n m : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (i j : Fin n) :
    iidobBetaJacXHat ψ x xHat u i j =
      ∫ τ in (0 : ℝ)..(x.ofLp i),
        fderiv ℝ (fun yHat ↦ ψ (WithLp.toLp 2 (Function.update yHat.ofLp i τ)) u) xHat
          (EuclideanSpace.single j 1) := by
  have hslice_c : ContDiff ℝ 1 (fun yHat ↦ iidobBeta ψ x yHat u) :=
    (contDiff_iidobBeta hψ).comp
      ((contDiff_const (c := x)).prodMk (contDiff_id.prodMk (contDiff_const (c := u))))
  have hdiff := (hslice_c.differentiable one_ne_zero) xHat
  have hline : HasDerivAt (fun s : ℝ ↦ xHat + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add xHat
  have hbase : xHat = xHat + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) := by simp
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ (iidobBeta ψ x (xHat + s • EuclideanSpace.single j 1) u).ofLp i)
      (iidobBetaJacXHat ψ x xHat u i j) 0 :=
    (obsProjCLM i).hasFDerivAt.comp_hasDerivAt 0
      (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hbase)
  let G : ℝ × ℝ → ℝ := fun p ↦
    ψ (WithLp.toLp 2 (Function.update (xHat + p.1 • EuclideanSpace.single j (1 : ℝ)).ofLp i p.2)) u
  have hG : ContDiffOn ℝ 1 G Set.univ :=
    (hψ.comp (((obs_contDiff_update_tau 1 i).comp
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)).prodMk
        contDiff_const)).contDiffOn
  have hleib := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (x₀ := 0) (a := 0) (b := x.ofLp i) (Set.subset_univ _)).2
  have hG' : ∀ τ : ℝ, fderiv ℝ G (0, τ) (1, 0) =
      fderiv ℝ (fun yHat ↦ ψ (WithLp.toLp 2 (Function.update yHat.ofLp i τ)) u) xHat
        (EuclideanSpace.single j 1) := fun τ ↦ by
    let Fτ : EuclideanSpace ℝ (Fin n) → ℝ := fun yHat ↦
      ψ (WithLp.toLp 2 (Function.update yHat.ofLp i τ)) u
    have hFτc : ContDiff ℝ 1 Fτ := hψ.comp (((obs_contDiff_update_tau 1 i).comp
      (contDiff_id.prodMk (contDiff_const (c := τ)))).prodMk (contDiff_const (c := u)))
    have h1 := (((hG.differentiableOn one_ne_zero (0, τ) (Set.mem_univ _)).differentiableAt
      Filter.univ_mem).hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) τ))
    exact h1.unique (((hFτc.differentiable one_ne_zero) xHat).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hline hbase)
  exact hcomp.unique (by simpa only [iidobBeta_apply, G, hG'] using hleib)

end BetaAndJacobians

end Papers.arxiv_2309_06718
