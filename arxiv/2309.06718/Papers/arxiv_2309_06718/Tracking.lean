module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v1), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2309_06718.Observer

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Immersion and Invariance Disturbance-Observer-Based Tracking Controller

Smooth Moore–Penrose right inverse construction via `Matrix.pinv` from pointwise right
invertibility, virtual tracking control $u_d$, auxiliary input-rate feedback $v$ with
partial-derivative terms $\mathcal{G}_1$ and $\mathcal{G}_2$, composite Lyapunov global uniform
ultimate boundedness analysis, and dynamic surface low-pass filtering for `arXiv:2309.06718v1`,
proved under standard Lean axioms.

## Main declarations

* **Moore–Penrose right inverse**: `pinv_eq_transpose_mul_inv`, `det_mul_transpose_ne_zero`,
  `isUnit_mul_transpose`, `mul_pinv_eq_one`, `contDiff_pinv`,
  `IsSmoothRightInverse`, `isSmoothRightInverse_pinv`.
* **Tracking control law and trajectory chain rule**: `IsBoundedReference`, `trackingStateError`,
  `trackingInputError`, `trackingDesiredInput`, `mul_trackingDesiredInput`,
  `contDiff_trackingDesiredInput`, `trackingUdDerivT`, `trackingUdJacX`, `trackingUdDerivR`,
  `trackingUdJacDHat`, `trackingG1`, `trackingG2`, `trackingAuxControl`,
  `hasDerivWithinAt_trackingDesiredInput`.
* **Composite Lyapunov stability and global UUB**: `trackingLyapunovV1`, `trackingLyapunovV2`,
  `trackingRate`, `trackingRate_pos`, `trackingVarpiEx`, `IsIIDOBTrackingTrajectory`,
  `IIDOBTrackingTrajectorySubtype`, `hasDerivWithinAt_trackingLyapunovV1`,
  `trackingLyapunovV1_deriv_le`, `hasDerivWithinAt_trackingLyapunovV2`,
  `trackingLyapunovV2_deriv_le`, `norm_trackingStateError_le`, `closedLoop_state_and_input_bounded`,
  `iidob_trackingError_globallyUUB`, `iidob_tracking_canonical_globallyUUB`,
  `exists_nondegenerate_iidob_tracking_system`.
* **Dynamic surface low-pass filter**: `IsDynamicSurfaceFilter`, `isDynamicSurfaceFilter_iff_smul`,
  `dynamicSurfaceFiltered`, `isDynamicSurfaceFilter_dynamicSurfaceFiltered`,
  `norm_dynamicSurfaceFiltered_le`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v1`), Section III
(`\label{sec:dob}`, lines 428–466):
* Pointwise right inverse $g^\dagger$ of $g(x)$ (lines 432, 435, 443): `Matrix.pinv`,
  `pinv_eq_transpose_mul_inv`, `mul_pinv_eq_one`, `contDiff_pinv`,
  `isSmoothRightInverse_pinv`.
* Tracking controller `\label{trackingcontrol}` (eqs. (19a)–(19b), lines 436–443) and $\dot{u}_d
  = \mathcal{G}_1 - \mathcal{G}_2 z$
  (lines 450–451): `trackingDesiredInput`, `trackingG1`, `trackingG2`, `trackingAuxControl`,
  `hasDerivWithinAt_trackingDesiredInput`.
* Proposition 1 (`\label{theorem:tracking}`, lines 434–457): `trackingLyapunovV1_deriv_le`,
  `trackingLyapunovV2_deriv_le`, `norm_trackingStateError_le`,
  `iidob_trackingError_globallyUUB`, `iidob_tracking_canonical_globallyUUB`.
* Remark 6 (`\label{remark:surface}`, lines 461–465): `IsDynamicSurfaceFilter`,
  `dynamicSurfaceFiltered`, `isDynamicSurfaceFilter_dynamicSurfaceFiltered`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### Internal Matrix and Multivariable Chain-Rule Helpers -/

section PrivateHelpers

private def trkMatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma trk_matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma trk_contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  refine ⟨fun hM i j ↦ (trkMatrixEntryCLM i j).contDiff.comp hM, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ trk_matrix_eq_sum_smul_single (M x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma trk_contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m k : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} {N : E → Matrix (Fin m) (Fin k) ℝ}
    (hM : ContDiff ℝ r M) (hN : ContDiff ℝ r N) : ContDiff ℝ r (fun x ↦ M x * N x) := by
  rw [trk_contDiff_matrix_iff]; intro i j
  change ContDiff ℝ r (fun x ↦ ∑ a : Fin m, M x i a * N x a j)
  exact ContDiff.sum fun a _ ↦
    (trk_contDiff_matrix_iff.mp hM i a).mul (trk_contDiff_matrix_iff.mp hN a j)

private lemma trk_contDiff_matrix_transpose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} (hM : ContDiff ℝ r M) :
    ContDiff ℝ r (fun x ↦ (M x)ᵀ) := by
  rw [trk_contDiff_matrix_iff]; intro i j; exact trk_contDiff_matrix_iff.mp hM j i

private lemma trk_contDiff_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContDiff ℝ r M) (hdet : ∀ x, (M x).det ≠ 0) : ContDiff ℝ r (fun x ↦ (M x)⁻¹) := by
  have hentry := trk_contDiff_matrix_iff.mp hM
  rw [trk_contDiff_matrix_iff]; intro i j
  have hupd : ∀ k l : Fin n,
      ContDiff ℝ r (fun x ↦ (M x).updateRow j (Pi.single i (1 : ℝ)) k l) := fun k l ↦ by
    by_cases hk : k = j
    · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
    · simpa [Matrix.updateRow_ne hk] using hentry k l
  have hadj : ContDiff ℝ r (fun x ↦ (M x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det hupd
  have heq : (fun x ↦ (M x)⁻¹ i j) = fun x ↦ ((M x).det)⁻¹ * (M x).adjugate i j :=
    funext fun x ↦ by simp [Matrix.inv_def]
  rw [heq]; exact ((ContDiff.matrix_det hentry).inv hdet).mul hadj

private lemma trk_hasDerivWithinAt_comp₄ {n m : ℕ}
    {F : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x dHat : ℝ → EuclideanSpace ℝ (Fin n)} {x' dHat' : EuclideanSpace ℝ (Fin n)}
    {r : ℝ → ℝ} {r' : ℝ} {s : Set ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (t, x t, r t, dHat t))
    (hx : HasDerivWithinAt x x' s t) (hr : HasDerivWithinAt r r' s t)
    (hd : HasDerivWithinAt dHat dHat' s t) :
    HasDerivWithinAt (fun τ ↦ F (τ, x τ, r τ, dHat τ))
      (deriv (fun τ ↦ F (τ, x t, r t, dHat t)) t +
        matMulVec (jacobianMat (fun y ↦ F (t, y, r t, dHat t)) (x t)) x' +
        r' • deriv (fun ρ ↦ F (t, x t, ρ, dHat t)) (r t) +
        matMulVec (jacobianMat (fun yHat ↦ F (t, x t, r t, yHat)) (dHat t)) dHat') s t := by
  let q₀ := (t, x t, r t, dHat t)
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t s)
      (HasDerivWithinAt.prodMk hx (HasDerivWithinAt.prodMk hr hd)))
  have h1 : deriv (fun τ ↦ F (τ, x t, r t, dHat t)) t = fderiv ℝ F q₀ (1, 0, 0, 0) :=
    (hF.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x t, r t, dHat t)))).deriv
  have h2 : fderiv ℝ (fun y ↦ F (t, y, r t, dHat t)) (x t) x' = fderiv ℝ F q₀ (0, x', 0, 0) :=
    congrArg (· x') (hF.hasFDerivAt.comp (x t) ((hasFDerivAt_const (𝕜 := ℝ) t (x t)).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (r t, dHat t) (x t))))).fderiv
  have h3 : deriv (fun ρ ↦ F (t, x t, ρ, dHat t)) (r t) = fderiv ℝ F q₀ (0, 0, 1, 0) :=
    (hF.hasFDerivAt.comp_hasDerivAt (r t) ((hasDerivAt_const (r t) t).prodMk
      ((hasDerivAt_const (r t) (x t)).prodMk
        ((hasDerivAt_id (r t)).prodMk (hasDerivAt_const (r t) (dHat t)))))).deriv
  have h4 : fderiv ℝ (fun yHat ↦ F (t, x t, r t, yHat)) (dHat t) dHat' =
      fderiv ℝ F q₀ (0, 0, 0, dHat') :=
    congrArg (· dHat') (hF.hasFDerivAt.comp (dHat t)
      ((hasFDerivAt_const (𝕜 := ℝ) t (dHat t)).prodMk ((hasFDerivAt_const (𝕜 := ℝ) (x t) (dHat t)
        ).prodMk ((hasFDerivAt_const (𝕜 := ℝ) (r t) (dHat t)).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) (dHat t)))))).fderiv
  refine hcomp.congr_deriv ?_
  rw [matMulVec_jacobianMat_eq_fderiv, matMulVec_jacobianMat_eq_fderiv, h1, h2, h3, h4,
    ← map_smul, ← map_add, ← map_add, ← map_add]
  congr 1; ext <;> simp

end PrivateHelpers

/-! ### 1. Moore–Penrose Smooth Right Inverse from Pointwise Right Invertibility -/

section MoorePenroseRightInverse

/-- If a real $n \times m$ matrix $A$ admits a right inverse $R$ with $A R = I_n$, then
$\det(A A^\top) \ne 0$. -/
theorem det_mul_transpose_ne_zero {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∃ R : Matrix (Fin m) (Fin n) ℝ, A * R = 1) : (A * Aᵀ).det ≠ 0 := by
  rcases hA with ⟨R, hR⟩
  intro hdet
  obtain ⟨v, hv_ne, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v) = 0 := by
    calc (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ *ᵥ v)
        = ∑ j : Fin m, (∑ i : Fin n, A i j * v i) * (Aᵀ *ᵥ v) j := by
            simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      _ = ∑ i : Fin n, v i * ∑ j : Fin m, A i j * (Aᵀ *ᵥ v) j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = v ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]; rfl
      _ = 0 := by simp [hmv]
  have hw0 : Aᵀ *ᵥ v = 0 := funext fun j ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp hdot j
      (Finset.mem_univ j))
  have hRt : Rᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  exact hv_ne <| by
    rw [← Matrix.one_mulVec v, ← hRt, ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero]

/-- If a real $n \times m$ matrix $A$ admits a right inverse, then $A A^\top$ is an invertible
unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_mul_transpose {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∃ R : Matrix (Fin m) (Fin n) ℝ, A * R = 1) : IsUnit (A * Aᵀ) :=
  (A * Aᵀ).isUnit_iff_isUnit_det.mpr (IsUnit.mk0 _ (det_mul_transpose_ne_zero hA))

/-- Explicit full-row-rank formula `A.pinv = Aᵀ * (A * Aᵀ)⁻¹` for `Matrix.pinv` whenever a real
matrix $A$ admits a right inverse. -/
theorem pinv_eq_transpose_mul_inv {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∃ R : Matrix (Fin m) (Fin n) ℝ, A * R = 1) : A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hinj : Function.Injective A.vecMul := by
    rcases hA with ⟨R, hR⟩
    intro x y hxy
    have hmul := congrArg (fun v ↦ Matrix.vecMul v R) hxy
    simpa only [Matrix.vecMul_vecMul, hR, Matrix.vecMul_one] using hmul
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_vecMul_injective hinj

/-- Whenever $A$ admits a right inverse, the Moore–Penrose pseudoinverse `A.pinv` satisfies
$A A^\dagger = I_n$. -/
theorem mul_pinv_eq_one {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∃ R : Matrix (Fin m) (Fin n) ℝ, A * R = 1) : A * A.pinv = 1 := by
  rw [pinv_eq_transpose_mul_inv hA, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ) (IsUnit.mk0 _ (det_mul_transpose_ne_zero hA))

/-- Smoothness of `Matrix.pinv`: if $g : \mathbb{R}^n \to \mathbb{R}^{n \times m}$ is $C^1$ and
pointwise right-invertible, then $x \mapsto (g x).\mathrm{pinv}$ is globally $C^1$. -/
theorem contDiff_pinv {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hg : ContDiff ℝ 1 g) (hinv : ∀ x, ∃ R : Matrix (Fin m) (Fin n) ℝ, g x * R = 1) :
    ContDiff ℝ 1 (fun x ↦ (g x).pinv) := by
  rw [funext fun x ↦ pinv_eq_transpose_mul_inv (hinv x)]
  have hgT := trk_contDiff_matrix_transpose hg
  exact trk_contDiff_matrix_mul hgT (trk_contDiff_matrix_inv (trk_contDiff_matrix_mul hg hgT)
    (fun x ↦ det_mul_transpose_ne_zero (hinv x)))

/-- Predicate for a $C^1$ global right inverse $g^\dagger$ of the input matrix field $g$:
$g^\dagger \in C^1$ and $g(x) g^\dagger(x) = I_n$ for all $x \in \mathbb{R}^n$. -/
def IsSmoothRightInverse {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ContDiff ℝ 1 gRightInv ∧ ∀ x : EuclideanSpace ℝ (Fin n), g x * gRightInv x = 1

/-- Definitional unfolding of `IsSmoothRightInverse`. -/
theorem isSmoothRightInverse_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) :
    IsSmoothRightInverse g gRightInv =
      (ContDiff ℝ 1 gRightInv ∧ ∀ x : EuclideanSpace ℝ (Fin n), g x * gRightInv x = 1) := rfl

@[simp, grind =]
theorem isSmoothRightInverse_iff {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) :
    IsSmoothRightInverse g gRightInv ↔
      ContDiff ℝ 1 gRightInv ∧ ∀ x : EuclideanSpace ℝ (Fin n), g x * gRightInv x = 1 := Iff.rfl

/-- Canonical construction of `IsSmoothRightInverse` via `Matrix.pinv` whenever $g$ is $C^1$ and
pointwise right-invertible. -/
theorem isSmoothRightInverse_pinv {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (hg : ContDiff ℝ 1 g) (hinv : ∀ x, ∃ R : Matrix (Fin m) (Fin n) ℝ, g x * R = 1) :
    IsSmoothRightInverse g (fun x ↦ (g x).pinv) :=
  ⟨contDiff_pinv hg hinv, fun x ↦ mul_pinv_eq_one (hinv x)⟩

end MoorePenroseRightInverse

/-! ### 2. Reference Regularity, Virtual Control $u_d$, $\mathcal{G}_1, \mathcal{G}_2$, and $v$ -/

section TrackingControlLaw

/-- Reference trajectory regularity and boundedness predicate on $[0, \infty)$: $x_d \in C^2$, with
$x_d(t)$ and $\dot{x}_d(t)$ uniformly bounded for all $t \ge 0$. -/
def IsBoundedReference {n : ℕ} (xd : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 2 xd ∧ (∃ B₀ : ℝ, ∀ t ≥ 0, ‖xd t‖ ≤ B₀) ∧ (∃ B₁ : ℝ, ∀ t ≥ 0, ‖deriv xd t‖ ≤ B₁)

/-- Definitional unfolding of `IsBoundedReference`. -/
theorem isBoundedReference_def {n : ℕ} (xd : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBoundedReference xd = (ContDiff ℝ 2 xd ∧ (∃ B₀ : ℝ, ∀ t ≥ 0, ‖xd t‖ ≤ B₀) ∧
      (∃ B₁ : ℝ, ∀ t ≥ 0, ‖deriv xd t‖ ≤ B₁)) := rfl

@[simp, grind =]
theorem isBoundedReference_iff {n : ℕ} (xd : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsBoundedReference xd ↔ ContDiff ℝ 2 xd ∧ (∃ B₀ : ℝ, ∀ t ≥ 0, ‖xd t‖ ≤ B₀) ∧
      (∃ B₁ : ℝ, ∀ t ≥ 0, ‖deriv xd t‖ ≤ B₁) := Iff.rfl

/-- Right-hand derivative of a $C^2$ reference trajectory `xd` on `Set.Ici 0`. -/
theorem IsBoundedReference.hasDerivWithinAt_xd {n : ℕ} {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    (hxd : IsBoundedReference xd) (t : ℝ) : HasDerivWithinAt xd (deriv xd t) (Set.Ici 0) t :=
  (((hxd.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiable one_ne_zero) t).hasDerivAt
    |>.hasDerivWithinAt

/-- State tracking error $e_x = x - x_d$. -/
def trackingStateError {n : ℕ} (x xd : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - xd

/-- Definitional unfolding of `trackingStateError`. -/
theorem trackingStateError_def {n : ℕ} (x xd : EuclideanSpace ℝ (Fin n)) :
    trackingStateError x xd = x - xd := rfl

@[simp, grind =]
theorem trackingStateError_apply {n : ℕ} (x xd : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (trackingStateError x xd).ofLp i = x.ofLp i - xd.ofLp i := rfl

@[simp, grind =]
theorem trackingStateError_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    trackingStateError x x = 0 := sub_self x

/-- Input tracking error $e_u = u - u_d$. -/
def trackingInputError {m : ℕ} (u ud : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  u - ud

/-- Definitional unfolding of `trackingInputError`. -/
theorem trackingInputError_def {m : ℕ} (u ud : EuclideanSpace ℝ (Fin m)) :
    trackingInputError u ud = u - ud := rfl

@[simp, grind =]
theorem trackingInputError_apply {m : ℕ} (u ud : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (trackingInputError u ud).ofLp j = u.ofLp j - ud.ofLp j := rfl

@[simp, grind =]
theorem trackingInputError_self {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    trackingInputError u u = 0 := sub_self u

section TrackingDesiredInputAndPartials

variable {n m : ℕ} (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

section UdAndPartials

variable (xd : ℝ → EuclideanSpace ℝ (Fin n)) (α₁ t : ℝ) (x : EuclideanSpace ℝ (Fin n))
variable (r : ℝ) (dHat : EuclideanSpace ℝ (Fin n))

/-- Virtual desired control input
$u_d(t, x, r, \hat{d}) = -g^\dagger(x)\left(f(x) + \left(\alpha_1 + \frac{1}{2} r^2\right)
(x - x_d(t)) + \hat{d} - \dot{x}_d(t)\right)$. -/
def trackingDesiredInput : EuclideanSpace ℝ (Fin m) :=
  -matMulVec (gRightInv x) (f x + (α₁ + (1 / 2 : ℝ) * r ^ 2) • (x - xd t) + dHat - deriv xd t)

/-- Definitional unfolding of `trackingDesiredInput`. -/
theorem trackingDesiredInput_def :
    trackingDesiredInput gRightInv f xd α₁ t x r dHat = -matMulVec (gRightInv x)
      (f x + (α₁ + (1 / 2 : ℝ) * r ^ 2) • (x - xd t) + dHat - deriv xd t) := rfl

/-- Partial time derivative $\frac{\partial u_d}{\partial t}(t, x, r, \hat{d}) \in \mathbb{R}^m$. -/
def trackingUdDerivT : EuclideanSpace ℝ (Fin m) :=
  deriv (fun τ ↦ trackingDesiredInput gRightInv f xd α₁ τ x r dHat) t

/-- Definitional unfolding of `trackingUdDerivT`. -/
theorem trackingUdDerivT_def : trackingUdDerivT gRightInv f xd α₁ t x r dHat =
    deriv (fun τ ↦ trackingDesiredInput gRightInv f xd α₁ τ x r dHat) t := rfl

/-- Partial state Jacobian $\frac{\partial u_d}{\partial x}(t, x, r, \hat{d}) \in
\mathbb{R}^{m \times n}$. -/
def trackingUdJacX : Matrix (Fin m) (Fin n) ℝ :=
  jacobianMat (fun y ↦ trackingDesiredInput gRightInv f xd α₁ t y r dHat) x

/-- Definitional unfolding of `trackingUdJacX`. -/
theorem trackingUdJacX_def : trackingUdJacX gRightInv f xd α₁ t x r dHat =
    jacobianMat (fun y ↦ trackingDesiredInput gRightInv f xd α₁ t y r dHat) x := rfl

@[simp, grind =]
theorem trackingUdJacX_apply (i : Fin m) (j : Fin n) :
    trackingUdJacX gRightInv f xd α₁ t x r dHat i j =
      (fderiv ℝ (fun y ↦ trackingDesiredInput gRightInv f xd α₁ t y r dHat) x
        (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Partial scaling derivative $\frac{\partial u_d}{\partial r}(t, x, r, \hat{d}) \in
\mathbb{R}^m$. -/
def trackingUdDerivR : EuclideanSpace ℝ (Fin m) :=
  deriv (fun ρ ↦ trackingDesiredInput gRightInv f xd α₁ t x ρ dHat) r

/-- Definitional unfolding of `trackingUdDerivR`. -/
theorem trackingUdDerivR_def : trackingUdDerivR gRightInv f xd α₁ t x r dHat =
    deriv (fun ρ ↦ trackingDesiredInput gRightInv f xd α₁ t x ρ dHat) r := rfl

/-- Partial disturbance-estimate Jacobian
$\frac{\partial u_d}{\partial \hat{d}}(t, x, r, \hat{d}) \in \mathbb{R}^{m \times n}$. -/
def trackingUdJacDHat : Matrix (Fin m) (Fin n) ℝ :=
  jacobianMat (fun yHat ↦ trackingDesiredInput gRightInv f xd α₁ t x r yHat) dHat

/-- Definitional unfolding of `trackingUdJacDHat`. -/
theorem trackingUdJacDHat_def : trackingUdJacDHat gRightInv f xd α₁ t x r dHat =
    jacobianMat (fun yHat ↦ trackingDesiredInput gRightInv f xd α₁ t x r yHat) dHat := rfl

@[simp, grind =]
theorem trackingUdJacDHat_apply (i : Fin m) (j : Fin n) :
    trackingUdJacDHat gRightInv f xd α₁ t x r dHat i j =
      (fderiv ℝ (fun yHat ↦ trackingDesiredInput gRightInv f xd α₁ t x r yHat) dHat
        (EuclideanSpace.single j 1)).ofLp i := rfl

end UdAndPartials

/-- Known feedforward partial-derivative vector
$\mathcal{G}_1 = \frac{\partial u_d}{\partial t} + \frac{\partial u_d}{\partial x}(f(x) + g(x) u +
\hat{d}) + \dot{r} \frac{\partial u_d}{\partial r}$. -/
def trackingG1 (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (α₁ t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (r rDot : ℝ) (dHat : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  trackingUdDerivT gRightInv f xd α₁ t x r dHat +
    matMulVec (trackingUdJacX gRightInv f xd α₁ t x r dHat) (controlAffineRHS f g x u + dHat) +
    rDot • trackingUdDerivR gRightInv f xd α₁ t x r dHat

/-- Definitional unfolding of `trackingG1`. -/
theorem trackingG1_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (α₁ t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (r rDot : ℝ) (dHat : EuclideanSpace ℝ (Fin n)) :
    trackingG1 gRightInv f g xd α₁ t x u r rDot dHat =
      trackingUdDerivT gRightInv f xd α₁ t x r dHat +
        matMulVec (trackingUdJacX gRightInv f xd α₁ t x r dHat) (controlAffineRHS f g x u + dHat) +
        rDot • trackingUdDerivR gRightInv f xd α₁ t x r dHat := rfl

/-- Scaled disturbance-error sensitivity matrix
$\mathcal{G}_2 = r \left(\frac{\partial u_d}{\partial \hat{d}} \frac{\partial \beta}{\partial x} +
\frac{\partial u_d}{\partial x}\right) \in \mathbb{R}^{m \times n}$. -/
def trackingG2 (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (α₁ t : ℝ) (x xHat : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) (dHat : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  r • (trackingUdJacDHat gRightInv f xd α₁ t x r dHat * iidobBetaJacX ψ x xHat u +
    trackingUdJacX gRightInv f xd α₁ t x r dHat)

/-- Definitional unfolding of `trackingG2`. -/
theorem trackingG2_def (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (α₁ t : ℝ) (x xHat : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) (dHat : EuclideanSpace ℝ (Fin n)) :
    trackingG2 gRightInv f ψ xd α₁ t x xHat u r dHat =
      r • (trackingUdJacDHat gRightInv f xd α₁ t x r dHat * iidobBetaJacX ψ x xHat u +
        trackingUdJacX gRightInv f xd α₁ t x r dHat) := rfl

/-- Auxiliary input-rate feedback control law
$v = -\alpha_2 e_u + \mathcal{G}_1 - g(x)^\top e_x - \frac{\|\mathcal{G}_2\|_F^2}{2} e_u$. -/
def trackingAuxControl (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (θ c α₁ α₂ t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EuclideanSpace ℝ (Fin m) :=
  let dHat := iidobEstDisturbance ψ ξ x xHat u; let rDot := iidobRRHS δ θ c x xHat u r;
  let ex := trackingStateError x (xd t);
  let ud := trackingDesiredInput gRightInv f xd α₁ t x r dHat;
  let eu := trackingInputError u ud; let G1 := trackingG1 gRightInv f g xd α₁ t x u r rDot dHat;
  let G2 := trackingG2 gRightInv f ψ xd α₁ t x xHat u r dHat;
  -(α₂ • eu) + G1 - matMulVec (g x)ᵀ ex - (‖G2‖ ^ 2 / 2) • eu

/-- Definitional unfolding of `trackingAuxControl`. -/
theorem trackingAuxControl_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (θ c α₁ α₂ t : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    trackingAuxControl gRightInv f g ψ δ xd θ c α₁ α₂ t x xHat u ξ r =
      (let dHat := iidobEstDisturbance ψ ξ x xHat u; let rDot := iidobRRHS δ θ c x xHat u r;
       let ex := trackingStateError x (xd t);
       let ud := trackingDesiredInput gRightInv f xd α₁ t x r dHat;
       let eu := trackingInputError u ud;
       let G1 := trackingG1 gRightInv f g xd α₁ t x u r rDot dHat;
       let G2 := trackingG2 gRightInv f ψ xd α₁ t x xHat u r dHat;
       -(α₂ • eu) + G1 - matMulVec (g x)ᵀ ex - (‖G2‖ ^ 2 / 2) • eu) := rfl

end TrackingDesiredInputAndPartials

/-- Cancellation identity $g(x) u_d = -\left(f(x) + \left(\alpha_1 + \frac{1}{2} r^2\right)
(x - x_d(t)) + \hat{d} - \dot{x}_d(t)\right)$ whenever $g(x) g^\dagger(x) = I_n$. -/
theorem mul_trackingDesiredInput {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xd : ℝ → EuclideanSpace ℝ (Fin n))
    (α₁ t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (r : ℝ) (dHat : EuclideanSpace ℝ (Fin n))
    (hinv : g x * gRightInv x = 1) :
    matMulVec (g x) (trackingDesiredInput gRightInv f xd α₁ t x r dHat) =
      -(f x + (α₁ + (1 / 2 : ℝ) * r ^ 2) • (x - xd t) + dHat - deriv xd t) := by
  rw [trackingDesiredInput_def, matMulVec_neg, ← matMulVec_mul, hinv, matMulVec_one]

/-- Joint $C^1$ smoothness of `(t, x, r, dHat) ↦ trackingDesiredInput gRightInv f xd α₁ t x r dHat`
when $f \in C^1$, $g^\dagger \in C^1$, and $x_d \in C^2$. -/
theorem contDiff_trackingDesiredInput {n m : ℕ}
    {gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    (hgR : ContDiff ℝ 1 gRightInv) (hf : ContDiff ℝ 1 f) (hxd : ContDiff ℝ 2 xd) (α₁ : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      trackingDesiredInput gRightInv f xd α₁ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Q := ℝ × EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)
  have ht : ContDiff ℝ 1 (fun q : Q ↦ q.1) := contDiff_fst
  have hx : ContDiff ℝ 1 (fun q : Q ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have hr : ContDiff ℝ 1 (fun q : Q ↦ q.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hd : ContDiff ℝ 1 (fun q : Q ↦ q.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have h2 : (1 : ℕ∞ω) + 1 = 2 := by norm_num
  have hgain : ContDiff ℝ 1 (fun q : Q ↦ α₁ + (1 / 2 : ℝ) * (q.2.2.1) ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hr.pow 2))
  have hvec : ContDiff ℝ 1 (fun q : Q ↦
      f q.2.1 + (α₁ + (1 / 2 : ℝ) * (q.2.2.1) ^ 2) • (q.2.1 - xd q.1) + q.2.2.2 - deriv xd q.1) :=
    (((hf.comp hx).add (hgain.smul (hx.sub ((hxd.of_le (by norm_num)).comp ht)))).add hd).sub
      (((h2 ▸ hxd).deriv').comp ht)
  exact (contDiff_matMulVec (hgR.comp hx) hvec).neg

/-- Exact right-hand time derivative of the virtual desired input $u_d$ along any
`IsIIDOBTrajectory` on `Set.Ici 0`: $\dot{u}_d(t) = \mathcal{G}_1(t) - \mathcal{G}_2(t) z(t)$. -/
theorem hasDerivWithinAt_trackingDesiredInput {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ} {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {xd : ℝ → EuclideanSpace ℝ (Fin n)} {c η k₁ k₂ θ γ α₁ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hgR : ContDiff ℝ 1 gRightInv)
    (hp : ContDiff ℝ 2 p) (hxd : ContDiff ℝ 2 xd)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r) {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let dHat := fun s ↦ iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s)
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let rDot := iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)
    HasDerivWithinAt (fun s ↦ trackingDesiredInput gRightInv f xd α₁ s (x s) (r s) (dHat s))
      (trackingG1 gRightInv f g xd α₁ t (x t) (u t) (r t) rDot (dHat t) -
        matMulVec (trackingG2 gRightInv f ψ xd α₁ t (x t) (xHat t) (u t) (r t) (dHat t)) zt)
      (Set.Ici 0) t := by
  intro ψ dHat zt rDot
  have hud_diff := ((contDiff_trackingDesiredInput hgR hf hxd α₁).differentiable one_ne_zero)
    (t, x t, r t, dHat t)
  have hdHat := (hasDerivWithinAt_iidobEstDisturbance hc hf hg hp htraj ht).2
  have htraj_u := isIIDOBTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mp htraj
  refine (trk_hasDerivWithinAt_comp₄ hud_diff (htraj_u.1.hasDerivWithinAt_x ht)
    (htraj_u.2.2.2.2 t ht) hdHat).congr_deriv ?_
  have hr_ne : r t ≠ 0 := (lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc htraj ht)).ne'
  have hed_eq := disturbanceEstError_eq_smul_scaledEstError (ξ t)
    (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_ne
  rw [disturbanceEstError_def] at hed_eq
  have hx_rhs : disturbedControlAffineRHS f g p w (x t) (u t) t =
      (controlAffineRHS f g (x t) (u t) + dHat t) - r t • zt := by
    rw [disturbedControlAffineRHS_eq_add_totalDisturbance]
    have hdHat_eq := iidobEstDisturbance_def ψ (ξ t) (x t) (xHat t) (u t)
    dsimp only [dHat, zt]; rw [hdHat_eq, ← hed_eq]; abel
  rw [hx_rhs, trackingG1_def, trackingG2_def, trackingUdDerivT_def, trackingUdJacX_def,
    trackingUdDerivR_def, trackingUdJacDHat_def, matMulVec_sub, matMulVec_smul, neg_smul,
    matMulVec_neg, matMulVec_smul, smul_matMulVec, add_matMulVec, matMulVec_mul, smul_add]
  dsimp only [ψ, zt, rDot]; abel

end TrackingControlLaw

/-! ### 3. Composite Lyapunov Analysis and Closed-Loop Global UUB -/

section TrackingStability

/-- First tracking Lyapunov function candidate
$V_1(e_x, z) = \frac{1}{2} \|e_x\|^2 + \frac{1}{2} \|z\|^2$. -/
def trackingLyapunovV1 {n : ℕ} (ex z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖ex‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Definitional unfolding of `trackingLyapunovV1`. -/
theorem trackingLyapunovV1_def {n : ℕ} (ex z : EuclideanSpace ℝ (Fin n)) :
    trackingLyapunovV1 ex z = (1 / 2 : ℝ) * ‖ex‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

/-- Augmented tracking Lyapunov function candidate
$V_2(e_x, z, e_u) = V_1(e_x, z) + \frac{1}{2} \|e_u\|^2$. -/
def trackingLyapunovV2 {n m : ℕ} (ex z : EuclideanSpace ℝ (Fin n))
    (eu : EuclideanSpace ℝ (Fin m)) : ℝ := trackingLyapunovV1 ex z + (1 / 2 : ℝ) * ‖eu‖ ^ 2

/-- Definitional unfolding of `trackingLyapunovV2`. -/
theorem trackingLyapunovV2_def {n m : ℕ} (ex z : EuclideanSpace ℝ (Fin n))
    (eu : EuclideanSpace ℝ (Fin m)) :
    trackingLyapunovV2 ex z eu = trackingLyapunovV1 ex z + (1 / 2 : ℝ) * ‖eu‖ ^ 2 := rfl

/-- Closed-loop tracking exponential decay rate
$\vartheta = \min\{\min\{2 \alpha_1, 2 \kappa - 2\}, 2 \alpha_2\}$. -/
def trackingRate (α₁ κ α₂ : ℝ) : ℝ := min (min (2 * α₁) (2 * κ - 2)) (2 * α₂)

/-- Definitional unfolding of `trackingRate`. -/
theorem trackingRate_def (α₁ κ α₂ : ℝ) :
    trackingRate α₁ κ α₂ = min (min (2 * α₁) (2 * κ - 2)) (2 * α₂) := rfl

/-- Strict positivity of `trackingRate α₁ κ α₂` when $\alpha_1 > 0$, $\kappa > 1$, and
$\alpha_2 > 0$. -/
theorem trackingRate_pos {α₁ κ α₂ : ℝ} (hα₁ : 0 < α₁) (hκ : 1 < κ) (hα₂ : 0 < α₂) :
    0 < trackingRate α₁ κ α₂ := by
  rw [trackingRate_def, lt_min_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Tracking state-error exponential envelope
$\varrho_{e_x}(\vartheta, \omega, V_{2,0}, t) = \sqrt{2 V_{2,0} e^{-\vartheta t} +
\frac{2 \omega}{\vartheta}}$. -/
def trackingVarpiEx (ϑ obsOmega V20 t : ℝ) : ℝ :=
  Real.sqrt (2 * V20 * Real.exp (-ϑ * t) + 2 * obsOmega / ϑ)

/-- Definitional unfolding of `trackingVarpiEx`. -/
theorem trackingVarpiEx_def (ϑ obsOmega V20 t : ℝ) :
    trackingVarpiEx ϑ obsOmega V20 t =
      Real.sqrt (2 * V20 * Real.exp (-ϑ * t) + 2 * obsOmega / ϑ) := rfl

/-- Closed-loop plant, IIDOB, and tracking-controller trajectory predicate on `Set.Ici 0`. -/
def IsIIDOBTrackingTrajectory {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (c η k₁ k₂ θ γ α₁ α₂ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) : Prop :=
  IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r ∧ ∀ t ∈ Set.Ici 0,
    v t = trackingAuxControl gRightInv f g (iidobPsi f g p η γ) δ xd θ c α₁ α₂
      t (x t) (xHat t) (u t) (ξ t) (r t)

/-- Definitional unfolding of `IsIIDOBTrackingTrajectory`. -/
theorem isIIDOBTrackingTrajectory_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (c η k₁ k₂ θ γ α₁ α₂ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) :
    IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r =
      (IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r ∧ ∀ t ∈ Set.Ici 0,
        v t = trackingAuxControl gRightInv f g (iidobPsi f g p η γ) δ xd θ c α₁ α₂
          t (x t) (xHat t) (u t) (ξ t) (r t)) := rfl

@[simp, grind =]
theorem isIIDOBTrackingTrajectory_iff {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (c η k₁ k₂ θ γ α₁ α₂ : ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ) :
    IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r ↔
      IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r ∧ ∀ t ∈ Set.Ici 0,
        v t = trackingAuxControl gRightInv f g (iidobPsi f g p η γ) δ xd θ c α₁ α₂
          t (x t) (xHat t) (u t) (ξ t) (r t) := Iff.rfl

/-- Subtype of all closed-loop trajectories satisfying `IsIIDOBTrackingTrajectory`. -/
def IIDOBTrackingTrajectorySubtype {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (xd : ℝ → EuclideanSpace ℝ (Fin n)) (c η k₁ k₂ θ γ α₁ α₂ : ℝ) : Type :=
  {q : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin n)) ×
      (ℝ → EuclideanSpace ℝ (Fin m)) × (ℝ → EuclideanSpace ℝ (Fin m)) ×
      (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → ℝ) //
    IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2}

/-- Right-hand derivative of the scaled estimation error $z$ along an IIDOB trajectory at time
$t$. -/
def iidobScaledErrorDeriv {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η θ γ : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let ψ := iidobPsi f g p η γ;
  let zt := scaledEstError ξ (iidobBeta ψ x xHat u) (totalDisturbance p w x t) r;
  let dDeriv := matMulVec (p x) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
    matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x) (disturbedControlAffineRHS f g p w x u t);
  (-(iidobRRHS δ θ c x xHat u r / r)) • zt - matMulVec (iidobBetaJacX ψ x xHat u) zt - r⁻¹ • dDeriv

/-- Definitional unfolding of `iidobScaledErrorDeriv`. -/
theorem iidobScaledErrorDeriv_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ) (w : ℝ → EuclideanSpace ℝ (Fin l))
    (δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (c η θ γ : ℝ) (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r t : ℝ) :
    iidobScaledErrorDeriv f g p w δ c η θ γ x xHat u ξ r t =
      (let ψ := iidobPsi f g p η γ;
       let zt := scaledEstError ξ (iidobBeta ψ x xHat u) (totalDisturbance p w x t) r;
       let dDeriv := matMulVec (p x) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
         matMulVec (jacobianMat (fun y ↦ matCol (p y) i) x)
           (disturbedControlAffineRHS f g p w x u t);
       (-(iidobRRHS δ θ c x xHat u r / r)) • zt - matMulVec (iidobBetaJacX ψ x xHat u) zt -
         r⁻¹ • dDeriv) := rfl

section LyapunovDerivativesAndBounds

variable {n m l : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
variable {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
variable {w : ℝ → EuclideanSpace ℝ (Fin l)}
variable {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}

/-- Right-hand time derivative of $V_1(s) = \frac{1}{2} \|e_x(s)\|^2 + \frac{1}{2} \|z(s)\|^2$
along any `IsIIDOBTrajectory` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_trackingLyapunovV1 {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ} (hc : 0 ≤ c) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hp : ContDiff ℝ 2 p) (hw : SatisfiesDisturbanceBound w ω₀ ω₁) (hxd : ContDiff ℝ 1 xd)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r) {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ex := fun s ↦ trackingStateError (x s) (xd s)
    let z := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let ex' := disturbedControlAffineRHS f g p w (x t) (u t) t - deriv xd t
    HasDerivWithinAt (fun s ↦ trackingLyapunovV1 (ex s) (z s))
      (⟪ex t, ex'⟫ +
        ⟪z t, iidobScaledErrorDeriv f g p w δ c η θ γ (x t) (xHat t) (u t) (ξ t) (r t) t⟫)
      (Set.Ici 0) t := by
  intro ψ ex z ex'
  have hhx := (isIIDOBTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mp htraj).1
    |>.hasDerivWithinAt_x ht
  have hhxd : HasDerivWithinAt xd (deriv xd t) (Set.Ici 0) t :=
    ((hxd.differentiable one_ne_zero) t).hasDerivAt.hasDerivWithinAt
  have heq : (fun s ↦ trackingLyapunovV1 (ex s) (z s)) =
      fun s ↦ (1 / 2 : ℝ) * ‖ex s‖ ^ 2 + iidobLyapunovV (z s) :=
    funext fun _ ↦ by rw [trackingLyapunovV1_def, iidobLyapunovV_def]
  rw [heq]; exact (hasDerivWithinAt_half_norm_sq (hhx.sub hhxd)).add
    (hasDerivWithinAt_iidobLyapunovV hc hf hg hp hw htraj ht)

section WithRightInverse

variable {gRightInv : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}

/-- Pointwise dissipation inequality for the first tracking Lyapunov function $V_1$:
$\dot{V}_1(t) \le -\alpha_1 \|e_x(t)\|^2 - \left(\kappa - \frac{1}{2}\right) \|z(t)\|^2 +
\langle e_x(t), g(x(t)) e_u(t) \rangle + \omega$. -/
theorem trackingLyapunovV1_deriv_le (xd : ℝ → EuclideanSpace ℝ (Fin n))
    {c η k₁ k₂ θ γ ω₀ ω₁ : ℝ} (α₁ : ℝ) (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hinv : ∀ x, g x * gRightInv x = 1) {x xHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {u v : ℝ → EuclideanSpace ℝ (Fin m)} {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r) {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ext := trackingStateError (x t) (xd t)
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let dHat := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
    let eut := trackingInputError (u t) (trackingDesiredInput gRightInv f xd α₁ t (x t) (r t) dHat)
    let ex' := disturbedControlAffineRHS f g p w (x t) (u t) t - deriv xd t
    ⟪ext, ex'⟫ + ⟪zt, iidobScaledErrorDeriv f g p w δ c η θ γ (x t) (xHat t) (u t) (ξ t) (r t) t⟫ ≤
      -α₁ * ‖ext‖ ^ 2 - (iidobKappa γ c θ n - 1 / 2) * ‖zt‖ ^ 2 +
        ⟪ext, matMulVec (g (x t)) eut⟫ + iidobOmega η ω₀ ω₁ l := by
  intro ψ ext zt dHat eut ex'
  let udt := trackingDesiredInput gRightInv f xd α₁ t (x t) (r t) dHat
  have hc : 0 < c := (validIIDOBParams_iff _ _ _ _ _ _ _ |>.mp hparams).1
  have hr_pos : 0 < r t := lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc.le htraj ht)
  have hVz := (iidobLyapunovVDeriv_le hparams hf hg hp hw hδ htraj ht).2; dsimp only at hVz
  have hu_split : u t = udt + eut := by dsimp only [eut, udt]; rw [trackingInputError_def]; abel
  have hgud : matMulVec (g (x t)) udt =
      -(f (x t) + (α₁ + (1 / 2 : ℝ) * r t ^ 2) • ext + dHat - deriv xd t) := by
    dsimp only [udt, ext]; rw [trackingStateError_def]
    exact mul_trackingDesiredInput f xd α₁ t (r t) dHat (hinv (x t))
  have hed_eq := disturbanceEstError_eq_smul_scaledEstError (ξ t)
    (iidobBeta ψ (x t) (xHat t) (u t)) (totalDisturbance p w (x t) t) hr_pos.ne'
  rw [disturbanceEstError_def] at hed_eq
  have hrz : totalDisturbance p w (x t) t - dHat = -(r t • zt) := by
    dsimp only [dHat, zt]; rw [iidobEstDisturbance_def, ← hed_eq]; abel
  have hex'_eq : ex' =
      -((α₁ + (1 / 2 : ℝ) * r t ^ 2) • ext) - r t • zt + matMulVec (g (x t)) eut := by
    dsimp only [ex']
    rw [disturbedControlAffineRHS_eq_add_totalDisturbance, controlAffineRHS_def, hu_split,
      matMulVec_add, hgud]
    calc f (x t) + (-(f (x t) + (α₁ + (1 / 2 : ℝ) * r t ^ 2) • ext + dHat - deriv xd t) +
            matMulVec (g (x t)) eut) + totalDisturbance p w (x t) t - deriv xd t
        = -((α₁ + (1 / 2 : ℝ) * r t ^ 2) • ext) + (totalDisturbance p w (x t) t - dHat) +
            matMulVec (g (x t)) eut := by abel
      _ = -((α₁ + (1 / 2 : ℝ) * r t ^ 2) • ext) - r t • zt + matMulVec (g (x t)) eut := by
            rw [hrz]; abel
  have hex_inner : ⟪ext, ex'⟫ = -(α₁ + (1 / 2 : ℝ) * r t ^ 2) * ‖ext‖ ^ 2 - r t * ⟪ext, zt⟫ +
      ⟪ext, matMulVec (g (x t)) eut⟫ := by
    rw [hex'_eq, sub_eq_add_neg, inner_add_right, inner_add_right, inner_neg_right,
      inner_neg_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hcs : -r t * ⟪ext, zt⟫ ≤ (r t * ‖ext‖) * ‖zt‖ := by
    calc -r t * ⟪ext, zt⟫ = r t * ⟪-ext, zt⟫ := by rw [inner_neg_left]; ring
      _ ≤ r t * (‖-ext‖ * ‖zt‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hr_pos.le
      _ = (r t * ‖ext‖) * ‖zt‖ := by rw [norm_neg]; ring
  rw [iidobScaledErrorDeriv_def]; dsimp only [zt, ψ]
  linarith [sq_nonneg (r t * ‖ext‖ - ‖zt‖)]

/-- Right-hand time derivative of $V_2(s) = V_1(e_x(s), z(s)) + \frac{1}{2} \|e_u(s)\|^2$ along any
`IsIIDOBTrajectory` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_trackingLyapunovV2 {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ : ℝ} (hc : 0 ≤ c) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgR : ContDiff ℝ 1 gRightInv) (hp : ContDiff ℝ 2 p) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hxd : ContDiff ℝ 2 xd) {x xHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {u v : ℝ → EuclideanSpace ℝ (Fin m)} {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r) {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ex := fun s ↦ trackingStateError (x s) (xd s)
    let z := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let dHat := fun s ↦ iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s)
    let eu := fun s ↦
      trackingInputError (u s) (trackingDesiredInput gRightInv f xd α₁ s (x s) (r s) (dHat s))
    let ex' := disturbedControlAffineRHS f g p w (x t) (u t) t - deriv xd t
    let rDot := iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)
    let G1 := trackingG1 gRightInv f g xd α₁ t (x t) (u t) (r t) rDot (dHat t)
    let G2 := trackingG2 gRightInv f ψ xd α₁ t (x t) (xHat t) (u t) (r t) (dHat t)
    HasDerivWithinAt (fun s ↦ trackingLyapunovV2 (ex s) (z s) (eu s))
      (⟪ex t, ex'⟫ +
        ⟪z t, iidobScaledErrorDeriv f g p w δ c η θ γ (x t) (xHat t) (u t) (ξ t) (r t) t⟫ +
        ⟪eu t, v t - G1 + matMulVec G2 (z t)⟫) (Set.Ici 0) t := by
  intro ψ ex z dHat eu ex' rDot G1 G2
  have hV1 := hasDerivWithinAt_trackingLyapunovV1 hc hf hg hp hw (hxd.of_le (by norm_num)) htraj ht
  have hhu := (isIIDOBTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mp htraj).1
    |>.hasDerivWithinAt_u ht
  have hhud := hasDerivWithinAt_trackingDesiredInput (α₁ := α₁) hc hf hg hgR hp hxd htraj ht
  have heu : HasDerivWithinAt eu (v t - G1 + matMulVec G2 (z t)) (Set.Ici 0) t :=
    ((hhu.sub hhud).congr (fun s _ ↦ trackingInputError_def (u s) _)
      (trackingInputError_def (u t) _)).congr_deriv (by dsimp only [G1, G2, rDot, dHat, z, ψ]; abel)
  have heq : (fun s ↦ trackingLyapunovV2 (ex s) (z s) (eu s)) =
      fun s ↦ trackingLyapunovV1 (ex s) (z s) + (1 / 2 : ℝ) * ‖eu s‖ ^ 2 :=
    funext fun _ ↦ trackingLyapunovV2_def _ _ _
  rw [heq]; exact hV1.add (hasDerivWithinAt_half_norm_sq heu)

/-- Pointwise closed-loop dissipation inequality for the augmented tracking Lyapunov function $V_2$:
$\dot{V}_2(t) \le -\alpha_1 \|e_x(t)\|^2 - (\kappa - 1) \|z(t)\|^2 - \alpha_2 \|e_u(t)\|^2 + \omega
\le -\vartheta V_2(t) + \omega$. -/
theorem trackingLyapunovV2_deriv_le {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    (hinv : ∀ x, g x * gRightInv x = 1) {x xHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {u v : ℝ → EuclideanSpace ℝ (Fin m)} {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htrk : IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ext := trackingStateError (x t) (xd t)
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let dHat := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
    let eut := trackingInputError (u t) (trackingDesiredInput gRightInv f xd α₁ t (x t) (r t) dHat)
    let ex' := disturbedControlAffineRHS f g p w (x t) (u t) t - deriv xd t
    let rDot := iidobRRHS δ θ c (x t) (xHat t) (u t) (r t)
    let G1 := trackingG1 gRightInv f g xd α₁ t (x t) (u t) (r t) rDot dHat
    let G2 := trackingG2 gRightInv f ψ xd α₁ t (x t) (xHat t) (u t) (r t) dHat
    let V2' := ⟪ext, ex'⟫ +
      ⟪zt, iidobScaledErrorDeriv f g p w δ c η θ γ (x t) (xHat t) (u t) (ξ t) (r t) t⟫ +
      ⟪eut, v t - G1 + matMulVec G2 zt⟫
    V2' ≤ -α₁ * ‖ext‖ ^ 2 - (iidobKappa γ c θ n - 1) * ‖zt‖ ^ 2 - α₂ * ‖eut‖ ^ 2 +
        iidobOmega η ω₀ ω₁ l ∧
      V2' ≤ -trackingRate α₁ (iidobKappa γ c θ n) α₂ * trackingLyapunovV2 ext zt eut +
        iidobOmega η ω₀ ω₁ l := by
  intro ψ ext zt dHat eut ex' rDot G1 G2 V2'
  rcases isIIDOBTrackingTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |>.mp htrk with
    ⟨htraj, hv_eq⟩
  have hV1 := trackingLyapunovV1_deriv_le (gRightInv := gRightInv) xd α₁ hparams hf hg hp hw hδ
    hinv htraj ht; dsimp only at hV1
  have hv_t : v t - G1 = -(α₂ • eut) - matMulVec (g (x t))ᵀ ext - (‖G2‖ ^ 2 / 2) • eut := by
    rw [hv_eq t ht, trackingAuxControl_def]; dsimp only [G1, G2, eut, ext, rDot, dHat, ψ]; abel
  have hcs : ⟪eut, matMulVec G2 zt⟫ ≤ (‖G2‖ * ‖eut‖) * ‖zt‖ := by
    calc ⟪eut, matMulVec G2 zt⟫ ≤ ‖eut‖ * ‖matMulVec G2 zt‖ := real_inner_le_norm _ _
      _ ≤ ‖eut‖ * (‖G2‖ * ‖zt‖) :=
          mul_le_mul_of_nonneg_left (norm_matMulVec_le G2 zt) (norm_nonneg _)
      _ = (‖G2‖ * ‖eut‖) * ‖zt‖ := by ring
  have hadj : ⟪ext, matMulVec (g (x t)) eut⟫ = ⟪eut, matMulVec (g (x t))ᵀ ext⟫ := by
    rw [inner_matMulVec_eq, real_inner_comm]
  have heu_inner : ⟪eut, v t - G1 + matMulVec G2 zt⟫ = -α₂ * ‖eut‖ ^ 2 -
      ⟪eut, matMulVec (g (x t))ᵀ ext⟫ - (‖G2‖ ^ 2 / 2) * ‖eut‖ ^ 2 + ⟪eut, matMulVec G2 zt⟫ := by
    rw [hv_t, sub_eq_add_neg, sub_eq_add_neg, inner_add_right, inner_add_right, inner_add_right,
      inner_neg_right, inner_neg_right, inner_neg_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  have hfirst : V2' ≤ -α₁ * ‖ext‖ ^ 2 - (iidobKappa γ c θ n - 1) * ‖zt‖ ^ 2 -
      α₂ * ‖eut‖ ^ 2 + iidobOmega η ω₀ ω₁ l := by
    dsimp only [V2', ext, ex', zt, eut, dHat, ψ] at hV1 heu_inner hadj hcs ⊢
    linarith [sq_nonneg (‖G2‖ * ‖eut‖ - ‖zt‖)]
  refine ⟨hfirst, hfirst.trans ?_⟩
  let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂
  have hle1 : ϑ ≤ 2 * α₁ :=
    (min_le_left (min (2 * α₁) (2 * iidobKappa γ c θ n - 2)) (2 * α₂)).trans (min_le_left _ _)
  have hle2 : ϑ ≤ 2 * iidobKappa γ c θ n - 2 :=
    (min_le_left (min (2 * α₁) (2 * iidobKappa γ c θ n - 2)) (2 * α₂)).trans (min_le_right _ _)
  have hle3 : ϑ ≤ 2 * α₂ := min_le_right (min (2 * α₁) (2 * iidobKappa γ c θ n - 2)) (2 * α₂)
  rw [trackingLyapunovV2_def, trackingLyapunovV1_def]
  nlinarith [sq_nonneg ‖ext‖, sq_nonneg ‖zt‖, sq_nonneg ‖eut‖]

private lemma trackingLyapunovV2_le_exp {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hκ1 : 1 < iidobKappa γ c θ n) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hgR : IsSmoothRightInverse g gRightInv) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hxd : ContDiff ℝ 2 xd) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htrk : IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ex := fun s ↦ trackingStateError (x s) (xd s)
    let z := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let dHat := fun s ↦ iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s)
    let eu := fun s ↦
      trackingInputError (u s) (trackingDesiredInput gRightInv f xd α₁ s (x s) (r s) (dHat s))
    let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂
    trackingLyapunovV2 (ex t) (z t) (eu t) ≤
      trackingLyapunovV2 (ex 0) (z 0) (eu 0) * Real.exp (-ϑ * t) + iidobOmega η ω₀ ω₁ l / ϑ := by
  intro ψ ex z dHat eu ϑ
  rcases validIIDOBParams_iff _ _ _ _ _ _ _ |>.mp hparams with ⟨hc, hη, _, _, _, _⟩
  rcases isSmoothRightInverse_iff _ _ |>.mp hgR with ⟨hgR_cd, hgR_inv⟩
  have htraj := (isIIDOBTrackingTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    |>.mp htrk).1
  exact (le_affine_exp_const_of_hasDerivWithinAt_Ici
    (V := fun s ↦ trackingLyapunovV2 (ex s) (z s) (eu s)) (μ := ϑ) (c := iidobOmega η ω₀ ω₁ l)
    (trackingRate_pos hα₁ hκ1 hα₂) (iidobOmega_nonneg hη.le ω₀ ω₁ l)
    (fun _ hs ↦ hasDerivWithinAt_trackingLyapunovV2 hc.le hf hg hgR_cd hp hw hxd htraj hs)
    (fun _ hs ↦ (trackingLyapunovV2_deriv_le hparams hf hg hp hw hδ hgR_inv htrk hs).2) ht).2

/-- Explicit tracking-error envelope $\|x(t) - x_d(t)\| \le \varrho_{e_x}(\vartheta, \omega,
V_2(0), t)$ for all $t \ge 0$ along any closed-loop `IsIIDOBTrackingTrajectory`. -/
theorem norm_trackingStateError_le {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hκ1 : 1 < iidobKappa γ c θ n) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hgR : IsSmoothRightInverse g gRightInv) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hxd : ContDiff ℝ 2 xd) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htrk : IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ; let ex0 := trackingStateError (x 0) (xd 0)
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let dHat0 := iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0)
    let eu0 := trackingInputError (u 0) (trackingDesiredInput gRightInv f xd α₁ 0 (x 0) (r 0) dHat0)
    let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂
    ‖trackingStateError (x t) (xd t)‖ ≤
      trackingVarpiEx ϑ (iidobOmega η ω₀ ω₁ l) (trackingLyapunovV2 ex0 z0 eu0) t := by
  intro ψ ex0 z0 dHat0 eu0 ϑ
  have hV2 := trackingLyapunovV2_le_exp hparams hκ1 hα₁ hα₂ hf hg hp hgR hw hxd hδ htrk ht
  dsimp only at hV2; rw [trackingVarpiEx_def]; refine Real.le_sqrt_of_sq_le ?_
  have hex_le : (1 / 2 : ℝ) * ‖trackingStateError (x t) (xd t)‖ ^ 2 ≤
      trackingLyapunovV2 (trackingStateError (x t) (xd t))
        (scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
          (totalDisturbance p w (x t) t) (r t))
        (trackingInputError (u t) (trackingDesiredInput gRightInv f xd α₁ t (x t) (r t)
          (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)))) := by
    rw [trackingLyapunovV2_def, trackingLyapunovV1_def]
    linarith [sq_nonneg ‖scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)‖, sq_nonneg ‖trackingInputError (u t)
        (trackingDesiredInput gRightInv f xd α₁ t (x t) (r t)
          (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)))‖]
  dsimp only [ψ, ex0, z0, dHat0, eu0, ϑ] at hex_le ⊢
  linarith [show 2 * (iidobOmega η ω₀ ω₁ l / trackingRate α₁ (iidobKappa γ c θ n) α₂) =
    2 * iidobOmega η ω₀ ω₁ l / trackingRate α₁ (iidobKappa γ c θ n) α₂ by ring]

/-- Uniform boundedness of both the closed-loop plant state $x(t)$ and the control input $u(t)$ on
$[0, \infty)$ under `IsBoundedReference xd`. -/
theorem closedLoop_state_and_input_bounded {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hκ1 : 1 < iidobKappa γ c θ n) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hgR : IsSmoothRightInverse g gRightInv) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hxd : IsBoundedReference xd) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (htrk : IsIIDOBTrackingTrajectory f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂ x xHat u v ξ r) :
    (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧ (∃ Bu : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ Bu) := by
  rcases isBoundedReference_iff xd |>.mp hxd with ⟨hxd_cd, ⟨B₀, hB₀⟩, ⟨B₁, hB₁⟩⟩
  rcases validIIDOBParams_iff _ _ _ _ _ _ _ |>.mp hparams with ⟨hc, _, _, _, _, _⟩
  rcases isSmoothRightInverse_iff _ _ |>.mp hgR with ⟨hgR_cd, _⟩
  have htraj := (isIIDOBTrackingTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    |>.mp htrk).1
  let ψ := iidobPsi f g p η γ; let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂
  let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
    (totalDisturbance p w (x 0) 0) (r 0)
  let V20 := trackingLyapunovV2 (trackingStateError (x 0) (xd 0)) z0
    (trackingInputError (u 0) (trackingDesiredInput gRightInv f xd α₁ 0 (x 0) (r 0)
      (iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0))))
  have hϑ : 0 < ϑ := trackingRate_pos hα₁ hκ1 hα₂
  have hV20_nn : 0 ≤ V20 := by
    dsimp only [V20]; rw [trackingLyapunovV2_def, trackingLyapunovV1_def]; positivity
  let Bex := Real.sqrt (2 * V20 + 2 * iidobOmega η ω₀ ω₁ l / ϑ)
  have hex_le : ∀ t ≥ 0, ‖trackingStateError (x t) (xd t)‖ ≤ Bex := fun t ht ↦ by
    have hb := norm_trackingStateError_le hparams hκ1 hα₁ hα₂ hf hg hp hgR hw hxd_cd hδ htrk ht
    dsimp only at hb; rw [trackingVarpiEx_def] at hb
    have hexp1 : Real.exp (-ϑ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact hb.trans (Real.sqrt_le_sqrt (by dsimp only [V20, z0, ψ, ϑ] at hexp1 hV20_nn ⊢; nlinarith))
  let Bx := Bex + max B₀ 0
  have hx_le : ∀ t ≥ 0, ‖x t‖ ≤ Bx := fun t ht ↦ by
    have hsplit : x t = trackingStateError (x t) (xd t) + xd t := by
      rw [trackingStateError_def]; abel
    exact ((congrArg norm hsplit).trans_le (norm_add_le _ _)).trans
      (add_le_add (hex_le t ht) ((hB₀ t ht).trans (le_max_left _ _)))
  refine ⟨⟨Bx, hx_le⟩, ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 Bx
  have hK : IsCompact K := isCompact_closedBall 0 Bx
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨y_g, _, hy_g⟩ := hK.exists_isMaxOn hK_ne hgR_cd.continuous.norm.continuousOn
  obtain ⟨y_f, _, hy_f⟩ := hK.exists_isMaxOn hK_ne hf.continuous.norm.continuousOn
  obtain ⟨y_p, _, hy_p⟩ := hK.exists_isMaxOn hK_ne
    (hp.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).continuous.norm.continuousOn
  have hmemK : ∀ t ≥ 0, x t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx_le t ht
  let κ := iidobKappa γ c θ n; let χ := iidobChi κ k₁ k₂ θ
  let W0 := iidobLyapunovW z0 (stateEstError (x 0) (xHat 0)) (r 0)
  have hW0_nn : 0 ≤ W0 := by dsimp only [W0]; rw [iidobLyapunovW_def]; positivity
  let Br := Real.sqrt (2 * W0 + (2 * iidobOmega η ω₀ ω₁ l + θ) / χ)
  let Bz := Real.sqrt (‖z0‖ ^ 2 + iidobOmega η ω₀ ω₁ l / κ)
  have hvpR_le : ∀ t ≥ 0, iidobVarpiR χ (iidobOmega η ω₀ ω₁ l) θ W0 t ≤ Br := fun t ht ↦ by
    rw [iidobVarpiR_def]
    have hexp1 : Real.exp (-χ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hparams.chi_pos])
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hvpZ_le : ∀ t ≥ 0, iidobVarpiZ κ (iidobOmega η ω₀ ω₁ l) z0 t ≤ Bz := fun t ht ↦ by
    rw [iidobVarpiZ_def]
    have hexp1 : Real.exp (-2 * κ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hparams.kappa_pos])
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z0‖])
  have hr_le : ∀ t ≥ 0, r t ≤ Br := fun t ht ↦ by
    have hb := r_le_varpiR hparams hf hg hp hw hδ htraj ht; dsimp only at hb
    exact hb.trans (hvpR_le t ht)
  have hdHat_le : ∀ t ≥ 0, ‖iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)‖ ≤
      ‖p y_p‖ * ω₀ + Bz * Br := fun t ht ↦ by
    have hb := norm_iidobEstDisturbance_le hparams hf hg hp hw hδ htraj ht
    dsimp only at hb; rw [iidobVarpiD_def] at hb
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right
      (isMaxOn_iff.mp hy_p (x t) (hmemK t ht)) hw.omega0_pos.le)
      (mul_le_mul (hvpZ_le t ht) (hvpR_le t ht) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have heu_le : ∀ t ≥ 0, ‖trackingInputError (u t)
      (trackingDesiredInput gRightInv f xd α₁ t (x t) (r t)
        (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)))‖ ≤ Bex := fun t ht ↦ by
    have hV2 := trackingLyapunovV2_le_exp hparams hκ1 hα₁ hα₂ hf hg hp hgR hw hxd_cd hδ htrk ht
    dsimp only at hV2; rw [trackingLyapunovV2_def] at hV2; refine Real.le_sqrt_of_sq_le ?_
    have hexp1 : Real.exp (-ϑ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnn1 : 0 ≤ trackingLyapunovV1 (trackingStateError (x t) (xd t))
        (scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
          (totalDisturbance p w (x t) t) (r t)) := by rw [trackingLyapunovV1_def]; positivity
    dsimp only [Bex, V20, z0, ψ, ϑ] at hexp1 hV20_nn hnn1 ⊢
    linarith [show 2 * (iidobOmega η ω₀ ω₁ l / trackingRate α₁ (iidobKappa γ c θ n) α₂) =
      2 * iidobOmega η ω₀ ω₁ l / trackingRate α₁ (iidobKappa γ c θ n) α₂ by ring,
      mul_le_mul_of_nonneg_left hexp1 hV20_nn]
  let Binner := ‖f y_f‖ + (α₁ + (1 / 2 : ℝ) * Br ^ 2) * Bex + (‖p y_p‖ * ω₀ + Bz * Br) + max B₁ 0
  refine ⟨‖gRightInv y_g‖ * Binner + Bex, fun t ht ↦ ?_⟩
  let dHat_t := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
  let ud_t := trackingDesiredInput gRightInv f xd α₁ t (x t) (r t) dHat_t
  have hu_eq : u t = ud_t + trackingInputError (u t) ud_t := by rw [trackingInputError_def]; abel
  have hr_pos : 0 < r t := lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hc.le htraj ht)
  have hr2 : r t ^ 2 ≤ Br ^ 2 := by nlinarith [hr_pos, hr_le t ht]
  have hsmul_le : ‖(α₁ + (1 / 2 : ℝ) * r t ^ 2) • (x t - xd t)‖ ≤
      (α₁ + (1 / 2 : ℝ) * Br ^ 2) * Bex := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul (by linarith) (hex_le t ht) (norm_nonneg _) (by positivity)
  have hvec_le : ‖f (x t) + (α₁ + (1 / 2 : ℝ) * r t ^ 2) • (x t - xd t) + dHat_t -
      deriv xd t‖ ≤ Binner :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add (isMaxOn_iff.mp hy_f (x t) (hmemK t ht)) hsmul_le)) (hdHat_le t ht)))
      ((hB₁ t ht).trans (le_max_left _ _)))
  have hud_le : ‖ud_t‖ ≤ ‖gRightInv y_g‖ * Binner := by
    dsimp only [ud_t]; rw [trackingDesiredInput_def, norm_neg]
    exact (norm_matMulVec_le _ _).trans
      (mul_le_mul (isMaxOn_iff.mp hy_g (x t) (hmemK t ht)) hvec_le (norm_nonneg _) (norm_nonneg _))
  exact ((congrArg norm hu_eq).trans_le (norm_add_le _ _)).trans (add_le_add hud_le (heu_le t ht))

/-- Global uniform ultimate boundedness of the tracking error $e_x(t) = x(t) - x_d(t)$ under the
IIDOB-based tracking control law for any $C^1$ right inverse `IsSmoothRightInverse g gRightInv` and
Hadamard decomposition `IsHadamardDecomposition`, with asymptotic ultimate bound
$\sqrt{\frac{2 \omega}{\vartheta}}$ and bounded closed-loop trajectories $(x, u)$. -/
theorem iidob_trackingError_globallyUUB {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hκ1 : 1 < iidobKappa γ c θ n) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hgR : IsSmoothRightInverse g gRightInv) (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hxd : IsBoundedReference xd) (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ) :
    let ψ := iidobPsi f g p η γ; let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let exOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := trackingStateError (q.1.1 t) (xd t)
    let zOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := scaledEstError (q.1.2.2.2.2.1 t)
          (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
          (totalDisturbance p w (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let euOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := trackingInputError (q.1.2.2.1 t)
          (trackingDesiredInput gRightInv f xd α₁ t (q.1.1 t) (q.1.2.2.2.2.2 t)
            (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t)))
    let initNorm (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂) :
        ℝ := Real.sqrt (‖exOf q 0‖ ^ 2 + ‖zOf q 0‖ ^ 2 + ‖euOf q 0‖ ^ 2)
    IsGloballyUUB initNorm exOf ∧
      (∀ q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂,
        IsUltimatelyBounded (exOf q) (Real.sqrt (2 * obsOmega / ϑ))) ∧
      (∀ q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂,
        (∃ Bx : ℝ, ∀ t ≥ 0, ‖q.1.1 t‖ ≤ Bx) ∧ (∃ Bu : ℝ, ∀ t ≥ 0, ‖q.1.2.2.1 t‖ ≤ Bu)) := by
  intro ψ ϑ obsOmega exOf zOf euOf initNorm
  have hϑ : 0 < ϑ := trackingRate_pos hα₁ hκ1 hα₂
  have hη : 0 < η := (validIIDOBParams_iff _ _ _ _ _ _ _ |>.mp hparams).2.1
  have hω : 0 ≤ obsOmega := iidobOmega_nonneg hη.le ω₀ ω₁ l
  have hxd_cd : ContDiff ℝ 2 xd := (isBoundedReference_iff xd |>.mp hxd).1
  have huub := isGloballyUUB_of_sqrt_exp_bound (initNorm := initNorm) (err := exOf)
    (μ := ϑ) (B := 2 * obsOmega / ϑ) hϑ (div_nonneg (by positivity) hϑ.le)
    (fun _ ↦ Real.sqrt_nonneg _) fun q t ht ↦ by
      have hb := norm_trackingStateError_le hparams hκ1 hα₁ hα₂ hf hg hp hgR hw hxd_cd hδ q.2 ht
      dsimp only at hb; rw [trackingVarpiEx_def] at hb
      have hsq : initNorm q ^ 2 = 2 * trackingLyapunovV2 (exOf q 0) (zOf q 0) (euOf q 0) := by
        dsimp only [initNorm]
        rw [Real.sq_sqrt (by positivity), trackingLyapunovV2_def, trackingLyapunovV1_def]; ring
      rw [hsq]; exact hb
  exact ⟨huub.1, huub.2, fun q ↦
    closedLoop_state_and_input_bounded hparams hκ1 hα₁ hα₂ hf hg hp hgR hw hxd hδ q.2⟩

end WithRightInverse

end LyapunovDerivativesAndBounds

/-- Canonical global uniform ultimate boundedness theorem for the IIDOB-based tracking controller
requiring only pointwise right invertibility `∀ x, ∃ R, g x * R = 1` (instantiating
`Matrix.pinv` and `canonicalHadamardDelta`). -/
theorem iidob_tracking_canonical_globallyUUB {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)} {xd : ℝ → EuclideanSpace ℝ (Fin n)}
    {c η k₁ k₂ θ γ ω₀ ω₁ α₁ α₂ : ℝ} (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hκ1 : 1 < iidobKappa γ c θ n) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hinv : ∀ x, ∃ R : Matrix (Fin m) (Fin n) ℝ, g x * R = 1)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁) (hxd : IsBoundedReference xd) :
    let ψ := iidobPsi f g p η γ; let δ := canonicalHadamardDelta ψ
    let gRightInv := fun x ↦ (g x).pinv
    let ϑ := trackingRate α₁ (iidobKappa γ c θ n) α₂; let obsOmega := iidobOmega η ω₀ ω₁ l
    let exOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := trackingStateError (q.1.1 t) (xd t)
    let zOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := scaledEstError (q.1.2.2.2.2.1 t)
          (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
          (totalDisturbance p w (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let euOf (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂)
        (t : ℝ) := trackingInputError (q.1.2.2.1 t)
          (trackingDesiredInput gRightInv f xd α₁ t (q.1.1 t) (q.1.2.2.2.2.2 t)
            (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t)))
    let initNorm (q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂) :
        ℝ := Real.sqrt (‖exOf q 0‖ ^ 2 + ‖zOf q 0‖ ^ 2 + ‖euOf q 0‖ ^ 2)
    IsGloballyUUB initNorm exOf ∧
      (∀ q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂,
        IsUltimatelyBounded (exOf q) (Real.sqrt (2 * obsOmega / ϑ))) ∧
      (∀ q : IIDOBTrackingTrajectorySubtype f g gRightInv p w δ xd c η k₁ k₂ θ γ α₁ α₂,
        (∃ Bx : ℝ, ∀ t ≥ 0, ‖q.1.1 t‖ ≤ Bx) ∧ (∃ Bu : ℝ, ∀ t ≥ 0, ‖q.1.2.2.1 t‖ ≤ Bu)) :=
  iidob_trackingError_globallyUUB hparams hκ1 hα₁ hα₂ hf hg hp
    (isSmoothRightInverse_pinv hg hinv) hw hxd
    (isHadamardDecomposition_canonicalHadamardDelta (contDiff_iidobPsi hf hg hp η γ))

/-- Joint intended-domain non-vacuity witness on an over-actuated 2-state, 3-input nonlinear
control-affine system $(n, m, l) = (2, 3, 1)$ with state-dependent rectangular input matrix
$g(x) \in \mathbb{R}^{2 \times 3}$, state-dependent disturbance matrix $p(x)$, time-varying
disturbance $w(t) = e^{-t} e_0$, and smooth reference trajectory
$x_d(t) = (e^{-t}, 1 - e^{-t})$. -/
theorem exists_nondegenerate_iidob_tracking_system :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ)
      (p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (w : ℝ → EuclideanSpace ℝ (Fin 1)) (xd : ℝ → EuclideanSpace ℝ (Fin 2)),
      g 0 ≠ g (EuclideanSpace.single 0 1) ∧ ValidIIDOBParams 1 1 1 1 1 4 2 ∧
      1 < iidobKappa 4 1 1 2 ∧ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ ContDiff ℝ 2 p ∧
      (∀ x, ∃ R : Matrix (Fin 3) (Fin 2) ℝ, g x * R = 1) ∧
      IsSmoothRightInverse g (fun x ↦ (g x).pinv) ∧
      SatisfiesDisturbanceBound w 1 1 ∧ IsBoundedReference xd := by
  let proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    (-(proj 0 x + (proj 1 x) ^ 2)) • EuclideanSpace.single 0 1 +
      (-(proj 1 x)) • EuclideanSpace.single 1 1
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 3) ℝ := fun x ↦
    Matrix.of fun i j ↦ if j.1 = i.1 then 1 else if j.1 = 2 then proj i x else 0
  let p : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun x ↦
    Matrix.of fun i _ ↦ 1 + (proj i x) ^ 2
  let w : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1
  let xd : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    Real.exp (-t) • EuclideanSpace.single 0 1 + (1 - Real.exp (-t)) • EuclideanSpace.single 1 1
  have hns1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  have hns2 : ∀ k : Fin 2, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by fin_cases k <;> simp
  have hf : ContDiff ℝ 1 f :=
    (((proj 0).contDiff.add ((proj 1).contDiff.pow 2)).neg.smul contDiff_const).add
      ((proj 1).contDiff.neg.smul contDiff_const)
  have hg : ContDiff ℝ 1 g := trk_contDiff_matrix_iff.mpr fun i j ↦ by
    dsimp only [g, Matrix.of_apply]; split_ifs
    · exact contDiff_const
    · exact (proj i).contDiff
    · exact contDiff_const
  have hp : ContDiff ℝ 2 p := trk_contDiff_matrix_iff.mpr fun i _ ↦
    contDiff_const.add ((proj i).contDiff.pow 2)
  have hg_ne : g 0 ≠ g (EuclideanSpace.single 0 1) := fun h ↦ by
    have h02 := congrArg (fun M ↦ M 0 2) h; simp [g, proj] at h02
  have hinv : ∀ x, ∃ R : Matrix (Fin 3) (Fin 2) ℝ, g x * R = 1 := fun _ ↦
    ⟨Matrix.of fun j k ↦ if j.1 = k.1 then 1 else 0, by
      ext i k; fin_cases i <;> fin_cases k <;> simp [g, Matrix.mul_apply, Fin.sum_univ_three]⟩
  have hκ : iidobKappa 4 1 1 2 = 2 := by rw [iidobKappa_def]; norm_num
  have hvalid : ValidIIDOBParams 1 1 1 1 1 4 2 := by rw [validIIDOBParams_iff, hκ]; norm_num
  have hed : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦
    ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  have hexp_le : ∀ t ≥ (0 : ℝ), Real.exp (-t) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by linarith)
  have hw_d : ∀ t : ℝ, HasDerivAt w ((-Real.exp (-t)) • EuclideanSpace.single 0 1) t := fun t ↦
    (hed t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hw_b : SatisfiesDisturbanceBound w 1 1 :=
    SatisfiesDisturbanceBound.of_differentiable zero_lt_one zero_lt_one
      (fun t ↦ (hw_d t).differentiableAt)
      (fun t ht ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hns1, mul_one]
        exact hexp_le t ht)
      (fun t ht ↦ by
        rw [(hw_d t).deriv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _),
          hns1, mul_one]
        exact hexp_le t ht)
  have hexp_cd : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  have hxd_cd : ContDiff ℝ 2 xd :=
    (hexp_cd.smul contDiff_const).add ((contDiff_const.sub hexp_cd).smul contDiff_const)
  have hxd_d : ∀ t : ℝ, HasDerivAt xd
      ((-Real.exp (-t)) • EuclideanSpace.single 0 1 + Real.exp (-t) • EuclideanSpace.single 1 1)
      t := fun t ↦
    ((hed t).smul_const _).add
      (((hasDerivAt_const t (1 : ℝ)).sub (hed t)).congr_deriv (by ring) |>.smul_const _)
  have hxd_b : IsBoundedReference xd := ⟨hxd_cd,
    ⟨1, fun t ht ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sub_nonneg.mpr (hexp_le t ht)), hns2 0, hns2 1]
      linarith)⟩,
    ⟨2, fun t ht ↦ by
      rw [(hxd_d t).deriv]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (Real.exp_pos _), hns2 0, hns2 1]
      linarith [hexp_le t ht]⟩⟩
  exact ⟨f, g, p, w, xd, hg_ne, hvalid, by linarith, hf, hg, hp, hinv,
    isSmoothRightInverse_pinv hg hinv, hw_b, hxd_b⟩

end TrackingStability

/-! ### 4. Dynamic Surface Low-Pass Filter -/

section DynamicSurfaceFilter

/-- First-order dynamic surface low-pass filter predicate
$\varepsilon \dot{u}_d^f(t) = -u_d^f(t) + u_d(t)$ (equivalently
$\dot{u}_d^f(t) = \varepsilon^{-1}(-u_d^f(t) + u_d(t))$) on `Set.Ici 0` with time constant
$\varepsilon > 0$. -/
def IsDynamicSurfaceFilter {m : ℕ} (ε : ℝ) (ud udf : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < ε ∧ ∀ t ∈ Set.Ici 0, HasDerivWithinAt udf (ε⁻¹ • (-udf t + ud t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsDynamicSurfaceFilter`. -/
theorem isDynamicSurfaceFilter_def {m : ℕ} (ε : ℝ) (ud udf : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsDynamicSurfaceFilter ε ud udf =
      (0 < ε ∧ ∀ t ∈ Set.Ici 0, HasDerivWithinAt udf (ε⁻¹ • (-udf t + ud t)) (Set.Ici 0) t) := rfl

@[simp, grind =]
theorem isDynamicSurfaceFilter_iff {m : ℕ} (ε : ℝ) (ud udf : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsDynamicSurfaceFilter ε ud udf ↔
      0 < ε ∧ ∀ t ∈ Set.Ici 0, HasDerivWithinAt udf (ε⁻¹ • (-udf t + ud t)) (Set.Ici 0) t :=
  Iff.rfl

/-- Characterization of `IsDynamicSurfaceFilter` in scaled form
$\varepsilon \dot{u}_d^f(t) = -u_d^f(t) + u_d(t)$ on `Set.Ici 0`. -/
theorem isDynamicSurfaceFilter_iff_smul {m : ℕ} (ε : ℝ) (ud udf : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsDynamicSurfaceFilter ε ud udf ↔ 0 < ε ∧ ∀ t ∈ Set.Ici 0, ∃ d : EuclideanSpace ℝ (Fin m),
      HasDerivWithinAt udf d (Set.Ici 0) t ∧ ε • d = -udf t + ud t := by
  rw [isDynamicSurfaceFilter_iff]
  refine and_congr_right fun hε ↦ forall₂_congr fun t _ ↦ ⟨fun hd ↦ ?_, ?_⟩
  · exact ⟨ε⁻¹ • (-udf t + ud t), hd, by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]⟩
  · rintro ⟨d, hd, hmul⟩
    exact (show d = ε⁻¹ • (-udf t + ud t) by
      rw [← hmul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]) ▸ hd

/-- Canonical variation-of-constants low-pass filtered command signal
$u_d^f(t) = e^{-t / \varepsilon}\left(u_{d,0} + \varepsilon^{-1} \int_0^t e^{\tau / \varepsilon}
u_d(\tau)\, d\tau\right)$. -/
def dynamicSurfaceFiltered {m : ℕ} (ε : ℝ) (ud0 : EuclideanSpace ℝ (Fin m))
    (ud : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  Real.exp (-t / ε) • (ud0 + ε⁻¹ • ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ)

/-- Definitional unfolding of `dynamicSurfaceFiltered`. -/
theorem dynamicSurfaceFiltered_def {m : ℕ} (ε : ℝ) (ud0 : EuclideanSpace ℝ (Fin m))
    (ud : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    dynamicSurfaceFiltered ε ud0 ud t =
      Real.exp (-t / ε) • (ud0 + ε⁻¹ • ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ) := rfl

@[simp, grind =]
theorem dynamicSurfaceFiltered_zero {m : ℕ} (ε : ℝ) (ud0 : EuclideanSpace ℝ (Fin m))
    (ud : ℝ → EuclideanSpace ℝ (Fin m)) : dynamicSurfaceFiltered ε ud0 ud 0 = ud0 := by
  simp [dynamicSurfaceFiltered_def]

/-- For every $\varepsilon > 0$, initial state $u_{d,0}$, and command signal $u_d$ continuous on
`Set.Ici 0`, `dynamicSurfaceFiltered ε ud0 ud` satisfies `IsDynamicSurfaceFilter ε ud`. -/
theorem isDynamicSurfaceFilter_dynamicSurfaceFiltered {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ud0 : EuclideanSpace ℝ (Fin m)) {ud : ℝ → EuclideanSpace ℝ (Fin m)}
    (hud : ContinuousOn ud (Set.Ici 0)) :
    IsDynamicSurfaceFilter ε ud (dynamicSurfaceFiltered ε ud0 ud) := by
  refine ⟨hε, fun t ht ↦ ?_⟩
  let gExt : ℝ → EuclideanSpace ℝ (Fin m) := fun τ ↦ Real.exp (τ / ε) • ud (max τ 0)
  have hgExt_cont : Continuous gExt :=
    (Real.continuous_exp.comp (continuous_id.div_const ε)).smul
      (hud.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0)
  have hint_ext : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, gExt τ) (gExt t) (Set.Ici 0) t :=
    (hgExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hint_eq : ∀ s ∈ Set.Ici 0,
      (∫ τ in (0 : ℝ)..s, gExt τ) = ∫ τ in (0 : ℝ)..s, Real.exp (τ / ε) • ud τ := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs] at hτ; simp [gExt, max_eq_left hτ.1]
  have hint : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (τ / ε) • ud τ)
      (Real.exp (t / ε) • ud t) (Set.Ici 0) t := by
    simpa only [gExt, max_eq_left ht] using
      hint_ext.congr (fun s hs ↦ (hint_eq s hs).symm) (hint_eq t ht).symm
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / ε) (-ε⁻¹) t :=
    ((hasDerivAt_neg t).div_const ε).congr_deriv (by rw [neg_div, one_div])
  have hexp_d : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s / ε))
      (Real.exp (-t / ε) * (-ε⁻¹)) (Set.Ici 0) t :=
    hlin.exp.hasDerivWithinAt
  have hinner_d : HasDerivWithinAt
      (fun s ↦ ud0 + ε⁻¹ • ∫ τ in (0 : ℝ)..s, Real.exp (τ / ε) • ud τ)
      (ε⁻¹ • (Real.exp (t / ε) • ud t)) (Set.Ici 0) t := by
    simpa using (hint.const_smul ε⁻¹).const_add ud0
  refine (hexp_d.smul hinner_d).congr_deriv ?_
  have hexp_cancel : Real.exp (-t / ε) * Real.exp (t / ε) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  ext j
  simp only [dynamicSurfaceFiltered_def, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]
  calc Real.exp (-t / ε) * (ε⁻¹ * (Real.exp (t / ε) * (ud t).ofLp j)) +
          Real.exp (-t / ε) * -ε⁻¹ *
            (ud0.ofLp j + ε⁻¹ * (∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ).ofLp j)
      = ε⁻¹ * ((Real.exp (-t / ε) * Real.exp (t / ε)) * (ud t).ofLp j) -
          ε⁻¹ * (Real.exp (-t / ε) *
            (ud0.ofLp j + ε⁻¹ * (∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ).ofLp j)) := by ring
    _ = ε⁻¹ * (-(Real.exp (-t / ε) *
          (ud0.ofLp j + ε⁻¹ * (∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ).ofLp j)) +
          (ud t).ofLp j) := by rw [hexp_cancel]; ring

/-- Convex-combination norm bound for `dynamicSurfaceFiltered`: if $\|u_d(\tau)\| \le M$ on
$[0, t]$ with $t \ge 0$ and $\varepsilon > 0$, then
$\|u_d^f(t)\| \le e^{-t / \varepsilon} \|u_{d,0}\| + (1 - e^{-t / \varepsilon}) M$. -/
theorem norm_dynamicSurfaceFiltered_le {m : ℕ} {ε M t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (ud0 : EuclideanSpace ℝ (Fin m)) {ud : ℝ → EuclideanSpace ℝ (Fin m)}
    (hud : ∀ τ ∈ Set.Icc 0 t, ‖ud τ‖ ≤ M) :
    ‖dynamicSurfaceFiltered ε ud0 ud t‖ ≤
      Real.exp (-t / ε) * ‖ud0‖ + (1 - Real.exp (-t / ε)) * M := by
  rw [dynamicSurfaceFiltered_def, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (τ / ε) * M) :=
    (Real.continuous_exp.comp (continuous_id.div_const ε)).mul continuous_const
  have hint_norm : ‖∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ‖ ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) * M :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hud τ ⟨hτ.1.le, hτ.2⟩) (Real.exp_nonneg _))
      (hcont.intervalIntegrable 0 t)
  have hint_eval : (∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) * M) =
      ε * (Real.exp (t / ε) - 1) * M := by
    have hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ ε * Real.exp (s / ε) * M)
        (Real.exp (τ / ε) * M) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s / ε) ε⁻¹ τ := by
        have h := (hasDerivAt_id τ).div_const ε
        simpa only [id_eq, one_div] using h
      exact ((hlin.exp.const_mul ε).mul_const M).congr_deriv (by field_simp [hε.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
      (hcont.intervalIntegrable 0 t)]
    simp only [zero_div, Real.exp_zero]; ring
  have hinner_le : ‖ud0 + ε⁻¹ • ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ‖ ≤
      ‖ud0‖ + (Real.exp (t / ε) - 1) * M := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * ‖∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ‖
        ≤ ε⁻¹ * (ε * (Real.exp (t / ε) - 1) * M) :=
          mul_le_mul_of_nonneg_left (hint_norm.trans_eq hint_eval) (inv_nonneg.mpr hε.le)
      _ = (Real.exp (t / ε) - 1) * M := by field_simp [hε.ne']
  have hexp_prod : Real.exp (-t / ε) * Real.exp (t / ε) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-t / ε) * ‖ud0 + ε⁻¹ • ∫ τ in (0 : ℝ)..t, Real.exp (τ / ε) • ud τ‖
      ≤ Real.exp (-t / ε) * (‖ud0‖ + (Real.exp (t / ε) - 1) * M) :=
        mul_le_mul_of_nonneg_left hinner_le (Real.exp_nonneg _)
    _ = Real.exp (-t / ε) * ‖ud0‖ + (Real.exp (-t / ε) * Real.exp (t / ε) -
          Real.exp (-t / ε)) * M := by ring
    _ = Real.exp (-t / ε) * ‖ud0‖ + (1 - Real.exp (-t / ε)) * M := by rw [hexp_prod]

end DynamicSurfaceFilter

end Papers.arxiv_2309_06718
