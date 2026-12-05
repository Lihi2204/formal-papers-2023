module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-Order Mechanical Setup, Generalized Eigenproblems, and Smooth Invariance

Formalizes Sections II–III, IV.A, V.A, and Appendix C of Thomas Thurnher, George Haller, and Shobhit
Jain, *Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical Systems under
Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations

* `totalExcitation`, `firstOrderMatrixA`, `firstOrderMatrixB`, `firstOrderNonlinearity`,
  `firstOrderExcitation`, `isUnit_det_firstOrderMatrixB`, `secondOrder_ode_iff_firstOrder`.
* `quadraticPencil`, `rightModalLift`, `leftModalLift`, `rightEigenvalue_firstOrder_iff_quadratic`,
  `leftEigenvalue_firstOrder_iff_quadratic`, `biorthogonal_of_ne_eigenvalue`,
  `dotProduct_firstOrderMatrixB_modalLift`, `normalization_swapped_index_counterexample`.
* `invarianceResidual`, `lift_trajectory_of_invarianceResidual_eq_zero`,
  `periodic_lift_of_periodic_reduced`, `invarianceResidual_zero_eps_iff`,
  `hasDerivAt_invarianceResidual_zero`, `hasDerivAt_reducedDynamics_eps`,
  `hasDerivAt_reducedDynamics_omega`, `exists_periodDoubled_orbit_iff_monodromyOp_neg_one`.

## Source correspondence

* `\label{eq:forcing}`, `\label{sec:MathSD}`: `totalExcitation`, `totalExcitation_const_of_zero`,
  `totalExcitation_periodic_of_one`, `firstOrder_zero_equilibrium_of_pureParametric`.
* `\label{eq:DS}`, `\label{eq:DS_lin}`:
  `firstOrderMatrixA`, `firstOrderMatrixB`, `firstOrderNonlinearity`, `firstOrderExcitation`,
  `isUnit_det_firstOrderMatrixB`, `secondOrder_ode_iff_firstOrder`.
* `\label{eq:LeftEigenvalue}`, `\label{eq:Normalisation}`:
  `quadraticPencil`, `rightModalLift`, `leftModalLift`, `rightEigenvalue_firstOrder_iff_quadratic`,
  `leftEigenvalue_firstOrder_iff_quadratic`, `dotProduct_firstOrderMatrixB_modalLift`.
* `\label{eq:InvEq}`, `\label{App:COCO}`: `invarianceResidual`,
  `lift_trajectory_of_invarianceResidual_eq_zero`, `periodic_lift_of_periodic_reduced`,
  `invarianceResidual_zero_eps_iff`, `hasDerivAt_invarianceResidual_zero`,
  `hasDerivAt_reducedDynamics_eps`, `hasDerivAt_reducedDynamics_omega`,
  `exists_periodDoubled_orbit_iff_monodromyOp_neg_one`.

## Formalization Notes

* Following `\label{eq:Normalisation}` (lines 215–218 of `arXiv:2307.10240v1`), the inline modal
  expansion writes $\lambda_j \bm{\theta}_j^* \bm{M} \bm{\phi}_i$ rather than
  $\lambda_j \bm{\theta}_i^* \bm{M} \bm{\phi}_j$; see `dotProduct_firstOrderMatrixB_modalLift` and
  `normalization_swapped_index_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open scoped BigOperators Matrix.Norms.Operator Topology
open Matrix

/-! ### 1. Excitation Decomposition and Pure-Parametric Zero Equilibrium -/

/-- Combined mechanical excitation summing external forcing and parametric excitation. -/
def totalExcitation {K n : ℕ} {R : Type*} [Add R] (fExt : (Fin K → ℝ) → Fin n → R)
    (fParam : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (phi : Fin K → ℝ) (y dy : Fin n → R) : Fin n → R := fExt phi + fParam phi y dy

theorem totalExcitation_def {K n : ℕ} {R : Type*} [Add R] (fExt : (Fin K → ℝ) → Fin n → R)
    (fParam : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (phi : Fin K → ℝ) (y dy : Fin n → R) :
    totalExcitation fExt fParam phi y dy = fExt phi + fParam phi y dy := rfl
@[simp, grind =] theorem totalExcitation_apply {K n : ℕ} {R : Type*} [Add R]
    (fExt : (Fin K → ℝ) → Fin n → R) (fParam : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (phi : Fin K → ℝ) (y dy : Fin n → R) (i : Fin n) :
    totalExcitation fExt fParam phi y dy i = fExt phi i + fParam phi y dy i := rfl

/-- When `K = 0`, the excitation along `t • Omega` is autonomous and independent of `t`. -/
theorem totalExcitation_const_of_zero {n : ℕ} {R : Type*} [Add R]
    (fExt : (Fin 0 → ℝ) → Fin n → R) (fParam : (Fin 0 → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (Omega : Fin 0 → ℝ) (y dy : Fin n → R) (t₁ t₂ : ℝ) :
    totalExcitation fExt fParam (t₁ • Omega) y dy =
      totalExcitation fExt fParam (t₂ • Omega) y dy := by
  rw [Subsingleton.elim (t₁ • Omega) (t₂ • Omega)]

/-- For `K = 1` and `Omega 0 ≠ 0`, `2π`-periodic phase gives `(2π / Omega 0)` time period. -/
theorem totalExcitation_periodic_of_one {n : ℕ} {R : Type*} [Add R]
    (fExt : (Fin 1 → ℝ) → Fin n → R) (fParam : (Fin 1 → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (Omega : Fin 1 → ℝ) (y dy : Fin n → R) (hfExt : Function.Periodic fExt (fun _ ↦ 2 * Real.pi))
    (hfParam : Function.Periodic (fun phi ↦ fParam phi y dy) (fun _ ↦ 2 * Real.pi))
    (hOmega : Omega 0 ≠ 0) :
    Function.Periodic (fun t : ℝ ↦ totalExcitation fExt fParam (t • Omega) y dy)
      (2 * Real.pi / Omega 0) := by
  intro t; dsimp only
  have hphase : (t + 2 * Real.pi / Omega 0) • Omega = t • Omega + fun _ ↦ 2 * Real.pi := by
    ext i; rw [Subsingleton.elim i 0]; simp [add_mul, div_mul_cancel₀ _ hOmega]
  have hfP : fParam (t • Omega + fun _ ↦ 2 * Real.pi) y dy = fParam (t • Omega) y dy :=
    hfParam (t • Omega)
  rw [hphase, totalExcitation_def, hfExt (t • Omega), hfP, ← totalExcitation_def]

/-- Pure parametric excitation (`fExt = 0`) vanishing at zero state vanishes at the origin. -/
theorem totalExcitation_zero_of_pureParametric {K n : ℕ} {R : Type*} [AddZeroClass R]
    (fParam : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (hfParam : ∀ phi, fParam phi 0 0 = 0) (phi : Fin K → ℝ) :
    totalExcitation 0 fParam phi 0 0 = 0 := by simp [totalExcitation_def, hfParam phi]

/-! ### 2. Second-Order to First-Order Block Formulation -/

section FirstOrderDefs
variable {K n : ℕ} {R : Type*}

/-- Block state matrix `fromBlocks (-K) 0 0 M` in the first-order mechanical formulation. -/
def firstOrderMatrixA [Zero R] [Neg R] (M K : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks (-K) 0 0 M
theorem firstOrderMatrixA_def [Zero R] [Neg R] (M K : Matrix (Fin n) (Fin n) R) :
    firstOrderMatrixA M K = Matrix.fromBlocks (-K) 0 0 M := rfl

/-- Block descriptor matrix `fromBlocks C M M 0` in the first-order mechanical formulation. -/
def firstOrderMatrixB [Zero R] (M C : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks C M M 0
theorem firstOrderMatrixB_def [Zero R] (M C : Matrix (Fin n) (Fin n) R) :
    firstOrderMatrixB M C = Matrix.fromBlocks C M M 0 := rfl

/-- First-order autonomous nonlinearity lifting `(y, dy) ↦ (-f y dy, 0)` onto phase space. -/
def firstOrderNonlinearity [Zero R] [Neg R]
    (f : (Fin n → R) → (Fin n → R) → Fin n → R) (z : Fin n ⊕ Fin n → R) : Fin n ⊕ Fin n → R :=
  Sum.elim (-f (z ∘ Sum.inl) (z ∘ Sum.inr)) 0

section NonlinearitySimp
variable [Zero R] [Neg R] (f : (Fin n → R) → (Fin n → R) → Fin n → R)
theorem firstOrderNonlinearity_def (z : Fin n ⊕ Fin n → R) :
    firstOrderNonlinearity f z = Sum.elim (-f (z ∘ Sum.inl) (z ∘ Sum.inr)) 0 := rfl
@[simp] theorem firstOrderNonlinearity_inl (z : Fin n ⊕ Fin n → R) (i : Fin n) :
    firstOrderNonlinearity f z (Sum.inl i) = -f (z ∘ Sum.inl) (z ∘ Sum.inr) i := rfl
@[simp] theorem firstOrderNonlinearity_inr (z : Fin n ⊕ Fin n → R) (i : Fin n) :
    firstOrderNonlinearity f z (Sum.inr i) = 0 := rfl
@[simp] theorem firstOrderNonlinearity_sumElim (y dy : Fin n → R) :
    firstOrderNonlinearity f (Sum.elim y dy) = Sum.elim (-f y dy) 0 := rfl
end NonlinearitySimp

/-- First-order non-autonomous excitation lifting `(y, dy) ↦ (g phi y dy, 0)` onto phase space. -/
def firstOrderExcitation [Zero R] (g : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R)
    (phi : Fin K → ℝ) (z : Fin n ⊕ Fin n → R) : Fin n ⊕ Fin n → R :=
  Sum.elim (g phi (z ∘ Sum.inl) (z ∘ Sum.inr)) 0

section ExcitationSimp
variable [Zero R] (g : (Fin K → ℝ) → (Fin n → R) → (Fin n → R) → Fin n → R) (phi : Fin K → ℝ)
theorem firstOrderExcitation_def (z : Fin n ⊕ Fin n → R) :
    firstOrderExcitation g phi z = Sum.elim (g phi (z ∘ Sum.inl) (z ∘ Sum.inr)) 0 := rfl
@[simp] theorem firstOrderExcitation_inl (z : Fin n ⊕ Fin n → R) (i : Fin n) :
    firstOrderExcitation g phi z (Sum.inl i) = g phi (z ∘ Sum.inl) (z ∘ Sum.inr) i := rfl
@[simp] theorem firstOrderExcitation_inr (z : Fin n ⊕ Fin n → R) (i : Fin n) :
    firstOrderExcitation g phi z (Sum.inr i) = 0 := rfl
@[simp] theorem firstOrderExcitation_sumElim (y dy : Fin n → R) :
    firstOrderExcitation g phi (Sum.elim y dy) = Sum.elim (g phi y dy) 0 := rfl
end ExcitationSimp

@[simp] theorem firstOrderMatrixA_mulVec [Ring R] (M K_mat : Matrix (Fin n) (Fin n) R)
    (z : Fin n ⊕ Fin n → R) :
    firstOrderMatrixA M K_mat *ᵥ z = Sum.elim (-(K_mat *ᵥ (z ∘ Sum.inl))) (M *ᵥ (z ∘ Sum.inr)) := by
  simp [firstOrderMatrixA, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
@[simp] theorem vecMul_firstOrderMatrixA [Ring R] (M K_mat : Matrix (Fin n) (Fin n) R)
    (w : Fin n ⊕ Fin n → R) :
    w ᵥ* firstOrderMatrixA M K_mat =
      Sum.elim (-((w ∘ Sum.inl) ᵥ* K_mat)) ((w ∘ Sum.inr) ᵥ* M) := by
  simp [firstOrderMatrixA, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg]
@[simp] theorem firstOrderMatrixB_mulVec [NonUnitalNonAssocSemiring R]
    (M C : Matrix (Fin n) (Fin n) R) (z : Fin n ⊕ Fin n → R) : firstOrderMatrixB M C *ᵥ z =
      Sum.elim (C *ᵥ (z ∘ Sum.inl) + M *ᵥ (z ∘ Sum.inr)) (M *ᵥ (z ∘ Sum.inl)) := by
  simp [firstOrderMatrixB, Matrix.fromBlocks_mulVec]
@[simp] theorem vecMul_firstOrderMatrixB [NonUnitalNonAssocSemiring R]
    (M C : Matrix (Fin n) (Fin n) R) (w : Fin n ⊕ Fin n → R) : w ᵥ* firstOrderMatrixB M C =
      Sum.elim ((w ∘ Sum.inl) ᵥ* C + (w ∘ Sum.inr) ᵥ* M) ((w ∘ Sum.inl) ᵥ* M) := by
  simp [firstOrderMatrixB, Matrix.vecMul_fromBlocks]
end FirstOrderDefs

private lemma mulVec_eq_of_isUnit_det {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) {u v : Fin n → R} (h : M *ᵥ u = M *ᵥ v) :
    u = v := by
  rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul M hM, ← Matrix.mulVec_mulVec, h,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

private lemma vecMul_eq_of_isUnit_det {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) {u v : Fin n → R} (h : u ᵥ* M = v ᵥ* M) :
    u = v := by
  rw [← Matrix.vecMul_one u, ← Matrix.mul_nonsing_inv M hM, ← Matrix.vecMul_vecMul, h,
    Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hM, Matrix.vecMul_one]

/-- Nonsingularity of `firstOrderMatrixB M C` is equivalent to nonsingularity of `M`. -/
theorem isUnit_det_firstOrderMatrixB_iff {n : ℕ} {R : Type*} [CommRing R]
    (M C : Matrix (Fin n) (Fin n) R) : IsUnit (firstOrderMatrixB M C).det ↔ IsUnit M.det := by
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 0 1 1 0
  have hJJ : J * J = 1 := by
    ext (i | i) (j | j) <;> simp [J, Matrix.fromBlocks_multiply, Matrix.one_apply]
  have hJdet : J.det * J.det = 1 := by rw [← Matrix.det_mul, hJJ, Matrix.det_one]
  have hdet : (firstOrderMatrixB M C).det * J.det = M.det * M.det := by
    rw [← Matrix.det_mul, show firstOrderMatrixB M C * J = Matrix.fromBlocks M C 0 M by
      simp [firstOrderMatrixB, J, Matrix.fromBlocks_multiply], Matrix.det_fromBlocks_zero₂₁]
  have hleft : ∀ a b : R, IsUnit (a * b) → IsUnit a := fun a b ⟨u, hu⟩ ↦
    ⟨⟨a, b * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv],
      by rw [mul_comm b, mul_assoc, mul_comm b a, ← hu, Units.inv_mul]⟩, rfl⟩
  exact ⟨fun h ↦ hleft _ _ (hdet ▸ h.mul ⟨⟨J.det, J.det, hJdet, hJdet⟩, rfl⟩),
    fun h ↦ hleft _ _ (hdet.symm ▸ h.mul h)⟩

/-- Nonsingularity of the mass matrix `M` implies nonsingularity of `firstOrderMatrixB M C`. -/
theorem isUnit_det_firstOrderMatrixB {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (C : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det) :
    IsUnit (firstOrderMatrixB M C).det := (isUnit_det_firstOrderMatrixB_iff M C).mpr hM

/-- Under pure parametric excitation vanishing at `0`, `z = 0` solves the first-order system. -/
theorem firstOrder_zero_equilibrium_of_pureParametric {K n : ℕ}
    (M C K_mat : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (fParam : (Fin K → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hf : f 0 0 = 0) (hfParam : ∀ phi, fParam phi 0 0 = 0) (eps : ℝ) (phi : Fin K → ℝ) :
    firstOrderMatrixB M C *ᵥ 0 = firstOrderMatrixA M K_mat *ᵥ 0 + firstOrderNonlinearity f 0 +
      eps • firstOrderExcitation (totalExcitation 0 fParam) phi 0 := by
  ext (i | i) <;> simp [hf, hfParam phi]

/-- Equivalence between the second-order mechanical ODE and its first-order phase-space formulation
along differentiable displacement and velocity trajectories `y` and `dy`. -/
theorem secondOrder_ode_iff_firstOrder {K n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (C K_mat : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (f : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin K → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (Omega : Fin K → ℝ) (eps t : ℝ) {y dy : ℝ → Fin n → ℝ} {dy_dot ddy : Fin n → ℝ}
    (hy : HasDerivAt y dy_dot t) (hdy : HasDerivAt dy ddy t) :
    (∃ dz : Fin n ⊕ Fin n → ℝ, HasDerivAt (fun τ ↦ Sum.elim (y τ) (dy τ)) dz t ∧
        firstOrderMatrixB M C *ᵥ dz = firstOrderMatrixA M K_mat *ᵥ Sum.elim (y t) (dy t) +
          firstOrderNonlinearity f (Sum.elim (y t) (dy t)) +
          eps • firstOrderExcitation g (t • Omega) (Sum.elim (y t) (dy t))) ↔
      dy_dot = dy t ∧ M *ᵥ ddy + C *ᵥ dy t + K_mat *ᵥ y t + f (y t) (dy t) =
        eps • g (t • Omega) (y t) (dy t) := by
  have hz : HasDerivAt (fun τ ↦ Sum.elim (y τ) (dy τ)) (Sum.elim dy_dot ddy) t :=
    hasDerivAt_pi.mpr fun j ↦ j.casesOn (hasDerivAt_pi.mp hy) (hasDerivAt_pi.mp hdy)
  have hsum : firstOrderMatrixA M K_mat *ᵥ Sum.elim (y t) (dy t) +
      firstOrderNonlinearity f (Sum.elim (y t) (dy t)) +
        eps • firstOrderExcitation g (t • Omega) (Sum.elim (y t) (dy t)) =
      Sum.elim (-(K_mat *ᵥ y t) + -f (y t) (dy t) + eps • g (t • Omega) (y t) (dy t))
        (M *ᵥ dy t) := by ext (i | i) <;> simp
  constructor
  · rintro ⟨dz, hdz, heq⟩
    rw [hdz.unique hz, firstOrderMatrixB_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hsum] at heq
    have hdy_eq : dy_dot = dy t :=
      mulVec_eq_of_isUnit_det hM (funext fun i ↦ congr_fun heq (.inr i))
    refine ⟨hdy_eq, funext fun i ↦ ?_⟩
    have hi := congr_fun heq (Sum.inl i); subst hdy_eq
    simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.smul_apply] at hi ⊢; linarith
  · rintro ⟨hdy_eq, hmech⟩; refine ⟨Sum.elim dy_dot ddy, hz, ?_⟩
    rw [hdy_eq, firstOrderMatrixB_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hsum]; ext (i | i)
    · have hi := congr_fun hmech i
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.smul_apply] at hi ⊢; linarith
    · rfl

/-! ### 3. Quadratic vs First-Order Generalized Eigenproblems and Normalization -/

section ModalDefs
variable {n : ℕ}

/-- Quadratic matrix pencil `lam ^ 2 • M + lam • C + K` governing the second-order eigenproblem. -/
def quadraticPencil {R : Type*} [CommRing R]
    (M C K : Matrix (Fin n) (Fin n) R) (lam : R) : Matrix (Fin n) (Fin n) R :=
  lam ^ 2 • M + lam • C + K
theorem quadraticPencil_def {R : Type*} [CommRing R] (M C K : Matrix (Fin n) (Fin n) R) (lam : R) :
    quadraticPencil M C K lam = lam ^ 2 • M + lam • C + K := rfl
@[simp] theorem quadraticPencil_apply {R : Type*} [CommRing R]
    (M C K : Matrix (Fin n) (Fin n) R) (lam : R) (i j : Fin n) :
    quadraticPencil M C K lam i j = lam ^ 2 * M i j + lam * C i j + K i j := rfl

/-- Right modal lift `(phi, lam • phi)` mapping a quadratic right eigenvector into phase space. -/
def rightModalLift {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) : Fin n ⊕ Fin n → R :=
  Sum.elim phi (lam • phi)
theorem rightModalLift_def {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) :
    rightModalLift phi lam = Sum.elim phi (lam • phi) := rfl
@[simp] theorem rightModalLift_inl {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) (i : Fin n) :
    rightModalLift phi lam (Sum.inl i) = phi i := rfl
@[simp] theorem rightModalLift_inr {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) (i : Fin n) :
    rightModalLift phi lam (Sum.inr i) = lam • phi i := rfl
@[simp] theorem rightModalLift_comp_inl {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) :
    rightModalLift phi lam ∘ Sum.inl = phi := rfl
@[simp] theorem rightModalLift_comp_inr {R : Type*} [SMul R R] (phi : Fin n → R) (lam : R) :
    rightModalLift phi lam ∘ Sum.inr = lam • phi := rfl

/-- Left modal lift `(theta, star lam • theta)` mapping a quadratic left eigenvector into complex
phase space. -/
def leftModalLift (theta : Fin n → ℂ) (lam : ℂ) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim theta (star lam • theta)
theorem leftModalLift_def (theta : Fin n → ℂ) (lam : ℂ) :
    leftModalLift theta lam = Sum.elim theta (star lam • theta) := rfl
@[simp] theorem leftModalLift_inl (theta : Fin n → ℂ) (lam : ℂ) (i : Fin n) :
    leftModalLift theta lam (Sum.inl i) = theta i := rfl
@[simp] theorem leftModalLift_inr (theta : Fin n → ℂ) (lam : ℂ) (i : Fin n) :
    leftModalLift theta lam (Sum.inr i) = star lam * theta i := rfl
@[simp] theorem leftModalLift_comp_inl (theta : Fin n → ℂ) (lam : ℂ) :
    leftModalLift theta lam ∘ Sum.inl = theta := rfl
@[simp] theorem leftModalLift_comp_inr (theta : Fin n → ℂ) (lam : ℂ) :
    leftModalLift theta lam ∘ Sum.inr = star lam • theta := rfl
theorem star_leftModalLift (theta : Fin n → ℂ) (lam : ℂ) :
    star (leftModalLift theta lam) = Sum.elim (star theta) (lam • star theta) := by
  ext (i | i) <;> simp [mul_comm]

/-- Complex conjugation maps `rightModalLift phi lam` to `rightModalLift (star phi) (star lam)`. -/
theorem star_rightModalLift (phi : Fin n → ℂ) (lam : ℂ) :
    star (rightModalLift phi lam) = rightModalLift (star phi) (star lam) := by ext (i | i) <;> simp
/-- Conjugation maps `leftModalLift theta lam` to `leftModalLift (star theta) (star lam)`. -/
theorem star_leftModalLift_eq (theta : Fin n → ℂ) (lam : ℂ) :
    star (leftModalLift theta lam) = leftModalLift (star theta) (star lam) := by
  ext (i | i) <;> simp
end ModalDefs

/-- Equivalence of first-order and quadratic right generalized eigenvalue problems. -/
theorem rightEigenvalue_firstOrder_iff_quadratic {n : ℕ} {R : Type*} [CommRing R]
    (M C K : Matrix (Fin n) (Fin n) R) (phi : Fin n → R) (lam : R) :
    (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) *ᵥ rightModalLift phi lam = 0 ↔
      quadraticPencil M C K lam *ᵥ phi = 0 := by
  have hcalc : (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) *ᵥ rightModalLift phi lam =
      Sum.elim (-(quadraticPencil M C K lam *ᵥ phi)) 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, firstOrderMatrixA_mulVec, firstOrderMatrixB_mulVec,
      rightModalLift_comp_inl, rightModalLift_comp_inr, Matrix.mulVec_smul]; ext (i | i)
    · simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, Pi.neg_apply, Pi.add_apply,
        quadraticPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
    · simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply]; ring
  rw [hcalc]
  exact ⟨fun h ↦ neg_eq_zero.mp (funext fun i ↦ congr_fun h (Sum.inl i)), fun h ↦ by simp [h]⟩

/-- Equivalence of first-order and quadratic left generalized eigenvalue problems. -/
theorem leftEigenvalue_firstOrder_iff_quadratic {n : ℕ}
    (M C K : Matrix (Fin n) (Fin n) ℂ) (theta : Fin n → ℂ) (lam : ℂ) :
    Matrix.vecMul (star (leftModalLift theta lam))
        (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) = 0 ↔
      Matrix.vecMul (star theta) (quadraticPencil M C K lam) = 0 := by
  have hcalc : Matrix.vecMul (star (leftModalLift theta lam))
        (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) =
      Sum.elim (-(Matrix.vecMul (star theta) (quadraticPencil M C K lam))) 0 := by
    rw [star_leftModalLift, Matrix.vecMul_sub, Matrix.vecMul_smul, vecMul_firstOrderMatrixA,
      vecMul_firstOrderMatrixB, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_vecMul]
    ext (i | i)
    · simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, Pi.neg_apply, Pi.add_apply,
        quadraticPencil_def, Matrix.vecMul_add, Matrix.vecMul_smul]; ring
    · simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply]; ring
  rw [hcalc]
  exact ⟨fun h ↦ neg_eq_zero.mp (funext fun i ↦ congr_fun h (Sum.inl i)), fun h ↦ by simp [h]⟩

/-- When `M` is nonsingular, every first-order right eigenvector has the modal-lift form. -/
theorem eq_rightModalLift_of_firstOrder_rightEigenvalue {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (C K : Matrix (Fin n) (Fin n) R) (hM : IsUnit M.det)
    {v : Fin n ⊕ Fin n → R} {lam : R}
    (hv : (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) *ᵥ v = 0) :
    v = rightModalLift (v ∘ Sum.inl) lam ∧ quadraticPencil M C K lam *ᵥ (v ∘ Sum.inl) = 0 := by
  have hinr : M *ᵥ (v ∘ Sum.inr) = M *ᵥ (lam • (v ∘ Sum.inl)) := by
    rw [Matrix.mulVec_smul]; ext i; have hi := congr_fun hv (Sum.inr i)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, firstOrderMatrixA_mulVec,
      firstOrderMatrixB_mulVec, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  have hlift : v = rightModalLift (v ∘ Sum.inl) lam := by
    ext (i | i); · rfl
    · exact congr_fun (mulVec_eq_of_isUnit_det hM hinr) i
  exact ⟨hlift, (rightEigenvalue_firstOrder_iff_quadratic M C K (v ∘ Sum.inl) lam).mp (hlift ▸ hv)⟩

/-- When `M` is nonsingular, every first-order left eigenvector has the modal-lift form. -/
theorem eq_leftModalLift_of_firstOrder_leftEigenvalue {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (C K : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    {u : Fin n ⊕ Fin n → ℂ} {lam : ℂ}
    (hu : Matrix.vecMul (star u) (firstOrderMatrixA M K - lam • firstOrderMatrixB M C) = 0) :
    u = leftModalLift (u ∘ Sum.inl) lam ∧
      Matrix.vecMul (star (u ∘ Sum.inl)) (quadraticPencil M C K lam) = 0 := by
  have hinr : (star u ∘ Sum.inr) ᵥ* M = (lam • (star u ∘ Sum.inl)) ᵥ* M := by
    rw [Matrix.smul_vecMul]; ext i; have hi := congr_fun hu (Sum.inr i)
    simp only [Matrix.vecMul_sub, Matrix.vecMul_smul, vecMul_firstOrderMatrixA,
      vecMul_firstOrderMatrixB, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  have hrel := vecMul_eq_of_isUnit_det hM hinr
  have hlift : u = leftModalLift (u ∘ Sum.inl) lam := by
    ext (i | i); · rfl
    · simpa [Function.comp_apply, mul_comm] using congr_arg star (congr_fun hrel i)
  exact ⟨hlift, (leftEigenvalue_firstOrder_iff_quadratic M C K (u ∘ Sum.inl) lam).mp (hlift ▸ hu)⟩

private lemma map_star_quadraticPencil {n : ℕ} {M C K : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.map star = M) (hC : C.map star = C) (hK : K.map star = K) (lam : ℂ) :
    (quadraticPencil M C K lam).map star = quadraticPencil M C K (star lam) := by
  ext i j
  have hMi : star (M i j) = M i j := congr_fun (congr_fun hM i) j
  have hCi : star (C i j) = C i j := congr_fun (congr_fun hC i) j
  have hKi : star (K i j) = K i j := congr_fun (congr_fun hK i) j
  simp only [Matrix.map_apply, quadraticPencil_apply, star_add, star_mul', star_pow]
  rw [hMi, hCi, hKi]

/-- Conjugating a quadratic right eigenpair at `lam` gives one at `star lam` for real `M, C, K`. -/
theorem quadratic_rightEigenvalue_conj {n : ℕ} {M C K : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.map star = M) (hC : C.map star = C) (hK : K.map star = K)
    {phi : Fin n → ℂ} {lam : ℂ} (hphi : quadraticPencil M C K lam *ᵥ phi = 0) :
    quadraticPencil M C K (star lam) *ᵥ star phi = 0 := by
  rw [← map_star_quadraticPencil hM hC hK lam]
  ext i; simpa [Matrix.mulVec, dotProduct] using congr_arg star (congr_fun hphi i)

/-- Conjugating a quadratic left eigenpair at `lam` gives one at `star lam` for real `M, C, K`. -/
theorem quadratic_leftEigenvalue_conj {n : ℕ} {M C K : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.map star = M) (hC : C.map star = C) (hK : K.map star = K)
    {theta : Fin n → ℂ} {lam : ℂ}
    (htheta : Matrix.vecMul (star theta) (quadraticPencil M C K lam) = 0) :
    Matrix.vecMul (star (star theta)) (quadraticPencil M C K (star lam)) = 0 := by
  rw [← map_star_quadraticPencil hM hC hK lam]
  ext j; simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_arg star (congr_fun htheta j)

private lemma map_star_sub_smul {ι : Type*} {A B : Matrix ι ι ℂ}
    (hA : A.map star = A) (hB : B.map star = B) (lam : ℂ) :
    (A - lam • B).map star = A - star lam • B := by
  ext i j
  have hAi : star (A i j) = A i j := congr_fun (congr_fun hA i) j
  have hBi : star (B i j) = B i j := congr_fun (congr_fun hB i) j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub,
    star_mul']; rw [hAi, hBi]

/-- Conjugating a first-order right eigenpair at `lam` gives one at `star lam` for real `A, B`. -/
theorem firstOrder_rightEigenvalue_conj {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.map star = A) (hB : B.map star = B)
    {v : ι → ℂ} {lam : ℂ} (hv : (A - lam • B) *ᵥ v = 0) : (A - star lam • B) *ᵥ star v = 0 := by
  rw [← map_star_sub_smul hA hB lam]
  ext i; simpa [Matrix.mulVec, dotProduct] using congr_arg star (congr_fun hv i)

/-- Conjugating a first-order left eigenpair at `lam` gives one at `star lam` for real `A, B`. -/
theorem firstOrder_leftEigenvalue_conj {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.map star = A) (hB : B.map star = B)
    {u : ι → ℂ} {lam : ℂ} (hu : Matrix.vecMul (star u) (A - lam • B) = 0) :
    Matrix.vecMul (star (star u)) (A - star lam • B) = 0 := by
  rw [← map_star_sub_smul hA hB lam]
  ext j; simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_arg star (congr_fun hu j)

/-- Left and right eigenvectors for distinct eigenvalues `lam₁ ≠ lam₂` are `B`-biorthogonal. -/
theorem biorthogonal_of_ne_eigenvalue {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} {u v : ι → ℂ} {lam₁ lam₂ : ℂ}
    (hu : Matrix.vecMul (star u) (A - lam₁ • B) = 0)
    (hv : (A - lam₂ • B) *ᵥ v = 0) (hne : lam₁ ≠ lam₂) : dotProduct (star u) (B *ᵥ v) = 0 := by
  have huA : Matrix.vecMul (star u) A = lam₁ • Matrix.vecMul (star u) B :=
    sub_eq_zero.mp (by simpa [Matrix.vecMul_sub, Matrix.vecMul_smul] using hu)
  have hvA : A *ᵥ v = lam₂ • (B *ᵥ v) :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv)
  have h₁ : dotProduct (star u) (A *ᵥ v) = lam₁ * dotProduct (star u) (B *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, huA, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul]
  have h₂ : dotProduct (star u) (A *ᵥ v) = lam₂ * dotProduct (star u) (B *ᵥ v) := by
    rw [hvA, dotProduct_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (by rw [sub_mul, ← h₁, ← h₂, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- Exact modal expansion of the `B`-bilinear pairing with unswapped mass-pairing indices. -/
theorem dotProduct_firstOrderMatrixB_modalLift {n : ℕ}
    (M C : Matrix (Fin n) (Fin n) ℂ) (theta_i phi_j : Fin n → ℂ) (lam_i lam_j : ℂ) :
    dotProduct (star (leftModalLift theta_i lam_i))
        (firstOrderMatrixB M C *ᵥ rightModalLift phi_j lam_j) =
      dotProduct (star theta_i) (C *ᵥ phi_j) + lam_i * dotProduct (star theta_i) (M *ᵥ phi_j) +
        lam_j * dotProduct (star theta_i) (M *ᵥ phi_j) := by
  rw [star_leftModalLift, firstOrderMatrixB_mulVec, rightModalLift_comp_inl,
    rightModalLift_comp_inr, Matrix.mulVec_smul, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]; ring

/-- Concrete $2 \times 2$ real non-proportionally damped hyperbolic stable system satisfying all
eigenvalue and `B`-biorthogonality conditions while the swapped-index sum fails for `i ≠ j`. -/
theorem normalization_swapped_index_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 1], ![0, 4]]
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![5, 0], ![0, 8]]
    let lam : Fin 2 → ℂ := ![-2 + Complex.I, -2 + 2 * Complex.I]
    let phi : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![(-2 + 2 * Complex.I) / 3, 1]]
    let theta : Fin 2 → Fin 2 → ℂ :=
      ![![Complex.I / 2, (-1 + 2 * Complex.I) / 6], ![0, Complex.I / 4]]
    IsUnit M.det ∧ M.map star = M ∧ C.map star = C ∧ K.map star = K ∧ (∀ i, (lam i).re < 0) ∧
      (∀ i, quadraticPencil M C K (lam i) *ᵥ phi i = 0) ∧
      (∀ i, Matrix.vecMul (star (theta i)) (quadraticPencil M C K (lam i)) = 0) ∧
      (∀ i, (firstOrderMatrixA M K - lam i • firstOrderMatrixB M C) *ᵥ
        rightModalLift (phi i) (lam i) = 0) ∧
      (∀ i, Matrix.vecMul (star (leftModalLift (theta i) (lam i)))
        (firstOrderMatrixA M K - lam i • firstOrderMatrixB M C) = 0) ∧
      (∀ i j, dotProduct (star (leftModalLift (theta i) (lam i)))
        (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j)) = if i = j then 1 else 0) ∧
      dotProduct (star (theta 0)) (C *ᵥ phi 1) + lam 0 * dotProduct (star (theta 0)) (M *ᵥ phi 1) +
        lam 1 * dotProduct (star (theta 1)) (M *ᵥ phi 0) ≠ 0 := by
  intro M C K lam phi theta
  have hqR : ∀ i : Fin 2, quadraticPencil M C K (lam i) *ᵥ phi i = 0 := fun i ↦ by
    ext k; fin_cases i <;> fin_cases k <;>
      simp [M, C, K, lam, phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have hqL : ∀ i : Fin 2, Matrix.vecMul (star (theta i)) (quadraticPencil M C K (lam i)) = 0 :=
    fun i ↦ by ext k; fin_cases i <;> fin_cases k <;>
      simp [M, C, K, lam, theta, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have hnorm : ∀ i j : Fin 2, dotProduct (star (leftModalLift (theta i) (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j)) = if i = j then 1 else 0 :=
    fun i j ↦ by rw [dotProduct_firstOrderMatrixB_modalLift]; fin_cases i <;> fin_cases j <;>
      simp [M, C, lam, phi, theta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have hswap : dotProduct (star (theta 0)) (C *ᵥ phi 1) +
      lam 0 * dotProduct (star (theta 0)) (M *ᵥ phi 1) +
      lam 1 * dotProduct (star (theta 1)) (M *ᵥ phi 0) ≠ 0 := by
    have hval : dotProduct (star (theta 0)) (C *ᵥ phi 1) +
        lam 0 * dotProduct (star (theta 0)) (M *ᵥ phi 1) +
        lam 1 * dotProduct (star (theta 1)) (M *ᵥ phi 0) = (1 - Complex.I) / 3 := by
      simp [M, C, lam, phi, theta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
      ring_nf; norm_num [Complex.I_sq]; ring
    rw [hval]; intro h0; have hre0 := congr_arg Complex.re h0; norm_num at hre0
  exact ⟨by simp [M], by ext i j; fin_cases i <;> fin_cases j <;> simp [M],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [C, map_ofNat],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [K, map_ofNat],
    fun i ↦ by fin_cases i <;> norm_num [lam], hqR, hqL,
    fun i ↦ (rightEigenvalue_firstOrder_iff_quadratic M C K (phi i) (lam i)).mpr (hqR i),
    fun i ↦ (leftEigenvalue_firstOrder_iff_quadratic M C K (theta i) (lam i)).mpr (hqL i),
    hnorm, hswap⟩

/-! ### 4. Smooth Invariance Equation, Trajectory Lifting, Perturbation, and Sensitivity -/

private lemma hasDerivAt_smul_zero_of_continuousAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} (hu : ContinuousAt u 0) :
    HasDerivAt (fun eps : ℝ ↦ eps • u eps) (u 0) 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun x ↦ ‖u x - u 0‖) (fun x ↦ by positivity) (fun x ↦ ?_) ?_
  · simp only [sub_zero, zero_smul, ← smul_sub, norm_smul]
    by_cases hx : ‖x‖ = 0; · simp [hx]
    · rw [inv_mul_cancel_left₀ hx]
  · change Filter.Tendsto ((fun a : E ↦ ‖a‖) ∘ fun x : ℝ ↦ u x - u 0) (𝓝 0) (𝓝 0)
    exact tendsto_norm_zero.comp (tendsto_sub_nhds_zero_iff.mpr hu)

private lemma hasDerivAt_mulVec {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    (B : Matrix ι ι 𝕜) {g : ℝ → ι → 𝕜} {g' : ι → 𝕜} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun eps ↦ B *ᵥ g eps) (B *ᵥ g') t := by
  rw [hasDerivAt_pi] at hg ⊢; intro i
  convert HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hg j).const_smul (B i j) using 1
  · ext eps; simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

section SmoothInvariance
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : ℕ} {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]

section ExplicitResidual
variable (A B : Matrix ι ι 𝕜) (F : (ι → 𝕜) → ι → 𝕜)
  (G : (Fin K → ℝ) → (ι → 𝕜) → ι → 𝕜) (Omega : Fin K → ℝ)

/-- Pointwise residual of the first-order non-autonomous spectral-submanifold invariance PDE. -/
noncomputable def invarianceResidual (eps : ℝ) (W_eps : P → (Fin K → ℝ) → ι → 𝕜)
    (R_eps : P → (Fin K → ℝ) → P) (p : P) (phi : Fin K → ℝ) : ι → 𝕜 :=
  B *ᵥ (fderiv ℝ (fun q ↦ W_eps q phi) p (R_eps p phi) +
      fderiv ℝ (fun ph ↦ W_eps p ph) phi Omega) -
    (A *ᵥ W_eps p phi + F (W_eps p phi) + (eps : 𝕜) • G phi (W_eps p phi))

theorem invarianceResidual_def (eps : ℝ) (W_eps : P → (Fin K → ℝ) → ι → 𝕜)
    (R_eps : P → (Fin K → ℝ) → P) (p : P) (phi : Fin K → ℝ) :
    invarianceResidual A B F G Omega eps W_eps R_eps p phi =
      B *ᵥ (fderiv ℝ (fun q ↦ W_eps q phi) p (R_eps p phi) +
          fderiv ℝ (fun ph ↦ W_eps p ph) phi Omega) -
        (A *ᵥ W_eps p phi + F (W_eps p phi) + (eps : 𝕜) • G phi (W_eps p phi)) := rfl

/-- At `eps = 0`, `invarianceResidual = 0` reduces to the autonomous invariance equation. -/
theorem invarianceResidual_zero_eps_iff (W : P → ι → 𝕜) (X : P → (Fin K → ℝ) → ι → 𝕜)
    (R : P → P) (S : P → (Fin K → ℝ) → P) (p : P) (phi : Fin K → ℝ) :
    invarianceResidual A B F G Omega 0 (fun q ph ↦ W q + ((0 : ℝ) : 𝕜) • X q ph)
      (fun q ph ↦ R q + (0 : ℝ) • S q ph) p phi = 0 ↔
      B *ᵥ (fderiv ℝ W p (R p)) = A *ᵥ W p + F (W p) := by simp [invarianceResidual, sub_eq_zero]

/-- Differentiating `invarianceResidual` along `W + eps • X` and `R + eps • S` at `eps = 0` yields
the $\mathcal{O}(\epsilon)$ non-autonomous invariance residual. -/
theorem hasDerivAt_invarianceResidual_zero {W : P → ι → 𝕜} {X : P → (Fin K → ℝ) → ι → 𝕜}
    (R : P → P) (S : P → (Fin K → ℝ) → P) {p : P} {phi : Fin K → ℝ}
    {DF_Wp : (ι → 𝕜) →L[ℝ] (ι → 𝕜)} (hW : DifferentiableAt ℝ W p)
    (hXp : DifferentiableAt ℝ (fun q ↦ X q phi) p) (hF : HasFDerivAt F DF_Wp (W p))
    (hG : ContinuousAt (G phi) (W p)) :
    HasDerivAt (fun eps : ℝ ↦ invarianceResidual A B F G Omega eps
        (fun q ph ↦ W q + (eps : 𝕜) • X q ph) (fun q ph ↦ R q + eps • S q ph) p phi)
      (B *ᵥ (fderiv ℝ W p (S p phi) + fderiv ℝ (fun q ↦ X q phi) p (R p) +
          fderiv ℝ (fun ph ↦ X p ph) phi Omega) -
        (A *ᵥ X p phi + DF_Wp (X p phi) + G phi (W p))) 0 := by
  let V₁ := fderiv ℝ W p (S p phi) + fderiv ℝ (fun q ↦ X q phi) p (R p) +
    fderiv ℝ (fun ph ↦ X p ph) phi Omega
  let V₂ := fderiv ℝ (fun q ↦ X q phi) p (S p phi)
  have hfn : (fun eps : ℝ ↦ invarianceResidual A B F G Omega eps
        (fun q ph ↦ W q + (eps : 𝕜) • X q ph) (fun q ph ↦ R q + eps • S q ph) p phi) =
      fun eps : ℝ ↦ B *ᵥ (fderiv ℝ W p (R p) + eps • V₁ + (eps * eps) • V₂) - (A *ᵥ W p +
        eps • (A *ᵥ X p phi) + F (W p + eps • X p phi) + eps • G phi (W p + eps • X p phi)) := by
    ext eps i; simp_rw [← RCLike.real_smul_eq_coe_smul]
    have hfp := (fderiv_fun_add hW (hXp.fun_const_smul eps)).trans
      (congr_arg (fderiv ℝ W p + ·) (fderiv_fun_const_smul hXp eps))
    have hfphi : fderiv ℝ (fun ph ↦ W p + eps • X p ph) phi =
        eps • fderiv ℝ (fun ph ↦ X p ph) phi := by
      rw [fderiv_const_add]
      exact congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun ph ↦ X p ph) eps) phi
    simp only [invarianceResidual_def, ← RCLike.real_smul_eq_coe_smul, hfp, hfphi, V₁, V₂,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      mulVec_add, mulVec_smul, smul_add, smul_smul, Pi.sub_apply]; ring
  rw [hfn]
  have hinner : HasDerivAt
      (fun eps : ℝ ↦ fderiv ℝ W p (R p) + eps • V₁ + (eps * eps) • V₂) V₁ 0 := by
    have h₂ : HasDerivAt (fun eps : ℝ ↦ eps • V₁) V₁ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const V₁
    have h₃ : HasDerivAt (fun eps : ℝ ↦ (eps * eps) • V₂) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const V₂
    simpa using ((hasDerivAt_const (0 : ℝ) (fderiv ℝ W p (R p))).fun_add h₂).fun_add h₃
  have hWc : HasDerivAt (fun eps : ℝ ↦ W p + eps • X p phi) (X p phi) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (W p)).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (X p phi))
  have hFt : HasDerivAt (fun eps : ℝ ↦ F (W p + eps • X p phi)) (DF_Wp (X p phi)) 0 :=
    (show HasFDerivAt F DF_Wp (W p + (0 : ℝ) • X p phi) by simpa using hF).comp_hasDerivAt 0 hWc
  have hGt : HasDerivAt (fun eps : ℝ ↦ eps • G phi (W p + eps • X p phi)) (G phi (W p)) 0 := by
    simpa using hasDerivAt_smul_zero_of_continuousAt
      (u := fun eps : ℝ ↦ G phi (W p + eps • X p phi))
      (ContinuousAt.comp (by simpa using hG) hWc.continuousAt)
  have hAt : HasDerivAt (fun eps : ℝ ↦ A *ᵥ W p + eps • (A *ᵥ X p phi)) (A *ᵥ X p phi) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (A *ᵥ W p)).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (A *ᵥ X p phi))
  exact (hasDerivAt_mulVec B hinner).fun_sub ((hAt.fun_add hFt).fun_add hGt)
end ExplicitResidual

/-- Reduced trajectories solving `p' = R_eps(p, phi)` and `phi' = Omega` lift via `W_eps` to full
solutions whenever `W_eps` is jointly Fréchet differentiable and `invarianceResidual = 0`. -/
theorem lift_trajectory_of_invarianceResidual_eq_zero
    {A B : Matrix ι ι 𝕜} {F : (ι → 𝕜) → ι → 𝕜} {G : (Fin K → ℝ) → (ι → 𝕜) → ι → 𝕜}
    {Omega : Fin K → ℝ} {eps t : ℝ} {W_eps : P → (Fin K → ℝ) → ι → 𝕜}
    {R_eps : P → (Fin K → ℝ) → P} {p : ℝ → P} {phi : ℝ → Fin K → ℝ}
    {DW : (P × (Fin K → ℝ)) →L[ℝ] (ι → 𝕜)}
    (hW : HasFDerivAt (Function.uncurry W_eps) DW (p t, phi t))
    (hp : HasDerivAt p (R_eps (p t) (phi t)) t) (hphi : HasDerivAt phi Omega t)
    (hinv : invarianceResidual A B F G Omega eps W_eps R_eps (p t) (phi t) = 0) :
    ∃ dz : ι → 𝕜, HasDerivAt (fun τ ↦ W_eps (p τ) (phi τ)) dz t ∧
      B *ᵥ dz = A *ᵥ W_eps (p t) (phi t) + F (W_eps (p t) (phi t)) +
        (eps : 𝕜) • G (phi t) (W_eps (p t) (phi t)) := by
  have hWp : HasFDerivAt (fun q ↦ W_eps q (phi t))
      (DW.comp (ContinuousLinearMap.inl ℝ P (Fin K → ℝ))) (p t) := by
    change HasFDerivAt (Function.uncurry W_eps ∘ fun q ↦ (q, phi t)) _ (p t)
    exact hW.comp (p t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (p t) (phi t))
  have hWphi : HasFDerivAt (fun ph ↦ W_eps (p t) ph)
      (DW.comp (ContinuousLinearMap.inr ℝ P (Fin K → ℝ))) (phi t) := by
    change HasFDerivAt (Function.uncurry W_eps ∘ fun ph ↦ (p t, ph)) _ (phi t)
    exact hW.comp (phi t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p t) (phi t))
  have hz : HasDerivAt (fun τ ↦ W_eps (p τ) (phi τ)) (DW (R_eps (p t) (phi t), Omega)) t := by
    change HasDerivAt (Function.uncurry W_eps ∘ fun τ ↦ (p τ, phi τ)) _ t
    exact hW.comp_hasDerivAt t (hp.prodMk hphi)
  have hdz_eq : DW (R_eps (p t) (phi t), Omega) =
      fderiv ℝ (fun q ↦ W_eps q (phi t)) (p t) (R_eps (p t) (phi t)) +
        fderiv ℝ (fun ph ↦ W_eps (p t) ph) (phi t) Omega := by
    rw [hWp.fderiv, hWphi.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]; simp
  exact ⟨DW (R_eps (p t) (phi t), Omega), hz, hdz_eq ▸ sub_eq_zero.mp hinv⟩
end SmoothInvariance

/-- Periodic reduced orbits lift to `T`-periodic full trajectories under `T • Omega` phase shift. -/
theorem periodic_lift_of_periodic_reduced {P α : Type*} {K : ℕ}
    {W_eps : P → (Fin K → ℝ) → α} {p : ℝ → P} {Omega phi₀ : Fin K → ℝ} {T : ℝ}
    (hp : Function.Periodic p T) (hW : ∀ q ph, W_eps q (ph + T • Omega) = W_eps q ph) :
    Function.Periodic (fun t : ℝ ↦ W_eps (p t) (phi₀ + t • Omega)) T := by
  intro t; dsimp only; rw [hp t, add_smul, ← add_assoc, hW]

/-- Derivative of `R p + (eps : ℂ) • S p phi` with respect to the forcing amplitude `eps`. -/
theorem hasDerivAt_reducedDynamics_eps
    {P E : Type*} {K : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    (R : P → E) (S : P → (Fin K → ℝ) → E) (p : P) (phi : Fin K → ℝ) (eps₀ : ℝ) :
    HasDerivAt (fun eps : ℝ ↦ R p + (eps : ℂ) • S p phi) (S p phi) eps₀ := by
  convert (hasDerivAt_const eps₀ (R p)).fun_add ((hasDerivAt_id eps₀).smul_const (S p phi)) using 1
  · ext eps; dsimp only [id_eq]; rw [show (eps : ℂ) = eps • (1 : ℂ) by simp, smul_one_smul]
  · simp

/-- Frequency-sensitivity derivative of a finite Taylor-Fourier reduced vector field expansion with
respect to a scalar forcing frequency `Omega`. -/
theorem hasDerivAt_reducedDynamics_omega {M : ℕ}
    (supp : Finset ((Fin M → ℕ) × ℤ)) (R_aut : Fin M → ℂ) (eps t Omega₀ : ℝ) (p : Fin M → ℂ)
    (S_coeff : ((Fin M → ℕ) × ℤ) → ℝ → Fin M → ℂ) (dS_coeff : ((Fin M → ℕ) × ℤ) → Fin M → ℂ)
    (hS : ∀ mk ∈ supp, HasDerivAt (S_coeff mk) (dS_coeff mk) Omega₀) :
    HasDerivAt
      (fun Omega : ℝ ↦ R_aut + (eps : ℂ) • ∑ mk ∈ supp,
        Complex.exp (Complex.I * (mk.2 : ℂ) * (Omega : ℂ) * (t : ℂ)) •
          (∏ j, (p j) ^ (mk.1 j)) • S_coeff mk Omega)
      ((eps : ℂ) • ∑ mk ∈ supp, (∏ j, (p j) ^ (mk.1 j)) •
        (Complex.exp (Complex.I * (mk.2 : ℂ) * (Omega₀ : ℂ) * (t : ℂ)) • dS_coeff mk +
          (Complex.I * (mk.2 : ℂ) * (t : ℂ) *
            Complex.exp (Complex.I * (mk.2 : ℂ) * (Omega₀ : ℂ) * (t : ℂ))) •
            S_coeff mk Omega₀)) Omega₀ := by
  let θ (Om : ℝ) (κ : ℤ) : ℂ := Complex.I * (κ : ℂ) * (Om : ℂ) * (t : ℂ)
  have hofR : HasDerivAt (fun Omega : ℝ ↦ (Omega : ℂ)) 1 Omega₀ := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) Omega₀
    exact (Complex.ofRealCLM.hasFDerivAt (x := Omega₀)).hasDerivAt
  have hterm : ∀ mk ∈ supp, HasDerivAt
      (fun Omega : ℝ ↦ Complex.exp (θ Omega mk.2) • (∏ j, (p j) ^ (mk.1 j)) • S_coeff mk Omega)
      ((∏ j, (p j) ^ (mk.1 j)) • (Complex.exp (θ Omega₀ mk.2) • dS_coeff mk +
        (Complex.I * (mk.2 : ℂ) * (t : ℂ) * Complex.exp (θ Omega₀ mk.2)) •
          S_coeff mk Omega₀)) Omega₀ := fun mk hmk ↦ by
    have harg : HasDerivAt (fun Om ↦ θ Om mk.2) (Complex.I * (mk.2 : ℂ) * (t : ℂ)) Omega₀ := by
      convert hofR.mul_const (Complex.I * (mk.2 : ℂ) * (t : ℂ)) using 1
      · ext Om; simp [θ]; ring
      · ring
    have hexp : HasDerivAt (fun Om ↦ Complex.exp (θ Om mk.2))
        (Complex.I * (mk.2 : ℂ) * (t : ℂ) * Complex.exp (θ Omega₀ mk.2)) Omega₀ := by
      convert harg.cexp using 1; ring
    convert (hexp.fun_smul (hS mk hmk)).const_smul (∏ j, (p j) ^ (mk.1 j)) using 1
    ext Om i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  convert (hasDerivAt_const Omega₀ R_aut).fun_add
      ((HasDerivAt.fun_sum hterm).const_smul (eps : ℂ)) using 1; simp [θ]

/-- Floquet multiplier `-1` of `TauCeti.monodromyOp A T 0` characterizes nontrivial anti-periodic
(`x (t + T) = -x t`), minimal-period-`2 * T` solutions of `x' = A(t) x`. -/
theorem exists_periodDoubled_orbit_iff_monodromyOp_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) :
    (∃ x : ℝ → ι → ℝ, x ≠ 0 ∧ (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
        (∀ t, x (t + T) = -x t) ∧ Function.Periodic x (2 * T) ∧ ¬ Function.Periodic x T) ↔
      ∃ v : ι → ℝ, v ≠ 0 ∧ TauCeti.monodromyOp A T 0 *ᵥ v = -v := by
  rw [TauCeti.monodromyOp_zero_right]
  have hiff := TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hper (-1 : ℝ)
  simp only [neg_one_smul] at hiff
  refine ⟨fun ⟨x, hx0, hderiv, hanti, _, _⟩ ↦ hiff.mp ⟨x, hx0, hderiv, hanti⟩, fun hv ↦ ?_⟩
  rcases hiff.mpr hv with ⟨x, hx0, hderiv, hanti⟩
  refine ⟨x, hx0, hderiv, hanti, fun t ↦ ?_, fun hxT ↦ hx0 (funext fun t ↦ funext fun i ↦ ?_)⟩
  · rw [two_mul, ← add_assoc, hanti (t + T), hanti t, neg_neg]
  · have hi : x t i = -x t i := by simpa [hxT t, Pi.neg_apply] using congr_fun (hanti t) i
    simp only [Pi.zero_apply]; linarith

end Papers.arxiv_2307_10240
