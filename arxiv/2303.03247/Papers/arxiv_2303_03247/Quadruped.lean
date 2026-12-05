module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.Defs
public import Papers.arxiv_2303_03247.Unicycle
public import Papers.arxiv_2303_03247.ReducedOrderModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Example 2: Quadrupedal Locomotion Full-Order System and ISSf Joint Satisfiability

Formalization of Example 2 (, Section III-B) of Tamas G. Molnar and Aaron D.
Ames, *Safety-Critical Control with Bounded Inputs via Reduced Order Models*
(`arXiv:2303.03247v1`), together with a concrete non-degenerate joint-satisfiability witness for
the input-to-state safe (ISSf) backup tracking hypotheses:

- **Quadruped full-order dynamics (`(eq:EulerLagrange)`)**: 18-DOF / 12-actuator Euler-Lagrange
  equations (including holonomic constraint elimination for $\lambda$ and $\ddot{q}$) rewritten in
  36-dimensional control-affine state-space form $(F(X), G(X))$, $C^1$ projection
  $P : \mathbb{R}^{36} \to \mathbb{R}^3$ onto the unicycle reduced-order state, and squared ROM
  discrepancy $\|d\|^2 = (v_{\rm a} - v)^2 + (\omega_{\rm a} - \omega)^2$.
- **Joint-satisfiability witness**: a concrete non-degenerate 3D full-order system tracking a 2D
  reduced-order model on a bounded convex input box $\mathcal{U} = [-5, 5]^2$ with non-constant
  projected state $P(X(t)) \ne 0$, nonzero discrepancy $d(t) \ne 0$, locally Lipschitz bounded
  controller $k(x) \in \mathcal{U}$, valid backup data (`IsBackupData`), flow-sensitivity
  continuity and Jacobian bijectivity, the robustified backup CBF inequality on
  $\mathcal{S}_{\rm d}$, `ISSTrackingBound`, and $X(t) \in \mathcal{C}_{\rm d}(t)$
  (`issfTrackingSafeSet`) for all $t \ge 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.quadrupedPos`, `Papers.arxiv_2303_03247.quadrupedVel`,
  `Papers.arxiv_2303_03247.quadrupedState`,
  `Papers.arxiv_2303_03247.quadrupedDrift`, `Papers.arxiv_2303_03247.quadrupedInputMatrix`,
  `Papers.arxiv_2303_03247.quadrupedRhs`,
  `Papers.arxiv_2303_03247.quadruped_eulerLagrange_iff`,
  `Papers.arxiv_2303_03247.quadruped_constrained_eulerLagrange_iff`,
  `Papers.arxiv_2303_03247.quadrupedProjection`,
  `Papers.arxiv_2303_03247.contDiff_quadrupedProjection`,
  `Papers.arxiv_2303_03247.quadruped_unicycle_discrepancy_norm_sq`:
  quadrupedal locomotion FOS, holonomic constraint resolution, and unicycle ROM discrepancy.
- `Papers.arxiv_2303_03247.exists_nontrivial_issf_fos_rom_witness`:
  non-degenerate joint witness.

## Source correspondence

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section III-B, Example 2
  (, lines 968–1023): eq. `(eq:EulerLagrange)`, expressions for $F(X)$,
  $G(X)$, and $P(X)$, and velocity-tracking discrepancy $d$ (`2022_acc.tex:1014-1017`).

## Formalization notes

None in Example 2; see `Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_03247

section QuadrupedExample

/-- Configuration vector $q \in \mathbb{R}^{18}$ extracted from the 36-dimensional quadruped
state $X = (q, \dot{q}) \in \mathbb{R}^{36}$. -/
def quadrupedPos (X : EuclideanSpace ℝ (Fin 36)) : EuclideanSpace ℝ (Fin 18) :=
  WithLp.toLp 2 (fun i : Fin 18 ↦ X (Fin.castAdd 18 i))

theorem quadrupedPos_def (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedPos X = WithLp.toLp 2 (fun i : Fin 18 ↦ X (Fin.castAdd 18 i)) :=
  rfl

@[simp]
theorem quadrupedPos_apply (X : EuclideanSpace ℝ (Fin 36)) (i : Fin 18) :
    quadrupedPos X i = X (Fin.castAdd 18 i) :=
  rfl

/-- Generalized velocity vector $\dot{q} \in \mathbb{R}^{18}$ extracted from the 36-dimensional
quadruped state $X = (q, \dot{q}) \in \mathbb{R}^{36}$. -/
def quadrupedVel (X : EuclideanSpace ℝ (Fin 36)) : EuclideanSpace ℝ (Fin 18) :=
  WithLp.toLp 2 (fun i : Fin 18 ↦ X (Fin.natAdd 18 i))

theorem quadrupedVel_def (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedVel X = WithLp.toLp 2 (fun i : Fin 18 ↦ X (Fin.natAdd 18 i)) :=
  rfl

@[simp]
theorem quadrupedVel_apply (X : EuclideanSpace ℝ (Fin 36)) (i : Fin 18) :
    quadrupedVel X i = X (Fin.natAdd 18 i) :=
  rfl

/-- Block-stacked 36-dimensional quadruped state $X = (q, \dot{q}) \in \mathbb{R}^{36}$. -/
def quadrupedState (q qDot : EuclideanSpace ℝ (Fin 18)) : EuclideanSpace ℝ (Fin 36) :=
  WithLp.toLp 2 (Fin.append q.ofLp qDot.ofLp)

theorem quadrupedState_def (q qDot : EuclideanSpace ℝ (Fin 18)) :
    quadrupedState q qDot = WithLp.toLp 2 (Fin.append q.ofLp qDot.ofLp) :=
  rfl

@[simp]
theorem quadrupedState_apply_castAdd (q qDot : EuclideanSpace ℝ (Fin 18)) (i : Fin 18) :
    quadrupedState q qDot (Fin.castAdd 18 i) = q i := by
  simp [quadrupedState, Fin.append_left]

@[simp]
theorem quadrupedState_apply_natAdd (q qDot : EuclideanSpace ℝ (Fin 18)) (i : Fin 18) :
    quadrupedState q qDot (Fin.natAdd 18 i) = qDot i := by
  exact Fin.append_right q.ofLp qDot.ofLp i

/-- Full-order drift vector field $F(X) = [\dot{q},\ -D(q)^{-1}(H(q,\dot{q}) -
J(q)^\top \lambda)]^\top$ for the 18-DOF quadruped. -/
def quadrupedDrift {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) : EuclideanSpace ℝ (Fin 36) :=
  quadrupedState (quadrupedVel X)
    (WithLp.toLp 2 (-((D_mat X)⁻¹ *ᵥ ((H_vec X).ofLp - (J_mat X)ᵀ *ᵥ (lam_vec X).ofLp))))

theorem quadrupedDrift_def {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedDrift D_mat H_vec J_mat lam_vec X =
      quadrupedState (quadrupedVel X)
        (WithLp.toLp 2 (-((D_mat X)⁻¹ *ᵥ ((H_vec X).ofLp - (J_mat X)ᵀ *ᵥ (lam_vec X).ofLp)))) :=
  rfl

@[simp]
theorem quadrupedDrift_apply {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedDrift D_mat H_vec J_mat lam_vec X =
      quadrupedState (quadrupedVel X)
        (WithLp.toLp 2 (-((D_mat X)⁻¹ *ᵥ ((H_vec X).ofLp - (J_mat X)ᵀ *ᵥ (lam_vec X).ofLp)))) :=
  rfl

/-- Full-order input matrix $G(X) = [0;\ D(q)^{-1} B] \in \mathbb{R}^{36 \times 12}$
for the 18-DOF / 12-actuator quadruped. -/
def quadrupedInputMatrix
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (X : EuclideanSpace ℝ (Fin 36)) : Matrix (Fin 36) (Fin 12) ℝ :=
  Matrix.of (fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ ((D_mat X)⁻¹ * B_mat) i₂ j) i)

theorem quadrupedInputMatrix_def
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedInputMatrix D_mat B_mat X =
      Matrix.of (fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ ((D_mat X)⁻¹ * B_mat) i₂ j) i) :=
  rfl

@[simp]
theorem quadrupedInputMatrix_apply
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedInputMatrix D_mat B_mat X =
      Matrix.of (fun i j ↦ Fin.addCases (fun _ ↦ 0) (fun i₂ ↦ ((D_mat X)⁻¹ * B_mat) i₂ j) i) :=
  rfl

/-- Control-affine right-hand side $F(X) + G(X) U$ of the quadruped full-order model. -/
def quadrupedRhs {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) (U : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 36) :=
  controlAffineRhs (quadrupedDrift D_mat H_vec J_mat lam_vec)
    (quadrupedInputMatrix D_mat B_mat) X U

theorem quadrupedRhs_def {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) (U : EuclideanSpace ℝ (Fin 12)) :
    quadrupedRhs D_mat H_vec B_mat J_mat lam_vec X U =
      controlAffineRhs (quadrupedDrift D_mat H_vec J_mat lam_vec)
        (quadrupedInputMatrix D_mat B_mat) X U :=
  rfl

@[simp]
theorem quadrupedRhs_apply {nc : ℕ}
    (D_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 18) (Fin 18) ℝ)
    (H_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 18))
    (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (J_mat : EuclideanSpace ℝ (Fin 36) → Matrix (Fin nc) (Fin 18) ℝ)
    (lam_vec : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin nc))
    (X : EuclideanSpace ℝ (Fin 36)) (U : EuclideanSpace ℝ (Fin 12)) :
    quadrupedRhs D_mat H_vec B_mat J_mat lam_vec X U =
      controlAffineRhs (quadrupedDrift D_mat H_vec J_mat lam_vec)
        (quadrupedInputMatrix D_mat B_mat) X U :=
  rfl

/-- Equivalence between the constrained Euler-Lagrange equation
$D \ddot{q} + H = B U + J^\top \lambda$ and the 36-dimensional control-affine state-space
dynamics $(\dot{q}, \ddot{q}) = F(q, \dot{q}) + G(q, \dot{q}) U$ when $D$ is invertible. -/
theorem quadruped_eulerLagrange_iff {nc : ℕ}
    (D_mat : Matrix (Fin 18) (Fin 18) ℝ) (hD : IsUnit D_mat)
    (H_vec : EuclideanSpace ℝ (Fin 18)) (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (J_mat : Matrix (Fin nc) (Fin 18) ℝ) (lam_vec : EuclideanSpace ℝ (Fin nc))
    (q qDot qDDot : EuclideanSpace ℝ (Fin 18)) (U : EuclideanSpace ℝ (Fin 12)) :
    D_mat *ᵥ qDDot.ofLp + H_vec.ofLp = B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp ↔
      quadrupedState qDot qDDot =
        quadrupedRhs (fun _ ↦ D_mat) (fun _ ↦ H_vec) B_mat (fun _ ↦ J_mat)
          (fun _ ↦ lam_vec) (quadrupedState q qDot) U := by
  have hinv_left : D_mat⁻¹ * D_mat = 1 :=
    Matrix.nonsing_inv_mul D_mat ((Matrix.isUnit_iff_isUnit_det (A := D_mat)).mp hD)
  have hinv_right : D_mat * D_mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D_mat ((Matrix.isUnit_iff_isUnit_det (A := D_mat)).mp hD)
  have hvel : quadrupedVel (quadrupedState q qDot) = qDot := by
    ext i
    simp
  constructor
  · intro hEL
    have hqDDot :
        qDDot.ofLp = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) := by
      calc
        qDDot.ofLp = (1 : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ qDDot.ofLp := (Matrix.one_mulVec _).symm
        _ = (D_mat⁻¹ * D_mat) *ᵥ qDDot.ofLp := by rw [hinv_left]
        _ = D_mat⁻¹ *ᵥ (D_mat *ᵥ qDDot.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) := by
              congr 1
              exact eq_sub_of_add_eq hEL
    ext k
    refine Fin.addCases (m := 18) (n := 18) (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp [quadrupedRhs, quadrupedDrift, quadrupedInputMatrix, hvel,
        Matrix.mulVec, dotProduct, Fin.addCases_left]
    · simp only [quadrupedRhs, controlAffineRhs_apply, quadrupedDrift, quadrupedInputMatrix,
        WithLp.ofLp_add, Pi.add_apply, quadrupedState_apply_natAdd, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.addCases_right]
      have hrow :
          (∑ j : Fin 12, ((D_mat⁻¹ * B_mat) i j) * U.ofLp j) =
            ((D_mat⁻¹ * B_mat) *ᵥ U.ofLp) i := rfl
      rw [hrow, hqDDot, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
  · intro hRhs
    have hqDDot :
        qDDot.ofLp = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) := by
      ext i
      have hi := congr_arg (fun z : EuclideanSpace ℝ (Fin 36) ↦ z (Fin.natAdd 18 i)) hRhs
      simp only [quadrupedRhs, controlAffineRhs_apply, quadrupedDrift, quadrupedInputMatrix,
        WithLp.ofLp_add, Pi.add_apply, quadrupedState_apply_natAdd, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.addCases_right] at hi
      have hrow :
          (∑ j : Fin 12, ((D_mat⁻¹ * B_mat) i j) * U.ofLp j) =
            ((D_mat⁻¹ * B_mat) *ᵥ U.ofLp) i := rfl
      rw [hrow, ← Matrix.mulVec_mulVec] at hi
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        at hi ⊢
      linarith
    calc
      D_mat *ᵥ qDDot.ofLp + H_vec.ofLp
          = D_mat *ᵥ (D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp)) +
              H_vec.ofLp := by rw [hqDDot]
      _ = (D_mat * D_mat⁻¹) *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) +
            H_vec.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ
            (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) + H_vec.ofLp := by
            rw [hinv_right]
      _ = B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp := by
            rw [Matrix.one_mulVec, sub_add_cancel]

/-- Equivalence for the constrained Euler-Lagrange system (`(eq:EulerLagrange)`):
`D q̈ + H = B U + Jᵀ λ` and `J q̈ + J̇ q̇ = 0` hold if and only if the constraint wrench `λ`
takes its closed-form Delassus-matrix value and `(q̇, q̈)` satisfies the 36-dimensional
control-affine state-space dynamics `quadrupedRhs`. -/
theorem quadruped_constrained_eulerLagrange_iff {nc : ℕ}
    (D_mat : Matrix (Fin 18) (Fin 18) ℝ) (hD : IsUnit D_mat)
    (H_vec : EuclideanSpace ℝ (Fin 18)) (B_mat : Matrix (Fin 18) (Fin 12) ℝ)
    (J_mat JDot_mat : Matrix (Fin nc) (Fin 18) ℝ)
    (hJDJ : IsUnit (J_mat * D_mat⁻¹ * J_matᵀ))
    (lam_vec : EuclideanSpace ℝ (Fin nc))
    (q qDot qDDot : EuclideanSpace ℝ (Fin 18)) (U : EuclideanSpace ℝ (Fin 12)) :
    (D_mat *ᵥ qDDot.ofLp + H_vec.ofLp = B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp ∧
        J_mat *ᵥ qDDot.ofLp + JDot_mat *ᵥ qDot.ofLp = 0) ↔
      (lam_vec.ofLp =
          -((J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ *ᵥ
            (J_mat *ᵥ (D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp - H_vec.ofLp)) +
              JDot_mat *ᵥ qDot.ofLp)) ∧
        quadrupedState qDot qDDot =
          quadrupedRhs (fun _ ↦ D_mat) (fun _ ↦ H_vec) B_mat (fun _ ↦ J_mat)
            (fun _ ↦ lam_vec) (quadrupedState q qDot) U) := by
  have hinvD_left : D_mat⁻¹ * D_mat = 1 :=
    Matrix.nonsing_inv_mul D_mat ((Matrix.isUnit_iff_isUnit_det (A := D_mat)).mp hD)
  have hJDJ_det := (Matrix.isUnit_iff_isUnit_det (A := J_mat * D_mat⁻¹ * J_matᵀ)).mp hJDJ
  have hinvJDJ_left : (J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ * (J_mat * D_mat⁻¹ * J_matᵀ) = 1 :=
    Matrix.nonsing_inv_mul (J_mat * D_mat⁻¹ * J_matᵀ) hJDJ_det
  have hinvJDJ_right : (J_mat * D_mat⁻¹ * J_matᵀ) * (J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (J_mat * D_mat⁻¹ * J_matᵀ) hJDJ_det
  have hEL_iff := quadruped_eulerLagrange_iff D_mat hD H_vec B_mat J_mat lam_vec q qDot qDDot U
  have hqDDot_of_EL :
      D_mat *ᵥ qDDot.ofLp + H_vec.ofLp = B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp →
        qDDot.ofLp = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) := by
    intro hEL
    calc qDDot.ofLp = (1 : Matrix (Fin 18) (Fin 18) ℝ) *ᵥ qDDot.ofLp := (Matrix.one_mulVec _).symm
      _ = (D_mat⁻¹ * D_mat) *ᵥ qDDot.ofLp := by rw [hinvD_left]
      _ = D_mat⁻¹ *ᵥ (D_mat *ᵥ qDDot.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) := by
          congr 1; exact eq_sub_of_add_eq hEL
  have hJ_mul_qDDot :
      qDDot.ofLp = D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp) →
        J_mat *ᵥ qDDot.ofLp + JDot_mat *ᵥ qDot.ofLp =
          (J_mat * D_mat⁻¹ * J_matᵀ) *ᵥ lam_vec.ofLp +
            (J_mat *ᵥ (D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp - H_vec.ofLp)) + JDot_mat *ᵥ qDot.ofLp) := by
    intro hqDDot
    rw [hqDDot]
    have hsplit : B_mat *ᵥ U.ofLp + J_matᵀ *ᵥ lam_vec.ofLp - H_vec.ofLp =
        (B_mat *ᵥ U.ofLp - H_vec.ofLp) + J_matᵀ *ᵥ lam_vec.ofLp := by ext i; simp; ring
    have hlam_term : J_mat *ᵥ (D_mat⁻¹ *ᵥ (J_matᵀ *ᵥ lam_vec.ofLp)) =
        (J_mat * D_mat⁻¹ * J_matᵀ) *ᵥ lam_vec.ofLp := by
      calc J_mat *ᵥ (D_mat⁻¹ *ᵥ (J_matᵀ *ᵥ lam_vec.ofLp))
          = (J_mat * D_mat⁻¹) *ᵥ (J_matᵀ *ᵥ lam_vec.ofLp) := Matrix.mulVec_mulVec _ _ _
        _ = (J_mat * D_mat⁻¹ * J_matᵀ) *ᵥ lam_vec.ofLp := Matrix.mulVec_mulVec _ _ _
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, hlam_term]
    ext i; simp; ring
  constructor
  · rintro ⟨hEL, hJ⟩
    have hJ' := hJ_mul_qDDot (hqDDot_of_EL hEL)
    rw [hJ'] at hJ
    have hlam : (J_mat * D_mat⁻¹ * J_matᵀ) *ᵥ lam_vec.ofLp =
        -(J_mat *ᵥ (D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp - H_vec.ofLp)) + JDot_mat *ᵥ qDot.ofLp) :=
      eq_neg_of_add_eq_zero_left hJ
    refine ⟨?_, hEL_iff.mp hEL⟩
    calc lam_vec.ofLp = (1 : Matrix (Fin nc) (Fin nc) ℝ) *ᵥ lam_vec.ofLp :=
          (Matrix.one_mulVec _).symm
      _ = ((J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ * (J_mat * D_mat⁻¹ * J_matᵀ)) *ᵥ lam_vec.ofLp := by
          rw [hinvJDJ_left]
      _ = (J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ *ᵥ ((J_mat * D_mat⁻¹ * J_matᵀ) *ᵥ lam_vec.ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = -((J_mat * D_mat⁻¹ * J_matᵀ)⁻¹ *ᵥ
          (J_mat *ᵥ (D_mat⁻¹ *ᵥ (B_mat *ᵥ U.ofLp - H_vec.ofLp)) + JDot_mat *ᵥ qDot.ofLp)) := by
          rw [hlam, Matrix.mulVec_neg]
  · rintro ⟨hlam, hRhs⟩
    have hEL := hEL_iff.mpr hRhs
    refine ⟨hEL, ?_⟩
    rw [hJ_mul_qDDot (hqDDot_of_EL hEL), hlam, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      hinvJDJ_right, Matrix.one_mulVec, neg_add_cancel]

/-- Projection $P : \mathbb{R}^{36} \to \mathbb{R}^3$ extracting the planar body position
$(\xi, \eta)$ and yaw angle $\psi$ from the full quadruped state $X \in \mathbb{R}^{36}$. -/
def quadrupedProjection (X : EuclideanSpace ℝ (Fin 36)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![X 0, X 1, X 2]

theorem quadrupedProjection_def :
    quadrupedProjection =
      fun X : EuclideanSpace ℝ (Fin 36) ↦ WithLp.toLp 2 ![X 0, X 1, X 2] :=
  rfl

@[simp]
theorem quadrupedProjection_apply (X : EuclideanSpace ℝ (Fin 36)) :
    quadrupedProjection X = WithLp.toLp 2 ![X 0, X 1, X 2] :=
  rfl

/-- The linear coordinate projection $P : \mathbb{R}^{36} \to \mathbb{R}^3$ is $C^1$. -/
theorem contDiff_quadrupedProjection : ContDiff ℝ 1 quadrupedProjection := by
  let P_clm : EuclideanSpace ℝ (Fin 36) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := quadrupedProjection
        map_add' := fun X Y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r X ↦ by ext i; fin_cases i <;> simp }
  change ContDiff ℝ 1 P_clm
  exact P_clm.contDiff

/-- When the projected full-order velocity matches an actual speed `v_a` and yaw rate `ω_a` at
heading `X 2`, the squared norm of the ROM discrepancy against the unicycle model equals
`(v_a - u 0) ^ 2 + (ω_a - u 1) ^ 2`. -/
theorem quadruped_unicycle_discrepancy_norm_sq
    (F : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 36))
    (G : EuclideanSpace ℝ (Fin 36) → Matrix (Fin 36) (Fin 12) ℝ)
    (K : EuclideanSpace ℝ (Fin 36) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 12))
    (X : EuclideanSpace ℝ (Fin 36)) (u : EuclideanSpace ℝ (Fin 2)) (v_a ω_a : ℝ)
    (hproj : fderiv ℝ quadrupedProjection X (controlAffineRhs F G X (K X u)) =
      WithLp.toLp 2 ![v_a * Real.cos (X 2), v_a * Real.sin (X 2), ω_a]) :
    ‖romDiscrepancy F G unicycleDrift unicycleInputMatrix quadrupedProjection K X u‖ ^ 2 =
      (v_a - u 0) ^ 2 + (ω_a - u 1) ^ 2 := by
  have hcoords := unicycleRhs_coords (quadrupedProjection X) u
  have hψ : quadrupedProjection X 2 = X 2 := rfl
  rw [hψ] at hcoords
  rw [romDiscrepancy_apply, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, hproj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, hcoords.1, hcoords.2.1, hcoords.2.2,
    Real.norm_eq_abs, sq_abs]
  linear_combination (v_a - u 0) ^ 2 * Real.cos_sq_add_sin_sq (X 2)

end QuadrupedExample

section NonDegenerateWitness

private def witnessP (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![X 0, X 1]

private def witnessPCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := witnessP
      map_add' := fun X Y ↦ by ext i; fin_cases i <;> simp [witnessP]
      map_smul' := fun r X ↦ by ext i; fin_cases i <;> simp [witnessP] }

private def witnessF (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(X 2 - 1) / 4, -(X 2 - 1) / 4, -(X 2 - 1)]

private def witnessG (_ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ := 1

private def witnessK (_ : EuclideanSpace ℝ (Fin 3)) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) := 0

private def witnessU : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∀ i, u i ∈ Set.Icc (-5) 5}

private def witnessRomCtrl (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![max (-5) (min 5 (-2 * x 0)), max (-5) (min 5 (-2 * x 1))]

private def witnessRomDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := -x

private def witnessRomInput (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := 1

private def witnessH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - ‖x‖ ^ 2

private def witnessHb (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 4 : ℝ) - ‖x‖ ^ 2

private def witnessBackupFlow (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-θ) • x

private def witnessTraj (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.exp (-t), (1 / 4 : ℝ) * Real.exp (-t), 1 + Real.exp (-t)]

private lemma convex_witnessU : Convex ℝ witnessU := by
  have hEq : witnessU =
      ⋂ i : Fin 2, {u : EuclideanSpace ℝ (Fin 2) | u i ∈ Set.Icc (-5) 5} := by
    ext u
    simp [witnessU]
  rw [hEq]
  exact convex_iInter fun i ↦
    (convex_Icc (-5 : ℝ) 5).linear_preimage (EuclideanSpace.proj i).toLinearMap

private lemma isBounded_witnessU : Bornology.IsBounded witnessU := by
  refine isBounded_iff_forall_norm_le.mpr ⟨10, fun u hu ↦ ?_⟩
  have h0 : |u 0| ≤ 5 := abs_le.mpr (hu 0)
  have h1 : |u 1| ≤ 5 := abs_le.mpr (hu 1)
  have hsq : ‖u‖ ^ 2 ≤ 10 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0sq : (u 0) ^ 2 ≤ 25 := by nlinarith [abs_nonneg (u 0), sq_abs (u 0)]
    have h1sq : (u 1) ^ 2 ≤ 25 := by nlinarith [abs_nonneg (u 1), sq_abs (u 1)]
    linarith
  nlinarith [norm_nonneg u]

private lemma witnessU_ne_univ : witnessU ≠ Set.univ := by
  intro h
  have hmem : WithLp.toLp 2 ![6, 0] ∈ witnessU := h ▸ Set.mem_univ _
  have h0 := hmem 0
  simp at h0
  norm_num at h0

private lemma witnessRomCtrl_mem_U (x : EuclideanSpace ℝ (Fin 2)) :
    witnessRomCtrl x ∈ witnessU := by
  intro i
  fin_cases i <;>
    simp only [witnessRomCtrl, WithLp.ofLp_toLp, Set.mem_Icc] <;>
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma witnessRomCtrl_locallyLipschitz : LocallyLipschitz witnessRomCtrl := by
  have hle : ∀ u v : ℝ, max (-5 : ℝ) (min 5 u) - max (-5 : ℝ) (min 5 v) ≤ |u - v| := by
    intro u v
    have hmin : min (5 : ℝ) u ≤ min 5 v + |u - v| :=
      sub_le_iff_le_add.mp (le_min
        (by linarith [min_le_left (5 : ℝ) u, abs_nonneg (u - v)])
        (by linarith [min_le_right (5 : ℝ) u, le_abs_self (u - v)]))
    exact sub_le_iff_le_add.mpr (max_le
      (by linarith [le_max_left (-5 : ℝ) (min 5 v), abs_nonneg (u - v)])
      (by linarith [le_max_right (-5 : ℝ) (min 5 v)]))
  have hsat : ∀ a b : ℝ,
      |max (-5 : ℝ) (min 5 (-2 * a)) - max (-5 : ℝ) (min 5 (-2 * b))| ≤
        2 * |a - b| := by
    intro a b
    have h1 :
        |max (-5 : ℝ) (min 5 (-2 * a)) - max (-5 : ℝ) (min 5 (-2 * b))| ≤
          |-2 * a - -2 * b| :=
      abs_sub_le_iff.mpr ⟨hle _ _, by rw [abs_sub_comm]; exact hle _ _⟩
    have h2 : |-2 * a - -2 * b| = 2 * |a - b| := by
      rw [show -2 * a - -2 * b = (-2 : ℝ) * (a - b) by ring, abs_mul]
      norm_num
    exact h1.trans_eq h2
  have hlip : LipschitzWith 2 witnessRomCtrl := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖witnessRomCtrl x - witnessRomCtrl y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        witnessRomCtrl, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 :
          (max (-5 : ℝ) (min 5 (-2 * x 0)) - max (-5 : ℝ) (min 5 (-2 * y 0))) ^ 2 ≤
            4 * (x 0 - y 0) ^ 2 := by
        have hpow := pow_le_pow_left₀ (abs_nonneg _) (hsat (x 0) (y 0)) 2
        rw [mul_pow, sq_abs, sq_abs] at hpow
        linarith
      have h1 :
          (max (-5 : ℝ) (min 5 (-2 * x 1)) - max (-5 : ℝ) (min 5 (-2 * y 1))) ^ 2 ≤
            4 * (x 1 - y 1) ^ 2 := by
        have hpow := pow_le_pow_left₀ (abs_nonneg _) (hsat (x 1) (y 1)) 2
        rw [mul_pow, sq_abs, sq_abs] at hpow
        linarith
      linarith
    have hnorm : ‖witnessRomCtrl x - witnessRomCtrl y‖ ≤ 2 * ‖x - y‖ := by
      nlinarith [norm_nonneg (witnessRomCtrl x - witnessRomCtrl y), norm_nonneg (x - y)]
    simpa using hnorm
  exact hlip.locallyLipschitz

private lemma witnessRomCtrl_eq_neg_two_smul {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 2) :
    witnessRomCtrl x = (-2 : ℝ) • x := by
  ext i
  fin_cases i
  · have hi : |x 0| ≤ 2 :=
      (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hi
    have hmin : min (5 : ℝ) (-(2 * x 0)) = -(2 * x 0) := min_eq_right (by linarith)
    have hmax : max (-5 : ℝ) (min 5 (-(2 * x 0))) = -(2 * x 0) := by
      rw [hmin]; exact max_eq_right (by linarith)
    simp [witnessRomCtrl, hmax]
  · have hi : |x 1| ≤ 2 :=
      (Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans hx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hi
    have hmin : min (5 : ℝ) (-(2 * x 1)) = -(2 * x 1) := min_eq_right (by linarith)
    have hmax : max (-5 : ℝ) (min 5 (-(2 * x 1))) = -(2 * x 1) := by
      rw [hmin]; exact max_eq_right (by linarith)
    simp [witnessRomCtrl, hmax]

private lemma witnessTraj_hasDerivAt (t : ℝ) :
    HasDerivAt witnessTraj
      (fosClosedLoopField witnessF witnessG witnessK witnessRomCtrl witnessP
        (witnessTraj t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hf0 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-s))
      (-(1 / 4 : ℝ) * Real.exp (-t)) t :=
    (hexp.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
  have hf1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t :=
    (hexp.const_add 1).congr_deriv (by ring)
  have hvec : HasDerivAt witnessTraj
      (WithLp.toLp 2
        ![-(1 / 4 : ℝ) * Real.exp (-t), -(1 / 4 : ℝ) * Real.exp (-t), -Real.exp (-t)]) t := by
    rw [hasDerivAt_iff_tendsto_slope] at hf0 hf1 ⊢
    rw [Metric.tendsto_nhds] at hf0 hf1 ⊢
    intro ε hε
    filter_upwards [hf0 (ε / 3) (by positivity), hf1 (ε / 3) (by positivity)] with s h0 h1
    rw [dist_eq_norm, Real.norm_eq_abs] at h0 h1
    rw [dist_eq_norm]
    set u := slope witnessTraj t s -
      WithLp.toLp 2
        ![-(1 / 4 : ℝ) * Real.exp (-t), -(1 / 4 : ℝ) * Real.exp (-t), -Real.exp (-t)]
    set a := slope (fun τ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-τ)) t s -
      -(1 / 4 : ℝ) * Real.exp (-t)
    set b := slope (fun τ : ℝ ↦ 1 + Real.exp (-τ)) t s - -Real.exp (-t)
    have hsq : ‖u‖ ^ 2 = a ^ 2 + a ^ 2 + b ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, a, b, witnessTraj, Fin.sum_univ_three, slope_def_module,
        PiLp.sub_apply, smul_eq_mul]
    have hab : a ^ 2 + a ^ 2 + b ^ 2 < ε ^ 2 := by
      have ha2 : a ^ 2 ≤ |a| ^ 2 := by rw [sq_abs]
      have hb2 : b ^ 2 ≤ |b| ^ 2 := by rw [sq_abs]
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hu_sq : ‖u‖ ^ 2 < ε ^ 2 := hsq ▸ hab
    nlinarith [norm_nonneg u]
  have h2 : fosClosedLoopField witnessF witnessG witnessK witnessRomCtrl witnessP
      (witnessTraj t) =
      WithLp.toLp 2
        ![-(1 / 4 : ℝ) * Real.exp (-t), -(1 / 4 : ℝ) * Real.exp (-t), -Real.exp (-t)] := by
    ext i
    fin_cases i <;>
      simp [witnessF, witnessG, witnessK, witnessTraj] <;>
      ring
  rwa [h2]

private lemma witnessTraj_isGlobalForwardODESol :
    ODE.IsGlobalForwardODESol
      (fosClosedLoopField witnessF witnessG witnessK witnessRomCtrl witnessP)
      Set.univ (witnessTraj 0) witnessTraj :=
  ODE.isGlobalForwardODESol_iff.mpr
    ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ (witnessTraj_hasDerivAt t).hasDerivWithinAt⟩

private lemma witness_discrepancy_eq {t : ℝ} (ht : 0 ≤ t) :
    romDiscrepancy witnessF witnessG witnessRomDrift witnessRomInput witnessP witnessK
      (witnessTraj t) (witnessRomCtrl (witnessP (witnessTraj t))) =
      WithLp.toLp 2 ![(1 / 2 : ℝ) * Real.exp (-t), (1 / 2 : ℝ) * Real.exp (-t)] := by
  have hexp_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_sq : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith
  have hPx_norm : ‖witnessP (witnessTraj t)‖ ≤ 2 := by
    have hsq : ‖witnessP (witnessTraj t)‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, witnessP, witnessTraj, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (witnessP (witnessTraj t))]
  have hctrl := witnessRomCtrl_eq_neg_two_smul hPx_norm
  have hP : fderiv ℝ witnessP (witnessTraj t) = witnessPCLM := witnessPCLM.hasFDerivAt.fderiv
  rw [romDiscrepancy_apply, hP, hctrl]
  ext i
  fin_cases i <;>
    simp [witnessPCLM, witnessP, witnessF, witnessG, witnessK,
      witnessRomDrift, witnessRomInput, witnessTraj] <;>
    ring

private lemma hasFDerivAt_quadBarrier_flow (c θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖witnessBackupFlow θ y‖ ^ 2)
      ((-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖witnessBackupFlow θ y‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - Real.exp (-θ) ^ 2 * ‖y‖ ^ 2) := by
    ext y
    simp [witnessBackupFlow, norm_smul, Real.norm_eq_abs, mul_pow]
  rw [hfun]
  refine ((hasFDerivAt_const c x).sub
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (Real.exp (-θ) ^ 2))).congr_fderiv ?_
  ext v
  simp [innerSL_apply_apply]
  ring

private lemma fderiv_quadBarrier_ne_zero {c : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hx : c - ‖x‖ ^ 2 = 0) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2) x ≠ 0 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2)
      ((-(2 * Real.exp (-0) ^ 2)) • innerSL ℝ x) x := by
    convert hasFDerivAt_quadBarrier_flow c 0 x using 2
    simp [witnessBackupFlow]
  intro hzero
  rw [hfd.fderiv] at hzero
  have h1 := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L x) hzero
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    zero_apply, smul_eq_mul, neg_zero, Real.exp_zero, one_pow, mul_one] at h1
  nlinarith

open scoped Matrix.Norms.Elementwise in
private lemma witness_isBackupData :
    IsBackupData witnessRomDrift witnessRomInput witnessU
      witnessH witnessHb (fun _ ↦ 0) witnessBackupFlow := by
  refine
    { reg_h := ⟨contDiff_const.sub (contDiff_norm_sq ℝ),
        fun _ hx ↦ fderiv_quadBarrier_ne_zero zero_lt_one hx⟩
      reg_hb := ⟨contDiff_const.sub (contDiff_norm_sq ℝ),
        fun _ hx ↦ fderiv_quadBarrier_ne_zero (by norm_num) hx⟩
      subset_safe := fun x hx ↦ by
        simp only [mem_superlevelSet_iff, witnessHb, witnessH] at hx ⊢; linarith
      lip_f := (LipschitzWith.id.neg).locallyLipschitz
      lip_g := (LipschitzWith.const (1 : Matrix (Fin 2) (Fin 2) ℝ)).locallyLipschitz
      lip_kb := (LipschitzWith.const 0).locallyLipschitz
      kb_mem_U := fun _ _ i ↦ by simp
      flow_sol := fun x₀ ↦
        ⟨by simp [witnessBackupFlow], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
      backup_inv := fun x hx θ hθ ↦ ?_ }
  · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine ((hexp.smul_const x₀).congr_deriv ?_).hasDerivWithinAt
    simp [closedLoopField_apply, controlAffineRhs_apply, witnessRomDrift, witnessBackupFlow,
      neg_smul]
  · simp only [mem_superlevelSet_iff, witnessHb, witnessBackupFlow, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hx ⊢
    have he1 : 0 ≤ Real.exp (-θ) := Real.exp_nonneg _
    have he2 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he_sq : Real.exp (-θ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖x‖]

private lemma witness_hk_robust :
    ∀ x ∈ robustBackupNeighborhood witnessH witnessHb witnessBackupFlow 1 1 1 1 1 1,
      (∀ θ ∈ Icc (0 : ℝ) 1,
        -(1 * witnessH (witnessBackupFlow θ x)) +
          1 * ‖fderiv ℝ (fun y ↦ witnessH (witnessBackupFlow θ y)) x‖ ^ 2 ≤
          composedHDot witnessH witnessRomDrift witnessRomInput witnessBackupFlow θ x
            (witnessRomCtrl x)) ∧
      -(1 * witnessHb (witnessBackupFlow 1 x)) +
        1 * ‖fderiv ℝ (fun y ↦ witnessHb (witnessBackupFlow 1 y)) x‖ ^ 2 ≤
        composedHDot witnessHb witnessRomDrift witnessRomInput witnessBackupFlow 1 x
          (witnessRomCtrl x) := by
  intro x hx
  rw [mem_robustBackupNeighborhood_iff] at hx
  have hx0_mem := hx.1 0 ⟨le_rfl, zero_le_one⟩
  simp only [witnessBackupFlow, neg_zero, Real.exp_zero, one_smul, witnessH] at hx0_mem
  have hx_norm : ‖x‖ ≤ 2 := by
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by linarith
    nlinarith [norm_nonneg x]
  have hrhs : controlAffineRhs witnessRomDrift witnessRomInput x (witnessRomCtrl x) =
      (-3 : ℝ) • x := by
    rw [witnessRomCtrl_eq_neg_two_smul hx_norm]
    ext i
    fin_cases i <;> simp [witnessRomDrift, witnessRomInput] <;> ring
  have hineq : ∀ (c θ : ℝ), 0 ≤ c → 0 ≤ θ →
      -(1 * (c - ‖witnessBackupFlow θ x‖ ^ 2)) +
        1 * ‖fderiv ℝ (fun y ↦ c - ‖witnessBackupFlow θ y‖ ^ 2) x‖ ^ 2 ≤
        fderiv ℝ (fun y ↦ c - ‖witnessBackupFlow θ y‖ ^ 2) x
          (controlAffineRhs witnessRomDrift witnessRomInput x (witnessRomCtrl x)) := by
    intro c θ hc hθ
    rw [(hasFDerivAt_quadBarrier_flow c θ x).fderiv]
    have hL_norm : ‖(-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x‖ ≤
        2 * Real.exp (-θ) ^ 2 * ‖x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hpos : (0 : ℝ) < 2 * Real.exp (-θ) ^ 2 := by positivity
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hpos]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) hpos.le).trans_eq (by ring)
    have hnorm_sq : ‖(-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x‖ ^ 2 ≤
        4 * Real.exp (-θ) ^ 4 * ‖x‖ ^ 2 := by
      have hpow : ‖(-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x‖ ^ 2 ≤
          (2 * Real.exp (-θ) ^ 2 * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
      exact hpow.trans_eq (by ring)
    have hval : ((-(2 * Real.exp (-θ) ^ 2)) • innerSL ℝ x)
        (controlAffineRhs witnessRomDrift witnessRomInput x (witnessRomCtrl x)) =
        6 * Real.exp (-θ) ^ 2 * ‖x‖ ^ 2 := by
      rw [hrhs]
      simp only [smul_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, smul_eq_mul]
      ring
    have hflow_sq : ‖witnessBackupFlow θ x‖ ^ 2 = Real.exp (-θ) ^ 2 * ‖x‖ ^ 2 := by
      simp [witnessBackupFlow, norm_smul, Real.norm_eq_abs, mul_pow]
    have he1 : 0 ≤ Real.exp (-θ) := Real.exp_nonneg _
    have he2 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he_sq : Real.exp (-θ) ^ 2 ≤ 1 := by nlinarith
    have he4 : Real.exp (-θ) ^ 4 ≤ Real.exp (-θ) ^ 2 := by nlinarith [sq_nonneg (Real.exp (-θ))]
    rw [hval, hflow_sq]
    nlinarith [sq_nonneg (Real.exp (-θ)), sq_nonneg ‖x‖]
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · simpa only [witnessH, composedHDot_apply] using hineq 1 θ zero_le_one hθ.1
  · simpa only [witnessHb, composedHDot_apply] using hineq (1 / 4 : ℝ) 1 (by norm_num) zero_le_one

/-- Non-degenerate joint-satisfiability witness: there exist a 3D full-order system ($N = 3$,
$M = 3$), a 2D reduced-order model ($n = 2$, $m = 2$), valid backup data (`IsBackupData`) on
$\mathcal{U} = [-5, 5]^2 \ne \mathbb{R}^2$, a locally Lipschitz controller $k : \mathbb{R}^2 \to
\mathcal{U}$, positive parameters ($T = 1$, $A = 1$, $B = 1$, $\lambda = 2$, $\gamma =
\gamma_{\rm b} = 1$, $\sigma = \sigma_{\rm b} = 1$), and a global closed-loop trajectory $X(t) =
(\frac{1}{4}\mathrm{e}^{-t}, \frac{1}{4}\mathrm{e}^{-t}, 1 + \mathrm{e}^{-t})$ with non-constant
$P(X(t)) = (\frac{1}{4}\mathrm{e}^{-t}, \frac{1}{4}\mathrm{e}^{-t}) \ne 0$ and $d(t) =
(\frac{1}{2}\mathrm{e}^{-t}, \frac{1}{2}\mathrm{e}^{-t}) \ne 0$ satisfying all joint hypotheses of
`issf_backup_safety` (including flow-sensitivity continuity and Jacobian bijectivity, with $C^1$
backup closed-loop field $f_{\rm b}$ used via `issf_backup_safety_of_contDiffFlow` in the proof)
and $X(t) \in \mathcal{C}_{\rm d}(t)$ (`issfTrackingSafeSet`) for all $t \ge 0$. -/
theorem exists_nontrivial_issf_fos_rom_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
      (h h_b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (φ_b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (X : ℝ → EuclideanSpace ℝ (Fin 3))
      (T A B lam sigma sigma_b gamma gamma_b : ℝ),
      0 < T ∧ 0 < A ∧ 0 < B ∧ 0 < sigma ∧ 0 < sigma_b ∧
      0 < gamma ∧ 0 < gamma_b ∧ gamma < lam ∧ gamma_b < lam ∧
      Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u i ∈ Set.Icc (-5) 5} ∧
      Bornology.IsBounded {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u i ∈ Set.Icc (-5) 5} ∧
      {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u i ∈ Set.Icc (-5) 5} ≠ Set.univ ∧
      IsBackupData f g {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u i ∈ Set.Icc (-5) 5}
        h h_b (fun _ ↦ 0) φ_b ∧
      ContDiff ℝ 1 P ∧
      ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x ↦ φ_b θ x)) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
        (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) T, ∀ x, Function.Bijective (fderiv ℝ (fun y ↦ φ_b θ y) x)) ∧
      LocallyLipschitz k ∧
      (∀ x, k x ∈ {u : EuclideanSpace ℝ (Fin 2) | ∀ i, u i ∈ Set.Icc (-5) 5}) ∧
      (∀ x ∈ robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b,
        (∀ θ ∈ Icc (0 : ℝ) T,
          -(gamma * h (φ_b θ x)) + sigma * ‖fderiv ℝ (fun y ↦ h (φ_b θ y)) x‖ ^ 2 ≤
            composedHDot h f g φ_b θ x (k x)) ∧
        -(gamma_b * h_b (φ_b T x)) + sigma_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 ≤
          composedHDot h_b f g φ_b T x (k x)) ∧
      ODE.IsGlobalForwardODESol (fosClosedLoopField F G K k P) Set.univ (X 0) X ∧
      ISSTrackingBound A B lam (fun t ↦ romDiscrepancy F G f g P K (X t) (k (P (X t)))) ∧
      (∀ t ≥ (0 : ℝ),
        X t ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t ∧
        X t ≠ 0 ∧
        P (X t) ≠ 0 ∧
        romDiscrepancy F G f g P K (X t) (k (P (X t))) ≠ 0) := by
  refine ⟨witnessF, witnessG, witnessK, witnessRomCtrl, witnessRomDrift, witnessRomInput,
    witnessP, witnessH, witnessHb, witnessBackupFlow, witnessTraj,
    1, 1, 1, 2, 1, 1, 1, 1, ?_⟩
  have hP_smooth : ContDiff ℝ 1 witnessP := witnessPCLM.contDiff
  have hfb_c1 :
      ContDiff ℝ 1 (closedLoopField witnessRomDrift witnessRomInput (fun _ ↦ 0)) := by
    rw [show closedLoopField witnessRomDrift witnessRomInput (fun _ ↦ 0) = fun x ↦ -x by
      ext x
      simp [closedLoopField_apply, controlAffineRhs_apply, witnessRomDrift]]
    exact contDiff_id.neg
  have hφ_cont : ContinuousOn (Function.uncurry witnessBackupFlow) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((Real.continuous_exp.comp continuous_neg).fst'.smul continuous_snd).continuousOn
  have hfd_h_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun y ↦ witnessH (witnessBackupFlow p.1 y)) p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hfd_eq :
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun y ↦ witnessH (witnessBackupFlow p.1 y)) p.2) =
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            (-(2 * Real.exp (-p.1) ^ 2)) • innerSL ℝ p.2) := by
      ext p v
      simp only [witnessH]
      rw [(hasFDerivAt_quadBarrier_flow 1 p.1 p.2).fderiv]
    rw [hfd_eq]
    refine Continuous.continuousOn ?_
    exact ((((Real.continuous_exp.comp continuous_neg).pow 2).const_mul 2).neg.comp
      continuous_fst).smul ((innerSL ℝ).continuous.comp continuous_snd)
  have hφ_bij : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
      Function.Bijective (fderiv ℝ (fun y ↦ witnessBackupFlow θ y) x) := by
    intro θ _ x
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Real.exp (-θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hL : fderiv ℝ (fun y ↦ witnessBackupFlow θ y) x = L := L.hasFDerivAt.fderiv
    rw [hL]
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ⟨Real.exp θ • z, ?_⟩⟩
    · have hy' := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.exp θ • w) hy
      simpa [L, smul_smul, ← Real.exp_add] using hy'
    · simp [L, smul_smul, ← Real.exp_add]
  have hd_bnd : ISSTrackingBound 1 1 2
      (fun t ↦ romDiscrepancy witnessF witnessG witnessRomDrift witnessRomInput
        witnessP witnessK (witnessTraj t) (witnessRomCtrl (witnessP (witnessTraj t)))) := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    dsimp only
    rw [witness_discrepancy_eq ht, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hexp_eq : Real.exp ((2 : ℕ) * -t) = Real.exp (-2 * t) := by push_cast; ring_nf
    rw [mul_pow, ← Real.exp_nat_mul, hexp_eq]
    linarith [(Real.exp_pos (-2 * t)).le]
  have hX₀ :
      witnessTraj 0 ∈
        issfTrackingSafeSet witnessH witnessHb witnessBackupFlow witnessP 1 1 1 2 1 1 1 1 0 := by
    have hflow_norm_sq : ∀ θ ∈ Icc (0 : ℝ) 1,
        ‖witnessBackupFlow θ (witnessP (witnessTraj 0))‖ ^ 2 ≤ 1 / 8 := by
      intro θ hθ
      have heθ : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
      have heθ_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hθ.1])
      have hsq_eq : ‖witnessBackupFlow θ (witnessP (witnessTraj 0))‖ ^ 2 =
          (1 / 8 : ℝ) * Real.exp (-θ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, witnessBackupFlow, witnessP, witnessTraj,
          PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, Real.norm_eq_abs, sq_abs, neg_zero, Real.exp_zero, mul_one]
        ring
      rw [hsq_eq]
      nlinarith
    rw [mem_issfTrackingSafeSet_iff]
    refine ⟨fun θ hθ ↦ ?_, ?_⟩
    · have hsq := hflow_norm_sq θ hθ
      simp only [issfTrackingBarrier_apply, witnessH, mul_zero, Real.exp_zero]
      linarith
    · have hsq := hflow_norm_sq 1 ⟨zero_le_one, le_rfl⟩
      simp only [issfTrackingBarrier_apply, witnessHb, mul_zero, Real.exp_zero]
      linarith
  have hsafe : ∀ t ≥ (0 : ℝ),
      witnessTraj t ∈
        issfTrackingSafeSet witnessH witnessHb witnessBackupFlow witnessP 1 1 1 2 1 1 1 1 t :=
    issf_backup_safety_of_contDiffFlow witness_isBackupData hfb_c1 zero_le_one
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      witnessRomCtrl_locallyLipschitz witness_hk_robust hP_smooth
      witnessTraj_isGlobalForwardODESol hd_bnd hX₀
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    convex_witnessU, isBounded_witnessU, witnessU_ne_univ,
    witness_isBackupData, hP_smooth, hφ_cont,
    fun θ _ ↦ contDiff_id.const_smul (Real.exp (-θ)),
    hfd_h_cont, hφ_bij, witnessRomCtrl_locallyLipschitz,
    witnessRomCtrl_mem_U, witness_hk_robust, witnessTraj_isGlobalForwardODESol, hd_bnd, ?_⟩
  intro t ht
  have hne0 : ∀ {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (i : Fin m), z i ≠ 0 → z ≠ 0 :=
    fun z i hi hz ↦ hi (by rw [hz]; simp)
  refine ⟨hsafe t ht, ?_, ?_, ?_⟩
  · exact hne0 _ 2 (by simp [witnessTraj]; linarith [Real.exp_pos (-t)])
  · exact hne0 _ 0 (by simp [witnessP, witnessTraj])
  · exact hne0 _ 0 (by rw [witness_discrepancy_eq ht]; simp)

end NonDegenerateWitness

end Papers.arxiv_2303_03247
