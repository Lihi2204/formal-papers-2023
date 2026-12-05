module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivesh Kumar, Andreas Mueller, Patrick
   Wensing, Frank Kirchner, "Towards Continuous Time Finite Horizon LQR Control in SE(3)",
   arXiv:2307.14164 (v1), https://arxiv.org/abs/2307.14164. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_14164.DifferentialDexpAnalytic

/-!
# Geometric Linearization of Equations of Motion of Floating-Base Rigid Bodies in `SE(3)`

Formalizes Section III (`\label{sec_geom_lin_eom}`, lines 327–421) of Shivesh Kumar, Andreas
Mueller, Patrick Wensing, and Frank Kirchner, *"Towards Continuous Time Finite Horizon LQR
Control in SE(3)"* (`arXiv:2307.14164v1`):

1. **Equations of motion of a free-floating single rigid body** (Section III.A, Equations (14)–(16),
   `\label{eqn_eom_rigid_body}`, (15), and `\label{eqn_fdyn}`, lines 331–354):
   `6 × 6` block-diagonal mass-inertia matrix `massInertiaMatrix I_b m`, its symmetry and positive
   definiteness (`posDef_massInertiaMatrix`) whenever `I_b.PosDef` and `0 < m`,
   Coriolis/gyroscopic wrench `coriolisWrench M V = (ad_V)ᵀ M V` and its power-orthogonality
   `V ⬝ᵥ coriolisWrench M V = 0`, inverse dynamics `rigidBodyEOM`, forward dynamics
   `forwardDynamics`, and their equivalence `W = rigidBodyEOM M V dV ↔ dV = forwardDynamics M V W`.
2. **Dynamics in 12D state-space representation** (Section III.B, Equation (17),
   `\label{eqn_dyn_1st_order_ode}`, lines 355–374):
   12-dimensional state vector `x = (S, V) ∈ ℝ¹²` (`StateIdx := ScrewIdx ⊕ ScrewIdx`), first-order
   state-space ODE vector field `stateDynamics M x W`, and equivalence with the coupled kinematic
   reconstruction and forward-dynamics system.
3. **Tensor-free geometric linearization of the state-space dynamics** (Section III.C, Equations
   (18)–(20), `\label{eqn_mat_A}`, and `\label{eqn_mat_B}`, lines 376–421):
   standard basis vectors `screwBasis`, column-assembled top-left kinematic block
   `dexpInvLinearizationBlockPaper` (and chain-rule signed `dexpInvLinearizationBlock`),
   tensor-elimination identity
   `dexpInvLinearizationBlockPaper S V *ᵥ δS = dDexpInvSE3 (-S) δS *ᵥ V`,
   column-assembled Coriolis Jacobian `coriolisJacobian M V`, exact quadratic expansion and
   directional derivative of `V ↦ (ad_V)ᵀ M V` and `V ↦ forwardDynamics M V W`, `12 × 12` state
   Jacobian matrices `stateJacobianMatrixPaper` and `stateJacobianMatrix`, `12 × 6` input Jacobian
   matrix `stateInputMatrix`, and linearized state-space dynamics `A x + B W`.

## Main declarations

- `Papers.«arxiv-2307.14164».massInertiaMatrix`,
  `Papers.«arxiv-2307.14164».isSymm_massInertiaMatrix`,
  `Papers.«arxiv-2307.14164».posDef_massInertiaMatrix`,
  `Papers.«arxiv-2307.14164».coriolisWrench`,
  `Papers.«arxiv-2307.14164».dotProduct_coriolisWrench_self`,
  `Papers.«arxiv-2307.14164».rigidBodyEOM`,
  `Papers.«arxiv-2307.14164».forwardDynamics`,
  `Papers.«arxiv-2307.14164».rigidBodyEOM_eq_iff_forwardDynamics`,
  `Papers.«arxiv-2307.14164».rigidBodyEOM_eq_iff_forwardDynamics_of_posDef`.
- `Papers.«arxiv-2307.14164».StateIdx`, `Papers.«arxiv-2307.14164».stateScrew`,
  `Papers.«arxiv-2307.14164».stateTwist`, `Papers.«arxiv-2307.14164».stateVec`,
  `Papers.«arxiv-2307.14164».stateDynamics`,
  `Papers.«arxiv-2307.14164».stateDynamics_eq_iff`.
- `Papers.«arxiv-2307.14164».screwBasis`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlock`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_mulVec`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlock_mulVec`,
  `Papers.«arxiv-2307.14164».hasDerivAt_localReconstructionCoordDeriv_line`,
  `Papers.«arxiv-2307.14164».coriolisColumnMatrix`,
  `Papers.«arxiv-2307.14164».coriolisJacobian`,
  `Papers.«arxiv-2307.14164».coriolisJacobian_mulVec`,
  `Papers.«arxiv-2307.14164».coriolisWrench_add`,
  `Papers.«arxiv-2307.14164».hasDerivAt_coriolisWrench_line`,
  `Papers.«arxiv-2307.14164».hasDerivAt_forwardDynamics_twist_line`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrix`,
  `Papers.«arxiv-2307.14164».hasDerivAt_stateDynamics_state_line`,
  `Papers.«arxiv-2307.14164».stateInputMatrix`,
  `Papers.«arxiv-2307.14164».stateDynamics_add_wrench`,
  `Papers.«arxiv-2307.14164».linearizedStateDynamics`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_sign_counterexample`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper_bottomRight_sign_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.14164v1`), Section III
(`\label{sec_geom_lin_eom}`):
- Equations (14)–(16), `\label{eqn_eom_rigid_body}`, `\label{eqn_fdyn}` (main.tex:334–353):
  `Papers.«arxiv-2307.14164».massInertiaMatrix`,
  `Papers.«arxiv-2307.14164».posDef_massInertiaMatrix`,
  `Papers.«arxiv-2307.14164».coriolisWrench`,
  `Papers.«arxiv-2307.14164».rigidBodyEOM`,
  `Papers.«arxiv-2307.14164».forwardDynamics`,
  `Papers.«arxiv-2307.14164».rigidBodyEOM_eq_iff_forwardDynamics`.
- Equation (17), `\label{eqn_dyn_1st_order_ode}` (main.tex:357–373):
  `Papers.«arxiv-2307.14164».StateIdx`, `Papers.«arxiv-2307.14164».stateDynamics`,
  `Papers.«arxiv-2307.14164».stateDynamics_eq_iff`.
- Equations (18)–(20), `\label{eqn_mat_A}`, `\label{eqn_mat_B}`, and lines 393–410
  (main.tex:378–421):
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlock`,
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_mulVec`,
  `Papers.«arxiv-2307.14164».hasDerivAt_localReconstructionCoordDeriv_line`,
  `Papers.«arxiv-2307.14164».coriolisJacobian`,
  `Papers.«arxiv-2307.14164».coriolisJacobian_mulVec`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrix`,
  `Papers.«arxiv-2307.14164».hasDerivAt_stateDynamics_state_line`,
  `Papers.«arxiv-2307.14164».stateInputMatrix`,
  `Papers.«arxiv-2307.14164».linearizedStateDynamics`.
-/

public section

open Matrix Finset
open scoped Matrix

namespace Papers.arxiv_2307_14164

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Aᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma sum_smul_mulVec {ι n m : Type*} [Fintype m] (s : Finset ι) (c : ι → ℝ)
    (A : ι → Matrix n m ℝ) (v : m → ℝ) :
    (∑ j ∈ s, c j • A j) *ᵥ v = ∑ j ∈ s, c j • (A j *ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mulVec, smul_mulVec, ih, Finset.sum_insert ha]

private lemma sum_smul_transpose {ι n m : Type*} (s : Finset ι) (c : ι → ℝ)
    (A : ι → Matrix n m ℝ) :
    (∑ j ∈ s, c j • A j)ᵀ = ∑ j ∈ s, c j • (A j)ᵀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, transpose_add, transpose_smul, ih, Finset.sum_insert ha]

/-! ### 1. Section III.A: Mass-Inertia Matrix and Free-Floating Rigid-Body Equations of Motion -/

/-- The `6 × 6` block-diagonal mass-inertia matrix
`\mathbf{M} = \begin{bmatrix} \mathbf{I}_b & \mathbf{0} \\ \mathbf{0} & m \mathbf{I} \end{bmatrix}`
of a free-floating single rigid body with body-fixed reference frame at the center of mass,
from Equation (15) (main.tex:339–348). -/
def massInertiaMatrix (I_b : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.fromBlocks I_b 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Definitional formula for `massInertiaMatrix`. -/
theorem massInertiaMatrix_def (I_b : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) :
    massInertiaMatrix I_b m =
      Matrix.fromBlocks I_b 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

/-- Action of `massInertiaMatrix I_b m` on a screw vector `V = (ω, v)`. -/
@[simp, grind =]
theorem massInertiaMatrix_mulVec (I_b : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (V : ScrewIdx → ℝ) :
    massInertiaMatrix I_b m *ᵥ V =
      screwVec (I_b *ᵥ rotPart V) (m • transPart V) := by
  conv_lhs => rw [← screwVec_rotPart_transPart V, screwVec_def]
  rw [massInertiaMatrix_def, Matrix.fromBlocks_mulVec, ← screwVec_def]
  simp [smul_mulVec]

/-- Symmetry of the mass-inertia matrix `\mathbf{M}` whenever the rotational inertia matrix
`\mathbf{I}_b` is symmetric. -/
theorem isSymm_massInertiaMatrix {I_b : Matrix (Fin 3) (Fin 3) ℝ} (hI : I_b.IsSymm) (m : ℝ) :
    (massInertiaMatrix I_b m).IsSymm := by
  rw [massInertiaMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hI.eq,
    Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one]

/-- Quadratic form `\mathbf{V}^T \mathbf{M} \mathbf{V} =
\bm{\omega}^T \mathbf{I}_b \bm{\omega} + m \|\mathbf{v}\|^2` of the mass-inertia matrix (twice the
rigid-body kinetic energy). -/
theorem dotProduct_massInertiaMatrix_mulVec (I_b : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ)
    (V : ScrewIdx → ℝ) :
    V ⬝ᵥ (massInertiaMatrix I_b m *ᵥ V) =
      rotPart V ⬝ᵥ (I_b *ᵥ rotPart V) + m * (transPart V ⬝ᵥ transPart V) := by
  rw [massInertiaMatrix_mulVec]
  simp [dotProduct, Fin.sum_univ_three, screwVec_def, rotPart_def, transPart_def, mulVec]
  ring

/-- The mass-inertia matrix `\mathbf{M} = \mathrm{diag}(\mathbf{I}_b, m \mathbf{I}_3)` is positive
definite (`\mathbf{M} ∈ \mathcal{P}(6)`, main.tex:338–348) whenever `\mathbf{I}_b ∈ \mathcal{P}(3)`
is positive definite and `m > 0`. -/
theorem posDef_massInertiaMatrix {I_b : Matrix (Fin 3) (Fin 3) ℝ} {m : ℝ}
    (hI : I_b.PosDef) (hm : 0 < m) :
    (massInertiaMatrix I_b m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact isSymm_massInertiaMatrix hI.isHermitian m
  · intro V hV
    change 0 < V ⬝ᵥ (massInertiaMatrix I_b m *ᵥ V)
    rw [dotProduct_massInertiaMatrix_mulVec]
    have hrot_nonneg : 0 ≤ rotPart V ⬝ᵥ (I_b *ᵥ rotPart V) := by
      simpa using hI.posSemidef.dotProduct_mulVec_nonneg (rotPart V)
    have htrans_nonneg : 0 ≤ transPart V ⬝ᵥ transPart V := by
      rw [← normSq3_def]
      exact normSq3_nonneg (transPart V)
    by_cases hrot : rotPart V = 0
    · have htrans : transPart V ≠ 0 := by
        intro ht
        apply hV
        rw [← screwVec_rotPart_transPart V, hrot, ht, screwVec_zero]
      have htrans_pos : 0 < transPart V ⬝ᵥ transPart V := by
        by_contra hle
        apply htrans
        have hsum :
            transPart V 0 * transPart V 0 + transPart V 1 * transPart V 1 +
              transPart V 2 * transPart V 2 ≤ 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hle
        ext i
        fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.zero_apply]
            nlinarith [mul_self_nonneg (transPart V 0), mul_self_nonneg (transPart V 1),
              mul_self_nonneg (transPart V 2)]
      nlinarith [mul_pos hm htrans_pos]
    · have hrot_pos : 0 < rotPart V ⬝ᵥ (I_b *ᵥ rotPart V) := by
        simpa using hI.dotProduct_mulVec_pos hrot
      nlinarith [mul_nonneg (le_of_lt hm) htrans_nonneg]

/-- Coriolis and gyroscopic wrench `\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}` appearing in
the rigid-body equation of motion (14) (`\label{eqn_eom_rigid_body}`, main.tex:335). -/
def coriolisWrench (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) : ScrewIdx → ℝ :=
  (adSE3 V)ᵀ *ᵥ (M *ᵥ V)

/-- Definitional formula for `coriolisWrench`. -/
theorem coriolisWrench_def (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    coriolisWrench M V = (adSE3 V)ᵀ *ᵥ (M *ᵥ V) := by rfl

@[simp, grind =]
lemma coriolisWrench_zero (M : Matrix ScrewIdx ScrewIdx ℝ) :
    coriolisWrench M 0 = 0 := by
  simp [coriolisWrench_def]

@[simp, grind =]
lemma coriolisWrench_smul (M : Matrix ScrewIdx ScrewIdx ℝ) (c : ℝ) (V : ScrewIdx → ℝ) :
    coriolisWrench M (c • V) = (c ^ 2) • coriolisWrench M V := by
  rw [coriolisWrench_def, coriolisWrench_def, adSE3_smul, transpose_smul, mulVec_smul,
    smul_mulVec, mulVec_smul, smul_smul, sq]

/-- Power-orthogonality of the gyroscopic wrench:
`\mathbf{V}^T (\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}) = 0` for every matrix `\mathbf{M}`
and twist `\mathbf{V} ∈ se(3)`. -/
@[simp, grind =]
theorem dotProduct_coriolisWrench_self (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    V ⬝ᵥ coriolisWrench M V = 0 := by
  rw [coriolisWrench_def, dotProduct_comm, transpose_mulVec_dotProduct, adSE3_mulVec_self,
     dotProduct_zero]

/-- Inverse-dynamics right-hand side
`\mathbf{W} = \mathbf{M} \dot{\mathbf{V}} + \mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}`
of the free-floating rigid-body equation of motion (14) (`\label{eqn_eom_rigid_body}`,
main.tex:334–337). -/
def rigidBodyEOM (M : Matrix ScrewIdx ScrewIdx ℝ) (V dV : ScrewIdx → ℝ) : ScrewIdx → ℝ :=
  M *ᵥ dV + coriolisWrench M V

/-- Definitional formula for `rigidBodyEOM`. -/
theorem rigidBodyEOM_def (M : Matrix ScrewIdx ScrewIdx ℝ) (V dV : ScrewIdx → ℝ) :
    rigidBodyEOM M V dV = M *ᵥ dV + (adSE3 V)ᵀ *ᵥ (M *ᵥ V) := by rfl

/-- Forward-dynamics acceleration map
`\dot{\mathbf{V}} = \mathbf{M}^{-1} (\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})`
from Equation (16) (`\label{eqn_fdyn}`, main.tex:349–353). -/
noncomputable def forwardDynamics (M : Matrix ScrewIdx ScrewIdx ℝ) (V W : ScrewIdx → ℝ) :
    ScrewIdx → ℝ :=
  M⁻¹ *ᵥ (W - coriolisWrench M V)

/-- Definitional formula for `forwardDynamics`. -/
theorem forwardDynamics_def (M : Matrix ScrewIdx ScrewIdx ℝ) (V W : ScrewIdx → ℝ) :
    forwardDynamics M V W = M⁻¹ *ᵥ (W - (adSE3 V)ᵀ *ᵥ (M *ᵥ V)) := by rfl

/-- Equivalence of the inverse-dynamics equation of motion (14) (`\label{eqn_eom_rigid_body}`) and
the forward-dynamics ODE (16) (`\label{eqn_fdyn}`) for any invertible mass-inertia matrix
`\mathbf{M}`. -/
theorem rigidBodyEOM_eq_iff_forwardDynamics {M : Matrix ScrewIdx ScrewIdx ℝ}
    (hM : IsUnit M.det) (V dV W : ScrewIdx → ℝ) :
    W = rigidBodyEOM M V dV ↔ dV = forwardDynamics M V W := by
  rw [rigidBodyEOM_def, forwardDynamics_def]
  constructor
  · intro hW
    have hsub : W - (adSE3 V)ᵀ *ᵥ (M *ᵥ V) = M *ᵥ dV := by
      rw [hW, add_sub_cancel_right]
    rw [hsub, mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, one_mulVec]
  · intro hdV
    rw [hdV, mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec, sub_add_cancel]

/-- Equivalence of the equation of motion (14) (`\label{eqn_eom_rigid_body}`) and forward dynamics
(16) (`\label{eqn_fdyn}`) for any positive-definite mass-inertia matrix
`\mathbf{M} ∈ \mathcal{P}(6)`. -/
theorem rigidBodyEOM_eq_iff_forwardDynamics_of_posDef {M : Matrix ScrewIdx ScrewIdx ℝ}
    (hM : M.PosDef) (V dV W : ScrewIdx → ℝ) :
    W = rigidBodyEOM M V dV ↔ dV = forwardDynamics M V W :=
  rigidBodyEOM_eq_iff_forwardDynamics ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit) V dV W

/-- Mechanical power balance along the forward dynamics (16):
`\mathbf{V}^T \mathbf{M} \dot{\mathbf{V}} = \mathbf{V}^T \mathbf{W}`. -/
theorem dotProduct_mulVec_forwardDynamics {M : Matrix ScrewIdx ScrewIdx ℝ}
    (hM : IsUnit M.det) (V W : ScrewIdx → ℝ) :
    V ⬝ᵥ (M *ᵥ forwardDynamics M V W) = V ⬝ᵥ W := by
  rw [forwardDynamics, mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, one_mulVec,
    dotProduct_sub, dotProduct_coriolisWrench_self, sub_zero]

/-! ### 2. Section III.B: 12D State-Space Representation of Rigid-Body Dynamics -/

/-- Index type `ScrewIdx ⊕ ScrewIdx` for the 12-dimensional rigid-body state vector
`\mathbf{x} = (\mathbf{S}, \mathbf{V})^T ∈ \mathbb{R}^{12}` (main.tex:356). -/
abbrev StateIdx : Type := ScrewIdx ⊕ ScrewIdx

/-- Canonical screw coordinate component `\mathbf{S} = (\bm{\eta}, \bm{\xi})^T ∈ \mathbb{R}^6` of a
12D state vector `\mathbf{x} = (\mathbf{S}, \mathbf{V})^T ∈ \mathbb{R}^{12}`. -/
def stateScrew (x : StateIdx → ℝ) : ScrewIdx → ℝ := fun i ↦ x (Sum.inl i)

/-- Definitional formula for `stateScrew`. -/
theorem stateScrew_def (x : StateIdx → ℝ) : stateScrew x = fun i ↦ x (Sum.inl i) := by rfl

@[simp, grind =]
lemma stateScrew_apply (x : StateIdx → ℝ) (i : ScrewIdx) : stateScrew x i = x (Sum.inl i) := by rfl

/-- Body-fixed twist component `\mathbf{V} ∈ \mathbb{R}^6` of a 12D state vector
`\mathbf{x} = (\mathbf{S}, \mathbf{V})^T ∈ \mathbb{R}^{12}`. -/
def stateTwist (x : StateIdx → ℝ) : ScrewIdx → ℝ := fun i ↦ x (Sum.inr i)

/-- Definitional formula for `stateTwist`. -/
theorem stateTwist_def (x : StateIdx → ℝ) : stateTwist x = fun i ↦ x (Sum.inr i) := by rfl

@[simp, grind =]
lemma stateTwist_apply (x : StateIdx → ℝ) (i : ScrewIdx) : stateTwist x i = x (Sum.inr i) := by rfl

/-- Assembles a 12D state vector `\mathbf{x} = (\mathbf{S}, \mathbf{V})^T ∈ \mathbb{R}^{12}` from
screw coordinates `\mathbf{S} ∈ \mathbb{R}^6` and twist `\mathbf{V} ∈ \mathbb{R}^6`. -/
def stateVec (S V : ScrewIdx → ℝ) : StateIdx → ℝ := Sum.elim S V

/-- Definitional formula for `stateVec`. -/
theorem stateVec_def (S V : ScrewIdx → ℝ) : stateVec S V = Sum.elim S V := by rfl

@[simp, grind =]
lemma stateVec_inl (S V : ScrewIdx → ℝ) (i : ScrewIdx) : stateVec S V (Sum.inl i) = S i := by rfl

@[simp, grind =]
lemma stateVec_inr (S V : ScrewIdx → ℝ) (i : ScrewIdx) : stateVec S V (Sum.inr i) = V i := by rfl

@[simp, grind =]
lemma stateScrew_stateVec (S V : ScrewIdx → ℝ) : stateScrew (stateVec S V) = S := by rfl

@[simp, grind =]
lemma stateTwist_stateVec (S V : ScrewIdx → ℝ) : stateTwist (stateVec S V) = V := by rfl

@[simp, grind =]
lemma stateVec_stateScrew_stateTwist (x : StateIdx → ℝ) :
    stateVec (stateScrew x) (stateTwist x) = x := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma stateScrew_zero : stateScrew (0 : StateIdx → ℝ) = 0 := by rfl

@[simp, grind =]
lemma stateTwist_zero : stateTwist (0 : StateIdx → ℝ) = 0 := by rfl

@[simp, grind =]
lemma stateScrew_add (x y : StateIdx → ℝ) :
    stateScrew (x + y) = stateScrew x + stateScrew y := by rfl

@[simp, grind =]
lemma stateTwist_add (x y : StateIdx → ℝ) :
    stateTwist (x + y) = stateTwist x + stateTwist y := by rfl

@[simp, grind =]
lemma stateScrew_sub (x y : StateIdx → ℝ) :
    stateScrew (x - y) = stateScrew x - stateScrew y := by rfl

@[simp, grind =]
lemma stateTwist_sub (x y : StateIdx → ℝ) :
    stateTwist (x - y) = stateTwist x - stateTwist y := by rfl

@[simp, grind =]
lemma stateScrew_smul (c : ℝ) (x : StateIdx → ℝ) :
    stateScrew (c • x) = c • stateScrew x := by rfl

@[simp, grind =]
lemma stateTwist_smul (c : ℝ) (x : StateIdx → ℝ) :
    stateTwist (c • x) = c • stateTwist x := by rfl

@[simp, grind =]
lemma stateVec_zero : stateVec (0 : ScrewIdx → ℝ) (0 : ScrewIdx → ℝ) = 0 := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma stateVec_add (S₁ V₁ S₂ V₂ : ScrewIdx → ℝ) :
    stateVec (S₁ + S₂) (V₁ + V₂) = stateVec S₁ V₁ + stateVec S₂ V₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma stateVec_sub (S₁ V₁ S₂ V₂ : ScrewIdx → ℝ) :
    stateVec (S₁ - S₂) (V₁ - V₂) = stateVec S₁ V₁ - stateVec S₂ V₂ := by
  ext (i | i) <;> rfl

@[simp, grind =]
lemma stateVec_smul (c : ℝ) (S V : ScrewIdx → ℝ) :
    stateVec (c • S) (c • V) = c • stateVec S V := by
  ext (i | i) <;> rfl

/-- First-order state-space dynamics vector field
`\mathbf{f}(\mathbf{x}, \mathbf{W}) =
\begin{bmatrix} \mathbf{dexp}_{-\mathbf{S}}^{-1} \mathbf{V} \\
\mathbf{M}^{-1} (\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}) \end{bmatrix}`
from Equation (17) (`\label{eqn_dyn_1st_order_ode}`, main.tex:358–373). -/
noncomputable def stateDynamics (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ)
    (W : ScrewIdx → ℝ) : StateIdx → ℝ :=
  stateVec (localReconstructionCoordDeriv (stateScrew x) (stateTwist x))
    (forwardDynamics M (stateTwist x) W)

/-- Definitional formula for `stateDynamics`. -/
theorem stateDynamics_def (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ)
    (W : ScrewIdx → ℝ) :
    stateDynamics M x W =
      stateVec (dexpInvSE3 (-stateScrew x) *ᵥ stateTwist x)
        (M⁻¹ *ᵥ (W - (adSE3 (stateTwist x))ᵀ *ᵥ (M *ᵥ stateTwist x))) := by
  rw [stateDynamics, localReconstructionCoordDeriv_def, forwardDynamics_def]

@[simp, grind =]
lemma stateScrew_stateDynamics (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ)
    (W : ScrewIdx → ℝ) :
    stateScrew (stateDynamics M x W) =
      localReconstructionCoordDeriv (stateScrew x) (stateTwist x) := by rfl

@[simp, grind =]
lemma stateTwist_stateDynamics (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ)
    (W : ScrewIdx → ℝ) :
    stateTwist (stateDynamics M x W) =
      forwardDynamics M (stateTwist x) W := by rfl

/-- Equivalence of the 12D first-order ODE `\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, \mathbf{W})`
(17) (`\label{eqn_dyn_1st_order_ode}`) with the coupled kinematic reconstruction equation
`\dot{\mathbf{S}} = \mathbf{dexp}_{-\mathbf{S}}^{-1} \mathbf{V}` and forward dynamics
`\dot{\mathbf{V}} =
\mathbf{M}^{-1}(\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})`. -/
theorem stateDynamics_eq_iff (M : Matrix ScrewIdx ScrewIdx ℝ) (x dx : StateIdx → ℝ)
    (W : ScrewIdx → ℝ) :
    dx = stateDynamics M x W ↔
      stateScrew dx = localReconstructionCoordDeriv (stateScrew x) (stateTwist x) ∧
        stateTwist dx = forwardDynamics M (stateTwist x) W := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hS, hV⟩
    rw [← stateVec_stateScrew_stateTwist dx, hS, hV]
    rfl

/-! ### 3. Section III.C: Tensor-Free Geometric Linearization of the State-Space Dynamics -/

/-- Standard basis vector `\mathbf{e}_i ∈ \mathbb{R}^6` (the `i`-th column of the `6 × 6` identity
matrix `\mathbf{I}_{6 × 6}`, main.tex:392). -/
def screwBasis (i : ScrewIdx) : ScrewIdx → ℝ := Pi.single i 1

/-- Definitional formula for `screwBasis`. -/
theorem screwBasis_def (i : ScrewIdx) : screwBasis i = Pi.single i 1 := by rfl

/-- Any `6 × 6` identity matrix column `j` equals `screwBasis j`. -/
theorem one_col_eq_screwBasis (j : ScrewIdx) :
    (fun i : ScrewIdx ↦ (1 : Matrix ScrewIdx ScrewIdx ℝ) i j) = screwBasis j := by
  ext i
  simp [screwBasis_def, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Decomposition of any screw vector `U ∈ ℝ⁶` in the standard basis `screwBasis`:
`U = ∑ j, U j • screwBasis j`. -/
theorem screw_eq_sum_screwBasis (U : ScrewIdx → ℝ) :
    U = ∑ j : ScrewIdx, U j • screwBasis j := by
  ext i
  simp [screwBasis_def, Pi.single_apply]

/-- Top-left `6 × 6` block of `\mathbf{A}` as printed on main.tex:394–401:
the matrix whose `j`-th column is
`(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(\mathbf{e}_j) \mathbf{V}`. -/
noncomputable def dexpInvLinearizationBlockPaper (S V : ScrewIdx → ℝ) :
    Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.of fun i j ↦ (dDexpInvSE3 (-S) (screwBasis j) *ᵥ V) i

/-- Definitional formula for `dexpInvLinearizationBlockPaper`. -/
theorem dexpInvLinearizationBlockPaper_def (S V : ScrewIdx → ℝ) :
    dexpInvLinearizationBlockPaper S V =
      Matrix.of fun i j ↦ (dDexpInvSE3 (-S) (screwBasis j) *ᵥ V) i := by rfl

/-- Chain-rule signed top-left `6 × 6` block of `\mathbf{A}` for the partial derivative of
`\mathbf{S} ↦ \mathbf{dexp}_{-\mathbf{S}}^{-1} \mathbf{V}`, incorporating the inner negation sign
`(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(-\mathbf{e}_j) \mathbf{V} =
-(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(\mathbf{e}_j) \mathbf{V}`. -/
noncomputable def dexpInvLinearizationBlock (S V : ScrewIdx → ℝ) :
    Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.of fun i j ↦ (dDexpInvSE3 (-S) (-screwBasis j) *ᵥ V) i

/-- Definitional formula for `dexpInvLinearizationBlock`. -/
theorem dexpInvLinearizationBlock_def (S V : ScrewIdx → ℝ) :
    dexpInvLinearizationBlock S V =
      Matrix.of fun i j ↦ (dDexpInvSE3 (-S) (-screwBasis j) *ᵥ V) i := by rfl

theorem dexpInvLinearizationBlock_eq_neg_paper (S V : ScrewIdx → ℝ) :
    dexpInvLinearizationBlock S V = -dexpInvLinearizationBlockPaper S V := by
  ext i j
  simp [dexpInvLinearizationBlock_def, dexpInvLinearizationBlockPaper_def, dDexpInvSE3_neg_right,
    neg_mulVec]

private lemma dDexpInvSE3_sum_right (X : ScrewIdx → ℝ) (s : Finset ScrewIdx)
    (f : ScrewIdx → ScrewIdx → ℝ) :
    dDexpInvSE3 X (∑ j ∈ s, f j) = ∑ j ∈ s, dDexpInvSE3 X (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, dDexpInvSE3_add_right, ih, Finset.sum_insert ha]

/-- **Tensor-free evaluation of the `dexp⁻¹` directional derivative** (main.tex:392–402):
multiplying the column-assembled `6 × 6` matrix `dexpInvLinearizationBlockPaper S V` by any screw
perturbation `\delta\mathbf{S} ∈ \mathbb{R}^6` reproduces
`(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(\delta\mathbf{S}) \mathbf{V}` without forming the
`6 × 6 × 6` derivative tensor. -/
theorem dexpInvLinearizationBlockPaper_mulVec (S V δS : ScrewIdx → ℝ) :
    dexpInvLinearizationBlockPaper S V *ᵥ δS = dDexpInvSE3 (-S) δS *ᵥ V := by
  have hlin : dDexpInvSE3 (-S) δS =
      ∑ j : ScrewIdx, δS j • dDexpInvSE3 (-S) (screwBasis j) := by
    conv_lhs => rw [screw_eq_sum_screwBasis δS]
    rw [dDexpInvSE3_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dDexpInvSE3_smul_right]
  rw [hlin, sum_smul_mulVec]
  ext i
  rw [dexpInvLinearizationBlockPaper_def, mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Chain-rule signed tensor-free evaluation:
`dexpInvLinearizationBlock S V *ᵥ δS = dDexpInvSE3 (-S) (-δS) *ᵥ V`. -/
theorem dexpInvLinearizationBlock_mulVec (S V δS : ScrewIdx → ℝ) :
    dexpInvLinearizationBlock S V *ᵥ δS = dDexpInvSE3 (-S) (-δS) *ᵥ V := by
  rw [dexpInvLinearizationBlock_eq_neg_paper, neg_mulVec, dexpInvLinearizationBlockPaper_mulVec,
    dDexpInvSE3_neg_right, neg_mulVec]

/-- Column-assembled `6 × 6` matrix
`(\mathbf{ad}_{\mathbf{e}_1}^T \mathbf{M} \mathbf{V} \;\; \dots \;\;
\mathbf{ad}_{\mathbf{e}_6}^T \mathbf{M} \mathbf{V})`
from the second summand of main.tex:404–411. -/
def coriolisColumnMatrix (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    Matrix ScrewIdx ScrewIdx ℝ :=
  Matrix.of fun i j ↦ ((adSE3 (screwBasis j))ᵀ *ᵥ (M *ᵥ V)) i

/-- Definitional formula for `coriolisColumnMatrix`. -/
theorem coriolisColumnMatrix_def (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    coriolisColumnMatrix M V =
      Matrix.of fun i j ↦ ((adSE3 (screwBasis j))ᵀ *ᵥ (M *ᵥ V)) i := by rfl

private lemma adSE3_sum (s : Finset ScrewIdx) (f : ScrewIdx → ScrewIdx → ℝ) :
    adSE3 (∑ j ∈ s, f j) = ∑ j ∈ s, adSE3 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, adSE3_add, ih, Finset.sum_insert ha]

/-- **Tensor-free evaluation of the second Coriolis Jacobian summand** (main.tex:408–411):
for any twist perturbation `\delta\mathbf{V} ∈ \mathbb{R}^6`,
`coriolisColumnMatrix M V *ᵥ δV = (adSE3 δV)ᵀ *ᵥ (M *ᵥ V)`. -/
theorem coriolisColumnMatrix_mulVec (M : Matrix ScrewIdx ScrewIdx ℝ) (V δV : ScrewIdx → ℝ) :
    coriolisColumnMatrix M V *ᵥ δV = (adSE3 δV)ᵀ *ᵥ (M *ᵥ V) := by
  have had : adSE3 δV = ∑ j : ScrewIdx, δV j • adSE3 (screwBasis j) := by
    conv_lhs => rw [screw_eq_sum_screwBasis δV]
    rw [adSE3_sum]
    refine Finset.sum_congr rfl fun j _ ↦ adSE3_smul (δV j) (screwBasis j)
  rw [had, sum_smul_transpose, sum_smul_mulVec]
  ext i
  rw [coriolisColumnMatrix_def, mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Jacobian matrix
`\frac{\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})}{\partial\mathbf{V}}`
from main.tex:404–410:
`\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} +
(\mathbf{ad}_{\mathbf{e}_1}^T \mathbf{M} \mathbf{V} \;\; \dots \;\;
\mathbf{ad}_{\mathbf{e}_6}^T \mathbf{M} \mathbf{V})`. -/
def coriolisJacobian (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    Matrix ScrewIdx ScrewIdx ℝ :=
  (adSE3 V)ᵀ * M + coriolisColumnMatrix M V

/-- Definitional formula for `coriolisJacobian`. -/
theorem coriolisJacobian_def (M : Matrix ScrewIdx ScrewIdx ℝ) (V : ScrewIdx → ℝ) :
    coriolisJacobian M V = (adSE3 V)ᵀ * M + coriolisColumnMatrix M V := by rfl

/-- Action of `coriolisJacobian M V` on any twist perturbation `\delta\mathbf{V} ∈ \mathbb{R}^6`:
`coriolisJacobian M V *ᵥ δV = (adSE3 V)ᵀ *ᵥ (M *ᵥ δV) + (adSE3 δV)ᵀ *ᵥ (M *ᵥ V)`. -/
theorem coriolisJacobian_mulVec (M : Matrix ScrewIdx ScrewIdx ℝ) (V δV : ScrewIdx → ℝ) :
    coriolisJacobian M V *ᵥ δV =
      (adSE3 V)ᵀ *ᵥ (M *ᵥ δV) + (adSE3 δV)ᵀ *ᵥ (M *ᵥ V) := by
  rw [coriolisJacobian_def, add_mulVec, ← mulVec_mulVec, coriolisColumnMatrix_mulVec]

/-- **Exact quadratic Taylor expansion of the Coriolis wrench**:
`coriolisWrench M (V + δV) =
coriolisWrench M V + coriolisJacobian M V *ᵥ δV + coriolisWrench M δV`. -/
theorem coriolisWrench_add (M : Matrix ScrewIdx ScrewIdx ℝ) (V δV : ScrewIdx → ℝ) :
    coriolisWrench M (V + δV) =
      coriolisWrench M V + coriolisJacobian M V *ᵥ δV + coriolisWrench M δV := by
  rw [coriolisWrench_def, coriolisWrench_def, coriolisWrench_def, coriolisJacobian_mulVec,
    adSE3_add, transpose_add, mulVec_add, add_mulVec, mulVec_add, mulVec_add]
  abel

/-- Exact line expansion of `coriolisWrench M (V + t • δV)` along a ray `t ↦ V + t • δV`. -/
theorem coriolisWrench_line (M : Matrix ScrewIdx ScrewIdx ℝ) (V δV : ScrewIdx → ℝ) (t : ℝ) :
    coriolisWrench M (V + t • δV) =
      coriolisWrench M V + t • (coriolisJacobian M V *ᵥ δV) + (t ^ 2) • coriolisWrench M δV := by
  rw [coriolisWrench_add, mulVec_smul, coriolisWrench_smul]

/-- **Directional derivative of the Coriolis wrench** (main.tex:404–410):
`\left.\frac{d}{dt}\right|_{t=0} \mathbf{ad}_{\mathbf{V} + t\,\delta\mathbf{V}}^T
\mathbf{M}(\mathbf{V} + t\,\delta\mathbf{V}) =
\frac{\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})}{\partial\mathbf{V}}
\delta\mathbf{V}`. -/
theorem hasDerivAt_coriolisWrench_line (M : Matrix ScrewIdx ScrewIdx ℝ)
    (V δV : ScrewIdx → ℝ) (i : ScrewIdx) :
    HasDerivAt (fun t : ℝ ↦ coriolisWrench M (V + t • δV) i)
      ((coriolisJacobian M V *ᵥ δV) i) 0 := by
  have hfun : (fun t : ℝ ↦ coriolisWrench M (V + t • δV) i) =
      fun t : ℝ ↦
        coriolisWrench M V i + t * (coriolisJacobian M V *ᵥ δV) i +
          t ^ 2 * coriolisWrench M δV i := by
    ext t
    have h := congr_fun (coriolisWrench_line M V δV t) i
    simpa using h
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ coriolisWrench M V i) 0 0 :=
    hasDerivAt_const 0 (coriolisWrench M V i)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (coriolisJacobian M V *ᵥ δV) i)
      (1 * (coriolisJacobian M V *ᵥ δV) i) 0 :=
    (hasDerivAt_id 0).mul_const ((coriolisJacobian M V *ᵥ δV) i)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * coriolisWrench M δV i)
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * coriolisWrench M δV i) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const (coriolisWrench M δV i)
  convert (h1.add h2).add h3 using 1
  ring

/-- Exact quadratic Taylor expansion of the forward dynamics `V ↦ forwardDynamics M V W` in the
twist argument `V`. -/
theorem forwardDynamics_add_twist (M : Matrix ScrewIdx ScrewIdx ℝ) (V δV W : ScrewIdx → ℝ) :
    forwardDynamics M (V + δV) W =
      forwardDynamics M V W - (M⁻¹ * coriolisJacobian M V) *ᵥ δV -
        M⁻¹ *ᵥ coriolisWrench M δV := by
  rw [forwardDynamics, forwardDynamics, coriolisWrench_add, ← mulVec_mulVec]
  ext i
  simp [mulVec_sub, mulVec_add]
  ring

/-- **Directional derivative of the forward dynamics with respect to twist `\mathbf{V}`**:
`\left.\frac{d}{dt}\right|_{t=0} \mathbf{M}^{-1}(\mathbf{W} -
\mathbf{ad}_{\mathbf{V} + t\,\delta\mathbf{V}}^T \mathbf{M}(\mathbf{V} + t\,\delta\mathbf{V})) =
-\mathbf{M}^{-1}
\frac{\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})}{\partial\mathbf{V}}
\delta\mathbf{V}`. -/
theorem hasDerivAt_forwardDynamics_twist_line (M : Matrix ScrewIdx ScrewIdx ℝ)
    (V δV W : ScrewIdx → ℝ) (i : ScrewIdx) :
    HasDerivAt (fun t : ℝ ↦ forwardDynamics M (V + t • δV) W i)
      ((-((M⁻¹ * coriolisJacobian M V) *ᵥ δV)) i) 0 := by
  have hfun : (fun t : ℝ ↦ forwardDynamics M (V + t • δV) W i) =
      fun t : ℝ ↦
        forwardDynamics M V W i - t * ((M⁻¹ * coriolisJacobian M V) *ᵥ δV) i -
          t ^ 2 * (M⁻¹ *ᵥ coriolisWrench M δV) i := by
    ext t
    have h := congr_fun (forwardDynamics_add_twist M V (t • δV) W) i
    rw [mulVec_smul, coriolisWrench_smul, mulVec_smul] at h
    simpa using h
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ forwardDynamics M V W i) 0 0 :=
    hasDerivAt_const 0 (forwardDynamics M V W i)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * ((M⁻¹ * coriolisJacobian M V) *ᵥ δV) i)
      (1 * ((M⁻¹ * coriolisJacobian M V) *ᵥ δV) i) 0 :=
    (hasDerivAt_id 0).mul_const (((M⁻¹ * coriolisJacobian M V) *ᵥ δV) i)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (M⁻¹ *ᵥ coriolisWrench M δV) i)
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * (M⁻¹ *ᵥ coriolisWrench M δV) i) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((M⁻¹ *ᵥ coriolisWrench M δV) i)
  convert (h1.sub h2).sub h3 using 1
  simp

/-- The `12 × 12` state Jacobian matrix `\mathbf{A}` as printed in Equation (19)
(`\label{eqn_mat_A}`, main.tex:382–390). -/
noncomputable def stateJacobianMatrixPaper (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x : StateIdx → ℝ) : Matrix StateIdx StateIdx ℝ :=
  Matrix.fromBlocks
    (dexpInvLinearizationBlockPaper (stateScrew x) (stateTwist x))
    (dexpInvSE3 (-stateScrew x))
    0
    (M⁻¹ * coriolisJacobian M (stateTwist x))

/-- Definitional formula for `stateJacobianMatrixPaper`. -/
theorem stateJacobianMatrixPaper_def (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ) :
    stateJacobianMatrixPaper M x =
      Matrix.fromBlocks
        (dexpInvLinearizationBlockPaper (stateScrew x) (stateTwist x))
        (dexpInvSE3 (-stateScrew x))
        0
        (M⁻¹ * coriolisJacobian M (stateTwist x)) := by rfl

/-- The sign-consistent `12 × 12` state Jacobian matrix
`\mathbf{A} = \frac{\partial\mathbf{f}}{\partial\mathbf{x}}` of the state-space dynamics
`\mathbf{f}(\mathbf{x}, \mathbf{W})`, incorporating the chain-rule minus sign in the top-left block
and the minus sign from `-\mathbf{M}^{-1}\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}` in the
bottom-right block. -/
noncomputable def stateJacobianMatrix (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x : StateIdx → ℝ) : Matrix StateIdx StateIdx ℝ :=
  Matrix.fromBlocks
    (dexpInvLinearizationBlock (stateScrew x) (stateTwist x))
    (dexpInvSE3 (-stateScrew x))
    0
    (-(M⁻¹ * coriolisJacobian M (stateTwist x)))

/-- Definitional formula for `stateJacobianMatrix`. -/
theorem stateJacobianMatrix_def (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ) :
    stateJacobianMatrix M x =
      Matrix.fromBlocks
        (dexpInvLinearizationBlock (stateScrew x) (stateTwist x))
        (dexpInvSE3 (-stateScrew x))
        0
        (-(M⁻¹ * coriolisJacobian M (stateTwist x))) := by rfl

/-- Action of `stateJacobianMatrix M x` on a 12D state perturbation
`\delta\mathbf{x} = (\delta\mathbf{S}, \delta\mathbf{V})^T ∈ \mathbb{R}^{12}`. -/
theorem stateJacobianMatrix_mulVec (M : Matrix ScrewIdx ScrewIdx ℝ) (x δx : StateIdx → ℝ) :
    stateJacobianMatrix M x *ᵥ δx =
      stateVec
        (dDexpInvSE3 (-stateScrew x) (-stateScrew δx) *ᵥ stateTwist x +
          dexpInvSE3 (-stateScrew x) *ᵥ stateTwist δx)
        (-((M⁻¹ * coriolisJacobian M (stateTwist x)) *ᵥ stateTwist δx)) := by
  have hsplit : δx = stateVec (stateScrew δx) (stateTwist δx) :=
    (stateVec_stateScrew_stateTwist δx).symm
  conv_lhs => rw [hsplit]
  rw [stateJacobianMatrix_def, stateVec_def, Matrix.fromBlocks_mulVec,
    dexpInvLinearizationBlock_mulVec]
  simp [neg_mulVec, stateVec_def]

/-- The `12 × 6` input Jacobian matrix
`\mathbf{B} = \frac{\partial\mathbf{f}}{\partial\mathbf{W}} =
\begin{bmatrix} \mathbf{0} \\ \mathbf{M}^{-1} \end{bmatrix}`
from Equation (20) (`\label{eqn_mat_B}`, main.tex:412–421). -/
noncomputable def stateInputMatrix (M : Matrix ScrewIdx ScrewIdx ℝ) :
    Matrix StateIdx ScrewIdx ℝ :=
  Matrix.of fun i j ↦
    match i with
    | Sum.inl _ => 0
    | Sum.inr i₂ => M⁻¹ i₂ j

/-- Definitional formula for `stateInputMatrix`. -/
theorem stateInputMatrix_def (M : Matrix ScrewIdx ScrewIdx ℝ) :
    stateInputMatrix M =
      Matrix.of fun i j ↦
        match i with
        | Sum.inl _ => 0
        | Sum.inr i₂ => M⁻¹ i₂ j := by rfl

/-- Action of the input matrix `\mathbf{B}` on a wrench vector `\mathbf{W} ∈ \mathbb{R}^6`. -/
@[simp, grind =]
theorem stateInputMatrix_mulVec (M : Matrix ScrewIdx ScrewIdx ℝ) (W : ScrewIdx → ℝ) :
    stateInputMatrix M *ᵥ W = stateVec 0 (M⁻¹ *ᵥ W) := by
  ext (i | i) <;> simp [stateInputMatrix_def, mulVec, dotProduct]

/-- Exact affine dependence of the state-space dynamics `\mathbf{f}(\mathbf{x}, \mathbf{W})` on the
wrench input `\mathbf{W}`:
`\mathbf{f}(\mathbf{x}, \mathbf{W} + \delta\mathbf{W}) =
\mathbf{f}(\mathbf{x}, \mathbf{W}) + \mathbf{B} \delta\mathbf{W}`. -/
theorem stateDynamics_add_wrench (M : Matrix ScrewIdx ScrewIdx ℝ) (x : StateIdx → ℝ)
    (W δW : ScrewIdx → ℝ) :
    stateDynamics M x (W + δW) = stateDynamics M x W + stateInputMatrix M *ᵥ δW := by
  ext (i | i)
  · simp [stateDynamics]
  · simp [stateDynamics, forwardDynamics, add_sub_right_comm, mulVec_add]

/-- **Directional derivative of `\mathbf{f}(\mathbf{x}, \mathbf{W})` with respect to the wrench
`\mathbf{W}`** (Equation (20), `\label{eqn_mat_B}`):
`\left.\frac{d}{dt}\right|_{t=0} \mathbf{f}(\mathbf{x}, \mathbf{W} + t\,\delta\mathbf{W}) =
\mathbf{B} \delta\mathbf{W}`. -/
theorem hasDerivAt_stateDynamics_wrench_line (M : Matrix ScrewIdx ScrewIdx ℝ)
    (x : StateIdx → ℝ) (W δW : ScrewIdx → ℝ) (i : StateIdx) :
    HasDerivAt (fun t : ℝ ↦ stateDynamics M x (W + t • δW) i)
      ((stateInputMatrix M *ᵥ δW) i) 0 := by
  have hfun : (fun t : ℝ ↦ stateDynamics M x (W + t • δW) i) =
      fun t : ℝ ↦ stateDynamics M x W i + t * (stateInputMatrix M *ᵥ δW) i := by
    ext t
    have h := congr_fun (stateDynamics_add_wrench M x W (t • δW)) i
    rw [mulVec_smul] at h
    simpa using h
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ stateDynamics M x W i) 0 0 :=
    hasDerivAt_const 0 (stateDynamics M x W i)
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (stateInputMatrix M *ᵥ δW) i)
      (1 * (stateInputMatrix M *ᵥ δW) i) 0 :=
    (hasDerivAt_id 0).mul_const ((stateInputMatrix M *ᵥ δW) i)
  convert h1.add h2 using 1
  ring

/-- Linearized state-space dynamics
`\dot{\mathbf{x}} = \mathbf{A} \mathbf{x} + \mathbf{B} \mathbf{W}`
from Equation (18) (main.tex:378–380). -/
def linearizedStateDynamics (A : Matrix StateIdx StateIdx ℝ) (B : Matrix StateIdx ScrewIdx ℝ)
    (x : StateIdx → ℝ) (W : ScrewIdx → ℝ) : StateIdx → ℝ :=
  A *ᵥ x + B *ᵥ W

/-- Definitional formula for `linearizedStateDynamics`. -/
theorem linearizedStateDynamics_def (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (x : StateIdx → ℝ) (W : ScrewIdx → ℝ) :
    linearizedStateDynamics A B x W = A *ᵥ x + B *ᵥ W := by rfl

@[simp, grind =]
lemma linearizedStateDynamics_apply (A : Matrix StateIdx StateIdx ℝ)
    (B : Matrix StateIdx ScrewIdx ℝ) (x : StateIdx → ℝ) (W : ScrewIdx → ℝ) (i : StateIdx) :
    linearizedStateDynamics A B x W i = (A *ᵥ x + B *ᵥ W) i := by rfl

/-- **Analytic directional derivative of `\mathbf{S} ↦ \mathbf{dexp}_{-\mathbf{S}}^{-1}\mathbf{V}`**
(main.tex:392–402): for every screw coordinate `\mathbf{S}` with non-zero rotation part and
`\beta(\mathbf{x}) \neq 0`, the directional derivative of the kinematic reconstruction map
`localReconstructionCoordDeriv` in direction `\delta\mathbf{S}` equals
`dexpInvLinearizationBlock S V *ᵥ δS` (carrying the inner chain-rule minus sign from
`\mathbf{S} \mapsto -\mathbf{S}`). -/
theorem hasDerivAt_localReconstructionCoordDeriv_line {S : ScrewIdx → ℝ}
    (hrot : rotPart S ≠ 0) (hβ : betaSO3 (rotPart S) ≠ 0) (V δS : ScrewIdx → ℝ) (i : ScrewIdx) :
    HasDerivAt (fun t : ℝ ↦ localReconstructionCoordDeriv (S + t • δS) V i)
      ((dexpInvLinearizationBlock S V *ᵥ δS) i) 0 := by
  have hrot' : rotPart (-S) ≠ 0 := by simpa [rotPart_neg] using hrot
  have hβ' : betaSO3 (rotPart (-S)) ≠ 0 := by simpa [rotPart_neg, betaSO3_neg] using hβ
  have hfun : (fun t : ℝ ↦ localReconstructionCoordDeriv (S + t • δS) V i) =
      fun t ↦ ∑ j : ScrewIdx, dexpInvSE3 ((-S) + t • (-δS)) i j * V j := by
    ext t
    have hneg : -(S + t • δS) = (-S) + t • (-δS) := by
      rw [neg_add, smul_neg]
    simp [hneg, mulVec, dotProduct]
  rw [hfun]
  have hsum := HasDerivAt.fun_sum fun (j : ScrewIdx) (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_dexpInvSE3_line hrot' hβ' (-δS) i j).mul_const (V j)
  refine hsum.congr_deriv ?_
  rw [dexpInvLinearizationBlock_mulVec]
  simp [mulVec, dotProduct]

/-- **Analytic full state-space Jacobian theorem** (`\partial\mathbf{f}/\partial\mathbf{x} =
\mathbf{A}`, Equation (19), `\label{eqn_mat_A}`, main.tex:381–411): for every state
`\mathbf{x} = (\mathbf{S}, \mathbf{V})^T` with non-zero rotational part and
`\beta(\bm{\eta}) \neq 0`, the directional derivative of `\mathbf{f}(\mathbf{x}, \mathbf{W})`
along `\mathbf{x} + t\,\delta\mathbf{x}` at `t = 0` equals `stateJacobianMatrix M x *ᵥ δx`. -/
theorem hasDerivAt_stateDynamics_state_line (M : Matrix ScrewIdx ScrewIdx ℝ)
    {x : StateIdx → ℝ} (hrot : rotPart (stateScrew x) ≠ 0)
    (hβ : betaSO3 (rotPart (stateScrew x)) ≠ 0)
    (W : ScrewIdx → ℝ) (δx : StateIdx → ℝ) (i : StateIdx) :
    HasDerivAt (fun t : ℝ ↦ stateDynamics M (x + t • δx) W i)
      ((stateJacobianMatrix M x *ᵥ δx) i) 0 := by
  rw [stateJacobianMatrix_mulVec]
  cases i with
  | inl i =>
    have hrot' : rotPart (-stateScrew x) ≠ 0 := by simpa [rotPart_neg] using hrot
    have hβ' : betaSO3 (rotPart (-stateScrew x)) ≠ 0 := by
      simpa [rotPart_neg, betaSO3_neg] using hβ
    have hfun : (fun t : ℝ ↦ stateDynamics M (x + t • δx) W (Sum.inl i)) =
        fun t ↦ ∑ j : ScrewIdx,
          dexpInvSE3 ((-stateScrew x) + t • (-stateScrew δx)) i j *
            (stateTwist x j + t * stateTwist δx j) := by
      ext t
      have hneg : -(stateScrew x + t • stateScrew δx) =
          (-stateScrew x) + t • (-stateScrew δx) := by
        rw [neg_add, smul_neg]
      simp [stateDynamics_def, hneg, mulVec, dotProduct]
    rw [hfun]
    have hV : ∀ j : ScrewIdx,
        HasDerivAt (fun t : ℝ ↦ stateTwist x j + t * stateTwist δx j) (stateTwist δx j) 0 :=
      fun j ↦ by
        have h := ((hasDerivAt_id (0 : ℝ)).mul_const (stateTwist δx j)).const_add (stateTwist x j)
        simpa using h
    have hsum := HasDerivAt.fun_sum fun (j : ScrewIdx) (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_dexpInvSE3_line hrot' hβ' (-stateScrew δx) i j).mul (hV j)
    refine hsum.congr_deriv ?_
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  | inr i =>
    simpa [stateDynamics, stateTwist_add, stateTwist_smul] using
      hasDerivAt_forwardDynamics_twist_line M (stateTwist x) (stateTwist δx) W i

/-- Counterexample witness for `README.md#formalization-notes` (main.tex:394–401): for
`\mathbf{S} = ((1, 0, 0), 0)` (with `\mathbf{x} \neq 0` and `\beta(\mathbf{x}) \neq 0`),
`\mathbf{V} = ((0, 1, 0), 0)`, and `\delta\mathbf{S} = ((0, 0, 1), 0)`, the printed top-left block
`dexpInvLinearizationBlockPaper S V *ᵥ δS` differs in sign from the true chain-rule derivative
`dexpInvLinearizationBlock S V *ᵥ δS` of `\mathbf{S} \mapsto \mathbf{dexp}_{-\mathbf{S}}^{-1}
\mathbf{V}`. -/
theorem dexpInvLinearizationBlockPaper_sign_counterexample :
    let S : ScrewIdx → ℝ := screwVec ![1, 0, 0] 0
    let V : ScrewIdx → ℝ := screwVec ![0, 1, 0] 0
    let δS : ScrewIdx → ℝ := screwVec ![0, 0, 1] 0
    rotPart S ≠ 0 ∧ betaSO3 (rotPart S) ≠ 0 ∧
      dexpInvLinearizationBlockPaper S V *ᵥ δS ≠ dexpInvLinearizationBlock S V *ᵥ δS := by
  dsimp only
  have hrot : rotPart (screwVec ![1, 0, 0] 0) ≠ 0 := by
    intro h0
    have h1 : (rotPart (screwVec ![1, 0, 0] 0)) 0 = 0 := by rw [h0]; rfl
    norm_num at h1
  have hnorm : norm3 (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
    rw [norm3_def, normSq3_def, dotProduct, Fin.sum_univ_three]
    norm_num
  have hβ : betaSO3 (rotPart (screwVec ![1, 0, 0] 0)) ≠ 0 := by
    rw [rotPart_screwVec, betaSO3_def, hnorm, Real.sinc_of_ne_zero (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    have hsin_gt := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    have hsin_pos : 0 < Real.sin ((1 : ℝ) / 2) := by linarith
    positivity
  refine ⟨hrot, hβ, ?_⟩
  intro heq
  have h0 := congr_fun heq (Sum.inl 0)
  rw [dexpInvLinearizationBlockPaper_mulVec, dexpInvLinearizationBlock_mulVec] at h0
  have hval :
      (dDexpInvSE3 (-screwVec ![1, 0, 0] 0) (screwVec ![0, 0, 1] 0) *ᵥ screwVec ![0, 1, 0] 0)
        (Sum.inl 0) = 1 / 2 := by
    rw [dDexpInvSE3_def, screwVec_def (x := ![0, 1, 0]) (y := 0), Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, dDexpInvSO3_def, rotPart_neg, rotPart_screwVec]
    simp [skew3_def, normSq3_def, dotProduct, mulVec, Fin.sum_univ_three, Matrix.mul_apply,
      pow_two]
  have hval_neg :
      (dDexpInvSE3 (-screwVec ![1, 0, 0] 0) (-screwVec ![0, 0, 1] 0) *ᵥ screwVec ![0, 1, 0] 0)
        (Sum.inl 0) = -(1 / 2) := by
    rw [dDexpInvSE3_neg_right, neg_mulVec, Pi.neg_apply, hval]
  rw [hval, hval_neg] at h0
  norm_num at h0

/-- Counterexample witness for `README.md#formalization-notes` (Equation (19),
`\label{eqn_mat_A}`, main.tex:387): for the unit positive-definite mass-inertia matrix
`\mathbf{M} = \mathbf{I}_6 = \mathrm{massInertiaMatrix}(\mathbf{I}_3, 1)`, state
`\mathbf{x} = (0, \mathbf{V})^T` with `\mathbf{V} = ((1, 0, 0), (0, 0, 0))`, and twist perturbation
`\delta\mathbf{x} = (0, \delta\mathbf{V})^T` with `\delta\mathbf{V} = ((0, 0, 0), (0, 1, 0))`, the
directional derivative of `\mathbf{V} ↦ \mathbf{M}^{-1}(\mathbf{W} -
\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})` from Equation (17) is
`-\mathbf{M}^{-1}(\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})/\partial\mathbf{V})
\delta\mathbf{V}`, which is non-zero and differs in sign from the bottom-right block
`+\mathbf{M}^{-1}(\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})/\partial\mathbf{V})`
printed in Equation (19). -/
theorem stateJacobianMatrixPaper_bottomRight_sign_counterexample :
    let M : Matrix ScrewIdx ScrewIdx ℝ := 1
    let V : ScrewIdx → ℝ := screwVec ![1, 0, 0] 0
    let δV : ScrewIdx → ℝ := screwVec 0 ![0, 1, 0]
    let x : StateIdx → ℝ := stateVec 0 V
    let δx : StateIdx → ℝ := stateVec 0 δV
    M = massInertiaMatrix 1 1 ∧
      stateTwist (stateJacobianMatrixPaper M x *ᵥ δx) ≠
        stateTwist (stateJacobianMatrix M x *ᵥ δx) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [massInertiaMatrix_def, one_smul, Matrix.fromBlocks_one]
  · intro heq
    have h2 := congr_fun heq (Sum.inr 2)
    have hpaper :
        stateTwist (stateJacobianMatrixPaper 1 (stateVec 0 (screwVec ![1, 0, 0] 0)) *ᵥ
          stateVec 0 (screwVec 0 ![0, 1, 0])) =
        coriolisJacobian 1 (screwVec ![1, 0, 0] 0) *ᵥ screwVec 0 ![0, 1, 0] := by
      rw [stateJacobianMatrixPaper_def]
      simp only [stateScrew_stateVec, stateTwist_stateVec]
      rw [stateVec_def, Matrix.fromBlocks_mulVec, ← stateVec_def]
      simp
    have htrue :
        stateTwist (stateJacobianMatrix 1 (stateVec 0 (screwVec ![1, 0, 0] 0)) *ᵥ
          stateVec 0 (screwVec 0 ![0, 1, 0])) =
        -(coriolisJacobian 1 (screwVec ![1, 0, 0] 0) *ᵥ screwVec 0 ![0, 1, 0]) := by
      rw [stateJacobianMatrix_mulVec]
      simp
    have hval :
        (coriolisJacobian 1 (screwVec ![1, 0, 0] 0) *ᵥ screwVec 0 ![0, 1, 0]) (Sum.inr 2) = -1 := by
      rw [coriolisJacobian_mulVec]
      simp [adSE3_def, skew3_def, mulVec, dotProduct, Fin.sum_univ_three]
    rw [hpaper, htrue, Pi.neg_apply, hval] at h2
    norm_num at h2

end Papers.arxiv_2307_14164
