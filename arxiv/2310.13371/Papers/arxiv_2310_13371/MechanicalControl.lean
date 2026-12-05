/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Control Systems by Quasi-Static Feedback of Classical States", arXiv:2310.13371,
   https://arxiv.org/abs/2310.13371, DOI: https://doi.org/10.1016/j.ifacol.2024.08.290. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MultiIndexJet
public import TauCeti.Geometry.Manifold.Submersion.Split

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Mechanical Lagrangian Control, Adapted Submersion Coordinates, and Parity Equilibrium Calculus

This module formalizes the Lagrangian mechanics, configuration-submersion coordinate
transformations, and Rathinam–Murray parity-equilibrium analysis for
`main.tex` (`arXiv:2310.13371v1`, Hartl–Gstöttner–Kolar–Schöberl).

## Main declarations

* `Papers.arxiv_2310_13371.mechanicalLagrangian`, `Papers.arxiv_2310_13371.eulerLagrangeLHS`,
  `Papers.arxiv_2310_13371.IsEulerLagrangeTrajectoryOn`,
  `Papers.arxiv_2310_13371.coriolisVec`, `Papers.arxiv_2310_13371.mechanicalAccel`,
  `Papers.arxiv_2310_13371.eulerLagrangeLHS_mechanicalLagrangian_eq`,
  `Papers.arxiv_2310_13371.isEulerLagrangeTrajectoryOn_iff_classicalState`,
  `Papers.arxiv_2310_13371.iteratedDeriv_comp_neg`,
  `Papers.arxiv_2310_13371.classicalState_timeReversal`: kinetic-minus-potential Lagrangian,
  forced Euler–Lagrange and classical state-space equivalence, velocity parity, and time-reversal
  trajectory symmetry.
* `Papers.arxiv_2310_13371.isDiffSubmersionAt_iff_surjective_fderiv`,
  `Papers.arxiv_2310_13371.isSubmersionAt_iff_surjective_fderiv`,
  `Papers.arxiv_2310_13371.adaptedConfigMap`,
  `Papers.arxiv_2310_13371.exists_adaptedConfigDiffeo`,
  `Papers.arxiv_2310_13371.packStateEquiv`, `Papers.arxiv_2310_13371.tangentStateMap`,
  `Papers.arxiv_2310_13371.packedTangentStateMap`, `Papers.arxiv_2310_13371.transformedAccel`,
  `Papers.arxiv_2310_13371.tangentStateMap_diffeoOn`,
  `Papers.arxiv_2310_13371.coordJacobian_packedTangentStateMap_blocks`,
  `Papers.arxiv_2310_13371.det_coordJacobian_packedTangentStateMap`,
  `Papers.arxiv_2310_13371.isUnit_coordJacobian_packedTangentStateMap_iff`,
  `Papers.arxiv_2310_13371.hasDerivAt_tangentStateMap`,
  `Papers.arxiv_2310_13371.tangentStateMap_jetTotalDeriv`: configuration submersion
  diffeomorphisms, induced tangent-bundle state transformations, block lower-triangular `2n × 2n`
  Jacobian regularity, and second-order trajectory pushforward.
* `Papers.arxiv_2310_13371.equilibriumJet`, `Papers.arxiv_2310_13371.parityFlipJet`,
  `Papers.arxiv_2310_13371.rathinamMurrayResidual`,
  `Papers.arxiv_2310_13371.rathinamMurrayResidual_parityFlipJet`,
  `Papers.arxiv_2310_13371.exists_rathinamMurrayImplicitSolution`,
  `Papers.arxiv_2310_13371.coordJacobian_parityFlipJet_orderOne_eq_zero`,
  `Papers.arxiv_2310_13371.coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero`,
  `Papers.arxiv_2310_13371.rathinamMurray_jetTotalDeriv_orderTwo_equilibrium_eq_zero`:
  Rathinam–Murray quadratic-velocity residual, parity-symmetric implicit solution, and vanishing of
  equilibrium acceleration partials of `jetTotalDeriv F_q`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.13371v1`):
* `\label{equ_of_motion}`: `mechanicalLagrangian`, `eulerLagrangeLHS`,
  `IsEulerLagrangeTrajectoryOn`, `mechanicalLagrangian_neg_vel`,
  `eulerLagrangeLHS_mechanicalLagrangian_eq`.
* `\label{lag_sys_class}`: `coriolisVec`, `mechanicalAccel`, `mechanicalAccel_neg_vel`,
  `isEulerLagrangeTrajectoryOn_iff_classicalState`, `iteratedDeriv_comp_neg`,
  `classicalState_timeReversal`.
* `\label{flat_output}`, `\label{trf_1}`: `isDiffSubmersionAt_iff_surjective_fderiv`,
  `isSubmersionAt_iff_surjective_fderiv`, `adaptedConfigMap`, `exists_adaptedConfigDiffeo`.
* `\label{state_trf_1}`, `\label{state_trf_1_v}`: `packStateEquiv`,
  `tangentStateMap`, `packedTangentStateMap`, `transformedAccel`, `tangentStateMap_diffeoOn`,
  `coordJacobian_packedTangentStateMap_blocks`, `det_coordJacobian_packedTangentStateMap`,
  `isUnit_coordJacobian_packedTangentStateMap_iff`, `hasDerivAt_tangentStateMap`,
  `transformedAccel_neg_vel`, `tangentStateMap_jetTotalDeriv`.
* `\label{appendix}`, `\label{equi_cons_2}`: `equilibriumJet`, `parityFlipJet`,
  `rathinamMurrayResidual`, `rathinamMurrayResidual_parityFlipJet`,
  `exists_rathinamMurrayImplicitSolution`, `coordJacobian_parityFlipJet_orderOne_eq_zero`,
  `coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero`,
  `rathinamMurray_jetTotalDeriv_orderTwo_equilibrium_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13371

open Dynamics Filter Set Topology
open scoped ContDiff Manifold Matrix

/-! ### 1. Mechanical Lagrangian, Euler–Lagrange Equations, and Time-Reversal Symmetry -/

section MechanicalLagrangian

/-- Mechanical Lagrangian `L(q, v) = (1 / 2) * (v ⬝ᵥ (M(q) *ᵥ v)) - V(q)` representing kinetic minus
potential energy for configuration-dependent mass matrix `M` and potential `V`. -/
noncomputable def mechanicalLagrangian {n : ℕ} (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (qv : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (qv.2 ⬝ᵥ (M qv.1 *ᵥ qv.2)) - V qv.1

lemma mechanicalLagrangian_def {n : ℕ} (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (V : (Fin n → ℝ) → ℝ) (qv : (Fin n → ℝ) × (Fin n → ℝ)) :
    mechanicalLagrangian M V qv = (1 / 2 : ℝ) * (qv.2 ⬝ᵥ (M qv.1 *ᵥ qv.2)) - V qv.1 := rfl

@[simp, grind =] theorem mechanicalLagrangian_mk {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    mechanicalLagrangian M V (q, v) = (1 / 2 : ℝ) * (v ⬝ᵥ (M q *ᵥ v)) - V q := rfl

/-- Velocity-parity invariance of the mechanical Lagrangian: reversing generalized velocity `-v`
leaves `mechanicalLagrangian M V (q, v)` unchanged. -/
theorem mechanicalLagrangian_neg_vel {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ) (q v : Fin n → ℝ) :
    mechanicalLagrangian M V (q, -v) = mechanicalLagrangian M V (q, v) := by
  simp [mechanicalLagrangian_mk, Matrix.mulVec_neg]

/-- Left-hand side `(d/dt)(∇_v L(q(t), q'(t))) - ∇_q L(q(t), q'(t))` of the Euler–Lagrange
equations along a configuration trajectory `q : ℝ → Fin n → ℝ` at time `t`. -/
noncomputable def eulerLagrangeLHS {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  deriv (fun s ↦ AdjointSensitivity.coordGrad (fun v ↦ L (q s, v)) (deriv q s)) t -
    AdjointSensitivity.coordGrad (fun q' ↦ L (q', deriv q t)) (q t)

lemma eulerLagrangeLHS_def {n : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (q : ℝ → Fin n → ℝ) (t : ℝ) :
    eulerLagrangeLHS L q t =
      deriv (fun s ↦ AdjointSensitivity.coordGrad (fun v ↦ L (q s, v)) (deriv q s)) t -
        AdjointSensitivity.coordGrad (fun q' ↦ L (q', deriv q t)) (q t) := rfl

@[simp, grind =] theorem eulerLagrangeLHS_apply {n : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (q : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) :
    eulerLagrangeLHS L q t i =
      deriv (fun s ↦ AdjointSensitivity.coordGrad (fun v ↦ L (q s, v)) (deriv q s)) t i -
        AdjointSensitivity.coordGrad (fun q' ↦ L (q', deriv q t)) (q t) i := rfl

/-- Forced Euler–Lagrange equations `(d/dt)(∂L/∂v_i) - ∂L/∂q_i = (G(q) u)_i` along a configuration
curve `q` and control input `u` on a time set `I ⊆ ℝ`. -/
def IsEulerLagrangeTrajectoryOn {n m : ℕ} (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (q : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, eulerLagrangeLHS L q t = G (q t) *ᵥ u t

@[simp, grind =] theorem isEulerLagrangeTrajectoryOn_iff {n m : ℕ}
    (L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (q : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (I : Set ℝ) :
    IsEulerLagrangeTrajectoryOn L G q u I ↔ ∀ t ∈ I, eulerLagrangeLHS L q t = G (q t) *ᵥ u t :=
  Iff.rfl

/-- Coriolis and centrifugal force vector `C(q, v)` associated with mass matrix `M(q)`, with
components `C_i(q, v) = ∑ j, ∑ k, (∂_{q_k} M_{i j}(q) - (1 / 2) ∂_{q_i} M_{j k}(q)) v_j v_k`. -/
noncomputable def coriolisVec {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin n, ∑ k : Fin n,
    (AdjointSensitivity.coordGrad (fun q' ↦ M q' i j) q k -
      (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ M q' j k) q i) * v j * v k

lemma coriolisVec_def {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q v : Fin n → ℝ) :
    coriolisVec M q v = fun i ↦ ∑ j : Fin n, ∑ k : Fin n,
      (AdjointSensitivity.coordGrad (fun q' ↦ M q' i j) q k -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ M q' j k) q i) * v j * v k := rfl

@[simp, grind =] theorem coriolisVec_apply {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q v : Fin n → ℝ) (i : Fin n) :
    coriolisVec M q v i = ∑ j : Fin n, ∑ k : Fin n,
      (AdjointSensitivity.coordGrad (fun q' ↦ M q' i j) q k -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun q' ↦ M q' j k) q i) * v j * v k := rfl

@[simp] theorem coriolisVec_zero_vel {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    coriolisVec M q 0 = 0 := by ext i; simp [coriolisVec_apply]

@[simp] theorem coriolisVec_neg_vel {n : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q v : Fin n → ℝ) :
    coriolisVec M q (-v) = coriolisVec M q v := by
  ext i; simp only [coriolisVec_apply, Pi.neg_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem coriolisVec_const {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (q v : Fin n → ℝ) :
    coriolisVec (fun _ ↦ M₀) q v = 0 := by ext i; simp [coriolisVec_apply]

/-- Classical acceleration vector field `f(q, v, u) = M(q)⁻¹ *ᵥ (G(q) *ᵥ u - C(q, v) - ∇V(q))`
obtained by solving the forced mechanical Euler–Lagrange equations for `q''`. -/
noncomputable def mechanicalAccel {n m : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (q v : Fin n → ℝ) (u : Fin m → ℝ) :
    Fin n → ℝ :=
  (M q)⁻¹ *ᵥ (G q *ᵥ u - coriolisVec M q v - AdjointSensitivity.coordGrad V q)

lemma mechanicalAccel_def {n m : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (q v : Fin n → ℝ) (u : Fin m → ℝ) :
    mechanicalAccel M V G q v u =
      (M q)⁻¹ *ᵥ (G q *ᵥ u - coriolisVec M q v - AdjointSensitivity.coordGrad V q) := rfl

/-- Velocity-parity invariance of `mechanicalAccel`:
`mechanicalAccel M V G q (-v) u = mechanicalAccel M V G q v u`. -/
@[simp] theorem mechanicalAccel_neg_vel {n m : ℕ}
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (V : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (q v : Fin n → ℝ) (u : Fin m → ℝ) :
    mechanicalAccel M V G q (-v) u = mechanicalAccel M V G q v u := by
  rw [mechanicalAccel_def, coriolisVec_neg_vel, ← mechanicalAccel_def]

private lemma coordGrad_vel_mechanicalLagrangian {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (V : (Fin n → ℝ) → ℝ)
    {q : Fin n → ℝ} (hSymm : (M q).IsSymm) (v : Fin n → ℝ) :
    AdjointSensitivity.coordGrad (fun w ↦ mechanicalLagrangian M V (q, w)) v = M q *ᵥ v := by
  let rowCLM (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin n, M q j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hquad : HasFDerivAt (fun w : Fin n → ℝ ↦ w ⬝ᵥ (M q *ᵥ w))
      (∑ j : Fin n, (v j • rowCLM j + (rowCLM j v) • ContinuousLinearMap.proj (R := ℝ) j)) v := by
    rw [show (fun w : Fin n → ℝ ↦ w ⬝ᵥ (M q *ᵥ w)) = fun w ↦ ∑ j : Fin n, w j * rowCLM j w from
      funext fun _ ↦ by simp [rowCLM, dotProduct, Matrix.mulVec, sum_apply, smul_eq_mul]]
    exact HasFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.mul
        (rowCLM j).hasFDerivAt
  have hL : HasFDerivAt (fun w : Fin n → ℝ ↦ mechanicalLagrangian M V (q, w))
      ((1 / 2 : ℝ) • ∑ j : Fin n,
        (v j • rowCLM j + (rowCLM j v) • ContinuousLinearMap.proj (R := ℝ) j)) v := by
    simpa [mechanicalLagrangian_mk] using (hquad.const_smul (1 / 2 : ℝ)).sub_const (V q)
  ext i; rw [AdjointSensitivity.coordGrad_apply, hL.fderiv]
  simp only [rowCLM, smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_add_distrib]
  have h2 : ∑ j : Fin n, v j * M q j i = ∑ k : Fin n, M q i k * v k :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hsym := congr_fun (congr_fun hSymm i) j
      simp only [Matrix.transpose_apply] at hsym; rw [hsym, mul_comm]
  rw [h2]; ring

private lemma coordGrad_pos_mechanicalLagrangian {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : (Fin n → ℝ) → ℝ}
    {q : Fin n → ℝ} (v : Fin n → ℝ)
    (hM : ∀ j k : Fin n, DifferentiableAt ℝ (fun x ↦ M x j k) q) (hV : DifferentiableAt ℝ V q) :
    AdjointSensitivity.coordGrad (fun x ↦ mechanicalLagrangian M V (x, v)) q =
      (fun i ↦ (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
        AdjointSensitivity.coordGrad (fun x ↦ M x j k) q i * v j * v k) -
        AdjointSensitivity.coordGrad V q := by
  have hkin : HasFDerivAt (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (M x *ᵥ v)))
      (∑ p : Fin n × Fin n,
        ((1 / 2 : ℝ) * v p.1 * v p.2) • fderiv ℝ (fun x ↦ M x p.1 p.2) q) q := by
    rw [show (fun x : Fin n → ℝ ↦ (1 / 2 : ℝ) * (v ⬝ᵥ (M x *ᵥ v))) =
        fun x ↦ ∑ p : Fin n × Fin n, ((1 / 2 : ℝ) * v p.1 * v p.2) • M x p.1 p.2 from
      funext fun _ ↦ by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, Matrix.mulVec, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact HasFDerivAt.fun_sum fun p _ ↦
      (hM p.1 p.2).hasFDerivAt.const_smul ((1 / 2 : ℝ) * v p.1 * v p.2)
  have hL : HasFDerivAt (fun x ↦ mechanicalLagrangian M V (x, v))
      ((∑ p : Fin n × Fin n,
        ((1 / 2 : ℝ) * v p.1 * v p.2) • fderiv ℝ (fun x ↦ M x p.1 p.2) q) - fderiv ℝ V q) q :=
    hkin.sub hV.hasFDerivAt
  ext i; rw [AdjointSensitivity.coordGrad_apply, hL.fderiv]
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, Pi.sub_apply,
    AdjointSensitivity.coordGrad_apply, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit expansion of `eulerLagrangeLHS (mechanicalLagrangian M V) q t` into inertial,
Coriolis/centrifugal, and potential-gradient forces along a `C^2` curve on an open configuration
domain where `M(q)` is symmetric. -/
theorem eulerLagrangeLHS_mechanicalLagrangian_eq {n : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : (Fin n → ℝ) → ℝ}
    {U_q : Set (Fin n → ℝ)} {I : Set ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hU : IsOpen U_q) (hI : IsOpen I)
    (hM : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U_q)
    (hV : ContDiffOn ℝ ∞ V U_q) (hMsym : ∀ x ∈ U_q, (M x).IsSymm)
    (hq : ContDiffOn ℝ 2 q I) (hqU : MapsTo q I U_q) (ht : t ∈ I) :
    eulerLagrangeLHS (mechanicalLagrangian M V) q t =
      M (q t) *ᵥ deriv (deriv q) t + coriolisVec M (q t) (deriv q t) +
        AdjointSensitivity.coordGrad V (q t) := by
  have hI_nhds : I ∈ 𝓝 t := hI.mem_nhds ht
  have hq_diff : DifferentiableAt ℝ q t :=
    ((hq.contDiffAt hI_nhds).of_le one_le_two).differentiableAt one_ne_zero
  have hdq_diff : DifferentiableAt ℝ (deriv q) t :=
    ((hq.deriv_of_isOpen hI le_rfl).contDiffAt hI_nhds).differentiableAt one_ne_zero
  have hM_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun x ↦ M x i j) (q t) :=
    fun i j ↦ ((hM i j).contDiffAt (hU.mem_nhds (hqU ht))).differentiableAt (by simp)
  have hV_diff : DifferentiableAt ℝ V (q t) :=
    (hV.contDiffAt (hU.mem_nhds (hqU ht))).differentiableAt (by simp)
  have hev_mom : (fun s ↦ AdjointSensitivity.coordGrad
      (fun w ↦ mechanicalLagrangian M V (q s, w)) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ M (q s) *ᵥ deriv q s :=
    Filter.Eventually.mono hI_nhds fun s hs ↦
      coordGrad_vel_mechanicalLagrangian V (hMsym (q s) (hqU hs)) (deriv q s)
  have hmom_hd : HasDerivAt (fun s ↦ M (q s) *ᵥ deriv q s)
      (fun i ↦ ∑ j : Fin n,
        ((∑ k : Fin n, AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k * deriv q t k) *
            deriv q t j + M (q t) i j * deriv (deriv q) t j)) t := by
    rw [hasDerivAt_pi]; intro i
    rw [show (fun s ↦ (M (q s) *ᵥ deriv q s) i) = fun s ↦ ∑ j : Fin n, M (q s) i j * deriv q s j
      from funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hMij_hd : HasDerivAt (fun s ↦ M (q s) i j)
        (∑ k : Fin n, AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k * deriv q t k) t := by
      have hc := (hM_diff i j).hasFDerivAt.comp_hasDerivAt t hq_diff.hasDerivAt
      rwa [AdjointSensitivity.fderiv_eq_dotProduct_coordGrad, dotProduct] at hc
    have hpi : ∀ k : Fin n, DifferentiableAt ℝ (fun s ↦ deriv q s k) t :=
      fun k ↦ (differentiableAt_pi.mp hdq_diff) k
    exact hMij_hd.mul (by simpa [deriv_pi hpi] using (hpi j).hasDerivAt)
  ext i
  rw [eulerLagrangeLHS_apply, (hmom_hd.congr_of_eventuallyEq hev_mom).deriv,
    coordGrad_pos_mechanicalLagrangian (deriv q t) hM_diff hV_diff]
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, coriolisVec_apply,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_swap : ∑ j : Fin n,
      (∑ k : Fin n, AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k * deriv q t k) *
        deriv q t j =
      ∑ j : Fin n, ∑ k : Fin n,
        AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k * deriv q t j * deriv q t k :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcor : ∑ j : Fin n, ∑ k : Fin n,
      (AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k -
        (1 / 2 : ℝ) * AdjointSensitivity.coordGrad (fun x ↦ M x j k) (q t) i) *
        deriv q t j * deriv q t k =
      (∑ j : Fin n, ∑ k : Fin n,
        AdjointSensitivity.coordGrad (fun x ↦ M x i j) (q t) k * deriv q t j * deriv q t k) -
      ∑ j : Fin n, ∑ k : Fin n,
        (1 / 2 : ℝ) * (AdjointSensitivity.coordGrad (fun x ↦ M x j k) (q t) i *
          deriv q t j * deriv q t k) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_swap, hcor]; ring

/-- **Equivalence of Forced Euler–Lagrange Equations and Classical State-Space Representation**:
on an open configuration set `U_q` where `M` and `V` are smooth and `M(q)` is symmetric and
invertible, a `C^2` curve `q` mapping an open time set `I` into `U_q` satisfies the forced
Euler–Lagrange equations if and only if `v = deriv q` satisfies `HasDerivAt q (v t) t` and
`deriv v t = mechanicalAccel M V G (q t) (v t) (u t)` at every `t ∈ I`. -/
theorem isEulerLagrangeTrajectoryOn_iff_classicalState {n m : ℕ}
    {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {V : (Fin n → ℝ) → ℝ}
    (G : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    {U_q : Set (Fin n → ℝ)} {I : Set ℝ} {q : ℝ → Fin n → ℝ} (u : ℝ → Fin m → ℝ)
    (hU : IsOpen U_q) (hI : IsOpen I)
    (hM : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U_q)
    (hV : ContDiffOn ℝ ∞ V U_q) (hMreg : ∀ x ∈ U_q, (M x).IsSymm ∧ IsUnit (M x))
    (hq : ContDiffOn ℝ 2 q I) (hqU : MapsTo q I U_q) :
    IsEulerLagrangeTrajectoryOn (mechanicalLagrangian M V) G q u I ↔
      ∀ t ∈ I, HasDerivAt q (deriv q t) t ∧
        deriv (deriv q) t = mechanicalAccel M V G (q t) (deriv q t) (u t) := by
  rw [isEulerLagrangeTrajectoryOn_iff]
  refine ⟨fun hEL t ht ↦ ?_, fun hCS t ht ↦ ?_⟩
  · have hq_diff : DifferentiableAt ℝ q t :=
      ((hq.contDiffAt (hI.mem_nhds ht)).of_le one_le_two).differentiableAt one_ne_zero
    refine ⟨hq_diff.hasDerivAt, ?_⟩
    have heq := (eulerLagrangeLHS_mechanicalLagrangian_eq hU hI hM hV
      (fun x hx ↦ (hMreg x hx).1) hq hqU ht).symm.trans (hEL t ht)
    have hMa : M (q t) *ᵥ deriv (deriv q) t =
        G (q t) *ᵥ u t - coriolisVec M (q t) (deriv q t) -
          AdjointSensitivity.coordGrad V (q t) := by
      ext i; have hi := congr_fun heq i
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    have hdet : IsUnit (M (q t)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hMreg _ (hqU ht)).2
    rw [mechanicalAccel_def, ← hMa, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · rw [eulerLagrangeLHS_mechanicalLagrangian_eq hU hI hM hV
      (fun x hx ↦ (hMreg x hx).1) hq hqU ht, (hCS t ht).2, mechanicalAccel_def]
    have hdet : IsUnit (M (q t)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hMreg _ (hqU ht)).2
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma deriv_comp_neg_real (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ g (-s)) t = -deriv g (-t) := by
  by_cases hg : DifferentiableAt ℝ g (-t)
  · have hc : HasDerivAt (fun s ↦ g (-s)) (deriv g (-t) * (-1 : ℝ)) t :=
      hg.hasDerivAt.comp t (hasDerivAt_neg t)
    rw [hc.deriv]; ring
  · have hng : ¬ DifferentiableAt ℝ (fun s ↦ g (-s)) t := fun hd ↦ hg <| by
      have hd' : DifferentiableAt ℝ (fun s ↦ g (-s)) (-(-t)) := by rwa [neg_neg]
      exact (hd'.hasDerivAt.comp (-t) (hasDerivAt_neg (-t))).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, neg_zero]

/-- Iterated time derivative under time reversal `s ↦ -s`: the `k`-th derivative of `s ↦ g (-s)`
at `t` equals `(-1) ^ k * iteratedDeriv k g (-t)`. -/
theorem iteratedDeriv_comp_neg (k : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ g (-s)) t = (-1 : ℝ) ^ k * iteratedDeriv k g (-t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s ↦ g (-s)) =
        fun s ↦ (-1 : ℝ) ^ k * iteratedDeriv k g (-s) from funext ih,
      deriv_const_mul_field, deriv_comp_neg_real, iteratedDeriv_succ, pow_succ]
    ring

/-- Multi-index jet prolongation under time reversal `s ↦ -s`. -/
theorem jetProlong_comp_neg {m : ℕ} (A : Fin m → ℕ) (B : Fin m → ℤ)
    (y : ℝ → Fin m → ℝ) (t : ℝ) (p : JetIdx A B) :
    jetProlong A B (fun s ↦ y (-s)) t p = (-1 : ℝ) ^ p.order * jetProlong A B y (-t) p :=
  iteratedDeriv_comp_neg p.order (fun s ↦ y s p.comp) t

/-- **Time-Reversal Trajectory Theorem**: for any second-order vector field
`f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)` invariant under velocity negation
`f(q, -v, u) = f(q, v, u)`, reversing time `(qRev t, vRev t, uRev t) := (q (-t), -v (-t), u (-t))`
on `(-ε, ε)` preserves the state-space dynamics `qRev' = vRev`, `vRev' = f(qRev, vRev, uRev)`, and
transforms the prolonged configuration output `yRev = φ ∘ qRev` at `t = 0` by `(-1) ^ α` in every
derivative order `α`. -/
theorem classicalState_timeReversal {n m m' : ℕ} {B : Fin m' → ℤ}
    {f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : ∀ q v u, f (q, -v, u) = f (q, v, u))
    {q v : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {ε : ℝ}
    (hqv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt q (v t) t ∧ HasDerivAt v (f (q t, v t, u t)) t)
    (φ : (Fin n → ℝ) → (Fin m' → ℝ)) :
    (∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun s ↦ q (-s)) (-v (-t)) t ∧
        HasDerivAt (fun s ↦ -v (-s)) (f (q (-t), -v (-t), u (-t))) t) ∧
      (∀ t : ℝ, φ (q (-t)) = (fun s ↦ φ (q s)) (-t)) ∧
      (∀ p : JetIdx 0 B,
        jetProlong 0 B (fun s ↦ φ (q (-s))) 0 p =
          (-1 : ℝ) ^ p.order * jetProlong 0 B (fun s ↦ φ (q s)) 0 p) := by
  refine ⟨fun t ht ↦ ?_, fun _ ↦ rfl,
    fun p ↦ by simpa using jetProlong_comp_neg 0 B (fun s ↦ φ (q s)) 0 p⟩
  rcases hqv (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with ⟨hq_nt, hv_nt⟩
  refine ⟨?_, ?_⟩
  · rw [hasDerivAt_pi] at hq_nt ⊢; intro i
    have hd : HasDerivAt (fun s ↦ q (-s) i) (v (-t) i * (-1 : ℝ)) t :=
      (hq_nt i).comp t (hasDerivAt_neg t)
    rwa [mul_neg, mul_one] at hd
  · rw [hf]; rw [hasDerivAt_pi] at hv_nt ⊢; intro i
    have hdn : HasDerivAt (fun s ↦ -v (-s) i) (-(f (q (-t), v (-t), u (-t)) i * (-1 : ℝ))) t :=
      ((hv_nt i).comp t (hasDerivAt_neg t)).neg
    rwa [mul_neg, mul_one, neg_neg] at hdn

end MechanicalLagrangian

/-! ### 2. Configuration Submersions and Adapted Tangent-Bundle State Transformations -/

section AdaptedSubmersion

/-- Equivalence between `TauCeti.IsDiffSubmersionAt` on flat coordinate model spaces and
surjectivity of the Fréchet derivative `fderiv ℝ φ q₀`. -/
theorem isDiffSubmersionAt_iff_surjective_fderiv {n m : ℕ}
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (q₀ : Fin n → ℝ) :
    TauCeti.IsDiffSubmersionAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ) φ q₀ ↔
      Function.Surjective (fderiv ℝ φ q₀) := by
  rw [TauCeti.isDiffSubmersionAt_iff, mfderiv_eq_fderiv]
  exact ⟨ContinuousLinearMap.HasRightInverse.surjective,
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional⟩

/-- For a smooth map `φ` on an open set `U_q` containing `q₀`, manifold submersion at `q₀` is
equivalent to surjectivity of `fderiv ℝ φ q₀`. -/
theorem isSubmersionAt_iff_surjective_fderiv {n m : ℕ}
    {φ : (Fin n → ℝ) → (Fin m → ℝ)} {U_q : Set (Fin n → ℝ)} {q₀ : Fin n → ℝ}
    (hU : IsOpen U_q) (hq₀ : q₀ ∈ U_q) (hφ : ContDiffOn ℝ ∞ φ U_q) :
    Manifold.IsSubmersionAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ φ q₀ ↔
      Function.Surjective (fderiv ℝ φ q₀) := by
  rw [TauCeti.isSubmersionAt_iff_split_mfderiv hφ.contMDiffOn hU hq₀ (by simp),
    isDiffSubmersionAt_iff_surjective_fderiv]

/-- Adapted configuration transformation `g : (Fin n → ℝ) → (Fin n → ℝ)` placing an
`(n - 1)`-component configuration output `φ` in the first `n - 1` coordinates and a complementary
scalar function `gLast` in the final coordinate. -/
def adaptedConfigMap {n : ℕ} (φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ))
    (gLast : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i.1 < n - 1 then φ q ⟨i.1, hi⟩ else gLast q

lemma adaptedConfigMap_def {n : ℕ} (φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ))
    (gLast : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    adaptedConfigMap φ gLast q = fun i ↦ if hi : i.1 < n - 1 then φ q ⟨i.1, hi⟩ else gLast q := rfl

@[simp, grind =] theorem adaptedConfigMap_apply_of_lt {n : ℕ}
    (φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)) (gLast : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) {i : Fin n} (hi : i.1 < n - 1) :
    adaptedConfigMap φ gLast q i = φ q ⟨i.1, hi⟩ := by simp [adaptedConfigMap_def, hi]

@[simp] theorem adaptedConfigMap_apply_of_ge {n : ℕ}
    (φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)) (gLast : (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) {i : Fin n} (hi : n - 1 ≤ i.1) :
    adaptedConfigMap φ gLast q i = gLast q := by simp [adaptedConfigMap_def, not_lt.mpr hi]

/-- Evaluating `adaptedConfigMap φ gLast` at the last coordinate `n - 1` returns `gLast q`. -/
theorem adaptedConfigMap_last {n : ℕ} (hn : 1 ≤ n)
    (φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)) (gLast : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    adaptedConfigMap φ gLast q ⟨n - 1, by omega⟩ = gLast q :=
  adaptedConfigMap_apply_of_ge φ gLast q le_rfl

private lemma coordJacobian_id_fin {n : ℕ} (z : Fin n → ℝ) :
    AdjointSensitivity.coordJacobian (id : (Fin n → ℝ) → (Fin n → ℝ)) z = 1 := by
  ext i j
  rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv differentiableAt_id,
    (hasFDerivAt_id z).fderiv, ContinuousLinearMap.id_apply, Pi.single_apply, Matrix.one_apply]

private lemma coordJacobian_mul_of_leftInv {n : ℕ}
    {h₁ h₂ : (Fin n → ℝ) → (Fin n → ℝ)} {W₁ W₂ : Set (Fin n → ℝ)} {q : Fin n → ℝ}
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hh₁ : ContDiffOn ℝ ∞ h₁ W₁) (hh₂ : ContDiffOn ℝ ∞ h₂ W₂)
    (hm : MapsTo h₁ W₁ W₂) (hlinv : ∀ x ∈ W₁, h₂ (h₁ x) = x) (hq : q ∈ W₁) :
    AdjointSensitivity.coordJacobian h₂ (h₁ q) * AdjointSensitivity.coordJacobian h₁ q = 1 := by
  have hh₁_diff := (hh₁.contDiffAt (hW₁.mem_nhds hq)).differentiableAt (by simp)
  have hh₂_diff := (hh₂.contDiffAt (hW₂.mem_nhds (hm hq))).differentiableAt (by simp)
  have hev : (h₂ ∘ h₁) =ᶠ[𝓝 q] id := Filter.Eventually.mono (hW₁.mem_nhds hq) hlinv
  rw [← AdjointSensitivity.coordJacobian_comp hh₁_diff hh₂_diff,
    AdjointSensitivity.coordJacobian_congr hev, coordJacobian_id_fin]

/-- **Local Adapted Configuration Diffeomorphism Theorem**:
given `1 ≤ n`, an open configuration domain `U_q ⊆ (Fin n → ℝ)`, `q₀ ∈ U_q`, and a smooth
`(n - 1)`-component map `φ` on `U_q` whose derivative `fderiv ℝ φ q₀` is surjective, there exist
open neighborhoods `U₀ ⊆ U_q` of `q₀` and `V₀`, a smooth scalar complement `gLast`, and a smooth
local inverse `gInv` on `V₀` making `adaptedConfigMap φ gLast` a smooth diffeomorphism between
`U₀` and `V₀` with invertible coordinate Jacobian everywhere on `U₀`. -/
theorem exists_adaptedConfigDiffeo {n : ℕ} (hn : 1 ≤ n)
    {φ : (Fin n → ℝ) → (Fin (n - 1) → ℝ)} {U_q : Set (Fin n → ℝ)} {q₀ : Fin n → ℝ}
    (hU : IsOpen U_q) (hq₀ : q₀ ∈ U_q) (hφ : ContDiffOn ℝ ∞ φ U_q)
    (hsurj : Function.Surjective (fderiv ℝ φ q₀)) :
    ∃ (U₀ V₀ : Set (Fin n → ℝ)) (gLast : (Fin n → ℝ) → ℝ)
      (gInv : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen U₀ ∧ IsOpen V₀ ∧ q₀ ∈ U₀ ∧ U₀ ⊆ U_q ∧
      ContDiffOn ℝ ∞ (adaptedConfigMap φ gLast) U₀ ∧ ContDiffOn ℝ ∞ gInv V₀ ∧
      MapsTo (adaptedConfigMap φ gLast) U₀ V₀ ∧ MapsTo gInv V₀ U₀ ∧
      (∀ q ∈ U₀, gInv (adaptedConfigMap φ gLast q) = q) ∧
      (∀ qBar ∈ V₀, adaptedConfigMap φ gLast (gInv qBar) = qBar) ∧
      (∀ q ∈ U₀, IsUnit (AdjointSensitivity.coordJacobian (adaptedConfigMap φ gLast) q)) := by
  let D : (Fin n → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) := fderiv ℝ φ q₀
  have hker_dim : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  obtain ⟨v₀, hv₀_ne, hv₀_span⟩ := finrank_eq_one_iff'.mp hker_dim
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, (v₀ : Fin n → ℝ) i₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hv₀_ne (Subtype.ext h0)
  let gLast : (Fin n → ℝ) → ℝ := fun q ↦ q i₀
  let g : (Fin n → ℝ) → (Fin n → ℝ) := adaptedConfigMap φ gLast
  have hg_smooth : ContDiffOn ℝ ∞ g U_q := contDiffOn_pi.mpr fun i ↦ by
    by_cases hi : i.1 < n - 1
    · rw [show (fun q ↦ g q i) = fun q ↦ φ q ⟨i.1, hi⟩ from
        funext fun q ↦ adaptedConfigMap_apply_of_lt φ gLast q hi]
      exact (contDiffOn_pi.mp hφ) ⟨i.1, hi⟩
    · rw [show (fun q ↦ g q i) = gLast from
        funext fun q ↦ adaptedConfigMap_apply_of_ge φ gLast q (Nat.le_of_not_lt hi)]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).contDiff.contDiffOn
  have hφ_diff := (hφ.contDiffAt (hU.mem_nhds hq₀)).differentiableAt (by simp)
  have hg_diff := (hg_smooth.contDiffAt (hU.mem_nhds hq₀)).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ g q₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    change fderiv ℝ g q₀ w = 0 at hw
    have hg_pi := fun k ↦ (differentiableAt_pi.mp hg_diff) k
    have hφ_pi := fun j ↦ (differentiableAt_pi.mp hφ_diff) j
    have hDw : D w = 0 := by
      ext j
      have h := congr_fun hw ⟨j.1, by omega⟩
      rw [fderiv_pi hg_pi, ContinuousLinearMap.pi_apply,
        show (fun q ↦ g q ⟨j.1, by omega⟩) = fun q ↦ φ q j from
          funext fun q ↦ adaptedConfigMap_apply_of_lt φ gLast q j.2] at h
      change fderiv ℝ φ q₀ w j = 0; rwa [fderiv_pi hφ_pi, ContinuousLinearMap.pi_apply]
    obtain ⟨c, hc⟩ := hv₀_span ⟨w, hDw⟩
    have hw_eq : w = c • (v₀ : Fin n → ℝ) := congr_arg Subtype.val hc.symm
    have hlast := congr_fun hw ⟨n - 1, by omega⟩
    rw [fderiv_pi hg_pi, ContinuousLinearMap.pi_apply,
      show (fun q ↦ g q ⟨n - 1, by omega⟩) = gLast from
        funext fun q ↦ adaptedConfigMap_last hn φ gLast q,
      show fderiv ℝ gLast q₀ w = w i₀ from by
        change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀) q₀ w = _
        rw [ContinuousLinearMap.fderiv]; rfl,
      hw_eq, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hlast
    exact hlast.elim (fun hc0 ↦ by simp [hw_eq, hc0]) fun hf ↦ absurd hf hi₀
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ g q₀).toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hq₀Θ, hΘU, hΘsymm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_smooth hU hq₀ (by simp)
      (e := e) (by ext v i; rfl)
  have hgU₀ : ContDiffOn ℝ ∞ g Θ.source := hg_smooth.mono hΘU
  have hm_g : MapsTo g Θ.source Θ.target := by rw [← hΘ]; exact Θ.mapsTo
  have hlinv : ∀ q ∈ Θ.source, Θ.symm (g q) = q := fun q hq ↦ by rw [← hΘ]; exact Θ.left_inv hq
  have hrinv : ∀ qBar ∈ Θ.target, g (Θ.symm qBar) = qBar :=
    fun qBar hqBar ↦ by rw [← hΘ]; exact Θ.right_inv hqBar
  refine ⟨Θ.source, Θ.target, gLast, Θ.symm, Θ.open_source, Θ.open_target, hq₀Θ, hΘU,
    hgU₀, hΘsymm, hm_g, Θ.mapsTo_symm, hlinv, hrinv, fun q hq ↦ ?_⟩
  have hr := coordJacobian_mul_of_leftInv Θ.open_target Θ.open_source hΘsymm hgU₀
    Θ.mapsTo_symm hrinv (hm_g hq)
  rw [hlinv q hq] at hr
  exact ⟨⟨AdjointSensitivity.coordJacobian g q, AdjointSensitivity.coordJacobian Θ.symm (g q),
    hr, coordJacobian_mul_of_leftInv Θ.open_source Θ.open_target hgU₀ hΘsymm hm_g hlinv hq⟩, rfl⟩

/-- Continuous linear equivalence packing a classical tangent-bundle state `(q, v)` into a single
`2n`-component vector `Fin (2 * n) → ℝ`. -/
def packStateEquiv (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (2 * n) → ℝ) where
  toLinearEquiv :=
    { toFun := fun qv k ↦ if hk : k.1 < n then qv.1 ⟨k.1, hk⟩ else qv.2 ⟨k.1 - n, by omega⟩
      map_add' := fun a b ↦ by
        ext k; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c a ↦ by
        ext k; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> rfl
      invFun := fun x ↦ (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨n + i.1, by omega⟩)
      left_inv := fun ⟨q, v⟩ ↦ Prod.ext (by ext i; simp [i.2])
        (by ext i; simp [show ¬ (n + i.1 < n) by omega])
      right_inv := fun x ↦ by
        ext k; dsimp only; split_ifs with hk
        · rfl
        · congr 1; ext; dsimp only; omega }
  continuous_toFun := continuous_pi fun k ↦ by
    by_cases hk : k.1 < n
    · rw [show (fun qv : (Fin n → ℝ) × (Fin n → ℝ) ↦
          if h : k.1 < n then qv.1 ⟨k.1, h⟩ else qv.2 ⟨k.1 - n, by omega⟩) =
          fun qv ↦ qv.1 ⟨k.1, hk⟩ from funext fun _ ↦ by simp [hk]]
      exact (continuous_apply _).comp continuous_fst
    · rw [show (fun qv : (Fin n → ℝ) × (Fin n → ℝ) ↦
          if h : k.1 < n then qv.1 ⟨k.1, h⟩ else qv.2 ⟨k.1 - n, by omega⟩) =
          fun qv ↦ qv.2 ⟨k.1 - n, by omega⟩ from funext fun _ ↦ by simp [hk]]
      exact (continuous_apply _).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (⟨i.1, by omega⟩ : Fin (2 * n))).prodMk
      (continuous_pi fun i ↦ continuous_apply (⟨n + i.1, by omega⟩ : Fin (2 * n)))

@[simp, grind =] theorem packStateEquiv_apply_of_lt {n : ℕ}
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) {k : Fin (2 * n)} (hk : k.1 < n) :
    packStateEquiv n qv k = qv.1 ⟨k.1, hk⟩ := by simp [packStateEquiv, hk]

@[simp, grind =] theorem packStateEquiv_apply_of_ge {n : ℕ}
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) {k : Fin (2 * n)} (hk : n ≤ k.1) :
    packStateEquiv n qv k = qv.2 ⟨k.1 - n, by omega⟩ := by simp [packStateEquiv, not_lt.mpr hk]

@[simp] theorem packStateEquiv_symm_apply {n : ℕ} (x : Fin (2 * n) → ℝ) :
    (packStateEquiv n).symm x = (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨n + i.1, by omega⟩) := by
  ext i <;> rfl

/-- Induced tangent-bundle state transformation `(q, v) ↦ (g(q), ∂_q g(q) *ᵥ v)` on
`(Fin n → ℝ) × (Fin n → ℝ)`. -/
noncomputable def tangentStateMap {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (g qv.1, AdjointSensitivity.coordJacobian g qv.1 *ᵥ qv.2)

lemma tangentStateMap_def {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) :
    tangentStateMap g qv = (g qv.1, AdjointSensitivity.coordJacobian g qv.1 *ᵥ qv.2) := rfl

@[simp, grind =] theorem tangentStateMap_fst {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) : (tangentStateMap g qv).1 = g qv.1 := rfl

@[simp, grind =] theorem tangentStateMap_snd {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (qv : (Fin n → ℝ) × (Fin n → ℝ)) :
    (tangentStateMap g qv).2 = AdjointSensitivity.coordJacobian g qv.1 *ᵥ qv.2 := rfl

/-- Packed `2n`-coordinate representation of `tangentStateMap g` on `Fin (2 * n) → ℝ` via
`packStateEquiv n`. -/
noncomputable def packedTangentStateMap {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
  packStateEquiv n (tangentStateMap g ((packStateEquiv n).symm x))

lemma packedTangentStateMap_def {n : ℕ} (g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin (2 * n) → ℝ) :
    packedTangentStateMap g x = packStateEquiv n (tangentStateMap g ((packStateEquiv n).symm x)) :=
  rfl

/-- Smooth invertibility of the induced tangent-bundle transformation `tangentStateMap g` on
`U₀ ×ˢ univ` with inverse `tangentStateMap gInv` on `V₀ ×ˢ univ`. -/
theorem tangentStateMap_diffeoOn {n : ℕ}
    {g gInv : (Fin n → ℝ) → (Fin n → ℝ)} {U₀ V₀ : Set (Fin n → ℝ)}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hg : ContDiffOn ℝ ∞ g U₀) (hgInv : ContDiffOn ℝ ∞ gInv V₀)
    (hmaps : MapsTo g U₀ V₀) (hmapsInv : MapsTo gInv V₀ U₀)
    (hleft : ∀ q ∈ U₀, gInv (g q) = q) (hright : ∀ qBar ∈ V₀, g (gInv qBar) = qBar) :
    ContDiffOn ℝ ∞ (tangentStateMap g) (U₀ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (tangentStateMap gInv) (V₀ ×ˢ univ) ∧
      MapsTo (tangentStateMap g) (U₀ ×ˢ univ) (V₀ ×ˢ univ) ∧
      MapsTo (tangentStateMap gInv) (V₀ ×ˢ univ) (U₀ ×ˢ univ) ∧
      (∀ qv ∈ U₀ ×ˢ (univ : Set (Fin n → ℝ)),
        tangentStateMap gInv (tangentStateMap g qv) = qv) ∧
      (∀ qvBar ∈ V₀ ×ˢ (univ : Set (Fin n → ℝ)),
        tangentStateMap g (tangentStateMap gInv qvBar) = qvBar) := by
  have hcd : ∀ {h : (Fin n → ℝ) → (Fin n → ℝ)} {W : Set (Fin n → ℝ)},
      IsOpen W → ContDiffOn ℝ ∞ h W → ContDiffOn ℝ ∞ (tangentStateMap h) (W ×ˢ univ) := by
    intro h W hW hh
    have hfst : MapsTo Prod.fst (W ×ˢ (univ : Set (Fin n → ℝ))) W := fun _ hp ↦ hp.1
    refine (hh.comp contDiffOn_fst hfst).prodMk (contDiffOn_pi.mpr fun i ↦ ?_)
    rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (AdjointSensitivity.coordJacobian h p.1 *ᵥ p.2) i) =
        fun p ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian h p.1 i k * p.2 k from
      funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
    refine ContDiffOn.sum fun k _ ↦ ?_
    have hfi : ContDiffOn ℝ ∞ (fderiv ℝ (fun q ↦ h q i)) W :=
      ((contDiffOn_pi.mp hh) i).fderiv_of_isOpen hW (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).contDiff.comp_contDiffOn
      (hfi.comp contDiffOn_fst hfst)).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.comp_contDiffOn
        contDiffOn_snd)
  have hinv_id : ∀ {h₁ h₂ : (Fin n → ℝ) → (Fin n → ℝ)} {W₁ W₂ : Set (Fin n → ℝ)},
      IsOpen W₁ → IsOpen W₂ → ContDiffOn ℝ ∞ h₁ W₁ → ContDiffOn ℝ ∞ h₂ W₂ →
        MapsTo h₁ W₁ W₂ → (∀ x ∈ W₁, h₂ (h₁ x) = x) →
        ∀ qv ∈ W₁ ×ˢ (univ : Set (Fin n → ℝ)),
          tangentStateMap h₂ (tangentStateMap h₁ qv) = qv := by
    intro h₁ h₂ W₁ W₂ hW₁ hW₂ hh₁ hh₂ hm hlinv ⟨q, v⟩ hqv
    refine Prod.ext (hlinv q hqv.1) ?_
    change AdjointSensitivity.coordJacobian h₂ (h₁ q) *ᵥ
      (AdjointSensitivity.coordJacobian h₁ q *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,
      coordJacobian_mul_of_leftInv hW₁ hW₂ hh₁ hh₂ hm hlinv hqv.1, Matrix.one_mulVec]
  exact ⟨hcd hU₀ hg, hcd hV₀ hgInv,
    fun p hp ↦ ⟨hmaps hp.1, trivial⟩, fun p hp ↦ ⟨hmapsInv hp.1, trivial⟩,
    hinv_id hU₀ hV₀ hg hgInv hmaps hleft, hinv_id hV₀ hU₀ hgInv hg hmapsInv hright⟩

private lemma differentiableAt_coordJacobian_entry {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (hg : ContDiffAt ℝ 2 g q) (i k : Fin n) :
    DifferentiableAt ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q := by
  have hfg : DifferentiableAt ℝ (fderiv ℝ (fun q' ↦ g q' i)) q :=
    (((contDiffAt_pi.mp hg) i).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp q hfg

private lemma hasFDerivAt_coordJacobian_mulVec_const {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (v : Fin n → ℝ)
    (hg : ContDiffAt ℝ 2 g q) (i : Fin n) :
    HasFDerivAt (fun q' ↦ (AdjointSensitivity.coordJacobian g q' *ᵥ v) i)
      (∑ k : Fin n, v k • fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q) q := by
  rw [show (fun q' ↦ (AdjointSensitivity.coordJacobian g q' *ᵥ v) i) =
      fun q' ↦ ∑ k : Fin n, v k • AdjointSensitivity.coordJacobian g q' i k from
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]]
  exact HasFDerivAt.fun_sum fun k _ ↦
    (differentiableAt_coordJacobian_entry hg i k).hasFDerivAt.const_smul (v k)

private def finSumEquivTwoMul (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨n + i.1, by omega⟩
  invFun k := if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.2]
    · simp [show ¬ (n + i.1 < n) by omega]
  right_inv k := by
    dsimp only; split_ifs with hk
    · rfl
    · ext; dsimp only; omega

private lemma coordJacobian_packedTangentStateMap_reindex {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (v : Fin n → ℝ)
    (hg : ContDiffAt ℝ 2 g q) :
    AdjointSensitivity.coordJacobian (packedTangentStateMap g) (packStateEquiv n (q, v)) =
      Matrix.reindex (finSumEquivTwoMul n) (finSumEquivTwoMul n)
        (Matrix.fromBlocks (AdjointSensitivity.coordJacobian g q) 0
          (AdjointSensitivity.coordJacobian
            (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ v) q)
          (AdjointSensitivity.coordJacobian g q)) := by
  have hg1 : DifferentiableAt ℝ g q := (hg.of_le one_le_two).differentiableAt one_ne_zero
  let prQ : (Fin (2 * n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) ⟨i.1, by omega⟩
  let prV : (Fin (2 * n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) ⟨n + i.1, by omega⟩
  let x₀ : Fin (2 * n) → ℝ := packStateEquiv n (q, v)
  have hprQ_x₀ : prQ x₀ = q := by ext i; simp [prQ, x₀, i.2]
  have hprV_x₀ : prV x₀ = v := by
    ext i
    simp [prV, x₀, packStateEquiv_apply_of_ge _ (show n ≤ (⟨n + i.1, by omega⟩ : Fin (2 * n)).1
      by simp)]
  have hsingle_inl : ∀ j : Fin n,
      prQ (Pi.single (finSumEquivTwoMul n (Sum.inl j)) 1) = Pi.single j 1 ∧
        prV (Pi.single (finSumEquivTwoMul n (Sum.inl j)) 1) = 0 := fun j ↦ by
    refine ⟨?_, ?_⟩ <;> ext k
    · simp [prQ, finSumEquivTwoMul, Pi.single_apply, Fin.ext_iff]
    · simp [prV, finSumEquivTwoMul, Fin.ext_iff, show n + k.1 ≠ j.1 by omega]
  have hsingle_inr : ∀ j : Fin n,
      prQ (Pi.single (finSumEquivTwoMul n (Sum.inr j)) 1) = 0 ∧
        prV (Pi.single (finSumEquivTwoMul n (Sum.inr j)) 1) = Pi.single j 1 := fun j ↦ by
    refine ⟨?_, ?_⟩ <;> ext k
    · simp [prQ, finSumEquivTwoMul, Fin.ext_iff, show k.1 ≠ n + j.1 by omega]
    · simp [prV, finSumEquivTwoMul, Pi.single_apply, Fin.ext_iff]
  ext r c
  obtain ⟨r', rfl⟩ := (finSumEquivTwoMul n).surjective r
  obtain ⟨c', rfl⟩ := (finSumEquivTwoMul n).surjective c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases r' with i | i
  · have hrow : (fun x ↦ packedTangentStateMap g x (finSumEquivTwoMul n (Sum.inl i))) =
        fun x ↦ g (prQ x) i := funext fun x ↦ by
      rw [packedTangentStateMap_def, packStateEquiv_symm_apply]
      exact packStateEquiv_apply_of_lt _ i.2
    have hgi_diff : DifferentiableAt ℝ (fun q' ↦ g q' i) (prQ x₀) := by
      rw [hprQ_x₀]; exact (differentiableAt_pi.mp hg1) i
    have hfd : HasFDerivAt (fun x ↦ g (prQ x) i) ((fderiv ℝ (fun q' ↦ g q' i) q).comp prQ) x₀ := by
      rw [← hprQ_x₀]
      exact HasFDerivAt.comp (g := fun q' ↦ g q' i) (f := prQ) x₀ hgi_diff.hasFDerivAt
        prQ.hasFDerivAt
    rcases c' with j | j
    · rw [AdjointSensitivity.coordJacobian_apply, hrow, hfd.fderiv,
        ContinuousLinearMap.comp_apply, (hsingle_inl j).1]; rfl
    · rw [AdjointSensitivity.coordJacobian_apply, hrow, hfd.fderiv,
        ContinuousLinearMap.comp_apply, (hsingle_inr j).1, map_zero,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have hrow : (fun x ↦ packedTangentStateMap g x (finSumEquivTwoMul n (Sum.inr i))) =
        fun x ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g (prQ x) i k * prV x k :=
      funext fun x ↦ by
        rw [packedTangentStateMap_def, packStateEquiv_symm_apply,
          packStateEquiv_apply_of_ge _ (show n ≤ (finSumEquivTwoMul n (Sum.inr i)).1 by
            simp [finSumEquivTwoMul])]
        simp [finSumEquivTwoMul, Matrix.mulVec, dotProduct, prQ, prV]
    have hfd : HasFDerivAt
        (fun x ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g (prQ x) i k * prV x k)
        (∑ k : Fin n,
          (AdjointSensitivity.coordJacobian g q i k •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp prV) +
            v k • ((fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q).comp prQ)))
        x₀ := HasFDerivAt.fun_sum fun k _ ↦ by
      have hd : DifferentiableAt ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k)
          (prQ x₀) := by rw [hprQ_x₀]; exact differentiableAt_coordJacobian_entry hg i k
      have h1 : HasFDerivAt (fun x ↦ AdjointSensitivity.coordJacobian g (prQ x) i k)
          ((fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q).comp prQ) x₀ := by
        rw [← hprQ_x₀]
        exact HasFDerivAt.comp (g := fun q' ↦ AdjointSensitivity.coordJacobian g q' i k)
          (f := prQ) x₀ hd.hasFDerivAt prQ.hasFDerivAt
      have h2 : HasFDerivAt (fun x ↦ prV x k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp prV) x₀ :=
        ((ContinuousLinearMap.proj (R := ℝ) k).comp prV).hasFDerivAt
      have hmul : HasFDerivAt
          (fun x ↦ AdjointSensitivity.coordJacobian g (prQ x) i k * prV x k)
          (AdjointSensitivity.coordJacobian g (prQ x₀) i k •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp prV) +
            prV x₀ k •
              ((fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) q).comp prQ))
          x₀ := h1.mul h2
      rwa [hprQ_x₀, hprV_x₀] at hmul
    rcases c' with j | j
    · rw [AdjointSensitivity.coordJacobian_apply, hrow, hfd.fderiv]
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, (hsingle_inl j).1, (hsingle_inl j).2, Pi.zero_apply,
        mul_zero, zero_add, smul_eq_mul, Matrix.fromBlocks_apply₂₁,
        AdjointSensitivity.coordJacobian_apply,
        (hasFDerivAt_coordJacobian_mulVec_const v hg i).fderiv]
    · rw [AdjointSensitivity.coordJacobian_apply, hrow, hfd.fderiv]
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, (hsingle_inr j).1, (hsingle_inr j).2, map_zero, mul_zero,
        add_zero, smul_eq_mul, Matrix.fromBlocks_apply₂₂, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Block lower-triangular structure of the `2n × 2n` coordinate Jacobian of
`packedTangentStateMap g`: its upper-right `n × n` block vanishes identically and its two `n × n`
diagonal blocks both equal `coordJacobian g q`. -/
theorem coordJacobian_packedTangentStateMap_blocks {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (v : Fin n → ℝ) (hg : ContDiffAt ℝ 2 g q) :
    (∀ i j : Fin n,
      AdjointSensitivity.coordJacobian (packedTangentStateMap g) (packStateEquiv n (q, v))
          ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = AdjointSensitivity.coordJacobian g q i j) ∧
    (∀ i j : Fin n,
      AdjointSensitivity.coordJacobian (packedTangentStateMap g) (packStateEquiv n (q, v))
          ⟨i.1, by omega⟩ ⟨n + j.1, by omega⟩ = 0) ∧
    (∀ i j : Fin n,
      AdjointSensitivity.coordJacobian (packedTangentStateMap g) (packStateEquiv n (q, v))
          ⟨n + i.1, by omega⟩ ⟨n + j.1, by omega⟩ = AdjointSensitivity.coordJacobian g q i j) := by
  rw [coordJacobian_packedTangentStateMap_reindex v hg]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change Matrix.reindex (finSumEquivTwoMul n) (finSumEquivTwoMul n) _
      (finSumEquivTwoMul n (Sum.inl i)) (finSumEquivTwoMul n (Sum.inl j)) = _; simp
  · change Matrix.reindex (finSumEquivTwoMul n) (finSumEquivTwoMul n) _
      (finSumEquivTwoMul n (Sum.inl i)) (finSumEquivTwoMul n (Sum.inr j)) = 0; simp
  · change Matrix.reindex (finSumEquivTwoMul n) (finSumEquivTwoMul n) _
      (finSumEquivTwoMul n (Sum.inr i)) (finSumEquivTwoMul n (Sum.inr j)) = _; simp

/-- Determinant identity for the `2n × 2n` coordinate Jacobian of `packedTangentStateMap g`:
`det (∂_{(q, v)} T_g) = (det (∂_q g)) * (det (∂_q g))`. -/
theorem det_coordJacobian_packedTangentStateMap {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (v : Fin n → ℝ) (hg : ContDiffAt ℝ 2 g q) :
    (AdjointSensitivity.coordJacobian (packedTangentStateMap g) (packStateEquiv n (q, v))).det =
      (AdjointSensitivity.coordJacobian g q).det * (AdjointSensitivity.coordJacobian g q).det := by
  rw [coordJacobian_packedTangentStateMap_reindex v hg, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₁₂]

/-- The `2n × 2n` coordinate Jacobian of `packedTangentStateMap g` at `(q, v)` is invertible if and
only if the `n × n` configuration Jacobian `coordJacobian g q` is invertible. -/
theorem isUnit_coordJacobian_packedTangentStateMap_iff {n : ℕ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (v : Fin n → ℝ) (hg : ContDiffAt ℝ 2 g q) :
    IsUnit (AdjointSensitivity.coordJacobian (packedTangentStateMap g)
        (packStateEquiv n (q, v))) ↔ IsUnit (AdjointSensitivity.coordJacobian g q) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, det_coordJacobian_packedTangentStateMap v hg, mul_self_ne_zero]

/-- Transformed acceleration vector field in adapted tangent coordinates
`(qBar, vBar) = tangentStateMap g (q, v)` with inverse configuration map `gInv`. -/
noncomputable def transformedAccel {n m : ℕ} (g gInv : (Fin n → ℝ) → (Fin n → ℝ))
    (f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (qvuBar : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ)) : Fin n → ℝ :=
  let qv := tangentStateMap gInv (qvuBar.1, qvuBar.2.1)
  AdjointSensitivity.coordJacobian g qv.1 *ᵥ f (qv.1, qv.2, qvuBar.2.2) +
    AdjointSensitivity.coordJacobian
      (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) qv.1 *ᵥ qv.2

lemma transformedAccel_def {n m : ℕ} (g gInv : (Fin n → ℝ) → (Fin n → ℝ))
    (f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (qvuBar : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ)) :
    transformedAccel g gInv f qvuBar =
      let qv := tangentStateMap gInv (qvuBar.1, qvuBar.2.1)
      AdjointSensitivity.coordJacobian g qv.1 *ᵥ f (qv.1, qv.2, qvuBar.2.2) +
        AdjointSensitivity.coordJacobian
          (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ qv.2) qv.1 *ᵥ qv.2 := rfl

/-- Velocity-parity preservation of `transformedAccel`: if `f(q, -v, u) = f(q, v, u)`, then
`transformedAccel g gInv f (qBar, -vBar, u) = transformedAccel g gInv f (qBar, vBar, u)`. -/
theorem transformedAccel_neg_vel {n m : ℕ} (g gInv : (Fin n → ℝ) → (Fin n → ℝ))
    {f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    (hf : ∀ q v u, f (q, -v, u) = f (q, v, u)) (qBar vBar : Fin n → ℝ) (u : Fin m → ℝ) :
    transformedAccel g gInv f (qBar, -vBar, u) = transformedAccel g gInv f (qBar, vBar, u) := by
  simp only [transformedAccel_def, tangentStateMap_def, Matrix.mulVec_neg, hf]
  congr 1
  have hjac_neg : ∀ q₀ w : Fin n → ℝ,
      AdjointSensitivity.coordJacobian
        (fun q' ↦ -(AdjointSensitivity.coordJacobian g q' *ᵥ w)) q₀ =
        -AdjointSensitivity.coordJacobian
          (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ w) q₀ := fun q₀ w ↦ by
    ext i j; simp only [AdjointSensitivity.coordJacobian_apply, Pi.neg_apply, Matrix.neg_apply]
    rw [fderiv_fun_neg, neg_apply]
  rw [hjac_neg, Matrix.neg_mulVec, neg_neg]

/-- **Tangent-Bundle Trajectory Pushforward**: along any classical state-space solution
`HasDerivAt q (v t) t` and `HasDerivAt v (f (q t, v t, u t)) t` with `q t ∈ U₀`, the transformed
trajectory `(qBar s, vBar s) := tangentStateMap g (q s, v s)` satisfies
`HasDerivAt qBar (vBar t) t` and
`HasDerivAt vBar (transformedAccel g gInv f (qBar t, vBar t, u t)) t`. -/
theorem hasDerivAt_tangentStateMap {n m : ℕ}
    {g gInv : (Fin n → ℝ) → (Fin n → ℝ)} {U₀ V₀ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) × (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {q v : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hg : ContDiffOn ℝ ∞ g U₀) (hgInv : ContDiffOn ℝ ∞ gInv V₀)
    (hmaps : MapsTo g U₀ V₀) (hmapsInv : MapsTo gInv V₀ U₀)
    (hleft : ∀ x ∈ U₀, gInv (g x) = x) (hright : ∀ y ∈ V₀, g (gInv y) = y) (hqt : q t ∈ U₀)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (f (q t, v t, u t)) t) :
    HasDerivAt (fun s ↦ (tangentStateMap g (q s, v s)).1)
        ((tangentStateMap g (q t, v t)).2) t ∧
      HasDerivAt (fun s ↦ (tangentStateMap g (q s, v s)).2)
        (transformedAccel g gInv f
          ((tangentStateMap g (q t, v t)).1, (tangentStateMap g (q t, v t)).2, u t)) t := by
  have hgAt : ContDiffAt ℝ 2 g (q t) := (hg.contDiffAt (hU₀.mem_nhds hqt)).of_le (by simp)
  have hg1 : DifferentiableAt ℝ g (q t) := (hgAt.of_le one_le_two).differentiableAt one_ne_zero
  have hinv_qt := (tangentStateMap_diffeoOn hU₀ hV₀ hg hgInv hmaps hmapsInv hleft
    hright).2.2.2.2.1 (q t, v t) ⟨hqt, trivial⟩
  have hqBar : HasDerivAt (fun s ↦ g (q s))
      (AdjointSensitivity.coordJacobian g (q t) *ᵥ v t) t := by
    rw [AdjointSensitivity.coordJacobian_mulVec hg1]; exact hg1.hasFDerivAt.comp_hasDerivAt t hq
  refine ⟨hqBar, ?_⟩
  rw [transformedAccel_def, hinv_qt]; simp only [tangentStateMap_snd]
  have hconv_diff : DifferentiableAt ℝ
      (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ v t) (q t) :=
    differentiableAt_pi.mpr fun i ↦
      (hasFDerivAt_coordJacobian_mulVec_const (v t) hgAt i).differentiableAt
  rw [hasDerivAt_pi]; intro i
  rw [show (fun s ↦ (AdjointSensitivity.coordJacobian g (q s) *ᵥ v s) i) =
      fun s ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g (q s) i k * v s k from
    funext fun _ ↦ by simp [Matrix.mulVec, dotProduct]]
  have hsum_hd : HasDerivAt
      (fun s ↦ ∑ k : Fin n, AdjointSensitivity.coordJacobian g (q s) i k * v s k)
      (∑ k : Fin n,
        ((fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) (q t) (v t)) * v t k +
          AdjointSensitivity.coordJacobian g (q t) i k * f (q t, v t, u t) k)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      ((differentiableAt_coordJacobian_entry hgAt i k).hasFDerivAt.comp_hasDerivAt t hq).mul
        ((hasDerivAt_pi.mp hv) k)
  have hconv_val :
      (AdjointSensitivity.coordJacobian
        (fun q' ↦ AdjointSensitivity.coordJacobian g q' *ᵥ v t) (q t) *ᵥ v t) i =
        ∑ k : Fin n,
          (fderiv ℝ (fun q' ↦ AdjointSensitivity.coordJacobian g q' i k) (q t) (v t)) * v t k := by
    rw [AdjointSensitivity.coordJacobian_mulVec hconv_diff,
      fderiv_pi (fun r ↦ (differentiableAt_pi.mp hconv_diff) r), ContinuousLinearMap.pi_apply,
      (hasFDerivAt_coordJacobian_mulVec_const (v t) hgAt i).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  convert hsum_hd using 1
  rw [Pi.add_apply, hconv_val, Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct]; exact add_comm _ _

/-- Compatibility of `tangentStateMap g` with `jetTotalDeriv`: composing a differentiable
configuration parameterization `F_q` with `g` transforms `(F_q, jetTotalDeriv F_q)` via
`tangentStateMap g`. -/
theorem tangentStateMap_jetTotalDeriv {n m : ℕ} {B : Fin m → ℤ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {F_q : JetSpace 0 B → (Fin n → ℝ)} {Y : JetSpace 0 (B + 1)}
    (hF : DifferentiableAt ℝ F_q (jetRestrict le_rfl (le_add_one_jetBound B) Y))
    (hg : DifferentiableAt ℝ g (F_q (jetRestrict le_rfl (le_add_one_jetBound B) Y))) :
    ((g ∘ F_q) (jetRestrict le_rfl (le_add_one_jetBound B) Y), jetTotalDeriv (g ∘ F_q) Y) =
      tangentStateMap g (F_q (jetRestrict le_rfl (le_add_one_jetBound B) Y),
        jetTotalDeriv F_q Y) := by
  refine Prod.ext rfl ?_
  rw [jetTotalDeriv_eq_fderiv (hg.comp _ hF), fderiv_comp _ hg hF, ContinuousLinearMap.comp_apply,
    ← jetTotalDeriv_eq_fderiv hF, tangentStateMap_snd, AdjointSensitivity.coordJacobian_mulVec hg]

end AdaptedSubmersion

/-! ### 3. Rathinam–Murray Constraint and Equilibrium Velocity-Jacobian Vanishing -/

section ParityEquilibrium

/-- Equilibrium multi-index jet `(y_s, 0, …, 0) ∈ JetSpace 0 B` associated with a constant output
value `y_s : Fin m → ℝ`, taking value `y_s j` at derivative order `0` and `0` at all positive
derivative orders. -/
def equilibriumJet {m : ℕ} {B : Fin m → ℤ} (y_s : Fin m → ℝ) : JetSpace 0 B :=
  fun p ↦ if p.order = 0 then y_s p.comp else 0

lemma equilibriumJet_def {m : ℕ} {B : Fin m → ℤ} (y_s : Fin m → ℝ) :
    equilibriumJet (B := B) y_s = fun p ↦ if p.order = 0 then y_s p.comp else 0 := rfl

@[simp, grind =] theorem equilibriumJet_apply {m : ℕ} {B : Fin m → ℤ}
    (y_s : Fin m → ℝ) (p : JetIdx 0 B) :
    equilibriumJet y_s p = if p.order = 0 then y_s p.comp else 0 := rfl

@[simp] theorem jetRestrict_equilibriumJet {m : ℕ} {B₁ B₂ : Fin m → ℤ}
    (hB : B₂ ≤ B₁) (y_s : Fin m → ℝ) :
    jetRestrict le_rfl hB (equilibriumJet (B := B₁) y_s) = equilibriumJet (B := B₂) y_s := by
  ext p; simp

@[simp] theorem jetShiftCLM_equilibriumJet {m : ℕ} (B : Fin m → ℤ) (y_s : Fin m → ℝ) :
    jetShiftCLM B (equilibriumJet (B := B + 1) y_s) = 0 := by ext p; simp

/-- The jet prolongation of a constant output trajectory `fun _ ↦ y_s` equals `equilibriumJet y_s`
at every time `t`. -/
@[simp] theorem jetProlong_const {m : ℕ} (B : Fin m → ℤ) (y_s : Fin m → ℝ) (t : ℝ) :
    jetProlong 0 B (fun _ ↦ y_s) t = equilibriumJet y_s := by
  ext ⟨j, α, _, _⟩; cases α with | zero => simp | succ k => simp [iteratedDeriv_succ']

/-- Continuous linear time-reversal involution on `JetSpace 0 B` multiplying each jet coordinate
`(j, α)` by `(-1) ^ α`, flipping odd derivative orders
`(y_{[0]}, -y_{[1]}, y_{[2]}, -y_{[3]}, …)`. -/
noncomputable def parityFlipJet {m : ℕ} {B : Fin m → ℤ} : JetSpace 0 B ≃L[ℝ] JetSpace 0 B where
  toLinearEquiv :=
    { toFun := fun Y p ↦ (-1 : ℝ) ^ p.order * Y p
      map_add' := fun _ _ ↦ by ext p; exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by ext p; exact mul_left_comm _ _ _
      invFun := fun Y p ↦ (-1 : ℝ) ^ p.order * Y p
      left_inv := fun Y ↦ by ext p; dsimp only; rw [← mul_assoc, ← mul_pow]; norm_num
      right_inv := fun Y ↦ by ext p; dsimp only; rw [← mul_assoc, ← mul_pow]; norm_num }
  continuous_toFun := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)
  continuous_invFun := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)

@[simp, grind =] theorem parityFlipJet_apply {m : ℕ} {B : Fin m → ℤ}
    (Y : JetSpace 0 B) (p : JetIdx 0 B) : parityFlipJet Y p = (-1 : ℝ) ^ p.order * Y p := rfl

@[simp] theorem parityFlipJet_symm {m : ℕ} {B : Fin m → ℤ} :
    (parityFlipJet (m := m) (B := B)).symm = parityFlipJet := by ext Y p; rfl

@[simp] theorem parityFlipJet_involutive {m : ℕ} {B : Fin m → ℤ} (Y : JetSpace 0 B) :
    parityFlipJet (parityFlipJet Y) = Y := by ext p; simp [← mul_assoc, ← mul_pow]

@[simp] theorem parityFlipJet_equilibriumJet {m : ℕ} {B : Fin m → ℤ} (y_s : Fin m → ℝ) :
    parityFlipJet (equilibriumJet (B := B) y_s) = equilibriumJet y_s := by
  ext ⟨j, α, _, _⟩; cases α <;> simp

@[simp] theorem jetRestrict_parityFlipJet {m : ℕ} {B₁ B₂ : Fin m → ℤ}
    (hB : B₂ ≤ B₁) (Y : JetSpace 0 B₁) :
    jetRestrict le_rfl hB (parityFlipJet Y) = parityFlipJet (jetRestrict le_rfl hB Y) := by
  ext p; simp

/-- At `t = 0`, the jet prolongation of a time-reversed curve `s ↦ y (-s)` equals `parityFlipJet`
applied to `jetProlong 0 B y 0`. -/
theorem jetProlong_comp_neg_zero {m : ℕ} (B : Fin m → ℤ) (y : ℝ → Fin m → ℝ) :
    jetProlong 0 B (fun s ↦ y (-s)) 0 = parityFlipJet (jetProlong 0 B y 0) := by
  ext p; simpa using jetProlong_comp_neg 0 B y 0 p

/-- Rathinam–Murray reduced unactuated Euler–Lagrange residual
`∑ k, α_k(y_{[0]}, q̄^n) y^k_{[2]} + ∑ l, ∑ k, β_{l k}(y_{[0]}, q̄^n) y^l_{[1]} y^k_{[1]} +`
`γ(y_{[0]}, q̄^n)` on `JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))`. -/
noncomputable def rathinamMurrayResidual {m : ℕ}
    (αCoeff : (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (βCoeff : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (γCoeff : (Fin m → ℝ) → ℝ → ℝ)
    (qBarN : ℝ) (Y : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))) : ℝ :=
  let y₀ : Fin m → ℝ := fun j ↦ Y ⟨j, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩
  let y₁ : Fin m → ℝ := fun j ↦ Y ⟨j, 1, Nat.zero_le _, (by decide : ((1 : ℕ) : ℤ) ≤ 2)⟩
  let y₂ : Fin m → ℝ := fun j ↦ Y ⟨j, 2, Nat.zero_le _, le_rfl⟩
  (∑ k : Fin m, αCoeff y₀ qBarN k * y₂ k) +
    (∑ l : Fin m, ∑ k : Fin m, βCoeff y₀ qBarN l k * y₁ l * y₁ k) + γCoeff y₀ qBarN

lemma rathinamMurrayResidual_def {m : ℕ}
    (αCoeff : (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (βCoeff : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (γCoeff : (Fin m → ℝ) → ℝ → ℝ)
    (qBarN : ℝ) (Y : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))) :
    rathinamMurrayResidual αCoeff βCoeff γCoeff qBarN Y =
      let y₀ : Fin m → ℝ := fun j ↦ Y ⟨j, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩
      let y₁ : Fin m → ℝ := fun j ↦ Y ⟨j, 1, Nat.zero_le _, (by decide : ((1 : ℕ) : ℤ) ≤ 2)⟩
      let y₂ : Fin m → ℝ := fun j ↦ Y ⟨j, 2, Nat.zero_le _, le_rfl⟩
      (∑ k : Fin m, αCoeff y₀ qBarN k * y₂ k) +
        (∑ l : Fin m, ∑ k : Fin m, βCoeff y₀ qBarN l k * y₁ l * y₁ k) + γCoeff y₀ qBarN := rfl

/-- Parity invariance of the Rathinam–Murray residual under `parityFlipJet`: because first-order
derivatives `y_{[1]}` enter purely quadratically while `y_{[0]}` and `y_{[2]}` have even order,
`rathinamMurrayResidual` is invariant under `y_{[1]} ↦ -y_{[1]}`. -/
@[simp] theorem rathinamMurrayResidual_parityFlipJet {m : ℕ}
    (αCoeff : (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (βCoeff : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ)
    (γCoeff : (Fin m → ℝ) → ℝ → ℝ)
    (qBarN : ℝ) (Y : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))) :
    rathinamMurrayResidual αCoeff βCoeff γCoeff qBarN (parityFlipJet Y) =
      rathinamMurrayResidual αCoeff βCoeff γCoeff qBarN Y := by
  simp only [rathinamMurrayResidual_def, parityFlipJet_apply, pow_zero, one_mul, pow_one]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Local Parity-Symmetric Implicit Solution of the Rathinam–Murray Constraint**:
around any regular root `(qBarN₀, Y₀)` with `parityFlipJet Y₀ = Y₀` (in particular any equilibrium
jet `Y₀ = equilibriumJet y_s`) where `αCoeff`, `βCoeff`, `γCoeff` are smooth and
`∂_{qBarN} rathinamMurrayResidual(qBarN₀, Y₀) ≠ 0`, `AdjointSensitivity.exists_implicitStateMap`
produces a `parityFlipJet`-invariant open neighborhood `W` of `Y₀` and a smooth implicit solution
`F_qBarN : JetSpace 0 2 → ℝ` satisfying `F_qBarN (parityFlipJet Y) = F_qBarN Y` for all `Y ∈ W`. -/
theorem exists_rathinamMurrayImplicitSolution {m : ℕ}
    {αCoeff : (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {βCoeff : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {γCoeff : (Fin m → ℝ) → ℝ → ℝ}
    {U_y : Set (Fin m → ℝ)} {U_r : Set ℝ}
    {qBarN₀ : ℝ} {Y₀ : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))}
    (hUy : IsOpen U_y) (hUr : IsOpen U_r)
    (hα : ∀ k : Fin m, ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ αCoeff p.1 p.2 k) (U_y ×ˢ U_r))
    (hβ : ∀ l k : Fin m,
      ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ βCoeff p.1 p.2 l k) (U_y ×ˢ U_r))
    (hγ : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ γCoeff p.1 p.2) (U_y ×ˢ U_r))
    (hY₀U : (fun j : Fin m ↦ Y₀ ⟨j, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩) ∈ U_y)
    (hq₀U : qBarN₀ ∈ U_r) (hY₀_sym : parityFlipJet Y₀ = Y₀)
    (hroot : rathinamMurrayResidual αCoeff βCoeff γCoeff qBarN₀ Y₀ = 0)
    (hreg : deriv (fun r ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff r Y₀) qBarN₀ ≠ 0) :
    ∃ (W : Set (JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))))
      (F_qBarN : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ)) → ℝ),
      IsOpen W ∧ Y₀ ∈ W ∧ (∀ Y ∈ W, parityFlipJet Y ∈ W) ∧
      ContDiffOn ℝ ∞ F_qBarN W ∧ F_qBarN Y₀ = qBarN₀ ∧
      (∀ Y ∈ W, rathinamMurrayResidual αCoeff βCoeff γCoeff (F_qBarN Y) Y = 0) ∧
      (∀ Y ∈ W, F_qBarN (parityFlipJet Y) = F_qBarN Y) := by
  let B₂ : Fin m → ℤ := fun _ ↦ 2
  let sl₀ : JetSpace 0 B₂ →L[ℝ] (Fin m → ℝ) :=
    jetSliceCLM 0 le_rfl (fun _ ↦ (by decide : ((0 : ℕ) : ℤ) ≤ 2))
  let sl₁ : JetSpace 0 B₂ →L[ℝ] (Fin m → ℝ) :=
    jetSliceCLM (fun _ ↦ 1) (fun _ ↦ Nat.zero_le _) (fun _ ↦ (by decide : ((1 : ℕ) : ℤ) ≤ 2))
  let sl₂ : JetSpace 0 B₂ →L[ℝ] (Fin m → ℝ) :=
    jetSliceCLM (fun _ ↦ 2) (fun _ ↦ Nat.zero_le _) (fun _ ↦ le_rfl)
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let Ω : Set ((Fin 1 → ℝ) × JetSpace 0 B₂) := (pr0 ⁻¹' U_r) ×ˢ (sl₀ ⁻¹' U_y)
  have hΩ_open : IsOpen Ω := (hUr.preimage pr0.continuous).prod (hUy.preimage sl₀.continuous)
  let x₀ : Fin 1 → ℝ := fun _ ↦ qBarN₀
  have hmem : (x₀, Y₀) ∈ Ω := ⟨hq₀U, hY₀U⟩
  let g : (Fin 1 → ℝ) → JetSpace 0 B₂ → (Fin 1 → ℝ) :=
    fun x Y _ ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff (x 0) Y
  have hpair_cd : ContDiffOn ℝ ∞ (fun p : (Fin 1 → ℝ) × JetSpace 0 B₂ ↦ (sl₀ p.2, pr0 p.1)) Ω :=
    (sl₀.contDiff.comp_contDiffOn contDiffOn_snd).prodMk
      (pr0.contDiff.comp_contDiffOn contDiffOn_fst)
  have hpair_maps : MapsTo (fun p : (Fin 1 → ℝ) × JetSpace 0 B₂ ↦ (sl₀ p.2, pr0 p.1))
      Ω (U_y ×ˢ U_r) := fun p hp ↦ ⟨hp.2, hp.1⟩
  have hg_cd : ContDiffOn ℝ ∞ (Function.uncurry g) Ω := contDiffOn_pi.mpr fun _ ↦
    ((ContDiffOn.sum fun k _ ↦ ((hα k).comp hpair_cd hpair_maps).mul
      (((ContinuousLinearMap.proj (R := ℝ) k).comp sl₂).contDiff.comp_contDiffOn
        contDiffOn_snd)).add
      (ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun k _ ↦
        (((hβ l k).comp hpair_cd hpair_maps).mul
          (((ContinuousLinearMap.proj (R := ℝ) l).comp sl₁).contDiff.comp_contDiffOn
            contDiffOn_snd)).mul
          (((ContinuousLinearMap.proj (R := ℝ) k).comp sl₁).contDiff.comp_contDiffOn
            contDiffOn_snd))).add (hγ.comp hpair_cd hpair_maps)
  have hscalar_diff : DifferentiableAt ℝ
      (fun r : ℝ ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff r Y₀) qBarN₀ :=
    (((contDiffOn_pi.mp hg_cd 0).contDiffAt (hΩ_open.mem_nhds hmem)).comp qBarN₀
      (((contDiff_pi.mpr fun _ ↦ contDiff_id).prodMk contDiff_const).contDiffAt)).differentiableAt
      (by simp)
  have hjac_unit : IsUnit (AdjointSensitivity.partialJacX g x₀ Y₀) := by
    rw [AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero, Matrix.det_fin_one,
      AdjointSensitivity.partialJacX_apply]
    have hcomp : HasFDerivAt
        (fun x : Fin 1 → ℝ ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff (pr0 x) Y₀)
        ((fderiv ℝ (fun r ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff r Y₀) qBarN₀).comp pr0)
        x₀ :=
      HasFDerivAt.comp (g := fun r ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff r Y₀)
        (f := pr0) x₀ hscalar_diff.hasFDerivAt pr0.hasFDerivAt
    change fderiv ℝ (fun x : Fin 1 → ℝ ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff (pr0 x) Y₀)
      x₀ (Pi.single 0 1) ≠ 0
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      show pr0 (Pi.single 0 1) = (1 : ℝ) by simp [pr0], ← deriv]
    exact hreg
  obtain ⟨W₀, V₀, xMap, hW₀_open, hV₀_open, _, _, hY₀W₀, hxMap₀, hxMap_cd, hxMap_spec, huniq⟩ :=
    AdjointSensitivity.exists_implicitStateMap hΩ_open hg_cd (by simp) hmem
      (by ext _; exact hroot) hjac_unit
  let W₁ : Set (JetSpace 0 B₂) := W₀ ∩ (fun Y ↦ (xMap Y, parityFlipJet Y)) ⁻¹' V₀
  have hW₁_open : IsOpen W₁ :=
    (hxMap_cd.continuousOn.prodMk parityFlipJet.continuous.continuousOn).isOpen_inter_preimage
      hW₀_open hV₀_open
  have hY₀W₁ : Y₀ ∈ W₁ := ⟨hY₀W₀, by
    change (xMap Y₀, parityFlipJet Y₀) ∈ V₀; rw [hxMap₀, hY₀_sym]
    have h0 := (hxMap_spec Y₀ hY₀W₀).1; rwa [hxMap₀] at h0⟩
  refine ⟨W₁ ∩ parityFlipJet ⁻¹' W₁, fun Y ↦ xMap Y 0,
    hW₁_open.inter (hW₁_open.preimage parityFlipJet.continuous),
    ⟨hY₀W₁, by simpa [hY₀_sym] using hY₀W₁⟩,
    fun Y hY ↦ ⟨hY.2, by simpa using hY.1⟩,
    pr0.contDiff.comp_contDiffOn (hxMap_cd.mono fun _ hY ↦ hY.1.1),
    congr_fun hxMap₀ 0, fun Y hY ↦ congr_fun (hxMap_spec Y hY.1.1).2.1 0, fun Y hY ↦ ?_⟩
  have hgFlip : g (xMap Y) (parityFlipJet Y) = 0 := by
    ext _; change rathinamMurrayResidual αCoeff βCoeff γCoeff (xMap Y 0) (parityFlipJet Y) = 0
    rw [rathinamMurrayResidual_parityFlipJet]; exact congr_fun (hxMap_spec Y hY.1.1).2.1 0
  exact (congr_fun (((huniq (xMap Y) (parityFlipJet Y) hY.1.2).mp hgFlip).2) 0).symm

/-- For any map `F_q : JetSpace 0 B → (ι → ℝ)` invariant under `parityFlipJet` on an open
neighborhood `Ω` of a `parityFlipJet`-fixed point `Y₀`, every first-order velocity partial
derivative `∂(F_q)_r / ∂y^i_{[1]}(Y₀)` vanishes. -/
theorem coordJacobian_parityFlipJet_orderOne_eq_zero {m : ℕ} {ι : Type*} {B : Fin m → ℤ}
    {F_q : JetSpace 0 B → (ι → ℝ)} {Ω : Set (JetSpace 0 B)} {Y₀ : JetSpace 0 B}
    (hΩ : IsOpen Ω) (hY₀ : Y₀ ∈ Ω) (hY₀_sym : parityFlipJet Y₀ = Y₀)
    (hpar : ∀ Y ∈ Ω, F_q (parityFlipJet Y) = F_q Y)
    (r : ι) (hdiff : DifferentiableAt ℝ (fun Z ↦ F_q Z r) Y₀)
    (i : Fin m) (h1 : ((1 : ℕ) : ℤ) ≤ B i) :
    AdjointSensitivity.coordJacobian F_q Y₀ r ⟨i, 1, Nat.zero_le _, h1⟩ = 0 := by
  let p₁ : JetIdx 0 B := ⟨i, 1, Nat.zero_le _, h1⟩
  have hev : (fun Z ↦ F_q (parityFlipJet Z) r) =ᶠ[𝓝 Y₀] fun Z ↦ F_q Z r :=
    Filter.Eventually.mono (hΩ.mem_nhds hY₀) fun Z hZ ↦ congr_fun (hpar Z hZ) r
  have hcomp : HasFDerivAt (fun Z ↦ F_q (parityFlipJet Z) r)
      ((fderiv ℝ (fun Z ↦ F_q Z r) Y₀).comp parityFlipJet.toContinuousLinearMap) Y₀ := by
    have hd : DifferentiableAt ℝ (fun Z ↦ F_q Z r) (parityFlipJet Y₀) := hY₀_sym.symm ▸ hdiff
    have hc := HasFDerivAt.comp (g := fun Z ↦ F_q Z r) (f := parityFlipJet.toContinuousLinearMap)
      Y₀ hd.hasFDerivAt parityFlipJet.toContinuousLinearMap.hasFDerivAt
    rwa [hY₀_sym] at hc
  have hflip_p₁ : parityFlipJet (Pi.single p₁ (1 : ℝ)) = -Pi.single p₁ (1 : ℝ) := by
    ext q; rw [parityFlipJet_apply, Pi.neg_apply]
    by_cases hq : q = p₁
    · subst hq; simp [p₁]
    · simp [Pi.single_eq_of_ne hq]
  have happ := DFunLike.congr_fun (hcomp.fderiv.symm.trans hev.fderiv_eq) (Pi.single p₁ 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hflip_p₁, map_neg]
    at happ
  rw [AdjointSensitivity.coordJacobian_apply]; linarith

/-- **Equilibrium Velocity-Jacobian Vanishing Theorem**:
for any `C^k` (`2 ≤ k`) map `F_q : JetSpace 0 B → (ι → ℝ)` (`[Fintype ι]`) on an open neighborhood
`Ω` of `equilibriumJet y_s` satisfying `∀ Y ∈ Ω, F_q (parityFlipJet Y) = F_q Y`, for every channel
`i : Fin m` with `(1 : ℤ) ≤ B i`:
1. The first-order velocity partial `∂(F_q)_r / ∂y^i_{[1]}` vanishes at `equilibriumJet y_s`.
2. The second-order acceleration partial `∂(jetTotalDeriv F_q)_r / ∂y^i_{[2]}` of the induced
   velocity parameterization `F_v = jetTotalDeriv F_q` vanishes at `equilibriumJet y_s`. -/
theorem coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero {m : ℕ} {ι : Type*} [Fintype ι]
    {B : Fin m → ℤ} {k : ℕ∞ω} {F_q : JetSpace 0 B → (ι → ℝ)}
    {Ω : Set (JetSpace 0 B)} {y_s : Fin m → ℝ}
    (hΩ : IsOpen Ω) (hmem : equilibriumJet y_s ∈ Ω)
    (hk : (2 : ℕ∞ω) ≤ k) (hF : ContDiffOn ℝ k F_q Ω)
    (hpar : ∀ Y ∈ Ω, F_q (parityFlipJet Y) = F_q Y) (r : ι) (i : Fin m)
    (h1 : ((1 : ℕ) : ℤ) ≤ B i) :
    AdjointSensitivity.coordJacobian F_q (equilibriumJet y_s) r
        ⟨i, 1, Nat.zero_le _, h1⟩ = 0 ∧
      AdjointSensitivity.coordJacobian (jetTotalDeriv F_q) (equilibriumJet y_s) r
        ⟨i, 2, Nat.zero_le _, succ_jet_bound ⟨i, 1, Nat.zero_le _, h1⟩⟩ = 0 := by
  have hFr_c2 : ContDiffAt ℝ 2 (fun Z ↦ F_q Z r) (equilibriumJet (B := B) y_s) :=
    (((contDiffOn_pi.mp hF) r).contDiffAt (hΩ.mem_nhds hmem)).of_le hk
  have h1z : AdjointSensitivity.coordJacobian F_q (equilibriumJet (B := B) y_s) r
      ⟨i, 1, Nat.zero_le _, h1⟩ = 0 :=
    coordJacobian_parityFlipJet_orderOne_eq_zero hΩ hmem (parityFlipJet_equilibriumJet y_s) hpar r
      ((hFr_c2.of_le one_le_two).differentiableAt one_ne_zero) i h1
  refine ⟨h1z, ?_⟩
  let p₁ : JetIdx 0 B := ⟨i, 1, Nat.zero_le _, h1⟩
  let q₂ : JetIdx 0 (B + 1) := ⟨i, 2, Nat.zero_le _, succ_jet_bound p₁⟩
  have hFr_c2' : ContDiffAt ℝ 2 (fun Z ↦ F_q Z r)
      (jetRestrict le_rfl (le_add_one_jetBound B) (equilibriumJet (B := B + 1) y_s)) := by
    simpa using hFr_c2
  rw [coordJacobian_jetTotalDeriv_apply hFr_c2' q₂, jetShiftCLM_equilibriumJet, map_zero,
    zero_add, jetRestrict_equilibriumJet, jetShiftCLM_single_succ p₁,
    ← AdjointSensitivity.coordJacobian_apply]
  exact h1z

/-- End-to-end Rathinam–Murray Equilibrium Theorem: around any regular equilibrium root
`(qBarN₀, equilibriumJet y_s)` of `rathinamMurrayResidual`, there exists a smooth local solution
`F_qBarN : JetSpace 0 2 → (Fin 1 → ℝ)` whose induced velocity parameterization
`jetTotalDeriv F_qBarN` has vanishing second-order partial derivatives in all output channels at
`equilibriumJet y_s`. -/
theorem rathinamMurray_jetTotalDeriv_orderTwo_equilibrium_eq_zero {m : ℕ}
    {αCoeff : (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {βCoeff : (Fin m → ℝ) → ℝ → Matrix (Fin m) (Fin m) ℝ}
    {γCoeff : (Fin m → ℝ) → ℝ → ℝ}
    {U_y : Set (Fin m → ℝ)} {U_r : Set ℝ} {qBarN₀ : ℝ} {y_s : Fin m → ℝ}
    (hUy : IsOpen U_y) (hUr : IsOpen U_r)
    (hα : ∀ k : Fin m, ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ αCoeff p.1 p.2 k) (U_y ×ˢ U_r))
    (hβ : ∀ l k : Fin m,
      ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ βCoeff p.1 p.2 l k) (U_y ×ˢ U_r))
    (hγ : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ ↦ γCoeff p.1 p.2) (U_y ×ˢ U_r))
    (hysU : y_s ∈ U_y) (hq₀U : qBarN₀ ∈ U_r)
    (hroot : rathinamMurrayResidual αCoeff βCoeff γCoeff qBarN₀ (equilibriumJet y_s) = 0)
    (hreg : deriv (fun r ↦ rathinamMurrayResidual αCoeff βCoeff γCoeff r (equilibriumJet y_s))
      qBarN₀ ≠ 0) :
    ∃ (W : Set (JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ))))
      (F_qBarN : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ)) → (Fin 1 → ℝ)),
      IsOpen W ∧ equilibriumJet y_s ∈ W ∧
      ContDiffOn ℝ ∞ F_qBarN W ∧ F_qBarN (equilibriumJet y_s) 0 = qBarN₀ ∧
      (∀ Y ∈ W, rathinamMurrayResidual αCoeff βCoeff γCoeff (F_qBarN Y 0) Y = 0) ∧
      (∀ i : Fin m,
        AdjointSensitivity.coordJacobian (jetTotalDeriv F_qBarN) (equilibriumJet y_s) 0
          ⟨i, 2, Nat.zero_le _,
            succ_jet_bound ⟨i, 1, Nat.zero_le _, (by decide : ((1 : ℕ) : ℤ) ≤ 2)⟩⟩ = 0) := by
  have hY₀U : (fun j : Fin m ↦ (equilibriumJet (B := fun _ ↦ (2 : ℤ)) y_s)
      ⟨j, 0, Nat.zero_le _, (by decide : ((0 : ℕ) : ℤ) ≤ 2)⟩) ∈ U_y := by simpa using hysU
  obtain ⟨W, f, hW_open, hmem, _, hf_cd, hf₀, hf_root, hf_par⟩ :=
    exists_rathinamMurrayImplicitSolution hUy hUr hα hβ hγ hY₀U hq₀U
      (parityFlipJet_equilibriumJet y_s) hroot hreg
  let F_vec : JetSpace 0 (fun _ : Fin m ↦ (2 : ℤ)) → (Fin 1 → ℝ) := fun Y _ ↦ f Y
  have hF_cd : ContDiffOn ℝ ∞ F_vec W := contDiffOn_pi.mpr fun _ ↦ hf_cd
  have hF_par : ∀ Y ∈ W, F_vec (parityFlipJet Y) = F_vec Y :=
    fun Y hY ↦ funext fun _ ↦ hf_par Y hY
  exact ⟨W, F_vec, hW_open, hmem, hF_cd, hf₀, hf_root, fun i ↦
    (coordJacobian_jetTotalDeriv_orderTwo_equilibrium_eq_zero hW_open hmem
      (by simp) hF_cd hF_par 0 i (by decide : ((1 : ℕ) : ℤ) ≤ 2)).2⟩

end ParityEquilibrium

end Papers.arxiv_2310_13371
