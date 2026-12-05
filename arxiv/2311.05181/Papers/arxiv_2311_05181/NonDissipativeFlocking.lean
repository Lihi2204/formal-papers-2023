module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.NonDissipativeBoundedness
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Flocking and Center-of-Mass Dynamics in Non-Dissipative Systems

Formalizes Sections 5.2 and 5.3 of Dykhovychnyi and Panchenko
(`arXiv:2311.05181`), establishing center-of-mass / relative-to-CoM reductions and repaired
versions of Lemma 5, Theorem 5, Corollary 2, and Theorem 6, under standard Lean axioms. See
`NonDissipativeFlockingExamples.lean` and `NonDissipativeComExamples.lean` for the Assumption 3
impossibility/counterexample, Section 5.2–5.3 counterexamples, and the joint non-vacuity witness.

## Main declarations

- **Center-of-mass coordinates and ODEs**: `centerOfMassPos`, `centerOfMassVel`, `relCenterPos`,
  `relCenterVel`, `centerOfMass_ode_of_isMovingFrameSolution`,
  `relCenter_ode_of_isMovingFrameSolution`, `HasSpatialStabilization`,
  `IsRelCenterPostStabSolution`, `IsComPostStabSolution`,
  `relCenter_ode_after_stabilization`, `centerOfMass_ode_after_stabilization`.
- **Assumption 4 (Jacobian bound)**: `IsBoundedVelNonlinJacobian`, `C3Const`,
  `cdV_lt_kv_of_lt_C3Const`,
  `sum_inner_relVel_velNonlin_le`.
- **Repaired Lemma 5, Theorem 5, Corollary 2, and Theorem 6**: `IsReducedRelCenterSolution`,
  `relMechanicalEnergy`,
  `relReducedEnergy_le_and_integral_bound`, `repaired_thm5_relative_energy_and_displacement`,
  `repaired_thm5_separated`, `tendsto_relVel_zero_of_spatialStabilization`,
  `repaired_corr2_exactFlocking`, `repaired_corr2_exactFlocking_of_lt_C3Const`,
  `repaired_thm6_approxLinear`, `repaired_thm6_jacobian`.

## Source correspondence

- `sections/05_non-dissipative.tex`: `\label{non-diss:eq:dynmaics-com}`,
  `\label{non-diss:thm:com}`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral Set

public section

/-! ### 1. Center-of-mass and relative-to-CoM coordinates and ODE equivalences -/

/-- Center-of-mass position `x̄ = N⁻¹ ∑_i x_i`. -/
noncomputable def centerOfMassPos {N d : ℕ} (X : AgentConfig N d) : AgentVec d :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, X i

/-- Center-of-mass velocity `w̄ = N⁻¹ ∑_i w_i`. -/
noncomputable def centerOfMassVel {N d : ℕ} (W : AgentConfig N d) : AgentVec d :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, W i

/-- Relative-to-CoM position `x̂_i = x_i - x̄`. -/
noncomputable def relCenterPos {N d : ℕ} (X : AgentConfig N d) (i : Fin N) : AgentVec d :=
  X i - centerOfMassPos X

/-- Relative-to-CoM velocity `ŵ_i = w_i - w̄`. -/
noncomputable def relCenterVel {N d : ℕ} (W : AgentConfig N d) (i : Fin N) : AgentVec d :=
  W i - centerOfMassVel W

lemma centerOfMassPos_def {N d : ℕ} (X : AgentConfig N d) :
    centerOfMassPos X = (N : ℝ)⁻¹ • ∑ i : Fin N, X i := by rfl

lemma centerOfMassVel_def {N d : ℕ} (W : AgentConfig N d) :
    centerOfMassVel W = (N : ℝ)⁻¹ • ∑ i : Fin N, W i := by rfl

lemma relCenterPos_def {N d : ℕ} (X : AgentConfig N d) :
    relCenterPos X = fun i ↦ X i - centerOfMassPos X := by rfl

lemma relCenterVel_def {N d : ℕ} (W : AgentConfig N d) :
    relCenterVel W = fun i ↦ W i - centerOfMassVel W := by rfl

@[simp]
lemma relCenterPos_apply {N d : ℕ} (X : AgentConfig N d) (i : Fin N) :
    relCenterPos X i = X i - centerOfMassPos X := by rfl

@[simp]
lemma relCenterVel_apply {N d : ℕ} (W : AgentConfig N d) (i : Fin N) :
    relCenterVel W i = W i - centerOfMassVel W := by rfl

lemma centerOfMassPos_add_relCenterPos {N d : ℕ} (X : AgentConfig N d) (i : Fin N) :
    centerOfMassPos X + relCenterPos X i = X i := by
  simp [relCenterPos_apply]

lemma centerOfMassVel_add_relCenterVel {N d : ℕ} (W : AgentConfig N d) (i : Fin N) :
    centerOfMassVel W + relCenterVel W i = W i := by
  simp [relCenterVel_apply]

lemma sum_relCenterPos_eq_zero {N d : ℕ} (hN : 0 < N) (X : AgentConfig N d) :
    ∑ i : Fin N, relCenterPos X i = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [relCenterPos_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ N, centerOfMassPos_def, smul_smul, mul_inv_cancel₀ hN_ne,
    one_smul, sub_self]

lemma sum_relCenterVel_eq_zero {N d : ℕ} (hN : 0 < N) (W : AgentConfig N d) :
    ∑ i : Fin N, relCenterVel W i = 0 :=
  sum_relCenterPos_eq_zero hN W

lemma relCenterPos_sub {N d : ℕ} (X : AgentConfig N d) (i j : Fin N) :
    relCenterPos X i - relCenterPos X j = X i - X j := by
  simp only [relCenterPos_apply]; abel

lemma relCenterVel_sub {N d : ℕ} (W : AgentConfig N d) (i j : Fin N) :
    relCenterVel W i - relCenterVel W j = W i - W j :=
  relCenterPos_sub W i j

lemma relCenterVel_shift {N d : ℕ} (hN : 0 < N) (V : AgentConfig N d) (c : AgentVec d)
    (i : Fin N) :
    relCenterVel (fun j ↦ V j - c) i = relCenterVel V i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcom : centerOfMassVel (fun j ↦ V j - c) = centerOfMassVel V - c := by
    simp only [centerOfMassVel_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  simp only [relCenterVel_apply, hcom]; abel

theorem sum_norm_sq_eq_rel_add_com {N d : ℕ} (hN : 0 < N) (X : AgentConfig N d) :
    ∑ i : Fin N, ‖X i‖ ^ 2 =
      ∑ i : Fin N, ‖relCenterPos X i‖ ^ 2 + (N : ℝ) * ‖centerOfMassPos X‖ ^ 2 := by
  have hterm : ∀ i : Fin N, ‖X i‖ ^ 2 =
      ‖relCenterPos X i‖ ^ 2 + 2 * inner ℝ (relCenterPos X i) (centerOfMassPos X) +
        ‖centerOfMassPos X‖ ^ 2 := fun i ↦ by
    rw [← centerOfMassPos_add_relCenterPos X i, add_comm (centerOfMassPos X), norm_add_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    sum_relCenterPos_eq_zero hN, inner_zero_left, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma conservativeForce_relCenter {N d : ℕ} (P : FlockingParams) (X : AgentConfig N d)
    (i : Fin N) :
    conservativeForce P (relCenterPos X) i = conservativeForce P X i := by
  have h : relCenterPos X = fun j ↦ X j + (-centerOfMassPos X) :=
    funext fun j ↦ sub_eq_add_neg _ _
  rw [h]; exact conservativeForce_shift P X (-centerOfMassPos X) i

lemma dissipativeForce_relCenter {N d : ℕ} (P : FlockingParams) (X W : AgentConfig N d)
    (i : Fin N) :
    dissipativeForce P (relCenterPos X) (relCenterVel W) i = dissipativeForce P X W i := by
  have hx : relCenterPos X = fun j ↦ X j + (-centerOfMassPos X) :=
    funext fun j ↦ sub_eq_add_neg _ _
  have hw : relCenterVel W = fun j ↦ W j + (-centerOfMassVel W) :=
    funext fun j ↦ sub_eq_add_neg _ _
  rw [hx, hw]; exact dissipativeForce_shift P X W (-centerOfMassPos X) (-centerOfMassVel W) i

lemma repulsivePotential_relCenter {N d : ℕ} (P : FlockingParams) (X : AgentConfig N d) :
    repulsivePotential P (relCenterPos X) = repulsivePotential P X := by
  have h : relCenterPos X = fun j ↦ X j + (-centerOfMassPos X) :=
    funext fun j ↦ sub_eq_add_neg _ _
  rw [h]; exact repulsivePotential_shift P X (-centerOfMassPos X)

/-- Center-of-mass ODE derived from
`IsMovingFrameSolution`. -/
theorem centerOfMass_ode_of_isMovingFrameSolution {N d : ℕ} (hN : 0 < N)
    {P : FlockingParams} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) :
    ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ centerOfMassPos (X τ)) (centerOfMassVel (W t)) t ∧
      HasDerivAt (fun τ ↦ centerOfMassVel (W τ))
        (P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N,
            posAlignmentForce P (centerOfMassPos (X t) + relCenterPos (X t) i) +
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            velAlignmentForce P (centerOfMassVel (W t) + relCenterVel (W t) i)) - fL t) t := by
  rw [isMovingFrameSolution_iff] at hsol
  intro t ht
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, ?_⟩
  · simp_rw [centerOfMassPos_def]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hsol t ht i).1).const_smul (N : ℝ)⁻¹
  · have hsum_w := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hsol t ht i).2).const_smul (N : ℝ)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (centerOfMassVel_def (W τ)).symm)
    refine hsum_w.congr_deriv ?_
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, Finset.sum_add_distrib, sum_conservativeForce_eq_zero, zero_add,
      sum_dissipativeForce_eq_zero, zero_add,
      centerOfMassPos_add_relCenterPos, centerOfMassVel_add_relCenterVel]
    rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_sub, smul_smul, smul_smul,
      inv_mul_cancel₀ hN_ne, one_smul]
    module

/-- Relative-to-CoM ODE derived from
`IsMovingFrameSolution`. -/
theorem relCenter_ode_of_isMovingFrameSolution {N d : ℕ}
    {P : FlockingParams} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) :
    ∀ t ≥ 0, ∀ i : Fin N,
      HasDerivAt (fun τ ↦ relCenterPos (X τ) i) (relCenterVel (W t) i) t ∧
      HasDerivAt (fun τ ↦ relCenterVel (W τ) i)
        (P.M⁻¹ • (conservativeForce P (relCenterPos (X t)) i +
          dissipativeForce P (relCenterPos (X t)) (relCenterVel (W t)) i +
          posAlignmentForce P (centerOfMassPos (X t) + relCenterPos (X t) i) +
          velAlignmentForce P (centerOfMassVel (W t) + relCenterVel (W t) i) -
          (N : ℝ)⁻¹ • ∑ j : Fin N,
            posAlignmentForce P (centerOfMassPos (X t) + relCenterPos (X t) j) -
          (N : ℝ)⁻¹ • ∑ j : Fin N,
            velAlignmentForce P (centerOfMassVel (W t) + relCenterVel (W t) j))) t := by
  intro t ht i
  obtain ⟨hx_com, hw_com⟩ := centerOfMass_ode_of_isMovingFrameSolution i.pos hsol t ht
  obtain ⟨hx_i, hw_i⟩ := (isMovingFrameSolution_iff P fL X W).mp hsol t ht i
  refine ⟨hx_i.sub hx_com, (hw_i.sub hw_com).congr_deriv ?_⟩
  rw [conservativeForce_relCenter, dissipativeForce_relCenter, centerOfMassPos_add_relCenterPos,
    centerOfMassVel_add_relCenterVel, sub_sub_sub_cancel_right]
  module

/-- Spatial stabilization: all agents stay inside the
position-alignment deadzone `‖X t i‖ ≤ P.r0` for all `t ≥ t₁`. -/
def HasSpatialStabilization {N d : ℕ} (P : FlockingParams) (X : ℝ → AgentConfig N d)
    (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ i : Fin N, ‖X t i‖ ≤ P.r0

@[simp]
lemma hasSpatialStabilization_iff {N d : ℕ} (P : FlockingParams) (X : ℝ → AgentConfig N d)
    (t₁ : ℝ) :
    HasSpatialStabilization P X t₁ ↔ 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ i : Fin N, ‖X t i‖ ≤ P.r0 := by
  rfl

/-- Post-stabilization relative-to-CoM dynamics
on `t ≥ t₁`. -/
def IsRelCenterPostStabSolution {N d : ℕ} (P : FlockingParams) (Kv t₁ : ℝ)
    (wbar : ℝ → AgentVec d) (Xhat What : ℝ → AgentConfig N d) : Prop :=
  ∀ t ≥ t₁, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ Xhat τ i) (What t i) t ∧
    HasDerivAt (fun τ ↦ What τ i)
      (P.M⁻¹ • (conservativeForce P (Xhat t) i + dissipativeForce P (Xhat t) (What t) i -
        Kv • What t i + velNonlinPart P Kv (wbar t + What t i) -
        (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar t + What t j))) t

lemma isRelCenterPostStabSolution_iff {N d : ℕ} (P : FlockingParams) (Kv t₁ : ℝ)
    (wbar : ℝ → AgentVec d) (Xhat What : ℝ → AgentConfig N d) :
    IsRelCenterPostStabSolution P Kv t₁ wbar Xhat What ↔
      ∀ t ≥ t₁, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ Xhat τ i) (What t i) t ∧
        HasDerivAt (fun τ ↦ What τ i)
          (P.M⁻¹ • (conservativeForce P (Xhat t) i + dissipativeForce P (Xhat t) (What t) i -
            Kv • What t i + velNonlinPart P Kv (wbar t + What t i) -
            (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar t + What t j))) t := by
  rfl

/-- Post-stabilization center-of-mass dynamics
on `t ≥ t₁`. -/
def IsComPostStabSolution {N d : ℕ} (P : FlockingParams) (Kv t₁ : ℝ)
    (fL : ℝ → AgentVec d) (What : ℝ → AgentConfig N d)
    (xbar wbar : ℝ → AgentVec d) : Prop :=
  ∀ t ≥ t₁,
    HasDerivAt xbar (wbar t) t ∧
    HasDerivAt wbar
      (P.M⁻¹ • (-Kv • wbar t +
        (N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t) t

lemma isComPostStabSolution_iff {N d : ℕ} (P : FlockingParams) (Kv t₁ : ℝ)
    (fL : ℝ → AgentVec d) (What : ℝ → AgentConfig N d)
    (xbar wbar : ℝ → AgentVec d) :
    IsComPostStabSolution P Kv t₁ fL What xbar wbar ↔
      ∀ t ≥ t₁,
        HasDerivAt xbar (wbar t) t ∧
        HasDerivAt wbar
          (P.M⁻¹ • (-Kv • wbar t +
            (N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t) t := by
  rfl

private lemma velAlignmentForce_split (P : FlockingParams) (Kv : ℝ) {d : ℕ} (y : AgentVec d) :
    velAlignmentForce P y = -Kv • y + velNonlinPart P Kv y := by
  rw [velNonlinPart_apply, neg_smul]; abel

private lemma velAlignmentForce_avg_eq {N d : ℕ} (hN : 0 < N) (P : FlockingParams) (Kv : ℝ)
    (wbar : AgentVec d) (What : AgentConfig N d) (hsum : ∑ j : Fin N, What j = 0) :
    (N : ℝ)⁻¹ • ∑ j : Fin N, velAlignmentForce P (wbar + What j) =
      -Kv • wbar + (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar + What j) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [velAlignmentForce_split P Kv, Finset.sum_add_distrib, neg_smul,
    Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, hsum, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_add, smul_neg, smul_comm (N : ℝ)⁻¹ Kv, smul_smul,
    smul_smul, mul_assoc, inv_mul_cancel₀ hN_ne, mul_one]

/-- Reduction of the relative-to-CoM ODE to `\label{non-diss:eq:dynamics-hat-noconserve}`
after spatial stabilization. -/
theorem relCenter_ode_after_stabilization {N d : ℕ}
    {P : FlockingParams} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    {t₁ : ℝ} (Kv : ℝ) (hsol : IsMovingFrameSolution P fL X W)
    (hstab : HasSpatialStabilization P X t₁) :
    IsRelCenterPostStabSolution P Kv t₁ (fun t ↦ centerOfMassVel (W t))
      (fun t ↦ relCenterPos (X t)) (fun t ↦ relCenterVel (W t)) := by
  rw [hasSpatialStabilization_iff] at hstab
  rw [isRelCenterPostStabSolution_iff]
  intro t ht i
  obtain ⟨hx, hw⟩ := relCenter_ode_of_isMovingFrameSolution hsol t (le_trans hstab.1 ht) i
  refine ⟨hx, hw.congr_deriv ?_⟩
  have hp : ∀ j : Fin N,
      posAlignmentForce P (centerOfMassPos (X t) + relCenterPos (X t) j) = 0 := fun j ↦ by
    rw [centerOfMassPos_add_relCenterPos]; exact posAlignmentForce_of_norm_le P (hstab.2 t ht j)
  simp_rw [hp, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]
  rw [velAlignmentForce_avg_eq i.pos P Kv _ _ (sum_relCenterVel_eq_zero i.pos (W t)),
    velAlignmentForce_split P Kv (centerOfMassVel (W t) + relCenterVel (W t) i)]
  congr 1; simp only [smul_add, neg_smul]; abel

/-- Reduction of the center-of-mass ODE to `\label{non-diss:eq:dynmaics-com-noconserve}` after
spatial stabilization. -/
theorem centerOfMass_ode_after_stabilization {N d : ℕ} (hN : 0 < N)
    {P : FlockingParams} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    {t₁ : ℝ} (Kv : ℝ) (hsol : IsMovingFrameSolution P fL X W)
    (hstab : HasSpatialStabilization P X t₁) :
    IsComPostStabSolution P Kv t₁ fL (fun t ↦ relCenterVel (W t))
      (fun t ↦ centerOfMassPos (X t)) (fun t ↦ centerOfMassVel (W t)) := by
  rw [hasSpatialStabilization_iff] at hstab
  rw [isComPostStabSolution_iff]
  intro t ht
  obtain ⟨hx, hw⟩ := centerOfMass_ode_of_isMovingFrameSolution hN hsol t (le_trans hstab.1 ht)
  refine ⟨hx, hw.congr_deriv ?_⟩
  have hp : ∀ j : Fin N,
      posAlignmentForce P (centerOfMassPos (X t) + relCenterPos (X t) j) = 0 := fun j ↦ by
    rw [centerOfMassPos_add_relCenterPos]; exact posAlignmentForce_of_norm_le P (hstab.2 t ht j)
  simp_rw [hp, Finset.sum_const_zero, smul_zero, zero_add]
  rw [velAlignmentForce_avg_eq hN P Kv _ _ (sum_relCenterVel_eq_zero hN (W t))]

/-! ### 2. Assumption 4 (Jacobian bound) -/

/-- Assumption 4: bounded Jacobian norm
`‖D δu^V(y)‖ ≤ C_{δV}` everywhere on `ℝ^d`. -/
def IsBoundedVelNonlinJacobian (P : FlockingParams) (d : ℕ) (Kv CdV : ℝ) : Prop :=
  0 ≤ CdV ∧ Differentiable ℝ (velNonlinPart (d := d) P Kv) ∧
    ∀ y : AgentVec d, ‖fderiv ℝ (velNonlinPart (d := d) P Kv) y‖ ≤ CdV

@[simp]
lemma isBoundedVelNonlinJacobian_iff (P : FlockingParams) (d : ℕ) (Kv CdV : ℝ) :
    IsBoundedVelNonlinJacobian P d Kv CdV ↔
      0 ≤ CdV ∧ Differentiable ℝ (velNonlinPart (d := d) P Kv) ∧
        ∀ y : AgentVec d, ‖fderiv ℝ (velNonlinPart (d := d) P Kv) y‖ ≤ CdV := by rfl

/-- Constant `C_3 = (2(N - 1))^{1/2} C_{δV}` from Theorem 5. -/
noncomputable def C3Const (N : ℕ) (CdV : ℝ) : ℝ :=
  Real.sqrt (2 * ((N - 1 : ℕ) : ℝ)) * CdV

lemma C3Const_def (N : ℕ) (CdV : ℝ) :
    C3Const N CdV = Real.sqrt (2 * ((N - 1 : ℕ) : ℝ)) * CdV := by rfl

lemma cdV_lt_kv_of_lt_C3Const {N : ℕ} {Kv CdV : ℝ} (hN : 2 ≤ N) (hCdV : 0 ≤ CdV)
    (hK : 0 < Kv - C3Const N CdV) : CdV < Kv := by
  have h1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hsq : 1 ≤ Real.sqrt (2 * ((N - 1 : ℕ) : ℝ)) :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  have hle : CdV ≤ C3Const N CdV := by rw [C3Const_def]; nlinarith
  linarith

/-- Sharp inner-product mean-value bound for the nonlinear velocity residual on CoM-relative
velocities (`∑_i ŵ_i = 0`), replacing the block-MVT estimate of Theorem 5:
`∑_i ⟨ŵ_i, δu^V(w̄ + ŵ_i) - N⁻¹ ∑_j δu^V(w̄ + ŵ_j)⟩ ≤ C_{δV} ∑_i ‖ŵ_i‖^2`. -/
theorem sum_inner_relVel_velNonlin_le {N d : ℕ} {P : FlockingParams} {Kv CdV : ℝ}
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (wbar : AgentVec d)
    (What : AgentConfig N d) (hsum : ∑ i : Fin N, What i = 0) :
    ∑ i : Fin N, inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) -
      (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar + What j)) ≤
      CdV * ∑ i : Fin N, ‖What i‖ ^ 2 := by
  rw [isBoundedVelNonlinJacobian_iff] at hJ
  have hshift : ∑ i : Fin N, inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) -
      (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar + What j)) =
      ∑ i : Fin N, inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) -
        velNonlinPart P Kv wbar) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin N,
        inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) -
          (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar + What j)) -
        inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) - velNonlinPart P Kv wbar) =
        inner ℝ (What i) (velNonlinPart P Kv wbar -
          (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar + What j)) := fun i ↦ by
      rw [← inner_sub_right]; congr 1; abel
    simp_rw [hterm, ← sum_inner, hsum, inner_zero_left]
  rw [hshift, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hJ.2.1 y) (fun y _ ↦ hJ.2.2 y) (Set.mem_univ wbar) (Set.mem_univ (wbar + What i))
  simp only [add_sub_cancel_left] at hmvt
  calc inner ℝ (What i) (velNonlinPart P Kv (wbar + What i) - velNonlinPart P Kv wbar)
      ≤ ‖What i‖ * ‖velNonlinPart P Kv (wbar + What i) - velNonlinPart P Kv wbar‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖What i‖ * (CdV * ‖What i‖) := mul_le_mul_of_nonneg_left hmvt (norm_nonneg _)
    _ = CdV * ‖What i‖ ^ 2 := by ring

/-! ### 3. Repaired Lemma 5, Theorem 5, Corollary 2, and Theorem 6 -/

/-- Homogeneous reduced relative-to-CoM system on `t ≥ t₁`. -/
def IsReducedRelCenterSolution {N d : ℕ} (P : FlockingParams) (Kv : ℝ)
    (Xhat What : ℝ → AgentConfig N d) (t₁ : ℝ) : Prop :=
  ∀ t ≥ t₁, ∀ i : Fin N,
    HasDerivAt (fun τ ↦ Xhat τ i) (What t i) t ∧
    HasDerivAt (fun τ ↦ What τ i)
      (P.M⁻¹ • (conservativeForce P (Xhat t) i +
        dissipativeForce P (Xhat t) (What t) i - Kv • What t i)) t

lemma isReducedRelCenterSolution_iff {N d : ℕ} (P : FlockingParams) (Kv : ℝ)
    (Xhat What : ℝ → AgentConfig N d) (t₁ : ℝ) :
    IsReducedRelCenterSolution P Kv Xhat What t₁ ↔
      ∀ t ≥ t₁, ∀ i : Fin N,
        HasDerivAt (fun τ ↦ Xhat τ i) (What t i) t ∧
        HasDerivAt (fun τ ↦ What τ i)
          (P.M⁻¹ • (conservativeForce P (Xhat t) i +
            dissipativeForce P (Xhat t) (What t) i - Kv • What t i)) t := by rfl

/-- Relative-to-CoM mechanical energy `E_r(X̂, Ŵ) = (1/2) M ∑_i ‖ŵ_i‖^2 + U(X̂)`
(proof of `\label{non-diss:lemma:w-hat-reduced-decay}`). -/
noncomputable def relMechanicalEnergy {N d : ℕ} (P : FlockingParams)
    (Xhat What : AgentConfig N d) : ℝ :=
  (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What i‖ ^ 2 + repulsivePotential P Xhat

lemma relMechanicalEnergy_def {N d : ℕ} (P : FlockingParams) (Xhat What : AgentConfig N d) :
    relMechanicalEnergy P Xhat What =
      (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What i‖ ^ 2 + repulsivePotential P Xhat := by rfl

lemma relMechanicalEnergy_nonneg {N d : ℕ} (P : FlockingParams) (Xhat What : AgentConfig N d) :
    0 ≤ relMechanicalEnergy P Xhat What := by
  rw [relMechanicalEnergy_def]
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hM.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (repulsivePotential_nonneg P Xhat)

private lemma sum_inner_skew_eq {N d : ℕ} (Y : AgentConfig N d)
    (F : Fin N → Fin N → AgentVec d) (hskew : ∀ i j, F j i = -F i j) :
    2 * ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i) (F i j) =
      ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i - Y j) (F i j) := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y j) (F i j) =
      - ∑ i : Fin N, ∑ j : Fin N, inner ℝ (Y i) (F i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hskew i j, inner_neg_right]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib]; linarith

private lemma pairRepulsivePotential_eq_sq_integral (P : FlockingParams) {s : ℝ} (hs : 0 ≤ s) :
    pairRepulsivePotential P s =
      (1 / 2 : ℝ) * P.A * ∫ ξ in (s ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ) := by
  have hw_cont : Continuous (fun ξ : ℝ ↦ P.wC (Real.sqrt ξ)) :=
    P.hwC_c1.continuous.comp Real.continuous_sqrt
  have htrunc : pairRepulsivePotential P s = P.A * ∫ r in s..P.rC, P.wC r * r := by
    rw [pairRepulsivePotential_def]
    rcases le_or_gt s P.rC with hle | hgt
    · rw [max_eq_right hle]
    · rw [max_eq_left hgt.le, integral_same, mul_zero, eq_comm, mul_eq_zero]; right
      rw [integral_symm, neg_eq_zero, integral_of_le hgt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [P.hwC_supp r hr.1.le, zero_mul]
  rw [htrunc]
  let g : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * P.A * ∫ ξ in (r ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ)
  have hg_deriv : ∀ r ∈ uIcc s P.rC, HasDerivAt g (-(P.A * (P.wC r * r))) r := fun r hr ↦ by
    have hr_nn : 0 ≤ r := le_trans (le_min hs P.hrC.le) hr.1
    have hint : HasDerivAt (fun u ↦ ∫ ξ in u..(P.rC ^ 2), P.wC (Real.sqrt ξ))
        (-P.wC (Real.sqrt (r ^ 2))) (r ^ 2) :=
      integral_hasDerivAt_left (hw_cont.intervalIntegrable (r ^ 2) (P.rC ^ 2))
        (hw_cont.stronglyMeasurableAtFilter volume (𝓝 (r ^ 2))) hw_cont.continuousAt
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).congr_deriv (by ring)
    exact ((HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r hint hpow).const_mul
      ((1 / 2 : ℝ) * P.A)).congr_deriv (by rw [Real.sqrt_sq hr_nn]; ring)
  have hftc := integral_eq_sub_of_hasDerivAt hg_deriv
    ((((P.hwC_c1.continuous.mul continuous_id).const_mul P.A).neg).intervalIntegrable s P.rC)
  have hg_rC : g P.rC = 0 := by simp [g]
  rw [hg_rC, zero_sub, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, neg_inj] at hftc
  exact hftc

private lemma hasDerivAt_repulsivePotential {N d : ℕ} (P : FlockingParams)
    {Q W : ℝ → AgentConfig N d} {t : ℝ}
    (hQ : ∀ i : Fin N, HasDerivAt (fun τ ↦ Q τ i) (W t i) t) :
    HasDerivAt (fun τ ↦ repulsivePotential P (Q τ))
      (- ∑ i : Fin N, inner ℝ (W t i) (conservativeForce P (Q t) i)) t := by
  have hw_cont : Continuous (fun ξ : ℝ ↦ P.wC (Real.sqrt ξ)) :=
    P.hwC_c1.continuous.comp Real.continuous_sqrt
  have hpair : ∀ i j : Fin N,
      HasDerivAt (fun τ ↦ pairRepulsivePotential P ‖Q τ i - Q τ j‖)
        (- inner ℝ (W t i - W t j) (pairConservativeForce P (Q t i) (Q t j))) t := fun i j ↦ by
    rw [show (fun τ ↦ pairRepulsivePotential P ‖Q τ i - Q τ j‖) = fun τ ↦ (1 / 2 : ℝ) * P.A *
        ∫ ξ in (‖Q τ i - Q τ j‖ ^ 2)..(P.rC ^ 2), P.wC (Real.sqrt ξ) from
      funext fun τ ↦ pairRepulsivePotential_eq_sq_integral P (norm_nonneg _)]
    have hnsq : HasDerivAt (fun τ ↦ ‖Q τ i - Q τ j‖ ^ 2)
        (2 * inner ℝ (Q t i - Q t j) (W t i - W t j)) t := ((hQ i).sub (hQ j)).norm_sq
    have hint : HasDerivAt (fun u ↦ ∫ ξ in u..(P.rC ^ 2), P.wC (Real.sqrt ξ))
        (-P.wC (Real.sqrt (‖Q t i - Q t j‖ ^ 2))) (‖Q t i - Q t j‖ ^ 2) :=
      integral_hasDerivAt_left (hw_cont.intervalIntegrable (‖Q t i - Q t j‖ ^ 2) (P.rC ^ 2))
        (hw_cont.stronglyMeasurableAtFilter volume (𝓝 (‖Q t i - Q t j‖ ^ 2))) hw_cont.continuousAt
    exact ((hint.comp t hnsq).const_mul ((1 / 2 : ℝ) * P.A)).congr_deriv
      (by rw [Real.sqrt_sq (norm_nonneg _), pairConservativeForce_def, inner_smul_right,
            real_inner_comm (W t i - W t j)]; ring)
  rw [show (fun τ ↦ repulsivePotential P (Q τ)) = fun τ ↦ (1 / 2 : ℝ) * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, pairRepulsivePotential P ‖Q τ i - Q τ j‖ from
    funext fun τ ↦ repulsivePotential_def P (Q τ)]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j _ ↦ hpair i j).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  have huniv : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (- inner ℝ (W t i - W t j) (pairConservativeForce P (Q t i) (Q t j))) =
      - ∑ j : Fin N, inner ℝ (W t i - W t j)
          (pairConservativeForce P (Q t i) (Q t j)) := fun i ↦ by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp [pairConservativeForce_self]
  simp_rw [huniv, Finset.sum_neg_distrib, conservativeForce_eq_sum_univ, inner_sum]
  linarith [sum_inner_skew_eq (W t) (fun i j ↦ pairConservativeForce P (Q t i) (Q t j))
    (fun i j ↦ pairConservativeForce_skew P (Q t i) (Q t j))]

private lemma hasDerivAt_relMechanicalEnergy {N d : ℕ} {P : FlockingParams} {Kv : ℝ}
    {F Xhat What : ℝ → AgentConfig N d} {t : ℝ}
    (hX : ∀ i : Fin N, HasDerivAt (fun τ ↦ Xhat τ i) (What t i) t)
    (hW : ∀ i : Fin N, HasDerivAt (fun τ ↦ What τ i)
      (P.M⁻¹ • (conservativeForce P (Xhat t) i +
        dissipativeForce P (Xhat t) (What t) i - Kv • What t i + F t i)) t) :
    HasDerivAt (fun τ ↦ relMechanicalEnergy P (Xhat τ) (What τ))
      ((∑ i : Fin N, inner ℝ (What t i) (dissipativeForce P (Xhat t) (What t) i)) -
        Kv * ∑ i : Fin N, ‖What t i‖ ^ 2 + ∑ i : Fin N, inner ℝ (What t i) (F t i)) t := by
  have hkin := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hW i).norm_sq).const_mul
    ((1 / 2 : ℝ) * P.M)
  have hpot := hasDerivAt_repulsivePotential P hX
  rw [show (fun τ ↦ relMechanicalEnergy P (Xhat τ) (What τ)) = fun τ ↦
      (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What τ i‖ ^ 2 + repulsivePotential P (Xhat τ) from
    funext fun τ ↦ relMechanicalEnergy_def P (Xhat τ) (What τ)]
  refine (hkin.add hpot).congr_deriv ?_
  have hk_eq : (1 / 2 : ℝ) * P.M * ∑ i : Fin N,
      2 * inner ℝ (What t i) (P.M⁻¹ • (conservativeForce P (Xhat t) i +
        dissipativeForce P (Xhat t) (What t) i - Kv • What t i + F t i)) =
      ∑ i : Fin N, (inner ℝ (What t i) (conservativeForce P (Xhat t) i) +
        inner ℝ (What t i) (dissipativeForce P (Xhat t) (What t) i) -
        Kv * ‖What t i‖ ^ 2 + inner ℝ (What t i) (F t i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_add_right, inner_sub_right, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [P.hM.ne']
  rw [hk_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private lemma energy_and_integral_decay_core {N d : ℕ} {P : FlockingParams} {Khat t₁ t : ℝ}
    (hKhat : 0 < Khat) (ht : t₁ ≤ t) {Xhat What : ℝ → AgentConfig N d}
    (hW_cont : ContinuousOn (fun τ ↦ ∑ i : Fin N, ‖What τ i‖ ^ 2) (Ici t₁))
    (E' : ℝ → ℝ)
    (hE_deriv : ∀ τ ∈ Ici t₁,
      HasDerivAt (fun s ↦ relMechanicalEnergy P (Xhat s) (What s)) (E' τ) τ)
    (hE_le : ∀ τ ∈ Ici t₁, E' τ ≤ -Khat * ∑ i : Fin N, ‖What τ i‖ ^ 2) :
    relMechanicalEnergy P (Xhat t) (What t) ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) ∧
      ∫ τ in t₁..t, (∑ i : Fin N, ‖What τ i‖ ^ 2) ≤
        (relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat) *
          (1 - Real.exp (-(2 * Khat / P.M) * (t - t₁))) := by
  let E : ℝ → ℝ := fun τ ↦ relMechanicalEnergy P (Xhat τ) (What τ)
  let S : ℝ → ℝ := fun τ ↦ ∑ i : Fin N, ‖What τ i‖ ^ 2
  let Sext : ℝ → ℝ := fun τ ↦ S (max τ t₁)
  have hSext_cont : Continuous Sext :=
    continuousOn_univ.mp (hW_cont.comp (continuous_id.max continuous_const).continuousOn
      fun x _ ↦ le_max_right x t₁)
  let Λ : ℝ → ℝ := fun u ↦ ∫ τ in t₁..u, Sext τ
  have hΛ_deriv : ∀ u, HasDerivAt Λ (Sext u) u := fun u ↦
    integral_hasDerivAt_right (hSext_cont.intervalIntegrable t₁ u)
      (hSext_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hSext_cont.continuousAt
  have hΛ_eq : ∀ u ≥ t₁, Λ u = ∫ τ in t₁..u, S τ := fun u hu ↦
    integral_congr fun τ hτ ↦ by rw [uIcc_of_le hu] at hτ; simp [Sext, max_eq_left hτ.1]
  let Φ : ℝ → ℝ := fun u ↦ E u + Khat * Λ u
  have hΦ_deriv : ∀ u ∈ Ici t₁, HasDerivAt Φ (E' u + Khat * S u) u := fun u hu ↦ by
    have hSe : Sext u = S u := by simp [Sext, max_eq_left (mem_Ici.mp hu)]
    exact ((hE_deriv u hu).add ((hΛ_deriv u).const_mul Khat)).congr_deriv (by rw [hSe])
  have hΦ_bound : ∀ s ≥ t₁, Φ s ≤ Φ t₁ := fun s hs ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hΦ_deriv u hu).hasDerivWithinAt)
      (fun u hu ↦ by dsimp [S]; linarith [hE_le u hu]) hs
  have hΛ_t₁ : Λ t₁ = 0 := by simp [Λ]
  have hΛ_nonneg : 0 ≤ Λ t := integral_nonneg ht fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by have h := hΦ_bound t ht; simp only [Φ, hΛ_t₁, mul_zero, add_zero] at h
             linarith [mul_nonneg hKhat.le hΛ_nonneg], ?_⟩
  rw [← hΛ_eq t ht]
  have hμ : 0 < 2 * Khat / P.M := div_pos (mul_pos two_pos hKhat) P.hM
  have hΛ_ineq : ∀ u ∈ Ici t₁,
      Sext u ≤ -(2 * Khat / P.M) * Λ u + (2 / P.M) * E t₁ := fun u hu ↦ by
    have hu_ge : t₁ ≤ u := mem_Ici.mp hu
    rw [show Sext u = S u by simp [Sext, max_eq_left hu_ge]]
    have hphi := hΦ_bound u hu_ge; simp only [Φ, hΛ_t₁, mul_zero, add_zero] at hphi
    have hkin_le : (1 / 2 : ℝ) * P.M * S u ≤ E u := by
      simp only [E, S, relMechanicalEnergy_def]; linarith [repulsivePotential_nonneg P (Xhat u)]
    have h2 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * P.M * S u ≤ E t₁ - Khat * Λ u by
      linarith) (div_pos two_pos P.hM).le
    have lhs_eq : 2 / P.M * (1 / 2 * P.M * S u) = S u := by field_simp [P.hM.ne']
    have rhs_eq : 2 / P.M * (E t₁ - Khat * Λ u) = -(2 * Khat / P.M) * Λ u + 2 / P.M * E t₁ := by
      field_simp [P.hM.ne']; ring
    linarith
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le hμ
    (fun u _ ↦ (hΛ_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hΛ_deriv u).hasDerivWithinAt) hΛ_ineq ht
  rw [hΛ_t₁, zero_mul, zero_add,
    show 2 / P.M * E t₁ / (2 * Khat / P.M) = E t₁ / Khat by
      field_simp [P.hM.ne', hKhat.ne']] at hcomp
  exact hcomp

/-- Repaired Lemma 5: for any solution of the
reduced relative-to-CoM system `\label{non-diss:eq:dynamics-hat-noconserve-reduced}` with
`K_v > 0` and `t₁ ≤ t`, `E_hat(t) ≤ E_hat(t₁)` and `∫_{t₁}^t ∑_i ‖ŵ_i‖^2` obeys the exact
exponential energy bound. -/
theorem relReducedEnergy_le_and_integral_bound {N d : ℕ} {P : FlockingParams} {Kv : ℝ}
    (hKv : 0 < Kv) {Xhat What : ℝ → AgentConfig N d} {t₁ t : ℝ}
    (hsol : IsReducedRelCenterSolution P Kv Xhat What t₁) (ht : t₁ ≤ t) :
    relMechanicalEnergy P (Xhat t) (What t) ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) ∧
      ∫ τ in t₁..t, (∑ i : Fin N, ‖What τ i‖ ^ 2) ≤
        (relMechanicalEnergy P (Xhat t₁) (What t₁) / Kv) *
          (1 - Real.exp (-(2 * Kv / P.M) * (t - t₁))) := by
  rw [isReducedRelCenterSolution_iff] at hsol
  refine energy_and_integral_decay_core hKv ht
    (fun τ hτ ↦ (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hsol τ hτ i).2).norm_sq).continuousAt.continuousWithinAt)
    (fun τ ↦ (∑ i : Fin N, inner ℝ (What τ i) (dissipativeForce P (Xhat τ) (What τ) i)) -
      Kv * ∑ i : Fin N, ‖What τ i‖ ^ 2)
    (fun τ hτ ↦ by
      have hd := hasDerivAt_relMechanicalEnergy (F := fun _ _ ↦ 0)
        (fun i ↦ (hsol τ hτ i).1) (fun i ↦ by simpa using (hsol τ hτ i).2)
      exact hd.congr_deriv (by simp))
    (fun τ _ ↦ by linarith [inner_dissipativeForce_nonpos P (Xhat τ) (What τ)])

private lemma integral_norm_le_sqrt_mul_sqrt_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ∫ τ in a..b, f τ ≤ Real.sqrt (b - a) * Real.sqrt (∫ τ in a..b, f τ ^ 2) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let I1 := ∫ τ in a..b, f τ
    let I2 := ∫ τ in a..b, f τ ^ 2
    have hI2_nn : 0 ≤ I2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hc_bound : ∀ c > 0, I1 ≤ (c / 2) * (b - a) + (1 / (2 * c)) * I2 := fun c hc ↦ by
      have hint : ∫ τ in a..b, f τ ≤ ∫ τ in a..b, ((c / 2) + (1 / (2 * c)) * f τ ^ 2) := by
        refine integral_mono_on hab (hf.intervalIntegrable_of_Icc hab)
          ((continuousOn_const.add (continuousOn_const.mul (hf.pow 2))).intervalIntegrable_of_Icc
            hab) fun τ _ ↦ ?_
        have hsq : 0 ≤ (c - f τ) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
        have hid : (c - f τ) ^ 2 / (2 * c) = (c / 2) + (1 / (2 * c)) * f τ ^ 2 - f τ := by
          field_simp [hc.ne']; ring
        linarith
      have hf2 : ContinuousOn (fun τ ↦ 1 / (2 * c) * f τ ^ 2) (Icc a b) :=
        continuousOn_const.mul (hf.pow 2)
      have hrhs : ∫ τ in a..b, ((c / 2) + (1 / (2 * c)) * f τ ^ 2) =
          (c / 2) * (b - a) + (1 / (2 * c)) * I2 := by
        rw [intervalIntegral.integral_add (continuousOn_const.intervalIntegrable_of_Icc hab)
            (hf2.intervalIntegrable_of_Icc hab),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp only [I2, smul_eq_mul]; ring
      linarith
    rcases eq_or_lt_of_le hI2_nn with hI2_zero | hI2_pos
    · have hI1_le : ∀ ε > 0, I1 ≤ ε := fun ε hε ↦ by
        have h := hc_bound (2 * ε / (b - a)) (by positivity)
        rw [← hI2_zero, mul_zero, add_zero, show (2 * ε / (b - a) / 2) * (b - a) = ε by
          field_simp [(sub_pos.mpr hlt).ne']] at h
        exact h
      exact (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hI1_le ε hε).trans
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · let c := Real.sqrt (I2 / (b - a))
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hI2_pos (sub_pos.mpr hlt))
      have h := hc_bound c hc_pos
      have hid : (c / 2) * (b - a) + (1 / (2 * c)) * I2 = Real.sqrt (b - a) * Real.sqrt I2 := by
        have hsq_eq : Real.sqrt (b - a) * Real.sqrt I2 = c * (b - a) := by
          calc Real.sqrt (b - a) * Real.sqrt I2
              = Real.sqrt (b - a) * (Real.sqrt (I2 / (b - a)) * Real.sqrt (b - a)) := by
                  congr 1; rw [← Real.sqrt_mul (div_pos hI2_pos (sub_pos.mpr hlt)).le,
                    div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
            _ = c * (b - a) := by
                  calc Real.sqrt (b - a) * (c * Real.sqrt (b - a))
                      = c * (Real.sqrt (b - a) * Real.sqrt (b - a)) := by ring
                    _ = c * (b - a) := by rw [Real.mul_self_sqrt (sub_pos.mpr hlt).le]
        rw [hsq_eq, show I2 = c ^ 2 * (b - a) by
          rw [Real.sq_sqrt (div_pos hI2_pos (sub_pos.mpr hlt)).le,
            div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']]
        field_simp [hc_pos.ne']; ring
      linarith

/-- Repaired Theorem 5: under `IsRelCenterPostStabSolution`,
zero-sum relative velocities, and Assumption 4 with `CdV < Kv` (note `0 < Kv - C3Const N CdV`
implies `CdV < Kv` for `N ≥ 2`), with `K̂ = Kv - CdV > 0`:
(i) `E_hat(t) ≤ E_hat(t₁)` and
`∫_{t₁}^t ∑ ‖ŵ_i‖^2 ≤ (E_hat(t₁) / K̂)(1 - e^{-(2 K̂/M)(t - t₁)})`;
(ii) `‖x̂_i(t) - x̂_i(t₁)‖ ≤ √(t - t₁) √(E_hat(t₁) / K̂)`. -/
theorem repaired_thm5_relative_energy_and_displacement {N d : ℕ} {P : FlockingParams}
    {Kv CdV t₁ t : ℝ} {wbar : ℝ → AgentVec d} {Xhat What : ℝ → AgentConfig N d}
    (hsol : IsRelCenterPostStabSolution P Kv t₁ wbar Xhat What)
    (hsum : ∀ τ ≥ t₁, ∑ i : Fin N, What τ i = 0)
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (hK : CdV < Kv) (ht : t₁ ≤ t) :
    let Khat := Kv - CdV
    relMechanicalEnergy P (Xhat t) (What t) ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) ∧
      (∫ τ in t₁..t, (∑ i : Fin N, ‖What τ i‖ ^ 2) ≤
        (relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat) *
          (1 - Real.exp (-(2 * Khat / P.M) * (t - t₁)))) ∧
      ∀ i : Fin N, ‖Xhat t i - Xhat t₁ i‖ ≤
        Real.sqrt (t - t₁) * Real.sqrt (relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat) := by
  rw [isRelCenterPostStabSolution_iff] at hsol
  intro Khat
  have hKhat : 0 < Khat := sub_pos.mpr hK
  let F : ℝ → AgentConfig N d := fun τ i ↦
    velNonlinPart P Kv (wbar τ + What τ i) -
      (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar τ + What τ j)
  let E' : ℝ → ℝ := fun τ ↦
    (∑ i : Fin N, inner ℝ (What τ i) (dissipativeForce P (Xhat τ) (What τ) i)) -
      Kv * ∑ i : Fin N, ‖What τ i‖ ^ 2 + ∑ i : Fin N, inner ℝ (What τ i) (F τ i)
  have hW_cont : ContinuousOn (fun τ ↦ ∑ i : Fin N, ‖What τ i‖ ^ 2) (Ici t₁) := fun τ hτ ↦
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hsol τ hτ i).2).norm_sq).continuousAt.continuousWithinAt
  have hE := energy_and_integral_decay_core hKhat ht hW_cont E'
    (fun τ hτ ↦ hasDerivAt_relMechanicalEnergy (F := F) (fun i ↦ (hsol τ hτ i).1)
      (fun i ↦ by simpa [F, sub_eq_add_neg, add_assoc] using (hsol τ hτ i).2))
    (fun τ hτ ↦ by
      have hF := sum_inner_relVel_velNonlin_le hJ (wbar τ) (What τ) (hsum τ hτ)
      have hD := inner_dissipativeForce_nonpos P (Xhat τ) (What τ)
      change E' τ ≤ -(Kv - CdV) * ∑ i : Fin N, ‖What τ i‖ ^ 2
      dsimp [E', F]; linarith)
  refine ⟨hE.1, hE.2, fun i ↦ ?_⟩
  have hW_cont_i : ContinuousOn (fun τ ↦ What τ i) (Icc t₁ t) := fun τ hτ ↦
    ((hsol τ hτ.1 i).2).continuousAt.continuousWithinAt
  have hX_ftc : Xhat t i - Xhat t₁ i = ∫ τ in t₁..t, What τ i :=
    (integral_eq_sub_of_hasDerivAt_of_le ht
      (fun τ hτ ↦ (hsol τ hτ.1 i).1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hsol τ hτ.1.le i).1) (hW_cont_i.intervalIntegrable_of_Icc ht)).symm
  have hWn_cont : ContinuousOn (fun τ ↦ ‖What τ i‖) (Icc t₁ t) := hW_cont_i.norm
  have hI2_le :
      ∫ τ in t₁..t, ‖What τ i‖ ^ 2 ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat := by
    have hmono : ∫ τ in t₁..t, ‖What τ i‖ ^ 2 ≤ ∫ τ in t₁..t, ∑ j : Fin N, ‖What τ j‖ ^ 2 :=
      integral_mono_on ht ((hWn_cont.pow 2).intervalIntegrable_of_Icc ht)
        ((hW_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
        fun τ _ ↦ Finset.single_le_sum (f := fun j : Fin N ↦ ‖What τ j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hE_nn : 0 ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat :=
      div_nonneg (relMechanicalEnergy_nonneg P _ _) hKhat.le
    calc ∫ τ in t₁..t, ‖What τ i‖ ^ 2
        ≤ ∫ τ in t₁..t, ∑ j : Fin N, ‖What τ j‖ ^ 2 := hmono
      _ ≤ (relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat) *
          (1 - Real.exp (-(2 * Khat / P.M) * (t - t₁))) := hE.2
      _ ≤ relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat :=
          mul_le_of_le_one_right hE_nn (sub_le_self 1 (Real.exp_pos _).le)
  calc ‖Xhat t i - Xhat t₁ i‖ = ‖∫ τ in t₁..t, What τ i‖ := by rw [hX_ftc]
    _ ≤ ∫ τ in t₁..t, ‖What τ i‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ Real.sqrt (t - t₁) * Real.sqrt (∫ τ in t₁..t, ‖What τ i‖ ^ 2) :=
        integral_norm_le_sqrt_mul_sqrt_sq ht hWn_cont
    _ ≤ Real.sqrt (t - t₁) * Real.sqrt (relMechanicalEnergy P (Xhat t₁) (What t₁) / Khat) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI2_le) (Real.sqrt_nonneg _)

/-- Separated-agent refinement of Theorem 5: when `U(X̂(τ)) = 0`
for all `τ ∈ [t₁, t]`, both exponential `L^2` velocity decay at rate `K̂ / M` and the uniform
`P.M / K̂` displacement bound hold. -/
theorem repaired_thm5_separated {N d : ℕ} {P : FlockingParams}
    {Kv CdV t₁ t : ℝ} {wbar : ℝ → AgentVec d} {Xhat What : ℝ → AgentConfig N d}
    (hsol : IsRelCenterPostStabSolution P Kv t₁ wbar Xhat What)
    (hsum : ∀ τ ≥ t₁, ∑ i : Fin N, What τ i = 0)
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (hK : CdV < Kv) (ht : t₁ ≤ t)
    (hU : ∀ τ ∈ Icc t₁ t, repulsivePotential P (Xhat τ) = 0) :
    let Khat := Kv - CdV
    ∑ i : Fin N, ‖What t i‖ ^ 2 ≤
      (∑ i : Fin N, ‖What t₁ i‖ ^ 2) * Real.exp (-(2 * Khat / P.M) * (t - t₁)) ∧
      ∀ i : Fin N, ‖Xhat t i - Xhat t₁ i‖ ≤
        Real.sqrt (∑ j : Fin N, ‖What t₁ j‖ ^ 2) * (P.M / Khat) *
          (1 - Real.exp (-(Khat / P.M) * (t - t₁))) := by
  rw [isRelCenterPostStabSolution_iff] at hsol
  intro Khat
  have hKhat : 0 < Khat := sub_pos.mpr hK
  have hM := P.hM
  let E : ℝ → ℝ := fun τ ↦ relMechanicalEnergy P (Xhat τ) (What τ)
  let F : ℝ → AgentConfig N d := fun τ i ↦
    velNonlinPart P Kv (wbar τ + What τ i) -
      (N : ℝ)⁻¹ • ∑ j : Fin N, velNonlinPart P Kv (wbar τ + What τ j)
  let E' : ℝ → ℝ := fun τ ↦
    (∑ i : Fin N, inner ℝ (What τ i) (dissipativeForce P (Xhat τ) (What τ) i)) -
      Kv * ∑ i : Fin N, ‖What τ i‖ ^ 2 + ∑ i : Fin N, inner ℝ (What τ i) (F τ i)
  have hE_deriv : ∀ τ ∈ Icc t₁ t, HasDerivAt E (E' τ) τ := fun τ hτ ↦
    hasDerivAt_relMechanicalEnergy (F := F) (fun i ↦ (hsol τ hτ.1 i).1)
      (fun i ↦ by simpa [F, sub_eq_add_neg, add_assoc] using (hsol τ hτ.1 i).2)
  have hE_le : ∀ τ ∈ Icc t₁ t, E' τ ≤ -(2 * Khat / P.M) * E τ := fun τ hτ ↦ by
    have hF := sum_inner_relVel_velNonlin_le hJ (wbar τ) (What τ) (hsum τ hτ.1)
    have hD := inner_dissipativeForce_nonpos P (Xhat τ) (What τ)
    have hE_eq : E τ = (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What τ i‖ ^ 2 := by
      simp [E, relMechanicalEnergy_def, hU τ hτ]
    have hrate : -(2 * Khat / P.M) * E τ = -Khat * ∑ i : Fin N, ‖What τ i‖ ^ 2 := by
      rw [hE_eq, show -(2 * Khat / P.M) * (1 / 2 * P.M * ∑ i : Fin N, ‖What τ i‖ ^ 2) =
        -Khat * ∑ i : Fin N, ‖What τ i‖ ^ 2 by field_simp [hM.ne']]
    rw [hrate]; change E' τ ≤ -(Kv - CdV) * ∑ i : Fin N, ‖What τ i‖ ^ 2
    dsimp [E', F]; linarith
  have hE_decay : ∀ s ∈ Icc t₁ t,
      ∑ i : Fin N, ‖What s i‖ ^ 2 ≤
        (∑ i : Fin N, ‖What t₁ i‖ ^ 2) * Real.exp (-(2 * Khat / P.M) * (s - t₁)) := fun s hs ↦ by
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := E) (V' := E')
      (a := t₁) (b := t) (lam := 2 * Khat / P.M)
      (fun τ hτ ↦ (hE_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hE_deriv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hE_le τ (Ico_subset_Icc_self hτ)) hs
    have hEs : E s = (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What s i‖ ^ 2 := by
      simp [E, relMechanicalEnergy_def, hU s hs]
    have hEt₁ : E t₁ = (1 / 2 : ℝ) * P.M * ∑ i : Fin N, ‖What t₁ i‖ ^ 2 := by
      simp [E, relMechanicalEnergy_def, hU t₁ ⟨le_rfl, ht⟩]
    rw [hEs, hEt₁, show -(2 * Khat / P.M * (s - t₁)) = -(2 * Khat / P.M) * (s - t₁) by ring]
      at hgr
    have hgr' : ((1 / 2 : ℝ) * P.M) * ∑ i : Fin N, ‖What s i‖ ^ 2 ≤
        ((1 / 2 : ℝ) * P.M) *
          ((∑ i : Fin N, ‖What t₁ i‖ ^ 2) * Real.exp (-(2 * Khat / P.M) * (s - t₁))) := by
      linarith
    exact le_of_mul_le_mul_left hgr' (by positivity)
  refine ⟨hE_decay t ⟨ht, le_rfl⟩, fun i ↦ ?_⟩
  have hW_cont_i : ContinuousOn (fun τ ↦ What τ i) (Icc t₁ t) := fun τ hτ ↦
    ((hsol τ hτ.1 i).2).continuousAt.continuousWithinAt
  have hX_ftc : Xhat t i - Xhat t₁ i = ∫ τ in t₁..t, What τ i :=
    (integral_eq_sub_of_hasDerivAt_of_le ht
      (fun τ hτ ↦ (hsol τ hτ.1 i).1.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hsol τ hτ.1.le i).1) (hW_cont_i.intervalIntegrable_of_Icc ht)).symm
  let S₀ := Real.sqrt (∑ j : Fin N, ‖What t₁ j‖ ^ 2)
  have hW_le : ∀ τ ∈ Icc t₁ t, ‖What τ i‖ ≤ S₀ * Real.exp (-(Khat / P.M) * (τ - t₁)) :=
    fun τ hτ ↦ by
      have hid : (S₀ * Real.exp (-(Khat / P.M) * (τ - t₁))) ^ 2 =
          (∑ j : Fin N, ‖What t₁ j‖ ^ 2) * Real.exp (-(2 * Khat / P.M) * (τ - t₁)) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.exp_nat_mul]
        congr 2; ring
      exact le_of_sq_le_sq (by
        rw [hid]
        exact (Finset.single_le_sum (f := fun j : Fin N ↦ ‖What τ j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hE_decay τ hτ)) (by positivity)
  have hexp_cont : Continuous (fun τ : ℝ ↦ S₀ * Real.exp (-(Khat / P.M) * (τ - t₁))) := by
    fun_prop
  have hint_exp : ∫ τ in t₁..t, S₀ * Real.exp (-(Khat / P.M) * (τ - t₁)) =
      S₀ * (P.M / Khat) * (1 - Real.exp (-(Khat / P.M) * (t - t₁))) := by
    let Fp : ℝ → ℝ := fun τ ↦ -S₀ * (P.M / Khat) * Real.exp (-(Khat / P.M) * (τ - t₁))
    have hFd : ∀ τ ∈ uIcc t₁ t,
        HasDerivAt Fp (S₀ * Real.exp (-(Khat / P.M) * (τ - t₁))) τ := fun τ _ ↦ by
      have harg := ((hasDerivAt_id' τ).sub_const t₁).const_mul (-(Khat / P.M))
      exact (harg.exp.const_mul (-S₀ * (P.M / Khat))).congr_deriv (by
        rw [show -(Khat / P.M) * 1 = -(Khat / P.M) by ring]
        field_simp [hM.ne', hKhat.ne'])
    have hftc := integral_eq_sub_of_hasDerivAt hFd (hexp_cont.intervalIntegrable t₁ t)
    simp only [Fp, sub_self, mul_zero, Real.exp_zero, mul_one] at hftc; linarith
  calc ‖Xhat t i - Xhat t₁ i‖ = ‖∫ τ in t₁..t, What τ i‖ := by rw [hX_ftc]
    _ ≤ ∫ τ in t₁..t, ‖What τ i‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ τ in t₁..t, S₀ * Real.exp (-(Khat / P.M) * (τ - t₁)) :=
        integral_mono_on ht (hW_cont_i.norm.intervalIntegrable_of_Icc ht)
          (hexp_cont.intervalIntegrable t₁ t) hW_le
    _ = S₀ * (P.M / Khat) * (1 - Real.exp (-(Khat / P.M) * (t - t₁))) := hint_exp

/-- Convergence of relative velocities `‖w_i(t) - w̄(t)‖ → 0` under spatial stabilization and
Assumption 4 (`CdV < Kv`) via Barbalat's lemma
(`ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt`). -/
theorem tendsto_relVel_zero_of_spatialStabilization {N d : ℕ} {P : FlockingParams}
    {Kv CdV t₁ : ℝ} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hstab : HasSpatialStabilization P X t₁)
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (hK : CdV < Kv) :
    ∀ i : Fin N, Tendsto (fun t ↦ ‖W t i - centerOfMassVel (W t)‖) atTop (𝓝 0) := by
  intro i
  have hN : 0 < N := i.pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isBoundedVelNonlinJacobian_iff] at hJ
  have hKhat : 0 < Kv - CdV := sub_pos.mpr hK
  let Xhat : ℝ → AgentConfig N d := fun t ↦ relCenterPos (X t)
  let What : ℝ → AgentConfig N d := fun t ↦ relCenterVel (W t)
  let wbar : ℝ → AgentVec d := fun t ↦ centerOfMassVel (W t)
  have hpost := relCenter_ode_after_stabilization Kv hsol hstab
  have hpost' := (isRelCenterPostStabSolution_iff P Kv t₁ wbar Xhat What).mp hpost
  have hsum : ∀ τ ≥ t₁, ∑ j : Fin N, What τ j = 0 := fun τ _ ↦ sum_relCenterVel_eq_zero hN (W τ)
  let S : ℝ → ℝ := fun τ ↦ ∑ j : Fin N, ‖What τ j‖ ^ 2
  let Sext : ℝ → ℝ := fun τ ↦ S (max τ t₁)
  have hS_deriv : ∀ τ ≥ t₁, HasDerivAt S
      (2 * ∑ j : Fin N, inner ℝ (What τ j)
        (P.M⁻¹ • (conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j -
          Kv • What τ j + velNonlinPart P Kv (wbar τ + What τ j) -
          (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k)))) τ := fun τ hτ ↦ by
    simpa [S, Finset.mul_sum] using HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ ↦ ((hpost' τ hτ j).2).norm_sq
  have hS_cont : ContinuousOn S (Ici t₁) := fun τ hτ ↦
    (hS_deriv τ hτ).continuousAt.continuousWithinAt
  have hSext_cont : Continuous Sext := continuousOn_univ.mp
    (hS_cont.comp (continuous_id.max continuous_const).continuousOn
      fun x _ ↦ le_max_right x t₁)
  let Λ : ℝ → ℝ := fun u ↦ ∫ τ in t₁..u, Sext τ
  have hΛ_deriv : ∀ u, HasDerivAt Λ (Sext u) u := fun u ↦
    integral_hasDerivAt_right (hSext_cont.intervalIntegrable t₁ u)
      (hSext_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hSext_cont.continuousAt
  let E0 := relMechanicalEnergy P (Xhat t₁) (What t₁)
  have hΛ_bdd : ∀ t ≥ t₁, Λ t ≤ E0 / (Kv - CdV) := fun t ht ↦ by
    have heq : Λ t = ∫ τ in t₁..t, S τ := integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ; simp [Sext, max_eq_left hτ.1]
    rw [heq]
    have hthm5 := (repaired_thm5_relative_energy_and_displacement hpost hsum hJ hK ht).2.1
    exact hthm5.trans (mul_le_of_le_one_right
      (div_nonneg (relMechanicalEnergy_nonneg P _ _) hKhat.le)
      (sub_le_self 1 (Real.exp_pos _).le))
  let Λ_sub : ℝ → ℝ := fun s ↦ Λ (max s t₁)
  have hΛ_sub_mono : Monotone Λ_sub := fun a b hab ↦ by
    have hdiff : Λ (max b t₁) - Λ (max a t₁) = ∫ τ in (max a t₁)..(max b t₁), Sext τ := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hSext_cont.intervalIntegrable t₁ (max a t₁))
        (hSext_cont.intervalIntegrable (max a t₁) (max b t₁))
      change Λ (max a t₁) + ∫ τ in (max a t₁)..(max b t₁), Sext τ = Λ (max b t₁) at hadj
      linarith
    have hnn : 0 ≤ ∫ τ in (max a t₁)..(max b t₁), Sext τ :=
      integral_nonneg (max_le_max hab le_rfl) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hΛ_lim : Tendsto Λ atTop (𝓝 (⨆ s, Λ_sub s)) := by
    refine (tendsto_atTop_ciSup hΛ_sub_mono ⟨E0 / (Kv - CdV), by
      rintro _ ⟨s, rfl⟩; exact hΛ_bdd _ (le_max_right s t₁)⟩).congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with s hs; simp [Λ_sub, max_eq_left hs]
  let RW : ℝ := Real.sqrt (2 * E0 / P.M)
  have hE0_nn : 0 ≤ E0 := relMechanicalEnergy_nonneg P _ _
  have hW_bd : ∀ τ ≥ t₁, ∀ j : Fin N, ‖What τ j‖ ≤ RW := fun τ hτ j ↦ by
    have hEτ := (repaired_thm5_relative_energy_and_displacement hpost hsum hJ hK hτ).1
    have h1 : (1 / 2 : ℝ) * P.M * ‖What τ j‖ ^ 2 ≤ relMechanicalEnergy P (Xhat τ) (What τ) := by
      rw [relMechanicalEnergy_def]
      have hle := Finset.single_le_sum (f := fun k : Fin N ↦ ‖What τ k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      linarith [repulsivePotential_nonneg P (Xhat τ),
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) P.hM.le)]
    exact (Real.le_sqrt (norm_nonneg _) (div_nonneg (mul_nonneg two_pos.le hE0_nn) P.hM.le)).mpr
      ((le_div_iff₀ P.hM).mpr (by linarith))
  have hKv_pos : 0 < Kv := lt_of_le_of_lt hJ.1 hK
  let M_acc := P.M⁻¹ * (((N - 1 : ℕ) : ℝ) * P.A * P.rC + ((N - 1 : ℕ) : ℝ) * (2 * P.B * RW) +
    Kv * RW + 2 * CdV * RW)
  have hBd_val : ∀ τ ≥ t₁, ∀ j : Fin N,
      ‖P.M⁻¹ • (conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j -
        Kv • What τ j + velNonlinPart P Kv (wbar τ + What τ j) -
        (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k))‖ ≤
        M_acc := fun τ hτ j ↦ by
    have hc := norm_conservativeForce_le P (Xhat τ) j
    have hd_f :
        ‖dissipativeForce P (Xhat τ) (What τ) j‖ ≤ ((N - 1 : ℕ) : ℝ) * (2 * P.B * RW) := by
      rw [dissipativeForce_def]
      refine (norm_sum_le _ _).trans ?_
      have hpair : ∀ k ∈ Finset.univ.erase j,
          ‖pairDissipativeForce P (Xhat τ j) (Xhat τ k) (What τ j) (What τ k)‖ ≤
            2 * P.B * RW := fun k _ ↦ by
        rw [pairDissipativeForce_def, norm_smul, norm_neg,
          Real.norm_of_nonneg (mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _)))]
        have hw1 : P.B * P.wD ‖Xhat τ j - Xhat τ k‖ ≤ P.B := by
          nlinarith [P.hB, P.hwD_le_one ‖Xhat τ j - Xhat τ k‖ (norm_nonneg _)]
        have hvn : ‖What τ j - What τ k‖ ≤ 2 * RW := by
          linarith [norm_sub_le (What τ j) (What τ k), hW_bd τ hτ j, hW_bd τ hτ k]
        exact (mul_le_mul hw1 hvn (norm_nonneg _) P.hB.le).trans_eq (by ring)
      calc ∑ k ∈ Finset.univ.erase j,
            ‖pairDissipativeForce P (Xhat τ j) (Xhat τ k) (What τ j) (What τ k)‖
          ≤ ∑ _k ∈ Finset.univ.erase j, 2 * P.B * RW := Finset.sum_le_sum hpair
        _ = ((N - 1 : ℕ) : ℝ) * (2 * P.B * RW) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkv : ‖Kv • What τ j‖ ≤ Kv * RW := by
      rw [norm_smul, Real.norm_of_nonneg hKv_pos.le]
      exact mul_le_mul_of_nonneg_left (hW_bd τ hτ j) hKv_pos.le
    have hnl : ‖velNonlinPart P Kv (wbar τ + What τ j) -
        (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k)‖ ≤ 2 * CdV * RW := by
      have heq1 : velNonlinPart P Kv (wbar τ + What τ j) =
          (N : ℝ)⁻¹ • ∑ _k : Fin N, velNonlinPart P Kv (wbar τ + What τ j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ N,
          smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
      have hrew : velNonlinPart P Kv (wbar τ + What τ j) -
          (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k) =
          (N : ℝ)⁻¹ • ∑ k : Fin N, (velNonlinPart P Kv (wbar τ + What τ j) -
            velNonlinPart P Kv (wbar τ + What τ k)) := by
        nth_rw 1 [heq1]; rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      have hterm : ∀ k : Fin N,
          ‖velNonlinPart P Kv (wbar τ + What τ j) - velNonlinPart P Kv (wbar τ + What τ k)‖ ≤
            2 * CdV * RW := fun k ↦ by
        have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ hJ.2.1 y) (fun y _ ↦ hJ.2.2 y)
          (Set.mem_univ (wbar τ + What τ k)) (Set.mem_univ (wbar τ + What τ j))
        rw [show (wbar τ + What τ j) - (wbar τ + What τ k) = What τ j - What τ k by abel] at hmvt
        calc ‖velNonlinPart P Kv (wbar τ + What τ j) - velNonlinPart P Kv (wbar τ + What τ k)‖
            ≤ CdV * ‖What τ j - What τ k‖ := hmvt
          _ ≤ CdV * (2 * RW) := mul_le_mul_of_nonneg_left
              (by linarith [norm_sub_le (What τ j) (What τ k), hW_bd τ hτ j, hW_bd τ hτ k]) hJ.1
          _ = 2 * CdV * RW := by ring
      calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (velNonlinPart P Kv (wbar τ + What τ j) -
              velNonlinPart P Kv (wbar τ + What τ k))‖
          ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖velNonlinPart P Kv (wbar τ + What τ j) -
              velNonlinPart P Kv (wbar τ + What τ k)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, 2 * CdV * RW :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = 2 * CdV * RW := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hM.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr P.hM.le)
    have htri : ‖conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j -
        Kv • What τ j + velNonlinPart P Kv (wbar τ + What τ j) -
        (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k)‖ ≤
        ‖conservativeForce P (Xhat τ) j‖ + ‖dissipativeForce P (Xhat τ) (What τ) j‖ +
        ‖Kv • What τ j‖ + ‖velNonlinPart P Kv (wbar τ + What τ j) -
          (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k)‖ := by
      have h1 := norm_add_le
        (conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j - Kv • What τ j)
        (velNonlinPart P Kv (wbar τ + What τ j) -
          (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k))
      have h2 := norm_sub_le (conservativeForce P (Xhat τ) j +
        dissipativeForce P (Xhat τ) (What τ) j) (Kv • What τ j)
      have h3 := norm_add_le (conservativeForce P (Xhat τ) j)
        (dissipativeForce P (Xhat τ) (What τ) j)
      rw [show conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j -
          Kv • What τ j + velNonlinPart P Kv (wbar τ + What τ j) -
          (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k) =
          (conservativeForce P (Xhat τ) j + dissipativeForce P (Xhat τ) (What τ) j -
            Kv • What τ j) + (velNonlinPart P Kv (wbar τ + What τ j) -
            (N : ℝ)⁻¹ • ∑ k : Fin N, velNonlinPart P Kv (wbar τ + What τ k)) by abel]
      linarith
    linarith
  let CS := 2 * (N : ℝ) * RW * M_acc
  have hS'_bd : ∀ τ ∈ Ici t₁, ‖deriv S τ‖ ≤ CS := fun τ hτ ↦ by
    rw [(hS_deriv τ hτ).deriv, norm_mul, Real.norm_of_nonneg zero_le_two]
    calc 2 * ‖∑ j : Fin N, inner ℝ (What τ j) _‖
        ≤ 2 * ∑ j : Fin N, ‖inner ℝ (What τ j) _‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
      _ ≤ 2 * ∑ _j : Fin N, RW * M_acc :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hW_bd τ hτ j)
              (hBd_val τ hτ j) (norm_nonneg _) (Real.sqrt_nonneg _))) zero_le_two
      _ = CS := by simp [CS, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hS_uc : UniformContinuousOn S (Ici t₁) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    have hCS_pos : 0 < max CS 1 := lt_of_lt_of_le zero_lt_one (le_max_right CS 1)
    refine ⟨ε / max CS 1, div_pos hε hCS_pos, fun x hx y hy hxy ↦ ?_⟩
    have hlip : dist (S x) (S y) ≤ CS * dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      simpa [Real.norm_eq_abs, abs_sub_comm] using
        (convex_Ici t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ ((hS_deriv τ hτ).congr_deriv (hS_deriv τ hτ).deriv.symm).hasDerivWithinAt)
          hS'_bd hy hx
    calc dist (S x) (S y) ≤ CS * dist x y := hlip
      _ ≤ max CS 1 * dist x y := mul_le_mul_of_nonneg_right (le_max_left CS 1) dist_nonneg
      _ < max CS 1 * (ε / max CS 1) := mul_lt_mul_of_pos_left hxy hCS_pos
      _ = ε := mul_div_cancel₀ ε hCS_pos.ne'
  have hS_tendsto : Tendsto S atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun τ _ ↦ (hΛ_deriv τ).continuousAt.continuousWithinAt) hΛ_lim
      (fun τ hτ ↦ by
        rw [show S τ = Sext τ by simp [Sext, max_eq_left hτ]]
        exact (hΛ_deriv τ).hasDerivWithinAt)
      hS_uc
  have hsq_tendsto : Tendsto (fun t ↦ ‖What t i‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ Finset.single_le_sum
      (f := fun j : Fin N ↦ ‖What t j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      hS_tendsto
  have hrt := ((Real.continuous_sqrt.tendsto 0).comp hsq_tendsto).congr fun t ↦ by
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg (What t i))]
  rwa [Real.sqrt_zero] at hrt

/-- Repaired Corollary 2: under Assumptions 1, 2,
`HasSpatialStabilization`, and Assumption 4 with `CdV < Kv`, agent velocities converge to the
center-of-mass velocity (`‖V t i - v̄(t)‖ → 0`), and both `MovingFrameExactFlocking` and
`ExhibitsExactFlocking` hold. -/
theorem repaired_corr2_exactFlocking {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl CdV t₁ : ℝ} {ql vl fL : ℝ → AgentVec d} {Q V : ℝ → AgentConfig N d}
    (hL : IsVirtualLeader ql vl fL) (hsol : IsModelSolution P ql vl Q V)
    (hfL : IsBoundedLeaderAcc fL Cl) (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hstab : HasSpatialStabilization P (fun t i ↦ Q t i - ql t) t₁)
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (hK : CdV < Kv) :
    (∀ i : Fin N, Tendsto (fun t ↦ ‖V t i - centerOfMassVel (V t)‖) atTop (𝓝 0)) ∧
      MovingFrameExactFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) ∧
      ExhibitsExactFlocking ql vl Q V := by
  have hmov := (isModelSolution_iff_isMovingFrameSolution P hL Q V).mp hsol
  have hrel : ∀ i : Fin N, Tendsto (fun t ↦ ‖V t i - centerOfMassVel (V t)‖) atTop (𝓝 0) :=
    fun i ↦ (tendsto_relVel_zero_of_spatialStabilization hmov hstab hJ hK i).congr fun t ↦ by
      have heq := relCenterVel_shift i.pos (V t) (vl t) i
      simpa [relCenterVel_apply] using congrArg norm heq
  have happrox := (exhibitsApproxFlocking_of_approxLinear hL hsol hfL hal).1
  have hpair : ∀ i j : Fin N, Tendsto (fun t ↦ ‖(V t i - vl t) - (V t j - vl t)‖) atTop (𝓝 0) :=
    fun i j ↦ by
      simp_rw [show ∀ t, (V t i - vl t) - (V t j - vl t) =
          (V t i - centerOfMassVel (V t)) - (V t j - centerOfMassVel (V t)) from fun t ↦ by abel]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ norm_sub_le _ _)
        (by simpa using (hrel i).add (hrel j))
  have hmf : MovingFrameExactFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) :=
    (movingFrameExactFlocking_iff _ _).mpr ⟨happrox, hpair⟩
  exact ⟨hrel, hmf, (exhibitsExactFlocking_iff_movingFrame ql vl Q V).mpr hmf⟩

/-- Variant of `repaired_corr2_exactFlocking` taking `2 ≤ N` and `0 < Kv - C3Const N CdV`. -/
theorem repaired_corr2_exactFlocking_of_lt_C3Const {N d : ℕ} (hN : 2 ≤ N)
    {P : FlockingParams} {Kp Cp Kv Cv Cl CdV t₁ : ℝ}
    {ql vl fL : ℝ → AgentVec d} {Q V : ℝ → AgentConfig N d}
    (hL : IsVirtualLeader ql vl fL) (hsol : IsModelSolution P ql vl Q V)
    (hfL : IsBoundedLeaderAcc fL Cl) (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hstab : HasSpatialStabilization P (fun t i ↦ Q t i - ql t) t₁)
    (hJ : IsBoundedVelNonlinJacobian P d Kv CdV) (hK : 0 < Kv - C3Const N CdV) :
    (∀ i : Fin N, Tendsto (fun t ↦ ‖V t i - centerOfMassVel (V t)‖) atTop (𝓝 0)) ∧
      MovingFrameExactFlocking (fun t i ↦ Q t i - ql t) (fun t i ↦ V t i - vl t) ∧
      ExhibitsExactFlocking ql vl Q V :=
  repaired_corr2_exactFlocking hL hsol hfL hal hstab hJ
    (cdV_lt_kv_of_lt_C3Const hN ((isBoundedVelNonlinJacobian_iff _ _ _ _).mp hJ).1 hK)

private lemma norm_le_eventual_of_vel_ode {d : ℕ} {P : FlockingParams} {t₁ Kv CdV C : ℝ}
    (hK : CdV < Kv) (hC : 0 ≤ C) {wbar w' : ℝ → AgentVec d}
    (hw : ∀ t ≥ t₁, HasDerivAt wbar (w' t) t)
    (hle : ∀ t ≥ t₁, ‖w' t + (Kv / P.M) • wbar t‖ ≤ (CdV / P.M) * ‖wbar t‖ + C / P.M) :
    ∀ ε > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, ‖wbar t‖ ≤ ε + C / (Kv - CdV) := by
  intro ε hε
  let K := Kv - CdV
  have hKpos : 0 < K := sub_pos.mpr hK
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let η : ℝ → ℝ := fun t ↦ Real.sqrt (‖wbar t‖ ^ 2 + δ ^ 2)
  have hη_pos : ∀ t, 0 < η t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hη_deriv : ∀ t ≥ t₁, HasDerivAt η (inner ℝ (wbar t) (w' t) / η t) t := fun t ht ↦
    ((((hw t ht).norm_sq).add_const (δ ^ 2)).sqrt (by positivity)).congr_deriv (by
      simp only [η]; field_simp [(hη_pos t).ne'])
  have hη_ineq : ∀ t ∈ Ici t₁,
      inner ℝ (wbar t) (w' t) / η t ≤ -(K / P.M) * η t + (C / P.M + (K / P.M) * δ) :=
    fun t ht ↦ by
      have ht₁ : t₁ ≤ t := mem_Ici.mp ht
      let r := w' t + (Kv / P.M) • wbar t
      have hw'_eq : w' t = -(Kv / P.M) • wbar t + r := by simp [r]
      have hnorm_le : ‖wbar t‖ ≤ η t :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg δ))
      have hr_bd : inner ℝ (wbar t) r ≤ (CdV / P.M) * ‖wbar t‖ ^ 2 + (C / P.M) * η t := by
        have hcs : inner ℝ (wbar t) r ≤ ‖wbar t‖ * ((CdV / P.M) * ‖wbar t‖ + C / P.M) :=
          ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
            (mul_le_mul_of_nonneg_left (hle t ht₁) (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hC P.hM.le)]
      have hinner : inner ℝ (wbar t) (w' t) ≤ -(K / P.M) * ‖wbar t‖ ^ 2 + (C / P.M) * η t := by
        rw [hw'_eq, inner_add_right, neg_smul, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq, neg_mul]
        have hsub : -(Kv / P.M) * ‖wbar t‖ ^ 2 + (CdV / P.M) * ‖wbar t‖ ^ 2 =
            -(K / P.M) * ‖wbar t‖ ^ 2 := by simp [K]; ring
        linarith
      have hquad : -(K / P.M) * ‖wbar t‖ ^ 2 / η t ≤ -(K / P.M) * η t + (K / P.M) * δ := by
        have hsq : ‖wbar t‖ ^ 2 = η t ^ 2 - δ ^ 2 := by
          simp only [η, Real.sq_sqrt (by positivity : 0 ≤ ‖wbar t‖ ^ 2 + δ ^ 2)]; ring
        have hδ_le : δ ≤ η t :=
          (Real.le_sqrt hδ.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
        have hdiv : δ ^ 2 / η t ≤ δ := (div_le_iff₀ (hη_pos t)).mpr (by nlinarith)
        rw [hsq, show -(K / P.M) * (η t ^ 2 - δ ^ 2) / η t =
          -(K / P.M) * η t + (K / P.M) * (δ ^ 2 / η t) by field_simp [(hη_pos t).ne']; ring]
        nlinarith [div_pos hKpos P.hM]
      have hdiv : inner ℝ (wbar t) (w' t) / η t ≤
          (-(K / P.M) * ‖wbar t‖ ^ 2 + (C / P.M) * η t) / η t :=
        div_le_div_of_nonneg_right hinner (hη_pos t).le
      rw [add_div, mul_div_cancel_right₀ _ (hη_pos t).ne'] at hdiv; linarith
  have hμ : 0 < K / P.M := div_pos hKpos P.hM
  have hexp_lim : Tendsto (fun t : ℝ ↦ η t₁ * Real.exp (-(K / P.M) * (t - t₁))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(K / P.M) * (t - t₁)) atTop atBot :=
      ((tendsto_atTop_add_const_right atTop (-t₁) tendsto_id).congr
        (fun x ↦ sub_eq_add_neg x t₁)).const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (η t₁)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hexp_lim.eventually (gt_mem_nhds hδ))
  refine ⟨max T t₁, le_max_right _ _, fun t ht ↦ ?_⟩
  have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le hμ
    (fun s hs ↦ (hη_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hη_deriv s hs).hasDerivWithinAt) hη_ineq (le_trans (le_max_right _ _) ht)
  rw [show (C / P.M + (K / P.M) * δ) / (K / P.M) = C / K + δ by
    field_simp [P.hM.ne', hKpos.ne']] at hcomp
  have hnorm_le : ‖wbar t‖ ≤ η t :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg δ))
  have hexp_le1 : (C / K + δ) * (1 - Real.exp (-(K / P.M) * (t - t₁))) ≤ C / K + δ :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
  have hT_le := hT t (le_trans (le_max_left _ _) ht)
  dsimp only [K, δ] at *
  linarith

/-- Repaired Theorem 6, approximately-linear version: under
Assumption 1 and `IsApproxLinear (velAlignmentForce P) (-Kv) Cv` (`0 < Kv`), any solution of
`\label{non-diss:eq:dynmaics-com-noconserve}` satisfies eventually
`‖w̄(t)‖ ≤ ε₂ + (C_v + M C_l) / K_v`. -/
theorem repaired_thm6_approxLinear {N d : ℕ} {P : FlockingParams} {Kv Cv Cl t₁ : ℝ}
    {fL : ℝ → AgentVec d} {What : ℝ → AgentConfig N d} {xbar wbar : ℝ → AgentVec d}
    (hfL : IsBoundedLeaderAcc fL Cl)
    (halV : IsApproxLinear (velAlignmentForce (d := d) P) (-Kv) Cv) (hKv : 0 < Kv)
    (hsol : IsComPostStabSolution P Kv t₁ fL What xbar wbar) :
    ∀ ε₂ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, ‖wbar t‖ ≤ ε₂ + (Cv + P.M * Cl) / Kv := by
  rw [isBoundedLeaderAcc_iff] at hfL
  rw [isApproxLinear_iff] at halV
  rw [isComPostStabSolution_iff] at hsol
  intro ε₂ hε₂
  have hnonneg : 0 ≤ Cv + P.M * Cl := by nlinarith [halV.2.1, P.hM, hfL.1]
  have hle_ode : ∀ t ≥ max t₁ 0,
      ‖(P.M⁻¹ • (-Kv • wbar t +
          (N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t) +
        (Kv / P.M) • wbar t‖ ≤ (0 / P.M) * ‖wbar t‖ + (Cv + P.M * Cl) / P.M := by
    intro t ht
    have hsum_le : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)‖ ≤ Cv := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.cast_zero, inv_zero, zero_smul, norm_zero]; exact halV.2.1.le
      · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hterm : ∀ i : Fin N, ‖velNonlinPart P Kv (wbar t + What t i)‖ ≤ Cv := fun i ↦ by
          have hsub : velNonlinPart P Kv (wbar t + What t i) =
              velAlignmentForce P (wbar t + What t i) - (-Kv) • (wbar t + What t i) := by
            rw [velNonlinPart_apply, neg_smul, sub_neg_eq_add]
          rw [hsub]; exact halV.2.2 (wbar t + What t i)
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖velNonlinPart P Kv (wbar t + What t i)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Cv :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ = Cv := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    have hrhs : P.M⁻¹ • (-Kv • wbar t + (N : ℝ)⁻¹ • ∑ i : Fin N,
        velNonlinPart P Kv (wbar t + What t i)) - fL t + (Kv / P.M) • wbar t =
        P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t := by
      rw [smul_add, div_eq_mul_inv]; module
    rw [hrhs, zero_div, zero_mul, zero_add]
    have h1 := norm_sub_le
      (P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i))) (fL t)
    have h2 : ‖P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i))‖ ≤
        P.M⁻¹ * Cv := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hM.le)]
      exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr P.hM.le)
    have h3 : ‖fL t‖ ≤ Cl := hfL.2 t (le_trans (le_max_right _ _) ht)
    calc ‖P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t‖
        ≤ P.M⁻¹ * Cv + Cl := by linarith
      _ = (Cv + P.M * Cl) / P.M := by field_simp [P.hM.ne']
  obtain ⟨t₂, ht₂, hbd⟩ := norm_le_eventual_of_vel_ode (P := P) (t₁ := max t₁ 0) hKv
    hnonneg (fun t ht ↦ (hsol t (le_trans (le_max_left _ _) ht)).2) hle_ode ε₂ hε₂
  refine ⟨t₂, le_trans (le_max_left _ _) ht₂, fun t ht ↦ ?_⟩
  simpa [sub_zero] using hbd t ht

/-- Repaired Theorem 6, Jacobian-bound version: under Assumption 1,
Assumption 4 with `CdV < Kv`, and `‖ŵ_i(t)‖ → 0`, any solution of
`\label{non-diss:eq:dynmaics-com-noconserve}` satisfies eventually
`‖w̄(t)‖ ≤ ε₂ + M C_l / (K_v - C_{δV})`. -/
theorem repaired_thm6_jacobian {N d : ℕ} {P : FlockingParams} {Kv CdV Cl t₁ : ℝ}
    {fL : ℝ → AgentVec d} {What : ℝ → AgentConfig N d} {xbar wbar : ℝ → AgentVec d}
    (hfL : IsBoundedLeaderAcc fL Cl) (hJ : IsBoundedVelNonlinJacobian P d Kv CdV)
    (hK : CdV < Kv) (hsol : IsComPostStabSolution P Kv t₁ fL What xbar wbar)
    (hWhat : ∀ i : Fin N, Tendsto (fun t ↦ ‖What t i‖) atTop (𝓝 0)) :
    ∀ ε₂ > 0, ∃ t₂ ≥ t₁, ∀ t ≥ t₂, ‖wbar t‖ ≤ ε₂ + P.M * Cl / (Kv - CdV) := by
  classical
  rw [isBoundedLeaderAcc_iff] at hfL
  rw [isBoundedVelNonlinJacobian_iff] at hJ
  rw [isComPostStabSolution_iff] at hsol
  have hKhat : 0 < Kv - CdV := sub_pos.mpr hK
  intro ε₂ hε₂
  let δ' : ℝ := (ε₂ / 2) * (Kv - CdV) / (CdV + 1)
  have hδ' : 0 < δ' := by have := hJ.1; positivity
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_all.mpr fun i ↦ (hWhat i).eventually (ge_mem_nhds hδ'))
  let T₁ := max T₀ (max t₁ 0)
  have hzero : velNonlinPart (d := d) P Kv 0 = 0 := by
    simp [velNonlinPart_apply, velAlignmentForce_def]
  let C := P.M * Cl + CdV * δ'
  have hC : 0 ≤ C := by have := P.hM; have := hfL.1; have := hJ.1; positivity
  have hle_ode : ∀ t ≥ T₁,
      ‖(P.M⁻¹ • (-Kv • wbar t +
          (N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t) +
        (Kv / P.M) • wbar t‖ ≤ (CdV / P.M) * ‖wbar t‖ + C / P.M := by
    intro t ht
    have ht₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
    have hnl_bd : ‖(N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)‖ ≤
        CdV * ‖wbar t‖ + CdV * δ' := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.cast_zero, inv_zero, zero_smul, norm_zero]
        have := hJ.1; positivity
      · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
        have hterm : ∀ i : Fin N, ‖velNonlinPart P Kv (wbar t + What t i)‖ ≤
            CdV * ‖wbar t‖ + CdV * δ' := fun i ↦ by
          have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ ↦ hJ.2.1 y) (fun y _ ↦ hJ.2.2 y)
            (Set.mem_univ (0 : AgentVec d)) (Set.mem_univ (wbar t + What t i))
          rw [hzero, sub_zero, sub_zero] at hmvt
          have htri : ‖wbar t + What t i‖ ≤ ‖wbar t‖ + δ' :=
            (norm_add_le _ _).trans (add_le_add le_rfl (hT₀ t ht₀ i))
          calc ‖velNonlinPart P Kv (wbar t + What t i)‖
              ≤ CdV * ‖wbar t + What t i‖ := hmvt
            _ ≤ CdV * (‖wbar t‖ + δ') := mul_le_mul_of_nonneg_left htri hJ.1
            _ = CdV * ‖wbar t‖ + CdV * δ' := by ring
        calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)‖
            ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖velNonlinPart P Kv (wbar t + What t i)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (CdV * ‖wbar t‖ + CdV * δ') :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
                (inv_nonneg.mpr (Nat.cast_nonneg N))
          _ = CdV * ‖wbar t‖ + CdV * δ' := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    have hrhs : P.M⁻¹ • (-Kv • wbar t + (N : ℝ)⁻¹ • ∑ i : Fin N,
        velNonlinPart P Kv (wbar t + What t i)) - fL t + (Kv / P.M) • wbar t =
        P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i)) - fL t := by
      rw [smul_add, div_eq_mul_inv]; module
    rw [hrhs]
    have htri := norm_sub_le
      (P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i))) (fL t)
    have hsc : ‖P.M⁻¹ • ((N : ℝ)⁻¹ • ∑ i : Fin N, velNonlinPart P Kv (wbar t + What t i))‖ ≤
        P.M⁻¹ * (CdV * ‖wbar t‖ + CdV * δ') := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hM.le)]
      exact mul_le_mul_of_nonneg_left hnl_bd (inv_nonneg.mpr P.hM.le)
    have hfl := hfL.2 t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
    have hid : P.M⁻¹ * (CdV * ‖wbar t‖ + CdV * δ') + Cl = (CdV / P.M) * ‖wbar t‖ + C / P.M := by
      simp only [C]; field_simp [P.hM.ne']; ring
    linarith
  obtain ⟨t₂, ht₂, hbd⟩ := norm_le_eventual_of_vel_ode (P := P) (t₁ := T₁) hK hC
    (fun t ht ↦ (hsol t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)).2)
    hle_ode (ε₂ / 2) (half_pos hε₂)
  refine ⟨t₂, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht₂, fun t ht ↦ ?_⟩
  have hid : CdV * δ' / (Kv - CdV) = (CdV / (CdV + 1)) * (ε₂ / 2) := by
    simp only [δ']; field_simp [hKhat.ne', (by linarith [hJ.1] : CdV + 1 ≠ 0)]
  have hfrac : CdV / (CdV + 1) ≤ 1 := (div_le_one (by linarith [hJ.1])).mpr (by linarith)
  have hδ_le : CdV * δ' / (Kv - CdV) ≤ ε₂ / 2 := by rw [hid]; nlinarith
  have hsp : ε₂ / 2 + C / (Kv - CdV) ≤ ε₂ + P.M * Cl / (Kv - CdV) := by
    simp only [C, add_div]; linarith
  exact (hbd t ht).trans hsp

end

end Papers.arxiv_2311_05181
