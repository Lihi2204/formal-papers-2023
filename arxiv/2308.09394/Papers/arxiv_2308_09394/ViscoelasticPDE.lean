module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2308_09394.AdjointCalculus
public import Papers.arxiv_2308_09394.PoiseuilleAndSIMPLEC

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_09394.FormulationEquivalence
import Papers.arxiv_2308_09394.ScalingSquaring

/-!
# Viscoelastic PDE System, Backward-Euler / Picard Consistency, and Witnesses

This module formalizes the Section 4 continuous Navier--Stokes + log-conformation + Kramers
viscoelastic PDE system, the Backward-Euler / Picard linearization step, steady fixed-point
consistency over `EuclideanSpace ℝ (Fin d)` using canonical `TauCeti.PDE`, `Elasticity`,
`Matrix.deformationMatrix`/`infinitesimalStrain`/`infinitesimalRotation`, and `gradient` carriers
with explicit parameter positivity and classical regularity guards, and joint non-vacuity witnesses
for SIMPLEC and the coupled PDE system from `main.tex`
(arXiv:2308.09394v2), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2308_09394.SteadyViscoelasticPDE`: steady incompressible Navier--Stokes +
  log-conformation + Kramers PDE system (`main.tex:603-622`).
* `Papers.arxiv_2308_09394.BackwardEulerPicardStep`: backward-Euler Picard iteration step
  (`main.tex:648-664`).
* `Papers.arxiv_2308_09394.steady_picard_backwardEuler_consistency`: fixed-point equivalence
  between `BackwardEulerPicardStep` and `SteadyViscoelasticPDE` (`main.tex:603-664`).
* `Papers.arxiv_2308_09394.simplec_joint_nonvacuity`,
  `Papers.arxiv_2308_09394.steadyViscoelasticPDE_joint_nonvacuity`: nontrivial joint
  non-vacuity witnesses.

## Source correspondence

* `main.tex` (Section 4, lines 603–664): `SteadyViscoelasticPDE`, `BackwardEulerPicardStep`,
  `steady_picard_backwardEuler_consistency`.
* `main.tex` (Section 4.2, lines 670–708):
  `simplec_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2308_09394

open Matrix

/-! ### 1. Backward-Euler / Picard Steady-State Consistency -/

section BackwardEulerPicard

open scoped Matrix.Norms.Frobenius

/-- Steady-state incompressible Navier--Stokes + log-conformation + Kramers PDE system on
`EuclideanSpace ℝ (Fin d)` with parameter positivity and classical regularity guards
(`main.tex:603-622`). -/
def SteadyViscoelasticPDE {d : ℕ} (rho etas etap lam : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (Psi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hPsi : ∀ x, (Psi x).IsSymm)
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < rho ∧ 0 ≤ etas ∧ 0 ≤ etap ∧ 0 < lam ∧
  ContDiff ℝ 2 u ∧ Differentiable ℝ p ∧ Differentiable ℝ Psi ∧ Differentiable ℝ tau ∧
  (∀ x, TauCeti.PDE.pointwiseDiv u x = 0) ∧
  (∀ x, rho • TauCeti.PDE.directionalConvection u u x =
    -gradient p x + Elasticity.tensorDiv (fun y ↦ etas • Matrix.deformationMatrix u y) x +
      Elasticity.tensorDiv tau x) ∧
  (∀ x, fderiv ℝ Psi x (u x) =
    -(Psi x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x)) +
      Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi x +
      (2 : ℝ) • fOpAd (Psi x) (hPsi x)
        (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) -
      P (NormedSpace.exp (Psi x)) * NormedSpace.exp (-(Psi x))) ∧
  (∀ x, tau x = kramersStress etap lam (Psi x))

/-- Unapplied unfolding of `SteadyViscoelasticPDE`. -/
theorem steadyViscoelasticPDE_def {d : ℕ} (rho etas etap lam : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (Psi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hPsi : ∀ x, (Psi x).IsSymm)
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    SteadyViscoelasticPDE rho etas etap lam P u p Psi hPsi tau ↔
      0 < rho ∧ 0 ≤ etas ∧ 0 ≤ etap ∧ 0 < lam ∧
      ContDiff ℝ 2 u ∧ Differentiable ℝ p ∧ Differentiable ℝ Psi ∧ Differentiable ℝ tau ∧
      (∀ x, TauCeti.PDE.pointwiseDiv u x = 0) ∧
      (∀ x, rho • TauCeti.PDE.directionalConvection u u x =
        -gradient p x + Elasticity.tensorDiv (fun y ↦ etas • Matrix.deformationMatrix u y) x +
          Elasticity.tensorDiv tau x) ∧
      (∀ x, fderiv ℝ Psi x (u x) =
        -(Psi x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x)) +
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi x +
          (2 : ℝ) • fOpAd (Psi x) (hPsi x)
            (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) -
          P (NormedSpace.exp (Psi x)) * NormedSpace.exp (-(Psi x))) ∧
      (∀ x, tau x = kramersStress etap lam (Psi x)) := by
  rfl

/-- Backward-Euler Picard iteration equations for `(u_i, p_i, Ψ_i, τ_i)` given previous
iterates `(u_{i-1}, Ψ_{i-1}, τ_{i-1})` and previous time-step fields `(u_{t-Δt}, Ψ_{t-Δt})`, on
`EuclideanSpace ℝ (Fin d)` with positivity and classical regularity guards (`main.tex:648-664`).
-/
def BackwardEulerPicardStep {d : ℕ} (dt rho etas etap lam : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u_i u_prev u_old : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (Psi_i Psi_prev Psi_old : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hPsi_prev : ∀ x, (Psi_prev x).IsSymm)
    (tau_i tau_prev : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < dt ∧ 0 < rho ∧ 0 ≤ etas ∧ 0 ≤ etap ∧ 0 < lam ∧
  ContDiff ℝ 2 u_i ∧ Differentiable ℝ u_prev ∧ Differentiable ℝ u_old ∧
  Differentiable ℝ p_i ∧ Differentiable ℝ Psi_i ∧ Differentiable ℝ Psi_prev ∧
  Differentiable ℝ Psi_old ∧ Differentiable ℝ tau_i ∧ Differentiable ℝ tau_prev ∧
  (∀ x, TauCeti.PDE.pointwiseDiv u_i x = 0) ∧
  (∀ x, (rho / dt) • u_i x + rho • TauCeti.PDE.directionalConvection u_prev u_i x =
    -gradient p_i x +
      Elasticity.tensorDiv (fun y ↦ etas • Matrix.deformationMatrix u_i y) x +
      Elasticity.tensorDiv tau_prev x + (rho / dt) • u_old x) ∧
  (∀ x, (1 / dt) • Psi_i x + fderiv ℝ Psi_i x (u_i x) =
    -(Psi_prev x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u_i x)) +
      Matrix.infinitesimalRotation (Matrix.deformationMatrix u_i x) * Psi_prev x +
      (2 : ℝ) • fOpAd (Psi_prev x) (hPsi_prev x)
        (Matrix.infinitesimalStrain (Matrix.deformationMatrix u_i x)) -
      P (NormedSpace.exp (Psi_prev x)) * NormedSpace.exp (-(Psi_prev x)) +
      (1 / dt) • Psi_old x) ∧
  (∀ x, tau_i x = kramersStress etap lam (Psi_i x))

/-- Unapplied unfolding of `BackwardEulerPicardStep`. -/
theorem backwardEulerPicardStep_def {d : ℕ} (dt rho etas etap lam : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u_i u_prev u_old : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p_i : EuclideanSpace ℝ (Fin d) → ℝ)
    (Psi_i Psi_prev Psi_old : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hPsi_prev : ∀ x, (Psi_prev x).IsSymm)
    (tau_i tau_prev : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    BackwardEulerPicardStep dt rho etas etap lam P u_i u_prev u_old p_i Psi_i Psi_prev Psi_old
        hPsi_prev tau_i tau_prev ↔
      0 < dt ∧ 0 < rho ∧ 0 ≤ etas ∧ 0 ≤ etap ∧ 0 < lam ∧
      ContDiff ℝ 2 u_i ∧ Differentiable ℝ u_prev ∧ Differentiable ℝ u_old ∧
      Differentiable ℝ p_i ∧ Differentiable ℝ Psi_i ∧ Differentiable ℝ Psi_prev ∧
      Differentiable ℝ Psi_old ∧ Differentiable ℝ tau_i ∧ Differentiable ℝ tau_prev ∧
      (∀ x, TauCeti.PDE.pointwiseDiv u_i x = 0) ∧
      (∀ x, (rho / dt) • u_i x + rho • TauCeti.PDE.directionalConvection u_prev u_i x =
        -gradient p_i x +
          Elasticity.tensorDiv (fun y ↦ etas • Matrix.deformationMatrix u_i y) x +
          Elasticity.tensorDiv tau_prev x + (rho / dt) • u_old x) ∧
      (∀ x, (1 / dt) • Psi_i x + fderiv ℝ Psi_i x (u_i x) =
        -(Psi_prev x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u_i x)) +
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u_i x) * Psi_prev x +
          (2 : ℝ) • fOpAd (Psi_prev x) (hPsi_prev x)
            (Matrix.infinitesimalStrain (Matrix.deformationMatrix u_i x)) -
          P (NormedSpace.exp (Psi_prev x)) * NormedSpace.exp (-(Psi_prev x)) +
          (1 / dt) • Psi_old x) ∧
      (∀ x, tau_i x = kramersStress etap lam (Psi_i x)) := by
  rfl

/-- At any steady fixed point (`u_i = u_prev = u_old`, `Ψ_i = Ψ_prev = Ψ_old`, `p_i = p`,
`τ_prev = kramersStress η_p λ ∘ Ψ`) with `0 < Δt`, the backward-Euler Picard equations hold if and
only if the steady Navier--Stokes + log-conformation + Kramers system holds. -/
theorem steady_picard_backwardEuler_consistency {d : ℕ} {dt rho etas etap lam : ℝ}
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    {u_i u_prev u_old : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p_i p : EuclideanSpace ℝ (Fin d) → ℝ}
    {Psi_i Psi_prev Psi_old : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hPsi_prev : ∀ x, (Psi_prev x).IsSymm)
    {tau_i tau_prev : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hdt : 0 < dt)
    (hu1 : u_i = u_prev) (hu2 : u_prev = u_old)
    (hPsi1 : Psi_i = Psi_prev) (hPsi2 : Psi_prev = Psi_old)
    (hp : p_i = p)
    (htau_prev : tau_prev = fun y ↦ kramersStress etap lam (Psi_prev y)) :
    BackwardEulerPicardStep dt rho etas etap lam P u_i u_prev u_old p_i Psi_i Psi_prev Psi_old
        hPsi_prev tau_i tau_prev ↔
      SteadyViscoelasticPDE rho etas etap lam P u_i p Psi_i (fun x ↦ hPsi1 ▸ hPsi_prev x)
        tau_i := by
  subst hu1 hu2 hPsi1 hPsi2 hp htau_prev
  constructor
  · rintro ⟨_, hrho, hetas, hetap, hlam, hcu, _, _, hdp, hdPsi, _, _, hdtau, _,
      hcont, hmom, hlog, htau⟩
    have htau_eq : (fun y ↦ kramersStress etap lam (Psi_i y)) = tau_i :=
      funext fun y ↦ (htau y).symm
    refine ⟨hrho, hetas, hetap, hlam, hcu, hdp, hdPsi, hdtau, hcont, fun x ↦ ?_, fun x ↦ ?_,
      htau⟩
    · have hm := hmom x
      rw [htau_eq, add_comm ((rho / dt) • u_i x)] at hm
      exact add_right_cancel hm
    · have hl := hlog x
      rw [add_comm ((1 / dt) • Psi_i x)] at hl
      exact add_right_cancel hl
  · rintro ⟨hrho, hetas, hetap, hlam, hcu, hdp, hdPsi, hdtau, hcont, hmom, hlog, htau⟩
    have htau_eq : (fun y ↦ kramersStress etap lam (Psi_i y)) = tau_i :=
      funext fun y ↦ (htau y).symm
    have hdu : Differentiable ℝ u_i := hcu.differentiable (by simp)
    have hdtau_prev : Differentiable ℝ (fun y ↦ kramersStress etap lam (Psi_i y)) := by
      rw [htau_eq]
      exact hdtau
    refine ⟨hdt, hrho, hetas, hetap, hlam, hcu, hdu, hdu, hdp, hdPsi, hdPsi, hdPsi, hdtau,
      hdtau_prev, hcont, fun x ↦ ?_, fun x ↦ ?_, htau⟩
    · rw [htau_eq, add_comm ((rho / dt) • u_i x), hmom x]
    · rw [add_comm ((1 / dt) • Psi_i x), hlog x]

end BackwardEulerPicard

/-! ### 2. Joint Non-Vacuity Witnesses -/

section JointNonVacuity

private def mk2x2Lin (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.mulVecLin M

/-- Joint non-vacuity witness instantiating the SIMPLEC pressure-correction and
velocity-correction theorems on nontrivial `2 × 2` linear operators with `u' ≠ 0` and
`p_i ≠ p*`. -/
theorem simplec_joint_nonvacuity :
    ∃ (A H H1 grad div : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (eA eAH1 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
      (uStar uPrime u_i b pStar pPrime p_i : Fin 2 → ℝ),
      eA.toLinearMap = A ∧ eAH1.toLinearMap = A - H1 ∧
      (A - H) uStar = -grad pStar + b ∧ pPrime = p_i - pStar ∧
      uPrime = -(eAH1.symm (grad pPrime)) ∧ u_i = uStar + uPrime ∧ div u_i = 0 ∧
      uPrime ≠ 0 ∧ p_i ≠ pStar ∧ H ≠ 0 ∧ H1 ≠ 0 ∧
      div (eAH1.symm (grad p_i)) =
        div (eA.symm (H uStar + b) +
          (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar)) ∧
      u_i = eA.symm (H uStar + b) +
        (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar) -
        eAH1.symm (grad p_i) := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := mk2x2Lin !![2, 0; 0, 2]
  let H : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := mk2x2Lin !![0, 1; 0, 0]
  let H1 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := mk2x2Lin !![1, 0; 0, 0]
  let grad : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.id
  let div : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := mk2x2Lin !![1, 0; 0, 0]
  let eA : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![2 * v 0, 2 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun v ↦ ![v 0 / 2, v 1 / 2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let eAH1 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, 2 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring
      invFun := fun v ↦ ![v 0, v 1 / 2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp; ring }
  let uStar : Fin 2 → ℝ := ![1, 1]
  let uPrime : Fin 2 → ℝ := ![-1, 0]
  let u_i : Fin 2 → ℝ := ![0, 1]
  let b : Fin 2 → ℝ := ![1, 3]
  let pStar : Fin 2 → ℝ := ![0, 1]
  let pPrime : Fin 2 → ℝ := ![1, 0]
  let p_i : Fin 2 → ℝ := ![1, 1]
  have heA : eA.toLinearMap = A := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;>
      simp [eA, A, mk2x2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heAH1 : eAH1.toLinearMap = A - H1 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    fin_cases i <;>
      simp [eAH1, A, H1, mk2x2Lin, dotProduct, Fin.sum_univ_two]; ring
  have hmom : (A - H) uStar = -grad pStar + b := by
    ext i
    fin_cases i <;>
      simp [A, H, grad, uStar, pStar, b, mk2x2Lin] <;>
      norm_num
  have hp : pPrime = p_i - pStar := by
    ext i; fin_cases i <;> simp [pPrime, p_i, pStar]
  have hup : uPrime = -(eAH1.symm (grad pPrime)) := by
    ext i; fin_cases i <;> simp [uPrime, eAH1, grad, pPrime]
  have hu : u_i = uStar + uPrime := by
    ext i; fin_cases i <;> simp [u_i, uStar, uPrime]
  have hcont : div u_i = 0 := by
    ext i
    fin_cases i <;> simp [div, u_i, mk2x2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huPrime_ne : uPrime ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [uPrime] at h0
  have hp_ne : p_i ≠ pStar := fun h ↦ by
    have h0 := congrFun h 0
    simp [p_i, pStar] at h0
  have hH_ne : H ≠ 0 := fun h ↦ by
    have h0 := congrFun (LinearMap.congr_fun h ![0, 1]) 0
    simp [H, mk2x2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hH1_ne : H1 ≠ 0 := fun h ↦ by
    have h0 := congrFun (LinearMap.congr_fun h ![1, 0]) 0
    simp [H1, mk2x2Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  refine ⟨A, H, H1, grad, div, eA, eAH1, uStar, uPrime, u_i, b, pStar, pPrime, p_i,
    heA, heAH1, hmom, hp, hup, hu, hcont, huPrime_ne, hp_ne, hH_ne, hH1_ne, ?_, ?_⟩
  · exact simplec_pressure_correction heA hmom hp hup hu hcont
  · exact simplec_velocity_correction heA hmom hp hup hu

section SteadyPDEWitness

open scoped Matrix.Norms.Frobenius

/-- Joint non-vacuity witness instantiating `SteadyViscoelasticPDE`,
`BackwardEulerPicardStep`, and `steady_picard_backwardEuler_consistency` on nontrivial steady
Couette shear flow `TauCeti.PDE.planarShearVelocity id` over `EuclideanSpace ℝ (Fin 2)` with
`Ψ = poiseuilleLogConf 1`, `ρ = η_s = η_p = λ = 1`. -/
theorem steadyViscoelasticPDE_joint_nonvacuity :
    ∃ (dt rho etas etap lam : ℝ)
      (P : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Psi : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (hPsi : ∀ x, (Psi x).IsSymm)
      (tau : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      0 < dt ∧ 0 < rho ∧ 0 < etas ∧ 0 < etap ∧ 0 < lam ∧
      Matrix.deformationMatrix u 0 ≠ 0 ∧ Psi 0 ≠ 0 ∧ tau 0 ≠ 0 ∧
      SteadyViscoelasticPDE rho etas etap lam P u p Psi hPsi tau ∧
      BackwardEulerPicardStep dt rho etas etap lam P u u u p Psi Psi Psi hPsi tau tau := by
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    TauCeti.PDE.planarShearVelocity id
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let Psi : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ poiseuilleLogConf 1
  let hPsi : ∀ x, (Psi x).IsSymm := fun _ ↦ poiseuilleLogConf_isSymm 1
  let P : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := oldroydBP 1
  let tau : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y ↦ kramersStress 1 1 (Psi y)
  have hu_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u x =
        ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun x ↦ by
    simpa [u, deriv_id''] using
      TauCeti.PDE.fderiv_planarShearVelocity (ψ := id) (x := x) differentiableAt_id
  have hJ : ∀ x : EuclideanSpace ℝ (Fin 2),
      Matrix.deformationMatrix u x = !![0, 1; 0, 0] := fun x ↦ by
    ext i j
    have hcol :
        (Matrix.deformationMatrix u x).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i =
          fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
        (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j (1 : ℝ)))
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply] at hcol
    have hcol_lhs :
        (Matrix.deformationMatrix u x *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
          Matrix.deformationMatrix u x i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro k _ hkj; simp [EuclideanSpace.single, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hcol_lhs, hu_fderiv x] at hcol
    rw [hcol]
    fin_cases i <;> fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply]
  have hJ_ne : Matrix.deformationMatrix u 0 ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    rw [hJ] at h01
    simp at h01
  have hPsi_ne : Psi 0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ NormedSpace.exp M 0 0) h
    dsimp only [Psi] at h00
    rw [exp_poiseuilleLogConf, NormedSpace.exp_zero] at h00
    simp at h00
  have htau_ne : tau 0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    dsimp only [tau, Psi] at h00
    rw [show poiseuilleLogConf 1 = poiseuilleLogConf (1 * 1) by simp,
      kramersStress_poiseuilleLogConf one_ne_zero 1 1] at h00
    simp at h00
  have hContU : ContDiff ℝ 2 u := TauCeti.PDE.contDiff_planarShearVelocity contDiff_id
  have hDiffPsi : Differentiable ℝ Psi := differentiable_const (poiseuilleLogConf 1)
  have hDiffTau : Differentiable ℝ tau :=
    differentiable_const (kramersStress 1 1 (poiseuilleLogConf 1))
  have hPDE : SteadyViscoelasticPDE 1 1 1 1 P u p Psi hPsi tau := by
    refine ⟨one_pos, zero_le_one, zero_le_one, one_pos, hContU, differentiable_const 0,
      hDiffPsi, hDiffTau, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun _ ↦ rfl⟩
    · exact TauCeti.PDE.pointwiseDiv_planarShearVelocity differentiableAt_id
    · have hconv : TauCeti.PDE.directionalConvection u u x = 0 :=
        TauCeti.PDE.directionalConvection_planarShearVelocity_self differentiableAt_id
      have hp : gradient p x = 0 := gradient_const x 0
      have hdiv_vel :
          Elasticity.tensorDiv (fun y ↦ (1 : ℝ) • Matrix.deformationMatrix u y) x = 0 := by
        ext i
        have hconst : ∀ j : Fin 2,
            fderiv ℝ (fun y ↦ ((1 : ℝ) • Matrix.deformationMatrix u y) i j) x = 0 := fun j ↦ by
          rw [show (fun y ↦ ((1 : ℝ) • Matrix.deformationMatrix u y) i j) =
              fun _ ↦ !![(0 : ℝ), 1; 0, 0] i j from funext fun y ↦ by
            rw [Matrix.smul_apply, one_smul, hJ y]]
          simp
        rw [Elasticity.tensorDiv_apply, Fin.sum_univ_two, hconst 0, hconst 1]
        simp
      have hdiv_tau : Elasticity.tensorDiv tau x = 0 := by
        ext i
        have hconst : ∀ j : Fin 2, fderiv ℝ (fun y ↦ tau y i j) x = 0 := fun j ↦ by
          change fderiv ℝ (fun _ ↦ kramersStress 1 1 (poiseuilleLogConf 1) i j) x = 0
          simp
        rw [Elasticity.tensorDiv_apply]
        simp [hconst]
      rw [hconv, smul_zero, hp, neg_zero, hdiv_vel, hdiv_tau, zero_add, add_zero]
    · have hconvPsi : fderiv ℝ Psi x (u x) = 0 := by simp [Psi]
      have halg : (0 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Psi x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
            Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi x) -
          (2 : ℝ) • fOpAd (Psi x) (hPsi x)
            (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
          P (NormedSpace.exp (Psi x)) * NormedSpace.exp (-(Psi x)) = 0 := by
        rw [conf_iff_logconf_algebraic (hPsi x) 0 (Matrix.deformationMatrix u x)
          (P (NormedSpace.exp (Psi x))) (oldroydBP_commute 1 _), map_zero, zero_sub]
        dsimp only [Psi, P]
        rw [exp_poiseuilleLogConf, hJ x]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [poiseuilleConf_def, oldroydBP_def] <;>
          simp [Function.swap, Matrix.vecHead, Matrix.vecTail];
          norm_num
      rw [hconvPsi]
      calc (0 : Matrix (Fin 2) (Fin 2) ℝ)
          = -(0 + (Psi x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
              Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi x) -
              (2 : ℝ) • fOpAd (Psi x) (hPsi x)
                (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
              P (NormedSpace.exp (Psi x)) * NormedSpace.exp (-(Psi x))) := by
            rw [halg, neg_zero]
        _ = -(Psi x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x)) +
              Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi x +
              (2 : ℝ) • fOpAd (Psi x) (hPsi x)
                (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) -
              P (NormedSpace.exp (Psi x)) * NormedSpace.exp (-(Psi x)) := by abel
  have hBE : BackwardEulerPicardStep (1 / 2) 1 1 1 1 P u u u p Psi Psi Psi hPsi tau tau :=
    (steady_picard_backwardEuler_consistency P hPsi (by norm_num) rfl rfl rfl rfl rfl rfl).mpr hPDE
  exact ⟨1 / 2, 1, 1, 1, 1, P, u, p, Psi, hPsi, tau, by norm_num, one_pos, one_pos,
    one_pos, one_pos, hJ_ne, hPsi_ne, htau_ne, hPDE, hBE⟩

end SteadyPDEWitness

end JointNonVacuity

end Papers.arxiv_2308_09394
