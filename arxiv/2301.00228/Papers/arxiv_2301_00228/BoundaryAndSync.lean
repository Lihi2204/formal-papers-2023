module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Explicit Newmark Integration, Boundary Conditions, Periodic Synchronization, and Consistency Error

Formalization of the time-integration, boundary-handling, modified LBE, periodic synchronization,
and consistency-error results from Sections 3.1, 3.2, and 4.1 of Schlüter, Müller, Yan, Faust, and
Müller (`arXiv:2301.00228v1`), built directly on `Papers.arxiv_2301_00228.Defs` and
`PaperLib.NumericalAnalysis.TimeIntegration.Newmark`:
1. **Explicit Newmark & Dirichlet boundaries (Eqs. (27), (32))**:
   `explicitNewmarkScheme_def`, `newmarkDispStep_def`, `newmarkVelStep_def`,
   `explicitNewmarkScheme_displUpdate_eq`, `explicitNewmarkScheme_velUpdate_eq`,
   `newmark_quadratic_exact`, `dirichletBoundaryAcc_def`, `newmarkDispStep_dirichletBoundaryAcc`,
   `newmarkDispStep_eq_iff_acc_eq_dirichletBoundaryAcc`, `newmarkVelStep_dirichletBoundaryAcc`.
2. **Finite-volume Neumann boundary balance (Eq. (29))**:
   `stressMulNormal_def`, `stressMulNormal_apply`, `segmentAvgStress_def`, `segmentAvgStress_comm`,
   `neumannBoundaryAcc_def`, `neumannBoundaryAcc_balance`,
   `neumannBoundaryAcc_zero_of_uniform_stress`, `neumannBoundaryAcc_linear_stress_exact`, and
   `errata_neumann_missing_length_counterexample`.
3. **Boundary resets, modified BGK collision, consistency error & sync (Eqs. (41), (43),
   Section 4.1)**:
   `boundaryDistReset_def`, `macroMoment_boundaryDistReset`, `macroFlux_boundaryDistReset`,
   `boundaryAvgDist_def`, `macroMoment_boundaryAvgDist`, `macroFlux_boundaryAvgDist`,
   `modifiedBGKCollision_def`, `modifiedBGKCollision_interior`,
   `modifiedBGKCollision_chopard_boundary`, `errata_modifiedLBE_missing_dt_counterexample`,
   `isConsistentDist_iff`, `consistencyError_def`, `consistencyError_eq_sqrt`,
   `consistencyError_nonneg`, `consistencyError_eq_zero_iff`,
   `consistencyError_after_sync_eq_zero`, `secondRow_modifiedBGKCollision_moment`,
   `displacedPosition_def`, `displacedPosition_zero`.
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity PaperLib.NumericalAnalysis.LatticeBoltzmann InnerProductSpace Matrix
open scoped ContDiff

/-! ### 1. Explicit Newmark Time Integration and Dirichlet Boundary Acceleration -/

section NewmarkAndDirichlet

/-- Definitional unfolding of `explicitNewmarkScheme`. -/
theorem explicitNewmarkScheme_def (dt : ℝ) :
    explicitNewmarkScheme dt = newmarkScheme 0 0 dt := rfl

/-- Evaluation of `(explicitNewmarkScheme dt).displUpdate` in any real module. -/
theorem explicitNewmarkScheme_displUpdate_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (u uDot uDDot uDDotNext : E) :
    (explicitNewmarkScheme dt).displUpdate u uDot uDDot uDDotNext =
      u + dt • uDot + (dt ^ 2 / 2) • uDDot := by
  rw [explicitNewmarkScheme_def, GeneralizedAlphaScheme.displUpdate_apply,
    newmarkScheme_beta, newmarkScheme_dt]; simp

/-- Evaluation of `(explicitNewmarkScheme dt).velUpdate` in any real module. -/
theorem explicitNewmarkScheme_velUpdate_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (uDot uDDot uDDotNext : E) :
    (explicitNewmarkScheme dt).velUpdate uDot uDDot uDDotNext =
      uDot + dt • uDDot := by
  rw [explicitNewmarkScheme_def, GeneralizedAlphaScheme.velUpdate_apply,
    newmarkScheme_gamma, newmarkScheme_dt]; simp

/-- Explicit coordinate formula for `newmarkDispStep`. -/
theorem newmarkDispStep_def (dt : ℝ) (u uDot uDDot : EuclideanSpace ℝ (Fin 2)) :
    newmarkDispStep dt u uDot uDDot = u + dt • uDot + (dt ^ 2 / 2) • uDDot :=
  explicitNewmarkScheme_displUpdate_eq dt u uDot uDDot 0

/-- Explicit coordinate formula for `newmarkVelStep`. -/
theorem newmarkVelStep_def (dt : ℝ) (uDot uDDot : EuclideanSpace ℝ (Fin 2)) :
    newmarkVelStep dt uDot uDDot = uDot + dt • uDDot :=
  explicitNewmarkScheme_velUpdate_eq dt uDot uDDot 0

/-- Explicit Newmark integration is exact for quadratic trajectories, derived from
`GeneralizedAlphaScheme.displUpdate_quadratic_exact` and `velUpdate_quadratic_exact`. -/
theorem newmark_quadratic_exact (u₀ v₀ a₀ : EuclideanSpace ℝ (Fin 2)) (t dt : ℝ) :
    newmarkDispStep dt (u₀ + t • v₀ + (t ^ 2 / 2) • a₀) (v₀ + t • a₀) a₀ =
      u₀ + (t + dt) • v₀ + ((t + dt) ^ 2 / 2) • a₀ ∧
    newmarkVelStep dt (v₀ + t • a₀) a₀ = v₀ + (t + dt) • a₀ := by
  let ut : EuclideanSpace ℝ (Fin 2) := u₀ + t • v₀ + (t ^ 2 / 2) • a₀
  let vt : EuclideanSpace ℝ (Fin 2) := v₀ + t • a₀
  have hdisp0 := (explicitNewmarkScheme dt).displUpdate_quadratic_exact ut vt a₀
  have hvel0 := (explicitNewmarkScheme dt).velUpdate_quadratic_exact vt a₀
  rw [cubicTrajectory_zero, cubicVelocity_zero, cubicAcceleration_zero,
    cubicAcceleration_apply, cubicTrajectory_apply,
    explicitNewmarkScheme_displUpdate_eq, explicitNewmarkScheme_def, newmarkScheme_dt] at hdisp0
  rw [cubicVelocity_zero, cubicAcceleration_zero, cubicAcceleration_apply,
    cubicVelocity_apply, explicitNewmarkScheme_velUpdate_eq,
    explicitNewmarkScheme_def, newmarkScheme_dt] at hvel0
  constructor
  · rw [newmarkDispStep_def dt ut vt a₀, hdisp0]
    ext i; simp only [ut, vt, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
  · rw [newmarkVelStep_def dt vt a₀, hvel0]
    ext i; simp only [vt, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `dirichletBoundaryAcc`. -/
theorem dirichletBoundaryAcc_def (dt : ℝ) (uStar u uDot : EuclideanSpace ℝ (Fin 2)) :
    dirichletBoundaryAcc dt uStar u uDot = (2 / dt ^ 2) • (uStar - u) - (2 / dt) • uDot := rfl

/-- Applying `newmarkDispStep` with `dirichletBoundaryAcc` recovers $\mathbf{u}^*$ when
$\Delta t \ne 0$. -/
@[simp]
theorem newmarkDispStep_dirichletBoundaryAcc {dt : ℝ} (hdt : dt ≠ 0)
    (uStar u uDot : EuclideanSpace ℝ (Fin 2)) :
    newmarkDispStep dt u uDot (dirichletBoundaryAcc dt uStar u uDot) = uStar := by
  ext i
  simp only [newmarkDispStep_def, dirichletBoundaryAcc_def, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hdt]; ring

/-- Sharp uniqueness of `dirichletBoundaryAcc` for $\Delta t \ne 0$. -/
theorem newmarkDispStep_eq_iff_acc_eq_dirichletBoundaryAcc {dt : ℝ} (hdt : dt ≠ 0)
    (uStar u uDot a : EuclideanSpace ℝ (Fin 2)) :
    newmarkDispStep dt u uDot a = uStar ↔ a = dirichletBoundaryAcc dt uStar u uDot := by
  constructor
  · intro h; ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h
    simp only [newmarkDispStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    simp only [dirichletBoundaryAcc_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
    field_simp [hdt, hdt2]; linarith [hi]
  · rintro rfl; exact newmarkDispStep_dirichletBoundaryAcc hdt uStar u uDot

/-- Post-step velocity at a Dirichlet boundary point driven by `dirichletBoundaryAcc`. -/
theorem newmarkVelStep_dirichletBoundaryAcc {dt : ℝ} (hdt : dt ≠ 0)
    (uStar u uDot : EuclideanSpace ℝ (Fin 2)) :
    newmarkVelStep dt uDot (dirichletBoundaryAcc dt uStar u uDot) =
      (2 / dt) • (uStar - u) - uDot := by
  ext i
  simp only [newmarkVelStep_def, dirichletBoundaryAcc_def, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  field_simp [hdt]; ring

end NewmarkAndDirichlet

/-! ### 2. Finite-Volume Cell Balance and Neumann Boundary Acceleration -/

section NeumannBoundary

/-- Definitional unfolding of `stressMulNormal`. -/
theorem stressMulNormal_def (sigma : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    stressMulNormal sigma n =
      planarRealVecMk (∑ j : Fin 2, sigma 0 j * n j) (∑ j : Fin 2, sigma 1 j * n j) := rfl

/-- Coordinate evaluation of `stressMulNormal`. -/
@[simp, grind =]
theorem stressMulNormal_apply (sigma : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    stressMulNormal sigma n i = ∑ j : Fin 2, sigma i j * n j := by fin_cases i <;> rfl

/-- Definitional unfolding of `segmentAvgStress`. -/
theorem segmentAvgStress_def (sigmaK sigmaR : Matrix (Fin 2) (Fin 2) ℝ) :
    segmentAvgStress sigmaK sigmaR = ((2 : ℝ)⁻¹) • (sigmaK + sigmaR) := rfl

/-- Symmetry of `segmentAvgStress` under swapping nodes $k$ and $r$. -/
theorem segmentAvgStress_comm (sigmaK sigmaR : Matrix (Fin 2) (Fin 2) ℝ) :
    segmentAvgStress sigmaK sigmaR = segmentAvgStress sigmaR sigmaK := by
  rw [segmentAvgStress_def, segmentAvgStress_def, add_comm]

/-- Definitional unfolding of `neumannBoundaryAcc`. -/
theorem neumannBoundaryAcc_def {ι : Type*} (neighbors : Finset ι)
    (rho vCell : ℝ) (sigmaK : Matrix (Fin 2) (Fin 2) ℝ)
    (sigmaNbr : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (segLen : ι → ℝ) (normal : ι → EuclideanSpace ℝ (Fin 2))
    (extTractionIntegral : EuclideanSpace ℝ (Fin 2)) :
    neumannBoundaryAcc neighbors rho vCell sigmaK sigmaNbr segLen normal extTractionIntegral =
      (rho * vCell)⁻¹ •
        ((∑ r ∈ neighbors,
            segLen r • stressMulNormal (segmentAvgStress sigmaK (sigmaNbr r)) (normal r)) +
          extTractionIntegral) := rfl

/-- Exact discrete cell momentum balance when $\rho \ne 0$ and $V_C \ne 0$. -/
theorem neumannBoundaryAcc_balance {ι : Type*} (neighbors : Finset ι)
    {rho vCell : ℝ} (hrho : rho ≠ 0) (hV : vCell ≠ 0)
    (sigmaK : Matrix (Fin 2) (Fin 2) ℝ)
    (sigmaNbr : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (segLen : ι → ℝ) (normal : ι → EuclideanSpace ℝ (Fin 2))
    (extTractionIntegral : EuclideanSpace ℝ (Fin 2)) :
    (rho * vCell) • neumannBoundaryAcc neighbors rho vCell sigmaK sigmaNbr segLen normal
        extTractionIntegral =
      (∑ r ∈ neighbors,
          segLen r • stressMulNormal (segmentAvgStress sigmaK (sigmaNbr r)) (normal r)) +
        extTractionIntegral := by
  rw [neumannBoundaryAcc_def, smul_smul, mul_inv_cancel₀ (mul_ne_zero hrho hV), one_smul]

/-- Equilibrium check: for a uniform stress field $\sigma_0$ on a closed cell boundary,
`neumannBoundaryAcc` vanishes identically. -/
theorem neumannBoundaryAcc_zero_of_uniform_stress {ι : Type*} (neighbors : Finset ι)
    (rho vCell : ℝ) (sigma₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (segLen : ι → ℝ) (normal : ι → EuclideanSpace ℝ (Fin 2))
    (extLen : ℝ) (extNormal : EuclideanSpace ℝ (Fin 2))
    (hclosed : (∑ r ∈ neighbors, segLen r • normal r) + extLen • extNormal = 0) :
    neumannBoundaryAcc neighbors rho vCell sigma₀ (fun _ ↦ sigma₀) segLen normal
      (extLen • stressMulNormal sigma₀ extNormal) = 0 := by
  have havg : segmentAvgStress sigma₀ sigma₀ = sigma₀ := by
    ext i j
    simp only [segmentAvgStress_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [neumannBoundaryAcc_def, havg]
  suffices hzero :
      (∑ r ∈ neighbors, segLen r • stressMulNormal sigma₀ (normal r)) +
        extLen • stressMulNormal sigma₀ extNormal = 0 by
    rw [hzero, smul_zero]
  ext i
  have hcomp : ∀ j : Fin 2,
      (∑ r ∈ neighbors, segLen r * normal r j) + extLen * extNormal j = 0 := fun j ↦ by
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) hclosed
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply] using hj
  have hsum :
      ((∑ r ∈ neighbors, segLen r • stressMulNormal sigma₀ (normal r)) +
        extLen • stressMulNormal sigma₀ extNormal) i =
      sigma₀ i 0 * ((∑ r ∈ neighbors, segLen r * normal r 0) + extLen * extNormal 0) +
        sigma₀ i 1 * ((∑ r ∈ neighbors, segLen r * normal r 1) + extLen * extNormal 1) := by
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      stressMulNormal_apply, Fin.sum_univ_two, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h0 : ∑ r ∈ neighbors, segLen r * (sigma₀ i 0 * normal r 0) =
        ∑ r ∈ neighbors, sigma₀ i 0 * (segLen r * normal r 0) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    have h1 : ∑ r ∈ neighbors, segLen r * (sigma₀ i 1 * normal r 1) =
        ∑ r ∈ neighbors, sigma₀ i 1 * (segLen r * normal r 1) :=
      Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h0, h1]
    ring
  rw [hsum, hcomp 0, hcomp 1, mul_zero, mul_zero, add_zero]
  rfl

/-- Exact acceleration recovery under a linear hydrostatic stress field: on the flat-boundary
half-cell $C = [-\Delta h/2, \Delta h/2] \times [-\Delta h/2, 0]$ ($V_C = \Delta h^2 / 2$,
`segLen = ![dh/2, dh/2, dh]`, `normal = ![-e0, e0, -e1]`) under $\sigma(\mathbf{x}) = x_0 I$
(for which $\nabla \cdot \sigma = \mathbf{e}_0$) with zero external traction integral,
`neumannBoundaryAcc` recovers the exact nonzero continuum acceleration $\rho^{-1} \mathbf{e}_0$. -/
theorem neumannBoundaryAcc_linear_stress_exact {rho dh : ℝ} (hrho : 0 < rho) (hdh : 0 < dh) :
    let e0 : EuclideanSpace ℝ (Fin 2) := planarBasis 0
    let e1 : EuclideanSpace ℝ (Fin 2) := planarBasis 1
    let vCell : ℝ := dh ^ 2 / 2
    let segLen : Fin 3 → ℝ := ![dh / 2, dh / 2, dh]
    let normal : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-e0, e0, -e1]
    let xNode : EuclideanSpace ℝ (Fin 2) := 0
    let xNbr : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-dh • e0, dh • e0, -dh • e1]
    let sigma : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (x 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    neumannBoundaryAcc Finset.univ rho vCell (sigma xNode) (fun r ↦ sigma (xNbr r))
      segLen normal 0 = rho⁻¹ • e0 := by
  intro e0 e1 vCell segLen normal xNode xNbr sigma
  have hdh2 : dh ^ 2 ≠ 0 := pow_ne_zero 2 hdh.ne'
  have hs : segLen 0 = dh / 2 ∧ segLen 1 = dh / 2 ∧ segLen 2 = dh := ⟨rfl, rfl, rfl⟩
  have hn : normal 0 = -e0 ∧ normal 1 = e0 ∧ normal 2 = -e1 := ⟨rfl, rfl, rfl⟩
  have hx : xNbr 0 = -dh • e0 ∧ xNbr 1 = dh • e0 ∧ xNbr 2 = -dh • e1 := ⟨rfl, rfl, rfl⟩
  ext i
  rw [neumannBoundaryAcc_def, Fin.sum_univ_three, hs.1, hs.2.1, hs.2.2,
    hn.1, hn.2.1, hn.2.2, hx.1, hx.2.1, hx.2.2]
  fin_cases i <;>
    simp only [vCell, xNode, sigma, e0, e1, segmentAvgStress_def, stressMulNormal_apply,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, planarBasis_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    field_simp [hrho.ne', hdh2] <;>
    ring

/-- Counterexample showing that omitting the internal segment-length factor $l_{kr}$ from the
Neumann cell-balance sum violates static continuum equilibrium: for planar energy-coercive Lamé
moduli $\lambda = 1, \mu = 1$, positive density $\rho = 1$, the $C^2$ static hydrostatic-expansion
field $\mathbf{u}(\mathbf{x}, t) = \frac{1}{4}\mathbf{x}$ (satisfying Cauchy's equation of motion
everywhere with identically zero acceleration and uniform hydrostatic stress $\sigma = I$),
and the flat-boundary half-cell $C = [-\Delta h/2, \Delta h/2] \times [-\Delta h/2, 0]$
($\Delta h = 1/2$, $V_C = \Delta h^2 / 2 = 1/8$, positive internal/external face lengths, unit
normals, distinct neighbor nodes, and closed boundary $\sum_r l_{kr}\mathbf{n}_{kr} +
l_{\mathrm{ext}}\mathbf{n}_{\mathrm{ext}} = 0$), `neumannBoundaryAcc` matches the exact zero
continuum acceleration `timeSecondDeriv u xNode 0` while omitting `segLen r` yields a nonzero
vector. -/
theorem errata_neumann_missing_length_counterexample :
    let lam : ℝ := 1
    let mu : ℝ := 1
    let rho : ℝ := 1
    let dh : ℝ := 1 / 2
    let e0 : EuclideanSpace ℝ (Fin 2) := planarBasis 0
    let e1 : EuclideanSpace ℝ (Fin 2) := planarBasis 1
    let vCell : ℝ := dh ^ 2 / 2
    let segLen : Fin 3 → ℝ := ![dh / 2, dh / 2, dh]
    let normal : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-e0, e0, -e1]
    let extLen : ℝ := dh
    let extNormal : EuclideanSpace ℝ (Fin 2) := e1
    let xNode : EuclideanSpace ℝ (Fin 2) := 0
    let xNbr : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-dh • e0, dh • e0, -dh • e1]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ ((4 : ℝ)⁻¹) • x
    0 < rho ∧ 0 < dh ∧ vCell = dh ^ 2 / 2 ∧ 0 < vCell ∧
      (∀ r, 0 < segLen r) ∧ 0 < extLen ∧
      (∀ r, ‖normal r‖ = 1) ∧ ‖extNormal‖ = 1 ∧
      (∀ r, xNbr r ≠ xNode) ∧ Pairwise (fun r s ↦ xNbr r ≠ xNbr s) ∧
      IsPlanarEnergyCoercive lam mu ∧
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) ∧
      (∀ x t, SatisfiesCauchyMotionAt lam mu rho u x t) ∧
      (∀ x t, timeSecondDeriv u x t = 0) ∧
      (∀ x, realCauchyStress lam mu (fun y ↦ u y 0) x = 1) ∧
      (∑ r : Fin 3, segLen r • normal r) + extLen • extNormal = 0 ∧
      neumannBoundaryAcc Finset.univ rho vCell
        (realCauchyStress lam mu (fun y ↦ u y 0) xNode)
        (fun r ↦ realCauchyStress lam mu (fun y ↦ u y 0) (xNbr r))
        segLen normal
        (extLen • stressMulNormal (realCauchyStress lam mu (fun y ↦ u y 0) xNode) extNormal) =
        timeSecondDeriv u xNode 0 ∧
      (rho * vCell)⁻¹ •
        ((∑ r : Fin 3,
            stressMulNormal
              (segmentAvgStress (realCauchyStress lam mu (fun y ↦ u y 0) xNode)
                (realCauchyStress lam mu (fun y ↦ u y 0) (xNbr r)))
              (normal r)) +
          extLen • stressMulNormal (realCauchyStress lam mu (fun y ↦ u y 0) xNode) extNormal) ≠
        timeSecondDeriv u xNode 0 := by
  intro lam mu rho dh e0 e1 vCell segLen normal extLen extNormal xNode xNbr u
  have hpart : ∀ (i j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      realPartial j (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((4 : ℝ)⁻¹ * y i)) x =
        if i = j then (4 : ℝ)⁻¹ else 0 := by
    intro i j x
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ)⁻¹ * y i)
        ((4 : ℝ)⁻¹ • p) x := p.hasFDerivAt.const_smul (4 : ℝ)⁻¹
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ)⁻¹ * y i) x (planarBasis j) = _
    rw [hfd.fderiv]
    simp only [p, smul_apply, PiLp.proj_apply, planarBasis_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hstress : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      realCauchyStress 1 1 (fun y ↦ u y t) x = 1 := by
    intro t x
    ext i j
    have hcs :
        realCauchyStress 1 1 (fun y ↦ u y t) x =
          (1 * (realStrainTensor (fun y ↦ u y t) x).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            ((2 : ℝ) * 1) • realStrainTensor (fun y ↦ u y t) x := rfl
    have hst :
        realStrainTensor (fun y ↦ u y t) x =
          Matrix.of fun i j ↦
            (2 : ℝ)⁻¹ * (realPartial j (fun y ↦ u y t i) x +
              realPartial i (fun y ↦ u y t j) x) := rfl
    rw [hcs, hst]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, smul_eq_mul, u, PiLp.smul_apply]
    rw [hpart 0 0 x, hpart 1 1 x, hpart i j x, hpart j i x]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Matrix.one_apply] <;> norm_num
  have hacc : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), timeSecondDeriv u x t = 0 := by
    intro x t
    have htd : timeDeriv u x = fun _ ↦ 0 := funext fun s ↦ deriv_const s (((4 : ℝ)⁻¹) • x)
    change deriv (timeDeriv u x) t = 0
    rw [htd, deriv_const]
  have hcauchy : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      SatisfiesCauchyMotionAt 1 1 1 u x t := by
    intro x t
    change realStressDiv 1 1 (fun y ↦ u y t) x = (1 : ℝ) • timeSecondDeriv u x t
    rw [hacc x t, smul_zero]
    ext i
    have hconst : ∀ (k j : Fin 2),
        realPartial j (fun y ↦ realCauchyStress 1 1 (fun z ↦ u z t) y k j) x = 0 := by
      intro k j
      have hfun : (fun y ↦ realCauchyStress 1 1 (fun z ↦ u z t) y k j) =
          fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) k j := funext fun y ↦ by rw [hstress t y]
      change fderiv ℝ (fun y ↦ realCauchyStress 1 1 (fun z ↦ u z t) y k j) x (planarBasis j) = 0
      rw [hfun, fderiv_const_apply]
      rfl
    have hsd : ∀ k : Fin 2,
        realStressDiv 1 1 (fun y ↦ u y t) x k =
          ∑ j : Fin 2, realPartial j (fun y ↦ realCauchyStress 1 1 (fun z ↦ u z t) y k j) x :=
      fun k ↦ by fin_cases k <;> rfl
    rw [hsd i]
    simp [hconst]
  have hn0 : normal 0 = -e0 := rfl
  have hn1 : normal 1 = e0 := rfl
  have hn2 : normal 2 = -e1 := rfl
  have hclosed : (∑ r : Fin 3, segLen r • normal r) + extLen • extNormal = 0 := by
    have hs0 : segLen 0 = dh / 2 := rfl
    have hs1 : segLen 1 = dh / 2 := rfl
    have hs2 : segLen 2 = dh := rfl
    ext i
    rw [Fin.sum_univ_three, hs0, hs1, hs2, hn0, hn1, hn2]
    fin_cases i <;>
      simp only [dh, extLen, extNormal, e0, e1, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.zero_apply, smul_eq_mul, planarBasis_apply, Fin.isValue] <;>
      norm_num
  have hsegLen_pos : ∀ r, 0 < segLen r := fun r ↦ by
    fin_cases r <;> dsimp only [segLen, dh] <;> norm_num
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0, planarBasis_def]
  have hnorm_e1 : ‖e1‖ = 1 := by simp [e1, planarBasis_def]
  have hnormal_unit : ∀ r, ‖normal r‖ = 1 := fun r ↦ by
    fin_cases r <;> simp [normal, norm_neg, hnorm_e0, hnorm_e1]
  have hnbr_ne_node : ∀ r, xNbr r ≠ xNode := fun r h ↦ by
    fin_cases r
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [xNbr, xNode, dh, e0] at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [xNbr, xNode, dh, e0] at h0
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [xNbr, xNode, dh, e1] at h1
  have hnbr_pair : Pairwise (fun r s ↦ xNbr r ≠ xNbr s) := fun r s hrs h ↦ by
    have h0 : xNbr r 0 = xNbr s 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hx : ∀ k : Fin 3,
        xNbr k 0 = if k = 0 then -(1 / 2 : ℝ) else if k = 1 then 1 / 2 else 0 := fun k ↦ by
      fin_cases k <;> simp [xNbr, dh, e0, e1]
    rw [hx r, hx s] at h0
    fin_cases r <;> fin_cases s <;>
      first
      | exact hrs rfl
      | norm_num at h0
  have hu_cd : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) :=
    contDiff_fst.const_smul ((4 : ℝ)⁻¹)
  refine ⟨by norm_num [rho], by norm_num [dh], rfl, by norm_num [vCell, dh],
    hsegLen_pos, by norm_num [extLen, dh], hnormal_unit, hnorm_e1,
    hnbr_ne_node, hnbr_pair, ⟨by norm_num [lam], by norm_num [mu]⟩, hu_cd,
    hcauchy, hacc, hstress 0, hclosed, ?_, ?_⟩
  · rw [hacc xNode 0]
    have hnb : (fun r ↦ realCauchyStress 1 1 (fun y ↦ u y 0) (xNbr r)) = fun _ ↦ 1 :=
      funext fun r ↦ hstress 0 (xNbr r)
    rw [hstress 0 xNode, hnb]
    exact neumannBoundaryAcc_zero_of_uniform_stress Finset.univ 1 vCell 1 segLen normal dh e1
      hclosed
  · rw [hacc xNode 0]
    intro hzero
    have havg : segmentAvgStress (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
      ext i j
      simp only [segmentAvgStress_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    simp only [lam, mu, hstress 0, havg, Fin.sum_univ_three, hn0, hn1, hn2] at hzero
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul,
      stressMulNormal_apply, Fin.sum_univ_two, rho, dh, vCell, extLen, extNormal, e0, e1,
      planarBasis_apply] at h1
    norm_num at h1

end NeumannBoundary

/-! ### 3. Boundary Reset, Modified LBE, Periodic Synchronization, and Consistency Error -/

section BoundaryResetAndSync

/-- Definitional unfolding of `boundaryDistReset`. -/
theorem boundaryDistReset_def (a₀ a b c uNew : ℝ) (fOld : D2Q5Dir → ℝ) :
    boundaryDistReset a₀ a b c uNew fOld = eqDist a₀ a b c uNew (macroFlux c fOld) := rfl

/-- Boundary reset enforces exact macroscopic consistency whenever $a_0 + 4 a = 1$. -/
theorem macroMoment_boundaryDistReset {a₀ a : ℝ} (hsum : a₀ + 4 * a = 1)
    (b c uNew : ℝ) (fOld : D2Q5Dir → ℝ) :
    macroMoment (boundaryDistReset a₀ a b c uNew fOld) = uNew := by
  simp only [boundaryDistReset_def, macroDensity_waveEqDist, hsum, one_mul]

/-- Boundary reset preserves the previous-step flux $\mathbf{J}$ whenever $b = 1$ and $c \ne 0$. -/
theorem macroFlux_boundaryDistReset {c : ℝ} (hc : c ≠ 0) (a₀ a uNew : ℝ) (fOld : D2Q5Dir → ℝ) :
    macroFlux c (boundaryDistReset a₀ a 1 c uNew fOld) = macroFlux c fOld := by
  change macroVelocity (d2q5WaveStencil a₀ a c)
    (waveEqDist a₀ a 1 c uNew (macroFlux c fOld)) = macroFlux c fOld
  rw [macroVelocity_waveEqDist a₀ a 1 hc, one_smul]

/-- Definitional unfolding of `boundaryAvgDist`. -/
theorem boundaryAvgDist_def (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    boundaryAvgDist fNext fCurr α = (fNext α + fCurr α) / 2 := rfl

/-- The zeroth moment of `boundaryAvgDist` is the average of the two endpoint moments. -/
theorem macroMoment_boundaryAvgDist (fNext fCurr : D2Q5Dir → ℝ) :
    macroMoment (boundaryAvgDist fNext fCurr) = (macroMoment fNext + macroMoment fCurr) / 2 := by
  simp only [macroDensity_def, Fin.sum_univ_five, boundaryAvgDist_def]; ring

/-- The macroscopic flux of `boundaryAvgDist` is the average of the two endpoint fluxes. -/
theorem macroFlux_boundaryAvgDist (c : ℝ) (fNext fCurr : D2Q5Dir → ℝ) :
    macroFlux c (boundaryAvgDist fNext fCurr) =
      ((2 : ℝ)⁻¹) • (macroFlux c fNext + macroFlux c fCurr) := by
  ext i
  fin_cases i
  · change (macroVelocity (d2q5WaveStencil 0 0 c) (boundaryAvgDist fNext fCurr)).ofLp 0 =
      (((2 : ℝ)⁻¹) • (macroVelocity (d2q5WaveStencil 0 0 c) fNext +
        macroVelocity (d2q5WaveStencil 0 0 c) fCurr)).ofLp 0
    simp only [macroVelocity_d2q5WaveStencil_zero, boundaryAvgDist_def, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; ring
  · change (macroVelocity (d2q5WaveStencil 0 0 c) (boundaryAvgDist fNext fCurr)).ofLp 1 =
      (((2 : ℝ)⁻¹) • (macroVelocity (d2q5WaveStencil 0 0 c) fNext +
        macroVelocity (d2q5WaveStencil 0 0 c) fCurr)).ofLp 1
    simp only [macroVelocity_d2q5WaveStencil_one, boundaryAvgDist_def, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `modifiedBGKCollision`. -/
theorem modifiedBGKCollision_def (dt tau a₀ a b c : ℝ) (isBoundary : Bool)
    (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    modifiedBGKCollision dt tau a₀ a b c isBoundary fNext fCurr α =
      (if isBoundary then boundaryAvgDist fNext fCurr else fCurr) α -
        (dt / tau) * ((if isBoundary then boundaryAvgDist fNext fCurr else fCurr) α -
          eqDistOf a₀ a b c fCurr α) := rfl

/-- At interior points (`isBoundary = false`), `modifiedBGKCollision` reduces to `bgkCollision`. -/
@[simp]
theorem modifiedBGKCollision_interior (dt tau a₀ a b c : ℝ)
    (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    modifiedBGKCollision dt tau a₀ a b c false fNext fCurr α =
      bgkCollision dt tau a₀ a b c fCurr α := rfl

/-- At $\tau = \Delta t / 2$ ($\Delta t \ne 0$) and a boundary source node (`isBoundary = true`),
`modifiedBGKCollision` evaluates to $2 f^{\mathrm{eq},\alpha}(f_{\mathrm{curr}}) -
  \tilde{f}^\alpha$. -/
theorem modifiedBGKCollision_chopard_boundary {dt : ℝ} (hdt : dt ≠ 0) (a₀ a b c : ℝ)
    (fNext fCurr : D2Q5Dir → ℝ) (α : D2Q5Dir) :
    modifiedBGKCollision dt (dt / 2) a₀ a b c true fNext fCurr α =
      2 * eqDistOf a₀ a b c fCurr α - boundaryAvgDist fNext fCurr α := by
  simp only [modifiedBGKCollision_def, ↓reduceIte]
  have hratio : dt / (dt / 2) = 2 := by field_simp [hdt]
  rw [hratio]; ring

/-- Counterexample showing that replacing $\Delta t / \tau$ by $1 / \tau$ in the modified LBE
fails to recover `bgkCollision` at interior points on the Section 4 benchmark configuration
($c_d = \sqrt{3}$, $c_s = 1$, $\Delta h = 1/10$, $a_\phi = 1/40000$, $\tau = \Delta t / 2$). -/
theorem errata_modifiedLBE_missing_dt_counterexample :
    let P : PlaneStrainLBMParams := {
      cDil := Real.sqrt 3
      cShear := 1
      dh := 1 / 10
      aPhi := 1 / 40000
      cShear_pos := by norm_num
      cShear_lt_cDil := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dh_pos := by norm_num
      aPhi_pos := by norm_num
      aPhi_le_quarter := by norm_num
    }
    let a0Phi : ℝ := 1 - 4 * P.aPhi
    let dt : ℝ := (P.dh / P.cDil) * Real.sqrt (2 * P.aPhi)
    let c : ℝ := P.dh / dt
    ∃ (f : D2Q5Dir → ℝ),
      IsAdmissibleD2Q5Params a0Phi P.aPhi 1 ∧
        modifiedBGKCollision dt (dt / 2) a0Phi P.aPhi 1 c false f f 0 =
          bgkCollision dt (dt / 2) a0Phi P.aPhi 1 c f 0 ∧
        f 0 - (1 / (dt / 2)) * (f 0 - eqDistOf a0Phi P.aPhi 1 c f 0) ≠
          bgkCollision dt (dt / 2) a0Phi P.aPhi 1 c f 0 := by
  intro P a0Phi dt c
  let f : D2Q5Dir → ℝ := fun α ↦ if α = 0 then 1 else 0
  refine ⟨f, isWaveEqAdmissible_of_a_mem_Icc ⟨by norm_num [P], by norm_num [P]⟩, rfl, ?_⟩
  intro heq
  have hmom : macroMoment f = 1 := by simp only [macroDensity_def, Fin.sum_univ_five, f]; norm_num
  have ha0 : a0Phi = (9999 : ℝ) / 10000 := by norm_num [a0Phi, P]
  have heq0 : eqDistOf a0Phi P.aPhi 1 c f 0 = (9999 : ℝ) / 10000 := by
    simp only [waveEqDistOf_def, waveEqDist_zero, hmom, ha0, mul_one]
  have hf0 : f 0 = 1 := rfl
  simp only [waveBgkCollision_def, heq0, hf0] at heq
  have hdt_pos : 0 < dt := by
    have hcd : 0 < P.cDil := lt_trans P.cShear_pos P.cShear_lt_cDil
    have hdh : 0 < P.dh := P.dh_pos
    have ha : 0 < P.aPhi := P.aPhi_pos
    dsimp [dt]; positivity
  have htau_ne : dt / 2 ≠ 0 := by linarith
  have h1 : (1 / (dt / 2)) * (1 - (9999 : ℝ) / 10000) =
      (dt / (dt / 2)) * (1 - (9999 : ℝ) / 10000) := by linarith
  have h2 : 1 / (dt / 2) = dt / (dt / 2) := mul_right_cancel₀ (by norm_num) h1
  have hdt_eq_one : dt = 1 := by field_simp [htau_ne] at h2; linarith
  have hdt_lt : dt < 1 := by
    have h1 : P.dh / P.cDil < 1 := by
      have hgt : (1 : ℝ) < P.cDil := P.cShear_lt_cDil
      have hdh_lt : P.dh < 1 := by norm_num [P]
      rw [div_lt_one (by linarith)]; linarith
    have h2 : Real.sqrt (2 * P.aPhi) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num [P]) (by norm_num [P])
    have hnonneg : 0 ≤ P.dh / P.cDil := div_nonneg P.dh_pos.le (by linarith [P.cShear_lt_cDil])
    have hsqrt_pos : 0 < Real.sqrt (2 * P.aPhi) := Real.sqrt_pos.mpr (by norm_num [P])
    dsimp [dt]; nlinarith
  linarith

/-- Characterization of `IsConsistentDist` as equality of both zeroth moments. -/
theorem isConsistentDist_iff (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) :
    IsConsistentDist fPsi fPhi psiFD phiFD ↔
      macroMoment fPsi = psiFD ∧ macroMoment fPhi = phiFD := Iff.rfl

/-- Definitional unfolding of `consistencyError`. -/
theorem consistencyError_def (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) :
    consistencyError fPsi fPhi psiFD phiFD =
      ‖planarRealVecMk (macroMoment fPsi - psiFD) (macroMoment fPhi - phiFD)‖ := rfl

/-- Explicit square-root formula for `consistencyError`. -/
theorem consistencyError_eq_sqrt (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) :
    consistencyError fPsi fPhi psiFD phiFD =
      Real.sqrt ((macroMoment fPsi - psiFD) ^ 2 + (macroMoment fPhi - phiFD) ^ 2) := by
  rw [consistencyError_def, planarRealVecMk_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The consistency error is always nonnegative. -/
theorem consistencyError_nonneg (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) :
    0 ≤ consistencyError fPsi fPhi psiFD phiFD := norm_nonneg _

/-- Exact vanishing characterization: `consistencyError` is zero iff `IsConsistentDist` holds. -/
theorem consistencyError_eq_zero_iff (fPsi fPhi : D2Q5Dir → ℝ) (psiFD phiFD : ℝ) :
    consistencyError fPsi fPhi psiFD phiFD = 0 ↔
      IsConsistentDist fPsi fPhi psiFD phiFD := by
  rw [consistencyError_def, norm_eq_zero, isConsistentDist_iff]
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [planarRealVecMk_def, h0, h1]

/-- Periodic synchronization and boundary resetting drive `consistencyError` to zero whenever
$a_{0,\psi} + 4 a_\psi = 1$ and $a_{0,\phi} + 4 a_\phi = 1$. -/
theorem consistencyError_after_sync_eq_zero {a0Psi aPsi a0Phi aPhi : ℝ}
    (hpsi : a0Psi + 4 * aPsi = 1) (hphi : a0Phi + 4 * aPhi = 1)
    (b c psiFD phiFD : ℝ) (fPsiOld fPhiOld : D2Q5Dir → ℝ) :
    consistencyError (boundaryDistReset a0Psi aPsi b c psiFD fPsiOld)
      (boundaryDistReset a0Phi aPhi b c phiFD fPhiOld) psiFD phiFD = 0 := by
  rw [consistencyError_eq_zero_iff]
  exact ⟨macroMoment_boundaryDistReset hpsi b c psiFD fPsiOld,
    macroMoment_boundaryDistReset hphi b c phiFD fPhiOld⟩

/-- Second-row boundary-jump moment formula: when a second-row node streams from upwind
equilibrium distributions `eqDist a₀ a 1 c (uDonor α) (JDonor α)` with a single boundary donor in
direction $\alpha_0 \ne 0$ updated from `uDonor α₀` to `uBNew` via `boundaryDistReset`, the
post-streaming zeroth moment picks up `(a / 2) * (uDonor α₀ - uBNew)`. -/
theorem secondRow_modifiedBGKCollision_moment {dt a₀ a c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0)
    (hsum : a₀ + 4 * a = 1) {α₀ : D2Q5Dir} (hα₀ : α₀ ≠ 0)
    (uDonor : D2Q5Dir → ℝ) (JDonor : D2Q5Dir → EuclideanSpace ℝ (Fin 2))
    (uBNew : ℝ) (fStream : D2Q5Dir → ℝ)
    (hfStream : ∀ α : D2Q5Dir,
      fStream α =
        modifiedBGKCollision dt (dt / 2) a₀ a 1 c (decide (α = α₀))
          (boundaryDistReset a₀ a 1 c uBNew (eqDist a₀ a 1 c (uDonor α) (JDonor α)))
          (eqDist a₀ a 1 c (uDonor α) (JDonor α)) α) :
    macroMoment fStream =
      (∑ α : D2Q5Dir, eqDist a₀ a 1 c (uDonor α) (JDonor α) α) +
        (a / 2) * (uDonor α₀ - uBNew) := by
  have heqSelf : ∀ α : D2Q5Dir,
      waveEqDistOf a₀ a 1 c (eqDist a₀ a 1 c (uDonor α) (JDonor α)) =
        eqDist a₀ a 1 c (uDonor α) (JDonor α) := by
    intro α
    simp only [waveEqDistOf_def, macroDensity_waveEqDist, hsum, one_mul]
    have hflx : macroVelocity (d2q5WaveStencil a₀ a c)
        (waveEqDist a₀ a 1 c (uDonor α) (JDonor α)) = JDonor α := by
      rw [macroVelocity_waveEqDist a₀ a 1 hc, one_smul]
    rw [hflx]
  have hother : ∀ α : D2Q5Dir, α ≠ α₀ →
      fStream α = eqDist a₀ a 1 c (uDonor α) (JDonor α) α := by
    intro α hne
    rw [hfStream α, decide_eq_false hne, modifiedBGKCollision_interior]
    have hbgk : bgkCollision dt (dt / 2) a₀ a 1 c
        (eqDist a₀ a 1 c (uDonor α) (JDonor α)) α =
        2 * waveEqDistOf a₀ a 1 c (eqDist a₀ a 1 c (uDonor α) (JDonor α)) α -
          eqDist a₀ a 1 c (uDonor α) (JDonor α) α :=
      waveBgkCollision_chopard hdt a₀ a 1 c (eqDist a₀ a 1 c (uDonor α) (JDonor α)) α
    rw [hbgk, heqSelf α]; ring
  have hbdry : fStream α₀ =
      eqDist a₀ a 1 c (uDonor α₀) (JDonor α₀) α₀ + (a / 2) * (uDonor α₀ - uBNew) := by
    rw [hfStream α₀, decide_eq_true rfl, modifiedBGKCollision_chopard_boundary hdt]
    change 2 * waveEqDistOf a₀ a 1 c (eqDist a₀ a 1 c (uDonor α₀) (JDonor α₀)) α₀ -
      boundaryAvgDist (boundaryDistReset a₀ a 1 c uBNew (eqDist a₀ a 1 c (uDonor α₀) (JDonor α₀)))
        (eqDist a₀ a 1 c (uDonor α₀) (JDonor α₀)) α₀ = _
    rw [heqSelf α₀, boundaryAvgDist_def, boundaryDistReset_def]
    have hflux : macroFlux c (eqDist a₀ a 1 c (uDonor α₀) (JDonor α₀)) = JDonor α₀ := by
      change macroVelocity (d2q5WaveStencil a₀ a c)
        (waveEqDist a₀ a 1 c (uDonor α₀) (JDonor α₀)) = JDonor α₀
      rw [macroVelocity_waveEqDist a₀ a 1 hc, one_smul]
    simp only [hflux, waveEqDist_of_ne_zero hα₀]; ring
  simp only [macroDensity_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ α₀), hbdry,
    Finset.sum_congr rfl fun α hα ↦ hother α (Finset.ne_of_mem_erase hα)]
  ring

/-- Definitional unfolding of `displacedPosition`. -/
theorem displacedPosition_def (s : ℝ) (x u : EuclideanSpace ℝ (Fin 2)) :
    displacedPosition s x u = s • u + x := rfl

/-- At zero displacement, `displacedPosition` equals the undeformed lattice position. -/
@[simp, grind =]
theorem displacedPosition_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    displacedPosition s x 0 = x := by simp [displacedPosition_def]

end BoundaryResetAndSync

end Papers.arxiv_2301_00228
