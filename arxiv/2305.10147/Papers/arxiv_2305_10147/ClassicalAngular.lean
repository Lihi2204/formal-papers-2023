module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalSymplectic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical-to-Cartesian Canonical Transformation and Classical Angular Symmetries

This module formalizes the spherical-to-Cartesian canonical transformation `sphToCart` on
`Papers.arxiv_2305_10147.PhaseSpace`, its symplectomorphism property (`pb_comp_sphToCart`), its
bridge to `TauCeti.centralForceHamiltonian` and `TauCeti.angularMomentum`, and the classical
angular symmetry and ladder functions of Section 5.1 of arXiv:2305.10147v1.

## Main declarations

* `Papers.arxiv_2305_10147.sphToCartPos`, `Papers.arxiv_2305_10147.sphToCartMom`,
  `Papers.arxiv_2305_10147.sphToCart`: spherical-to-Cartesian coordinate map on phase space.
* `Papers.arxiv_2305_10147.cartLx`, `Papers.arxiv_2305_10147.cartLy`,
  `Papers.arxiv_2305_10147.cartLz`,
  `Papers.arxiv_2305_10147.centralForceHamiltonian_sphToCart`,
  `Papers.arxiv_2305_10147.cartLz_sphToCart`, `Papers.arxiv_2305_10147.cartLSq_sphToCart`:
  identification of Cartesian Hamiltonian and angular momentum under `sphToCart`.
* `Papers.arxiv_2305_10147.pb_sphToCart_pos_pos`,
  `Papers.arxiv_2305_10147.pb_sphToCart_mom_mom`,
  `Papers.arxiv_2305_10147.pb_sphToCart_pos_mom`, `Papers.arxiv_2305_10147.pb_comp_sphToCart`:
  canonical Poisson bracket relations and symplectomorphism invariance for `sphToCart`.
* `Papers.arxiv_2305_10147.clPhiLadder`, `Papers.arxiv_2305_10147.clThetaShift`,
  `Papers.arxiv_2305_10147.clAngSymParam`, `Papers.arxiv_2305_10147.clAngSym`,
  `Papers.arxiv_2305_10147.clThetaLadderParam`, `Papers.arxiv_2305_10147.clThetaLadder`:
  classical angular ladder, shift, and symmetry functions with their factorization, conjugation,
  and Poisson-bracket laws.
* `Papers.arxiv_2305_10147.classicalAngular_witness`: non-vacuity witness on `PhaseSpace`.

## Source correspondence

Formalizes the spherical-to-Cartesian coordinate bridge of Section 5 and the
angular symmetry and ladder constructions of Section 5.1 from arXiv:2305.10147v1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_10147

open scoped InnerProductSpace Real Topology

/-! ### Spherical-to-Cartesian Canonical Transformation -/

/-- Cartesian position vector `(r sin θ cos φ, r sin θ sin φ, r cos θ)` from `(r, θ, φ)`. -/
noncomputable def sphToCartPos (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  phaseVec (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ)

/-- Cartesian momentum vector from spherical coordinates `(r, θ, φ)` and momenta `(p_r, p_θ, p_φ)`.
-/
noncomputable def sphToCartMom (r θ φ pr pθ pφ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  phaseVec (pr * Real.sin θ * Real.cos φ + (pθ / r) * Real.cos θ * Real.cos φ -
      (pφ / (r * Real.sin θ)) * Real.sin φ)
    (pr * Real.sin θ * Real.sin φ + (pθ / r) * Real.cos θ * Real.sin φ +
      (pφ / (r * Real.sin θ)) * Real.cos φ) (pr * Real.cos θ - (pθ / r) * Real.sin θ)

/-- The spherical-to-Cartesian phase-space transformation `(r, θ, φ, p_r, p_θ, p_φ) ↦ (q, p)`. -/
noncomputable def sphToCart (x : PhaseSpace) : PhaseSpace :=
  (sphToCartPos (coordR x) (coordTheta x) (coordPhi x),
    sphToCartMom (coordR x) (coordTheta x) (coordPhi x) (coordPr x) (coordPtheta x) (coordPphi x))

theorem sphToCartPos_def (r θ φ : ℝ) : sphToCartPos r θ φ =
    phaseVec (r * Real.sin θ * Real.cos φ) (r * Real.sin θ * Real.sin φ) (r * Real.cos θ) := (rfl)

theorem sphToCartMom_def (r θ φ pr pθ pφ : ℝ) : sphToCartMom r θ φ pr pθ pφ =
    phaseVec (pr * Real.sin θ * Real.cos φ + (pθ / r) * Real.cos θ * Real.cos φ -
        (pφ / (r * Real.sin θ)) * Real.sin φ)
      (pr * Real.sin θ * Real.sin φ + (pθ / r) * Real.cos θ * Real.sin φ +
        (pφ / (r * Real.sin θ)) * Real.cos φ) (pr * Real.cos θ - (pθ / r) * Real.sin θ) := (rfl)

theorem sphToCart_def (x : PhaseSpace) : sphToCart x =
    (sphToCartPos (coordR x) (coordTheta x) (coordPhi x), sphToCartMom (coordR x) (coordTheta x)
      (coordPhi x) (coordPr x) (coordPtheta x) (coordPphi x)) := (rfl)

/-- Cartesian `x`-component of angular momentum via `TauCeti.angularMomentum` on the standard
orthonormal basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cartLx (x : PhaseSpace) : ℝ :=
  TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) x
/-- Cartesian `y`-component of angular momentum via `TauCeti.angularMomentum` on the standard
orthonormal basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cartLy (x : PhaseSpace) : ℝ :=
  TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0) x
/-- Cartesian `z`-component of angular momentum via `TauCeti.angularMomentum` on the standard
orthonormal basis of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cartLz (x : PhaseSpace) : ℝ :=
  TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1) x

theorem cartLx_def (x : PhaseSpace) : cartLx x = TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) x := (rfl)
theorem cartLy_def (x : PhaseSpace) : cartLy x = TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0) x := (rfl)
theorem cartLz_def (x : PhaseSpace) : cartLz x = TauCeti.angularMomentum
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1) x := (rfl)

private theorem inner_basisFun_eq (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ⟪v, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = v i := by
  rw [real_inner_comm, ← EuclideanSpace.basisFun_repr (Fin 3) ℝ v i,
    OrthonormalBasis.repr_apply_apply]

/-- Coordinate expression for `cartLx`. -/
theorem cartLx_eq (x : PhaseSpace) : cartLx x = x.1 1 * x.2 2 - x.1 2 * x.2 1 := by
  rcases x with ⟨q, p⟩; rw [cartLx_def, TauCeti.angularMomentum_apply]
  simp only [inner_basisFun_eq]

/-- Coordinate expression for `cartLy`. -/
theorem cartLy_eq (x : PhaseSpace) : cartLy x = x.1 2 * x.2 0 - x.1 0 * x.2 2 := by
  rcases x with ⟨q, p⟩; rw [cartLy_def, TauCeti.angularMomentum_apply]
  simp only [inner_basisFun_eq]

/-- Coordinate expression for `cartLz`. -/
theorem cartLz_eq (x : PhaseSpace) : cartLz x = x.1 0 * x.2 1 - x.1 1 * x.2 0 := by
  rcases x with ⟨q, p⟩; rw [cartLz_def, TauCeti.angularMomentum_apply]
  simp only [inner_basisFun_eq]

/-- Squared Euclidean norm of the Cartesian position under `sphToCart` equals `r²`. -/
theorem norm_sq_sphToCartPos (x : PhaseSpace) : ‖(sphToCart x).1‖ ^ 2 = coordR x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sphToCart_def, sphToCartPos_def, inner_phaseVec]
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  linear_combination (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2) * h1 + coordR x ^ 2 * h2

/-- Squared Euclidean norm of the Cartesian momentum under `sphToCart` equals `p_r² + L² / r²`. -/
theorem norm_sq_sphToCartMom {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    ‖(sphToCart x).2‖ ^ 2 = coordPr x ^ 2 + clLSq x / coordR x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sphToCart_def, sphToCartMom_def, inner_phaseVec, clLSq_def]
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  field_simp
  linear_combination
    (Real.sin (coordTheta x) ^ 2 *
      (coordPr x * Real.sin (coordTheta x) * coordR x +
        coordPtheta x * Real.cos (coordTheta x)) ^ 2 +
      coordPphi x ^ 2) * h1 +
    (Real.sin (coordTheta x) ^ 2 *
      (coordPr x ^ 2 * coordR x ^ 2 + coordPtheta x ^ 2)) * h2

/-- Under `sphToCart`, `TauCeti.centralForceHamiltonian (1 / 2) V` equals `clCentralH V` for
`r > 0` and `sin θ ≠ 0`. -/
theorem centralForceHamiltonian_sphToCart {V : ℝ → ℝ} {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) :
    TauCeti.centralForceHamiltonian (1 / 2) V (sphToCart x) = clCentralH V x := by
  have hnorm : ‖(sphToCart x).1‖ = coordR x := by
    have hsq := norm_sq_sphToCartPos x
    nlinarith [norm_nonneg (sphToCart x).1, sq_nonneg (‖(sphToCart x).1‖ - coordR x),
      sq_nonneg (‖(sphToCart x).1‖ + coordR x)]
  have hmom := norm_sq_sphToCartMom hr.ne' hsin
  rw [sphToCart_def] at hnorm hmom ⊢
  rw [TauCeti.centralForceHamiltonian_apply, hmom, hnorm, clCentralH_def]; ring

/-- Under `sphToCart`, the Cartesian angular momentum `cartLz` equals `clLz = p_φ`. -/
theorem cartLz_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    cartLz (sphToCart x) = clLz x := by
  rw [cartLz_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def, clLz_def]
  simp only [phaseVec_apply_zero, phaseVec_apply_one]
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  field_simp
  linear_combination coordPphi x * h1

/-- Under `sphToCart`, the squared Cartesian angular momentum `L_x² + L_y² + L_z²` equals
`clLSq = p_θ² + p_φ² / sin² θ`. -/
theorem cartLSq_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    cartLx (sphToCart x) ^ 2 + cartLy (sphToCart x) ^ 2 + cartLz (sphToCart x) ^ 2 = clLSq x := by
  rw [cartLx_eq, cartLy_eq, cartLz_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def,
    clLSq_def]
  simp only [phaseVec_apply_zero, phaseVec_apply_one, phaseVec_apply_two]
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  field_simp
  linear_combination
    (Real.sin (coordTheta x) ^ 2 * coordPtheta x ^ 2 *
      (Real.sin (coordTheta x) ^ 2 + Real.cos (coordTheta x) ^ 2) ^ 2 +
      coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 +
      coordPphi x ^ 2 * Real.sin (coordTheta x) ^ 2 *
        (Real.sin (coordPhi x) ^ 2 + Real.cos (coordPhi x) ^ 2 + 1)) * h1 +
    (Real.sin (coordTheta x) ^ 2 * coordPtheta x ^ 2 *
      (Real.sin (coordTheta x) ^ 2 + Real.cos (coordTheta x) ^ 2 + 1) +
      coordPphi x ^ 2) * h2

/-! ### Symplectomorphism Property of `sphToCart` -/

private theorem hasFDerivAt_sinTheta (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.sin (coordTheta y))
      (gradCLM 0 (Real.cos (coordTheta x)) 0 0 0 0) x := by
  simpa [mul_zero, mul_one] using
    hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sin (coordTheta x)) (hasFDerivAt_coordTheta x)

private theorem hasFDerivAt_cosTheta (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
      (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x := by
  simpa [mul_zero, mul_one] using
    hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x)) (hasFDerivAt_coordTheta x)

private theorem hasFDerivAt_sinPhi (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.sin (coordPhi y))
      (gradCLM 0 0 (Real.cos (coordPhi x)) 0 0 0) x := by
  simpa [mul_zero, mul_one] using
    hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sin (coordPhi x)) (hasFDerivAt_coordPhi x)

private theorem hasFDerivAt_cosPhi (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ Real.cos (coordPhi y))
      (gradCLM 0 0 (-Real.sin (coordPhi x)) 0 0 0) x := by
  simpa [mul_zero, mul_one] using
    hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordPhi x)) (hasFDerivAt_coordPhi x)

private theorem hasFDerivAt_sphToCart_Q0 (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (sphToCart y).1 0)
      (gradCLM (Real.sin (coordTheta x) * Real.cos (coordPhi x))
        (coordR x * Real.cos (coordTheta x) * Real.cos (coordPhi x))
        (-coordR x * Real.sin (coordTheta x) * Real.sin (coordPhi x)) 0 0 0) x := by
  have hfun : (fun y ↦ (sphToCart y).1 0) =
      fun y ↦ (coordR y * Real.sin (coordTheta y)) * Real.cos (coordPhi y) := by
    ext y; simp [sphToCart_def, sphToCartPos_def]
  rw [hfun]
  have h1 := hasFDerivAt_gradCLM_mul (hasFDerivAt_coordR x) (hasFDerivAt_sinTheta x)
  refine (hasFDerivAt_gradCLM_mul h1 (hasFDerivAt_cosPhi x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_sphToCart_Q1 (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (sphToCart y).1 1)
      (gradCLM (Real.sin (coordTheta x) * Real.sin (coordPhi x))
        (coordR x * Real.cos (coordTheta x) * Real.sin (coordPhi x))
        (coordR x * Real.sin (coordTheta x) * Real.cos (coordPhi x)) 0 0 0) x := by
  have hfun : (fun y ↦ (sphToCart y).1 1) =
      fun y ↦ (coordR y * Real.sin (coordTheta y)) * Real.sin (coordPhi y) := by
    ext y; simp [sphToCart_def, sphToCartPos_def]
  rw [hfun]
  have h1 := hasFDerivAt_gradCLM_mul (hasFDerivAt_coordR x) (hasFDerivAt_sinTheta x)
  refine (hasFDerivAt_gradCLM_mul h1 (hasFDerivAt_sinPhi x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_sphToCart_Q2 (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (sphToCart y).1 2)
      (gradCLM (Real.cos (coordTheta x)) (-coordR x * Real.sin (coordTheta x)) 0 0 0 0) x := by
  have hfun : (fun y ↦ (sphToCart y).1 2) = fun y ↦ coordR y * Real.cos (coordTheta y) := by
    ext y; simp [sphToCart_def, sphToCartPos_def]
  rw [hfun]
  refine (hasFDerivAt_gradCLM_mul (hasFDerivAt_coordR x) (hasFDerivAt_cosTheta x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_sphToCart_P0 {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (fun y ↦ (sphToCart y).2 0)
      (gradCLM
        (-coordPtheta x * Real.cos (coordTheta x) * Real.cos (coordPhi x) / coordR x ^ 2 +
          coordPphi x * Real.sin (coordPhi x) / (coordR x ^ 2 * Real.sin (coordTheta x)))
        (coordPr x * Real.cos (coordTheta x) * Real.cos (coordPhi x) -
          coordPtheta x * Real.sin (coordTheta x) * Real.cos (coordPhi x) / coordR x +
          coordPphi x * Real.cos (coordTheta x) * Real.sin (coordPhi x) /
            (coordR x * Real.sin (coordTheta x) ^ 2))
        (-coordPr x * Real.sin (coordTheta x) * Real.sin (coordPhi x) -
          coordPtheta x * Real.cos (coordTheta x) * Real.sin (coordPhi x) / coordR x -
          coordPphi x * Real.cos (coordPhi x) / (coordR x * Real.sin (coordTheta x)))
        (Real.sin (coordTheta x) * Real.cos (coordPhi x))
        (Real.cos (coordTheta x) * Real.cos (coordPhi x) / coordR x)
        (-Real.sin (coordPhi x) / (coordR x * Real.sin (coordTheta x)))) x := by
  have hfun : (fun y ↦ (sphToCart y).2 0) = fun y ↦
      (coordPr y * Real.sin (coordTheta y)) * Real.cos (coordPhi y) +
      ((coordPtheta y / coordR y) * Real.cos (coordTheta y)) * Real.cos (coordPhi y) -
      ((coordPphi y / (coordR y * Real.sin (coordTheta y))) * Real.sin (coordPhi y)) := by
    ext y; simp [sphToCart_def, sphToCartMom_def]
  rw [hfun]
  have ht1 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_coordPr x) (hasFDerivAt_sinTheta x))
    (hasFDerivAt_cosPhi x)
  have ht2 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_div (hasFDerivAt_coordPtheta x)
      (hasFDerivAt_coordR x) hr) (hasFDerivAt_cosTheta x))
    (hasFDerivAt_cosPhi x)
  have hrsin := hasFDerivAt_gradCLM_mul (hasFDerivAt_coordR x) (hasFDerivAt_sinTheta x)
  have ht3 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_div (hasFDerivAt_coordPphi x) hrsin (mul_ne_zero hr hsin))
    (hasFDerivAt_sinPhi x)
  refine ((ht1.add ht2).sub ht3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, gradCLM_apply]; field_simp; ring

private theorem hasFDerivAt_sphToCart_P1 {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (fun y ↦ (sphToCart y).2 1)
      (gradCLM
        (-coordPtheta x * Real.cos (coordTheta x) * Real.sin (coordPhi x) / coordR x ^ 2 -
          coordPphi x * Real.cos (coordPhi x) / (coordR x ^ 2 * Real.sin (coordTheta x)))
        (coordPr x * Real.cos (coordTheta x) * Real.sin (coordPhi x) -
          coordPtheta x * Real.sin (coordTheta x) * Real.sin (coordPhi x) / coordR x -
          coordPphi x * Real.cos (coordTheta x) * Real.cos (coordPhi x) /
            (coordR x * Real.sin (coordTheta x) ^ 2))
        (coordPr x * Real.sin (coordTheta x) * Real.cos (coordPhi x) +
          coordPtheta x * Real.cos (coordTheta x) * Real.cos (coordPhi x) / coordR x -
          coordPphi x * Real.sin (coordPhi x) / (coordR x * Real.sin (coordTheta x)))
        (Real.sin (coordTheta x) * Real.sin (coordPhi x))
        (Real.cos (coordTheta x) * Real.sin (coordPhi x) / coordR x)
        (Real.cos (coordPhi x) / (coordR x * Real.sin (coordTheta x)))) x := by
  have hfun : (fun y ↦ (sphToCart y).2 1) = fun y ↦
      (coordPr y * Real.sin (coordTheta y)) * Real.sin (coordPhi y) +
      ((coordPtheta y / coordR y) * Real.cos (coordTheta y)) * Real.sin (coordPhi y) +
      ((coordPphi y / (coordR y * Real.sin (coordTheta y))) * Real.cos (coordPhi y)) := by
    ext y; simp [sphToCart_def, sphToCartMom_def]
  rw [hfun]
  have ht1 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_coordPr x) (hasFDerivAt_sinTheta x))
    (hasFDerivAt_sinPhi x)
  have ht2 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_div (hasFDerivAt_coordPtheta x)
      (hasFDerivAt_coordR x) hr) (hasFDerivAt_cosTheta x))
    (hasFDerivAt_sinPhi x)
  have hrsin := hasFDerivAt_gradCLM_mul (hasFDerivAt_coordR x) (hasFDerivAt_sinTheta x)
  have ht3 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_div (hasFDerivAt_coordPphi x) hrsin (mul_ne_zero hr hsin))
    (hasFDerivAt_cosPhi x)
  refine ((ht1.add ht2).add ht3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, gradCLM_apply]; field_simp; ring

private theorem hasFDerivAt_sphToCart_P2 {x : PhaseSpace} (hr : coordR x ≠ 0) :
    HasFDerivAt (fun y ↦ (sphToCart y).2 2)
      (gradCLM (coordPtheta x * Real.sin (coordTheta x) / coordR x ^ 2)
        (-coordPr x * Real.sin (coordTheta x) - coordPtheta x * Real.cos (coordTheta x) / coordR x)
        0 (Real.cos (coordTheta x)) (-Real.sin (coordTheta x) / coordR x) 0) x := by
  have hfun : (fun y ↦ (sphToCart y).2 2) = fun y ↦
      coordPr y * Real.cos (coordTheta y) -
        (coordPtheta y / coordR y) * Real.sin (coordTheta y) := by
    ext y; simp [sphToCart_def, sphToCartMom_def]
  rw [hfun]
  have ht1 := hasFDerivAt_gradCLM_mul (hasFDerivAt_coordPr x) (hasFDerivAt_cosTheta x)
  have ht2 := hasFDerivAt_gradCLM_mul
    (hasFDerivAt_gradCLM_div (hasFDerivAt_coordPtheta x) (hasFDerivAt_coordR x) hr)
    (hasFDerivAt_sinTheta x)
  refine (ht1.sub ht2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, gradCLM_apply]; field_simp; ring

/-- `sphToCart` is Fréchet-differentiable at every point away from `r = 0` and `sin θ = 0`. -/
theorem differentiableAt_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    DifferentiableAt ℝ sphToCart x := by
  have hdecomp : sphToCart = fun y ↦
      (sphToCart y).1 0 • (phaseVec 1 0 0, (0 : EuclideanSpace ℝ (Fin 3))) +
      (sphToCart y).1 1 • (phaseVec 0 1 0, (0 : EuclideanSpace ℝ (Fin 3))) +
      (sphToCart y).1 2 • (phaseVec 0 0 1, (0 : EuclideanSpace ℝ (Fin 3))) +
      (sphToCart y).2 0 • ((0 : EuclideanSpace ℝ (Fin 3)), phaseVec 1 0 0) +
      (sphToCart y).2 1 • ((0 : EuclideanSpace ℝ (Fin 3)), phaseVec 0 1 0) +
      (sphToCart y).2 2 • ((0 : EuclideanSpace ℝ (Fin 3)), phaseVec 0 0 1) := by
    ext y i
    · fin_cases i <;> simp [phaseVec_def]
    · fin_cases i <;> simp [phaseVec_def]
  rw [hdecomp]
  exact ((((((hasFDerivAt_sphToCart_Q0 x).differentiableAt.smul_const _).add
    ((hasFDerivAt_sphToCart_Q1 x).differentiableAt.smul_const _)).add
    ((hasFDerivAt_sphToCart_Q2 x).differentiableAt.smul_const _)).add
    ((hasFDerivAt_sphToCart_P0 hr hsin).differentiableAt.smul_const _)).add
    ((hasFDerivAt_sphToCart_P1 hr hsin).differentiableAt.smul_const _)).add
    ((hasFDerivAt_sphToCart_P2 hr).differentiableAt.smul_const _)

/-- Cartesian position components under `sphToCart` Poisson-commute: `{Q_i, Q_j} = 0`. -/
theorem pb_sphToCart_pos_pos (i j : Fin 3) (x : PhaseSpace) :
    pb (fun y ↦ (sphToCart y).1 i) (fun y ↦ (sphToCart y).1 j) x = 0 := by
  fin_cases i <;> fin_cases j
  · exact pb_self _ x
  · change pb (fun y ↦ (sphToCart y).1 0) (fun y ↦ (sphToCart y).1 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q0 x) (hasFDerivAt_sphToCart_Q1 x)]; ring
  · change pb (fun y ↦ (sphToCart y).1 0) (fun y ↦ (sphToCart y).1 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q0 x) (hasFDerivAt_sphToCart_Q2 x)]; ring
  · change pb (fun y ↦ (sphToCart y).1 1) (fun y ↦ (sphToCart y).1 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q1 x) (hasFDerivAt_sphToCart_Q0 x)]; ring
  · exact pb_self _ x
  · change pb (fun y ↦ (sphToCart y).1 1) (fun y ↦ (sphToCart y).1 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q1 x) (hasFDerivAt_sphToCart_Q2 x)]; ring
  · change pb (fun y ↦ (sphToCart y).1 2) (fun y ↦ (sphToCart y).1 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q2 x) (hasFDerivAt_sphToCart_Q0 x)]; ring
  · change pb (fun y ↦ (sphToCart y).1 2) (fun y ↦ (sphToCart y).1 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q2 x) (hasFDerivAt_sphToCart_Q1 x)]; ring
  · exact pb_self _ x

/-- Cartesian momentum components under `sphToCart` Poisson-commute: `{P_i, P_j} = 0`. -/
theorem pb_sphToCart_mom_mom (i j : Fin 3) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb (fun y ↦ (sphToCart y).2 i) (fun y ↦ (sphToCart y).2 j) x = 0 := by
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  fin_cases i <;> fin_cases j
  · exact pb_self _ x
  · change pb (fun y ↦ (sphToCart y).2 0) (fun y ↦ (sphToCart y).2 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P0 hr hsin)
      (hasFDerivAt_sphToCart_P1 hr hsin)]
    field_simp
    linear_combination coordPphi x * (Real.sin (coordPhi x) ^ 2 + Real.cos (coordPhi x) ^ 2) * h2
  · change pb (fun y ↦ (sphToCart y).2 0) (fun y ↦ (sphToCart y).2 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P0 hr hsin) (hasFDerivAt_sphToCart_P2 hr)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).2 1) (fun y ↦ (sphToCart y).2 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P1 hr hsin)
      (hasFDerivAt_sphToCart_P0 hr hsin)]
    field_simp
    linear_combination
      -(coordPphi x * (Real.sin (coordPhi x) ^ 2 + Real.cos (coordPhi x) ^ 2) * h2)
  · exact pb_self _ x
  · change pb (fun y ↦ (sphToCart y).2 1) (fun y ↦ (sphToCart y).2 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P1 hr hsin) (hasFDerivAt_sphToCart_P2 hr)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).2 2) (fun y ↦ (sphToCart y).2 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P2 hr) (hasFDerivAt_sphToCart_P0 hr hsin)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).2 2) (fun y ↦ (sphToCart y).2 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_P2 hr) (hasFDerivAt_sphToCart_P1 hr hsin)]
    field_simp; ring
  · exact pb_self _ x

/-- Canonical position-momentum Poisson brackets under `sphToCart`: `{Q_i, P_j} = δ_{ij}`. -/
theorem pb_sphToCart_pos_mom (i j : Fin 3) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb (fun y ↦ (sphToCart y).1 i) (fun y ↦ (sphToCart y).2 j) x = if i = j then 1 else 0 := by
  have h1 := Real.sin_sq_add_cos_sq (coordPhi x)
  have h2 := Real.sin_sq_add_cos_sq (coordTheta x)
  fin_cases i <;> fin_cases j
  · change pb (fun y ↦ (sphToCart y).1 0) (fun y ↦ (sphToCart y).2 0) x = 1
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q0 x) (hasFDerivAt_sphToCart_P0 hr hsin)]
    field_simp
    linear_combination
      Real.sin (coordTheta x) ^ 2 * coordR x ^ 2 * (Real.cos (coordPhi x) ^ 2 * h2 + h1)
  · change pb (fun y ↦ (sphToCart y).1 0) (fun y ↦ (sphToCart y).2 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q0 x) (hasFDerivAt_sphToCart_P1 hr hsin)]
    field_simp
    linear_combination
      Real.cos (coordPhi x) * Real.sin (coordPhi x) *
        (Real.sin (coordTheta x) ^ 2 * coordR x ^ 2) * h2
  · change pb (fun y ↦ (sphToCart y).1 0) (fun y ↦ (sphToCart y).2 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q0 x) (hasFDerivAt_sphToCart_P2 hr)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).1 1) (fun y ↦ (sphToCart y).2 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q1 x) (hasFDerivAt_sphToCart_P0 hr hsin)]
    field_simp
    linear_combination
      Real.sin (coordPhi x) * Real.cos (coordPhi x) *
        (Real.sin (coordTheta x) ^ 2 * coordR x ^ 2) * h2
  · change pb (fun y ↦ (sphToCart y).1 1) (fun y ↦ (sphToCart y).2 1) x = 1
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q1 x) (hasFDerivAt_sphToCart_P1 hr hsin)]
    field_simp
    linear_combination
      Real.sin (coordTheta x) ^ 2 * coordR x ^ 2 * (Real.sin (coordPhi x) ^ 2 * h2 + h1)
  · change pb (fun y ↦ (sphToCart y).1 1) (fun y ↦ (sphToCart y).2 2) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q1 x) (hasFDerivAt_sphToCart_P2 hr)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).1 2) (fun y ↦ (sphToCart y).2 0) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q2 x) (hasFDerivAt_sphToCart_P0 hr hsin)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).1 2) (fun y ↦ (sphToCart y).2 1) x = 0
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q2 x) (hasFDerivAt_sphToCart_P1 hr hsin)]
    field_simp; ring
  · change pb (fun y ↦ (sphToCart y).1 2) (fun y ↦ (sphToCart y).2 2) x = 1
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sphToCart_Q2 x) (hasFDerivAt_sphToCart_P2 hr)]
    field_simp; linear_combination coordR x ^ 2 * h2

/-- `sphToCart` is a symplectomorphism away from `r = 0` and `sin θ = 0`:
`{F ∘ sphToCart, G ∘ sphToCart}(x) = {F, G}(sphToCart x)`. -/
theorem pb_comp_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    {F G : PhaseSpace → ℝ}
    (hF : DifferentiableAt ℝ F (sphToCart x)) (hG : DifferentiableAt ℝ G (sphToCart x)) :
    pb (F ∘ sphToCart) (G ∘ sphToCart) x = pb F G (sphToCart x) :=
  pb_comp_of_symplectic (differentiableAt_sphToCart hr hsin)
    (fun i j ↦ pb_sphToCart_pos_pos i j x)
    (fun i j ↦ pb_sphToCart_mom_mom i j hr hsin)
    (fun i j ↦ pb_sphToCart_pos_mom i j hr hsin) hF hG

/-! ### Classical Angular Symmetries and Ladder Functions (Section 5.1) -/

/-- The azimuthal ladder function `λ_φ^s = exp(i s φ)` (with `s = ±1`). -/
noncomputable def clPhiLadder (s : ℝ) (x : PhaseSpace) : ℂ :=
  Complex.exp (Complex.I * ((s * coordPhi x : ℝ) : ℂ))

/-- The polar shift function `σ_{θ, m}^s = i s p_θ - m cos θ / sin θ` (with `s = ±1`). -/
noncomputable def clThetaShift (s m : ℝ) (x : PhaseSpace) : ℂ :=
  Complex.I * ((s * coordPtheta x : ℝ) : ℂ) -
    ((m * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) : ℝ) : ℂ)

/-- The parameterized angular symmetry function `L_{θ, m, φ}^s = σ_{θ, m}^s λ_φ^s`. -/
noncomputable def clAngSymParam (s m : ℝ) (x : PhaseSpace) : ℂ :=
  clThetaShift s m x * clPhiLadder s x

/-- The classical angular symmetry function `L_{θ, φ}^s = σ_{θ, p_φ}^s λ_φ^s` on phase space. -/
noncomputable def clAngSym (s : ℝ) (x : PhaseSpace) : ℂ :=
  clThetaShift s (coordPphi x) x * clPhiLadder s x

/-- The parameterized total angular momentum ladder function
`λ_{ℓ, θ}^s = i s sin θ p_θ + ℓ cos θ`. -/
noncomputable def clThetaLadderParam (s l : ℝ) (x : PhaseSpace) : ℂ :=
  Complex.I * ((s * Real.sin (coordTheta x) * coordPtheta x : ℝ) : ℂ) +
    ((l * Real.cos (coordTheta x) : ℝ) : ℂ)

/-- The total angular momentum ladder function `λ_{√L², θ}^s = i s sin θ p_θ + √L² cos θ`. -/
noncomputable def clThetaLadder (s : ℝ) (x : PhaseSpace) : ℂ :=
  clThetaLadderParam s (Real.sqrt (clLSq x)) x

theorem clPhiLadder_def (s : ℝ) (x : PhaseSpace) :
    clPhiLadder s x = Complex.exp (Complex.I * ((s * coordPhi x : ℝ) : ℂ)) := (rfl)
theorem clThetaShift_def (s m : ℝ) (x : PhaseSpace) :
    clThetaShift s m x =
      Complex.I * ((s * coordPtheta x : ℝ) : ℂ) -
        ((m * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) : ℝ) : ℂ) := (rfl)
theorem clAngSymParam_def (s m : ℝ) (x : PhaseSpace) :
    clAngSymParam s m x = clThetaShift s m x * clPhiLadder s x := (rfl)
theorem clAngSym_def (s : ℝ) (x : PhaseSpace) :
    clAngSym s x = clThetaShift s (coordPphi x) x * clPhiLadder s x := (rfl)
theorem clThetaLadderParam_def (s l : ℝ) (x : PhaseSpace) :
    clThetaLadderParam s l x =
      Complex.I * ((s * Real.sin (coordTheta x) * coordPtheta x : ℝ) : ℂ) +
        ((l * Real.cos (coordTheta x) : ℝ) : ℂ) := (rfl)
theorem clThetaLadder_def (s : ℝ) (x : PhaseSpace) :
    clThetaLadder s x = clThetaLadderParam s (Real.sqrt (clLSq x)) x := (rfl)

@[simp] theorem clPhiLadder_re (s : ℝ) (x : PhaseSpace) :
    (clPhiLadder s x).re = Real.cos (s * coordPhi x) := by
  rw [clPhiLadder_def, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

@[simp] theorem clPhiLadder_im (s : ℝ) (x : PhaseSpace) :
    (clPhiLadder s x).im = Real.sin (s * coordPhi x) := by
  rw [clPhiLadder_def, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

@[simp] theorem clThetaShift_re (s m : ℝ) (x : PhaseSpace) :
    (clThetaShift s m x).re = -(m * (Real.cos (coordTheta x) / Real.sin (coordTheta x))) := by
  rw [clThetaShift_def, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clThetaShift_im (s m : ℝ) (x : PhaseSpace) :
    (clThetaShift s m x).im = s * coordPtheta x := by
  rw [clThetaShift_def, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

@[simp] theorem clThetaLadderParam_re (s l : ℝ) (x : PhaseSpace) :
    (clThetaLadderParam s l x).re = l * Real.cos (coordTheta x) := by
  rw [clThetaLadderParam_def, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clThetaLadderParam_im (s l : ℝ) (x : PhaseSpace) :
    (clThetaLadderParam s l x).im = s * Real.sin (coordTheta x) * coordPtheta x := by
  rw [clThetaLadderParam_def, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

private theorem hasFDerivAt_clPhiLadder_re (s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clPhiLadder s y).re)
      (gradCLM 0 0 (-s * Real.sin (s * coordPhi x)) 0 0 0) x := by
  have hfun : (fun y ↦ (clPhiLadder s y).re) = fun y ↦ Real.cos (s * coordPhi y) := by
    ext y; exact clPhiLadder_re s y
  rw [hfun]
  have hlin : HasFDerivAt (fun y ↦ s * coordPhi y) (gradCLM 0 0 s 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real ((hasDerivAt_id (coordPhi x)).const_mul s)
        (hasFDerivAt_coordPhi x)
  refine (hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (s * coordPhi x)) hlin).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clPhiLadder_im (s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clPhiLadder s y).im)
      (gradCLM 0 0 (s * Real.cos (s * coordPhi x)) 0 0 0) x := by
  have hfun : (fun y ↦ (clPhiLadder s y).im) = fun y ↦ Real.sin (s * coordPhi y) := by
    ext y; exact clPhiLadder_im s y
  rw [hfun]
  have hlin : HasFDerivAt (fun y ↦ s * coordPhi y) (gradCLM 0 0 s 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real ((hasDerivAt_id (coordPhi x)).const_mul s)
        (hasFDerivAt_coordPhi x)
  refine (hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sin (s * coordPhi x)) hlin).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clThetaShift_re (s m : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (fun y ↦ (clThetaShift s m y).re)
      (gradCLM 0 (m / Real.sin (coordTheta x) ^ 2) 0 0 0 0) x := by
  have hfun : (fun y ↦ (clThetaShift s m y).re) =
      fun y ↦ -(m * (Real.cos (coordTheta y) / Real.sin (coordTheta y))) := by
    ext y; exact clThetaShift_re s m y
  rw [hfun]
  have hdiv : HasDerivAt (fun t ↦ Real.cos t / Real.sin t)
      (-1 / Real.sin (coordTheta x) ^ 2) (coordTheta x) := by
    have h := (Real.hasDerivAt_cos (coordTheta x)).div (Real.hasDerivAt_sin (coordTheta x)) hsin
    convert h using 1
    have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
    field_simp; nlinarith
  have hd : HasDerivAt (fun t ↦ -(m * (Real.cos t / Real.sin t)))
      (m / Real.sin (coordTheta x) ^ 2) (coordTheta x) := by
    convert (hdiv.const_mul m).neg using 1; ring
  simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hd (hasFDerivAt_coordTheta x)

private theorem hasFDerivAt_clThetaShift_im (s m : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaShift s m y).im) (gradCLM 0 0 0 0 s 0) x := by
  have hfun : (fun y ↦ (clThetaShift s m y).im) = fun y ↦ s * coordPtheta y := by
    ext y; exact clThetaShift_im s m y
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ s * t) s (coordPtheta x) := by
    simpa using (hasDerivAt_id (coordPtheta x)).const_mul s
  simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hd (hasFDerivAt_coordPtheta x)

/-- Ladder bracket of `L_z` with `λ_φ^s`: `{L_z, λ_φ^s} = -i s λ_φ^s`. -/
theorem pbRC_clLz_clPhiLadder (s : ℝ) (x : PhaseSpace) :
    pbRC clLz (clPhiLadder s) x = -Complex.I * (s : ℂ) * clPhiLadder s x := by
  have hre : pb clLz (fun y ↦ (clPhiLadder s y).re) x = s * Real.sin (s * coordPhi x) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clPhiLadder_re s x)]; ring
  have him : pb clLz (fun y ↦ (clPhiLadder s y).im) x = -(s * Real.cos (s * coordPhi x)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clPhiLadder_im s x)]; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clPhiLadder_re, clPhiLadder_im]; ring
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clPhiLadder_re, clPhiLadder_im]; ring

/-- Factorization of the reduced polar Hamiltonian `L_m²` by `σ_{θ, m}^±`:
`σ_{θ, m}^+ σ_{θ, m}^- = L_m² - m²`. -/
theorem clThetaShift_mul_neg (m : ℝ) {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    clThetaShift 1 m x * clThetaShift (-1) m x = ((clLSqReduced m x - m ^ 2 : ℝ) : ℂ) := by
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  apply Complex.ext
  · simp only [Complex.mul_re, clThetaShift_re, clThetaShift_im, Complex.ofReal_re,
      clLSqReduced_def]
    field_simp; linear_combination m ^ 2 * hsc
  · simp only [Complex.mul_im, clThetaShift_re, clThetaShift_im, Complex.ofReal_im]; ring

/-- Shift bracket of `L²` with `σ_{θ, m}^s` evaluated on `p_φ = m` (for `s² = 1`):
`{L², σ_{θ, m}^s} = i s (2 m / sin² θ) σ_{θ, m}^s`. -/
theorem pbRC_clLSq_clThetaShift {s m : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hm : coordPphi x = m) (hs : s ^ 2 = 1) :
    pbRC clLSq (clThetaShift s m) x =
      Complex.I * (s : ℂ) * ((2 * m / Real.sin (coordTheta x) ^ 2 : ℝ) : ℂ) *
        clThetaShift s m x := by
  have hre : pb clLSq (fun y ↦ (clThetaShift s m y).re) x =
      -(2 * coordPtheta x * (m / Real.sin (coordTheta x) ^ 2)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaShift_re s m hsin)]; ring
  have him : pb clLSq (fun y ↦ (clThetaShift s m y).im) x =
      (-2 * m ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) * s := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaShift_im s m x), hm]; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clThetaShift_re, clThetaShift_im]
    field_simp; linear_combination 2 * m * coordPtheta x * Real.sin (coordTheta x) * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clThetaShift_re, clThetaShift_im]
    field_simp; ring

/-- Poisson bracket of `L²` with `λ_φ^s` on `p_φ = m`:
`{L², λ_φ^s} = -i s (2 m / sin² θ) λ_φ^s`. -/
theorem pbRC_clLSq_clPhiLadder {s m : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hm : coordPphi x = m) :
    pbRC clLSq (clPhiLadder s) x =
      -Complex.I * (s : ℂ) * ((2 * m / Real.sin (coordTheta x) ^ 2 : ℝ) : ℂ) *
        clPhiLadder s x := by
  have hre : pb clLSq (fun y ↦ (clPhiLadder s y).re) x =
      (2 * m / Real.sin (coordTheta x) ^ 2) * (s * Real.sin (s * coordPhi x)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clPhiLadder_re s x), hm]; ring
  have him : pb clLSq (fun y ↦ (clPhiLadder s y).im) x =
      -(2 * m / Real.sin (coordTheta x) ^ 2) * (s * Real.cos (s * coordPhi x)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clPhiLadder_im s x), hm]; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clPhiLadder_re, clPhiLadder_im]; ring
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clPhiLadder_re, clPhiLadder_im]; ring

private theorem pbRC_of_real_scale {F₁ F₂ : PhaseSpace → ℝ} {G₁ G₂ : PhaseSpace → ℂ} {c : ℝ}
    {x : PhaseSpace}
    (hre : pb F₁ (fun y ↦ (G₁ y).re) x = c * pb F₂ (fun y ↦ (G₂ y).re) x)
    (him : pb F₁ (fun y ↦ (G₁ y).im) x = c * pb F₂ (fun y ↦ (G₂ y).im) x) :
    pbRC F₁ G₁ x = (c : ℂ) * pbRC F₂ G₂ x := by
  apply Complex.ext
  · rw [pbRC_re, hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pbRC_re, zero_mul,
      sub_zero]
  · rw [pbRC_im, him, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pbRC_im, zero_mul,
      add_zero]

/-- Complex conjugation swaps `L_{θ, m, φ}^+` and `L_{θ, m, φ}^-`. -/
theorem clAngSymParam_conj (m : ℝ) (x : PhaseSpace) :
    star (clAngSymParam 1 m x) = clAngSymParam (-1) m x := by
  apply Complex.ext <;>
    simp only [clAngSymParam_def, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im, clThetaShift_re, clThetaShift_im, clPhiLadder_re,
      clPhiLadder_im] <;>
    rw [show (-1 : ℝ) * coordPhi x = -(1 * coordPhi x) by ring, Real.cos_neg, Real.sin_neg] <;>
    ring

/-- Fixed-`m` symmetry bracket of `L²` with `L_{θ, m, φ}^s` on `p_φ = m` (for `s² = 1`):
`{L², L_{θ, m, φ}^s} = 0`. -/
theorem pbRC_clLSq_clAngSymParam {s m : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hm : coordPphi x = m) (hs : s ^ 2 = 1) :
    pbRC clLSq (clAngSymParam s m) x = 0 := by
  have hfun : clAngSymParam s m = fun y ↦ clThetaShift s m y * clPhiLadder s y := rfl
  rw [hfun, pbRC_mul_right clLSq
    (hasFDerivAt_clThetaShift_re s m hsin).differentiableAt
    (hasFDerivAt_clThetaShift_im s m x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt,
    pbRC_clLSq_clThetaShift hsin hm hs, pbRC_clLSq_clPhiLadder hsin hm]; ring

/-- Fixed-`m` symmetry bracket of a central Hamiltonian `H` with `L_{θ, m, φ}^s` on `p_φ = m`
(for `s² = 1`): `{H, L_{θ, m, φ}^s} = 0`. -/
theorem pbRC_clCentralH_clAngSymParam {V : ℝ → ℝ} {V' s m : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hm : coordPphi x = m) (hs : s ^ 2 = 1) :
    pbRC (clCentralH V) (clAngSymParam s m) x = 0 := by
  have hsc : ∀ {G : PhaseSpace → ℝ} {a₁ a₂ b₁ b₂ : ℝ},
      HasFDerivAt G (gradCLM 0 a₁ a₂ 0 b₁ b₂) x →
      pb (clCentralH V) G x = (1 / coordR x ^ 2) * pb clLSq G x := fun hG ↦ by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clCentralH hV hr hsin) hG,
      pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) hG]; field_simp; ring
  have hsh := pbRC_of_real_scale (hsc (hasFDerivAt_clThetaShift_re s m hsin))
    (hsc (hasFDerivAt_clThetaShift_im s m x))
  have hphi := pbRC_of_real_scale (hsc (hasFDerivAt_clPhiLadder_re s x))
    (hsc (hasFDerivAt_clPhiLadder_im s x))
  have hfun : clAngSymParam s m = fun y ↦ clThetaShift s m y * clPhiLadder s y := rfl
  have hL : pbRC clLSq (clAngSymParam s m) x = 0 := pbRC_clLSq_clAngSymParam hsin hm hs
  rw [hfun, pbRC_mul_right (clCentralH V)
    (hasFDerivAt_clThetaShift_re s m hsin).differentiableAt
    (hasFDerivAt_clThetaShift_im s m x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt, hsh, hphi]
  rw [hfun, pbRC_mul_right clLSq
    (hasFDerivAt_clThetaShift_re s m hsin).differentiableAt
    (hasFDerivAt_clThetaShift_im s m x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt] at hL
  linear_combination ((1 / coordR x ^ 2 : ℝ) : ℂ) * hL

/-- Ladder bracket of `L_z` with `L_{θ, m, φ}^s`: `{L_z, L_{θ, m, φ}^s} = -i s L_{θ, m, φ}^s`. -/
theorem pbRC_clLz_clAngSymParam (s m : ℝ) {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    pbRC clLz (clAngSymParam s m) x = -Complex.I * (s : ℂ) * clAngSymParam s m x := by
  have hre : pb clLz (fun y ↦ (clThetaShift s m y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clThetaShift_re s m hsin)]; ring
  have him : pb clLz (fun y ↦ (clThetaShift s m y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clThetaShift_im s m x)]; ring
  have hsh : pbRC clLz (fun y ↦ clThetaShift s m y) x = 0 :=
    Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])
  have hfun : clAngSymParam s m = fun y ↦ clThetaShift s m y * clPhiLadder s y := rfl
  rw [hfun, pbRC_mul_right clLz
    (hasFDerivAt_clThetaShift_re s m hsin).differentiableAt
    (hasFDerivAt_clThetaShift_im s m x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt,
    pbRC_clLz_clPhiLadder s x, hsh]; ring

private theorem hasFDerivAt_clThetaShift_dyn_re (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (fun y ↦ (clThetaShift s (coordPphi y) y).re)
      (gradCLM 0 (coordPphi x / Real.sin (coordTheta x) ^ 2) 0
        0 0 (-(Real.cos (coordTheta x) / Real.sin (coordTheta x)))) x := by
  have hfun : (fun y ↦ (clThetaShift s (coordPphi y) y).re) =
      fun y ↦ coordPphi y * (-(Real.cos (coordTheta y) / Real.sin (coordTheta y))) := by
    ext y; simp only [clThetaShift_re]; ring
  rw [hfun]
  have hcot : HasFDerivAt (fun y ↦ -(Real.cos (coordTheta y) / Real.sin (coordTheta y)))
      (gradCLM 0 (1 / Real.sin (coordTheta x) ^ 2) 0 0 0 0) x := by
    convert hasFDerivAt_clThetaShift_re s 1 hsin using 1
    ext y; simp only [clThetaShift_re, one_mul]
  refine (hasFDerivAt_gradCLM_mul (hasFDerivAt_coordPphi x) hcot).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clThetaShift_dyn_im (s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaShift s (coordPphi y) y).im) (gradCLM 0 0 0 0 s 0) x := by
  have hfun : (fun y ↦ (clThetaShift s (coordPphi y) y).im) = fun y ↦ (clThetaShift s 0 y).im := by
    ext y; simp [clThetaShift_im]
  rw [hfun]; exact hasFDerivAt_clThetaShift_im s 0 x

/-- `L_{θ, φ}^s` Poisson-commutes with `L²`: `{L², L_{θ, φ}^s} = 0` (for `s² = 1`). -/
theorem pbRC_clLSq_clAngSym {s : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    pbRC clLSq (clAngSym s) x = 0 := by
  have hre_sh : pb clLSq (fun y ↦ (clThetaShift s (coordPphi y) y).re) x =
      -(2 * coordPtheta x * (coordPphi x / Real.sin (coordTheta x) ^ 2)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaShift_dyn_re s hsin)]
    ring
  have him_sh : pb clLSq (fun y ↦ (clThetaShift s (coordPphi y) y).im) x =
      (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) * s := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaShift_dyn_im s x)]; ring
  have hsh : pbRC clLSq (fun y ↦ clThetaShift s (coordPphi y) y) x =
      Complex.I * (s : ℂ) * ((2 * coordPphi x / Real.sin (coordTheta x) ^ 2 : ℝ) : ℂ) *
        clThetaShift s (coordPphi x) x := by
    apply Complex.ext
    · rw [pbRC_re, hre_sh]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, clThetaShift_re, clThetaShift_im]
      field_simp; linear_combination 2 * coordPphi x * coordPtheta x * Real.sin (coordTheta x) * hs
    · rw [pbRC_im, him_sh]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, clThetaShift_re, clThetaShift_im]
      field_simp; ring
  have hfun : clAngSym s = fun y ↦ clThetaShift s (coordPphi y) y * clPhiLadder s y := rfl
  rw [hfun, pbRC_mul_right clLSq
    (hasFDerivAt_clThetaShift_dyn_re s hsin).differentiableAt
    (hasFDerivAt_clThetaShift_dyn_im s x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt,
    pbRC_clLSq_clPhiLadder hsin rfl, hsh]; ring

/-- `L_{θ, φ}^s` Poisson-commutes with any central Hamiltonian `H`: `{H, L_{θ, φ}^s} = 0`
(for `s² = 1`). -/
theorem pbRC_clCentralH_clAngSym {V : ℝ → ℝ} {V' s : ℝ} {x : PhaseSpace}
    (hV : HasDerivAt V V' (coordR x)) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hs : s ^ 2 = 1) : pbRC (clCentralH V) (clAngSym s) x = 0 := by
  have hsc : ∀ {G : PhaseSpace → ℝ} {a₁ a₂ b₁ b₂ : ℝ},
      HasFDerivAt G (gradCLM 0 a₁ a₂ 0 b₁ b₂) x →
      pb (clCentralH V) G x = (1 / coordR x ^ 2) * pb clLSq G x := fun hG ↦ by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clCentralH hV hr hsin) hG,
      pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) hG]; field_simp; ring
  have hsh := pbRC_of_real_scale (hsc (hasFDerivAt_clThetaShift_dyn_re s hsin))
    (hsc (hasFDerivAt_clThetaShift_dyn_im s x))
  have hphi := pbRC_of_real_scale (hsc (hasFDerivAt_clPhiLadder_re s x))
    (hsc (hasFDerivAt_clPhiLadder_im s x))
  have hfun : clAngSym s = fun y ↦ clThetaShift s (coordPphi y) y * clPhiLadder s y := rfl
  have hL : pbRC clLSq (clAngSym s) x = 0 := pbRC_clLSq_clAngSym hsin hs
  rw [hfun, pbRC_mul_right (clCentralH V)
    (hasFDerivAt_clThetaShift_dyn_re s hsin).differentiableAt
    (hasFDerivAt_clThetaShift_dyn_im s x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt, hsh, hphi]
  rw [hfun, pbRC_mul_right clLSq
    (hasFDerivAt_clThetaShift_dyn_re s hsin).differentiableAt
    (hasFDerivAt_clThetaShift_dyn_im s x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt] at hL
  linear_combination ((1 / coordR x ^ 2 : ℝ) : ℂ) * hL

/-- `L_{θ, φ}^s` acts as a ladder function of `L_z`: `{L_z, L_{θ, φ}^s} = -i s L_{θ, φ}^s`. -/
theorem pbRC_clLz_clAngSym (s : ℝ) {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    pbRC clLz (clAngSym s) x = -Complex.I * (s : ℂ) * clAngSym s x := by
  have hre : pb clLz (fun y ↦ (clThetaShift s (coordPphi y) y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clThetaShift_dyn_re s hsin)]; ring
  have him : pb clLz (fun y ↦ (clThetaShift s (coordPphi y) y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clThetaShift_dyn_im s x)]; ring
  have hsh : pbRC clLz (fun y ↦ clThetaShift s (coordPphi y) y) x = 0 :=
    Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])
  have hfun : clAngSym s = fun y ↦ clThetaShift s (coordPphi y) y * clPhiLadder s y := rfl
  rw [hfun, pbRC_mul_right clLz
    (hasFDerivAt_clThetaShift_dyn_re s hsin).differentiableAt
    (hasFDerivAt_clThetaShift_dyn_im s x).differentiableAt
    (hasFDerivAt_clPhiLadder_re s x).differentiableAt
    (hasFDerivAt_clPhiLadder_im s x).differentiableAt,
    pbRC_clLz_clPhiLadder s x, hsh]; ring

/-- Complex conjugation swaps `L_{θ, φ}^+` and `L_{θ, φ}^-`. -/
theorem clAngSym_conj (x : PhaseSpace) : star (clAngSym 1 x) = clAngSym (-1) x := by
  apply Complex.ext <;>
    simp only [clAngSym_def, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, clThetaShift_re, clThetaShift_im, clPhiLadder_re, clPhiLadder_im] <;>
    rw [show (-1 : ℝ) * coordPhi x = -(1 * coordPhi x) by ring, Real.cos_neg, Real.sin_neg] <;> ring

private theorem mul_star_eq_re_sq_add_im_sq (z : ℂ) :
    z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]; ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]; ring

/-- The squared modulus of `L_{θ, φ}^+` equals `L² - L_z²`. -/
theorem clAngSym_normSq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    (clAngSym 1 x).re ^ 2 + (clAngSym 1 x).im ^ 2 = clLSq x - clLz x ^ 2 := by
  have hphi : clPhiLadder 1 x * clPhiLadder (-1) x = 1 := by
    rw [clPhiLadder_def, clPhiLadder_def, ← Complex.exp_add]
    have h0 : Complex.I * ((1 * coordPhi x : ℝ) : ℂ) + Complex.I * ((-1 * coordPhi x : ℝ) : ℂ) =
        0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hsh := clThetaShift_mul_neg (coordPphi x) hsin
  rw [← clLSq_eq_clLSqReduced rfl] at hsh
  have hprod : clAngSym 1 x * clAngSym (-1) x = ((clLSq x - clLz x ^ 2 : ℝ) : ℂ) := by
    rw [clAngSym_def, clAngSym_def]
    calc clThetaShift 1 (coordPphi x) x * clPhiLadder 1 x *
          (clThetaShift (-1) (coordPphi x) x * clPhiLadder (-1) x)
      _ = (clThetaShift 1 (coordPphi x) x * clThetaShift (-1) (coordPphi x) x) *
            (clPhiLadder 1 x * clPhiLadder (-1) x) := by ring
      _ = ((clLSq x - clLz x ^ 2 : ℝ) : ℂ) := by rw [hsh, hphi, mul_one, clLz_def]
  have hconj := mul_star_eq_re_sq_add_im_sq (clAngSym 1 x)
  rw [clAngSym_conj, hprod] at hconj
  exact_mod_cast hconj.symm

/-- Fixed-`ℓ` factorization identity for `λ_{ℓ, θ}^±` on `L² = ℓ²`:
`λ_{ℓ, θ}^+ λ_{ℓ, θ}^- = ℓ² - p_φ²`. -/
theorem clThetaLadderParam_mul_neg {l : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hl : clLSq x = l ^ 2) :
    clThetaLadderParam 1 l x * clThetaLadderParam (-1) l x =
      ((l ^ 2 - coordPphi x ^ 2 : ℝ) : ℂ) := by
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  rw [clLSq_def] at hl
  apply Complex.ext
  · simp only [Complex.mul_re, clThetaLadderParam_re, clThetaLadderParam_im, Complex.ofReal_re]
    field_simp at hl ⊢
    linear_combination hl + l ^ 2 * hsc
  · simp only [Complex.mul_im, clThetaLadderParam_re, clThetaLadderParam_im, Complex.ofReal_im]
    ring

/-- Factorization identity for `λ_{√L², θ}^±`: `λ_{√L², θ}^+ λ_{√L², θ}^- = L² - L_z²`. -/
theorem clThetaLadder_mul_neg {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    clThetaLadder 1 x * clThetaLadder (-1) x = ((clLSq x - clLz x ^ 2 : ℝ) : ℂ) := by
  have hL_nn : 0 ≤ clLSq x := by rw [clLSq_def]; positivity
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  apply Complex.ext
  · simp only [clThetaLadder_def, Complex.mul_re, clThetaLadderParam_re, clThetaLadderParam_im,
      Complex.ofReal_re]
    rw [show Real.sqrt (clLSq x) * Real.cos (coordTheta x) *
        (Real.sqrt (clLSq x) * Real.cos (coordTheta x)) =
        (Real.sqrt (clLSq x) * Real.sqrt (clLSq x)) * Real.cos (coordTheta x) ^ 2 by ring,
      Real.mul_self_sqrt hL_nn, clLSq_def, clLz_def]
    field_simp
    linear_combination (coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 + coordPphi x ^ 2) * hsc
  · simp only [clThetaLadder_def, Complex.mul_im, clThetaLadderParam_re, clThetaLadderParam_im,
      Complex.ofReal_im]; ring

/-- The squared modulus of `λ_{√L², θ}^+` equals `L² - L_z²`. -/
theorem clThetaLadder_normSq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    (clThetaLadder 1 x).re ^ 2 + (clThetaLadder 1 x).im ^ 2 = clLSq x - clLz x ^ 2 := by
  have hconj : star (clThetaLadder 1 x) = clThetaLadder (-1) x := by
    apply Complex.ext <;> simp [clThetaLadder_def]
  have h1 := mul_star_eq_re_sq_add_im_sq (clThetaLadder 1 x)
  rw [hconj, clThetaLadder_mul_neg hsin] at h1
  exact_mod_cast h1.symm

private theorem hasFDerivAt_clThetaLadderParam_re (s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadderParam s l y).re)
      (gradCLM 0 (-l * Real.sin (coordTheta x)) 0 0 0 0) x := by
  have hfun : (fun y ↦ (clThetaLadderParam s l y).re) = fun y ↦ l * Real.cos (coordTheta y) := by
    ext y; exact clThetaLadderParam_re s l y
  rw [hfun]
  have hd : HasDerivAt (fun t ↦ l * Real.cos t) (-l * Real.sin (coordTheta x)) (coordTheta x) := by
    convert (Real.hasDerivAt_cos (coordTheta x)).const_mul l using 1; ring
  simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hd (hasFDerivAt_coordTheta x)

private theorem hasFDerivAt_clThetaLadderParam_im (s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadderParam s l y).im)
      (gradCLM 0 (s * Real.cos (coordTheta x) * coordPtheta x) 0
        0 (s * Real.sin (coordTheta x)) 0) x := by
  have hfun : (fun y ↦ (clThetaLadderParam s l y).im) =
      fun y ↦ (s * Real.sin (coordTheta y)) * coordPtheta y := by
    ext y; exact clThetaLadderParam_im s l y
  rw [hfun]
  have hsin : HasFDerivAt (fun y ↦ s * Real.sin (coordTheta y))
      (gradCLM 0 (s * Real.cos (coordTheta x)) 0 0 0 0) x := by
    refine (hasFDerivAt_gradCLM_comp_real ((Real.hasDerivAt_sin (coordTheta x)).const_mul s)
      (hasFDerivAt_coordTheta x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [gradCLM_apply]; ring
  refine (hasFDerivAt_gradCLM_mul hsin (hasFDerivAt_coordPtheta x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

/-- Ladder bracket of `L²` with `λ_{ℓ, θ}^s` on `L² = ℓ²` (for `s² = 1`):
`{L², λ_{ℓ, θ}^s} = -i s (2 ℓ) λ_{ℓ, θ}^s`. -/
theorem pbRC_clLSq_clThetaLadderParam {s l : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hl : clLSq x = l ^ 2) (hs : s ^ 2 = 1) :
    pbRC clLSq (clThetaLadderParam s l) x =
      -Complex.I * (s : ℂ) * ((2 * l : ℝ) : ℂ) * clThetaLadderParam s l x := by
  have hre : pb clLSq (fun y ↦ (clThetaLadderParam s l y).re) x =
      2 * l * Real.sin (coordTheta x) * coordPtheta x := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaLadderParam_re s l x)]
    ring
  have him : pb clLSq (fun y ↦ (clThetaLadderParam s l y).im) x =
      -(2 * s * l ^ 2 * Real.cos (coordTheta x)) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaLadderParam_im s l x)]
    rw [clLSq_def] at hl; field_simp at hl ⊢
    linear_combination -2 * s * Real.cos (coordTheta x) * hl
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clThetaLadderParam_re,
      clThetaLadderParam_im]
    linear_combination -2 * l * Real.sin (coordTheta x) * coordPtheta x * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clThetaLadderParam_re,
      clThetaLadderParam_im]; ring

/-- Ladder bracket of `√L²` with `λ_{ℓ, θ}^s` on `L² = ℓ²` (for `s² = 1`, `ℓ > 0`, `sin θ ≠ 0`):
`{√L², λ_{ℓ, θ}^s} = -i s λ_{ℓ, θ}^s`. -/
theorem pbRC_sqrt_clLSq_clThetaLadderParam {s l : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hl_pos : 0 < l) (hl : clLSq x = l ^ 2)
    (hs : s ^ 2 = 1) :
    pbRC (fun y ↦ Real.sqrt (clLSq y)) (clThetaLadderParam s l) x =
      -Complex.I * (s : ℂ) * clThetaLadderParam s l x := by
  have hL : 0 < clLSq x := by rw [hl]; positivity
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hre : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadderParam s l y).re) x =
      (1 / (2 * l)) * pb clLSq (fun y ↦ (clThetaLadderParam s l y).re) x := by
    have hsqrt_eq : Real.sqrt (clLSq x) = l := by rw [hl, Real.sqrt_sq hl_pos.le]
    change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clThetaLadderParam s l y).re) x = _
    rw [pb_comp_left (fun y ↦ (clThetaLadderParam s l y).re) hsqrt_d hL_d, hsqrt_eq]
  have him : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadderParam s l y).im) x =
      (1 / (2 * l)) * pb clLSq (fun y ↦ (clThetaLadderParam s l y).im) x := by
    have hsqrt_eq : Real.sqrt (clLSq x) = l := by rw [hl, Real.sqrt_sq hl_pos.le]
    change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clThetaLadderParam s l y).im) x = _
    rw [pb_comp_left (fun y ↦ (clThetaLadderParam s l y).im) hsqrt_d hL_d, hsqrt_eq]
  rw [pbRC_of_real_scale hre him, pbRC_clLSq_clThetaLadderParam hsin hl hs]
  change ((1 / (2 * l) : ℝ) : ℂ) * (-Complex.I * (s : ℂ) * ((2 * l : ℝ) : ℂ) *
      clThetaLadderParam s l x) = -Complex.I * (s : ℂ) * clThetaLadderParam s l x
  have h2l : ((2 * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos hl_pos).ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]; field_simp

/-- Ladder bracket of `√L²` with `λ_{√L², θ}^s` (for `s² = 1`, `L² > 0`, `sin θ ≠ 0`):
`{√L², λ_{√L², θ}^s} = -i s λ_{√L², θ}^s`. -/
theorem pbRC_sqrt_clLSq_clThetaLadder {s : ℝ} {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) (hs : s ^ 2 = 1) :
    pbRC (fun y ↦ Real.sqrt (clLSq y)) (clThetaLadder s) x =
      -Complex.I * (s : ℂ) * clThetaLadder s x := by
  set l := Real.sqrt (clLSq x)
  have hl_pos : 0 < l := Real.sqrt_pos.mpr hL
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * l)) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsqrt_L_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y)) x :=
    hsqrt_d.differentiableAt.comp x hL_d
  have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (coordTheta y)) x :=
    (Real.hasDerivAt_cos (coordTheta x)).differentiableAt.comp x
      (hasFDerivAt_coordTheta x).differentiableAt
  have hre : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadder s y).re) x =
      (1 / (2 * l)) * pb clLSq (fun y ↦ (clThetaLadderParam s l y).re) x := by
    have hfun : (fun y ↦ (clThetaLadder s y).re) =
        fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) := by
      ext y; simp [clThetaLadder_def, clThetaLadderParam_re]
    rw [hfun, pb_leibniz_right _ hsqrt_L_d hcos_d, pb_self, mul_zero, add_zero]
    have h1 : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ Real.cos (coordTheta y)) x =
        (1 / (2 * l)) * pb clLSq (fun y ↦ Real.cos (coordTheta y)) x :=
      pb_comp_left (fun y ↦ Real.cos (coordTheta y)) hsqrt_d hL_d
    have h2 : (fun y ↦ (clThetaLadderParam s l y).re) = fun y ↦ l * Real.cos (coordTheta y) := by
      ext y; simp [clThetaLadderParam_re]
    rw [h1, h2, pb_const_mul_right]; ring
  have him : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadder s y).im) x =
      (1 / (2 * l)) * pb clLSq (fun y ↦ (clThetaLadderParam s l y).im) x := by
    have hfun : (fun y ↦ (clThetaLadder s y).im) = fun y ↦ (clThetaLadderParam s l y).im := by
      ext y; simp [clThetaLadder_def, clThetaLadderParam_im]
    rw [hfun]; exact pb_comp_left (fun y ↦ (clThetaLadderParam s l y).im) hsqrt_d hL_d
  rw [pbRC_of_real_scale hre him,
    pbRC_clLSq_clThetaLadderParam hsin (Real.sq_sqrt hL.le).symm hs, clThetaLadder_def]
  change ((1 / (2 * l) : ℝ) : ℂ) * (-Complex.I * (s : ℂ) * ((2 * l : ℝ) : ℂ) *
      clThetaLadderParam s l x) = -Complex.I * (s : ℂ) * clThetaLadderParam s l x
  have h2l : ((2 * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos hl_pos).ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]; field_simp

/-- `L_z` Poisson-commutes with `λ_{√L², θ}^s`: `{L_z, λ_{√L², θ}^s} = 0`. -/
theorem pbRC_clLz_clThetaLadder (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pbRC clLz (clThetaLadder s) x = 0 := by
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsqrt_L_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y)) x :=
    hsqrt_d.differentiableAt.comp x hL_d
  have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (coordTheta y)) x :=
    (Real.hasDerivAt_cos (coordTheta x)).differentiableAt.comp x
      (hasFDerivAt_coordTheta x).differentiableAt
  have hpb_sqrt : pb clLz (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    change pb clLz (Real.sqrt ∘ clLSq) x = 0
    rw [pb_comp_right clLz hsqrt_d hL_d, pb_clLz_clLSq hsin, mul_zero]
  have hpb_cos : pb clLz (fun y ↦ Real.cos (coordTheta y)) x = 0 := by
    have hcos_f : HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
        (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x := by
      refine (hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x))
        (hasFDerivAt_coordTheta x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [gradCLM_apply]; ring
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) hcos_f]; ring
  have hre : pb clLz (fun y ↦ (clThetaLadder s y).re) x = 0 := by
    have hfun : (fun y ↦ (clThetaLadder s y).re) =
        fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) := by
      ext y; simp [clThetaLadder_def, clThetaLadderParam_re]
    rw [hfun, pb_leibniz_right clLz hsqrt_L_d hcos_d, hpb_cos, hpb_sqrt]; ring
  have him : pb clLz (fun y ↦ (clThetaLadder s y).im) x = 0 := by
    have hfun : (fun y ↦ (clThetaLadder s y).im) = fun y ↦ (clThetaLadderParam s 0 y).im := by
      ext y; simp [clThetaLadder_def, clThetaLadderParam_im]
    rw [hfun, pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clThetaLadderParam_im s 0 x)]
    ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing the regularity, genericity (`p_φ ≠ 0`, `p_φ² < L²`), and angular
momentum hypotheses of Sections 5 and 5.1 are jointly satisfiable on `PhaseSpace`. -/
theorem classicalAngular_witness :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ coordPphi x ≠ 0 ∧ coordPphi x ^ 2 < clLSq x ∧ clLSq x = 3 := by
  refine ⟨(phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1), ?_⟩
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [hsin, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hL : clLSq (phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1) = 3 := by
    rw [clLSq_def]; simp only [coordPtheta_apply, coordPphi_apply, coordTheta_apply,
      phaseVec_apply_one, phaseVec_apply_two, hsin_sq]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hL⟩
  · simp
  · rw [coordTheta_apply, phaseVec_apply_one, hsin]; positivity
  · simp
  · simp
  · simp
  · rw [hL]; simp

end Papers.arxiv_2305_10147
