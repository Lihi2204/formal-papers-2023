module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Papers.arxiv_2308_15349.KirchhoffUnderwater
public import Papers.arxiv_2308_15349.LiePoissonBrackets

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Rigid-Body `SO(3)` Lie–Poisson Dynamics, Rodrigues Flows, and Sphere Geodesic LPNets

Formalization of Section 5.1 (`Main_Elsarticle.tex` lines 750–843, Eqs. 28–30) of Eldred,
Gay-Balmaz, Huraka, and Putkaradze, *Lie-Poisson Neural Networks (LPNets): Data-Based Computing of
Hamiltonian Systems with Symmetries* (`arXiv:2308.15349v1`), under standard Lean axioms: the
structure-constant identification of `𝔰𝔬(3)` with the cross-product Lie–Poisson operator, the
squared-norm sphere Casimir `C(Π) = ‖Π‖²` and ellipsoid-sphere trajectory confinement, linear and
scalar-projection test Hamiltonians `H(Π) = f(A · Π)` with closed-form exponential rotation flows,
Footnote 4's non-conservation witness for anisotropic inertia, Rodrigues `SO(3)` Poisson maps and
coadjoint action, counterexamples for the three compiled-source discrepancies in Section 5.1,
repaired exact sphere-geodesic reconstruction, and unconditional multi-step Casimir conservation
for `SO(3)` LPNets.

## Main declarations

- `so3StdBasis`, `lieStructureConstants_so3StdBasis`, `minusLiePoissonMatrix_so3StdBasis`,
  `rigidBodySphereCasimir`, `rigidBodySphereCasimir_eq_two_mul_rigidBodyCasimir`,
  `grad_rigidBodySphereCasimir`, `isCasimirInvariant_rigidBodySphereCasimir`,
  `rigidBody_conserves_energy_and_sphereCasimir`.
- `so3LinearHamiltonian`, `so3ScalarProjHamiltonian`,
  `noncanonicalHamiltonianVec_so3LinearHamiltonian`,
  `noncanonicalHamiltonianVec_so3ScalarProjHamiltonian`,
  `so3ScalarProjHamiltonian_trajectory_conserves_and_eq_exp`,
  `rigidBody_axis_proj_not_conserved_witness`.
- `rodriguesRotation`, `rodriguesRotation_mem_specialOrthogonalGroup`,
  `rodriguesRotation_mulVec_of_unit`, `isPoissonMap_rodriguesRotation`,
  `rodriguesRotation_preserves_sphereCasimir`, `so3RightCoadjoint_inv_rodriguesRotation`,
  `exp_neg_smul_crossProductMatrix_eq_rodriguesRotation`.
- `so3PrintedAxis`, `so3GeodesicAxis`, `so3GeodesicAngle`, `so3RepairedGenerator`,
  `so3PrintedAxis_angle_counterexample`, `so3PredictionDivH_counterexample`,
  `so3EulerFlow_sign_counterexample`, `so3Geodesic_exact_reconstruction`,
  `so3GeodesicAngle_eq_arcsin_of_nonneg`, `so3LPNetStep`, `so3LPNetTrajectory`,
  `so3LPNetTrajectory_conserves_sphereCasimir`.

## Source correspondence

- `Main_Elsarticle.tex` (`arXiv:2308.15349v1`, lines 750–843):
  Section 5.1, Footnote 4 (line 772), and the
  Prediction and Multi-Trajectory paragraphs (lines 796–843).

## Formalization Notes

- `\label{Euler_Simple_Hamiltonian}` and line 772 (`arXiv:2308.15349v1`, lines 768–772): the
  time-`h` flow `exp(-h A^)` of `Π' = -A × Π` rotates by right-hand angle `‖A‖ h` about
  `-A / ‖A‖` (equivalently transpose rotation `(R(A / ‖A‖, ‖A‖ h))ᵀ`), opposite in sign to
  `R(A / ‖A‖, ‖A‖ h)` (`so3EulerFlow_sign_counterexample`,
  `exp_neg_smul_crossProductMatrix_eq_rodriguesRotation`).
- `\label{SO3_A_def}` (`arXiv:2308.15349v1`, line 783): `A_i = h⁻¹ (Π_i^0 × Π_i^f)` has
  `‖A_i‖ h = ‖Π_i^0‖ ‖Π_i^f‖ sin θ_i` rather than the geodesic angle `θ_i`, missing sphere-radius
  normalization and `arccos`/`arcsin` inversion (`so3PrintedAxis_angle_counterexample`,
  `so3Geodesic_exact_reconstruction`).
- Prediction paragraph (`arXiv:2308.15349v1`, line 797): `ϕ_j = ‖A_j‖ / h` divides by `h` instead
  of multiplying via `ϕ_j = ‖A_j‖ h` as in line 772 (`so3PredictionDivH_counterexample`,
  `so3Geodesic_exact_reconstruction`).
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics Dynamics Matrix Module TauCeti
open scoped Matrix Topology

private lemma partialDeriv_coord_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with hij; · subst hij; exact partialDeriv_coord_self i x
  · exact partialDeriv_coord_of_ne hij x
private lemma sq_vecNorm3 (v : Fin 3 → ℝ) : vecNorm3 v ^ 2 = v ⬝ᵥ v := by
  rw [vecNorm3_def]; exact Real.sq_sqrt (Matrix.dotProduct_self_nonneg v)
private lemma vecNorm3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < vecNorm3 v := by
  rw [vecNorm3_def]; exact Real.sqrt_pos.mpr
    ((Matrix.dotProduct_self_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hv))
private lemma unit_dotProduct_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((vecNorm3 v)⁻¹ • v) ⬝ᵥ ((vecNorm3 v)⁻¹ • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v :=
    (Matrix.dotProduct_self_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.mp hv)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show (vecNorm3 v)⁻¹ * ((vecNorm3 v)⁻¹ * (v ⬝ᵥ v)) = (vecNorm3 v ^ 2)⁻¹ * (v ⬝ᵥ v) by ring,
    sq_vecNorm3, inv_mul_cancel₀ hpos.ne']

/-! ### 1. Rigid-Body `SO(3)` Lie–Poisson System, Sphere Casimir & Ellipsoid-Sphere Confinement -/

/-- Standard basis of `𝔰𝔬(3)` obtained by mapping `Pi.basisFun ℝ (Fin 3)` along `soThreeEquiv ℝ`. -/
def so3StdBasis : Module.Basis (Fin 3) ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).map (soThreeEquiv ℝ)
theorem so3StdBasis_def : so3StdBasis = (Pi.basisFun ℝ (Fin 3)).map (soThreeEquiv ℝ) := by rfl
@[simp, grind =] theorem so3StdBasis_apply (i : Fin 3) :
    so3StdBasis i = soThreeEquiv ℝ (Pi.single i 1) := by
  rw [so3StdBasis_def, Module.Basis.map_apply, Pi.basisFun_apply]
@[simp, grind =] theorem so3StdBasis_repr_soThreeEquiv (u : Fin 3 → ℝ) (i : Fin 3) :
    so3StdBasis.repr (soThreeEquiv ℝ u) i = u i := by simp [so3StdBasis_def]
/-- Structure constants of `𝔰𝔬(3)` in `so3StdBasis` equal `(e_a ⨯₃ e_c)_d`. -/
theorem lieStructureConstants_so3StdBasis (a c d : Fin 3) :
    lieStructureConstants so3StdBasis a c d = (Pi.single a 1 ⨯₃ Pi.single c 1) d := by
  rw [lieStructureConstants_apply, so3StdBasis_apply, so3StdBasis_apply, lie_soThreeEquiv,
    so3StdBasis_repr_soThreeEquiv]
/-- Coordinate `(-)` Lie–Poisson matrix of `𝔰𝔬(3)` in `so3StdBasis` coincides identically with
`crossProductOperatorField id`. -/
theorem minusLiePoissonMatrix_so3StdBasis :
    minusLiePoissonMatrix so3StdBasis = crossProductOperatorField id := by
  ext m a c; rw [minusLiePoissonMatrix_apply, crossProductOperatorField_apply, id_eq]
  simp only [lieStructureConstants_so3StdBasis, Fin.sum_univ_three]
  fin_cases a <;> fin_cases c <;> simp [crossProductMatrix_apply]

/-- Squared-norm sphere Casimir `C(Π) = Π ⬝ᵥ Π = ‖Π‖²` on `𝔰𝔬(3)* ≃ ℝ³`. -/
def rigidBodySphereCasimir (m : Fin 3 → ℝ) : ℝ := m ⬝ᵥ m
theorem rigidBodySphereCasimir_def : rigidBodySphereCasimir = fun m ↦ m ⬝ᵥ m := by rfl
@[simp, grind =] theorem rigidBodySphereCasimir_apply (m : Fin 3 → ℝ) :
    rigidBodySphereCasimir m = m ⬝ᵥ m := by rfl
/-- `rigidBodySphereCasimir` is twice the half-norm-squared `Dynamics.rigidBodyCasimir`. -/
theorem rigidBodySphereCasimir_eq_two_mul_rigidBodyCasimir (m : Fin 3 → ℝ) :
    rigidBodySphereCasimir m = 2 * rigidBodyCasimir m := by
  rw [rigidBodySphereCasimir_apply, rigidBodyCasimir_def]; simp [dotProduct, Fin.sum_univ_three]
  ring
/-- Differentiability of `rigidBodySphereCasimir`. -/
theorem differentiable_rigidBodySphereCasimir : Differentiable ℝ rigidBodySphereCasimir := by
  rw [funext rigidBodySphereCasimir_eq_two_mul_rigidBodyCasimir]
  exact (contDiff_rigidBodyCasimir.differentiable (by decide)).const_mul 2
/-- Coordinate gradient of `rigidBodySphereCasimir` equals `2 • m`. -/
@[simp] theorem grad_rigidBodySphereCasimir (m : Fin 3 → ℝ) :
    grad rigidBodySphereCasimir m = (2 : ℝ) • m := by
  rw [funext rigidBodySphereCasimir_eq_two_mul_rigidBodyCasimir, grad_const_smul,
    grad_rigidBodyCasimir, rigidBodyKernelField_def]
/-- `rigidBodySphereCasimir` (`C(Π) = ‖Π‖²`) is a Casimir invariant of
`crossProductOperatorField id`. -/
theorem isCasimirInvariant_rigidBodySphereCasimir :
    IsCasimirInvariant (crossProductOperatorField id) rigidBodySphereCasimir := by
  refine (isSkewSymmetricOperatorField_crossProductOperatorField
    id).isCasimirInvariant_of_grad_isKernelField fun m ↦ ?_
  rw [grad_rigidBodySphereCasimir, crossProductOperatorField_apply, id_eq, Matrix.mulVec_smul,
    crossProductMatrix_mulVec_self, smul_zero]
/-- **Ellipsoid-Sphere Trajectory Confinement**: for symmetric inertia `I` (`Iᵀ = I`), every
trajectory `m : ℝ → Fin 3 → ℝ` of `m'(t) = -((I⁻¹ *ᵥ m t) ⨯₃ m t)` conserves both
`rigidBodyMomentumHamiltonian I` and `rigidBodySphereCasimir`. -/
theorem rigidBody_conserves_energy_and_sphereCasimir {I : Matrix (Fin 3) (Fin 3) ℝ}
    (hIsym : Iᵀ = I) {m : ℝ → Fin 3 → ℝ}
    (hm : ∀ t : ℝ, HasDerivAt m (-((I⁻¹ *ᵥ m t) ⨯₃ m t)) t) (t : ℝ) :
    rigidBodyMomentumHamiltonian I (m t) = rigidBodyMomentumHamiltonian I (m 0) ∧
      rigidBodySphereCasimir (m t) = rigidBodySphereCasimir (m 0) := by
  have hHdiff : Differentiable ℝ (rigidBodyMomentumHamiltonian I) := fun x ↦ by
    rw [funext (rigidBodyMomentumHamiltonian_apply I)]
    exact (DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun i (y : Fin 3 → ℝ) ↦ y i * ∑ j : Fin 3, I⁻¹ i j * y j) fun i _ ↦
        (differentiableAt_apply i x).fun_mul (DifferentiableAt.fun_sum fun j _ ↦
          (differentiableAt_apply j x).const_mul (I⁻¹ i j))).const_mul (1 / 2)
  have hode : ∀ s : ℝ, HasDerivAt m (noncanonicalHamiltonianVec (crossProductOperatorField id)
      (rigidBodyMomentumHamiltonian I) (m s)) s := fun s ↦ by
    rw [rigidBody_noncanonicalBracket_and_isPoisson.2.1, grad_rigidBodyMomentumHamiltonian hIsym]
    exact hm s
  exact ⟨(isSkewSymmetricOperatorField_crossProductOperatorField id).hamiltonian_eq_of_hasDerivAt
      hHdiff hode t,
    isCasimirInvariant_rigidBodySphereCasimir.eq_of_hasDerivAt
      differentiable_rigidBodySphereCasimir hode t⟩

/-! ### 2. Linear & Scalar-Projection Test Hamiltonians and Rodrigues `SO(3)` Flows -/

/-- Linear momentum test Hamiltonian `H_A(Π) = A ⬝ᵥ Π` on `𝔰𝔬(3)* ≃ ℝ³`. -/
def so3LinearHamiltonian (A m : Fin 3 → ℝ) : ℝ := A ⬝ᵥ m
theorem so3LinearHamiltonian_def (A : Fin 3 → ℝ) :
    so3LinearHamiltonian A = fun m ↦ A ⬝ᵥ m := by rfl
@[simp, grind =] theorem so3LinearHamiltonian_apply (A m : Fin 3 → ℝ) :
    so3LinearHamiltonian A m = A ⬝ᵥ m := by rfl
/-- Differentiability of `so3LinearHamiltonian A`. -/
theorem differentiable_so3LinearHamiltonian (A : Fin 3 → ℝ) :
    Differentiable ℝ (so3LinearHamiltonian A) := fun m ↦ by
  rw [so3LinearHamiltonian_def]
  exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i m).const_mul (A i)
/-- Coordinate gradient of `so3LinearHamiltonian A` is constant equal to `A`. -/
@[simp] theorem grad_so3LinearHamiltonian (A m : Fin 3 → ℝ) :
    grad (so3LinearHamiltonian A) m = A := by
  ext i; rw [grad_apply, so3LinearHamiltonian_def]
  change partialDeriv i (fun y : Fin 3 → ℝ ↦ ∑ j : Fin 3, A j * y j) m = A i
  rw [partialDeriv_finset_sum Finset.univ (f := fun j (y : Fin 3 → ℝ) ↦ A j * y j) i
    fun j _ ↦ (differentiableAt_apply j m).const_mul (A j)]
  simp only [partialDeriv_const_mul, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Nonlinear scalar-projection test Hamiltonian `H_{f, A}(Π) = f(A ⬝ᵥ Π)` on `𝔰𝔬(3)* ≃ ℝ³`. -/
def so3ScalarProjHamiltonian (f : ℝ → ℝ) (A m : Fin 3 → ℝ) : ℝ := f (A ⬝ᵥ m)
theorem so3ScalarProjHamiltonian_def (f : ℝ → ℝ) (A : Fin 3 → ℝ) :
    so3ScalarProjHamiltonian f A = fun m ↦ f (A ⬝ᵥ m) := by rfl
@[simp, grind =] theorem so3ScalarProjHamiltonian_apply (f : ℝ → ℝ) (A m : Fin 3 → ℝ) :
    so3ScalarProjHamiltonian f A m = f (A ⬝ᵥ m) := by rfl
/-- Coordinate gradient of `so3ScalarProjHamiltonian f A` equals `f'(A ⬝ᵥ m) • A`. -/
theorem grad_so3ScalarProjHamiltonian {f : ℝ → ℝ} (A m : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f (A ⬝ᵥ m)) :
    grad (so3ScalarProjHamiltonian f A) m = deriv f (A ⬝ᵥ m) • A := by
  have hf' : DifferentiableAt ℝ f (so3LinearHamiltonian A m) := hf
  ext i; have hsingle : ∀ v : Fin 3 → ℝ, v ⬝ᵥ Pi.single i (1 : ℝ) = v i := fun v ↦ by simp
  rw [← hsingle (grad (so3ScalarProjHamiltonian f A) m), ← fderiv_apply_eq_dotProduct_grad,
    show so3ScalarProjHamiltonian f A = f ∘ so3LinearHamiltonian A from rfl,
    fderiv_comp m hf' (differentiable_so3LinearHamiltonian A m), ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_dotProduct_grad, grad_so3LinearHamiltonian, hsingle, so3LinearHamiltonian_apply,
    hf.hasDerivAt.hasFDerivAt.fderiv]; simp [mul_comm]
/-- Lie–Poisson Hamiltonian vector field of `so3LinearHamiltonian A` equals `-(A ⨯₃ m)`. -/
@[simp] theorem noncanonicalHamiltonianVec_so3LinearHamiltonian (A m : Fin 3 → ℝ) :
    noncanonicalHamiltonianVec (crossProductOperatorField id) (so3LinearHamiltonian A) m =
      -(A ⨯₃ m) := by
  rw [rigidBody_noncanonicalBracket_and_isPoisson.2.1, grad_so3LinearHamiltonian]
/-- Lie–Poisson Hamiltonian vector field of `so3ScalarProjHamiltonian f A` equals
`-(f'(A ⬝ᵥ m) • (A ⨯₃ m))`, scaling `A` by `f'(A ⬝ᵥ m)`. -/
theorem noncanonicalHamiltonianVec_so3ScalarProjHamiltonian {f : ℝ → ℝ} (A m : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ f (A ⬝ᵥ m)) :
    noncanonicalHamiltonianVec (crossProductOperatorField id) (so3ScalarProjHamiltonian f A) m =
      -(deriv f (A ⬝ᵥ m) • (A ⨯₃ m)) := by
  rw [rigidBody_noncanonicalBracket_and_isPoisson.2.1, grad_so3ScalarProjHamiltonian A m hf,
    map_smul, LinearMap.smul_apply]
/-- Along any trajectory `m : ℝ → Fin 3 → ℝ` of `so3ScalarProjHamiltonian f A`, both `A ⬝ᵥ m` and
`rigidBodySphereCasimir` are conserved, and `m t` reduces to the constant-rate exponential rotation
`NormedSpace.exp ((-(t * deriv f (A ⬝ᵥ m 0))) • crossProductMatrix ℝ A) *ᵥ m 0`. -/
theorem so3ScalarProjHamiltonian_trajectory_conserves_and_eq_exp {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (A : Fin 3 → ℝ) {m : ℝ → Fin 3 → ℝ}
    (hm : ∀ t : ℝ, HasDerivAt m (noncanonicalHamiltonianVec (crossProductOperatorField id)
      (so3ScalarProjHamiltonian f A) (m t)) t) (t : ℝ) :
    A ⬝ᵥ m t = A ⬝ᵥ m 0 ∧ rigidBodySphereCasimir (m t) = rigidBodySphereCasimir (m 0) ∧
      m t = NormedSpace.exp ((-(t * deriv f (A ⬝ᵥ m 0))) • crossProductMatrix ℝ A) *ᵥ m 0 := by
  have hproj_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ A ⬝ᵥ m r) 0 s := fun s ↦ by
    have hd := hasDerivAt_dotProduct (hasDerivAt_const s A) (hm s)
    rwa [noncanonicalHamiltonianVec_so3ScalarProjHamiltonian A (m s) (hf (A ⬝ᵥ m s)),
      zero_dotProduct, zero_add, dotProduct_neg, dotProduct_smul, dot_self_cross, smul_zero,
      neg_zero] at hd
  have hproj_const : ∀ s : ℝ, A ⬝ᵥ m s = A ⬝ᵥ m 0 := fun s ↦
    is_const_of_deriv_eq_zero (fun r ↦ (hproj_deriv r).differentiableAt)
      (fun r ↦ (hproj_deriv r).deriv) s 0
  have hcas : rigidBodySphereCasimir (m t) = rigidBodySphereCasimir (m 0) :=
    isCasimirInvariant_rigidBodySphereCasimir.eq_of_hasDerivAt
      differentiable_rigidBodySphereCasimir hm t
  set c₀ := deriv f (A ⬝ᵥ m 0)
  have hcross_ode : ∀ s : ℝ, HasDerivAt m (((-c₀) • A) ⨯₃ m s) s := fun s ↦
    (hm s).congr_deriv (by
      rw [noncanonicalHamiltonianVec_so3ScalarProjHamiltonian A (m s) (hf (A ⬝ᵥ m s)),
        hproj_const s, map_smul, LinearMap.smul_apply, neg_smul])
  have hexp := eq_exp_mulVec_of_hasDerivAt_cross hcross_ode t
  rw [map_smul (crossProductMatrix ℝ), smul_smul, mul_neg] at hexp
  exact ⟨hproj_const t, hcas, hexp⟩
/-- Anisotropic-inertia non-conservation witness: for `I = diag(1, 2, 3)`, there exist
`A, m₀ : Fin 3 → ℝ` such that `-((I⁻¹ *ᵥ m₀) ⨯₃ m₀)` has nonzero projection along `A`. -/
theorem rigidBody_axis_proj_not_conserved_witness :
    let I : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    ∃ A m₀ : Fin 3 → ℝ, A ⬝ᵥ (-((I⁻¹ *ᵥ m₀) ⨯₃ m₀)) ≠ 0 ∧
      noncanonicalBracket (crossProductOperatorField id) (so3LinearHamiltonian A)
        (rigidBodyMomentumHamiltonian I) m₀ ≠ 0 := by
  intro I; have hIsym : Iᵀ = I := Matrix.diagonal_transpose _
  have hIinv : I⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 3] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Matrix.diagonal])
  have hm : I⁻¹ *ᵥ (![1, 1, 0] : Fin 3 → ℝ) = ![1, 1 / 2, 0] := by
    ext i; fin_cases i <;> simp [hIinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcross : (![1, 1 / 2, 0] : Fin 3 → ℝ) ⨯₃ ![1, 1, 0] = ![0, 0, 1 / 2] := by
    ext i; fin_cases i <;> simp; norm_num
  have hne : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (-((I⁻¹ *ᵥ ![1, 1, 0]) ⨯₃ ![1, 1, 0])) ≠ 0 := by
    rw [hm, hcross]; simp [dotProduct, Fin.sum_univ_three]
  refine ⟨![0, 0, 1], ![1, 1, 0], hne, ?_⟩
  rwa [noncanonicalBracket_apply, ← noncanonicalHamiltonianVec_def,
    rigidBody_noncanonicalBracket_and_isPoisson.2.1, grad_so3LinearHamiltonian,
    grad_rigidBodyMomentumHamiltonian hIsym]

/-- Right-hand rotation matrix `R(n, φ) = exp(φ n^)` on `ℝ³`. -/
def rodriguesRotation (n : Fin 3 → ℝ) (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (φ • crossProductMatrix ℝ n)
theorem rodriguesRotation_def (n : Fin 3 → ℝ) (φ : ℝ) :
    rodriguesRotation n φ = NormedSpace.exp (φ • crossProductMatrix ℝ n) := by rfl
@[simp, grind =] theorem rodriguesRotation_apply (n : Fin 3 → ℝ) (φ : ℝ) (i j : Fin 3) :
    rodriguesRotation n φ i j = NormedSpace.exp (φ • crossProductMatrix ℝ n) i j := by rfl
/-- Every `rodriguesRotation n φ` belongs to `SO(3)`. -/
theorem rodriguesRotation_mem_specialOrthogonalGroup (n : Fin 3 → ℝ) (φ : ℝ) :
    rodriguesRotation n φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  exp_crossProductMatrix_mem_specialOrthogonalGroup φ n
/-- Transpose inversion `(R(n, φ))ᵀ = R(-n, φ) = R(n, -φ)` of `rodriguesRotation`. -/
theorem rodriguesRotation_transpose_eq_neg_axis (n : Fin 3 → ℝ) (φ : ℝ) :
    (rodriguesRotation n φ)ᵀ = rodriguesRotation (-n) φ ∧
      rodriguesRotation (-n) φ = rodriguesRotation n (-φ) := by
  have hneg : φ • crossProductMatrix ℝ (-n) = (-φ) • crossProductMatrix ℝ n := by
    rw [map_neg, smul_neg, neg_smul]
  have hSO := rodriguesRotation_mem_specialOrthogonalGroup n φ
  have hmul : rodriguesRotation n φ * rodriguesRotation n (-φ) = 1 := by
    rw [rodriguesRotation_def, rodriguesRotation_def, ← Matrix.exp_add_of_commute _ _
      (Commute.refl (crossProductMatrix ℝ n) |>.smul_left φ |>.smul_right (-φ)), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hRt : (rodriguesRotation n φ)ᵀ = rodriguesRotation n (-φ) := by
    calc (rodriguesRotation n φ)ᵀ
        = (rodriguesRotation n φ)ᵀ * (rodriguesRotation n φ * rodriguesRotation n (-φ)) := by
            rw [hmul, Matrix.mul_one]
      _ = ((rodriguesRotation n φ)ᵀ * rodriguesRotation n φ) * rodriguesRotation n (-φ) := by
            rw [Matrix.mul_assoc]
      _ = rodriguesRotation n (-φ) := by
            rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hSO.1, Matrix.one_mul]
  exact ⟨hRt.trans (congrArg NormedSpace.exp hneg.symm), congrArg NormedSpace.exp hneg⟩
/-- Closed-form matrix Rodrigues formula `R(n, φ) = I + sin φ n^ + (1 - cos φ) (n^)²` for unit `n`.
-/
theorem rodriguesRotation_eq_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) :
    rodriguesRotation n φ = 1 + Real.sin φ • crossProductMatrix ℝ n +
      (1 - Real.cos φ) • (crossProductMatrix ℝ n * crossProductMatrix ℝ n) := by
  let K := crossProductMatrix ℝ n
  have hK3 : K * K * K = -K := Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
    simp only [K, Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      crossProductMatrix_mulVec]
    rw [cross_cross_eq_smul_sub_smul' n n (n ⨯₃ v), dot_self_cross, zero_smul, hn, one_smul,
      zero_sub])
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ 1 + Real.sin s • K + (1 - Real.cos s) • (K * K)
  have hM_deriv : ∀ t ∈ (Set.univ : Set ℝ), ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ M s i j) ((M t * K) i j) t := fun t _ i j ↦ by
    have hc : HasDerivAt (fun s ↦ 1 - Real.cos s) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by simp)
    refine (((hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
      ((Real.hasDerivAt_sin t).mul_const (K i j))).fun_add
      (hc.mul_const ((K * K) i j))).congr_deriv ?_
    have hMK : M t * K = Real.cos t • K + Real.sin t • (K * K) := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, hK3,
        smul_neg, sub_smul, one_smul]; abel
    rw [hMK]; simp [Matrix.add_apply, Matrix.smul_apply]
  have heq := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hM_deriv φ (Set.mem_univ φ)
  rw [show M 0 = 1 by simp [M], sub_zero, Matrix.one_mul] at heq; exact heq.symm
/-- Closed-form Rodrigues vector rotation formula for unit `n` (`n ⬝ᵥ n = 1`). -/
theorem rodriguesRotation_mulVec_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ)
    (v : Fin 3 → ℝ) : rodriguesRotation n φ *ᵥ v =
      Real.cos φ • v + Real.sin φ • (n ⨯₃ v) + (1 - Real.cos φ) • ((n ⬝ᵥ v) • n) := by
  rw [rodriguesRotation_eq_of_unit hn φ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, crossProductMatrix_mulVec,
    crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul' n n v, hn, one_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Every `rodriguesRotation n φ` induces an exact coordinate Poisson map for
`crossProductOperatorField id`. -/
theorem isPoissonMap_rodriguesRotation (n : Fin 3 → ℝ) (φ : ℝ) :
    IsPoissonMap (crossProductOperatorField id) (crossProductOperatorField id)
      (fun m ↦ rodriguesRotation n φ *ᵥ m) := by
  let R := rodriguesRotation n φ; have hSO := rodriguesRotation_mem_specialOrthogonalGroup n φ
  have hd : Differentiable ℝ (fun m : Fin 3 → ℝ ↦ R *ᵥ m) := fun m ↦
    differentiableAt_pi.mpr fun i ↦ DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun j (y : Fin 3 → ℝ) ↦ R i j * y j) fun j _ ↦
        (differentiableAt_apply j m).const_mul (R i j)
  have hJ : ∀ m : Fin 3 → ℝ, coordJacobianMatrix (fun y ↦ R *ᵥ y) m = R := fun m ↦ by
    ext i j; rw [coordJacobianMatrix_apply, show (fun y : Fin 3 → ℝ ↦ (R *ᵥ y) i) =
        fun y ↦ ∑ k : Fin 3, R i k * y k from rfl,
      partialDeriv_finset_sum Finset.univ (f := fun k y ↦ R i k * y k) j
        fun k _ ↦ (differentiableAt_apply k m).const_mul (R i k)]
    simp only [partialDeriv_const_mul, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine (isPoissonMap_iff_coordJacobianMatrix hd).mpr fun m ↦ ?_
  rw [hJ m, crossProductOperatorField_apply, crossProductOperatorField_apply, id_eq, id_eq]
  exact crossProductMatrix_conj_of_mem_specialOrthogonalGroup hSO m
/-- Every `rodriguesRotation n φ` preserves `rigidBodySphereCasimir` identically. -/
theorem rodriguesRotation_preserves_sphereCasimir (n : Fin 3 → ℝ) (φ : ℝ) (m : Fin 3 → ℝ) :
    rigidBodySphereCasimir (rodriguesRotation n φ *ᵥ m) = rigidBodySphereCasimir m := by
  have hO := (rodriguesRotation_mem_specialOrthogonalGroup n φ).1
  rw [rigidBodySphereCasimir_apply, rigidBodySphereCasimir_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hO,
    Matrix.one_mulVec]
/-- Identification of `rodriguesRotation n φ *ᵥ m` with `so3RightCoadjoint ⟨R(n, φ), _⟩⁻¹ m`. -/
theorem so3RightCoadjoint_inv_rodriguesRotation (n : Fin 3 → ℝ) (φ : ℝ) (m : Fin 3 → ℝ) :
    so3RightCoadjoint ⟨rodriguesRotation n φ,
      rodriguesRotation_mem_specialOrthogonalGroup n φ⟩⁻¹ m = rodriguesRotation n φ *ᵥ m :=
  so3RightCoadjoint_inv_apply _ m
/-- Normalization identity `R(‖A‖⁻¹ • A, ‖A‖ * h) = R(A, h)` valid for all `A` (including `0`). -/
theorem rodriguesRotation_unitAxis_mul_eq (A : Fin 3 → ℝ) (h : ℝ) :
    rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) = rodriguesRotation A h := by
  by_cases hA : A = 0
  · subst hA; rw [rodriguesRotation_def, rodriguesRotation_def, vecNorm3_def, zero_dotProduct,
      Real.sqrt_zero, zero_mul, zero_smul, map_zero, smul_zero]
  · have hn : vecNorm3 A ≠ 0 := (vecNorm3_pos_of_ne_zero hA).ne'
    rw [rodriguesRotation_def, rodriguesRotation_def, map_smul, smul_smul]; congr 2; field_simp [hn]
/-- Exact relation between `exp((-h) • A^)` and `rodriguesRotation` for `A ≠ 0`:
`exp((-h) • A^) = R(-(‖A‖⁻¹ • A), ‖A‖ * h) = (R(‖A‖⁻¹ • A, ‖A‖ * h))ᵀ`. -/
theorem exp_neg_smul_crossProductMatrix_eq_rodriguesRotation {A : Fin 3 → ℝ} (hA : A ≠ 0)
    (h : ℝ) :
    NormedSpace.exp ((-h) • crossProductMatrix ℝ A) =
        rodriguesRotation (-(vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) ∧
      rodriguesRotation (-(vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) =
        (rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h))ᵀ := by
  have hn : vecNorm3 A ≠ 0 := (vecNorm3_pos_of_ne_zero hA).ne'
  refine ⟨by rw [rodriguesRotation_def, neg_smul (vecNorm3 A)⁻¹, map_neg, map_smul, smul_neg,
    smul_smul, ← neg_smul]; congr 2; field_simp [hn], ?_⟩
  rw [(rodriguesRotation_transpose_eq_neg_axis ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h)).1, neg_smul]

/-! ### 3. Data Preparation, Source Discrepancies, Sphere Geodesic Reconstruction & LPNets -/

/-- Unnormalized cross-product axis vector `A_i = h⁻¹ • (Π_i^0 ⨯₃ Π_i^f)`. -/
def so3PrintedAxis (h : ℝ) (m₀ mf : Fin 3 → ℝ) : Fin 3 → ℝ := h⁻¹ • (m₀ ⨯₃ mf)
theorem so3PrintedAxis_def (h : ℝ) : so3PrintedAxis h = fun m₀ mf ↦ h⁻¹ • (m₀ ⨯₃ mf) := by rfl
@[simp, grind =] theorem so3PrintedAxis_apply (h : ℝ) (m₀ mf : Fin 3 → ℝ) :
    so3PrintedAxis h m₀ mf = h⁻¹ • (m₀ ⨯₃ mf) := by rfl
/-- Unit sphere-geodesic rotation axis `n(m₀, mf) = ‖m₀ ⨯₃ mf‖⁻¹ • (m₀ ⨯₃ mf)`. -/
def so3GeodesicAxis (m₀ mf : Fin 3 → ℝ) : Fin 3 → ℝ := (vecNorm3 (m₀ ⨯₃ mf))⁻¹ • (m₀ ⨯₃ mf)
theorem so3GeodesicAxis_def :
    so3GeodesicAxis = fun m₀ mf ↦ (vecNorm3 (m₀ ⨯₃ mf))⁻¹ • (m₀ ⨯₃ mf) := by rfl
@[simp, grind =] theorem so3GeodesicAxis_apply (m₀ mf : Fin 3 → ℝ) :
    so3GeodesicAxis m₀ mf = (vecNorm3 (m₀ ⨯₃ mf))⁻¹ • (m₀ ⨯₃ mf) := by rfl
/-- Sphere-geodesic rotation angle `θ(m₀, mf) = arccos((m₀ ⬝ᵥ mf) / (‖m₀‖ ‖mf‖)) ∈ [0, π]`. -/
def so3GeodesicAngle (m₀ mf : Fin 3 → ℝ) : ℝ :=
  Real.arccos ((m₀ ⬝ᵥ mf) / (vecNorm3 m₀ * vecNorm3 mf))
theorem so3GeodesicAngle_def : so3GeodesicAngle =
    fun m₀ mf ↦ Real.arccos ((m₀ ⬝ᵥ mf) / (vecNorm3 m₀ * vecNorm3 mf)) := by rfl
@[simp, grind =] theorem so3GeodesicAngle_apply (m₀ mf : Fin 3 → ℝ) :
    so3GeodesicAngle m₀ mf = Real.arccos ((m₀ ⬝ᵥ mf) / (vecNorm3 m₀ * vecNorm3 mf)) := by rfl
/-- Repaired geodesic generator `A(h, m₀, mf) = (θ(m₀, mf) / h) • n(m₀, mf)`. -/
def so3RepairedGenerator (h : ℝ) (m₀ mf : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (so3GeodesicAngle m₀ mf / h) • so3GeodesicAxis m₀ mf
theorem so3RepairedGenerator_def (h : ℝ) : so3RepairedGenerator h =
    fun m₀ mf ↦ (so3GeodesicAngle m₀ mf / h) • so3GeodesicAxis m₀ mf := by rfl
@[simp, grind =] theorem so3RepairedGenerator_apply (h : ℝ) (m₀ mf : Fin 3 → ℝ) :
    so3RepairedGenerator h m₀ mf = (so3GeodesicAngle m₀ mf / h) • so3GeodesicAxis m₀ mf := by rfl

/-- **Unnormalized Cross-Product Angle Counterexample**: on the sphere `C(m) = 2`
(`m₀ = ![1, 1, 0]`, `mf = ![-1, 1, 0]`, `h = 1 / 10`), `A = so3PrintedAxis h m₀ mf` produces
`‖A‖ * h = 2 ≠ π / 2` and `R(‖A‖⁻¹ • A, ‖A‖ * h) *ᵥ m₀ ≠ mf`. -/
theorem so3PrintedAxis_angle_counterexample :
    let m₀ : Fin 3 → ℝ := ![1, 1, 0]; let mf : Fin 3 → ℝ := ![-1, 1, 0]; let h : ℝ := 1 / 10
    let A := so3PrintedAxis h m₀ mf
    rigidBodySphereCasimir m₀ = 2 ∧ rigidBodySphereCasimir mf = 2 ∧ m₀ ⨯₃ mf ≠ 0 ∧
      vecNorm3 A * h = 2 ∧ vecNorm3 A * h ≠ Real.pi / 2 ∧
      rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) *ᵥ m₀ ≠ mf := by
  intro m₀ mf h A
  have hc : m₀ ⨯₃ mf = ![0, 0, 2] := by ext i; fin_cases i <;> simp [m₀, mf]; norm_num
  have hA : A = ![0, 0, 20] := by
    change so3PrintedAxis h m₀ mf = _; rw [so3PrintedAxis_apply, hc]
    ext i; fin_cases i <;> simp [h]; norm_num
  have hnA : vecNorm3 A = 20 := by
    rw [hA, vecNorm3_def, show (![0, 0, 20] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 20] = (20 : ℝ) ^ 2 by
      simp [dotProduct, Fin.sum_univ_three]; norm_num, Real.sqrt_sq (by norm_num)]
  have hAh : vecNorm3 A * h = 2 := by rw [hnA]; norm_num [h]
  have hunit : (vecNorm3 A)⁻¹ • A = ![0, 0, 1] := by rw [hnA, hA]; ext i; fin_cases i <;> simp
  have hcm : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ m₀ = ![-1, 1, 0] := by ext i; fin_cases i <;> simp [m₀]
  refine ⟨by simp [m₀, dotProduct, Fin.sum_univ_three]; norm_num,
    by simp [mf, dotProduct, Fin.sum_univ_three]; norm_num, ?_, hAh, ?_, ?_⟩
  · rw [hc]; intro h0; have h2 := congrFun h0 2; norm_num at h2
  · rw [hAh]; linarith [Real.pi_lt_four]
  · rw [hunit, hAh, rodriguesRotation_mulVec_of_unit (by simp [dotProduct, Fin.sum_univ_three]),
      hcm]
    intro heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [m₀, mf, dotProduct, Fin.sum_univ_three] at h0 h1
    have hcos_lt : Real.cos 2 < Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by norm_num, Real.two_le_pi⟩ (by linarith [Real.pi_lt_four])
    rw [Real.cos_pi_div_two] at hcos_lt; linarith
/-- **Divided-Step Angle Counterexample (`‖A‖ / h` vs `‖A‖ * h`)**: for `m₀ = ![1, 0, 0]`,
`mf = ![0, 1, 0]`, `h = 1 / 10`, and `A = so3RepairedGenerator h m₀ mf`, `‖A‖ / h = 50 π ≠ π / 2`
fixes `m₀`, whereas `‖A‖ * h = π / 2` maps `m₀` to `mf`. -/
theorem so3PredictionDivH_counterexample :
    let m₀ : Fin 3 → ℝ := ![1, 0, 0]; let mf : Fin 3 → ℝ := ![0, 1, 0]; let h : ℝ := 1 / 10
    let A := so3RepairedGenerator h m₀ mf
    vecNorm3 A / h = 100 * (Real.pi / 2) ∧ vecNorm3 A / h ≠ Real.pi / 2 ∧
      rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A / h) *ᵥ m₀ = m₀ ∧
      rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A / h) *ᵥ m₀ ≠ mf ∧
      vecNorm3 A * h = Real.pi / 2 ∧
      rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) *ᵥ m₀ = mf := by
  intro m₀ mf h A
  have hc : m₀ ⨯₃ mf = ![0, 0, 1] := by ext i; fin_cases i <;> simp [m₀, mf]
  have hn1 : vecNorm3 (m₀ ⨯₃ mf) = 1 := by
    rw [hc, vecNorm3_def]; simp [dotProduct, Fin.sum_univ_three]
  have haxis : so3GeodesicAxis m₀ mf = ![0, 0, 1] := by
    rw [so3GeodesicAxis_apply, hn1, inv_one, one_smul, hc]
  have hang : so3GeodesicAngle m₀ mf = Real.pi / 2 := by
    rw [so3GeodesicAngle_apply, show m₀ ⬝ᵥ mf = 0 by simp [m₀, mf, dotProduct, Fin.sum_univ_three],
      zero_div, Real.arccos_zero]
  have hA : A = (5 * Real.pi) • ![0, 0, 1] := by
    change so3RepairedGenerator h m₀ mf = _
    rw [so3RepairedGenerator_apply, hang, haxis]; congr 1; norm_num [h]; ring
  have h5pi : 0 < 5 * Real.pi := by positivity
  have hnA : vecNorm3 A = 5 * Real.pi := by
    rw [hA, vecNorm3_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 by simp [dotProduct, Fin.sum_univ_three],
      mul_one, ← sq, Real.sqrt_sq h5pi.le]
  have hunit : (vecNorm3 A)⁻¹ • A = ![0, 0, 1] := by
    rw [hnA, hA, smul_smul, inv_mul_cancel₀ h5pi.ne', one_smul]
  have hdiv : vecNorm3 A / h = 100 * (Real.pi / 2) := by rw [hnA]; norm_num [h]; ring
  have hmul : vecNorm3 A * h = Real.pi / 2 := by rw [hnA]; norm_num [h]; ring
  have hcos50 : Real.cos (100 * (Real.pi / 2)) = 1 := by
    rw [show (100 : ℝ) * (Real.pi / 2) = (25 : ℕ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi 25
  have hsin50 : Real.sin (100 * (Real.pi / 2)) = 0 := by
    rw [show (100 : ℝ) * (Real.pi / 2) = (50 : ℕ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 50
  have hrot_div : rodriguesRotation ![0, 0, 1] (100 * (Real.pi / 2)) *ᵥ m₀ = m₀ := by
    rw [rodriguesRotation_mulVec_of_unit (by simp [dotProduct, Fin.sum_univ_three]), hcos50, hsin50]
    simp
  have hrot_mul : rodriguesRotation ![0, 0, 1] (Real.pi / 2) *ᵥ m₀ = mf := by
    rw [rodriguesRotation_mulVec_of_unit (by simp [dotProduct, Fin.sum_univ_three]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; fin_cases i <;> simp [m₀, mf, dotProduct, Fin.sum_univ_three]
  refine ⟨hdiv, by rw [hdiv]; linarith [Real.pi_pos], by rw [hunit, hdiv, hrot_div], ?_, hmul,
    by rw [hunit, hmul, hrot_mul]⟩
  rw [hunit, hdiv, hrot_div]; intro heq; have h0 := congrFun heq 0; simp [m₀, mf] at h0
/-- **Linear Rigid-Body Flow Sign Counterexample**: for `A = ![0, 0, 1]`, `m₀ = ![1, 0, 0]`, and
`h = π / 2`, `exp((-h) • A^) *ᵥ m₀ = ![0, -1, 0] = R(-A, h) *ᵥ m₀`, which differs from
`R(A, h) *ᵥ m₀ = ![0, 1, 0]`. -/
theorem so3EulerFlow_sign_counterexample :
    let A : Fin 3 → ℝ := ![0, 0, 1]; let m₀ : Fin 3 → ℝ := ![1, 0, 0]; let h : ℝ := Real.pi / 2
    NormedSpace.exp ((-h) • crossProductMatrix ℝ A) *ᵥ m₀ = ![0, -1, 0] ∧
      rodriguesRotation (-A) h *ᵥ m₀ = ![0, -1, 0] ∧
      rodriguesRotation A h *ᵥ m₀ = ![0, 1, 0] ∧
      NormedSpace.exp ((-h) • crossProductMatrix ℝ A) *ᵥ m₀ ≠ rodriguesRotation A h *ᵥ m₀ := by
  intro A m₀ h
  have hexp_eq : NormedSpace.exp ((-h) • crossProductMatrix ℝ A) = rodriguesRotation (-A) h := by
    rw [rodriguesRotation_def, map_neg, smul_neg, neg_smul]
  have hneg : rodriguesRotation (-A) h *ᵥ m₀ = ![0, -1, 0] := by
    rw [rodriguesRotation_mulVec_of_unit (by simp [A, dotProduct, Fin.sum_univ_three]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; fin_cases i <;> simp [A, m₀, dotProduct, Fin.sum_univ_three]
  have hpos : rodriguesRotation A h *ᵥ m₀ = ![0, 1, 0] := by
    rw [rodriguesRotation_mulVec_of_unit (by simp [A, dotProduct, Fin.sum_univ_three]),
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i; fin_cases i <;> simp [A, m₀, dotProduct, Fin.sum_univ_three]
  refine ⟨by rw [hexp_eq, hneg], hneg, hpos, ?_⟩
  rw [hexp_eq, hneg, hpos]; intro heq; have h1 := congrFun heq 1; norm_num at h1

/-- **Repaired Exact Sphere Geodesic Reconstruction**: for any non-collinear pair `m₀, mf` on the
same momentum sphere (`rigidBodySphereCasimir m₀ = rigidBodySphereCasimir mf`, `m₀ ⨯₃ mf ≠ 0`) and
any `0 < h`, `so3GeodesicAxis m₀ mf` is unit-norm and orthogonal to `m₀` and `mf`,
`so3GeodesicAngle m₀ mf ∈ (0, π)`, `R(n, θ) *ᵥ m₀ = mf`, and `A := so3RepairedGenerator h m₀ mf`
reconstructs `mf` via both `R(‖A‖⁻¹ • A, ‖A‖ * h) *ᵥ m₀ = mf` and `exp((-h) • (-A)^) *ᵥ m₀ = mf`. -/
theorem so3Geodesic_exact_reconstruction {m₀ mf : Fin 3 → ℝ}
    (hsphere : rigidBodySphereCasimir m₀ = rigidBodySphereCasimir mf)
    (hcross : m₀ ⨯₃ mf ≠ 0) {h : ℝ} (hh : 0 < h) :
    let n := so3GeodesicAxis m₀ mf; let θ := so3GeodesicAngle m₀ mf
    let A := so3RepairedGenerator h m₀ mf
    n ⬝ᵥ n = 1 ∧ n ⬝ᵥ m₀ = 0 ∧ n ⬝ᵥ mf = 0 ∧ (0 < θ ∧ θ < Real.pi) ∧
      rodriguesRotation n θ *ᵥ m₀ = mf ∧
      rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) *ᵥ m₀ = mf ∧
      NormedSpace.exp ((-h) • crossProductMatrix ℝ (-A)) *ᵥ m₀ = mf := by
  intro n θ A; have hm0_ne : m₀ ≠ 0 := fun h0 ↦ hcross (by simp [h0])
  have hm0_pos : 0 < m₀ ⬝ᵥ m₀ :=
    (Matrix.dotProduct_self_nonneg m₀).lt_of_ne' (mt dotProduct_self_eq_zero.mp hm0_ne)
  have hm_eq : m₀ ⬝ᵥ m₀ = mf ⬝ᵥ mf := hsphere
  have hnorm_prod : vecNorm3 m₀ * vecNorm3 mf = m₀ ⬝ᵥ m₀ := by
    rw [vecNorm3_def, vecNorm3_def, ← hm_eq, ← sq, Real.sq_sqrt hm0_pos.le]
  have hn_unit : n ⬝ᵥ n = 1 := unit_dotProduct_self hcross
  have hn_m0 : n ⬝ᵥ m₀ = 0 := by
    dsimp only [n]
    rw [so3GeodesicAxis_apply, smul_dotProduct, dotProduct_comm _ m₀, dot_self_cross, smul_zero]
  have hn_mf : n ⬝ᵥ mf = 0 := by
    dsimp only [n]
    rw [so3GeodesicAxis_apply, smul_dotProduct, dotProduct_comm _ mf, dot_cross_self, smul_zero]
  have hcross_pos : 0 < (m₀ ⨯₃ mf) ⬝ᵥ (m₀ ⨯₃ mf) :=
    (Matrix.dotProduct_self_nonneg _).lt_of_ne' (mt dotProduct_self_eq_zero.mp hcross)
  have hlagrange : (m₀ ⨯₃ mf) ⬝ᵥ (m₀ ⨯₃ mf) + (m₀ ⬝ᵥ mf) ^ 2 = (m₀ ⬝ᵥ m₀) ^ 2 := by
    rw [cross_dot_cross, ← hm_eq, dotProduct_comm mf m₀]; ring
  set c := (m₀ ⬝ᵥ mf) / (m₀ ⬝ᵥ m₀)
  have htheta_eq : θ = Real.arccos c := by dsimp only [θ]; rw [so3GeodesicAngle_apply, hnorm_prod]
  have hc_sq : c ^ 2 < 1 := by
    rw [div_pow, div_lt_one (pow_pos hm0_pos 2)]; linarith [hcross_pos, hlagrange]
  have hc_lt : c < 1 := by nlinarith [hc_sq]
  have hc_gt : -1 < c := by nlinarith [hc_sq]
  have hθ_pos : 0 < θ := by
    rw [htheta_eq, ← Real.arccos_one]
    exact Real.strictAntiOn_arccos ⟨hc_gt.le, hc_lt.le⟩ ⟨by norm_num, le_rfl⟩ hc_lt
  have hθ_lt : θ < Real.pi := by
    rw [htheta_eq, ← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hc_gt.le, hc_lt.le⟩ hc_gt
  have hcos : Real.cos θ = c := by rw [htheta_eq, Real.cos_arccos hc_gt.le hc_lt.le]
  have hsin : Real.sin θ = vecNorm3 (m₀ ⨯₃ mf) / (m₀ ⬝ᵥ m₀) := by
    rw [htheta_eq, Real.sin_arccos, show 1 - c ^ 2 = (vecNorm3 (m₀ ⨯₃ mf) / (m₀ ⬝ᵥ m₀)) ^ 2 by
      rw [div_pow, div_pow, sq_vecNorm3]; field_simp [hm0_pos.ne']; linarith [hlagrange],
      Real.sqrt_sq (div_nonneg (vecNorm3_pos_of_ne_zero hcross).le hm0_pos.le)]
  have hrot : rodriguesRotation n θ *ᵥ m₀ = mf := by
    rw [rodriguesRotation_mulVec_of_unit hn_unit θ m₀, hn_m0, zero_smul, smul_zero, add_zero]
    have hnm0 : n ⨯₃ m₀ = (vecNorm3 (m₀ ⨯₃ mf))⁻¹ • ((m₀ ⬝ᵥ m₀) • mf - (m₀ ⬝ᵥ mf) • m₀) := by
      dsimp only [n]; rw [so3GeodesicAxis_apply, map_smul, LinearMap.smul_apply,
        cross_cross_eq_smul_sub_smul m₀ mf m₀, dotProduct_comm mf m₀]
    rw [hnm0, hcos, hsin, smul_smul, div_mul_eq_mul_div,
      mul_inv_cancel₀ (vecNorm3_pos_of_ne_zero hcross).ne']
    ext i; simp only [c, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hm0_pos.ne']; ring
  have hA_rot : rodriguesRotation ((vecNorm3 A)⁻¹ • A) (vecNorm3 A * h) *ᵥ m₀ = mf := by
    rw [rodriguesRotation_unitAxis_mul_eq, show rodriguesRotation A h = rodriguesRotation n θ by
      change rodriguesRotation ((θ / h) • n) h = rodriguesRotation n θ
      rw [rodriguesRotation_def, rodriguesRotation_def, map_smul, smul_smul,
        mul_div_cancel₀ θ hh.ne'], hrot]
  have hflow : NormedSpace.exp ((-h) • crossProductMatrix ℝ (-A)) *ᵥ m₀ = mf := by
    rw [show NormedSpace.exp ((-h) • crossProductMatrix ℝ (-A)) = rodriguesRotation n θ by
      change NormedSpace.exp ((-h) • crossProductMatrix ℝ (-((θ / h) • n))) =
        NormedSpace.exp (θ • crossProductMatrix ℝ n)
      rw [map_neg, map_smul, smul_neg, neg_smul, neg_neg, smul_smul, mul_div_cancel₀ θ hh.ne'],
      hrot]
  exact ⟨hn_unit, hn_m0, hn_mf, ⟨hθ_pos, hθ_lt⟩, hrot, hA_rot, hflow⟩
/-- Acute-angle `arcsin` representation (`0 ≤ m₀ ⬝ᵥ mf`): on any sphere `m₀ ⬝ᵥ m₀ = mf ⬝ᵥ mf > 0`
with `0 ≤ m₀ ⬝ᵥ mf`, `so3GeodesicAngle m₀ mf = arcsin(‖m₀ ⨯₃ mf‖ / (m₀ ⬝ᵥ m₀))`. -/
theorem so3GeodesicAngle_eq_arcsin_of_nonneg {m₀ mf : Fin 3 → ℝ}
    (hsphere : m₀ ⬝ᵥ m₀ = mf ⬝ᵥ mf) (hm₀_pos : 0 < m₀ ⬝ᵥ m₀) (hacute : 0 ≤ m₀ ⬝ᵥ mf) :
    so3GeodesicAngle m₀ mf = Real.arcsin (vecNorm3 (m₀ ⨯₃ mf) / (m₀ ⬝ᵥ m₀)) := by
  have hnorm_prod : vecNorm3 m₀ * vecNorm3 mf = m₀ ⬝ᵥ m₀ := by
    rw [vecNorm3_def, vecNorm3_def, ← hsphere, ← sq, Real.sq_sqrt hm₀_pos.le]
  have hlagrange : (m₀ ⨯₃ mf) ⬝ᵥ (m₀ ⨯₃ mf) + (m₀ ⬝ᵥ mf) ^ 2 = (m₀ ⬝ᵥ m₀) ^ 2 := by
    rw [cross_dot_cross, ← hsphere, dotProduct_comm mf m₀]; ring
  set s := vecNorm3 (m₀ ⨯₃ mf) / (m₀ ⬝ᵥ m₀)
  have hs_nonneg : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) hm₀_pos.le
  have hcos_arcsin : Real.cos (Real.arcsin s) = (m₀ ⬝ᵥ mf) / (m₀ ⬝ᵥ m₀) := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = ((m₀ ⬝ᵥ mf) / (m₀ ⬝ᵥ m₀)) ^ 2 by
      rw [div_pow, div_pow, sq_vecNorm3]; field_simp [hm₀_pos.ne']; linarith [hlagrange],
      Real.sqrt_sq (div_nonneg hacute hm₀_pos.le)]
  rw [so3GeodesicAngle_apply, hnorm_prod, ← hcos_arcsin]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr hs_nonneg)
    ((Real.arcsin_le_pi_div_two s).trans (by linarith [Real.pi_pos]))

/-- Single prediction step `Π ↦ R(‖nn(Π)‖⁻¹ • nn(Π), ‖nn(Π)‖ * h) *ᵥ Π` of an `SO(3)` LPNet. -/
def so3LPNetStep (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rodriguesRotation ((vecNorm3 (nn m))⁻¹ • nn m) (vecNorm3 (nn m) * h) *ᵥ m
theorem so3LPNetStep_def (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ) : so3LPNetStep h nn =
    fun m ↦ rodriguesRotation ((vecNorm3 (nn m))⁻¹ • nn m) (vecNorm3 (nn m) * h) *ᵥ m := by rfl
@[simp, grind =] theorem so3LPNetStep_apply (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : Fin 3 → ℝ) : so3LPNetStep h nn m =
      rodriguesRotation ((vecNorm3 (nn m))⁻¹ • nn m) (vecNorm3 (nn m) * h) *ᵥ m := by rfl
/-- Equivalent unnormalized exponential form `so3LPNetStep h nn m = R(nn m, h) *ᵥ m`. -/
theorem so3LPNetStep_eq_rodriguesRotation (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ) (m : Fin 3 → ℝ) :
    so3LPNetStep h nn m = rodriguesRotation (nn m) h *ᵥ m := by
  rw [so3LPNetStep_apply, rodriguesRotation_unitAxis_mul_eq]
/-- Multi-step rollout `k ↦ (so3LPNetStep h nn)^[k] m₀` of an `SO(3)` LPNet. -/
def so3LPNetTrajectory (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ) (m₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => m₀
  | k + 1 => so3LPNetStep h nn (so3LPNetTrajectory h nn m₀ k)
@[simp, grind =] theorem so3LPNetTrajectory_zero (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m₀ : Fin 3 → ℝ) : so3LPNetTrajectory h nn m₀ 0 = m₀ := by rfl
@[simp, grind =] theorem so3LPNetTrajectory_succ (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m₀ : Fin 3 → ℝ) (k : ℕ) :
    so3LPNetTrajectory h nn m₀ (k + 1) = so3LPNetStep h nn (so3LPNetTrajectory h nn m₀ k) := by rfl
theorem so3LPNetTrajectory_def (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ) (m₀ : Fin 3 → ℝ)
    (k : ℕ) : so3LPNetTrajectory h nn m₀ k = (so3LPNetStep h nn)^[k] m₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [so3LPNetTrajectory_succ, Function.iterate_succ_apply', ih]
/-- Single-step exact sphere Casimir conservation for any `nn` and any step size `h`. -/
theorem so3LPNetStep_conserves_sphereCasimir (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : Fin 3 → ℝ) :
    rigidBodySphereCasimir (so3LPNetStep h nn m) = rigidBodySphereCasimir m :=
  rodriguesRotation_preserves_sphereCasimir _ _ m
/-- **Unconditional Multi-Step LPNet Sphere Casimir Conservation**: for every step count `k : ℕ`,
every step size `h : ℝ`, and every generator map `nn : (Fin 3 → ℝ) → Fin 3 → ℝ`,
`so3LPNetTrajectory h nn m₀ k` conserves `rigidBodySphereCasimir` identically. -/
theorem so3LPNetTrajectory_conserves_sphereCasimir (h : ℝ) (nn : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m₀ : Fin 3 → ℝ) (k : ℕ) :
    rigidBodySphereCasimir (so3LPNetTrajectory h nn m₀ k) = rigidBodySphereCasimir m₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [so3LPNetTrajectory_succ, so3LPNetStep_conserves_sphereCasimir, ih]

end Papers.arxiv_2308_15349
