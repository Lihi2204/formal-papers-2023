module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Dynamics.RigidBody.EulerEquations
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The Lagrange Top: Lagrangian, Hamiltonian, Symmetries, and Equilibria

Formalization of the Lagrangian and Hamiltonian structure of the Lagrange top (including
harmonic potentials and time-dependent moments of inertia and potentials) in Euler angles
$(\varphi, \theta, \psi)$ on $\mathrm{SO}(3)$, matching Section 3 of
`PainleveLagrange.tex` (`arXiv:2310.05533v1`).

## Main declarations

- **Symmetry & Lagrangian**: `lagrangeRotKinetic`, `rotKineticEnergyTwo_bodyAngularVel_eulerZXZ`,
  `rotMatZ_mul_eulerZXZ`, `eulerZXZ_mul_rotMatZ`, `harmonicPotential`, `lagrangeLagrangian`.
- **Legendre transform & Hamiltonian**: `coordDual`, `lagrangeMomentumCLM`, `lagrangeInvVel`,
  `linearLegendreMap_lagrangeLagrangian_invVel`, `lagrangeTopHam`, `lagrangeTopPhaseHam`,
  `legendreHamiltonian_lagrangeLagrangian_eq`, `lagrangeTopRoundHam`, `lagrangeTopEffPot`.
- **Hamilton's equations & conservation**: `IsLagrangeTopHamSolOn`,
  `hamiltonianVectorField_legendreHamiltonian_lagrangeLagrangian`,
  `isLagrangeTopHamSolOn_iff_coords`, `IsLagrangeTopHamSolOn.pPhi_const`,
  `IsLagrangeTopHamSolOn.pPsi_const`, `IsLagrangeTopHamSolOn.hasDerivAt_theta`,
  `IsLagrangeTopHamSolOn.hasDerivAt_pTheta`.
- **Integrability & flows**: `pPhiObs`, `pPsiObs`, `poissonBracket_pPhiObs_pPsiObs`,
  `poissonBracket_legendreHamiltonian_pPhiObs`, `poissonBracket_legendreHamiltonian_pPsiObs`,
  `linearIndependent_fderiv_lagrangeTopPhaseHam_pPhi_pPsi_iff`,
  `IsLagrangeTopHamSolOn.energy_const`, `IsLagrangeTopHamSolOn.hasDerivAt_energy`,
  `eulerZXZ_hamiltonianFlow_pPhiObs`, `eulerZXZ_hamiltonianFlow_pPsiObs`.
- **Equilibria, singularities, & witnesses**: `IsLagrangeTopHamSolOn.const_theta_iff`,
  `isLagrangeTopHamSolOn_circular`, `lagrangeSingTerm`,
  `isBoundedUnder_lagrangeSingTerm_zero_iff`, `isBoundedUnder_lagrangeSingTerm_pi_iff`,
  `hamiltonianVectorField_eq_zero_iff_of_pPhi_pPsi_zero`, `lagrangeTop_circular_witness`.

## Source correspondence & errata

Matches Section 3 of `PainleveLagrange.tex` (`arXiv:2310.05533v1`):
kinetic energy in Euler angles, Legendre transformation to $(q, p)$, cyclic momenta
$(p_\varphi, p_\psi)$, reduced 1-DOF $(\theta, p_\theta)$ dynamics, Poisson involution, $S^1$
actions, circular trajectories, sleeping-top limits ($\theta \to 0, \pi$), and
$p_\varphi = p_\psi = 0$ equilibria. The printed formulas for $\dot\varphi$ and $\dot\psi$ in the
source carry an extra factor of $2$ on $p_\psi \cos\theta$ and $p_\varphi \cos\theta$; this module
formalizes the exact Hamiltonian equations (and records a counterexample witness; see also
`Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Matrix
open scoped Matrix Topology

/-! ### 1. Kinetic energy in Euler angles and $S^1 \times S^1$ rotational symmetry -/

section KineticAndSymmetry

/-- Rotational kinetic energy of the symmetric rigid body in proper $Z$–$X$–$Z$ Euler angles
$(\varphi, \theta, \psi)$ with principal moments $(I_1, I_1, I_3)$. -/
noncomputable def lagrangeRotKinetic (I₁ I₃ θ : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * I₁ * (v 0 ^ 2 * Real.sin θ ^ 2 + v 1 ^ 2) +
    (1 / 2 : ℝ) * I₃ * (v 0 * Real.cos θ + v 2) ^ 2

/-- Evaluation formula for `lagrangeRotKinetic`. -/
@[simp, grind =]
theorem lagrangeRotKinetic_apply (I₁ I₃ θ : ℝ) (v : Fin 3 → ℝ) :
    lagrangeRotKinetic I₁ I₃ θ v = (1 / 2 : ℝ) * I₁ * (v 0 ^ 2 * Real.sin θ ^ 2 + v 1 ^ 2) +
      (1 / 2 : ℝ) * I₃ * (v 0 * Real.cos θ + v 2) ^ 2 := rfl

/-- Half of `Dynamics.rotKineticEnergyTwo ![I₁, I₁, I₃]` on the body angular velocity of a
differentiable Euler-angle curve equals `lagrangeRotKinetic`. -/
theorem rotKineticEnergyTwo_bodyAngularVel_eulerZXZ {I₁ I₃ : ℝ} {φ θ ψ : ℝ → ℝ}
    {φ' θ' ψ' t : ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (hR' : ∀ i j,
      HasDerivAt (fun s ↦ Dynamics.eulerZXZ (φ s) (θ s) (ψ s) i j) (R' i j) t) :
    (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo ![I₁, I₁, I₃]
        (Dynamics.bodyAngularVel (Dynamics.eulerZXZ (φ t) (θ t) (ψ t)) R') =
      lagrangeRotKinetic I₁ I₃ (θ t) ![φ', θ', ψ'] := by
  rw [Dynamics.bodyAngularVel_eulerZXZ hφ hθ hψ hR']
  simp only [Dynamics.rotKineticEnergyTwo_apply, lagrangeRotKinetic_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination
    ((1 / 2 : ℝ) * I₁ * (φ' ^ 2 * Real.sin (θ t) ^ 2 + θ' ^ 2)) * Real.sin_sq_add_cos_sq (ψ t)

/-- Specialization of `rotKineticEnergyTwo_bodyAngularVel_eulerZXZ` using
`Dynamics.matrixEntryDeriv`. -/
theorem rotKineticEnergyTwo_bodyAngularVel_eulerZXZ_matrixEntryDeriv {I₁ I₃ : ℝ}
    {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.eulerZXZ (φ s) (θ s) (ψ s)
    (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo ![I₁, I₁, I₃]
        (Dynamics.bodyAngularVel (R t) (Dynamics.matrixEntryDeriv R t)) =
      lagrangeRotKinetic I₁ I₃ (θ t) ![φ', θ', ψ'] := by
  intro R
  have hd := Dynamics.hasDerivAt_eulerZXZ hφ hθ hψ
  exact rotKineticEnergyTwo_bodyAngularVel_eulerZXZ hφ hθ hψ fun i j ↦ by
    rw [Dynamics.matrixEntryDeriv_eq hd]; exact hd i j

/-- Left $S^1$ action on $\mathrm{SO}(3)$ shifts $\varphi \mapsto \varphi + s$. -/
theorem rotMatZ_mul_eulerZXZ (s φ θ ψ : ℝ) :
    Dynamics.rotMatZ s * Dynamics.eulerZXZ φ θ ψ = Dynamics.eulerZXZ (φ + s) θ ψ := by
  rw [Dynamics.eulerZXZ_def, Dynamics.eulerZXZ_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Dynamics.rotMatZ_add, add_comm s φ]

/-- Right $S^1$ action on $\mathrm{SO}(3)$ shifts $\psi \mapsto \psi + s$. -/
theorem eulerZXZ_mul_rotMatZ (φ θ ψ s : ℝ) :
    Dynamics.eulerZXZ φ θ ψ * Dynamics.rotMatZ s = Dynamics.eulerZXZ φ θ (ψ + s) := by
  rw [Dynamics.eulerZXZ_def, Dynamics.eulerZXZ_def, Matrix.mul_assoc, ← Dynamics.rotMatZ_add]

private lemma rotMatZ_two_pi : Dynamics.rotMatZ (2 * Real.pi) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_two_pi, Real.sin_two_pi]

/-- $2\pi$-periodicity of `Dynamics.eulerZXZ` in $\varphi$. -/
theorem eulerZXZ_add_two_pi_left (φ θ ψ : ℝ) :
    Dynamics.eulerZXZ (φ + 2 * Real.pi) θ ψ = Dynamics.eulerZXZ φ θ ψ := by
  rw [← rotMatZ_mul_eulerZXZ, rotMatZ_two_pi, Matrix.one_mul]

/-- $2\pi$-periodicity of `Dynamics.eulerZXZ` in $\psi$. -/
theorem eulerZXZ_add_two_pi_right (φ θ ψ : ℝ) :
    Dynamics.eulerZXZ φ θ (ψ + 2 * Real.pi) = Dynamics.eulerZXZ φ θ ψ := by
  rw [← eulerZXZ_mul_rotMatZ, rotMatZ_two_pi, Matrix.mul_one]

/-- The spatial $z$-coordinate of the tip of the body symmetry axis is $\cos\theta$. -/
theorem eulerZXZ_axis_two (φ θ ψ : ℝ) :
    (Dynamics.eulerZXZ φ θ ψ *ᵥ ![0, 0, 1]) 2 = Real.cos θ := by
  rw [Dynamics.eulerZXZ_mulVec_e2]; simp

/-- Invariance of the symmetry-axis $z$-coordinate under both $S^1$ actions on $\mathrm{SO}(3)$. -/
theorem rotMatZ_mul_eulerZXZ_mul_rotMatZ_axis_two (s₁ s₂ φ θ ψ : ℝ) :
    ((Dynamics.rotMatZ s₁ * Dynamics.eulerZXZ φ θ ψ * Dynamics.rotMatZ s₂) *ᵥ ![0, 0, 1]) 2 =
      Real.cos θ := by
  rw [rotMatZ_mul_eulerZXZ, eulerZXZ_mul_rotMatZ, eulerZXZ_axis_two]

/-- Potential of the harmonic Lagrange top, $U(z) = c z + d z^2$. -/
def harmonicPotential (c d z : ℝ) : ℝ := c * z + d * z ^ 2

/-- Evaluation formula for `harmonicPotential`. -/
@[simp, grind =]
theorem harmonicPotential_apply (c d z : ℝ) : harmonicPotential c d z = c * z + d * z ^ 2 := rfl

/-- Derivative of `harmonicPotential c d`. -/
theorem hasDerivAt_harmonicPotential (c d z : ℝ) :
    HasDerivAt (harmonicPotential c d) (c + 2 * d * z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c z := by simpa using (hasDerivAt_id z).const_mul c
  have h2 := (hasDerivAt_pow 2 z).const_mul d
  refine (h1.add h2).congr_deriv (by ring)

/-- Lagrangian of the Lagrange top in Euler angles `(q, v)`. -/
noncomputable def lagrangeLagrangian (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  lagrangeRotKinetic I₁ I₃ (x.1 1) x.2 - U (Real.cos (x.1 1))

/-- Evaluation formula for `lagrangeLagrangian`. -/
@[simp, grind =]
theorem lagrangeLagrangian_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    lagrangeLagrangian I₁ I₃ U x = lagrangeRotKinetic I₁ I₃ (x.1 1) x.2 - U (Real.cos (x.1 1)) :=
  rfl

/-- Cyclic invariance of `lagrangeLagrangian` under translations of $\varphi = q_0$. -/
theorem lagrangeLagrangian_add_phi (I₁ I₃ : ℝ) (U : ℝ → ℝ) (q v : Fin 3 → ℝ) (s : ℝ) :
    lagrangeLagrangian I₁ I₃ U (q + s • Pi.single 0 1, v) = lagrangeLagrangian I₁ I₃ U (q, v) := by
  simp [lagrangeLagrangian_apply]

/-- Cyclic invariance of `lagrangeLagrangian` under translations of $\psi = q_2$. -/
theorem lagrangeLagrangian_add_psi (I₁ I₃ : ℝ) (U : ℝ → ℝ) (q v : Fin 3 → ℝ) (s : ℝ) :
    lagrangeLagrangian I₁ I₃ U (q + s • Pi.single 2 1, v) = lagrangeLagrangian I₁ I₃ U (q, v) := by
  simp [lagrangeLagrangian_apply]

/-- Invariance of rotational kinetic energy under the left and right $S^1$ actions on
$\mathrm{SO}(3)$. -/
theorem rotKineticEnergyTwo_bodyAngularVel_rotMatZ_actions {I₁ I₃ : ℝ} {φ θ ψ : ℝ → ℝ}
    {φ' θ' ψ' t s₁ s₂ : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t) :
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun τ ↦ Dynamics.rotMatZ s₁ * Dynamics.eulerZXZ (φ τ) (θ τ) (ψ τ) * Dynamics.rotMatZ s₂
    (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo ![I₁, I₁, I₃]
        (Dynamics.bodyAngularVel (R t) (Dynamics.matrixEntryDeriv R t)) =
      lagrangeRotKinetic I₁ I₃ (θ t) ![φ', θ', ψ'] := by
  intro R
  have hR : R = fun τ ↦ Dynamics.eulerZXZ (φ τ + s₁) (θ τ) (ψ τ + s₂) :=
    funext fun τ ↦ by dsimp only [R]; rw [rotMatZ_mul_eulerZXZ, eulerZXZ_mul_rotMatZ]
  rw [hR]
  exact @rotKineticEnergyTwo_bodyAngularVel_eulerZXZ_matrixEntryDeriv I₁ I₃
    (fun τ ↦ φ τ + s₁) θ (fun τ ↦ ψ τ + s₂) φ' θ' ψ' t (hφ.add_const s₁) hθ (hψ.add_const s₂)

end KineticAndSymmetry

/-! ### 2. Legendre transformation and the Lagrange-top Hamiltonian -/

section LegendreAndHamiltonian

/-- Continuous linear equivalence identifying `Fin 3 → ℝ` with `StrongDual ℝ (Fin 3 → ℝ)`. -/
noncomputable def coordDualEquiv : (Fin 3 → ℝ) ≃L[ℝ] StrongDual ℝ (Fin 3 → ℝ) :=
  let fwd : (Fin 3 → ℝ) →L[ℝ] StrongDual ℝ (Fin 3 → ℝ) :=
    ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
  let bwd : StrongDual ℝ (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  { toLinearMap := fwd.toLinearMap, invFun := bwd,
    left_inv := fun p ↦ by ext i; simp [fwd, bwd, Pi.single_apply],
    right_inv := fun α ↦ by
      ext v
      have hv : v = ∑ i : Fin 3, v i • Pi.single (M := fun _ : Fin 3 ↦ ℝ) i 1 := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [fwd, bwd, map_smul, smul_eq_mul, mul_comm],
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

/-- Continuous dual covector corresponding to coordinate momentum `p : Fin 3 → ℝ`. -/
noncomputable def coordDual (p : Fin 3 → ℝ) : StrongDual ℝ (Fin 3 → ℝ) := coordDualEquiv p

/-- Definitional expansion of `coordDual`. -/
theorem coordDual_def (p : Fin 3 → ℝ) : coordDual p = coordDualEquiv p := rfl

/-- Evaluation formula for `coordDual p`. -/
@[simp, grind =]
theorem coordDual_apply (p v : Fin 3 → ℝ) :
    coordDual p v = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 := by
  simp [coordDual, coordDualEquiv, Fin.sum_univ_three]

/-- Extracting the `i`-th canonical momentum coordinate from `coordDual p`. -/
theorem coordDual_single (p : Fin 3 → ℝ) (i : Fin 3) : coordDual p (Pi.single i 1) = p i := by
  change (coordDualEquiv.symm (coordDualEquiv p)) i = p i; rw [coordDualEquiv.symm_apply_apply]

/-- Reconstructing a `StrongDual ℝ (Fin 3 → ℝ)` from its canonical basis evaluations. -/
@[simp]
theorem coordDual_fun_single (α : StrongDual ℝ (Fin 3 → ℝ)) :
    coordDual (fun i ↦ α (Pi.single i 1)) = α := coordDualEquiv.apply_symm_apply α

/-- Fiber derivative of `lagrangeLagrangian I₁ I₃ U` at angle `θ` and velocity `v`. -/
noncomputable def lagrangeMomentumCLM (I₁ I₃ θ : ℝ) (v : Fin 3 → ℝ) :
    StrongDual ℝ (Fin 3 → ℝ) :=
  coordDual ![I₁ * Real.sin θ ^ 2 * v 0 + I₃ * Real.cos θ * (v 0 * Real.cos θ + v 2),
    I₁ * v 1, I₃ * (v 0 * Real.cos θ + v 2)]

/-- Definitional expansion of `lagrangeMomentumCLM`. -/
theorem lagrangeMomentumCLM_def (I₁ I₃ θ : ℝ) (v : Fin 3 → ℝ) :
    lagrangeMomentumCLM I₁ I₃ θ v = coordDual
      ![I₁ * Real.sin θ ^ 2 * v 0 + I₃ * Real.cos θ * (v 0 * Real.cos θ + v 2),
        I₁ * v 1, I₃ * (v 0 * Real.cos θ + v 2)] := rfl

/-- Evaluation formula for `lagrangeMomentumCLM`. -/
@[simp, grind =]
theorem lagrangeMomentumCLM_apply (I₁ I₃ θ : ℝ) (v δ : Fin 3 → ℝ) :
    lagrangeMomentumCLM I₁ I₃ θ v δ =
      (I₁ * Real.sin θ ^ 2 * v 0 + I₃ * Real.cos θ * (v 0 * Real.cos θ + v 2)) * δ 0 +
        (I₁ * v 1) * δ 1 + (I₃ * (v 0 * Real.cos θ + v 2)) * δ 2 := by
  simp [lagrangeMomentumCLM_def]

/-- Fr\'echet differentiability in velocity of `lagrangeLagrangian I₁ I₃ U`. -/
theorem hasFDerivAt_lagrangeLagrangian_vel (I₁ I₃ : ℝ) (U : ℝ → ℝ) (q v : Fin 3 → ℝ) :
    HasFDerivAt (fun w ↦ lagrangeLagrangian I₁ I₃ U (q, w))
      (lagrangeMomentumCLM I₁ I₃ (q 1) v) v := by
  let hp : ∀ i : Fin 3, HasFDerivAt (fun w : Fin 3 → ℝ ↦ w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) v :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
  have h1 := ((((hp 0).pow 2).mul_const (Real.sin (q 1) ^ 2)).fun_add
    ((hp 1).pow 2)).const_mul ((1 / 2 : ℝ) * I₁)
  have h2 := (((hp 0).mul_const (Real.cos (q 1))).fun_add (hp 2)).pow 2 |>.const_mul
    ((1 / 2 : ℝ) * I₃)
  refine ((h1.fun_add h2).sub_const (U (Real.cos (q 1)))).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    lagrangeMomentumCLM_apply]; ring

/-- Exact velocity derivative `fderiv` of `lagrangeLagrangian`. -/
theorem fderiv_lagrangeLagrangian_vel (I₁ I₃ : ℝ) (U : ℝ → ℝ) (q v : Fin 3 → ℝ) :
    fderiv ℝ (fun w ↦ lagrangeLagrangian I₁ I₃ U (q, w)) v =
      lagrangeMomentumCLM I₁ I₃ (q 1) v :=
  (hasFDerivAt_lagrangeLagrangian_vel I₁ I₃ U q v).fderiv

/-- Basis components of `TauCeti.linearLegendreMap` for the Lagrange top. -/
theorem linearLegendreMap_lagrangeLagrangian_apply_single (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (q v : Fin 3 → ℝ) :
    (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 0 1) =
        I₁ * Real.sin (q 1) ^ 2 * v 0 +
          I₃ * Real.cos (q 1) * (v 0 * Real.cos (q 1) + v 2) ∧
      (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 1 1) =
        I₁ * v 1 ∧
      (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 2 1) =
        I₃ * (v 0 * Real.cos (q 1) + v 2) := by
  simp only [TauCeti.linearLegendreMap_snd, fderiv_lagrangeLagrangian_vel, lagrangeMomentumCLM_def,
    coordDual_single]
  simp

/-- Inverse velocity map `w(q, p)` recovering Euler-angle velocities away from $\sin\theta = 0$. -/
noncomputable def lagrangeInvVel (I₁ I₃ : ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![(z.2 (Pi.single 0 1) - z.2 (Pi.single 2 1) * Real.cos (z.1 1)) /
      (I₁ * Real.sin (z.1 1) ^ 2), z.2 (Pi.single 1 1) / I₁,
    (z.2 (Pi.single 2 1) - z.2 (Pi.single 0 1) * Real.cos (z.1 1)) /
      (I₁ * Real.sin (z.1 1) ^ 2) + (1 / I₃ - 1 / I₁) * z.2 (Pi.single 2 1)]

/-- Evaluation formula for `lagrangeInvVel`. -/
@[simp, grind =]
theorem lagrangeInvVel_apply (I₁ I₃ : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    lagrangeInvVel I₁ I₃ z =
      ![(z.2 (Pi.single 0 1) - z.2 (Pi.single 2 1) * Real.cos (z.1 1)) /
          (I₁ * Real.sin (z.1 1) ^ 2), z.2 (Pi.single 1 1) / I₁,
        (z.2 (Pi.single 2 1) - z.2 (Pi.single 0 1) * Real.cos (z.1 1)) /
          (I₁ * Real.sin (z.1 1) ^ 2) + (1 / I₃ - 1 / I₁) * z.2 (Pi.single 2 1)] := rfl

/-- Differentiability of `lagrangeInvVel I₁ I₃` on `I₁ ≠ 0` and `Real.sin (z.1 1) ≠ 0`. -/
theorem differentiableAt_lagrangeInvVel {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0) :
    DifferentiableAt ℝ (lagrangeInvVel I₁ I₃) z := by
  let hθ : DifferentiableAt ℝ (fun y : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) ↦ y.1 1) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ)))).differentiableAt
  let hp : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun y : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) ↦ y.2 (Pi.single i 1)) z := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 ↦ ℝ) i 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ)))).differentiableAt
  have hden := ((hθ.sin.pow 2).const_mul I₁).inv (mul_ne_zero hI₁ (pow_ne_zero 2 hsin))
  rw [differentiableAt_pi]; intro i; fin_cases i
  · simpa [lagrangeInvVel_apply, div_eq_mul_inv] using
      ((hp 0).fun_sub ((hp 2).fun_mul hθ.cos)).fun_mul hden
  · simpa [lagrangeInvVel_apply, div_eq_mul_inv] using (hp 1).mul_const I₁⁻¹
  · simpa [lagrangeInvVel_apply, div_eq_mul_inv] using
      (((hp 2).fun_sub ((hp 0).fun_mul hθ.cos)).fun_mul hden).fun_add
        ((hp 2).const_mul (I₃⁻¹ - I₁⁻¹))

/-- Right inverse property of `lagrangeInvVel` on the fiber derivative of `lagrangeLagrangian`. -/
theorem fderiv_lagrangeLagrangian_vel_lagrangeInvVel {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    (U : ℝ → ℝ) {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    fderiv ℝ (fun v ↦ lagrangeLagrangian I₁ I₃ U (q, v)) (lagrangeInvVel I₁ I₃ (q, p)) = p := by
  rw [fderiv_lagrangeLagrangian_vel, ← coordDual_fun_single p]; refine congrArg coordDual ?_
  have hs2 : Real.sin (q 1) ^ 2 = 1 - Real.cos (q 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (q 1)]
  have hmix : ((p (Pi.single 0 1) - p (Pi.single 2 1) * Real.cos (q 1)) /
          (I₁ * Real.sin (q 1) ^ 2)) * Real.cos (q 1) +
        ((p (Pi.single 2 1) - p (Pi.single 0 1) * Real.cos (q 1)) /
          (I₁ * Real.sin (q 1) ^ 2) + (1 / I₃ - 1 / I₁) * p (Pi.single 2 1)) =
      p (Pi.single 2 1) / I₃ := by field_simp [hI₁, hI₃, hsin]; rw [hs2]; ring
  ext i; fin_cases i <;> simp only [coordDual_single, lagrangeInvVel_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · change I₁ * Real.sin (q 1) ^ 2 *
        ((p (Pi.single 0 1) - p (Pi.single 2 1) * Real.cos (q 1)) / (I₁ * Real.sin (q 1) ^ 2)) +
      I₃ * Real.cos (q 1) * _ = p (Pi.single 0 1)
    rw [hmix]; field_simp [hI₁, hI₃, hsin]; ring
  · change I₁ * (p (Pi.single 1 1) / I₁) = p (Pi.single 1 1); field_simp [hI₁]
  · change I₃ * _ = p (Pi.single 2 1); rw [hmix]; field_simp [hI₃]

/-- Right inverse property of `lagrangeInvVel` for `TauCeti.linearLegendreMap`. -/
theorem linearLegendreMap_lagrangeLagrangian_invVel {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    (U : ℝ → ℝ) {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, lagrangeInvVel I₁ I₃ (q, p)) =
      (q, p) :=
  Prod.ext (TauCeti.linearLegendreMap_fst _ _)
    ((TauCeti.linearLegendreMap_snd _ _).trans
      (fderiv_lagrangeLagrangian_vel_lagrangeInvVel hI₁ hI₃ U hsin p))

/-- Left inverse property of `lagrangeInvVel` for `TauCeti.linearLegendreMap`. -/
theorem lagrangeInvVel_linearLegendreMap {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0) (U : ℝ → ℝ)
    {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (v : Fin 3 → ℝ) :
    lagrangeInvVel I₁ I₃ (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)) = v := by
  have hs2 : Real.sin (q 1) ^ 2 = 1 - Real.cos (q 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (q 1)]
  obtain ⟨h0, h1, h2⟩ := linearLegendreMap_lagrangeLagrangian_apply_single I₁ I₃ U q v
  let F := TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)
  have hfst : F.1 1 = q 1 := congrArg (fun x : Fin 3 → ℝ ↦ x 1) (TauCeti.linearLegendreMap_fst _ _)
  ext i; fin_cases i
  · change (F.2 (Pi.single 0 1) - F.2 (Pi.single 2 1) * Real.cos (F.1 1)) /
        (I₁ * Real.sin (F.1 1) ^ 2) = v 0
    rw [hfst, h0, h2]; field_simp [hI₁, hsin]; ring
  · change F.2 (Pi.single 1 1) / I₁ = v 1; rw [h1]; field_simp [hI₁]
  · change (F.2 (Pi.single 2 1) - F.2 (Pi.single 0 1) * Real.cos (F.1 1)) /
        (I₁ * Real.sin (F.1 1) ^ 2) + (1 / I₃ - 1 / I₁) * F.2 (Pi.single 2 1) = v 2
    rw [hfst, h0, h2]; field_simp [hI₁, hI₃, hsin]; rw [hs2]; ring

/-- Coordinate Hamiltonian of the Lagrange top in $(\theta, p_\varphi, p_\theta, p_\psi)$. -/
noncomputable def lagrangeTopHam (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * I₁)) *
      (p 1 ^ 2 + (1 / Real.sin θ ^ 2) * (p 0 ^ 2 + p 2 ^ 2 - 2 * p 0 * p 2 * Real.cos θ)) +
    (1 / 2) * (1 / I₃ - 1 / I₁) * p 2 ^ 2 + U (Real.cos θ)

/-- Evaluation formula for `lagrangeTopHam`. -/
@[simp, grind =]
theorem lagrangeTopHam_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    lagrangeTopHam I₁ I₃ U θ p = (1 / (2 * I₁)) *
        (p 1 ^ 2 + (1 / Real.sin θ ^ 2) * (p 0 ^ 2 + p 2 ^ 2 - 2 * p 0 * p 2 * Real.cos θ)) +
      (1 / 2) * (1 / I₃ - 1 / I₁) * p 2 ^ 2 + U (Real.cos θ) := rfl

/-- Phase-space Hamiltonian on `(Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)`. -/
noncomputable def lagrangeTopPhaseHam (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : ℝ :=
  lagrangeTopHam I₁ I₃ U (z.1 1) (fun i ↦ z.2 (Pi.single i 1))

/-- Evaluation formula for `lagrangeTopPhaseHam`. -/
@[simp, grind =]
theorem lagrangeTopPhaseHam_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    lagrangeTopPhaseHam I₁ I₃ U z =
      lagrangeTopHam I₁ I₃ U (z.1 1) (fun i ↦ z.2 (Pi.single i 1)) := rfl

/-- Equivalence between `TauCeti.legendreHamiltonian` of `lagrangeLagrangian` and
`lagrangeTopHam` on the regular chart `I₁ ≠ 0`, `I₃ ≠ 0`, `Real.sin (q 1) ≠ 0`. -/
theorem legendreHamiltonian_lagrangeLagrangian_eq {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    (U : ℝ → ℝ) {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃) (q, p) =
      lagrangeTopHam I₁ I₃ U (q 1) (fun i ↦ p (Pi.single i 1)) := by
  rw [TauCeti.legendreHamiltonian_apply]
  conv_lhs => arg 1; arg 1; rw [← coordDual_fun_single p]
  rw [coordDual_apply]
  simp only [lagrangeLagrangian_apply, lagrangeRotKinetic_apply, lagrangeInvVel_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, lagrangeTopHam_apply]
  set p₀ := p (Pi.single 0 1); set p₁ := p (Pi.single 1 1); set p₂ := p (Pi.single 2 1)
  set c := Real.cos (q 1); set s := Real.sin (q 1)
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq (q 1)]
  set w₀ := (p₀ - p₂ * c) / (I₁ * s ^ 2)
  set w₂ := (p₂ - p₀ * c) / (I₁ * s ^ 2) + (1 / I₃ - 1 / I₁) * p₂
  have hmix : w₀ * c + w₂ = p₂ / I₃ := by
    simp only [w₀, w₂]; field_simp [hI₁, hI₃, hsin]; rw [hs2]; ring
  have hdot : p₀ * w₀ + p₁ * (p₁ / I₁) + p₂ * w₂ =
      (p₀ - p₂ * c) * w₀ + p₁ ^ 2 / I₁ + p₂ ^ 2 / I₃ := by linear_combination p₂ * hmix
  have hkin : (1 / 2 : ℝ) * I₁ * (w₀ ^ 2 * s ^ 2 + (p₁ / I₁) ^ 2) +
      (1 / 2 : ℝ) * I₃ * (w₀ * c + w₂) ^ 2 =
      (1 / 2 : ℝ) * ((p₀ - p₂ * c) * w₀ + p₁ ^ 2 / I₁ + p₂ ^ 2 / I₃) := by
    rw [hmix]; simp only [w₀]; field_simp [hI₁, hI₃, hsin]
  rw [hdot, hkin]; simp only [w₀]
  rw [show (p₀ - p₂ * c) * ((p₀ - p₂ * c) / (I₁ * s ^ 2)) =
      ((p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * c) - p₂ ^ 2 * s ^ 2) / (I₁ * s ^ 2) by
    rw [hs2]; ring]
  field_simp [hI₁, hI₃, hsin]; ring

/-- Round-top Hamiltonian obtained from `lagrangeTopHam` by setting $I_3 = I_1$. -/
noncomputable def lagrangeTopRoundHam (I₁ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * I₁)) *
      (p 1 ^ 2 + (1 / Real.sin θ ^ 2) * (p 0 ^ 2 + p 2 ^ 2 - 2 * p 0 * p 2 * Real.cos θ)) +
    U (Real.cos θ)

/-- Evaluation formula for `lagrangeTopRoundHam`. -/
@[simp, grind =]
theorem lagrangeTopRoundHam_apply (I₁ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    lagrangeTopRoundHam I₁ U θ p = (1 / (2 * I₁)) *
        (p 1 ^ 2 + (1 / Real.sin θ ^ 2) * (p 0 ^ 2 + p 2 ^ 2 - 2 * p 0 * p 2 * Real.cos θ)) +
      U (Real.cos θ) := rfl

/-- Asymmetry correction term $\frac{1}{2}(\frac{1}{I_3} - \frac{1}{I_1}) p_\psi^2$. -/
noncomputable def lagrangeTopAsymmetry (I₁ I₃ p₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * p₂ ^ 2

/-- Evaluation formula for `lagrangeTopAsymmetry`. -/
@[simp, grind =]
theorem lagrangeTopAsymmetry_apply (I₁ I₃ p₂ : ℝ) :
    lagrangeTopAsymmetry I₁ I₃ p₂ = (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * p₂ ^ 2 := rfl

/-- Splitting of `lagrangeTopHam` into round-top Hamiltonian plus asymmetry correction. -/
theorem lagrangeTopHam_eq_round_add_asymmetry (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    lagrangeTopHam I₁ I₃ U θ p =
      lagrangeTopRoundHam I₁ U θ p + lagrangeTopAsymmetry I₁ I₃ (p 2) := by
  simp only [lagrangeTopHam_apply, lagrangeTopRoundHam_apply, lagrangeTopAsymmetry_apply]; ring

/-- The round-top Hamiltonian equals `lagrangeTopHam` with $I_3 = I_1$. -/
theorem lagrangeTopRoundHam_eq_lagrangeTopHam (I₁ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    lagrangeTopRoundHam I₁ U θ p = lagrangeTopHam I₁ I₁ U θ p := by
  simp only [lagrangeTopHam_eq_round_add_asymmetry, lagrangeTopAsymmetry_apply]; ring

/-- Effective potential $U_{\mathrm{eff}}(\cos\theta; p_\varphi, p_\psi)$ for $\theta$. -/
noncomputable def lagrangeTopEffPot (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ θ : ℝ) : ℝ :=
  (1 / (2 * I₁)) * ((1 / Real.sin θ ^ 2) * (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos θ)) +
    lagrangeTopAsymmetry I₁ I₃ p₂ + U (Real.cos θ)

/-- Evaluation formula for `lagrangeTopEffPot`. -/
@[simp, grind =]
theorem lagrangeTopEffPot_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ θ : ℝ) :
    lagrangeTopEffPot I₁ I₃ U p₀ p₂ θ =
      (1 / (2 * I₁)) * ((1 / Real.sin θ ^ 2) * (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos θ)) +
        lagrangeTopAsymmetry I₁ I₃ p₂ + U (Real.cos θ) := rfl

/-- Effective potential expressed directly in terms of $z = \cos\theta \in (-1, 1)$. -/
noncomputable def lagrangeTopEffPotZ (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ z : ℝ) : ℝ :=
  (1 / (2 * I₁)) * ((1 / (1 - z ^ 2)) * (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * z)) +
    lagrangeTopAsymmetry I₁ I₃ p₂ + U z

/-- Evaluation formula for `lagrangeTopEffPotZ`. -/
@[simp, grind =]
theorem lagrangeTopEffPotZ_apply (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ z : ℝ) :
    lagrangeTopEffPotZ I₁ I₃ U p₀ p₂ z =
      (1 / (2 * I₁)) * ((1 / (1 - z ^ 2)) * (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * z)) +
        lagrangeTopAsymmetry I₁ I₃ p₂ + U z := rfl

/-- `lagrangeTopEffPot` depends on $\theta$ solely through $z = \cos\theta$. -/
theorem lagrangeTopEffPot_eq_effPotZ (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ θ : ℝ) :
    lagrangeTopEffPot I₁ I₃ U p₀ p₂ θ = lagrangeTopEffPotZ I₁ I₃ U p₀ p₂ (Real.cos θ) := by
  have h : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [lagrangeTopEffPot_apply, lagrangeTopEffPotZ_apply, h]

/-- Decomposition of `lagrangeTopHam` into $\theta$ kinetic energy and effective potential. -/
theorem lagrangeTopHam_eq_kinetic_add_effPot (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (p : Fin 3 → ℝ) :
    lagrangeTopHam I₁ I₃ U θ p =
      (1 / (2 * I₁)) * p 1 ^ 2 + lagrangeTopEffPot I₁ I₃ U (p 0) (p 2) θ := by
  simp only [lagrangeTopHam_apply, lagrangeTopEffPot_apply, lagrangeTopAsymmetry_apply]; ring

/-- Cyclic invariance of `lagrangeTopPhaseHam` under $\varphi \mapsto \varphi + s$. -/
theorem lagrangeTopPhaseHam_add_phi (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) (s : ℝ) :
    lagrangeTopPhaseHam I₁ I₃ U (z.1 + s • Pi.single 0 1, z.2) =
      lagrangeTopPhaseHam I₁ I₃ U z := by simp [lagrangeTopPhaseHam_apply]

/-- Cyclic invariance of `lagrangeTopPhaseHam` under $\psi \mapsto \psi + s$. -/
theorem lagrangeTopPhaseHam_add_psi (I₁ I₃ : ℝ) (U : ℝ → ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) (s : ℝ) :
    lagrangeTopPhaseHam I₁ I₃ U (z.1 + s • Pi.single 2 1, z.2) =
      lagrangeTopPhaseHam I₁ I₃ U z := by simp [lagrangeTopPhaseHam_apply]

end LegendreAndHamiltonian

/-! ### 3. Hamiltonian vector field, cyclic conservation, and reduced 1-DOF equations -/

section HamiltonEquations

/-- Force component $\partial_\theta L(q, v)$ of the Lagrange-top Lagrangian. -/
noncomputable def lagrangeThetaForce (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  I₁ * v 0 ^ 2 * Real.sin θ * Real.cos θ -
    I₃ * (v 0 * Real.cos θ + v 2) * v 0 * Real.sin θ + deriv U (Real.cos θ) * Real.sin θ

/-- Definitional expansion of `lagrangeThetaForce`. -/
theorem lagrangeThetaForce_def (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) :
    lagrangeThetaForce I₁ I₃ U θ v = I₁ * v 0 ^ 2 * Real.sin θ * Real.cos θ -
      I₃ * (v 0 * Real.cos θ + v 2) * v 0 * Real.sin θ + deriv U (Real.cos θ) * Real.sin θ := rfl

private lemma hasDerivAt_lagrange_theta {I₁ I₃ : ℝ} {U : ℝ → ℝ} {θ : ℝ}
    (hU : DifferentiableAt ℝ U (Real.cos θ)) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ lagrangeRotKinetic I₁ I₃ s v - U (Real.cos s))
      (lagrangeThetaForce I₁ I₃ U θ v) θ := by
  have h1 := ((((Real.hasDerivAt_sin θ).pow 2).const_mul (v 0 ^ 2)).add_const
    (v 1 ^ 2)).const_mul ((1 / 2 : ℝ) * I₁)
  have h2 := (((((Real.hasDerivAt_cos θ).const_mul (v 0)).add_const (v 2)).pow 2).const_mul
    ((1 / 2 : ℝ) * I₃))
  refine ((h1.add h2).sub (hU.hasDerivAt.comp θ (Real.hasDerivAt_cos θ))).congr_deriv ?_
  simp only [lagrangeThetaForce_def]; ring

/-- Spatial Fr\'echet derivative of `lagrangeLagrangian I₁ I₃ U` with respect to `q`. -/
theorem hasFDerivAt_lagrangeLagrangian_pos {I₁ I₃ : ℝ} {U : ℝ → ℝ} {q : Fin 3 → ℝ}
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) (v : Fin 3 → ℝ) :
    HasFDerivAt (fun q' ↦ lagrangeLagrangian I₁ I₃ U (q', v))
      (lagrangeThetaForce I₁ I₃ U (q 1) v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) q := by
  have h1 := (hasDerivAt_lagrange_theta (I₁ := I₁) (I₃ := I₃) hU v).comp_hasFDerivAt q
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' ↦ by simp)

/-- Exact spatial derivative `fderiv` of `lagrangeLagrangian`. -/
theorem fderiv_lagrangeLagrangian_pos {I₁ I₃ : ℝ} {U : ℝ → ℝ} {q : Fin 3 → ℝ}
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun q' ↦ lagrangeLagrangian I₁ I₃ U (q', v)) q =
      coordDual ![0, lagrangeThetaForce I₁ I₃ U (q 1) v, 0] := by
  rw [(hasFDerivAt_lagrangeLagrangian_pos hU v).fderiv]
  ext δ
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, coordDual_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Joint differentiability of `lagrangeLagrangian I₁ I₃ U` at `(q, v)` when `U` is
differentiable at `cos (q 1)`. -/
theorem differentiableAt_lagrangeLagrangian {I₁ I₃ : ℝ} {U : ℝ → ℝ} {q v : Fin 3 → ℝ}
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) :
    DifferentiableAt ℝ (lagrangeLagrangian I₁ I₃ U) (q, v) := by
  let hθ : DifferentiableAt ℝ (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ x.1 1) (q, v) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).differentiableAt
  let hv : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ x.2 i) (q, v) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).differentiableAt
  exact ((((((hv 0).pow 2).fun_mul (hθ.sin.pow 2)).fun_add ((hv 1).pow 2)).const_mul
      ((1 / 2 : ℝ) * I₁)).fun_add
    ((((hv 0).fun_mul hθ.cos).fun_add (hv 2)).pow 2 |>.const_mul ((1 / 2 : ℝ) * I₃))).fun_sub
    (hU.comp (q, v) hθ.cos)

/-- Explicit derivative of the effective potential `lagrangeTopEffPot`. -/
theorem hasDerivAt_lagrangeTopEffPot {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) {U : ℝ → ℝ} (p₀ p₂ : ℝ)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hU : DifferentiableAt ℝ U (Real.cos θ)) :
    HasDerivAt (lagrangeTopEffPot I₁ I₃ U p₀ p₂)
      ((p₀ * p₂ * (1 + Real.cos θ ^ 2) - (p₀ ^ 2 + p₂ ^ 2) * Real.cos θ) / (I₁ * Real.sin θ ^ 3) -
        deriv U (Real.cos θ) * Real.sin θ) θ := by
  have hnum : HasDerivAt (fun s ↦ p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos s)
      (2 * p₀ * p₂ * Real.sin θ) θ := (((hasDerivAt_const θ (p₀ ^ 2 + p₂ ^ 2)).sub
        ((Real.hasDerivAt_cos θ).const_mul (2 * p₀ * p₂))).congr_deriv (by ring))
  have hden : HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
    ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)
  have hfull := (((hnum.div hden (pow_ne_zero 2 hsin)).const_mul (1 / (2 * I₁))).add_const
    (lagrangeTopAsymmetry I₁ I₃ p₂)).fun_add (hU.hasDerivAt.comp θ (Real.hasDerivAt_cos θ))
  refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [lagrangeTopEffPot_apply, Pi.div_apply, Function.comp_apply]; ring
  · have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    field_simp [hI₁, hsin]; rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, hs2]; ring

/-- The derivative of `lagrangeTopEffPot` is independent of $I_3$. -/
theorem deriv_lagrangeTopEffPot_eq_round (I₁ I₃ : ℝ) (U : ℝ → ℝ) (p₀ p₂ θ : ℝ) :
    deriv (lagrangeTopEffPot I₁ I₃ U p₀ p₂) θ = deriv (lagrangeTopEffPot I₁ I₁ U p₀ p₂) θ := by
  have hfn : lagrangeTopEffPot I₁ I₃ U p₀ p₂ = fun s ↦
      lagrangeTopEffPot I₁ I₁ U p₀ p₂ s + lagrangeTopAsymmetry I₁ I₃ p₂ := by
    ext s; simp [lagrangeTopEffPot_apply, lagrangeTopAsymmetry_apply]; ring
  rw [hfn, deriv_add_const]

private lemma lagrangeThetaForce_invVel_eq_neg_deriv_effPot {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ} {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    lagrangeThetaForce I₁ I₃ U (q 1) (lagrangeInvVel I₁ I₃ (q, p)) =
      -deriv (lagrangeTopEffPot I₁ I₃ U (p (Pi.single 0 1)) (p (Pi.single 2 1))) (q 1) := by
  rw [(hasDerivAt_lagrangeTopEffPot hI₁ (p (Pi.single 0 1)) (p (Pi.single 2 1)) hsin hU).deriv]
  simp only [lagrangeThetaForce_def, lagrangeInvVel_apply, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hs2 : Real.sin (q 1) ^ 2 = 1 - Real.cos (q 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (q 1)]
  field_simp [hI₁, hI₃, hsin]; rw [show Real.sin (q 1) ^ 4 = (Real.sin (q 1) ^ 2) ^ 2 by ring, hs2]
  ring

/-- Hamiltonian vector field of the Legendre Hamiltonian on the regular chart. -/
theorem hamiltonianVectorField_legendreHamiltonian_lagrangeLagrangian {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ} {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃))
        (q, p) = (lagrangeInvVel I₁ I₃ (q, p), coordDual ![0, -deriv (lagrangeTopEffPot I₁ I₃ U
          (p (Pi.single 0 1)) (p (Pi.single 2 1))) (q 1), 0]) := by
  have hX := TauCeti.hamiltonianVectorField_legendreHamiltonian (z := (q, p))
    (differentiableAt_lagrangeInvVel hI₁ hsin) (differentiableAt_lagrangeLagrangian hU)
    (fderiv_lagrangeLagrangian_vel_lagrangeInvVel hI₁ hI₃ U hsin p)
  rw [hX, fderiv_lagrangeLagrangian_pos hU,
    lagrangeThetaForce_invVel_eq_neg_deriv_effPot hI₁ hI₃ hsin hU p]

/-- On the regular chart, `lagrangeTopPhaseHam` and the Legendre Hamiltonian have equal fields. -/
theorem hamiltonianVectorField_lagrangeTopPhaseHam_eq {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    (U : ℝ → ℝ) {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (p : StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (lagrangeTopPhaseHam I₁ I₃ U) (q, p) =
      TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃))
        (q, p) := by
  refine TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ ?_
  have hopen : IsOpen {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) | Real.sin (z.1 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp ((continuous_apply 1).comp continuous_fst))
  filter_upwards [hopen.mem_nhds hsin] with y hy
  exact (legendreHamiltonian_lagrangeLagrangian_eq hI₁ hI₃ U hy y.2).symm

/-- Predicate asserting that `(q, p)` solves the time-dependent Lagrange-top Hamilton equations
with moments `(I₁ t, I₃ t)` and potential `U t` on an open set `s`. -/
def IsLagrangeTopHamSolOn (I₁ I₃ : ℝ → ℝ) (U : ℝ → ℝ → ℝ)
    (q p : ℝ → Fin 3 → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ (∀ t ∈ s, I₁ t ≠ 0 ∧ I₃ t ≠ 0 ∧ Real.sin (q t 1) ≠ 0) ∧
    (∀ t ∈ s, DifferentiableAt ℝ (U t) (Real.cos (q t 1))) ∧ ∀ t ∈ s,
      HasDerivAt (fun τ ↦ (q τ, coordDual (p τ)))
        (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
          (TauCeti.legendreHamiltonian (lagrangeLagrangian (I₁ t) (I₃ t) (U t))
            (lagrangeInvVel (I₁ t) (I₃ t))) (q t, coordDual (p t))) t

/-- Characterization of `IsLagrangeTopHamSolOn`. -/
@[simp, grind =]
theorem isLagrangeTopHamSolOn_iff {I₁ I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {q p : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} : IsLagrangeTopHamSolOn I₁ I₃ U q p s ↔
      (IsOpen s ∧ (∀ t ∈ s, I₁ t ≠ 0 ∧ I₃ t ≠ 0 ∧ Real.sin (q t 1) ≠ 0) ∧
        (∀ t ∈ s, DifferentiableAt ℝ (U t) (Real.cos (q t 1))) ∧ ∀ t ∈ s,
          HasDerivAt (fun τ ↦ (q τ, coordDual (p τ)))
            (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
              (TauCeti.legendreHamiltonian (lagrangeLagrangian (I₁ t) (I₃ t) (U t))
                (lagrangeInvVel (I₁ t) (I₃ t))) (q t, coordDual (p t))) t) := Iff.rfl

/-- Equivalence of `IsLagrangeTopHamSolOn` with integral curves of `lagrangeTopPhaseHam`. -/
theorem isLagrangeTopHamSolOn_iff_phaseHam {I₁ I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ} :
    IsLagrangeTopHamSolOn I₁ I₃ U q p s ↔
      (IsOpen s ∧ (∀ t ∈ s, I₁ t ≠ 0 ∧ I₃ t ≠ 0 ∧ Real.sin (q t 1) ≠ 0) ∧
        (∀ t ∈ s, DifferentiableAt ℝ (U t) (Real.cos (q t 1))) ∧ ∀ t ∈ s,
          HasDerivAt (fun τ ↦ (q τ, coordDual (p τ)))
            (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
              (lagrangeTopPhaseHam (I₁ t) (I₃ t) (U t)) (q t, coordDual (p t))) t) :=
  and_congr_right fun _ ↦ and_congr_right fun hreg ↦ and_congr_right fun _ ↦
    forall₂_congr fun t ht ↦ by
      obtain ⟨hI₁, hI₃, hsin⟩ := hreg t ht
      rw [hamiltonianVectorField_lagrangeTopPhaseHam_eq hI₁ hI₃ _ hsin]

/-- Coordinate characterization of `IsLagrangeTopHamSolOn`. -/
theorem isLagrangeTopHamSolOn_iff_coords {I₁ I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ} :
    IsLagrangeTopHamSolOn I₁ I₃ U q p s ↔
      (IsOpen s ∧ (∀ t ∈ s, I₁ t ≠ 0 ∧ I₃ t ≠ 0 ∧ Real.sin (q t 1) ≠ 0) ∧
        (∀ t ∈ s, DifferentiableAt ℝ (U t) (Real.cos (q t 1))) ∧ ∀ t ∈ s,
          HasDerivAt (fun τ ↦ q τ 0)
              ((p t 0 - p t 2 * Real.cos (q t 1)) / (I₁ t * Real.sin (q t 1) ^ 2)) t ∧
            HasDerivAt (fun τ ↦ q τ 1) (p t 1 / I₁ t) t ∧
            HasDerivAt (fun τ ↦ q τ 2)
              ((p t 2 - p t 0 * Real.cos (q t 1)) / (I₁ t * Real.sin (q t 1) ^ 2) +
                (1 / I₃ t - 1 / I₁ t) * p t 2) t ∧
            HasDerivAt (fun τ ↦ p τ 0) 0 t ∧
            HasDerivAt (fun τ ↦ p τ 1)
              (-deriv (lagrangeTopEffPot (I₁ t) (I₃ t) (U t) (p t 0) (p t 2)) (q t 1)) t ∧
            HasDerivAt (fun τ ↦ p τ 2) 0 t) := by
  refine and_congr_right fun _ ↦ and_congr_right fun hreg ↦ and_congr_right fun hU ↦
    forall₂_congr fun t ht ↦ ?_
  obtain ⟨hI₁, hI₃, hsin⟩ := hreg t ht
  rw [hamiltonianVectorField_legendreHamiltonian_lagrangeLagrangian hI₁ hI₃ hsin (hU t ht)]
  simp only [coordDual_single, lagrangeInvVel_apply]; constructor
  · intro h; have hq := hasDerivAt_pi.mp h.fst
    have hc := coordDualEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h.snd
    simp only [Function.comp_def, coordDual, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] at hc
    have hp := hasDerivAt_pi.mp hc; exact ⟨hq 0, hq 1, hq 2, hp 0, hp 1, hp 2⟩
  · rintro ⟨hq0, hq1, hq2, hp0, hp1, hp2⟩
    have hq : HasDerivAt q
        ![(p t 0 - p t 2 * Real.cos (q t 1)) / (I₁ t * Real.sin (q t 1) ^ 2), p t 1 / I₁ t,
          (p t 2 - p t 0 * Real.cos (q t 1)) / (I₁ t * Real.sin (q t 1) ^ 2) +
            (1 / I₃ t - 1 / I₁ t) * p t 2] t :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hq0; exact hq1; exact hq2]
    have hp : HasDerivAt p
        ![0, -deriv (lagrangeTopEffPot (I₁ t) (I₃ t) (U t) (p t 0) (p t 2)) (q t 1), 0] t :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hp0; exact hp1; exact hp2]
    exact hq.prodMk (coordDualEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp)

section TrajectoryLemmas

variable {I₁ I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {s u : Set ℝ} (hu_sub : u ⊆ s)
    (hu_conn : IsPreconnected u) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ u) (ht₂ : t₂ ∈ u) : f t₁ = f t₂ := by
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun t ht ↦ (hf t (hu_sub ht)).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hu_conn).convex ht₂ ht₁
  simpa [sub_eq_zero] using hd

/-- Along `IsLagrangeTopHamSolOn`, $p_\varphi$ has zero derivative on `s`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_pPhi_zero (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun τ ↦ p τ 0) 0 t :=
  ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).2.2.2.1

/-- Along `IsLagrangeTopHamSolOn`, $p_\psi$ has zero derivative on `s`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_pPsi_zero (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun τ ↦ p τ 2) 0 t :=
  ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).2.2.2.2.2

/-- Conservation of $p_\varphi$ on any preconnected subset `u ⊆ s`. -/
theorem IsLagrangeTopHamSolOn.pPhi_const (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {u : Set ℝ}
    (hu_sub : u ⊆ s) (hu_conn : IsPreconnected u) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ u) (ht₂ : t₂ ∈ u) :
    p t₁ 0 = p t₂ 0 :=
  const_of_hasDerivAt_zero hu_sub hu_conn (fun _ ↦ h.hasDerivAt_pPhi_zero) ht₁ ht₂

/-- Conservation of $p_\psi$ on any preconnected subset `u ⊆ s`. -/
theorem IsLagrangeTopHamSolOn.pPsi_const (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {u : Set ℝ}
    (hu_sub : u ⊆ s) (hu_conn : IsPreconnected u) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ u) (ht₂ : t₂ ∈ u) :
    p t₁ 2 = p t₂ 2 :=
  const_of_hasDerivAt_zero hu_sub hu_conn (fun _ ↦ h.hasDerivAt_pPsi_zero) ht₁ ht₂

/-- Repaired Hamilton equation for $\varphi$ along `IsLagrangeTopHamSolOn`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_phi (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {t : ℝ}
    (ht : t ∈ s) : HasDerivAt (fun τ ↦ q τ 0) ((p t 0 - p t 2 * Real.cos (q t 1)) /
      (I₁ t * Real.sin (q t 1) ^ 2)) t := ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).1

/-- Repaired Hamilton equation for $\psi$ along `IsLagrangeTopHamSolOn`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_psi (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {t : ℝ}
    (ht : t ∈ s) : HasDerivAt (fun τ ↦ q τ 2) ((p t 2 - p t 0 * Real.cos (q t 1)) /
      (I₁ t * Real.sin (q t 1) ^ 2) + (1 / I₃ t - 1 / I₁ t) * p t 2) t :=
  ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).2.2.1

/-- Reduced 1-DOF equation $\dot\theta = p_\theta / I_1$ along `IsLagrangeTopHamSolOn`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_theta (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {t : ℝ}
    (ht : t ∈ s) : HasDerivAt (fun τ ↦ q τ 1) (p t 1 / I₁ t) t :=
  ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).2.1

/-- Reduced 1-DOF equation $\dot p_\theta = -\partial_\theta U_{\mathrm{eff}}$ along `s`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_pTheta (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s) {t : ℝ}
    (ht : t ∈ s) : HasDerivAt (fun τ ↦ p τ 1) (-deriv (lagrangeTopEffPot (I₁ t) (I₃ t) (U t)
      (p t 0) (p t 2)) (q t 1)) t := ((isLagrangeTopHamSolOn_iff_coords.mp h).2.2.2 t ht).2.2.2.2.1

end TrajectoryLemmas

end HamiltonEquations

/-! ### 4. Liouville integrability, Poisson involution, and $2\pi$-periodic $S^1$ flows -/

section IntegrabilityAndFlows

/-- Momentum observable $p_\varphi$ on the linear cotangent space. -/
def pPhiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : ℝ := z.2 (Pi.single 0 1)

/-- Evaluation formula for `pPhiObs`. -/
@[simp, grind =]
theorem pPhiObs_apply (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    pPhiObs z = z.2 (Pi.single 0 1) := rfl

/-- Momentum observable $p_\psi$ on the linear cotangent space. -/
def pPsiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : ℝ := z.2 (Pi.single 2 1)

/-- Evaluation formula for `pPsiObs`. -/
@[simp, grind =]
theorem pPsiObs_apply (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    pPsiObs z = z.2 (Pi.single 2 1) := rfl

private noncomputable def coordDualObsCLM (i : Fin 3) :
    ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 ↦ ℝ) i 1)).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ)))

/-- Exact `fderiv` of `pPhiObs`. -/
theorem fderiv_pPhiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    fderiv ℝ pPhiObs z = (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0
      1)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ))) :=
  (coordDualObsCLM 0).hasFDerivAt.fderiv

/-- Exact `fderiv` of `pPsiObs`. -/
theorem fderiv_pPsiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    fderiv ℝ pPsiObs z = (ContinuousLinearMap.apply ℝ ℝ (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 2
      1)).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ))) :=
  (coordDualObsCLM 2).hasFDerivAt.fderiv

/-- Hamiltonian vector field of `pPhiObs` is `(e₀, 0)`. -/
@[simp]
theorem hamiltonianVectorField_pPhiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField pPhiObs z =
      (Pi.single 0 1, 0) := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, fderiv_pPhiObs]
  intro v; simp [TauCeti.strongDualCotangentSymplecticForm_apply]

/-- Hamiltonian vector field of `pPsiObs` is `(e₂, 0)`. -/
@[simp]
theorem hamiltonianVectorField_pPsiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField pPsiObs z =
      (Pi.single 2 1, 0) := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, fderiv_pPsiObs]
  intro v; simp [TauCeti.strongDualCotangentSymplecticForm_apply]

/-- Involution of the two cyclic momenta: `{p_φ, p_ψ} = 0`. -/
@[simp]
theorem poissonBracket_pPhiObs_pPsiObs (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket pPhiObs pPsiObs z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, fderiv_pPhiObs,
    hamiltonianVectorField_pPsiObs]; simp

private lemma hasFDerivAt_legendreLagrange {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    HasFDerivAt
      (TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃))
      ((-coordDual ![0, -deriv (lagrangeTopEffPot I₁ I₃ U
          (z.2 (Pi.single 0 1)) (z.2 (Pi.single 2 1))) (z.1 1), 0]).coprod
        (ContinuousLinearMap.apply ℝ ℝ (lagrangeInvVel I₁ I₃ z))) z := by
  have hF := @TauCeti.hasFDerivAt_legendreHamiltonian (Fin 3 → ℝ) _ _
    (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃) z (differentiableAt_lagrangeInvVel hI₁ hsin)
    (differentiableAt_lagrangeLagrangian (v := lagrangeInvVel I₁ I₃ z) hU)
    (fderiv_lagrangeLagrangian_vel_lagrangeInvVel hI₁ hI₃ U hsin z.2)
  rwa [fderiv_lagrangeLagrangian_pos hU,
    lagrangeThetaForce_invVel_eq_neg_deriv_effPot hI₁ hI₃ hsin hU z.2] at hF

/-- Involution `{H_L, p_φ} = 0` on the regular chart. -/
theorem poissonBracket_legendreHamiltonian_pPhiObs {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket (TauCeti.legendreHamiltonian
      (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃)) pPhiObs z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_pPhiObs,
    (hasFDerivAt_legendreLagrange hI₁ hI₃ hsin hU).fderiv]; simp

/-- Involution `{H_L, p_ψ} = 0` on the regular chart. -/
theorem poissonBracket_legendreHamiltonian_pPsiObs {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket (TauCeti.legendreHamiltonian
      (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃)) pPsiObs z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_pPsiObs,
    (hasFDerivAt_legendreLagrange hI₁ hI₃ hsin hU).fderiv]; simp

private lemma lagrangeTopPhaseHam_eventuallyEq_legendre {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    (U : ℝ → ℝ) {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0) :
    lagrangeTopPhaseHam I₁ I₃ U =ᶠ[𝓝 z]
      TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃) := by
  have hopen : IsOpen {y : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) | Real.sin (y.1 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp ((continuous_apply 1).comp continuous_fst))
  filter_upwards [hopen.mem_nhds hsin] with y hy
  exact (legendreHamiltonian_lagrangeLagrangian_eq hI₁ hI₃ U hy y.2).symm

/-- Fr\'echet differentiability of `lagrangeTopPhaseHam` on the regular chart. -/
theorem hasFDerivAt_lagrangeTopPhaseHam {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ}
    {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    HasFDerivAt (lagrangeTopPhaseHam I₁ I₃ U)
      ((-coordDual ![0, -deriv (lagrangeTopEffPot I₁ I₃ U
          (z.2 (Pi.single 0 1)) (z.2 (Pi.single 2 1))) (z.1 1), 0]).coprod
        (ContinuousLinearMap.apply ℝ ℝ (lagrangeInvVel I₁ I₃ z))) z :=
  (hasFDerivAt_legendreLagrange hI₁ hI₃ hsin hU).congr_of_eventuallyEq
    (lagrangeTopPhaseHam_eventuallyEq_legendre hI₁ hI₃ U hsin)

/-- Involution `{lagrangeTopPhaseHam, p_φ} = 0` on the regular chart. -/
theorem poissonBracket_lagrangeTopPhaseHam_pPhiObs {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (lagrangeTopPhaseHam I₁ I₃ U) pPhiObs z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_lagrangeTopPhaseHam hI₁ hI₃ hsin hU).fderiv, hamiltonianVectorField_pPhiObs]; simp

/-- Involution `{lagrangeTopPhaseHam, p_ψ} = 0` on the regular chart. -/
theorem poissonBracket_lagrangeTopPhaseHam_pPsiObs {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)} (hsin : Real.sin (z.1 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (lagrangeTopPhaseHam I₁ I₃ U) pPsiObs z = 0 := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_lagrangeTopPhaseHam hI₁ hI₃ hsin hU).fderiv, hamiltonianVectorField_pPsiObs]; simp

/-- Generic independence of $(H, p_\varphi, p_\psi)$: their differentials at `z` are linearly
independent iff $p_\theta \neq 0$ or $\partial_\theta U_{\mathrm{eff}}(\theta) \neq 0$. -/
theorem linearIndependent_fderiv_lagrangeTopPhaseHam_pPhi_pPsi_iff {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ} {z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)}
    (hsin : Real.sin (z.1 1) ≠ 0) (hU : DifferentiableAt ℝ U (Real.cos (z.1 1))) :
    LinearIndependent ℝ ![fderiv ℝ (lagrangeTopPhaseHam I₁ I₃ U) z,
        fderiv ℝ pPhiObs z, fderiv ℝ pPsiObs z] ↔
      z.2 (Pi.single 1 1) ≠ 0 ∨
        deriv (lagrangeTopEffPot I₁ I₃ U (z.2 (Pi.single 0 1)) (z.2 (Pi.single 2 1)))
          (z.1 1) ≠ 0 := by
  rw [(hasFDerivAt_lagrangeTopPhaseHam hI₁ hI₃ hsin hU).fderiv, fderiv_pPhiObs, fderiv_pPsiObs]
  set dU := deriv (lagrangeTopEffPot I₁ I₃ U (z.2 (Pi.single 0 1)) (z.2 (Pi.single 2 1))) (z.1 1)
  set p₁ := z.2 (Pi.single 1 1); constructor
  · intro hli; by_contra hnot; rw [not_or, not_ne_iff, not_ne_iff] at hnot
    obtain ⟨hp₁0, hdU0⟩ := hnot; let w := lagrangeInvVel I₁ I₃ z
    have hcomb : (1 : ℝ) • ((-coordDual ![0, -dU, 0]).coprod (ContinuousLinearMap.apply ℝ ℝ w)) +
        (-w 0) • coordDualObsCLM 0 + (-w 2) • coordDualObsCLM 2 = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hw1 : w 1 = 0 := by
        simp [w, lagrangeInvVel_apply, show z.2 (Pi.single 1 1) = 0 from hp₁0]
      have hv2 : v.2 w = w 0 * v.2 (Pi.single 0 1) + w 2 * v.2 (Pi.single 2 1) := by
        calc v.2 w = coordDual (fun i ↦ v.2 (Pi.single i 1)) w := by rw [coordDual_fun_single]
          _ = w 0 * v.2 (Pi.single 0 1) + w 2 * v.2 (Pi.single 2 1) := by
            rw [coordDual_apply, hw1]; ring
      simp [coordDualObsCLM, coordDual_apply, hdU0, hv2]
    have hsum : ∑ i : Fin 3, ![1, -w 0, -w 2] i •
        ![((-coordDual ![0, -dU, 0]).coprod (ContinuousLinearMap.apply ℝ ℝ w)),
          coordDualObsCLM 0, coordDualObsCLM 2] i = 0 := by
      rw [Fin.sum_univ_three]; simpa using hcomb
    have hfin := Fintype.linearIndependent_iff.mp hli ![1, -w 0, -w 2] hsum 0; simp at hfin
  · intro hne; rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by
      rcases hne with hp₁ | hdU_ne
      · have hv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (0, coordDual (Pi.single 1 1))) hc
        exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_three, lagrangeInvVel_apply,
          coordDual_apply, p₁] using hv)).resolve_right (div_ne_zero hp₁ hI₁)
      · have hv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (Pi.single 1 1, 0)) hc
        exact (mul_eq_zero.mp (by simpa [Fin.sum_univ_three, coordDual_apply, dU] using
          hv)).resolve_right hdU_ne
    have h1 : c 1 = 0 := by
      simpa [Fin.sum_univ_three, h0, Pi.single_apply] using
        congrArg (fun L : _ →L[ℝ] ℝ ↦ L (0, coordDual (Pi.single 0 1))) hc
    have h2 : c 2 = 0 := by
      simpa [Fin.sum_univ_three, h0, Pi.single_apply] using
        congrArg (fun L : _ →L[ℝ] ℝ ↦ L (0, coordDual (Pi.single 2 1))) hc
    intro i; fin_cases i <;> assumption

/-- Energy conservation for the autonomous Lagrange top on any preconnected subset `u ⊆ s`. -/
theorem IsLagrangeTopHamSolOn.energy_const {I₁ I₃ : ℝ} {U : ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U) q p s)
    {u : Set ℝ} (hu_sub : u ⊆ s) (hu_conn : IsPreconnected u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ u) (ht₂ : t₂ ∈ u) :
    lagrangeTopHam I₁ I₃ U (q t₁ 1) (p t₁) = lagrangeTopHam I₁ I₃ U (q t₂ 1) (p t₂) := by
  have hp := isLagrangeTopHamSolOn_iff_phaseHam.mp h
  have hcon := TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    TauCeti.strongDualCotangentSymplecticForm (H := lagrangeTopPhaseHam I₁ I₃ U)
    (γ := fun τ ↦ (q τ, coordDual (p τ))) hu_conn
    (fun t ht ↦ (hp.2.2.2 t (hu_sub ht)).hasDerivWithinAt) (fun t ht ↦ by
      obtain ⟨hI₁, hI₃, hsin⟩ := hp.2.1 t (hu_sub ht)
      exact (hasFDerivAt_lagrangeTopPhaseHam hI₁ hI₃ hsin
        (hp.2.2.1 t (hu_sub ht))).differentiableAt) ht₂ ht₁
  simpa [lagrangeTopPhaseHam_apply] using hcon

/-- Energy evolution rate $\frac{d}{dt} H(t, q(t), p(t)) = \partial_t H(t, q(t), p(t))$ along a
time-dependent trajectory via `TauCeti`. -/
theorem IsLagrangeTopHamSolOn.hasDerivAt_energy {I₁ I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ} (h : IsLagrangeTopHamSolOn I₁ I₃ U q p s)
    {t : ℝ} (ht : t ∈ s) (hI₁d : DifferentiableAt ℝ I₁ t) (hI₃d : DifferentiableAt ℝ I₃ t)
    (hUd : DifferentiableAt ℝ (Function.uncurry U) (t, Real.cos (q t 1))) :
    HasDerivAt (fun τ ↦ lagrangeTopHam (I₁ τ) (I₃ τ) (U τ) (q τ 1) (p τ))
      (timeFDeriv (Function.uncurry fun τ z ↦ lagrangeTopPhaseHam (I₁ τ) (I₃ τ) (U τ) z) t
        (q t, coordDual (p t))) t := by
  obtain ⟨hI₁, hI₃, hsin⟩ := h.2.1 t ht
  have hp := (isLagrangeTopHamSolOn_iff_phaseHam.mp h).2.2.2 t ht
  let z₀ : ℝ × ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) := (t, (q t, coordDual (p t)))
  let hfst : DifferentiableAt ℝ (fun x : ℝ × ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) ↦ x.1)
      z₀ := (ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ))).differentiableAt
  have hθ : DifferentiableAt ℝ
      (fun x : ℝ × ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) ↦ x.2.1 1) z₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ _))).differentiableAt
  have hcoord : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun x : ℝ × ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) ↦ x.2.2 (Pi.single i 1)) z₀ :=
    fun i ↦ ((coordDualObsCLM i).comp (ContinuousLinearMap.snd ℝ ℝ _)).differentiableAt
  have hI₁' := hI₁d.comp z₀ hfst; have hI₃' := hI₃d.comp z₀ hfst
  have hU' := hUd.comp z₀ (hfst.prodMk hθ.cos)
  have hHd : DifferentiableAt ℝ
      (Function.uncurry fun τ z ↦ lagrangeTopPhaseHam (I₁ τ) (I₃ τ) (U τ) z) z₀ := by
    change DifferentiableAt ℝ (fun x : ℝ × ((Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) ↦
      (1 / (2 * I₁ x.1)) * (x.2.2 (Pi.single 1 1) ^ 2 + (1 / Real.sin (x.2.1 1) ^ 2) *
        (x.2.2 (Pi.single 0 1) ^ 2 + x.2.2 (Pi.single 2 1) ^ 2 -
          2 * x.2.2 (Pi.single 0 1) * x.2.2 (Pi.single 2 1) * Real.cos (x.2.1 1))) +
        (1 / 2) * (1 / I₃ x.1 - 1 / I₁ x.1) * x.2.2 (Pi.single 2 1) ^ 2 +
        U x.1 (Real.cos (x.2.1 1))) z₀
    simp only [div_eq_mul_inv, one_mul]
    exact (((((hI₁'.const_mul 2).inv (mul_ne_zero two_ne_zero hI₁)).fun_mul
        (((hcoord 1).pow 2).fun_add (((hθ.sin.pow 2).inv (pow_ne_zero 2 hsin)).fun_mul
          ((((hcoord 0).pow 2).fun_add ((hcoord 2).pow 2)).fun_sub
            ((((hcoord 0).const_mul 2).fun_mul (hcoord 2)).fun_mul hθ.cos))))).fun_add
        ((((hI₃'.inv hI₃).fun_sub (hI₁'.inv hI₁)).const_mul (2⁻¹ : ℝ)).fun_mul
          ((hcoord 2).pow 2))).fun_add hU')
  simpa [lagrangeTopPhaseHam_apply] using TauCeti.strongDualCotangentSymplecticForm
    |>.hasDerivAt_apply_of_hasDerivAt_hamiltonianVectorField_self
      (H := fun τ z ↦ lagrangeTopPhaseHam (I₁ τ) (I₃ τ) (U τ) z) hHd hp

/-- Global Lipschitz bound (`0`) for the Hamiltonian vector field of `pPhiObs`. -/
theorem lipschitzWith_hamiltonianVectorField_pPhiObs : LipschitzWith (0 : NNReal)
    (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField pPhiObs) := by
  intro x y; simp [hamiltonianVectorField_pPhiObs]

/-- Global Lipschitz bound (`0`) for the Hamiltonian vector field of `pPsiObs`. -/
theorem lipschitzWith_hamiltonianVectorField_pPsiObs : LipschitzWith (0 : NNReal)
    (TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField pPsiObs) := by
  intro x y; simp [hamiltonianVectorField_pPsiObs]

private lemma hamiltonianFlow_coord_apply {F : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) → ℝ}
    {i : Fin 3} {K : NNReal}
    (hX : ∀ z, (TauCeti.strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).hamiltonianVectorField
      F z = (Pi.single i 1, 0))
    (hL : LipschitzWith K
      ((TauCeti.strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).hamiltonianVectorField F))
    (s : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    (TauCeti.strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).hamiltonianFlow F hL s z =
      (z.1 + s • Pi.single i 1, z.2) := by
  let γ : ℝ → (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ) := fun τ ↦ (z.1 + τ • Pi.single i 1, z.2)
  have hγ : ∀ τ, HasDerivAt γ
      ((TauCeti.strongDualCotangentSymplecticForm (V := Fin 3 → ℝ)).hamiltonianVectorField F
        (γ τ)) τ := fun τ ↦ by
    rw [hX]
    exact (by simpa using ((hasDerivAt_id τ).smul_const
      (Pi.single (M := fun _ : Fin 3 ↦ ℝ) i 1)).const_add z.1 :
      HasDerivAt (fun r : ℝ ↦ z.1 + r • Pi.single i 1) (Pi.single i 1) τ).prodMk
      (hasDerivAt_const τ z.2)
  simpa [γ, TauCeti.SymplecticForm.hamiltonianFlow_eq] using
    (TauCeti.eq_flowOfLipschitz hL hγ s).symm

/-- Explicit formula for the $p_\varphi$-flow: shifts $\varphi \mapsto \varphi + s$. -/
theorem hamiltonianFlow_pPhiObs_apply (s : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPhiObs
        lipschitzWith_hamiltonianVectorField_pPhiObs s z = (z.1 + s • Pi.single 0 1, z.2) :=
  hamiltonianFlow_coord_apply hamiltonianVectorField_pPhiObs
    lipschitzWith_hamiltonianVectorField_pPhiObs s z

/-- Explicit formula for the $p_\psi$-flow: shifts $\psi \mapsto \psi + s$. -/
theorem hamiltonianFlow_pPsiObs_apply (s : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPsiObs
        lipschitzWith_hamiltonianVectorField_pPsiObs s z = (z.1 + s • Pi.single 2 1, z.2) :=
  hamiltonianFlow_coord_apply hamiltonianVectorField_pPsiObs
    lipschitzWith_hamiltonianVectorField_pPsiObs s z

/-- The $p_\varphi$-flow preserves `lagrangeTopPhaseHam`. -/
theorem lagrangeTopPhaseHam_hamiltonianFlow_pPhiObs (I₁ I₃ : ℝ) (U : ℝ → ℝ) (s : ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : lagrangeTopPhaseHam I₁ I₃ U
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPhiObs
        lipschitzWith_hamiltonianVectorField_pPhiObs s z) = lagrangeTopPhaseHam I₁ I₃ U z := by
  rw [hamiltonianFlow_pPhiObs_apply, lagrangeTopPhaseHam_add_phi]

/-- The $p_\psi$-flow preserves `lagrangeTopPhaseHam`. -/
theorem lagrangeTopPhaseHam_hamiltonianFlow_pPsiObs (I₁ I₃ : ℝ) (U : ℝ → ℝ) (s : ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) : lagrangeTopPhaseHam I₁ I₃ U
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPsiObs
        lipschitzWith_hamiltonianVectorField_pPsiObs s z) = lagrangeTopPhaseHam I₁ I₃ U z := by
  rw [hamiltonianFlow_pPsiObs_apply, lagrangeTopPhaseHam_add_psi]

/-- The $p_\varphi$-flow preserves `TauCeti.legendreHamiltonian`. -/
theorem legendreHamiltonian_hamiltonianFlow_pPhiObs (I₁ I₃ : ℝ) (U : ℝ → ℝ) (s : ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃)
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPhiObs
        lipschitzWith_hamiltonianVectorField_pPhiObs s z) =
    TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃) z := by
  rw [hamiltonianFlow_pPhiObs_apply, TauCeti.legendreHamiltonian_apply,
    TauCeti.legendreHamiltonian_apply, show lagrangeInvVel I₁ I₃ (z.1 + s • Pi.single 0 1, z.2) =
      lagrangeInvVel I₁ I₃ z by simp [lagrangeInvVel_apply], lagrangeLagrangian_add_phi]

/-- The $p_\psi$-flow preserves `TauCeti.legendreHamiltonian`. -/
theorem legendreHamiltonian_hamiltonianFlow_pPsiObs (I₁ I₃ : ℝ) (U : ℝ → ℝ) (s : ℝ)
    (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃)
      (TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPsiObs
        lipschitzWith_hamiltonianVectorField_pPsiObs s z) =
    TauCeti.legendreHamiltonian (lagrangeLagrangian I₁ I₃ U) (lagrangeInvVel I₁ I₃) z := by
  rw [hamiltonianFlow_pPsiObs_apply, TauCeti.legendreHamiltonian_apply,
    TauCeti.legendreHamiltonian_apply, show lagrangeInvVel I₁ I₃ (z.1 + s • Pi.single 2 1, z.2) =
      lagrangeInvVel I₁ I₃ z by simp [lagrangeInvVel_apply], lagrangeLagrangian_add_psi]

/-- The $p_\varphi$-flow projects on $\mathrm{SO}(3)$ to left rotation by $s$ about $e_z$. -/
theorem eulerZXZ_hamiltonianFlow_pPhiObs (s : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    let z' := TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPhiObs
      lipschitzWith_hamiltonianVectorField_pPhiObs s z
    Dynamics.eulerZXZ (z'.1 0) (z'.1 1) (z'.1 2) =
      Dynamics.rotMatZ s * Dynamics.eulerZXZ (z.1 0) (z.1 1) (z.1 2) := by
  intro z'; simp [show z' = _ from hamiltonianFlow_pPhiObs_apply s z, rotMatZ_mul_eulerZXZ]

/-- The $p_\psi$-flow projects on $\mathrm{SO}(3)$ to right rotation by $s$ about $e_z$. -/
theorem eulerZXZ_hamiltonianFlow_pPsiObs (s : ℝ) (z : (Fin 3 → ℝ) × StrongDual ℝ (Fin 3 → ℝ)) :
    let z' := TauCeti.strongDualCotangentSymplecticForm.hamiltonianFlow pPsiObs
      lipschitzWith_hamiltonianVectorField_pPsiObs s z
    Dynamics.eulerZXZ (z'.1 0) (z'.1 1) (z'.1 2) =
      Dynamics.eulerZXZ (z.1 0) (z.1 1) (z.1 2) * Dynamics.rotMatZ s := by
  intro z'; simp [show z' = _ from hamiltonianFlow_pPsiObs_apply s z, eulerZXZ_mul_rotMatZ]

end IntegrabilityAndFlows

/-! ### 5. Relative equilibria, sleeping-top singularities, equilibria, and witnesses -/

section EquilibriaAndSingularities

/-- Constant-$\theta$ (circular) characterization on an open preconnected set `u ⊆ s`. -/
theorem IsLagrangeTopHamSolOn.const_theta_iff {I₁ I₃ : ℝ} {U : ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s u : Set ℝ}
    (h : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U) q p s)
    (hu_sub : u ⊆ s) (hu_open : IsOpen u) (hu_conn : IsPreconnected u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ u) {θ₀ : ℝ} (hq₀ : q t₀ 1 = θ₀) :
    (∀ t ∈ u, q t 1 = θ₀) ↔ (∀ t ∈ u, p t 1 = 0) ∧
      deriv (lagrangeTopEffPot I₁ I₃ U (p t₀ 0) (p t₀ 2)) θ₀ = 0 := by
  constructor
  · intro hq
    have hp1 : ∀ t ∈ u, p t 1 = 0 := fun t ht ↦ by
      have h0 : HasDerivAt (fun τ ↦ q τ 1) 0 t := (hasDerivAt_const t θ₀).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hu_open.mem_nhds ht) hq)
      exact (div_eq_zero_iff.mp ((h.hasDerivAt_theta (hu_sub ht)).unique h0)).resolve_right
        (h.2.1 t (hu_sub ht)).1
    refine ⟨hp1, ?_⟩
    have hp0 : HasDerivAt (fun τ ↦ p τ 1) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hu_open.mem_nhds ht₀) hp1)
    have hneg := (h.hasDerivAt_pTheta (hu_sub ht₀)).unique hp0
    rw [hq₀] at hneg; linarith
  · rintro ⟨hp1, _⟩ t ht
    exact (const_of_hasDerivAt_zero (s := u) (u := u) Set.Subset.rfl hu_conn
      (fun τ hτ ↦ by simpa [hp1 τ hτ] using h.hasDerivAt_theta (hu_sub hτ)) ht ht₀).trans hq₀

/-- Global circular trajectories on `Set.univ` at any critical point $\theta_0$ of
$U_{\mathrm{eff}}(\cdot; p_\varphi, p_\psi)$ with $\sin\theta_0 \neq 0$. -/
theorem isLagrangeTopHamSolOn_circular {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) (hI₃ : I₃ ≠ 0)
    {U : ℝ → ℝ} {p₀ p₂ θ₀ : ℝ} (hsin : Real.sin θ₀ ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos θ₀))
    (hcrit : deriv (lagrangeTopEffPot I₁ I₃ U p₀ p₂) θ₀ = 0) (φ₀ ψ₀ : ℝ) :
    let ωφ := (p₀ - p₂ * Real.cos θ₀) / (I₁ * Real.sin θ₀ ^ 2)
    let ωψ := (p₂ - p₀ * Real.cos θ₀) / (I₁ * Real.sin θ₀ ^ 2) + (1 / I₃ - 1 / I₁) * p₂
    IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U)
      (fun t ↦ ![φ₀ + ωφ * t, θ₀, ψ₀ + ωψ * t]) (fun _ ↦ ![p₀, 0, p₂]) Set.univ := by
  intro ωφ ωψ; rw [isLagrangeTopHamSolOn_iff_coords]
  refine ⟨isOpen_univ, fun _ _ ↦ ⟨hI₁, hI₃, hsin⟩, fun _ _ ↦ hU, fun t _ ↦ ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_div, hcrit, neg_zero]
  have hφ : HasDerivAt (fun τ ↦ φ₀ + ωφ * τ) ωφ t := by
    simpa using ((hasDerivAt_id t).const_mul ωφ).const_add φ₀
  have hψ : HasDerivAt (fun τ ↦ ψ₀ + ωψ * τ) ωψ t := by
    simpa using ((hasDerivAt_id t).const_mul ωψ).const_add ψ₀
  exact ⟨hφ, hasDerivAt_const t θ₀, hψ,
    hasDerivAt_const t p₀, hasDerivAt_const t (0 : ℝ), hasDerivAt_const t p₂⟩

/-- Along any circular trajectory, the body symmetry axis traces a horizontal circle at height
$\cos\theta_0$. -/
theorem circular_axis_traces_circle (φ : ℝ → ℝ) (θ₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    (Dynamics.eulerZXZ (φ t) θ₀ (ψ t) *ᵥ ![0, 0, 1]) 0 ^ 2 +
        (Dynamics.eulerZXZ (φ t) θ₀ (ψ t) *ᵥ ![0, 0, 1]) 1 ^ 2 = Real.sin θ₀ ^ 2 ∧
      (Dynamics.eulerZXZ (φ t) θ₀ (ψ t) *ᵥ ![0, 0, 1]) 2 = Real.cos θ₀ := by
  rw [Dynamics.eulerZXZ_mulVec_e2]; refine ⟨?_, by simp⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (Real.sin θ₀ ^ 2) * (Real.sin_sq_add_cos_sq (φ t))

/-- Coordinate-singularity factor $(p_\varphi^2 + p_\psi^2 - 2 p_\varphi p_\psi \cos\theta) /
\sin^2\theta$ in `lagrangeTopHam`. -/
noncomputable def lagrangeSingTerm (p₀ p₂ θ : ℝ) : ℝ :=
  (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos θ) / Real.sin θ ^ 2

/-- Evaluation formula for `lagrangeSingTerm`. -/
@[simp, grind =]
theorem lagrangeSingTerm_apply (p₀ p₂ θ : ℝ) : lagrangeSingTerm p₀ p₂ θ =
    (p₀ ^ 2 + p₂ ^ 2 - 2 * p₀ * p₂ * Real.cos θ) / Real.sin θ ^ 2 := rfl

/-- Reflection symmetry connecting $\theta = \pi$ to $\theta = 0$ with $p_\psi \mapsto -p_\psi$. -/
theorem lagrangeSingTerm_shift_pi (p₀ p₂ θ : ℝ) :
    lagrangeSingTerm p₀ p₂ θ = lagrangeSingTerm p₀ (-p₂) (θ - Real.pi) := by
  simp only [lagrangeSingTerm_apply, Real.sin_sub_pi, Real.cos_sub_pi]; ring

private lemma lagrangeSingTerm_split {p₀ p₂ θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    lagrangeSingTerm p₀ p₂ θ =
      (p₀ - p₂) ^ 2 / Real.sin θ ^ 2 + 2 * p₀ * p₂ / (1 + Real.cos θ) := by
  have h1 : 1 + Real.cos θ ≠ 0 := fun h ↦ hsin <| by
    have hsc := Real.sin_sq_add_cos_sq θ; rw [show Real.cos θ = -1 by linarith] at hsc; nlinarith
  simp only [lagrangeSingTerm_apply]; field_simp [hsin, h1]
  rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]; ring

private lemma eventually_sin_ne_zero_punctured : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), Real.sin θ ≠ 0 := by
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
    ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩), self_mem_nhdsWithin] with θ ⟨hlo, hhi⟩ hne hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [Real.pi_pos]
  · exact hne (by simpa using hk.symm)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [Real.pi_pos]

private lemma tendsto_two_mul_div_one_add_cos (p₀ p₂ : ℝ) :
    Filter.Tendsto (fun θ : ℝ ↦ 2 * p₀ * p₂ / (1 + Real.cos θ)) (𝓝[≠] 0) (𝓝 (p₀ * p₂)) := by
  have hc : ContinuousAt (fun θ : ℝ ↦ 2 * p₀ * p₂ / (1 + Real.cos θ)) 0 :=
    continuousAt_const.div (continuousAt_const.add Real.continuous_cos.continuousAt) (by norm_num)
  simpa [Real.cos_zero, show 2 * p₀ * p₂ / (1 + 1) = p₀ * p₂ by ring] using
    hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_abs_mul_add_nhds_atTop {f g : ℝ → ℝ} {l : Filter ℝ} {c a : ℝ} (hc : c ≠ 0)
    (hf : Filter.Tendsto f l Filter.atTop) (hg : Filter.Tendsto g l (𝓝 a)) :
    Filter.Tendsto (fun x ↦ |c * f x + g x|) l Filter.atTop := by
  rw [Filter.tendsto_atTop] at hf ⊢; intro b; have hca : 0 < |c| := abs_pos.mpr hc
  filter_upwards [hf ((b + |a| + 1) / |c|), hg (Metric.ball_mem_nhds a zero_lt_one)] with x hfx hgx
  have hgx' : |g x - a| < 1 := by simpa [Real.dist_eq] using hgx
  have h1 : b + |a| + 1 ≤ |c| * f x := by rw [mul_comm]; exact (div_le_iff₀ hca).mp hfx
  have h2 : |c| * f x ≤ |c| * |f x| := mul_le_mul_of_nonneg_left (le_abs_self _) hca.le
  have h3 : |c * f x| ≤ |c * f x + g x| + |g x| := by
    simpa [abs_neg] using abs_add_le (c * f x + g x) (-g x)
  have h4 : |g x| ≤ |a| + 1 := by
    have htr := abs_add_le (g x - a) a; simp only [sub_add_cancel] at htr; linarith
  rw [abs_mul] at h3; linarith

/-- Finite limit of `lagrangeSingTerm` as $\theta \to 0$ when $p_\varphi = p_\psi$. -/
theorem tendsto_lagrangeSingTerm_zero_of_eq {p₀ p₂ : ℝ} (heq : p₀ = p₂) :
    Filter.Tendsto (lagrangeSingTerm p₀ p₂) (𝓝[≠] 0) (𝓝 (p₀ ^ 2)) := by
  subst heq
  have hlim : Filter.Tendsto (fun θ : ℝ ↦ 2 * p₀ * p₀ / (1 + Real.cos θ)) (𝓝[≠] 0)
      (𝓝 (p₀ ^ 2)) := by simpa [sq] using tendsto_two_mul_div_one_add_cos p₀ p₀
  refine hlim.congr' ?_
  filter_upwards [eventually_sin_ne_zero_punctured] with θ hsin
  rw [lagrangeSingTerm_split hsin]; simp

/-- Divergence of `lagrangeSingTerm` to $+\infty$ as $\theta \to 0$ when $p_\varphi \neq p_\psi$. -/
theorem tendsto_lagrangeSingTerm_zero_atTop_of_ne {p₀ p₂ : ℝ} (hne : p₀ ≠ p₂) :
    Filter.Tendsto (lagrangeSingTerm p₀ p₂) (𝓝[≠] 0) Filter.atTop := by
  have hcont : ContinuousAt (fun θ : ℝ ↦ Real.sin θ ^ 2) 0 :=
    (Real.continuous_sin.pow 2).continuousAt
  have hsin2 : Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [Real.sin_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_sin_ne_zero_punctured.mono fun _ h ↦ sq_pos_of_ne_zero h)
  have h1 := hsin2.inv_tendsto_nhdsGT_zero.const_mul_atTop (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hsum : Filter.Tendsto (fun θ ↦ (p₀ - p₂) ^ 2 * (Real.sin θ ^ 2)⁻¹ +
      2 * p₀ * p₂ / (1 + Real.cos θ)) (𝓝[≠] 0) Filter.atTop := by
    rw [Filter.tendsto_atTop] at h1 ⊢; intro b
    filter_upwards [h1 (b - (p₀ * p₂ - 1)), (tendsto_two_mul_div_one_add_cos p₀ p₂)
      (Ioi_mem_nhds (sub_one_lt (p₀ * p₂)))] with θ h1θ h2θ
    change b - (p₀ * p₂ - 1) ≤ (p₀ - p₂) ^ 2 * (Real.sin θ ^ 2)⁻¹ at h1θ
    have h2θ' : p₀ * p₂ - 1 < 2 * p₀ * p₂ / (1 + Real.cos θ) := h2θ; linarith
  refine hsum.congr' ?_
  filter_upwards [eventually_sin_ne_zero_punctured] with θ hsin
  rw [lagrangeSingTerm_split hsin, div_eq_mul_inv ((p₀ - p₂) ^ 2)]

private lemma tendsto_sub_pi_punctured :
    Filter.Tendsto (fun θ : ℝ ↦ θ - Real.pi) (𝓝[≠] Real.pi) (𝓝[≠] 0) := by
  have hc : ContinuousAt (fun θ : ℝ ↦ θ - Real.pi) Real.pi :=
    continuousAt_id.sub continuousAt_const
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with θ hθ; exact sub_ne_zero.mpr hθ)

private lemma isBoundedUnder_abs_iff_of_sing {l : Filter ℝ} [l.NeBot] {s g : ℝ → ℝ}
    {c a : ℝ} (hc : c ≠ 0) (hs : Filter.Tendsto s l (𝓝[≠] 0))
    (hg : Filter.Tendsto g l (𝓝 a)) (p₀ p₂ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) l (fun θ ↦ |c * lagrangeSingTerm p₀ p₂ (s θ) + g θ|) ↔
      p₀ = p₂ := by
  constructor
  · intro hb; by_contra hne
    exact Filter.not_isBoundedUnder_of_tendsto_atTop (tendsto_abs_mul_add_nhds_atTop hc
      ((tendsto_lagrangeSingTerm_zero_atTop_of_ne hne).comp hs) hg) hb
  · intro heq
    exact ((((tendsto_lagrangeSingTerm_zero_of_eq heq).comp hs).const_mul c).add
      hg).abs.isBoundedUnder_le

/-- Boundedness of `lagrangeSingTerm` as $\theta \to 0$ holds iff $p_\varphi = p_\psi$. -/
theorem isBoundedUnder_lagrangeSingTerm_zero_iff (p₀ p₂ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] 0) (fun θ ↦ |lagrangeSingTerm p₀ p₂ θ|) ↔ p₀ = p₂ := by
  simpa using isBoundedUnder_abs_iff_of_sing (l := 𝓝[≠] (0 : ℝ)) (s := id) (g := fun _ ↦ 0)
    one_ne_zero Filter.tendsto_id tendsto_const_nhds p₀ p₂

/-- Boundedness of `lagrangeSingTerm` as $\theta \to \pi$ holds iff $p_\varphi = -p_\psi$. -/
theorem isBoundedUnder_lagrangeSingTerm_pi_iff (p₀ p₂ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] Real.pi) (fun θ ↦ |lagrangeSingTerm p₀ p₂ θ|) ↔
      p₀ = -p₂ := by
  have hrew : (fun θ ↦ |lagrangeSingTerm p₀ p₂ θ|) =
      fun θ ↦ |lagrangeSingTerm p₀ (-p₂) (θ - Real.pi)| :=
    funext fun θ ↦ by rw [lagrangeSingTerm_shift_pi]
  rw [hrew]
  simpa using isBoundedUnder_abs_iff_of_sing (l := 𝓝[≠] Real.pi)
    (s := fun θ ↦ θ - Real.pi) (g := fun _ ↦ 0) one_ne_zero tendsto_sub_pi_punctured
    tendsto_const_nhds p₀ (-p₂)

private lemma isBoundedUnder_lagrangeTopHam_aux {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) {U : ℝ → ℝ}
    (θ₀ : ℝ) (hU : ContinuousAt U (Real.cos θ₀)) {l : Filter ℝ} [l.NeBot]
    (hlim : Filter.Tendsto id l (𝓝 θ₀)) {s : ℝ → ℝ} (hs : Filter.Tendsto s l (𝓝[≠] 0))
    {p₀ p₁ p₂ p₂' : ℝ}
    (hrew : ∀ θ, lagrangeSingTerm p₀ p₂ θ = lagrangeSingTerm p₀ p₂' (s θ)) :
    Filter.IsBoundedUnder (· ≤ ·) l
        (fun θ ↦ |lagrangeTopHam I₁ I₃ U θ ![p₀, p₁, p₂]|) ↔ p₀ = p₂' := by
  have hsplit : ∀ θ, lagrangeTopHam I₁ I₃ U θ ![p₀, p₁, p₂] =
      (1 / (2 * I₁)) * lagrangeSingTerm p₀ p₂' (s θ) +
        ((1 / (2 * I₁)) * p₁ ^ 2 + lagrangeTopAsymmetry I₁ I₃ p₂ + U (Real.cos θ)) := fun θ ↦ by
    rw [← hrew θ]; simp [lagrangeTopHam_apply, lagrangeSingTerm_apply, lagrangeTopAsymmetry_apply]
    ring
  simp_rw [hsplit]
  exact isBoundedUnder_abs_iff_of_sing (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hI₁)) hs
    (tendsto_const_nhds.add ((hU.comp Real.continuous_cos.continuousAt).tendsto.comp hlim)) p₀ p₂'

/-- Boundedness of the full Hamiltonian as $\theta \to 0$ requires $p_\varphi = p_\psi$. -/
theorem isBoundedUnder_lagrangeTopHam_zero_iff {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) {U : ℝ → ℝ}
    (hU : ContinuousAt U 1) (p₀ p₁ p₂ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] 0)
        (fun θ ↦ |lagrangeTopHam I₁ I₃ U θ ![p₀, p₁, p₂]|) ↔ p₀ = p₂ :=
  isBoundedUnder_lagrangeTopHam_aux hI₁ 0 (by simpa [Real.cos_zero] using hU)
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) Filter.tendsto_id (fun _ ↦ rfl)

/-- Boundedness of the full Hamiltonian as $\theta \to \pi$ requires $p_\varphi = -p_\psi$. -/
theorem isBoundedUnder_lagrangeTopHam_pi_iff {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0) {U : ℝ → ℝ}
    (hU : ContinuousAt U (-1)) (p₀ p₁ p₂ : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] Real.pi)
        (fun θ ↦ |lagrangeTopHam I₁ I₃ U θ ![p₀, p₁, p₂]|) ↔ p₀ = -p₂ :=
  isBoundedUnder_lagrangeTopHam_aux hI₁ Real.pi (by simpa [Real.cos_pi] using hU)
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_sub_pi_punctured
    (lagrangeSingTerm_shift_pi p₀ p₂)

/-- Legendre map momentum relation $p_\varphi = p_\psi$ at $\theta = 0$. -/
theorem linearLegendreMap_lagrangeLagrangian_theta_zero (I₁ I₃ : ℝ) (U : ℝ → ℝ) {q v : Fin 3 → ℝ}
    (hq : q 1 = 0) :
    (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 0 1) =
      (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 2 1) := by
  obtain ⟨h0, _, h2⟩ := linearLegendreMap_lagrangeLagrangian_apply_single I₁ I₃ U q v
  rw [h0, h2, hq, Real.sin_zero, Real.cos_zero]; ring

/-- Legendre map relation $p_\varphi = -p_\psi$ at $\theta = \pi$. -/
theorem linearLegendreMap_lagrangeLagrangian_theta_pi (I₁ I₃ : ℝ) (U : ℝ → ℝ) {q v : Fin 3 → ℝ}
    (hq : q 1 = Real.pi) :
    (TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 0 1) =
      -(TauCeti.linearLegendreMap (lagrangeLagrangian I₁ I₃ U) (q, v)).2 (Pi.single 2 1) := by
  obtain ⟨h0, _, h2⟩ := linearLegendreMap_lagrangeLagrangian_apply_single I₁ I₃ U q v
  rw [h0, h2, hq, Real.sin_pi, Real.cos_pi]; ring

/-- Upright and inverted sleeping-top motions on $\mathrm{SO}(3)$ have axis $\pm e_z$ and body
angular velocity `(0, 0, ω)`. -/
theorem sleepingTop_so3_axis_and_bodyAngularVel (φ₀ ω t : ℝ) :
    let Rup : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ ↦ Dynamics.eulerZXZ φ₀ 0 (ω * τ)
    let Rdown : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ ↦ Dynamics.eulerZXZ φ₀ Real.pi (ω * τ)
    Rup t *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧ Rdown t *ᵥ ![0, 0, 1] = ![0, 0, -1] ∧
      Dynamics.bodyAngularVel (Rup t) (Dynamics.matrixEntryDeriv Rup t) = ![0, 0, ω] ∧
      Dynamics.bodyAngularVel (Rdown t) (Dynamics.matrixEntryDeriv Rdown t) = ![0, 0, ω] := by
  intro Rup Rdown
  have hψ : HasDerivAt (fun τ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  have hdup := Dynamics.hasDerivAt_eulerZXZ (hasDerivAt_const t φ₀) (hasDerivAt_const t (0 : ℝ)) hψ
  have hddn := Dynamics.hasDerivAt_eulerZXZ (hasDerivAt_const t φ₀) (hasDerivAt_const t Real.pi) hψ
  refine ⟨by rw [Dynamics.eulerZXZ_mulVec_e2]; simp [Real.sin_zero, Real.cos_zero],
    by rw [Dynamics.eulerZXZ_mulVec_e2]; simp [Real.sin_pi, Real.cos_pi], ?_, ?_⟩
  · simpa [Real.sin_zero] using Dynamics.bodyAngularVel_eulerZXZ (hasDerivAt_const t φ₀)
      (hasDerivAt_const t (0 : ℝ)) hψ fun i j ↦ (Dynamics.matrixEntryDeriv_eq hdup).symm ▸ hdup i j
  · simpa [Real.sin_pi] using Dynamics.bodyAngularVel_eulerZXZ (hasDerivAt_const t φ₀)
      (hasDerivAt_const t Real.pi) hψ fun i j ↦ (Dynamics.matrixEntryDeriv_eq hddn).symm ▸ hddn i j

/-- Specialization of `lagrangeTopEffPot` at $p_\varphi = p_\psi = 0$. -/
theorem lagrangeTopEffPot_zero_zero (I₁ I₃ : ℝ) (U : ℝ → ℝ) (θ : ℝ) :
    lagrangeTopEffPot I₁ I₃ U 0 0 θ = U (Real.cos θ) := by
  simp [lagrangeTopEffPot_apply, lagrangeTopAsymmetry_apply]

/-- Critical points of $\theta \mapsto U(\cos\theta)$ occur iff $\sin\theta_0 = 0$ or
$U'(\cos\theta_0) = 0$. -/
theorem deriv_potential_comp_cos_eq_zero_iff {U : ℝ → ℝ} {θ₀ : ℝ}
    (hU : DifferentiableAt ℝ U (Real.cos θ₀)) :
    deriv (fun θ ↦ U (Real.cos θ)) θ₀ = 0 ↔ Real.sin θ₀ = 0 ∨ deriv U (Real.cos θ₀) = 0 := by
  change deriv (U ∘ Real.cos) θ₀ = 0 ↔ _
  rw [(hU.hasDerivAt.comp θ₀ (Real.hasDerivAt_cos θ₀)).deriv]; simp [mul_eq_zero, or_comm]

/-- Equilibria of `lagrangeTopPhaseHam` on $p_\varphi = p_\psi = 0$ occur iff $p_\theta = 0$ and
$U'(\cos\theta) = 0$. -/
theorem hamiltonianVectorField_eq_zero_iff_of_pPhi_pPsi_zero {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ} {q : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (q 1))) {p : StrongDual ℝ (Fin 3 → ℝ)}
    (hp0 : p (Pi.single 0 1) = 0) (hp2 : p (Pi.single 2 1) = 0) :
    TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
        (lagrangeTopPhaseHam I₁ I₃ U) (q, p) = 0 ↔
      p (Pi.single 1 1) = 0 ∧ deriv U (Real.cos (q 1)) = 0 := by
  rw [hamiltonianVectorField_lagrangeTopPhaseHam_eq hI₁ hI₃ U hsin p,
    hamiltonianVectorField_legendreHamiltonian_lagrangeLagrangian hI₁ hI₃ hsin hU p, hp0, hp2]
  have hzero : lagrangeTopEffPot I₁ I₃ U 0 0 = U ∘ Real.cos :=
    funext fun _ ↦ lagrangeTopEffPot_zero_zero _ _ _ _
  rw [hzero, (hU.hasDerivAt.comp (q 1) (Real.hasDerivAt_cos (q 1))).deriv, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hv, hdp⟩
    have hp1 : p (Pi.single 1 1) = 0 := by
      simpa [lagrangeInvVel_apply, hI₁] using congrArg (fun x : Fin 3 → ℝ ↦ x 1) hv
    have h2 := congrArg (fun α : StrongDual ℝ (Fin 3 → ℝ) ↦ α (Pi.single 1 1)) hdp
    simp only [coordDual_single, Matrix.cons_val_one, Matrix.cons_val_zero, zero_apply,
      mul_neg, neg_neg] at h2
    exact ⟨hp1, (mul_eq_zero.mp h2).resolve_right hsin⟩
  · rintro ⟨hp1, hdu⟩
    exact ⟨by ext i; fin_cases i <;> simp [lagrangeInvVel_apply, hp0, hp1, hp2],
      by ext v; simp [coordDual_apply, hdu]⟩

/-- Global equilibria on `Set.univ` for $p_\varphi = p_\psi = 0$ at critical points
$U'(\cos\theta_0) = 0$ with $\sin\theta_0 \neq 0$. -/
theorem isLagrangeTopHamSolOn_equilibrium_of_pPhi_pPsi_zero {I₁ I₃ : ℝ} (hI₁ : I₁ ≠ 0)
    (hI₃ : I₃ ≠ 0) {U : ℝ → ℝ} {q₀ : Fin 3 → ℝ} (hsin : Real.sin (q₀ 1) ≠ 0)
    (hU : DifferentiableAt ℝ U (Real.cos (q₀ 1))) (hcrit : deriv U (Real.cos (q₀ 1)) = 0) :
    IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U)
      (fun _ ↦ q₀) (fun _ ↦ 0) Set.univ := by
  rw [isLagrangeTopHamSolOn_iff_phaseHam]
  refine ⟨isOpen_univ, fun _ _ ↦ ⟨hI₁, hI₃, hsin⟩, fun _ _ ↦ hU, fun t _ ↦ ?_⟩
  have hz := (hamiltonianVectorField_eq_zero_iff_of_pPhi_pPsi_zero hI₁ hI₃ hsin hU
    (p := coordDual (0 : Fin 3 → ℝ)) (by simp [coordDual_apply])
    (by simp [coordDual_apply])).mpr ⟨by simp [coordDual_apply], hcrit⟩
  rw [hz]; exact hasDerivAt_const t (q₀, coordDual (0 : Fin 3 → ℝ))

/-- Non-degenerate intended-domain witness: for $(I_1, I_3) = (1, 2)$, $U(z) = z$,
$\theta_0 = \pi/3$, and $(p_\varphi, p_\psi) = (9/4, 3/2)$, $U_{\mathrm{eff}}$ is critical at
$\theta_0$ and yields a global circular trajectory on `Set.univ`. -/
theorem lagrangeTop_circular_witness :
    let U := harmonicPotential 1 0
    deriv (lagrangeTopEffPot 1 2 U (9 / 4) (3 / 2)) (Real.pi / 3) = 0 ∧
      IsLagrangeTopHamSolOn (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ U)
        (fun t ↦ ![2 * t, Real.pi / 3, -(1 / 4) * t]) (fun _ ↦ ![9 / 4, 0, 3 / 2]) Set.univ ∧
      (9 / 4 : ℝ) ≠ 3 / 2 ∧ (9 / 4 : ℝ) ≠ -(3 / 2) := by
  intro U
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  have hU : DifferentiableAt ℝ U (Real.cos (Real.pi / 3)) :=
    (hasDerivAt_harmonicPotential 1 0 _).differentiableAt
  have hcrit : deriv (lagrangeTopEffPot 1 2 U (9 / 4) (3 / 2)) (Real.pi / 3) = 0 := by
    rw [(hasDerivAt_lagrangeTopEffPot one_ne_zero (9 / 4) (3 / 2) hsin hU).deriv,
      (hasDerivAt_harmonicPotential 1 0 _).deriv, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); field_simp; nlinarith [hsq]
  refine ⟨hcrit, ?_, by norm_num, by norm_num⟩
  have hωφ : (9 / 4 - 3 / 2 * Real.cos (Real.pi / 3)) / (1 * Real.sin (Real.pi / 3) ^ 2) = 2 := by
    rw [Real.cos_pi_div_three, Real.sq_sin_pi_div_three]; norm_num
  have hωψ : (3 / 2 - 9 / 4 * Real.cos (Real.pi / 3)) / (1 * Real.sin (Real.pi / 3) ^ 2) +
      (1 / 2 - 1 / 1) * (3 / 2) = -(1 / 4) := by
    rw [Real.cos_pi_div_three, Real.sq_sin_pi_div_three]; norm_num
  simpa only [hωφ, hωψ, zero_add] using
    isLagrangeTopHamSolOn_circular one_ne_zero two_ne_zero hsin hU hcrit 0 0

/-- Counterexample witness showing that replacing $\dot\varphi$ with the source's printed
$(p_\varphi - 2 p_\psi \cos\theta)/(I_1 \sin^2\theta)$ formula fails Hamilton's equations. -/
theorem lagrangeTop_printed_phi_not_hamiltonian :
    ¬ IsLagrangeTopHamSolOn (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ harmonicPotential 1 0)
        (fun t ↦ ![1 * t, Real.pi / 3, -(1 / 4) * t]) (fun _ ↦ ![9 / 4, 0, 3 / 2]) Set.univ := by
  intro h
  have hd1 : HasDerivAt (fun τ : ℝ ↦ (![1 * τ, Real.pi / 3, -(1 / 4) * τ] : Fin 3 → ℝ) 0) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 1
  have heq := hd1.unique (h.hasDerivAt_phi (Set.mem_univ (0 : ℝ)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.cos_pi_div_three, Real.sq_sin_pi_div_three] at heq; norm_num at heq

end EquilibriaAndSingularities

end Papers.arxiv_2310_05533
