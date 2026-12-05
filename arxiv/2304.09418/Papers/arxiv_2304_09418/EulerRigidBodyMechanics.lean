module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerEquations
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Moving-Frame Rigid-Body Mechanics, Rayleigh Viscous Decay, and Jacobi Elliptic Orbits

Formalization in Lean under standard Lean axioms of the moving-frame Euler rigid-body torque
balance, Rayleigh viscous angular-momentum decay, kinetic-energy dissipation, classical Jacobi
elliptic reduction, and free and dissipative rotation benchmarks from Uditnarayan Kouskiya and
Amit Acharya, *"Hidden convexity in the heat, linear transport, and Euler's rigid body equations:
A computational approach"*, `arXiv:2304.09418v1` (`https://arxiv.org/abs/2304.09418`).

## Main declarations

- **Principal-axis coupling, moving-frame torque balance, and Rayleigh viscous decay**:
  `eulerCoeff`, `eulerCoeff_def`, `eulerCoeff_apply`, `eulerCoeff_zero`, `eulerCoeff_one`,
  `eulerCoeff_two`, `sum_eulerCoeff`, `sum_mul_eulerCoeff`,
  `hasDerivAt_spatialAngularMomentum_eq_mulVec`,
  `hasDerivAt_spatialAngularMomentum_iff_eulerTorque`,
  `hasDerivAt_spatialAngularMomentum_damped_iff`, `IsDampedEulerSolution`,
  `isDampedEulerSolution_def`, `isDampedEulerSolution_iff`, `isDampedEulerSolution_zero_iff`,
  `hasDerivAt_angularMomentumNormSq_of_isDampedEulerSolution`,
  `angularMomentumNormSq_of_isDampedEulerSolution`,
  `sqrt_angularMomentumNormSq_of_isDampedEulerSolution`,
  `hasDerivAt_rotKineticEnergy_of_isDampedEulerSolution`,
  `rotKineticEnergy_deriv_nonpos_of_isDampedEulerSolution`,
  `antitone_rotKineticEnergy_of_isDampedEulerSolution`,
  `angularMomentumNormSq_const_of_isDampedEulerSolution_zero`,
  `sqrt_angularMomentumNormSq_const_of_isDampedEulerSolution_zero`,
  `rotKineticEnergy_const_of_isDampedEulerSolution_zero`,
  `example2Inertia`, `example2Inertia_def`, `example2Init`, `example2Init_def`,
  `example2Viscosity`, `example2Viscosity_def`, `angularMomentum_decay_example2`.
- **Classical Jacobi elliptic reduction and free-rotation benchmark**:
  `sq_zero_and_sq_two_of_invariants`, `deriv_one_sq_of_isDampedEulerSolution_zero`,
  `rescaled_mid_jacobiSn_ode`, `jacobiAm_sn_cn_dn_identities`, `classicalEulerJacobiCurve`,
  `classicalEulerJacobiCurve_def`, `classicalEulerJacobiCurve_apply_zero`,
  `classicalEulerJacobiCurve_apply_one`, `classicalEulerJacobiCurve_apply_two`,
  `classicalEulerJacobiCurve_eq_eulerJacobiCurve`,
  `isDampedEulerSolution_classicalEulerJacobiCurve`,
  `example1Inertia`, `example1Inertia_def`, `example1Init`, `example1Init_def`,
  `example1ExactSol`, `example1ExactSol_def`, `example1_parameters`, `example1_unique_solution`,
  `eulerVecPctError`, `eulerVecPctError_def`, `eulerVecPctError_apply`,
  `eulerVecPctError_nonneg`, `eulerVecPctError_self`, `eulerVecPctError_eq_zero_iff`.

## Source correspondence

Read against `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`):
- Appendix C (`\label{app}`, `\eqref{eq:angular_mom}`–`\eqref{eq:euler_free_equations}`,
  lines 1246–1296) and Section 5.3.2 (Example 2, lines 1040–1088): moving-frame torque balance,
  Rayleigh viscous damping, exact exponential decay $L(t) = L(0)e^{-\nu t}$, kinetic-energy
  dissipation, free-rotation conservation laws, and dissipative benchmark parameters
  $I = [1, 2, 5]$, $\omega_0 = [5, 3, 0]$, $\nu = 0.4$.
- Appendix D (`\label{app2}`, `\eqref{eq:euler_substitution}`–`\eqref{eq:app2_elliptic_sn}`,
  lines 1298–1362) and Section 5.3.1 (Example 1, lines 989–1038): algebraic elimination of
  $\omega_1^2, \omega_3^2$, reduced quartic and rescaled Jacobi $\mathrm{sn}$ ODEs, Legendre
  elliptic amplitude and closed-form Jacobi curve, global Cauchy uniqueness and conservation of
  $E = 14$, $L = \sqrt{82}$ on $I = [1, 2, 3]$, $\omega_0 = [1, 0, 3]$, and relative vector
  percentage error.

-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

open scoped Matrix

/-! ### 1. Moving-frame torque balance and Rayleigh viscous damping -/

section MovingFrameAndDamping

/-- Principal-axis inertia coupling coefficient $c_i = I_{i+2} - I_{i+1}$ with indices modulo $3$
in `Fin 3`. -/
def eulerCoeff (I : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  I (i + 2) - I (i + 1)

/-- Definitional expansion of `eulerCoeff`. -/
theorem eulerCoeff_def (I : Fin 3 → ℝ) (i : Fin 3) :
    eulerCoeff I i = I (i + 2) - I (i + 1) := by rfl

/-- Evaluation of `eulerCoeff`. -/
@[simp, grind =]
theorem eulerCoeff_apply (I : Fin 3 → ℝ) (i : Fin 3) :
    eulerCoeff I i = I (i + 2) - I (i + 1) := by rfl

/-- Coordinate value `eulerCoeff I 0 = I 2 - I 1`. -/
theorem eulerCoeff_zero (I : Fin 3 → ℝ) : eulerCoeff I 0 = I 2 - I 1 := by rfl

/-- Coordinate value `eulerCoeff I 1 = I 0 - I 2`. -/
theorem eulerCoeff_one (I : Fin 3 → ℝ) : eulerCoeff I 1 = I 0 - I 2 := by rfl

/-- Coordinate value `eulerCoeff I 2 = I 1 - I 0`. -/
theorem eulerCoeff_two (I : Fin 3 → ℝ) : eulerCoeff I 2 = I 1 - I 0 := by rfl

/-- Cyclic cancellation $\sum_{i=0}^2 c_i = 0$ of the principal inertia differences. -/
theorem sum_eulerCoeff (I : Fin 3 → ℝ) : ∑ i : Fin 3, eulerCoeff I i = 0 := by
  simp only [Fin.sum_univ_three, eulerCoeff_zero, eulerCoeff_one, eulerCoeff_two]
  ring

/-- Weighted cyclic cancellation $\sum_{i=0}^2 I_i c_i = 0$ of the principal inertia differences. -/
theorem sum_mul_eulerCoeff (I : Fin 3 → ℝ) : ∑ i : Fin 3, I i * eulerCoeff I i = 0 := by
  simp only [Fin.sum_univ_three, eulerCoeff_zero, eulerCoeff_one, eulerCoeff_two]
  ring

private lemma diagonal_mulVec_add_cross_apply (I ω ω' : Fin 3 → ℝ) (i : Fin 3) :
    (Matrix.diagonal I *ᵥ ω' + ω ⨯₃ (Matrix.diagonal I *ᵥ ω)) i =
      I i * ω' i + eulerCoeff I i * (ω (i + 1) * ω (i + 2)) := by
  fin_cases i <;>
    simp [Matrix.mulVec_diagonal, crossProduct] <;>
    ring

private lemma mulVec_inj_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {u v : Fin 3 → ℝ} :
    R *ᵥ u = R *ᵥ v ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hRt := congrArg (fun w ↦ Rᵀ *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR,
    Matrix.one_mulVec] using hRt

/-- Convected time-derivative formula for spatial angular momentum $L(s) = R(s)\,\mathrm{diag}(I)
\omega(s)$ along a locally orthogonal moving frame $R(s) \in \mathrm{O}(3)$. -/
theorem hasDerivAt_spatialAngularMomentum_eq_mulVec {I : Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hω_body : ω t = Dynamics.bodyAngularVel (R t) R')
    (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ R s *ᵥ (Matrix.diagonal I *ᵥ ω s))
      (R t *ᵥ (Matrix.diagonal I *ᵥ ω' + ω t ⨯₃ (Matrix.diagonal I *ᵥ ω t))) t := by
  have hL := Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hO hR
    (Dynamics.hasDerivAt_const_mulVec (Matrix.diagonal I) hω)
  rwa [← hω_body] at hL

/-- Moving-frame Euler torque balance: along a locally orthogonal frame $R(s) \in \mathrm{O}(3)$
with body angular velocity $\omega(t) = \mathrm{bodyAngularVel}(R(t), R')$ and curve derivative
$\omega'$ at $t$, spatial angular momentum $s \mapsto R(s)\,\mathrm{diag}(I)\omega(s)$ has
derivative $R(t) N_{\mathrm{body}}$ at $t$ if and only if
$I_i \omega'_i + c_i \omega_{i+1}\omega_{i+2} = N_{\mathrm{body}, i}$ for every $i$. -/
theorem hasDerivAt_spatialAngularMomentum_iff_eulerTorque {I : Fin 3 → ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ} {ω' N_body : Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hω_body : ω t = Dynamics.bodyAngularVel (R t) R')
    (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ R s *ᵥ (Matrix.diagonal I *ᵥ ω s)) (R t *ᵥ N_body) t ↔
      ∀ i : Fin 3, I i * ω' i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) = N_body i := by
  have hconv := hasDerivAt_spatialAngularMomentum_eq_mulVec (I := I) hO hR hω_body hω
  constructor
  · intro hN i
    have heq := (mulVec_inj_of_mem_orthogonalGroup hO.self_of_nhds).mp (hconv.unique hN)
    rw [← diagonal_mulVec_add_cross_apply, heq]
  · intro hcoord
    refine hconv.congr_deriv ?_
    congr 1
    ext i
    rw [diagonal_mulVec_add_cross_apply, hcoord i]

/-- Moving-frame equivalence for Rayleigh viscous damping torque $N = -\nu L$: spatial angular
momentum $L(s) = R(s)\,\mathrm{diag}(I)\omega(s)$ satisfies $\dot{L}(t) = -\nu L(t)$ if and only if
$I_i \omega'_i + c_i \omega_{i+1}\omega_{i+2} + \nu I_i \omega_i = 0$ for every $i$. -/
theorem hasDerivAt_spatialAngularMomentum_damped_iff {I : Fin 3 → ℝ} {ν : ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ} {ω' : Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hω_body : ω t = Dynamics.bodyAngularVel (R t) R')
    (hω : HasDerivAt ω ω' t) :
    HasDerivAt (fun s ↦ R s *ᵥ (Matrix.diagonal I *ᵥ ω s))
        (-ν • (R t *ᵥ (Matrix.diagonal I *ᵥ ω t))) t ↔
      ∀ i : Fin 3,
        I i * ω' i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i = 0 := by
  have hsmul : -ν • (R t *ᵥ (Matrix.diagonal I *ᵥ ω t)) =
      R t *ᵥ (-ν • (Matrix.diagonal I *ᵥ ω t)) := by
    rw [Matrix.mulVec_smul]
  rw [hsmul, hasDerivAt_spatialAngularMomentum_iff_eulerTorque (I := I) hO hR hω_body hω]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, neg_mul]
  constructor <;> intro h <;> linarith

/-- Predicate asserting that `ω : ℝ → Fin 3 → ℝ` solves the principal-axis Euler system with
Rayleigh viscous damping coefficient `ν`:
$I_i \dot{\omega}_i(t) + c_i \omega_{i+1}(t)\omega_{i+2}(t) + \nu I_i \omega_i(t) = 0$. -/
def IsDampedEulerSolution (I : Fin 3 → ℝ) (ν : ℝ) (ω : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ ω' : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt ω (ω' t) t) ∧
    ∀ (t : ℝ) (i : Fin 3),
      I i * ω' t i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i = 0

/-- Definitional expansion of `IsDampedEulerSolution`. -/
theorem isDampedEulerSolution_def (I : Fin 3 → ℝ) (ν : ℝ) (ω : ℝ → Fin 3 → ℝ) :
    IsDampedEulerSolution I ν ω =
      (∃ ω' : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt ω (ω' t) t) ∧
        ∀ (t : ℝ) (i : Fin 3),
          I i * ω' t i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i = 0) :=
  by rfl

/-- Characterization of `IsDampedEulerSolution`. -/
@[simp, grind =]
theorem isDampedEulerSolution_iff {I : Fin 3 → ℝ} {ν : ℝ} {ω : ℝ → Fin 3 → ℝ} :
    IsDampedEulerSolution I ν ω ↔
      ∃ ω' : ℝ → Fin 3 → ℝ, (∀ t : ℝ, HasDerivAt ω (ω' t) t) ∧
        ∀ (t : ℝ) (i : Fin 3),
          I i * ω' t i + eulerCoeff I i * (ω t (i + 1) * ω t (i + 2)) + ν * I i * ω t i = 0 :=
  by rfl

/-- At zero viscosity `ν = 0` with nonzero principal moments `I 0, I 1, I 2 ≠ 0`,
`IsDampedEulerSolution I 0 ω` is equivalent to `Dynamics.IsPrincipalEulerSolution I ω`. -/
theorem isDampedEulerSolution_zero_iff {I : Fin 3 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0) (h2 : I 2 ≠ 0) :
    IsDampedEulerSolution I 0 ω ↔ Dynamics.IsPrincipalEulerSolution I ω := by
  rw [isDampedEulerSolution_iff, Dynamics.isPrincipalEulerSolution_iff]
  constructor
  · rintro ⟨ω', hω', heq⟩ t
    refine (hω' t).congr_deriv ?_
    ext i
    match i with
    | 0 =>
      have hi := heq t 0
      change I 0 * ω' t 0 + (I 2 - I 1) * (ω t 1 * ω t 2) + 0 * I 0 * ω t 0 = 0 at hi
      rw [Dynamics.eulerField_apply_zero]
      field_simp [h0]
      linarith
    | 1 =>
      have hi := heq t 1
      change I 1 * ω' t 1 + (I 0 - I 2) * (ω t 2 * ω t 0) + 0 * I 1 * ω t 1 = 0 at hi
      rw [Dynamics.eulerField_apply_one]
      field_simp [h1]
      linarith
    | 2 =>
      have hi := heq t 2
      change I 2 * ω' t 2 + (I 1 - I 0) * (ω t 0 * ω t 1) + 0 * I 2 * ω t 2 = 0 at hi
      rw [Dynamics.eulerField_apply_two]
      field_simp [h2]
      linarith
  · intro hsol
    refine ⟨fun t ↦ Dynamics.eulerField I (ω t), hsol, fun t i ↦ ?_⟩
    match i with
    | 0 =>
      change I 0 * Dynamics.eulerField I (ω t) 0 + (I 2 - I 1) * (ω t 1 * ω t 2) +
        0 * I 0 * ω t 0 = 0
      rw [Dynamics.eulerField_apply_zero]
      field_simp [h0]
      ring
    | 1 =>
      change I 1 * Dynamics.eulerField I (ω t) 1 + (I 0 - I 2) * (ω t 2 * ω t 0) +
        0 * I 1 * ω t 1 = 0
      rw [Dynamics.eulerField_apply_one]
      field_simp [h1]
      ring
    | 2 =>
      change I 2 * Dynamics.eulerField I (ω t) 2 + (I 1 - I 0) * (ω t 0 * ω t 1) +
        0 * I 2 * ω t 2 = 0
      rw [Dynamics.eulerField_apply_two]
      field_simp [h2]
      ring

private lemma eq_const_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ t : ℝ, HasDerivAt f 0 t)
    (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv) t₁ t₂

/-- Exact time derivative $\frac{\mathrm{d}}{\mathrm{d}t}|L(t)|^2 = -2\nu |L(t)|^2$ of the squared
angular-momentum norm along any damped Euler solution. -/
theorem hasDerivAt_angularMomentumNormSq_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I ν ω) (t : ℝ) :
    HasDerivAt (fun s ↦ Dynamics.angularMomentumNormSq I (ω s))
      (-2 * ν * Dynamics.angularMomentumNormSq I (ω t)) t := by
  obtain ⟨ω', hω', heq⟩ := hsol
  have hc := hasDerivAt_pi.mp (hω' t)
  have h0 := heq t 0; have h1 := heq t 1; have h2 := heq t 2
  change I 0 * ω' t 0 + (I 2 - I 1) * (ω t 1 * ω t 2) + ν * I 0 * ω t 0 = 0 at h0
  change I 1 * ω' t 1 + (I 0 - I 2) * (ω t 2 * ω t 0) + ν * I 1 * ω t 1 = 0 at h1
  change I 2 * ω' t 2 + (I 1 - I 0) * (ω t 0 * ω t 1) + ν * I 2 * ω t 2 = 0 at h2
  have hd : HasDerivAt (fun s ↦ I 0 ^ 2 * ω s 0 ^ 2 + I 1 ^ 2 * ω s 1 ^ 2 + I 2 ^ 2 * ω s 2 ^ 2)
      (I 0 ^ 2 * (2 * ω t 0 * ω' t 0) + I 1 ^ 2 * (2 * ω t 1 * ω' t 1) +
        I 2 ^ 2 * (2 * ω t 2 * ω' t 2)) t := by
    refine (((((hc 0).pow 2).const_mul (I 0 ^ 2)).add
      (((hc 1).pow 2).const_mul (I 1 ^ 2))).add
      (((hc 2).pow 2).const_mul (I 2 ^ 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hfun : (fun s ↦ Dynamics.angularMomentumNormSq I (ω s)) =
      fun s ↦ I 0 ^ 2 * ω s 0 ^ 2 + I 1 ^ 2 * ω s 1 ^ 2 + I 2 ^ 2 * ω s 2 ^ 2 :=
    funext fun s ↦ Dynamics.angularMomentumNormSq_apply I (ω s)
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [Dynamics.angularMomentumNormSq_apply]
  have hlin0 : I 0 * ω' t 0 = -(I 2 - I 1) * (ω t 1 * ω t 2) - ν * I 0 * ω t 0 := by linarith
  have hlin1 : I 1 * ω' t 1 = -(I 0 - I 2) * (ω t 2 * ω t 0) - ν * I 1 * ω t 1 := by linarith
  have hlin2 : I 2 * ω' t 2 = -(I 1 - I 0) * (ω t 0 * ω t 1) - ν * I 2 * ω t 2 := by linarith
  calc I 0 ^ 2 * (2 * ω t 0 * ω' t 0) + I 1 ^ 2 * (2 * ω t 1 * ω' t 1) +
        I 2 ^ 2 * (2 * ω t 2 * ω' t 2)
      = 2 * I 0 * ω t 0 * (I 0 * ω' t 0) + 2 * I 1 * ω t 1 * (I 1 * ω' t 1) +
          2 * I 2 * ω t 2 * (I 2 * ω' t 2) := by ring
    _ = -2 * ν * (I 0 ^ 2 * ω t 0 ^ 2 + I 1 ^ 2 * ω t 1 ^ 2 + I 2 ^ 2 * ω t 2 ^ 2) := by
          rw [hlin0, hlin1, hlin2]; ring

/-- Exact exponential evolution $|L(t)|^2 = |L(0)|^2 e^{-2\nu t}$ of the squared angular-momentum
norm along any solution of `IsDampedEulerSolution I ν ω`. -/
theorem angularMomentumNormSq_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I ν ω) (t : ℝ) :
    Dynamics.angularMomentumNormSq I (ω t) =
      Dynamics.angularMomentumNormSq I (ω 0) * Real.exp (-2 * ν * t) := by
  let g : ℝ → ℝ := fun s ↦ Dynamics.angularMomentumNormSq I (ω s) * Real.exp (2 * ν * s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * ν * r) (2 * ν) s :=
      ((hasDerivAt_id s).const_mul (2 * ν)).congr_deriv (mul_one _)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * ν * r))
        (Real.exp (2 * ν * s) * (2 * ν)) s :=
      (Real.hasDerivAt_exp (2 * ν * s)).comp s hlin
    refine ((hasDerivAt_angularMomentumNormSq_of_isDampedEulerSolution hsol s).mul
      hexp).congr_deriv ?_
    ring
  have hconst := eq_const_of_hasDerivAt_zero g hg t 0
  dsimp only [g] at hconst
  rw [mul_zero, Real.exp_zero, mul_one] at hconst
  calc Dynamics.angularMomentumNormSq I (ω t)
      = (Dynamics.angularMomentumNormSq I (ω t) * Real.exp (2 * ν * t)) *
          Real.exp (-2 * ν * t) := by
            rw [mul_assoc, ← Real.exp_add, show 2 * ν * t + -2 * ν * t = 0 by ring,
              Real.exp_zero, mul_one]
    _ = Dynamics.angularMomentumNormSq I (ω 0) * Real.exp (-2 * ν * t) := by rw [hconst]

/-- Exact exponential decay $L(t) = L(0)e^{-\nu t}$ of the angular-momentum magnitude along any
solution of `IsDampedEulerSolution I ν ω`. -/
theorem sqrt_angularMomentumNormSq_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I ν ω) (t : ℝ) :
    Real.sqrt (Dynamics.angularMomentumNormSq I (ω t)) =
      Real.sqrt (Dynamics.angularMomentumNormSq I (ω 0)) * Real.exp (-ν * t) := by
  have hnn : 0 ≤ Dynamics.angularMomentumNormSq I (ω 0) := by
    rw [Dynamics.angularMomentumNormSq_apply]
    positivity
  have hexp_sq : Real.exp (-2 * ν * t) = Real.exp (-ν * t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [angularMomentumNormSq_of_isDampedEulerSolution hsol t, hexp_sq, Real.sqrt_mul hnn,
    Real.sqrt_sq (Real.exp_pos (-ν * t)).le]

/-- Exact rotational kinetic-energy dissipation rate $\frac{\mathrm{d}}{\mathrm{d}t}E(t) =
-\nu\,(2E(t))$ along any solution of `IsDampedEulerSolution I ν ω`. -/
theorem hasDerivAt_rotKineticEnergy_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I ν ω) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω s))
      (-ν * Dynamics.rotKineticEnergyTwo I (ω t)) t := by
  obtain ⟨ω', hω', heq⟩ := hsol
  have hc := hasDerivAt_pi.mp (hω' t)
  have h0 := heq t 0; have h1 := heq t 1; have h2 := heq t 2
  change I 0 * ω' t 0 + (I 2 - I 1) * (ω t 1 * ω t 2) + ν * I 0 * ω t 0 = 0 at h0
  change I 1 * ω' t 1 + (I 0 - I 2) * (ω t 2 * ω t 0) + ν * I 1 * ω t 1 = 0 at h1
  change I 2 * ω' t 2 + (I 1 - I 0) * (ω t 0 * ω t 1) + ν * I 2 * ω t 2 = 0 at h2
  have hd : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * (I 0 * ω s 0 ^ 2 + I 1 * ω s 1 ^ 2 + I 2 * ω s 2 ^ 2))
      ((1 / 2 : ℝ) * (I 0 * (2 * ω t 0 * ω' t 0) + I 1 * (2 * ω t 1 * ω' t 1) +
        I 2 * (2 * ω t 2 * ω' t 2))) t := by
    refine ((((((hc 0).pow 2).const_mul (I 0)).add
      (((hc 1).pow 2).const_mul (I 1))).add
      (((hc 2).pow 2).const_mul (I 2))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hfun : (fun s ↦ (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω s)) =
      fun s ↦ (1 / 2 : ℝ) * (I 0 * ω s 0 ^ 2 + I 1 * ω s 1 ^ 2 + I 2 * ω s 2 ^ 2) :=
    funext fun s ↦ by rw [Dynamics.rotKineticEnergyTwo_apply]
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [Dynamics.rotKineticEnergyTwo_apply]
  have hlin0 : I 0 * ω' t 0 = -(I 2 - I 1) * (ω t 1 * ω t 2) - ν * I 0 * ω t 0 := by linarith
  have hlin1 : I 1 * ω' t 1 = -(I 0 - I 2) * (ω t 2 * ω t 0) - ν * I 1 * ω t 1 := by linarith
  have hlin2 : I 2 * ω' t 2 = -(I 1 - I 0) * (ω t 0 * ω t 1) - ν * I 2 * ω t 2 := by linarith
  calc (1 / 2 : ℝ) * (I 0 * (2 * ω t 0 * ω' t 0) + I 1 * (2 * ω t 1 * ω' t 1) +
          I 2 * (2 * ω t 2 * ω' t 2))
      = ω t 0 * (I 0 * ω' t 0) + ω t 1 * (I 1 * ω' t 1) + ω t 2 * (I 2 * ω' t 2) := by ring
    _ = -ν * (I 0 * ω t 0 ^ 2 + I 1 * ω t 1 ^ 2 + I 2 * ω t 2 ^ 2) := by
          rw [hlin0, hlin1, hlin2]; ring

/-- Nonpositivity of the rotational kinetic-energy dissipation rate $-\nu\,(2E(t)) \le 0$ for
nonnegative viscosity $\nu \ge 0$ and nonnegative principal moments $I_i \ge 0$. -/
theorem rotKineticEnergy_deriv_nonpos_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν) (hI : ∀ i : Fin 3, 0 ≤ I i) (v : Fin 3 → ℝ) :
    -ν * Dynamics.rotKineticEnergyTwo I v ≤ 0 := by
  have hE : 0 ≤ Dynamics.rotKineticEnergyTwo I v := by
    rw [Dynamics.rotKineticEnergyTwo_apply]
    have h0 := hI 0; have h1 := hI 1; have h2 := hI 2
    positivity
  nlinarith

/-- Monotone decay (`Antitone`) of rotational kinetic energy $t \mapsto \frac{1}{2}(2E(t))$ along
any damped Euler solution with $\nu \ge 0$ and $I_i \ge 0$. -/
theorem antitone_rotKineticEnergy_of_isDampedEulerSolution {I : Fin 3 → ℝ} {ν : ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I ν ω)
    (hν : 0 ≤ ν) (hI : ∀ i : Fin 3, 0 ≤ I i) :
    Antitone (fun s ↦ (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω s)) :=
  antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_rotKineticEnergy_of_isDampedEulerSolution hsol s).differentiableAt)
    fun s ↦ by
      rw [(hasDerivAt_rotKineticEnergy_of_isDampedEulerSolution hsol s).deriv]
      exact rotKineticEnergy_deriv_nonpos_of_isDampedEulerSolution hν hI (ω s)

/-- Conservation of squared angular momentum $|L(t)|^2 = |L(0)|^2$ at zero viscosity $\nu = 0$. -/
theorem angularMomentumNormSq_const_of_isDampedEulerSolution_zero {I : Fin 3 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I 0 ω) (t : ℝ) :
    Dynamics.angularMomentumNormSq I (ω t) = Dynamics.angularMomentumNormSq I (ω 0) := by
  simpa using angularMomentumNormSq_of_isDampedEulerSolution hsol t

/-- Conservation of angular-momentum magnitude $L(t) = L(0)$ at zero viscosity $\nu = 0$. -/
theorem sqrt_angularMomentumNormSq_const_of_isDampedEulerSolution_zero {I : Fin 3 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I 0 ω) (t : ℝ) :
    Real.sqrt (Dynamics.angularMomentumNormSq I (ω t)) =
      Real.sqrt (Dynamics.angularMomentumNormSq I (ω 0)) := by
  simpa using sqrt_angularMomentumNormSq_of_isDampedEulerSolution hsol t

/-- Conservation of rotational kinetic energy $E(t) = E(0)$ at zero viscosity $\nu = 0$. -/
theorem rotKineticEnergy_const_of_isDampedEulerSolution_zero {I : Fin 3 → ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hsol : IsDampedEulerSolution I 0 ω) (t : ℝ) :
    (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω t) =
      (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω 0) :=
  eq_const_of_hasDerivAt_zero (fun s ↦ (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo I (ω s))
    (fun s ↦ by
      simpa using hasDerivAt_rotKineticEnergy_of_isDampedEulerSolution hsol s) t 0

/-- Principal inertia vector $I = [1, 2, 5]$ for the dissipative rigid-body benchmark. -/
def example2Inertia : Fin 3 → ℝ := ![1, 2, 5]

/-- Definitional expansion of `example2Inertia`. -/
theorem example2Inertia_def : example2Inertia = ![1, 2, 5] := by rfl

/-- Initial body angular velocity $\omega_0 = [5, 3, 0]$ for the dissipative benchmark. -/
def example2Init : Fin 3 → ℝ := ![5, 3, 0]

/-- Definitional expansion of `example2Init`. -/
theorem example2Init_def : example2Init = ![5, 3, 0] := by rfl

/-- Rayleigh damping parameter $\nu = 2 / 5 = 0.4$ for the dissipative benchmark. -/
def example2Viscosity : ℝ := 2 / 5

/-- Definitional expansion of `example2Viscosity`. -/
theorem example2Viscosity_def : example2Viscosity = 2 / 5 := by rfl

/-- Exact angular-momentum decay law $L(t) = \sqrt{61}\,e^{-(2/5)t}$ and initial kinetic energy
$E(0) = 43 / 2$ for the dissipative benchmark parameters $I = [1, 2, 5]$, $\omega_0 = [5, 3, 0]$,
$\nu = 2 / 5$. -/
theorem angularMomentum_decay_example2 :
    Dynamics.angularMomentumNormSq example2Inertia example2Init = 61 ∧
      (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo example2Inertia example2Init = 43 / 2 ∧
      ∀ ω : ℝ → Fin 3 → ℝ, IsDampedEulerSolution example2Inertia example2Viscosity ω →
        ω 0 = example2Init →
        ∀ t : ℝ,
          Real.sqrt (Dynamics.angularMomentumNormSq example2Inertia (ω t)) =
            Real.sqrt 61 * Real.exp (-(2 / 5 : ℝ) * t) := by
  have hL0 : Dynamics.angularMomentumNormSq example2Inertia example2Init = 61 := by
    norm_num [Dynamics.angularMomentumNormSq_apply, example2Inertia_def, example2Init_def]
  have hE0 : (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo example2Inertia example2Init = 43 / 2 := by
    norm_num [Dynamics.rotKineticEnergyTwo_apply, example2Inertia_def, example2Init_def]
  refine ⟨hL0, hE0, fun ω hsol hinit t ↦ ?_⟩
  rw [sqrt_angularMomentumNormSq_of_isDampedEulerSolution hsol t, hinit, hL0, example2Viscosity_def]

end MovingFrameAndDamping

/-! ### 2. Classical Jacobi elliptic reduction and free-rotation benchmark -/

section JacobiReductionAndExample1

/-- Algebraic elimination of $\omega_0^2$ and $\omega_2^2$ in terms of $\omega_1^2$, twice the
kinetic energy $2E$, and the squared angular momentum $L^2$. -/
theorem sq_zero_and_sq_two_of_invariants {I v : Fin 3 → ℝ} {twoE Lsq : ℝ}
    (h0 : I 0 ≠ 0) (h2 : I 2 ≠ 0) (h02 : I 2 - I 0 ≠ 0)
    (hE : Dynamics.rotKineticEnergyTwo I v = twoE)
    (hL : Dynamics.angularMomentumNormSq I v = Lsq) :
    v 0 ^ 2 = ((twoE * I 2 - Lsq) - I 1 * (I 2 - I 1) * v 1 ^ 2) / (I 0 * (I 2 - I 0)) ∧
      v 2 ^ 2 = ((Lsq - twoE * I 0) - I 1 * (I 1 - I 0) * v 1 ^ 2) / (I 2 * (I 2 - I 0)) := by
  have hsq0 := Dynamics.sq_zero_eq_of_energy_angularMomentum I v
  have hsq2 := Dynamics.sq_two_eq_of_energy_angularMomentum I v
  rw [← Dynamics.rotKineticEnergyTwo_apply, ← Dynamics.angularMomentumNormSq_apply, hE, hL]
    at hsq0 hsq2
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero h0 h02)]
    linarith
  · rw [eq_div_iff (mul_ne_zero h2 h02)]
    linarith

/-- Reduced quartic first-order differential equation for the middle principal component
$\omega_1(t)$ along a free-rotation solution with $0 < I_0 < I_1 < I_2$. -/
theorem deriv_one_sq_of_isDampedEulerSolution_zero {I : Fin 3 → ℝ} {ω : ℝ → Fin 3 → ℝ}
    (hsol : IsDampedEulerSolution I 0 ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    {twoE Lsq : ℝ} (hE : Dynamics.rotKineticEnergyTwo I (ω 0) = twoE)
    (hL : Dynamics.angularMomentumNormSq I (ω 0) = Lsq) (t : ℝ) :
    deriv (fun s ↦ ω s 1) t ^ 2 = ((I 2 - I 0) * ω t 0 * ω t 2 / I 1) ^ 2 ∧
      deriv (fun s ↦ ω s 1) t ^ 2 =
        (((twoE * I 2 - Lsq) - I 1 * (I 2 - I 1) * ω t 1 ^ 2) *
          ((Lsq - twoE * I 0) - I 1 * (I 1 - I 0) * ω t 1 ^ 2)) /
          (I 1 ^ 2 * I 0 * I 2) := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have h02 : 0 < I 2 - I 0 := sub_pos.mpr (h01.trans h12)
  have hpsol := (isDampedEulerSolution_zero_iff h0.ne' h1.ne' h2.ne').mp hsol
  have hd1 := (Dynamics.isPrincipalEulerSolution_iff_coords.mp hpsol t).2.1
  have hderiv1 : deriv (fun s ↦ ω s 1) t = (I 2 - I 0) * ω t 0 * ω t 2 / I 1 := by
    rw [hd1.deriv]
    ring
  have hEt : Dynamics.rotKineticEnergyTwo I (ω t) = twoE := by
    have hc := rotKineticEnergy_const_of_isDampedEulerSolution_zero hsol t
    linarith
  have hLt : Dynamics.angularMomentumNormSq I (ω t) = Lsq :=
    (angularMomentumNormSq_const_of_isDampedEulerSolution_zero hsol t).trans hL
  obtain ⟨hsq0, hsq2⟩ := sq_zero_and_sq_two_of_invariants h0.ne' h2.ne' h02.ne' hEt hLt
  refine ⟨by rw [hderiv1], ?_⟩
  rw [hderiv1, show ((I 2 - I 0) * ω t 0 * ω t 2 / I 1) ^ 2 =
      (I 2 - I 0) ^ 2 * ω t 0 ^ 2 * ω t 2 ^ 2 / I 1 ^ 2 by ring, hsq0, hsq2]
  field_simp [h0.ne', h1.ne', h2.ne', h02.ne']

/-- Rescaled Jacobi $\mathrm{sn}$ differential equation
$(\frac{\mathrm{d}s}{\mathrm{d}\tau})^2 = (1 - s^2)(1 - k^2 s^2)$ for
$s(\tau) = \omega_1(\tau / \alpha)\sqrt{\frac{I_1(I_2 - I_1)}{2E I_2 - L^2}}$ in the regime
$0 < I_0 < I_1 < I_2$ and $I_1 (2E) < L^2 < I_2 (2E)$ where $0 < k^2 < 1$. -/
theorem rescaled_mid_jacobiSn_ode {I : Fin 3 → ℝ} {ω : ℝ → Fin 3 → ℝ} {twoE Lsq : ℝ}
    (hsol : IsDampedEulerSolution I 0 ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hmid : I 1 * twoE < Lsq) (hhigh : Lsq < I 2 * twoE)
    (hE : Dynamics.rotKineticEnergyTwo I (ω 0) = twoE)
    (hL : Dynamics.angularMomentumNormSq I (ω 0) = Lsq) :
    let α := Dynamics.eulerRate I twoE Lsq
    let kSq := Dynamics.ellipticModulusSq I twoE Lsq
    let s : ℝ → ℝ := fun τ ↦
      ω (τ / α) 1 * Real.sqrt ((I 1 * (I 2 - I 1)) / (twoE * I 2 - Lsq))
    0 < kSq ∧ kSq < 1 ∧ 0 < α ∧
      ∀ τ : ℝ, deriv s τ ^ 2 = (1 - s τ ^ 2) * (1 - kSq * s τ ^ 2) := by
  intro α kSq s
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have hK_pos : 0 < twoE := by
    have : I 1 * twoE < I 2 * twoE := hmid.trans hhigh
    nlinarith [sub_pos.mpr h12]
  have hlow : I 0 * twoE < Lsq := (mul_lt_mul_of_pos_right h01 hK_pos).trans hmid
  have hk_pos : 0 < kSq := Dynamics.ellipticModulusSq_pos h01 h12 hlow hhigh
  have hk_lt : kSq < 1 := (Dynamics.ellipticModulusSq_lt_one_iff h01 h12 hlow).mpr hmid
  have hα_pos : 0 < α := Dynamics.eulerRate_pos h0 h01 h12 hlow
  refine ⟨hk_pos, hk_lt, hα_pos, fun τ ↦ ?_⟩
  let t := τ / α
  let c := Real.sqrt ((I 1 * (I 2 - I 1)) / (twoE * I 2 - Lsq))
  have hc_sq : c ^ 2 = (I 1 * (I 2 - I 1)) / (twoE * I 2 - Lsq) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg h1.le (sub_pos.mpr h12).le) (by linarith))
  have hα_sq : α ^ 2 = ((I 2 - I 1) * (Lsq - I 0 * twoE)) / (I 0 * I 1 * I 2) := by
    dsimp only [α]
    rw [Dynamics.eulerRate_apply, Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (sub_pos.mpr h12).le (sub_pos.mpr hlow).le)
      (mul_nonneg (mul_nonneg h0.le h1.le) h2.le)
  have hpsol := (isDampedEulerSolution_zero_iff h0.ne' h1.ne' h2.ne').mp hsol
  have hd1 := (Dynamics.isPrincipalEulerSolution_iff_coords.mp hpsol t).2.1
  have hs_deriv : HasDerivAt s ((deriv (fun r ↦ ω r 1) t * α⁻¹) * c) τ := by
    have hlin : HasDerivAt (fun u : ℝ ↦ u / α) α⁻¹ τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const α⁻¹
    have hcomp := (hd1.congr_deriv hd1.deriv.symm).comp τ hlin
    exact hcomp.mul_const c
  rw [hs_deriv.deriv, show ((deriv (fun r ↦ ω r 1) t * α⁻¹) * c) ^ 2 =
      deriv (fun r ↦ ω r 1) t ^ 2 * (α ^ 2)⁻¹ * c ^ 2 by ring,
    (deriv_one_sq_of_isDampedEulerSolution_zero hsol h0 h01 h12 hE hL t).2]
  change _ = (1 - (ω t 1 * c) ^ 2) * (1 - kSq * (ω t 1 * c) ^ 2)
  dsimp only [kSq]
  rw [mul_pow, hc_sq, hα_sq, Dynamics.ellipticModulusSq_apply]
  have h12_ne := (sub_pos.mpr h12).ne'
  have hlow_ne := (sub_pos.mpr hlow).ne'
  have hlow_ne' : Lsq - twoE * I 0 ≠ 0 := by linarith
  have hhigh_ne : twoE * I 2 - Lsq ≠ 0 := by linarith
  have hhigh_ne' : I 2 * twoE - Lsq ≠ 0 := (sub_pos.mpr hhigh).ne'
  field_simp [h0.ne', h1.ne', h2.ne', h12_ne, hlow_ne, hlow_ne', hhigh_ne, hhigh_ne']

/-- Legendre elliptic integral inversion, amplitude-derivative relation $\mathrm{dn}(u, k) =
\frac{\mathrm{d}}{\mathrm{d}u}\mathrm{am}(u, k)$, and first-order Jacobi differential equation
$(\mathrm{sn}'(u, k))^2 = (1 - \mathrm{sn}(u, k)^2)(1 - k^2 \mathrm{sn}(u, k)^2)$ for $k^2 < 1$. -/
theorem jacobiAm_sn_cn_dn_identities {k : ℝ} (hk : k ^ 2 < 1) (τ : ℝ) :
    TauCeti.Real.legendreF (TauCeti.Real.jacobiAm k τ) k = τ ∧
      TauCeti.Real.jacobiSn k τ = Real.sin (TauCeti.Real.jacobiAm k τ) ∧
      TauCeti.Real.jacobiCn k τ = Real.cos (TauCeti.Real.jacobiAm k τ) ∧
      HasDerivAt (TauCeti.Real.jacobiAm k) (TauCeti.Real.jacobiDn k τ) τ ∧
      deriv (TauCeti.Real.jacobiSn k) τ ^ 2 =
        (1 - TauCeti.Real.jacobiSn k τ ^ 2) * (1 - k ^ 2 * TauCeti.Real.jacobiSn k τ ^ 2) :=
  ⟨TauCeti.Real.legendreF_jacobiAm hk τ, TauCeti.Real.jacobiSn_def k τ,
    TauCeti.Real.jacobiCn_def k τ, TauCeti.Real.hasDerivAt_jacobiAm hk τ,
    TauCeti.Real.deriv_jacobiSn_sq hk τ⟩

/-- Closed-form classical Jacobi elliptic curve for free rigid-body rotation in the regime
$k^2 < 1$, expressed directly in terms of `TauCeti.Real.jacobiCn`, `TauCeti.Real.jacobiSn`, and
`TauCeti.Real.jacobiDn`. -/
def classicalEulerJacobiCurve (I : Fin 3 → ℝ) (twoE Lsq t : ℝ) : Fin 3 → ℝ :=
  let k := Dynamics.ellipticModulus I twoE Lsq
  let α := Dynamics.eulerRate I twoE Lsq
  ![Real.sqrt ((twoE * I 2 - Lsq) / (I 0 * (I 2 - I 0))) * TauCeti.Real.jacobiCn k (α * t),
    Real.sqrt ((twoE * I 2 - Lsq) / (I 1 * (I 2 - I 1))) * TauCeti.Real.jacobiSn k (α * t),
    Real.sqrt ((Lsq - twoE * I 0) / (I 2 * (I 2 - I 0))) * TauCeti.Real.jacobiDn k (α * t)]

/-- Definitional expansion of `classicalEulerJacobiCurve`. -/
theorem classicalEulerJacobiCurve_def (I : Fin 3 → ℝ) (twoE Lsq t : ℝ) :
    classicalEulerJacobiCurve I twoE Lsq t =
      ![Real.sqrt ((twoE * I 2 - Lsq) / (I 0 * (I 2 - I 0))) *
          TauCeti.Real.jacobiCn (Dynamics.ellipticModulus I twoE Lsq)
            (Dynamics.eulerRate I twoE Lsq * t),
        Real.sqrt ((twoE * I 2 - Lsq) / (I 1 * (I 2 - I 1))) *
          TauCeti.Real.jacobiSn (Dynamics.ellipticModulus I twoE Lsq)
            (Dynamics.eulerRate I twoE Lsq * t),
        Real.sqrt ((Lsq - twoE * I 0) / (I 2 * (I 2 - I 0))) *
          TauCeti.Real.jacobiDn (Dynamics.ellipticModulus I twoE Lsq)
            (Dynamics.eulerRate I twoE Lsq * t)] := by rfl

/-- `0`-th coordinate of `classicalEulerJacobiCurve`. -/
@[simp, grind =]
theorem classicalEulerJacobiCurve_apply_zero (I : Fin 3 → ℝ) (twoE Lsq t : ℝ) :
    classicalEulerJacobiCurve I twoE Lsq t 0 =
      Real.sqrt ((twoE * I 2 - Lsq) / (I 0 * (I 2 - I 0))) *
        TauCeti.Real.jacobiCn (Dynamics.ellipticModulus I twoE Lsq)
          (Dynamics.eulerRate I twoE Lsq * t) := by rfl

/-- `1`-st coordinate of `classicalEulerJacobiCurve`. -/
@[simp, grind =]
theorem classicalEulerJacobiCurve_apply_one (I : Fin 3 → ℝ) (twoE Lsq t : ℝ) :
    classicalEulerJacobiCurve I twoE Lsq t 1 =
      Real.sqrt ((twoE * I 2 - Lsq) / (I 1 * (I 2 - I 1))) *
        TauCeti.Real.jacobiSn (Dynamics.ellipticModulus I twoE Lsq)
          (Dynamics.eulerRate I twoE Lsq * t) := by rfl

/-- `2`-nd coordinate of `classicalEulerJacobiCurve`. -/
@[simp, grind =]
theorem classicalEulerJacobiCurve_apply_two (I : Fin 3 → ℝ) (twoE Lsq t : ℝ) :
    classicalEulerJacobiCurve I twoE Lsq t 2 =
      Real.sqrt ((Lsq - twoE * I 0) / (I 2 * (I 2 - I 0))) *
        TauCeti.Real.jacobiDn (Dynamics.ellipticModulus I twoE Lsq)
          (Dynamics.eulerRate I twoE Lsq * t) := by rfl

/-- Exact agreement of `classicalEulerJacobiCurve` with `Dynamics.eulerJacobiCurve I twoE Lsq 1 1 0`
in the classical Jacobi regime $I_0 < I_1 < I_2$ and $I_1 (2E) < L^2 < I_2 (2E)$. -/
theorem classicalEulerJacobiCurve_eq_eulerJacobiCurve {I : Fin 3 → ℝ} {twoE Lsq : ℝ}
    (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hmid : I 1 * twoE < Lsq) (hhigh : Lsq < I 2 * twoE) (t : ℝ) :
    classicalEulerJacobiCurve I twoE Lsq t =
      Dynamics.eulerJacobiCurve I twoE Lsq 1 1 0 t := by
  have hK_pos : 0 < twoE := by
    have : I 1 * twoE < I 2 * twoE := hmid.trans hhigh
    nlinarith [sub_pos.mpr h12]
  have hlow : I 0 * twoE < Lsq := (mul_lt_mul_of_pos_right h01 hK_pos).trans hmid
  have hk : Dynamics.ellipticModulus I twoE Lsq ^ 2 < 1 := by
    rw [Dynamics.ellipticModulus_sq h01 h12 hlow hhigh]
    exact (Dynamics.ellipticModulusSq_lt_one_iff h01 h12 hlow).mpr hmid
  ext i
  match i with
  | 0 =>
    rw [classicalEulerJacobiCurve_apply_zero, Dynamics.eulerJacobiCurve_apply_zero,
      TauCeti.Real.jacobiCnExt_of_sq_lt_one hk, Dynamics.eulerAmp₀_apply]
    simp [mul_comm twoE (I 2)]
  | 1 =>
    rw [classicalEulerJacobiCurve_apply_one, Dynamics.eulerJacobiCurve_apply_one,
      TauCeti.Real.jacobiSnExt_of_sq_lt_one hk, Dynamics.eulerAmp₁_apply]
    simp [mul_comm twoE (I 2)]
  | 2 =>
    rw [classicalEulerJacobiCurve_apply_two, Dynamics.eulerJacobiCurve_apply_two,
      TauCeti.Real.jacobiDnExt_of_sq_lt_one hk, Dynamics.eulerAmp₂_apply]
    simp [mul_comm twoE (I 0)]

/-- For $0 < I_0 < I_1 < I_2$ and $I_1 (2E) < L^2 < I_2 (2E)$, `classicalEulerJacobiCurve I twoE
Lsq` solves `IsDampedEulerSolution I 0` globally and preserves $2E$ and $L^2$. -/
theorem isDampedEulerSolution_classicalEulerJacobiCurve {I : Fin 3 → ℝ} {twoE Lsq : ℝ}
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hmid : I 1 * twoE < Lsq) (hhigh : Lsq < I 2 * twoE) :
    IsDampedEulerSolution I 0 (classicalEulerJacobiCurve I twoE Lsq) ∧
      ∀ t : ℝ,
        Dynamics.rotKineticEnergyTwo I (classicalEulerJacobiCurve I twoE Lsq t) = twoE ∧
          Dynamics.angularMomentumNormSq I (classicalEulerJacobiCurve I twoE Lsq t) = Lsq := by
  have h1 : 0 < I 1 := h0.trans h01
  have h2 : 0 < I 2 := h1.trans h12
  have hK_pos : 0 < twoE := by
    have : I 1 * twoE < I 2 * twoE := hmid.trans hhigh
    nlinarith [sub_pos.mpr h12]
  have hlow : I 0 * twoE < Lsq := (mul_lt_mul_of_pos_right h01 hK_pos).trans hmid
  have heq : classicalEulerJacobiCurve I twoE Lsq = Dynamics.eulerJacobiCurve I twoE Lsq 1 1 0 :=
    funext (classicalEulerJacobiCurve_eq_eulerJacobiCurve h01 h12 hmid hhigh)
  rw [heq, isDampedEulerSolution_zero_iff h0.ne' h1.ne' h2.ne']
  exact ⟨Dynamics.isPrincipalEulerSolution_eulerJacobiCurve h0 h01 h12 hlow hhigh
      (one_pow 2) (one_pow 2) 0,
    fun t ↦ ⟨Dynamics.rotKineticEnergyTwo_eulerJacobiCurve h0 h01 h12 hlow hhigh
        (one_pow 2) (one_pow 2) 0 t,
      Dynamics.angularMomentumNormSq_eulerJacobiCurve h0 h01 h12 hlow hhigh
        (one_pow 2) (one_pow 2) 0 t⟩⟩

/-- Principal inertia vector $I = [1, 2, 3]$ for the free-rotation benchmark. -/
def example1Inertia : Fin 3 → ℝ := ![1, 2, 3]

/-- Definitional expansion of `example1Inertia`. -/
theorem example1Inertia_def : example1Inertia = ![1, 2, 3] := by rfl

/-- Initial angular velocity $\omega_0 = [1, 0, 3]$ for the free-rotation benchmark. -/
def example1Init : Fin 3 → ℝ := ![1, 0, 3]

/-- Definitional expansion of `example1Init`. -/
theorem example1Init_def : example1Init = ![1, 0, 3] := by rfl

/-- Exact Jacobi elliptic solution curve
$t \mapsto (\mathrm{cn}(3t, \sqrt{1/27}), \mathrm{sn}(3t, \sqrt{1/27}),
3\,\mathrm{dn}(3t, \sqrt{1/27}))^\top$ for $I = [1, 2, 3]$ and $\omega_0 = [1, 0, 3]$. -/
def example1ExactSol (t : ℝ) : Fin 3 → ℝ :=
  ![TauCeti.Real.jacobiCn (Real.sqrt (1 / 27)) (3 * t),
    TauCeti.Real.jacobiSn (Real.sqrt (1 / 27)) (3 * t),
    3 * TauCeti.Real.jacobiDn (Real.sqrt (1 / 27)) (3 * t)]

/-- Definitional expansion of `example1ExactSol`. -/
theorem example1ExactSol_def (t : ℝ) :
    example1ExactSol t =
      ![TauCeti.Real.jacobiCn (Real.sqrt (1 / 27)) (3 * t),
        TauCeti.Real.jacobiSn (Real.sqrt (1 / 27)) (3 * t),
        3 * TauCeti.Real.jacobiDn (Real.sqrt (1 / 27)) (3 * t)] := by rfl

/-- Evaluation of the invariants $2E = 28$, $L^2 = 82$, squared elliptic modulus $k^2 = 1 / 27 < 1$,
characteristic rate $\alpha = 3$, and closed-form curve reduction for `example1Inertia` and
`example1Init`. -/
theorem example1_parameters :
    Dynamics.rotKineticEnergyTwo example1Inertia example1Init = 28 ∧
      Dynamics.angularMomentumNormSq example1Inertia example1Init = 82 ∧
      Dynamics.ellipticModulusSq example1Inertia 28 82 = 1 / 27 ∧
      Dynamics.ellipticModulusSq example1Inertia 28 82 < 1 ∧
      Dynamics.eulerRate example1Inertia 28 82 = 3 ∧
      ∀ t : ℝ, classicalEulerJacobiCurve example1Inertia 28 82 t = example1ExactSol t := by
  have h2E : Dynamics.rotKineticEnergyTwo example1Inertia example1Init = 28 := by
    norm_num [Dynamics.rotKineticEnergyTwo_apply, example1Inertia_def, example1Init_def]
  have hLsq : Dynamics.angularMomentumNormSq example1Inertia example1Init = 82 := by
    norm_num [Dynamics.angularMomentumNormSq_apply, example1Inertia_def, example1Init_def]
  have hk2 : Dynamics.ellipticModulusSq example1Inertia 28 82 = 1 / 27 := by
    norm_num [Dynamics.ellipticModulusSq_apply, example1Inertia_def]
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrate : Dynamics.eulerRate example1Inertia 28 82 = 3 := by
    rw [Dynamics.eulerRate_apply, show ((example1Inertia 2 - example1Inertia 1) *
        (82 - example1Inertia 0 * 28)) /
        (example1Inertia 0 * example1Inertia 1 * example1Inertia 2) = 9 by
      norm_num [example1Inertia_def], hsqrt9]
  refine ⟨h2E, hLsq, hk2, by rw [hk2]; norm_num, hrate, fun t ↦ ?_⟩
  have hk : Dynamics.ellipticModulus example1Inertia 28 82 = Real.sqrt (1 / 27) := by
    rw [Dynamics.ellipticModulus_apply, hk2]
  ext i
  match i with
  | 0 =>
    rw [classicalEulerJacobiCurve_apply_zero, example1ExactSol_def, hk, hrate,
      show (28 * example1Inertia 2 - 82) /
          (example1Inertia 0 * (example1Inertia 2 - example1Inertia 0)) = 1 by
        norm_num [example1Inertia_def], Real.sqrt_one, one_mul]
    rfl
  | 1 =>
    rw [classicalEulerJacobiCurve_apply_one, example1ExactSol_def, hk, hrate,
      show (28 * example1Inertia 2 - 82) /
          (example1Inertia 1 * (example1Inertia 2 - example1Inertia 1)) = 1 by
        norm_num [example1Inertia_def], Real.sqrt_one, one_mul]
    rfl
  | 2 =>
    rw [classicalEulerJacobiCurve_apply_two, example1ExactSol_def, hk, hrate,
      show (82 - 28 * example1Inertia 0) /
          (example1Inertia 2 * (example1Inertia 2 - example1Inertia 0)) = 9 by
        norm_num [example1Inertia_def], hsqrt9]
    rfl

/-- Unique global solution characterization and conservation of $E = 14$ and $L = \sqrt{82}$ for
the free-rotation benchmark $I = [1, 2, 3]$, $\omega_0 = [1, 0, 3]$, $\nu = 0$. -/
theorem example1_unique_solution :
    (∀ ω : ℝ → Fin 3 → ℝ,
      (IsDampedEulerSolution example1Inertia 0 ω ∧ ω 0 = example1Init) ↔
        ∀ t : ℝ, ω t = example1ExactSol t) ∧
      ∀ t : ℝ,
        (1 / 2 : ℝ) * Dynamics.rotKineticEnergyTwo example1Inertia (example1ExactSol t) = 14 ∧
          Real.sqrt (Dynamics.angularMomentumNormSq example1Inertia (example1ExactSol t)) =
            Real.sqrt 82 := by
  obtain ⟨_, _, _, _, _, hcurve⟩ := example1_parameters
  have h0 : 0 < example1Inertia 0 := by norm_num [example1Inertia_def]
  have h01 : example1Inertia 0 < example1Inertia 1 := by norm_num [example1Inertia_def]
  have h12 : example1Inertia 1 < example1Inertia 2 := by norm_num [example1Inertia_def]
  have hmid : example1Inertia 1 * 28 < (82 : ℝ) := by norm_num [example1Inertia_def]
  have hhigh : (82 : ℝ) < example1Inertia 2 * 28 := by norm_num [example1Inertia_def]
  obtain ⟨hsol_cl, hinv_cl⟩ :=
    isDampedEulerSolution_classicalEulerJacobiCurve h0 h01 h12 hmid hhigh
  have hsol_ex : IsDampedEulerSolution example1Inertia 0 example1ExactSol := by
    rwa [← funext hcurve]
  have hinit_ex : example1ExactSol 0 = example1Init := by
    ext i
    fin_cases i <;> simp [example1ExactSol_def, example1Init_def]
  have hne0 : example1Inertia 0 ≠ 0 := h0.ne'
  have hne1 : example1Inertia 1 ≠ 0 := (h0.trans h01).ne'
  have hne2 : example1Inertia 2 ≠ 0 := (h0.trans (h01.trans h12)).ne'
  refine ⟨fun ω ↦ ⟨fun ⟨hω, hω0⟩ t ↦ ?_, fun hω ↦ ?_⟩, fun t ↦ ?_⟩
  · exact Dynamics.eq_of_isPrincipalEulerSolution_eq_at
      ((isDampedEulerSolution_zero_iff hne0 hne1 hne2).mp hω)
      ((isDampedEulerSolution_zero_iff hne0 hne1 hne2).mp hsol_ex)
      (hω0.trans hinit_ex.symm) t
  · rw [funext hω]
    exact ⟨hsol_ex, hinit_ex⟩
  · obtain ⟨hE, hL⟩ := hinv_cl t
    rw [hcurve t] at hE hL
    exact ⟨by linarith, by rw [hL]⟩

/-- Relative Euclidean percentage error
$100 \sqrt{\frac{\sum_i (\omega_i - \omega^{\mathrm{e}}_i)^2}{\sum_i (\omega^{\mathrm{e}}_i)^2}}$
comparing a computed angular velocity `ω` against a reference vector `ωRef`. -/
def eulerVecPctError (ω ωRef : Fin 3 → ℝ) : ℝ :=
  100 * Real.sqrt (((ω 0 - ωRef 0) ^ 2 + (ω 1 - ωRef 1) ^ 2 + (ω 2 - ωRef 2) ^ 2) /
    (ωRef 0 ^ 2 + ωRef 1 ^ 2 + ωRef 2 ^ 2))

/-- Definitional expansion of `eulerVecPctError`. -/
theorem eulerVecPctError_def (ω ωRef : Fin 3 → ℝ) :
    eulerVecPctError ω ωRef =
      100 * Real.sqrt (((ω 0 - ωRef 0) ^ 2 + (ω 1 - ωRef 1) ^ 2 + (ω 2 - ωRef 2) ^ 2) /
        (ωRef 0 ^ 2 + ωRef 1 ^ 2 + ωRef 2 ^ 2)) := by rfl

/-- Evaluation of `eulerVecPctError`. -/
@[simp, grind =]
theorem eulerVecPctError_apply (ω ωRef : Fin 3 → ℝ) :
    eulerVecPctError ω ωRef =
      100 * Real.sqrt (((ω 0 - ωRef 0) ^ 2 + (ω 1 - ωRef 1) ^ 2 + (ω 2 - ωRef 2) ^ 2) /
        (ωRef 0 ^ 2 + ωRef 1 ^ 2 + ωRef 2 ^ 2)) := by rfl

/-- Nonnegativity of `eulerVecPctError`. -/
theorem eulerVecPctError_nonneg (ω ωRef : Fin 3 → ℝ) : 0 ≤ eulerVecPctError ω ωRef :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

/-- Vanishing of `eulerVecPctError` on identical vectors. -/
theorem eulerVecPctError_self (ωRef : Fin 3 → ℝ) : eulerVecPctError ωRef ωRef = 0 := by
  simp

/-- For a nonzero reference vector `ωRef ≠ 0`, `eulerVecPctError ω ωRef = 0` holds if and only if
`ω = ωRef`. -/
theorem eulerVecPctError_eq_zero_iff {ω ωRef : Fin 3 → ℝ} (hRef : ωRef ≠ 0) :
    eulerVecPctError ω ωRef = 0 ↔ ω = ωRef := by
  have hden_pos : 0 < ωRef 0 ^ 2 + ωRef 1 ^ 2 + ωRef 2 ^ 2 := by
    by_contra hle
    apply hRef
    ext i
    have h0 : ωRef 0 = 0 := sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (ωRef 0), sq_nonneg (ωRef 1), sq_nonneg (ωRef 2)])
    have h1 : ωRef 1 = 0 := sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (ωRef 0), sq_nonneg (ωRef 1), sq_nonneg (ωRef 2)])
    have h2 : ωRef 2 = 0 := sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (ωRef 0), sq_nonneg (ωRef 1), sq_nonneg (ωRef 2)])
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hnum_nn : 0 ≤ (ω 0 - ωRef 0) ^ 2 + (ω 1 - ωRef 1) ^ 2 + (ω 2 - ωRef 2) ^ 2 := by positivity
  rw [eulerVecPctError_def, mul_eq_zero, or_iff_right (by norm_num : (100 : ℝ) ≠ 0),
    Real.sqrt_eq_zero (div_nonneg hnum_nn hden_pos.le), div_eq_zero_iff, or_iff_left hden_pos.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring⟩
  have h0 : ω 0 = ωRef 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (ω 0 - ωRef 0), sq_nonneg (ω 1 - ωRef 1), sq_nonneg (ω 2 - ωRef 2)]))
  have h1 : ω 1 = ωRef 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (ω 0 - ωRef 0), sq_nonneg (ω 1 - ωRef 1), sq_nonneg (ω 2 - ωRef 2)]))
  have h2 : ω 2 = ωRef 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg (ω 0 - ωRef 0), sq_nonneg (ω 1 - ωRef 1), sq_nonneg (ω 2 - ωRef 2)]))
  ext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

end JacobiReductionAndExample1

end Papers.arxiv_2304_09418
