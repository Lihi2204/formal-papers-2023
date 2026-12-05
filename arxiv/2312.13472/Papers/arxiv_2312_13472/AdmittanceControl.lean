module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Continuous-Time Multi-Axis Admittance Control Dynamics and Exponential Stability

This module formalizes under standard Lean axioms the continuous-time multi-axis force-torque
admittance control law, mechanical impedance balance, static compliant equilibrium, mechanical
passivity, global Chetaev–Lyapunov exponential convergence, undamped sharpness, and 6-DoF
manipulator trajectory dynamics over `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`.

1. **Admittance control law and mechanical impedance equivalence**:
   `AdmittanceGains`, `admittanceAccel`, `homogeneousAdmittanceGains`, and the genuine
   second-order `HasDerivAt` trajectory predicate `IsAdmittanceTrajectory`, together with the
   invertible-inertia equivalence to the mechanical impedance balance
   $M_d \ddot{\mathbf{x}} + D_d \dot{\mathbf{x}} + K_d(\mathbf{x} - \mathbf{x}_0)
   = K_f(\mathbf{f}_{\mathrm{meas}} - \mathbf{F}_{\mathrm{ref}})$, pure position-tracking
   specializations when $\mathbf{f}_{\mathrm{meas}} = \mathbf{F}_{\mathrm{ref}}$ or $K_f = 0$,
   and affine superposition in $(\mathbf{x} - \mathbf{x}_0, \dot{\mathbf{x}},
   \mathbf{f}_{\mathrm{meas}} - \mathbf{F}_{\mathrm{ref}})$.
2. **Compliant static equilibrium and shifted homogeneous coordinates**:
   `admittanceEquilibrium` $\mathbf{x}^* = \mathbf{x}_0 + K_d^{-1} K_f(\mathbf{f}_{\mathrm{const}}
   - \mathbf{F}_{\mathrm{ref}})$, exact characterization of constant trajectories under
   invertible $(M_d, K_d)$, and equivalence under constant external wrench to homogeneous
   mass–spring–damper dynamics for $\mathbf{e}(t) = \mathbf{x}(t) - \mathbf{x}^*$.
3. **Mechanical passivity, Lyapunov energy dissipation, and uniform boundedness**:
   `admittanceEnergy`, positive semidefinite nonnegativity, positive definite strict positivity
   and Rayleigh quadratic bounds, exact passivity power-balance derivative and interval-integral
   storage–supply inequality for time-varying wrenches, and autonomous energy monotonicity and
   uniform forward state/velocity bounds around `admittanceEquilibrium`.
4. **Global exponential convergence and damping sharpness**:
   `admittanceLyapunov` (cross-term Chetaev–Lyapunov functional $W_\varepsilon$), monotonicity of
   $t \mapsto e^{\alpha t} W_\varepsilon(t)$, global exponential decay of position and velocity
   errors for arbitrary non-commuting positive definite $(M_d, D_d, K_d)$ in every dimension $d$,
   asymptotic convergence $\mathbf{x}(t) \to \mathbf{x}^*$ and $\dot{\mathbf{x}}(t) \to 0$, and
   sharpness when $D_d = 0$ (exact energy conservation and non-convergent harmonic motion).
5. **Concrete 6-DoF manipulator benchmark witness**:
   `sixDofAdmittance`, `sixDofContactWrench`, `sixDofInitialOffset`, and `sixDofTrajectory`,
   exhibiting an explicit smooth closed-form 6-axis solution with nontrivial force-induced
   compliance shift and exponential convergence to the compliant equilibrium.

## Main declarations

* `Papers.arxiv_2312_13472.AdmittanceGains`,
  `Papers.arxiv_2312_13472.homogeneousAdmittanceGains`
* `Papers.arxiv_2312_13472.admittanceAccel`,
  `Papers.arxiv_2312_13472.admittanceAccel_eq_iff_impedance_balance`,
  `Papers.arxiv_2312_13472.admittanceAccel_superposition`
* `Papers.arxiv_2312_13472.IsAdmittanceTrajectory`,
  `Papers.arxiv_2312_13472.IsAdmittanceTrajectory.differentiable`,
  `Papers.arxiv_2312_13472.IsAdmittanceTrajectory.hasDerivAt_deriv`,
  `Papers.arxiv_2312_13472.IsAdmittanceTrajectory.deriv_deriv_eq`
* `Papers.arxiv_2312_13472.admittanceEquilibrium`,
  `Papers.arxiv_2312_13472.isAdmittanceTrajectory_const_iff`,
  `Papers.arxiv_2312_13472.isAdmittanceTrajectory_const_wrench_iff_homogeneous`
* `Papers.arxiv_2312_13472.admittanceEnergy`,
  `Papers.arxiv_2312_13472.exists_admittanceEnergy_quadratic_bounds`,
  `Papers.arxiv_2312_13472.hasDerivAt_admittanceEnergy`,
  `Papers.arxiv_2312_13472.admittanceEnergy_passivity_integral_le`,
  `Papers.arxiv_2312_13472.hasDerivAt_admittanceEnergy_equilibrium`,
  `Papers.arxiv_2312_13472.antitone_admittanceEnergy_equilibrium`,
  `Papers.arxiv_2312_13472.exists_admittance_uniform_bound`
* `Papers.arxiv_2312_13472.admittanceLyapunov`,
  `Papers.arxiv_2312_13472.exists_admittanceLyapunov_exp_antitone`,
  `Papers.arxiv_2312_13472.exists_admittance_exp_decay`,
  `Papers.arxiv_2312_13472.IsAdmittanceTrajectory.tendsto_equilibrium`,
  `Papers.arxiv_2312_13472.IsAdmittanceTrajectory.tendsto_deriv_zero`,
  `Papers.arxiv_2312_13472.admittanceEnergy_const_of_dd_eq_zero`,
  `Papers.arxiv_2312_13472.not_exists_tendsto_undampedHarmonicTrajectory`
* `Papers.arxiv_2312_13472.sixDofAdmittance`,
  `Papers.arxiv_2312_13472.sixDofTrajectory`,
  `Papers.arxiv_2312_13472.isAdmittanceTrajectory_sixDofTrajectory`,
  `Papers.arxiv_2312_13472.admittanceEquilibrium_sixDofAdmittance_ne_x₀`,
  `Papers.arxiv_2312_13472.tendsto_sixDofTrajectory`

## Source correspondence

* Source file: `sect_exp.tex` (`arXiv:2312.13472v1`).
* Section V-A (`sect_exp.tex`, lines 4–10, Eq. (15)): multi-axis admittance control law
  $\ddot{\mathbf{x}} = M_d^{-1}(-D_d\dot{\mathbf{x}} - K_d(\mathbf{x} - \mathbf{x}_0)
  + K_f(\mathbf{f}_{\mathrm{meas}} - \mathbf{F}_{\mathrm{ref}}))$, position-tracking vs
  wrench-regulated compliance modes, mechanical passivity, static equilibrium, and global
  exponential stability for positive definite $(M_d, D_d, K_d)$.
* Section V-B (`sect_exp.tex`, line 38): 6-DoF manipulator force-torque admittance instantiation
  (`sixDofAdmittance`, `sixDofTrajectory`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_13472

/-! ### 1. Matrix Operator and Quadratic Form Helpers -/

section MatrixHelpers

private lemma toEuclideanCLM_mul_inv_cancel {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ v) = v := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
  have hclm := congr_arg (fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A v) hmul
  simpa only [map_mul, map_one, mul_apply_eq_comp, Function.comp_apply, one_apply_eq_self]
    using hclm

private lemma toEuclideanCLM_inv_mul_cancel {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) = v := by
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  have hclm := congr_arg (fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A v) hmul
  simpa only [map_mul, map_one, mul_apply_eq_comp, Function.comp_apply, one_apply_eq_self]
    using hclm

private lemma inner_toEuclideanCLM_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ =
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
  calc
    x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) = (Aᵀ *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (A *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by rw [hA.eq]
    _ = y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := dotProduct_comm _ _

private lemma inner_toEuclideanCLM_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

private lemma inner_toEuclideanCLM_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM]
  exact hA.dotProduct_mulVec_pos fun h ↦ hx (WithLp.ofLp_injective 2 h)

private lemma hasDerivAt_half_quad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {u : ℝ → EuclideanSpace ℝ (Fin d)} {u' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪u s, Matrix.toEuclideanCLM (𝕜 := ℝ) A (u s)⟫_ℝ)
      ⟪u', Matrix.toEuclideanCLM (𝕜 := ℝ) A (u t)⟫_ℝ t := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hTu : HasDerivAt (fun s ↦ T (u s)) (T u') t := T.hasFDerivAt.comp_hasDerivAt t hu
  refine ((hu.inner ℝ hTu).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [inner_toEuclideanCLM_symm hA (u t) u']
  ring

private lemma posDef_rayleigh_bounds {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      c₁ * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ∧
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ ≤ c₂ * ‖x‖ ^ 2 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ⟪u, T u⟫_ℝ
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, 1, zero_lt_one, le_rfl, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 _
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨e₀, by simp [S, he₀_norm]⟩
    have hq_cont : Continuous q := continuous_id.inner T.continuous
    obtain ⟨uMin, huMin_S, huMin⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hS_ne hq_cont.continuousOn
    obtain ⟨uMax, _, huMax⟩ :=
      (isCompact_sphere 0 1).exists_isMaxOn hS_ne hq_cont.continuousOn
    have huMin_norm : ‖uMin‖ = 1 := by simpa [S] using huMin_S
    have huMin_ne : uMin ≠ 0 := fun h ↦ by simp [h] at huMin_norm
    refine ⟨q uMin, q uMax, inner_toEuclideanCLM_pos hA huMin_ne, huMax huMin_S, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx_pos
      let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
      have hu_S : u ∈ S := by
        simp [S, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
          inv_mul_cancel₀ hnx_pos.ne']
      have hmin_u : q uMin ≤ q u := huMin hu_S
      have hmax_u : q u ≤ q uMax := huMax hu_S
      have hqu : q u = (‖x‖ ^ 2)⁻¹ * q x := by
        simp only [q, u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hqu] at hmin_u hmax_u
      refine ⟨?_, ?_⟩
      · calc q uMin * ‖x‖ ^ 2 ≤ (‖x‖ ^ 2)⁻¹ * q x * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin_u hsq_pos.le
          _ = q x := by field_simp [hsq_pos.ne']
      · calc q x = (‖x‖ ^ 2)⁻¹ * q x * ‖x‖ ^ 2 := by field_simp [hsq_pos.ne']
          _ ≤ q uMax * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmax_u hsq_pos.le

end MatrixHelpers

/-! ### 2. Admittance Control Law and Mechanical Impedance Equivalence -/

/-- Gain matrices and reference setpoints for a `d`-axis force-torque admittance controller,
consisting of desired inertia `Md`, desired damping `Dd`, desired stiffness `Kd`, force
sensitivity `Kf`, reference pose `x₀`, and reference wrench `Fref`. -/
@[ext]
structure AdmittanceGains (d : ℕ) where
  /-- Desired virtual mass/inertia matrix $M_d$. -/
  Md : Matrix (Fin d) (Fin d) ℝ
  /-- Desired virtual viscous damping matrix $D_d$. -/
  Dd : Matrix (Fin d) (Fin d) ℝ
  /-- Desired virtual spring stiffness matrix $K_d$. -/
  Kd : Matrix (Fin d) (Fin d) ℝ
  /-- Force-torque wrench sensitivity matrix $K_f$. -/
  Kf : Matrix (Fin d) (Fin d) ℝ
  /-- Reference end-effector pose $\mathbf{x}_0$. -/
  x₀ : EuclideanSpace ℝ (Fin d)
  /-- Reference external wrench $\mathbf{F}_{\mathrm{ref}}$. -/
  Fref : EuclideanSpace ℝ (Fin d)

/-- Associated homogeneous mass–spring–damper gains sharing `(Md, Dd, Kd)` with `C` and zero
wrench sensitivity and origin setpoints (`Kf = 0`, `x₀ = 0`, `Fref = 0`). -/
def homogeneousAdmittanceGains {d : ℕ} (C : AdmittanceGains d) : AdmittanceGains d where
  Md := C.Md
  Dd := C.Dd
  Kd := C.Kd
  Kf := 0
  x₀ := 0
  Fref := 0

/-- Definitional equality for `homogeneousAdmittanceGains`. -/
lemma homogeneousAdmittanceGains_def {d : ℕ} (C : AdmittanceGains d) :
    homogeneousAdmittanceGains C =
      { Md := C.Md, Dd := C.Dd, Kd := C.Kd, Kf := 0, x₀ := 0, Fref := 0 } := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_Md {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).Md = C.Md := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_Dd {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).Dd = C.Dd := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_Kd {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).Kd = C.Kd := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_Kf {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).Kf = 0 := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_x₀ {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).x₀ = 0 := rfl

@[simp, grind =] theorem homogeneousAdmittanceGains_Fref {d : ℕ} (C : AdmittanceGains d) :
    (homogeneousAdmittanceGains C).Fref = 0 := rfl

/-- Commanded end-effector acceleration under the multi-axis admittance control law
$M_d^{-1}(-D_d \dot{\mathbf{x}} - K_d(\mathbf{x} - \mathbf{x}_0)
+ K_f(\mathbf{f}_{\mathrm{meas}} - \mathbf{F}_{\mathrm{ref}}))$. -/
noncomputable def admittanceAccel {d : ℕ} (C : AdmittanceGains d)
    (x dx fMeas : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹
    (-Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx -
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas - C.Fref))

/-- Definitional unfolding of `admittanceAccel`. -/
lemma admittanceAccel_def {d : ℕ} (C : AdmittanceGains d)
    (x dx fMeas : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C x dx fMeas =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas - C.Fref)) := rfl

/-- At the reference pose `C.x₀`, zero velocity, and reference wrench `C.Fref`, the commanded
admittance acceleration vanishes. -/
@[grind =]
theorem admittanceAccel_self {d : ℕ} (C : AdmittanceGains d) :
    admittanceAccel C C.x₀ 0 C.Fref = 0 := by
  simp [admittanceAccel]

/-- Commanded acceleration of `homogeneousAdmittanceGains C` reduces to pure unforced
mass–spring–damper acceleration around the origin regardless of the wrench input. -/
@[simp, grind =]
theorem admittanceAccel_homogeneousAdmittanceGains {d : ℕ} (C : AdmittanceGains d)
    (e de fMeas : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel (homogeneousAdmittanceGains C) e de fMeas =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd de -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e) := by
  simp [admittanceAccel, homogeneousAdmittanceGains]

/-- Pure position-tracking specialization when the measured wrench matches `C.Fref`: the
force-feedback term vanishes and `admittanceAccel` reduces to mass–spring–damper tracking of
`C.x₀`. -/
@[simp, grind =]
theorem admittanceAccel_ref_wrench {d : ℕ} (C : AdmittanceGains d)
    (x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C x dx C.Fref =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀)) := by
  simp [admittanceAccel]

/-- Pure position-tracking specialization when the force sensitivity gain `C.Kf` is zero. -/
theorem admittanceAccel_of_kf_eq_zero {d : ℕ} {C : AdmittanceGains d} (hKf : C.Kf = 0)
    (x dx fMeas : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C x dx fMeas =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀)) := by
  simp [admittanceAccel, hKf]

/-- Affine superposition of `admittanceAccel` in pose error `x - C.x₀`, velocity `dx`, and
wrench error `fMeas - C.Fref`. -/
theorem admittanceAccel_superposition {d : ℕ} (C : AdmittanceGains d) (a b : ℝ)
    (e₁ e₂ dx₁ dx₂ df₁ df₂ : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C (C.x₀ + (a • e₁ + b • e₂)) (a • dx₁ + b • dx₂)
        (C.Fref + (a • df₁ + b • df₂)) =
      a • admittanceAccel C (C.x₀ + e₁) dx₁ (C.Fref + df₁) +
        b • admittanceAccel C (C.x₀ + e₂) dx₂ (C.Fref + df₂) := by
  simp only [admittanceAccel, add_sub_cancel_left, map_add, map_sub, map_neg, map_smul]
  module

/-- **Mechanical impedance balance equivalence**: when `C.Md` is invertible (`IsUnit C.Md`), an
acceleration `ddx` equals `admittanceAccel C x dx fMeas` if and only if the mechanical impedance
equation $M_d \ddot{\mathbf{x}} + D_d \dot{\mathbf{x}} + K_d(\mathbf{x} - \mathbf{x}_0)
= K_f(\mathbf{f}_{\mathrm{meas}} - \mathbf{F}_{\mathrm{ref}})$ holds. -/
theorem admittanceAccel_eq_iff_impedance_balance {d : ℕ} {C : AdmittanceGains d}
    (hMd : IsUnit C.Md) {x dx ddx fMeas : EuclideanSpace ℝ (Fin d)} :
    ddx = admittanceAccel C x dx fMeas ↔
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md ddx +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas - C.Fref) := by
  constructor
  · intro h
    rw [h, admittanceAccel_def, toEuclideanCLM_mul_inv_cancel hMd]
    abel
  · intro h
    have hrhs : Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md ddx =
        -Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas - C.Fref) := by
      rw [← h]; abel
    have hinv := congr_arg (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md⁻¹) hrhs
    rwa [toEuclideanCLM_inv_mul_cancel hMd, ← admittanceAccel_def] at hinv

/-- Mechanical impedance balance equivalence specialized to positive definite inertia `C.Md`. -/
theorem admittanceAccel_eq_iff_impedance_balance_of_posDef {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) {x dx ddx fMeas : EuclideanSpace ℝ (Fin d)} :
    ddx = admittanceAccel C x dx fMeas ↔
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md ddx +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd dx +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - C.x₀) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas - C.Fref) :=
  admittanceAccel_eq_iff_impedance_balance hMd.isUnit

/-- Continuous-time second-order admittance trajectory predicate: `x : ℝ → EuclideanSpace ℝ (Fin d)`
is twice everywhere differentiable in time and its second derivative satisfies the admittance
control ODE under external wrench profile `fMeas`. -/
def IsAdmittanceTrajectory {d : ℕ} (C : AdmittanceGains d)
    (fMeas x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ dx ddx : ℝ → EuclideanSpace ℝ (Fin d),
    (∀ t, HasDerivAt x (dx t) t) ∧
    (∀ t, HasDerivAt dx (ddx t) t) ∧
    ∀ t, ddx t = admittanceAccel C (x t) (dx t) (fMeas t)

/-- Definitional unfolding of `IsAdmittanceTrajectory`. -/
lemma isAdmittanceTrajectory_def {d : ℕ} (C : AdmittanceGains d)
    (fMeas x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmittanceTrajectory C fMeas x ↔
      ∃ dx ddx : ℝ → EuclideanSpace ℝ (Fin d),
        (∀ t, HasDerivAt x (dx t) t) ∧
        (∀ t, HasDerivAt dx (ddx t) t) ∧
        ∀ t, ddx t = admittanceAccel C (x t) (dx t) (fMeas t) := Iff.rfl

/-- Every admittance trajectory has `HasDerivAt x (deriv x t) t` at every `t : ℝ`. -/
theorem IsAdmittanceTrajectory.hasDerivAt {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) (t : ℝ) :
    HasDerivAt x (deriv x t) t := by
  rcases hx with ⟨dx, _, hdx, _, _⟩
  rw [(hdx t).deriv]
  exact hdx t

/-- Every admittance trajectory `x` is everywhere differentiable on `ℝ`. -/
theorem IsAdmittanceTrajectory.differentiable {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) :
    Differentiable ℝ x :=
  fun t ↦ (hx.hasDerivAt t).differentiableAt

/-- Every admittance trajectory `x` is continuous on `ℝ`. -/
theorem IsAdmittanceTrajectory.continuous {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) :
    Continuous x :=
  hx.differentiable.continuous

/-- The velocity `deriv x` of an admittance trajectory satisfies `HasDerivAt` with derivative
`admittanceAccel C (x t) (deriv x t) (fMeas t)` at every `t : ℝ`. -/
theorem IsAdmittanceTrajectory.hasDerivAt_deriv {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) (t : ℝ) :
    HasDerivAt (deriv x) (admittanceAccel C (x t) (deriv x t) (fMeas t)) t := by
  rcases hx with ⟨dx, ddx, hdx, hddx, heq⟩
  have hfun : deriv x = dx := funext fun s ↦ (hdx s).deriv
  rw [hfun, ← heq t]
  exact hddx t

/-- The velocity `deriv x` of an admittance trajectory is everywhere differentiable on `ℝ`. -/
theorem IsAdmittanceTrajectory.differentiable_deriv {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) :
    Differentiable ℝ (deriv x) :=
  fun t ↦ (hx.hasDerivAt_deriv t).differentiableAt

/-- The velocity `deriv x` of an admittance trajectory is continuous on `ℝ`. -/
theorem IsAdmittanceTrajectory.continuous_deriv {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) :
    Continuous (deriv x) :=
  hx.differentiable_deriv.continuous

/-- Pointwise second-derivative ODE satisfied by any admittance trajectory. -/
theorem IsAdmittanceTrajectory.deriv_deriv_eq {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsAdmittanceTrajectory C fMeas x) (t : ℝ) :
    deriv (deriv x) t = admittanceAccel C (x t) (deriv x t) (fMeas t) :=
  (hx.hasDerivAt_deriv t).deriv

/-- Equivalence between `IsAdmittanceTrajectory` and twice differentiability with second derivative
given by `admittanceAccel`. -/
theorem isAdmittanceTrajectory_iff_differentiable {d : ℕ} {C : AdmittanceGains d}
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsAdmittanceTrajectory C fMeas x ↔
      Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
        ∀ t, deriv (deriv x) t = admittanceAccel C (x t) (deriv x t) (fMeas t) :=
  ⟨fun hx ↦ ⟨hx.differentiable, hx.differentiable_deriv, hx.deriv_deriv_eq⟩,
    fun ⟨hx, hdx, heq⟩ ↦ ⟨deriv x, deriv (deriv x), fun t ↦ (hx t).hasDerivAt,
      fun t ↦ (hdx t).hasDerivAt, heq⟩⟩

/-- Pointwise mechanical impedance balance along an admittance trajectory when `IsUnit C.Md`. -/
theorem IsAdmittanceTrajectory.impedance_balance {d : ℕ} {C : AdmittanceGains d}
    (hMd : IsUnit C.Md) {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C fMeas x) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv (deriv x) t) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x t - C.x₀) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref) :=
  (admittanceAccel_eq_iff_impedance_balance hMd).mp (hx.deriv_deriv_eq t)

/-- Resting at `C.x₀` under constant reference wrench `C.Fref` is always an admittance
trajectory. -/
@[simp]
theorem isAdmittanceTrajectory_const_self {d : ℕ} (C : AdmittanceGains d) :
    IsAdmittanceTrajectory C (fun _ ↦ C.Fref) (fun _ ↦ C.x₀) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ hasDerivAt_const _ _, fun _ ↦ hasDerivAt_const _ _,
    fun _ ↦ by simp⟩

/-! ### 3. Compliant Static Equilibrium and Shifted Homogeneous Coordinates -/

/-- Compliant static equilibrium pose under a constant external wrench `fConst`, given by
$\mathbf{x}_0 + K_d^{-1} K_f(\mathbf{f}_{\mathrm{const}} - \mathbf{F}_{\mathrm{ref}})$. -/
noncomputable def admittanceEquilibrium {d : ℕ} (C : AdmittanceGains d)
    (fConst : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  C.x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd⁻¹
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref))

/-- Definitional unfolding of `admittanceEquilibrium`. -/
lemma admittanceEquilibrium_def {d : ℕ} (C : AdmittanceGains d)
    (fConst : EuclideanSpace ℝ (Fin d)) :
    admittanceEquilibrium C fConst =
      C.x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref)) := rfl

/-- When the external wrench equals `C.Fref`, the compliant static equilibrium coincides with the
reference pose `C.x₀`. -/
@[simp, grind =]
theorem admittanceEquilibrium_self {d : ℕ} (C : AdmittanceGains d) :
    admittanceEquilibrium C C.Fref = C.x₀ := by
  simp [admittanceEquilibrium]

/-- When the force sensitivity `C.Kf` is zero, the compliant equilibrium equals `C.x₀` for every
constant wrench. -/
theorem admittanceEquilibrium_of_kf_eq_zero {d : ℕ} {C : AdmittanceGains d} (hKf : C.Kf = 0)
    (fConst : EuclideanSpace ℝ (Fin d)) :
    admittanceEquilibrium C fConst = C.x₀ := by
  simp [admittanceEquilibrium, hKf]

/-- Static spring–wrench balance at `admittanceEquilibrium C fConst` when `IsUnit C.Kd`:
$K_d(\mathbf{x}^* - \mathbf{x}_0) = K_f(\mathbf{f}_{\mathrm{const}} - \mathbf{F}_{\mathrm{ref}})$.
-/
theorem toEuclideanCLM_Kd_admittanceEquilibrium_sub {d : ℕ} {C : AdmittanceGains d}
    (hKd : IsUnit C.Kd) (fConst : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (admittanceEquilibrium C fConst - C.x₀) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref) := by
  rw [admittanceEquilibrium_def, add_sub_cancel_left]
  exact toEuclideanCLM_mul_inv_cancel hKd _

/-- At `admittanceEquilibrium C fConst` and zero velocity under wrench `fConst`, the commanded
acceleration vanishes whenever `IsUnit C.Kd`. -/
theorem admittanceAccel_equilibrium {d : ℕ} {C : AdmittanceGains d} (hKd : IsUnit C.Kd)
    (fConst : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C (admittanceEquilibrium C fConst) 0 fConst = 0 := by
  rw [admittanceAccel_def, toEuclideanCLM_Kd_admittanceEquilibrium_sub hKd]; simp

/-- **Characterization of constant admittance trajectories**: when `IsUnit C.Md` and `IsUnit C.Kd`,
a constant pose `fun _ ↦ xStar` is an admittance trajectory under constant external wrench
`fun _ ↦ fConst` if and only if `xStar = admittanceEquilibrium C fConst`. -/
theorem isAdmittanceTrajectory_const_iff {d : ℕ} {C : AdmittanceGains d}
    (hMd : IsUnit C.Md) (hKd : IsUnit C.Kd) (fConst xStar : EuclideanSpace ℝ (Fin d)) :
    IsAdmittanceTrajectory C (fun _ ↦ fConst) (fun _ ↦ xStar) ↔
      xStar = admittanceEquilibrium C fConst := by
  constructor
  · intro hx
    have hbal := hx.impedance_balance hMd 0
    have hdx : deriv (fun _ : ℝ ↦ xStar) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    rw [hdx] at hbal
    simp only [deriv_const, map_zero, zero_add] at hbal
    have hinv := congr_arg (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd⁻¹) hbal
    rw [toEuclideanCLM_inv_mul_cancel hKd] at hinv
    rw [admittanceEquilibrium_def, ← hinv]; abel
  · rintro rfl
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ hasDerivAt_const _ _, fun _ ↦ hasDerivAt_const _ _,
      fun _ ↦ (admittanceAccel_equilibrium hKd fConst).symm⟩

/-- Constant-trajectory equilibrium characterization under positive definite `C.Md` and `C.Kd`. -/
theorem isAdmittanceTrajectory_const_iff_of_posDef {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.PosDef) (fConst xStar : EuclideanSpace ℝ (Fin d)) :
    IsAdmittanceTrajectory C (fun _ ↦ fConst) (fun _ ↦ xStar) ↔
      xStar = admittanceEquilibrium C fConst :=
  isAdmittanceTrajectory_const_iff hMd.isUnit hKd.isUnit fConst xStar

/-- Rewriting `admittanceAccel` under constant wrench `fConst` in terms of the equilibrium offset
`x - admittanceEquilibrium C fConst` when `IsUnit C.Kd`. -/
theorem admittanceAccel_eq_homogeneous_sub_equilibrium {d : ℕ} {C : AdmittanceGains d}
    (hKd : IsUnit C.Kd) (x dx fConst : EuclideanSpace ℝ (Fin d)) :
    admittanceAccel C x dx fConst =
      admittanceAccel (homogeneousAdmittanceGains C)
        (x - admittanceEquilibrium C fConst) dx 0 := by
  rw [admittanceAccel_def, admittanceAccel_homogeneousAdmittanceGains]
  congr 1
  have hsplit : x - C.x₀ =
      (x - admittanceEquilibrium C fConst) + (admittanceEquilibrium C fConst - C.x₀) := by abel
  rw [hsplit, map_add, toEuclideanCLM_Kd_admittanceEquilibrium_sub hKd]; abel

/-- **Shifted homogeneous coordinates**: under constant external wrench `fConst` and invertible
stiffness `IsUnit C.Kd`, `x` satisfies `IsAdmittanceTrajectory C (fun _ ↦ fConst) x` if and only
if the error trajectory `fun t ↦ x t - admittanceEquilibrium C fConst` satisfies the unforced
homogeneous dynamics `IsAdmittanceTrajectory (homogeneousAdmittanceGains C) (fun _ ↦ 0)`. -/
theorem isAdmittanceTrajectory_const_wrench_iff_homogeneous {d : ℕ} {C : AdmittanceGains d}
    (hKd : IsUnit C.Kd) (fConst : EuclideanSpace ℝ (Fin d))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAdmittanceTrajectory C (fun _ ↦ fConst) x ↔
      IsAdmittanceTrajectory (homogeneousAdmittanceGains C) (fun _ ↦ 0)
        (fun t ↦ x t - admittanceEquilibrium C fConst) := by
  constructor
  · rintro ⟨dx, ddx, hdx, hddx, heq⟩
    refine ⟨dx, ddx, fun t ↦ (hdx t).sub_const _, hddx, fun t ↦ ?_⟩
    rw [heq t]; exact admittanceAccel_eq_homogeneous_sub_equilibrium hKd (x t) (dx t) fConst
  · rintro ⟨dx, ddx, hde, hddx, heq⟩
    refine ⟨dx, ddx, fun t ↦ ?_, hddx, fun t ↦ ?_⟩
    · simpa only [sub_add_cancel] using (hde t).add_const (admittanceEquilibrium C fConst)
    · rw [heq t]
      exact (admittanceAccel_eq_homogeneous_sub_equilibrium hKd (x t) (dx t) fConst).symm

/-- Homogeneous error impedance equation $M_d \ddot{\mathbf{e}}(t) + D_d \dot{\mathbf{e}}(t)
+ K_d \mathbf{e}(t) = 0$ for $\mathbf{e}(t) = \mathbf{x}(t) - \mathbf{x}^*$ along any trajectory
under constant wrench `fConst` when `IsUnit C.Md` and `IsUnit C.Kd`. -/
theorem IsAdmittanceTrajectory.error_impedance_eq_zero {d : ℕ} {C : AdmittanceGains d}
    (hMd : IsUnit C.Md) (hKd : IsUnit C.Kd) {fConst : EuclideanSpace ℝ (Fin d)}
    {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md
      (deriv (deriv fun s ↦ x s - admittanceEquilibrium C fConst) t) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd
        (deriv (fun s ↦ x s - admittanceEquilibrium C fConst) t) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x t - admittanceEquilibrium C fConst) = 0 := by
  have hde : (deriv fun s ↦ x s - admittanceEquilibrium C fConst) = deriv x :=
    funext fun s ↦ ((hx.hasDerivAt s).sub_const _).deriv
  rw [hde]
  have hbal := hx.impedance_balance hMd t
  have hsplit : x t - C.x₀ =
      (x t - admittanceEquilibrium C fConst) + (admittanceEquilibrium C fConst - C.x₀) := by abel
  rw [hsplit, map_add, toEuclideanCLM_Kd_admittanceEquilibrium_sub hKd] at hbal
  generalize x t - admittanceEquilibrium C fConst = e₀ at hbal ⊢
  calc
    Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv (deriv x) t) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀ =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv (deriv x) t) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t) +
          (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀ +
            Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref))) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fConst - C.Fref) := by abel
    _ = 0 := by rw [hbal, sub_self]

/-! ### 4. Mechanical Passivity, Lyapunov Energy Dissipation, and Uniform Boundedness -/

/-- Mechanical kinetic plus elastic storage energy around a reference pose `xRef`:
$E(\mathbf{x}, \dot{\mathbf{x}}) = \frac{1}{2}\langle \dot{\mathbf{x}}, M_d \dot{\mathbf{x}}\rangle
+ \frac{1}{2}\langle \mathbf{x} - \mathbf{x}_{\mathrm{ref}},
K_d(\mathbf{x} - \mathbf{x}_{\mathrm{ref}})\rangle$. -/
noncomputable def admittanceEnergy {d : ℕ} (C : AdmittanceGains d)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪dx, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md dx⟫_ℝ +
    (1 / 2) * ⟪x - xRef, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - xRef)⟫_ℝ

/-- Definitional unfolding of `admittanceEnergy`. -/
lemma admittanceEnergy_def {d : ℕ} (C : AdmittanceGains d)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceEnergy C xRef x dx =
      (1 / 2) * ⟪dx, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md dx⟫_ℝ +
        (1 / 2) * ⟪x - xRef, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x - xRef)⟫_ℝ := rfl

/-- Storage energy vanishes at `(xRef, 0)`. -/
@[simp, grind =]
theorem admittanceEnergy_self {d : ℕ} (C : AdmittanceGains d) (xRef : EuclideanSpace ℝ (Fin d)) :
    admittanceEnergy C xRef xRef 0 = 0 := by
  simp [admittanceEnergy]

/-- Storage energy of `homogeneousAdmittanceGains C` around `0` at `(x - xRef, dx)` equals
`admittanceEnergy C xRef x dx`. -/
@[simp, grind =]
theorem admittanceEnergy_homogeneousAdmittanceGains {d : ℕ} (C : AdmittanceGains d)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceEnergy (homogeneousAdmittanceGains C) 0 (x - xRef) dx =
      admittanceEnergy C xRef x dx := by
  simp [admittanceEnergy]

/-- Nonnegativity of `admittanceEnergy` under positive semidefinite `C.Md` and `C.Kd`. -/
theorem admittanceEnergy_nonneg {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosSemidef) (hKd : C.Kd.PosSemidef)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    0 ≤ admittanceEnergy C xRef x dx := by
  rw [admittanceEnergy_def]
  linarith [inner_toEuclideanCLM_nonneg hMd dx, inner_toEuclideanCLM_nonneg hKd (x - xRef)]

/-- Strict positivity characterization of `admittanceEnergy` under positive definite `C.Md` and
`C.Kd`: energy is strictly positive if and only if `x ≠ xRef ∨ dx ≠ 0`. -/
theorem admittanceEnergy_pos_iff {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.PosDef)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    0 < admittanceEnergy C xRef x dx ↔ x ≠ xRef ∨ dx ≠ 0 := by
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨rfl, rfl⟩
    simp at hpos
  · intro hne
    rw [admittanceEnergy_def]
    have h1 := inner_toEuclideanCLM_nonneg hMd.posSemidef dx
    have h2 := inner_toEuclideanCLM_nonneg hKd.posSemidef (x - xRef)
    rcases hne with hx | hdx
    · linarith [inner_toEuclideanCLM_pos hKd (sub_ne_zero.mpr hx)]
    · linarith [inner_toEuclideanCLM_pos hMd hdx]

/-- Zero-energy characterization under positive definite `C.Md` and `C.Kd`. -/
theorem admittanceEnergy_eq_zero_iff {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.PosDef)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceEnergy C xRef x dx = 0 ↔ x = xRef ∧ dx = 0 := by
  constructor
  · intro hz
    have hnot : ¬ (x ≠ xRef ∨ dx ≠ 0) := by
      rw [← admittanceEnergy_pos_iff hMd hKd xRef x dx, hz]; exact lt_irrefl 0
    push Not at hnot; exact hnot
  · rintro ⟨rfl, rfl⟩; exact admittanceEnergy_self C x

/-- **Rayleigh quadratic upper and lower bounds** on `admittanceEnergy` when `C.Md.PosDef` and
`C.Kd.PosDef`. -/
theorem exists_admittanceEnergy_quadratic_bounds {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ xRef x dx : EuclideanSpace ℝ (Fin d),
      c₁ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) ≤ admittanceEnergy C xRef x dx ∧
        admittanceEnergy C xRef x dx ≤ c₂ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) := by
  obtain ⟨m₁, m₂, hm₁, hm₁₂, hM⟩ := posDef_rayleigh_bounds hMd
  obtain ⟨k₁, k₂, hk₁, hk₁₂, hK⟩ := posDef_rayleigh_bounds hKd
  let c₁ : ℝ := (1 / 2) * min k₁ m₁
  let c₂ : ℝ := (1 / 2) * max k₂ m₂
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp [c₁, c₂]
    linarith [min_le_left k₁ m₁, le_max_left k₂ m₂]
  refine ⟨c₁, c₂, hc₁_pos, hc₁₂, fun xRef x dx ↦ ?_⟩
  obtain ⟨hM_lo, hM_hi⟩ := hM dx
  obtain ⟨hK_lo, hK_hi⟩ := hK (x - xRef)
  have hmin_k := mul_le_mul_of_nonneg_right (min_le_left k₁ m₁) (sq_nonneg ‖x - xRef‖)
  have hmin_m := mul_le_mul_of_nonneg_right (min_le_right k₁ m₁) (sq_nonneg ‖dx‖)
  have hmax_k := mul_le_mul_of_nonneg_right (le_max_left k₂ m₂) (sq_nonneg ‖x - xRef‖)
  have hmax_m := mul_le_mul_of_nonneg_right (le_max_right k₂ m₂) (sq_nonneg ‖dx‖)
  rw [admittanceEnergy_def]
  constructor <;> dsimp [c₁, c₂] <;> linarith

/-- **Exact passivity power-balance identity**: along any admittance trajectory `x` for arbitrary
time-varying wrench `fMeas`, when `C.Md.PosDef` and `C.Kd.IsSymm`, the time derivative of the
mechanical energy around `C.x₀` equals dissipated damping power plus external wrench power:
$\dot{E}(t) = -\langle \dot{\mathbf{x}}(t), D_d \dot{\mathbf{x}}(t)\rangle
+ \langle \dot{\mathbf{x}}(t), K_f(\mathbf{f}_{\mathrm{meas}}(t) - \mathbf{F}_{\mathrm{ref}})
\rangle$. -/
theorem hasDerivAt_admittanceEnergy {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.IsSymm)
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C fMeas x) (t : ℝ) :
    HasDerivAt (fun s ↦ admittanceEnergy C C.x₀ (x s) (deriv x s))
      (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
        ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ) t := by
  have hMd_symm : C.Md.IsSymm := Matrix.isHermitian_iff_isSymm.mp hMd.isHermitian
  have hkin := hasDerivAt_half_quad hMd_symm (hx.hasDerivAt_deriv t)
  have hpot := hasDerivAt_half_quad hKd ((hx.hasDerivAt t).sub_const C.x₀)
  refine (hkin.add hpot).congr_deriv ?_
  have hbal := (admittanceAccel_eq_iff_impedance_balance hMd.isUnit).mp
    (rfl : admittanceAccel C (x t) (deriv x t) (fMeas t) = _)
  have hMd_accel :
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (admittanceAccel C (x t) (deriv x t) (fMeas t)) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x t - C.x₀) =
        -Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref) := by
    rw [← hbal]; abel
  rw [inner_toEuclideanCLM_symm hMd_symm _ (deriv x t), ← inner_add_right, hMd_accel,
    inner_add_right, inner_neg_right]

/-- Exact integral energy-balance identity on `[t₀, t₁]` along any admittance trajectory when
`fMeas` is continuous on `Icc t₀ t₁`. -/
theorem admittanceEnergy_passivity_integral_eq {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.IsSymm)
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C fMeas x) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hf : ContinuousOn fMeas (Icc t₀ t₁)) :
    admittanceEnergy C C.x₀ (x t₁) (deriv x t₁) -
      admittanceEnergy C C.x₀ (x t₀) (deriv x t₀) =
      ∫ t in t₀..t₁,
        (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
          ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ) := by
  have hv : ContinuousOn (deriv x) (Icc t₀ t₁) := hx.continuous_deriv.continuousOn
  have hdiss_cont : ContinuousOn
      (fun t ↦ -⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ) (Icc t₀ t₁) :=
    (hv.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd).continuous.comp_continuousOn hv)).neg
  have hsup_cont : ContinuousOn
      (fun t ↦ ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ)
      (Icc t₀ t₁) :=
    hv.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf).continuous.comp_continuousOn
      (hf.sub continuousOn_const))
  have hint : IntervalIntegrable
      (fun t ↦ -⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
        ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ)
      MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (hdiss_cont.add hsup_cont).integrableOn_Icc
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_admittanceEnergy hMd hKd hx t) hint).symm

/-- **Mechanical passivity storage–supply inequality**: on `[t₀, t₁]` (`t₀ ≤ t₁`), when
`C.Md.PosDef`, `C.Dd.PosSemidef`, `C.Kd.IsSymm`, and `fMeas` is continuous on `Icc t₀ t₁`, the
change in stored mechanical energy is bounded above by the externally supplied wrench work
$\int_{t_0}^{t_1} \langle \dot{\mathbf{x}}(t),
K_f(\mathbf{f}_{\mathrm{meas}}(t) - \mathbf{F}_{\mathrm{ref}})\rangle\,dt$. -/
theorem admittanceEnergy_passivity_integral_le {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hDd : C.Dd.PosSemidef) (hKd : C.Kd.IsSymm)
    {fMeas x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C fMeas x) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hf : ContinuousOn fMeas (Icc t₀ t₁)) :
    admittanceEnergy C C.x₀ (x t₁) (deriv x t₁) -
      admittanceEnergy C C.x₀ (x t₀) (deriv x t₀) ≤
      ∫ t in t₀..t₁,
        ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ := by
  rw [admittanceEnergy_passivity_integral_eq hMd hKd hx ht hf]
  have hv : ContinuousOn (deriv x) (Icc t₀ t₁) := hx.continuous_deriv.continuousOn
  have hdiss_cont : ContinuousOn
      (fun t ↦ -⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ) (Icc t₀ t₁) :=
    (hv.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd).continuous.comp_continuousOn hv)).neg
  have hsup_cont : ContinuousOn
      (fun t ↦ ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ)
      (Icc t₀ t₁) :=
    hv.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf).continuous.comp_continuousOn
      (hf.sub continuousOn_const))
  have hint₁ : IntervalIntegrable
      (fun t ↦ -⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
        ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ)
      MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact (hdiss_cont.add hsup_cont).integrableOn_Icc
  have hint₂ : IntervalIntegrable
      (fun t ↦ ⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kf (fMeas t - C.Fref)⟫_ℝ)
      MeasureTheory.volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hsup_cont.integrableOn_Icc
  refine intervalIntegral.integral_mono_on ht hint₁ hint₂ fun t _ ↦ ?_
  linarith [inner_toEuclideanCLM_nonneg hDd (deriv x t)]

/-- **Autonomous energy dissipation around compliant equilibrium**: for a constant external wrench
`fConst`, when `C.Md.PosDef`, `C.Kd.IsSymm`, and `IsUnit C.Kd`, the storage energy centered at
`admittanceEquilibrium C fConst` satisfies
$\dot{E}(t) = -\langle \dot{\mathbf{x}}(t), D_d \dot{\mathbf{x}}(t)\rangle$. -/
theorem hasDerivAt_admittanceEnergy_equilibrium {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd_symm : C.Kd.IsSymm) (hKd_unit : IsUnit C.Kd)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) (t : ℝ) :
    HasDerivAt
      (fun s ↦ admittanceEnergy C (admittanceEquilibrium C fConst) (x s) (deriv x s))
      (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ) t := by
  let xEq := admittanceEquilibrium C fConst
  let e : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x s - xEq
  have he : IsAdmittanceTrajectory (homogeneousAdmittanceGains C) (fun _ ↦ 0) e :=
    (isAdmittanceTrajectory_const_wrench_iff_homogeneous hKd_unit fConst x).mp hx
  have hderiv_e : deriv e = deriv x := funext fun s ↦ ((hx.hasDerivAt s).sub_const xEq).deriv
  have hhom := hasDerivAt_admittanceEnergy (C := homogeneousAdmittanceGains C) hMd hKd_symm he t
  refine (hhom.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [hderiv_e, homogeneousAdmittanceGains_x₀]
    exact (admittanceEnergy_homogeneousAdmittanceGains C xEq (x s) (deriv x s)).symm
  · rw [hderiv_e, homogeneousAdmittanceGains_Dd, homogeneousAdmittanceGains_Kf,
      homogeneousAdmittanceGains_Fref, sub_self, map_zero, inner_zero_right, add_zero]

/-- Autonomous energy dissipation specialized to `C.Md.PosDef` and `C.Kd.PosDef`. -/
theorem hasDerivAt_admittanceEnergy_equilibrium_of_posDef {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd : C.Kd.PosDef)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) (t : ℝ) :
    HasDerivAt
      (fun s ↦ admittanceEnergy C (admittanceEquilibrium C fConst) (x s) (deriv x s))
      (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ) t :=
  hasDerivAt_admittanceEnergy_equilibrium hMd
    (Matrix.isHermitian_iff_isSymm.mp hKd.isHermitian) hKd.isUnit hx t

/-- When `C.Md.PosDef`, `C.Dd.PosSemidef`, and `C.Kd.PosDef`, the mechanical storage energy
centered at `admittanceEquilibrium C fConst` is `Antitone` along every trajectory under constant
external wrench `fConst`. -/
theorem antitone_admittanceEnergy_equilibrium {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hDd : C.Dd.PosSemidef) (hKd : C.Kd.PosDef)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) :
    Antitone (fun t ↦ admittanceEnergy C (admittanceEquilibrium C fConst) (x t) (deriv x t)) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_admittanceEnergy_equilibrium_of_posDef hMd hKd hx t)
    (fun t ↦ by
      change -⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ ≤ (0 : ℝ)
      linarith [inner_toEuclideanCLM_nonneg hDd (deriv x t)])

/-- **Uniform forward state and velocity bound**: when `C.Md.PosDef`, `C.Dd.PosSemidef`, and
`C.Kd.PosDef`, there exists `B > 0` depending only on `C` such that along any trajectory under
constant wrench `fConst`, the squared error plus velocity norm at time `t ≥ t₀` is bounded by `B`
times its value at `t₀`. -/
theorem exists_admittance_uniform_bound {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hDd : C.Dd.PosSemidef) (hKd : C.Kd.PosDef) :
    ∃ B : ℝ, 0 < B ∧ ∀ (fConst : EuclideanSpace ℝ (Fin d))
      (x : ℝ → EuclideanSpace ℝ (Fin d)),
      IsAdmittanceTrajectory C (fun _ ↦ fConst) x →
      ∀ {t₀ t : ℝ}, t₀ ≤ t →
        ‖x t - admittanceEquilibrium C fConst‖ ^ 2 + ‖deriv x t‖ ^ 2 ≤
          B * (‖x t₀ - admittanceEquilibrium C fConst‖ ^ 2 + ‖deriv x t₀‖ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbounds⟩ := exists_admittanceEnergy_quadratic_bounds hMd hKd
  refine ⟨c₂ / c₁, div_pos (hc₁.trans_le hc₁₂) hc₁, fun fConst x hx {t₀ t} ht ↦ ?_⟩
  let xEq := admittanceEquilibrium C fConst
  have hanti := antitone_admittanceEnergy_equilibrium hMd hDd hKd hx ht
  have hchain := (hbounds xEq (x t) (deriv x t)).1.trans
    (hanti.trans (hbounds xEq (x t₀) (deriv x t₀)).2)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith

/-! ### 5. Global Exponential Convergence and Damping Sharpness -/

/-- Cross-term Chetaev–Lyapunov function combining mechanical storage energy around `xRef` with an
`ε`-weighted position–momentum inner product $\varepsilon \langle \mathbf{x} -
\mathbf{x}_{\mathrm{ref}}, M_d \dot{\mathbf{x}}\rangle$. -/
noncomputable def admittanceLyapunov {d : ℕ} (C : AdmittanceGains d) (ε : ℝ)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) : ℝ :=
  admittanceEnergy C xRef x dx +
    ε * ⟪x - xRef, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md dx⟫_ℝ

/-- Definitional unfolding of `admittanceLyapunov`. -/
lemma admittanceLyapunov_def {d : ℕ} (C : AdmittanceGains d) (ε : ℝ)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceLyapunov C ε xRef x dx =
      admittanceEnergy C xRef x dx +
        ε * ⟪x - xRef, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md dx⟫_ℝ := rfl

/-- `admittanceLyapunov` vanishes at `(xRef, 0)`. -/
@[simp, grind =]
theorem admittanceLyapunov_self {d : ℕ} (C : AdmittanceGains d) (ε : ℝ)
    (xRef : EuclideanSpace ℝ (Fin d)) :
    admittanceLyapunov C ε xRef xRef 0 = 0 := by
  simp [admittanceLyapunov]

/-- For `ε = 0`, `admittanceLyapunov` reduces to `admittanceEnergy`. -/
@[simp, grind =]
theorem admittanceLyapunov_zero_left {d : ℕ} (C : AdmittanceGains d)
    (xRef x dx : EuclideanSpace ℝ (Fin d)) :
    admittanceLyapunov C 0 xRef x dx = admittanceEnergy C xRef x dx := by
  simp [admittanceLyapunov]

/-- Time derivative of the Chetaev–Lyapunov functional `admittanceLyapunov` around
`admittanceEquilibrium C fConst` along any constant-wrench admittance trajectory. -/
theorem hasDerivAt_admittanceLyapunov_equilibrium {d : ℕ} {C : AdmittanceGains d}
    (hMd : Matrix.PosDef C.Md) (hKd : Matrix.PosDef C.Kd) (ε : ℝ)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) (t : ℝ) :
    let xEq := admittanceEquilibrium C fConst
    HasDerivAt (fun s ↦ admittanceLyapunov C ε xEq (x s) (deriv x s))
      (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
        ε * (⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv x t)⟫_ℝ -
          ⟪x t - xEq, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ -
          ⟪x t - xEq, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x t - xEq)⟫_ℝ)) t := by
  have hE := hasDerivAt_admittanceEnergy_equilibrium_of_posDef hMd hKd hx t
  have he : HasDerivAt (fun s ↦ x s - admittanceEquilibrium C fConst) (deriv x t) t :=
    (hx.hasDerivAt t).sub_const (admittanceEquilibrium C fConst)
  have hTMv : HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv x s))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (admittanceAccel C (x t) (deriv x t) fConst)) t :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt_deriv t)
  change HasDerivAt
    (fun s ↦ admittanceLyapunov C ε (admittanceEquilibrium C fConst) (x s) (deriv x s))
    (-⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ +
      ε * (⟪deriv x t, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (deriv x t)⟫_ℝ -
        ⟪x t - admittanceEquilibrium C fConst,
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t)⟫_ℝ -
        ⟪x t - admittanceEquilibrium C fConst,
          Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd (x t - admittanceEquilibrium C fConst)⟫_ℝ)) t
  refine (hE.add ((he.inner ℝ hTMv).const_mul ε)).congr_deriv ?_
  have hacc := admittanceAccel_eq_homogeneous_sub_equilibrium hKd.isUnit (x t) (deriv x t) fConst
  have hbal :
      Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md (admittanceAccel C (x t) (deriv x t) fConst) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd (deriv x t) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd ((x t - admittanceEquilibrium C fConst) - 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) (0 - 0) :=
    (admittanceAccel_eq_iff_impedance_balance (C := homogeneousAdmittanceGains C) hMd.isUnit).mp
      hacc
  generalize admittanceAccel C (x t) (deriv x t) fConst = a at hbal ⊢
  generalize x t - admittanceEquilibrium C fConst = e₀ at hbal ⊢
  generalize deriv x t = v at hbal ⊢
  rw [sub_zero e₀, sub_self, map_zero] at hbal
  have hTM_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md a =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd v - Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀ := by
    calc Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md a =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md a + Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd v +
            Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd v -
            Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀ := by abel
      _ = -Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd v - Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e₀ := by
          rw [hbal]; abel
  rw [hTM_eq, inner_sub_right, inner_neg_right]; ring

/-- **Exponentially weighted Chetaev–Lyapunov monotonicity**: for any `d : ℕ` and any positive
definite `(C.Md, C.Dd, C.Kd)` (without diagonal or commutativity assumptions), there exist
`ε > 0`, `α > 0`, and quadratic bounds `0 < q₁ ≤ q₂` such that `admittanceLyapunov C ε` is
quadratically equivalent to `‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2` and `t ↦ exp (α * t) * W_ε(t)` has
nonpositive derivative everywhere (hence is `Antitone`) along every constant-wrench trajectory. -/
theorem exists_admittanceLyapunov_exp_antitone {d : ℕ} {C : AdmittanceGains d}
    (hMd : Matrix.PosDef C.Md) (hDd : Matrix.PosDef C.Dd) (hKd : Matrix.PosDef C.Kd) :
    ∃ ε α q₁ q₂ : ℝ, 0 < ε ∧ 0 < α ∧ 0 < q₁ ∧ q₁ ≤ q₂ ∧
      (∀ xRef x dx : EuclideanSpace ℝ (Fin d),
        q₁ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) ≤ admittanceLyapunov C ε xRef x dx ∧
          admittanceLyapunov C ε xRef x dx ≤ q₂ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2)) ∧
      ∀ (fConst : EuclideanSpace ℝ (Fin d)) (x : ℝ → EuclideanSpace ℝ (Fin d)),
        IsAdmittanceTrajectory C (fun _ ↦ fConst) x →
        (∀ t : ℝ, ∃ w' ≤ 0, HasDerivAt
          (fun s ↦ Real.exp (α * s) *
            admittanceLyapunov C ε (admittanceEquilibrium C fConst) (x s) (deriv x s)) w' t) ∧
          Antitone (fun t ↦ Real.exp (α * t) *
            admittanceLyapunov C ε (admittanceEquilibrium C fConst) (x t) (deriv x t)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hE_bounds⟩ := exists_admittanceEnergy_quadratic_bounds hMd hKd
  obtain ⟨m₁, m₂, hm₁, hm₁₂, hM_ray⟩ := posDef_rayleigh_bounds hMd
  obtain ⟨d₁, _, hd₁, _, hD_ray⟩ := posDef_rayleigh_bounds hDd
  obtain ⟨k₁, _, hk₁, _, hK_ray⟩ := posDef_rayleigh_bounds hKd
  let TM := Matrix.toEuclideanCLM (𝕜 := ℝ) C.Md
  let TD := Matrix.toEuclideanCLM (𝕜 := ℝ) C.Dd
  let μM : ℝ := ‖TM‖ + 1
  let μD : ℝ := ‖TD‖ + 1
  have hμM : 0 < μM := by dsimp [μM]; positivity
  have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
  let Bv : ℝ := m₂ + μD ^ 2 / (2 * k₁)
  have hBv : 0 < Bv := by dsimp [Bv]; positivity
  let ε : ℝ := min (c₁ / μM) (d₁ / (2 * Bv))
  have hε : 0 < ε := lt_min (div_pos hc₁ hμM) (div_pos hd₁ (by positivity))
  have hε_c₁ : ε * μM ≤ c₁ := (le_div_iff₀ hμM).mp (min_le_left _ _)
  have hε_Bv : ε * Bv ≤ d₁ / 2 := by
    calc ε * Bv ≤ d₁ / (2 * Bv) * Bv := mul_le_mul_of_nonneg_right (min_le_right _ _) hBv.le
      _ = d₁ / 2 := by field_simp [hBv.ne']
  let q₁ : ℝ := c₁ / 2
  let q₂ : ℝ := c₂ + c₁ / 2
  have hq₁ : 0 < q₁ := half_pos hc₁
  have hq₁₂ : q₁ ≤ q₂ := by dsimp [q₁, q₂]; linarith [hc₁.trans_le hc₁₂]
  have hq₂ : 0 < q₂ := hq₁.trans_le hq₁₂
  let γ : ℝ := min (ε * k₁ / 2) (d₁ / 2)
  have hγ : 0 < γ := lt_min (by positivity) (half_pos hd₁)
  let α : ℝ := γ / q₂
  have hα : 0 < α := div_pos hγ hq₂
  have hW_bounds : ∀ xRef x dx : EuclideanSpace ℝ (Fin d),
      q₁ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) ≤ admittanceLyapunov C ε xRef x dx ∧
        admittanceLyapunov C ε xRef x dx ≤ q₂ * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) := by
    intro xRef x dx
    obtain ⟨hE_lo, hE_hi⟩ := hE_bounds xRef x dx
    have hcs : |⟪x - xRef, TM dx⟫_ℝ| ≤ ‖x - xRef‖ * (μM * ‖dx‖) := by
      calc |⟪x - xRef, TM dx⟫_ℝ| ≤ ‖x - xRef‖ * ‖TM dx‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - xRef‖ * (‖TM‖ * ‖dx‖) :=
            mul_le_mul_of_nonneg_left (TM.le_opNorm dx) (norm_nonneg _)
        _ ≤ ‖x - xRef‖ * (μM * ‖dx‖) := by
            dsimp [μM]; nlinarith [norm_nonneg (x - xRef), norm_nonneg dx]
    have hyoung : 2 * (‖x - xRef‖ * ‖dx‖) ≤ ‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - xRef‖ - ‖dx‖)]
    have hcross_abs :
        ε * |⟪x - xRef, TM dx⟫_ℝ| ≤ (c₁ / 2) * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) := by
      have h1 : ε * |⟪x - xRef, TM dx⟫_ℝ| ≤ (ε * μM) * (‖x - xRef‖ * ‖dx‖) := by
        nlinarith [hε.le, hcs]
      have h2 := mul_le_mul_of_nonneg_right hε_c₁ (by positivity : 0 ≤ ‖x - xRef‖ * ‖dx‖)
      have h3 := mul_le_mul_of_nonneg_left hyoung (half_pos hc₁).le
      linarith
    have hcross_lo : -(c₁ / 2) * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) ≤ ε * ⟪x - xRef, TM dx⟫_ℝ := by
      nlinarith [hε.le, neg_abs_le ⟪x - xRef, TM dx⟫_ℝ]
    have hcross_hi : ε * ⟪x - xRef, TM dx⟫_ℝ ≤ (c₁ / 2) * (‖x - xRef‖ ^ 2 + ‖dx‖ ^ 2) := by
      nlinarith [hε.le, le_abs_self ⟪x - xRef, TM dx⟫_ℝ]
    rw [admittanceLyapunov_def]
    constructor <;> dsimp [q₁, q₂, TM] at * <;> linarith
  refine ⟨ε, α, q₁, q₂, hε, hα, hq₁, hq₁₂, hW_bounds, fun fConst x hx ↦ ?_⟩
  let xEq := admittanceEquilibrium C fConst
  let W : ℝ → ℝ := fun s ↦ admittanceLyapunov C ε xEq (x s) (deriv x s)
  have hstep : ∀ t : ℝ, ∃ w' ≤ 0, HasDerivAt (fun s ↦ Real.exp (α * s) * W s) w' t := by
    intro t
    have hW_deriv := hasDerivAt_admittanceLyapunov_equilibrium hMd hKd ε hx t
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * t) * α) t :=
      (((hasDerivAt_id' t).const_mul α).exp).congr_deriv (by ring)
    refine ⟨_, ?_, hexp_deriv.mul hW_deriv⟩
    let e := x t - xEq
    let v := deriv x t
    have hD_lo : d₁ * ‖v‖ ^ 2 ≤ ⟪v, TD v⟫_ℝ := (hD_ray v).1
    have hM_hi : ⟪v, TM v⟫_ℝ ≤ m₂ * ‖v‖ ^ 2 := (hM_ray v).2
    have hK_lo : k₁ * ‖e‖ ^ 2 ≤ ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ := (hK_ray e).1
    have hTD_cs : -⟪e, TD v⟫_ℝ ≤ μD * ‖e‖ * ‖v‖ := by
      have h1 : -⟪e, TD v⟫_ℝ ≤ |⟪e, TD v⟫_ℝ| := neg_le_abs _
      have h2 : |⟪e, TD v⟫_ℝ| ≤ ‖e‖ * ‖TD v‖ := abs_real_inner_le_norm _ _
      have h3 : ‖TD v‖ ≤ ‖TD‖ * ‖v‖ := TD.le_opNorm v
      have h4 : ‖TD‖ * ‖v‖ ≤ μD * ‖v‖ := by dsimp [μD]; linarith [norm_nonneg v]
      nlinarith [norm_nonneg e]
    have hTD_young : μD * ‖e‖ * ‖v‖ ≤ (k₁ / 2) * ‖e‖ ^ 2 + (μD ^ 2 / (2 * k₁)) * ‖v‖ ^ 2 := by
      rw [← sub_nonneg]
      have hid : (k₁ / 2) * ‖e‖ ^ 2 + (μD ^ 2 / (2 * k₁)) * ‖v‖ ^ 2 - μD * ‖e‖ * ‖v‖ =
          (k₁ * ‖e‖ - μD * ‖v‖) ^ 2 / (2 * k₁) := by field_simp [hk₁.ne']; ring
      rw [hid]; exact div_nonneg (sq_nonneg _) (by positivity)
    have hcross_bound :
        ⟪v, TM v⟫_ℝ - ⟪e, TD v⟫_ℝ - ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ ≤
          -(k₁ / 2) * ‖e‖ ^ 2 + Bv * ‖v‖ ^ 2 := by dsimp [Bv]; linarith
    have hdW_quad :
        -⟪v, TD v⟫_ℝ +
          ε * (⟪v, TM v⟫_ℝ - ⟪e, TD v⟫_ℝ - ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ) ≤
          -γ * (‖e‖ ^ 2 + ‖v‖ ^ 2) := by
      have hmul_ε := mul_le_mul_of_nonneg_left hcross_bound hε.le
      have hγ_e := mul_le_mul_of_nonneg_right (min_le_left (ε * k₁ / 2) (d₁ / 2)) (sq_nonneg ‖e‖)
      have hγ_v := mul_le_mul_of_nonneg_right (min_le_right (ε * k₁ / 2) (d₁ / 2)) (sq_nonneg ‖v‖)
      have hv_d : (d₁ / 2) * ‖v‖ ^ 2 ≤ (d₁ - ε * Bv) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      dsimp [γ] at *; linarith
    have hW_hi : W t ≤ q₂ * (‖e‖ ^ 2 + ‖v‖ ^ 2) := (hW_bounds xEq (x t) (deriv x t)).2
    have hαW : α * W t ≤ γ * (‖e‖ ^ 2 + ‖v‖ ^ 2) := by
      dsimp [α]; rw [div_mul_eq_mul_div, div_le_iff₀ hq₂]
      linarith [mul_le_mul_of_nonneg_left hW_hi hγ.le]
    have hsum_nonpos :
        α * W t +
          (-⟪v, TD v⟫_ℝ +
            ε * (⟪v, TM v⟫_ℝ - ⟪e, TD v⟫_ℝ - ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ)) ≤
          0 := by linarith
    have hfactor :
        Real.exp (α * t) * α * W t +
          Real.exp (α * t) *
            (-⟪v, TD v⟫_ℝ +
              ε * (⟪v, TM v⟫_ℝ - ⟪e, TD v⟫_ℝ -
                ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ)) =
          Real.exp (α * t) *
            (α * W t +
              (-⟪v, TD v⟫_ℝ +
                ε * (⟪v, TM v⟫_ℝ - ⟪e, TD v⟫_ℝ -
                  ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) C.Kd e⟫_ℝ))) := by ring
    dsimp [W, e, v, TM, TD] at hfactor hsum_nonpos ⊢
    rw [hfactor]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum_nonpos
  refine ⟨hstep, ?_⟩
  classical
  exact antitone_of_hasDerivAt_nonpos (fun t ↦ (hstep t).choose_spec.2)
    (fun t ↦ by change _ ≤ (0 : ℝ); exact (hstep t).choose_spec.1)

/-- **Global exponential decay of multi-axis admittance control**: for every dimension `d : ℕ`
and every `C : AdmittanceGains d` with `C.Md.PosDef`, `C.Dd.PosDef`, and `C.Kd.PosDef`, there exist
constants `M > 0` and `α > 0` such that along any trajectory `x` under constant external wrench
`fConst`, for all `t₀ ≤ t`:
$\|\mathbf{x}(t) - \mathbf{x}^*\|^2 + \|\dot{\mathbf{x}}(t)\|^2 \le
M e^{-\alpha(t - t_0)} (\|\mathbf{x}(t_0) - \mathbf{x}^*\|^2 + \|\dot{\mathbf{x}}(t_0)\|^2)$. -/
theorem exists_admittance_exp_decay {d : ℕ} {C : AdmittanceGains d}
    (hMd : Matrix.PosDef C.Md) (hDd : Matrix.PosDef C.Dd) (hKd : Matrix.PosDef C.Kd) :
    ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ ∀ (fConst : EuclideanSpace ℝ (Fin d))
      (x : ℝ → EuclideanSpace ℝ (Fin d)),
      IsAdmittanceTrajectory C (fun _ ↦ fConst) x →
      ∀ {t₀ t : ℝ}, t₀ ≤ t →
        ‖x t - admittanceEquilibrium C fConst‖ ^ 2 + ‖deriv x t‖ ^ 2 ≤
          M * Real.exp (-α * (t - t₀)) *
            (‖x t₀ - admittanceEquilibrium C fConst‖ ^ 2 + ‖deriv x t₀‖ ^ 2) := by
  obtain ⟨ε, α, q₁, q₂, _, hα, hq₁, hq₁₂, hW_bounds, hanti_all⟩ :=
    exists_admittanceLyapunov_exp_antitone hMd hDd hKd
  refine ⟨q₂ / q₁, α, div_pos (hq₁.trans_le hq₁₂) hq₁, hα, fun fConst x hx {t₀ t} ht ↦ ?_⟩
  let xEq := admittanceEquilibrium C fConst
  have hanti := (hanti_all fConst x hx).2 ht
  have hW_decay :
      admittanceLyapunov C ε xEq (x t) (deriv x t) ≤
        Real.exp (-α * (t - t₀)) * admittanceLyapunov C ε xEq (x t₀) (deriv x t₀) := by
    have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (-(α * t))).le
    have h1 : Real.exp (-(α * t)) * (Real.exp (α * t) *
        admittanceLyapunov C ε xEq (x t) (deriv x t)) =
        admittanceLyapunov C ε xEq (x t) (deriv x t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h2 : Real.exp (-(α * t)) * (Real.exp (α * t₀) *
        admittanceLyapunov C ε xEq (x t₀) (deriv x t₀)) =
        Real.exp (-α * (t - t₀)) * admittanceLyapunov C ε xEq (x t₀) (deriv x t₀) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [h1, h2] at hmul
  have hrhs := mul_le_mul_of_nonneg_left (hW_bounds xEq (x t₀) (deriv x t₀)).2
    (Real.exp_pos (-α * (t - t₀))).le
  have hchain : q₁ * (‖x t - xEq‖ ^ 2 + ‖deriv x t‖ ^ 2) ≤
      q₂ * Real.exp (-α * (t - t₀)) * (‖x t₀ - xEq‖ ^ 2 + ‖deriv x t₀‖ ^ 2) := by
    calc q₁ * (‖x t - xEq‖ ^ 2 + ‖deriv x t‖ ^ 2) ≤ _ := (hW_bounds xEq (x t) (deriv x t)).1
      _ ≤ _ := hW_decay.trans hrhs
      _ = q₂ * Real.exp (-α * (t - t₀)) * (‖x t₀ - xEq‖ ^ 2 + ‖deriv x t₀‖ ^ 2) := by ring
  calc ‖x t - xEq‖ ^ 2 + ‖deriv x t‖ ^ 2 ≤
        (q₂ * Real.exp (-α * (t - t₀)) * (‖x t₀ - xEq‖ ^ 2 + ‖deriv x t₀‖ ^ 2)) / q₁ :=
        (le_div_iff₀ hq₁).mpr (by linarith)
    _ = (q₂ / q₁) * Real.exp (-α * (t - t₀)) * (‖x t₀ - xEq‖ ^ 2 + ‖deriv x t₀‖ ^ 2) := by ring

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))

/-- **Global asymptotic pose convergence**: for positive definite `(C.Md, C.Dd, C.Kd)`, every
admittance trajectory under constant wrench `fConst` converges to `admittanceEquilibrium C fConst`
as `t → +∞`. -/
theorem IsAdmittanceTrajectory.tendsto_equilibrium {d : ℕ} {C : AdmittanceGains d}
    (hMd : Matrix.PosDef C.Md) (hDd : Matrix.PosDef C.Dd) (hKd : Matrix.PosDef C.Kd)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) :
    Tendsto x atTop (𝓝 (admittanceEquilibrium C fConst)) := by
  obtain ⟨M, α, _, hα, hdecay⟩ := exists_admittance_exp_decay hMd hDd hKd
  let xEq := admittanceEquilibrium C fConst
  let K₀ : ℝ := M * (‖x 0 - xEq‖ ^ 2 + ‖deriv x 0‖ ^ 2)
  have hsq : Tendsto (fun t ↦ ‖x t - xEq‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop hα).const_mul K₀)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hd := hdecay fConst x hx ht
    have hexp : M * Real.exp (-α * (t - 0)) * (‖x 0 - xEq‖ ^ 2 + ‖deriv x 0‖ ^ 2) =
        K₀ * Real.exp (-α * t) := by dsimp [K₀]; rw [sub_zero]; ring
    linarith [sq_nonneg ‖deriv x t‖]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))

/-- **Global asymptotic velocity convergence**: for positive definite `(C.Md, C.Dd, C.Kd)`, the
velocity `deriv x` of every admittance trajectory under constant wrench `fConst` converges to `0`
as `t → +∞`. -/
theorem IsAdmittanceTrajectory.tendsto_deriv_zero {d : ℕ} {C : AdmittanceGains d}
    (hMd : Matrix.PosDef C.Md) (hDd : Matrix.PosDef C.Dd) (hKd : Matrix.PosDef C.Kd)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) :
    Tendsto (deriv x) atTop (𝓝 0) := by
  obtain ⟨M, α, _, hα, hdecay⟩ := exists_admittance_exp_decay hMd hDd hKd
  let xEq := admittanceEquilibrium C fConst
  let K₀ : ℝ := M * (‖x 0 - xEq‖ ^ 2 + ‖deriv x 0‖ ^ 2)
  have hsq : Tendsto (fun t ↦ ‖deriv x t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_exp_neg_mul_atTop hα).const_mul K₀)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hd := hdecay fConst x hx ht
    have hexp : M * Real.exp (-α * (t - 0)) * (‖x 0 - xEq‖ ^ 2 + ‖deriv x 0‖ ^ 2) =
        K₀ * Real.exp (-α * t) := by dsimp [K₀]; rw [sub_zero]; ring
    linarith [sq_nonneg ‖x t - xEq‖]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))

/-- **Damping sharpness (exact energy conservation)**: when `C.Dd = 0`, `C.Md.PosDef`,
`C.Kd.IsSymm`, and `IsUnit C.Kd`, the mechanical energy around `admittanceEquilibrium C fConst` is
strictly constant for all `t₁ t₂ : ℝ` along every constant-wrench admittance trajectory. -/
theorem admittanceEnergy_const_of_dd_eq_zero {d : ℕ} {C : AdmittanceGains d}
    (hMd : C.Md.PosDef) (hKd_symm : C.Kd.IsSymm) (hKd_unit : IsUnit C.Kd) (hDd : C.Dd = 0)
    {fConst : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAdmittanceTrajectory C (fun _ ↦ fConst) x) (t₁ t₂ : ℝ) :
    admittanceEnergy C (admittanceEquilibrium C fConst) (x t₁) (deriv x t₁) =
      admittanceEnergy C (admittanceEquilibrium C fConst) (x t₂) (deriv x t₂) := by
  let E : ℝ → ℝ := fun s ↦ admittanceEnergy C (admittanceEquilibrium C fConst) (x s) (deriv x s)
  have hderiv : ∀ s, HasDerivAt E 0 s := fun s ↦ by
    simpa [E, hDd] using hasDerivAt_admittanceEnergy_equilibrium hMd hKd_symm hKd_unit hx s
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t₁ t₂

/-- One-axis undamped admittance gains (`Md = 1`, `Dd = 0`, `Kd = 1`, `Kf = 1`, `Fref = 0`) around
a reference pose `x₀`, demonstrating sharpness of positive definite damping. -/
def undampedOneDofGains (x₀ : EuclideanSpace ℝ (Fin 1)) : AdmittanceGains 1 where
  Md := 1
  Dd := 0
  Kd := 1
  Kf := 1
  x₀ := x₀
  Fref := 0

/-- Definitional unfolding of `undampedOneDofGains`. -/
lemma undampedOneDofGains_def (x₀ : EuclideanSpace ℝ (Fin 1)) :
    undampedOneDofGains x₀ =
      { Md := 1, Dd := 0, Kd := 1, Kf := 1, x₀ := x₀, Fref := 0 } := rfl

@[simp, grind =]
theorem undampedOneDofGains_Dd (x₀ : EuclideanSpace ℝ (Fin 1)) :
    (undampedOneDofGains x₀).Dd = 0 := rfl

/-- Explicit undamped 1-DoF harmonic admittance trajectory
$t \mapsto \mathbf{x}_0 + \cos(t)\,\mathbf{e}_0$. -/
noncomputable def undampedHarmonicTrajectory (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  x₀ + Real.cos t • EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `undampedHarmonicTrajectory`. -/
lemma undampedHarmonicTrajectory_def (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    undampedHarmonicTrajectory x₀ t =
      x₀ + Real.cos t • EuclideanSpace.single 0 (1 : ℝ) := rfl

@[simp, grind =]
theorem undampedHarmonicTrajectory_zero (x₀ : EuclideanSpace ℝ (Fin 1)) :
    undampedHarmonicTrajectory x₀ 0 = x₀ + EuclideanSpace.single 0 (1 : ℝ) := by
  simp [undampedHarmonicTrajectory]

/-- `undampedHarmonicTrajectory x₀` is a genuine admittance trajectory of `undampedOneDofGains x₀`
with positive definite `Md` and `Kd` and positive semidefinite `Dd = 0`. -/
theorem isAdmittanceTrajectory_undampedHarmonicTrajectory (x₀ : EuclideanSpace ℝ (Fin 1)) :
    (undampedOneDofGains x₀).Md.PosDef ∧
      (undampedOneDofGains x₀).Dd.PosSemidef ∧
      (undampedOneDofGains x₀).Kd.PosDef ∧
      IsAdmittanceTrajectory (undampedOneDofGains x₀) (fun _ ↦ 0)
        (undampedHarmonicTrajectory x₀) := by
  refine ⟨Matrix.PosDef.one, Matrix.PosSemidef.zero, Matrix.PosDef.one, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨fun t ↦ (-Real.sin t) • e₀, fun t ↦ (-Real.cos t) • e₀, ?_, ?_, ?_⟩
  · intro t
    exact (((Real.hasDerivAt_cos t).smul_const e₀).const_add x₀).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ rfl)
  · intro t
    exact (Real.hasDerivAt_sin t).neg.smul_const e₀
  · intro t
    simp [admittanceAccel, undampedOneDofGains, undampedHarmonicTrajectory, e₀, neg_smul]

/-- **Damping sharpness (non-convergence without positive definite damping)**: the undamped
harmonic admittance trajectory `undampedHarmonicTrajectory x₀` has no limit as `t → +∞`. -/
theorem not_exists_tendsto_undampedHarmonicTrajectory (x₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ ∃ L : EuclideanSpace ℝ (Fin 1),
      Tendsto (undampedHarmonicTrajectory x₀) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 1) (𝕜 := ℝ)).1 0
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * Real.pi)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * Real.pi) + Real.pi
  have ha_top : Tendsto a atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hb_top : Tendsto b atTop atTop := ha_top.atTop_add tendsto_const_nhds
  have ha_lim : Tendsto (fun n ↦ undampedHarmonicTrajectory x₀ (a n)) atTop (𝓝 L) :=
    hL.comp ha_top
  have hb_lim : Tendsto (fun n ↦ undampedHarmonicTrajectory x₀ (b n)) atTop (𝓝 L) :=
    hL.comp hb_top
  have ha_val : (fun n ↦ undampedHarmonicTrajectory x₀ (a n)) = fun _ ↦ x₀ + e₀ := by
    ext n; simp [undampedHarmonicTrajectory, a, e₀, Real.cos_nat_mul_two_pi]
  have hb_val : (fun n ↦ undampedHarmonicTrajectory x₀ (b n)) = fun _ ↦ x₀ - e₀ := by
    ext n; simp [undampedHarmonicTrajectory, b, e₀, sub_eq_add_neg]
  rw [ha_val] at ha_lim
  rw [hb_val] at hb_lim
  have hL1 : x₀ + e₀ = L := tendsto_nhds_unique tendsto_const_nhds ha_lim
  have hL2 : x₀ - e₀ = L := tendsto_nhds_unique tendsto_const_nhds hb_lim
  have h2e : (2 : ℝ) • e₀ = 0 := by
    calc (2 : ℝ) • e₀ = e₀ + e₀ := two_smul ℝ e₀
      _ = (x₀ + e₀) - (x₀ - e₀) := by abel
      _ = 0 := sub_eq_zero.mpr (hL1.trans hL2.symm)
  have hnorm := congr_arg norm h2e
  simp [norm_smul, he₀_norm] at hnorm

/-! ### 6. Concrete 6-DoF Manipulator Benchmark Witness -/

/-- Non-degenerate 6-DoF admittance controller gains (`Md = 1`, `Dd = 3 • 1`, `Kd = 2 • 1`,
`Kf = 1`) with nonzero reference pose and nonzero reference wrench. -/
noncomputable def sixDofAdmittance : AdmittanceGains 6 where
  Md := 1
  Dd := (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
  Kd := (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
  Kf := 1
  x₀ := EuclideanSpace.single 0 (1 : ℝ)
  Fref := EuclideanSpace.single 2 (1 : ℝ)

/-- Definitional unfolding of `sixDofAdmittance`. -/
lemma sixDofAdmittance_def :
    sixDofAdmittance =
      { Md := 1
        Dd := (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
        Kd := (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)
        Kf := 1
        x₀ := EuclideanSpace.single 0 (1 : ℝ)
        Fref := EuclideanSpace.single 2 (1 : ℝ) } := rfl

@[simp, grind =] theorem sixDofAdmittance_Md : sixDofAdmittance.Md = 1 := rfl

@[simp, grind =] theorem sixDofAdmittance_Dd :
    sixDofAdmittance.Dd = (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := rfl

@[simp, grind =] theorem sixDofAdmittance_Kd :
    sixDofAdmittance.Kd = (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := rfl

@[simp, grind =] theorem sixDofAdmittance_Kf : sixDofAdmittance.Kf = 1 := rfl

/-- Constant external 6-axis contact wrench distinct from `sixDofAdmittance.Fref`. -/
noncomputable def sixDofContactWrench : EuclideanSpace ℝ (Fin 6) :=
  EuclideanSpace.single 2 (3 : ℝ)

/-- Definitional unfolding of `sixDofContactWrench`. -/
lemma sixDofContactWrench_def :
    sixDofContactWrench = EuclideanSpace.single 2 (3 : ℝ) := rfl

/-- Nonzero initial 6-DoF pose offset $\boldsymbol{\delta}_0$ from compliant equilibrium. -/
noncomputable def sixDofInitialOffset : EuclideanSpace ℝ (Fin 6) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional unfolding of `sixDofInitialOffset`. -/
lemma sixDofInitialOffset_def :
    sixDofInitialOffset = EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- Explicit closed-form 6-DoF admittance trajectory
$\mathbf{x}(t) = \mathbf{x}^* + (2 e^{-t} - e^{-2t})\boldsymbol{\delta}_0$ starting at offset
$\boldsymbol{\delta}_0 \ne 0$ with zero initial velocity under `sixDofContactWrench`. -/
noncomputable def sixDofTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  admittanceEquilibrium sixDofAdmittance sixDofContactWrench +
    (2 * Real.exp (-t) - Real.exp (-(2 * t))) • sixDofInitialOffset

/-- Definitional unfolding of `sixDofTrajectory`. -/
lemma sixDofTrajectory_def (t : ℝ) :
    sixDofTrajectory t =
      admittanceEquilibrium sixDofAdmittance sixDofContactWrench +
        (2 * Real.exp (-t) - Real.exp (-(2 * t))) • sixDofInitialOffset := rfl

/-- Initial value of `sixDofTrajectory` at `t = 0`. -/
@[simp, grind =]
theorem sixDofTrajectory_zero :
    sixDofTrajectory 0 =
      admittanceEquilibrium sixDofAdmittance sixDofContactWrench + sixDofInitialOffset := by
  simp [sixDofTrajectory]; norm_num

/-- All three virtual impedance gain matrices `(Md, Dd, Kd)` of `sixDofAdmittance` are strictly
positive definite. -/
theorem posDef_sixDofAdmittance :
    sixDofAdmittance.Md.PosDef ∧ sixDofAdmittance.Dd.PosDef ∧ sixDofAdmittance.Kd.PosDef :=
  ⟨Matrix.PosDef.one,
    (Matrix.PosDef.one (n := Fin 6) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 3),
    (Matrix.PosDef.one (n := Fin 6) (R := ℝ)).smul (by norm_num : (0 : ℝ) < 2)⟩

/-- Nontrivial force-induced compliance shift: under `sixDofContactWrench`, the compliant
equilibrium of `sixDofAdmittance` is strictly shifted away from the reference pose `x₀`. -/
theorem admittanceEquilibrium_sixDofAdmittance_ne_x₀ :
    admittanceEquilibrium sixDofAdmittance sixDofContactWrench ≠ sixDofAdmittance.x₀ := by
  intro hEq
  have hKd : IsUnit sixDofAdmittance.Kd := posDef_sixDofAdmittance.2.2.isUnit
  have hbal := toEuclideanCLM_Kd_admittanceEquilibrium_sub hKd sixDofContactWrench
  rw [hEq, sub_self, map_zero, sixDofAdmittance_Kf, map_one, one_apply_eq_self] at hbal
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 2) hbal
  simp [sixDofContactWrench, sixDofAdmittance] at hcoord
  norm_num at hcoord

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_mul (-1 : ℝ)
  exact (h.exp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring_nf)).congr_deriv
    (by ring_nf)

private lemma hasDerivAt_exp_neg_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t := by
  have h : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) t := by
    simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  exact (h.exp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring_nf)).congr_deriv
    (by ring_nf)

/-- `sixDofTrajectory` is a genuine closed-form admittance trajectory of `sixDofAdmittance` under
constant contact wrench `sixDofContactWrench`. -/
theorem isAdmittanceTrajectory_sixDofTrajectory :
    IsAdmittanceTrajectory sixDofAdmittance (fun _ ↦ sixDofContactWrench) sixDofTrajectory := by
  have hKd : IsUnit sixDofAdmittance.Kd := posDef_sixDofAdmittance.2.2.isUnit
  rw [isAdmittanceTrajectory_const_wrench_iff_homogeneous hKd]
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t) - Real.exp (-(2 * t))
  let dφ : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t) + 2 * Real.exp (-(2 * t))
  let ddφ : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t) - 4 * Real.exp (-(2 * t))
  refine ⟨fun t ↦ dφ t • sixDofInitialOffset, fun t ↦ ddφ t • sixDofInitialOffset, ?_, ?_, ?_⟩
  · intro t
    have hφ : HasDerivAt φ (dφ t) t :=
      (((hasDerivAt_exp_neg t).const_mul 2).sub (hasDerivAt_exp_neg_two_mul t)).congr_deriv
        (by dsimp [dφ]; ring)
    exact (hφ.smul_const sixDofInitialOffset).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [sixDofTrajectory, φ])
  · intro t
    have hdφ : HasDerivAt dφ (ddφ t) t :=
      (((hasDerivAt_exp_neg t).const_mul (-2)).add
        ((hasDerivAt_exp_neg_two_mul t).const_mul 2)).congr_deriv (by dsimp [ddφ]; ring)
    exact hdφ.smul_const sixDofInitialOffset
  · intro t
    simp only [admittanceAccel_homogeneousAdmittanceGains, sixDofAdmittance_Md,
      sixDofAdmittance_Dd, sixDofAdmittance_Kd, inv_one, map_one, map_smul,
      one_apply_eq_self, smul_apply, sixDofTrajectory_def, add_sub_cancel_left]
    rw [smul_smul, smul_smul, ← neg_smul, ← sub_smul]
    congr 1
    dsimp [dφ, ddφ]
    ring

/-- `sixDofTrajectory` has zero initial velocity at `t = 0` and nonzero initial offset
`sixDofInitialOffset ≠ 0`. -/
theorem sixDofTrajectory_initial_conditions :
    sixDofInitialOffset ≠ 0 ∧ deriv sixDofTrajectory 0 = 0 := by
  constructor
  · intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) h0
    simp [sixDofInitialOffset] at hc
  · have hφ : HasDerivAt (fun s ↦ 2 * Real.exp (-s) - Real.exp (-(2 * s))) 0 0 :=
      (((hasDerivAt_exp_neg 0).const_mul 2).sub (hasDerivAt_exp_neg_two_mul 0)).congr_deriv
        (by norm_num)
    have htraj : HasDerivAt sixDofTrajectory 0 0 :=
      (((hφ.smul_const sixDofInitialOffset).const_add
        (admittanceEquilibrium sixDofAdmittance sixDofContactWrench)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_smul ℝ _)
    exact htraj.deriv

/-- Global asymptotic convergence of `sixDofTrajectory` to the compliant 6-DoF equilibrium pose
`admittanceEquilibrium sixDofAdmittance sixDofContactWrench` as `t → +∞`, instantiated directly
from the general positive definite exponential stability theorem. -/
theorem tendsto_sixDofTrajectory :
    Tendsto sixDofTrajectory atTop
      (𝓝 (admittanceEquilibrium sixDofAdmittance sixDofContactWrench)) :=
  IsAdmittanceTrajectory.tendsto_equilibrium
    posDef_sixDofAdmittance.1 posDef_sixDofAdmittance.2.1 posDef_sixDofAdmittance.2.2
    isAdmittanceTrajectory_sixDofTrajectory

end Papers.arxiv_2312_13472
