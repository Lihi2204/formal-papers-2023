module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Order.Floor.Ring

/-!
# CBFV/FLR Particle-Orbit Integrator, Adaptive Stepping, and Discrete Grid Operators

Core state spaces, CBFV and CBFV+FLR particle-advance definitions, explicit $n_g$-point
gyro-averaging operators, adaptive gyrosample and alternating time-stepping formulas,
Crank–Nicolson gyration rotation identities, and discrete grid differential operators with
summation by parts from Ricketson and Chacón (`arXiv:2312.00730v1`).

## Main declarations

- `Papers.arxiv_2312_00730.ParticleState`, `Papers.arxiv_2312_00730.exbDrift`,
  `Papers.arxiv_2312_00730.effectiveMu`, `Papers.arxiv_2312_00730.magneticMu`,
  `Papers.arxiv_2312_00730.cbfvForceFB`, `Papers.arxiv_2312_00730.cbfvGSource`,
  `Papers.arxiv_2312_00730.cbfvGSourceRepaired`,
  `Papers.arxiv_2312_00730.cbfvEffectiveForce`, `Papers.arxiv_2312_00730.IsCbfvStep`,
  `Papers.arxiv_2312_00730.cbfvStep_kinetic_energy_change`: CBFV definitions,
  work-neutrality, and single-particle kinetic energy law.
- `Papers.arxiv_2312_00730.gyrocenter`, `Papers.arxiv_2312_00730.gyroradius`,
  `Papers.arxiv_2312_00730.halfGyrocenter`, `Papers.arxiv_2312_00730.halfGyrocenterGeneral`,
  `Papers.arxiv_2312_00730.halfGyroradius`, `Papers.arxiv_2312_00730.halfGyroradiusGeneral`,
  `Papers.arxiv_2312_00730.gyroSampleDir`, `Papers.arxiv_2312_00730.gyroAvgE`,
  `Papers.arxiv_2312_00730.initialGyroDir`,
  `Papers.arxiv_2312_00730.adaptiveGyroSamples`,
  `Papers.arxiv_2312_00730.adaptiveGyroSamplesClamped`: explicit gyro-averaging definitions.
- `Papers.arxiv_2312_00730.IsPureGyrationStep`, `Papers.arxiv_2312_00730.cnRotAngle`,
  `Papers.arxiv_2312_00730.halfStepVec_cn_eq`, `Papers.arxiv_2312_00730.norm_halfStepVec_cn_eq`,
  `Papers.arxiv_2312_00730.altSmallStepAngle`, `Papers.arxiv_2312_00730.altSmallDtParam`,
  `Papers.arxiv_2312_00730.adaptiveKPerp`, `Papers.arxiv_2312_00730.adaptiveLResPar`,
  `Papers.arxiv_2312_00730.adaptiveLResPerp`, `Papers.arxiv_2312_00730.adaptiveTauRes`,
  `Papers.arxiv_2312_00730.adaptiveLargeDt`: pure gyration, alternating step, and adaptive
  time-step definitions.
- `Papers.arxiv_2312_00730.DiscreteDiffOps`,
  `Papers.arxiv_2312_00730.periodicFinDiffOps`: discrete grid differential operators and
  concrete periodic staggered-grid instantiation on `Fin N`.

## Source correspondence

- `paperdraftFLR.tex` (`arXiv:2312.00730v1`):
  - Section 2.1: Eq. (3).
  - Section 2.2: Eq. (8), Eq. (10).
  - Section 3.1: Eq. (19)–(20), Eq. (26).
  - Section 3.3 & Appendix A: Eq. (33), Eq. (62).
  - Section 3.5: adaptive $k_\perp$, $L_{\mathrm{res},\parallel}$, $L_{\mathrm{res},\perp}$,
    $\tau_{\mathrm{res}}$, and $\Delta t$ selection formulas.

## Formalization Notes

1. Printed Eq. (3) uses $v_\parallel / v_\perp$ in the indicator term of
   $\mathbf{G}^{n+1/2}$, whereas gyro-average invariance in Eq. (6) requires $v_\parallel / v_E$
   (`cbfvGSourceRepaired`).
2. Printed Eq. (19)–(20) allows time-varying $\mathbf{b}^n, \Omega_c^n$; `halfGyrocenterGeneral`
   and `halfGyroradiusGeneral` capture this general form, while `halfGyrocenter` and
   `halfGyroradius` specialize to shared step-constant $\mathbf{b}, \Omega_c$ for Eq. (25).
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Particle Phase-Space State and CBFV Effective Force -/

/-- Phase-space state `(x, v)` of a charged particle in `E3`. -/
@[ext]
structure ParticleState where
  /-- Particle position $\mathbf{x} \in \mathbb{R}^3$. -/
  x : E3
  /-- Particle velocity $\mathbf{v} \in \mathbb{R}^3$. -/
  v : E3

/-- The $\mathbf{E} \times \mathbf{B}$ drift velocity
$\mathbf{v}_E = (\mathbf{E} \times \mathbf{B}) / \|\mathbf{B}\|^2$. -/
noncomputable def exbDrift (E B : E3) : E3 :=
  (1 / ‖B‖ ^ 2) • cross3 E B

/-- Definitional unfolding of `exbDrift`. -/
lemma exbDrift_def (E B : E3) : exbDrift E B = (1 / ‖B‖ ^ 2) • cross3 E B := by
  rfl

/-- The $\mathbf{E} \times \mathbf{B}$ drift velocity is orthogonal to $\mathbf{B}$. -/
@[simp, grind =]
lemma inner_exbDrift_B (E B : E3) : ⟪exbDrift E B, B⟫ = 0 := by
  rw [exbDrift_def, real_inner_smul_left, inner_cross3_right_self, mul_zero]

/-- Numerical effective magnetic moment
$\tilde{\mu} = m \|\mathbf{v}_\perp^{n+1} - \mathbf{v}_\perp^n\|^2 / (8 B^{n+1/2})$ from Eq. (3)
of `arXiv:2312.00730v1`. -/
noncomputable def effectiveMu (m : ℝ) (b v₀ v₁ : E3) (Bmag : ℝ) : ℝ :=
  m * ‖perpPart b v₁ - perpPart b v₀‖ ^ 2 / (8 * Bmag)

/-- Definitional unfolding of `effectiveMu`. -/
lemma effectiveMu_def (m : ℝ) (b v₀ v₁ : E3) (Bmag : ℝ) :
    effectiveMu m b v₀ v₁ Bmag = m * ‖perpPart b v₁ - perpPart b v₀‖ ^ 2 / (8 * Bmag) := by
  rfl

/-- Physical magnetic moment $\mu = m u^2 / (2 B)$. -/
noncomputable def magneticMu (m u Bmag : ℝ) : ℝ :=
  m * u ^ 2 / (2 * Bmag)

/-- Definitional unfolding of `magneticMu`. -/
lemma magneticMu_def (m u Bmag : ℝ) : magneticMu m u Bmag = m * u ^ 2 / (2 * Bmag) := by
  rfl

/-- Magnetic-gradient force $\mathbf{F}_B = -\tilde{\mu} \nabla B^{n+1/2}$ from Eq. (3) of
`arXiv:2312.00730v1`. -/
noncomputable def cbfvForceFB (tildeMu : ℝ) (gradB : E3) : E3 :=
  -tildeMu • gradB

/-- Definitional unfolding of `cbfvForceFB`. -/
lemma cbfvForceFB_def (tildeMu : ℝ) (gradB : E3) :
    cbfvForceFB tildeMu gradB = -tildeMu • gradB := by
  rfl

/-- Source vector $\mathbf{G}^{n+1/2}$ as printed in Eq. (3) of `arXiv:2312.00730v1` (with
$v_\parallel / v_\perp$ in the final indicator term). -/
noncomputable def cbfvGSource (FB b vE : E3) (vPar vPerp u vEMag : ℝ) : E3 :=
  let η := min 1 (u / vEMag)
  let vEHat := unitDir vE
  let FBPar := parallelPart b FB
  let FBPerp := perpPart b FB
  let projPerp := FBPerp - ⟪FBPerp, vEHat⟫ • vEHat
  let ind : ℝ := if vEMag > u then 1 else 0
  FBPar • b + (1 / (1 - η ^ 2 / 2)) • projPerp +
    (2 / η ^ 2 * (⟪vEHat, FBPerp⟫ + ind * FBPar * (vPar / vPerp))) • vEHat

/-- Definitional unfolding of `cbfvGSource`. -/
lemma cbfvGSource_def (FB b vE : E3) (vPar vPerp u vEMag : ℝ) :
    cbfvGSource FB b vE vPar vPerp u vEMag =
      let η := min 1 (u / vEMag)
      let vEHat := unitDir vE
      let FBPar := parallelPart b FB
      let FBPerp := perpPart b FB
      let projPerp := FBPerp - ⟪FBPerp, vEHat⟫ • vEHat
      let ind : ℝ := if vEMag > u then 1 else 0
      FBPar • b + (1 / (1 - η ^ 2 / 2)) • projPerp +
        (2 / η ^ 2 * (⟪vEHat, FBPerp⟫ + ind * FBPar * (vPar / vPerp))) • vEHat := by
  rfl

/-- Repaired source vector $\mathbf{G}^{n+1/2}$ replacing $v_\parallel / v_\perp$ with
$v_\parallel / v_E$ so that $\langle \mathbf{G} \rangle = \mathbf{G}$ and
$\langle \mathbf{F}_{\mathrm{eff}} \rangle = \mathbf{F}_B$ in Eq. (6). -/
noncomputable def cbfvGSourceRepaired (FB b vE : E3) (vPar u vEMag : ℝ) : E3 :=
  cbfvGSource FB b vE vPar vEMag u vEMag

/-- Definitional unfolding of `cbfvGSourceRepaired`. -/
lemma cbfvGSourceRepaired_def (FB b vE : E3) (vPar u vEMag : ℝ) :
    cbfvGSourceRepaired FB b vE vPar u vEMag = cbfvGSource FB b vE vPar vEMag u vEMag := by
  rfl

/-- Energy-conserving effective magnetic-gradient force
$\mathbf{F}_{\mathrm{eff}} = \mathbf{v}^{n+1/2} \times
\left(\frac{\mathbf{G}^{n+1/2} \times \mathbf{v}_\perp}{v_\perp^2}\right)$ from Eq. (3) of
`arXiv:2312.00730v1`. -/
noncomputable def cbfvEffectiveForce (vMid G b : E3) : E3 :=
  let vPerp := perpPart b vMid
  (1 / ‖vPerp‖ ^ 2) • cross3 vMid (cross3 G vPerp)

/-- Definitional unfolding of `cbfvEffectiveForce`. -/
lemma cbfvEffectiveForce_def (vMid G b : E3) :
    cbfvEffectiveForce vMid G b =
      (1 / ‖perpPart b vMid‖ ^ 2) • cross3 vMid (cross3 G (perpPart b vMid)) := by
  rfl

/-- Exact work-neutrality of the CBFV effective force for arbitrary $\mathbf{G}$:
$\langle \mathbf{v}^{n+1/2}, \mathbf{F}_{\mathrm{eff}} \rangle = 0$. -/
@[simp, grind =]
theorem inner_cbfvEffectiveForce_eq_zero (vMid G b : E3) :
    ⟪vMid, cbfvEffectiveForce vMid G b⟫ = 0 := by
  rw [cbfvEffectiveForce_def, real_inner_smul_right, inner_self_cross3, mul_zero]

/-- Single step of the CBFV / CBFV+FLR time-integration scheme in Eq. (3) and Eq. (51) of
`arXiv:2312.00730v1`, advancing `s₀` to `s₁` over step size `dt` with half-step electric field
`EHalf`, magnetic field `BHalf`, and effective-force source `G`. -/
def IsCbfvStep (q m dt : ℝ) (EHalf BHalf G : E3) (s₀ s₁ : ParticleState) : Prop :=
  let vHalf := halfStepVec s₀.v s₁.v
  let b := unitDir BHalf
  s₁.x = s₀.x + dt • vHalf ∧
    s₁.v = s₀.v + (dt * (q / m)) • (EHalf + cross3 vHalf BHalf + cbfvEffectiveForce vHalf G b)

/-- Definitional unfolding of `IsCbfvStep`. -/
lemma isCbfvStep_def (q m dt : ℝ) (EHalf BHalf G : E3) (s₀ s₁ : ParticleState) :
    IsCbfvStep q m dt EHalf BHalf G s₀ s₁ ↔
      s₁.x = s₀.x + dt • halfStepVec s₀.v s₁.v ∧
        s₁.v = s₀.v + (dt * (q / m)) •
          (EHalf + cross3 (halfStepVec s₀.v s₁.v) BHalf +
            cbfvEffectiveForce (halfStepVec s₀.v s₁.v) G (unitDir BHalf)) := by
  rfl

/-- Exact single-particle kinetic energy change along a CBFV / CBFV+FLR step (Eq. (10) in
`arXiv:2312.00730v1`). -/
theorem cbfvStep_kinetic_energy_change {q m dt : ℝ} (hm : m ≠ 0) {EHalf BHalf G : E3}
    {s₀ s₁ : ParticleState} (hstep : IsCbfvStep q m dt EHalf BHalf G s₀ s₁) :
    (1 / 2 : ℝ) * m * (‖s₁.v‖ ^ 2 - ‖s₀.v‖ ^ 2) =
      dt * q * ⟪halfStepVec s₀.v s₁.v, EHalf⟫ := by
  rcases (isCbfvStep_def q m dt EHalf BHalf G s₀ s₁).mp hstep with ⟨_, hv⟩
  set vMid := halfStepVec s₀.v s₁.v
  have hmid : (1 / 2 : ℝ) * (‖s₁.v‖ ^ 2 - ‖s₀.v‖ ^ 2) = ⟪s₁.v - s₀.v, vMid⟫ := by
    rw [show vMid = thetaWeight 0 s₀.v s₁.v from halfStepVec_eq_thetaWeight s₀.v s₁.v]
    simpa using (inner_sub_thetaWeight (H := E3) 0 s₀.v s₁.v).symm
  have hdiff : s₁.v - s₀.v = (dt * (q / m)) •
      (EHalf + cross3 vMid BHalf + cbfvEffectiveForce vMid G (unitDir BHalf)) := by
    rw [hv, add_sub_cancel_left]
  have heff : ⟪cbfvEffectiveForce vMid G (unitDir BHalf), vMid⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_cbfvEffectiveForce_eq_zero vMid G (unitDir BHalf)
  calc
    (1 / 2 : ℝ) * m * (‖s₁.v‖ ^ 2 - ‖s₀.v‖ ^ 2)
        = m * ((1 / 2 : ℝ) * (‖s₁.v‖ ^ 2 - ‖s₀.v‖ ^ 2)) := by ring
    _ = m * ⟪s₁.v - s₀.v, vMid⟫ := by rw [hmid]
    _ = m * ((dt * (q / m)) * ⟪EHalf + cross3 vMid BHalf +
          cbfvEffectiveForce vMid G (unitDir BHalf), vMid⟫) := by
      rw [hdiff, real_inner_smul_left]
    _ = (m * (dt * (q / m))) * ⟪vMid, EHalf⟫ := by
      rw [inner_add_left, inner_add_left, inner_cross3_left_self, add_zero, heff, add_zero,
        real_inner_comm]
      ring
    _ = dt * q * ⟪vMid, EHalf⟫ := by
      have hmq : m * (dt * (q / m)) = dt * q := by field_simp [hm]
      rw [hmq]

/-! ### Gyrocenter Estimates, Explicit Gyro-Averaged Field, and Adaptive Sampling -/

/-- Instantaneous gyrocenter position $\mathbf{x}_c = \mathbf{x} + \Omega_c^{-1} (\mathbf{u}
\times \mathbf{b})$ from Eq. (18)–(19) of `arXiv:2312.00730v1`. -/
noncomputable def gyrocenter (x u b : E3) (Ωc : ℝ) : E3 :=
  x + Ωc⁻¹ • cross3 u b

/-- Definitional unfolding of `gyrocenter`. -/
lemma gyrocenter_def (x u b : E3) (Ωc : ℝ) : gyrocenter x u b Ωc = x + Ωc⁻¹ • cross3 u b := by
  rfl

/-- Instantaneous gyroradius $\rho = u / \Omega_c$ from Eq. (18)–(19) of
`arXiv:2312.00730v1`. -/
noncomputable def gyroradius (u Ωc : ℝ) : ℝ :=
  u / Ωc

/-- Definitional unfolding of `gyroradius`. -/
lemma gyroradius_def (u Ωc : ℝ) : gyroradius u Ωc = u / Ωc := by
  rfl

/-- General time-centered gyrocenter estimate $\mathbf{x}_c^{n+1/2} = \frac{1}{2}(\mathbf{x}_c^n
+ \mathbf{x}_c^{n+1})$ allowing step-varying magnetic axes and gyrofrequencies
$(\mathbf{b}^n, \Omega_c^n)$ and $(\mathbf{b}^{n+1}, \Omega_c^{n+1})$ from Eq. (19)–(20) of
`arXiv:2312.00730v1`. -/
noncomputable def halfGyrocenterGeneral (x₀ x₁ u₀ u₁ b₀ b₁ : E3) (Ωc₀ Ωc₁ : ℝ) : E3 :=
  halfStepVec (gyrocenter x₀ u₀ b₀ Ωc₀) (gyrocenter x₁ u₁ b₁ Ωc₁)

/-- Definitional unfolding of `halfGyrocenterGeneral`. -/
lemma halfGyrocenterGeneral_def (x₀ x₁ u₀ u₁ b₀ b₁ : E3) (Ωc₀ Ωc₁ : ℝ) :
    halfGyrocenterGeneral x₀ x₁ u₀ u₁ b₀ b₁ Ωc₀ Ωc₁ =
      halfStepVec (gyrocenter x₀ u₀ b₀ Ωc₀) (gyrocenter x₁ u₁ b₁ Ωc₁) := by
  rfl

/-- Time-centered gyrocenter estimate $\mathbf{x}_c^{n+1/2} = \frac{1}{2}(\mathbf{x}_c^n +
\mathbf{x}_c^{n+1})$ specialized to step-constant `b, Ωc` for Eq. (20) and Eq. (25) of
`arXiv:2312.00730v1`. -/
noncomputable def halfGyrocenter (x₀ x₁ u₀ u₁ b : E3) (Ωc : ℝ) : E3 :=
  halfStepVec (gyrocenter x₀ u₀ b Ωc) (gyrocenter x₁ u₁ b Ωc)

/-- Definitional unfolding of `halfGyrocenter`. -/
lemma halfGyrocenter_def (x₀ x₁ u₀ u₁ b : E3) (Ωc : ℝ) :
    halfGyrocenter x₀ x₁ u₀ u₁ b Ωc =
      halfStepVec (gyrocenter x₀ u₀ b Ωc) (gyrocenter x₁ u₁ b Ωc) := by
  rfl

/-- Step-constant specialization of `halfGyrocenterGeneral` recovers `halfGyrocenter`. -/
@[simp, grind =]
lemma halfGyrocenterGeneral_self (x₀ x₁ u₀ u₁ b : E3) (Ωc : ℝ) :
    halfGyrocenterGeneral x₀ x₁ u₀ u₁ b b Ωc Ωc = halfGyrocenter x₀ x₁ u₀ u₁ b Ωc := by
  rfl

/-- General time-centered gyroradius estimate $\rho^{n+1/2} = \frac{1}{2}(\rho^n +
\rho^{n+1})$ allowing step-varying gyrofrequencies $\Omega_c^n, \Omega_c^{n+1}$ from
Eq. (19)–(20) of `arXiv:2312.00730v1`. -/
noncomputable def halfGyroradiusGeneral (u₀ u₁ : E3) (Ωc₀ Ωc₁ : ℝ) : ℝ :=
  (gyroradius ‖u₀‖ Ωc₀ + gyroradius ‖u₁‖ Ωc₁) / 2

/-- Definitional unfolding of `halfGyroradiusGeneral`. -/
lemma halfGyroradiusGeneral_def (u₀ u₁ : E3) (Ωc₀ Ωc₁ : ℝ) :
    halfGyroradiusGeneral u₀ u₁ Ωc₀ Ωc₁ =
      (gyroradius ‖u₀‖ Ωc₀ + gyroradius ‖u₁‖ Ωc₁) / 2 := by
  rfl

/-- Time-centered gyroradius estimate $\rho^{n+1/2} = \frac{1}{2}(\rho^n + \rho^{n+1})$
specialized to step-constant `Ωc` for Eq. (20) and Eq. (25) of `arXiv:2312.00730v1`. -/
noncomputable def halfGyroradius (u₀ u₁ : E3) (Ωc : ℝ) : ℝ :=
  (gyroradius ‖u₀‖ Ωc + gyroradius ‖u₁‖ Ωc) / 2

/-- Definitional unfolding of `halfGyroradius`. -/
lemma halfGyroradius_def (u₀ u₁ : E3) (Ωc : ℝ) :
    halfGyroradius u₀ u₁ Ωc = (gyroradius ‖u₀‖ Ωc + gyroradius ‖u₁‖ Ωc) / 2 := by
  rfl

/-- Step-constant specialization of `halfGyroradiusGeneral` recovers `halfGyroradius`. -/
@[simp, grind =]
lemma halfGyroradiusGeneral_self (u₀ u₁ : E3) (Ωc : ℝ) :
    halfGyroradiusGeneral u₀ u₁ Ωc Ωc = halfGyroradius u₀ u₁ Ωc := by
  rfl

/-- Equispaced gyrophase unit normal direction $\mathbf{n}_{k+1} = \mathcal{R}_{2\pi k / n_g}
\mathbf{n}_1$ around unit axis `b` (indexed by `k : ℕ`, with `k = 0` giving `n₁`). -/
noncomputable def gyroSampleDir (b n₁ : E3) (ng k : ℕ) : E3 :=
  rodriguesRotate b (2 * Real.pi * (k : ℝ) / (ng : ℝ)) n₁

/-- Definitional unfolding of `gyroSampleDir`. -/
lemma gyroSampleDir_def (b n₁ : E3) (ng k : ℕ) :
    gyroSampleDir b n₁ ng k = rodriguesRotate b (2 * Real.pi * (k : ℝ) / (ng : ℝ)) n₁ := by
  rfl

/-- The zeroth gyrosample direction is `n₁`. -/
@[simp, grind =]
lemma gyroSampleDir_zero (b n₁ : E3) (ng : ℕ) :
    gyroSampleDir b n₁ ng 0 = n₁ := by
  rw [gyroSampleDir_def, Nat.cast_zero, mul_zero, zero_div, rodriguesRotate_zero]

/-- Consecutive gyrosample directions satisfy $\mathbf{n}_{k+1} = \mathcal{R}_{2\pi / n_g}
\mathbf{n}_k$ as in Eq. (21) of `arXiv:2312.00730v1`. -/
lemma gyroSampleDir_succ {b : E3} (hb : ‖b‖ = 1) (n₁ : E3) (ng k : ℕ) :
    gyroSampleDir b n₁ ng (k + 1) =
      rodriguesRotate b (2 * Real.pi / (ng : ℝ)) (gyroSampleDir b n₁ ng k) := by
  rw [gyroSampleDir_def, gyroSampleDir_def, rodriguesRotate_add hb]
  congr 1
  push_cast
  ring

/-- Every gyrosample direction `gyroSampleDir b n₁ ng k` has unit norm when `‖b‖ = 1` and
`‖n₁‖ = 1`. -/
@[simp, grind =]
lemma norm_gyroSampleDir {b n₁ : E3} (hb : ‖b‖ = 1) (hn : ‖n₁‖ = 1) (ng k : ℕ) :
    ‖gyroSampleDir b n₁ ng k‖ = 1 := by
  rw [gyroSampleDir_def, norm_rodriguesRotate hb, hn]

/-- Every gyrosample direction remains orthogonal to the unit axis `b`. -/
@[simp, grind =]
lemma inner_gyroSampleDir_axis {b n₁ : E3} (hb : ‖b‖ = 1) (hn : ⟪n₁, b⟫ = 0) (ng k : ℕ) :
    ⟪gyroSampleDir b n₁ ng k, b⟫ = 0 := by
  rw [gyroSampleDir_def, inner_rodriguesRotate_axis hb, hn]

/-- Explicit $n_g$-point gyro-averaged electric field
$\langle \mathbf{E} \rangle^{n+1/2} = \frac{1}{n_g} \sum_{k=0}^{n_g - 1}
\mathbf{E}(\mathbf{x}_c^{n+1/2} + \rho^{n+1/2} \mathbf{n}_{k+1})$ from Eq. (21) and Eq. (51) of
`arXiv:2312.00730v1`. -/
noncomputable def gyroAvgE (E : E3 → E3) (xcHalf : E3) (ρHalf : ℝ) (b n₁ : E3) (ng : ℕ) : E3 :=
  (1 / (ng : ℝ)) • ∑ k ∈ Finset.range ng, E (xcHalf + ρHalf • gyroSampleDir b n₁ ng k)

/-- Definitional unfolding of `gyroAvgE`. -/
lemma gyroAvgE_def (E : E3 → E3) (xcHalf : E3) (ρHalf : ℝ) (b n₁ : E3) (ng : ℕ) :
    gyroAvgE E xcHalf ρHalf b n₁ ng =
      (1 / (ng : ℝ)) • ∑ k ∈ Finset.range ng, E (xcHalf + ρHalf • gyroSampleDir b n₁ ng k) := by
  rfl

/-- Initial gyrophase unit vector
$\mathbf{n}_1 = -\frac{\mathbf{u}^{n+1/2} \times \mathbf{b}^{n+1/2}}{u^{n+1/2}}$ from Eq. (24)
of `arXiv:2312.00730v1`. -/
noncomputable def initialGyroDir (uHalf b : E3) : E3 :=
  -(1 / ‖uHalf‖) • cross3 uHalf b

/-- Definitional unfolding of `initialGyroDir`. -/
lemma initialGyroDir_def (uHalf b : E3) :
    initialGyroDir uHalf b = -(1 / ‖uHalf‖) • cross3 uHalf b := by
  rfl

/-- `initialGyroDir uHalf b` has unit norm whenever `‖b‖ = 1`, `⟪uHalf, b⟫ = 0`, and
`uHalf ≠ 0`. -/
@[simp, grind =]
lemma norm_initialGyroDir {uHalf b : E3} (hb : ‖b‖ = 1) (hu : ⟪uHalf, b⟫ = 0)
    (hne : uHalf ≠ 0) : ‖initialGyroDir uHalf b‖ = 1 := by
  rw [initialGyroDir_def, neg_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg uHalf)),
    norm_cross3_of_inner_eq_zero hu, hb, mul_one,
    one_div_mul_cancel (norm_ne_zero_iff.mpr hne)]

/-- `initialGyroDir uHalf b` is orthogonal to `b`. -/
@[simp, grind =]
lemma inner_initialGyroDir_axis (uHalf b : E3) : ⟪initialGyroDir uHalf b, b⟫ = 0 := by
  rw [initialGyroDir_def, neg_smul, inner_neg_left, real_inner_smul_left, inner_cross3_right_self,
    mul_zero, neg_zero]

/-- Adaptive gyrosample count formula $n_g = \lceil \min\{a (k_\perp \rho)^c, b \Omega_c \Delta t\}
\rceil$ from Eq. (22) of `arXiv:2312.00730v1`. -/
noncomputable def adaptiveGyroSamples (a b c kPerp ρ Ωc dt : ℝ) : ℤ :=
  ⌈min (a * (kPerp * ρ) ^ c) (b * (Ωc * dt))⌉

/-- Definitional unfolding of `adaptiveGyroSamples`. -/
lemma adaptiveGyroSamples_def (a b c kPerp ρ Ωc dt : ℝ) :
    adaptiveGyroSamples a b c kPerp ρ Ωc dt =
      ⌈min (a * (kPerp * ρ) ^ c) (b * (Ωc * dt))⌉ := by
  rfl

/-- Clamped adaptive gyrosample count `min 64 (max 1 ⌈...⌉)` enforcing the floor of `1` sample
and cap of `64` samples specified in Section 3.5 of `arXiv:2312.00730v1`. -/
noncomputable def adaptiveGyroSamplesClamped (a b c kPerp ρ Ωc dt : ℝ) : ℤ :=
  min 64 (max 1 (adaptiveGyroSamples a b c kPerp ρ Ωc dt))

/-- Definitional unfolding of `adaptiveGyroSamplesClamped`. -/
lemma adaptiveGyroSamplesClamped_def (a b c kPerp ρ Ωc dt : ℝ) :
    adaptiveGyroSamplesClamped a b c kPerp ρ Ωc dt =
      min 64 (max 1 (adaptiveGyroSamples a b c kPerp ρ Ωc dt)) := by
  rfl

/-! ### Pure Gyration, Alternating Time-Steps, and Adaptive Stepping -/

/-- Crank–Nicolson pure gyration step advancing `(x₀, u₀)` to
`(x₁, u₁)` with step size `dt`, charge-to-mass `q / m`, and constant magnetic field `B`:
$\mathbf{x}^{n+1} = \mathbf{x}^n + \Delta t_n \mathbf{u}^{n+1/2}$,
$\mathbf{u}^{n+1} = \mathbf{u}^n + \frac{q}{m} \Delta t_n \mathbf{u}^{n+1/2} \times \mathbf{B}$. -/
def IsPureGyrationStep (q m dt : ℝ) (B x₀ x₁ u₀ u₁ : E3) : Prop :=
  let uMid := halfStepVec u₀ u₁
  x₁ = x₀ + dt • uMid ∧ u₁ = u₀ + ((q / m) * dt) • cross3 uMid B

/-- Definitional unfolding of `IsPureGyrationStep`. -/
lemma isPureGyrationStep_def (q m dt : ℝ) (B x₀ x₁ u₀ u₁ : E3) :
    IsPureGyrationStep q m dt B x₀ x₁ u₀ u₁ ↔
      x₁ = x₀ + dt • halfStepVec u₀ u₁ ∧
        u₁ = u₀ + ((q / m) * dt) • cross3 (halfStepVec u₀ u₁) B := by
  rfl

/-- Crank–Nicolson gyration rotation angle $\theta(\alpha) = 2 \arctan(\alpha / 2)$ for
dimensionless step size $\alpha = \Omega_c \Delta t$, satisfying
$\cos \theta = \frac{1 - \alpha^2/4}{1 + \alpha^2/4}$ and
$\sin \theta = \frac{\alpha}{1 + \alpha^2/4}$. -/
noncomputable def cnRotAngle (α : ℝ) : ℝ :=
  2 * Real.arctan (α / 2)

/-- Definitional unfolding of `cnRotAngle`. -/
lemma cnRotAngle_def (α : ℝ) : cnRotAngle α = 2 * Real.arctan (α / 2) := by
  rfl

/-- Exact cosine of `cnRotAngle α`:
$\cos(\theta(\alpha)) = \frac{1 - \alpha^2 / 4}{1 + \alpha^2 / 4}$. -/
theorem cos_cnRotAngle (α : ℝ) :
    Real.cos (cnRotAngle α) = (1 - α ^ 2 / 4) / (1 + α ^ 2 / 4) := by
  rw [cnRotAngle_def, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]
  have hden : 1 + (α / 2) ^ 2 ≠ 0 := by positivity
  have hden4 : 1 + α ^ 2 / 4 ≠ 0 := by positivity
  field_simp [hden, hden4]
  ring

/-- Exact sine of `cnRotAngle α`:
$\sin(\theta(\alpha)) = \frac{\alpha}{1 + \alpha^2 / 4}$. -/
theorem sin_cnRotAngle (α : ℝ) :
    Real.sin (cnRotAngle α) = α / (1 + α ^ 2 / 4) := by
  rw [cnRotAngle_def, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + (α / 2) ^ 2) * Real.sqrt (1 + (α / 2) ^ 2) = 1 + α ^ 2 / 4 := by
    rw [Real.mul_self_sqrt (by positivity)]
    ring
  calc
    2 * ((α / 2) / Real.sqrt (1 + (α / 2) ^ 2)) * (1 / Real.sqrt (1 + (α / 2) ^ 2))
        = α / (Real.sqrt (1 + (α / 2) ^ 2) * Real.sqrt (1 + (α / 2) ^ 2)) := by ring
    _ = α / (1 + α ^ 2 / 4) := by rw [hsq]

/-- Closed-form Crank–Nicolson half-step gyration velocity
$\mathbf{u}^{n+1/2} = \frac{\mathbf{u}^n + \frac{1}{2}\Omega_c \Delta t \, \mathbf{u}^n \times
\mathbf{b}}{1 + \Omega_c^2 \Delta t^2 / 4}$ from Appendix A, Eq. (62) of
`arXiv:2312.00730v1`. -/
theorem halfStepVec_cn_eq {b u₀ u₁ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0) (α : ℝ)
    (hstep : u₁ - u₀ = α • cross3 (halfStepVec u₀ u₁) b) :
    halfStepVec u₀ u₁ =
      (1 / (1 + α ^ 2 / 4)) • (u₀ + (α / 2) • cross3 u₀ b) := by
  set uMid := halfStepVec u₀ u₁
  have hu₁ : u₁ = (2 : ℝ) • uMid - u₀ := by
    simp only [uMid, halfStepVec_def]
    module
  have hmid_eq : uMid - (α / 2) • cross3 uMid b = u₀ := by
    have h1 : u₁ - u₀ = (2 : ℝ) • (uMid - u₀) := by
      rw [hu₁]
      module
    rw [h1] at hstep
    have h2 : uMid - u₀ = (α / 2) • cross3 uMid b := by
      calc
        uMid - u₀ = (1 / 2 : ℝ) • ((2 : ℝ) • (uMid - u₀)) := by module
        _ = (1 / 2 : ℝ) • (α • cross3 uMid b) := by rw [hstep]
        _ = (α / 2) • cross3 uMid b := by module
    calc
      uMid - (α / 2) • cross3 uMid b = uMid - (uMid - u₀) := by rw [h2]
      _ = u₀ := sub_sub_cancel uMid u₀
  have huMid_orth : ⟪uMid, b⟫ = 0 := by
    have hpar : ⟪u₁ - u₀, b⟫ = 0 := by
      rw [hstep, real_inner_smul_left, inner_cross3_right_self, mul_zero]
    rw [inner_sub_left, hu₀, sub_zero] at hpar
    simp only [uMid, halfStepVec_def, real_inner_smul_left, inner_add_left, hpar, hu₀, add_zero,
      mul_zero]
  have hcross_eq : cross3 uMid b + (α / 2) • uMid = cross3 u₀ b := by
    have hcr := congrArg (fun v : E3 ↦ cross3 v b) hmid_eq
    rw [cross3_sub_left, cross3_smul_left, cross3_cross3_self_unit hb huMid_orth, smul_neg,
      sub_neg_eq_add] at hcr
    exact hcr
  have hcomb : (1 + α ^ 2 / 4) • uMid = u₀ + (α / 2) • cross3 u₀ b := by
    calc
      (1 + α ^ 2 / 4) • uMid
          = (uMid - (α / 2) • cross3 uMid b) + (α / 2) • (cross3 uMid b + (α / 2) • uMid) := by
        rw [smul_add, smul_smul]
        have hsq : (α / 2) * (α / 2) = α ^ 2 / 4 := by ring
        rw [hsq]
        module
      _ = u₀ + (α / 2) • cross3 u₀ b := by rw [hmid_eq, hcross_eq]
  have hden : (1 : ℝ) + α ^ 2 / 4 ≠ 0 := by positivity
  calc
    uMid = (1 / (1 + α ^ 2 / 4)) • ((1 + α ^ 2 / 4) • uMid) := by
      rw [smul_smul, one_div_mul_cancel hden, one_smul]
    _ = (1 / (1 + α ^ 2 / 4)) • (u₀ + (α / 2) • cross3 u₀ b) := by rw [hcomb]

/-- Exact norm of the Crank–Nicolson half-step gyration velocity
$\|\mathbf{u}^{n+1/2}\| = \frac{\|\mathbf{u}^n\|}{\sqrt{1 + \Omega_c^2 \Delta t^2 / 4}}$
from Appendix A, Eq. (63) of `arXiv:2312.00730v1`. -/
theorem norm_halfStepVec_cn_eq {b u₀ u₁ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0) (α : ℝ)
    (hstep : u₁ - u₀ = α • cross3 (halfStepVec u₀ u₁) b) :
    ‖halfStepVec u₀ u₁‖ = ‖u₀‖ / Real.sqrt (1 + α ^ 2 / 4) := by
  have hmid := halfStepVec_cn_eq hb hu₀ α hstep
  have hnorm_sum_sq : ‖u₀ + (α / 2) • cross3 u₀ b‖ ^ 2 = ‖u₀‖ ^ 2 * (1 + α ^ 2 / 4) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_cross3, inner_cross3_left_self, real_inner_self_eq_norm_sq, norm_smul,
      norm_cross3_of_inner_eq_zero hu₀, hb, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hden_pos : 0 < 1 + α ^ 2 / 4 := by positivity
  have hnorm_sum : ‖u₀ + (α / 2) • cross3 u₀ b‖ = ‖u₀‖ * Real.sqrt (1 + α ^ 2 / 4) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [hnorm_sum_sq, mul_pow, Real.sq_sqrt hden_pos.le]
  rw [hmid, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hden_pos.le), hnorm_sum]
  have hsqrt_ne : Real.sqrt (1 + α ^ 2 / 4) ≠ 0 := Real.sqrt_ne_zero'.mpr hden_pos
  calc
    1 / (1 + α ^ 2 / 4) * (‖u₀‖ * Real.sqrt (1 + α ^ 2 / 4))
        = 1 / (Real.sqrt (1 + α ^ 2 / 4) * Real.sqrt (1 + α ^ 2 / 4)) *
            (‖u₀‖ * Real.sqrt (1 + α ^ 2 / 4)) := by
      rw [Real.mul_self_sqrt hden_pos.le]
    _ = ‖u₀‖ / Real.sqrt (1 + α ^ 2 / 4) := by
      field_simp [hsqrt_ne]

/-- Small-step gyration angle $\delta\theta = (1 - 1 / m) 2\pi - \theta$ from Eq. (34) of
`arXiv:2312.00730v1`. -/
noncomputable def altSmallStepAngle (θ m : ℝ) : ℝ :=
  (1 - 1 / m) * (2 * Real.pi) - θ

/-- Definitional unfolding of `altSmallStepAngle`. -/
lemma altSmallStepAngle_def (θ m : ℝ) :
    altSmallStepAngle θ m = (1 - 1 / m) * (2 * Real.pi) - θ := by
  rfl

/-- Dimensionless small time-step parameter $\Omega_c \delta t =
2 \sqrt{\frac{1 - \cos(\delta\theta)}{1 + \cos(\delta\theta)}}$ from Eq. (35) of
`arXiv:2312.00730v1`. -/
noncomputable def altSmallDtParam (δθ : ℝ) : ℝ :=
  2 * Real.sqrt ((1 - Real.cos δθ) / (1 + Real.cos δθ))

/-- Definitional unfolding of `altSmallDtParam`. -/
lemma altSmallDtParam_def (δθ : ℝ) :
    altSmallDtParam δθ = 2 * Real.sqrt ((1 - Real.cos δθ) / (1 + Real.cos δθ)) := by
  rfl

/-- Local perpendicular wavenumber estimate $k_\perp = \max\{ \|\nabla_\perp \mathbf{E}\| / E,
(\|D^2 \mathbf{E}\| / E)^{1/2} \}$ from Section 3.5 of `arXiv:2312.00730v1`. -/
noncomputable def adaptiveKPerp (gradPerpENorm d2ENorm ENorm : ℝ) : ℝ :=
  max (gradPerpENorm / ENorm) (Real.sqrt (d2ENorm / ENorm))

/-- Definitional unfolding of `adaptiveKPerp`. -/
lemma adaptiveKPerp_def (gradPerpENorm d2ENorm ENorm : ℝ) :
    adaptiveKPerp gradPerpENorm d2ENorm ENorm =
      max (gradPerpENorm / ENorm) (Real.sqrt (d2ENorm / ENorm)) := by
  rfl

/-- Parallel characteristic resolution length $L_{\mathrm{res},\parallel} = \Gamma \min\{ B /
|\nabla_\parallel B|, \kappa^{-1}, v_E / |\nabla_\parallel v_E| \}$ from Section 3.5. -/
noncomputable def adaptiveLResPar (Γ B gradParB κ vE gradParVE : ℝ) : ℝ :=
  Γ * min (B / |gradParB|) (min κ⁻¹ (vE / |gradParVE|))

/-- Definitional unfolding of `adaptiveLResPar`. -/
lemma adaptiveLResPar_def (Γ B gradParB κ vE gradParVE : ℝ) :
    adaptiveLResPar Γ B gradParB κ vE gradParVE =
      Γ * min (B / |gradParB|) (min κ⁻¹ (vE / |gradParVE|)) := by
  rfl

/-- Perpendicular characteristic resolution length $L_{\mathrm{res},\perp} = \Gamma \min\{ B /
\|\nabla_\perp B\|, v_E / \|\nabla_\perp v_E\| \}$ from Section 3.5. -/
noncomputable def adaptiveLResPerp (Γ B gradPerpB vE gradPerpVE : ℝ) : ℝ :=
  Γ * min (B / gradPerpB) (vE / gradPerpVE)

/-- Definitional unfolding of `adaptiveLResPerp`. -/
lemma adaptiveLResPerp_def (Γ B gradPerpB vE gradPerpVE : ℝ) :
    adaptiveLResPerp Γ B gradPerpB vE gradPerpVE =
      Γ * min (B / gradPerpB) (vE / gradPerpVE) := by
  rfl

/-- Physical characteristic timescale $\tau_{\mathrm{res}} = \min\{ L_{\mathrm{res},\perp} / v_E,
L_{\mathrm{res},\parallel} / v_\parallel \}$ from Section 3.5. -/
noncomputable def adaptiveTauRes (LResPerp vE LResPar vPar : ℝ) : ℝ :=
  min (LResPerp / vE) (LResPar / vPar)

/-- Definitional unfolding of `adaptiveTauRes`. -/
lemma adaptiveTauRes_def (LResPerp vE LResPar vPar : ℝ) :
    adaptiveTauRes LResPerp vE LResPar vPar = min (LResPerp / vE) (LResPar / vPar) := by
  rfl

/-- Adaptive large time-step selection $\Delta t = 2 \Omega_c^{-1} \alpha \min\{ F / \delta_\perp,
\sqrt{F / \delta_\parallel}, \Omega_c \tau_{\mathrm{res}} / m \}$ with
$F = (L_{\mathrm{res},\perp} / \rho) \sin(2\pi / m)$ from Section 3.5. -/
noncomputable def adaptiveLargeDt (Ωc α m LResPerp ρ δPerp δPar τRes : ℝ) : ℝ :=
  let F := (LResPerp / ρ) * Real.sin (2 * Real.pi / m)
  2 * Ωc⁻¹ * α * min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m))

/-- Definitional unfolding of `adaptiveLargeDt`. -/
lemma adaptiveLargeDt_def (Ωc α m LResPerp ρ δPerp δPar τRes : ℝ) :
    adaptiveLargeDt Ωc α m LResPerp ρ δPerp δPar τRes =
      let F := (LResPerp / ρ) * Real.sin (2 * Real.pi / m)
      2 * Ωc⁻¹ * α * min (F / δPerp) (min (Real.sqrt (F / δPar)) (Ωc * τRes / m)) := by
  rfl

/-! ### Discrete Grid Differential Operators and Periodic Staggered-Grid Instantiation -/

/-- Discrete spatial differential operators (`grad`, `div`, `laplacian`) on a finite grid `ι`,
satisfying $\nabla_h^2 = \nabla_h \cdot \nabla_h$, linearity of `div`, and discrete summation by
parts $\sum_i \langle \mathbf{j}_i, \nabla_h \phi_i \rangle = -\sum_i (\nabla_h \cdot
\mathbf{j})_i \phi_i$. -/
@[ext]
structure DiscreteDiffOps (ι : Type*) [Fintype ι] where
  /-- Discrete gradient operator mapping grid scalars to `E3`-valued grid vectors. -/
  grad : (ι → ℝ) → (ι → E3)
  /-- Discrete divergence operator mapping `E3`-valued grid vectors to grid scalars. -/
  div : (ι → E3) → (ι → ℝ)
  /-- Discrete scalar Laplacian operator. -/
  laplacian : (ι → ℝ) → (ι → ℝ)
  /-- Compatibility of the discrete Laplacian with divergence of gradient. -/
  laplacian_eq : ∀ φ, laplacian φ = div (grad φ)
  /-- Additivity of the discrete divergence. -/
  div_add : ∀ j₁ j₂ i, div (fun k ↦ j₁ k + j₂ k) i = div j₁ i + div j₂ i
  /-- Scalar homogeneity of the discrete divergence. -/
  div_smul : ∀ (c : ℝ) j i, div (fun k ↦ c • j k) i = c * div j i
  /-- Discrete summation by parts between `grad` and `div`. -/
  sum_inner_grad_eq : ∀ (j : ι → E3) (φ : ι → ℝ),
    ∑ i, ⟪j i, grad φ i⟫ = - ∑ i, div j i * φ i

section DiscreteDiffOpsAPI

variable {ι : Type*} [Fintype ι] (ops : DiscreteDiffOps ι)

/-- Discrete divergence commutes with subtraction. -/
lemma div_sub (j₁ j₂ : ι → E3) (i : ι) :
    ops.div (fun k ↦ j₁ k - j₂ k) i = ops.div j₁ i - ops.div j₂ i := by
  have hfun : (fun k ↦ j₁ k - j₂ k) = (fun k ↦ j₁ k + (-1 : ℝ) • j₂ k) := by
    ext k
    simp [sub_eq_add_neg]
  rw [hfun, ops.div_add, ops.div_smul]
  ring

/-- Discrete divergence commutes with finite sums. -/
lemma div_finset_sum {κ : Type*} (s : Finset κ) (j : κ → ι → E3) (i : ι) :
    ops.div (fun m ↦ ∑ k ∈ s, j k m) i = ∑ k ∈ s, ops.div (j k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun m ↦ ∑ k ∈ (∅ : Finset κ), j k m) =
        (fun _ : ι ↦ (0 : ℝ) • (0 : E3)) := by
      ext m
      simp
    rw [hzero, ops.div_smul, zero_mul, Finset.sum_empty]
  | insert a s ha ih =>
    have hadd : (fun m ↦ ∑ k ∈ insert a s, j k m) =
        (fun m ↦ j a m + ∑ k ∈ s, j k m) :=
      funext fun m ↦ Finset.sum_insert ha
    rw [hadd, ops.div_add, ih, Finset.sum_insert ha]

private lemma sum_single_site_inner (j : ι → E3) (i : ι) (hj : ∀ k, k ≠ i → j k = 0)
    (ψ : ι → ℝ) : ∑ k, ⟪j k, ops.grad ψ k⟫ = ⟪j i, ops.grad ψ i⟫ := by
  refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [hj k hk, inner_zero_left]

/-- Additivity of `ops.grad`, derived from discrete summation by parts `sum_inner_grad_eq`. -/
theorem grad_add (φ₁ φ₂ : ι → ℝ) (i : ι) :
    ops.grad (fun k ↦ φ₁ k + φ₂ k) i = ops.grad φ₁ i + ops.grad φ₂ i := by
  classical
  let w : E3 := ops.grad (fun k ↦ φ₁ k + φ₂ k) i - (ops.grad φ₁ i + ops.grad φ₂ i)
  let j : ι → E3 := fun k ↦ if k = i then w else 0
  have hj : ∀ k, k ≠ i → j k = 0 := fun k hk ↦ by simp [j, hk]
  have h1 := ops.sum_inner_grad_eq j (fun k ↦ φ₁ k + φ₂ k)
  have h2 := ops.sum_inner_grad_eq j φ₁
  have h3 := ops.sum_inner_grad_eq j φ₂
  rw [sum_single_site_inner ops j i hj] at h1 h2 h3
  simp only [j, ↓reduceIte] at h1 h2 h3
  have hmul : - ∑ k, ops.div j k * (φ₁ k + φ₂ k) =
      (- ∑ k, ops.div j k * φ₁ k) + (- ∑ k, ops.div j k * φ₂ k) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have hinner : ⟪w, w⟫ = 0 := by
    rw [inner_sub_right, inner_add_right, h1, h2, h3, hmul, sub_self]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
  exact sub_eq_zero.mp hinner

/-- Scalar homogeneity of `ops.grad`, derived from discrete summation by parts
`sum_inner_grad_eq`. -/
theorem grad_smul (c : ℝ) (φ : ι → ℝ) (i : ι) :
    ops.grad (fun k ↦ c * φ k) i = c • ops.grad φ i := by
  classical
  let w : E3 := ops.grad (fun k ↦ c * φ k) i - c • ops.grad φ i
  let j : ι → E3 := fun k ↦ if k = i then w else 0
  have hj : ∀ k, k ≠ i → j k = 0 := fun k hk ↦ by simp [j, hk]
  have h1 := ops.sum_inner_grad_eq j (fun k ↦ c * φ k)
  have h2 := ops.sum_inner_grad_eq j φ
  rw [sum_single_site_inner ops j i hj] at h1 h2
  simp only [j, ↓reduceIte] at h1 h2
  have hmul : - ∑ k, ops.div j k * (c * φ k) = c * (- ∑ k, ops.div j k * φ k) := by
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    ring
  have hinner : ⟪w, w⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, h1, h2, hmul, sub_self]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner
  exact sub_eq_zero.mp hinner

/-- Discrete Green's first identity:
$\sum_i (\nabla_h^2 \phi_i) \psi_i = -\sum_i \langle \nabla_h \phi_i, \nabla_h \psi_i \rangle$. -/
theorem sum_laplacian_mul_eq (φ ψ : ι → ℝ) :
    ∑ i, ops.laplacian φ i * ψ i = - ∑ i, ⟪ops.grad φ i, ops.grad ψ i⟫ := by
  rw [ops.laplacian_eq, ops.sum_inner_grad_eq]
  ring

/-- Difference form of discrete Green's identity for
$\nabla_h^2 \phi_1 - \nabla_h^2 \phi_0$. -/
theorem sum_laplacian_sub_mul_eq (φ₀ φ₁ ψ : ι → ℝ) :
    ∑ i, (ops.laplacian φ₁ i - ops.laplacian φ₀ i) * ψ i =
      - ∑ i, ⟪ops.grad φ₁ i - ops.grad φ₀ i, ops.grad ψ i⟫ := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, sum_laplacian_mul_eq]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib]
  ring

end DiscreteDiffOpsAPI

/-- Concrete 1D periodic staggered-grid discrete differential operators on `Fin N` with cell
spacing `hCell`, using forward finite differences along the first coordinate axis for `grad` and
backward finite differences for `div`. -/
noncomputable def periodicFinDiffOps (N : ℕ) [NeZero N] (hCell : ℝ) :
    DiscreteDiffOps (Fin N) where
  grad φ i := ((φ (i + 1) - φ i) / hCell) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  div j i :=
    (⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
      ⟪j (i - 1), EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell
  laplacian φ i :=
    (⟪((φ (i + 1) - φ i) / hCell) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
        EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
      ⟪((φ ((i - 1) + 1) - φ (i - 1)) / hCell) • EuclideanSpace.basisFun (Fin 3) ℝ 0,
        EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell
  laplacian_eq _ := rfl
  div_add j₁ j₂ i := by
    simp only [inner_add_left]
    ring
  div_smul c j i := by
    simp only [real_inner_smul_left]
    ring
  sum_inner_grad_eq j φ := by
    have hterm : ∀ i : Fin N,
        ⟪j i, ((φ (i + 1) - φ i) / hCell) • EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ =
          (φ (i + 1) * ⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
            φ i * ⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell := fun i ↦ by
      rw [real_inner_smul_right]
      ring
    have hshift : ∑ i : Fin N, φ (i + 1) * ⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ =
        ∑ i : Fin N, φ i * ⟪j (i - 1), EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun i ↦ by simp
    have hdiv : ∀ i : Fin N,
        ((⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
            ⟪j (i - 1), EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell) * φ i =
          (φ i * ⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
            φ i * ⟪j (i - 1), EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell := fun _ ↦ by ring
    simp_rw [hterm, hdiv, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, hshift]
    ring

/-- Evaluation of `(periodicFinDiffOps N hCell).grad`. -/
@[simp, grind =]
lemma periodicFinDiffOps_grad (N : ℕ) [NeZero N] (hCell : ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    (periodicFinDiffOps N hCell).grad φ i =
      ((φ (i + 1) - φ i) / hCell) • EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  rfl

/-- Evaluation of `(periodicFinDiffOps N hCell).div`. -/
@[simp, grind =]
lemma periodicFinDiffOps_div (N : ℕ) [NeZero N] (hCell : ℝ)
    (j : Fin N → E3) (i : Fin N) :
    (periodicFinDiffOps N hCell).div j i =
      (⟪j i, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ -
        ⟪j (i - 1), EuclideanSpace.basisFun (Fin 3) ℝ 0⟫) / hCell := by
  rfl

/-- Three-point centered stencil formula for `(periodicFinDiffOps N hCell).laplacian`. -/
lemma periodicFinDiffOps_laplacian (N : ℕ) [NeZero N] (hCell : ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    (periodicFinDiffOps N hCell).laplacian φ i =
      (φ (i + 1) - 2 * φ i + φ (i - 1)) / hCell ^ 2 := by
  rw [(periodicFinDiffOps N hCell).laplacian_eq, periodicFinDiffOps_div,
    periodicFinDiffOps_grad, periodicFinDiffOps_grad]
  have he₀ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 := by
    simp
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one,
    sub_add_cancel]
  ring

end Papers.arxiv_2312_00730
