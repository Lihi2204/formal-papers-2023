module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Ibraguimov, E. Zakirov, I. Indrupskiy,
   D. Anikeev, A. Zhaglova, "Peaceman Well Block Problem For Time-Dependent Flows of
   Compressible Fluid", arXiv:2309.05372v1, https://arxiv.org/abs/2309.05372v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Dimensional Radial Pseudo-Steady-State Material Balance and Peaceman Radius

Formalizes Section 3 of Ibraguimov, Zakirov, Indrupskiy, Anikeev, and Zhaglova, *Peaceman Well
Block Problem For Time-Dependent Flows of Compressible Fluid* (`arXiv:2309.05372`): the 2-D
pseudo-steady-state (PSS) material balance equation, the 2-D radial velocity and pressure
boundary-value problems on an annulus `r_w < r < r_e`, the sufficient matching condition for the
2-D PSS Peaceman radius, the exact transcendental equation, existence and uniqueness of the PSS
Peaceman radius `R_0^{PSS}(r_e, Δ)`, its convergence to the classical steady-state Peaceman
radius `Δ * exp (-π / 2)` as `r_e → ∞`, and its strict monotonicity in `r_e`.

## Main declarations

- `annulusArea2D`: area `π * (r_e ^ 2 - r_w ^ 2)` of the 2-D annular reservoir domain.
- `Is2DPSSMaterialBalance`, `Is2DPSSConstraint`, `pss2D_mb_reduced`: 2-D PSS material balance
  (`\eqref{basic-MB-PSS-Linear case-1}`), Assumption 1 (`\eqref{PSS-1-consrain}`), and reduced
  balance (`\eqref{basic-MB-PSS-Linear case}`).
- `pss2DRadialVelocity`, `pss2DRadialSteadyPressure`, `pss2DRadialPressure`: radial PSS velocity
  field (`\eqref{v-pss-an}`–`\eqref{const-in-v-pss}`), steady spatial profile
  (`\eqref{PSS-an-4-MB}`), and time-dependent PSS pressure (`\eqref{pss-radial}`), with
  verification of continuity, Darcy's law, boundary conditions, Poisson equation, and transient
  PDE (`\eqref{ss-pde}`–`\eqref{well-BC}`, `\eqref{w-equation}`–`\eqref{ext-bound-cond}`,
  `\eqref{cont-eq-r}`–`\eqref{no-flow-BC-r}`).
- `pss2D_peaceman_sufficient`: sufficient condition for the 2-D PSS Peaceman radius
  (Theorem `\ref{PSS-MB}`).
- `pss2DTranscendentalLHS`, `pss2D_matching_iff_transcendental`: exact transcendental equation
  (`\eqref{R0-PSS-exact-3}`) and its equivalence with the radial PSS matching condition.
- `existsUnique_peacemanRadiusPSS2D`, `peacemanRadiusPSS2D`, `classicalPeacemanRadius2D`,
  `tendsto_peacemanRadiusPSS2D_atTop`: existence, uniqueness, and large-reservoir asymptotic limit
  `R_0^{PSS}(r_e, Δ) → Δ * exp (-π / 2)` (Theorem `\ref{PSS-Radius}`).
- `strictAntiOn_peacemanRadiusPSS2D`, `pss2D_implicit_deriv_identity`: strict decrease of
  `R_0^{PSS}(r_e, Δ)` with respect to `r_e` (Theorem `\ref{PSS-mon-radial-case}` and
  `\eqref{expl-der-pss-rad}`).

## Source correspondence

- `Archive-RUDN-NNP.tex` (lines 988–1185):
  - Equations `\eqref{basic-MB-PSS-Linear case-1}`, Assumption 1 (`\eqref{PSS-1-consrain}`), and
    `\eqref{basic-MB-PSS-Linear case}` (lines 990–1021).
  - Radial IBVP `\eqref{ss-pde}`–`\eqref{well-BC}`, steady problem `\eqref{w-equation}`–
    `\eqref{ext-bound-cond}`, and ansatz `\eqref{pss-radial}` (lines 1030–1061).
  - Theorem `\ref{PSS-MB}` (lines 1063–1069).
  - Assumption `\ref{assumpt-PSS-SC-fluid}` (`\eqref{cont-eq}`–`\eqref{div-th}`), radial equations
    `\eqref{cont-eq-r}`–`\eqref{PSS-an-4-MB}` (lines 1082–1132).
  - Theorem `\ref{PSS-Radius}` and equations `\eqref{R0-PSS-exact-3}`, `\eqref{PSS-an_MB}`–
    `\eqref{R0-PSS-exact-2}` (lines 1097–1163).
  - Theorem `\ref{PSS-mon-radial-case}` and equation `\eqref{expl-der-pss-rad}` (lines 1166–1177).
-/

public section

namespace Papers.arxiv_2309_05372

noncomputable section

/-! ### 1. 2-D Pseudo-Steady-State Material Balance and Assumption 1 -/

/-- Area `|U| = π * (r_e ^ 2 - r_w ^ 2)` of the 2-D annular reservoir domain
`U(0, r_w, r_e) = {x ∈ ℝ² : r_w < |x| < r_e}`. -/
@[expose] def annulusArea2D (r_w r_e : ℝ) : ℝ :=
  Real.pi * (r_e ^ 2 - r_w ^ 2)

/-- Function-level unfolding of `annulusArea2D`. -/
theorem annulusArea2D_def :
    annulusArea2D = fun r_w r_e ↦ Real.pi * (r_e ^ 2 - r_w ^ 2) :=
  rfl

/-- Pointwise evaluation of `annulusArea2D`. -/
@[simp]
theorem annulusArea2D_apply (r_w r_e : ℝ) :
    annulusArea2D r_w r_e = Real.pi * (r_e ^ 2 - r_w ^ 2) :=
  rfl

/-- The annular area `annulusArea2D r_w r_e` is strictly positive whenever `0 < r_w < r_e`. -/
theorem annulusArea2D_pos {r_w r_e : ℝ} (hrw : 0 < r_w) (hre : r_w < r_e) :
    0 < annulusArea2D r_w r_e := by
  rw [annulusArea2D_apply]
  exact mul_pos Real.pi_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hre))

/-- The annular area `annulusArea2D r_w r_e` is nonzero whenever `0 < r_w < r_e`. -/
theorem annulusArea2D_ne_zero {r_w r_e : ℝ} (hrw : 0 < r_w) (hre : r_w < r_e) :
    annulusArea2D r_w r_e ≠ 0 :=
  (annulusArea2D_pos hrw hre).ne'

/-- 2-D transient material balance equation (`\eqref{basic-MB-PSS-Linear case-1}`) for a
slightly compressible fluid with `h = 1` and `ϕ · c_p = 1` on a square well block of side `Δ`
and volume `V_0 = Δ ^ 2` with source/sink rate `q`. -/
@[expose] def Is2DPSSMaterialBalance (K q Δ τ : ℝ) (p_0 p_1 : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, -4 * K * (p_0 s - p_1 s) + q = Δ ^ 2 * ((p_0 (s + τ) - p_0 s) / τ)

/-- Function-level unfolding of `Is2DPSSMaterialBalance`. -/
theorem is2DPSSMaterialBalance_def :
    Is2DPSSMaterialBalance = fun K q Δ τ p_0 p_1 ↦
      ∀ s : ℝ, -4 * K * (p_0 s - p_1 s) + q = Δ ^ 2 * ((p_0 (s + τ) - p_0 s) / τ) :=
  rfl

/-- Pointwise characterization of `Is2DPSSMaterialBalance`. -/
@[simp]
theorem is2DPSSMaterialBalance_iff (K q Δ τ : ℝ) (p_0 p_1 : ℝ → ℝ) :
    Is2DPSSMaterialBalance K q Δ τ p_0 p_1 ↔
      ∀ s : ℝ, -4 * K * (p_0 s - p_1 s) + q = Δ ^ 2 * ((p_0 (s + τ) - p_0 s) / τ) :=
  Iff.rfl

/-- Assumption 1 (`\eqref{PSS-1-consrain}`): pseudo-steady-state constraints requiring linear
pressure depletion `p_0 (s + τ) - p_0 s = q * (τ / V)` and time-independent pressure difference
`p_0 s - p_1 s = p_0 0 - p_1 0`. -/
@[expose] def Is2DPSSConstraint (q V : ℝ) (p_0 p_1 : ℝ → ℝ) : Prop :=
  (∀ s τ : ℝ, p_0 (s + τ) - p_0 s = q * (τ / V)) ∧
    (∀ s : ℝ, p_0 s - p_1 s = p_0 0 - p_1 0)

/-- Function-level unfolding of `Is2DPSSConstraint`. -/
theorem is2DPSSConstraint_def :
    Is2DPSSConstraint = fun q V p_0 p_1 ↦
      (∀ s τ : ℝ, p_0 (s + τ) - p_0 s = q * (τ / V)) ∧
        (∀ s : ℝ, p_0 s - p_1 s = p_0 0 - p_1 0) :=
  rfl

/-- Pointwise characterization of `Is2DPSSConstraint`. -/
@[simp]
theorem is2DPSSConstraint_iff (q V : ℝ) (p_0 p_1 : ℝ → ℝ) :
    Is2DPSSConstraint q V p_0 p_1 ↔
      (∀ s τ : ℝ, p_0 (s + τ) - p_0 s = q * (τ / V)) ∧
        (∀ s : ℝ, p_0 s - p_1 s = p_0 0 - p_1 0) :=
  Iff.rfl

/-- Reduced 2-D pseudo-steady-state material balance (`\eqref{basic-MB-PSS-Linear case}`):
combining `\eqref{basic-MB-PSS-Linear case-1}` with Assumption 1 (`\eqref{PSS-1-consrain}`)
gives `4 * K * (p_0 s - p_1 s) = q * (1 - Δ ^ 2 / V)` for all `s`. -/
theorem pss2D_mb_reduced {K q Δ τ V : ℝ} (hτ : τ ≠ 0) (hV : V ≠ 0) {p_0 p_1 : ℝ → ℝ}
    (hmb : Is2DPSSMaterialBalance K q Δ τ p_0 p_1)
    (hpss : Is2DPSSConstraint q V p_0 p_1) (s : ℝ) :
    4 * K * (p_0 s - p_1 s) = q * (1 - Δ ^ 2 / V) := by
  have h1 := hmb s
  rw [hpss.1 s τ] at h1
  have hdiv : q * (τ / V) / τ = q / V := by
    field_simp [hτ, hV]
  rw [hdiv] at h1
  have h2 : 4 * K * (p_0 s - p_1 s) = q - Δ ^ 2 * (q / V) := by linarith
  rw [h2]
  field_simp [hV]

/-! ### 2. 2-D Radial PSS Velocity, Pressure BVP, and Theorem 5 -/

/-- Exact 2-D radial pseudo-steady-state Darcy velocity profile (`\eqref{v-pss-an}`–
`\eqref{const-in-v-pss}`) on `r_w ≤ r ≤ r_e`:
`v(r) = -(C / 2) * r + (C / 2 * r_e ^ 2) / r` with `C = q / annulusArea2D r_w r_e`. -/
@[expose] def pss2DRadialVelocity (q r_w r_e r : ℝ) : ℝ :=
  let C := q / annulusArea2D r_w r_e;
  -(C / 2) * r + (C / 2 * r_e ^ 2) / r

/-- Function-level unfolding of `pss2DRadialVelocity`. -/
theorem pss2DRadialVelocity_def :
    pss2DRadialVelocity = fun q r_w r_e r ↦
      let C := q / annulusArea2D r_w r_e;
      -(C / 2) * r + (C / 2 * r_e ^ 2) / r :=
  rfl

/-- Pointwise evaluation of `pss2DRadialVelocity`. -/
@[simp]
theorem pss2DRadialVelocity_apply (q r_w r_e r : ℝ) :
    pss2DRadialVelocity q r_w r_e r =
      let C := q / annulusArea2D r_w r_e;
      -(C / 2) * r + (C / 2 * r_e ^ 2) / r :=
  rfl

/-- Exact 2-D radial steady spatial pressure component `w(r)` (`\eqref{PSS-an-4-MB}`) solving
`\eqref{w-equation}`–`\eqref{ext-bound-cond}` with `w(r_w) = 0`. -/
@[expose] def pss2DRadialSteadyPressure (K q r_w r_e r : ℝ) : ℝ :=
  let C := q / annulusArea2D r_w r_e;
  let C_1 := C / 2 * r_e ^ 2;
  let C_2 := C / 4 * r_w ^ 2 - C_1 * Real.log r_w;
  -K⁻¹ * (-(C / 4) * r ^ 2 + C_1 * Real.log r + C_2)

/-- Function-level unfolding of `pss2DRadialSteadyPressure`. -/
theorem pss2DRadialSteadyPressure_def :
    pss2DRadialSteadyPressure = fun K q r_w r_e r ↦
      let C := q / annulusArea2D r_w r_e;
      let C_1 := C / 2 * r_e ^ 2;
      let C_2 := C / 4 * r_w ^ 2 - C_1 * Real.log r_w;
      -K⁻¹ * (-(C / 4) * r ^ 2 + C_1 * Real.log r + C_2) :=
  rfl

/-- Pointwise evaluation of `pss2DRadialSteadyPressure`. -/
@[simp]
theorem pss2DRadialSteadyPressure_apply (K q r_w r_e r : ℝ) :
    pss2DRadialSteadyPressure K q r_w r_e r =
      let C := q / annulusArea2D r_w r_e;
      let C_1 := C / 2 * r_e ^ 2;
      let C_2 := C / 4 * r_w ^ 2 - C_1 * Real.log r_w;
      -K⁻¹ * (-(C / 4) * r ^ 2 + C_1 * Real.log r + C_2) :=
  rfl

/-- Exact 2-D radial pseudo-steady-state pressure `p_{pss}(r, t) = w(r) + A t`
(`\eqref{pss-radial}`, `\eqref{A-definition}`). -/
@[expose] def pss2DRadialPressure (K q r_w r_e r t : ℝ) : ℝ :=
  pss2DRadialSteadyPressure K q r_w r_e r + (q / annulusArea2D r_w r_e) * t

/-- Function-level unfolding of `pss2DRadialPressure`. -/
theorem pss2DRadialPressure_def :
    pss2DRadialPressure = fun K q r_w r_e r t ↦
      pss2DRadialSteadyPressure K q r_w r_e r + (q / annulusArea2D r_w r_e) * t :=
  rfl

/-- Pointwise evaluation of `pss2DRadialPressure`. -/
@[simp]
theorem pss2DRadialPressure_apply (K q r_w r_e r t : ℝ) :
    pss2DRadialPressure K q r_w r_e r t =
      pss2DRadialSteadyPressure K q r_w r_e r + (q / annulusArea2D r_w r_e) * t :=
  rfl

private lemma hasDerivAt_mul_pss2DRadialVelocity {q r_w r_e r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ ρ * pss2DRadialVelocity q r_w r_e ρ)
      (-(q / annulusArea2D r_w r_e) * r) r := by
  set C := q / annulusArea2D r_w r_e
  have hpoly : HasDerivAt (fun ρ ↦ -(C / 2) * ρ ^ 2 + C / 2 * r_e ^ 2) (-C * r) r := by
    have h1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    convert (h1.const_mul (-(C / 2))).add_const (C / 2 * r_e ^ 2) using 1
    ring
  refine hpoly.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr.ne'] with ρ hρ
  simp only [pss2DRadialVelocity_apply]
  change ρ * (-(C / 2) * ρ + C / 2 * r_e ^ 2 / ρ) = -(C / 2) * ρ ^ 2 + C / 2 * r_e ^ 2
  field_simp [hρ]

/-- The radial PSS velocity profile satisfies the radial continuity equation `\eqref{cont-eq-r}`:
`-(1 / r) * ∂_r (r * v(r)) = q / annulusArea2D r_w r_e` for `0 < r_w < r_e` and `0 < r`. -/
theorem pss2DRadialVelocity_cont_eq {q r_w r_e r : ℝ} (hrw : 0 < r_w) (hre : r_w < r_e)
    (hr : 0 < r) :
    -(1 / r) * deriv (fun ρ ↦ ρ * pss2DRadialVelocity q r_w r_e ρ) r =
      q / annulusArea2D r_w r_e := by
  have hA : annulusArea2D r_w r_e ≠ 0 := annulusArea2D_ne_zero hrw hre
  rw [(hasDerivAt_mul_pss2DRadialVelocity hr).deriv]
  field_simp [hr.ne', hA]

/-- The radial PSS velocity vanishes at the exterior boundary `r = r_e` (`\eqref{no-flow-BC-r}`). -/
theorem pss2DRadialVelocity_no_flow (q r_w : ℝ) {r_e : ℝ} (hre : 0 < r_e) :
    pss2DRadialVelocity q r_w r_e r_e = 0 := by
  have hne : r_e ≠ 0 := hre.ne'
  simp only [pss2DRadialVelocity_apply]
  field_simp [hne]
  ring

private lemma hasDerivAt_pss2DRadialSteadyPressure {K q r_w r_e r : ℝ} (hr : 0 < r) :
    HasDerivAt (pss2DRadialSteadyPressure K q r_w r_e)
      (-K⁻¹ * pss2DRadialVelocity q r_w r_e r) r := by
  set C := q / annulusArea2D r_w r_e
  set C_1 := C / 2 * r_e ^ 2
  set C_2 := C / 4 * r_w ^ 2 - C_1 * Real.log r_w
  have hsq : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r)
  have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hinner : HasDerivAt (fun ρ ↦ -(C / 4) * ρ ^ 2 + C_1 * Real.log ρ + C_2)
      (-(C / 2) * r + C_1 / r) r := by
    convert ((hsq.const_mul (-(C / 4))).add (hlog.const_mul C_1)).add_const C_2 using 1
    field_simp [hr.ne']
    ring
  convert hinner.const_mul (-K⁻¹) using 1
  · ext ρ
    simp only [pss2DRadialSteadyPressure_apply]
    ring
  · simp only [pss2DRadialVelocity_apply]
    ring

/-- Darcy's law relating the radial steady pressure gradient to the radial velocity:
`∂_r w(r) = -K⁻¹ * v(r)` for `K ≠ 0` and `0 < r`. -/
theorem pss2DRadialSteadyPressure_darcy {K q r_w r_e r : ℝ} (hK : K ≠ 0) (hr : 0 < r) :
    deriv (pss2DRadialSteadyPressure K q r_w r_e) r =
      -K⁻¹ * pss2DRadialVelocity q r_w r_e r := by
  have hd : K * deriv (pss2DRadialSteadyPressure K q r_w r_e) r =
      -pss2DRadialVelocity q r_w r_e r := by
    rw [(hasDerivAt_pss2DRadialSteadyPressure hr).deriv]
    have hmul : K * (-K⁻¹ * pss2DRadialVelocity q r_w r_e r) =
        -(K * K⁻¹) * pss2DRadialVelocity q r_w r_e r := by ring
    rw [hmul, mul_inv_cancel₀ hK, neg_one_mul]
  calc
    deriv (pss2DRadialSteadyPressure K q r_w r_e) r
        = K⁻¹ * (K * deriv (pss2DRadialSteadyPressure K q r_w r_e) r) := by
            rw [inv_mul_cancel_left₀ hK]
    _ = K⁻¹ * (-pss2DRadialVelocity q r_w r_e r) := by rw [hd]
    _ = -K⁻¹ * pss2DRadialVelocity q r_w r_e r := by ring

/-- Inner Dirichlet boundary condition `\eqref{w-cond-well}`: `w(r_w) = 0`. -/
theorem pss2DRadialSteadyPressure_well_zero (K q r_w r_e : ℝ) :
    pss2DRadialSteadyPressure K q r_w r_e r_w = 0 := by
  simp only [pss2DRadialSteadyPressure_apply]
  ring

/-- Exterior no-flow boundary condition `\eqref{ext-bound-cond}`: `K * ∂_r w(r_e) = 0` for
`K ≠ 0` and `0 < r_e`. -/
theorem pss2DRadialSteadyPressure_ext_no_flow {K q r_w r_e : ℝ} (hK : K ≠ 0) (hre : 0 < r_e) :
    K * deriv (pss2DRadialSteadyPressure K q r_w r_e) r_e = 0 := by
  rw [pss2DRadialSteadyPressure_darcy hK hre, pss2DRadialVelocity_no_flow q r_w hre, mul_zero,
    mul_zero]

/-- Well-bore flux boundary condition `\eqref{well-BC}` / `\eqref{div-th}`:
`2 * π * r_w * (K * ∂_r w(r_w)) = -q` for `K ≠ 0` and `0 < r_w < r_e`. -/
theorem pss2DRadialSteadyPressure_well_flux {K q r_w r_e : ℝ} (hK : K ≠ 0) (hrw : 0 < r_w)
    (hre : r_w < r_e) :
    2 * Real.pi * r_w * (K * deriv (pss2DRadialSteadyPressure K q r_w r_e) r_w) = -q := by
  have hdiff : r_e ^ 2 - r_w ^ 2 ≠ 0 := by
    linarith [sq_lt_sq' (by linarith) hre]
  rw [pss2DRadialSteadyPressure_darcy hK hrw]
  have hKinv : K * (-K⁻¹ * pss2DRadialVelocity q r_w r_e r_w) =
      -(K * K⁻¹) * pss2DRadialVelocity q r_w r_e r_w := by ring
  rw [hKinv, mul_inv_cancel₀ hK, neg_one_mul]
  simp only [pss2DRadialVelocity_apply, annulusArea2D_apply]
  field_simp [hrw.ne', Real.pi_pos.ne', hdiff]
  ring

/-- Steady radial Poisson equation `\eqref{w-equation}`:
`(1 / r) * ∂_r (r * K * ∂_r w(r)) = q / annulusArea2D r_w r_e` for `K ≠ 0`, `0 < r_w < r_e`,
and `0 < r`. -/
theorem pss2DRadialSteadyPressure_poisson {K q r_w r_e r : ℝ} (hK : K ≠ 0) (hrw : 0 < r_w)
    (hre : r_w < r_e) (hr : 0 < r) :
    (1 / r) * deriv (fun ρ ↦ ρ * K * deriv (pss2DRadialSteadyPressure K q r_w r_e) ρ) r =
      q / annulusArea2D r_w r_e := by
  have hcongr : (fun ρ ↦ ρ * K * deriv (pss2DRadialSteadyPressure K q r_w r_e) ρ) =ᶠ[nhds r]
      fun ρ ↦ -(ρ * pss2DRadialVelocity q r_w r_e ρ) := by
    filter_upwards [eventually_gt_nhds hr] with ρ hρ
    rw [pss2DRadialSteadyPressure_darcy hK hρ]
    calc
      ρ * K * (-K⁻¹ * pss2DRadialVelocity q r_w r_e ρ)
          = -((K * K⁻¹) * (ρ * pss2DRadialVelocity q r_w r_e ρ)) := by ring
      _ = -(ρ * pss2DRadialVelocity q r_w r_e ρ) := by rw [mul_inv_cancel₀ hK, one_mul]
  have hneg : deriv (fun ρ ↦ -(ρ * pss2DRadialVelocity q r_w r_e ρ)) r =
      -deriv (fun ρ ↦ ρ * pss2DRadialVelocity q r_w r_e ρ) r := by
    simp
  rw [Filter.EventuallyEq.deriv_eq hcongr, hneg]
  calc
    (1 / r) * -deriv (fun ρ ↦ ρ * pss2DRadialVelocity q r_w r_e ρ) r
        = -(1 / r) * deriv (fun ρ ↦ ρ * pss2DRadialVelocity q r_w r_e ρ) r := by ring
    _ = q / annulusArea2D r_w r_e := pss2DRadialVelocity_cont_eq hrw hre hr

/-- Transient radial parabolic PDE `\eqref{ss-pde}` satisfied by `pss2DRadialPressure`:
`K * ((1 / r) * ∂_r (r * ∂_r p_{pss}(r, t))) = ∂_t p_{pss}(r, t)` for `K ≠ 0`, `0 < r_w < r_e`,
and `0 < r`. -/
theorem pss2DRadialPressure_pde {K q r_w r_e r t : ℝ} (hK : K ≠ 0) (hrw : 0 < r_w)
    (hre : r_w < r_e) (hr : 0 < r) :
    K * ((1 / r) *
        deriv (fun ρ ↦ ρ * deriv (fun ρ' ↦ pss2DRadialPressure K q r_w r_e ρ' t) ρ) r) =
      deriv (pss2DRadialPressure K q r_w r_e r) t := by
  have hspatial : (fun ρ ↦ ρ * deriv (fun ρ' ↦ pss2DRadialPressure K q r_w r_e ρ' t) ρ) =
      fun ρ ↦ ρ * deriv (pss2DRadialSteadyPressure K q r_w r_e) ρ := by
    ext ρ
    simp only [pss2DRadialPressure_apply, deriv_add_const]
  have hmulK : (fun ρ ↦ ρ * K * deriv (pss2DRadialSteadyPressure K q r_w r_e) ρ) =
      fun ρ ↦ K * (ρ * deriv (pss2DRadialSteadyPressure K q r_w r_e) ρ) := by
    ext ρ
    ring
  have htime : HasDerivAt (pss2DRadialPressure K q r_w r_e r) (q / annulusArea2D r_w r_e) t := by
    convert ((hasDerivAt_id t).const_mul (q / annulusArea2D r_w r_e)).const_add
      (pss2DRadialSteadyPressure K q r_w r_e r) using 1
    · ext τ
      simp only [pss2DRadialPressure_apply, id_eq]
    · ring
  rw [hspatial, htime.deriv, ← pss2DRadialSteadyPressure_poisson hK hrw hre hr, hmulK,
    deriv_const_mul_field]
  ring

/-- Theorem 5 (`\label{PSS-MB}`): if `V ≠ 0` and `R_0` satisfies the spatial matching condition
`4 * K * (w Δ - w R_0) = -(q / V) * (V - Δ ^ 2)`, then the PSS well-block and neighbor pressures
`p_0 s = w R_0 + (q / V) * s` and `p_1 s = w Δ + (q / V) * s` satisfy both the reduced 2-D PSS
material balance and the full time-dependent 2-D PSS material balance (`\tau \ne 0`). -/
theorem pss2D_peaceman_sufficient {K q Δ V R_0 : ℝ} (hV : V ≠ 0) {w : ℝ → ℝ}
    (hmatch : 4 * K * (w Δ - w R_0) = -(q / V) * (V - Δ ^ 2)) :
    let p_0 : ℝ → ℝ := fun s ↦ w R_0 + (q / V) * s
    let p_1 : ℝ → ℝ := fun s ↦ w Δ + (q / V) * s
    (∀ s : ℝ, 4 * K * (p_0 s - p_1 s) = q * (1 - Δ ^ 2 / V)) ∧
      (∀ τ : ℝ, τ ≠ 0 → Is2DPSSMaterialBalance K q Δ τ p_0 p_1) := by
  dsimp only
  have hdiff : ∀ s : ℝ, 4 * K * ((w R_0 + q / V * s) - (w Δ + q / V * s)) =
      q * (1 - Δ ^ 2 / V) := by
    intro s
    have h1 : 4 * K * ((w R_0 + q / V * s) - (w Δ + q / V * s)) =
        -(4 * K * (w Δ - w R_0)) := by ring
    rw [h1, hmatch]
    field_simp [hV]
  refine ⟨hdiff, fun τ hτ s ↦ ?_⟩
  have hs := hdiff s
  have hstep : ((w R_0 + q / V * (s + τ)) - (w R_0 + q / V * s)) / τ = q / V := by
    have hnum : (w R_0 + q / V * (s + τ)) - (w R_0 + q / V * s) = (q / V) * τ := by ring
    rw [hnum, mul_div_cancel_right₀ _ hτ]
  rw [hstep]
  have hlhs : -4 * K * ((w R_0 + q / V * s) - (w Δ + q / V * s)) + q =
      -(4 * K * ((w R_0 + q / V * s) - (w Δ + q / V * s))) + q := by ring
  rw [hlhs, hs]
  field_simp [hV]
  ring

/-! ### 3. Exact Transcendental Equation, Existence, Asymptotics, and Monotonicity -/

/-- Left-hand side of the exact 2-D PSS transcendental equation (`\eqref{R0-PSS-exact-3}`):
`pss2DTranscendentalLHS r_w Δ r_e R =
-π + R ^ 2 / r_e ^ 2 + π * r_w ^ 2 / r_e ^ 2 + 2 * log (Δ / R)`.
The exact PSS Peaceman radius solves `pss2DTranscendentalLHS r_w Δ r_e R = 0`. -/
@[expose] def pss2DTranscendentalLHS (r_w Δ r_e R : ℝ) : ℝ :=
  -Real.pi + R ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 + 2 * Real.log (Δ / R)

/-- Function-level unfolding of `pss2DTranscendentalLHS`. -/
theorem pss2DTranscendentalLHS_def :
    pss2DTranscendentalLHS = fun r_w Δ r_e R ↦
      -Real.pi + R ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 + 2 * Real.log (Δ / R) :=
  rfl

/-- Pointwise evaluation of `pss2DTranscendentalLHS`. -/
@[simp]
theorem pss2DTranscendentalLHS_apply (r_w Δ r_e R : ℝ) :
    pss2DTranscendentalLHS r_w Δ r_e R =
      -Real.pi + R ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 + 2 * Real.log (Δ / R) :=
  rfl

/-- Classical steady-state 2-D Peaceman well-block radius `R_0^{SS} = Δ * exp (-π / 2)`
(`\eqref{R0-PSS-approx}`). -/
@[expose] def classicalPeacemanRadius2D (Δ : ℝ) : ℝ :=
  Δ * Real.exp (-Real.pi / 2)

/-- Function-level unfolding of `classicalPeacemanRadius2D`. -/
theorem classicalPeacemanRadius2D_def :
    classicalPeacemanRadius2D = fun Δ ↦ Δ * Real.exp (-Real.pi / 2) :=
  rfl

/-- Pointwise evaluation of `classicalPeacemanRadius2D`. -/
@[simp]
theorem classicalPeacemanRadius2D_apply (Δ : ℝ) :
    classicalPeacemanRadius2D Δ = Δ * Real.exp (-Real.pi / 2) :=
  rfl

/-- `classicalPeacemanRadius2D Δ` is strictly positive whenever `0 < Δ`. -/
theorem classicalPeacemanRadius2D_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < classicalPeacemanRadius2D Δ :=
  mul_pos hΔ (Real.exp_pos _)

/-- Equivalence between the 2-D radial PSS Peaceman matching condition (`\eqref{PSS-an_MB}`)
and the exact transcendental equation `pss2DTranscendentalLHS r_w Δ r_e R = 0`
(`\eqref{R0-PSS-exact-3}`). -/
theorem pss2D_matching_iff_transcendental {K q r_w r_e Δ R : ℝ} (hq : q ≠ 0) (hK : K ≠ 0)
    (hrw : 0 < r_w) (hre : r_w < r_e) (hΔ : 0 < Δ) (hR : 0 < R) :
    4 * K * (pss2DRadialSteadyPressure K q r_w r_e Δ -
        pss2DRadialSteadyPressure K q r_w r_e R) =
      -(q / annulusArea2D r_w r_e) * (annulusArea2D r_w r_e - Δ ^ 2) ↔
    pss2DTranscendentalLHS r_w Δ r_e R = 0 := by
  have hA : annulusArea2D r_w r_e ≠ 0 := annulusArea2D_ne_zero hrw hre
  have hre_pos : 0 < r_e := hrw.trans hre
  have hre2 : r_e ^ 2 ≠ 0 := pow_ne_zero 2 hre_pos.ne'
  set C := q / annulusArea2D r_w r_e
  have hC : C ≠ 0 := div_ne_zero hq hA
  have hlog : Real.log Δ - Real.log R = Real.log (Δ / R) :=
    (Real.log_div hΔ.ne' hR.ne').symm
  have hpressure :
      4 * K * (pss2DRadialSteadyPressure K q r_w r_e Δ -
        pss2DRadialSteadyPressure K q r_w r_e R) =
      C * ((Δ ^ 2 - R ^ 2) - 2 * r_e ^ 2 * Real.log (Δ / R)) := by
    simp only [pss2DRadialSteadyPressure_apply]
    have hKmul : ∀ X : ℝ, 4 * K * (-K⁻¹ * X) = -4 * (K * K⁻¹) * X := fun X ↦ by ring
    calc
      4 * K *
          (-K⁻¹ * (-(C / 4) * Δ ^ 2 + C / 2 * r_e ^ 2 * Real.log Δ +
              (C / 4 * r_w ^ 2 - C / 2 * r_e ^ 2 * Real.log r_w)) -
            -K⁻¹ * (-(C / 4) * R ^ 2 + C / 2 * r_e ^ 2 * Real.log R +
              (C / 4 * r_w ^ 2 - C / 2 * r_e ^ 2 * Real.log r_w)))
          = 4 * K * (-K⁻¹ * (-(C / 4) * (Δ ^ 2 - R ^ 2) +
              C / 2 * r_e ^ 2 * (Real.log Δ - Real.log R))) := by ring
      _ = -4 * (K * K⁻¹) * (-(C / 4) * (Δ ^ 2 - R ^ 2) +
            C / 2 * r_e ^ 2 * (Real.log Δ - Real.log R)) := hKmul _
      _ = -4 * (-(C / 4) * (Δ ^ 2 - R ^ 2) +
            C / 2 * r_e ^ 2 * Real.log (Δ / R)) := by rw [mul_inv_cancel₀ hK, mul_one, hlog]
      _ = C * ((Δ ^ 2 - R ^ 2) - 2 * r_e ^ 2 * Real.log (Δ / R)) := by ring
  rw [hpressure]
  change C * ((Δ ^ 2 - R ^ 2) - 2 * r_e ^ 2 * Real.log (Δ / R)) =
      -C * (annulusArea2D r_w r_e - Δ ^ 2) ↔
    pss2DTranscendentalLHS r_w Δ r_e R = 0
  rw [show -C * (annulusArea2D r_w r_e - Δ ^ 2) = C * (-(annulusArea2D r_w r_e - Δ ^ 2)) by ring,
    mul_right_inj' hC]
  simp only [annulusArea2D_apply, pss2DTranscendentalLHS_apply]
  constructor
  · intro h
    have h0 : R ^ 2 - Real.pi * r_e ^ 2 + Real.pi * r_w ^ 2 +
        2 * r_e ^ 2 * Real.log (Δ / R) = 0 := by linarith
    calc
      -Real.pi + R ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 + 2 * Real.log (Δ / R)
          = (R ^ 2 - Real.pi * r_e ^ 2 + Real.pi * r_w ^ 2 +
              2 * r_e ^ 2 * Real.log (Δ / R)) / r_e ^ 2 := by
            field_simp [hre2]
            ring
      _ = 0 := by rw [h0, zero_div]
  · intro h
    have h0 : (R ^ 2 - Real.pi * r_e ^ 2 + Real.pi * r_w ^ 2 +
        2 * r_e ^ 2 * Real.log (Δ / R)) / r_e ^ 2 = 0 := by
      calc
        (R ^ 2 - Real.pi * r_e ^ 2 + Real.pi * r_w ^ 2 +
            2 * r_e ^ 2 * Real.log (Δ / R)) / r_e ^ 2
            = -Real.pi + R ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 +
                2 * Real.log (Δ / R) := by
              field_simp [hre2]
              ring
        _ = 0 := h
    have hnum : R ^ 2 - Real.pi * r_e ^ 2 + Real.pi * r_w ^ 2 +
        2 * r_e ^ 2 * Real.log (Δ / R) = 0 := (div_eq_zero_iff.mp h0).resolve_right hre2
    linarith

private lemma hasDerivAt_pss2DTranscendentalLHS_radius {r_w Δ r_e R : ℝ} (hΔ : 0 < Δ)
    (hre : r_e ≠ 0) (hR : 0 < R) :
    HasDerivAt (pss2DTranscendentalLHS r_w Δ r_e)
      (2 * (R ^ 2 - r_e ^ 2) / (R * r_e ^ 2)) R := by
  have hsq : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * R) R := by
    simpa using (hasDerivAt_pow 2 R)
  have hdiv : HasDerivAt (fun ρ : ℝ ↦ Δ / ρ) ((0 * R - Δ * 1) / R ^ 2) R :=
    HasDerivAt.div (hasDerivAt_const R Δ) (hasDerivAt_id R) hR.ne'
  have hlog : HasDerivAt (fun ρ : ℝ ↦ Real.log (Δ / ρ))
      (((0 * R - Δ * 1) / R ^ 2) / (Δ / R)) R :=
    hdiv.log (div_pos hΔ hR).ne'
  have hsum : HasDerivAt (pss2DTranscendentalLHS r_w Δ r_e)
      (2 * R / r_e ^ 2 + 2 * (((0 * R - Δ * 1) / R ^ 2) / (Δ / R))) R := by
    convert (((hsq.div_const (r_e ^ 2)).const_add (-Real.pi)).add_const
      (Real.pi * r_w ^ 2 / r_e ^ 2)).add (hlog.const_mul 2) using 1
    ext ρ
    simp only [pss2DTranscendentalLHS_apply, Pi.add_apply]
  refine hsum.congr_deriv ?_
  field_simp [hΔ.ne', hR.ne', hre]
  ring

private lemma continuousOn_pss2DTranscendentalLHS_radius (r_w Δ r_e : ℝ) (hΔ : 0 < Δ)
    (hre : r_e ≠ 0) :
    ContinuousOn (pss2DTranscendentalLHS r_w Δ r_e) (Set.Ioi 0) := by
  intro R hR
  exact (hasDerivAt_pss2DTranscendentalLHS_radius hΔ hre hR).continuousAt.continuousWithinAt

/-- For `0 < r_e` and `0 < Δ`, the function `R ↦ pss2DTranscendentalLHS r_w Δ r_e R` is
strictly antitone on `(0, r_e]` (since its derivative `2 * (R ^ 2 - r_e ^ 2) / (R * r_e ^ 2)` is
strictly negative on `(0, r_e)`). -/
theorem strictAntiOn_pss2DTranscendentalLHS_radius (r_w : ℝ) {Δ r_e : ℝ} (hΔ : 0 < Δ)
    (hre : 0 < r_e) :
    StrictAntiOn (pss2DTranscendentalLHS r_w Δ r_e) (Set.Ioc 0 r_e) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r_e) ?_ ?_
  · exact (continuousOn_pss2DTranscendentalLHS_radius r_w Δ r_e hΔ hre.ne').mono
      (fun R hR ↦ hR.1)
  · intro R hR
    rw [interior_Ioc] at hR
    rw [(hasDerivAt_pss2DTranscendentalLHS_radius hΔ hre.ne' hR.1).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (sq_lt_sq' (by linarith [hR.1]) hR.2)))
      (mul_pos hR.1 (sq_pos_of_pos hre))

private lemma classicalPeacemanRadius2D_lt_delta {Δ : ℝ} (hΔ : 0 < Δ) :
    classicalPeacemanRadius2D Δ < Δ := by
  rw [classicalPeacemanRadius2D_apply]
  have hexp : Real.exp (-Real.pi / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) two_pos)
  nlinarith

private lemma classicalPeacemanRadius2D_lt_re {r_w Δ r_e : ℝ} (hre : 0 < r_e)
    (hΔ : 0 < Δ) (hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2) :
    classicalPeacemanRadius2D Δ < r_e := by
  have hpi_lt : Real.pi < Real.exp Real.pi := by
    linarith [Real.add_one_le_exp Real.pi]
  have hΔ2 : Δ ^ 2 < Real.pi * r_e ^ 2 := by
    nlinarith [Real.pi_pos, sq_nonneg r_w]
  have hΔ2_exp : Δ ^ 2 < (r_e * Real.exp (Real.pi / 2)) ^ 2 := by
    calc
      Δ ^ 2 < Real.pi * r_e ^ 2 := hΔ2
      _ < Real.exp Real.pi * r_e ^ 2 := mul_lt_mul_of_pos_right hpi_lt (sq_pos_of_pos hre)
      _ = (r_e * Real.exp (Real.pi / 2)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  have hpos_rhs : 0 < r_e * Real.exp (Real.pi / 2) := mul_pos hre (Real.exp_pos _)
  have hΔ_lt : Δ < r_e * Real.exp (Real.pi / 2) := by
    nlinarith
  rw [classicalPeacemanRadius2D_apply]
  calc
    Δ * Real.exp (-Real.pi / 2) < (r_e * Real.exp (Real.pi / 2)) * Real.exp (-Real.pi / 2) :=
      mul_lt_mul_of_pos_right hΔ_lt (Real.exp_pos _)
    _ = r_e * (Real.exp (Real.pi / 2) * Real.exp (-Real.pi / 2)) := by ring
    _ = r_e := by
      rw [← Real.exp_add]
      ring_nf
      simp

private lemma pss2DTranscendentalLHS_classicalPeacemanRadius2D_pos {r_w Δ r_e : ℝ}
    (hrw : 0 < r_w) (hre : 0 < r_e) (hΔ : 0 < Δ) :
    0 < pss2DTranscendentalLHS r_w Δ r_e (classicalPeacemanRadius2D Δ) := by
  set R_star := classicalPeacemanRadius2D Δ
  have hR_star : 0 < R_star := classicalPeacemanRadius2D_pos hΔ
  have hdiv : Δ / R_star = Real.exp (Real.pi / 2) := by
    simp only [R_star, classicalPeacemanRadius2D_apply]
    rw [div_mul_eq_div_div, div_self hΔ.ne', one_div, ← Real.exp_neg]
    ring_nf
  rw [pss2DTranscendentalLHS_apply, hdiv, Real.log_exp]
  have hsimp : -Real.pi + R_star ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 +
      2 * (Real.pi / 2) = (R_star ^ 2 + Real.pi * r_w ^ 2) / r_e ^ 2 := by ring
  rw [hsimp]
  exact div_pos (add_pos (sq_pos_of_pos hR_star) (mul_pos Real.pi_pos (sq_pos_of_pos hrw)))
    (sq_pos_of_pos hre)

private lemma pss2DTranscendentalLHS_re_neg {r_w Δ r_e : ℝ} (hre : 0 < r_e) (hΔ : 0 < Δ)
    (hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2) :
    pss2DTranscendentalLHS r_w Δ r_e r_e < 0 := by
  have hre2 : 0 < r_e ^ 2 := sq_pos_of_pos hre
  have hu : 0 < (Δ / r_e) ^ 2 := sq_pos_of_pos (div_pos hΔ hre)
  have hlog : 2 * Real.log (Δ / r_e) ≤ (Δ / r_e) ^ 2 - 1 := by
    have hsq : Real.log ((Δ / r_e) ^ 2) = 2 * Real.log (Δ / r_e) := by
      rw [Real.log_pow]
      ring
    rw [← hsq]
    exact Real.log_le_sub_one_of_pos hu
  have hsum : (Δ / r_e) ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 < Real.pi := by
    rw [div_pow, ← add_div, div_lt_iff₀ hre2]
    exact hdom
  rw [pss2DTranscendentalLHS_apply, div_self hre2.ne']
  linarith

private lemma pss2DTranscendentalLHS_delta_neg {r_w Δ r_e : ℝ} (hre : 0 < r_e) (hΔ : 0 < Δ)
    (hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2) :
    pss2DTranscendentalLHS r_w Δ r_e Δ < 0 := by
  have hre2 : 0 < r_e ^ 2 := sq_pos_of_pos hre
  rw [pss2DTranscendentalLHS_apply, div_self hΔ.ne', Real.log_one, mul_zero, add_zero]
  have hsum : Δ ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 < Real.pi := by
    rw [← add_div, div_lt_iff₀ hre2]
    exact hdom
  linarith

/-- Theorem 6, part 1 (`\label{PSS-Radius}`): under the reservoir-block admissibility condition
`0 < r_w`, `0 < Δ`, and `Δ ^ 2 + π * r_w ^ 2 < π * r_e ^ 2`, there exists a unique radius
`R ∈ (0, r_e)` solving the exact 2-D PSS transcendental equation
`pss2DTranscendentalLHS r_w Δ r_e R = 0`; moreover `R ∈ (0, min r_e Δ)`. -/
theorem existsUnique_peacemanRadiusPSS2D {r_w Δ r_e : ℝ} (hrw : 0 < r_w) (hre : 0 < r_e)
    (hΔ : 0 < Δ) (hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2) :
    ∃! R : ℝ, R ∈ Set.Ioo 0 r_e ∧ pss2DTranscendentalLHS r_w Δ r_e R = 0 := by
  set R_lo := classicalPeacemanRadius2D Δ
  set R_hi := min r_e Δ
  have hR_lo_pos : 0 < R_lo := classicalPeacemanRadius2D_pos hΔ
  have hR_lo_lt_hi : R_lo < R_hi :=
    lt_min (classicalPeacemanRadius2D_lt_re hre hΔ hdom)
      (classicalPeacemanRadius2D_lt_delta hΔ)
  have hf_lo : 0 < pss2DTranscendentalLHS r_w Δ r_e R_lo :=
    pss2DTranscendentalLHS_classicalPeacemanRadius2D_pos hrw hre hΔ
  have hf_hi : pss2DTranscendentalLHS r_w Δ r_e R_hi < 0 := by
    rcases le_total r_e Δ with h | h
    · simp only [R_hi, min_eq_left h]
      exact pss2DTranscendentalLHS_re_neg hre hΔ hdom
    · simp only [R_hi, min_eq_right h]
      exact pss2DTranscendentalLHS_delta_neg hre hΔ hdom
  have hcont : ContinuousOn (pss2DTranscendentalLHS r_w Δ r_e) (Set.Icc R_lo R_hi) :=
    (continuousOn_pss2DTranscendentalLHS_radius r_w Δ r_e hΔ hre.ne').mono
      (fun R hR ↦ lt_of_lt_of_le hR_lo_pos hR.1)
  obtain ⟨R, hR_mem, hR_zero⟩ := intermediate_value_Icc' hR_lo_lt_hi.le hcont
    ⟨hf_hi.le, hf_lo.le⟩
  have hR_ne_hi : R ≠ R_hi := by
    intro h
    rw [h] at hR_zero
    linarith
  have hR_lt_hi : R < R_hi := lt_of_le_of_ne hR_mem.2 hR_ne_hi
  have hR_Ioo : R ∈ Set.Ioo 0 r_e :=
    ⟨lt_of_lt_of_le hR_lo_pos hR_mem.1, lt_of_lt_of_le hR_lt_hi (min_le_left _ _)⟩
  refine ⟨R, ⟨hR_Ioo, hR_zero⟩, ?_⟩
  rintro R' ⟨hR'_Ioo, hR'_zero⟩
  exact (strictAntiOn_pss2DTranscendentalLHS_radius r_w hΔ hre).injOn
    ⟨hR'_Ioo.1, hR'_Ioo.2.le⟩ ⟨hR_Ioo.1, hR_Ioo.2.le⟩ (hR'_zero.trans hR_zero.symm)

/-- The exact 2-D pseudo-steady-state Peaceman well-block radius `R_0^{PSS}(r_e, Δ)`, defined
canonically via `sInf` as the unique root in `(0, r_e]` of
`pss2DTranscendentalLHS r_w Δ r_e R = 0`. -/
@[expose] def peacemanRadiusPSS2D (r_w Δ r_e : ℝ) : ℝ :=
  sInf {R : ℝ | 0 < R ∧ R ≤ r_e ∧ pss2DTranscendentalLHS r_w Δ r_e R ≤ 0}

/-- Function-level unfolding of `peacemanRadiusPSS2D`. -/
theorem peacemanRadiusPSS2D_def :
    peacemanRadiusPSS2D = fun r_w Δ r_e ↦
      sInf {R : ℝ | 0 < R ∧ R ≤ r_e ∧ pss2DTranscendentalLHS r_w Δ r_e R ≤ 0} :=
  rfl

/-- Any root `R ∈ (0, r_e]` of `pss2DTranscendentalLHS r_w Δ r_e R = 0` coincides with
`peacemanRadiusPSS2D r_w Δ r_e`. -/
theorem peacemanRadiusPSS2D_eq_of_mem_Ioc {r_w Δ r_e R : ℝ} (hΔ : 0 < Δ) (hre : 0 < r_e)
    (hR : R ∈ Set.Ioc 0 r_e) (hzero : pss2DTranscendentalLHS r_w Δ r_e R = 0) :
    peacemanRadiusPSS2D r_w Δ r_e = R := by
  set S := {ρ : ℝ | 0 < ρ ∧ ρ ≤ r_e ∧ pss2DTranscendentalLHS r_w Δ r_e ρ ≤ 0}
  have hR_mem : R ∈ S := ⟨hR.1, hR.2, hzero.le⟩
  have hanti := strictAntiOn_pss2DTranscendentalLHS_radius r_w hΔ hre
  refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hR_mem) (le_csInf ⟨R, hR_mem⟩ ?_)
  intro ρ hρ
  by_contra hlt
  push Not at hlt
  have hgt := hanti ⟨hρ.1, hρ.2.1⟩ hR hlt
  linarith [hρ.2.2]

/-- Characterization of `peacemanRadiusPSS2D r_w Δ r_e`: for `0 < r_w`, `0 < r_e`, `0 < Δ`, and
`Δ ^ 2 + π * r_w ^ 2 < π * r_e ^ 2`, `R_0 = peacemanRadiusPSS2D r_w Δ r_e` satisfies
`0 < R_0 < r_e`, `R_0 < Δ`, and `pss2DTranscendentalLHS r_w Δ r_e R_0 = 0`. -/
theorem peacemanRadiusPSS2D_spec {r_w Δ r_e : ℝ} (hrw : 0 < r_w) (hre : 0 < r_e) (hΔ : 0 < Δ)
    (hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2) :
    0 < peacemanRadiusPSS2D r_w Δ r_e ∧
      peacemanRadiusPSS2D r_w Δ r_e < r_e ∧
      peacemanRadiusPSS2D r_w Δ r_e < Δ ∧
      pss2DTranscendentalLHS r_w Δ r_e (peacemanRadiusPSS2D r_w Δ r_e) = 0 := by
  obtain ⟨R, ⟨hR_Ioo, hR_zero⟩, _⟩ := existsUnique_peacemanRadiusPSS2D hrw hre hΔ hdom
  have heq : peacemanRadiusPSS2D r_w Δ r_e = R :=
    peacemanRadiusPSS2D_eq_of_mem_Ioc hΔ hre ⟨hR_Ioo.1, hR_Ioo.2.le⟩ hR_zero
  rw [heq]
  have hR_lt_Δ : R < Δ := by
    by_contra hle
    push Not at hle
    have hΔ_le : Δ ≤ r_e := hle.trans hR_Ioo.2.le
    have hanti := strictAntiOn_pss2DTranscendentalLHS_radius r_w hΔ hre
    have hneg := pss2DTranscendentalLHS_delta_neg hre hΔ hdom
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hanti ⟨hΔ, hΔ_le⟩ ⟨hR_Ioo.1, hR_Ioo.2.le⟩ hlt
      linarith
  exact ⟨hR_Ioo.1, hR_Ioo.2, hR_lt_Δ, hR_zero⟩

/-- Theorem 6, part 2 (`\label{PSS-Radius}`): as the exterior reservoir radius `r_e → ∞`, the
2-D PSS Peaceman radius `peacemanRadiusPSS2D r_w Δ r_e` converges to the classical steady-state
Peaceman radius `classicalPeacemanRadius2D Δ = Δ * exp (-π / 2)`. -/
theorem tendsto_peacemanRadiusPSS2D_atTop {r_w Δ : ℝ} (hrw : 0 < r_w) (hΔ : 0 < Δ) :
    Filter.Tendsto (peacemanRadiusPSS2D r_w Δ) Filter.atTop
      (nhds (classicalPeacemanRadius2D Δ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R_star := classicalPeacemanRadius2D Δ
  have hR_star_pos : 0 < R_star := classicalPeacemanRadius2D_pos hΔ
  have htend0 : Filter.Tendsto (fun n : ℕ ↦ R_star * Real.exp (1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds R_star) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [R_star] using
      (Filter.Tendsto.const_mul R_star ((Real.continuous_exp.tendsto 0).comp hinv))
  rw [Metric.tendsto_atTop] at htend0
  obtain ⟨N, hN⟩ := htend0 ε hε
  set δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set R_hi : ℝ := R_star * Real.exp δ
  have hR_star_lt_hi : R_star < R_hi := by
    have hexp1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
    nlinarith
  have hhi_sub : R_hi - R_star < ε := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hR_star_lt_hi)] at hdist
    exact hdist
  set B1 : ℝ := Real.sqrt ((Δ ^ 2 + Real.pi * r_w ^ 2) / Real.pi) + 1
  set B2 : ℝ := R_hi + 1
  set B3 : ℝ := Real.sqrt ((R_hi ^ 2 + Real.pi * r_w ^ 2) / (2 * δ)) + 1
  refine ⟨max B1 (max B2 B3), fun r_e hr_e ↦ ?_⟩
  have hB1 : B1 ≤ r_e := (le_max_left _ _).trans hr_e
  have hB2 : B2 ≤ r_e := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_e
  have hB3 : B3 ≤ r_e := ((le_max_right _ _).trans (le_max_right _ _)).trans hr_e
  have hR_hi_lt_re : R_hi < r_e := by linarith
  have hre : 0 < r_e := (hR_star_pos.trans hR_star_lt_hi).trans hR_hi_lt_re
  have hre2 : 0 < r_e ^ 2 := sq_pos_of_pos hre
  have hdom : Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2 := by
    have hpos : 0 ≤ (Δ ^ 2 + Real.pi * r_w ^ 2) / Real.pi := by positivity
    have hlt : Real.sqrt ((Δ ^ 2 + Real.pi * r_w ^ 2) / Real.pi) < r_e := by linarith
    have hsq : (Δ ^ 2 + Real.pi * r_w ^ 2) / Real.pi < r_e ^ 2 := by
      rw [← Real.sq_sqrt hpos]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg ((Δ ^ 2 + Real.pi * r_w ^ 2) / Real.pi)]) hlt
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hsq
    linarith
  have hsmall : (R_hi ^ 2 + Real.pi * r_w ^ 2) / r_e ^ 2 < 2 * δ := by
    have hpos : 0 ≤ (R_hi ^ 2 + Real.pi * r_w ^ 2) / (2 * δ) := by positivity
    have hlt : Real.sqrt ((R_hi ^ 2 + Real.pi * r_w ^ 2) / (2 * δ)) < r_e := by linarith
    have hsq : (R_hi ^ 2 + Real.pi * r_w ^ 2) / (2 * δ) < r_e ^ 2 := by
      rw [← Real.sq_sqrt hpos]
      exact sq_lt_sq'
        (by linarith [Real.sqrt_nonneg ((R_hi ^ 2 + Real.pi * r_w ^ 2) / (2 * δ))]) hlt
    rw [div_lt_iff₀ hre2]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hsq
    linarith
  obtain ⟨hR_pos, hR_lt_re, _, hR_zero⟩ := peacemanRadiusPSS2D_spec hrw hre hΔ hdom
  set R := peacemanRadiusPSS2D r_w Δ r_e
  have hanti := strictAntiOn_pss2DTranscendentalLHS_radius r_w hΔ hre
  have hR_star_lt_re : R_star < r_e := hR_star_lt_hi.trans hR_hi_lt_re
  have hf_lo : 0 < pss2DTranscendentalLHS r_w Δ r_e R_star :=
    pss2DTranscendentalLHS_classicalPeacemanRadius2D_pos hrw hre hΔ
  have hf_hi : pss2DTranscendentalLHS r_w Δ r_e R_hi < 0 := by
    have hdiv : Δ / R_hi = Real.exp (Real.pi / 2 - δ) := by
      simp only [R_hi, R_star, classicalPeacemanRadius2D_apply]
      rw [div_mul_eq_div_div, div_mul_eq_div_div, div_self hΔ.ne', one_div,
        div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      ring_nf
    rw [pss2DTranscendentalLHS_apply, hdiv, Real.log_exp]
    have hsimp : -Real.pi + R_hi ^ 2 / r_e ^ 2 + Real.pi * r_w ^ 2 / r_e ^ 2 +
        2 * (Real.pi / 2 - δ) = (R_hi ^ 2 + Real.pi * r_w ^ 2) / r_e ^ 2 - 2 * δ := by ring
    rw [hsimp]
    linarith
  have hR_star_lt_R : R_star < R := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hR_zero
      linarith
    · have := hanti ⟨hR_pos, hR_lt_re.le⟩ ⟨hR_star_pos, hR_star_lt_re.le⟩ hlt
      linarith
  have hR_lt_hi : R < R_hi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hR_zero
      linarith
    · have := hanti ⟨hR_star_pos.trans hR_star_lt_hi, hR_hi_lt_re.le⟩ ⟨hR_pos, hR_lt_re.le⟩ hlt
      linarith
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hR_star_lt_R)]
  linarith

/-- Theorem 7 (`\label{PSS-mon-radial-case}`): on the admissible domain
`{r_e : ℝ | r_w < r_e ∧ Δ ^ 2 + π * r_w ^ 2 < π * r_e ^ 2}`, the 2-D PSS Peaceman radius
`r_e ↦ peacemanRadiusPSS2D r_w Δ r_e` is strictly decreasing (`r_1 < r_2 → R_0(r_2) < R_0(r_1)`). -/
theorem strictAntiOn_peacemanRadiusPSS2D {r_w Δ : ℝ} (hrw : 0 < r_w) (hΔ : 0 < Δ) :
    StrictAntiOn (peacemanRadiusPSS2D r_w Δ)
      {r_e : ℝ | r_w < r_e ∧ Δ ^ 2 + Real.pi * r_w ^ 2 < Real.pi * r_e ^ 2} := by
  intro r_1 hr1 r_2 hr2 hlt
  have hr1_pos : 0 < r_1 := hrw.trans hr1.1
  have hr2_pos : 0 < r_2 := hrw.trans hr2.1
  obtain ⟨hR1_pos, hR1_lt_r1, _, hR1_zero⟩ := peacemanRadiusPSS2D_spec hrw hr1_pos hΔ hr1.2
  obtain ⟨hR2_pos, hR2_lt_r2, _, hR2_zero⟩ := peacemanRadiusPSS2D_spec hrw hr2_pos hΔ hr2.2
  set R_1 := peacemanRadiusPSS2D r_w Δ r_1
  set R_2 := peacemanRadiusPSS2D r_w Δ r_2
  have hR1_lt_r2 : R_1 < r_2 := hR1_lt_r1.trans hlt
  have hdiff : pss2DTranscendentalLHS r_w Δ r_2 R_1 - pss2DTranscendentalLHS r_w Δ r_1 R_1 =
      (R_1 ^ 2 + Real.pi * r_w ^ 2) * (1 / r_2 ^ 2 - 1 / r_1 ^ 2) := by
    simp only [pss2DTranscendentalLHS_apply]
    ring
  have hinv_lt : 1 / r_2 ^ 2 < 1 / r_1 ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hr1_pos) (sq_lt_sq' (by linarith) hlt)
  have hf_lt : pss2DTranscendentalLHS r_w Δ r_2 R_1 < pss2DTranscendentalLHS r_w Δ r_2 R_2 := by
    have hpos : 0 < R_1 ^ 2 + Real.pi * r_w ^ 2 :=
      add_pos (sq_pos_of_pos hR1_pos) (mul_pos Real.pi_pos (sq_pos_of_pos hrw))
    have hneg : (R_1 ^ 2 + Real.pi * r_w ^ 2) * (1 / r_2 ^ 2 - 1 / r_1 ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hinv_lt)
    linarith
  have hanti := strictAntiOn_pss2DTranscendentalLHS_radius r_w hΔ hr2_pos
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [heq] at hf_lt
    exact lt_irrefl _ hf_lt
  · have := hanti ⟨hR1_pos, hR1_lt_r2.le⟩ ⟨hR2_pos, hR2_lt_r2.le⟩ hgt
    linarith

/-- Implicit differentiation identity (`\eqref{expl-der-pss-rad}`) for any differentiable branch
`R : ℝ → ℝ` solving `pss2DTranscendentalLHS r_w Δ ρ (R ρ) = 0` near `r_e`:
`2 * (r_e ^ 2 - (R r_e) ^ 2) / (R r_e * r_e ^ 2) * dR =
-2 * ((R r_e) ^ 2 / r_e ^ 3 + π * r_w ^ 2 / r_e ^ 3)`,
so `dR < 0` whenever `R r_e < r_e`. -/
theorem pss2D_implicit_deriv_identity {r_w Δ r_e dR : ℝ} {R : ℝ → ℝ} (hΔ : 0 < Δ)
    (hre : 0 < r_e) (hR_pos : 0 < R r_e) (hR_deriv : HasDerivAt R dR r_e)
    (hroot : ∀ᶠ ρ in nhds r_e, pss2DTranscendentalLHS r_w Δ ρ (R ρ) = 0) :
    2 * (r_e ^ 2 - (R r_e) ^ 2) / (R r_e * r_e ^ 2) * dR =
      -2 * ((R r_e) ^ 2 / r_e ^ 3 + Real.pi * r_w ^ 2 / r_e ^ 3) := by
  have hR_sq : HasDerivAt (fun ρ ↦ (R ρ) ^ 2) (2 * R r_e * dR) r_e := by
    convert hR_deriv.pow 2 using 1
    ring
  have hre_sq : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r_e) r_e := by
    simpa using (hasDerivAt_pow 2 r_e)
  have hre2_ne : r_e ^ 2 ≠ 0 := pow_ne_zero 2 hre.ne'
  have hterm1 : HasDerivAt (fun ρ ↦ (R ρ) ^ 2 / ρ ^ 2)
      ((2 * R r_e * dR * r_e ^ 2 - (R r_e) ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2) r_e :=
    hR_sq.div hre_sq hre2_ne
  have hterm2 : HasDerivAt (fun ρ ↦ Real.pi * r_w ^ 2 / ρ ^ 2)
      ((0 * r_e ^ 2 - Real.pi * r_w ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2) r_e :=
    HasDerivAt.div (hasDerivAt_const r_e (Real.pi * r_w ^ 2)) hre_sq hre2_ne
  have hdiv : HasDerivAt (fun ρ ↦ Δ / R ρ) ((0 * R r_e - Δ * dR) / (R r_e) ^ 2) r_e :=
    HasDerivAt.div (hasDerivAt_const r_e Δ) hR_deriv hR_pos.ne'
  have hlog : HasDerivAt (fun ρ ↦ Real.log (Δ / R ρ))
      (((0 * R r_e - Δ * dR) / (R r_e) ^ 2) / (Δ / R r_e)) r_e :=
    hdiv.log (div_pos hΔ hR_pos).ne'
  have htot : HasDerivAt (fun ρ ↦ pss2DTranscendentalLHS r_w Δ ρ (R ρ))
      ((2 * R r_e * dR * r_e ^ 2 - (R r_e) ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2 +
        ((0 * r_e ^ 2 - Real.pi * r_w ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2) +
        2 * (((0 * R r_e - Δ * dR) / (R r_e) ^ 2) / (Δ / R r_e))) r_e := by
    convert ((hterm1.const_add (-Real.pi)).add hterm2).add (hlog.const_mul 2) using 1
    ext ρ
    simp only [pss2DTranscendentalLHS_apply, Pi.add_apply]
  have hzero_deriv :
      (2 * R r_e * dR * r_e ^ 2 - (R r_e) ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2 +
        ((0 * r_e ^ 2 - Real.pi * r_w ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2) +
        2 * (((0 * R r_e - Δ * dR) / (R r_e) ^ 2) / (Δ / R r_e)) = 0 := by
    rw [← htot.deriv, Filter.EventuallyEq.deriv_eq hroot, deriv_const]
  have hre_ne : r_e ≠ 0 := hre.ne'
  have hR_ne : R r_e ≠ 0 := hR_pos.ne'
  have hΔ_ne : Δ ≠ 0 := hΔ.ne'
  have hrew : (2 * R r_e * dR * r_e ^ 2 - (R r_e) ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2 +
      ((0 * r_e ^ 2 - Real.pi * r_w ^ 2 * (2 * r_e)) / (r_e ^ 2) ^ 2) +
      2 * (((0 * R r_e - Δ * dR) / (R r_e) ^ 2) / (Δ / R r_e)) =
      -(2 * (r_e ^ 2 - (R r_e) ^ 2) / (R r_e * r_e ^ 2) * dR) +
        (-2 * ((R r_e) ^ 2 / r_e ^ 3 + Real.pi * r_w ^ 2 / r_e ^ 3)) := by
    field_simp [hre_ne, hR_ne, hΔ_ne]
    ring
  linarith

end

end Papers.arxiv_2309_05372
