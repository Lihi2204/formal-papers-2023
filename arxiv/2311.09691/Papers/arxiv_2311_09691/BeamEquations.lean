module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v1, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CantileverExt
public import Papers.arxiv_2311_09691.RigidCarrierDynamics
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Euler--Bernoulli Cantilever Boom Equations and Stabilizing Feedback Control

Variational derivation of the transverse Euler--Bernoulli equations of motion for the flexible
cantilever boom in the rotating body coordinate system (BCS), second-order truncation for small
beam oscillations and angular rates, energy-like Lyapunov functional $\mathcal{V}$, feedback
functionals $(\gamma_1, \gamma_2, \gamma_3)$, state-feedback torque law $(u_1, u_2, u_3)$, and
closed-loop dissipation identity $\dot{\mathcal{V}} = -\nu_1 \gamma_1^2 - \nu_2 \gamma_2^2 -
\nu_3 \gamma_3^2 \le 0$.

## Main declarations

* `Papers.arxiv_2311_09691.boomPosVec`, `Papers.arxiv_2311_09691.boomVelVec`: deformed boom
  centerline position `(w₁, w₂, ζ + ℓ₀)` and relative velocity `(v₁, v₂, 0)` in BCS.
* `Papers.arxiv_2311_09691.beamKineticEnergy`, `Papers.arxiv_2311_09691.beamPotentialEnergy`,
  `Papers.arxiv_2311_09691.beamLagrangian`: kinetic energy $K$, bending potential energy $U$,
  and Lagrangian $L = K - U$ on $H^2(0, \ell) \times L^2(0, \ell)$, with integral representations
  and fourth-order cantilever integration by parts (`beamPotentialVariation_eq_fourthDeriv`).
* `Papers.arxiv_2311_09691.eulerInertialForcePerMass`,
  `Papers.arxiv_2311_09691.coriolisInertialForcePerMass`,
  `Papers.arxiv_2311_09691.centrifugalInertialForcePerMass`,
  `Papers.arxiv_2311_09691.totalInertialForcePerMass`: Euler, Coriolis, and centrifugal
  inertial forces per unit linear mass $\rho A \, d\zeta$ and their transverse BCS components.
* `Papers.arxiv_2311_09691.truncatedBeamAccRHS₁`,
  `Papers.arxiv_2311_09691.truncatedBeamAccRHS₂`: second-order truncated beam acceleration
  right-hand sides in $L^2(0, \ell)$ on the cantilever domain $H^4_{\mathrm{cant}}(0, \ell)$.
* `Papers.arxiv_2311_09691.beamLyapunov`, `Papers.arxiv_2311_09691.gamma1`,
  `Papers.arxiv_2311_09691.gamma2`, `Papers.arxiv_2311_09691.gamma3`,
  `Papers.arxiv_2311_09691.beamLyapunovDeriv_eq`,
  `Papers.arxiv_2311_09691.feedbackControl`,
  `Papers.arxiv_2311_09691.eulerSysRHS_feedbackControl`,
  `Papers.arxiv_2311_09691.closedLoop_beamLyapunovDeriv_eq`,
  `Papers.arxiv_2311_09691.closedLoop_beamLyapunovDeriv_nonpos`: Lyapunov candidate
  $\mathcal{V}$, feedback functionals, derivative identity along truncated trajectories, feedback
  control law, closed-loop Euler simplification, and negative-semidefinite dissipation bound.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v1`):
  * Section `\ref{sec_model}`, Dynamics of the flexible boom and Truncated system:
    `Papers.arxiv_2311_09691.boomPosVec`,
    `Papers.arxiv_2311_09691.boomVelVec`,
    `Papers.arxiv_2311_09691.beamKineticEnergy`,
    `Papers.arxiv_2311_09691.beamPotentialEnergy`,
    `Papers.arxiv_2311_09691.beamPotentialVariation_eq_fourthDeriv`,
    `Papers.arxiv_2311_09691.totalInertialForcePerMass`,
    `Papers.arxiv_2311_09691.truncatedBeamAccRHS₁`,
    `Papers.arxiv_2311_09691.truncatedBeamAccRHS₂`.
  * Section `\ref{sec_control}`, Stabilizing control design:
    `Papers.arxiv_2311_09691.beamLyapunov`,
    `Papers.arxiv_2311_09691.gamma1`,
    `Papers.arxiv_2311_09691.gamma2`,
    `Papers.arxiv_2311_09691.gamma3`,
    `Papers.arxiv_2311_09691.beamLyapunovDeriv_eq`,
    `Papers.arxiv_2311_09691.feedbackControl`,
    `Papers.arxiv_2311_09691.eulerSysRHS_feedbackControl`,
    `Papers.arxiv_2311_09691.closedLoop_beamLyapunovDeriv_eq`,
    `Papers.arxiv_2311_09691.closedLoop_beamLyapunovDeriv_nonpos`.

## Formalization Notes

* `satellite.tex` (`arXiv:2311.09691v1`, line 182,
  `\eqref{eq:ext_forces2}`): the second line of `\eqref{eq:ext_forces2}` prints
  `-(\dot\omega_3 - \omega_1\omega_2) w_1` instead of `-(\dot\omega_3 + \omega_1\omega_2) w_1`
  (which appears accurately in `\eqref{eq:BeamEq}` on line 189); the degree-3 term
  $\omega_1\omega_2 w_1$ drops out in the second-order truncation `\eqref{eq:BeamEq_q}`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set Sobolev TauCeti
open scoped InnerProductSpace

namespace Papers.arxiv_2311_09691

/-! ### 1. Deformed boom geometry, energies, and cantilever variational identity -/

/-- Radius vector `w(ζ, t) = w₁ e₁ + w₂ e₂ + (ζ + ℓ₀) e₃` of a deformed beam centerline point in
the body coordinate system (BCS). -/
def boomPosVec (P : SatelliteParams) (w₁ w₂ ζ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![w₁, w₂, ζ + P.ℓ₀]

/-- Explicit definition of `boomPosVec`. -/
theorem boomPosVec_def (P : SatelliteParams) (w₁ w₂ ζ : ℝ) :
    boomPosVec P w₁ w₂ ζ = WithLp.toLp 2 ![w₁, w₂, ζ + P.ℓ₀] := by
  rfl

@[simp]
theorem boomPosVec_apply_zero (P : SatelliteParams) (w₁ w₂ ζ : ℝ) :
    boomPosVec P w₁ w₂ ζ 0 = w₁ := by
  rfl

@[simp]
theorem boomPosVec_apply_one (P : SatelliteParams) (w₁ w₂ ζ : ℝ) :
    boomPosVec P w₁ w₂ ζ 1 = w₂ := by
  rfl

@[simp]
theorem boomPosVec_apply_two (P : SatelliteParams) (w₁ w₂ ζ : ℝ) :
    boomPosVec P w₁ w₂ ζ 2 = ζ + P.ℓ₀ := by
  rfl

/-- Relative velocity vector `ẇ(ζ, t) = v₁ e₁ + v₂ e₂` of a beam element in BCS. -/
def boomVelVec (v₁ v₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v₁, v₂, 0]

/-- Explicit definition of `boomVelVec`. -/
theorem boomVelVec_def (v₁ v₂ : ℝ) :
    boomVelVec v₁ v₂ = WithLp.toLp 2 ![v₁, v₂, 0] := by
  rfl

@[simp]
theorem boomVelVec_apply_zero (v₁ v₂ : ℝ) :
    boomVelVec v₁ v₂ 0 = v₁ := by
  rfl

@[simp]
theorem boomVelVec_apply_one (v₁ v₂ : ℝ) :
    boomVelVec v₁ v₂ 1 = v₂ := by
  rfl

@[simp]
theorem boomVelVec_apply_two (v₁ v₂ : ℝ) :
    boomVelVec v₁ v₂ 2 = 0 := by
  rfl

private lemma norm_sq_Lp_eq_setIntegral {ℓ : ℝ} (f : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    ‖f‖ ^ 2 = ∫ ζ in Ioo 0 ℓ, (f : ℝ → ℝ) ζ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine setIntegral_congr_ae measurableSet_Ioo (Filter.Eventually.of_forall fun ζ _ ↦ ?_)
  simp [sq]

/-- Kinetic energy `K = (1 / 2) ∫₀^ℓ ρ A (v₁² + v₂²) dζ` of the flexible boom. -/
def beamKineticEnergy (P : SatelliteParams) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  (1 / 2) * P.ρA * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)

/-- Integral formula for `beamKineticEnergy`. -/
theorem beamKineticEnergy_eq_integral (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamKineticEnergy P hℓ v₁ v₂ =
      (1 / 2) * ∫ ζ in Ioo 0 ℓ, P.ρA * ((v₁ : ℝ → ℝ) ζ ^ 2 + (v₂ : ℝ → ℝ) ζ ^ 2) := by
  dsimp [beamKineticEnergy]
  rw [norm_sq_Lp_eq_setIntegral v₁, norm_sq_Lp_eq_setIntegral v₂,
    ← integral_add ((Lp.memLp v₁).integrable_sq) ((Lp.memLp v₂).integrable_sq),
    ← integral_const_mul, ← integral_const_mul (1 / 2 : ℝ)]
  refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all (volume : Measure ℝ) fun ζ _ ↦ ?_)
  ring

/-- Bending potential energy `U = (1 / 2) ∫₀^ℓ E I ((w₁'')² + (w₂'')²) dζ` of the boom. -/
def beamPotentialEnergy (P : SatelliteParams) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) : ℝ :=
  (1 / 2) * P.EI * (‖secondDerivLp 0 ℓ 2 w₁‖ ^ 2 + ‖secondDerivLp 0 ℓ 2 w₂‖ ^ 2)

/-- Integral formula for `beamPotentialEnergy`. -/
theorem beamPotentialEnergy_eq_integral (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    beamPotentialEnergy P hℓ w₁ w₂ =
      (1 / 2) * ∫ ζ in Ioo 0 ℓ,
        P.EI * ((secondDerivLp 0 ℓ 2 w₁ : ℝ → ℝ) ζ ^ 2 +
          (secondDerivLp 0 ℓ 2 w₂ : ℝ → ℝ) ζ ^ 2) := by
  dsimp [beamPotentialEnergy]
  rw [norm_sq_Lp_eq_setIntegral (secondDerivLp 0 ℓ 2 w₁),
    norm_sq_Lp_eq_setIntegral (secondDerivLp 0 ℓ 2 w₂),
    ← integral_add ((Lp.memLp _).integrable_sq) ((Lp.memLp _).integrable_sq),
    ← integral_const_mul, ← integral_const_mul (1 / 2 : ℝ)]
  refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all (volume : Measure ℝ) fun ζ _ ↦ ?_)
  ring

/-- Beam Lagrangian `L = K - U`. -/
def beamLagrangian (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  beamKineticEnergy P hℓ v₁ v₂ - beamPotentialEnergy P hℓ w₁ w₂

/-- Spatial variation identity from Hamilton's principle (`\eqref{eq:var_Lagrangian}`): for any
cantilever-regular deflections `w₁, w₂ ∈ H^4_cant(0, ℓ)` and admissible clamped variations
`δw₁, δw₂ ∈ H^2_cl(0, ℓ)`,
`E I (⟨w₁'', δw₁''⟩_{L²} + ⟨w₂'', δw₂''⟩_{L²}) =`
`⟨E I w₁^{(4)}, δw₁⟩_{L²} + ⟨E I w₂^{(4)}, δw₂⟩_{L²}`. -/
theorem beamPotentialVariation_eq_fourthDeriv (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : cantileverH4Submodule hℓ) (δw₁ δw₂ : clampedH2Submodule hℓ) :
    P.EI * (inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₁).1)
        (secondDerivLp 0 ℓ 2 δw₁.1) +
      inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₂).1)
        (secondDerivLp 0 ℓ 2 δw₂.1)) =
      inner ℝ (P.EI • fourthDerivLp 0 ℓ 2 w₁.1) (Wkp.value 2 δw₁.1) +
        inner ℝ (P.EI • fourthDerivLp 0 ℓ 2 w₂.1) (Wkp.value 2 δw₂.1) := by
  rw [← inner_fourthDerivLp_eq hℓ w₁ δw₁, ← inner_fourthDerivLp_eq hℓ w₂ δw₂,
    inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial, mul_add]

/-! ### 2. Inertial forces in BCS and truncated beam PDE -/

/-- Euler inertial force per unit linear mass `(1 / (ρ A dζ)) F₁ = -ω̇ × w`. -/
def eulerInertialForcePerMass (ωDot w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -crossVec3 ωDot w

/-- Coriolis inertial force per unit linear mass `(1 / (ρ A dζ)) F₂ = -2 ω × ẇ`. -/
def coriolisInertialForcePerMass (ω wDot : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(2 : ℝ) • crossVec3 ω wDot

/-- Centrifugal inertial force per unit linear mass
`(1 / (ρ A dζ)) F₃ = -(ω · w) ω + (ω · ω) w`. -/
def centrifugalInertialForcePerMass (ω w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-inner ℝ ω w) • ω + (inner ℝ ω ω) • w

/-- Total inertial force per unit linear mass `(1 / (ρ A dζ)) F = (F₁ + F₂ + F₃) / (ρ A dζ)`. -/
def totalInertialForcePerMass (ω ωDot w wDot : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  eulerInertialForcePerMass ωDot w + coriolisInertialForcePerMass ω wDot +
    centrifugalInertialForcePerMass ω w

private lemma inner_fin3_expand (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-- First transverse BCS component of the total inertial force per unit linear mass. -/
theorem totalInertialForcePerMass_apply_zero (P : SatelliteParams)
    (ω ωDot : EuclideanSpace ℝ (Fin 3)) (w₁ w₂ v₁ v₂ ζ : ℝ) :
    totalInertialForcePerMass ω ωDot (boomPosVec P w₁ w₂ ζ) (boomVelVec v₁ v₂) 0 =
      (ω 1 ^ 2 + ω 2 ^ 2) * w₁ + (ωDot 2 - ω 0 * ω 1) * w₂ -
        (ωDot 1 + ω 0 * ω 2) * (ζ + P.ℓ₀) + 2 * ω 2 * v₂ := by
  simp only [totalInertialForcePerMass, eulerInertialForcePerMass, coriolisInertialForcePerMass,
    centrifugalInertialForcePerMass, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, crossVec3_apply_zero, boomPosVec_apply_zero, boomPosVec_apply_one,
    boomPosVec_apply_two, boomVelVec_apply_one, boomVelVec_apply_two,
    inner_fin3_expand]
  ring

/-- Second transverse BCS component of the total inertial force per unit linear mass. -/
theorem totalInertialForcePerMass_apply_one (P : SatelliteParams)
    (ω ωDot : EuclideanSpace ℝ (Fin 3)) (w₁ w₂ v₁ v₂ ζ : ℝ) :
    totalInertialForcePerMass ω ωDot (boomPosVec P w₁ w₂ ζ) (boomVelVec v₁ v₂) 1 =
      (ω 0 ^ 2 + ω 2 ^ 2) * w₂ - (ωDot 2 + ω 0 * ω 1) * w₁ +
        (ωDot 0 - ω 1 * ω 2) * (ζ + P.ℓ₀) - 2 * ω 2 * v₁ := by
  simp only [totalInertialForcePerMass, eulerInertialForcePerMass, coriolisInertialForcePerMass,
    centrifugalInertialForcePerMass, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, crossVec3_apply_one, boomPosVec_apply_zero, boomPosVec_apply_one,
    boomPosVec_apply_two, boomVelVec_apply_zero, boomVelVec_apply_two,
    inner_fin3_expand]
  ring

/-- Shifted spatial coordinate function `ζ ↦ ζ + ℓ₀` (`\xx` in `Macro.tex`) embedded in
`L^2(0, ℓ)`. -/
def coordLp (P : SatelliteParams) {ℓ : ℝ} (_hℓ : 0 < ℓ) :
    Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) :=
  MemLp.toLp (fun ζ : ℝ ↦ ζ + P.ℓ₀)
    (ContinuousOn.memLp_restrict_of_subset_isCompact
      ((continuousOn_id.add continuousOn_const :
        ContinuousOn (fun ζ : ℝ ↦ ζ + P.ℓ₀) (Icc 0 ℓ)))
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)

/-- Almost-everywhere pointwise value of `coordLp P hℓ` on `(0, ℓ)`. -/
theorem coordLp_ae (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (coordLp P hℓ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 ℓ)] fun ζ : ℝ ↦ ζ + P.ℓ₀ :=
  MemLp.coeFn_toLp _

/-- Second-order truncated acceleration right-hand side for `ẅ₁` (`\eqref{eq:BeamEq_q}`):
`-(E I / (ρ A)) w₁^{(4)} + ω̇₃ w₂ - (ω̇₂ + ω₁ ω₃) (ζ + ℓ₀) + 2 ω₃ v₂`. -/
def truncatedBeamAccRHS₁ (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ : cantileverH4Submodule hℓ) (w₂ : clampedH2Submodule hℓ)
    (v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) :=
  -(P.EI / P.ρA) • fourthDerivLp 0 ℓ 2 w₁.1 +
    ωDot 2 • Wkp.value 2 w₂.1 -
    (ωDot 1 + ω 0 * ω 2) • coordLp P hℓ +
    (2 * ω 2) • v₂

/-- Second-order truncated acceleration right-hand side for `ẅ₂` (`\eqref{eq:BeamEq_q}`):
`-(E I / (ρ A)) w₂^{(4)} - ω̇₃ w₁ + (ω̇₁ - ω₂ ω₃) (ζ + ℓ₀) - 2 ω₃ v₁`. -/
def truncatedBeamAccRHS₂ (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₂ : cantileverH4Submodule hℓ) (w₁ : clampedH2Submodule hℓ)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)) :=
  -(P.EI / P.ρA) • fourthDerivLp 0 ℓ 2 w₂.1 -
    ωDot 2 • Wkp.value 2 w₁.1 +
    (ωDot 0 - ω 1 * ω 2) • coordLp P hℓ -
    (2 * ω 2) • v₁

/-! ### 3. Lyapunov functional `V`, feedback functionals `γ_i`, and control law -/

/-- Energy-like Lyapunov functional candidate (`\eqref{eq:E}`):
`V(w₁, v₁, w₂, v₂) = (1 / 2) ∫₀^ℓ (v₁² + v₂² + (E I / (ρ A)) ((w₁'')² + (w₂'')²)) dζ`. -/
def beamLyapunov (P : SatelliteParams) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  (1 / 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 +
    (P.EI / P.ρA) * (‖secondDerivLp 0 ℓ 2 w₁‖ ^ 2 + ‖secondDerivLp 0 ℓ 2 w₂‖ ^ 2))

/-- Explicit norm expansion of `beamLyapunov`. -/
theorem beamLyapunov_def (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamLyapunov P hℓ w₁ w₂ v₁ v₂ =
      (1 / 2) * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 +
        (P.EI / P.ρA) * (‖secondDerivLp 0 ℓ 2 w₁‖ ^ 2 + ‖secondDerivLp 0 ℓ 2 w₂‖ ^ 2)) := by
  rfl

/-- Integral formula for the Lyapunov functional `beamLyapunov`. -/
theorem beamLyapunov_eq_integral (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamLyapunov P hℓ w₁ w₂ v₁ v₂ =
      (1 / 2) * ∫ ζ in Ioo 0 ℓ,
        ((v₁ : ℝ → ℝ) ζ ^ 2 + (v₂ : ℝ → ℝ) ζ ^ 2 +
          (P.EI / P.ρA) * ((secondDerivLp 0 ℓ 2 w₁ : ℝ → ℝ) ζ ^ 2 +
            (secondDerivLp 0 ℓ 2 w₂ : ℝ → ℝ) ζ ^ 2)) := by
  dsimp [beamLyapunov]
  rw [norm_sq_Lp_eq_setIntegral v₁, norm_sq_Lp_eq_setIntegral v₂,
    norm_sq_Lp_eq_setIntegral (secondDerivLp 0 ℓ 2 w₁),
    norm_sq_Lp_eq_setIntegral (secondDerivLp 0 ℓ 2 w₂)]
  have h12 : IntegrableOn (fun ζ ↦ (v₁ : ℝ → ℝ) ζ ^ 2 + (v₂ : ℝ → ℝ) ζ ^ 2)
      (Ioo 0 ℓ) volume :=
    ((Lp.memLp v₁).integrable_sq).add ((Lp.memLp v₂).integrable_sq)
  have h34 : IntegrableOn (fun ζ ↦ (P.EI / P.ρA) *
      ((secondDerivLp 0 ℓ 2 w₁ : ℝ → ℝ) ζ ^ 2 +
        (secondDerivLp 0 ℓ 2 w₂ : ℝ → ℝ) ζ ^ 2)) (Ioo 0 ℓ) volume :=
    (((Lp.memLp _).integrable_sq).add ((Lp.memLp _).integrable_sq)).const_mul _
  rw [← integral_add ((Lp.memLp v₁).integrable_sq) ((Lp.memLp v₂).integrable_sq),
    ← integral_add ((Lp.memLp _).integrable_sq) ((Lp.memLp _).integrable_sq),
    ← integral_const_mul, ← integral_add h12 h34]

/-- First feedback functional `γ₁(v₂) = ∫₀^ℓ (ζ + ℓ₀) v₂(ζ) dζ` (`\eqref{eq:gammas}`). -/
def gamma1 (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  inner ℝ (coordLp P hℓ) v₂

/-- Integral formula for `gamma1`. -/
theorem gamma1_eq_integral (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    gamma1 P hℓ v₂ = ∫ ζ in Ioo 0 ℓ, (ζ + P.ℓ₀) * (v₂ : ℝ → ℝ) ζ := by
  dsimp [gamma1]
  rw [L2.inner_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (coordLp_ae P hℓ)] with ζ hζ hmem
  simp [hζ hmem, mul_comm]

/-- Second feedback functional `γ₂(v₁) = -∫₀^ℓ (ζ + ℓ₀) v₁(ζ) dζ` (`\eqref{eq:gammas}`). -/
def gamma2 (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  -inner ℝ (coordLp P hℓ) v₁

/-- Integral formula for `gamma2`. -/
theorem gamma2_eq_integral (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    gamma2 P hℓ v₁ = -∫ ζ in Ioo 0 ℓ, (ζ + P.ℓ₀) * (v₁ : ℝ → ℝ) ζ := by
  dsimp [gamma2]
  congr 1
  rw [L2.inner_def]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (coordLp_ae P hℓ)] with ζ hζ hmem
  simp [hζ hmem, mul_comm]

/-- Third feedback functional `γ₃(w₁, w₂, v₁, v₂) = ∫₀^ℓ (w₂ v₁ - w₁ v₂) dζ`
(`\eqref{eq:gammas}`). -/
def gamma3 {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  inner ℝ (Wkp.value 2 w₂) v₁ - inner ℝ (Wkp.value 2 w₁) v₂

/-- Integral formula for `gamma3`. -/
theorem gamma3_eq_integral {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    gamma3 _hℓ w₁ w₂ v₁ v₂ =
      ∫ ζ in Ioo 0 ℓ,
        ((Wkp.value 2 w₂ : ℝ → ℝ) ζ * (v₁ : ℝ → ℝ) ζ -
          (Wkp.value 2 w₁ : ℝ → ℝ) ζ * (v₂ : ℝ → ℝ) ζ) := by
  dsimp [gamma3]
  rw [L2.inner_def, L2.inner_def]
  change (∫ a in Ioo 0 ℓ, ((v₁ : ℝ → ℝ) * (Wkp.value 2 w₂ : ℝ → ℝ)) a) -
    (∫ a in Ioo 0 ℓ, ((v₂ : ℝ → ℝ) * (Wkp.value 2 w₁ : ℝ → ℝ)) a) = _
  rw [← integral_sub ((Lp.memLp v₁).integrable_mul (Lp.memLp (Wkp.value 2 w₂)))
      ((Lp.memLp v₂).integrable_mul (Lp.memLp (Wkp.value 2 w₁)))]
  refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all (volume : Measure ℝ) fun ζ _ ↦ ?_)
  simp only [Pi.mul_apply]
  ring

/-- Instantaneous time derivative `V̇` of the Lyapunov functional `beamLyapunov` along a
cantilever trajectory `(w₁, v₁, w₂, v₂)` with spatial velocities `vᵢ ∈ H^2_cl(0, ℓ)`. -/
def beamLyapunovDeriv (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ w₂ : cantileverH4Submodule hℓ)
    (v₁_h2 v₂_h2 : clampedH2Submodule hℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) : ℝ :=
  inner ℝ v₁ (truncatedBeamAccRHS₁ P hℓ ω ωDot w₁ (cantileverToClampedH2L hℓ w₂) v₂) +
    inner ℝ v₂ (truncatedBeamAccRHS₂ P hℓ ω ωDot w₂ (cantileverToClampedH2L hℓ w₁) v₁) +
    (P.EI / P.ρA) *
      (inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₁).1)
          (secondDerivLp 0 ℓ 2 v₁_h2.1) +
        inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₂).1)
          (secondDerivLp 0 ℓ 2 v₂_h2.1))

/-- Explicit expansion of `beamLyapunovDeriv`. -/
theorem beamLyapunovDeriv_def (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ w₂ : cantileverH4Submodule hℓ)
    (v₁_h2 v₂_h2 : clampedH2Submodule hℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamLyapunovDeriv P hℓ ω ωDot w₁ w₂ v₁_h2 v₂_h2 v₁ v₂ =
      inner ℝ v₁ (truncatedBeamAccRHS₁ P hℓ ω ωDot w₁ (cantileverToClampedH2L hℓ w₂) v₂) +
        inner ℝ v₂ (truncatedBeamAccRHS₂ P hℓ ω ωDot w₂ (cantileverToClampedH2L hℓ w₁) v₁) +
        (P.EI / P.ρA) *
          (inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₁).1)
              (secondDerivLp 0 ℓ 2 v₁_h2.1) +
            inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₂).1)
              (secondDerivLp 0 ℓ 2 v₂_h2.1)) := by
  rfl

private lemma inner_truncatedBeamAccRHS₁ (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ : cantileverH4Submodule hℓ) (u₂ : clampedH2Submodule hℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    inner ℝ v₁ (truncatedBeamAccRHS₁ P hℓ ω ωDot w₁ u₂ v₂) =
      -(P.EI / P.ρA) * inner ℝ v₁ (fourthDerivLp 0 ℓ 2 w₁.1) +
        ωDot 2 * inner ℝ (Wkp.value 2 u₂.1) v₁ -
        (ωDot 1 + ω 0 * ω 2) * gamma1 P hℓ v₁ + (2 * ω 2) * inner ℝ v₁ v₂ := by
  unfold truncatedBeamAccRHS₁ gamma1
  rw [inner_add_right, inner_sub_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_comm v₁ (Wkp.value 2 u₂.1), real_inner_comm v₁ (coordLp P hℓ)]

private lemma inner_truncatedBeamAccRHS₂ (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₂ : cantileverH4Submodule hℓ) (u₁ : clampedH2Submodule hℓ)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    inner ℝ v₂ (truncatedBeamAccRHS₂ P hℓ ω ωDot w₂ u₁ v₁) =
      -(P.EI / P.ρA) * inner ℝ v₂ (fourthDerivLp 0 ℓ 2 w₂.1) -
        ωDot 2 * inner ℝ (Wkp.value 2 u₁.1) v₂ -
        (ωDot 0 - ω 1 * ω 2) * gamma2 P hℓ v₂ - (2 * ω 2) * inner ℝ v₁ v₂ := by
  unfold truncatedBeamAccRHS₂ gamma2
  rw [inner_sub_right, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_comm v₂ (Wkp.value 2 u₁.1), real_inner_comm v₂ (coordLp P hℓ),
    real_inner_comm v₂ v₁]
  ring

private lemma beamLyapunovDeriv_alg (r ω₀ ω₁ ω₂ ωd₀ ωd₁ ωd₂ A₁ A₂ B₁ B₂ C₁₂ G₁ G₂ : ℝ) :
    (-r * A₁ + ωd₂ * B₁ - (ωd₁ + ω₀ * ω₂) * G₁ + (2 * ω₂) * C₁₂) +
      (-r * A₂ - ωd₂ * B₂ - (ωd₀ - ω₁ * ω₂) * (-G₂) - (2 * ω₂) * C₁₂) +
      r * (A₁ + A₂) =
    (ωd₀ - ω₁ * ω₂) * G₂ + (ωd₁ + ω₀ * ω₂) * (-G₁) + ωd₂ * (B₁ - B₂) := by
  ring

/-- **Lyapunov derivative identity along the truncated beam equations (`\eqref{eq:dot_E_q}`):**
when `v₁ = Wkp.value 2 v₁_h2.1` and `v₂ = Wkp.value 2 v₂_h2.1` with `v₁_h2, v₂_h2 ∈ H^2_cl(0, ℓ)`,
the fourth-order bending terms cancel by cantilever integration by parts
(`Sobolev.inner_fourthDerivLp_eq`), the Coriolis cross-terms cancel by inner-product symmetry, and
`V̇ = (ω̇₁ - ω₂ ω₃) γ₁(v₂) + (ω̇₂ + ω₁ ω₃) γ₂(v₁) + ω̇₃ γ₃(w₁, w₂, v₁, v₂)`. -/
theorem beamLyapunovDeriv_eq (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ w₂ : cantileverH4Submodule hℓ)
    (v₁_h2 v₂_h2 : clampedH2Submodule hℓ)
    {v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    (hv₁ : v₁ = Wkp.value 2 v₁_h2.1) (hv₂ : v₂ = Wkp.value 2 v₂_h2.1) :
    beamLyapunovDeriv P hℓ ω ωDot w₁ w₂ v₁_h2 v₂_h2 v₁ v₂ =
      (ωDot 0 - ω 1 * ω 2) * gamma1 P hℓ v₂ +
        (ωDot 1 + ω 0 * ω 2) * gamma2 P hℓ v₁ +
        ωDot 2 * gamma3 hℓ (cantileverToClampedH2L hℓ w₁).1
          (cantileverToClampedH2L hℓ w₂).1 v₁ v₂ := by
  have h1 : inner ℝ v₁ (truncatedBeamAccRHS₁ P hℓ ω ωDot w₁
      (cantileverToClampedH2L hℓ w₂) v₂) =
      -(P.EI / P.ρA) * inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₁).1)
        (secondDerivLp 0 ℓ 2 v₁_h2.1) +
        ωDot 2 * inner ℝ (Wkp.value 2 (cantileverToClampedH2L hℓ w₂).1) v₁ -
        (ωDot 1 + ω 0 * ω 2) * gamma1 P hℓ v₁ + (2 * ω 2) * inner ℝ v₁ v₂ := by
    have hibp : inner ℝ v₁ (fourthDerivLp 0 ℓ 2 w₁.1) =
        inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₁).1)
          (secondDerivLp 0 ℓ 2 v₁_h2.1) := by
      rw [hv₁, real_inner_comm, inner_fourthDerivLp_eq hℓ w₁ v₁_h2]
    rw [inner_truncatedBeamAccRHS₁]
    exact congrArg (fun x ↦ -(P.EI / P.ρA) * x +
      ωDot 2 * inner ℝ (Wkp.value 2 (cantileverToClampedH2L hℓ w₂).1) v₁ -
      (ωDot 1 + ω 0 * ω 2) * gamma1 P hℓ v₁ + (2 * ω 2) * inner ℝ v₁ v₂) hibp
  have h2 : inner ℝ v₂ (truncatedBeamAccRHS₂ P hℓ ω ωDot w₂
      (cantileverToClampedH2L hℓ w₁) v₁) =
      -(P.EI / P.ρA) * inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₂).1)
        (secondDerivLp 0 ℓ 2 v₂_h2.1) -
        ωDot 2 * inner ℝ (Wkp.value 2 (cantileverToClampedH2L hℓ w₁).1) v₂ -
        (ωDot 0 - ω 1 * ω 2) * gamma2 P hℓ v₂ - (2 * ω 2) * inner ℝ v₁ v₂ := by
    have hibp : inner ℝ v₂ (fourthDerivLp 0 ℓ 2 w₂.1) =
        inner ℝ (secondDerivLp 0 ℓ 2 (cantileverToClampedH2L hℓ w₂).1)
          (secondDerivLp 0 ℓ 2 v₂_h2.1) := by
      rw [hv₂, real_inner_comm, inner_fourthDerivLp_eq hℓ w₂ v₂_h2]
    rw [inner_truncatedBeamAccRHS₂]
    exact congrArg (fun x ↦ -(P.EI / P.ρA) * x -
      ωDot 2 * inner ℝ (Wkp.value 2 (cantileverToClampedH2L hℓ w₁).1) v₂ -
      (ωDot 0 - ω 1 * ω 2) * gamma2 P hℓ v₂ - (2 * ω 2) * inner ℝ v₁ v₂) hibp
  unfold beamLyapunovDeriv
  rw [h1, h2]
  unfold gamma2 gamma3
  exact beamLyapunovDeriv_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Stabilizing state-feedback control torque `(u₁, u₂, u₃)` (`\eqref{eq:ctrl}`). -/
def feedbackControl (P : SatelliteParams) (G : FeedbackGains) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
    (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-G.ν₁ * P.I₁ * gamma1 P hℓ v₂ + (P.I₁ - P.I₂ + P.I₃) * (ω 1 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₃ - P.I₂) * (q 0 * q4 + q 1 * q 2) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1),
      -G.ν₂ * P.I₂ * gamma2 P hℓ v₁ + (P.I₁ - P.I₂ - P.I₃) * (ω 0 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₁ - P.I₃) * (q 0 * q 2 - q 1 * q4) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1),
      -G.ν₃ * P.I₃ * gamma3 hℓ w₁ w₂ v₁ v₂ + (P.I₂ - P.I₁) * (ω 0 * ω 1) +
        12 * P.ω₀ ^ 2 * (P.I₂ - P.I₁) * (q 0 * q4 + q 1 * q 2) *
          (q 1 * q4 - q 0 * q 2)]

/-- Substitution of `feedbackControl` into the solved Euler right-hand side `eulerSysRHS`:
all gravity-gradient terms and cross-axis inertia products cancel, leaving
`(ω₂ ω₃ - ν₁ γ₁, -ω₁ ω₃ - ν₂ γ₂, -ν₃ γ₃)` (rows 5–7 of the closed-loop operator $F$). -/
theorem eulerSysRHS_feedbackControl {P : SatelliteParams} (hP : P.IsPhysical)
    (G : FeedbackGains) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ)))
    (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    eulerSysRHS P ω q q4 (feedbackControl P G hℓ w₁ w₂ v₁ v₂ ω q q4) =
      WithLp.toLp 2
        ![ω 1 * ω 2 - G.ν₁ * gamma1 P hℓ v₂,
          -ω 0 * ω 2 - G.ν₂ * gamma2 P hℓ v₁,
          -G.ν₃ * gamma3 hℓ w₁ w₂ v₁ v₂] := by
  have hI₁ : P.I₁ ≠ 0 := hP.I₁_ne_zero
  have hI₂ : P.I₂ ≠ 0 := hP.I₂_ne_zero
  have hI₃ : P.I₃ ≠ 0 := hP.I₃_ne_zero
  ext i
  fin_cases i
  · change eulerSysRHS P ω q q4 (feedbackControl P G hℓ w₁ w₂ v₁ v₂ ω q q4) 0 =
      (WithLp.toLp 2 ![ω 1 * ω 2 - G.ν₁ * gamma1 P hℓ v₂,
        -ω 0 * ω 2 - G.ν₂ * gamma2 P hℓ v₁, -G.ν₃ * gamma3 hℓ w₁ w₂ v₁ v₂]) 0
    rw [eulerSysRHS_apply_zero]
    simp only [feedbackControl, PiLp.toLp_apply, Matrix.cons_val_zero]
    field_simp [hI₁]
    ring
  · change eulerSysRHS P ω q q4 (feedbackControl P G hℓ w₁ w₂ v₁ v₂ ω q q4) 1 =
      (WithLp.toLp 2 ![ω 1 * ω 2 - G.ν₁ * gamma1 P hℓ v₂,
        -ω 0 * ω 2 - G.ν₂ * gamma2 P hℓ v₁, -G.ν₃ * gamma3 hℓ w₁ w₂ v₁ v₂]) 1
    rw [eulerSysRHS_apply_one]
    simp only [feedbackControl, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hI₂]
    ring
  · change eulerSysRHS P ω q q4 (feedbackControl P G hℓ w₁ w₂ v₁ v₂ ω q q4) 2 =
      (WithLp.toLp 2 ![ω 1 * ω 2 - G.ν₁ * gamma1 P hℓ v₂,
        -ω 0 * ω 2 - G.ν₂ * gamma2 P hℓ v₁, -G.ν₃ * gamma3 hℓ w₁ w₂ v₁ v₂]) 2
    rw [eulerSysRHS_apply_two]
    simp only [feedbackControl, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [hI₃]
    ring

/-- **Closed-loop Lyapunov dissipation identity (`\eqref{eq:dotE_ctrl}`):**
along the closed-loop angular acceleration `ω̇ = eulerSysRHS P ω q q4 (feedbackControl ...)`,
`V̇ = -ν₁ γ₁² - ν₂ γ₂² - ν₃ γ₃²`. -/
theorem closedLoop_beamLyapunovDeriv_eq {P : SatelliteParams} (hP : P.IsPhysical)
    (G : FeedbackGains) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (w₁ w₂ : cantileverH4Submodule hℓ)
    (v₁_h2 v₂_h2 : clampedH2Submodule hℓ)
    {v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    (hv₁ : v₁ = Wkp.value 2 v₁_h2.1) (hv₂ : v₂ = Wkp.value 2 v₂_h2.1) :
    beamLyapunovDeriv P hℓ ω
        (eulerSysRHS P ω q q4
          (feedbackControl P G hℓ (cantileverToClampedH2L hℓ w₁).1
            (cantileverToClampedH2L hℓ w₂).1 v₁ v₂ ω q q4))
        w₁ w₂ v₁_h2 v₂_h2 v₁ v₂ =
      -G.ν₁ * (gamma1 P hℓ v₂) ^ 2 - G.ν₂ * (gamma2 P hℓ v₁) ^ 2 -
        G.ν₃ * (gamma3 hℓ (cantileverToClampedH2L hℓ w₁).1
          (cantileverToClampedH2L hℓ w₂).1 v₁ v₂) ^ 2 := by
  rw [beamLyapunovDeriv_eq P hℓ _ _ w₁ w₂ v₁_h2 v₂_h2 hv₁ hv₂,
    eulerSysRHS_feedbackControl hP G hℓ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- **Negative semidefiniteness of the closed-loop Lyapunov derivative (`\eqref{eq:dotE_ctrl}`):**
under `P.IsPhysical` and `G.IsPositive`, `V̇ ≤ 0`. -/
theorem closedLoop_beamLyapunovDeriv_nonpos {P : SatelliteParams} (hP : P.IsPhysical)
    {G : FeedbackGains} (hG : G.IsPositive) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (w₁ w₂ : cantileverH4Submodule hℓ)
    (v₁_h2 v₂_h2 : clampedH2Submodule hℓ)
    {v₁ v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    (hv₁ : v₁ = Wkp.value 2 v₁_h2.1) (hv₂ : v₂ = Wkp.value 2 v₂_h2.1) :
    beamLyapunovDeriv P hℓ ω
        (eulerSysRHS P ω q q4
          (feedbackControl P G hℓ (cantileverToClampedH2L hℓ w₁).1
            (cantileverToClampedH2L hℓ w₂).1 v₁ v₂ ω q q4))
        w₁ w₂ v₁_h2 v₂_h2 v₁ v₂ ≤ 0 := by
  rw [closedLoop_beamLyapunovDeriv_eq hP G hℓ ω q q4 w₁ w₂ v₁_h2 v₂_h2 hv₁ hv₂]
  have h1 : 0 ≤ G.ν₁ * (gamma1 P hℓ v₂) ^ 2 := mul_nonneg hG.ν₁_pos.le (sq_nonneg _)
  have h2 : 0 ≤ G.ν₂ * (gamma2 P hℓ v₁) ^ 2 := mul_nonneg hG.ν₂_pos.le (sq_nonneg _)
  have h3 : 0 ≤ G.ν₃ * (gamma3 hℓ (cantileverToClampedH2L hℓ w₁).1
      (cantileverToClampedH2L hℓ w₂).1 v₁ v₂) ^ 2 := mul_nonneg hG.ν₃_pos.le (sq_nonneg _)
  linarith

/-- Definitional unfolding lemma for `truncatedBeamAccRHS₁`. -/
theorem truncatedBeamAccRHS₁_def (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₁ : cantileverH4Submodule hℓ) (w₂ : clampedH2Submodule hℓ)
    (v₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    truncatedBeamAccRHS₁ P hℓ ω ωDot w₁ w₂ v₂ =
      -(P.EI / P.ρA) • fourthDerivLp 0 ℓ 2 w₁.1 +
        ωDot 2 • Wkp.value 2 w₂.1 -
        (ωDot 1 + ω 0 * ω 2) • coordLp P hℓ +
        (2 * ω 2) • v₂ := by
  rfl

/-- Definitional unfolding lemma for `truncatedBeamAccRHS₂`. -/
theorem truncatedBeamAccRHS₂_def (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ω ωDot : EuclideanSpace ℝ (Fin 3))
    (w₂ : cantileverH4Submodule hℓ) (w₁ : clampedH2Submodule hℓ)
    (v₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    truncatedBeamAccRHS₂ P hℓ ω ωDot w₂ w₁ v₁ =
      -(P.EI / P.ρA) • fourthDerivLp 0 ℓ 2 w₂.1 -
        ωDot 2 • Wkp.value 2 w₁.1 +
        (ωDot 0 - ω 1 * ω 2) • coordLp P hℓ -
        (2 * ω 2) • v₁ := by
  rfl

/-- `gamma1` vanishes at `v₂ = 0`. -/
@[simp] theorem gamma1_zero (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ) : gamma1 P hℓ 0 = 0 := by
  simp [gamma1]

/-- `gamma2` vanishes at `v₁ = 0`. -/
@[simp] theorem gamma2_zero (P : SatelliteParams) {ℓ : ℝ} (hℓ : 0 < ℓ) : gamma2 P hℓ 0 = 0 := by
  simp [gamma2]

/-- `gamma3` vanishes at `v₁ = 0, v₂ = 0`. -/
@[simp] theorem gamma3_zero {ℓ : ℝ} (hℓ : 0 < ℓ)
    (w₁ w₂ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) :
    gamma3 hℓ w₁ w₂ 0 0 = 0 := by
  simp [gamma3]

end Papers.arxiv_2311_09691
