module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Pourghorban, Dipankar Maity, "Target
   Defense against Periodically Arriving Intruders", arXiv:2303.05577v1,
   https://arxiv.org/abs/2303.05577v1. Original paper copyright (c) 2023 Arman Pourghorban and
   Dipankar Maity, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target Defense against Periodically Arriving Intruders: Core Definitions

Core parameters, standing assumptions, planar geometric regions, Apollonius circle, engagement
surface, maximum angular separation, capturable set, and capture location for the circular
target-defense differential game with sensing-limited periodically arriving intruders.

## Main declarations

* `GameParams`, `GameParams.StandingAssumptions`, `stdSimParams`: game parameters
  `(rT, rhoA, rhoT, nu, T)`, standing parametric assumptions, and canonical simulation parameters.
* `GameParams.alpha`, `GameParams.gamma`, `GameParams.beta`: Apollonius speed-ratio parameters.
* `GameParams.targetRegion`, `GameParams.targetBoundary`, `GameParams.targetSensingRegion`,
  `GameParams.tsrBoundary`, `GameParams.captureCircle`, `GameParams.intruderSensingRegion`:
  planar geometric regions in `EuclideanSpace ℝ (Fin 2)`.
* `polarPoint`, `GameParams.radialIntruderPos`: polar coordinates and radial intruder kinematics.
* `GameParams.apolloniusCenter`, `GameParams.apolloniusRadius`, `GameParams.apolloniusDisk`,
  `GameParams.apolloniusCircle`, `NonAnticipative`, `ApolloniusCaptureProperty`: Apollonius
  circle and non-anticipative capture property.
* `GameParams.engagementPoint`, `GameParams.OnEngagementSurface`, `GameParams.engagementSurface`:
  spatio-temporal engagement surface.
* `GameParams.engRadius`, `GameParams.engPhi`, `GameParams.thetaMax`, `angularDist`,
  `GameParams.capturableSet`: maximum angular separation and capturable region.
* `GameParams.apolloniusCenterAngle`, `GameParams.captureLocation`,
  `GameParams.captureDurationExact`, `GameParams.captureDurationPaperFormula`: capture point on
  the capture circle and full-information phase duration formulas.

## Source correspondence

* `arXiv:2303.05577` (`main.tex`), Section II (`sec:Preliminaries`,
  `sec:ProbFormulation`, Eqs. `eq:Asm`, `eq:AC`, Lemma `lem:arXiv`), Section III
  (`sec:partInfo`, `engsurf`, Definition `eq:engagementSurface`, `Max Angle`, Eq. `Maxanglesep`,
  `sec:fullInfo`, Eqs. `eq:thetaC`, `eq:captureLocation`), and Section IV Remark 2.

## Formalization notes

* Section IV Remark 1 (`main.tex`, line 523) writes `+ 2\nu\cos(\theta_{\rm eng} - \theta_{\rm C})`
  inside the square root of `t_{\rm cap}`; the exact Euclidean norm `‖x_p - x_D‖` has
  `- 2\nu\cos(\theta_{\rm eng} - \theta_{\rm C})` (`captureDurationExact`). See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_05577

open EuclideanGeometry

@[expose] public section

/-- Game parameters for the circular target-defense problem against periodically arriving
intruders (`rT` target radius, `rhoA` intruder sensing radius, `rhoT` target sensing region
annulus width, `nu ∈ (0, 1)` intruder-to-defender speed ratio, and `T > 0` arrival period). -/
@[ext]
structure GameParams where
  /-- Target disk radius `r_T > 0`. -/
  rT : ℝ
  /-- Intruder circular sensing radius `ρ_A > 0`. -/
  rhoA : ℝ
  /-- Target Sensing Region (TSR) annulus width `ρ_T > 0`. -/
  rhoT : ℝ
  /-- Intruder speed `ν ∈ (0, 1)` relative to unit defender speed. -/
  nu : ℝ
  /-- Intruder arrival period `T > 0`. -/
  T : ℝ
  /-- Positivity of target radius. -/
  rT_pos : 0 < rT
  /-- Positivity of intruder sensing radius. -/
  rhoA_pos : 0 < rhoA
  /-- Positivity of TSR width. -/
  rhoT_pos : 0 < rhoT
  /-- Positivity of intruder speed. -/
  nu_pos : 0 < nu
  /-- Defender strictly faster than intruder (`ν < 1`). -/
  nu_lt_one : nu < 1
  /-- Positivity of intruder arrival period. -/
  T_pos : 0 < T

namespace GameParams

/-- Apollonius speed parameter `α = (1 - ν ^ 2)⁻¹`. -/
noncomputable def alpha (p : GameParams) : ℝ := (1 - p.nu ^ 2)⁻¹

theorem alpha_def (p : GameParams) : p.alpha = (1 - p.nu ^ 2)⁻¹ := rfl

/-- Apollonius speed parameter `γ = ν * α`. -/
noncomputable def gamma (p : GameParams) : ℝ := p.nu * p.alpha

theorem gamma_def (p : GameParams) : p.gamma = p.nu * p.alpha := rfl

/-- Apollonius speed parameter `β = ν * γ`. -/
noncomputable def beta (p : GameParams) : ℝ := p.nu * p.gamma

theorem beta_def (p : GameParams) : p.beta = p.nu * p.gamma := rfl

lemma one_sub_nu_sq_pos (p : GameParams) : 0 < 1 - p.nu ^ 2 := by
  nlinarith [p.nu_pos, p.nu_lt_one]

lemma one_sub_nu_pos (p : GameParams) : 0 < 1 - p.nu := by
  linarith [p.nu_lt_one]

lemma one_add_nu_pos (p : GameParams) : 0 < 1 + p.nu := by
  linarith [p.nu_pos]

lemma alpha_pos (p : GameParams) : 0 < p.alpha := by
  rw [alpha_def]
  exact inv_pos.mpr p.one_sub_nu_sq_pos

lemma gamma_pos (p : GameParams) : 0 < p.gamma := by
  rw [gamma_def]
  exact mul_pos p.nu_pos p.alpha_pos

lemma beta_pos (p : GameParams) : 0 < p.beta := by
  rw [beta_def]
  exact mul_pos p.nu_pos p.gamma_pos

lemma beta_lt_gamma (p : GameParams) : p.beta < p.gamma := by
  rw [beta_def]
  nlinarith [p.nu_lt_one, p.gamma_pos]

@[simp]
lemma alpha_sub_beta (p : GameParams) : p.alpha - p.beta = 1 := by
  rw [beta_def, gamma_def, alpha_def]
  have h : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  field_simp [h]

lemma alpha_eq_one_add_beta (p : GameParams) : p.alpha = 1 + p.beta := by
  linarith [p.alpha_sub_beta]

lemma gamma_sq_eq_alpha_mul_beta (p : GameParams) : p.gamma ^ 2 = p.alpha * p.beta := by
  rw [beta_def, gamma_def]
  ring

lemma gamma_sub_beta_eq (p : GameParams) : p.gamma - p.beta = p.nu / (1 + p.nu) := by
  rw [beta_def, gamma_def, alpha_def]
  have h1 : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  have h2 : 1 + p.nu ≠ 0 := p.one_add_nu_pos.ne'
  field_simp [h1, h2]
  ring

lemma alpha_mul_one_sub_nu (p : GameParams) : p.alpha * (1 - p.nu) = (1 + p.nu)⁻¹ := by
  rw [alpha_def]
  have h1 : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  have h2 : 1 + p.nu ≠ 0 := p.one_add_nu_pos.ne'
  field_simp [h1, h2]
  ring

lemma alpha_mul_one_add_nu (p : GameParams) : p.alpha * (1 + p.nu) = (1 - p.nu)⁻¹ := by
  rw [alpha_def]
  have h1 : 1 - p.nu ^ 2 ≠ 0 := p.one_sub_nu_sq_pos.ne'
  have h2 : 1 - p.nu ≠ 0 := p.one_sub_nu_pos.ne'
  field_simp [h1, h2]
  ring

lemma two_gamma_eq (p : GameParams) : 2 * p.gamma = 2 * p.nu / (1 - p.nu ^ 2) := by
  rw [gamma_def, alpha_def]
  ring

/-- Standing parametric assumptions (`eq:Asm`):
`(1 + 2ν / (1 - ν²)) ρ_A ≤ ρ_T` and `ν r_T ≤ ρ_T`. -/
def StandingAssumptions (p : GameParams) : Prop :=
  (1 + 2 * p.nu / (1 - p.nu ^ 2)) * p.rhoA ≤ p.rhoT ∧ p.nu * p.rT ≤ p.rhoT

@[simp]
theorem standingAssumptions_iff (p : GameParams) :
    p.StandingAssumptions ↔
      (1 + 2 * p.nu / (1 - p.nu ^ 2)) * p.rhoA ≤ p.rhoT ∧ p.nu * p.rT ≤ p.rhoT :=
  Iff.rfl

lemma StandingAssumptions.one_add_two_gamma_mul_rhoA_le {p : GameParams}
    (h : p.StandingAssumptions) : (1 + 2 * p.gamma) * p.rhoA ≤ p.rhoT := by
  rw [p.two_gamma_eq]
  exact h.1

lemma StandingAssumptions.two_gamma_mul_rhoA_lt_rhoT {p : GameParams}
    (h : p.StandingAssumptions) : 2 * p.gamma * p.rhoA < p.rhoT := by
  have h1 := h.one_add_two_gamma_mul_rhoA_le
  linarith [p.rhoA_pos]

lemma StandingAssumptions.rT_le_rhoT_div_nu {p : GameParams}
    (h : p.StandingAssumptions) : p.rT ≤ p.rhoT / p.nu := by
  rw [le_div_iff₀ p.nu_pos]
  linarith [h.2]

lemma StandingAssumptions.zero_le_rhoT_div_nu_sub_rT {p : GameParams}
    (h : p.StandingAssumptions) : 0 ≤ p.rhoT / p.nu - p.rT := by
  linarith [h.rT_le_rhoT_div_nu]

/-- Circular target region `R_T = {x ∈ ℝ² | ‖x‖ ≤ r_T}`. -/
noncomputable def targetRegion (p : GameParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 p.rT

theorem targetRegion_def (p : GameParams) : p.targetRegion = Metric.closedBall 0 p.rT := rfl

@[simp]
theorem mem_targetRegion_iff {p : GameParams} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ p.targetRegion ↔ ‖x‖ ≤ p.rT := by
  simp [targetRegion_def]

/-- Target boundary `∂R_T = {x ∈ ℝ² | ‖x‖ = r_T}`. -/
noncomputable def targetBoundary (p : GameParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 p.rT

theorem targetBoundary_def (p : GameParams) : p.targetBoundary = Metric.sphere 0 p.rT := rfl

@[simp]
theorem mem_targetBoundary_iff {p : GameParams} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ p.targetBoundary ↔ ‖x‖ = p.rT := by
  simp [targetBoundary_def]

/-- Outer radius `r_T + ρ_T` of the Target Sensing Region (TSR). -/
def tsrOuterRadius (p : GameParams) : ℝ := p.rT + p.rhoT

theorem tsrOuterRadius_def (p : GameParams) : p.tsrOuterRadius = p.rT + p.rhoT := rfl

lemma tsrOuterRadius_pos (p : GameParams) : 0 < p.tsrOuterRadius := by
  rw [tsrOuterRadius_def]
  linarith [p.rT_pos, p.rhoT_pos]

/-- Target Sensing Region (TSR) annulus `{x ∈ ℝ² | r_T < ‖x‖ ≤ r_T + ρ_T}`. -/
def targetSensingRegion (p : GameParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | p.rT < ‖x‖ ∧ ‖x‖ ≤ p.tsrOuterRadius}

theorem targetSensingRegion_def (p : GameParams) :
    p.targetSensingRegion = {x | p.rT < ‖x‖ ∧ ‖x‖ ≤ p.tsrOuterRadius} := rfl

@[simp]
theorem mem_targetSensingRegion_iff {p : GameParams} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ p.targetSensingRegion ↔ p.rT < ‖x‖ ∧ ‖x‖ ≤ p.tsrOuterRadius :=
  Iff.rfl

/-- Outer boundary `{x ∈ ℝ² | ‖x‖ = r_T + ρ_T}` where intruders arrive. -/
noncomputable def tsrBoundary (p : GameParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 p.tsrOuterRadius

theorem tsrBoundary_def (p : GameParams) : p.tsrBoundary = Metric.sphere 0 p.tsrOuterRadius := rfl

@[simp]
theorem mem_tsrBoundary_iff {p : GameParams} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ p.tsrBoundary ↔ ‖x‖ = p.tsrOuterRadius := by
  simp [tsrBoundary_def]

/-- Radius `r_T + 2γ ρ_A` of the Capture Circle. -/
noncomputable def captureRadius (p : GameParams) : ℝ := p.rT + 2 * p.gamma * p.rhoA

theorem captureRadius_def (p : GameParams) : p.captureRadius = p.rT + 2 * p.gamma * p.rhoA := rfl

lemma captureRadius_pos (p : GameParams) : 0 < p.captureRadius := by
  rw [captureRadius_def]
  have h1 : 0 < 2 * p.gamma * p.rhoA := by positivity [p.gamma_pos, p.rhoA_pos]
  linarith [p.rT_pos]

lemma StandingAssumptions.captureRadius_lt_tsrOuterRadius {p : GameParams}
    (h : p.StandingAssumptions) : p.captureRadius < p.tsrOuterRadius := by
  rw [captureRadius_def, tsrOuterRadius_def]
  linarith [h.two_gamma_mul_rhoA_lt_rhoT]

/-- Capture Circle `{x ∈ ℝ² | ‖x‖ = r_T + 2γ ρ_A}` on which captures occur. -/
noncomputable def captureCircle (p : GameParams) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 p.captureRadius

theorem captureCircle_def (p : GameParams) :
    p.captureCircle = Metric.sphere 0 p.captureRadius := rfl

@[simp]
theorem mem_captureCircle_iff {p : GameParams} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ p.captureCircle ↔ ‖x‖ = p.captureRadius := by
  simp [captureCircle_def]

/-- Circular sensing footprint `{x ∈ ℝ² | ‖x - x_A‖ ≤ ρ_A}` of an intruder at `x_A`. -/
noncomputable def intruderSensingRegion (p : GameParams) (xA : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall xA p.rhoA

theorem intruderSensingRegion_def (p : GameParams) (xA : EuclideanSpace ℝ (Fin 2)) :
    p.intruderSensingRegion xA = Metric.closedBall xA p.rhoA := rfl

@[simp]
theorem mem_intruderSensingRegion_iff {p : GameParams} {xA xD : EuclideanSpace ℝ (Fin 2)} :
    xD ∈ p.intruderSensingRegion xA ↔ dist xD xA ≤ p.rhoA :=
  Iff.rfl

end GameParams

/-- Canonical simulation parameters from Section VI (`r_T = 4`, `ρ_A = 1`, `ρ_T = 5`,
`ν = 0.75`, `T = 2`). -/
noncomputable def stdSimParams : GameParams where
  rT := 4
  rhoA := 1
  rhoT := 5
  nu := 3 / 4
  T := 2
  rT_pos := by norm_num
  rhoA_pos := by norm_num
  rhoT_pos := by norm_num
  nu_pos := by norm_num
  nu_lt_one := by norm_num
  T_pos := by norm_num

theorem stdSimParams_standingAssumptions : stdSimParams.StandingAssumptions := by
  rw [GameParams.standingAssumptions_iff]
  dsimp [stdSimParams]
  norm_num

/-- Polar point `r • unitDir θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • unitDir θ

theorem polarPoint_def (r θ : ℝ) : polarPoint r θ = r • unitDir θ := rfl

@[simp]
lemma norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPoint r θ‖ = r := by
  rw [polarPoint_def, norm_smul, Real.norm_of_nonneg hr, norm_unitDir, mul_one]

namespace GameParams

/-- Position `(r_A - ν τ) • unitDir θ_A` of an intruder moving radially toward the origin at
speed `ν` from initial polar coordinates `(r_A, θ_A)` after elapsed time `τ`. -/
noncomputable def radialIntruderPos (p : GameParams) (rA θA τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint (rA - p.nu * τ) θA

theorem radialIntruderPos_def (p : GameParams) (rA θA τ : ℝ) :
    p.radialIntruderPos rA θA τ = polarPoint (rA - p.nu * τ) θA := rfl

@[simp]
lemma radialIntruderPos_zero (p : GameParams) (rA θA : ℝ) :
    p.radialIntruderPos rA θA 0 = polarPoint rA θA := by
  simp [radialIntruderPos_def]

lemma radialIntruderPos_add (p : GameParams) (rA θA τ₁ τ₂ : ℝ) :
    p.radialIntruderPos rA θA (τ₁ + τ₂) =
      p.radialIntruderPos (rA - p.nu * τ₁) θA τ₂ := by
  simp only [radialIntruderPos_def]
  ring_nf

/-- Center `x_C = α x_A - β x_D` of the Apollonius circle (`eq:AC`). -/
noncomputable def apolloniusCenter (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  p.alpha • xA - p.beta • xD

theorem apolloniusCenter_def (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    p.apolloniusCenter xA xD = p.alpha • xA - p.beta • xD := rfl

/-- Radius `r_C = γ ‖x_A - x_D‖` of the Apollonius circle (`eq:AC`). -/
noncomputable def apolloniusRadius (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p.gamma * ‖xA - xD‖

theorem apolloniusRadius_def (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    p.apolloniusRadius xA xD = p.gamma * ‖xA - xD‖ := rfl

lemma apolloniusRadius_nonneg (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ p.apolloniusRadius xA xD := by
  rw [apolloniusRadius_def]
  exact mul_nonneg p.gamma_pos.le (norm_nonneg _)

/-- Closed Apollonius dominance disk `Metric.closedBall x_C r_C`. -/
noncomputable def apolloniusDisk (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (p.apolloniusCenter xA xD) (p.apolloniusRadius xA xD)

theorem apolloniusDisk_def (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    p.apolloniusDisk xA xD =
      Metric.closedBall (p.apolloniusCenter xA xD) (p.apolloniusRadius xA xD) := rfl

@[simp]
theorem mem_apolloniusDisk_iff_dist {p : GameParams} {xA xD z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ p.apolloniusDisk xA xD ↔ dist z (p.apolloniusCenter xA xD) ≤ p.apolloniusRadius xA xD :=
  Iff.rfl

/-- Apollonius circle `Metric.sphere x_C r_C`. -/
noncomputable def apolloniusCircle (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere (p.apolloniusCenter xA xD) (p.apolloniusRadius xA xD)

theorem apolloniusCircle_def (p : GameParams) (xA xD : EuclideanSpace ℝ (Fin 2)) :
    p.apolloniusCircle xA xD =
      Metric.sphere (p.apolloniusCenter xA xD) (p.apolloniusRadius xA xD) := rfl

@[simp]
theorem mem_apolloniusCircle_iff_dist {p : GameParams} {xA xD z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ p.apolloniusCircle xA xD ↔ dist z (p.apolloniusCenter xA xD) = p.apolloniusRadius xA xD :=
  Iff.rfl

/-- Candidate engagement point `x_A(t_0 + τ_eng) + ρ_A • unitDir θ_eng` on the intruder's
sensing boundary after elapsed time `τ_eng`. -/
noncomputable def engagementPoint (p : GameParams) (rA θA τEng θEng : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p.radialIntruderPos rA θA τEng + p.rhoA • unitDir θEng

theorem engagementPoint_def (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.engagementPoint rA θA τEng θEng =
      p.radialIntruderPos rA θA τEng + p.rhoA • unitDir θEng := rfl

/-- Defining trigonometric relation (`eq:engagementSurface`, Definition 1) for a spatio-temporal
engagement pair `(τ_eng, θ_eng)` for an intruder initially at `(r_A, θ_A)` before target breach. -/
def OnEngagementSurface (p : GameParams) (rA θA τEng θEng : ℝ) : Prop :=
  0 ≤ τEng ∧ p.rT < rA - τEng * p.nu ∧
    Real.sin ((θEng - θA) / 2) ^ 2 =
      ((p.rT + p.gamma * p.rhoA) ^ 2 - (rA - τEng * p.nu - p.beta * p.rhoA) ^ 2) /
        (4 * p.beta * p.rhoA * (rA - τEng * p.nu))

@[simp]
theorem onEngagementSurface_iff (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.OnEngagementSurface rA θA τEng θEng ↔
      0 ≤ τEng ∧ p.rT < rA - τEng * p.nu ∧
        Real.sin ((θEng - θA) / 2) ^ 2 =
          ((p.rT + p.gamma * p.rhoA) ^ 2 - (rA - τEng * p.nu - p.beta * p.rhoA) ^ 2) /
            (4 * p.beta * p.rhoA * (rA - τEng * p.nu)) :=
  Iff.rfl

/-- Engagement surface `S_engage(x_A(t_0))` as the planar locus of engagement points
`engagementPoint r_A θ_A τ_eng θ_eng` satisfying `OnEngagementSurface`. -/
def engagementSurface (p : GameParams) (rA θA : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {xD | ∃ τEng θEng, p.OnEngagementSurface rA θA τEng θEng ∧
    xD = p.engagementPoint rA θA τEng θEng}

theorem engagementSurface_def (p : GameParams) (rA θA : ℝ) :
    p.engagementSurface rA θA =
      {xD | ∃ τEng θEng, p.OnEngagementSurface rA θA τEng θEng ∧
        xD = p.engagementPoint rA θA τEng θEng} := rfl

/-- Radial distance `r_eng` from the origin to the engagement point (`Maxanglesep`). -/
noncomputable def engRadius (p : GameParams) (rA τEng θEng : ℝ) : ℝ :=
  Real.sqrt ((rA - τEng * p.nu) ^ 2 + p.rhoA ^ 2 +
    2 * (rA - τEng * p.nu) * p.rhoA * Real.cos θEng)

theorem engRadius_def (p : GameParams) (rA τEng θEng : ℝ) :
    p.engRadius rA τEng θEng =
      Real.sqrt ((rA - τEng * p.nu) ^ 2 + p.rhoA ^ 2 +
        2 * (rA - τEng * p.nu) * p.rhoA * Real.cos θEng) := rfl

/-- Engagement polar offset angle `φ_eng = arcsin(ρ_A sin θ_eng / r_eng)` (`Maxanglesep`). -/
noncomputable def engPhi (p : GameParams) (rA τEng θEng : ℝ) : ℝ :=
  Real.arcsin (p.rhoA * Real.sin θEng / p.engRadius rA τEng θEng)

theorem engPhi_def (p : GameParams) (rA τEng θEng : ℝ) :
    p.engPhi rA τEng θEng =
      Real.arcsin (p.rhoA * Real.sin θEng / p.engRadius rA τEng θEng) := rfl

/-- Maximum allowed initial angular separation `θ_max(τ_eng, θ_eng, r, r_A)` (`Maxanglesep`). -/
noncomputable def thetaMax (p : GameParams) (rA τEng θEng r : ℝ) : ℝ :=
  Real.arccos ((p.engRadius rA τEng θEng ^ 2 + r ^ 2 - τEng ^ 2) /
    (2 * p.engRadius rA τEng θEng * r)) + p.engPhi rA τEng θEng

theorem thetaMax_def (p : GameParams) (rA τEng θEng r : ℝ) :
    p.thetaMax rA τEng θEng r =
      Real.arccos ((p.engRadius rA τEng θEng ^ 2 + r ^ 2 - τEng ^ 2) /
        (2 * p.engRadius rA τEng θEng * r)) + p.engPhi rA τEng θEng := rfl

/-- Polar angle `θ_C` of the Apollonius circle center (`eq:thetaC`). -/
noncomputable def apolloniusCenterAngle (p : GameParams) (rA θA θEng : ℝ) : ℝ :=
  Real.arctan2 (rA * Real.sin θA - p.beta * p.rhoA * Real.sin θEng)
    (rA * Real.cos θA - p.beta * p.rhoA * Real.cos θEng)

theorem apolloniusCenterAngle_def (p : GameParams) (rA θA θEng : ℝ) :
    p.apolloniusCenterAngle rA θA θEng =
      Real.arctan2 (rA * Real.sin θA - p.beta * p.rhoA * Real.sin θEng)
        (rA * Real.cos θA - p.beta * p.rhoA * Real.cos θEng) := rfl

/-- Farthest point `x_p = x_C + γ ρ_A • unitDir θ_C` on the Apollonius circle
(`eq:captureLocation`). -/
noncomputable def captureLocation (p : GameParams) (rA θA τEng θEng : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) +
    (p.gamma * p.rhoA) • unitDir (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng)

theorem captureLocation_def (p : GameParams) (rA θA τEng θEng : ℝ) :
    p.captureLocation rA θA τEng θEng =
      p.apolloniusCenter (p.radialIntruderPos rA θA τEng) (p.engagementPoint rA θA τEng θEng) +
        (p.gamma * p.rhoA) • unitDir (p.apolloniusCenterAngle (rA - τEng * p.nu) θA θEng) := rfl

/-- Exact full-information capture duration
`‖x_p - x_D‖ = α ρ_A √(1 + ν² - 2ν cos(θ_eng - θ_C))` (repaired sign for Section IV Remark 2). -/
noncomputable def captureDurationExact (p : GameParams) (θEng θC : ℝ) : ℝ :=
  p.alpha * p.rhoA * Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC))

theorem captureDurationExact_def (p : GameParams) (θEng θC : ℝ) :
    p.captureDurationExact θEng θC =
      p.alpha * p.rhoA * Real.sqrt (1 + p.nu ^ 2 - 2 * p.nu * Real.cos (θEng - θC)) := rfl

/-- Printed formula `α ρ_A √(1 + ν² + 2ν cos(θ_eng - θ_C))` from Section IV Remark 2
(`main.tex`, line 523). -/
noncomputable def captureDurationPaperFormula (p : GameParams) (θEng θC : ℝ) : ℝ :=
  p.alpha * p.rhoA * Real.sqrt (1 + p.nu ^ 2 + 2 * p.nu * Real.cos (θEng - θC))

theorem captureDurationPaperFormula_def (p : GameParams) (θEng θC : ℝ) :
    p.captureDurationPaperFormula θEng θC =
      p.alpha * p.rhoA * Real.sqrt (1 + p.nu ^ 2 + 2 * p.nu * Real.cos (θEng - θC)) := rfl

end GameParams

/-- Geodesic angular separation `|arctan2(sin(θ₁ - θ₂), cos(θ₁ - θ₂))|` in `[0, π]`. -/
noncomputable def angularDist (θ₁ θ₂ : ℝ) : ℝ :=
  |Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))|

theorem angularDist_def (θ₁ θ₂ : ℝ) :
    angularDist θ₁ θ₂ = |Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))| := rfl

lemma angularDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ angularDist θ₁ θ₂ := by
  rw [angularDist_def]
  exact abs_nonneg _

lemma angularDist_add_right (θ₁ θ₂ α : ℝ) :
    angularDist (θ₁ + α) (θ₂ + α) = angularDist θ₁ θ₂ := by
  simp only [angularDist_def, add_sub_add_right_eq_sub]

/-- Capturable region `Ω_cap(r, θ_D) = {(r_A, θ_A) | angularDist θ_A θ_D ≤ θ_max^o(r, r_A)}`
for a defender at polar coordinates `(r, θ_D)`. -/
def GameParams.capturableSet (_p : GameParams) (thetaMaxOpt : ℝ → ℝ → ℝ) (r θD : ℝ) :
    Set (ℝ × ℝ) :=
  {q | angularDist q.2 θD ≤ thetaMaxOpt r q.1}

@[simp]
theorem GameParams.mem_capturableSet_iff {p : GameParams} {thetaMaxOpt : ℝ → ℝ → ℝ}
    {r θD rA θA : ℝ} :
    (rA, θA) ∈ p.capturableSet thetaMaxOpt r θD ↔ angularDist θA θD ≤ thetaMaxOpt r rA :=
  Iff.rfl

/-- Non-anticipativity (causality) of a defender feedback strategy: at every time `t ≥ 0`,
`strat xA t` depends only on the intruder trajectory `xA` on `[0, t]`. -/
def NonAnticipative (strat : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  ∀ (xA₁ xA₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
    (∀ s, 0 ≤ s → s ≤ t → xA₁ s = xA₂ s) → strat xA₁ t = strat xA₂ t

/-- Closed-loop Apollonius capture guarantee from Dorothy–Maity–Shishika–Von Moll
(`arXiv:2111.09205`, cited as Lemma 1 `lem:arXiv` in `arXiv:2303.05577`): for any initial
positions `x_A(0), x_D(0)` and tolerance `ε > 0`, the defender has a non-anticipative unit-speed
feedback strategy guaranteeing capture of any `ν`-speed continuous intruder trajectory at a point
within distance `r_C + ε` of the Apollonius circle center `x_C`. -/
def ApolloniusCaptureProperty : Prop :=
  ∀ (p : GameParams) (xA0 xD0 : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 < ε →
    ∃ strat : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2),
      NonAnticipative strat ∧
      ∀ (xA : ℝ → EuclideanSpace ℝ (Fin 2)),
        Continuous xA → xA 0 = xA0 →
        (∀ s t, 0 ≤ s → s ≤ t → dist (xA t) (xA s) ≤ p.nu * (t - s)) →
        strat xA 0 = xD0 ∧
        (∀ s t, 0 ≤ s → s ≤ t → dist (strat xA t) (strat xA s) ≤ t - s) ∧
        ∃ tCap : ℝ, 0 ≤ tCap ∧ strat xA tCap = xA tCap ∧
          dist (xA tCap) (p.apolloniusCenter xA0 xD0) ≤ p.apolloniusRadius xA0 xD0 + ε

@[simp]
theorem apolloniusCaptureProperty_iff :
    ApolloniusCaptureProperty ↔
      ∀ (p : GameParams) (xA0 xD0 : EuclideanSpace ℝ (Fin 2)) (ε : ℝ), 0 < ε →
        ∃ strat : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2),
          NonAnticipative strat ∧
          ∀ (xA : ℝ → EuclideanSpace ℝ (Fin 2)),
            Continuous xA → xA 0 = xA0 →
            (∀ s t, 0 ≤ s → s ≤ t → dist (xA t) (xA s) ≤ p.nu * (t - s)) →
            strat xA 0 = xD0 ∧
            (∀ s t, 0 ≤ s → s ≤ t → dist (strat xA t) (strat xA s) ≤ t - s) ∧
            ∃ tCap : ℝ, 0 ≤ tCap ∧ strat xA tCap = xA tCap ∧
              dist (xA tCap) (p.apolloniusCenter xA0 xD0) ≤ p.apolloniusRadius xA0 xD0 + ε :=
  Iff.rfl

end

end Papers.arxiv_2303_05577
