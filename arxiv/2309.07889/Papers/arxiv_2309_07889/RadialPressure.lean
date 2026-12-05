module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.PlanarHarmonics
public import Papers.arxiv_2309_07889.RadialSymmetry

import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Radially Symmetric Pressure Profile, Planar PDE Verification, and Interface Continuity

Formalization of the radially symmetric pressure solution and front velocity from Section 3.2 of
Erik Blom and Stefan Engblom, *Morphological stability for in silico models of avascular tumors*
(`arXiv:2309.07889`, `main.tex` lines 1100–1136), together with full
2D planar PDE verification and Erratum 1 (`eq:PDE_pressure_quiescent` missing `μ_death`).

## Main declarations

- **Radial front velocity & pressure branches (`eq:PDE_front_velocity`,
  `eq:PDE_pressure_outerregion`–`eq:PDE_pressure_necroticregion`)**:
  `Papers.«arxiv-2309.07889».radialFrontVel`, `Papers.«arxiv-2309.07889».radialPressureOuter`,
  `Papers.«arxiv-2309.07889».radialPressureProlif`,
  `Papers.«arxiv-2309.07889».radialPressureQuiescent`,
  `Papers.«arxiv-2309.07889».radialPressureQuiescentPrinted`,
  `Papers.«arxiv-2309.07889».radialPressureNecrotic`, `Papers.«arxiv-2309.07889».radialPressure`.
- **Radial derivatives, `C¹` matching, and second-derivative jumps**:
  `Papers.«arxiv-2309.07889».radialPressureOuterDeriv`,
  `Papers.«arxiv-2309.07889».radialPressureProlifDeriv`,
  `Papers.«arxiv-2309.07889».radialPressureQuiescentDeriv`,
  `Papers.«arxiv-2309.07889».radialPressureNecroticDeriv`,
  `Papers.«arxiv-2309.07889».radialPressure_secondDeriv_jump_rq`,
  `Papers.«arxiv-2309.07889».radialPressure_secondDeriv_jump_rn`.
- **2D planar verification (`EuclideanSpace ℝ (Fin 2)`)**:
  `Papers.«arxiv-2309.07889».radialPressureOuterPlanar`,
  `Papers.«arxiv-2309.07889».radialPressurePlanar`,
  `Papers.«arxiv-2309.07889».isOuterPressurePDEOn_radialPressureOuterPlanar`,
  `Papers.«arxiv-2309.07889».isOuterPressurePDEOn_radialPressurePlanar`,
  `Papers.«arxiv-2309.07889».isPressurePDEOn_radialPressurePlanar_prolif`,
  `Papers.«arxiv-2309.07889».isPressurePDEOn_radialPressurePlanar_quiescent`,
  `Papers.«arxiv-2309.07889».isPressurePDEOn_radialPressurePlanar_necrotic`,
  `Papers.«arxiv-2309.07889».isInterfaceBC_radialPressurePlanar`.
- **Erratum 1 (`main.tex` lines 1125–1127)**:
  `Papers.«arxiv-2309.07889».erratum_1_printed_quiescent_deriv_mismatch`,
  `Papers.«arxiv-2309.07889».erratum_1_standardStationary_counterexample`.

## Source correspondence

- `main.tex` (`\label{subsec:linear_stability_analysis}`):
  - `\label{eq:PDE_front_velocity}`: `radialFrontVel`, `radialPressureProlifDeriv_at_rp_eq`.
  - `\label{eq:PDE_pressure_outerregion}`: `radialPressureOuter`,
    `isOuterPressurePDEOn_radialPressureOuterPlanar`.
  - `\label{eq:PDE_pressure_proliferatingregion}`: `radialPressureProlif`,
    `isPressurePDEOn_radialPressurePlanar_prolif`, `isInterfaceBC_radialPressurePlanar`.
  - Lines 1125–1127 (`p^(q)(r)`): repaired `radialPressureQuiescent` and printed
    `radialPressureQuiescentPrinted`, `isPressurePDEOn_radialPressurePlanar_quiescent`.
  - `\label{eq:PDE_pressure_necroticregion}`: `radialPressureNecrotic`,
    `isPressurePDEOn_radialPressurePlanar_necrotic`.

## Formalization notes

1. `main.tex` lines 1125–1127 (`p^(q)(r)`): the printed formula omits `μ_death`, breaking `C¹`
   matching at `r_q` and `r_n` whenever `μ_death ≠ 1` and `r_n > 0`; repaired in
   `radialPressureQuiescent` and witnessed on `standardStationaryParams` /
   `standardStationaryRadii` by `erratum_1_standardStationary_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open EuclideanGeometry Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Radial Front Velocity and Unperturbed Pressure Branches -/

section RadialPressure

/-- Radial front velocity `r_p' = -(1 / (2 r_p)) (μ_death r_n² + r_q² - r_p²)`
(`eq:PDE_front_velocity`). -/
def radialFrontVel (muDeath rn rq rp : ℝ) : ℝ :=
  -(1 / (2 * rp)) * (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2)

theorem radialFrontVel_def (muDeath rn rq rp : ℝ) :
    radialFrontVel muDeath rn rq rp = -(1 / (2 * rp)) * (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) :=
  rfl

@[simp]
theorem radialFrontVel_eq_radialVolumeDeriv_div (muDeath rn rq rp : ℝ) :
    radialFrontVel muDeath rn rq rp = radialVolumeDeriv muDeath rn rq rp / (2 * rp) := by
  rw [radialFrontVel_def, radialVolumeDeriv_def]; ring

theorem radialFrontVel_stationary {muDeath rn rq rp : ℝ}
    (hstat : radialVolumeDeriv muDeath rn rq rp = 0) :
    radialFrontVel muDeath rn rq rp = 0 := by
  simp [hstat]

/-- External radial pressure `p^(ext)(r) = ((μ_death r_n² + r_q² - r_p²) / (2 D_ext)) log r`. -/
def radialPressureOuter (dExt muDeath rn rq rp r : ℝ) : ℝ :=
  (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt) * Real.log r

theorem radialPressureOuter_def (dExt muDeath rn rq rp r : ℝ) :
    radialPressureOuter dExt muDeath rn rq rp r =
      (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt) * Real.log r :=
  rfl

/-- Proliferating-rim radial pressure `p^(p)(r)` with Young--Laplace capillary overpressure
`+σ / r_p` (matching `-σ C` for clockwise boundary curvature `C = -1 / r_p`). -/
def radialPressureProlif (dExt muDeath sigma rn rq rp r : ℝ) : ℝ :=
  (muDeath * rn ^ 2 + rq ^ 2) / 2 * Real.log (r / rp) - (r ^ 2 - rp ^ 2) / 4 +
    radialPressureOuter dExt muDeath rn rq rp rp + sigma / rp

theorem radialPressureProlif_def (dExt muDeath sigma rn rq rp r : ℝ) :
    radialPressureProlif dExt muDeath sigma rn rq rp r =
      (muDeath * rn ^ 2 + rq ^ 2) / 2 * Real.log (r / rp) - (r ^ 2 - rp ^ 2) / 4 +
        radialPressureOuter dExt muDeath rn rq rp rp + sigma / rp :=
  rfl

/-- Repaired quiescent radial pressure `p^(q)(r) = p^(p)(r_q) + (μ_death r_n² / 2) log(r / r_q)`. -/
def radialPressureQuiescent (dExt muDeath sigma rn rq rp r : ℝ) : ℝ :=
  radialPressureProlif dExt muDeath sigma rn rq rp rq + (muDeath * rn ^ 2) / 2 * Real.log (r / rq)

theorem radialPressureQuiescent_def (dExt muDeath sigma rn rq rp r : ℝ) :
    radialPressureQuiescent dExt muDeath sigma rn rq rp r =
      radialPressureProlif dExt muDeath sigma rn rq rp rq +
        (muDeath * rn ^ 2) / 2 * Real.log (r / rq) :=
  rfl

/-- Printed quiescent radial pressure formula from `main.tex` (`(1/2) r_n² log(r / r_q)`), omitting
`μ_death`. -/
def radialPressureQuiescentPrinted (dExt muDeath sigma rn rq rp r : ℝ) : ℝ :=
  radialPressureProlif dExt muDeath sigma rn rq rp rq + (rn ^ 2) / 2 * Real.log (r / rq)

theorem radialPressureQuiescentPrinted_def (dExt muDeath sigma rn rq rp r : ℝ) :
    radialPressureQuiescentPrinted dExt muDeath sigma rn rq rp r =
      radialPressureProlif dExt muDeath sigma rn rq rp rq + (rn ^ 2) / 2 * Real.log (r / rq) :=
  rfl

/-- Necrotic-core radial pressure `p^(n)(r) = p^(q)(r_n) + (μ_death / 4) (r² - r_n²)`. -/
def radialPressureNecrotic (dExt muDeath sigma rn rq rp r : ℝ) : ℝ :=
  radialPressureQuiescent dExt muDeath sigma rn rq rp rn + muDeath / 4 * (r ^ 2 - rn ^ 2)

theorem radialPressureNecrotic_def (dExt muDeath sigma rn rq rp r : ℝ) :
    radialPressureNecrotic dExt muDeath sigma rn rq rp r =
      radialPressureQuiescent dExt muDeath sigma rn rq rp rn + muDeath / 4 * (r ^ 2 - rn ^ 2) :=
  rfl

/-- Piecewise radially symmetric tumor pressure profile across necrotic, quiescent, proliferating,
and exterior regions. -/
def radialPressure (dExt muDeath sigma rn rq rp r : ℝ) : ℝ :=
  if rp < r then radialPressureOuter dExt muDeath rn rq rp r
  else if rq ≤ r then radialPressureProlif dExt muDeath sigma rn rq rp r
  else if rn ≤ r then radialPressureQuiescent dExt muDeath sigma rn rq rp r
  else radialPressureNecrotic dExt muDeath sigma rn rq rp r

theorem radialPressure_def (dExt muDeath sigma rn rq rp r : ℝ) :
    radialPressure dExt muDeath sigma rn rq rp r =
      if rp < r then radialPressureOuter dExt muDeath rn rq rp r
      else if rq ≤ r then radialPressureProlif dExt muDeath sigma rn rq rp r
      else if rn ≤ r then radialPressureQuiescent dExt muDeath sigma rn rq rp r
      else radialPressureNecrotic dExt muDeath sigma rn rq rp r :=
  rfl

@[simp]
theorem radialPressure_of_lt {dExt muDeath sigma rn rq rp r : ℝ} (h : rp < r) :
    radialPressure dExt muDeath sigma rn rq rp r = radialPressureOuter dExt muDeath rn rq rp r := by
  simp [radialPressure_def, h]

@[simp]
theorem radialPressure_prolif_eq {dExt muDeath sigma rn rq rp r : ℝ} (h₁ : rq ≤ r)
    (h₂ : r ≤ rp) :
    radialPressure dExt muDeath sigma rn rq rp r =
      radialPressureProlif dExt muDeath sigma rn rq rp r := by
  simp [radialPressure_def, not_lt.mpr h₂, h₁]

@[simp]
theorem radialPressure_quiescent_eq {dExt muDeath sigma rn rq rp r : ℝ} (hrqp : rq ≤ rp)
    (h₁ : rn ≤ r) (h₂ : r < rq) :
    radialPressure dExt muDeath sigma rn rq rp r =
      radialPressureQuiescent dExt muDeath sigma rn rq rp r := by
  simp [radialPressure_def, not_lt.mpr (h₂.le.trans hrqp), not_le.mpr h₂, h₁]

@[simp]
theorem radialPressure_necrotic_eq {dExt muDeath sigma rn rq rp r : ℝ} (hrq : rn ≤ rq)
    (hrp : rq ≤ rp) (h : r < rn) :
    radialPressure dExt muDeath sigma rn rq rp r =
      radialPressureNecrotic dExt muDeath sigma rn rq rp r := by
  have h1 : r ≤ rp := (h.trans_le (hrq.trans hrp)).le
  have h2 : r < rq := h.trans_le hrq
  simp [radialPressure_def, not_lt.mpr h1, not_le.mpr h2, not_le.mpr h]

/-- Radial first-derivative formula for `radialPressureOuter`. -/
def radialPressureOuterDeriv (dExt muDeath rn rq rp r : ℝ) : ℝ :=
  (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt * r)

/-- Radial first-derivative formula for `radialPressureProlif`. -/
def radialPressureProlifDeriv (muDeath rn rq r : ℝ) : ℝ :=
  (muDeath * rn ^ 2 + rq ^ 2) / (2 * r) - r / 2

/-- Radial first-derivative formula for `radialPressureQuiescent`. -/
def radialPressureQuiescentDeriv (muDeath rn r : ℝ) : ℝ :=
  (muDeath * rn ^ 2) / (2 * r)

/-- Radial first-derivative formula for `radialPressureNecrotic`. -/
def radialPressureNecroticDeriv (muDeath r : ℝ) : ℝ :=
  (muDeath / 2) * r

theorem radialPressureOuterDeriv_def (dExt muDeath rn rq rp r : ℝ) :
    radialPressureOuterDeriv dExt muDeath rn rq rp r =
      (muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt * r) := rfl

theorem radialPressureProlifDeriv_def (muDeath rn rq r : ℝ) :
    radialPressureProlifDeriv muDeath rn rq r =
      (muDeath * rn ^ 2 + rq ^ 2) / (2 * r) - r / 2 := rfl

theorem radialPressureQuiescentDeriv_def (muDeath rn r : ℝ) :
    radialPressureQuiescentDeriv muDeath rn r = (muDeath * rn ^ 2) / (2 * r) := rfl

theorem radialPressureNecroticDeriv_def (muDeath r : ℝ) :
    radialPressureNecroticDeriv muDeath r = (muDeath / 2) * r := rfl

private lemma hasDerivAt_log_div_const {r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (t / c)) r⁻¹ r := by
  refine (((hasDerivAt_id r).div_const c).log (div_ne_zero hr hc)).congr_deriv ?_
  rw [id_eq]; field_simp [hc]

theorem hasDerivAt_radialPressureOuter (dExt muDeath rn rq rp : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialPressureOuter dExt muDeath rn rq rp)
      (radialPressureOuterDeriv dExt muDeath rn rq rp r) r := by
  have hfn : radialPressureOuter dExt muDeath rn rq rp =
      fun t ↦ ((muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt)) * Real.log t := rfl
  rw [hfn, radialPressureOuterDeriv_def]
  refine ((Real.hasDerivAt_log hr).const_mul _).congr_deriv ?_
  ring

theorem hasDerivAt_radialPressureOuterDeriv (dExt muDeath rn rq rp : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialPressureOuterDeriv dExt muDeath rn rq rp)
      (-((muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt * r ^ 2))) r := by
  have hfn : radialPressureOuterDeriv dExt muDeath rn rq rp =
      fun t ↦ ((muDeath * rn ^ 2 + rq ^ 2 - rp ^ 2) / (2 * dExt)) * t⁻¹ := by
    ext t; rw [radialPressureOuterDeriv_def]; ring
  rw [hfn]
  refine ((hasDerivAt_inv hr).const_mul _).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialPressureProlif (dExt muDeath sigma rn rq : ℝ) {rp r : ℝ}
    (hrp : rp ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (radialPressureProlif dExt muDeath sigma rn rq rp)
      (radialPressureProlifDeriv muDeath rn rq r) r := by
  have hfn : radialPressureProlif dExt muDeath sigma rn rq rp =
      fun t ↦ ((muDeath * rn ^ 2 + rq ^ 2) / 2) * Real.log (t / rp) - (t ^ 2 - rp ^ 2) / 4 +
        (radialPressureOuter dExt muDeath rn rq rp rp + sigma / rp) := by
    ext t; rw [radialPressureProlif_def]; ring
  rw [hfn, radialPressureProlifDeriv_def]
  have hlog := (hasDerivAt_log_div_const hr hrp).const_mul ((muDeath * rn ^ 2 + rq ^ 2) / 2)
  have hquad := ((hasDerivAt_pow 2 r).sub_const (rp ^ 2)).div_const 4
  refine ((hlog.fun_sub hquad).add_const _).congr_deriv ?_
  field_simp [hr]; ring

theorem hasDerivAt_radialPressureProlifDeriv (muDeath rn rq : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialPressureProlifDeriv muDeath rn rq)
      (-((muDeath * rn ^ 2 + rq ^ 2) / (2 * r ^ 2)) - 1 / 2) r := by
  have hfn : radialPressureProlifDeriv muDeath rn rq =
      fun t ↦ ((muDeath * rn ^ 2 + rq ^ 2) / 2) * t⁻¹ - (1 / 2) * t := by
    ext t; rw [radialPressureProlifDeriv_def]; ring
  rw [hfn]
  refine (((hasDerivAt_inv hr).const_mul _).fun_sub ((hasDerivAt_id r).const_mul _)).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialPressureQuiescent (dExt muDeath sigma rn rp : ℝ) {rq r : ℝ}
    (hrq : rq ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (radialPressureQuiescent dExt muDeath sigma rn rq rp)
      (radialPressureQuiescentDeriv muDeath rn r) r := by
  have hfn : radialPressureQuiescent dExt muDeath sigma rn rq rp =
      fun t ↦ radialPressureProlif dExt muDeath sigma rn rq rp rq +
        ((muDeath * rn ^ 2) / 2) * Real.log (t / rq) := rfl
  rw [hfn, radialPressureQuiescentDeriv_def]
  refine (((hasDerivAt_log_div_const hr hrq).const_mul _).const_add _).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialPressureQuiescentDeriv (muDeath rn : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialPressureQuiescentDeriv muDeath rn)
      (-((muDeath * rn ^ 2) / (2 * r ^ 2))) r := by
  have hfn : radialPressureQuiescentDeriv muDeath rn =
      fun t ↦ ((muDeath * rn ^ 2) / 2) * t⁻¹ := by
    ext t; rw [radialPressureQuiescentDeriv_def]; ring
  rw [hfn]
  refine ((hasDerivAt_inv hr).const_mul _).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialPressureQuiescentPrinted (dExt muDeath sigma rn rp : ℝ) {rq r : ℝ}
    (hrq : rq ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (radialPressureQuiescentPrinted dExt muDeath sigma rn rq rp)
      ((rn ^ 2) / (2 * r)) r := by
  have hfn : radialPressureQuiescentPrinted dExt muDeath sigma rn rq rp =
      fun t ↦ radialPressureProlif dExt muDeath sigma rn rq rp rq +
        (rn ^ 2 / 2) * Real.log (t / rq) := rfl
  rw [hfn]
  refine (((hasDerivAt_log_div_const hr hrq).const_mul _).const_add _).congr_deriv ?_
  field_simp [hr]

theorem hasDerivAt_radialPressureNecrotic (dExt muDeath sigma rn rq rp r : ℝ) :
    HasDerivAt (radialPressureNecrotic dExt muDeath sigma rn rq rp)
      (radialPressureNecroticDeriv muDeath r) r := by
  have hfn : radialPressureNecrotic dExt muDeath sigma rn rq rp =
      fun t ↦ radialPressureQuiescent dExt muDeath sigma rn rq rp rn +
        (muDeath / 4) * (t ^ 2 - rn ^ 2) := rfl
  rw [hfn, radialPressureNecroticDeriv_def]
  refine ((((hasDerivAt_pow 2 r).sub_const (rn ^ 2)).const_mul (muDeath / 4)).const_add
    _).congr_deriv ?_
  ring

theorem hasDerivAt_radialPressureNecroticDeriv (muDeath r : ℝ) :
    HasDerivAt (radialPressureNecroticDeriv muDeath) (muDeath / 2) r := by
  have hfn : radialPressureNecroticDeriv muDeath = fun t ↦ (muDeath / 2) * t := rfl
  rw [hfn]
  simpa using (hasDerivAt_id r).const_mul (muDeath / 2)

@[simp]
theorem radialPressureProlif_at_rp (dExt muDeath sigma rn rq : ℝ) {rp : ℝ} (hrp : rp ≠ 0) :
    radialPressureProlif dExt muDeath sigma rn rq rp rp =
      radialPressureOuter dExt muDeath rn rq rp rp + sigma / rp := by
  simp [radialPressureProlif_def, div_self hrp]

@[simp]
theorem radialPressureQuiescent_at_rq (dExt muDeath sigma rn rp : ℝ) {rq : ℝ} (hrq : rq ≠ 0) :
    radialPressureQuiescent dExt muDeath sigma rn rq rp rq =
      radialPressureProlif dExt muDeath sigma rn rq rp rq := by
  simp [radialPressureQuiescent_def, div_self hrq]

@[simp]
theorem radialPressureNecrotic_at_rn (dExt muDeath sigma rn rq rp : ℝ) :
    radialPressureNecrotic dExt muDeath sigma rn rq rp rn =
      radialPressureQuiescent dExt muDeath sigma rn rq rp rn := by
  simp [radialPressureNecrotic_def]

theorem radialPressureProlifDeriv_at_rp_eq (muDeath rn rq rp : ℝ) :
    radialPressureProlifDeriv muDeath rn rq rp = -radialFrontVel muDeath rn rq rp := by
  rw [radialPressureProlifDeriv_def, radialFrontVel_def]
  by_cases hrp : rp = 0
  · simp [hrp]
  · field_simp [hrp]

theorem radialPressureProlifDeriv_eq_flux_outer {dExt : ℝ} (hd : dExt ≠ 0)
    (muDeath rn rq rp : ℝ) :
    radialPressureProlifDeriv muDeath rn rq rp =
      dExt * radialPressureOuterDeriv dExt muDeath rn rq rp rp := by
  rw [radialPressureProlifDeriv_def, radialPressureOuterDeriv_def]
  by_cases hrp : rp = 0
  · simp [hrp]
  · field_simp [hd, hrp]

theorem radialPressureProlifDeriv_at_rq_eq (muDeath rn : ℝ) {rq : ℝ} (hrq : rq ≠ 0) :
    radialPressureProlifDeriv muDeath rn rq rq = radialPressureQuiescentDeriv muDeath rn rq := by
  rw [radialPressureProlifDeriv_def, radialPressureQuiescentDeriv_def]
  field_simp [hrq]; ring

theorem radialPressureQuiescentDeriv_at_rn_eq (muDeath : ℝ) {rn : ℝ} (hrn : rn ≠ 0) :
    radialPressureQuiescentDeriv muDeath rn rn = radialPressureNecroticDeriv muDeath rn := by
  rw [radialPressureQuiescentDeriv_def, radialPressureNecroticDeriv_def]
  field_simp [hrn]

/-- Second-derivative jump at `r_q`: `p_q''(r_q) - p_p''(r_q) = 1`. -/
theorem radialPressure_secondDeriv_jump_rq (muDeath rn : ℝ) {rq : ℝ} (hrq : rq ≠ 0) :
    deriv (radialPressureQuiescentDeriv muDeath rn) rq -
      deriv (radialPressureProlifDeriv muDeath rn rq) rq = 1 := by
  rw [(hasDerivAt_radialPressureQuiescentDeriv muDeath rn hrq).deriv,
    (hasDerivAt_radialPressureProlifDeriv muDeath rn rq hrq).deriv]
  field_simp [hrq]; ring

/-- Second-derivative jump at `r_n`: `p_n''(r_n) - p_q''(r_n) = μ_death`. -/
theorem radialPressure_secondDeriv_jump_rn (muDeath : ℝ) {rn : ℝ} (hrn : rn ≠ 0) :
    deriv (radialPressureNecroticDeriv muDeath) rn -
      deriv (radialPressureQuiescentDeriv muDeath rn) rn = muDeath := by
  rw [(hasDerivAt_radialPressureNecroticDeriv muDeath rn).deriv,
    (hasDerivAt_radialPressureQuiescentDeriv muDeath rn hrn).deriv]
  field_simp [hrn]; ring

/-- Planar external radial pressure field `x ↦ radialPressureOuter dExt muDeath rn rq rp ‖x‖`. -/
def radialPressureOuterPlanar (dExt muDeath rn rq rp : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialPressureOuter dExt muDeath rn rq rp ‖x‖

theorem radialPressureOuterPlanar_def (dExt muDeath rn rq rp : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialPressureOuterPlanar dExt muDeath rn rq rp x =
      radialPressureOuter dExt muDeath rn rq rp ‖x‖ :=
  rfl

/-- Planar radially symmetric tumor pressure field `x ↦ radialPressure ... ‖x‖`. -/
def radialPressurePlanar (dExt muDeath sigma rn rq rp : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialPressure dExt muDeath sigma rn rq rp ‖x‖

theorem radialPressurePlanar_def (dExt muDeath sigma rn rq rp : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialPressurePlanar dExt muDeath sigma rn rq rp x =
      radialPressure dExt muDeath sigma rn rq rp ‖x‖ :=
  rfl

private lemma harmonicOnNhd_log_norm_plane :
    HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) ({0}ᶜ : Set _) := by
  simpa using TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
    (E := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin 0

private lemma harmonicOnNhd_const_mul_log_norm (c : ℝ) :
    HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * Real.log ‖y‖) ({0}ᶜ : Set _) :=
  fun x hx ↦ (harmonicOnNhd_log_norm_plane x hx).const_smul

private lemma radial_quad_contDiffAt_laplacian (c₀ a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2) x ∧
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2) x = 4 * a := by
  have hc₀ : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) x := contDiffAt_const
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.const_smul a
  refine ⟨hc₀.add hq, ?_⟩
  have hsum : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2) =
      (fun _ ↦ c₀) + (fun y ↦ a * ‖y‖ ^ 2) := rfl
  have hsmul : (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * ‖y‖ ^ 2) =
      a • (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := rfl
  rw [hsum, hc₀.laplacian_add hq, laplacian_const, Pi.zero_apply, zero_add, hsmul,
    laplacian_smul a (contDiff_norm_sq ℝ).contDiffAt, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat, smul_eq_mul]; ring

private lemma radial_quad_log_contDiffAt_laplacian (c₀ a b : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 + b * Real.log ‖y‖) x ∧
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 + b * Real.log ‖y‖) x = 4 * a := by
  obtain ⟨hq_cd, hq_lap⟩ := radial_quad_contDiffAt_laplacian c₀ a x
  have hlog : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ b * Real.log ‖y‖) x :=
    harmonicOnNhd_const_mul_log_norm b x (by simpa using hx)
  refine ⟨hq_cd.add hlog.1, ?_⟩
  have hsum : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 + b * Real.log ‖y‖) =
      (fun y ↦ c₀ + a * ‖y‖ ^ 2) + (fun y ↦ b * Real.log ‖y‖) := rfl
  rw [hsum, hq_cd.laplacian_add hlog.1, hq_lap, hlog.2.self_of_nhds, Pi.zero_apply, add_zero]

/-- Planar verification of `eq:outer_pressure_finite` on `{x | ‖x‖ ≠ 0}` for
`radialPressureOuterPlanar`. -/
theorem isOuterPressurePDEOn_radialPressureOuterPlanar (dExt muDeath rn rq rp : ℝ) :
    IsOuterPressurePDEOn ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ)
      (radialPressureOuterPlanar dExt muDeath rn rq rp) := by
  rw [← harmonicOnNhd_iff_isOuterPressurePDEOn isOpen_compl_singleton]
  exact harmonicOnNhd_const_mul_log_norm _

/-- Planar verification of `eq:outer_pressure_finite` on `{x | r_p < ‖x‖}` for
`radialPressurePlanar`. -/
theorem isOuterPressurePDEOn_radialPressurePlanar (dExt muDeath sigma rn rq : ℝ) {rp : ℝ}
    (hrp : 0 ≤ rp) :
    IsOuterPressurePDEOn {x : EuclideanSpace ℝ (Fin 2) | rp < ‖x‖}
      (radialPressurePlanar dExt muDeath sigma rn rq rp) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | rp < ‖x‖} :=
    isOpen_Ioi.preimage continuous_norm
  rw [← harmonicOnNhd_iff_isOuterPressurePDEOn hopen]
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hrp.trans_lt hx)
  have hev : radialPressurePlanar dExt muDeath sigma rn rq rp =ᶠ[𝓝 x]
      radialPressureOuterPlanar dExt muDeath rn rq rp := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [radialPressurePlanar_def, radialPressure_of_lt hy, radialPressureOuterPlanar_def]
  exact (harmonicAt_congr_nhds hev).mpr (harmonicOnNhd_const_mul_log_norm _ x (by simpa using hx0))

/-- Planar verification of `eq:PDE_pressure_law` in the proliferating annulus
`{x | r_q < ‖x‖ ∧ ‖x‖ < r_p}` coupled with `radialOxygenPlanar`. -/
theorem isPressurePDEOn_radialPressurePlanar_prolif {par : TumorParams} (hpar : par.IsPositive)
    (hd : par.d = 1) (hmup : par.muProl = 1) {rn rq rp : ℝ}
    (hrn : 0 ≤ rn) (hrnq : rn ≤ rq) (heqs : HasRadialOxygenEqs par rn rq rp) :
    IsPressurePDEOn par {x : EuclideanSpace ℝ (Fin 2) | rq < ‖x‖ ∧ ‖x‖ < rp}
      (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp)
      (radialOxygenPlanar par.lam par.kappaDeath rn rp) (fun _ ↦ 1) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | rq < ‖x‖ ∧ ‖x‖ < rp} :=
    isOpen_Ioo.preimage continuous_norm
  let c0 : ℝ := -((par.muDeath * rn ^ 2 + rq ^ 2) / 2) * Real.log rp + rp ^ 2 / 4 +
    radialPressureOuter par.dExt par.muDeath rn rq rp rp + par.sigma / rp
  have hev : ∀ x : EuclideanSpace ℝ (Fin 2), rq < ‖x‖ ∧ ‖x‖ < rp →
      radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp =ᶠ[𝓝 x]
        fun y ↦ c0 + (-1 / 4) * ‖y‖ ^ 2 +
          ((par.muDeath * rn ^ 2 + rq ^ 2) / 2) * Real.log ‖y‖ := fun x hx ↦ by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy_pos : 0 < ‖y‖ := (hrn.trans hrnq).trans_lt hy.1
      have hrp_pos : 0 < rp := hy_pos.trans hy.2
      rw [radialPressurePlanar_def, radialPressure_prolif_eq hy.1.le hy.2.le,
        radialPressureProlif_def, Real.log_div hy_pos.ne' hrp_pos.ne']
      dsimp only [c0]; ring
  rw [isPressurePDEOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := norm_pos_iff.mp ((hrn.trans hrnq).trans_lt hx.1)
    exact ((radial_quad_log_contDiffAt_laplacian c0 (-1 / 4)
      ((par.muDeath * rn ^ 2 + rq ^ 2) / 2) hx0).1.congr_of_eventuallyEq
      (hev x hx)).contDiffWithinAt
  · have hx0 : x ≠ 0 := norm_pos_iff.mp ((hrn.trans hrnq).trans_lt hx.1)
    have hlap : Δ (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp) x = -1 := by
      rw [(laplacian_congr_nhds (hev x hx)).self_of_nhds,
        (radial_quad_log_contDiffAt_laplacian c0 (-1 / 4)
          ((par.muDeath * rn ^ 2 + rq ^ 2) / 2) hx0).2]
      ring
    have hc_ge : par.kappaProl ≤ radialOxygenPlanar par.lam par.kappaDeath rn rp x := by
      have hst := strictMonoOn_radialOxygen_Icc (kappaDeath := par.kappaDeath) hpar.lam_pos hrn
        ⟨hrnq, (hx.1.trans hx.2).le⟩ ⟨hrnq.trans hx.1.le, hx.2.le⟩ hx.1
      rw [radialOxygen_at_rq hpar.lam_pos.ne' hrnq (hx.1.trans hx.2).le heqs] at hst
      exact hst.le
    rw [hlap, tumorSource_of_kappaProl_le par hc_ge 1, hd, hmup]
    norm_num

/-- Planar verification of `eq:PDE_pressure_law` in the quiescent annulus
`{x | r_n < ‖x‖ ∧ ‖x‖ < r_q}` coupled with `radialOxygenPlanar`. -/
theorem isPressurePDEOn_radialPressurePlanar_quiescent {par : TumorParams} (hpar : par.IsPositive)
    {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrp : rq ≤ rp)
    (heqs : HasRadialOxygenEqs par rn rq rp) :
    IsPressurePDEOn par {x : EuclideanSpace ℝ (Fin 2) | rn < ‖x‖ ∧ ‖x‖ < rq}
      (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp)
      (radialOxygenPlanar par.lam par.kappaDeath rn rp) (fun _ ↦ 1) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | rn < ‖x‖ ∧ ‖x‖ < rq} :=
    isOpen_Ioo.preimage continuous_norm
  let c0 : ℝ := radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp rq -
    ((par.muDeath * rn ^ 2) / 2) * Real.log rq
  have hev : ∀ x : EuclideanSpace ℝ (Fin 2), rn < ‖x‖ ∧ ‖x‖ < rq →
      radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp =ᶠ[𝓝 x]
        fun y ↦ c0 + 0 * ‖y‖ ^ 2 + ((par.muDeath * rn ^ 2) / 2) * Real.log ‖y‖ := fun x hx ↦ by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy_pos : 0 < ‖y‖ := hrn.trans_lt hy.1
      have hrq_pos : 0 < rq := hy_pos.trans hy.2
      rw [radialPressurePlanar_def, radialPressure_quiescent_eq hrp hy.1.le hy.2,
        radialPressureQuiescent_def, Real.log_div hy_pos.ne' hrq_pos.ne']
      dsimp only [c0]; ring
  rw [isPressurePDEOn_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (hrn.trans_lt hx.1)
    exact ((radial_quad_log_contDiffAt_laplacian c0 0
      ((par.muDeath * rn ^ 2) / 2) hx0).1.congr_of_eventuallyEq (hev x hx)).contDiffWithinAt
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (hrn.trans_lt hx.1)
    have hlap : Δ (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp) x = 0 := by
      rw [(laplacian_congr_nhds (hev x hx)).self_of_nhds,
        (radial_quad_log_contDiffAt_laplacian c0 0 ((par.muDeath * rn ^ 2) / 2) hx0).2]
      ring
    have hc_ge : par.kappaDeath ≤ radialOxygenPlanar par.lam par.kappaDeath rn rp x :=
      kappaDeath_le_radialOxygen hpar.lam_pos.le hpar.lam_pos.ne' hrn
        ((hx.1.trans hx.2).le.trans hrp) hx.1.le heqs
    have hc_lt : radialOxygenPlanar par.lam par.kappaDeath rn rp x < par.kappaProl := by
      have hst := strictMonoOn_radialOxygen_Icc (kappaDeath := par.kappaDeath) hpar.lam_pos hrn
        ⟨hx.1.le, hx.2.le.trans hrp⟩ ⟨(hx.1.trans hx.2).le, hrp⟩ hx.2
      rw [radialOxygen_at_rq hpar.lam_pos.ne' (hx.1.trans hx.2).le hrp heqs] at hst
      exact hst
    rw [hlap, tumorSource_of_kappaDeath_le_lt par hc_ge hc_lt 1]
    simp

/-- Planar verification of `eq:PDE_pressure_law` in the necrotic ball `Metric.ball 0 r_n` for any
subthreshold necrotic oxygen field `c < κ_death`. -/
theorem isPressurePDEOn_radialPressurePlanar_necrotic {par : TumorParams} (hpar : par.IsPositive)
    (hd : par.d = 1) {rn rq rp : ℝ} (hrq : rn ≤ rq) (hrp : rq ≤ rp)
    {c : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) rn,
      c x < par.kappaDeath) :
    IsPressurePDEOn par (Metric.ball 0 rn)
      (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp) c (fun _ ↦ 1) := by
  let c0 : ℝ := radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp rn -
    (par.muDeath / 4) * rn ^ 2
  have hev : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) rn,
      radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp =ᶠ[𝓝 x]
        fun y ↦ c0 + (par.muDeath / 4) * ‖y‖ ^ 2 := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [mem_ball_zero_iff] at hy
    rw [radialPressurePlanar_def, radialPressure_necrotic_eq hrq hrp hy, radialPressureNecrotic_def]
    dsimp only [c0]; ring
  rw [isPressurePDEOn_iff]
  refine ⟨fun x hx ↦ ((radial_quad_contDiffAt_laplacian c0 (par.muDeath / 4) x).1
    |>.congr_of_eventuallyEq (hev x hx)).contDiffWithinAt, fun x hx ↦ ?_⟩
  have hlap : Δ (radialPressurePlanar par.dExt par.muDeath par.sigma rn rq rp) x = par.muDeath := by
    rw [(laplacian_congr_nhds (hev x hx)).self_of_nhds,
      (radial_quad_contDiffAt_laplacian c0 (par.muDeath / 4) x).2]
    ring
  rw [hlap, tumorSource_of_lt_kappaDeath par hpar.kappaDeath_le_kappaProl (hc x hx) 1, hd]
  ring

/-- Planar verification of `IsInterfaceBC` (Young--Laplace jump, normal Darcy flux continuity, and
normal front velocity `eq:PDE_front_velocity`) on the circular boundary `r_p • polarUnitVec θ`. -/
theorem isInterfaceBC_radialPressurePlanar {par : TumorParams} (hd : par.d = 1)
    (hdExt : par.dExt ≠ 0) {rn rq rp : ℝ} (hrp : 0 < rp) (θ : ℝ) :
    IsInterfaceBC par
      (fun x ↦ radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp ‖x‖)
      (radialPressureOuterPlanar par.dExt par.muDeath rn rq rp)
      (rp • polarUnitVec θ) (polarUnitVec θ)
      (planarSignedCurvature (perturbedCurveCW rp 0 1 0) θ)
      (radialFrontVel par.muDeath rn rq rp) := by
  have hnorm : ‖rp • polarUnitVec θ‖ = rp := by
    rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hrp.le]
  have hcurv : planarSignedCurvature (perturbedCurveCW rp 0 1 0) θ = -1 / rp :=
    planarSignedCurvature_perturbedCurveCW_zero hrp 0 1 θ
  have hgrad_in : ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp ‖x‖) (rp • polarUnitVec θ) =
      radialPressureProlifDeriv par.muDeath rn rq rp • polarUnitVec θ :=
    gradient_comp_norm_polar hrp
      (hasDerivAt_radialPressureProlif par.dExt par.muDeath par.sigma rn rq hrp.ne' hrp.ne') θ
  have hgrad_out : ∇ (radialPressureOuterPlanar par.dExt par.muDeath rn rq rp)
      (rp • polarUnitVec θ) =
      radialPressureOuterDeriv par.dExt par.muDeath rn rq rp rp • polarUnitVec θ :=
    gradient_comp_norm_polar hrp
      (hasDerivAt_radialPressureOuter par.dExt par.muDeath rn rq rp hrp.ne') θ
  rw [isInterfaceBC_iff, radialPressureOuterPlanar_def, hnorm, hcurv,
    radialPressureProlif_at_rp par.dExt par.muDeath par.sigma rn rq hrp.ne']
  refine ⟨by ring, ?_, ?_⟩
  · rw [hgrad_in, hgrad_out, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow, mul_one, mul_one, hd, one_mul]
    exact radialPressureProlifDeriv_eq_flux_outer hdExt par.muDeath rn rq rp
  · rw [darcyVelocity_apply, hd, one_smul, hgrad_in, inner_neg_left, inner_smul_left,
      conj_trivial, real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow, mul_one,
      radialPressureProlifDeriv_at_rp_eq, neg_neg]

end RadialPressure

/-! ### 2. Source Erratum 1 (`main.tex` lines 1125–1127) -/

section SourceErratum

/-- **Erratum 1 (`main.tex` lines 1125–1127)**: whenever `μ_death ≠ 1`, `r_n ≠ 0`, and `r_q ≠ 0`,
the printed quiescent pressure formula `radialPressureQuiescentPrinted` fails to match the
derivatives of both `radialPressureProlif` at `r_q` and `radialPressureNecrotic` at `r_n`. -/
theorem erratum_1_printed_quiescent_deriv_mismatch {dExt muDeath sigma rn rq rp : ℝ}
    (hmu : muDeath ≠ 1) (hrn : rn ≠ 0) (hrq : rq ≠ 0) (hrp : rp ≠ 0) :
    deriv (radialPressureQuiescentPrinted dExt muDeath sigma rn rq rp) rq ≠
        deriv (radialPressureProlif dExt muDeath sigma rn rq rp) rq ∧
      deriv (radialPressureQuiescentPrinted dExt muDeath sigma rn rq rp) rn ≠
        deriv (radialPressureNecrotic dExt muDeath sigma rn rq rp) rn := by
  have h1 := (hasDerivAt_radialPressureQuiescentPrinted dExt muDeath sigma rn rp hrq hrq).deriv
  have h2 := (hasDerivAt_radialPressureProlif dExt muDeath sigma rn rq hrp hrq).deriv
  have h3 := (hasDerivAt_radialPressureQuiescentPrinted dExt muDeath sigma rn rp hrq hrn).deriv
  have h4 := (hasDerivAt_radialPressureNecrotic dExt muDeath sigma rn rq rp rn).deriv
  rw [h1, h2, radialPressureProlifDeriv_at_rq_eq muDeath rn hrq, radialPressureQuiescentDeriv_def,
    h3, h4, radialPressureNecroticDeriv_def]
  constructor
  · intro heq
    have hc := congrArg (fun z ↦ 2 * rq * z) heq
    field_simp [hrq] at hc
    exact hmu hc.symm
  · intro heq
    have hc := congrArg (fun z ↦ 2 * rn * z) heq
    field_simp [hrn] at hc
    exact hmu hc.symm

/-- **Erratum 1 counterexample on `standardStationaryParams` and `standardStationaryRadii`**: under
all standing positivity, oxygen threshold, and radial stationarity hypotheses, the printed
`radialPressureQuiescentPrinted` violates `C¹` pressure continuity at both `r_q = 1/4` and
`r_n = 1/8`. -/
theorem erratum_1_standardStationary_counterexample :
    let (rn, rq, rp) := standardStationaryRadii
    standardStationaryParams.IsPositive ∧
      HasRadialOxygenEqs standardStationaryParams rn rq rp ∧
      radialVolumeDeriv standardStationaryParams.muDeath rn rq rp = 0 ∧
      deriv (radialPressureQuiescentPrinted standardStationaryParams.dExt
        standardStationaryParams.muDeath standardStationaryParams.sigma rn rq rp) rq ≠
        deriv (radialPressureProlif standardStationaryParams.dExt
          standardStationaryParams.muDeath standardStationaryParams.sigma rn rq rp) rq ∧
      deriv (radialPressureQuiescentPrinted standardStationaryParams.dExt
        standardStationaryParams.muDeath standardStationaryParams.sigma rn rq rp) rn ≠
        deriv (radialPressureNecrotic standardStationaryParams.dExt
          standardStationaryParams.muDeath standardStationaryParams.sigma rn rq rp) rn := by
  have hm := erratum_1_printed_quiescent_deriv_mismatch
    (dExt := standardStationaryParams.dExt) (sigma := standardStationaryParams.sigma)
    (muDeath := standardStationaryParams.muDeath) (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3)
    (by rw [standardStationaryParams_muDeath]; norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨standardStationaryParams_isPositive, standardStationaryRadii_hasRadialOxygenEqs,
    standardStationaryRadii_stationary, hm.1, hm.2⟩

end SourceErratum

end Papers.arxiv_2309_07889

end
