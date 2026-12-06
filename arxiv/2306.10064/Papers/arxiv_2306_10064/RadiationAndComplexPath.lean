module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRational
public import Papers.arxiv_2306_10064.ElasticMedia

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radiation Regime Classification, Pole-Free Mapped Collocation, and Complex-Path Continuation

Phase velocity, five-regime radiation classification across sandwiched elastic half-spaces, linear
core and pole-free rational exterior Chebyshev--Gauss--Lobatto differentiation matrices, complex
analytic continuation of outgoing and conjugate-path incoming partial waves, and physical mode
filtering under standard Lean axioms.

## Main declarations

- `phaseVelocity` (`phaseVelocity_def`, `phaseVelocity_pos`), `sqTransverseAtPhaseSpeed`
  (`sqTransverseAtPhaseSpeed_def`, `sqTransverseAtPhaseSpeed_neg_iff`,
  `sqTransverseAtPhaseSpeed_eq_zero_iff`, `sqTransverseAtPhaseSpeed_pos_iff`),
  `IsMediumEvanescent`, `IsMediumShearRadiating`, `IsMediumFullyRadiating`,
  `five_regime_radiation_classification`, `epoxyAluminiumWaveguide_three_radiation_regimes`,
  `epoxyAluminium_singleMode_shearLeaky_regime`, `epoxyAluminium_singleMode_nonLeaky_regime`, and
  `asymmetricWaveguideWitness_five_radiation_regimes`.
- `coreCoordMap` (`coreCoordMap_def`, `bijOn_coreCoordMap_iff`), `coreCoordInv`
  (`coreCoordInv_def`), `bijOn_exteriorRightMap_iff`, `bijOn_exteriorLeftMap_iff`, `coreNode`
  (`coreNode_def`, `coreNode_zero`, `coreNode_last`), `coreDiffMatrix₁` (`coreDiffMatrix₁_def`,
  `coreDiffMatrix₁_mulVec_eval_poly`), `coreDiffMatrix₂` (`coreDiffMatrix₂_def`,
  `coreDiffMatrix₂_mulVec_eval_poly`), `rightExteriorDiff₁` (`rightExteriorDiff₁_def`,
  `rightExteriorDiff₁_last_row`), `rightExteriorDiff₂` (`rightExteriorDiff₂_def`,
  `rightExteriorDiff₂_last_row`), `leftExteriorDiff₁` (`leftExteriorDiff₁_def`,
  `leftExteriorDiff₁_zero_row`), and `leftExteriorDiff₂` (`leftExteriorDiff₂_def`,
  `leftExteriorDiff₂_zero_row`).
- `rightPartialWave` (`rightPartialWave_def`, `rightPartialWave_interface`), `leftPartialWave`
  (`leftPartialWave_def`, `leftPartialWave_interface`), `HasExteriorRayDecay`
  (`hasExteriorRayDecay_def`, `hasExteriorRayDecay_iff_pos`,
  `hasExteriorRayDecay_neg_star_star_iff`, `hasExteriorRayDecay_neg_star_of_re_eq_zero`,
  `not_hasExteriorRayDecay_neg_of_re_eq_zero`), `evanescent_sweep_decay`,
  `shearLeaky_sweep_decay`, `shearLeaky_sweep_decay_of_dispersion`, `fullyLeaky_sweep_decay`,
  `incoming_sweep_decay_conj`, and `IsAdmissiblePhysicalMode` (`isAdmissiblePhysicalMode_def`,
  `isAdmissiblePhysicalMode_iff`).

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`),
Section 3.1 (lines 218–298) and Section 4 (lines 327–329, 343, and 352).
-/

public section

namespace Papers.arxiv_2306_10064

open Polynomial.Chebyshev
open scoped Matrix Topology Polynomial

/-! ### Phase Velocity and Five-Region Radiation Classification -/

/-- Axial phase velocity `c_{ph} = ω / Re(k_x)` of a guided mode. -/
noncomputable def phaseVelocity (omega : ℝ) (kx : ℂ) : ℝ := omega / kx.re
/-- Definitional unfolding of `phaseVelocity`. -/
lemma phaseVelocity_def (omega : ℝ) : phaseVelocity omega = fun kx ↦ omega / kx.re := by rfl
/-- Evaluation formula for `phaseVelocity`. -/
@[simp, grind =] lemma phaseVelocity_apply (omega : ℝ) (kx : ℂ) :
    phaseVelocity omega kx = omega / kx.re := by rfl
/-- Strict positivity `0 < phaseVelocity omega kx` when `0 < omega` and `0 < kx.re`. -/
theorem phaseVelocity_pos {omega : ℝ} {kx : ℂ} (homega : 0 < omega) (hkx : 0 < kx.re) :
    0 < phaseVelocity omega kx := div_pos homega hkx

/-- Squared transverse wavenumber `(ω / c_b)^2 - (ω / c_{ph})^2` at phase speed `c_{ph}`. -/
noncomputable def sqTransverseAtPhaseSpeed (cBulk omega cph : ℝ) : ℝ :=
  (omega / cBulk) ^ 2 - (omega / cph) ^ 2
/-- Definitional unfolding of `sqTransverseAtPhaseSpeed`. -/
lemma sqTransverseAtPhaseSpeed_def (cBulk omega : ℝ) :
    sqTransverseAtPhaseSpeed cBulk omega = fun cph ↦ (omega / cBulk) ^ 2 - (omega / cph) ^ 2 := by
  rfl
/-- Evaluation formula for `sqTransverseAtPhaseSpeed`. -/
@[simp, grind =] lemma sqTransverseAtPhaseSpeed_apply (cBulk omega cph : ℝ) :
    sqTransverseAtPhaseSpeed cBulk omega cph = (omega / cBulk) ^ 2 - (omega / cph) ^ 2 := by rfl

private lemma sqTransverse_factor {cBulk omega cph : ℝ} (hcBulk : cBulk ≠ 0) (hcph : cph ≠ 0) :
    sqTransverseAtPhaseSpeed cBulk omega cph =
      (cph - cBulk) * (omega ^ 2 * (cph + cBulk) / (cBulk ^ 2 * cph ^ 2)) := by
  rw [sqTransverseAtPhaseSpeed_apply]; field_simp [hcBulk, hcph]; ring

/-- Subsonic evanescent sign characterization: `< 0 ↔ c_{ph} < c_b` for `0 < ω, c_b, c_{ph}`. -/
theorem sqTransverseAtPhaseSpeed_neg_iff {cBulk omega cph : ℝ}
    (homega : 0 < omega) (hcBulk : 0 < cBulk) (hcph : 0 < cph) :
    sqTransverseAtPhaseSpeed cBulk omega cph < 0 ↔ cph < cBulk := by
  have hfac : 0 < omega ^ 2 * (cph + cBulk) / (cBulk ^ 2 * cph ^ 2) := by positivity
  rw [sqTransverse_factor hcBulk.ne' hcph.ne']
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos (sub_neg.mpr h) hfac⟩
/-- Cutoff sign characterization: `= 0 ↔ c_{ph} = c_b` for `0 < ω, c_b, c_{ph}`. -/
theorem sqTransverseAtPhaseSpeed_eq_zero_iff {cBulk omega cph : ℝ}
    (homega : 0 < omega) (hcBulk : 0 < cBulk) (hcph : 0 < cph) :
    sqTransverseAtPhaseSpeed cBulk omega cph = 0 ↔ cph = cBulk := by
  have hfac : 0 < omega ^ 2 * (cph + cBulk) / (cBulk ^ 2 * cph ^ 2) := by positivity
  rw [sqTransverse_factor hcBulk.ne' hcph.ne', mul_eq_zero_iff_right hfac.ne', sub_eq_zero]
/-- Supersonic radiating sign characterization: `> 0 ↔ c_b < c_{ph}` for `0 < ω, c_b, c_{ph}`. -/
theorem sqTransverseAtPhaseSpeed_pos_iff {cBulk omega cph : ℝ}
    (homega : 0 < omega) (hcBulk : 0 < cBulk) (hcph : 0 < cph) :
    0 < sqTransverseAtPhaseSpeed cBulk omega cph ↔ cBulk < cph := by
  have hfac : 0 < omega ^ 2 * (cph + cBulk) / (cBulk ^ 2 * cph ^ 2) := by positivity
  rw [sqTransverse_factor hcBulk.ne' hcph.ne', mul_pos_iff_of_pos_right hfac, sub_pos]

/-- Evanescent half-space polarization: both squared transverse wavenumbers are `< 0`. -/
def IsMediumEvanescent (m : ElasticMedium) (omega cph : ℝ) : Prop :=
  sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
    sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph < 0
/-- Definitional unfolding of `IsMediumEvanescent`. -/
lemma isMediumEvanescent_def (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumEvanescent m omega cph ↔ sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
      sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph < 0 := by rfl
/-- Characterization of `IsMediumEvanescent`. -/
@[simp, grind =] lemma isMediumEvanescent_iff (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumEvanescent m omega cph ↔ sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
      sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph < 0 := by rfl

/-- Shear-radiating half-space polarization: longitudinal `< 0` and shear `> 0`. -/
def IsMediumShearRadiating (m : ElasticMedium) (omega cph : ℝ) : Prop :=
  sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
    0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph
/-- Definitional unfolding of `IsMediumShearRadiating`. -/
lemma isMediumShearRadiating_def (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumShearRadiating m omega cph ↔ sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
      0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph := by rfl
/-- Characterization of `IsMediumShearRadiating`. -/
@[simp, grind =] lemma isMediumShearRadiating_iff (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumShearRadiating m omega cph ↔ sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph < 0 ∧
      0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph := by rfl

/-- Fully-radiating half-space polarization: both squared transverse wavenumbers are `> 0`. -/
def IsMediumFullyRadiating (m : ElasticMedium) (omega cph : ℝ) : Prop :=
  0 < sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph ∧
    0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph
/-- Definitional unfolding of `IsMediumFullyRadiating`. -/
lemma isMediumFullyRadiating_def (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumFullyRadiating m omega cph ↔ 0 < sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph ∧
      0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph := by rfl
/-- Characterization of `IsMediumFullyRadiating`. -/
@[simp, grind =] lemma isMediumFullyRadiating_iff (m : ElasticMedium) (omega cph : ℝ) :
    IsMediumFullyRadiating m omega cph ↔ 0 < sqTransverseAtPhaseSpeed m.pWaveSpeed omega cph ∧
      0 < sqTransverseAtPhaseSpeed m.sWaveSpeed omega cph := by rfl

/-- Complete five-regime radiation sign classification across `0 < c_{t₂} ≤ c_{t₁} < c_{l₂} ≤
c_{l₁}` for `0 < ω` and `0 < c_{ph}`. -/
theorem five_regime_radiation_classification (w : SandwichedWaveguide)
    (hw : w.halfSpace₂.sWaveSpeed ≤ w.halfSpace₁.sWaveSpeed ∧
      w.halfSpace₁.sWaveSpeed < w.halfSpace₂.pWaveSpeed ∧
      w.halfSpace₂.pWaveSpeed ≤ w.halfSpace₁.pWaveSpeed)
    {omega cph : ℝ} (homega : 0 < omega) (hcph : 0 < cph) :
    ((IsMediumEvanescent w.halfSpace₁ omega cph ∧ IsMediumEvanescent w.halfSpace₂ omega cph) ↔
        cph < w.halfSpace₂.sWaveSpeed) ∧
      ((IsMediumEvanescent w.halfSpace₁ omega cph ∧
          IsMediumShearRadiating w.halfSpace₂ omega cph) ↔
        w.halfSpace₂.sWaveSpeed < cph ∧ cph < w.halfSpace₁.sWaveSpeed) ∧
      ((IsMediumShearRadiating w.halfSpace₁ omega cph ∧
          IsMediumShearRadiating w.halfSpace₂ omega cph) ↔
        w.halfSpace₁.sWaveSpeed < cph ∧ cph < w.halfSpace₂.pWaveSpeed) ∧
      ((IsMediumShearRadiating w.halfSpace₁ omega cph ∧
          IsMediumFullyRadiating w.halfSpace₂ omega cph) ↔
        w.halfSpace₂.pWaveSpeed < cph ∧ cph < w.halfSpace₁.pWaveSpeed) ∧
      ((IsMediumFullyRadiating w.halfSpace₁ omega cph ∧
          IsMediumFullyRadiating w.halfSpace₂ omega cph) ↔ w.halfSpace₁.pWaveSpeed < cph) := by
  simp only [isMediumEvanescent_iff, isMediumShearRadiating_iff, isMediumFullyRadiating_iff,
    sqTransverseAtPhaseSpeed_neg_iff homega _ hcph,
    sqTransverseAtPhaseSpeed_pos_iff homega _ hcph, w.halfSpace₁.pWaveSpeed_pos,
    w.halfSpace₁.sWaveSpeed_pos, w.halfSpace₂.pWaveSpeed_pos, w.halfSpace₂.sWaveSpeed_pos]
  exact ⟨⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h⟩⟩⟩,
    ⟨fun h ↦ ⟨h.2.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith, h.2⟩, ⟨by linarith, h.1⟩⟩⟩,
    ⟨fun h ↦ ⟨h.1.2, h.2.1⟩, fun h ↦ ⟨⟨by linarith, h.1⟩, ⟨h.2, by linarith⟩⟩⟩,
    ⟨fun h ↦ ⟨h.2.1, h.1.1⟩, fun h ↦ ⟨⟨h.2, by linarith⟩, ⟨h.1, by linarith⟩⟩⟩,
    ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩

/-- Symmetric three-region phase-velocity partition on `epoxyAluminiumWaveguide` over the
nonempty intervals `(0, 312 / 100)`, `(312 / 100, 633 / 100)`, and `(633 / 100, ∞)`. -/
theorem epoxyAluminiumWaveguide_three_radiation_regimes {omega : ℝ} (homega : 0 < omega) :
    let w := epoxyAluminiumWaveguide
    (Set.Ioo (0 : ℝ) (312 / 100)).Nonempty ∧ (Set.Ioo (312 / 100 : ℝ) (633 / 100)).Nonempty ∧
      (Set.Ioi (633 / 100 : ℝ)).Nonempty ∧
      Set.Ioo w.halfSpace₂.sWaveSpeed w.halfSpace₁.sWaveSpeed = ∅ ∧
      Set.Ioo w.halfSpace₂.pWaveSpeed w.halfSpace₁.pWaveSpeed = ∅ ∧
      (∀ cph ∈ Set.Ioo (0 : ℝ) (312 / 100),
        IsMediumEvanescent w.halfSpace₁ omega cph ∧ IsMediumEvanescent w.halfSpace₂ omega cph) ∧
      (∀ cph ∈ Set.Ioo (312 / 100 : ℝ) (633 / 100),
        IsMediumShearRadiating w.halfSpace₁ omega cph ∧
          IsMediumShearRadiating w.halfSpace₂ omega cph) ∧
      (∀ cph ∈ Set.Ioi (633 / 100 : ℝ), IsMediumFullyRadiating w.halfSpace₁ omega cph ∧
        IsMediumFullyRadiating w.halfSpace₂ omega cph) := by
  intro w; have hw := epoxyAluminiumWaveguide_speed_ordering
  exact ⟨⟨1, by norm_num⟩, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, by simp [w], by simp [w],
    fun cph hc ↦ (five_regime_radiation_classification w hw homega hc.1).1.mpr
      (by simpa [w] using hc.2),
    fun cph hc ↦ (five_regime_radiation_classification w hw homega (by linarith [hc.1])).2.2.1.mpr
      (by simpa [w] using hc), fun cph hc ↦ (five_regime_radiation_classification w hw homega
        (by simp only [Set.mem_Ioi] at hc; linarith)).2.2.2.2.mpr (by simpa [w] using hc)⟩

/-- Single-mode shear-leaky excitation regime at `c_{ph} = 5.98` (`3.12 < 5.98 < 6.33`) on
`epoxyAluminiumWaveguide`. -/
theorem epoxyAluminium_singleMode_shearLeaky_regime {omega : ℝ} (homega : 0 < omega) :
    IsMediumShearRadiating epoxyAluminiumWaveguide.halfSpace₁ omega (598 / 100) ∧
      IsMediumShearRadiating epoxyAluminiumWaveguide.halfSpace₂ omega (598 / 100) :=
  (epoxyAluminiumWaveguide_three_radiation_regimes homega).2.2.2.2.2.2.1 (598 / 100)
    (by rw [Set.mem_Ioo]; norm_num)

/-- Single-mode non-leaky evanescent excitation regime at `c_{ph} = 1.50` (`0 < 1.50 < 3.12`) on
`epoxyAluminiumWaveguide`. -/
theorem epoxyAluminium_singleMode_nonLeaky_regime {omega : ℝ} (homega : 0 < omega) :
    IsMediumEvanescent epoxyAluminiumWaveguide.halfSpace₁ omega (150 / 100) ∧
      IsMediumEvanescent epoxyAluminiumWaveguide.halfSpace₂ omega (150 / 100) :=
  (epoxyAluminiumWaveguide_three_radiation_regimes homega).2.2.2.2.2.1 (150 / 100)
    (by rw [Set.mem_Ioo]; norm_num)

/-- Strict five-regime non-vacuity on `asymmetricWaveguideWitness`: all five phase-velocity
intervals are strictly nonempty and realize all five distinct radiation regimes for `0 < ω`. -/
theorem asymmetricWaveguideWitness_five_radiation_regimes {omega : ℝ} (homega : 0 < omega) :
    let w := asymmetricWaveguideWitness
    (∃ cph ∈ Set.Ioo 0 w.halfSpace₂.sWaveSpeed,
        IsMediumEvanescent w.halfSpace₁ omega cph ∧ IsMediumEvanescent w.halfSpace₂ omega cph) ∧
      (∃ cph ∈ Set.Ioo w.halfSpace₂.sWaveSpeed w.halfSpace₁.sWaveSpeed,
        IsMediumEvanescent w.halfSpace₁ omega cph ∧
          IsMediumShearRadiating w.halfSpace₂ omega cph) ∧
      (∃ cph ∈ Set.Ioo w.halfSpace₁.sWaveSpeed w.halfSpace₂.pWaveSpeed,
        IsMediumShearRadiating w.halfSpace₁ omega cph ∧
          IsMediumShearRadiating w.halfSpace₂ omega cph) ∧
      (∃ cph ∈ Set.Ioo w.halfSpace₂.pWaveSpeed w.halfSpace₁.pWaveSpeed,
        IsMediumShearRadiating w.halfSpace₁ omega cph ∧
          IsMediumFullyRadiating w.halfSpace₂ omega cph) ∧
      (∃ cph ∈ Set.Ioi w.halfSpace₁.pWaveSpeed, IsMediumFullyRadiating w.halfSpace₁ omega cph ∧
        IsMediumFullyRadiating w.halfSpace₂ omega cph) := by
  intro w; obtain ⟨ho₁, ho₂, ho₃⟩ := asymmetricWaveguideWitness_speed_ordering
  have hw := And.intro ho₁.le (And.intro ho₂ ho₃.le)
  obtain ⟨hs₂, hs₁, hp₂, hp₁⟩ : w.halfSpace₂.sWaveSpeed = 2 ∧
      w.halfSpace₁.sWaveSpeed = 312 / 100 ∧
      w.halfSpace₂.pWaveSpeed = 4 ∧ w.halfSpace₁.pWaveSpeed = 633 / 100 := by simp [w]
  have hcls : ∀ {cph : ℝ}, 0 < cph → _ := fun hc ↦
    five_regime_radiation_classification w hw homega hc
  exact ⟨⟨1, by rw [Set.mem_Ioo, hs₂]; norm_num, (hcls (by norm_num)).1.mpr
      (by rw [hs₂]; norm_num)⟩,
    ⟨5 / 2, by rw [Set.mem_Ioo, hs₂, hs₁]; norm_num, (hcls (by norm_num)).2.1.mpr
      (by rw [hs₂, hs₁]; norm_num)⟩,
    ⟨7 / 2, by rw [Set.mem_Ioo, hs₁, hp₂]; norm_num, (hcls (by norm_num)).2.2.1.mpr
      (by rw [hs₁, hp₂]; norm_num)⟩,
    ⟨5, by rw [Set.mem_Ioo, hp₂, hp₁]; norm_num, (hcls (by norm_num)).2.2.2.1.mpr
      (by rw [hp₂, hp₁]; norm_num)⟩,
    ⟨7, by rw [Set.mem_Ioi, hp₁]; norm_num, (hcls (by norm_num)).2.2.2.2.mpr
      (by rw [hp₁]; norm_num)⟩⟩

/-! ### Waveguide Core Linear Map and Pole-Free Exterior Differentiation Matrices -/

/-- Linear coordinate map `s ↦ d * s` mapping `[-1, 1]` onto the waveguide core `[-d, d]`. -/
def coreCoordMap (d s : ℝ) : ℝ := d * s
/-- Definitional unfolding of `coreCoordMap`. -/
lemma coreCoordMap_def (d : ℝ) : coreCoordMap d = fun s ↦ d * s := by rfl
/-- Evaluation formula for `coreCoordMap`. -/
@[simp, grind =] lemma coreCoordMap_apply (d s : ℝ) : coreCoordMap d s = d * s := by rfl

/-- Inverse linear coordinate map `y ↦ y / d` from `[-d, d]` to `[-1, 1]`. -/
noncomputable def coreCoordInv (d y : ℝ) : ℝ := y / d
/-- Definitional unfolding of `coreCoordInv`. -/
lemma coreCoordInv_def (d : ℝ) : coreCoordInv d = fun y ↦ y / d := by rfl
/-- Evaluation formula for `coreCoordInv`. -/
@[simp, grind =] lemma coreCoordInv_apply (d y : ℝ) : coreCoordInv d y = y / d := by rfl

/-- Bijectivity: `coreCoordMap d` maps `[-1, 1]` bijectively onto `[-d, d]` iff `0 < d`. -/
theorem bijOn_coreCoordMap_iff (d : ℝ) :
    Set.BijOn (coreCoordMap d) (Set.Icc (-1) 1) (Set.Icc (-d) d) ↔ 0 < d := by
  refine ⟨fun hbij ↦ ?_, fun hd ↦ ⟨fun s hs ↦ ?_, fun _ _ _ _ hEq ↦ mul_left_cancel₀ hd.ne' hEq,
    fun y hy ↦ ⟨coreCoordInv d y, ?_, by simp [mul_div_cancel₀ y hd.ne']⟩⟩⟩
  · rcases lt_trichotomy 0 d with hd | rfl | hd
    · exact hd
    · linarith [hbij.injOn (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
        (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) (by simp)]
    · have h0 := hbij.mapsTo (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
      simp only [coreCoordMap_apply, mul_zero, Set.mem_Icc] at h0; linarith
  · rw [Set.mem_Icc, coreCoordMap_apply]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  · rw [Set.mem_Icc, coreCoordInv_apply, le_div_iff₀ hd, div_le_iff₀ hd]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Exact real positive scaling sharpness (`0 < ζ`) for `chebyshevRightMap d ζ` mapping
`[-1, 1)` bijectively onto `[d, ∞)`. -/
theorem bijOn_exteriorRightMap_iff (d ζ : ℝ) :
    Set.BijOn (chebyshevRightMap d ζ) (Set.Ico (-1 : ℝ) 1) (Set.Ici d) ↔ 0 < ζ :=
  bijOn_chebyshevRightMap_iff d ζ

/-- Exact real positive scaling sharpness (`0 < ζ`) for `chebyshevLeftMap d ζ` mapping
`(-1, 1]` bijectively onto `(-∞, -d]`. -/
theorem bijOn_exteriorLeftMap_iff (d ζ : ℝ) :
    Set.BijOn (chebyshevLeftMap d ζ) (Set.Ioc (-1 : ℝ) 1) (Set.Iic (-d)) ↔ 0 < ζ :=
  bijOn_chebyshevLeftMap_iff d ζ

/-- Chebyshev--Gauss--Lobatto collocation node `d * s_k` in the waveguide core `[-d, d]`. -/
noncomputable def coreNode (N : ℕ) (d : ℝ) (k : Fin N) : ℝ := d * cglNode N k
/-- Definitional unfolding of `coreNode`. -/
lemma coreNode_def (N : ℕ) (d : ℝ) : coreNode N d = fun k ↦ d * cglNode N k := by rfl
/-- Evaluation formula for `coreNode`. -/
@[simp, grind =] lemma coreNode_apply (N : ℕ) (d : ℝ) (k : Fin N) :
    coreNode N d k = d * cglNode N k := by rfl
/-- Lower interface core node `coreNode N d ⟨0, _⟩ = -d` for `2 ≤ N`. -/
theorem coreNode_zero {N : ℕ} (hN : 2 ≤ N) (d : ℝ) : coreNode N d ⟨0, by omega⟩ = -d := by
  rw [coreNode_apply, cglNode_zero hN]; ring
/-- Upper interface core node `coreNode N d ⟨N - 1, _⟩ = d` for `2 ≤ N`. -/
theorem coreNode_last {N : ℕ} (hN : 2 ≤ N) (d : ℝ) : coreNode N d ⟨N - 1, by omega⟩ = d := by
  rw [coreNode_apply, cglNode_last hN]; ring

/-- First-order scaled differentiation matrix `(1 / d) D^{(1)}` on the core `[-d, d]`. -/
noncomputable def coreDiffMatrix₁ (N : ℕ) (d : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((d : ℂ)⁻¹) • (cglDiffMatrix₁ N).map Complex.ofReal
/-- Definitional unfolding of `coreDiffMatrix₁`. -/
lemma coreDiffMatrix₁_def (N : ℕ) (d : ℝ) :
    coreDiffMatrix₁ N d = ((d : ℂ)⁻¹) • (cglDiffMatrix₁ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `coreDiffMatrix₁`. -/
@[simp, grind =] lemma coreDiffMatrix₁_apply (N : ℕ) (d : ℝ) (j i : Fin N) :
    coreDiffMatrix₁ N d j i = (d : ℂ)⁻¹ * (cglDiffMatrix₁ N j i : ℂ) := by
  rw [coreDiffMatrix₁_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Second-order scaled differentiation matrix `(1 / d^2) D^{(2)}` on the core `[-d, d]`. -/
noncomputable def coreDiffMatrix₂ (N : ℕ) (d : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (((d : ℂ) ^ 2)⁻¹) • (cglDiffMatrix₂ N).map Complex.ofReal
/-- Definitional unfolding of `coreDiffMatrix₂`. -/
lemma coreDiffMatrix₂_def (N : ℕ) (d : ℝ) :
    coreDiffMatrix₂ N d = (((d : ℂ) ^ 2)⁻¹) • (cglDiffMatrix₂ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `coreDiffMatrix₂`. -/
@[simp, grind =] lemma coreDiffMatrix₂_apply (N : ℕ) (d : ℝ) (j i : Fin N) :
    coreDiffMatrix₂ N d j i = ((d : ℂ) ^ 2)⁻¹ * (cglDiffMatrix₂ N j i : ℂ) := by
  rw [coreDiffMatrix₂_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

private lemma hasDerivAt_eval_div (p : ℂ[X]) (d y : ℂ) :
    HasDerivAt (fun w : ℂ ↦ p.eval (w / d)) (d⁻¹ * p.derivative.eval (y / d)) y := by
  have hlin : HasDerivAt (fun w : ℂ ↦ w / d) d⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const d⁻¹
  have hp : HasDerivAt (fun x : ℂ ↦ p.eval x) (p.derivative.eval (y / d)) (y / d) := by
    rw [← p.deriv]; exact p.differentiableAt.hasDerivAt
  have hcomp := hp.comp y hlin; change HasDerivAt (fun w : ℂ ↦ p.eval (w / d)) _ y at hcomp
  rwa [mul_comm] at hcomp

/-- Exact first-order polynomial pullback differentiation on `[-d, d]` (`2 ≤ N`, `d ≠ 0`). -/
theorem coreDiffMatrix₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : d ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) (k : Fin N) :
    (coreDiffMatrix₁ N d *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      deriv (fun y : ℂ ↦ p.eval (y / (d : ℂ))) (coreNode N d k : ℂ) := by
  have hquot : (coreNode N d k : ℂ) / (d : ℂ) = (cglNode N k : ℂ) := by
    rw [coreNode_apply, Complex.ofReal_mul]; exact mul_div_cancel_left₀ _ (by exact_mod_cast hd)
  rw [coreDiffMatrix₁_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    cglDiffMatrix₁_map_ofReal_mulVec_eval_poly hN hp,
    (hasDerivAt_eval_div p (d : ℂ) (coreNode N d k : ℂ)).deriv, hquot]

/-- Exact second-order polynomial pullback differentiation on `[-d, d]` (`2 ≤ N`, `d ≠ 0`). -/
theorem coreDiffMatrix₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) {d : ℝ} (hd : d ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) (k : Fin N) :
    (coreDiffMatrix₂ N d *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      iteratedDeriv 2 (fun y : ℂ ↦ p.eval (y / (d : ℂ))) (coreNode N d k : ℂ) := by
  have hquot : (coreNode N d k : ℂ) / (d : ℂ) = (cglNode N k : ℂ) := by
    rw [coreNode_apply, Complex.ofReal_mul]; exact mul_div_cancel_left₀ _ (by exact_mod_cast hd)
  have hfn : deriv (fun y : ℂ ↦ p.eval (y / (d : ℂ))) =
      fun y : ℂ ↦ (d : ℂ)⁻¹ * p.derivative.eval (y / (d : ℂ)) :=
    funext fun y ↦ (hasDerivAt_eval_div p (d : ℂ) y).deriv
  have hd2 := (hasDerivAt_eval_div p.derivative (d : ℂ) (coreNode N d k : ℂ)).const_mul (d : ℂ)⁻¹
  rw [coreDiffMatrix₂_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    cglDiffMatrix₂_map_ofReal_mulVec_eval_poly hN hp,
    iteratedDeriv_succ, iteratedDeriv_one, hfn, hd2.deriv, hquot]; ring

/-- Pole-free first-order mapped exterior differentiation matrix on the right contour. -/
noncomputable def rightExteriorDiff₁ (N : ℕ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ (1 - (cglNode N k : ℂ)) ^ 2 / (2 * ζ)) *
    (cglDiffMatrix₁ N).map Complex.ofReal
/-- Definitional unfolding of `rightExteriorDiff₁`. -/
lemma rightExteriorDiff₁_def (N : ℕ) (ζ : ℂ) :
    rightExteriorDiff₁ N ζ = Matrix.diagonal (fun k ↦ (1 - (cglNode N k : ℂ)) ^ 2 / (2 * ζ)) *
      (cglDiffMatrix₁ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `rightExteriorDiff₁`. -/
@[simp, grind =] lemma rightExteriorDiff₁_apply (N : ℕ) (ζ : ℂ) (j i : Fin N) :
    rightExteriorDiff₁ N ζ j i =
      ((1 - (cglNode N j : ℂ)) ^ 2 / (2 * ζ)) * (cglDiffMatrix₁ N j i : ℂ) := by
  rw [rightExteriorDiff₁_def, Matrix.diagonal_mul, Matrix.map_apply]

/-- Pole-free second-order mapped exterior differentiation matrix on the right contour. -/
noncomputable def rightExteriorDiff₂ (N : ℕ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ -(1 - (cglNode N k : ℂ)) ^ 3 / (2 * ζ ^ 2)) *
      (cglDiffMatrix₁ N).map Complex.ofReal +
    Matrix.diagonal (fun k ↦ (1 - (cglNode N k : ℂ)) ^ 4 / (4 * ζ ^ 2)) *
      (cglDiffMatrix₂ N).map Complex.ofReal
/-- Definitional unfolding of `rightExteriorDiff₂`. -/
lemma rightExteriorDiff₂_def (N : ℕ) (ζ : ℂ) : rightExteriorDiff₂ N ζ =
    Matrix.diagonal (fun k ↦ -(1 - (cglNode N k : ℂ)) ^ 3 / (2 * ζ ^ 2)) *
        (cglDiffMatrix₁ N).map Complex.ofReal +
      Matrix.diagonal (fun k ↦ (1 - (cglNode N k : ℂ)) ^ 4 / (4 * ζ ^ 2)) *
        (cglDiffMatrix₂ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `rightExteriorDiff₂`. -/
@[simp, grind =] lemma rightExteriorDiff₂_apply (N : ℕ) (ζ : ℂ) (j i : Fin N) :
    rightExteriorDiff₂ N ζ j i =
      (-(1 - (cglNode N j : ℂ)) ^ 3 / (2 * ζ ^ 2)) * (cglDiffMatrix₁ N j i : ℂ) +
        ((1 - (cglNode N j : ℂ)) ^ 4 / (4 * ζ ^ 2)) * (cglDiffMatrix₂ N j i : ℂ) := by
  rw [rightExteriorDiff₂_def, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.map_apply]

/-- Pole-free first-order mapped exterior differentiation matrix on the left contour. -/
noncomputable def leftExteriorDiff₁ (N : ℕ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 2 / (2 * ζ)) *
    (cglDiffMatrix₁ N).map Complex.ofReal
/-- Definitional unfolding of `leftExteriorDiff₁`. -/
lemma leftExteriorDiff₁_def (N : ℕ) (ζ : ℂ) :
    leftExteriorDiff₁ N ζ = Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 2 / (2 * ζ)) *
      (cglDiffMatrix₁ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `leftExteriorDiff₁`. -/
@[simp, grind =] lemma leftExteriorDiff₁_apply (N : ℕ) (ζ : ℂ) (j i : Fin N) :
    leftExteriorDiff₁ N ζ j i =
      ((1 + (cglNode N j : ℂ)) ^ 2 / (2 * ζ)) * (cglDiffMatrix₁ N j i : ℂ) := by
  rw [leftExteriorDiff₁_def, Matrix.diagonal_mul, Matrix.map_apply]

/-- Pole-free second-order mapped exterior differentiation matrix on the left contour. -/
noncomputable def leftExteriorDiff₂ (N : ℕ) (ζ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 3 / (2 * ζ ^ 2)) *
      (cglDiffMatrix₁ N).map Complex.ofReal +
    Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 4 / (4 * ζ ^ 2)) *
      (cglDiffMatrix₂ N).map Complex.ofReal
/-- Definitional unfolding of `leftExteriorDiff₂`. -/
lemma leftExteriorDiff₂_def (N : ℕ) (ζ : ℂ) : leftExteriorDiff₂ N ζ =
    Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 3 / (2 * ζ ^ 2)) *
        (cglDiffMatrix₁ N).map Complex.ofReal +
      Matrix.diagonal (fun k ↦ (1 + (cglNode N k : ℂ)) ^ 4 / (4 * ζ ^ 2)) *
        (cglDiffMatrix₂ N).map Complex.ofReal := by rfl
/-- Entrywise evaluation of `leftExteriorDiff₂`. -/
@[simp, grind =] lemma leftExteriorDiff₂_apply (N : ℕ) (ζ : ℂ) (j i : Fin N) :
    leftExteriorDiff₂ N ζ j i =
      ((1 + (cglNode N j : ℂ)) ^ 3 / (2 * ζ ^ 2)) * (cglDiffMatrix₁ N j i : ℂ) +
        ((1 + (cglNode N j : ℂ)) ^ 4 / (4 * ζ ^ 2)) * (cglDiffMatrix₂ N j i : ℂ) := by
  rw [leftExteriorDiff₂_def, Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.map_apply]

private lemma cglNode_complex_ne_one {N : ℕ} (hN : 2 ≤ N) {k : Fin N} (hk : k.val < N - 1) :
    (cglNode N k : ℂ) ≠ 1 :=
  have hlt : k < ⟨N - 1, by omega⟩ := hk
  by exact_mod_cast ((strictMono_cglNode hN hlt).trans_eq (cglNode_last hN)).ne
private lemma cglNode_complex_ne_neg_one {N : ℕ} (hN : 2 ≤ N) {k : Fin N} (hk : 0 < k.val) :
    (cglNode N k : ℂ) ≠ -1 :=
  have hlt : (⟨0, by omega⟩ : Fin N) < k := hk
  by exact_mod_cast ((cglNode_zero hN).symm.trans_lt (strictMono_cglNode hN hlt)).ne'

/-- Exact agreement of `rightExteriorDiff₁` with `rightMappedDiffMatrix₁` (`k.val < N - 1`). -/
theorem rightExteriorDiff₁_eq_rightMappedDiffMatrix₁ {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : k.val < N - 1) (j : Fin N) :
    rightExteriorDiff₁ N ζ k j = rightMappedDiffMatrix₁ N d ζ k j := by
  have hs := cglNode_complex_ne_one hN hk
  rw [rightExteriorDiff₁_apply, rightMappedDiffMatrix₁_apply, rightMappedNode_apply,
    zeta_add_chebyshevRightMap_sub hs]; congr 1; field_simp [hζ, sub_ne_zero.mpr hs.symm]
/-- Exact agreement of `rightExteriorDiff₂` with `rightMappedDiffMatrix₂` (`k.val < N - 1`). -/
theorem rightExteriorDiff₂_eq_rightMappedDiffMatrix₂ {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : k.val < N - 1) (j : Fin N) :
    rightExteriorDiff₂ N ζ k j = rightMappedDiffMatrix₂ N d ζ k j := by
  have hs := cglNode_complex_ne_one hN hk
  rw [rightExteriorDiff₂_apply, rightMappedDiffMatrix₂_apply, rightMappedNode_apply,
    zeta_add_chebyshevRightMap_sub hs]; field_simp [hζ, sub_ne_zero.mpr hs.symm]; ring
/-- Exact agreement of `leftExteriorDiff₁` with `leftMappedDiffMatrix₁` (`0 < k.val`). -/
theorem leftExteriorDiff₁_eq_leftMappedDiffMatrix₁ {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : 0 < k.val) (j : Fin N) :
    leftExteriorDiff₁ N ζ k j = leftMappedDiffMatrix₁ N d ζ k j := by
  have hs := cglNode_complex_ne_neg_one hN hk
  have h1s : 1 + (cglNode N k : ℂ) ≠ 0 := fun h0 ↦ hs (by linear_combination h0)
  rw [leftExteriorDiff₁_apply, leftMappedDiffMatrix₁_apply, leftMappedNode_apply,
    zeta_sub_chebyshevLeftMap_add hs]; congr 1; field_simp [hζ, h1s]
/-- Exact agreement of `leftExteriorDiff₂` with `leftMappedDiffMatrix₂` (`0 < k.val`). -/
theorem leftExteriorDiff₂_eq_leftMappedDiffMatrix₂ {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ}
    (hζ : ζ ≠ 0) {k : Fin N} (hk : 0 < k.val) (j : Fin N) :
    leftExteriorDiff₂ N ζ k j = leftMappedDiffMatrix₂ N d ζ k j := by
  have hs := cglNode_complex_ne_neg_one hN hk
  have h1s : 1 + (cglNode N k : ℂ) ≠ 0 := fun h0 ↦ hs (by linear_combination h0)
  rw [leftExteriorDiff₂_apply, leftMappedDiffMatrix₂_apply, leftMappedNode_apply,
    zeta_sub_chebyshevLeftMap_add hs]; field_simp [hζ, h1s]; ring

/-- Exact vanishing of the row at infinity (`k = N - 1`) of `rightExteriorDiff₁` for `2 ≤ N`. -/
theorem rightExteriorDiff₁_last_row {N : ℕ} (hN : 2 ≤ N) (ζ : ℂ) (j : Fin N) :
    rightExteriorDiff₁ N ζ ⟨N - 1, by omega⟩ j = 0 := by
  rw [rightExteriorDiff₁_apply, cglNode_last hN]; simp
/-- Exact vanishing of the row at infinity (`k = N - 1`) of `rightExteriorDiff₂` for `2 ≤ N`. -/
theorem rightExteriorDiff₂_last_row {N : ℕ} (hN : 2 ≤ N) (ζ : ℂ) (j : Fin N) :
    rightExteriorDiff₂ N ζ ⟨N - 1, by omega⟩ j = 0 := by
  rw [rightExteriorDiff₂_apply, cglNode_last hN]; simp
/-- Exact vanishing of the row at infinity (`k = 0`) of `leftExteriorDiff₁` for `2 ≤ N`. -/
theorem leftExteriorDiff₁_zero_row {N : ℕ} (hN : 2 ≤ N) (ζ : ℂ) (j : Fin N) :
    leftExteriorDiff₁ N ζ ⟨0, by omega⟩ j = 0 := by
  rw [leftExteriorDiff₁_apply, cglNode_zero hN]; simp
/-- Exact vanishing of the row at infinity (`k = 0`) of `leftExteriorDiff₂` for `2 ≤ N`. -/
theorem leftExteriorDiff₂_zero_row {N : ℕ} (hN : 2 ≤ N) (ζ : ℂ) (j : Fin N) :
    leftExteriorDiff₂ N ζ ⟨0, by omega⟩ j = 0 := by
  rw [leftExteriorDiff₂_apply, cglNode_zero hN]; simp

private lemma mulVec_apply_of_row_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ)
    (k : Fin N) (h : ∀ j, A k j = B k j) : (A *ᵥ v) k = (B *ᵥ v) k := by
  simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- First-order rational-pullback differentiation by `rightExteriorDiff₁` (`k.val < N - 1`). -/
theorem rightExteriorDiff₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : k.val < N - 1) :
    (rightExteriorDiff₁ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      deriv (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y)) (rightMappedNode N d ζ k) := by
  rw [mulVec_apply_of_row_eq _ _ _ k (rightExteriorDiff₁_eq_rightMappedDiffMatrix₁ hN d hζ hk),
    rightMappedDiffMatrix₁_mulVec_eval_poly hN d hζ hp hk]
/-- Second-order rational-pullback differentiation by `rightExteriorDiff₂` (`k.val < N - 1`). -/
theorem rightExteriorDiff₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : k.val < N - 1) :
    (rightExteriorDiff₂ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      iteratedDeriv 2 (fun y : ℂ ↦ p.eval (chebyshevRightInv (d : ℂ) ζ y))
        (rightMappedNode N d ζ k) := by
  rw [mulVec_apply_of_row_eq _ _ _ k (rightExteriorDiff₂_eq_rightMappedDiffMatrix₂ hN d hζ hk),
    rightMappedDiffMatrix₂_mulVec_eval_poly hN d hζ hp hk]
/-- First-order rational-pullback differentiation by `leftExteriorDiff₁` (`0 < k.val`). -/
theorem leftExteriorDiff₁_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : 0 < k.val) :
    (leftExteriorDiff₁ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      deriv (fun y : ℂ ↦ p.eval (chebyshevLeftInv (d : ℂ) ζ y)) (leftMappedNode N d ζ k) := by
  rw [mulVec_apply_of_row_eq _ _ _ k (leftExteriorDiff₁_eq_leftMappedDiffMatrix₁ hN d hζ hk),
    leftMappedDiffMatrix₁_mulVec_eval_poly hN d hζ hp hk]
/-- Second-order rational-pullback differentiation by `leftExteriorDiff₂` (`0 < k.val`). -/
theorem leftExteriorDiff₂_mulVec_eval_poly {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0)
    {p : ℂ[X]} (hp : p.degree < N) {k : Fin N} (hk : 0 < k.val) :
    (leftExteriorDiff₂ N ζ *ᵥ (fun i ↦ p.eval (cglNode N i : ℂ))) k =
      iteratedDeriv 2 (fun y : ℂ ↦ p.eval (chebyshevLeftInv (d : ℂ) ζ y))
        (leftMappedNode N d ζ k) := by
  rw [mulVec_apply_of_row_eq _ _ _ k (leftExteriorDiff₂_eq_leftMappedDiffMatrix₂ hN d hζ hk),
    leftMappedDiffMatrix₂_mulVec_eval_poly hN d hζ hp hk]

/-! ### Complex-Path Analytic Continuation, Interface Reconstruction, and Sweep Parameters -/

/-- Analytic continuation `A exp(i k_y (y' - d))` of an outgoing right exterior partial wave. -/
noncomputable def rightPartialWave (d : ℝ) (ky A y' : ℂ) : ℂ :=
  A * Complex.exp (Complex.I * ky * (y' - (d : ℂ)))
/-- Definitional unfolding of `rightPartialWave`. -/
lemma rightPartialWave_def (d : ℝ) (ky A : ℂ) :
    rightPartialWave d ky A = fun y' ↦ A * Complex.exp (Complex.I * ky * (y' - (d : ℂ))) := by rfl
/-- Evaluation formula for `rightPartialWave`. -/
@[simp, grind =] lemma rightPartialWave_apply (d : ℝ) (ky A y' : ℂ) :
    rightPartialWave d ky A y' = A * Complex.exp (Complex.I * ky * (y' - (d : ℂ))) := by rfl

/-- Analytic continuation `A exp(-i k_y (y' + d))` of an outgoing left exterior partial wave. -/
noncomputable def leftPartialWave (d : ℝ) (ky A y' : ℂ) : ℂ :=
  A * Complex.exp (-Complex.I * ky * (y' + (d : ℂ)))
/-- Definitional unfolding of `leftPartialWave`. -/
lemma leftPartialWave_def (d : ℝ) (ky A : ℂ) :
    leftPartialWave d ky A = fun y' ↦ A * Complex.exp (-Complex.I * ky * (y' + (d : ℂ))) := by rfl
/-- Evaluation formula for `leftPartialWave`. -/
@[simp, grind =] lemma leftPartialWave_apply (d : ℝ) (ky A y' : ℂ) :
    leftPartialWave d ky A y' = A * Complex.exp (-Complex.I * ky * (y' + (d : ℂ))) := by rfl

private lemma leftPartialWave_eq_neg (d : ℝ) (ky A y' : ℂ) :
    leftPartialWave d ky A y' = rightPartialWave d ky A (-y') := by
  rw [leftPartialWave_apply, rightPartialWave_apply]; congr 2; ring

/-- Exact interface value `rightPartialWave d ky A d = A`. -/
@[grind =] theorem rightPartialWave_interface (d : ℝ) (ky A : ℂ) :
    rightPartialWave d ky A (d : ℂ) = A := by simp [rightPartialWave_apply]
/-- Interface value preservation at `rightMappedNode N d ζ ⟨0, _⟩ = d` for `2 ≤ N`. -/
theorem rightPartialWave_rightMappedNode_zero {N : ℕ} (hN : 2 ≤ N) (d : ℝ) (ζ ky A : ℂ) :
    rightPartialWave d ky A (rightMappedNode N d ζ ⟨0, by omega⟩) = A := by
  rw [rightMappedNode_zero hN, rightPartialWave_interface]
/-- Unique reconstruction of `rightPartialWave d ky A` from its interface value at `y' = d`. -/
theorem rightPartialWave_reconstruct (d : ℝ) (ky A : ℂ) :
    rightPartialWave d ky (rightPartialWave d ky A (d : ℂ)) = rightPartialWave d ky A := by
  rw [rightPartialWave_interface]
/-- Exact interface value `leftPartialWave d ky A (-d) = A`. -/
@[grind =] theorem leftPartialWave_interface (d : ℝ) (ky A : ℂ) :
    leftPartialWave d ky A (-(d : ℂ)) = A := by simp [leftPartialWave_apply]
/-- Interface value preservation at `leftMappedNode N d ζ ⟨N - 1, _⟩ = -d` for `2 ≤ N`. -/
theorem leftPartialWave_leftMappedNode_last {N : ℕ} (hN : 2 ≤ N) (d : ℝ) (ζ ky A : ℂ) :
    leftPartialWave d ky A (leftMappedNode N d ζ ⟨N - 1, by omega⟩) = A := by
  rw [leftMappedNode_last hN, leftPartialWave_interface]
/-- Unique reconstruction of `leftPartialWave d ky A` from its interface value at `y' = -d`. -/
theorem leftPartialWave_reconstruct (d : ℝ) (ky A : ℂ) :
    leftPartialWave d ky (leftPartialWave d ky A (-(d : ℂ))) = leftPartialWave d ky A := by
  rw [leftPartialWave_interface]

private lemma iteratedDeriv_two_const_mul_cexp (c y₀ A y' : ℂ) :
    iteratedDeriv 2 (fun w : ℂ ↦ A * Complex.exp (c * (w - y₀))) y' =
      c ^ 2 * (A * Complex.exp (c * (y' - y₀))) := by
  have hd1 : ∀ w : ℂ, HasDerivAt (fun z : ℂ ↦ A * Complex.exp (c * (z - y₀)))
      (c * (A * Complex.exp (c * (w - y₀)))) w := fun w ↦ by
    have harg : HasDerivAt (fun z : ℂ ↦ c * (z - y₀)) c w := by
      simpa using ((hasDerivAt_id w).sub_const y₀).const_mul c
    have hexp := ((Complex.hasDerivAt_exp _).comp w harg).const_mul A
    exact (by ring : A * (Complex.exp (c * (w - y₀)) * c) =
      c * (A * Complex.exp (c * (w - y₀)))) ▸ hexp
  have hfn : deriv (fun z : ℂ ↦ A * Complex.exp (c * (z - y₀))) =
      fun w : ℂ ↦ c * (A * Complex.exp (c * (w - y₀))) := funext fun w ↦ (hd1 w).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn, ((hd1 y').const_mul c).deriv]; ring
private lemma iteratedDeriv_two_rightPartialWave (d : ℝ) (ky A y' : ℂ) :
    iteratedDeriv 2 (rightPartialWave d ky A) y' = -(ky ^ 2) * rightPartialWave d ky A y' := by
  rw [rightPartialWave_def, iteratedDeriv_two_const_mul_cexp]; ring_nf; rw [Complex.I_sq]; ring
private lemma iteratedDeriv_two_leftPartialWave (d : ℝ) (ky A y' : ℂ) :
    iteratedDeriv 2 (leftPartialWave d ky A) y' = -(ky ^ 2) * leftPartialWave d ky A y' := by
  have hfn : leftPartialWave d ky A =
      fun w : ℂ ↦ A * Complex.exp ((-Complex.I * ky) * (w - -(d : ℂ))) := by
    ext w; rw [leftPartialWave_apply]; congr 2; ring
  rw [hfn, iteratedDeriv_two_const_mul_cexp]; ring_nf; rw [Complex.I_sq]; ring
private lemma rho_omega_sq_eq_mu_sWaveNumber_sq (m : ElasticMedium) (omega : ℝ) :
    (m.rho * omega ^ 2 : ℂ) = (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 := by
  have h := congr_arg Complex.ofReal (m.mul_sWaveNumber_sq omega)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at h; exact h.symm
private lemma rho_omega_sq_eq_pMod_pWaveNumber_sq (m : ElasticMedium) (omega : ℝ) :
    (m.rho * omega ^ 2 : ℂ) = (m.lam + 2 * m.mu : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 := by
  have h := congr_arg Complex.ofReal (m.mul_pWaveNumber_sq omega)
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow] at h; exact h.symm

/-- Shear Helmholtz ODE across `ℂ` for `rightPartialWave` when `k_y^2 = k_t^2 - k_x^2`. -/
theorem rightPartialWave_shear_helmholtz (m : ElasticMedium) (omega d : ℝ) {kx ky : ℂ}
    (hdisp : ky ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2) (A y' : ℂ) :
    (m.rho * omega ^ 2 : ℂ) * rightPartialWave d ky A y' -
      kx ^ 2 * (m.mu : ℂ) * rightPartialWave d ky A y' +
      (m.mu : ℂ) * iteratedDeriv 2 (rightPartialWave d ky A) y' = 0 := by
  rw [iteratedDeriv_two_rightPartialWave, rho_omega_sq_eq_mu_sWaveNumber_sq, hdisp]; ring
/-- Shear Helmholtz ODE across `ℂ` for `leftPartialWave` when `k_y^2 = k_t^2 - k_x^2`. -/
theorem leftPartialWave_shear_helmholtz (m : ElasticMedium) (omega d : ℝ) {kx ky : ℂ}
    (hdisp : ky ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2) (A y' : ℂ) :
    (m.rho * omega ^ 2 : ℂ) * leftPartialWave d ky A y' -
      kx ^ 2 * (m.mu : ℂ) * leftPartialWave d ky A y' +
      (m.mu : ℂ) * iteratedDeriv 2 (leftPartialWave d ky A) y' = 0 := by
  rw [iteratedDeriv_two_leftPartialWave, rho_omega_sq_eq_mu_sWaveNumber_sq, hdisp]; ring
/-- Longitudinal Helmholtz ODE across `ℂ` for `rightPartialWave` when `k_y^2 = k_l^2 - k_x^2`. -/
theorem rightPartialWave_longitudinal_helmholtz (m : ElasticMedium) (omega d : ℝ) {kx ky : ℂ}
    (hdisp : ky ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2) (A y' : ℂ) :
    (m.rho * omega ^ 2 : ℂ) * rightPartialWave d ky A y' -
      kx ^ 2 * (m.lam + 2 * m.mu : ℂ) * rightPartialWave d ky A y' +
      (m.lam + 2 * m.mu : ℂ) * iteratedDeriv 2 (rightPartialWave d ky A) y' = 0 := by
  rw [iteratedDeriv_two_rightPartialWave, rho_omega_sq_eq_pMod_pWaveNumber_sq, hdisp]; ring
/-- Longitudinal Helmholtz ODE across `ℂ` for `leftPartialWave` when `k_y^2 = k_l^2 - k_x^2`. -/
theorem leftPartialWave_longitudinal_helmholtz (m : ElasticMedium) (omega d : ℝ) {kx ky : ℂ}
    (hdisp : ky ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2) (A y' : ℂ) :
    (m.rho * omega ^ 2 : ℂ) * leftPartialWave d ky A y' -
      kx ^ 2 * (m.lam + 2 * m.mu : ℂ) * leftPartialWave d ky A y' +
      (m.lam + 2 * m.mu : ℂ) * iteratedDeriv 2 (leftPartialWave d ky A) y' = 0 := by
  rw [iteratedDeriv_two_leftPartialWave, rho_omega_sq_eq_pMod_pWaveNumber_sq, hdisp]; ring

/-- Physical-axis divergence (`t ↦ d + t`) of `rightPartialWave d ky A` (`A ≠ 0`, `ky.im < 0`). -/
theorem tendsto_norm_rightPartialWave_realRay_atTop (d : ℝ) {ky A : ℂ} (hA : A ≠ 0)
    (hky : ky.im < 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + (t : ℂ))‖)
      Filter.atTop Filter.atTop := by
  have hEq : (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + (t : ℂ))‖) =
      fun t : ℝ ↦ ‖A‖ * ‖Complex.exp (Complex.I * ky * (t : ℂ))‖ := by
    ext t; rw [rightPartialWave_apply, show Complex.I * ky * (((d : ℂ) + (t : ℂ)) - (d : ℂ)) =
      Complex.I * ky * (t : ℂ) by ring, norm_mul]
  rw [hEq]; exact Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hA)
    (tendsto_norm_cexp_realPath_atTop_of_im_neg hky)
/-- Physical-axis divergence (`t ↦ -d - t`) of `leftPartialWave d ky A` (`A ≠ 0`, `ky.im < 0`). -/
theorem tendsto_norm_leftPartialWave_realRay_atTop (d : ℝ) {ky A : ℂ} (hA : A ≠ 0)
    (hky : ky.im < 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - (t : ℂ))‖)
      Filter.atTop Filter.atTop := by
  have hEq : (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - (t : ℂ))‖) =
      fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + (t : ℂ))‖ := by
    ext t; rw [leftPartialWave_eq_neg]; congr 2; ring
  rw [hEq]; exact tendsto_norm_rightPartialWave_realRay_atTop d hA hky

/-- Exponential decay to `0` of both `rightPartialWave d ky A` along `t ↦ d + ζ * t` and
`leftPartialWave d ky A` along `t ↦ -d - ζ * t` for every amplitude `A ∈ ℂ`. -/
def HasExteriorRayDecay (d : ℝ) (ky ζ : ℂ) : Prop := ∀ A : ℂ,
  Filter.Tendsto (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - ζ * (t : ℂ))‖)
      Filter.atTop (𝓝 0)
/-- Definitional unfolding of `HasExteriorRayDecay`. -/
lemma hasExteriorRayDecay_def (d : ℝ) (ky ζ : ℂ) : HasExteriorRayDecay d ky ζ ↔ ∀ A : ℂ,
    Filter.Tendsto (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - ζ * (t : ℂ))‖)
      Filter.atTop (𝓝 0) := by rfl
/-- Characterization of `HasExteriorRayDecay`. -/
@[simp, grind =] lemma hasExteriorRayDecay_iff (d : ℝ) (ky ζ : ℂ) :
    HasExteriorRayDecay d ky ζ ↔ ∀ A : ℂ,
      Filter.Tendsto (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - ζ * (t : ℂ))‖)
        Filter.atTop (𝓝 0) := by rfl
/-- Sharp equivalence: `HasExteriorRayDecay d ky ζ ↔ 0 < ky.re * ζ.im + ky.im * ζ.re`. -/
theorem hasExteriorRayDecay_iff_pos (d : ℝ) (ky ζ : ℂ) :
    HasExteriorRayDecay d ky ζ ↔ 0 < ky.re * ζ.im + ky.im * ζ.re := by
  have hR : ∀ A : ℂ, (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖) =
      fun t : ℝ ↦ ‖A‖ * ‖Complex.exp (Complex.I * ky * ζ * (t : ℂ))‖ := fun A ↦ by
    ext t; rw [rightPartialWave_apply, show Complex.I * ky * (((d : ℂ) + ζ * (t : ℂ)) - (d : ℂ)) =
      Complex.I * ky * ζ * (t : ℂ) by ring, norm_mul]
  have hL : ∀ A : ℂ, (fun t : ℝ ↦ ‖leftPartialWave d ky A (-(d : ℂ) - ζ * (t : ℂ))‖) =
      fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖ := fun A ↦ by
    ext t; rw [leftPartialWave_eq_neg]; congr 2; ring
  rw [hasExteriorRayDecay_iff, ← tendsto_norm_cexp_complexPath_atTop_iff]
  refine ⟨fun h ↦ ?_, fun hdec A ↦ ?_⟩
  · have h1 := (h 1).1; rw [hR 1, norm_one] at h1; simpa only [one_mul] using h1
  · have hRA : Filter.Tendsto (fun t : ℝ ↦ ‖rightPartialWave d ky A ((d : ℂ) + ζ * (t : ℂ))‖)
        Filter.atTop (𝓝 0) := by
      rw [hR A, show (0 : ℝ) = ‖A‖ * 0 by ring]; exact hdec.const_mul ‖A‖
    exact ⟨hRA, by rwa [hL A]⟩

private lemma decay_cond_ten_of_imag {α : ℝ} (hα : 0 < α) :
    0 < (Complex.I * (α : ℂ)).re * (10 : ℂ).im + (Complex.I * (α : ℂ)).im * (10 : ℂ).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; norm_num; linarith
private lemma decay_cond_ten_of_im_pos {ky : ℂ} (hky : 0 < ky.im) :
    0 < ky.re * (10 : ℂ).im + ky.im * (10 : ℂ).re := by
  have him : (10 : ℂ).im = 0 := by norm_num
  have hre : (10 : ℂ).re = 10 := by norm_num
  rw [him, hre]; linarith
private lemma decay_cond_tenI_of_re_pos {ky : ℂ} (hky : 0 < ky.re) :
    0 < ky.re * (10 * Complex.I).im + ky.im * (10 * Complex.I).re := by
  have him : (10 * Complex.I).im = 10 := by norm_num
  have hre : (10 * Complex.I).re = 0 := by norm_num
  rw [him, hre]; linarith

/-- Exponential decay of longitudinal and shear partial waves for `(ζ_φ, ζ_ψ) = (10, 10)` when
`k_{y_l} = i α_l` and `k_{y_t} = i α_t` (`0 < α_l, α_t`). -/
theorem evanescent_sweep_decay (d : ℝ) {αl αt : ℝ} (hαl : 0 < αl) (hαt : 0 < αt) :
    HasExteriorRayDecay d (Complex.I * (αl : ℂ)) 10 ∧
      HasExteriorRayDecay d (Complex.I * (αt : ℂ)) 10 :=
  ⟨(hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_ten_of_imag hαl),
    (hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_ten_of_imag hαt)⟩
/-- Exponential decay of longitudinal and shear partial waves for `(ζ_φ, ζ_ψ) = (10, 10 i)` when
`0 < Im(k_{y_l})` and `0 < Re(k_{y_t})`. -/
theorem shearLeaky_sweep_decay (d : ℝ) {kyl kyt : ℂ} (hkyl : 0 < kyl.im) (hkyt : 0 < kyt.re) :
    HasExteriorRayDecay d kyl 10 ∧ HasExteriorRayDecay d kyt (10 * Complex.I) :=
  ⟨(hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_ten_of_im_pos hkyl),
    (hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_tenI_of_re_pos hkyt)⟩
/-- Dispersion compatibility for an attenuating shear-leaky mode (`0 < Re(k_x)`, `0 < Im(k_x)`):
when `IsDispersionWavenumbers m ω k_x k_{y_l} k_{y_t}` holds with `0 < Im(k_{y_l})` and
`0 < Re(k_{y_t})`, the evanescent longitudinal wavenumber necessarily has nonzero negative real
part (`Re(k_{y_l}) < 0`), the outgoing shear wavenumber has `Im(k_{y_t}) < 0`, and both partial
waves decay along the `(10, 10 i)` sweep. -/
theorem shearLeaky_sweep_decay_of_dispersion (m : ElasticMedium) (omega d : ℝ) {kx kyl kyt : ℂ}
    (hdisp : IsDispersionWavenumbers m omega kx kyl kyt)
    (hkx_re : 0 < kx.re) (hkx_im : 0 < kx.im)
    (hkyl : 0 < kyl.im) (hkyt : 0 < kyt.re) :
    kyl.re < 0 ∧ kyt.im < 0 ∧
      HasExteriorRayDecay d kyl 10 ∧ HasExteriorRayDecay d kyt (10 * Complex.I) := by
  rw [isDispersionWavenumbers_iff] at hdisp
  have hmul : kyl.re * kyl.im = -(kx.re * kx.im) :=
    re_mul_im_eq_neg_of_sq_eq_real_sq_sub hdisp.1
  have hre_neg : kyl.re < 0 := by nlinarith
  have him_neg : kyt.im < 0 :=
    im_transverse_neg_of_forward_attenuating_outgoing hdisp.2 hkx_re hkx_im hkyt
  exact ⟨hre_neg, him_neg, shearLeaky_sweep_decay d hkyl hkyt⟩
/-- Exponential decay of longitudinal and shear partial waves for `(ζ_φ, ζ_ψ) = (10 i, 10 i)` when
`0 < Re(k_{y_l})` and `0 < Re(k_{y_t})`. -/
theorem fullyLeaky_sweep_decay (d : ℝ) {kyl kyt : ℂ} (hkyl : 0 < kyl.re) (hkyt : 0 < kyt.re) :
    HasExteriorRayDecay d kyl (10 * Complex.I) ∧ HasExteriorRayDecay d kyt (10 * Complex.I) :=
  ⟨(hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_tenI_of_re_pos hkyl),
    (hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_tenI_of_re_pos hkyt)⟩

/-- Conjugate-parameter symmetry of exterior ray decay: simultaneously mapping `k_y ↦ -star k_y`
and `ζ ↦ star ζ` preserves `HasExteriorRayDecay`. -/
theorem hasExteriorRayDecay_neg_star_star_iff (d : ℝ) (ky ζ : ℂ) :
    HasExteriorRayDecay d (-star ky) (star ζ) ↔ HasExteriorRayDecay d ky ζ := by
  have hEq : (-star ky).re * (star ζ).im + (-star ky).im * (star ζ).re =
      ky.re * ζ.im + ky.im * ζ.re := by
    simp only [Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hasExteriorRayDecay_iff_pos, hasExteriorRayDecay_iff_pos, hEq]

/-- Incoming-wave conjugate-parameter symmetry for purely imaginary path parameters (`ζ.re = 0`):
`HasExteriorRayDecay d (-ky) (star ζ) ↔ HasExteriorRayDecay d ky ζ`. -/
theorem hasExteriorRayDecay_neg_star_of_re_eq_zero (d : ℝ) {ky ζ : ℂ} (hζ : ζ.re = 0) :
    HasExteriorRayDecay d (-ky) (star ζ) ↔ HasExteriorRayDecay d ky ζ := by
  have hEq : (-ky).re * (star ζ).im + (-ky).im * (star ζ).re =
      ky.re * ζ.im + ky.im * ζ.re := by
    simp only [Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, hζ]
    ring
  rw [hasExteriorRayDecay_iff_pos, hasExteriorRayDecay_iff_pos, hEq]

/-- When `ζ.re = 0`, an outgoing decaying wave (`HasExteriorRayDecay d ky ζ`) fails to decay along
the un-conjugated path `ζ` under incoming reversal `k_y ↦ -k_y`. -/
theorem not_hasExteriorRayDecay_neg_of_re_eq_zero (d : ℝ) {ky ζ : ℂ} (hζ : ζ.re = 0)
    (h : HasExteriorRayDecay d ky ζ) : ¬ HasExteriorRayDecay d (-ky) ζ := by
  rw [hasExteriorRayDecay_iff_pos] at h ⊢
  simp only [Complex.neg_re, hζ, mul_zero, add_zero] at h ⊢
  linarith

/-- On the pure-imaginary leaky sweep parameter `ζ = 10 i`, outgoing decay for `0 < Re(k_y)` fails
for the incoming root `-k_y` along `10 i` and is restored on the conjugate path `star (10 i)`. -/
theorem incoming_sweep_decay_conj (d : ℝ) {ky : ℂ} (hky : 0 < ky.re) :
    HasExteriorRayDecay d ky (10 * Complex.I) ∧
      ¬ HasExteriorRayDecay d (-ky) (10 * Complex.I) ∧
      HasExteriorRayDecay d (-ky) (star (10 * Complex.I)) := by
  have hout : HasExteriorRayDecay d ky (10 * Complex.I) :=
    (hasExteriorRayDecay_iff_pos _ _ _).mpr (decay_cond_tenI_of_re_pos hky)
  have hre : (10 * Complex.I).re = 0 := by norm_num
  exact ⟨hout, not_hasExteriorRayDecay_neg_of_re_eq_zero d hre hout,
    (hasExteriorRayDecay_neg_star_of_re_eq_zero d hre).mpr hout⟩

/-! ### Physical Mode Admissibility and Attenuation Display Filtering -/

/-- Post-processing admissibility predicate selecting forward-propagating modes (`0 < Re(k_x)`),
non-negative bounded attenuation (`0 ≤ Im(k_x) < 15`), and interface residual compliance
(`0 ≤ r < 1 / 1000`). -/
def IsAdmissiblePhysicalMode (kx : ℂ) (ifaceResidual : ℝ) : Prop :=
  0 < kx.re ∧ 0 ≤ kx.im ∧ kx.im < 15 ∧ 0 ≤ ifaceResidual ∧ ifaceResidual < 1 / 1000
/-- Definitional unfolding of `IsAdmissiblePhysicalMode`. -/
lemma isAdmissiblePhysicalMode_def (kx : ℂ) (ifaceResidual : ℝ) :
    IsAdmissiblePhysicalMode kx ifaceResidual ↔
      0 < kx.re ∧ 0 ≤ kx.im ∧ kx.im < 15 ∧ 0 ≤ ifaceResidual ∧ ifaceResidual < 1 / 1000 := by
  rfl
/-- Characterization of `IsAdmissiblePhysicalMode`. -/
@[simp, grind =] lemma isAdmissiblePhysicalMode_iff (kx : ℂ) (ifaceResidual : ℝ) :
    IsAdmissiblePhysicalMode kx ifaceResidual ↔
      0 < kx.re ∧ 0 ≤ kx.im ∧ kx.im < 15 ∧ 0 ≤ ifaceResidual ∧ ifaceResidual < 1 / 1000 := by
  rfl
/-- Every admissible physical mode has a nonzero axial wavenumber `kx ≠ 0`. -/
theorem IsAdmissiblePhysicalMode.kx_ne_zero {kx : ℂ} {ifaceResidual : ℝ}
    (h : IsAdmissiblePhysicalMode kx ifaceResidual) : kx ≠ 0 := by
  rw [isAdmissiblePhysicalMode_iff] at h; rintro rfl; exact lt_irrefl 0 h.1
/-- Every admissible physical mode has strictly positive phase velocity for `0 < omega`. -/
theorem IsAdmissiblePhysicalMode.phaseVelocity_pos {omega : ℝ} {kx : ℂ} {ifaceResidual : ℝ}
    (homega : 0 < omega) (h : IsAdmissiblePhysicalMode kx ifaceResidual) :
    0 < phaseVelocity omega kx :=
  Papers.arxiv_2306_10064.phaseVelocity_pos homega ((isAdmissiblePhysicalMode_iff _ _).mp h).1
/-- Compatibility of `0 ≤ Im(k_x) ≤ 10` attenuation display bound with
`IsAdmissiblePhysicalMode`. -/
theorem isAdmissiblePhysicalMode_of_im_le_ten {kx : ℂ} {ifaceResidual : ℝ}
    (hre : 0 < kx.re) (h0 : 0 ≤ kx.im) (him : kx.im ≤ 10) (hr0 : 0 ≤ ifaceResidual)
    (hr1 : ifaceResidual < 1 / 1000) : IsAdmissiblePhysicalMode kx ifaceResidual :=
  (isAdmissiblePhysicalMode_iff _ _).mpr ⟨hre, h0, by linarith, hr0, hr1⟩
/-- Non-vacuity and strictness witness for `IsAdmissiblePhysicalMode`, `Im(k_x) ≤ 10`, and
rejection of negative attenuation (`1 - i`). -/
theorem admissiblePhysicalMode_filter_witness :
    IsAdmissiblePhysicalMode (1 + Complex.I) 0 ∧ (1 + Complex.I).im ≤ 10 ∧
      IsAdmissiblePhysicalMode (1 + 12 * Complex.I) 0 ∧ ¬ (1 + 12 * Complex.I).im ≤ 10 ∧
      ¬ IsAdmissiblePhysicalMode (1 - Complex.I) 0 := by
  simp only [isAdmissiblePhysicalMode_iff]; norm_num

end Papers.arxiv_2306_10064
