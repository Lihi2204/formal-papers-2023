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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_07889.PDEModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Radially Symmetric Oxygen Distribution and Regional Thresholds

Formalization of the radially symmetric oxygen field and regional threshold relations from
Section 3.1 of Erik Blom and Stefan Engblom, *Morphological stability for in silico models of
avascular tumors* (`arXiv:2309.07889`, `main.tex` lines 859–955).

## Main declarations

- `Papers.«arxiv-2309.07889».kProl`, `Papers.«arxiv-2309.07889».kDeath`,
  `Papers.«arxiv-2309.07889».radialThresholdRHS`, `Papers.«arxiv-2309.07889».HasRadialOxygenEqs`:
  reduced oxygen parameters (`K_prol`, `K_death`) and regional threshold relations
  (`eq:PDE_regional_relations`).
- `Papers.«arxiv-2309.07889».radialOxygen`, `Papers.«arxiv-2309.07889».radialOxygenSource`,
  `Papers.«arxiv-2309.07889».radialOxygenPlanar`: exact piecewise radial oxygen profile, source
  density, interface `C¹` matching, Neumann flux identity (`eq:PDE_oxygen_law_radialsymmetry`), and
  planar `IsOxygenPDEOn` / `HarmonicOnNhd` solutions (`eq:PDE_oxygen_radialsymmetry`).

## Source correspondence

- `main.tex` (`\label{subsec:analysis_radial_symmetry}`):
  `\label{eq:PDE_oxygen_law_radialsymmetry}`, `\label{eq:PDE_oxygen_radialsymmetry}`,
  `\label{eq:PDE_regional_relations}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

/-! ### 1. Reduced Oxygen Parameters and Regional Threshold Relations -/

section RegionalRelations

/-- Reduced proliferation oxygen parameter `K_prol = 4 (1 - κ_prol) / λ`
(`eq:PDE_regional_relations`). -/
def kProl (par : TumorParams) : ℝ :=
  4 * (1 - par.kappaProl) / par.lam

theorem kProl_def (par : TumorParams) :
    kProl par = 4 * (1 - par.kappaProl) / par.lam := rfl

/-- Reduced death oxygen parameter `K_death = 4 (1 - κ_death) / λ`
(`eq:PDE_regional_relations`). -/
def kDeath (par : TumorParams) : ℝ :=
  4 * (1 - par.kappaDeath) / par.lam

theorem kDeath_def (par : TumorParams) :
    kDeath par = 4 * (1 - par.kappaDeath) / par.lam := rfl

/-- Reduced proliferation parameter of `nondimParams par R` when `par.cOut ≠ 0`. -/
theorem kProl_nondimParams {par : TumorParams} (hc : par.cOut ≠ 0) (R : ℝ) :
    kProl (nondimParams par R) = 4 * (par.cOut - par.kappaProl) / par.lam := by
  rw [kProl_def, nondimParams_kappaProl, nondimParams_lam]
  field_simp [hc]

@[simp]
theorem kProl_nondimParams_of_cOut_eq_one {par : TumorParams} (hc : par.cOut = 1) (R : ℝ) :
    kProl (nondimParams par R) = kProl par := by
  rw [kProl_nondimParams (by simp [hc]), hc, kProl_def]

/-- Reduced death parameter of `nondimParams par R` when `par.cOut ≠ 0`. -/
theorem kDeath_nondimParams {par : TumorParams} (hc : par.cOut ≠ 0) (R : ℝ) :
    kDeath (nondimParams par R) = 4 * (par.cOut - par.kappaDeath) / par.lam := by
  rw [kDeath_def, nondimParams_kappaDeath, nondimParams_lam]
  field_simp [hc]

@[simp]
theorem kDeath_nondimParams_of_cOut_eq_one {par : TumorParams} (hc : par.cOut = 1) (R : ℝ) :
    kDeath (nondimParams par R) = kDeath par := by
  rw [kDeath_nondimParams (by simp [hc]), hc, kDeath_def]

theorem kProl_nonneg {par : TumorParams} (hpar : par.IsPositive) (hk : par.kappaProl ≤ 1) :
    0 ≤ kProl par := by
  rw [kProl_def]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hk)) hpar.lam_pos.le

theorem kProl_nondimParams_nonneg {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) : 0 ≤ kProl (nondimParams par R) := by
  have hn := nondimParams_isPositive hpar hR
  exact kProl_nonneg hn (by simpa [nondimParams_cOut] using hn.kappaProl_le_cOut)

theorem kProl_le_kDeath {par : TumorParams} (hpar : par.IsPositive) :
    kProl par ≤ kDeath par := by
  rw [kProl_def, kDeath_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hpar.kappaDeath_le_kappaProl 1) (by norm_num))
    hpar.lam_pos.le

/-- Right-hand side `-r_p² log(r_p²) + r_n² log(r²) - r² + r_p²` of `eq:PDE_regional_relations`. -/
def radialThresholdRHS (rn r rp : ℝ) : ℝ :=
  -(rp ^ 2) * Real.log (rp ^ 2) + rn ^ 2 * Real.log (r ^ 2) - r ^ 2 + rp ^ 2

theorem radialThresholdRHS_def (rn r rp : ℝ) :
    radialThresholdRHS rn r rp =
      -(rp ^ 2) * Real.log (rp ^ 2) + rn ^ 2 * Real.log (r ^ 2) - r ^ 2 + rp ^ 2 := rfl

@[simp]
theorem radialThresholdRHS_zero_left (r rp : ℝ) :
    radialThresholdRHS 0 r rp = -(rp ^ 2) * Real.log (rp ^ 2) - r ^ 2 + rp ^ 2 := by
  simp [radialThresholdRHS_def]

theorem radialThresholdRHS_self_right (rn rp : ℝ) :
    radialThresholdRHS rn rp rp = -(rp ^ 2 - rn ^ 2) * Real.log (rp ^ 2) := by
  rw [radialThresholdRHS_def]
  ring

private lemma radial_log_sub_lt_sq_sub {rn r₁ r₂ : ℝ} (hrn : 0 ≤ rn)
    (hr₁ : rn ≤ r₁) (hr₂ : r₁ < r₂) :
    rn ^ 2 * (Real.log r₂ - Real.log r₁) < (r₂ ^ 2 - r₁ ^ 2) / 2 := by
  rcases eq_or_lt_of_le (hrn.trans hr₁) with h0 | hr₁_pos
  · have hrn0 : rn = 0 := le_antisymm (hr₁.trans h0.symm.le) hrn
    subst rn
    have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq' (by linarith) hr₂
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    linarith
  · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₂
    have hrat_gt : 1 < (r₂ / r₁) ^ 2 := by
      rw [one_lt_sq_iff₀ (div_pos hr₂_pos hr₁_pos).le]
      exact (one_lt_div hr₁_pos).mpr hr₂
    have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hrat_gt) hrat_gt.ne'
    have hlog_eq : Real.log ((r₂ / r₁) ^ 2) = 2 * (Real.log r₂ - Real.log r₁) := by
      rw [Real.log_pow, Real.log_div hr₂_pos.ne' hr₁_pos.ne']; norm_num
    rw [hlog_eq] at hlog
    have hrn_sq : rn ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith) hr₁
    have hdiff_pos : 0 < r₂ ^ 2 - r₁ ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hr₂)
    have hid : (r₂ / r₁) ^ 2 - 1 = (r₂ ^ 2 - r₁ ^ 2) / r₁ ^ 2 := by field_simp [hr₁_pos.ne']
    rcases eq_or_lt_of_le hrn with rfl | hrn_pos
    · simpa using div_pos hdiff_pos zero_lt_two
    · have hmul := mul_lt_mul_of_pos_left hlog (sq_pos_of_pos hrn_pos)
      have hbound : rn ^ 2 * ((r₂ / r₁) ^ 2 - 1) ≤ r₂ ^ 2 - r₁ ^ 2 := by
        rw [hid, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hr₁_pos)]
        nlinarith
      linarith

private lemma radial_log_sub_le_sq_sub {rn r₁ r₂ : ℝ} (hrn : 0 ≤ rn)
    (hr₁ : rn ≤ r₁) (hr₂ : r₁ ≤ r₂) :
    rn ^ 2 * (Real.log r₂ - Real.log r₁) ≤ (r₂ ^ 2 - r₁ ^ 2) / 2 := by
  rcases eq_or_lt_of_le hr₂ with rfl | hlt
  · simp
  · exact (radial_log_sub_lt_sq_sub hrn hr₁ hlt).le

theorem radialThresholdRHS_strictAntiOn {rn rp : ℝ} (hrn : 0 ≤ rn) :
    StrictAntiOn (fun r ↦ radialThresholdRHS rn r rp) (Ici rn) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hlog := radial_log_sub_lt_sq_sub hrn hr₁ hlt
  dsimp only
  rw [radialThresholdRHS_def, radialThresholdRHS_def, Real.log_pow, Real.log_pow]
  norm_num at *
  linarith

theorem radialThresholdRHS_antitone {rn rp : ℝ} (hrn : 0 ≤ rn) :
    AntitoneOn (fun r ↦ radialThresholdRHS rn r rp) (Ici rn) :=
  (radialThresholdRHS_strictAntiOn hrn).antitoneOn

theorem radialThresholdRHS_nonneg {rn r rp : ℝ} (hrn : 0 ≤ rn) (hr₁ : rn ≤ r)
    (hr₂ : r ≤ rp) (hrp : rp ≤ 1) : 0 ≤ radialThresholdRHS rn r rp := by
  have hanti := radialThresholdRHS_antitone (rp := rp) hrn hr₁ (hr₁.trans hr₂) hr₂
  have hself : 0 ≤ radialThresholdRHS rn rp rp := by
    rw [radialThresholdRHS_self_right]
    have hrp_sq_nn : 0 ≤ rp ^ 2 - rn ^ 2 :=
      sub_nonneg.mpr (sq_le_sq' (by linarith) (hr₁.trans hr₂))
    have hlog_le : Real.log (rp ^ 2) ≤ 0 := by
      rcases eq_or_lt_of_le (hrn.trans (hr₁.trans hr₂)) with h0 | hpos
      · simp [← h0]
      · exact Real.log_nonpos (sq_nonneg rp) (by nlinarith)
    have hrew : -(rp ^ 2 - rn ^ 2) * Real.log (rp ^ 2) =
        (rp ^ 2 - rn ^ 2) * (-Real.log (rp ^ 2)) := by ring
    rw [hrew]
    exact mul_nonneg hrp_sq_nn (neg_nonneg.mpr hlog_le)
  exact hself.trans hanti

/-- Regional threshold relations (`eq:PDE_regional_relations`) tying `(K_prol, K_death)` to
`(r_n, r_q, r_p)`. -/
def HasRadialOxygenEqs (par : TumorParams) (rn rq rp : ℝ) : Prop :=
  kProl par = radialThresholdRHS rn rq rp ∧ kDeath par = radialThresholdRHS rn rn rp

@[simp, grind =]
theorem hasRadialOxygenEqs_iff (par : TumorParams) (rn rq rp : ℝ) :
    HasRadialOxygenEqs par rn rq rp ↔
      kProl par = radialThresholdRHS rn rq rp ∧ kDeath par = radialThresholdRHS rn rn rp :=
  Iff.rfl

end RegionalRelations

/-! ### 2. Radially Symmetric Oxygen Profile, Neumann Matching, and Planar PDE -/

section RadialOxygen

/-- Exact piecewise radially symmetric oxygen profile `c(r)` (`eq:PDE_oxygen_radialsymmetry`). -/
def radialOxygen (lam kappaDeath rn rp r : ℝ) : ℝ :=
  if rp ≤ r then 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log r
  else if rn ≤ r then
    1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2)
  else kappaDeath

theorem radialOxygen_def (lam kappaDeath rn rp r : ℝ) :
    radialOxygen lam kappaDeath rn rp r =
      if rp ≤ r then 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log r
      else if rn ≤ r then
        1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2)
      else kappaDeath := rfl

@[simp, grind =]
theorem radialOxygen_of_le (lam kappaDeath rn : ℝ) {rp r : ℝ} (hr : rp ≤ r) :
    radialOxygen lam kappaDeath rn rp r = 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log r := by
  simp only [radialOxygen_def, hr, ↓reduceIte]

@[simp, grind =]
theorem radialOxygen_of_le_lt (lam kappaDeath : ℝ) {rn r rp : ℝ}
    (hr₁ : rn ≤ r) (hr₂ : r < rp) :
    radialOxygen lam kappaDeath rn rp r =
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2) := by
  simp only [radialOxygen_def, not_le.mpr hr₂, ↓reduceIte, hr₁]

theorem radialOxygen_of_mem_Icc (lam kappaDeath : ℝ) {rn r rp : ℝ}
    (hr₁ : rn ≤ r) (hr₂ : r ≤ rp) :
    radialOxygen lam kappaDeath rn rp r =
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r + (r ^ 2 - rp ^ 2) / 2) := by
  rcases eq_or_lt_of_le hr₂ with rfl | hlt
  · rw [radialOxygen_of_le _ _ _ le_rfl]; ring
  · exact radialOxygen_of_le_lt lam kappaDeath hr₁ hlt

@[simp, grind =]
theorem radialOxygen_of_lt (lam kappaDeath : ℝ) {rn rp r : ℝ}
    (hr₁ : r < rn) (hr₂ : rn ≤ rp) :
    radialOxygen lam kappaDeath rn rp r = kappaDeath := by
  simp only [radialOxygen_def, not_le.mpr (hr₁.trans_le hr₂), ↓reduceIte, not_le.mpr hr₁]

theorem radialOxygen_one (lam kappaDeath rn : ℝ) {rp : ℝ} (hrp : rp ≤ 1) :
    radialOxygen lam kappaDeath rn rp 1 = 1 := by
  rw [radialOxygen_of_le _ _ _ hrp, Real.log_one, mul_zero, add_zero]

private lemma radialOxygen_eq_of_kThreshold {lam kappaDeath c0 r rn rp : ℝ} (hlam : lam ≠ 0)
    (hr₁ : rn ≤ r) (hr₂ : r ≤ rp)
    (heq : 4 * (1 - c0) / lam = radialThresholdRHS rn r rp) :
    radialOxygen lam kappaDeath rn rp r = c0 := by
  rw [radialOxygen_of_mem_Icc lam kappaDeath hr₁ hr₂, radialThresholdRHS_def,
    Real.log_pow, Real.log_pow] at *
  norm_num at heq
  have hmul := congrArg (fun x ↦ (lam / 4) * x) heq
  have hlhs : (lam / 4) * (4 * (1 - c0) / lam) = 1 - c0 := by field_simp [hlam]
  rw [hlhs] at hmul
  linarith

theorem radialOxygen_at_rq {par : TumorParams} (hlam : par.lam ≠ 0) {rn rq rp : ℝ}
    (hr₁ : rn ≤ rq) (hr₂ : rq ≤ rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    radialOxygen par.lam par.kappaDeath rn rp rq = par.kappaProl :=
  radialOxygen_eq_of_kThreshold hlam hr₁ hr₂ (by simpa [kProl_def] using heqs.1)

theorem radialOxygen_at_rn {par : TumorParams} (hlam : par.lam ≠ 0) {rn rq rp : ℝ}
    (hr : rn ≤ rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    radialOxygen par.lam par.kappaDeath rn rp rn = par.kappaDeath :=
  radialOxygen_eq_of_kThreshold hlam le_rfl hr (by simpa [kDeath_def] using heqs.2)

theorem radialOxygen_of_le_rn {par : TumorParams} (hlam : par.lam ≠ 0) {rn rq rp r : ℝ}
    (hr : r ≤ rn) (hrp : rn ≤ rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    radialOxygen par.lam par.kappaDeath rn rp r = par.kappaDeath := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact radialOxygen_at_rn hlam hrp heqs
  · exact radialOxygen_of_lt _ _ hlt hrp

theorem strictMonoOn_radialOxygen_Icc {lam kappaDeath rn rp : ℝ}
    (hlam : 0 < lam) (hrn : 0 ≤ rn) :
    StrictMonoOn (radialOxygen lam kappaDeath rn rp) (Icc rn rp) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [radialOxygen_of_mem_Icc lam kappaDeath hr₁.1 hr₁.2,
    radialOxygen_of_mem_Icc lam kappaDeath hr₂.1 hr₂.2]
  have hlog := radial_log_sub_lt_sq_sub hrn hr₁.1 hlt
  linarith [mul_pos (half_pos hlam) (by linarith :
    0 < (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r₂ + (r₂ ^ 2 - rp ^ 2) / 2) -
      (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r₁ + (r₁ ^ 2 - rp ^ 2) / 2))]

theorem monotoneOn_radialOxygen_Icc {lam kappaDeath rn rp : ℝ} (hlam : 0 ≤ lam) (hrn : 0 ≤ rn) :
    MonotoneOn (radialOxygen lam kappaDeath rn rp) (Icc rn rp) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [radialOxygen_of_mem_Icc lam kappaDeath hr₁.1 hr₁.2,
    radialOxygen_of_mem_Icc lam kappaDeath hr₂.1 hr₂.2]
  have hlog := radial_log_sub_le_sq_sub hrn hr₁.1 hle
  linarith [mul_nonneg (div_nonneg hlam zero_le_two) (by linarith :
    0 ≤ (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r₂ + (r₂ ^ 2 - rp ^ 2) / 2) -
      (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log r₁ + (r₁ ^ 2 - rp ^ 2) / 2))]

theorem monotoneOn_radialOxygen_Ici {lam kappaDeath rn rp : ℝ}
    (hlam : 0 ≤ lam) (hrn : 0 ≤ rn) (hrp : rn ≤ rp) :
    MonotoneOn (radialOxygen lam kappaDeath rn rp) (Ici rn) := by
  intro r₁ hr₁ r₂ hr₂ hle
  by_cases h1 : r₁ ≤ rp
  · by_cases h2 : r₂ ≤ rp
    · exact monotoneOn_radialOxygen_Icc (kappaDeath := kappaDeath) hlam hrn ⟨hr₁, h1⟩ ⟨hr₂, h2⟩ hle
    · have hrp_lt : rp < r₂ := lt_of_not_ge h2
      have hmid :=
        monotoneOn_radialOxygen_Icc (kappaDeath := kappaDeath) hlam hrn ⟨hr₁, h1⟩ ⟨hrp, le_rfl⟩ h1
      have hout : radialOxygen lam kappaDeath rn rp rp ≤
          radialOxygen lam kappaDeath rn rp r₂ := by
        rw [radialOxygen_of_le _ _ _ le_rfl, radialOxygen_of_le _ _ _ hrp_lt.le]
        rcases eq_or_lt_of_le (hrn.trans hrp) with h0 | hpos_rp
        · have hrp0 : rp = 0 := h0.symm
          have hrn0 : rn = 0 := le_antisymm (hrp.trans hrp0.le) hrn
          simp [hrp0, hrn0]
        · have hcoeff : 0 ≤ (lam / 2) * (rp ^ 2 - rn ^ 2) :=
            mul_nonneg (div_nonneg hlam zero_le_two) (sub_nonneg.mpr (sq_le_sq' (by linarith) hrp))
          linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hpos_rp hrp_lt.le) hcoeff]
      exact hmid.trans hout
  · have hrp_lt₁ : rp < r₁ := lt_of_not_ge h1
    rw [radialOxygen_of_le _ _ _ hrp_lt₁.le, radialOxygen_of_le _ _ _ (hrp_lt₁.le.trans hle)]
    have hcoeff : 0 ≤ (lam / 2) * (rp ^ 2 - rn ^ 2) :=
      mul_nonneg (div_nonneg hlam zero_le_two) (sub_nonneg.mpr (sq_le_sq' (by linarith) hrp))
    linarith [mul_le_mul_of_nonneg_left
      (Real.log_le_log ((hrn.trans hrp).trans_lt hrp_lt₁) hle) hcoeff]

theorem kappaDeath_le_radialOxygen {par : TumorParams} (hlam : 0 ≤ par.lam) (hlam0 : par.lam ≠ 0)
    {rn rq rp r : ℝ} (hrn : 0 ≤ rn) (hrp : rn ≤ rp) (hr : rn ≤ r)
    (heqs : HasRadialOxygenEqs par rn rq rp) :
    par.kappaDeath ≤ radialOxygen par.lam par.kappaDeath rn rp r :=
  calc
    par.kappaDeath = radialOxygen par.lam par.kappaDeath rn rp rn :=
      (radialOxygen_at_rn hlam0 hrp heqs).symm
    _ ≤ radialOxygen par.lam par.kappaDeath rn rp r :=
      monotoneOn_radialOxygen_Ici hlam hrn hrp le_rfl hr hr

theorem radialOxygen_le_one {lam kappaDeath rn rp r : ℝ} (hlam : 0 ≤ lam) (hrn : 0 ≤ rn)
    (hrp₁ : rn ≤ rp) (hrp₂ : rp ≤ 1) (hr₁ : rn ≤ r) (hr₂ : r ≤ 1) :
    radialOxygen lam kappaDeath rn rp r ≤ 1 := by
  have h := monotoneOn_radialOxygen_Ici (kappaDeath := kappaDeath) hlam hrn hrp₁ hr₁
    (hr₁.trans hr₂) hr₂
  simpa [radialOxygen_one lam kappaDeath rn hrp₂] using h

private lemma hasDerivAt_outer_branch (lam rn rp r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t ↦ 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log t)
      ((lam / (2 * r)) * (rp ^ 2 - rn ^ 2)) r := by
  refine (((Real.hasDerivAt_log hr).const_mul
    ((lam / 2) * (rp ^ 2 - rn ^ 2))).const_add 1).congr_deriv ?_
  field_simp [hr]

private lemma hasDerivAt_inner_branch (lam rn rp r : ℝ) (hr : r ≠ 0) :
    HasDerivAt
      (fun t ↦ 1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t + (t ^ 2 - rp ^ 2) / 2))
      ((lam / (2 * r)) * (r ^ 2 - rn ^ 2)) r := by
  have h1 : HasDerivAt (fun t ↦ rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t)
      (-(rn ^ 2 * r⁻¹)) r := by
    simpa using (hasDerivAt_const r (rp ^ 2 * Real.log rp)).fun_sub
      ((Real.hasDerivAt_log hr).const_mul (rn ^ 2))
  have h2 : HasDerivAt (fun t ↦ (t ^ 2 - rp ^ 2) / 2) r r := by
    simpa using ((hasDerivAt_pow 2 r).sub_const (rp ^ 2)).div_const 2
  refine (((h1.add h2).const_mul (lam / 2)).const_add 1).congr_deriv ?_
  field_simp [hr]; ring

theorem hasDerivAt_radialOxygen_of_gt (lam kappaDeath : ℝ) {rn rp r : ℝ}
    (hrp : 0 ≤ rp) (hr : rp < r) :
    HasDerivAt (radialOxygen lam kappaDeath rn rp) ((lam / (2 * r)) * (rp ^ 2 - rn ^ 2)) r := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝 r]
      fun t ↦ 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact radialOxygen_of_le lam kappaDeath rn ht.le
  exact (hasDerivAt_outer_branch lam rn rp r (hrp.trans_lt hr).ne').congr_of_eventuallyEq hev

theorem hasDerivAt_radialOxygen_of_mem_Ioo (lam kappaDeath : ℝ) {rn rp r : ℝ}
    (hrn : 0 ≤ rn) (hr₁ : rn < r) (hr₂ : r < rp) :
    HasDerivAt (radialOxygen lam kappaDeath rn rp) ((lam / (2 * r)) * (r ^ 2 - rn ^ 2)) r := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝 r] fun t ↦
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t + (t ^ 2 - rp ^ 2) / 2) := by
    filter_upwards [Ioo_mem_nhds hr₁ hr₂] with t ht
    exact radialOxygen_of_le_lt lam kappaDeath ht.1.le ht.2
  exact (hasDerivAt_inner_branch lam rn rp r (hrn.trans_lt hr₁).ne').congr_of_eventuallyEq hev

theorem hasDerivAt_radialOxygen_of_lt (lam kappaDeath : ℝ) {rn rp r : ℝ}
    (hr₁ : r < rn) (hr₂ : rn ≤ rp) :
    HasDerivAt (radialOxygen lam kappaDeath rn rp) 0 r := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝 r] fun _ ↦ kappaDeath := by
    filter_upwards [Iio_mem_nhds hr₁] with t ht
    exact radialOxygen_of_lt lam kappaDeath ht hr₂
  exact (hasDerivAt_const r kappaDeath).congr_of_eventuallyEq hev

theorem hasDerivWithinAt_radialOxygen_Iic_rp (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrn : 0 ≤ rn) (hrp : rn < rp) :
    HasDerivWithinAt (radialOxygen lam kappaDeath rn rp)
      ((lam / (2 * rp)) * (rp ^ 2 - rn ^ 2)) (Iic rp) rp := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝[Iic rp] rp] fun t ↦
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t + (t ^ 2 - rp ^ 2) / 2) := by
    have hmem : Ioc rn rp ∈ 𝓝[Iic rp] rp :=
      mem_nhdsWithin.mpr ⟨Ioi rn, isOpen_Ioi, hrp, fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    filter_upwards [hmem] with t ht
    exact radialOxygen_of_mem_Icc lam kappaDeath ht.1.le ht.2
  exact (hasDerivAt_inner_branch lam rn rp rp
    (hrn.trans_lt hrp).ne').hasDerivWithinAt.congr_of_eventuallyEq hev
    (by rw [radialOxygen_of_mem_Icc lam kappaDeath hrp.le le_rfl])

theorem hasDerivWithinAt_radialOxygen_Ici_rp (lam kappaDeath rn : ℝ) {rp : ℝ} (hrp : 0 < rp) :
    HasDerivWithinAt (radialOxygen lam kappaDeath rn rp)
      ((lam / (2 * rp)) * (rp ^ 2 - rn ^ 2)) (Ici rp) rp := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝[Ici rp] rp]
      fun t ↦ 1 + (lam / 2) * (rp ^ 2 - rn ^ 2) * Real.log t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact radialOxygen_of_le lam kappaDeath rn ht
  exact (hasDerivAt_outer_branch lam rn rp rp hrp.ne').hasDerivWithinAt.congr_of_eventuallyEq
    hev (by rw [radialOxygen_of_le lam kappaDeath rn le_rfl])

/-- Full two-sided derivative (`C¹` matching) of `radialOxygen` at `r_p` (`0 ≤ r_n < r_p`). -/
theorem hasDerivAt_radialOxygen_rp (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrn : 0 ≤ rn) (hrp : rn < rp) :
    HasDerivAt (radialOxygen lam kappaDeath rn rp)
      ((lam / (2 * rp)) * (rp ^ 2 - rn ^ 2)) rp := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact (hasDerivWithinAt_radialOxygen_Iic_rp lam kappaDeath hrn hrp).union
    (hasDerivWithinAt_radialOxygen_Ici_rp lam kappaDeath rn (hrn.trans_lt hrp))

theorem hasDerivWithinAt_radialOxygen_Ici_rn (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrn : 0 < rn) (hrp : rn < rp) :
    HasDerivWithinAt (radialOxygen lam kappaDeath rn rp) 0 (Ici rn) rn := by
  have hev : radialOxygen lam kappaDeath rn rp =ᶠ[𝓝[Ici rn] rn] fun t ↦
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t + (t ^ 2 - rp ^ 2) / 2) := by
    have hmem : Ico rn rp ∈ 𝓝[Ici rn] rn :=
      mem_nhdsWithin.mpr ⟨Iio rp, isOpen_Iio, hrp, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    filter_upwards [hmem] with t ht
    exact radialOxygen_of_le_lt lam kappaDeath ht.1 ht.2
  have hd : HasDerivAt (fun t ↦
      1 + (lam / 2) * (rp ^ 2 * Real.log rp - rn ^ 2 * Real.log t + (t ^ 2 - rp ^ 2) / 2))
      0 rn := by simpa using hasDerivAt_inner_branch lam rn rp rn hrn.ne'
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev
    (by rw [radialOxygen_of_mem_Icc lam kappaDeath le_rfl hrp.le])

theorem hasDerivWithinAt_radialOxygen_Iic_rn {par : TumorParams} (hlam : par.lam ≠ 0)
    {rn rq rp : ℝ} (hrp : rn ≤ rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    HasDerivWithinAt (radialOxygen par.lam par.kappaDeath rn rp) 0 (Iic rn) rn := by
  have hev : radialOxygen par.lam par.kappaDeath rn rp =ᶠ[𝓝[Iic rn] rn]
      fun _ ↦ par.kappaDeath := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact radialOxygen_of_le_rn hlam ht hrp heqs
  exact (hasDerivAt_const rn par.kappaDeath).hasDerivWithinAt.congr_of_eventuallyEq hev
    (radialOxygen_at_rn hlam hrp heqs)

/-- Full two-sided derivative (`C¹` matching) of `radialOxygen` at `r_n > 0`
under `HasRadialOxygenEqs`. -/
theorem hasDerivAt_radialOxygen_rn {par : TumorParams} (hlam : par.lam ≠ 0)
    {rn rq rp : ℝ} (hrn : 0 < rn) (hrp : rn < rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    HasDerivAt (radialOxygen par.lam par.kappaDeath rn rp) 0 rn := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact (hasDerivWithinAt_radialOxygen_Iic_rn hlam hrp.le heqs).union
    (hasDerivWithinAt_radialOxygen_Ici_rn par.lam par.kappaDeath hrn hrp)

theorem hasDerivWithinAt_radialOxygen_Ici_zero (lam kappaDeath : ℝ) {rp : ℝ} (hrp : 0 < rp) :
    HasDerivWithinAt (radialOxygen lam kappaDeath 0 rp) 0 (Ici 0) 0 := by
  have hev : radialOxygen lam kappaDeath 0 rp =ᶠ[𝓝[Ici 0] 0]
      fun t ↦ 1 + (lam / 2) * (rp ^ 2 * Real.log rp + (t ^ 2 - rp ^ 2) / 2) := by
    have hmem : Ico 0 rp ∈ 𝓝[Ici 0] 0 :=
      mem_nhdsWithin.mpr ⟨Iio rp, isOpen_Iio, hrp, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    filter_upwards [hmem] with t ht
    rw [radialOxygen_of_le_lt lam kappaDeath ht.1 ht.2]; simp
  have hd : HasDerivAt
      (fun t ↦ 1 + (lam / 2) * (rp ^ 2 * Real.log rp + (t ^ 2 - rp ^ 2) / 2)) 0 0 := by
    simpa using ((((hasDerivAt_pow 2 (0 : ℝ)).sub_const (rp ^ 2)).div_const 2).const_add
      (rp ^ 2 * Real.log rp)).const_mul (lam / 2) |>.const_add 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq hev ?_
  rw [radialOxygen_of_le_lt lam kappaDeath le_rfl hrp]; simp

/-- Full two-sided derivative of `radialOxygen` at `0` when `r_n = 0 < r_p`. -/
theorem hasDerivAt_radialOxygen_zero {par : TumorParams} (hlam : par.lam ≠ 0)
    {rq rp : ℝ} (hrp : 0 < rp) (heqs : HasRadialOxygenEqs par 0 rq rp) :
    HasDerivAt (radialOxygen par.lam par.kappaDeath 0 rp) 0 0 := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact (hasDerivWithinAt_radialOxygen_Iic_rn hlam hrp.le heqs).union
    (hasDerivWithinAt_radialOxygen_Ici_zero par.lam par.kappaDeath hrp)

/-- Radial oxygen sink density `s_c(r)` (`eq:PDE_oxygen_law_radialsymmetry`). -/
def radialOxygenSource (lam rn rp s : ℝ) : ℝ :=
  if rn ≤ s ∧ s ≤ rp then -lam else 0

theorem radialOxygenSource_def (lam rn rp s : ℝ) :
    radialOxygenSource lam rn rp s = if rn ≤ s ∧ s ≤ rp then -lam else 0 := rfl

@[simp, grind =]
theorem radialOxygenSource_of_mem_Icc (lam : ℝ) {rn rp s : ℝ} (hs : s ∈ Icc rn rp) :
    radialOxygenSource lam rn rp s = -lam := by
  simp only [radialOxygenSource_def, hs.1, hs.2, and_self, ↓reduceIte]

@[simp, grind =]
theorem radialOxygenSource_of_lt (lam : ℝ) {rn rp s : ℝ} (hs : s < rn) :
    radialOxygenSource lam rn rp s = 0 := by
  simp only [radialOxygenSource_def, not_le.mpr hs, false_and, ↓reduceIte]

@[simp, grind =]
theorem radialOxygenSource_of_gt (lam : ℝ) {rn rp s : ℝ} (hs : rp < s) :
    radialOxygenSource lam rn rp s = 0 := by
  simp only [radialOxygenSource_def, not_le.mpr hs, and_false, ↓reduceIte]

/-- Exact radial source integral `∫₀^r s_c(s) s ds = -λ (r² - r_n²) / 2` for `0 ≤ r_n ≤ r ≤ r_p`. -/
theorem intervalIntegral_radialOxygenSource_mul (lam : ℝ) {rn r rp : ℝ}
    (hrn : 0 ≤ rn) (hr₁ : rn ≤ r) (hr₂ : r ≤ rp) :
    ∫ s in (0 : ℝ)..r, radialOxygenSource lam rn rp s * s = -lam * (r ^ 2 - rn ^ 2) / 2 := by
  have huIoo₁ : EqOn (fun _ : ℝ ↦ (0 : ℝ)) (fun s ↦ radialOxygenSource lam rn rp s * s)
      (uIoo 0 rn) := by
    intro s hs
    rw [uIoo_of_le hrn] at hs
    simp [radialOxygenSource_of_lt lam hs.2]
  have hint₁ : IntervalIntegrable (fun s ↦ radialOxygenSource lam rn rp s * s) volume 0 rn :=
    (intervalIntegrable_congr_uIoo huIoo₁).mp intervalIntegrable_const
  have hval₁ : ∫ s in (0 : ℝ)..rn, radialOxygenSource lam rn rp s * s = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hrn (fun s hs ↦ (huIoo₁ (by
      rwa [uIoo_of_le hrn])).symm), intervalIntegral.integral_zero]
  have hcongr₂ : EqOn (fun s ↦ radialOxygenSource lam rn rp s * s) (fun s ↦ (-lam) * s)
      (uIcc rn r) := by
    intro s hs
    rw [uIcc_of_le hr₁] at hs
    dsimp only
    rw [radialOxygenSource_of_mem_Icc lam ⟨hs.1, hs.2.trans hr₂⟩]
  have hint₂ : IntervalIntegrable (fun s ↦ radialOxygenSource lam rn rp s * s) volume rn r :=
    (intervalIntegrable_congr_uIoo fun s hs ↦
      (hcongr₂ (by
        rw [uIcc_of_le hr₁]; rw [uIoo_of_le hr₁] at hs; exact Ioo_subset_Icc_self hs)).symm).mp
      ((continuous_const.mul continuous_id).intervalIntegrable rn r)
  have hval₂ : ∫ s in rn..r, radialOxygenSource lam rn rp s * s = -lam * (r ^ 2 - rn ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr hcongr₂, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂, hval₁, hval₂, zero_add]

theorem deriv_radialOxygen_eq_neumann_of_mem_Ioo (lam kappaDeath : ℝ) {rn r rp : ℝ}
    (hrn : 0 ≤ rn) (hr₁ : rn < r) (hr₂ : r < rp) :
    deriv (radialOxygen lam kappaDeath rn rp) r =
      -(1 / r) * ∫ s in (0 : ℝ)..r, radialOxygenSource lam rn rp s * s := by
  rw [(hasDerivAt_radialOxygen_of_mem_Ioo lam kappaDeath hrn hr₁ hr₂).deriv,
    intervalIntegral_radialOxygenSource_mul lam hrn hr₁.le hr₂.le]
  field_simp [(hrn.trans_lt hr₁).ne']

theorem deriv_radialOxygen_rp_eq_neumann (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrn : 0 ≤ rn) (hrp : rn < rp) :
    deriv (radialOxygen lam kappaDeath rn rp) rp =
      -(1 / rp) * ∫ s in (0 : ℝ)..rp, radialOxygenSource lam rn rp s * s := by
  rw [(hasDerivAt_radialOxygen_rp lam kappaDeath hrn hrp).deriv,
    intervalIntegral_radialOxygenSource_mul lam hrn hrp.le le_rfl]
  field_simp [(hrn.trans_lt hrp).ne']

theorem deriv_radialOxygen_rn_eq_neumann {par : TumorParams} (hlam : par.lam ≠ 0)
    {rn rq rp : ℝ} (hrn : 0 < rn) (hrp : rn < rp) (heqs : HasRadialOxygenEqs par rn rq rp) :
    deriv (radialOxygen par.lam par.kappaDeath rn rp) rn =
      -(1 / rn) * ∫ s in (0 : ℝ)..rn, radialOxygenSource par.lam rn rp s * s := by
  rw [(hasDerivAt_radialOxygen_rn hlam hrn hrp heqs).deriv,
    intervalIntegral_radialOxygenSource_mul par.lam hrn.le le_rfl hrp.le]
  simp

theorem deriv_radialOxygen_zero_eq_neumann {par : TumorParams} (hlam : par.lam ≠ 0)
    {rq rp : ℝ} (hrp : 0 < rp) (heqs : HasRadialOxygenEqs par 0 rq rp) :
    deriv (radialOxygen par.lam par.kappaDeath 0 rp) 0 =
      -(1 / 0) * ∫ s in (0 : ℝ)..0, radialOxygenSource par.lam 0 rp s * s := by
  rw [(hasDerivAt_radialOxygen_zero hlam hrp heqs).deriv]
  simp

/-- Bundled Neumann integral identity `eq:PDE_oxygen_law_radialsymmetry` at every interface
`r_i ∈ {r_n, r_q, r_p}`. -/
theorem deriv_radialOxygen_eq_neumann_mem_interfaces {par : TumorParams} (hlam : par.lam ≠ 0)
    {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrnq : rn < rq) (hrqp : rq < rp)
    (heqs : HasRadialOxygenEqs par rn rq rp) :
    ∀ ri ∈ ({rn, rq, rp} : Set ℝ),
      deriv (radialOxygen par.lam par.kappaDeath rn rp) ri =
        -(1 / ri) * ∫ s in (0 : ℝ)..ri, radialOxygenSource par.lam rn rp s * s := by
  intro ri hri
  rcases hri with rfl | rfl | rfl
  · rcases eq_or_lt_of_le hrn with rfl | hrn_pos
    · exact deriv_radialOxygen_zero_eq_neumann hlam (hrnq.trans hrqp) heqs
    · exact deriv_radialOxygen_rn_eq_neumann hlam hrn_pos (hrnq.trans hrqp) heqs
  · exact deriv_radialOxygen_eq_neumann_of_mem_Ioo par.lam par.kappaDeath hrn hrnq hrqp
  · exact deriv_radialOxygen_rp_eq_neumann par.lam par.kappaDeath hrn (hrnq.trans hrqp)

/-- Planar radial oxygen field `x ↦ radialOxygen lam kappaDeath rn rp ‖x‖` on `ℝ²`. -/
def radialOxygenPlanar (lam kappaDeath rn rp : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialOxygen lam kappaDeath rn rp ‖x‖

theorem radialOxygenPlanar_def (lam kappaDeath rn rp : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialOxygenPlanar lam kappaDeath rn rp x = radialOxygen lam kappaDeath rn rp ‖x‖ := rfl

@[simp, grind =]
theorem radialOxygenPlanar_apply (lam kappaDeath rn rp : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialOxygenPlanar lam kappaDeath rn rp x = radialOxygen lam kappaDeath rn rp ‖x‖ := rfl

private lemma harmonicOnNhd_log_norm_euclideanFinTwo :
    HarmonicOnNhd (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) ({0}ᶜ : Set _) := by
  simpa using TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two
    (E := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin 0

private lemma contDiffAt_and_laplacian_quad (c₀ a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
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

private lemma contDiffAt_and_laplacian_radial_quadratic_log (c₀ a b : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 - b * Real.log ‖y‖) x ∧
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 - b * Real.log ‖y‖) x = 4 * a := by
  have hlog : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ b * Real.log ‖y‖) x :=
    (harmonicOnNhd_log_norm_euclideanFinTwo x hx).const_smul
  obtain ⟨hq_cd, hq_lap⟩ := contDiffAt_and_laplacian_quad c₀ a x
  refine ⟨hq_cd.sub hlog.1, ?_⟩
  have hdiff : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + a * ‖y‖ ^ 2 - b * Real.log ‖y‖) =
      (fun y ↦ c₀ + a * ‖y‖ ^ 2) - (fun y ↦ b * Real.log ‖y‖) := rfl
  rw [hdiff, hq_cd.laplacian_sub hlog.1, hq_lap, hlog.2.self_of_nhds, Pi.zero_apply, sub_zero]

theorem harmonicOnNhd_radialOxygenPlanar_outer (lam kappaDeath rn : ℝ) {rp : ℝ} (hrp : 0 ≤ rp) :
    HarmonicOnNhd (radialOxygenPlanar lam kappaDeath rn rp)
      {x : EuclideanSpace ℝ (Fin 2) | rp < ‖x‖} := by
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hrp.trans_lt hx)
  have hharm : HarmonicAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ((lam / 2) * (rp ^ 2 - rn ^ 2)) * Real.log ‖y‖) x :=
    (harmonicAt_const 1).add (harmonicOnNhd_log_norm_euclideanFinTwo x hx0).const_smul
  have hev : radialOxygenPlanar lam kappaDeath rn rp =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ((lam / 2) * (rp ^ 2 - rn ^ 2)) * Real.log ‖y‖ := by
    filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hx] with y hy
    rw [radialOxygenPlanar_apply, radialOxygen_of_le lam kappaDeath rn hy.le]
  exact (harmonicAt_congr_nhds hev).mpr hharm

theorem contDiffOn_radialOxygenPlanar_outer (lam kappaDeath rn : ℝ) {rp : ℝ} (hrp : 0 ≤ rp) :
    ContDiffOn ℝ 2 (radialOxygenPlanar lam kappaDeath rn rp)
      {x : EuclideanSpace ℝ (Fin 2) | rp < ‖x‖ ∧ ‖x‖ < 1} :=
  (harmonicOnNhd_radialOxygenPlanar_outer lam kappaDeath rn hrp).contDiffOn.mono fun _ hx ↦ hx.1

theorem laplacian_radialOxygenPlanar_outer (lam kappaDeath rn : ℝ) {rp : ℝ} (hrp : 0 ≤ rp)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : rp < ‖x‖) :
    Δ (radialOxygenPlanar lam kappaDeath rn rp) x = 0 :=
  (harmonicOnNhd_radialOxygenPlanar_outer lam kappaDeath rn hrp x hx).2.self_of_nhds

theorem isOxygenPDEOn_radialOxygenPlanar_outer {par : TumorParams} (hc : par.cOut = 1)
    {rn rp : ℝ} (hrp₀ : 0 ≤ rp) (hrp₁ : rp ≤ 1) :
    IsOxygenPDEOn par 1 {x : EuclideanSpace ℝ (Fin 2) | rp < ‖x‖ ∧ ‖x‖ < 1}
      (radialOxygenPlanar par.lam par.kappaDeath rn rp) (fun _ ↦ 0) := by
  rw [isOxygenPDEOn_iff]
  refine ⟨contDiffOn_radialOxygenPlanar_outer par.lam par.kappaDeath rn hrp₀, ?_, ?_⟩
  · intro x hx
    rw [laplacian_radialOxygenPlanar_outer par.lam par.kappaDeath rn hrp₀ hx.1]; simp
  · intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [radialOxygenPlanar_apply, hx, radialOxygen_one par.lam par.kappaDeath rn hrp₁, hc]

private lemma radialOxygenPlanar_annulus_eventuallyEq (lam kappaDeath rn rp : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : rn < ‖x‖ ∧ ‖x‖ < rp) :
    radialOxygenPlanar lam kappaDeath rn rp =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) +
          (lam / 4) * ‖y‖ ^ 2 - ((lam / 2) * rn ^ 2) * Real.log ‖y‖ := by
  filter_upwards [(isOpen_Ioo.preimage continuous_norm).mem_nhds hx] with y hy
  rw [radialOxygenPlanar_apply, radialOxygen_of_le_lt lam kappaDeath hy.1.le hy.2]
  ring

theorem contDiffOn_radialOxygenPlanar_annulus (lam kappaDeath : ℝ) {rn rp : ℝ} (hrn : 0 ≤ rn) :
    ContDiffOn ℝ 2 (radialOxygenPlanar lam kappaDeath rn rp)
      {x : EuclideanSpace ℝ (Fin 2) | rn < ‖x‖ ∧ ‖x‖ < rp} := by
  intro x hx
  have h := contDiffAt_and_laplacian_radial_quadratic_log
    (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) (lam / 4) ((lam / 2) * rn ^ 2)
    (norm_pos_iff.mp (hrn.trans_lt hx.1))
  exact (h.1.congr_of_eventuallyEq
    (radialOxygenPlanar_annulus_eventuallyEq lam kappaDeath rn rp hx)).contDiffWithinAt

theorem laplacian_radialOxygenPlanar_annulus (lam kappaDeath : ℝ) {rn rp : ℝ} (hrn : 0 ≤ rn)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : rn < ‖x‖ ∧ ‖x‖ < rp) :
    Δ (radialOxygenPlanar lam kappaDeath rn rp) x = lam := by
  have h := contDiffAt_and_laplacian_radial_quadratic_log
    (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) (lam / 4) ((lam / 2) * rn ^ 2)
    (norm_pos_iff.mp (hrn.trans_lt hx.1))
  rw [(laplacian_congr_nhds
    (radialOxygenPlanar_annulus_eventuallyEq lam kappaDeath rn rp hx)).self_of_nhds, h.2]
  ring

theorem isOxygenPDEOn_radialOxygenPlanar_annulus {par : TumorParams} (hpar : par.IsPositive)
    (hc : par.cOut = 1) {rn rq rp : ℝ} (hrn : 0 ≤ rn) (hrp : rp ≤ 1)
    (heqs : HasRadialOxygenEqs par rn rq rp) :
    IsOxygenPDEOn par 1 {x : EuclideanSpace ℝ (Fin 2) | rn < ‖x‖ ∧ ‖x‖ < rp}
      (radialOxygenPlanar par.lam par.kappaDeath rn rp) (fun _ ↦ 1) := by
  rw [isOxygenPDEOn_iff]
  refine ⟨contDiffOn_radialOxygenPlanar_annulus par.lam par.kappaDeath hrn, ?_, ?_⟩
  · intro x hx
    have hc_ge : par.kappaDeath ≤ radialOxygenPlanar par.lam par.kappaDeath rn rp x :=
      kappaDeath_le_radialOxygen hpar.lam_pos.le hpar.lam_pos.ne' hrn
        (hx.1.trans hx.2).le hx.1.le heqs
    rw [laplacian_radialOxygenPlanar_annulus par.lam par.kappaDeath hrn hx]
    simp only [hc_ge, ↓reduceIte, mul_one]
  · intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [radialOxygenPlanar_apply, hx, radialOxygen_one par.lam par.kappaDeath rn hrp, hc]

private lemma radialOxygenPlanar_ball_eventuallyEq (lam kappaDeath rp : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 rp) :
    radialOxygenPlanar lam kappaDeath 0 rp =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) + (lam / 4) * ‖y‖ ^ 2 := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [mem_ball_zero_iff] at hy
  rw [radialOxygenPlanar_apply, radialOxygen_of_le_lt lam kappaDeath (norm_nonneg y) hy]
  ring

theorem contDiffOn_radialOxygenPlanar_ball_of_rn_eq_zero (lam kappaDeath rp : ℝ) :
    ContDiffOn ℝ 2 (radialOxygenPlanar lam kappaDeath 0 rp) (Metric.ball 0 rp) := fun x hx ↦
  ((contDiffAt_and_laplacian_quad
    (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) (lam / 4) x).1.congr_of_eventuallyEq
    (radialOxygenPlanar_ball_eventuallyEq lam kappaDeath rp hx)).contDiffWithinAt

theorem laplacian_radialOxygenPlanar_ball_of_rn_eq_zero (lam kappaDeath rp : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 rp) :
    Δ (radialOxygenPlanar lam kappaDeath 0 rp) x = lam := by
  have hev := radialOxygenPlanar_ball_eventuallyEq lam kappaDeath rp hx
  rw [(laplacian_congr_nhds hev).self_of_nhds, (contDiffAt_and_laplacian_quad
    (1 + (lam / 2) * (rp ^ 2 * Real.log rp - rp ^ 2 / 2)) (lam / 4) x).2]
  ring

theorem isOxygenPDEOn_radialOxygenPlanar_ball_of_rn_eq_zero {par : TumorParams}
    (hpar : par.IsPositive) (hc : par.cOut = 1) {rq rp : ℝ} (hrp : rp ≤ 1)
    (heqs : HasRadialOxygenEqs par 0 rq rp) :
    IsOxygenPDEOn par 1 (Metric.ball 0 rp)
      (radialOxygenPlanar par.lam par.kappaDeath 0 rp) (fun _ ↦ 1) := by
  rw [isOxygenPDEOn_iff]
  refine ⟨contDiffOn_radialOxygenPlanar_ball_of_rn_eq_zero par.lam par.kappaDeath rp, ?_, ?_⟩
  · intro x hx
    rw [mem_ball_zero_iff] at hx
    have hc_ge : par.kappaDeath ≤ radialOxygenPlanar par.lam par.kappaDeath 0 rp x :=
      kappaDeath_le_radialOxygen hpar.lam_pos.le hpar.lam_pos.ne' le_rfl
        ((norm_nonneg x).trans hx.le) (norm_nonneg x) heqs
    rw [laplacian_radialOxygenPlanar_ball_of_rn_eq_zero par.lam par.kappaDeath rp
      (mem_ball_zero_iff.mpr hx)]
    simp only [hc_ge, ↓reduceIte, mul_one]
  · intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [radialOxygenPlanar_apply, hx, radialOxygen_one par.lam par.kappaDeath 0 hrp, hc]

theorem harmonicOnNhd_radialOxygenPlanar_necrotic (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrp : rn ≤ rp) :
    HarmonicOnNhd (radialOxygenPlanar lam kappaDeath rn rp) (Metric.ball 0 rn) := by
  intro x hx
  have hev : radialOxygenPlanar lam kappaDeath rn rp =ᶠ[𝓝 x] fun _ ↦ kappaDeath := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [mem_ball_zero_iff] at hy
    rw [radialOxygenPlanar_apply, radialOxygen_of_lt lam kappaDeath hy hrp]
  exact (harmonicAt_congr_nhds hev).mpr (harmonicAt_const kappaDeath)

theorem contDiffOn_radialOxygenPlanar_necrotic (lam kappaDeath : ℝ) {rn rp : ℝ} (hrp : rn ≤ rp) :
    ContDiffOn ℝ 2 (radialOxygenPlanar lam kappaDeath rn rp) (Metric.ball 0 rn) :=
  (harmonicOnNhd_radialOxygenPlanar_necrotic lam kappaDeath hrp).contDiffOn

theorem laplacian_radialOxygenPlanar_necrotic (lam kappaDeath : ℝ) {rn rp : ℝ}
    (hrp : rn ≤ rp) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 rn) :
    Δ (radialOxygenPlanar lam kappaDeath rn rp) x = 0 :=
  (harmonicOnNhd_radialOxygenPlanar_necrotic lam kappaDeath hrp x hx).2.self_of_nhds

theorem isOxygenPDEOn_radialOxygenPlanar_necrotic {par : TumorParams} (hc : par.cOut = 1)
    {rn rp : ℝ} (hrp₁ : rn ≤ rp) (hrp₂ : rp ≤ 1) :
    IsOxygenPDEOn par 1 (Metric.ball 0 rn)
      (radialOxygenPlanar par.lam par.kappaDeath rn rp) (fun _ ↦ 0) := by
  rw [isOxygenPDEOn_iff]
  refine ⟨contDiffOn_radialOxygenPlanar_necrotic par.lam par.kappaDeath hrp₁, ?_, ?_⟩
  · intro x hx
    rw [laplacian_radialOxygenPlanar_necrotic par.lam par.kappaDeath hrp₁ hx]; simp
  · intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    rw [radialOxygenPlanar_apply, hx, radialOxygen_one par.lam par.kappaDeath rn hrp₂, hc]

end RadialOxygen

end Papers.arxiv_2309_07889

end
