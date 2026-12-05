module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.TwoSectorArea
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Derivative Roots, Area Decomposition, and Critical-Point Refutation (`arXiv:2309.15573v1`)

Formalization of `lemma:Der_Phi_Roots`, the exact sector-rotation area decomposition
`eq:A_L_N_A_R`, a concrete counterexample refuting the critical-point isolation claim of
`lemma:A_decomp_AL_AR`, and an unbounded-intersection witness for `Theor:Inter_Two_Sectors`
(`archive.tex`), proved under standard Lean axioms.

## Main declarations

* `twoSectorAreaFormula`, `repaired_quad_interArea_below_eq_twoSectorAreaFormula`,
  `repaired_quad_interArea_below_of_offsets_eq_twoSectorAreaFormula`,
  `hasDerivAt_twoSectorAreaFormula`, `deriv_twoSectorAreaFormula`,
  `hasDerivAt_twoSectorAreaFormula_theta`, `deriv_twoSectorAreaFormula_theta`.
* `rootAngle`, `phiRoot₁`, `phiRoot₂`, `eq_phiRoot₁_or_phiRoot₂_of_deriv_eq_zero`,
  `atMostTwoLocalExtrema_phi`, `isLocalExtr_twoSectorAreaFormula_phi_ncard_le_two`.
* `openSector_sub_subset_openSector`, `volume_openSector_sub_sdiff_eq_zero`,
  `disjoint_openSector_left_rot`, `volume_symmDiff_openSector_eq_zero`,
  `interArea_decomp_AL_AR`, `interArea_decomp_AL_AR_of_finite`,
  `interArea_decomp_AL_AR_of_endpoint_finite`.
* `lemmaA_decomp_AL_AR_refutation`, `volume_openSector_eq_top`,
  `theorInterTwoSectors_unbounded_without_restriction`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 3 (`lemma:Der_Phi_Roots`, L626-780): `twoSectorAreaFormula`,
    `hasDerivAt_twoSectorAreaFormula`, `phiRoot₁`, `phiRoot₂`, `atMostTwoLocalExtrema_phi`,
    `isLocalExtr_twoSectorAreaFormula_phi_ncard_le_two`.
  - Section 3.1 (`lemma:A_decomp_AL_AR`, `eq:A_L_N_A_R`, L873-932):
    `interArea_decomp_AL_AR`, `lemmaA_decomp_AL_AR_refutation`.
  - Section 3.1 (`Theor:Inter_Two_Sectors`, L935-939):
    `theorInterTwoSectors_unbounded_without_restriction`.

## Formalization Notes

* `lemma:Der_Phi_Roots` (`archive.tex:729-752`) writes `\phi_1, \phi_2` using bare `\arctan`,
  which maps to `(-π/2, π/2)` rather than `(0, π)`; `rootAngle` adjusts negative ratios by
  `+ π` and handles vanishing denominators via `π/2`.
* `lemma:A_decomp_AL_AR` (`archive.tex:880, 919-932`) claims that partitioning `[θ₀, θ₀ + φ]`
  at the roots of `f_L = dA^L/dψ` and `f_R = dA^R/dψ` leaves at most one local extremum in
  intervals where `f_L * f_R < 0` (even writing `f_L + f_R` at L931). In fact, when `f_L` and
  `f_R` have the same sign (`f_L * f_R > 0`), `dA_φ/dθ = f_L - f_R` can vanish repeatedly;
  `lemmaA_decomp_AL_AR_refutation` constructs an explicit non-degenerate two-sector configuration
  with `0 < β < ω < π/2`, `0 < φ < π/2`, `C ∉ S_K`, `0 < f_L * f_R` everywhere on
  `[0, θ₁ - θ₀]`, and two distinct interior critical points inside `[θ₀, θ₁] ⊆ [θ₀, θ₀ + φ]`.
* `Theor:Inter_Two_Sectors` (`archive.tex:935-939`) omits the bounded-intersection hypothesis
  from `theor:Analytical_Area`, allowing infinite intersection area
  (`theorInterTwoSectors_unbounded_without_restriction`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set
open scoped Real EuclideanGeometry Pointwise Topology

/-! ### Section 1: Area Derivative and Explicit Extrema (`lemma:Der_Phi_Roots`) -/

section DerivativePhiRoots

/-- Two-term trigonometric area formula parameterized by coefficients `c₁, c₂`, static ray
angles `ω, β`, rotating direction `θ`, and inner aperture `φ` (`archive.tex:633-652`). -/
noncomputable def twoSectorAreaFormula (c₁ c₂ ω β θ φ : ℝ) : ℝ :=
  c₁ * Real.sin φ / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
    c₂ * Real.sin φ / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β))

/-- Definitional unfolding of `twoSectorAreaFormula`. -/
theorem twoSectorAreaFormula_def (c₁ c₂ ω β θ φ : ℝ) :
    twoSectorAreaFormula c₁ c₂ ω β θ φ =
      c₁ * Real.sin φ / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        c₂ * Real.sin φ / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by rfl

/-- Evaluation of `twoSectorAreaFormula`. -/
@[simp, grind =] theorem twoSectorAreaFormula_apply (c₁ c₂ ω β θ φ : ℝ) :
    twoSectorAreaFormula c₁ c₂ ω β θ φ =
      c₁ * Real.sin φ / (2 * Real.sin (θ + φ - ω) * Real.sin (θ - ω)) -
        c₂ * Real.sin φ / (2 * Real.sin (θ + φ - β) * Real.sin (θ - β)) := by rfl

/-- At `φ = 0`, `twoSectorAreaFormula` vanishes identically. -/
theorem twoSectorAreaFormula_zero (c₁ c₂ ω β θ : ℝ) :
    twoSectorAreaFormula c₁ c₂ ω β θ 0 = 0 := by
  simp

/-- Repaired below-case intersection area of two sectors equals `twoSectorAreaFormula`. -/
theorem repaired_quad_interArea_below_eq_twoSectorAreaFormula (K C : EuclideanSpace ℝ (Fin 2))
    {β ω θ φ : ℝ} (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2)
    (hφ0 : 0 < φ) (hφπ : φ < π) (hs₂_pos : 0 < raySlopeLineParam C K β θ)
    (hs_lt : raySlopeLineParam C K β θ < raySlopeLineParam C K ω θ)
    (hs₂'_pos : 0 < raySlopeLineParam C K β (θ + φ))
    (hs_lt' : raySlopeLineParam C K β (θ + φ) < raySlopeLineParam C K ω (θ + φ))
    (hmem₀ : C + raySlopeLineParam C K β θ • unitDir θ ∈ closedSector K β (ω - β))
    (hmem₁ : C + raySlopeLineParam C K ω θ • unitDir θ ∈ closedSector K β (ω - β)) :
    interArea (closedSector K β (ω - β)) C θ φ =
      twoSectorAreaFormula (verticalOffset C K ω ^ 2 * Real.cos ω ^ 2)
        (verticalOffset C K β ^ 2 * Real.cos β ^ 2) ω β θ φ := by
  rw [repaired_quad_interArea_below K C hβ_lo hβω hω_hi hφ0 hφπ hs₂_pos hs_lt hs₂'_pos hs_lt'
    hmem₀ hmem₁, twoSectorAreaFormula_def]
  ring

/-- Offset-hypothesis form equating `interArea` with `twoSectorAreaFormula`. -/
theorem repaired_quad_interArea_below_of_offsets_eq_twoSectorAreaFormula
    (K C : EuclideanSpace ℝ (Fin 2)) {β ω θ φ : ℝ}
    (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2)
    (hφ0 : 0 < φ) (hφπ : φ < π)
    (hΔ₂ : 0 < verticalOffset C K β) (hΔ₁ : 0 < verticalOffset C K ω)
    (hs₂_pos : 0 < raySlopeLineParam C K β θ)
    (hs_lt : raySlopeLineParam C K β θ < raySlopeLineParam C K ω θ)
    (hs₂'_pos : 0 < raySlopeLineParam C K β (θ + φ))
    (hs_lt' : raySlopeLineParam C K β (θ + φ) < raySlopeLineParam C K ω (θ + φ)) :
    interArea (closedSector K β (ω - β)) C θ φ =
      twoSectorAreaFormula (verticalOffset C K ω ^ 2 * Real.cos ω ^ 2)
        (verticalOffset C K β ^ 2 * Real.cos β ^ 2) ω β θ φ := by
  rw [repaired_quad_interArea_below_of_offsets K C hβ_lo hβω hω_hi hφ0 hφπ hΔ₂ hΔ₁
    hs₂_pos hs_lt hs₂'_pos hs_lt', twoSectorAreaFormula_def]
  ring

private lemma hasDerivAt_areaTerm_phi (c α θ φ : ℝ)
    (hα₀ : Real.sin (θ - α) ≠ 0) (hα : Real.sin (θ + φ - α) ≠ 0) :
    HasDerivAt (fun φ' ↦ c * Real.sin φ' / (2 * Real.sin (θ + φ' - α) * Real.sin (θ - α)))
      (c / (2 * Real.sin (θ + φ - α) ^ 2)) φ := by
  have hlin : HasDerivAt (fun φ' : ℝ ↦ θ + φ' - α) 1 φ := by
    simpa using ((hasDerivAt_id φ).const_add θ).sub_const α
  have hsin : HasDerivAt (fun φ' : ℝ ↦ Real.sin (θ + φ' - α)) (Real.cos (θ + φ - α)) φ := by
    simpa using hlin.sin
  have hnum : HasDerivAt (fun φ' : ℝ ↦ c * Real.sin φ') (c * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul c
  have hden : HasDerivAt (fun φ' : ℝ ↦ 2 * Real.sin (θ + φ' - α) * Real.sin (θ - α))
      (2 * Real.cos (θ + φ - α) * Real.sin (θ - α)) φ := by
    simpa only [mul_assoc] using (hsin.const_mul 2).mul_const (Real.sin (θ - α))
  have hne : 2 * Real.sin (θ + φ - α) * Real.sin (θ - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hα) hα₀
  refine (hnum.fun_div hden hne).congr_deriv ?_
  have hsub : Real.sin (θ + φ - α) * Real.cos φ - Real.cos (θ + φ - α) * Real.sin φ =
      Real.sin (θ - α) := by
    simpa [show θ + φ - α - φ = θ - α by ring] using (Real.sin_sub (θ + φ - α) φ).symm
  have hnum_eq : c * Real.cos φ * (2 * Real.sin (θ + φ - α) * Real.sin (θ - α)) -
      c * Real.sin φ * (2 * Real.cos (θ + φ - α) * Real.sin (θ - α)) =
      2 * c * Real.sin (θ - α) ^ 2 := by
    linear_combination 2 * c * Real.sin (θ - α) * hsub
  rw [hnum_eq]
  field_simp [hα, hα₀]

/-- Exact `φ`-derivative of `twoSectorAreaFormula` (`lemma:Der_Phi_Roots`, `L633-652`). -/
theorem hasDerivAt_twoSectorAreaFormula (c₁ c₂ ω β θ φ : ℝ)
    (hω₀ : Real.sin (θ - ω) ≠ 0) (hβ₀ : Real.sin (θ - β) ≠ 0)
    (hω : Real.sin (θ + φ - ω) ≠ 0) (hβ : Real.sin (θ + φ - β) ≠ 0) :
    HasDerivAt (fun φ' ↦ twoSectorAreaFormula c₁ c₂ ω β θ φ')
      (c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2)) φ := by
  simpa only [twoSectorAreaFormula_def] using
    (hasDerivAt_areaTerm_phi c₁ ω θ φ hω₀ hω).fun_sub (hasDerivAt_areaTerm_phi c₂ β θ φ hβ₀ hβ)

/-- `deriv` evaluation for `twoSectorAreaFormula` with respect to `φ`. -/
theorem deriv_twoSectorAreaFormula (c₁ c₂ ω β θ φ : ℝ)
    (hω₀ : Real.sin (θ - ω) ≠ 0) (hβ₀ : Real.sin (θ - β) ≠ 0)
    (hω : Real.sin (θ + φ - ω) ≠ 0) (hβ : Real.sin (θ + φ - β) ≠ 0) :
    deriv (fun φ' ↦ twoSectorAreaFormula c₁ c₂ ω β θ φ') φ =
      c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2) :=
  (hasDerivAt_twoSectorAreaFormula c₁ c₂ ω β θ φ hω₀ hβ₀ hω hβ).deriv

private lemma hasDerivAt_areaTerm_theta (c α θ φ : ℝ)
    (hα₀ : Real.sin (θ - α) ≠ 0) (hα : Real.sin (θ + φ - α) ≠ 0) :
    HasDerivAt (fun θ' ↦ c * Real.sin φ / (2 * Real.sin (θ' + φ - α) * Real.sin (θ' - α)))
      (c / (2 * Real.sin (θ + φ - α) ^ 2) - c / (2 * Real.sin (θ - α) ^ 2)) θ := by
  have h1 : HasDerivAt (fun θ' : ℝ ↦ Real.sin (θ' + φ - α)) (Real.cos (θ + φ - α)) θ := by
    simpa using (((hasDerivAt_id θ).add_const φ).sub_const α).sin
  have h2 : HasDerivAt (fun θ' : ℝ ↦ Real.sin (θ' - α)) (Real.cos (θ - α)) θ := by
    simpa using ((hasDerivAt_id θ).sub_const α).sin
  have hden : HasDerivAt (fun θ' : ℝ ↦ 2 * Real.sin (θ' + φ - α) * Real.sin (θ' - α))
      (2 * Real.cos (θ + φ - α) * Real.sin (θ - α) +
        2 * Real.sin (θ + φ - α) * Real.cos (θ - α)) θ := by
    simpa only [mul_assoc] using (h1.const_mul 2).fun_mul h2
  have hne : 2 * Real.sin (θ + φ - α) * Real.sin (θ - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hα) hα₀
  refine ((hasDerivAt_const θ (c * Real.sin φ)).fun_div hden hne).congr_deriv ?_
  have htrig : -(Real.sin φ * (Real.cos (θ + φ - α) * Real.sin (θ - α) +
      Real.sin (θ + φ - α) * Real.cos (θ - α))) =
      Real.sin (θ - α) ^ 2 - Real.sin (θ + φ - α) ^ 2 := by
    rw [show θ + φ - α = (θ - α) + φ by ring, Real.sin_add, Real.cos_add]
    have hsq := Real.sin_sq_add_cos_sq φ
    linear_combination Real.sin (θ - α) ^ 2 * hsq
  have hnum : -(c * Real.sin φ * (2 * Real.cos (θ + φ - α) * Real.sin (θ - α) +
      2 * Real.sin (θ + φ - α) * Real.cos (θ - α))) =
      2 * c * (Real.sin (θ - α) ^ 2 - Real.sin (θ + φ - α) ^ 2) := by
    linear_combination 2 * c * htrig
  have hzero_mul : (0 : ℝ) * (2 * Real.sin (θ + φ - α) * Real.sin (θ - α)) -
      c * Real.sin φ * (2 * Real.cos (θ + φ - α) * Real.sin (θ - α) +
        2 * Real.sin (θ + φ - α) * Real.cos (θ - α)) =
      2 * c * (Real.sin (θ - α) ^ 2 - Real.sin (θ + φ - α) ^ 2) := by
    linarith
  rw [hzero_mul]
  field_simp [hα, hα₀]

/-- Exact `θ`-derivative of `twoSectorAreaFormula`. -/
theorem hasDerivAt_twoSectorAreaFormula_theta (c₁ c₂ ω β θ φ : ℝ)
    (hω₀ : Real.sin (θ - ω) ≠ 0) (hβ₀ : Real.sin (θ - β) ≠ 0)
    (hω : Real.sin (θ + φ - ω) ≠ 0) (hβ : Real.sin (θ + φ - β) ≠ 0) :
    HasDerivAt (fun θ' ↦ twoSectorAreaFormula c₁ c₂ ω β θ' φ)
      ((c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2)) -
        (c₁ / (2 * Real.sin (θ - ω) ^ 2) - c₂ / (2 * Real.sin (θ - β) ^ 2))) θ := by
  have hd := (hasDerivAt_areaTerm_theta c₁ ω θ φ hω₀ hω).fun_sub
    (hasDerivAt_areaTerm_theta c₂ β θ φ hβ₀ hβ)
  refine hd.congr_deriv ?_
  ring

/-- `deriv` evaluation for `twoSectorAreaFormula` with respect to `θ`. -/
theorem deriv_twoSectorAreaFormula_theta (c₁ c₂ ω β θ φ : ℝ)
    (hω₀ : Real.sin (θ - ω) ≠ 0) (hβ₀ : Real.sin (θ - β) ≠ 0)
    (hω : Real.sin (θ + φ - ω) ≠ 0) (hβ : Real.sin (θ + φ - β) ≠ 0) :
    deriv (fun θ' ↦ twoSectorAreaFormula c₁ c₂ ω β θ' φ) θ =
      (c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2)) -
        (c₁ / (2 * Real.sin (θ - ω) ^ 2) - c₂ / (2 * Real.sin (θ - β) ^ 2)) :=
  (hasDerivAt_twoSectorAreaFormula_theta c₁ c₂ ω β θ φ hω₀ hβ₀ hω hβ).deriv

/-- Angle in `(0, π)` solving `den * sin φ = num * cos φ` (adjusted from `arctan` on `(-π/2, π/2)`
and returning `π / 2` when `den = 0`). -/
noncomputable def rootAngle (num den : ℝ) : ℝ :=
  if den = 0 then π / 2
  else if 0 ≤ num / den then Real.arctan (num / den)
  else π + Real.arctan (num / den)

/-- Definitional unfolding of `rootAngle`. -/
theorem rootAngle_def (num den : ℝ) :
    rootAngle num den =
      if den = 0 then π / 2
      else if 0 ≤ num / den then Real.arctan (num / den)
      else π + Real.arctan (num / den) := by rfl

/-- Evaluation of `rootAngle`. -/
@[simp, grind =] theorem rootAngle_apply (num den : ℝ) :
    rootAngle num den =
      if den = 0 then π / 2
      else if 0 ≤ num / den then Real.arctan (num / den)
      else π + Real.arctan (num / den) := by rfl

/-- First explicit candidate critical point `φ₁ ∈ (0, π)` (`lemma:Der_Phi_Roots`, `L733`). -/
noncomputable def phiRoot₁ (c₁ c₂ ω β θ : ℝ) : ℝ :=
  rootAngle
    (Real.sqrt c₂ * Real.sin (θ - ω) - Real.sqrt c₁ * Real.sin (θ - β))
    (Real.sqrt c₁ * Real.cos (θ - β) - Real.sqrt c₂ * Real.cos (θ - ω))

/-- Definitional unfolding of `phiRoot₁`. -/
theorem phiRoot₁_def (c₁ c₂ ω β θ : ℝ) :
    phiRoot₁ c₁ c₂ ω β θ =
      rootAngle
        (Real.sqrt c₂ * Real.sin (θ - ω) - Real.sqrt c₁ * Real.sin (θ - β))
        (Real.sqrt c₁ * Real.cos (θ - β) - Real.sqrt c₂ * Real.cos (θ - ω)) := by rfl

/-- Evaluation of `phiRoot₁`. -/
@[simp, grind =] theorem phiRoot₁_apply (c₁ c₂ ω β θ : ℝ) :
    phiRoot₁ c₁ c₂ ω β θ =
      rootAngle
        (Real.sqrt c₂ * Real.sin (θ - ω) - Real.sqrt c₁ * Real.sin (θ - β))
        (Real.sqrt c₁ * Real.cos (θ - β) - Real.sqrt c₂ * Real.cos (θ - ω)) := by rfl

/-- Second explicit candidate critical point `φ₂ ∈ (0, π)` (`lemma:Der_Phi_Roots`, `L740`). -/
noncomputable def phiRoot₂ (c₁ c₂ ω β θ : ℝ) : ℝ :=
  rootAngle
    (-(Real.sqrt c₂ * Real.sin (θ - ω) + Real.sqrt c₁ * Real.sin (θ - β)))
    (Real.sqrt c₁ * Real.cos (θ - β) + Real.sqrt c₂ * Real.cos (θ - ω))

/-- Definitional unfolding of `phiRoot₂`. -/
theorem phiRoot₂_def (c₁ c₂ ω β θ : ℝ) :
    phiRoot₂ c₁ c₂ ω β θ =
      rootAngle
        (-(Real.sqrt c₂ * Real.sin (θ - ω) + Real.sqrt c₁ * Real.sin (θ - β)))
        (Real.sqrt c₁ * Real.cos (θ - β) + Real.sqrt c₂ * Real.cos (θ - ω)) := by rfl

/-- Evaluation of `phiRoot₂`. -/
@[simp, grind =] theorem phiRoot₂_apply (c₁ c₂ ω β θ : ℝ) :
    phiRoot₂ c₁ c₂ ω β θ =
      rootAngle
        (-(Real.sqrt c₂ * Real.sin (θ - ω) + Real.sqrt c₁ * Real.sin (θ - β)))
        (Real.sqrt c₁ * Real.cos (θ - β) + Real.sqrt c₂ * Real.cos (θ - ω)) := by rfl

private lemma eq_pi_div_two_of_cos_eq_zero {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hcos : Real.cos φ = 0) : φ = π / 2 :=
  Real.strictAntiOn_cos.injOn ⟨hφ0.le, hφπ.le⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [hcos, Real.cos_pi_div_two])

private lemma eq_rootAngle_of_mul_sin_eq_mul_cos {num den φ : ℝ}
    (hne : den ≠ 0 ∨ num ≠ 0) (hφ0 : 0 < φ) (hφπ : φ < π)
    (heq : den * Real.sin φ = num * Real.cos φ) :
    φ = rootAngle num den := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [rootAngle_def]
  split_ifs with hden hnonneg
  · subst hden
    have hnum : num ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    have hcos : Real.cos φ = 0 :=
      (mul_eq_zero.mp (by linarith : num * Real.cos φ = 0)).resolve_left hnum
    exact eq_pi_div_two_of_cos_eq_zero hφ0 hφπ hcos
  · have hcos_ne : Real.cos φ ≠ 0 := by
      intro hcos
      rw [hcos, mul_zero] at heq
      rcases mul_eq_zero.mp heq with rfl | hs <;> [exact hden rfl; exact hsin_pos.ne' hs]
    have htan : Real.tan φ = num / den := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hden]; linarith
    have htan_pos : 0 < Real.tan φ := lt_of_le_of_ne (htan ▸ hnonneg) (by
      rw [Real.tan_eq_sin_div_cos]; exact (div_ne_zero hsin_pos.ne' hcos_ne).symm)
    have hcos_pos : 0 < Real.cos φ := by
      rw [Real.tan_eq_sin_div_cos] at htan_pos; exact (div_pos_iff_of_pos_left hsin_pos).mp htan_pos
    have hlt : φ < π / 2 := by
      by_contra hge; push Not at hge
      have hle : Real.cos φ ≤ Real.cos (π / 2) := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hφ0.le, hφπ.le⟩ hge
      rw [Real.cos_pi_div_two] at hle; exact hcos_pos.not_ge hle
    rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) hlt]
  · have hcos_ne : Real.cos φ ≠ 0 := by
      intro hcos
      rw [hcos, mul_zero] at heq
      rcases mul_eq_zero.mp heq with rfl | hs <;> [exact hden rfl; exact hsin_pos.ne' hs]
    have htan : Real.tan φ = num / den := by
      rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hden]; linarith
    have htan_neg : Real.tan φ < 0 := htan ▸ not_le.mp hnonneg
    have hcos_neg : Real.cos φ < 0 := by
      rw [Real.tan_eq_sin_div_cos] at htan_neg
      exact (div_neg_iff.mp htan_neg).elim (fun h ↦ h.2) (fun h ↦ (hsin_pos.not_gt h.1).elim)
    have hgt : π / 2 < φ := by
      by_contra hle; push Not at hle
      have hge : Real.cos (π / 2) ≤ Real.cos φ := Real.strictAntiOn_cos.antitoneOn
        ⟨hφ0.le, hφπ.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
      rw [Real.cos_pi_div_two] at hge; exact hcos_neg.not_ge hge
    have htan_sub : Real.tan (φ - π) = num / den := by rw [Real.tan_sub_pi, htan]
    rw [← htan_sub, Real.arctan_tan (by linarith) (by linarith)]; ring

private lemma pair_ne_zero_of_sin_ne_zero {c₁ c₂ α₁ α₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsin : Real.sin (α₁ - α₂) ≠ 0) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    Real.sqrt c₁ * Real.cos α₁ - s * Real.sqrt c₂ * Real.cos α₂ ≠ 0 ∨
      s * Real.sqrt c₂ * Real.sin α₂ - Real.sqrt c₁ * Real.sin α₁ ≠ 0 := by
  by_contra hboth; push Not at hboth
  have h1 : Real.sqrt c₁ * Real.cos α₁ = s * Real.sqrt c₂ * Real.cos α₂ := by linarith [hboth.1]
  have h2 : Real.sqrt c₁ * Real.sin α₁ = s * Real.sqrt c₂ * Real.sin α₂ := by linarith [hboth.2]
  have hsq : c₁ = c₂ := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsum : (Real.sqrt c₁ * Real.cos α₁) ^ 2 + (Real.sqrt c₁ * Real.sin α₁) ^ 2 =
        (s * Real.sqrt c₂ * Real.cos α₂) ^ 2 + (s * Real.sqrt c₂ * Real.sin α₂) ^ 2 := by
      rw [h1, h2]
    have hL : (Real.sqrt c₁ * Real.cos α₁) ^ 2 + (Real.sqrt c₁ * Real.sin α₁) ^ 2 = c₁ := by
      calc (Real.sqrt c₁ * Real.cos α₁) ^ 2 + (Real.sqrt c₁ * Real.sin α₁) ^ 2
          = Real.sqrt c₁ ^ 2 * (Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) := by ring
        _ = c₁ := by rw [Real.sq_sqrt hc₁.le, Real.cos_sq_add_sin_sq, mul_one]
    have hR : (s * Real.sqrt c₂ * Real.cos α₂) ^ 2 + (s * Real.sqrt c₂ * Real.sin α₂) ^ 2 = c₂ := by
      calc (s * Real.sqrt c₂ * Real.cos α₂) ^ 2 + (s * Real.sqrt c₂ * Real.sin α₂) ^ 2
          = s ^ 2 * Real.sqrt c₂ ^ 2 * (Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2) := by ring
        _ = c₂ := by rw [hs2, Real.sq_sqrt hc₂.le, Real.cos_sq_add_sin_sq]; ring
    linarith
  subst hsq
  have hr : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  have hc : Real.cos α₁ = s * Real.cos α₂ := by nlinarith
  have hs' : Real.sin α₁ = s * Real.sin α₂ := by nlinarith
  apply hsin; rw [Real.sin_sub, hs', hc]; ring

/-- Every root `φ ∈ (0, π)` of the `φ`-derivative equation equals `phiRoot₁` or `phiRoot₂`. -/
theorem eq_phiRoot₁_or_phiRoot₂_of_deriv_eq_zero {c₁ c₂ ω β θ φ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2)
    (hφ : φ ∈ Ioo 0 π) (hω : Real.sin (θ + φ - ω) ≠ 0) (hβ : Real.sin (θ + φ - β) ≠ 0)
    (hzero : c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2) = 0) :
    φ = phiRoot₁ c₁ c₂ ω β θ ∨ φ = phiRoot₂ c₁ c₂ ω β θ := by
  have hsq : c₁ * Real.sin (θ + φ - β) ^ 2 = c₂ * Real.sin (θ + φ - ω) ^ 2 := by
    have h2ω : 2 * Real.sin (θ + φ - ω) ^ 2 ≠ 0 := by positivity
    have h2β : 2 * Real.sin (θ + φ - β) ^ 2 ≠ 0 := by positivity
    rw [sub_eq_zero, div_eq_div_iff h2ω h2β] at hzero; linarith
  have hfac : (Real.sqrt c₁ * Real.sin (θ + φ - β) - Real.sqrt c₂ * Real.sin (θ + φ - ω)) *
      (Real.sqrt c₁ * Real.sin (θ + φ - β) + Real.sqrt c₂ * Real.sin (θ + φ - ω)) = 0 := by
    nlinarith [Real.sq_sqrt hc₁.le, Real.sq_sqrt hc₂.le]
  have hsin_diff : Real.sin ((θ - β) - (θ - ω)) ≠ 0 := by
    rw [show (θ - β) - (θ - ω) = ω - β by ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβω) (by linarith)).ne'
  have h1 : Real.sin (θ + φ - β) =
      Real.sin (θ - β) * Real.cos φ + Real.cos (θ - β) * Real.sin φ := by
    simpa [show (θ - β) + φ = θ + φ - β by ring] using Real.sin_add (θ - β) φ
  have h2 : Real.sin (θ + φ - ω) =
      Real.sin (θ - ω) * Real.cos φ + Real.cos (θ - ω) * Real.sin φ := by
    simpa [show (θ - ω) + φ = θ + φ - ω by ring] using Real.sin_add (θ - ω) φ
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · left
    rw [h1, h2] at hpos
    have hne := pair_ne_zero_of_sin_ne_zero hc₁ hc₂ hsin_diff 1 (Or.inl rfl)
    simp only [one_mul] at hne
    exact eq_rootAngle_of_mul_sin_eq_mul_cos hne hφ.1 hφ.2 (by linarith)
  · right
    rw [h1, h2] at hneg
    have hne := pair_ne_zero_of_sin_ne_zero hc₁ hc₂ hsin_diff (-1) (Or.inr rfl)
    have hne' : Real.sqrt c₁ * Real.cos (θ - β) + Real.sqrt c₂ * Real.cos (θ - ω) ≠ 0 ∨
        -(Real.sqrt c₂ * Real.sin (θ - ω) + Real.sqrt c₁ * Real.sin (θ - β)) ≠ 0 := by
      rcases hne with h | h <;> [left; right] <;> convert h using 1 <;> ring
    exact eq_rootAngle_of_mul_sin_eq_mul_cos hne' hφ.1 hφ.2 (by linarith)

/-- **`lemma:Der_Phi_Roots` (`archive.tex:626-780`)**: for `0 < c₁`, `0 < c₂`,
`-π/2 < β < ω < π/2`, and any `θ : ℝ`, `phiRoot₁` and `phiRoot₂` capture every root in `(0, π)`
of the `φ`-derivative; hence the critical-point set in `(0, π)` is finite of cardinality `≤ 2`. -/
theorem atMostTwoLocalExtrema_phi {c₁ c₂ ω β : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2) (θ : ℝ) :
    (∃ φ₁ φ₂ : ℝ, ∀ φ ∈ Ioo 0 π, Real.sin (θ + φ - ω) ≠ 0 → Real.sin (θ + φ - β) ≠ 0 →
        c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2) = 0 →
        φ = φ₁ ∨ φ = φ₂) ∧
      ({φ ∈ Ioo 0 π | Real.sin (θ + φ - ω) ≠ 0 ∧ Real.sin (θ + φ - β) ≠ 0 ∧
        c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2) = 0}.Finite ∧
      {φ ∈ Ioo 0 π | Real.sin (θ + φ - ω) ≠ 0 ∧ Real.sin (θ + φ - β) ≠ 0 ∧
        c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) -
          c₂ / (2 * Real.sin (θ + φ - β) ^ 2) = 0}.ncard ≤ 2) := by
  let S : Set ℝ := {φ ∈ Ioo 0 π | Real.sin (θ + φ - ω) ≠ 0 ∧ Real.sin (θ + φ - β) ≠ 0 ∧
    c₁ / (2 * Real.sin (θ + φ - ω) ^ 2) - c₂ / (2 * Real.sin (θ + φ - β) ^ 2) = 0}
  let P : Set ℝ := {phiRoot₁ c₁ c₂ ω β θ, phiRoot₂ c₁ c₂ ω β θ}
  have hsub : S ⊆ P := fun _ ⟨hφ, hω, hβ, hz⟩ ↦
    eq_phiRoot₁_or_phiRoot₂_of_deriv_eq_zero hc₁ hc₂ hβ_lo hβω hω_hi hφ hω hβ hz
  have hPfin : P.Finite := (Set.finite_singleton _).insert _
  exact ⟨⟨phiRoot₁ c₁ c₂ ω β θ, phiRoot₂ c₁ c₂ ω β θ, fun _ hφ hω hβ hz ↦
      eq_phiRoot₁_or_phiRoot₂_of_deriv_eq_zero hc₁ hc₂ hβ_lo hβω hω_hi hφ hω hβ hz⟩,
    hPfin.subset hsub, (Set.ncard_le_ncard hsub hPfin).trans
      ((Set.ncard_insert_le _ _).trans (by simp))⟩

/-- Local-extremum formulation of `lemma:Der_Phi_Roots`: `twoSectorAreaFormula c₁ c₂ ω β θ` has
at most two local extreme points in `(0, π)` away from denominator singularities. -/
theorem isLocalExtr_twoSectorAreaFormula_phi_ncard_le_two {c₁ c₂ ω β θ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ_lo : -(π / 2) < β) (hβω : β < ω) (hω_hi : ω < π / 2)
    (hω₀ : Real.sin (θ - ω) ≠ 0) (hβ₀ : Real.sin (θ - β) ≠ 0) :
    let E : Set ℝ := {φ ∈ Ioo 0 π | Real.sin (θ + φ - ω) ≠ 0 ∧ Real.sin (θ + φ - β) ≠ 0 ∧
      IsLocalExtr (fun φ' ↦ twoSectorAreaFormula c₁ c₂ ω β θ φ') φ}
    E.Finite ∧ E.ncard ≤ 2 := by
  intro E
  let P : Set ℝ := {phiRoot₁ c₁ c₂ ω β θ, phiRoot₂ c₁ c₂ ω β θ}
  have hsub : E ⊆ P := fun _ ⟨hφ, hω, hβ, hextr⟩ ↦
    eq_phiRoot₁_or_phiRoot₂_of_deriv_eq_zero hc₁ hc₂ hβ_lo hβω hω_hi hφ hω hβ
      (hextr.hasDerivAt_eq_zero (hasDerivAt_twoSectorAreaFormula c₁ c₂ ω β θ _ hω₀ hβ₀ hω hβ))
  have hPfin : P.Finite := (Set.finite_singleton _).insert _
  exact ⟨hPfin.subset hsub, (Set.ncard_le_ncard hsub hPfin).trans
    ((Set.ncard_insert_le _ _).trans (by simp))⟩

end DerivativePhiRoots

/-! ### Section 2: Sector-Rotation Decomposition (`eq:A_L_N_A_R`, `lemma:A_decomp_AL_AR`) -/

section AreaDecompositionAndRefutation

private lemma sin_mul_unitDir_add_eq {α₁ α₂ : ℝ} (θ₀ : ℝ) :
    Real.sin α₂ • unitDir θ₀ + Real.sin α₁ • unitDir (θ₀ + (α₁ + α₂)) =
      Real.sin (α₁ + α₂) • unitDir (θ₀ + α₁) := by
  have hsq := Real.sin_sq_add_cos_sq α₁
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add]
  · linear_combination -Real.sin α₂ * Real.cos θ₀ * hsq
  · linear_combination -Real.sin α₂ * Real.sin θ₀ * hsq

private lemma areaForm_unitDir_decomp_left {θ₀ θ φ : ℝ} (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (θ₀ + φ - θ) * stdPlaneOrientation.areaForm (unitDir θ₀) v =
      Real.sin φ * stdPlaneOrientation.areaForm (unitDir θ) v +
        Real.sin (θ - θ₀) * stdPlaneOrientation.areaForm v (unitDir (θ₀ + φ)) := by
  have hvec := sin_mul_unitDir_add_eq (α₁ := θ - θ₀) (α₂ := θ₀ + φ - θ) θ₀
  rw [show θ - θ₀ + (θ₀ + φ - θ) = φ by ring, show θ₀ + (θ - θ₀) = θ by ring] at hvec
  have h := congrArg (fun u ↦ stdPlaneOrientation.areaForm u v) hvec
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_swap (unitDir (θ₀ + φ)) v] at h
  linarith

private lemma areaForm_unitDir_decomp_right {θ₀ θ φ : ℝ} (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (θ₀ + φ - θ) * stdPlaneOrientation.areaForm v (unitDir (θ + φ)) =
      Real.sin (θ - θ₀) * stdPlaneOrientation.areaForm (unitDir θ) v +
        Real.sin φ * stdPlaneOrientation.areaForm v (unitDir (θ₀ + φ)) := by
  have hvec := sin_mul_unitDir_add_eq (α₁ := θ₀ + φ - θ) (α₂ := θ - θ₀) θ
  rw [show θ₀ + φ - θ + (θ - θ₀) = φ by ring,
    show θ + (θ₀ + φ - θ) = θ₀ + φ by ring] at hvec
  have h := congrArg (fun u ↦ stdPlaneOrientation.areaForm v u) hvec
  simp only [map_add, map_smul, smul_eq_mul,
    stdPlaneOrientation.areaForm_swap v (unitDir θ)] at h
  linarith

private lemma areaForm_unitDir_mid_from_rot {θ₀ θ φ : ℝ} (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (θ - θ₀) * stdPlaneOrientation.areaForm (unitDir θ) v =
      Real.sin φ * stdPlaneOrientation.areaForm (unitDir (θ₀ + φ)) v +
        Real.sin (θ₀ + φ - θ) * stdPlaneOrientation.areaForm v (unitDir (θ + φ)) := by
  have h := areaForm_unitDir_decomp_right (θ₀ := θ₀) (θ := θ) (φ := φ) v
  rw [stdPlaneOrientation.areaForm_swap v (unitDir (θ₀ + φ))] at h
  linarith

/-- For `θ ∈ (θ₀, θ₀ + φ]` with `0 < φ < π`, `openSector C θ₀ (θ - θ₀) ⊆ openSector C θ₀ φ`. -/
theorem openSector_sub_subset_openSector (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ}
    (_hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Ioc θ₀ (θ₀ + φ)) :
    openSector C θ₀ (θ - θ₀) ⊆ openSector C θ₀ φ :=
  openSector_mono_angle C (sub_pos.mpr hθ.1) (sub_le_iff_le_add'.mpr hθ.2) hφπ

/-- For all `θ ∈ [θ₀, θ₀ + φ]` with `0 < φ < π`, `openSector C θ₀ (θ - θ₀) \ openSector C θ₀ φ`
has Lebesgue measure zero. -/
theorem volume_openSector_sub_sdiff_eq_zero (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Icc θ₀ (θ₀ + φ)) :
    volume (openSector C θ₀ (θ - θ₀) \ openSector C θ₀ φ) = 0 := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt
  · rw [sub_self, openSector_zero]
    exact measure_mono_null sdiff_subset (volume_openRay_eq_zero C θ₀)
  · rw [sdiff_eq_empty.mpr (openSector_sub_subset_openSector C hφ0 hφπ ⟨hlt, hθ.2⟩),
      measure_empty]

/-- For `0 < φ < π` and `θ ∈ [θ₀, θ₀ + φ]`, `openSector C θ₀ φ` and
`openSector C (θ₀ + φ) (θ - θ₀)` are disjoint. -/
theorem disjoint_openSector_left_rot (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Icc θ₀ (θ₀ + φ)) :
    Disjoint (openSector C θ₀ φ) (openSector C (θ₀ + φ) (θ - θ₀)) := by
  rw [disjoint_left]
  intro x hx0 hxL
  have hx0' := (mem_openSector_iff_areaForm hφ0 hφπ).mp hx0
  rcases eq_or_lt_of_le hθ.1 with rfl | hlt
  · rw [sub_self, openSector_zero, mem_openRay_iff] at hxL
    rcases hxL with ⟨t, _, hxt⟩
    have hzero : stdPlaneOrientation.areaForm (x - C) (unitDir (θ₀ + φ)) = 0 := by
      rw [show x - C = t • unitDir (θ₀ + φ) by rw [hxt, add_sub_cancel_left], map_smul,
        LinearMap.smul_apply, stdPlaneOrientation.areaForm_apply_self, smul_zero]
    exact hx0'.2.ne' hzero
  · have hxL' := (mem_openSector_iff_areaForm (sub_pos.mpr hlt) (by linarith [hθ.2])).mp hxL
    rw [stdPlaneOrientation.areaForm_swap (unitDir (θ₀ + φ)) (x - C)] at hxL'
    linarith [hx0'.2, hxL'.1]

private lemma volume_affineLine_zero' (C u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (x - C) u = 0} = 0 := by
  have heq : {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (x - C) u = 0} =
      {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm u (x - C) = 0} := by
    ext x; rw [mem_ofPred_eq, mem_ofPred_eq, stdPlaneOrientation.areaForm_swap, neg_eq_zero]
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {x | stdPlaneOrientation.areaForm u (x - C) = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change stdPlaneOrientation.areaForm u ((c • (p₁ - p₂) + p₃) - C) = 0
        rw [show (c • (p₁ - p₂) + p₃) - C = c • ((p₁ - C) - (p₂ - C)) + (p₃ - C) by module,
          map_add, map_smul, map_sub, smul_eq_mul]
        rw [mem_ofPred_eq] at hp₁ hp₂ hp₃
        rw [hp₁, hp₂, hp₃, sub_self, mul_zero, add_zero] }
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have hmem : C + planarPoint (-u 1) (u 0) ∈ A := htop.symm ▸ AffineSubspace.mem_top ℝ _ _
    change stdPlaneOrientation.areaForm u ((C + planarPoint (-u 1) (u 0)) - C) = 0 at hmem
    rw [add_sub_cancel_left, stdPlaneOrientation_areaForm_apply] at hmem
    simp only [planarPoint_apply_zero, planarPoint_apply_one] at hmem
    have hsq : u 0 * u 0 + u 1 * u 1 = 0 := by linarith
    have hu0 : u 0 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]
    exact hu (by ext i; fin_cases i <;> simp [hu0, hu1])
  rw [heq]
  exact Measure.addHaar_affineSubspace volume A hA_ne_top

/-- **Set-theoretic identity for `eq:A_L_N_A_R` (`archive.tex:887-891`)**: for `0 < φ < π` and
`θ ∈ [θ₀, θ₀ + φ]`, `openSector C θ φ` equals
`((openSector C θ₀ φ ∪ openSector C (θ₀ + φ) (θ - θ₀)) \ openSector C θ₀ (θ - θ₀))`
up to a set of planar Lebesgue measure zero. -/
theorem volume_symmDiff_openSector_eq_zero (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Icc θ₀ (θ₀ + φ)) :
    volume (symmDiff (openSector C θ φ)
      ((openSector C θ₀ φ ∪ openSector C (θ₀ + φ) (θ - θ₀)) \
        openSector C θ₀ (θ - θ₀))) = 0 := by
  let L₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | stdPlaneOrientation.areaForm (x - C) (unitDir θ) = 0}
  let L₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | stdPlaneOrientation.areaForm (x - C) (unitDir (θ₀ + φ)) = 0}
  have hnull : volume (L₁ ∪ L₂) = 0 := measure_union_null
    (volume_affineLine_zero' C (unitDir θ) (unitDir_ne_zero θ))
    (volume_affineLine_zero' C (unitDir (θ₀ + φ)) (unitDir_ne_zero (θ₀ + φ)))
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · rw [sub_self, openSector_zero, openSector_zero]
    have hsub : symmDiff (openSector C θ₀ φ)
        ((openSector C θ₀ φ ∪ openRay C (θ₀ + φ)) \ openRay C θ₀) ⊆
        openRay C θ₀ ∪ openRay C (θ₀ + φ) := by
      rintro x (⟨hxL, hxR⟩ | ⟨hxR, hxL⟩)
      · by_contra hnot; exact hxR ⟨Or.inl hxL, fun hm ↦ hnot (Or.inl hm)⟩
      · rcases hxR.1 with hx0 | hxray <;> [exact (hxL hx0).elim; exact Or.inr hxray]
    exact measure_mono_null hsub
      (measure_union_null (volume_openRay_eq_zero C θ₀) (volume_openRay_eq_zero C (θ₀ + φ)))
  · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have hdisj : Disjoint (openSector C θ₀ φ) (openSector C (θ₀ + φ) φ) := by
        simpa [add_sub_cancel_left] using disjoint_openSector_left_rot C hφ0 hφπ ⟨hgt.le, le_rfl⟩
      rw [add_sub_cancel_left, union_sdiff_left, hdisj.sdiff_eq_right, symmDiff_self]
      simp
    · have hψ0 : 0 < θ - θ₀ := sub_pos.mpr hgt
      have hψπ : θ - θ₀ < π := by linarith
      have hmid0 : 0 < θ₀ + φ - θ := sub_pos.mpr hlt
      have hmidπ : θ₀ + φ - θ < π := by linarith
      have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
      have hsinψ : 0 < Real.sin (θ - θ₀) := Real.sin_pos_of_pos_of_lt_pi hψ0 hψπ
      have hsinmid : 0 < Real.sin (θ₀ + φ - θ) := Real.sin_pos_of_pos_of_lt_pi hmid0 hmidπ
      have hsub : symmDiff (openSector C θ φ)
          ((openSector C θ₀ φ ∪ openSector C (θ₀ + φ) (θ - θ₀)) \
            openSector C θ₀ (θ - θ₀)) ⊆ L₁ ∪ L₂ := by
        intro x hx; by_contra hnot
        have hx1 : stdPlaneOrientation.areaForm (x - C) (unitDir θ) ≠ 0 := fun h ↦ hnot (Or.inl h)
        have hx2 : stdPlaneOrientation.areaForm (x - C) (unitDir (θ₀ + φ)) ≠ 0 :=
          fun h ↦ hnot (Or.inr h)
        have hθadd : θ₀ + φ + (θ - θ₀) = θ + φ := by ring
        have hθ₀add : θ₀ + (θ - θ₀) = θ := by ring
        rcases hx with ⟨hxS, hxRHS⟩ | ⟨hxRHS, hxS⟩
        · have hxS' := (mem_openSector_iff_areaForm hφ0 hφπ).mp hxS
          apply hxRHS; refine ⟨?_, fun hxR ↦ ?_⟩
          · rcases lt_or_gt_of_ne hx2 with hs | hs
            · right; rw [mem_openSector_iff_areaForm hψ0 hψπ, hθadd,
                stdPlaneOrientation.areaForm_swap (unitDir (θ₀ + φ)) (x - C)]
              exact ⟨neg_pos.mpr hs, hxS'.2⟩
            · left; rw [mem_openSector_iff_areaForm hφ0 hφπ]
              have hdec := areaForm_unitDir_decomp_left (θ₀ := θ₀) (θ := θ) (φ := φ) (x - C)
              have hpos : 0 < Real.sin (θ₀ + φ - θ) *
                  stdPlaneOrientation.areaForm (unitDir θ₀) (x - C) := by
                linarith [mul_pos hsinφ hxS'.1, mul_pos hsinψ hs]
              exact ⟨(mul_pos_iff_of_pos_left hsinmid).mp hpos, hs⟩
          · rw [mem_openSector_iff_areaForm hψ0 hψπ, hθ₀add] at hxR
            rw [stdPlaneOrientation.areaForm_swap (unitDir θ) (x - C)] at hxS'
            linarith [hxS'.1, hxR.2]
        · apply hxS; rw [mem_openSector_iff_areaForm hφ0 hφπ]
          rcases hxRHS.1 with hx0 | hxL
          · have hx0' := (mem_openSector_iff_areaForm hφ0 hφπ).mp hx0
            have hnotR : ¬ (0 < stdPlaneOrientation.areaForm (x - C) (unitDir θ)) := fun hp ↦
              hxRHS.2 ((mem_openSector_iff_areaForm hψ0 hψπ).mpr ⟨hx0'.1, by rwa [hθ₀add]⟩)
            have hneg : 0 < stdPlaneOrientation.areaForm (unitDir θ) (x - C) := by
              rw [stdPlaneOrientation.areaForm_swap]
              exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hnotR) hx1)
            have hdec := areaForm_unitDir_decomp_right (θ₀ := θ₀) (θ := θ) (φ := φ) (x - C)
            have hpos : 0 < Real.sin (θ₀ + φ - θ) *
                stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) := by
              linarith [mul_pos hsinψ hneg, mul_pos hsinφ hx0'.2]
            exact ⟨hneg, (mul_pos_iff_of_pos_left hsinmid).mp hpos⟩
          · rw [mem_openSector_iff_areaForm hψ0 hψπ, hθadd] at hxL
            have hdec := areaForm_unitDir_mid_from_rot (θ₀ := θ₀) (θ := θ) (φ := φ) (x - C)
            have hpos : 0 < Real.sin (θ - θ₀) *
                stdPlaneOrientation.areaForm (unitDir θ) (x - C) := by
              linarith [mul_pos hsinφ hxL.1, mul_pos hsinmid hxL.2]
            exact ⟨(mul_pos_iff_of_pos_left hsinψ).mp hpos, hxL.2⟩
      exact measure_mono_null hsub hnull

/-- **Exact area decomposition (`eq:A_L_N_A_R`, `archive.tex:875-897`)**: for any measurable
set `S'` whose intersections with `openSector C θ₀ φ` and `openSector C (θ₀ + φ) (θ - θ₀)`
have finite Lebesgue measure, `0 < φ < π`, and `θ ∈ [θ₀, θ₀ + φ]`, `interArea S' C θ φ` equals
`interArea S' C θ₀ φ + interArea S' C (θ₀ + φ) (θ - θ₀) - interArea S' C θ₀ (θ - θ₀)`. -/
theorem interArea_decomp_AL_AR {S' : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S')
    (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hθ : θ ∈ Icc θ₀ (θ₀ + φ))
    (hfin₀ : volume (S' ∩ openSector C θ₀ φ) ≠ ⊤)
    (hfinL : volume (S' ∩ openSector C (θ₀ + φ) (θ - θ₀)) ≠ ⊤) :
    interArea S' C θ φ =
      interArea S' C θ₀ φ + interArea S' C (θ₀ + φ) (θ - θ₀) -
        interArea S' C θ₀ (θ - θ₀) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · have hL0 : interArea S' C (θ₀ + φ) (θ₀ - θ₀) = 0 := by
      rw [sub_self, interArea_def, openSector_zero, measureReal_def,
        measure_mono_null inter_subset_right (volume_openRay_eq_zero C _)]
      simp
    have hR0 : interArea S' C θ₀ (θ₀ - θ₀) = 0 := by
      rw [sub_self, interArea_def, openSector_zero, measureReal_def,
        measure_mono_null inter_subset_right (volume_openRay_eq_zero C _)]
      simp
    rw [hL0, hR0, add_zero, sub_zero]
  · have hψ0 : 0 < θ - θ₀ := sub_pos.mpr hgt
    have hψπ : θ - θ₀ < π := by linarith [hθ.2]
    let A₀ : Set (EuclideanSpace ℝ (Fin 2)) := S' ∩ openSector C θ₀ φ
    let A_L : Set (EuclideanSpace ℝ (Fin 2)) := S' ∩ openSector C (θ₀ + φ) (θ - θ₀)
    let A_R : Set (EuclideanSpace ℝ (Fin 2)) := S' ∩ openSector C θ₀ (θ - θ₀)
    have hmL : MeasurableSet A_L := hS.inter (measurableSet_openSector C hψ0 hψπ)
    have hmR : MeasurableSet A_R := hS.inter (measurableSet_openSector C hψ0 hψπ)
    have hsubR : A_R ⊆ A₀ :=
      inter_subset_inter_right S' (openSector_sub_subset_openSector C hφ0 hφπ ⟨hgt, hθ.2⟩)
    have hdisj : Disjoint A₀ A_L :=
      (disjoint_openSector_left_rot C hφ0 hφπ hθ).mono inter_subset_right inter_subset_right
    have hsymm : volume (symmDiff (S' ∩ openSector C θ φ) ((A₀ ∪ A_L) \ A_R)) = 0 := by
      have hset : symmDiff (S' ∩ openSector C θ φ) ((A₀ ∪ A_L) \ A_R) ⊆
          symmDiff (openSector C θ φ)
            ((openSector C θ₀ φ ∪ openSector C (θ₀ + φ) (θ - θ₀)) \
              openSector C θ₀ (θ - θ₀)) := by
        rintro x (⟨⟨hxS, hxO⟩, hxnot⟩ | ⟨⟨hxU, hxnotR⟩, hxnot⟩)
        · left; refine ⟨hxO, fun hxRHS ↦ hxnot ⟨?_, fun h ↦ hxRHS.2 h.2⟩⟩
          rcases hxRHS.1 with h | h <;> [exact Or.inl ⟨hxS, h⟩; exact Or.inr ⟨hxS, h⟩]
        · right; refine ⟨⟨?_, fun h ↦ hxnotR ⟨?_, h⟩⟩, fun h ↦ hxnot ⟨?_, h⟩⟩
          · rcases hxU with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
          · rcases hxU with ⟨hxS, _⟩ | ⟨hxS, _⟩ <;> exact hxS
          · rcases hxU with ⟨hxS, _⟩ | ⟨hxS, _⟩ <;> exact hxS
      exact measure_mono_null hset (volume_symmDiff_openSector_eq_zero C hφ0 hφπ hθ)
    have hvol_eq : volume (S' ∩ openSector C θ φ) = volume ((A₀ ∪ A_L) \ A_R) :=
      measure_congr (ae_eq_set.mpr ⟨measure_mono_null (fun _ h ↦ Or.inl h) hsymm,
        measure_mono_null (fun _ h ↦ Or.inr h) hsymm⟩)
    have hdecomp_set : (A₀ ∪ A_L) \ A_R = (A₀ \ A_R) ∪ A_L := by
      ext x; constructor
      · rintro ⟨hx0 | hxL, hxR⟩ <;> [exact Or.inl ⟨hx0, hxR⟩; exact Or.inr hxL]
      · rintro (⟨hx0, hxR⟩ | hxL)
        · exact ⟨Or.inl hx0, hxR⟩
        · exact ⟨Or.inr hxL, fun hxR ↦ hdisj.notMem_of_mem_right hxL (hsubR hxR)⟩
    have hdisj' : Disjoint (A₀ \ A_R) A_L := hdisj.mono_left sdiff_subset
    have hfin_diff : volume (A₀ \ A_R) ≠ ⊤ := ne_top_of_le_ne_top hfin₀ (measure_mono sdiff_subset)
    rw [interArea_def, interArea_def, interArea_def, interArea_def,
      measureReal_def, hvol_eq, hdecomp_set, ← measureReal_def,
      measureReal_union hdisj' hmL hfin_diff hfinL,
      measureReal_sdiff hsubR hmR hfin₀]
    ring

/-- Finite-volume version of `interArea_decomp_AL_AR` (covers polygon hulls `poly.hull ℝ` and
all bounded measurable regions). -/
theorem interArea_decomp_AL_AR_of_finite {S' : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S') (hfin : volume S' ≠ ⊤) (C : EuclideanSpace ℝ (Fin 2))
    {θ₀ θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Icc θ₀ (θ₀ + φ)) :
    interArea S' C θ φ =
      interArea S' C θ₀ φ + interArea S' C (θ₀ + φ) (θ - θ₀) -
        interArea S' C θ₀ (θ - θ₀) :=
  interArea_decomp_AL_AR hS C hφ0 hφπ hθ
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))

/-- Endpoint-finiteness version of `interArea_decomp_AL_AR` (covers unbounded sectors `S'` whose
intersections at `θ₀` and `θ₀ + φ` have finite Lebesgue measure). -/
theorem interArea_decomp_AL_AR_of_endpoint_finite {S' : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S') (C : EuclideanSpace ℝ (Fin 2)) {θ₀ θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hθ : θ ∈ Icc θ₀ (θ₀ + φ))
    (hfin₀ : volume (S' ∩ openSector C θ₀ φ) ≠ ⊤)
    (hfin₁ : volume (S' ∩ openSector C (θ₀ + φ) φ) ≠ ⊤) :
    interArea S' C θ φ =
      interArea S' C θ₀ φ + interArea S' C (θ₀ + φ) (θ - θ₀) -
        interArea S' C θ₀ (θ - θ₀) := by
  refine interArea_decomp_AL_AR hS C hφ0 hφπ hθ hfin₀ ?_
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · rw [sub_self, openSector_zero]
    exact (lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [volume_openRay_eq_zero]; exact ENNReal.zero_lt_top)).ne_top
  · exact ne_top_of_le_ne_top hfin₁ (measure_mono (inter_subset_inter_right S'
      (openSector_mono_angle C (sub_pos.mpr hgt) (sub_le_iff_le_add'.mpr hθ.2) hφπ)))

private lemma sin_cos_arctan_div {p q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hpyth : p ^ 2 + q ^ 2 = r ^ 2) :
    Real.sin (Real.arctan (p / q)) = p / r ∧ Real.cos (Real.arctan (p / q)) = q / r := by
  have hrt : Real.sqrt (1 + (p / q) ^ 2) = r / q := by
    rw [show 1 + (p / q) ^ 2 = (r / q) ^ 2 by field_simp [hq.ne']; linarith,
      Real.sqrt_sq (by positivity)]
  have hs := Real.sin_arctan (p / q)
  have hc := Real.cos_arctan (p / q)
  rw [hrt] at hs hc
  exact ⟨by rw [hs]; field_simp [hq.ne', hr.ne'], by rw [hc]; field_simp [hq.ne', hr.ne']⟩

private lemma witness_arctan_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hprod : 1 + a * b ≠ 0) (hc : c = (a - b) / (1 + a * b)) :
    Real.arctan c = Real.arctan a - Real.arctan b := by
  have hmem : Real.arctan a - Real.arctan b ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.arctan_pos.mpr ha, Real.arctan_lt_pi_div_two b],
      by linarith [Real.arctan_pos.mpr hb, Real.arctan_lt_pi_div_two a]⟩
  have htan : Real.tan (Real.arctan a - Real.arctan b) = c := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_arctan, Real.cos_arctan,
      Real.sin_arctan, Real.cos_arctan]
    have ha' : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    have hb' : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    rw [hc]; field_simp [ha', hb', hprod]
  rw [← htan, Real.arctan_tan hmem.1 hmem.2]

private lemma witness_arctan_add_gt_pi_div_two {a b : ℝ} (ha : 0 < a) (hab : 1 < a * b) :
    π / 2 < Real.arctan a + Real.arctan b := by
  have h1 : π / 2 - Real.arctan a = Real.arctan a⁻¹ := (Real.arctan_inv_of_pos ha).symm
  have h2 : Real.arctan a⁻¹ < Real.arctan b :=
    Real.arctan_lt_arctan_iff.mpr (by rw [inv_lt_iff_one_lt_mul₀ ha]; linarith)
  linarith

private lemma witness_arctan_add_bound {a b c : ℝ} (ha : 0 < a)
    (hab : 1 < a * b) (hlt : c < (a + b) / (a * b - 1)) :
    Real.arctan c + Real.arctan a + Real.arctan b < π := by
  have hsum_gt : π / 2 < Real.arctan a + Real.arctan b := witness_arctan_add_gt_pi_div_two ha hab
  have hrem : π - (Real.arctan a + Real.arctan b) ∈ Ioo 0 (π / 2) :=
    ⟨by linarith [Real.arctan_lt_pi_div_two a, Real.arctan_lt_pi_div_two b], by linarith⟩
  have htan : Real.tan (π - (Real.arctan a + Real.arctan b)) = (a + b) / (a * b - 1) := by
    rw [Real.tan_pi_sub, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_arctan,
      Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
    have ha' : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    have hb' : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    have hne : 1 - a * b ≠ 0 := by linarith
    field_simp [ha', hb', hne]; ring
  have hc_lt : Real.arctan c < π - (Real.arctan a + Real.arctan b) := by
    rw [← Real.arctan_tan (by linarith [hrem.1]) hrem.2, htan]
    exact Real.arctan_lt_arctan_iff.mpr hlt
  linarith

private lemma witness_sin_cos_beta :
    Real.sin (Real.arctan (2 / 11)) = 2 / (5 * Real.sqrt 5) ∧
      Real.cos (Real.arctan (2 / 11)) = 11 / (5 * Real.sqrt 5) :=
  sin_cos_arctan_div (p := 2) (q := 11) (r := 5 * Real.sqrt 5) (by norm_num) (by positivity)
    (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)

private lemma witness_sin_cos_omega :
    Real.sin (Real.arctan (1 / 2)) = 1 / Real.sqrt 5 ∧
      Real.cos (Real.arctan (1 / 2)) = 2 / Real.sqrt 5 :=
  sin_cos_arctan_div (p := 1) (q := 2) (r := Real.sqrt 5) (by norm_num) (by positivity)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

private lemma witness_area_eq {θ' φ' : ℝ} (hθ' : π / 2 < θ') (hφ' : 0 < φ')
    (hsum' : θ' + φ' < π) :
    interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0] θ' φ' =
      twoSectorAreaFormula 16 (64 / 25) (Real.arctan (1 / 2)) (Real.arctan (2 / 11)) θ' φ' := by
  let K : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let C : EuclideanSpace ℝ (Fin 2) := !₂[4 * Real.sqrt 5, 0]
  let β : ℝ := Real.arctan (2 / 11)
  let ω : ℝ := Real.arctan (1 / 2)
  have hβ0 : 0 < β := Real.arctan_pos.mpr (by norm_num)
  have hβω : β < ω := Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hβ_lo : -(π / 2) < β := by linarith [Real.pi_pos]
  have hω_hi : ω < π / 2 := Real.arctan_lt_pi_div_two _
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hΔ₂ : verticalOffset C K β = 8 * Real.sqrt 5 / 11 := by
    rw [verticalOffset_def, show β = Real.arctan (2 / 11) by rfl, Real.tan_arctan]
    simp [C, K]; ring
  have hΔ₁ : verticalOffset C K ω = 2 * Real.sqrt 5 := by
    rw [verticalOffset_def, show ω = Real.arctan (1 / 2) by rfl, Real.tan_arctan]
    simp [C, K]; ring
  obtain ⟨hsinβ, hcosβ⟩ := witness_sin_cos_beta
  obtain ⟨hsinω, hcosω⟩ := witness_sin_cos_omega
  have hray : ∀ γ : ℝ, π / 2 < γ → γ < π →
      0 < raySlopeLineParam C K β γ ∧ raySlopeLineParam C K β γ < raySlopeLineParam C K ω γ := by
    intro γ hγ1 hγ2
    have hsinγβ : 0 < Real.sin (γ - β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsinγω : 0 < Real.sin (γ - ω) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hγ2
    have hpβ : raySlopeLineParam C K β γ = (8 / 5) / Real.sin (γ - β) := by
      rw [raySlopeLineParam_def, hΔ₂, hcosβ]; field_simp [hsqrt_pos.ne']
    have hpω : raySlopeLineParam C K ω γ = 4 / Real.sin (γ - ω) := by
      rw [raySlopeLineParam_def, hΔ₁, hcosω]; field_simp [hsqrt_pos.ne']; ring
    have hdiff : 5 * Real.sin (γ - β) - 2 * Real.sin (γ - ω) =
        (7 / Real.sqrt 5) * Real.sin γ := by
      rw [Real.sin_sub, Real.sin_sub, hsinβ, hcosβ, hsinω, hcosω]; field_simp [hsqrt_pos.ne']; ring
    have hlt_sin : 2 * Real.sin (γ - ω) < 5 * Real.sin (γ - β) := by
      have : 0 < (7 / Real.sqrt 5) * Real.sin γ := by positivity
      linarith
    exact ⟨by rw [hpβ]; positivity, by rw [hpβ, hpω, div_lt_div_iff₀ hsinγβ hsinγω]; linarith⟩
  obtain ⟨hs₂_pos, hs_lt⟩ := hray θ' hθ' (by linarith)
  obtain ⟨hs₂'_pos, hs_lt'⟩ := hray (θ' + φ') (by linarith) hsum'
  have harea := repaired_quad_interArea_below_of_offsets_eq_twoSectorAreaFormula K C
    hβ_lo hβω hω_hi hφ' (by linarith [Real.pi_pos]) (by rw [hΔ₂]; positivity)
    (by rw [hΔ₁]; positivity) hs₂_pos hs_lt hs₂'_pos hs_lt'
  have hc₁ : verticalOffset C K ω ^ 2 * Real.cos ω ^ 2 = 16 := by
    rw [hΔ₁, hcosω]; field_simp [hsqrt_pos.ne']; norm_num
  have hc₂ : verticalOffset C K β ^ 2 * Real.cos β ^ 2 = 64 / 25 := by
    rw [hΔ₂, hcosβ]; field_simp [hsqrt_pos.ne']; norm_num
  rwa [hc₁, hc₂] at harea

private lemma witness_hasDerivAt_theta {θ' φ' : ℝ} (hθ' : π / 2 < θ') (hφ' : 0 < φ')
    (hsum' : θ' + φ' < π) :
    HasDerivAt (fun t ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0] t φ')
      ((16 / (2 * Real.sin (θ' + φ' - Real.arctan (1 / 2)) ^ 2) -
          (64 / 25) / (2 * Real.sin (θ' + φ' - Real.arctan (2 / 11)) ^ 2)) -
        (16 / (2 * Real.sin (θ' - Real.arctan (1 / 2)) ^ 2) -
          (64 / 25) / (2 * Real.sin (θ' - Real.arctan (2 / 11)) ^ 2))) θ' := by
  have hβω : Real.arctan (2 / 11) < Real.arctan (1 / 2) :=
    Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
  have hβ_pos : 0 < Real.arctan (2 / 11) := Real.arctan_pos.mpr (by norm_num)
  have hd := hasDerivAt_twoSectorAreaFormula_theta 16 (64 / 25)
    (Real.arctan (1 / 2)) (Real.arctan (2 / 11)) θ' φ'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo (a := π / 2) (b := π - φ')).mem_nhds ⟨hθ', by linarith⟩] with t ht
  exact witness_area_eq (mem_Ioo.mp ht).1 hφ' (by linarith [(mem_Ioo.mp ht).2])

private lemma witness_hasDerivWithinAt_phi {θ' ψ : ℝ} (hθ' : π / 2 < θ') (hψ0 : 0 ≤ ψ)
    (hsum' : θ' + ψ < π) :
    HasDerivWithinAt (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0] θ' ψ')
      (16 / (2 * Real.sin (θ' + ψ - Real.arctan (1 / 2)) ^ 2) -
        (64 / 25) / (2 * Real.sin (θ' + ψ - Real.arctan (2 / 11)) ^ 2)) (Ici 0) ψ := by
  have hβω : Real.arctan (2 / 11) < Real.arctan (1 / 2) :=
    Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
  have hβ_pos : 0 < Real.arctan (2 / 11) := Real.arctan_pos.mpr (by norm_num)
  have hd := (hasDerivAt_twoSectorAreaFormula 16 (64 / 25)
    (Real.arctan (1 / 2)) (Real.arctan (2 / 11)) θ' ψ
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne').hasDerivWithinAt (s := Ici 0)
  refine hd.congr_of_eventuallyEq_of_mem ?_ hψ0
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : ψ < π - θ'))] with t ht0 ht_hi
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [twoSectorAreaFormula_zero, interArea_def, openSector_zero, measureReal_def,
      measure_mono_null inter_subset_right (volume_openRay_eq_zero !₂[4 * Real.sqrt 5, 0] θ')]
    simp
  · exact witness_area_eq hθ' ht_pos (by linarith [mem_Iio.mp ht_hi])

private lemma witness_hasDerivAt_phi {θ' ψ : ℝ} (hθ' : π / 2 < θ') (hψ0 : 0 < ψ)
    (hsum' : θ' + ψ < π) :
    HasDerivAt (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0] θ' ψ')
      (16 / (2 * Real.sin (θ' + ψ - Real.arctan (1 / 2)) ^ 2) -
        (64 / 25) / (2 * Real.sin (θ' + ψ - Real.arctan (2 / 11)) ^ 2)) ψ := by
  have hβω : Real.arctan (2 / 11) < Real.arctan (1 / 2) :=
    Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
  have hβ_pos : 0 < Real.arctan (2 / 11) := Real.arctan_pos.mpr (by norm_num)
  have hd := hasDerivAt_twoSectorAreaFormula 16 (64 / 25)
    (Real.arctan (1 / 2)) (Real.arctan (2 / 11)) θ' ψ
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioo (a := 0) (b := π - θ')).mem_nhds ⟨hψ0, by linarith⟩] with t ht
  exact witness_area_eq hθ' (mem_Ioo.mp ht).1 (by linarith [(mem_Ioo.mp ht).2])

private lemma witness_deriv_pos_on_Ioo_pi {γ : ℝ} (hγ1 : π / 2 < γ) (hγ2 : γ < π) :
    0 < 16 / (2 * Real.sin (γ - Real.arctan (1 / 2)) ^ 2) -
      (64 / 25) / (2 * Real.sin (γ - Real.arctan (2 / 11)) ^ 2) := by
  have hβω : Real.arctan (2 / 11) < Real.arctan (1 / 2) :=
    Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
  have hβ_pos : 0 < Real.arctan (2 / 11) := Real.arctan_pos.mpr (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hsinβ, hcosβ⟩ := witness_sin_cos_beta
  obtain ⟨hsinω, hcosω⟩ := witness_sin_cos_omega
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hγ2
  have hdiff : 5 * Real.sin (γ - Real.arctan (2 / 11)) - 2 * Real.sin (γ - Real.arctan (1 / 2)) =
      (7 / Real.sqrt 5) * Real.sin γ := by
    rw [Real.sin_sub, Real.sin_sub, hsinβ, hcosβ, hsinω, hcosω]; field_simp [hsqrt_pos.ne']; ring
  have hsinγβ : 0 < Real.sin (γ - Real.arctan (2 / 11)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsinγω : 0 < Real.sin (γ - Real.arctan (1 / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt_sin : 2 * Real.sin (γ - Real.arctan (1 / 2)) <
      5 * Real.sin (γ - Real.arctan (2 / 11)) := by
    have : 0 < (7 / Real.sqrt 5) * Real.sin γ := by positivity
    linarith
  have hsq : 4 * Real.sin (γ - Real.arctan (1 / 2)) ^ 2 <
      25 * Real.sin (γ - Real.arctan (2 / 11)) ^ 2 := by nlinarith
  have h2ω : 0 < 2 * Real.sin (γ - Real.arctan (1 / 2)) ^ 2 := by positivity
  have h2β : 0 < 2 * Real.sin (γ - Real.arctan (2 / 11)) ^ 2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ h2β h2ω]; linarith

private lemma witness_deriv_theta_eval {p q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hpyth : p ^ 2 + q ^ 2 = r ^ 2)
    (hlo : π / 2 < Real.arctan 2 + Real.arctan (p / q))
    (hhi : (Real.arctan 2 + Real.arctan (p / q)) + Real.arctan (4 / 3) < π) :
    let s : ℝ := p / r
    let c : ℝ := q / r
    deriv (fun θ ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
        θ (Real.arctan (4 / 3))) (Real.arctan 2 + Real.arctan (p / q)) =
      (16 / (2 * c ^ 2) - (64 / 25) / (2 * ((24 * c - 7 * s) / 25) ^ 2)) -
        (16 / (2 * ((4 * s + 3 * c) / 5) ^ 2) -
          (64 / 25) / (2 * ((3 * s + 4 * c) / 5) ^ 2)) := by
  have hd := witness_hasDerivAt_theta hlo (Real.arctan_pos.mpr (by norm_num)) hhi
  rw [hd.deriv]
  have hβ_rot : Real.arctan (2 / 11) = Real.arctan 2 - Real.arctan (4 / 3) :=
    witness_arctan_sub (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hω_rot : Real.arctan (1 / 2) = Real.arctan 2 - Real.arctan (3 / 4) :=
    witness_arctan_sub (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hsα, hcα⟩ := sin_cos_arctan_div hq hr hpyth
  obtain ⟨hs34, hc34⟩ := sin_cos_arctan_div (p := 3) (q := 4) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs43, hc43⟩ := sin_cos_arctan_div (p := 4) (q := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : Real.sin ((Real.arctan 2 + Real.arctan (p / q)) + Real.arctan (4 / 3) -
      Real.arctan (1 / 2)) = q / r := by
    rw [show (Real.arctan 2 + Real.arctan (p / q)) + Real.arctan (4 / 3) - Real.arctan (1 / 2) =
      (Real.arctan (p / q) + Real.arctan (4 / 3)) + Real.arctan (3 / 4) by rw [hω_rot]; ring]
    simp only [Real.sin_add, Real.cos_add, hsα, hcα, hs43, hc43, hs34, hc34]; ring
  have h2 : Real.sin ((Real.arctan 2 + Real.arctan (p / q)) + Real.arctan (4 / 3) -
      Real.arctan (2 / 11)) = (24 * (q / r) - 7 * (p / r)) / 25 := by
    rw [show (Real.arctan 2 + Real.arctan (p / q)) + Real.arctan (4 / 3) - Real.arctan (2 / 11) =
      (Real.arctan (p / q) + Real.arctan (4 / 3)) + Real.arctan (4 / 3) by rw [hβ_rot]; ring]
    simp only [Real.sin_add, Real.cos_add, hsα, hcα, hs43, hc43]; ring
  have h3 : Real.sin (Real.arctan 2 + Real.arctan (p / q) - Real.arctan (1 / 2)) =
      (4 * (p / r) + 3 * (q / r)) / 5 := by
    rw [show Real.arctan 2 + Real.arctan (p / q) - Real.arctan (1 / 2) =
      Real.arctan (p / q) + Real.arctan (3 / 4) by rw [hω_rot]; ring]
    simp only [Real.sin_add, hsα, hcα, hs34, hc34]; ring
  have h4 : Real.sin (Real.arctan 2 + Real.arctan (p / q) - Real.arctan (2 / 11)) =
      (3 * (p / r) + 4 * (q / r)) / 5 := by
    rw [show Real.arctan 2 + Real.arctan (p / q) - Real.arctan (2 / 11) =
      Real.arctan (p / q) + Real.arctan (4 / 3) by rw [hβ_rot]; ring]
    simp only [Real.sin_add, hsα, hcα, hs43, hc43]; ring
  rw [h1, h2, h3, h4]

private lemma exists_lt_in_Ioo_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d a) (hd : d < 0) : ∃ x ∈ Ioo a b, f x < f a := by
  have hev1 : ∀ᶠ t in 𝓝[>] 0, t⁻¹ * (f (a + t) - f a) < 0 :=
    (hf.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd)).mono fun t ht ↦ by simpa using ht
  obtain ⟨t, ht_neg, ht_mem⟩ := (hev1.and (Ioo_mem_nhdsGT (sub_pos.mpr hab))).exists
  have hf_lt : f (a + t) - f a < 0 := by nlinarith [inv_pos.mpr ht_mem.1]
  exact ⟨a + t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, by linarith⟩

private lemma exists_lt_in_Ioo_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d b) (hd : 0 < d) : ∃ x ∈ Ioo a b, f x < f b := by
  have hev1 : ∀ᶠ t in 𝓝[<] 0, 0 < t⁻¹ * (f (b + t) - f b) :=
    (hf.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hd)).mono fun t ht ↦ by simpa using ht
  obtain ⟨t, ht_pos, ht_mem⟩ := (hev1.and (Ioo_mem_nhdsLT (sub_neg.mpr hab))).exists
  have hinv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_mem.2
  have hf_lt : f (b + t) - f b < 0 := by nlinarith
  exact ⟨b + t, ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩, by linarith⟩

private lemma exists_gt_in_Ioo_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d a) (hd : 0 < d) : ∃ x ∈ Ioo a b, f a < f x := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_in_Ioo_right hab hf.neg (neg_lt_zero.mpr hd)
  change -f x < -f a at hlt
  exact ⟨x, hx, by linarith⟩

private lemma exists_gt_in_Ioo_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hf : HasDerivAt f d b) (hd : d < 0) : ∃ x ∈ Ioo a b, f b < f x := by
  obtain ⟨x, hx, hlt⟩ := exists_lt_in_Ioo_left hab hf.neg (neg_pos.mpr hd)
  change -f x < -f b at hlt
  exact ⟨x, hx, by linarith⟩

/-- **Concrete refutation of critical-point isolation in `lemma:A_decomp_AL_AR`
(`archive.tex:880, 919-932`)**: for the non-degenerate two-sector configuration rotated by
`δ = arctan 2` (`0 < β < ω < π/2`, `0 < φ < π`, `C ∉ S_K`), on `[θ₀, θ₁] ⊆ [θ₀, θ₀ + φ]`
both `f_L = ∂A_{θ₀ + φ}/∂ψ` and `f_R = ∂A_{θ₀}/∂ψ` are strictly positive everywhere on
`[0, θ₁ - θ₀]` (so `0 < f_L * f_R` everywhere, with `0` roots and `0` subintervals where
`f_L * f_R < 0`), yet `dA_φ/dθ` changes sign twice (`-`, `+`, `-`) at `θ₀ < θ_mid < θ₁` and
`A_φ` has at least two distinct interior critical points `r₁ ∈ (θ₀, θ_mid)` (local minimum) and
`r₂ ∈ (θ_mid, θ₁)` (local maximum) inside the unsplit interval `[θ₀, θ₁]`. -/
theorem lemmaA_decomp_AL_AR_refutation :
    let δ : ℝ := Real.arctan 2
    let K : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[4 * Real.sqrt 5, 0]
    let β : ℝ := Real.arctan (2 / 11)
    let ω : ℝ := Real.arctan (1 / 2)
    let φ : ℝ := Real.arctan (4 / 3)
    let θ₀ : ℝ := δ + Real.arctan (8 / 15)
    let θ_mid : ℝ := δ + Real.arctan (4 / 3)
    let θ₁ : ℝ := δ + Real.arctan (15 / 8)
    let S_K : Set (EuclideanSpace ℝ (Fin 2)) := closedSector K β (ω - β)
    let f_L : ℝ → ℝ :=
      fun ψ ↦ derivWithin (fun ψ' ↦ interArea S_K C (θ₀ + φ) ψ') (Ici 0) ψ
    let f_R : ℝ → ℝ :=
      fun ψ ↦ derivWithin (fun ψ' ↦ interArea S_K C θ₀ ψ') (Ici 0) ψ
    0 < β ∧ β < ω ∧ ω < π / 2 ∧ 0 < φ ∧ φ < π ∧
      K 0 < C 0 ∧ C ∉ S_K ∧
      θ₀ < θ_mid ∧ θ_mid < θ₁ ∧ Icc θ₀ θ₁ ⊆ Icc θ₀ (θ₀ + φ) ∧
      (∀ θ ∈ Icc θ₀ θ₁, volume (S_K ∩ openSector C θ φ) ≠ ⊤) ∧
      (∀ ψ ∈ Icc 0 (θ₁ - θ₀), 0 < f_L ψ ∧ 0 < f_R ψ ∧ 0 < f_L ψ * f_R ψ) ∧
      (∀ ψ ∈ Ioc 0 (θ₁ - θ₀),
        f_L ψ = deriv (fun ψ' ↦ interArea S_K C (θ₀ + φ) ψ') ψ ∧
        f_R ψ = deriv (fun ψ' ↦ interArea S_K C θ₀ ψ') ψ) ∧
      deriv (fun θ ↦ interArea S_K C θ φ) θ₀ < 0 ∧
      0 < deriv (fun θ ↦ interArea S_K C θ φ) θ_mid ∧
      deriv (fun θ ↦ interArea S_K C θ φ) θ₁ < 0 ∧
      ∃ r₁ ∈ Ioo θ₀ θ_mid, ∃ r₂ ∈ Ioo θ_mid θ₁, r₁ ≠ r₂ ∧
        IsLocalMin (fun θ ↦ interArea S_K C θ φ) r₁ ∧
        IsLocalMax (fun θ ↦ interArea S_K C θ φ) r₂ ∧
        deriv (fun θ ↦ interArea S_K C θ φ) r₁ = 0 ∧
        deriv (fun θ ↦ interArea S_K C θ φ) r₂ = 0 := by
  dsimp only
  have hβ0 : 0 < Real.arctan (2 / 11) := Real.arctan_pos.mpr (by norm_num)
  have hβω : Real.arctan (2 / 11) < Real.arctan (1 / 2) :=
    Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hω_hi : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
  have hφ0 : 0 < Real.arctan (4 / 3) := Real.arctan_pos.mpr (by norm_num)
  have hφπ : Real.arctan (4 / 3) < π := by
    linarith [Real.arctan_lt_pi_div_two (4 / 3), Real.pi_pos]
  have hKC : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 0 < !₂[4 * Real.sqrt 5, 0] 0 := by
    simp
  have hC_not : (!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      closedSector !₂[0, 0] (Real.arctan (2 / 11))
        (Real.arctan (1 / 2) - Real.arctan (2 / 11)) := by
    intro hmem
    rw [mem_closedSector_iff_areaForm (sub_pos.mpr hβω) (by linarith)] at hmem
    have h1 := hmem.1
    rw [stdPlaneOrientation_areaForm_apply] at h1
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      unitDir_apply_zero, unitDir_apply_one, sub_zero] at h1
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    obtain ⟨hsinβ, _⟩ := witness_sin_cos_beta
    have hpos : 0 < 4 * Real.sqrt 5 * Real.sin (Real.arctan (2 / 11)) := by rw [hsinβ]; positivity
    linarith
  have hθ0_mid : Real.arctan 2 + Real.arctan (8 / 15) < Real.arctan 2 + Real.arctan (4 / 3) := by
    linarith [Real.arctan_lt_arctan_iff.mpr (by norm_num : (8 / 15 : ℝ) < 4 / 3)]
  have hθmid_1 : Real.arctan 2 + Real.arctan (4 / 3) < Real.arctan 2 + Real.arctan (15 / 8) := by
    linarith [Real.arctan_lt_arctan_iff.mpr (by norm_num : (4 / 3 : ℝ) < 15 / 8)]
  have hdiff_lt_φ : (Real.arctan 2 + Real.arctan (15 / 8)) -
      (Real.arctan 2 + Real.arctan (8 / 15)) < Real.arctan (4 / 3) := by
    rw [show (Real.arctan 2 + Real.arctan (15 / 8)) - (Real.arctan 2 + Real.arctan (8 / 15)) =
      Real.arctan (15 / 8) - Real.arctan (8 / 15) by ring,
      ← witness_arctan_sub (by norm_num) (by norm_num) (by norm_num)
        (c := 161 / 240) (by norm_num)]
    exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  have hIcc_sub : Icc (Real.arctan 2 + Real.arctan (8 / 15))
      (Real.arctan 2 + Real.arctan (15 / 8)) ⊆
      Icc (Real.arctan 2 + Real.arctan (8 / 15))
        (Real.arctan 2 + Real.arctan (8 / 15) + Real.arctan (4 / 3)) :=
    fun _ hx ↦ ⟨hx.1, by linarith [hx.2, hdiff_lt_φ]⟩
  have hπ2_θ0 : π / 2 < Real.arctan 2 + Real.arctan (8 / 15) :=
    witness_arctan_add_gt_pi_div_two (by norm_num) (by norm_num)
  have hθ1φ_π : (Real.arctan 2 + Real.arctan (15 / 8)) + Real.arctan (4 / 3) < π := by
    have := witness_arctan_add_bound (a := 15 / 8) (b := 4 / 3) (c := 2)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hvol_fin : ∀ θ ∈ Icc (Real.arctan 2 + Real.arctan (8 / 15))
      (Real.arctan 2 + Real.arctan (15 / 8)),
      volume (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11)) ∩
        openSector !₂[4 * Real.sqrt 5, 0] θ (Real.arctan (4 / 3))) ≠ ⊤ := by
    intro θ hθ
    have hθ_lo : π / 2 < θ := lt_of_lt_of_le hπ2_θ0 hθ.1
    have hθφ_hi : θ + Real.arctan (4 / 3) < π := by linarith [hθ.2, hθ1φ_π]
    have hsin1 : 0 < Real.sin (θ - Real.arctan (1 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin2 : 0 < Real.sin (θ + Real.arctan (4 / 3) - Real.arctan (1 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hCnorm : ‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2))‖ = 4 * Real.sqrt 5 := by
      have hsq : ‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (4 * Real.sqrt 5) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]
        simp; ring
      have hnn : 0 ≤ ‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
      have hnn' : 0 ≤ 4 * Real.sqrt 5 := by positivity
      nlinarith
    let M : ℝ := 4 * Real.sqrt 5 * Real.sin (Real.arctan (1 / 2))
    let R : ℝ := 4 * Real.sqrt 5 + M / Real.sin (θ - Real.arctan (1 / 2)) +
      M / Real.sin (θ + Real.arctan (4 / 3) - Real.arctan (1 / 2)) + 1
    have hsub_ball : closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11)) ∩
        openSector !₂[4 * Real.sqrt 5, 0] θ (Real.arctan (4 / 3)) ⊆ Metric.ball 0 R := by
      rintro x ⟨hxK, hxC⟩
      rw [mem_closedSector_iff_areaForm (sub_pos.mpr hβω) (by linarith), add_sub_cancel] at hxK
      rcases (mem_openSector_iff.mp hxC) with ⟨a, b, ha, hb, hvec⟩
      have hω_pos : 0 ≤ stdPlaneOrientation.areaForm (x - !₂[0, 0])
          (unitDir (Real.arctan (1 / 2))) := hxK.2
      rw [show x - !₂[0, 0] = (!₂[4 * Real.sqrt 5, 0] - !₂[0, 0]) +
          (a • unitDir θ + b • unitDir (θ + Real.arctan (4 / 3))) by rw [← hvec]; module,
        map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        areaForm_unitDir_unitDir, areaForm_unitDir_unitDir] at hω_pos
      have hC_af : stdPlaneOrientation.areaForm
          ((!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0])
          (unitDir (Real.arctan (1 / 2))) = M := by
        rw [stdPlaneOrientation_areaForm_apply]; simp [M]
      rw [hC_af, show Real.sin (Real.arctan (1 / 2) - θ) = -Real.sin (θ - Real.arctan (1 / 2)) by
          rw [← Real.sin_neg, neg_sub],
        show Real.sin (Real.arctan (1 / 2) - (θ + Real.arctan (4 / 3))) =
          -Real.sin (θ + Real.arctan (4 / 3) - Real.arctan (1 / 2)) by
          rw [← Real.sin_neg, neg_sub]] at hω_pos
      have ha_le : a ≤ M / Real.sin (θ - Real.arctan (1 / 2)) := by
        rw [le_div_iff₀ hsin1]; nlinarith [mul_nonneg hb.le hsin2.le]
      have hb_le : b ≤ M / Real.sin (θ + Real.arctan (4 / 3) - Real.arctan (1 / 2)) := by
        rw [le_div_iff₀ hsin2]; nlinarith [mul_nonneg ha.le hsin1.le]
      have hx_eq : x = !₂[4 * Real.sqrt 5, 0] + a • unitDir θ +
          b • unitDir (θ + Real.arctan (4 / 3)) := by
        calc x = !₂[4 * Real.sqrt 5, 0] + (x - !₂[4 * Real.sqrt 5, 0]) := by module
          _ = _ := by rw [hvec]; module
      rw [Metric.mem_ball, dist_zero_right, hx_eq]
      calc ‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2)) + a • unitDir θ +
            b • unitDir (θ + Real.arctan (4 / 3))‖
          ≤ ‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2)) + a • unitDir θ‖ +
              ‖b • unitDir (θ + Real.arctan (4 / 3))‖ := norm_add_le _ _
        _ ≤ (‖(!₂[4 * Real.sqrt 5, 0] : EuclideanSpace ℝ (Fin 2))‖ + ‖a • unitDir θ‖) +
              ‖b • unitDir (θ + Real.arctan (4 / 3))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = 4 * Real.sqrt 5 + a + b := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
              norm_unitDir, norm_unitDir, mul_one, mul_one, hCnorm]
        _ < R := by linarith
    exact (lt_of_le_of_lt (measure_mono hsub_ball) measure_ball_lt_top).ne_top
  have hfLR : ∀ ψ ∈ Icc 0 ((Real.arctan 2 + Real.arctan (15 / 8)) -
      (Real.arctan 2 + Real.arctan (8 / 15))),
      0 < derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          ((Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) ψ') (Ici 0) ψ ∧
      0 < derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          (Real.arctan 2 + Real.arctan (8 / 15)) ψ') (Ici 0) ψ ∧
      0 < derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          ((Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) ψ') (Ici 0) ψ *
        derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          (Real.arctan 2 + Real.arctan (8 / 15)) ψ') (Ici 0) ψ := by
    intro ψ hψ
    have hL_sum : (Real.arctan 2 + Real.arctan (8 / 15) + Real.arctan (4 / 3)) + ψ < π := by
      linarith [hψ.2, hθ1φ_π]
    have hR_sum : (Real.arctan 2 + Real.arctan (8 / 15)) + ψ < π := by
      linarith [hψ.2, hθ1φ_π, hφ0]
    have hdL := witness_hasDerivWithinAt_phi
      (θ' := (Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) (ψ := ψ)
      (by linarith) hψ.1 hL_sum
    have hdR := witness_hasDerivWithinAt_phi
      (θ' := Real.arctan 2 + Real.arctan (8 / 15)) (ψ := ψ) hπ2_θ0 hψ.1 hR_sum
    have huniq := uniqueDiffOn_Ici (0 : ℝ) ψ hψ.1
    rw [hdL.derivWithin huniq, hdR.derivWithin huniq]
    have hposL := witness_deriv_pos_on_Ioo_pi (by linarith [hψ.1]) hL_sum
    have hposR := witness_deriv_pos_on_Ioo_pi (by linarith [hψ.1]) hR_sum
    exact ⟨hposL, hposR, mul_pos hposL hposR⟩
  have hfLR_deriv : ∀ ψ ∈ Ioc 0 ((Real.arctan 2 + Real.arctan (15 / 8)) -
      (Real.arctan 2 + Real.arctan (8 / 15))),
      derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          ((Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) ψ') (Ici 0) ψ =
        deriv (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          ((Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) ψ') ψ ∧
      derivWithin (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          (Real.arctan 2 + Real.arctan (8 / 15)) ψ') (Ici 0) ψ =
        deriv (fun ψ' ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
          (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
          (Real.arctan 2 + Real.arctan (8 / 15)) ψ') ψ := by
    intro ψ hψ
    have hL_sum : (Real.arctan 2 + Real.arctan (8 / 15) + Real.arctan (4 / 3)) + ψ < π := by
      linarith [hψ.2, hθ1φ_π]
    have hR_sum : (Real.arctan 2 + Real.arctan (8 / 15)) + ψ < π := by
      linarith [hψ.2, hθ1φ_π, hφ0]
    have hdL := witness_hasDerivAt_phi
      (θ' := (Real.arctan 2 + Real.arctan (8 / 15)) + Real.arctan (4 / 3)) (ψ := ψ)
      (by linarith) hψ.1 hL_sum
    have hdR := witness_hasDerivAt_phi
      (θ' := Real.arctan 2 + Real.arctan (8 / 15)) (ψ := ψ) hπ2_θ0 hψ.1 hR_sum
    have huniq := uniqueDiffOn_Ici (0 : ℝ) ψ hψ.1.le
    rw [hdL.hasDerivWithinAt.derivWithin huniq, hdL.deriv,
      hdR.hasDerivWithinAt.derivWithin huniq, hdR.deriv]
    exact ⟨rfl, rfl⟩
  have hderiv_θ0 : deriv (fun θ ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
      (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
      θ (Real.arctan (4 / 3))) (Real.arctan 2 + Real.arctan (8 / 15)) < 0 := by
    rw [witness_deriv_theta_eval (p := 8) (q := 15) (r := 17)
      (by norm_num) (by norm_num) (by norm_num) hπ2_θ0 (by linarith)]; norm_num
  have hderiv_θmid : 0 < deriv (fun θ ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
      (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
      θ (Real.arctan (4 / 3))) (Real.arctan 2 + Real.arctan (4 / 3)) := by
    rw [witness_deriv_theta_eval (p := 4) (q := 3) (r := 5)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)]; norm_num
  have hderiv_θ1 : deriv (fun θ ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
      (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0]
      θ (Real.arctan (4 / 3))) (Real.arctan 2 + Real.arctan (15 / 8)) < 0 := by
    rw [witness_deriv_theta_eval (p := 15) (q := 8) (r := 17)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) hθ1φ_π]; norm_num
  let A : ℝ → ℝ := fun θ ↦ interArea (closedSector !₂[0, 0] (Real.arctan (2 / 11))
    (Real.arctan (1 / 2) - Real.arctan (2 / 11))) !₂[4 * Real.sqrt 5, 0] θ (Real.arctan (4 / 3))
  have hd_θ0 := witness_hasDerivAt_theta (θ' := Real.arctan 2 + Real.arctan (8 / 15))
    (φ' := Real.arctan (4 / 3)) hπ2_θ0 hφ0 (by linarith)
  have hd_θmid := witness_hasDerivAt_theta (θ' := Real.arctan 2 + Real.arctan (4 / 3))
    (φ' := Real.arctan (4 / 3)) (by linarith) hφ0 (by linarith)
  have hd_θ1 := witness_hasDerivAt_theta (θ' := Real.arctan 2 + Real.arctan (15 / 8))
    (φ' := Real.arctan (4 / 3)) (by linarith) hφ0 hθ1φ_π
  have hcontA : ContinuousOn A (Icc (Real.arctan 2 + Real.arctan (8 / 15))
      (Real.arctan 2 + Real.arctan (15 / 8))) := fun t ht ↦
    (witness_hasDerivAt_theta (lt_of_lt_of_le hπ2_θ0 ht.1) hφ0
      (by linarith [ht.2, hθ1φ_π])).continuousAt.continuousWithinAt
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨Real.arctan 2 + Real.arctan (8 / 15), left_mem_Icc.mpr hθ0_mid.le⟩
    (hcontA.mono (Icc_subset_Icc_right hθmid_1.le))
  have hr₁_Ioo : r₁ ∈ Ioo (Real.arctan 2 + Real.arctan (8 / 15))
      (Real.arctan 2 + Real.arctan (4 / 3)) := by
    refine ⟨lt_of_le_of_ne hr₁_mem.1 ?_, lt_of_le_of_ne hr₁_mem.2 ?_⟩
    · rintro rfl
      obtain ⟨x, hx, hlt⟩ := exists_lt_in_Ioo_right hθ0_mid hd_θ0
        (by rw [← hd_θ0.deriv]; exact hderiv_θ0)
      exact (hr₁_min ⟨hx.1.le, hx.2.le⟩).not_gt hlt
    · rintro rfl
      obtain ⟨x, hx, hlt⟩ := exists_lt_in_Ioo_left hθ0_mid hd_θmid
        (by rw [← hd_θmid.deriv]; exact hderiv_θmid)
      exact (hr₁_min ⟨hx.1.le, hx.2.le⟩).not_gt hlt
  obtain ⟨r₂, hr₂_mem, hr₂_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨Real.arctan 2 + Real.arctan (4 / 3), left_mem_Icc.mpr hθmid_1.le⟩
    (hcontA.mono (Icc_subset_Icc_left hθ0_mid.le))
  have hr₂_Ioo : r₂ ∈ Ioo (Real.arctan 2 + Real.arctan (4 / 3))
      (Real.arctan 2 + Real.arctan (15 / 8)) := by
    refine ⟨lt_of_le_of_ne hr₂_mem.1 ?_, lt_of_le_of_ne hr₂_mem.2 ?_⟩
    · rintro rfl
      obtain ⟨x, hx, hgt⟩ := exists_gt_in_Ioo_right hθmid_1 hd_θmid
        (by rw [← hd_θmid.deriv]; exact hderiv_θmid)
      exact (hr₂_max ⟨hx.1.le, hx.2.le⟩).not_gt hgt
    · rintro rfl
      obtain ⟨x, hx, hgt⟩ := exists_gt_in_Ioo_left hθmid_1 hd_θ1
        (by rw [← hd_θ1.deriv]; exact hderiv_θ1)
      exact (hr₂_max ⟨hx.1.le, hx.2.le⟩).not_gt hgt
  have hr₁_lmin : IsLocalMin A r₁ := hr₁_min.isLocalMin (Icc_mem_nhds hr₁_Ioo.1 hr₁_Ioo.2)
  have hr₂_lmax : IsLocalMax A r₂ := hr₂_max.isLocalMax (Icc_mem_nhds hr₂_Ioo.1 hr₂_Ioo.2)
  have hd_r₁ := witness_hasDerivAt_theta (lt_trans hπ2_θ0 hr₁_Ioo.1) hφ0
    (by linarith [hr₁_Ioo.2, hθmid_1, hθ1φ_π])
  have hd_r₂ := witness_hasDerivAt_theta (lt_trans hπ2_θ0 (lt_trans hθ0_mid hr₂_Ioo.1)) hφ0
    (by linarith [hr₂_Ioo.2, hθ1φ_π])
  exact ⟨hβ0, hβω, hω_hi, hφ0, hφπ, hKC, hC_not, hθ0_mid, hθmid_1, hIcc_sub, hvol_fin,
    hfLR, hfLR_deriv, hderiv_θ0, hderiv_θmid, hderiv_θ1, r₁, hr₁_Ioo, r₂, hr₂_Ioo,
    (lt_trans hr₁_Ioo.2 hr₂_Ioo.1).ne, hr₁_lmin, hr₂_lmax,
    by rw [hd_r₁.deriv]; exact hr₁_lmin.hasDerivAt_eq_zero hd_r₁,
    by rw [hd_r₂.deriv]; exact hr₂_lmax.hasDerivAt_eq_zero hd_r₂⟩

end AreaDecompositionAndRefutation

/-! ### Section 3: Unbounded Two-Sector Intersection (`Theor:Inter_Two_Sectors`) -/

section UnboundedTwoSectors

/-- Any open sector `openSector C θ φ` with `0 < φ < π` has infinite planar Lebesgue measure. -/
theorem volume_openSector_eq_top (C : EuclideanSpace ℝ (Fin 2)) {θ φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) :
    volume (openSector C θ φ) = ⊤ := by
  let O : Set (EuclideanSpace ℝ (Fin 2)) := openSector (0 : EuclideanSpace ℝ (Fin 2)) θ φ
  have htrans : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - C) ⁻¹' O = openSector C θ φ := by
    ext x; simp [O, mem_openSector_iff]
  have hvol_eq : volume (openSector C θ φ) = volume O := by
    rw [← htrans, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - C) = (fun x ↦ (-C) + x) by
      ext x i; simp [sub_eq_neg_add], measure_preimage_add]
  rw [hvol_eq]
  have hne : O.Nonempty := ⟨unitDir θ + unitDir (θ + φ),
    mem_openSector_iff.mpr ⟨1, 1, one_pos, one_pos, by simp⟩⟩
  have hpos : 0 < volume O := (isOpen_openSector 0 hφ0 hφπ).measure_pos volume hne
  have hscale : (2 : ℝ) • O = O := by
    ext x; rw [mem_smul_set]; constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_openSector_iff.mp hy with ⟨a, b, ha, hb, hy'⟩
      refine mem_openSector_iff.mpr ⟨2 * a, 2 * b, by positivity, by positivity, ?_⟩
      simp only [sub_zero] at hy' ⊢; rw [hy']; module
    · intro hx
      rcases mem_openSector_iff.mp hx with ⟨a, b, ha, hb, hx'⟩
      refine ⟨(2⁻¹ : ℝ) • x, mem_openSector_iff.mpr
        ⟨a / 2, b / 2, by positivity, by positivity, ?_⟩, by simp⟩
      simp only [sub_zero] at hx' ⊢; rw [hx']; module
  have hmul : volume ((2 : ℝ) • O) =
      ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))| * volume O :=
    Measure.addHaar_smul volume 2 O
  rw [hscale, finrank_euclideanSpace_fin] at hmul
  by_contra hnt
  have h4 : ENNReal.ofReal |(2 : ℝ) ^ 2| = 4 := by norm_num
  rw [h4] at hmul
  have hv_pos : 0 < (volume O).toReal := ENNReal.toReal_pos hpos.ne' hnt
  have hv_eq : (volume O).toReal = 4 * (volume O).toReal := by
    conv_lhs => rw [hmul]
    rw [ENNReal.toReal_mul]
    norm_num
  linarith

/-- **Unboundedness witness for `Theor:Inter_Two_Sectors` (`archive.tex:935-939`)**:
without a bounded-intersection hypothesis on `S' ∩ S(C, θ, φ)`, taking `C = (0, 0)`,
`S' = openSector (0, 0) 0 (π / 2)`, `φ = π / 4`, and `[a, b] = [0, π / 4] ⊆ [0, π]` yields
`volume (S' ∩ openSector C θ φ) = ⊤` for every `θ ∈ [0, π / 4]`. -/
theorem theorInterTwoSectors_unbounded_without_restriction :
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let S' : Set (EuclideanSpace ℝ (Fin 2)) := openSector !₂[0, 0] 0 (π / 2)
    let φ : ℝ := π / 4
    let a : ℝ := 0
    let b : ℝ := π / 4
    Icc a b ⊆ Icc 0 π ∧ 0 < φ ∧ φ < π ∧
      ∀ θ ∈ Icc a b, volume (S' ∩ openSector C θ φ) = ⊤ := by
  dsimp only
  have hsub_Icc : Icc (0 : ℝ) (π / 4) ⊆ Icc 0 π := fun _ h ↦ ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
  have hφ0 : 0 < π / 4 := by linarith [Real.pi_pos]
  have hφπ : π / 4 < π := by linarith [Real.pi_pos]
  refine ⟨hsub_Icc, hφ0, hφπ, fun θ hθ ↦ ?_⟩
  have hsub_sec : openSector (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) θ (π / 4) ⊆
      openSector !₂[0, 0] 0 (π / 2) := by
    intro x hx
    rw [mem_openSector_iff_areaForm (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rcases mem_openSector_iff.mp hx with ⟨a, b, ha, hb, hvec⟩
    have hs1 : 0 ≤ Real.sin (θ - 0) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hs2 : 0 < Real.sin (θ + π / 4 - 0) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos])
        (by linarith [hθ.2, Real.pi_pos])
    have hs3 : 0 < Real.sin (0 + π / 2 - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2, Real.pi_pos])
        (by linarith [hθ.1, Real.pi_pos])
    have hs4 : 0 ≤ Real.sin (0 + π / 2 - (θ + π / 4)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])
    simp only [hvec, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      areaForm_unitDir_unitDir]
    exact ⟨by nlinarith, by nlinarith⟩
  rw [inter_eq_right.mpr hsub_sec]
  exact volume_openSector_eq_top !₂[0, 0] hφ0 hφπ

end UnboundedTwoSectors

end Papers.arxiv_2309_15573
