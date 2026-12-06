module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Guaranteed Stability Regions and Geometric Area Metric

This module formalizes the analytic characterization of the guaranteed stability regions
`checkRegion`, `tildeRegion`, `guaranteedRegion`, and `unitStabilitySquare`, together with their
two-dimensional Lebesgue measure formulas, region-inclusion monotonicity, and the geometric area
metric `areaMetric` (and percentage form `areaPercent`), its Leibniz integral derivative, strict
monotonicity, and right-hand limit at zero from MirSaleh Bahavarnia and Ahmad F. Taha, *"Quick
Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
Applications to Power Systems"* (`arXiv:2307.16178v5`), under standard Lean axioms.

## Main declarations

- `kappaRatio`, `regionAngleBound`: normalized threshold ratio and angular boundary curve.
- `checkRegion`, `tildeRegion`, `guaranteedRegion`, `unitStabilitySquare`: guaranteed stability
  regions in the normalized perturbation parameter space, with inclusion monotonicity
  `guaranteedRegion_mono` and `guaranteedRegion_ssubset`.
- `areaMetric`, `areaPercent`: geometric area metric and its percentage-based scaling.
- `volume_unitStabilitySquare`, `volume_real_unitStabilitySquare`, `volume_real_checkRegion`,
  `volume_real_tildeRegion`, `volume_real_guaranteedRegion`, `areaPercent_eq_volume_real_ratio`:
  two-dimensional Lebesgue measure identities linking `guaranteedRegion` and `unitStabilitySquare`
  to `areaMetric` and `areaPercent`.
- `intervalIntegrable_inv_sqrt_sin_sq_sub`, `integral_inv_sqrt_sin_sq_sub_pos`,
  `hasDerivAt_areaMetric`, `deriv_areaMetric_pos`, `continuousOn_areaMetric`,
  `strictMonoOn_areaMetric`, `strictMonoOn_areaPercent`, `tendsto_areaMetric_nhdsWithin_zero`:
  Leibniz integral derivative, continuity, strict monotonicity, and boundary limit at `0⁺`.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 4.2 (`root.tex:244-271`) and Appendix C
  (`root.tex:722-751`):
  - Proposition 2 (ii), Equations `(19a)`–`(19e)` and `(20)`, and unit square discussion
    (`root.tex:271`): `kappaRatio`, `regionAngleBound`, `checkRegion`, `tildeRegion`,
    `guaranteedRegion`, `unitStabilitySquare`,
    `unitStabilitySquare_eq_guaranteedRegion_one_union`, `guaranteedRegion_mono`,
    `guaranteedRegion_ssubset`, `areaMetric`, `areaPercent`.
  - Appendix C (`root.tex:742-751`, Equation `(30)`):
    `volume_real_unitStabilitySquare`, `volume_real_guaranteedRegion`,
    `areaPercent_eq_volume_real_ratio`, `hasDerivAt_areaMetric`, `deriv_areaMetric_pos`,
    `strictMonoOn_areaMetric`, `strictMonoOn_areaPercent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Geometric Definitions and Region Inclusion Properties -/

/-- Normalized angular threshold ratio `(2 / π) * arcsin (β / ρ)`. -/
@[expose, nolint defsWithUnderscore]
def kappaRatio (β ρ : ℝ) : ℝ := (2 / Real.pi) * Real.arcsin (β / ρ)

/-- Definitional unfolding lemma for `kappaRatio`. -/
theorem kappaRatio_def (β ρ : ℝ) :
    kappaRatio β ρ = (2 / Real.pi) * Real.arcsin (β / ρ) := rfl

/-- When `ρ ≠ 0`, `kappaRatio ρ ρ = 1`. -/
@[simp]
theorem kappaRatio_self {ρ : ℝ} (hρ : ρ ≠ 0) : kappaRatio ρ ρ = 1 := by
  rw [kappaRatio_def, div_self hρ, Real.arcsin_one]; field_simp [Real.pi_ne_zero]

/-- For `β = 0`, `kappaRatio 0 ρ = 0`. -/
@[simp]
theorem kappaRatio_zero_left (ρ : ℝ) : kappaRatio 0 ρ = 0 := by simp [kappaRatio_def]

/-- Upper angular bound `(2 / π) * arcsin (sin (π * κ / 2) / sin (π * τ / 2))`. -/
@[expose, nolint defsWithUnderscore]
def regionAngleBound (τ κ : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arcsin (Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2))

/-- Definitional unfolding lemma for `regionAngleBound`. -/
theorem regionAngleBound_def (τ κ : ℝ) :
    regionAngleBound τ κ =
      (2 / Real.pi) * Real.arcsin (Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2)) := rfl

/-- Along the diagonal `τ = κ`, `regionAngleBound κ κ = 1` whenever `sin (π * κ / 2) ≠ 0`. -/
@[simp]
theorem regionAngleBound_self {κ : ℝ} (hκ : Real.sin (Real.pi * κ / 2) ≠ 0) :
    regionAngleBound κ κ = 1 := by
  rw [regionAngleBound_def, div_self hκ, Real.arcsin_one]; field_simp [Real.pi_ne_zero]

/-- At the right endpoint `τ = 1`, `regionAngleBound 1 κ = κ` for `κ ∈ [-1, 1]`. -/
@[simp]
theorem regionAngleBound_one_left {κ : ℝ} (hκ₁ : -(1 : ℝ) ≤ κ) (hκ₂ : κ ≤ 1) :
    regionAngleBound 1 κ = κ := by
  rw [regionAngleBound_def, mul_one, Real.sin_pi_div_two, div_one, Real.arcsin_sin]
  · field_simp [Real.pi_ne_zero]
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Rectangular sub-region `(0, κ) × [0, 1]` of the guaranteed stability region. -/
@[expose, nolint defsWithUnderscore]
def checkRegion (κ : ℝ) : Set (ℝ × ℝ) := { p | p.1 ∈ Set.Ioo 0 κ ∧ p.2 ∈ Set.Icc 0 1 }

/-- Definitional unfolding lemma for `checkRegion`. -/
theorem checkRegion_def (κ : ℝ) :
    checkRegion κ = { p | p.1 ∈ Set.Ioo 0 κ ∧ p.2 ∈ Set.Icc 0 1 } := rfl

/-- Membership characterization for `checkRegion`. -/
@[simp]
theorem mem_checkRegion {κ : ℝ} {p : ℝ × ℝ} :
    p ∈ checkRegion κ ↔ p.1 ∈ Set.Ioo 0 κ ∧ p.2 ∈ Set.Icc 0 1 := Iff.rfl

/-- Curved sub-region `{ (τ, θ) | τ ∈ [κ, 1] ∧ θ ∈ [0, regionAngleBound τ κ) }`. -/
@[expose, nolint defsWithUnderscore]
def tildeRegion (κ : ℝ) : Set (ℝ × ℝ) :=
  { p | p.1 ∈ Set.Icc κ 1 ∧ p.2 ∈ Set.Ico 0 (regionAngleBound p.1 κ) }

/-- Definitional unfolding lemma for `tildeRegion`. -/
theorem tildeRegion_def (κ : ℝ) :
    tildeRegion κ = { p | p.1 ∈ Set.Icc κ 1 ∧ p.2 ∈ Set.Ico 0 (regionAngleBound p.1 κ) } := rfl

/-- Membership characterization for `tildeRegion`. -/
@[simp]
theorem mem_tildeRegion {κ : ℝ} {p : ℝ × ℝ} :
    p ∈ tildeRegion κ ↔ p.1 ∈ Set.Icc κ 1 ∧ p.2 ∈ Set.Ico 0 (regionAngleBound p.1 κ) := Iff.rfl

/-- Guaranteed stability region `checkRegion κ ∪ tildeRegion κ`. -/
@[expose, nolint defsWithUnderscore]
def guaranteedRegion (κ : ℝ) : Set (ℝ × ℝ) := checkRegion κ ∪ tildeRegion κ

/-- Definitional unfolding lemma for `guaranteedRegion`. -/
theorem guaranteedRegion_def (κ : ℝ) :
    guaranteedRegion κ = checkRegion κ ∪ tildeRegion κ := rfl

/-- Membership characterization for `guaranteedRegion`. -/
@[simp]
theorem mem_guaranteedRegion {κ : ℝ} {p : ℝ × ℝ} :
    p ∈ guaranteedRegion κ ↔ p ∈ checkRegion κ ∨ p ∈ tildeRegion κ := Iff.rfl

/-- Full unit stability square `(0, 1] × [0, 1]` in the normalized parameter space. -/
@[expose, nolint defsWithUnderscore]
def unitStabilitySquare : Set (ℝ × ℝ) := { p | p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc 0 1 }

/-- Definitional unfolding lemma for `unitStabilitySquare`. -/
theorem unitStabilitySquare_def :
    unitStabilitySquare = { p | p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc 0 1 } := rfl

/-- Membership characterization for `unitStabilitySquare`. -/
@[simp]
theorem mem_unitStabilitySquare {p : ℝ × ℝ} :
    p ∈ unitStabilitySquare ↔ p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc 0 1 := Iff.rfl

private lemma sin_pi_div_two_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    0 < Real.sin (Real.pi * x / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

/-- For `κ ∈ (0, 1]` and `τ ∈ [κ, 1]`, the angular bound `regionAngleBound τ κ` lies in
`[κ, 1]`. -/
theorem regionAngleBound_mem_Icc {κ τ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) (hτ : τ ∈ Set.Icc κ 1) :
    regionAngleBound τ κ ∈ Set.Icc κ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hκ₀ : 0 < κ := hκ.1
  have hτ₀ : 0 < τ := lt_of_lt_of_le hκ₀ hτ.1
  have hκ_pos : 0 < Real.sin (Real.pi * κ / 2) := sin_pi_div_two_pos hκ₀ hκ.2
  have hτ_pos : 0 < Real.sin (Real.pi * τ / 2) := sin_pi_div_two_pos hτ₀ hτ.2
  have hκτ_le : Real.sin (Real.pi * κ / 2) ≤ Real.sin (Real.pi * τ / 2) := by
    apply Real.strictMonoOn_sin.monotoneOn
    · exact ⟨by nlinarith, by nlinarith [hκ.2]⟩
    · exact ⟨by nlinarith, by nlinarith [hτ.2]⟩
    · nlinarith [hτ.1]
  have h_lower : Real.sin (Real.pi * κ / 2) ≤
      Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2) :=
    le_div_self hκ_pos.le hτ_pos (Real.sin_le_one _)
  have h_upper : Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2) ≤ 1 :=
    (div_le_one hτ_pos).2 hκτ_le
  refine ⟨?_, ?_⟩
  · have h_arc := Real.arcsin_le_arcsin h_lower
    rw [Real.arcsin_sin (by nlinarith) (by nlinarith [hκ.2])] at h_arc
    have hmul := mul_le_mul_of_nonneg_left h_arc (by positivity : 0 ≤ 2 / Real.pi)
    calc
      κ = (2 / Real.pi) * (Real.pi * κ / 2) := by field_simp [hpi.ne']
      _ ≤ regionAngleBound τ κ := hmul
  · have h_arc := Real.arcsin_le_arcsin h_upper
    rw [Real.arcsin_one] at h_arc
    have hmul := mul_le_mul_of_nonneg_left h_arc (by positivity : 0 ≤ 2 / Real.pi)
    calc
      regionAngleBound τ κ ≤ (2 / Real.pi) * (Real.pi / 2) := hmul
      _ = 1 := by field_simp [hpi.ne']

/-- The two sub-regions `checkRegion κ` and `tildeRegion κ` are disjoint. -/
theorem disjoint_checkRegion_tildeRegion (κ : ℝ) :
    Disjoint (checkRegion κ) (tildeRegion κ) := by
  rw [Set.disjoint_left]
  rintro ⟨τ, θ⟩ ⟨hτ₁, _⟩ ⟨hτ₂, _⟩
  exact absurd (lt_of_lt_of_le hτ₁.2 hτ₂.1) (lt_irrefl τ)

/-- For `κ ∈ (0, 1]`, the guaranteed stability region `guaranteedRegion κ` is contained in
`unitStabilitySquare`. -/
theorem guaranteedRegion_subset_unitStabilitySquare {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    guaranteedRegion κ ⊆ unitStabilitySquare := by
  rintro ⟨τ, θ⟩ (⟨hτ, hθ⟩ | ⟨hτ, hθ⟩)
  · exact ⟨⟨hτ.1, hτ.2.le.trans hκ.2⟩, hθ⟩
  · have hbound := regionAngleBound_mem_Icc hκ hτ
    exact ⟨⟨lt_of_lt_of_le hκ.1 hτ.1, hτ.2⟩, ⟨hθ.1, hθ.2.le.trans hbound.2⟩⟩

/-- At `κ = 1`, `unitStabilitySquare` decomposes as `guaranteedRegion 1 ∪ {(1, 1)}`. -/
theorem unitStabilitySquare_eq_guaranteedRegion_one_union :
    unitStabilitySquare = guaranteedRegion 1 ∪ {(1, 1)} := by
  ext ⟨τ, θ⟩
  simp only [mem_unitStabilitySquare, mem_union, mem_guaranteedRegion, mem_checkRegion,
    mem_tildeRegion, mem_singleton_iff, Prod.ext_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Icc,
    Set.mem_Ico]
  constructor
  · rintro ⟨⟨hτ₀, hτ₁⟩, ⟨hθ₀, hθ₁⟩⟩
    rcases eq_or_lt_of_le hτ₁ with rfl | hτ_lt
    · have h1 : regionAngleBound 1 1 = 1 := regionAngleBound_one_left (by norm_num) le_rfl
      rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨⟨le_rfl, le_rfl⟩, ⟨hθ₀, h1.symm ▸ hθ_lt⟩⟩)
    · exact Or.inl (Or.inl ⟨⟨hτ₀, hτ_lt⟩, ⟨hθ₀, hθ₁⟩⟩)
  · rintro ((⟨⟨hτ₀, hτ₁⟩, hθ⟩ | ⟨⟨hτ₁, hτ₂⟩, ⟨hθ₀, hθ₁⟩⟩) | ⟨rfl, rfl⟩)
    · exact ⟨⟨hτ₀, hτ₁.le⟩, hθ⟩
    · have hτ_eq : τ = 1 := le_antisymm hτ₂ hτ₁
      subst hτ_eq
      rw [regionAngleBound_one_left (by norm_num) le_rfl] at hθ₁
      exact ⟨⟨zero_lt_one, le_rfl⟩, ⟨hθ₀, hθ₁.le⟩⟩
    · exact ⟨⟨zero_lt_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- Inclusion monotonicity of `guaranteedRegion`: for `0 < κ₁ ≤ κ₂ ≤ 1`,
`guaranteedRegion κ₁ ⊆ guaranteedRegion κ₂`. -/
theorem guaranteedRegion_mono {κ₁ κ₂ : ℝ} (hκ₁ : κ₁ ∈ Set.Ioc 0 1)
    (hκ₂ : κ₂ ∈ Set.Ioc 0 1) (h₁₂ : κ₁ ≤ κ₂) :
    guaranteedRegion κ₁ ⊆ guaranteedRegion κ₂ := by
  rintro ⟨τ, θ⟩ (⟨hτ, hθ⟩ | ⟨hτ, hθ⟩)
  · exact Or.inl ⟨⟨hτ.1, lt_of_lt_of_le hτ.2 h₁₂⟩, hθ⟩
  · by_cases hτ₂ : τ < κ₂
    · have hbound := regionAngleBound_mem_Icc hκ₁ hτ
      exact Or.inl ⟨⟨lt_of_lt_of_le hκ₁.1 hτ.1, hτ₂⟩, ⟨hθ.1, hθ.2.le.trans hbound.2⟩⟩
    · have hκ₂τ : κ₂ ≤ τ := not_lt.mp hτ₂
      refine Or.inr ⟨⟨hκ₂τ, hτ.2⟩, ⟨hθ.1, lt_of_lt_of_le hθ.2 ?_⟩⟩
      rw [regionAngleBound_def, regionAngleBound_def]
      refine mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin ?_) (by positivity)
      have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
        sin_pi_div_two_pos (lt_of_lt_of_le hκ₂.1 hκ₂τ) hτ.2
      refine div_le_div_of_nonneg_right ?_ hSτ.le
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by nlinarith [Real.pi_pos, hκ₁.1], by nlinarith [Real.pi_pos, hκ₁.2]⟩
      · exact ⟨by nlinarith [Real.pi_pos, hκ₂.1], by nlinarith [Real.pi_pos, hκ₂.2]⟩
      · nlinarith [Real.pi_pos, h₁₂]

/-- Strict inclusion monotonicity of `guaranteedRegion`: for `0 < κ₁ < κ₂ ≤ 1`, enlarging `κ₁` to
`κ₂` strictly enlarges `guaranteedRegion κ₁` via `(κ₁, 1) ∈ guaranteedRegion κ₂ \ guaranteedRegion
κ₁`. -/
theorem guaranteedRegion_ssubset {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (h₁₂ : κ₁ < κ₂) (hκ₂ : κ₂ ≤ 1) :
    guaranteedRegion κ₁ ⊂ guaranteedRegion κ₂ := by
  have hκ₁_mem : κ₁ ∈ Set.Ioc 0 1 := ⟨hκ₁, h₁₂.le.trans hκ₂⟩
  have hκ₂_mem : κ₂ ∈ Set.Ioc 0 1 := ⟨lt_trans hκ₁ h₁₂, hκ₂⟩
  refine Set.ssubset_iff_of_subset (guaranteedRegion_mono hκ₁_mem hκ₂_mem h₁₂.le) |>.mpr
    ⟨(κ₁, 1), Or.inl ⟨⟨hκ₁, h₁₂⟩, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
  rintro (⟨hτ, _⟩ | ⟨_, hθ⟩)
  · exact lt_irrefl κ₁ hτ.2
  · have hSκ₁ : Real.sin (Real.pi * κ₁ / 2) ≠ 0 :=
      (sin_pi_div_two_pos hκ₁ hκ₁_mem.2).ne'
    rw [regionAngleBound_self hSκ₁] at hθ
    exact lt_irrefl (1 : ℝ) hθ.2

/-! ### 2. Geometric Area Metric and Two-Dimensional Lebesgue Measure -/

/-- Geometric area metric `ξ_κ = κ + ∫ τ in κ..1, regionAngleBound τ κ`. -/
@[expose, nolint defsWithUnderscore]
def areaMetric (κ : ℝ) : ℝ := κ + ∫ τ in κ..1, regionAngleBound τ κ

/-- Definitional unfolding lemma for `areaMetric`. -/
theorem areaMetric_def (κ : ℝ) :
    areaMetric κ = κ + ∫ τ in κ..1, regionAngleBound τ κ := rfl

/-- At `κ = 1`, `areaMetric 1 = 1`. -/
@[simp]
theorem areaMetric_one : areaMetric 1 = 1 := by simp [areaMetric_def]

/-- Percentage-based geometric area metric `100 * areaMetric κ`. -/
@[expose, nolint defsWithUnderscore]
def areaPercent (κ : ℝ) : ℝ := 100 * areaMetric κ

/-- Definitional unfolding lemma for `areaPercent`. -/
theorem areaPercent_def (κ : ℝ) : areaPercent κ = 100 * areaMetric κ := rfl

/-- At `κ = 1`, `areaPercent 1 = 100`. -/
@[simp]
theorem areaPercent_one : areaPercent 1 = 100 := by simp [areaPercent_def]

/-- Two-dimensional Lebesgue measure of `unitStabilitySquare` equals `1`. -/
@[simp]
theorem volume_unitStabilitySquare : volume unitStabilitySquare = 1 := by
  have hprod : unitStabilitySquare = Set.Ioc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl
  rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
  norm_num

/-- Real-valued two-dimensional Lebesgue measure of `unitStabilitySquare` equals `1`. -/
@[simp]
theorem volume_real_unitStabilitySquare : volume.real unitStabilitySquare = 1 := by
  simp [Measure.real]

/-- Real-valued two-dimensional Lebesgue measure of `checkRegion κ` equals `κ` for `0 ≤ κ`. -/
theorem volume_real_checkRegion {κ : ℝ} (hκ : 0 ≤ κ) :
    volume.real (checkRegion κ) = κ := by
  have hprod : checkRegion κ = Set.Ioo (0 : ℝ) κ ×ˢ Set.Icc (0 : ℝ) 1 := rfl
  rw [hprod, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le hκ,
    Real.volume_real_Icc_of_le zero_le_one]
  ring

private lemma measurableSet_tildeRegion (κ : ℝ) : MeasurableSet (tildeRegion κ) := by
  have hg : Measurable (fun τ : ℝ => regionAngleBound τ κ) := by
    unfold regionAngleBound
    exact measurable_const.mul (Real.continuous_arcsin.measurable.comp
      (measurable_const.div (Real.continuous_sin.measurable.comp
        ((measurable_const.mul measurable_id).div_const 2))))
  exact measurableSet_region_between_co measurable_const hg measurableSet_Icc

private lemma continuousOn_regionAngleBound_Icc {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    ContinuousOn (fun τ => regionAngleBound τ κ) (Set.Icc κ 1) := by
  refine ContinuousOn.mul continuousOn_const
    (Real.continuous_arcsin.comp_continuousOn
      (ContinuousOn.div continuousOn_const
        (Real.continuous_sin.comp (by fun_prop)).continuousOn fun τ hτ => ?_))
  exact (sin_pi_div_two_pos (lt_of_lt_of_le hκ.1 hτ.1) hτ.2).ne'

/-- Real-valued two-dimensional Lebesgue measure of `tildeRegion κ` equals
`∫ τ in κ..1, regionAngleBound τ κ` for `κ ∈ (0, 1]`. -/
theorem volume_real_tildeRegion {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    volume.real (tildeRegion κ) = ∫ τ in κ..1, regionAngleBound τ κ := by
  have hvol : volume (tildeRegion κ) =
      ENNReal.ofReal (∫ τ in κ..1, regionAngleBound τ κ) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_tildeRegion κ)]
    have hsec : (fun τ : ℝ => volume { θ : ℝ | τ ∈ Set.Icc κ 1 ∧
        θ ∈ Set.Ico 0 (regionAngleBound τ κ) }) =
        (Set.Icc κ 1).indicator (fun τ => ENNReal.ofReal (regionAngleBound τ κ)) := by
      ext τ
      by_cases hτ : τ ∈ Set.Icc κ 1
      · have hset : { θ : ℝ | τ ∈ Set.Icc κ 1 ∧ θ ∈ Set.Ico 0 (regionAngleBound τ κ) } =
            Set.Ico 0 (regionAngleBound τ κ) := by
          ext θ
          simp [hτ]
        rw [Set.indicator_of_mem hτ, hset, Real.volume_Ico, sub_zero]
      · have hset : { θ : ℝ | τ ∈ Set.Icc κ 1 ∧ θ ∈ Set.Ico 0 (regionAngleBound τ κ) } = ∅ := by
          ext θ
          simp [hτ]
        rw [Set.indicator_of_notMem hτ, hset, measure_empty]
    dsimp only [tildeRegion, Set.preimage_ofPred_eq]
    rw [hsec, lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun τ => regionAngleBound τ κ) (Set.Icc κ 1) :=
      (continuousOn_regionAngleBound_Icc hκ).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc κ 1)] fun τ => regionAngleBound τ κ :=
      (ae_restrict_mem measurableSet_Icc).mono fun τ hτ =>
        le_trans hκ.1.le (regionAngleBound_mem_Icc hκ hτ).1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hκ.2]
  have hint_nn : 0 ≤ ∫ τ in κ..1, regionAngleBound τ κ :=
    intervalIntegral.integral_nonneg hκ.2 fun τ hτ =>
      le_trans hκ.1.le (regionAngleBound_mem_Icc hκ hτ).1
  rw [Measure.real, hvol, ENNReal.toReal_ofReal hint_nn]

/-- Real-valued two-dimensional Lebesgue measure of `guaranteedRegion κ` equals `areaMetric κ` for
`κ ∈ (0, 1]`. -/
theorem volume_real_guaranteedRegion {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    volume.real (guaranteedRegion κ) = areaMetric κ := by
  have hcheck_lt : volume (checkRegion κ) < ⊤ := by
    have hprod : checkRegion κ = Set.Ioo (0 : ℝ) κ ×ˢ Set.Icc (0 : ℝ) 1 := rfl
    rw [hprod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have htilde_lt : volume (tildeRegion κ) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_union_right.trans
      (guaranteedRegion_subset_unitStabilitySquare hκ))) (by simp)
  rw [guaranteedRegion_def,
    measureReal_union (disjoint_checkRegion_tildeRegion κ) (measurableSet_tildeRegion κ)
      hcheck_lt.ne htilde_lt.ne,
    volume_real_checkRegion hκ.1.le, volume_real_tildeRegion hκ, areaMetric_def]

/-- Percentage area metric `areaPercent κ` equals `100` times the ratio of two-dimensional Lebesgue
areas `volume.real (guaranteedRegion κ) / volume.real unitStabilitySquare` for `κ ∈ (0, 1]`. -/
theorem areaPercent_eq_volume_real_ratio {κ : ℝ} (hκ : κ ∈ Set.Ioc 0 1) :
    areaPercent κ =
      100 * (volume.real (guaranteedRegion κ) / volume.real unitStabilitySquare) := by
  rw [volume_real_guaranteedRegion hκ, volume_real_unitStabilitySquare, div_one, areaPercent_def]

/-! ### 3. Leibniz Derivative, Monotonicity, and Boundary Limit of `areaMetric` -/

private noncomputable def scaledIntegrand (κ s : ℝ) : ℝ :=
  (1 - κ) * regionAngleBound (κ + (1 - κ) * s) κ

private noncomputable def scaledIntegrandDerivKappa (κ s : ℝ) : ℝ :=
  -regionAngleBound (κ + (1 - κ) * s) κ +
    (1 - κ) *
      (Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) -
        (1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * (κ + (1 - κ) * s) / 2)) /
      (Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) *
        Real.sqrt
          (Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))

private noncomputable def boundaryAux (κ s : ℝ) : ℝ :=
  (1 - s) * regionAngleBound (κ + (1 - κ) * s) κ

private noncomputable def boundaryAuxDerivS (κ s : ℝ) : ℝ :=
  -regionAngleBound (κ + (1 - κ) * s) κ -
    (1 - s) * (1 - κ) * Real.sin (Real.pi * κ / 2) *
      Real.cos (Real.pi * (κ + (1 - κ) * s) / 2) /
      (Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) *
        Real.sqrt
          (Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))

private noncomputable def kernelIntegrand (κ τ : ℝ) : ℝ :=
  (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹

private lemma intervalIntegrable_inv_sqrt :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt s)⁻¹) volume 0 1 := by
  have hcont : ContinuousOn (fun s : ℝ => 2 * Real.sqrt s) (Set.Icc 0 1) := by
    fun_prop
  rw [← Set.uIcc_of_le zero_le_one] at hcont
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
  · intro s hs
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
    have hderiv := (Real.hasDerivAt_sqrt hs.1.ne').const_mul 2
    refine hderiv.congr_deriv ?_
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs.1).ne'
    field_simp [hsq]
  · intro s _
    positivity

private lemma tau_mem_Ioo {κ s : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    κ + (1 - κ) * s ∈ Set.Ioo κ 1 := by
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ.2
  have h1s : 0 < 1 - s := sub_pos.2 hs.2
  refine ⟨lt_add_of_pos_right κ (mul_pos h1κ hs.1), ?_⟩
  nlinarith [hs.1]

private lemma sin_ratio_mem_Ioo {κ τ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo κ 1) :
    Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2) ∈ Set.Ioo 0 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hSκ : 0 < Real.sin (Real.pi * κ / 2) := sin_pi_div_two_pos hκ.1 hκ.2.le
  have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  have hlt : Real.sin (Real.pi * κ / 2) < Real.sin (Real.pi * τ / 2) := by
    apply Real.strictMonoOn_sin
    · exact ⟨by nlinarith [hκ.1], by nlinarith [hκ.2]⟩
    · have hτ₀ : 0 < τ := lt_trans hκ.1 hτ.1
      exact ⟨by nlinarith, by nlinarith [hτ.2]⟩
    · nlinarith [hτ.1]
  exact ⟨div_pos hSκ hSτ, (div_lt_one hSτ).2 hlt⟩

private lemma sqrt_sin_sq_sub_pos {κ τ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo κ 1) :
    0 < Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) := by
  have hSκ : 0 < Real.sin (Real.pi * κ / 2) := sin_pi_div_two_pos hκ.1 hκ.2.le
  have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  have hlt : Real.sin (Real.pi * κ / 2) < Real.sin (Real.pi * τ / 2) :=
    (div_lt_one hSτ).1 (sin_ratio_mem_Ioo hκ hτ).2
  exact Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hlt))

private lemma inv_sqrt_one_sub_div_sq {a b : ℝ} (hb : 0 < b) :
    (Real.sqrt (1 - (a / b) ^ 2))⁻¹ = b / Real.sqrt (b ^ 2 - a ^ 2) := by
  have h1 : 1 - (a / b) ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 := by
    field_simp [hb.ne']
  rw [h1, Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.le, inv_div]

private lemma hasDerivAt_pi_div_two_mul_add (c d x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.pi * (c * t + d) / 2) (Real.pi * c / 2) x := by
  have h1 := (((hasDerivAt_id x).const_mul c).add_const d).const_mul Real.pi |>.div_const 2
  refine h1.congr_deriv ?_
  simp

private lemma hasDerivAt_scaledIntegrand {κ s : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x => scaledIntegrand x s) (scaledIntegrandDerivKappa κ s) κ := by
  set τ := κ + (1 - κ) * s
  have hτ : τ ∈ Set.Ioo κ 1 := tau_mem_Ioo hκ hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  have hratio := sin_ratio_mem_Ioo hκ hτ
  have hR_pos := sqrt_sin_sq_sub_pos hκ hτ
  have hlin1 : HasDerivAt (fun x : ℝ => Real.pi * x / 2) (Real.pi / 2) κ := by
    simpa using hasDerivAt_pi_div_two_mul_add 1 0 κ
  have hsin1 := (Real.hasDerivAt_sin (Real.pi * κ / 2)).comp κ hlin1
  have hlin2 : HasDerivAt (fun x : ℝ => Real.pi * (x + (1 - x) * s) / 2)
      (Real.pi * (1 - s) / 2) κ :=
    (hasDerivAt_pi_div_two_mul_add (1 - s) s κ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by ring)
  have hsin2 := (Real.hasDerivAt_sin (Real.pi * τ / 2)).comp κ hlin2
  have harc := (Real.hasDerivAt_arcsin (by linarith [hratio.1]) hratio.2.ne).comp κ
    (hsin1.div hsin2 hSτ.ne')
  have hprod := ((hasDerivAt_id κ).const_sub 1).mul (harc.const_mul (2 / Real.pi))
  refine hprod.congr_deriv ?_
  simp only [id_eq, Function.comp_apply, Pi.div_apply, one_div]
  rw [inv_sqrt_one_sub_div_sq hSτ, ← regionAngleBound_def, scaledIntegrandDerivKappa]
  set Sκ := Real.sin (Real.pi * κ / 2)
  set Cκ := Real.cos (Real.pi * κ / 2)
  set Sτ := Real.sin (Real.pi * τ / 2)
  set Cτ := Real.cos (Real.pi * τ / 2)
  set R := Real.sqrt (Sτ ^ 2 - Sκ ^ 2)
  have hSτ_ne : Sτ ≠ 0 := hSτ.ne'
  have hR_ne : R ≠ 0 := hR_pos.ne'
  field_simp [hpi.ne', hSτ_ne, hR_ne]

private lemma hasDerivAt_boundaryAux {κ s : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => boundaryAux κ t) (boundaryAuxDerivS κ s) s := by
  set τ := κ + (1 - κ) * s
  have hτ : τ ∈ Set.Ioo κ 1 := tau_mem_Ioo hκ hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  have hratio := sin_ratio_mem_Ioo hκ hτ
  have hR_pos := sqrt_sin_sq_sub_pos hκ hτ
  have hsin1 := hasDerivAt_const s (Real.sin (Real.pi * κ / 2))
  have hlin2 : HasDerivAt (fun t : ℝ => Real.pi * (κ + (1 - κ) * t) / 2)
      (Real.pi * (1 - κ) / 2) s :=
    (hasDerivAt_pi_div_two_mul_add (1 - κ) κ s).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => by ring)
  have hsin2 := (Real.hasDerivAt_sin (Real.pi * τ / 2)).comp s hlin2
  have harc := (Real.hasDerivAt_arcsin (by linarith [hratio.1]) hratio.2.ne).comp s
    (hsin1.div hsin2 hSτ.ne')
  have hprod := ((hasDerivAt_id s).const_sub 1).mul (harc.const_mul (2 / Real.pi))
  refine hprod.congr_deriv ?_
  simp only [id_eq, Function.comp_apply, Pi.div_apply, one_div]
  rw [inv_sqrt_one_sub_div_sq hSτ, ← regionAngleBound_def, boundaryAuxDerivS]
  set Sκ := Real.sin (Real.pi * κ / 2)
  set Sτ := Real.sin (Real.pi * τ / 2)
  set Cτ := Real.cos (Real.pi * τ / 2)
  set R := Real.sqrt (Sτ ^ 2 - Sκ ^ 2)
  have hSτ_ne : Sτ ≠ 0 := hSτ.ne'
  have hR_ne : R ≠ 0 := hR_pos.ne'
  field_simp [hpi.ne', hSτ_ne, hR_ne]
  ring

private lemma scaledIntegrandDerivKappa_eq {κ s : ℝ}
    (hκ : κ ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    scaledIntegrandDerivKappa κ s =
      boundaryAuxDerivS κ s +
        (1 - κ) * Real.cos (Real.pi * κ / 2) * kernelIntegrand κ (κ + (1 - κ) * s) := by
  have hτ : κ + (1 - κ) * s ∈ Set.Ioo κ 1 := tau_mem_Ioo hκ hs
  have hSτ : Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) ≠ 0 :=
    (sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le).ne'
  rw [scaledIntegrandDerivKappa, boundaryAuxDerivS, kernelIntegrand]
  set Sκ := Real.sin (Real.pi * κ / 2)
  set Cκ := Real.cos (Real.pi * κ / 2)
  set Sτ := Real.sin (Real.pi * (κ + (1 - κ) * s) / 2)
  set Cτ := Real.cos (Real.pi * (κ + (1 - κ) * s) / 2)
  set R := Real.sqrt (Sτ ^ 2 - Sκ ^ 2)
  have hcancel : (1 - κ) * (Cκ * Sτ) / (Sτ * R) = (1 - κ) * Cκ * R⁻¹ := by
    rw [show (1 - κ) * (Cκ * Sτ) = ((1 - κ) * Cκ) * Sτ by ring,
      show Sτ * R = R * Sτ by ring, mul_div_mul_right _ _ hSτ, div_eq_mul_inv]
  have hsub : (1 - κ) * (Cκ * Sτ - (1 - s) * Sκ * Cτ) / (Sτ * R) =
      (1 - κ) * (Cκ * Sτ) / (Sτ * R) - (1 - s) * (1 - κ) * Sκ * Cτ / (Sτ * R) := by
    ring
  rw [hsub, hcancel]
  ring

private lemma sin_sq_sub_sin_sq_ge {a b κ s : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hκ : κ ∈ Set.Ioo a b) (hs : s ∈ Set.Ioo 0 1) :
    (Real.pi * a * (1 - b) ^ 2 / 4) * s ≤
      Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2 := by
  set τ := κ + (1 - κ) * s
  set τ' := κ + (1 - κ) * s / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hκ₀ : 0 < κ := lt_trans ha hκ.1
  have hκ₁ : κ < 1 := lt_trans hκ.2 hb
  have hκτ' : κ ≤ τ' := by dsimp [τ']; nlinarith [hs.1]
  have hτ'τ : τ' ≤ τ := by dsimp [τ, τ']; nlinarith [hs.1]
  have hτ'b : τ' ≤ (b + 1) / 2 := by dsimp [τ']; nlinarith [hκ.2, hs.2]
  have hτ₁ : τ < 1 := by dsimp [τ]; nlinarith [hs.1, hs.2]
  have hmvt : (Real.pi * (1 - b) / 4) * (τ' - κ) ≤
      Real.sin (Real.pi * τ' / 2) - Real.sin (Real.pi * κ / 2) := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc κ τ')
      (f := fun t : ℝ => Real.sin (Real.pi * t / 2))
      (by fun_prop) (by fun_prop) (C := Real.pi * (1 - b) / 4)
      ?_ κ (left_mem_Icc.2 hκτ') τ' (right_mem_Icc.2 hκτ') hκτ'
    intro z hz
    rw [interior_Icc] at hz
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) z := by
      simpa using hasDerivAt_pi_div_two_mul_add 1 0 z
    have hdz := (Real.hasDerivAt_sin (Real.pi * z / 2)).comp z hlin
    change Real.pi * (1 - b) / 4 ≤ deriv (Real.sin ∘ fun t : ℝ => Real.pi * t / 2) z
    rw [hdz.deriv]
    have hcos_eq : Real.cos (Real.pi * z / 2) = Real.sin (Real.pi / 2 * (1 - z)) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; ring
    have hle_sin : 1 - z ≤ Real.sin (Real.pi / 2 * (1 - z)) :=
      Real.le_sin_mul (by linarith [hz.2]) (by linarith [hz.1, hκ₀])
    have h1b : (1 - b) / 2 ≤ 1 - z := by linarith [hz.2]
    nlinarith [hcos_eq, hle_sin, h1b]
  have hsin_mono : Real.sin (Real.pi * τ' / 2) ≤ Real.sin (Real.pi * τ / 2) := by
    apply Real.strictMonoOn_sin.monotoneOn
    · exact ⟨by nlinarith [show 0 ≤ τ' by dsimp [τ']; linarith], by nlinarith⟩
    · exact ⟨by nlinarith [show 0 ≤ τ by dsimp [τ]; linarith], by nlinarith⟩
    · nlinarith
  have hdiff : (Real.pi * (1 - b) ^ 2 / 8) * s ≤
      Real.sin (Real.pi * τ / 2) - Real.sin (Real.pi * κ / 2) := by
    have hτ'sub : τ' - κ = (1 - κ) * s / 2 := by dsimp [τ']; ring
    have h1κb : 1 - b ≤ 1 - κ := by linarith [hκ.2]
    have h1 : (Real.pi * (1 - b) ^ 2 / 8) * s ≤ (Real.pi * (1 - b) / 4) * (τ' - κ) := by
      calc
        (Real.pi * (1 - b) ^ 2 / 8) * s
          = (Real.pi * (1 - b) / 4) * ((1 - b) * s / 2) := by ring
        _ ≤ (Real.pi * (1 - b) / 4) * ((1 - κ) * s / 2) := by gcongr; exact hs.1.le
        _ = (Real.pi * (1 - b) / 4) * (τ' - κ) := by rw [hτ'sub]
    linarith
  have hsum : 2 * a ≤ Real.sin (Real.pi * τ / 2) + Real.sin (Real.pi * κ / 2) := by
    have ha_sin : a ≤ Real.sin (Real.pi * a / 2) := by
      convert Real.le_sin_mul ha.le (by linarith) using 2; ring
    have hSaκ : Real.sin (Real.pi * a / 2) ≤ Real.sin (Real.pi * κ / 2) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · nlinarith [hκ.1]
    have hSaτ : Real.sin (Real.pi * a / 2) ≤ Real.sin (Real.pi * τ / 2) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith [show 0 ≤ τ by dsimp [τ]; linarith], by nlinarith⟩
      · nlinarith [hκ.1, hκτ', hτ'τ]
    linarith
  have hmul := mul_le_mul hsum hdiff (mul_nonneg (by positivity) hs.1.le) (by linarith)
  linarith

private lemma norm_scaledIntegrandDerivKappa_le {a b κ s : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hκ : κ ∈ Set.Ioo a b) (hs : s ∈ Set.Ioo 0 1) :
    ‖scaledIntegrandDerivKappa κ s‖ ≤
      (1 + 2 / (a * Real.sqrt (Real.pi * a * (1 - b) ^ 2 / 4))) * (Real.sqrt s)⁻¹ := by
  set τ := κ + (1 - κ) * s
  set c₁ := Real.pi * a * (1 - b) ^ 2 / 4
  have hc₁ : 0 < c₁ := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hκ₀ : 0 < κ := lt_trans ha hκ.1
  have hκ₁ : κ < 1 := lt_trans hκ.2 hb
  have hτ : τ ∈ Set.Ioo κ 1 := tau_mem_Ioo ⟨hκ₀, hκ₁⟩ hs
  have hτ₀ : 0 < τ := lt_trans hκ₀ hτ.1
  have hSτ_ge : a ≤ Real.sin (Real.pi * τ / 2) := by
    have ha_sin : a ≤ Real.sin (Real.pi * a / 2) := by
      convert Real.le_sin_mul ha.le (by linarith) using 2; ring
    have hSaτ : Real.sin (Real.pi * a / 2) ≤ Real.sin (Real.pi * τ / 2) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith [hτ.2]⟩
      · nlinarith [hκ.1, hτ.1]
    exact ha_sin.trans hSaτ
  have hSτ_pos : 0 < Real.sin (Real.pi * τ / 2) := lt_of_lt_of_le ha hSτ_ge
  have hR_ge : Real.sqrt c₁ * Real.sqrt s ≤
      Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) := by
    rw [← Real.sqrt_mul hc₁.le s]
    exact Real.sqrt_le_sqrt (sin_sq_sub_sin_sq_ge ha hab hb hκ hs)
  have hR_pos := sqrt_sin_sq_sub_pos ⟨hκ₀, hκ₁⟩ hτ
  have hreg_abs : |regionAngleBound τ κ| ≤ 1 := by
    rw [regionAngleBound_def, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have harc := abs_le.2
      ⟨Real.neg_pi_div_two_le_arcsin (Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2)),
       Real.arcsin_le_pi_div_two (Real.sin (Real.pi * κ / 2) / Real.sin (Real.pi * τ / 2))⟩
    exact (mul_le_mul_of_nonneg_left harc (by positivity)).trans_eq (by field_simp [hpi.ne'])
  have hone_le_inv : 1 ≤ (Real.sqrt s)⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.2 hs.1)).2 (Real.sqrt_le_one.2 hs.2.le)
  have hnum_abs : |(1 - κ) * (Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * τ / 2) -
      (1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * τ / 2))| ≤ 2 := by
    have h1κ : |1 - κ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h1s : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [abs_mul]
    calc
      |1 - κ| * |Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * τ / 2) -
          (1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * τ / 2)|
        ≤ 1 * (|Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * τ / 2)| +
            |(1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * τ / 2)|) := by
          gcongr; exact abs_sub _ _
      _ ≤ 1 * (1 * 1 + 1 * 1 * 1) := by
          simp only [abs_mul]
          gcongr <;> first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
      _ = 2 := by norm_num
  have hden_ge : a * Real.sqrt c₁ * Real.sqrt s ≤
      Real.sin (Real.pi * τ / 2) *
        Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) := by
    rw [show a * Real.sqrt c₁ * Real.sqrt s = a * (Real.sqrt c₁ * Real.sqrt s) by ring]
    exact mul_le_mul hSτ_ge hR_ge (by positivity) hSτ_pos.le
  have hterm2 :
      |(1 - κ) * (Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * τ / 2) -
          (1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * τ / 2)) /
        (Real.sin (Real.pi * τ / 2) *
          Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))| ≤
      (2 / (a * Real.sqrt c₁)) * (Real.sqrt s)⁻¹ := by
    rw [abs_div, abs_of_pos (mul_pos hSτ_pos hR_pos)]
    have hden_pos : 0 < a * Real.sqrt c₁ * Real.sqrt s :=
      mul_pos (mul_pos ha (Real.sqrt_pos.2 hc₁)) (Real.sqrt_pos.2 hs.1)
    exact (div_le_div₀ (by positivity) hnum_abs hden_pos hden_ge).trans_eq (by ring)
  rw [Real.norm_eq_abs]
  calc
    |scaledIntegrandDerivKappa κ s|
      ≤ |-regionAngleBound τ κ| +
          |(1 - κ) * (Real.cos (Real.pi * κ / 2) * Real.sin (Real.pi * τ / 2) -
              (1 - s) * Real.sin (Real.pi * κ / 2) * Real.cos (Real.pi * τ / 2)) /
            (Real.sin (Real.pi * τ / 2) *
              Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))| :=
        abs_add_le _ _
    _ ≤ 1 + (2 / (a * Real.sqrt c₁)) * (Real.sqrt s)⁻¹ := by
        rw [abs_neg]; exact add_le_add hreg_abs hterm2
    _ ≤ (Real.sqrt s)⁻¹ + (2 / (a * Real.sqrt c₁)) * (Real.sqrt s)⁻¹ := by linarith
    _ = (1 + 2 / (a * Real.sqrt c₁)) * (Real.sqrt s)⁻¹ := by ring

private lemma continuousOn_regionAngleBound_comp {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ContinuousOn (fun s => regionAngleBound (κ + (1 - κ) * s) κ) (Set.Icc 0 1) := by
  refine ContinuousOn.mul continuousOn_const
    (Real.continuous_arcsin.comp_continuousOn
      (ContinuousOn.div continuousOn_const
        (Real.continuous_sin.comp (by fun_prop)).continuousOn fun s hs => ?_))
  exact (sin_pi_div_two_pos (by nlinarith [hκ.1, hκ.2, hs.1])
    (by nlinarith [hκ.2, hs.2])).ne'

private lemma continuousOn_scaledIntegrandDerivKappa {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ContinuousOn (scaledIntegrandDerivKappa κ) (Set.Ioo 0 1) := by
  have hreg : ContinuousOn (fun s => -regionAngleBound (κ + (1 - κ) * s) κ) (Set.Ioo 0 1) :=
    (continuousOn_regionAngleBound_comp hκ).neg.mono Ioo_subset_Icc_self
  refine hreg.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_)
  have hτ : κ + (1 - κ) * s ∈ Set.Ioo κ 1 := tau_mem_Ioo hκ hs
  have hSτ : 0 < Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  exact mul_ne_zero hSτ.ne' (sqrt_sin_sq_sub_pos hκ hτ).ne'

private lemma integral_boundaryAuxDerivS {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1)
    (hint : IntervalIntegrable (boundaryAuxDerivS κ) volume 0 1) :
    ∫ s in (0 : ℝ)..1, boundaryAuxDerivS κ s = -1 := by
  have hcont : ContinuousOn (boundaryAux κ) (Set.Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul (continuousOn_regionAngleBound_comp hκ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun s hs => hasDerivAt_boundaryAux hκ hs) hint]
  have hSκ : Real.sin (Real.pi * κ / 2) ≠ 0 := (sin_pi_div_two_pos hκ.1 hκ.2.le).ne'
  simp [boundaryAux, regionAngleBound_self hSκ]

private lemma intervalIntegrable_kernelIntegrand_comp {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    IntervalIntegrable (fun s => kernelIntegrand κ (κ + (1 - κ) * s)) volume 0 1 := by
  set a := κ / 2
  set b := (κ + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith [hκ.1]
  have hab : a < b := by dsimp [a, b]; linarith [hκ.1, hκ.2]
  have hb : b < 1 := by dsimp [b]; linarith [hκ.2]
  have hκab : κ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [hκ.1], by dsimp [b]; linarith [hκ.2]⟩
  set c₁ := Real.pi * a * (1 - b) ^ 2 / 4
  set C := (Real.sqrt c₁)⁻¹
  have hbound : Integrable (fun s => C * (Real.sqrt s)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_inv_sqrt.const_mul C)).congr_set_ae Ioo_ae_eq_Ioc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine Integrable.mono' hbound ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioo
    have hR := sqrt_sin_sq_sub_pos hκ (tau_mem_Ioo hκ hs)
    exact ((Continuous.sqrt (by fun_prop)).continuousAt.continuousWithinAt).inv₀ hR.ne'
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    have hc₁ : 0 < c₁ := by positivity
    have hR_ge : Real.sqrt c₁ * Real.sqrt s ≤
        Real.sqrt
          (Real.sin (Real.pi * (κ + (1 - κ) * s) / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) := by
      rw [← Real.sqrt_mul hc₁.le s]
      exact Real.sqrt_le_sqrt (sin_sq_sub_sin_sq_ge ha hab hb hκab hs)
    have hpos : 0 < Real.sqrt c₁ * Real.sqrt s :=
      mul_pos (Real.sqrt_pos.2 hc₁) (Real.sqrt_pos.2 hs.1)
    rw [Real.norm_eq_abs, kernelIntegrand, abs_of_nonneg (by positivity)]
    exact (inv_anti₀ hpos hR_ge).trans_eq (by ring)

/-- Interval integrability of the Leibniz kernel
`τ ↦ (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹` on `[κ, 1]`
for `κ ∈ (0, 1)`. -/
theorem intervalIntegrable_inv_sqrt_sin_sq_sub {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    IntervalIntegrable
      (fun τ => (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹)
      volume κ 1 := by
  have h1κ : 1 - κ ≠ 0 := sub_ne_zero.2 hκ.2.ne'
  have h1 : IntervalIntegrable (fun u => kernelIntegrand κ (u + κ)) volume 0 (1 - κ) := by
    have hmp := (IntervalIntegrable.comp_mul_left_iff (f := fun u => kernelIntegrand κ (u + κ))
      (a := 0) (b := 1 - κ) h1κ (by simp) (by simp)).mp
    simp only [zero_div, div_self h1κ] at hmp
    refine hmp ((intervalIntegrable_kernelIntegrand_comp hκ).congr_ae ?_)
    exact Eventually.of_forall fun s => by ring_nf
  have h2 := (IntervalIntegrable.comp_add_right_iff (f := kernelIntegrand κ)
    (a := 0) (b := 1 - κ) (c := κ) (by simp)).mp h1
  rw [zero_add, sub_add_cancel] at h2
  exact h2

/-- Leibniz integral derivative of `areaMetric` on `(0, 1)`. -/
theorem hasDerivAt_areaMetric {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    HasDerivAt areaMetric
      (Real.cos (Real.pi * κ / 2) *
        ∫ τ in κ..1,
          (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹)
      κ := by
  set a := κ / 2
  set b := (κ + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith [hκ.1]
  have hab : a < b := by dsimp [a, b]; linarith [hκ.1, hκ.2]
  have hb : b < 1 := by dsimp [b]; linarith [hκ.2]
  have hκab : κ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith [hκ.1], by dsimp [b]; linarith [hκ.2]⟩
  set C := 1 + 2 / (a * Real.sqrt (Real.pi * a * (1 - b) ^ 2 / 4))
  have hdom :
      Integrable (scaledIntegrandDerivKappa κ) (volume.restrict (Ι (0 : ℝ) 1)) ∧
        HasDerivAt (fun x => ∫ s, scaledIntegrand x s ∂(volume.restrict (Ι (0 : ℝ) 1)))
          (∫ s, scaledIntegrandDerivKappa κ s ∂(volume.restrict (Ι (0 : ℝ) 1))) κ := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun s => C * (Real.sqrt s)⁻¹) (Ioo_mem_nhds hκab.1 hκab.2)
      ?_ ?_ ?_ ?_ ?_ ?_
    · refine eventually_of_mem (Ioo_mem_nhds hκab.1 hκab.2) fun x hx => ?_
      have hx₀₁ : x ∈ Set.Ioo 0 1 := ⟨lt_trans ha hx.1, lt_trans hx.2 hb⟩
      rw [uIoc_of_le zero_le_one]
      exact (continuousOn_const.mul
        (continuousOn_regionAngleBound_comp hx₀₁)).aestronglyMeasurable measurableSet_Icc
        |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · rw [uIoc_of_le zero_le_one]
      exact (continuousOn_const.mul
        (continuousOn_regionAngleBound_comp hκ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      exact (continuousOn_scaledIntegrandDerivKappa hκ).aestronglyMeasurable measurableSet_Ioo
    · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs x hx =>
        norm_scaledIntegrandDerivKappa_le ha hab hb hx hs
    · rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_inv_sqrt.const_mul C)
    · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs x hx =>
        hasDerivAt_scaledIntegrand ⟨lt_trans ha hx.1, lt_trans hx.2 hb⟩ hs
  have hderiv_scaled :
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, scaledIntegrand x s)
        (∫ s in (0 : ℝ)..1, scaledIntegrandDerivKappa κ s) κ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, uIoc_of_le zero_le_one] using hdom.2
  have hderiv_int :
      HasDerivAt (fun x => ∫ τ in x..1, regionAngleBound τ x)
        (∫ s in (0 : ℝ)..1, scaledIntegrandDerivKappa κ s) κ := by
    refine hderiv_scaled.congr_of_eventuallyEq ?_
    refine eventually_of_mem (Ioo_mem_nhds hκab.1 hκab.2) fun x hx => ?_
    have hsub := intervalIntegral.smul_integral_comp_add_mul
      (fun τ => regionAngleBound τ x) (1 - x) x (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul,
      ← intervalIntegral.integral_const_mul] at hsub
    exact hsub.symm
  have hk_int : IntervalIntegrable
      (fun s => (1 - κ) * Real.cos (Real.pi * κ / 2) * kernelIntegrand κ (κ + (1 - κ) * s))
      volume 0 1 := by
    simpa only [mul_assoc] using
      (intervalIntegrable_kernelIntegrand_comp hκ).const_mul ((1 - κ) * Real.cos (Real.pi * κ / 2))
  have hdg_int : IntervalIntegrable (scaledIntegrandDerivKappa κ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
      ← uIoc_of_le zero_le_one]
    exact hdom.1
  have hdh_int : IntervalIntegrable (boundaryAuxDerivS κ) volume 0 1 := by
    refine (hdg_int.sub hk_int).congr_ae ?_
    rw [EventuallyEq, uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
      linarith [scaledIntegrandDerivKappa_eq hκ hs]
  have hint_eq : ∫ s in (0 : ℝ)..1, scaledIntegrandDerivKappa κ s =
      -1 + Real.cos (Real.pi * κ / 2) * ∫ τ in κ..1, kernelIntegrand κ τ := by
    have hae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
        scaledIntegrandDerivKappa κ s =
          boundaryAuxDerivS κ s +
            (1 - κ) * Real.cos (Real.pi * κ / 2) * kernelIntegrand κ (κ + (1 - κ) * s) := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
        ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        scaledIntegrandDerivKappa_eq hκ hs
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hdh_int hk_int,
      integral_boundaryAuxDerivS hκ hdh_int]
    congr 1
    have hsub := intervalIntegral.smul_integral_comp_add_mul
      (kernelIntegrand κ) (1 - κ) κ (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hsub
    have hpull : (fun s => (1 - κ) * Real.cos (Real.pi * κ / 2) *
        kernelIntegrand κ (κ + (1 - κ) * s)) =
        fun s => Real.cos (Real.pi * κ / 2) * ((1 - κ) * kernelIntegrand κ (κ + (1 - κ) * s)) := by
      ext s; ring
    rw [hpull, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_const_mul, hsub]
  refine ((hasDerivAt_id κ).add hderiv_int).congr_deriv ?_
  rw [hint_eq]
  simp_rw [kernelIntegrand]
  ring

/-- Strict positivity of the Leibniz kernel integral on `[κ, 1]` for `κ ∈ (0, 1)`. -/
theorem integral_inv_sqrt_sin_sq_sub_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    0 < ∫ τ in κ..1,
      (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹ := by
  have hCκ : 0 < Real.cos (Real.pi * κ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hκ.1], by nlinarith [Real.pi_pos, hκ.2]⟩
  have hmono : (1 - κ) * (Real.cos (Real.pi * κ / 2))⁻¹ ≤
      ∫ τ in κ..1,
        (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹ := by
    have hconst : (1 - κ) * (Real.cos (Real.pi * κ / 2))⁻¹ =
        ∫ _ in κ..1, (Real.cos (Real.pi * κ / 2))⁻¹ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hκ.2.le intervalIntegrable_const
      (intervalIntegrable_inv_sqrt_sin_sq_sub hκ) fun τ hτ => ?_
    have hR_pos := sqrt_sin_sq_sub_pos hκ hτ
    have hR_le : Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) ≤
        Real.cos (Real.pi * κ / 2) := by
      have hsq : Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2 ≤
          Real.cos (Real.pi * κ / 2) ^ 2 := by
        have h1 : Real.sin (Real.pi * τ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        linarith [Real.sin_sq_add_cos_sq (Real.pi * κ / 2)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hCκ.le)
    exact inv_anti₀ hR_pos hR_le
  exact lt_of_lt_of_le (mul_pos (sub_pos.2 hκ.2) (inv_pos.2 hCκ)) hmono

/-- On `(0, 1)`, the derivative of `areaMetric` is strictly positive. -/
theorem deriv_areaMetric_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    0 < deriv areaMetric κ := by
  rw [(hasDerivAt_areaMetric hκ).deriv]
  have hCκ : 0 < Real.cos (Real.pi * κ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hκ.1], by nlinarith [Real.pi_pos, hκ.2]⟩
  exact mul_pos hCκ (integral_inv_sqrt_sin_sq_sub_pos hκ)

/-- `areaMetric` is continuous on `(0, 1]`. -/
theorem continuousOn_areaMetric : ContinuousOn areaMetric (Set.Ioc 0 1) := by
  intro κ hκ
  rcases eq_or_lt_of_le hκ.2 with rfl | hκ₁
  · rw [ContinuousWithinAt, areaMetric_one]
    have hle : ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ≤ areaMetric x := by
      intro x hx
      rw [areaMetric_def]
      have hint : 0 ≤ ∫ τ in x..1, regionAngleBound τ x :=
        intervalIntegral.integral_nonneg hx.2 fun τ hτ =>
          le_trans hx.1.le (regionAngleBound_mem_Icc hx hτ).1
      linarith
    have hge : ∀ x ∈ Set.Ioc (0 : ℝ) 1, areaMetric x ≤ 1 := by
      intro x hx
      rw [areaMetric_def]
      have hint : ∫ τ in x..1, regionAngleBound τ x ≤ 1 - x := by
        calc
          ∫ τ in x..1, regionAngleBound τ x ≤ ∫ _ in x..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hx.2
              ((continuousOn_regionAngleBound_Icc hx).intervalIntegrable_of_Icc hx.2)
              intervalIntegrable_const fun τ hτ => (regionAngleBound_mem_Icc hx hτ).2
          _ = 1 - x := by simp
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' continuousWithinAt_id.tendsto
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using hle x hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using hge x hx
  · exact (hasDerivAt_areaMetric ⟨hκ.1, hκ₁⟩).differentiableAt.continuousAt.continuousWithinAt

/-- `areaMetric` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_areaMetric : StrictMonoOn areaMetric (Set.Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) continuousOn_areaMetric fun κ hκ => ?_
  rw [interior_Ioc] at hκ
  exact deriv_areaMetric_pos hκ

/-- `areaPercent` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_areaPercent : StrictMonoOn areaPercent (Set.Ioc 0 1) :=
  fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (strictMonoOn_areaMetric hx hy hxy) (by norm_num)

/-- Right-hand limit of `areaMetric` at `0⁺` equals `0`. -/
theorem tendsto_areaMetric_nhdsWithin_zero :
    Filter.Tendsto areaMetric (𝓝[>] 0) (𝓝 0) := by
  have hzero : Filter.Tendsto (fun κ : ℝ => κ + ∫ τ in κ..1, regionAngleBound τ κ)
      (𝓝[>] 0) (𝓝 (0 + 0)) := by
    refine Filter.Tendsto.add continuousWithinAt_id.tendsto ?_
    have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        ∫ τ in κ..1, regionAngleBound τ κ =
          ∫ τ in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc κ 1)
            (fun t => regionAngleBound t κ) τ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
      have hind : ∫ τ in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc κ 1)
          (fun t => regionAngleBound t κ) τ =
          ∫ τ in Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc κ 1, regionAngleBound τ κ :=
        MeasureTheory.setIntegral_indicator measurableSet_Ioc
      rw [intervalIntegral.integral_of_le hκ.2.le, hind,
        Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_left hκ.1.le)]
    rw [tendsto_congr' hev]
    have hdom : Filter.Tendsto
        (fun κ : ℝ => ∫ τ in Set.Ioc (0 : ℝ) 1,
          Set.indicator (Set.Ioc κ 1) (fun t => regionAngleBound t κ) τ)
        (𝓝[>] 0) (𝓝 (∫ _ in Set.Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ _
        have hcont : ContinuousOn (fun t => regionAngleBound t κ) (Set.Ioc 0 1) := by
          refine ContinuousOn.mul continuousOn_const
            (Real.continuous_arcsin.comp_continuousOn
              (ContinuousOn.div continuousOn_const
                (Real.continuous_sin.comp (by fun_prop)).continuousOn fun t ht => ?_))
          exact (sin_pi_div_two_pos ht.1 ht.2).ne'
        exact (hcont.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t _ => ?_
        by_cases ht : t ∈ Set.Ioc κ 1
        · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
          have hb := regionAngleBound_mem_Icc (Ioo_subset_Ioc_self hκ) ⟨ht.1.le, ht.2⟩
          exact abs_le.2 ⟨by linarith [hκ.1, hb.1], hb.2⟩
        · simp [Set.indicator_of_notMem ht]
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have hev_t : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
            Set.indicator (Set.Ioc κ 1) (fun u => regionAngleBound u κ) t =
              regionAngleBound t κ := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with κ hκ
          have hmem : t ∈ Set.Ioc κ 1 := ⟨hκ.2, ht.2⟩
          rw [Set.indicator_of_mem hmem]
        rw [tendsto_congr' hev_t]
        have hcont_k : Continuous (fun κ => regionAngleBound t κ) :=
          continuous_const.mul (Real.continuous_arcsin.comp
            ((Real.continuous_sin.comp (by fun_prop)).div_const _))
        have h0 : regionAngleBound t 0 = 0 := by simp [regionAngleBound_def]
        simpa [h0] using (hcont_k.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using hdom
  change Filter.Tendsto (fun κ => areaMetric κ) (𝓝[>] 0) (𝓝 0)
  simp_rw [areaMetric_def]
  simpa using hzero

end Papers.arxiv_2307_16178

end
