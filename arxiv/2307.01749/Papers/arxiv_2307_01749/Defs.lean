module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Beck, David Lannes, Lisl Weynans,
   "A numerical method for wave-structure interactions in the Boussinesq regime",
   arXiv:2307.01749, https://arxiv.org/abs/2307.01749. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Wave-Structure Interactions in the Boussinesq Regime

Core domains, trace/jump/average operators, shallow-water momentum flux, wetted-surface
kinematics, dispersive pressure term, and Appendix A.1 hydrodynamic coefficients for the
one-dimensional Boussinesq-Abbott wave-structure interaction model of Beck, Lannes, and Weynans.

## Main declarations

- `exteriorLeft`, `exteriorRight`, `exteriorDomain`, `interiorDomain`: decomposition of `ℝ` into
  `(-∞, -ℓ)`, `(ℓ, ∞)`, and `(-ℓ, ℓ)`.
- `tracePlus`, `traceMinus`, `jump`, `avg`, `jumpPair`, `avgPair`: contact-point trace, jump,
  and average operators at `x = ±ℓ`.
- `waterDepth`, `swFlux`, `swFlux_eq_paper_form`: water depth `h = 1 + ε ζ` and shallow-water
  momentum flux `f_sw`.
- `wettedSurface`, `interior_discharge_of_mass_conservation`: interior horizontal discharge
  `q(t, x) = -x δ'(t) + ⟨q_i⟩(t)` and transmission conditions `⟨q⟩ = ⟨q_i⟩`, `⟦q⟧ = -2 ℓ δ'`.
- `objectMass`, `alphaCoeff`, `betaCoeff`, `tauKappaSq`: Appendix A.1 integral coefficients,
  their positivity, and the derivative of `alphaCoeff`.
- `dispersiveTerm`, `dispersiveTerm_trace`: the dispersive pressure term `G` and its contact-point
  traces at `x = ±ℓ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_01749

open MeasureTheory Set

/-! ### Domains and Contact-Point Operators (Section 1.3) -/

/-- Left connected component `E_- = (-∞, -ℓ)` of the exterior fluid domain. -/
def exteriorLeft (ℓ : ℝ) : Set ℝ := Set.Iio (-ℓ)

/-- Right connected component `E_+ = (ℓ, ∞)` of the exterior fluid domain. -/
def exteriorRight (ℓ : ℝ) : Set ℝ := Set.Ioi ℓ

/-- Exterior fluid domain `E = (-∞, -ℓ) ∪ (ℓ, ∞)` where the water surface is free. -/
def exteriorDomain (ℓ : ℝ) : Set ℝ := exteriorLeft ℓ ∪ exteriorRight ℓ

/-- Interior domain `I = (-ℓ, ℓ)` located underneath the partially immersed object. -/
def interiorDomain (ℓ : ℝ) : Set ℝ := Set.Ioo (-ℓ) ℓ

theorem exteriorLeft_def (ℓ : ℝ) : exteriorLeft ℓ = Set.Iio (-ℓ) := by rfl

theorem exteriorRight_def (ℓ : ℝ) : exteriorRight ℓ = Set.Ioi ℓ := by rfl

theorem exteriorDomain_def (ℓ : ℝ) :
    exteriorDomain ℓ = exteriorLeft ℓ ∪ exteriorRight ℓ := by rfl

theorem interiorDomain_def (ℓ : ℝ) : interiorDomain ℓ = Set.Ioo (-ℓ) ℓ := by rfl

@[simp]
theorem mem_exteriorLeft {ℓ x : ℝ} : x ∈ exteriorLeft ℓ ↔ x < -ℓ := by rfl

@[simp]
theorem mem_exteriorRight {ℓ x : ℝ} : x ∈ exteriorRight ℓ ↔ ℓ < x := by rfl

@[simp]
theorem mem_exteriorDomain {ℓ x : ℝ} : x ∈ exteriorDomain ℓ ↔ x < -ℓ ∨ ℓ < x := by rfl

@[simp]
theorem mem_interiorDomain {ℓ x : ℝ} : x ∈ interiorDomain ℓ ↔ -ℓ < x ∧ x < ℓ := by rfl

/-- Right contact-point trace `f_+ = f(ℓ)`. -/
def tracePlus (ℓ : ℝ) (f : ℝ → ℝ) : ℝ := f ℓ

/-- Left contact-point trace `f_- = f(-ℓ)`. -/
def traceMinus (ℓ : ℝ) (f : ℝ → ℝ) : ℝ := f (-ℓ)

/-- Jump across the floating object `⟦f⟧ = f(ℓ) - f(-ℓ)`. -/
def jump (ℓ : ℝ) (f : ℝ → ℝ) : ℝ := f ℓ - f (-ℓ)

/-- Average across the floating object `⟨f⟩ = (f(ℓ) + f(-ℓ)) / 2`. -/
def avg (ℓ : ℝ) (f : ℝ → ℝ) : ℝ := (f ℓ + f (-ℓ)) / 2

/-- Algebraic jump `⟦(a, b)⟧ = a - b` of a pair `(f_+, f_-)` of contact-point values. -/
def jumpPair (a b : ℝ) : ℝ := a - b

/-- Algebraic average `⟨(a, b)⟩ = (a + b) / 2` of a pair `(f_+, f_-)` of contact-point values. -/
def avgPair (a b : ℝ) : ℝ := (a + b) / 2

@[simp]
theorem tracePlus_apply (ℓ : ℝ) (f : ℝ → ℝ) : tracePlus ℓ f = f ℓ := by rfl

@[simp]
theorem traceMinus_apply (ℓ : ℝ) (f : ℝ → ℝ) : traceMinus ℓ f = f (-ℓ) := by rfl

@[simp]
theorem jump_apply (ℓ : ℝ) (f : ℝ → ℝ) : jump ℓ f = f ℓ - f (-ℓ) := by rfl

@[simp]
theorem avg_apply (ℓ : ℝ) (f : ℝ → ℝ) : avg ℓ f = (f ℓ + f (-ℓ)) / 2 := by rfl

@[simp]
theorem jumpPair_apply (a b : ℝ) : jumpPair a b = a - b := by rfl

@[simp]
theorem avgPair_apply (a b : ℝ) : avgPair a b = (a + b) / 2 := by rfl

theorem tracePlus_eq_avg_add_half_jump (ℓ : ℝ) (f : ℝ → ℝ) :
    tracePlus ℓ f = avg ℓ f + jump ℓ f / 2 := by
  simp [tracePlus_apply, avg_apply, jump_apply]
  ring

theorem traceMinus_eq_avg_sub_half_jump (ℓ : ℝ) (f : ℝ → ℝ) :
    traceMinus ℓ f = avg ℓ f - jump ℓ f / 2 := by
  simp [traceMinus_apply, avg_apply, jump_apply]
  ring

/-- Recovery of `f(±ℓ)` from `⟨f⟩ = f₀` and `⟦f⟧ = 2 g₀`. -/
theorem trace_eq_of_avg_jump {ℓ f₀ g₀ : ℝ} {f : ℝ → ℝ}
    (havg : avg ℓ f = f₀) (hjump : jump ℓ f = 2 * g₀) :
    f ℓ = f₀ + g₀ ∧ f (-ℓ) = f₀ - g₀ := by
  simp only [avg_apply, jump_apply] at havg hjump
  constructor <;> linarith

/-! ### Water Depth and Shallow-Water Momentum Flux (Section 1.3, eq. (1.1)) -/

/-- Dimensionless water depth `h = 1 + ε ζ`. -/
def waterDepth (ε ζ : ℝ) : ℝ := 1 + ε * ζ

/-- Shallow-water momentum flux `f_sw(ε, ζ, q) = ζ + ε (ζ² / 2 + q² / (1 + ε ζ))`,
which agrees with `ε q² / h + (h² - 1) / (2 ε)` for `ε ≠ 0` and extends smoothly to `ε = 0`. -/
def swFlux (ε ζ q : ℝ) : ℝ :=
  ζ + ε * (ζ ^ 2 / 2 + q ^ 2 / waterDepth ε ζ)

@[simp]
theorem waterDepth_apply (ε ζ : ℝ) : waterDepth ε ζ = 1 + ε * ζ := by rfl

@[simp]
theorem swFlux_apply (ε ζ q : ℝ) :
    swFlux ε ζ q = ζ + ε * (ζ ^ 2 / 2 + q ^ 2 / (1 + ε * ζ)) := by rfl

theorem swFlux_zero_eps (ζ q : ℝ) : swFlux 0 ζ q = ζ := by
  simp [swFlux_apply]

/-- Equivalence with the paper's formula `f_sw = ε q² / h + (h² - 1) / (2 ε)` (eq. `defmfsw`)
whenever `ε ≠ 0`. -/
theorem swFlux_eq_paper_form {ε : ℝ} (hε : ε ≠ 0) (ζ q : ℝ) :
    swFlux ε ζ q = ε * (q ^ 2 / waterDepth ε ζ) + (waterDepth ε ζ ^ 2 - 1) / (2 * ε) := by
  simp only [swFlux_apply, waterDepth_apply]
  field_simp [hε]
  ring

/-! ### Interior Kinematics and Discharge Transmission Conditions (Section 2.1) -/

/-- Parametrization `ζ_w(t, x) = δ(t) + (h_eq(x) - 1) / ε` of the wetted bottom of the object. -/
def wettedSurface (ε : ℝ) (h_eq δ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  δ t + (h_eq x - 1) / ε

theorem wettedSurface_def (ε : ℝ) (h_eq δ : ℝ → ℝ) (t x : ℝ) :
    wettedSurface ε h_eq δ t x = δ t + (h_eq x - 1) / ε := by rfl

/-- Mass conservation `∂_t ζ + ∂_x q = 0` under the object (where `ζ = ζ_w` so `∂_t ζ = δ'`)
forces `q(t, x) = -x δ'(t) + ⟨q_i⟩(t)` on `[-ℓ, ℓ]`, where `⟨q_i⟩(t)` is the spatial average
of `q(t, ·)` over `[-ℓ, ℓ]`, and yields the transmission conditions `⟨q⟩ = ⟨q_i⟩` and
`⟦q⟧ = -2 ℓ δ'` (Section 2.1, eqs. `BCdischarge`, `transm2`). -/
theorem interior_discharge_of_mass_conservation
    {ℓ δ' : ℝ} (hℓ : 0 < ℓ) {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Icc (-ℓ) ℓ))
    (hq_deriv : ∀ x ∈ Set.Ioo (-ℓ) ℓ, HasDerivAt q (-δ') x) :
    let q_avg := (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, q x
    (∀ x ∈ Set.Icc (-ℓ) ℓ, q x = -x * δ' + q_avg) ∧
      avg ℓ q = q_avg ∧ jump ℓ q = -2 * ℓ * δ' := by
  intro q_avg
  have hq_eq_q0 : ∀ x ∈ Set.Icc (-ℓ) ℓ, q x = -x * δ' + q 0 := by
    intro x hx
    rcases le_total 0 x with h0x | hx0
    · have hsub : Set.Icc 0 x ⊆ Set.Icc (-ℓ) ℓ :=
        Set.Icc_subset_Icc (by linarith) hx.2
      have hsub_o : Set.Ioo 0 x ⊆ Set.Ioo (-ℓ) ℓ :=
        Set.Ioo_subset_Ioo (by linarith) hx.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0x
        (hq_cont.mono hsub) (fun y hy => hq_deriv y (hsub_o hy))
        (continuous_const.intervalIntegrable 0 x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
      linarith
    · have hsub : Set.Icc x 0 ⊆ Set.Icc (-ℓ) ℓ :=
        Set.Icc_subset_Icc hx.1 (by linarith)
      have hsub_o : Set.Ioo x 0 ⊆ Set.Ioo (-ℓ) ℓ :=
        Set.Ioo_subset_Ioo hx.1 (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
        (hq_cont.mono hsub) (fun y hy => hq_deriv y (hsub_o hy))
        (continuous_const.intervalIntegrable x 0)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hftc
      linarith
  have hint_eq : ∫ x in (-ℓ)..ℓ, q x = ∫ x in (-ℓ)..ℓ, (-x * δ' + q 0) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith : -ℓ ≤ ℓ)] at hx
    exact hq_eq_q0 x hx
  have hint_lin : ∫ x in (-ℓ)..ℓ, (-x * δ' + q 0) = 2 * ℓ * q 0 := by
    have h1 : IntervalIntegrable (fun x : ℝ => -x * δ') volume (-ℓ) ℓ :=
      (continuous_id.neg.mul continuous_const).intervalIntegrable (-ℓ) ℓ
    have h2 : IntervalIntegrable (fun _ : ℝ => q 0) volume (-ℓ) ℓ :=
      continuous_const.intervalIntegrable (-ℓ) ℓ
    rw [intervalIntegral.integral_add h1 h2]
    have hodd : ∫ x in (-ℓ)..ℓ, (-x * δ') = 0 := by
      have hsub : (fun x : ℝ => -x * δ') = (fun x => (-δ') * x) := by ext x; ring
      rw [hsub, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [hodd, zero_add, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hq0_eq : q_avg = q 0 := by
    dsimp only [q_avg]
    rw [hint_eq, hint_lin]
    have h2ℓ : (2 * ℓ : ℝ) ≠ 0 := by positivity
    field_simp [h2ℓ]
  have hformula : ∀ x ∈ Set.Icc (-ℓ) ℓ, q x = -x * δ' + q_avg := by
    intro x hx
    rw [hq0_eq]
    exact hq_eq_q0 x hx
  refine ⟨hformula, ?_, ?_⟩
  · simp only [avg_apply]
    rw [hformula ℓ ⟨by linarith, le_rfl⟩, hformula (-ℓ) ⟨le_rfl, by linarith⟩]
    ring
  · simp only [jump_apply]
    rw [hformula ℓ ⟨by linarith, le_rfl⟩, hformula (-ℓ) ⟨le_rfl, by linarith⟩]
    ring

/-! ### Appendix A.1 Integral Coefficients (`m`, `α`, `β`, `τ_κ²`) -/

/-- Dimensionless mass `m = (1 / (2 ℓ)) ∫_{-ℓ}^{ℓ} (1 - h_eq(x)) dx` via Archimedes' principle
(Appendix A.1). -/
def objectMass (ℓ : ℝ) (h_eq : ℝ → ℝ) : ℝ :=
  (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, (1 - h_eq x)

/-- Hydrodynamic inertia coefficient `α(s) = (1 / (2 ℓ)) ∫_{-ℓ}^{ℓ} (h_eq(x) + s)⁻¹ dx`
(Appendix A.1). -/
def alphaCoeff (ℓ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, (h_eq x + s)⁻¹

/-- Nonlinear kinetic coefficient `β(s) = (1 / (4 ℓ)) ∫_{-ℓ}^{ℓ} x² / (h_eq(x) + s)² dx`
(Appendix A.1). -/
def betaCoeff (ℓ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s) ^ 2

/-- Added-mass coefficient `τ_κ(s)² = 3 κ² m + (1 / (2 ℓ)) ∫_{-ℓ}^{ℓ} x² / (h_eq(x) + s) dx
+ κ² ⟨(h_eq + s)⁻¹⟩` (Appendix A.1). -/
def tauKappaSq (ℓ κ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 * κ ^ 2 * objectMass ℓ h_eq +
    (1 / (2 * ℓ)) * (∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s)) +
    κ ^ 2 * avg ℓ (fun x => (h_eq x + s)⁻¹)

theorem objectMass_def (ℓ : ℝ) (h_eq : ℝ → ℝ) :
    objectMass ℓ h_eq = (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, (1 - h_eq x) := by rfl

theorem alphaCoeff_def (ℓ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) :
    alphaCoeff ℓ h_eq s = (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, (h_eq x + s)⁻¹ := by rfl

theorem betaCoeff_def (ℓ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) :
    betaCoeff ℓ h_eq s =
      (1 / 2) * (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s) ^ 2 := by rfl

theorem tauKappaSq_def (ℓ κ : ℝ) (h_eq : ℝ → ℝ) (s : ℝ) :
    tauKappaSq ℓ κ h_eq s =
      3 * κ ^ 2 * objectMass ℓ h_eq +
        (1 / (2 * ℓ)) * (∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s)) +
        κ ^ 2 * avg ℓ (fun x => (h_eq x + s)⁻¹) := by rfl

/-- When `h_eq(x) ≤ 1` on `[-ℓ, ℓ]`, the Archimedes dimensionless mass `m` is nonnegative. -/
theorem objectMass_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) {h_eq : ℝ → ℝ}
    (hle : ∀ x ∈ Set.Icc (-ℓ) ℓ, h_eq x ≤ 1) :
    0 ≤ objectMass ℓ h_eq := by
  rw [objectMass_def]
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x hx
  linarith [hle x hx]

/-- Strict positivity of `α(s)` when `h_eq + s > 0` on `[-ℓ, ℓ]`. -/
theorem alphaCoeff_pos {ℓ s : ℝ} (hℓ : 0 < ℓ) {h_eq : ℝ → ℝ}
    (hcont : ContinuousOn h_eq (Set.Icc (-ℓ) ℓ))
    (hpos : ∀ x ∈ Set.Icc (-ℓ) ℓ, 0 < h_eq x + s) :
    0 < alphaCoeff ℓ h_eq s := by
  rw [alphaCoeff_def]
  apply mul_pos (by positivity)
  have hf_cont : ContinuousOn (fun x => (h_eq x + s)⁻¹) (Set.Icc (-ℓ) ℓ) :=
    (hcont.add continuousOn_const).inv₀ (fun x hx => ne_of_gt (hpos x hx))
  exact intervalIntegral.integral_pos (by linarith) hf_cont
    (fun x hx => le_of_lt (inv_pos.mpr (hpos x ⟨le_of_lt hx.1, hx.2⟩)))
    ⟨0, ⟨by linarith, by linarith⟩, inv_pos.mpr (hpos 0 ⟨by linarith, by linarith⟩)⟩

/-- Strict positivity of `β(s)` when `h_eq + s > 0` on `[-ℓ, ℓ]`. -/
theorem betaCoeff_pos {ℓ s : ℝ} (hℓ : 0 < ℓ) {h_eq : ℝ → ℝ}
    (hcont : ContinuousOn h_eq (Set.Icc (-ℓ) ℓ))
    (hpos : ∀ x ∈ Set.Icc (-ℓ) ℓ, 0 < h_eq x + s) :
    0 < betaCoeff ℓ h_eq s := by
  rw [betaCoeff_def]
  apply mul_pos (by positivity)
  have hf_cont : ContinuousOn (fun x => x ^ 2 / (h_eq x + s) ^ 2) (Set.Icc (-ℓ) ℓ) :=
    (continuousOn_id.pow 2).div ((hcont.add continuousOn_const).pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  refine intervalIntegral.integral_pos (by linarith) hf_cont ?_
    ⟨ℓ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · intro x _
    exact div_nonneg (sq_nonneg x) (sq_nonneg _)
  · exact div_pos (by positivity) (sq_pos_of_pos (hpos (ℓ / 2) ⟨by linarith, by linarith⟩))

/-- Strict positivity of `τ_κ(s)²` whenever `m ≥ 0` and `h_eq + s > 0` on `[-ℓ, ℓ]`. -/
theorem tauKappaSq_pos {ℓ κ s : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) {h_eq : ℝ → ℝ}
    (hcont : ContinuousOn h_eq (Set.Icc (-ℓ) ℓ))
    (hle : ∀ x ∈ Set.Icc (-ℓ) ℓ, h_eq x ≤ 1)
    (hpos : ∀ x ∈ Set.Icc (-ℓ) ℓ, 0 < h_eq x + s) :
    0 < tauKappaSq ℓ κ h_eq s := by
  rw [tauKappaSq_def]
  have hm : 0 ≤ objectMass ℓ h_eq := objectMass_nonneg hℓ hle
  have hterm1 : 0 ≤ 3 * κ ^ 2 * objectMass ℓ h_eq := by positivity
  have hf_cont : ContinuousOn (fun x => x ^ 2 / (h_eq x + s)) (Set.Icc (-ℓ) ℓ) :=
    (continuousOn_id.pow 2).div (hcont.add continuousOn_const)
      (fun x hx => ne_of_gt (hpos x hx))
  have hint_pos : 0 < ∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s) :=
    intervalIntegral.integral_pos (by linarith) hf_cont
      (fun x hx => div_nonneg (sq_nonneg x) (le_of_lt (hpos x ⟨le_of_lt hx.1, hx.2⟩)))
      ⟨ℓ / 2, ⟨by linarith, by linarith⟩,
        div_pos (by positivity) (hpos (ℓ / 2) ⟨by linarith, by linarith⟩)⟩
  have hterm2 : 0 < (1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, x ^ 2 / (h_eq x + s) := by positivity
  have havg_pos : 0 < avg ℓ (fun x => (h_eq x + s)⁻¹) := by
    simp only [avg_apply]
    have hp1 : 0 < (h_eq ℓ + s)⁻¹ := inv_pos.mpr (hpos ℓ ⟨by linarith, le_rfl⟩)
    have hp2 : 0 < (h_eq (-ℓ) + s)⁻¹ := inv_pos.mpr (hpos (-ℓ) ⟨le_rfl, by linarith⟩)
    linarith
  have hterm3 : 0 < κ ^ 2 * avg ℓ (fun x => (h_eq x + s)⁻¹) := by positivity
  exact add_pos (add_pos_of_nonneg_of_pos hterm1 hterm2) hterm3

/-- Explicit derivative `α'(s) = -(1 / (2 ℓ)) ∫_{-ℓ}^{ℓ} (h_eq(x) + s)⁻² dx` via differentiation
under the integral sign. -/
theorem hasDerivAt_alphaCoeff {ℓ s₀ : ℝ} (hℓ : 0 < ℓ) {h_eq : ℝ → ℝ}
    (hcont : ContinuousOn h_eq (Set.Icc (-ℓ) ℓ))
    (hpos : ∀ x ∈ Set.Icc (-ℓ) ℓ, 0 < h_eq x + s₀) :
    HasDerivAt (alphaCoeff ℓ h_eq)
      (-(1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, ((h_eq x + s₀) ^ 2)⁻¹) s₀ := by
  have hcomp : IsCompact (Set.Icc (-ℓ) ℓ) := isCompact_Icc
  have hne : (Set.Icc (-ℓ) ℓ).Nonempty := ⟨0, by linarith, by linarith⟩
  have hcont_s0 : ContinuousOn (fun x => h_eq x + s₀) (Set.Icc (-ℓ) ℓ) :=
    hcont.add continuousOn_const
  obtain ⟨x_min, hx_min, hmin⟩ := hcomp.exists_isMinOn hne hcont_s0
  set m₀ := h_eq x_min + s₀
  have hm₀ : 0 < m₀ := hpos x_min hx_min
  set r := m₀ / 2
  have hr : 0 < r := by positivity
  have hlow : ∀ s ∈ Metric.ball s₀ r, ∀ x ∈ Set.Icc (-ℓ) ℓ, r ≤ h_eq x + s := by
    intro s hs x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hxm : m₀ ≤ h_eq x + s₀ := hmin hx
    dsimp only [r, m₀] at *
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-ℓ) ℓ)
  have hF_meas : ∀ᶠ s in nhds s₀,
      AEStronglyMeasurable (fun x => (h_eq x + s)⁻¹) μ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
    have hc : ContinuousOn (fun x => (h_eq x + s)⁻¹) (Set.Icc (-ℓ) ℓ) := by
      refine ContinuousOn.inv₀ (hcont.add continuousOn_const) ?_
      intro x hx
      have hge := hlow s hs x hx
      linarith
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (fun x => (h_eq x + s₀)⁻¹) μ := by
    have hi : IntervalIntegrable (fun x => (h_eq x + s₀)⁻¹) volume (-ℓ) ℓ := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (hcont.add continuousOn_const).inv₀ (fun x hx => ne_of_gt (hpos x hx))
    exact hi.1
  have hF'_meas : AEStronglyMeasurable (fun x => -((h_eq x + s₀) ^ 2)⁻¹) μ := by
    have hc : ContinuousOn (fun x => -((h_eq x + s₀) ^ 2)⁻¹) (Set.Icc (-ℓ) ℓ) :=
      (((hcont.add continuousOn_const).pow 2).inv₀
        (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx)))).neg
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ r,
      ‖-((h_eq x + s) ^ 2)⁻¹‖ ≤ (r ^ 2)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    have hge : r ≤ h_eq x + s := hlow s hs x ⟨le_of_lt hx.1, hx.2⟩
    rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ (le_of_lt hr) hge 2)
  have hbound_int : Integrable (fun _ : ℝ => (r ^ 2)⁻¹) μ :=
    (continuous_const.intervalIntegrable (-ℓ) ℓ).1
  have hderiv_pt : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ r,
      HasDerivAt (fun t => (h_eq x + t)⁻¹) (-((h_eq x + s) ^ 2)⁻¹) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx s hs
    have hne0 : h_eq x + s ≠ 0 := by linarith [hlow s hs x ⟨le_of_lt hx.1, hx.2⟩]
    have hadd : HasDerivAt (fun t => h_eq x + t) 1 s :=
      (hasDerivAt_id s).const_add (h_eq x)
    have hinv := hadd.fun_inv hne0
    simpa [div_eq_mul_inv] using hinv
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hr) hF_meas hF_int hF'_meas hbound hbound_int hderiv_pt).2
  have hscaled := hint_deriv.const_mul (1 / (2 * ℓ))
  have hfun : (fun s => (1 / (2 * ℓ)) * ∫ x, (h_eq x + s)⁻¹ ∂μ) = alphaCoeff ℓ h_eq := by
    ext s
    rw [alphaCoeff_def, intervalIntegral.integral_of_le (by linarith)]
  rw [hfun] at hscaled
  have hderiv_val : (1 / (2 * ℓ)) * ∫ x, -((h_eq x + s₀) ^ 2)⁻¹ ∂μ =
      -(1 / (2 * ℓ)) * ∫ x in (-ℓ)..ℓ, ((h_eq x + s₀) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ),
      intervalIntegral.integral_neg]
    ring
  rw [hderiv_val] at hscaled
  exact hscaled

/-! ### Dispersive Pressure Term `G` (Section 2.1, eq. (2.5) and Section 2.2) -/

/-- The dispersive pressure term `G = ε q² / (2 h²) - κ² (∂_x ∂_t q) / h` (eq. `mathG`). -/
def dispersiveTerm (ε κ : ℝ) (ζ q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ε * (1 / 2) * (q t x ^ 2 / waterDepth ε (ζ t x) ^ 2) -
    κ ^ 2 * (1 / waterDepth ε (ζ t x)) * deriv (fun y => deriv (fun s => q s y) t) x

theorem dispersiveTerm_def (ε κ : ℝ) (ζ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    dispersiveTerm ε κ ζ q t x =
      ε * (1 / 2) * (q t x ^ 2 / (1 + ε * ζ t x) ^ 2) -
        κ ^ 2 * (1 / (1 + ε * ζ t x)) * deriv (fun y => deriv (fun s => q s y) t) x := by rfl

/-- Contact-point formula for `G` at `x = ±ℓ` (Section 2.2, L363): substituting
`∂_x ∂_t q = -∂_t² ζ` and `q(t, ±ℓ) = ∓ ℓ δ'(t) + ⟨q_i⟩(t)` gives
`G(t, ±ℓ) = (ε / 2) ((∓ ℓ δ' + ⟨q_i⟩) / (1 + ε ζ_±))² + κ² ζ_±'' / (1 + ε ζ_±)`. -/
theorem dispersiveTerm_trace {ε κ ℓ : ℝ} {ζ q : ℝ → ℝ → ℝ}
    {t q_i δ' ζ_dd : ℝ} {sign : ℝ}
    (hq_bc : q t (sign * ℓ) = -sign * ℓ * δ' + q_i)
    (hcross : deriv (fun y => deriv (fun s => q s y) t) (sign * ℓ) = -ζ_dd) :
    dispersiveTerm ε κ ζ q t (sign * ℓ) =
      ε * (1 / 2) * ((-sign * ℓ * δ' + q_i) / waterDepth ε (ζ t (sign * ℓ))) ^ 2 +
        κ ^ 2 * (1 / waterDepth ε (ζ t (sign * ℓ))) * ζ_dd := by
  rw [dispersiveTerm_def, hq_bc, hcross]
  simp only [waterDepth_apply, div_pow]
  ring

end Papers.arxiv_2307_01749
