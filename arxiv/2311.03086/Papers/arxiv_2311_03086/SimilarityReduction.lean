module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2311_03086.Bounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Similarity Reduction, ODE/Integral Equivalence, and Cylindrical Stefan PDE

Formalizes Section 1 (`e1`–`e7`) and Section 2 (`e16`–`e31`) of `BoBrKhNa-ArXiv-6-11-23.tex`
(`arXiv:2311.03086v1`):

1. Differentiation (`HasDerivAt` and `HasDerivWithinAt`) for `E1`, `F1`, `E2`, `F2`, together with
   the integral profiles `liquidProfile` and `solidProfile`.
2. Bidirectional equivalence between the nonlinear ODE boundary-value system (`e18`–`e23`) and
   the integral equation system (`e25`), (`e26`), (`e31`) (`integral_implies_ode` and
   `ode_implies_integral`).
3. Verification of the cylindrical two-phase Stefan PDE (`e1`–`e7`) under the similarity transform
   (`e16`–`e17`) (`similarity_solves_stefan_pde`, `similarity_solves_stefan_pde_of_physical`) and
   its converse within the similarity class (`similarity_ode_of_stefan_pde`,
   `similarity_integral_of_stefan_pde`).
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped Topology

section IntegralProfilesAndDerivatives

/-- Integral-operator liquid profile `D^* (F₁(0, α₀, f₁) - F₁(0, η, f₁))` (`e25`). -/
noncomputable def liquidProfile (tc : ThermalConstants) (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ : ℝ → ℝ) (η : ℝ) : ℝ :=
  tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀ η f₁)

theorem liquidProfile_def (tc : ThermalConstants) (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ : ℝ → ℝ) (η : ℝ) :
    liquidProfile tc L₁ N₁ α₀ f₁ η =
      tc.DStar * (F1 L₁ N₁ tc.a α₀ α₀ f₁ - F1 L₁ N₁ tc.a α₀ η f₁) := by
  unfold liquidProfile; rfl

@[simp]
theorem liquidProfile_self (tc : ThermalConstants) (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ : ℝ → ℝ) :
    liquidProfile tc L₁ N₁ α₀ f₁ α₀ = 0 := by
  rw [liquidProfile_def, sub_self, mul_zero]

/-- Integral-operator solid profile `-F₂(α₀, ξ, f₂) / F₂(α₀, +∞, f₂)` (`e26`). -/
noncomputable def solidProfile (tc : ThermalConstants) (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₂ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂

theorem solidProfile_def (tc : ThermalConstants) (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₂ : ℝ → ℝ) (ξ : ℝ) :
    solidProfile tc L₂ N₂ α₀ f₂ ξ =
      -F2 L₂ N₂ tc.a α₀ ξ f₂ / F2Inf L₂ N₂ tc.a α₀ f₂ := by
  unfold solidProfile; rfl

@[simp]
theorem solidProfile_self (tc : ThermalConstants) (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₂ : ℝ → ℝ) :
    solidProfile tc L₂ N₂ α₀ f₂ α₀ = 0 := by
  rw [solidProfile_def, F2_self, neg_zero, zero_div]

section KernelDerivatives

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {a α₀ : ℝ}

private theorem L1_pos_of_mem {f₁ : ℝ → ℝ} (hL : ∀ s ∈ Set.Ioc 0 α₀,
    c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 α₀) : 0 < L₁ f₁ s :=
  lt_of_lt_of_le (mul_pos c.L1m_pos (Real.rpow_pos_of_pos hs.1 _)) (hL s hs).1

private theorem L2_pos_of_mem (hα₀ : 0 < α₀) {f₂ : ℝ → ℝ} (hL : ∀ s ∈ Set.Ici α₀,
    c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    {s : ℝ} (hs : s ∈ Set.Ici α₀) : 0 < L₂ f₂ s :=
  lt_of_lt_of_le (mul_pos c.L2m_pos (Real.rpow_pos_of_pos (hα₀.trans_le hs) _)) (hL s hs).1

private theorem continuousOn_N1_div_L1 {f₁ : ℝ → ℝ}
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ)) :
    ContinuousOn (fun s => N₁ f₁ s / L₁ f₁ s) (Set.Ioc 0 α₀) :=
  hNcont.div hLcont fun _ hs => (L1_pos_of_mem hL hs).ne'

private theorem continuousOn_F1_integrand (a : ℝ) (hα₀ : 0 < α₀) {f₁ : ℝ → ℝ}
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν)) :
    ContinuousOn (fun s => E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)) (Set.Ioc 0 α₀) := by
  have hE := (continuousOn_E1 (a := a) hα₀ f₁ hLcont hNcont hL hN).mono Set.Ioc_subset_Icc_self
  exact hE.div (continuousOn_id.mul hLcont) fun s hs =>
    mul_ne_zero hs.1.ne' (L1_pos_of_mem hL hs).ne'

private theorem continuousOn_N2_div_L2 (hα₀ : 0 < α₀) {f₂ : ℝ → ℝ}
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β) :
    ContinuousOn (fun s => N₂ f₂ s / L₂ f₂ s) (Set.Ici α₀) :=
  hNcont.div hLcont fun _ hs => (L2_pos_of_mem hα₀ hL hs).ne'

private theorem continuousOn_F2_integrand (a : ℝ) (hα₀ : 0 < α₀) {f₂ : ℝ → ℝ}
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    ContinuousOn (fun s => E2 L₂ N₂ a α₀ s f₂ / (s * L₂ f₂ s)) (Set.Ici α₀) :=
  (continuousOn_E2 (a := a) hα₀ f₂ hLcont hNcont hL hN).div (continuousOn_id.mul hLcont)
    fun _ hs => mul_ne_zero (hα₀.trans_le hs).ne' (L2_pos_of_mem hα₀ hL hs).ne'

/-- Derivative of `η ↦ E1 L₁ N₁ a α₀ η f₁` on `(0, α₀)`. -/
theorem hasDerivAt_E1 (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη : η ∈ Set.Ioo 0 α₀) :
    HasDerivAt (fun s => E1 L₁ N₁ a α₀ s f₁)
      (-α₀ * a * (N₁ f₁ η / L₁ f₁ η) * E1 L₁ N₁ a α₀ η f₁) η := by
  have hint := intervalIntegrable_N1_div_L1 f₁ hLcont hNcont hL hN hη.1.le hη.2.le
  have hcont : ContinuousOn (fun s => N₁ f₁ s / L₁ f₁ s) (Set.Ioo 0 α₀) :=
    (continuousOn_N1_div_L1 hLcont hNcont hL).mono Set.Ioo_subset_Ioc_self
  have hderiv_int := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo η hη) (hcont.continuousAt (isOpen_Ioo.mem_nhds hη))
  refine ((hderiv_int.const_mul (-α₀ * a)).exp).congr_of_eventuallyEq
    (Eventually.of_forall fun s => E1_def L₁ N₁ a α₀ s f₁) |>.congr_deriv ?_
  rw [E1_def]; ring

/-- Derivative of `η ↦ F1 L₁ N₁ a α₀ η f₁` on `(0, α₀)`. -/
theorem hasDerivAt_F1 (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη : η ∈ Set.Ioo 0 α₀) :
    HasDerivAt (fun s => F1 L₁ N₁ a α₀ s f₁) (E1 L₁ N₁ a α₀ η f₁ / (η * L₁ f₁ η)) η := by
  have hint := intervalIntegrable_F1_integrand ha hα₀ f₁ hLcont hNcont hL hN hη.1.le hη.2.le
  have hcont := (continuousOn_F1_integrand a hα₀ hLcont hNcont hL hN).mono Set.Ioo_subset_Ioc_self
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo η hη) (hcont.continuousAt (isOpen_Ioo.mem_nhds hη))
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s => F1_def L₁ N₁ a α₀ s f₁)

/-- Left derivative of `η ↦ F1 L₁ N₁ a α₀ η f₁` at `α₀` within `(0, α₀]`. -/
theorem hasDerivWithinAt_F1 (ha : 0 < a) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν)) :
    HasDerivWithinAt (fun s => F1 L₁ N₁ a α₀ s f₁)
      (E1 L₁ N₁ a α₀ α₀ f₁ / (α₀ * L₁ f₁ α₀)) (Set.Ioc 0 α₀) α₀ := by
  have hint := intervalIntegrable_F1_integrand ha hα₀ f₁ hLcont hNcont hL hN hα₀.le le_rfl
  have hcont := continuousOn_F1_integrand a hα₀ hLcont hNcont hL hN
  have hnhds : 𝓝[Set.Ioc 0 α₀] α₀ = 𝓝[≤] α₀ := nhdsWithin_Ioc_eq_nhdsLE hα₀
  have hmeas : StronglyMeasurableAtFilter
      (fun s => E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)) (𝓝[≤] α₀) := by
    rw [← hnhds]
    exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc α₀
  have hcw : ContinuousWithinAt
      (fun s => E1 L₁ N₁ a α₀ s f₁ / (s * L₁ f₁ s)) (Set.Iic α₀) α₀ := by
    change Tendsto _ (𝓝[≤] α₀) _
    rw [← hnhds]
    exact (hcont α₀ (Set.right_mem_Ioc.2 hα₀)).tendsto
  have hderiv := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Set.Iic α₀) (t := Set.Iic α₀) hint hmeas hcw
  exact (hderiv.mono Set.Ioc_subset_Iic_self).congr
    (fun s _ => F1_def L₁ N₁ a α₀ s f₁) (F1_def L₁ N₁ a α₀ α₀ f₁)

/-- Derivative of `ξ ↦ E2 L₂ N₂ a α₀ ξ f₂` on `(α₀, +∞)`. -/
theorem hasDerivAt_E2 (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioi α₀) :
    HasDerivAt (fun s => E2 L₂ N₂ a α₀ s f₂)
      (-α₀ * a * (N₂ f₂ ξ / L₂ f₂ ξ) * E2 L₂ N₂ a α₀ ξ f₂) ξ := by
  have hint := intervalIntegrable_N2_div_L2 hα₀ f₂ hLcont hNcont hL hN hξ.le
  have hcont := (continuousOn_N2_div_L2 hα₀ hLcont hNcont hL).mono Set.Ioi_subset_Ici_self
  have hderiv_int := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi ξ hξ) (hcont.continuousAt (isOpen_Ioi.mem_nhds hξ))
  refine ((hderiv_int.const_mul (-α₀ * a)).exp).congr_of_eventuallyEq
    (Eventually.of_forall fun s => E2_def L₂ N₂ a α₀ s f₂) |>.congr_deriv ?_
  rw [E2_def]; ring

/-- Derivative of `ξ ↦ F2 L₂ N₂ a α₀ ξ f₂` on `(α₀, +∞)`. -/
theorem hasDerivAt_F2 (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioi α₀) :
    HasDerivAt (fun s => F2 L₂ N₂ a α₀ s f₂) (E2 L₂ N₂ a α₀ ξ f₂ / (ξ * L₂ f₂ ξ)) ξ := by
  have hint := intervalIntegrable_F2_integrand ha hα₀ f₂ hLcont hNcont hL hN hξ.le
  have hcont := (continuousOn_F2_integrand a hα₀ hLcont hNcont hL hN).mono Set.Ioi_subset_Ici_self
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi ξ hξ) (hcont.continuousAt (isOpen_Ioi.mem_nhds hξ))
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s => F2_def L₂ N₂ a α₀ s f₂)

/-- Right derivative of `ξ ↦ F2 L₂ N₂ a α₀ ξ f₂` at `α₀` within `[α₀, +∞)`. -/
theorem hasDerivWithinAt_F2 (ha : 0 < a) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    HasDerivWithinAt (fun s => F2 L₂ N₂ a α₀ s f₂) (1 / (α₀ * L₂ f₂ α₀)) (Set.Ici α₀) α₀ := by
  have hint := intervalIntegrable_F2_integrand ha hα₀ f₂ hLcont hNcont hL hN le_rfl
  have hcont := continuousOn_F2_integrand a hα₀ hLcont hNcont hL hN
  have hderiv := intervalIntegral.integral_hasDerivWithinAt_right
    (s := Set.Ici α₀) (t := Set.Ioi α₀) hint
    ((hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi
      α₀)
    ((hcont α₀ le_rfl).mono Set.Ioi_subset_Ici_self)
  rw [E2_self] at hderiv
  exact hderiv.congr (fun s _ => F2_def L₂ N₂ a α₀ s f₂) (F2_def L₂ N₂ a α₀ α₀ f₂)

/-- Derivative of `liquidProfile` on `(0, α₀)`. -/
theorem hasDerivAt_liquidProfile (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    {η : ℝ} (hη : η ∈ Set.Ioo 0 α₀) :
    HasDerivAt (liquidProfile tc L₁ N₁ α₀ f₁)
      (-tc.DStar * (E1 L₁ N₁ tc.a α₀ η f₁ / (η * L₁ f₁ η))) η := by
  have hsub := ((hasDerivAt_const η (F1 L₁ N₁ tc.a α₀ α₀ f₁)).sub
    (hasDerivAt_F1 tc.a_pos hα₀ f₁ hLcont hNcont hL hN hη)).const_mul tc.DStar
  refine hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun s => liquidProfile_def tc L₁ N₁ α₀ f₁ s) |>.congr_deriv ?_
  ring

/-- Left derivative of `liquidProfile` at `α₀` within `(0, α₀]`. -/
theorem hasDerivWithinAt_liquidProfile (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hNcont : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν)) :
    HasDerivWithinAt (liquidProfile tc L₁ N₁ α₀ f₁)
      (-tc.DStar * (E1 L₁ N₁ tc.a α₀ α₀ f₁ / (α₀ * L₁ f₁ α₀))) (Set.Ioc 0 α₀) α₀ := by
  have hsub := ((hasDerivWithinAt_const α₀ (Set.Ioc 0 α₀) (F1 L₁ N₁ tc.a α₀ α₀ f₁)).sub
    (hasDerivWithinAt_F1 tc.a_pos hα₀ f₁ hLcont hNcont hL hN)).const_mul tc.DStar
  refine hsub.congr (fun s _ => liquidProfile_def tc L₁ N₁ α₀ f₁ s)
    (liquidProfile_def tc L₁ N₁ α₀ f₁ α₀) |>.congr_deriv ?_
  ring

/-- Derivative of `solidProfile` on `(α₀, +∞)`. -/
theorem hasDerivAt_solidProfile (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioi α₀) :
    HasDerivAt (solidProfile tc L₂ N₂ α₀ f₂)
      (-(E2 L₂ N₂ tc.a α₀ ξ f₂ / (ξ * L₂ f₂ ξ)) / F2Inf L₂ N₂ tc.a α₀ f₂) ξ :=
  ((hasDerivAt_F2 tc.a_pos hα₀ f₂ hLcont hNcont hL hN hξ).neg.div_const
    (F2Inf L₂ N₂ tc.a α₀ f₂)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => solidProfile_def tc L₂ N₂ α₀ f₂ s)

/-- Right derivative of `solidProfile` at `α₀` within `[α₀, +∞)`. -/
theorem hasDerivWithinAt_solidProfile (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hLcont : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hNcont : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ) :
    HasDerivWithinAt (solidProfile tc L₂ N₂ α₀ f₂)
      (-(1 / (α₀ * L₂ f₂ α₀)) / F2Inf L₂ N₂ tc.a α₀ f₂) (Set.Ici α₀) α₀ :=
  ((hasDerivWithinAt_F2 tc.a_pos hα₀ f₂ hLcont hNcont hL hN).neg.div_const
    (F2Inf L₂ N₂ tc.a α₀ f₂)).congr (fun s _ => solidProfile_def tc L₂ N₂ α₀ f₂ s)
    (solidProfile_def tc L₂ N₂ α₀ f₂ α₀)

end KernelDerivatives

end IntegralProfilesAndDerivatives

section ODEAndIntegralEquivalence

/-- Liquid-phase ODE solution on `[0, α₀]` (`e18`, `e20`, `e21`). -/
structure IsLiquidODESol (tc : ThermalConstants) (L₁ N₁ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ : ℝ → ℝ) : Prop where
  cont : ContinuousOn f₁ (Set.Icc 0 α₀)
  hasDerivWithin : ∀ η ∈ Set.Ioc 0 α₀,
    HasDerivWithinAt f₁ (derivWithin f₁ (Set.Ioc 0 α₀) η) (Set.Ioc 0 α₀) η
  ode : ∀ η ∈ Set.Ioo 0 α₀,
    HasDerivAt (fun s => L₁ f₁ s * s * derivWithin f₁ (Set.Ioc 0 α₀) s)
      (-α₀ * tc.a * η * N₁ f₁ η * derivWithin f₁ (Set.Ioc 0 α₀) η) η
  flux_axis : Tendsto (fun η => -4 * Real.pi * η * L₁ f₁ η * derivWithin f₁ (Set.Ioc 0 α₀) η)
    (𝓝[>] 0) (𝓝 (tc.Q₀ / (tc.lam0 * tc.θm)))
  at_alpha0 : f₁ α₀ = 0

/-- Solid-phase ODE solution on `[α₀, +∞)` (`e19`, `e21`, `e23`). -/
structure IsSolidODESol (tc : ThermalConstants) (L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₂ : ℝ → ℝ) : Prop where
  cont : ContinuousOn f₂ (Set.Ici α₀)
  bdd : ∃ C : ℝ, ∀ ξ ∈ Set.Ici α₀, |f₂ ξ| ≤ C
  hasDerivWithin : ∀ ξ ∈ Set.Ici α₀,
    HasDerivWithinAt f₂ (derivWithin f₂ (Set.Ici α₀) ξ) (Set.Ici α₀) ξ
  ode : ∀ ξ ∈ Set.Ioi α₀,
    HasDerivAt (fun s => L₂ f₂ s * s * derivWithin f₂ (Set.Ici α₀) s)
      (-α₀ * tc.a * ξ * N₂ f₂ ξ * derivWithin f₂ (Set.Ici α₀) ξ) ξ
  at_alpha0 : f₂ α₀ = 0
  at_top : Tendsto f₂ atTop (𝓝 (-1))

/-- Stefan free-boundary jump condition in similarity coordinates (`e22`). -/
def stefanODECond (tc : ThermalConstants) (L₁ L₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ f₂ : ℝ → ℝ) : Prop :=
  -L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
      L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀ =
    tc.a ^ 2 * α₀ * (tc.lm * tc.γm / (tc.lam0 * tc.θm))

theorem stefanODECond_def (tc : ThermalConstants) (L₁ L₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    stefanODECond tc L₁ L₂ α₀ f₁ f₂ =
      (-L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
          L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀ =
        tc.a ^ 2 * α₀ * (tc.lm * tc.γm / (tc.lam0 * tc.θm))) := by
  unfold stefanODECond; rfl

theorem stefanODECond_iff_MStar (tc : ThermalConstants) (L₁ L₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    stefanODECond tc L₁ L₂ α₀ f₁ f₂ ↔
      -L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
          L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀ =
        tc.MStar * α₀ := by
  rw [stefanODECond_def, ThermalConstants.MStar_def]
  rw [show tc.a ^ 2 * α₀ * (tc.lm * tc.γm / (tc.lam0 * tc.θm)) =
    tc.lm * tc.γm * tc.a ^ 2 / (tc.lam0 * tc.θm) * α₀ by ring]

/-- Combined similarity ODE solution (`e18`)–(`e23`). -/
structure IsSimilarityODESol (tc : ThermalConstants) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
    (α₀ : ℝ) (f₁ f₂ : ℝ → ℝ) : Prop where
  liquid : IsLiquidODESol tc L₁ N₁ α₀ f₁
  solid : IsSolidODESol tc L₂ N₂ α₀ f₂
  stefan : stefanODECond tc L₁ L₂ α₀ f₁ f₂

section EquivalenceProofs

variable {c : GrowthExponents} {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {α₀ : ℝ}

/-- Forward equivalence for the liquid phase: (`e25`) implies (`e18`), (`e20`), (`e21`). -/
theorem integral_implies_liquidODE (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hf₁ : ∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η) :
    IsLiquidODESol tc L₁ N₁ α₀ f₁ := by
  have hF1_cont := continuousOn_F1 tc.a_pos hα₀ f₁ hL1c hN1c hL1 hN1
  have hprof_cont : ContinuousOn (liquidProfile tc L₁ N₁ α₀ f₁) (Set.Icc 0 α₀) :=
    (continuousOn_const.mul (continuousOn_const.sub hF1_cont)).congr fun η _ =>
      (liquidProfile_def tc L₁ N₁ α₀ f₁ η).symm
  have hderiv_Ioo : ∀ η ∈ Set.Ioo 0 α₀,
      HasDerivAt f₁ (-tc.DStar * (E1 L₁ N₁ tc.a α₀ η f₁ / (η * L₁ f₁ η))) η := by
    intro η hη
    refine (hasDerivAt_liquidProfile (c := c) tc hα₀ f₁ hL1c hN1c hL1 hN1
      hη).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hη] with s hs
    exact hf₁ s ⟨hs.1.le, hs.2.le⟩
  have hd_eq : ∀ η ∈ Set.Ioo 0 α₀, derivWithin f₁ (Set.Ioc 0 α₀) η =
      -tc.DStar * (E1 L₁ N₁ tc.a α₀ η f₁ / (η * L₁ f₁ η)) := fun η hη =>
    (hderiv_Ioo η hη).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ioc 0 α₀) η ⟨hη.1, hη.2.le⟩)
  refine
    { cont := hprof_cont.congr fun η hη => hf₁ η hη
      hasDerivWithin := fun η hη => by
        rcases eq_or_lt_of_le hη.2 with hEq | hlt
        · have hf : HasDerivWithinAt f₁
              (-tc.DStar * (E1 L₁ N₁ tc.a α₀ α₀ f₁ / (α₀ * L₁ f₁ α₀))) (Set.Ioc 0 α₀) α₀ :=
            (hasDerivWithinAt_liquidProfile (c := c) tc hα₀ f₁ hL1c hN1c hL1 hN1).congr
              (fun s hs => hf₁ s ⟨hs.1.le, hs.2⟩) (hf₁ α₀ (Set.right_mem_Icc.2 hα₀.le))
          rw [hEq, hf.derivWithin ((uniqueDiffOn_Ioc 0 α₀) α₀ ⟨hα₀, le_rfl⟩)]
          exact hf
        · simpa [hd_eq η ⟨hη.1, hlt⟩] using (hderiv_Ioo η ⟨hη.1, hlt⟩).hasDerivWithinAt
      ode := fun η hη => by
        have hE := (hasDerivAt_E1 (c := c) (a := tc.a) f₁ hL1c hN1c hL1 hN1 hη).const_mul
          (-tc.DStar)
        have hLpos := L1_pos_of_mem hL1 ⟨hη.1, hη.2.le⟩
        have hev : (fun s => L₁ f₁ s * s * derivWithin f₁ (Set.Ioc 0 α₀) s) =ᶠ[𝓝 η]
            (fun s => -tc.DStar * E1 L₁ N₁ tc.a α₀ s f₁) := by
          filter_upwards [isOpen_Ioo.mem_nhds hη] with s hs
          rw [hd_eq s hs]
          field_simp [hs.1.ne', (L1_pos_of_mem hL1 ⟨hs.1, hs.2.le⟩).ne']
        refine (hE.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hd_eq η hη]
        field_simp [hη.1.ne', hLpos.ne']
      flux_axis := by
        have hE_cont := continuousOn_E1 (c := c) (a := tc.a) hα₀ f₁ hL1c hN1c hL1 hN1
        have hE_lim : Tendsto (fun η => E1 L₁ N₁ tc.a α₀ η f₁) (𝓝[>] 0) (𝓝 1) := by
          have h0 := (hE_cont 0 (Set.left_mem_Icc.2 hα₀.le)).tendsto
          rw [E1_zero] at h0
          exact h0.mono_left (by
            rw [nhdsWithin_Icc_eq_nhdsGE hα₀]; exact nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hlim : Tendsto (fun η => (tc.Q₀ / (tc.lam0 * tc.θm)) * E1 L₁ N₁ tc.a α₀ η f₁)
            (𝓝[>] 0) (𝓝 (tc.Q₀ / (tc.lam0 * tc.θm))) := by
          simpa using (tendsto_const_nhds (x := tc.Q₀ / (tc.lam0 * tc.θm))).mul hE_lim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hα₀] with η hη
        rw [hd_eq η hη, ThermalConstants.DStar_def]
        field_simp [hη.1.ne', (L1_pos_of_mem hL1 ⟨hη.1, hη.2.le⟩).ne',
          Real.pi_ne_zero, tc.lam0_pos.ne', tc.θm_pos.ne']
      at_alpha0 := by rw [hf₁ α₀ (Set.right_mem_Icc.2 hα₀.le), liquidProfile_self] }

/-- Forward equivalence for the solid phase: (`e26`) implies (`e19`), (`e21`), (`e23`). -/
theorem integral_implies_solidODE (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hf₂ : ∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ) :
    IsSolidODESol tc L₂ N₂ α₀ f₂ := by
  have hF2_cont := continuousOn_F2 tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2
  have hprof_cont : ContinuousOn (solidProfile tc L₂ N₂ α₀ f₂) (Set.Ici α₀) :=
    (hF2_cont.neg.div_const _).congr fun ξ _ => (solidProfile_def tc L₂ N₂ α₀ f₂ ξ).symm
  have hInf_pos := F2Inf_pos_of_raw tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2
  have hderiv_Ioi : ∀ ξ ∈ Set.Ioi α₀,
      HasDerivAt f₂ (-(E2 L₂ N₂ tc.a α₀ ξ f₂ / (ξ * L₂ f₂ ξ)) / F2Inf L₂ N₂ tc.a α₀ f₂) ξ := by
    intro ξ hξ
    refine (hasDerivAt_solidProfile (c := c) tc hα₀ f₂ hL2c hN2c hL2 hN2
      hξ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
    exact hf₂ s hs.le
  have hd_eq : ∀ ξ ∈ Set.Ioi α₀, derivWithin f₂ (Set.Ici α₀) ξ =
      -(E2 L₂ N₂ tc.a α₀ ξ f₂ / (ξ * L₂ f₂ ξ)) / F2Inf L₂ N₂ tc.a α₀ f₂ := fun ξ hξ =>
    (hderiv_Ioi ξ hξ).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici α₀) ξ hξ.le)
  refine
    { cont := hprof_cont.congr fun ξ hξ => hf₂ ξ hξ
      bdd := ⟨1, fun ξ hξ => by
        have hle := F2_nonneg_and_le_F2Inf tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2 hξ
        rw [hf₂ ξ hξ, solidProfile_def, abs_div, abs_neg, abs_of_nonneg hle.1, abs_of_pos hInf_pos]
        exact (div_le_one hInf_pos).2 hle.2⟩
      hasDerivWithin := fun ξ hξ => by
        rcases eq_or_lt_of_le hξ with hEq | hlt
        · have hf : HasDerivWithinAt f₂ (-(1 / (α₀ * L₂ f₂ α₀)) / F2Inf L₂ N₂ tc.a α₀ f₂)
              (Set.Ici α₀) α₀ :=
            (hasDerivWithinAt_solidProfile (c := c) tc hα₀ f₂ hL2c hN2c hL2 hN2).congr
              (fun s hs => hf₂ s hs) (hf₂ α₀ le_rfl)
          rw [← hEq, hf.derivWithin ((uniqueDiffOn_Ici α₀) α₀ le_rfl)]
          exact hf
        · simpa [hd_eq ξ hlt] using (hderiv_Ioi ξ hlt).hasDerivWithinAt
      ode := fun ξ hξ => by
        have hE := (hasDerivAt_E2 (c := c) (a := tc.a) hα₀ f₂ hL2c hN2c hL2 hN2 hξ).const_mul
          (-1 / F2Inf L₂ N₂ tc.a α₀ f₂)
        have hLpos := L2_pos_of_mem hα₀ hL2 hξ.le
        have hev : (fun s => L₂ f₂ s * s * derivWithin f₂ (Set.Ici α₀) s) =ᶠ[𝓝 ξ]
            (fun s => (-1 / F2Inf L₂ N₂ tc.a α₀ f₂) * E2 L₂ N₂ tc.a α₀ s f₂) := by
          filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
          rw [hd_eq s hs]
          field_simp [(hα₀.trans hs).ne', (L2_pos_of_mem hα₀ hL2 hs.le).ne', hInf_pos.ne']
        refine (hE.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hd_eq ξ hξ]
        field_simp [(hα₀.trans hξ).ne', hLpos.ne', hInf_pos.ne']
      at_alpha0 := by rw [hf₂ α₀ le_rfl, solidProfile_self]
      at_top := by
        have hF2_lim := (tendsto_F2_F2Inf tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2).neg.div_const
          (F2Inf L₂ N₂ tc.a α₀ f₂)
        rw [neg_div, div_self hInf_pos.ne'] at hF2_lim
        exact hF2_lim.congr' ((eventually_ge_atTop α₀).mono fun ξ hξ => by
          rw [hf₂ ξ hξ, solidProfile_def]) }

/-- Forward equivalence: solutions of (`e25`), (`e26`) solve the liquid/solid ODEs (`e18`–`e21`,
`e23`), and the Stefan ODE condition (`e22`) holds iff `Φ(α₀, f₁, f₂) = M^* α₀^2` (`e31`). -/
theorem integral_implies_ode (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ f₂ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hf₁ : ∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η)
    (hf₂ : ∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ) :
    IsLiquidODESol tc L₁ N₁ α₀ f₁ ∧ IsSolidODESol tc L₂ N₂ α₀ f₂ ∧
      (stefanODECond tc L₁ L₂ α₀ f₁ f₂ ↔ Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ = tc.MStar * α₀ ^ 2) := by
  refine ⟨integral_implies_liquidODE (c := c) tc hα₀ f₁ hL1c hN1c hL1 hN1 hf₁,
    integral_implies_solidODE (c := c) tc hα₀ f₂ hL2c hN2c hL2 hN2 hf₂, ?_⟩
  have hf1_at : derivWithin f₁ (Set.Ioc 0 α₀) α₀ =
      -tc.DStar * (E1 L₁ N₁ tc.a α₀ α₀ f₁ / (α₀ * L₁ f₁ α₀)) :=
    ((hasDerivWithinAt_liquidProfile (c := c) tc hα₀ f₁ hL1c hN1c hL1 hN1).congr
      (fun s hs => hf₁ s ⟨hs.1.le, hs.2⟩) (hf₁ α₀ (Set.right_mem_Icc.2 hα₀.le))).derivWithin
      ((uniqueDiffOn_Ioc 0 α₀) α₀ ⟨hα₀, le_rfl⟩)
  have hf2_at : derivWithin f₂ (Set.Ici α₀) α₀ =
      -(1 / (α₀ * L₂ f₂ α₀)) / F2Inf L₂ N₂ tc.a α₀ f₂ :=
    ((hasDerivWithinAt_solidProfile (c := c) tc hα₀ f₂ hL2c hN2c hL2 hN2).congr
      (fun s hs => hf₂ s hs) (hf₂ α₀ le_rfl)).derivWithin ((uniqueDiffOn_Ici α₀) α₀ le_rfl)
  have hlhs : -L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
      L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀ = Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ / α₀ := by
    rw [hf1_at, hf2_at, Phi_def]
    field_simp [hα₀.ne', (L1_pos_of_mem hL1 ⟨hα₀, le_rfl⟩).ne',
      (L2_pos_of_mem hα₀ hL2 le_rfl).ne']
    ring
  rw [stefanODECond_iff_MStar, hlhs, div_eq_iff hα₀.ne']
  constructor <;> intro h <;> linarith [show tc.MStar * α₀ * α₀ = tc.MStar * α₀ ^ 2 by ring]

/-- Converse equivalence for the liquid phase: (`e18`), (`e20`), (`e21`) imply (`e25`). -/
theorem liquidODE_implies_integral (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hsol : IsLiquidODESol tc L₁ N₁ α₀ f₁) :
    ∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η := by
  let h : ℝ → ℝ := fun s => L₁ f₁ s * s * derivWithin f₁ (Set.Ioc 0 α₀) s / E1 L₁ N₁ tc.a α₀ s f₁
  have hderiv_zero : ∀ η ∈ Set.Ioo 0 α₀, HasDerivAt h 0 η := fun η hη => by
    have hEpos := E1_pos L₁ N₁ tc.a α₀ η f₁
    have hLpos := L1_pos_of_mem hL1 ⟨hη.1, hη.2.le⟩
    have hdiv := (hsol.ode η hη).div
      (hasDerivAt_E1 (c := c) (a := tc.a) f₁ hL1c hN1c hL1 hN1 hη) hEpos.ne'
    convert hdiv using 1
    field_simp [hEpos.ne', hLpos.ne']; ring
  have hconst : ∀ x ∈ Set.Ioo 0 α₀, ∀ y ∈ Set.Ioo 0 α₀, h x = h y := fun x hx y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hderiv_zero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv_zero s hs).deriv) hx hy
  have hval : ∀ η ∈ Set.Ioo 0 α₀, h η = -tc.DStar := fun η hη => by
    have hlim_num : Tendsto (fun s => L₁ f₁ s * s * derivWithin f₁ (Set.Ioc 0 α₀) s)
        (𝓝[>] 0) (𝓝 (-tc.DStar)) := by
      have hdiv := hsol.flux_axis.div_const (-4 * Real.pi)
      have hconst_eq : (tc.Q₀ / (tc.lam0 * tc.θm)) / (-4 * Real.pi) = -tc.DStar := by
        rw [ThermalConstants.DStar_def]
        field_simp [tc.lam0_pos.ne', tc.θm_pos.ne', Real.pi_ne_zero]
      rw [hconst_eq] at hdiv
      refine hdiv.congr' (Eventually.of_forall fun s => ?_)
      field_simp [mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) Real.pi_ne_zero]
    have hE_lim : Tendsto (fun s => E1 L₁ N₁ tc.a α₀ s f₁) (𝓝[>] 0) (𝓝 1) := by
      have h0 := ((continuousOn_E1 (c := c) (a := tc.a) hα₀ f₁ hL1c hN1c hL1 hN1) 0
        (Set.left_mem_Icc.2 hα₀.le)).tendsto
      rw [E1_zero] at h0
      exact h0.mono_left (by
        rw [nhdsWithin_Icc_eq_nhdsGE hα₀]; exact nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim : Tendsto h (𝓝[>] 0) (𝓝 (-tc.DStar)) := by
      have h1 : Tendsto (fun s => L₁ f₁ s * s * derivWithin f₁ (Set.Ioc 0 α₀) s /
          E1 L₁ N₁ tc.a α₀ s f₁) (𝓝[>] 0) (𝓝 (-tc.DStar / 1)) :=
        hlim_num.div hE_lim one_ne_zero
      simpa [h] using h1
    have hev : ∀ᶠ s in 𝓝[>] 0, h η = h s := by
      filter_upwards [Ioo_mem_nhdsGT hα₀] with s hs; exact hconst η hη s hs
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  have hf1_deriv : ∀ s ∈ Set.Ioo 0 α₀,
      HasDerivAt f₁ (-tc.DStar * (E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s))) s := fun s hs => by
    have hEpos := E1_pos L₁ N₁ tc.a α₀ s f₁
    have hLpos := L1_pos_of_mem hL1 ⟨hs.1, hs.2.le⟩
    have hderiv := (hsol.hasDerivWithin s ⟨hs.1, hs.2.le⟩).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Ioc_self)
    have hhs := hval s hs
    dsimp only [h] at hhs
    rw [div_eq_iff hEpos.ne'] at hhs
    have hd_eq : derivWithin f₁ (Set.Ioc 0 α₀) s =
        -tc.DStar * (E1 L₁ N₁ tc.a α₀ s f₁ / (s * L₁ f₁ s)) := by
      field_simp [hs.1.ne', hLpos.ne']; linarith
    rwa [hd_eq] at hderiv
  have hint_eq : ∀ η ∈ Set.Icc 0 α₀, f₁ η - f₁ 0 = -tc.DStar * F1 L₁ N₁ tc.a α₀ η f₁ := by
    intro η hη
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hη.1
      (hsol.cont.mono (Set.Icc_subset_Icc_right hη.2))
      (fun s hs => hf1_deriv s ⟨hs.1, hs.2.trans_le hη.2⟩)
      ((intervalIntegrable_F1_integrand tc.a_pos hα₀ f₁ hL1c hN1c hL1 hN1 hη.1 hη.2).const_mul
        (-tc.DStar))
    rw [intervalIntegral.integral_const_mul, ← F1_def] at hftc
    exact hftc.symm
  have hf0 : f₁ 0 = tc.DStar * F1 L₁ N₁ tc.a α₀ α₀ f₁ := by
    have h := hint_eq α₀ (Set.right_mem_Icc.2 hα₀.le)
    rw [hsol.at_alpha0, zero_sub] at h; linarith
  intro η hη
  have h := hint_eq η hη
  rw [hf0] at h; rw [liquidProfile_def]; linarith

/-- Converse equivalence for the solid phase: (`e19`), (`e21`), (`e23`) imply (`e26`). -/
theorem solidODE_implies_integral (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₂ : ℝ → ℝ)
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hsol : IsSolidODESol tc L₂ N₂ α₀ f₂) :
    ∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ := by
  let h : ℝ → ℝ := fun s => L₂ f₂ s * s * derivWithin f₂ (Set.Ici α₀) s / E2 L₂ N₂ tc.a α₀ s f₂
  have hderiv_zero : ∀ ξ ∈ Set.Ioi α₀, HasDerivAt h 0 ξ := fun ξ hξ => by
    have hEpos := E2_pos L₂ N₂ tc.a α₀ ξ f₂
    have hLpos := L2_pos_of_mem hα₀ hL2 hξ.le
    have hdiv := (hsol.ode ξ hξ).div
      (hasDerivAt_E2 (c := c) (a := tc.a) hα₀ f₂ hL2c hN2c hL2 hN2 hξ) hEpos.ne'
    convert hdiv using 1
    field_simp [hEpos.ne', hLpos.ne']; ring
  let C₂ : ℝ := h (α₀ + 1)
  have hconst : ∀ ξ ∈ Set.Ioi α₀, h ξ = C₂ := fun ξ hξ =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hderiv_zero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv_zero s hs).deriv) hξ (show α₀ + 1 ∈ Set.Ioi α₀ by simp)
  have hf2_deriv : ∀ s ∈ Set.Ioi α₀,
      HasDerivAt f₂ (C₂ * (E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s))) s := fun s hs => by
    have hEpos := E2_pos L₂ N₂ tc.a α₀ s f₂
    have hLpos := L2_pos_of_mem hα₀ hL2 hs.le
    have hderiv := (hsol.hasDerivWithin s hs.le).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs) Set.Ioi_subset_Ici_self)
    have hhs := hconst s hs
    dsimp only [h] at hhs
    rw [div_eq_iff hEpos.ne'] at hhs
    have hd_eq : derivWithin f₂ (Set.Ici α₀) s = C₂ * (E2 L₂ N₂ tc.a α₀ s f₂ / (s * L₂ f₂ s)) := by
      field_simp [(hα₀.trans hs).ne', hLpos.ne']; linarith
    rwa [hd_eq] at hderiv
  have hint_eq : ∀ ξ ∈ Set.Ici α₀, f₂ ξ = C₂ * F2 L₂ N₂ tc.a α₀ ξ f₂ := fun ξ hξ => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ
      (hsol.cont.mono Set.Icc_subset_Ici_self) (fun s hs => hf2_deriv s hs.1)
      ((intervalIntegrable_F2_integrand tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2 hξ).const_mul C₂)
    rw [intervalIntegral.integral_const_mul, ← F2_def, hsol.at_alpha0, sub_zero] at hftc
    exact hftc.symm
  have hC2 : C₂ = -1 / F2Inf L₂ N₂ tc.a α₀ f₂ := by
    have hF2_lim := (tendsto_F2_F2Inf tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2).const_mul C₂
    have heq := tendsto_nhds_unique
      (hsol.at_top.congr' ((eventually_ge_atTop α₀).mono fun ξ hξ => hint_eq ξ hξ)) hF2_lim
    field_simp [(F2Inf_pos_of_raw tc.a_pos hα₀ f₂ hL2c hN2c hL2 hN2).ne']; linarith
  intro ξ hξ
  rw [hint_eq ξ hξ, hC2, solidProfile_def]; ring

/-- Converse equivalence: solutions of the ODE system (`e18`)–(`e23`) satisfy (`e25`), (`e26`),
and (`e31`). -/
theorem ode_implies_integral (tc : ThermalConstants) (hα₀ : 0 < α₀) (f₁ f₂ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hsol : IsSimilarityODESol tc L₁ N₁ L₂ N₂ α₀ f₁ f₂) :
    (∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η) ∧
      (∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ) ∧
      Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ = tc.MStar * α₀ ^ 2 := by
  have hf₁ := liquidODE_implies_integral (c := c) tc hα₀ f₁ hL1c hN1c hL1 hN1 hsol.liquid
  have hf₂ := solidODE_implies_integral (c := c) tc hα₀ f₂ hL2c hN2c hL2 hN2 hsol.solid
  exact ⟨hf₁, hf₂, (integral_implies_ode (c := c) tc hα₀ f₁ f₂ hL1c hN1c hL1 hN1
    hL2c hN2c hL2 hN2 hf₁ hf₂).2.2.mp hsol.stefan⟩

end EquivalenceProofs

end ODEAndIntegralEquivalence

section SimilarityTransformAndPDE

/-- Corrected similarity variable `η = r^2 / (4 a^2 α₀ t)` (`e16`). -/
noncomputable def simVar (tc : ThermalConstants) (α₀ r t : ℝ) : ℝ :=
  r ^ 2 / (4 * tc.a ^ 2 * α₀ * t)

theorem simVar_def (tc : ThermalConstants) (α₀ r t : ℝ) :
    simVar tc α₀ r t = r ^ 2 / (4 * tc.a ^ 2 * α₀ * t) := by
  unfold simVar; rfl

@[simp]
theorem simVar_zero_left (tc : ThermalConstants) (α₀ t : ℝ) :
    simVar tc α₀ 0 t = 0 := by
  rw [simVar_def, zero_pow two_ne_zero, zero_div]

/-- Similarity free boundary `α(t) = 2 a α₀ √t` (`e17`). -/
noncomputable def freeBoundary (tc : ThermalConstants) (α₀ t : ℝ) : ℝ :=
  2 * tc.a * α₀ * Real.sqrt t

theorem freeBoundary_def (tc : ThermalConstants) (α₀ t : ℝ) :
    freeBoundary tc α₀ t = 2 * tc.a * α₀ * Real.sqrt t := by
  unfold freeBoundary; rfl

@[simp]
theorem freeBoundary_zero (tc : ThermalConstants) (α₀ : ℝ) :
    freeBoundary tc α₀ 0 = 0 := by
  rw [freeBoundary_def, Real.sqrt_zero, mul_zero]

theorem freeBoundary_pos (tc : ThermalConstants) {α₀ t : ℝ} (hα₀ : 0 < α₀) (ht : 0 < t) :
    0 < freeBoundary tc α₀ t := by
  rw [freeBoundary_def]
  exact mul_pos (mul_pos (mul_pos (by norm_num) tc.a_pos) hα₀) (Real.sqrt_pos.2 ht)

/-- Dimensional liquid-phase temperature `θ₁(r, t) = θ_m f₁(η) + θ_m` (`e8`, `e16`). -/
noncomputable def liquidTemp (tc : ThermalConstants) (α₀ : ℝ) (f₁ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  tc.θm * f₁ (simVar tc α₀ r t) + tc.θm

theorem liquidTemp_def (tc : ThermalConstants) (α₀ : ℝ) (f₁ : ℝ → ℝ) (r t : ℝ) :
    liquidTemp tc α₀ f₁ r t = tc.θm * f₁ (simVar tc α₀ r t) + tc.θm := by
  unfold liquidTemp; rfl

/-- Dimensional solid-phase temperature `θ₂(r, t) = θ_m f₂(η) + θ_m` (`e8`, `e16`). -/
noncomputable def solidTemp (tc : ThermalConstants) (α₀ : ℝ) (f₂ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  tc.θm * f₂ (simVar tc α₀ r t) + tc.θm

theorem solidTemp_def (tc : ThermalConstants) (α₀ : ℝ) (f₂ : ℝ → ℝ) (r t : ℝ) :
    solidTemp tc α₀ f₂ r t = tc.θm * f₂ (simVar tc α₀ r t) + tc.θm := by
  unfold solidTemp; rfl

/-- Dimensionless conductivity operator `L*(f)(η) = λ(θ_m f(η) + θ_m) / λ₀` (`e24`). -/
noncomputable def L_of_lam (tc : ThermalConstants) (lam : ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  lam (tc.θm * f η + tc.θm) / tc.lam0

theorem L_of_lam_def (tc : ThermalConstants) (lam : ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) :
    L_of_lam tc lam f η = lam (tc.θm * f η + tc.θm) / tc.lam0 := by
  unfold L_of_lam; rfl

/-- Dimensionless heat-capacity operator `N*(f)(η) = (c γ)(θ_m f(η) + θ_m) / (c₀ γ₀)` (`e24`). -/
noncomputable def N_of_cap (tc : ThermalConstants) (cap : ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  cap (tc.θm * f η + tc.θm) / (tc.c₀ * tc.γ₀)

theorem N_of_cap_def (tc : ThermalConstants) (cap : ℝ → ℝ) (f : ℝ → ℝ) (η : ℝ) :
    N_of_cap tc cap f η = cap (tc.θm * f η + tc.θm) / (tc.c₀ * tc.γ₀) := by
  unfold N_of_cap; rfl

private theorem freeBoundary_sq (tc : ThermalConstants) (α₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (freeBoundary tc α₀ t) ^ 2 = α₀ * (4 * tc.a ^ 2 * α₀ * t) := by
  rw [freeBoundary_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht]; ring

private theorem simDen_pos (tc : ThermalConstants) {α₀ t : ℝ} (hα₀ : 0 < α₀) (ht : 0 < t) :
    0 < 4 * tc.a ^ 2 * α₀ * t :=
  mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos tc.a_pos)) hα₀) ht

/-- Evaluating the similarity variable at `r = α(t)` yields `α₀`. -/
@[simp]
theorem simVar_at_freeBoundary (tc : ThermalConstants) {α₀ t : ℝ} (hα₀ : α₀ ≠ 0) (ht : 0 < t) :
    simVar tc α₀ (freeBoundary tc α₀ t) t = α₀ := by
  rw [simVar_def, freeBoundary_sq tc α₀ ht.le]
  field_simp [tc.a_pos.ne', hα₀, ht.ne']

private theorem simVar_mapsTo_Icc {tc : ThermalConstants} {α₀ t : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) :
    Set.MapsTo (fun r => simVar tc α₀ r t) (Set.Icc 0 (freeBoundary tc α₀ t)) (Set.Icc 0 α₀) := by
  intro r hr
  have hden := simDen_pos tc hα₀ ht
  refine ⟨by dsimp only; rw [simVar_def]; exact div_nonneg (sq_nonneg r) hden.le, ?_⟩
  dsimp only; rw [simVar_def, div_le_iff₀ hden, ← freeBoundary_sq tc α₀ ht.le]
  nlinarith [hr.1, hr.2]

private theorem simVar_mapsTo_Ioc {tc : ThermalConstants} {α₀ t : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) :
    Set.MapsTo (fun r => simVar tc α₀ r t) (Set.Ioc 0 (freeBoundary tc α₀ t)) (Set.Ioc 0 α₀) :=
  fun r hr => ⟨(by dsimp only; rw [simVar_def]
                   exact div_pos (sq_pos_of_pos hr.1) (simDen_pos tc hα₀ ht)),
    (simVar_mapsTo_Icc hα₀ ht ⟨hr.1.le, hr.2⟩).2⟩

private theorem simVar_mem_Ioo {tc : ThermalConstants} {α₀ r t : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) (hr : r ∈ Set.Ioo 0 (freeBoundary tc α₀ t)) :
    simVar tc α₀ r t ∈ Set.Ioo 0 α₀ := by
  have hden := simDen_pos tc hα₀ ht
  refine ⟨by rw [simVar_def]; exact div_pos (sq_pos_of_pos hr.1) hden, ?_⟩
  rw [simVar_def, div_lt_iff₀ hden, ← freeBoundary_sq tc α₀ ht.le]
  nlinarith [hr.1, hr.2]

private theorem simVar_mapsTo_Ici {tc : ThermalConstants} {α₀ t : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) :
    Set.MapsTo (fun r => simVar tc α₀ r t) (Set.Ici (freeBoundary tc α₀ t)) (Set.Ici α₀) := by
  intro r hr
  have hden := simDen_pos tc hα₀ ht
  have hpos := freeBoundary_pos tc hα₀ ht
  dsimp only
  rw [Set.mem_Ici, simVar_def, le_div_iff₀ hden, ← freeBoundary_sq tc α₀ ht.le]
  nlinarith [hr.out]

private theorem simVar_mem_Ioi {tc : ThermalConstants} {α₀ r t : ℝ}
    (hα₀ : 0 < α₀) (ht : 0 < t) (hr : r ∈ Set.Ioi (freeBoundary tc α₀ t)) :
    simVar tc α₀ r t ∈ Set.Ioi α₀ := by
  have hden := simDen_pos tc hα₀ ht
  have hpos := freeBoundary_pos tc hα₀ ht
  rw [Set.mem_Ioi, simVar_def, lt_div_iff₀ hden, ← freeBoundary_sq tc α₀ ht.le]
  nlinarith [hr.out]

private theorem hasDerivAt_simVar_r (tc : ThermalConstants) (α₀ r t : ℝ) :
    HasDerivAt (fun ρ => simVar tc α₀ ρ t) (r / (2 * tc.a ^ 2 * α₀ * t)) r := by
  refine ((hasDerivAt_pow 2 r).div_const (4 * tc.a ^ 2 * α₀ * t)).congr_of_eventuallyEq
    (Eventually.of_forall fun ρ => simVar_def tc α₀ ρ t) |>.congr_deriv ?_
  ring

private theorem hasDerivAt_simVar_t (tc : ThermalConstants) {α₀ r t : ℝ}
    (hα₀ : α₀ ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun τ => simVar tc α₀ r τ) (-simVar tc α₀ r t / t) t := by
  refine ((hasDerivAt_inv ht).const_mul (r ^ 2 / (4 * tc.a ^ 2 * α₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun τ => by rw [simVar_def]; ring) |>.congr_deriv ?_
  rw [simVar_def]; field_simp [tc.a_pos.ne', hα₀, ht]

private theorem hasDerivAt_freeBoundary (tc : ThermalConstants) (α₀ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (freeBoundary tc α₀) (tc.a * α₀ / Real.sqrt t) t := by
  refine ((Real.hasDerivAt_sqrt ht).const_mul (2 * tc.a * α₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ => freeBoundary_def tc α₀ τ) |>.congr_deriv ?_
  ring

/-- Classical solution predicate for the cylindrical two-phase Stefan problem (`e1`)–(`e7`). -/
structure IsStefanPDESol (tc : ThermalConstants)
    (θ₁ θ₂ : ℝ → ℝ → ℝ) (α : ℝ → ℝ) (lam₁ n₁ lam₂ n₂ : ℝ → ℝ → ℝ) : Prop where
  alpha_pos : ∀ t > 0, 0 < α t
  cont_liquid : ∀ t > 0, ContinuousOn (fun r => θ₁ r t) (Set.Icc 0 (α t))
  cont_solid : ∀ t > 0, ContinuousOn (fun r => θ₂ r t) (Set.Ici (α t))
  pde_liquid : ∀ t > 0, ∀ r ∈ Set.Ioo 0 (α t),
    DifferentiableAt ℝ (fun τ => θ₁ r τ) t ∧
    DifferentiableAt ℝ (fun ρ => θ₁ ρ t) r ∧
    DifferentiableAt ℝ (fun ρ => lam₁ ρ t * ρ * deriv (fun s => θ₁ s t) ρ) r ∧
    n₁ r t * deriv (fun τ => θ₁ r τ) t =
      (1 / r) * deriv (fun ρ => lam₁ ρ t * ρ * deriv (fun s => θ₁ s t) ρ) r
  pde_solid : ∀ t > 0, ∀ r ∈ Set.Ioi (α t),
    DifferentiableAt ℝ (fun τ => θ₂ r τ) t ∧
    DifferentiableAt ℝ (fun ρ => θ₂ ρ t) r ∧
    DifferentiableAt ℝ (fun ρ => lam₂ ρ t * ρ * deriv (fun s => θ₂ s t) ρ) r ∧
    n₂ r t * deriv (fun τ => θ₂ r τ) t =
      (1 / r) * deriv (fun ρ => lam₂ ρ t * ρ * deriv (fun s => θ₂ s t) ρ) r
  source_axis : ∀ t > 0,
    Tendsto (fun r => -2 * Real.pi * r * lam₁ r t * deriv (fun ρ => θ₁ ρ t) r)
      (𝓝[>] 0) (𝓝 tc.Q₀)
  interface_temp : ∀ t > 0, θ₁ (α t) t = tc.θm ∧ θ₂ (α t) t = tc.θm
  stefan_cond : ∀ t > 0,
    DifferentiableWithinAt ℝ (fun ρ => θ₁ ρ t) (Set.Ioc 0 (α t)) (α t) ∧
    DifferentiableWithinAt ℝ (fun ρ => θ₂ ρ t) (Set.Ici (α t)) (α t) ∧
    DifferentiableAt ℝ α t ∧
    -lam₁ (α t) t * derivWithin (fun ρ => θ₁ ρ t) (Set.Ioc 0 (α t)) (α t) +
      lam₂ (α t) t * derivWithin (fun ρ => θ₂ ρ t) (Set.Ici (α t)) (α t) =
      tc.lm * tc.γm * deriv α t
  far_field : ∀ t > 0, Tendsto (fun r => θ₂ r t) atTop (𝓝 0)
  init_cond : (∀ r > 0, Tendsto (fun t => θ₂ r t) (𝓝[>] 0) (𝓝 0)) ∧ α 0 = 0

private theorem temp_hasDerivAt_r (tc : ThermalConstants) {α₀ r t f' : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f f' (simVar tc α₀ r t)) :
    HasDerivAt (fun ρ => tc.θm * f (simVar tc α₀ ρ t) + tc.θm)
      (tc.θm * f' * (r / (2 * tc.a ^ 2 * α₀ * t))) r := by
  simpa [mul_assoc] using
    ((hf.comp r (hasDerivAt_simVar_r tc α₀ r t)).const_mul tc.θm).add_const tc.θm

private theorem similarity_pde_of_ode_region (tc : ThermalConstants)
    {α₀ t r : ℝ} (hα₀ : 0 < α₀) (ht : 0 < t) (hr0 : 0 < r)
    {f L N f' : ℝ → ℝ} {V : Set ℝ} (hV_open : IsOpen V) (hrV : r ∈ V)
    (hf_diff : ∀ ρ ∈ V, HasDerivAt f (f' (simVar tc α₀ ρ t)) (simVar tc α₀ ρ t))
    (hode : HasDerivAt (fun s => L s * s * f' s)
      (-α₀ * tc.a * simVar tc α₀ r t * N (simVar tc α₀ r t) * f' (simVar tc α₀ r t))
      (simVar tc α₀ r t)) :
    DifferentiableAt ℝ (fun τ => tc.θm * f (simVar tc α₀ r τ) + tc.θm) t ∧
    DifferentiableAt ℝ (fun ρ => tc.θm * f (simVar tc α₀ ρ t) + tc.θm) r ∧
    DifferentiableAt ℝ (fun ρ => (tc.lam0 * L (simVar tc α₀ ρ t)) * ρ *
      deriv (fun s => tc.θm * f (simVar tc α₀ s t) + tc.θm) ρ) r ∧
    (tc.c₀ * tc.γ₀ * N (simVar tc α₀ r t)) *
        deriv (fun τ => tc.θm * f (simVar tc α₀ r τ) + tc.θm) t =
      (1 / r) * deriv (fun ρ => (tc.lam0 * L (simVar tc α₀ ρ t)) * ρ *
        deriv (fun s => tc.θm * f (simVar tc α₀ s t) + tc.θm) ρ) r := by
  have ha := tc.a_pos
  have ht_deriv : HasDerivAt (fun τ => tc.θm * f (simVar tc α₀ r τ) + tc.θm)
      (tc.θm * f' (simVar tc α₀ r t) * (-simVar tc α₀ r t / t)) t := by
    simpa [mul_assoc] using
      (((hf_diff r hrV).comp t (hasDerivAt_simVar_t tc hα₀.ne' ht.ne')).const_mul tc.θm).add_const
        tc.θm
  have hr_deriv := temp_hasDerivAt_r tc (hf_diff r hrV)
  have hode_comp := (hode.comp r (hasDerivAt_simVar_r tc α₀ r t)).const_mul (2 * tc.lam0 * tc.θm)
  have hev : (fun ρ => (tc.lam0 * L (simVar tc α₀ ρ t)) * ρ *
      deriv (fun s => tc.θm * f (simVar tc α₀ s t) + tc.θm) ρ) =ᶠ[𝓝 r]
      (fun ρ => 2 * tc.lam0 * tc.θm *
        (L (simVar tc α₀ ρ t) * simVar tc α₀ ρ t * f' (simVar tc α₀ ρ t))) := by
    filter_upwards [hV_open.mem_nhds hrV] with ρ hρ
    rw [(temp_hasDerivAt_r tc (hf_diff ρ hρ)).deriv, simVar_def]
    field_simp [ha.ne', hα₀.ne', ht.ne']; ring
  have hflux_deriv := hode_comp.congr_of_eventuallyEq hev
  refine ⟨ht_deriv.differentiableAt, hr_deriv.differentiableAt, hflux_deriv.differentiableAt, ?_⟩
  rw [ht_deriv.deriv, hflux_deriv.deriv, simVar_def]
  have ha_eq : tc.lam0 = tc.a * (tc.c₀ * tc.γ₀) := by
    rw [ThermalConstants.a_def]; field_simp [tc.c₀_pos.ne', tc.γ₀_pos.ne']
  rw [ha_eq]
  field_simp [hr0.ne', ha.ne', hα₀.ne', ht.ne']

/-- Any solution of the similarity ODE system (`e18`)–(`e23`) produces a solution of the
cylindrical Stefan PDE (`e1`)–(`e7`) under the similarity transform (`e16`)–(`e17`). -/
theorem ode_solves_stefan_pde (tc : ThermalConstants) {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}
    {α₀ : ℝ} (hα₀ : 0 < α₀) {f₁ f₂ : ℝ → ℝ}
    (hode : IsSimilarityODESol tc L₁ N₁ L₂ N₂ α₀ f₁ f₂) :
    IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t)) := by
  have ha := tc.a_pos
  have hf1_Ioo : ∀ η ∈ Set.Ioo 0 α₀, HasDerivAt f₁ (derivWithin f₁ (Set.Ioc 0 α₀) η) η :=
    fun η hη => (hode.liquid.hasDerivWithin η ⟨hη.1, hη.2.le⟩).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hη) Set.Ioo_subset_Ioc_self)
  have hf2_Ioi : ∀ ξ ∈ Set.Ioi α₀, HasDerivAt f₂ (derivWithin f₂ (Set.Ici α₀) ξ) ξ :=
    fun ξ hξ => (hode.solid.hasDerivWithin ξ hξ.le).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hξ) Set.Ioi_subset_Ici_self)
  have hcont_sim : ∀ t, Continuous (fun r => simVar tc α₀ r t) := fun t => by
    simp only [simVar_def]; exact (continuous_pow 2).div_const _
  refine
    { alpha_pos := fun t ht => freeBoundary_pos tc hα₀ ht
      cont_liquid := fun t ht =>
        ((continuousOn_const.mul (hode.liquid.cont.comp (hcont_sim t).continuousOn
          (simVar_mapsTo_Icc hα₀ ht))).add continuousOn_const).congr fun r _ =>
            (liquidTemp_def tc α₀ f₁ r t).symm
      cont_solid := fun t ht =>
        ((continuousOn_const.mul (hode.solid.cont.comp (hcont_sim t).continuousOn
          (simVar_mapsTo_Ici hα₀ ht))).add continuousOn_const).congr fun r _ =>
            (solidTemp_def tc α₀ f₂ r t).symm
      pde_liquid := fun t ht r hr => by
        simpa only [liquidTemp_def] using similarity_pde_of_ode_region tc hα₀ ht hr.1 isOpen_Ioo hr
          (fun ρ hρ => hf1_Ioo _ (simVar_mem_Ioo hα₀ ht hρ))
          (hode.liquid.ode _ (simVar_mem_Ioo hα₀ ht hr))
      pde_solid := fun t ht r hr => by
        simpa only [solidTemp_def] using similarity_pde_of_ode_region tc hα₀ ht
          ((freeBoundary_pos tc hα₀ ht).trans hr) isOpen_Ioi hr
          (fun ρ hρ => hf2_Ioi _ (simVar_mem_Ioi hα₀ ht hρ))
          (hode.solid.ode _ (simVar_mem_Ioi hα₀ ht hr))
      source_axis := fun t ht => by
        have hcont0 : Tendsto (fun r => simVar tc α₀ r t) (𝓝[>] 0) (𝓝 0) := by
          have hc : Tendsto (fun r => simVar tc α₀ r t) (𝓝 0) (𝓝 (simVar tc α₀ 0 t)) :=
            (hcont_sim t).continuousAt.tendsto
          rw [simVar_zero_left] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        have hpos0 : ∀ᶠ r in 𝓝[>] 0, simVar tc α₀ r t ∈ Set.Ioi 0 := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          rw [Set.mem_Ioi, simVar_def]
          exact div_pos (sq_pos_of_pos hr) (simDen_pos tc hα₀ ht)
        have hsim_lim : Tendsto (fun r => simVar tc α₀ r t) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hcont0, hpos0⟩
        have hlim := (hode.liquid.flux_axis.comp hsim_lim).const_mul (tc.lam0 * tc.θm)
        rw [show tc.lam0 * tc.θm * (tc.Q₀ / (tc.lam0 * tc.θm)) = tc.Q₀ by
          field_simp [tc.lam0_pos.ne', tc.θm_pos.ne']] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (freeBoundary_pos tc hα₀ ht)] with r hr
        have htd : HasDerivAt (fun ρ => liquidTemp tc α₀ f₁ ρ t)
            (tc.θm * derivWithin f₁ (Set.Ioc 0 α₀) (simVar tc α₀ r t) *
              (r / (2 * tc.a ^ 2 * α₀ * t))) r :=
          (temp_hasDerivAt_r tc (hf1_Ioo _ (simVar_mem_Ioo hα₀ ht hr))).congr_of_eventuallyEq
            (Eventually.of_forall fun ρ => liquidTemp_def tc α₀ f₁ ρ t)
        dsimp only [Function.comp_def]
        rw [htd.deriv, simVar_def]
        field_simp [ha.ne', hα₀.ne', ht.ne']
      interface_temp := fun t ht => by
        simp [liquidTemp_def, solidTemp_def, simVar_at_freeBoundary tc hα₀.ne' ht,
          hode.liquid.at_alpha0, hode.solid.at_alpha0]
      stefan_cond := fun t ht => by
        have hfb_pos := freeBoundary_pos tc hα₀ ht
        have hsim_eq := simVar_at_freeBoundary tc hα₀.ne' ht
        have hcoef : freeBoundary tc α₀ t / (2 * tc.a ^ 2 * α₀ * t) =
            1 / (tc.a * Real.sqrt t) := by
          rw [freeBoundary_def]
          have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
          field_simp [ha.ne', hα₀.ne', ht.ne', hsqrt_ne]
          nlinarith [Real.mul_self_sqrt ht.le]
        have hr_deriv := hasDerivAt_simVar_r tc α₀ (freeBoundary tc α₀ t) t
        have hf1_base : HasDerivWithinAt f₁ (derivWithin f₁ (Set.Ioc 0 α₀) α₀) (Set.Ioc 0 α₀)
            (simVar tc α₀ (freeBoundary tc α₀ t) t) := by
          rw [hsim_eq]; exact hode.liquid.hasDerivWithin α₀ ⟨hα₀, le_rfl⟩
        have ht1_within : HasDerivWithinAt (fun ρ => liquidTemp tc α₀ f₁ ρ t)
            (tc.θm * derivWithin f₁ (Set.Ioc 0 α₀) α₀ / (tc.a * Real.sqrt t))
            (Set.Ioc 0 (freeBoundary tc α₀ t)) (freeBoundary tc α₀ t) := by
          refine ((hf1_base.comp (freeBoundary tc α₀ t) hr_deriv.hasDerivWithinAt
            (simVar_mapsTo_Ioc hα₀ ht)).const_mul tc.θm |>.add_const tc.θm).congr
            (fun ρ _ => liquidTemp_def tc α₀ f₁ ρ t)
            (liquidTemp_def tc α₀ f₁ _ t) |>.congr_deriv ?_
          rw [hcoef]; ring
        have hf2_base : HasDerivWithinAt f₂ (derivWithin f₂ (Set.Ici α₀) α₀) (Set.Ici α₀)
            (simVar tc α₀ (freeBoundary tc α₀ t) t) := by
          rw [hsim_eq]; exact hode.solid.hasDerivWithin α₀ le_rfl
        have ht2_within : HasDerivWithinAt (fun ρ => solidTemp tc α₀ f₂ ρ t)
            (tc.θm * derivWithin f₂ (Set.Ici α₀) α₀ / (tc.a * Real.sqrt t))
            (Set.Ici (freeBoundary tc α₀ t)) (freeBoundary tc α₀ t) := by
          refine ((hf2_base.comp (freeBoundary tc α₀ t) hr_deriv.hasDerivWithinAt
            (simVar_mapsTo_Ici hα₀ ht)).const_mul tc.θm |>.add_const tc.θm).congr
            (fun ρ _ => solidTemp_def tc α₀ f₂ ρ t)
            (solidTemp_def tc α₀ f₂ _ t) |>.congr_deriv ?_
          rw [hcoef]; ring
        have hα_deriv := hasDerivAt_freeBoundary tc α₀ ht.ne'
        refine ⟨ht1_within.differentiableWithinAt, ht2_within.differentiableWithinAt,
          hα_deriv.differentiableAt, ?_⟩
        rw [ht1_within.derivWithin
            ((uniqueDiffOn_Ioc 0 (freeBoundary tc α₀ t)) _ ⟨hfb_pos, le_rfl⟩),
          ht2_within.derivWithin ((uniqueDiffOn_Ici (freeBoundary tc α₀ t)) _ le_rfl),
          hα_deriv.deriv, hsim_eq]
        have hstef := hode.stefan
        rw [stefanODECond_def] at hstef
        have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
        calc
          -(tc.lam0 * L₁ f₁ α₀) *
              (tc.θm * derivWithin f₁ (Set.Ioc 0 α₀) α₀ / (tc.a * Real.sqrt t)) +
              tc.lam0 * L₂ f₂ α₀ *
                (tc.θm * derivWithin f₂ (Set.Ici α₀) α₀ / (tc.a * Real.sqrt t)) =
              tc.lam0 * tc.θm / (tc.a * Real.sqrt t) *
                (-L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
                  L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀) := by ring
          _ = tc.lam0 * tc.θm / (tc.a * Real.sqrt t) *
                (tc.a ^ 2 * α₀ * (tc.lm * tc.γm / (tc.lam0 * tc.θm))) := by rw [hstef]
          _ = tc.lm * tc.γm * (tc.a * α₀ / Real.sqrt t) := by
                field_simp [tc.lam0_pos.ne', tc.θm_pos.ne', ha.ne', hsqrt_ne]
      far_field := fun t ht => by
        have hsim_top : Tendsto (fun r => simVar tc α₀ r t) atTop atTop := by
          simp only [simVar_def]
          exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (simDen_pos tc hα₀ ht)
        simpa [solidTemp_def] using ((hode.solid.at_top.comp hsim_top).const_mul tc.θm).add_const
          tc.θm
      init_cond := ⟨fun r hr => by
        have hc_pos : 0 < r ^ 2 / (4 * tc.a ^ 2 * α₀) :=
          div_pos (sq_pos_of_pos hr)
            (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha)) hα₀)
        have hsim_top : Tendsto (fun t => simVar tc α₀ r t) (𝓝[>] 0) atTop :=
          (tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos).congr fun t => by
            rw [simVar_def]; ring
        simpa [solidTemp_def] using ((hode.solid.at_top.comp hsim_top).const_mul tc.θm).add_const
          tc.θm, freeBoundary_zero tc α₀⟩ }

/-- Any solution of the integral system (`e25`), (`e26`), (`e31`) yields a classical solution
of the cylindrical Stefan PDE (`e1`)–(`e7`). -/
theorem similarity_solves_stefan_pde (tc : ThermalConstants) {c : GrowthExponents}
    {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀) (f₁ f₂ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hf₁ : ∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η)
    (hf₂ : ∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ)
    (hPhi : Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ = tc.MStar * α₀ ^ 2) :
    IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t)) := by
  have heq := integral_implies_ode (c := c) tc hα₀ f₁ f₂ hL1c hN1c hL1 hN1
    hL2c hN2c hL2 hN2 hf₁ hf₂
  exact ode_solves_stefan_pde tc hα₀ ⟨heq.1, heq.2.1, heq.2.2.mpr hPhi⟩

/-- Specialization of `similarity_solves_stefan_pde` to temperature-dependent conductivity `λ(θ)`
and volumetric heat capacity `(c γ)(θ)` via (`e24`). -/
theorem similarity_solves_stefan_pde_of_physical (tc : ThermalConstants) {c : GrowthExponents}
    (lam cap : ℝ → ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) (f₁ f₂ : ℝ → ℝ)
    (hL1c : ContinuousOn (L_of_lam tc lam f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N_of_cap tc cap f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀,
      c.L1m * s ^ (-c.μ) ≤ L_of_lam tc lam f₁ s ∧ L_of_lam tc lam f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀,
      c.N1m * s ^ (-c.ν) ≤ N_of_cap tc cap f₁ s ∧ N_of_cap tc cap f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hL2c : ContinuousOn (L_of_lam tc lam f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N_of_cap tc cap f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀,
      c.L2m * s ^ c.β ≤ L_of_lam tc lam f₂ s ∧ L_of_lam tc lam f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀,
      c.N2m * s ^ c.σ ≤ N_of_cap tc cap f₂ s ∧ N_of_cap tc cap f₂ s ≤ c.N2M * s ^ c.σ)
    (hf₁ : ∀ η ∈ Set.Icc 0 α₀,
      f₁ η = liquidProfile tc (L_of_lam tc lam) (N_of_cap tc cap) α₀ f₁ η)
    (hf₂ : ∀ ξ ∈ Set.Ici α₀,
      f₂ ξ = solidProfile tc (L_of_lam tc lam) (N_of_cap tc cap) α₀ f₂ ξ)
    (hPhi : Phi tc (L_of_lam tc lam) (N_of_cap tc cap) (L_of_lam tc lam) (N_of_cap tc cap)
      α₀ f₁ f₂ = tc.MStar * α₀ ^ 2) :
    IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => lam (liquidTemp tc α₀ f₁ r t))
      (fun r t => cap (liquidTemp tc α₀ f₁ r t))
      (fun r t => lam (solidTemp tc α₀ f₂ r t))
      (fun r t => cap (solidTemp tc α₀ f₂ r t)) := by
  have hpde := similarity_solves_stefan_pde (c := c) tc hα₀ f₁ f₂ hL1c hN1c hL1 hN1
    hL2c hN2c hL2 hN2 hf₁ hf₂ hPhi
  have hL_eq : ∀ (f : ℝ → ℝ) r t, tc.lam0 * L_of_lam tc lam f (simVar tc α₀ r t) =
      lam (tc.θm * f (simVar tc α₀ r t) + tc.θm) := fun f r t => by
    rw [L_of_lam_def]; field_simp [tc.lam0_pos.ne']
  have hN_eq : ∀ (f : ℝ → ℝ) r t, tc.c₀ * tc.γ₀ * N_of_cap tc cap f (simVar tc α₀ r t) =
      cap (tc.θm * f (simVar tc α₀ r t) + tc.θm) := fun f r t => by
    rw [N_of_cap_def]; field_simp [tc.c₀_pos.ne', tc.γ₀_pos.ne']
  simpa only [hL_eq, hN_eq, liquidTemp_def, solidTemp_def] using hpde

private noncomputable def invVar (tc : ThermalConstants) (α₀ s : ℝ) : ℝ :=
  2 * tc.a * Real.sqrt (α₀ * s)

private theorem simVar_invVar (tc : ThermalConstants) {α₀ s : ℝ} (hα₀ : 0 < α₀) (hs : 0 ≤ s) :
    simVar tc α₀ (invVar tc α₀ s) 1 = s := by
  rw [simVar_def, invVar, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hα₀.le hs)]
  field_simp [tc.a_pos.ne', hα₀.ne']; norm_num; ring

private theorem hasDerivAt_invVar (tc : ThermalConstants) {α₀ s : ℝ} (hα₀ : 0 < α₀) (hs : 0 < s) :
    HasDerivAt (invVar tc α₀) (tc.a * α₀ / Real.sqrt (α₀ * s)) s := by
  have h1 : HasDerivAt (fun u => α₀ * u) α₀ s := by simpa using (hasDerivAt_id s).const_mul α₀
  have h2 : HasDerivAt (fun u => Real.sqrt (α₀ * u)) (1 / (2 * Real.sqrt (α₀ * s)) * α₀) s :=
    (Real.hasDerivAt_sqrt (mul_pos hα₀ hs).ne').comp s h1
  refine (h2.const_mul (2 * tc.a)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => rfl) |>.congr_deriv ?_
  ring

private theorem ode_of_similarity_pde_region (tc : ThermalConstants) {α₀ η : ℝ}
    (hα₀ : 0 < α₀) (hη0 : 0 < η) {f L N : ℝ → ℝ} {U S : Set ℝ}
    (hU_open : IsOpen U) (hUS : U ⊆ S) (hS_ud : UniqueDiffOn ℝ S) (hηU : η ∈ U)
    (hf_diff : ∀ s ∈ U, DifferentiableAt ℝ f s)
    (hU_map : ∀ s ∈ U, invVar tc α₀ s ∈ Set.Ioi 0)
    (hθr : ∀ s ∈ U, deriv (fun ρ => tc.θm * f (simVar tc α₀ ρ 1) + tc.θm) (invVar tc α₀ s) =
      tc.θm * deriv f s * (invVar tc α₀ s / (2 * tc.a ^ 2 * α₀)))
    (hpde : DifferentiableAt ℝ (fun τ => tc.θm * f (simVar tc α₀ (invVar tc α₀ η) τ) + tc.θm) 1 ∧
      DifferentiableAt ℝ (fun ρ => tc.θm * f (simVar tc α₀ ρ 1) + tc.θm) (invVar tc α₀ η) ∧
      DifferentiableAt ℝ (fun ρ => (tc.lam0 * L (simVar tc α₀ ρ 1)) * ρ *
        deriv (fun s => tc.θm * f (simVar tc α₀ s 1) + tc.θm) ρ) (invVar tc α₀ η) ∧
      (tc.c₀ * tc.γ₀ * N (simVar tc α₀ (invVar tc α₀ η) 1)) *
          deriv (fun τ => tc.θm * f (simVar tc α₀ (invVar tc α₀ η) τ) + tc.θm) 1 =
        (1 / invVar tc α₀ η) * deriv (fun ρ =>
          (tc.lam0 * L (simVar tc α₀ ρ 1)) * ρ *
            deriv (fun s => tc.θm * f (simVar tc α₀ s 1) + tc.θm) ρ) (invVar tc α₀ η)) :
    HasDerivAt (fun s => L s * s * derivWithin f S s)
      (-α₀ * tc.a * η * N η * derivWithin f S η) η := by
  have ha := tc.a_pos; have htm := tc.θm_pos; have hlam := tc.lam0_pos
  have hd_eq : ∀ s ∈ U, derivWithin f S s = deriv f s := fun s hs =>
    (hf_diff s hs).derivWithin (hS_ud s (hUS hs))
  have ht_deriv : HasDerivAt (fun τ => tc.θm * f (simVar tc α₀ (invVar tc α₀ η) τ) + tc.θm)
      (tc.θm * deriv f η * (-η)) 1 := by
    have hf_at : HasDerivAt f (deriv f η) (simVar tc α₀ (invVar tc α₀ η) 1) := by
      rw [simVar_invVar tc hα₀ hη0.le]; exact (hf_diff η hηU).hasDerivAt
    simpa [simVar_invVar tc hα₀ hη0.le, mul_assoc] using
      ((hf_at.comp 1 (hasDerivAt_simVar_t tc hα₀.ne' one_ne_zero)).const_mul tc.θm).add_const tc.θm
  have heq := hpde.2.2.2
  rw [ht_deriv.deriv, simVar_invVar tc hα₀ hη0.le] at heq
  have hr_ne : invVar tc α₀ η ≠ 0 := (hU_map η hηU).ne'
  have hflux_val : deriv (fun ρ => tc.lam0 * L (simVar tc α₀ ρ 1) * ρ *
      deriv (fun s => tc.θm * f (simVar tc α₀ s 1) + tc.θm) ρ) (invVar tc α₀ η) =
      invVar tc α₀ η * (tc.c₀ * tc.γ₀ * N η) * (-tc.θm * η * deriv f η) := by
    field_simp [hr_ne] at heq ⊢; linarith
  have hflux_at : HasDerivAt (fun ρ => tc.lam0 * L (simVar tc α₀ ρ 1) * ρ *
      deriv (fun s => tc.θm * f (simVar tc α₀ s 1) + tc.θm) ρ)
      (invVar tc α₀ η * (tc.c₀ * tc.γ₀ * N η) * (-tc.θm * η * deriv f η)) (invVar tc α₀ η) := by
    rw [← hflux_val]; exact hpde.2.2.1.hasDerivAt
  have hcomp := (hflux_at.comp η (hasDerivAt_invVar tc hα₀ hη0)).const_mul
    (1 / (2 * tc.lam0 * tc.θm))
  have hcongr : (fun s => (1 / (2 * tc.lam0 * tc.θm)) *
      (tc.lam0 * L (simVar tc α₀ (invVar tc α₀ s) 1) * invVar tc α₀ s *
        deriv (fun u => tc.θm * f (simVar tc α₀ u 1) + tc.θm) (invVar tc α₀ s))) =ᶠ[𝓝 η]
      (fun s => L s * s * derivWithin f S s) := by
    filter_upwards [hU_open.mem_nhds hηU] with s hs
    have hs0 : 0 < s := by
      have := hU_map s hs
      rw [Set.mem_Ioi, invVar] at this
      by_contra hle; push Not at hle
      have hsq : Real.sqrt (α₀ * s) = 0 :=
        Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos hα₀.le hle)
      rw [hsq, mul_zero] at this; exact (lt_irrefl 0) this
    rw [hθr s hs, simVar_invVar tc hα₀ hs0.le, hd_eq s hs]
    have hsq : Real.sqrt (α₀ * s) ^ 2 = α₀ * s := Real.sq_sqrt (mul_pos hα₀ hs0).le
    have hne : Real.sqrt (α₀ * s) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hα₀ hs0)).ne'
    dsimp only [invVar]
    field_simp [hlam.ne', htm.ne', ha.ne', hα₀.ne', hne]; rw [hsq]; ring
  refine (hcomp.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [hd_eq η hηU]
  have ha_eq : tc.lam0 = tc.a * (tc.c₀ * tc.γ₀) := by
    rw [ThermalConstants.a_def]; field_simp [tc.c₀_pos.ne', tc.γ₀_pos.ne']
  have hne : Real.sqrt (α₀ * η) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hα₀ hη0)).ne'
  dsimp only [invVar]; rw [ha_eq]
  field_simp [ha.ne', htm.ne', tc.c₀_pos.ne', tc.γ₀_pos.ne', hne]

/-- Converse within the similarity class: if the similarity ansatz (`e16`)–(`e17`) solves the
cylindrical Stefan PDE (`e1`)–(`e7`), then `(f₁, f₂)` solves the ODE system (`e18`)–(`e23`). -/
theorem similarity_ode_of_stefan_pde (tc : ThermalConstants) {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ}
    {α₀ : ℝ} (hα₀ : 0 < α₀) {f₁ f₂ : ℝ → ℝ}
    (hpde : IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t))) :
    IsSimilarityODESol tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ := by
  have ha := tc.a_pos; have htm := tc.θm_pos; have hlam := tc.lam0_pos
  have hcont_inv : Continuous (invVar tc α₀) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have hmaps_Icc : Set.MapsTo (invVar tc α₀) (Set.Icc 0 α₀) (Set.Icc 0 (freeBoundary tc α₀ 1)) :=
    fun s hs => ⟨mul_nonneg (mul_nonneg (by norm_num) ha.le) (Real.sqrt_nonneg _), by
      dsimp only [invVar]; rw [freeBoundary_def, Real.sqrt_one, mul_one]
      have hle : Real.sqrt (α₀ * s) ≤ α₀ := calc
        Real.sqrt (α₀ * s) ≤ Real.sqrt (α₀ * α₀) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 hα₀.le)
        _ = α₀ := by rw [← sq, Real.sqrt_sq hα₀.le]
      nlinarith [ha]⟩
  have hmaps_Ioc : Set.MapsTo (invVar tc α₀) (Set.Ioc 0 α₀) (Set.Ioc 0 (freeBoundary tc α₀ 1)) :=
    fun s hs => ⟨mul_pos (mul_pos (by norm_num) ha) (Real.sqrt_pos.2 (mul_pos hα₀ hs.1)),
      (hmaps_Icc ⟨hs.1.le, hs.2⟩).2⟩
  have hmaps_Ioo : ∀ s ∈ Set.Ioo 0 α₀, invVar tc α₀ s ∈ Set.Ioo 0 (freeBoundary tc α₀ 1) :=
    fun s hs => ⟨(hmaps_Ioc ⟨hs.1, hs.2.le⟩).1, by
      dsimp only [invVar]; rw [freeBoundary_def, Real.sqrt_one, mul_one]
      have hlt : Real.sqrt (α₀ * s) < α₀ := calc
        Real.sqrt (α₀ * s) < Real.sqrt (α₀ * α₀) :=
          Real.sqrt_lt_sqrt (mul_pos hα₀ hs.1).le (mul_lt_mul_of_pos_left hs.2 hα₀)
        _ = α₀ := by rw [← sq, Real.sqrt_sq hα₀.le]
      nlinarith [ha]⟩
  have hmaps_Ici : Set.MapsTo (invVar tc α₀) (Set.Ici α₀) (Set.Ici (freeBoundary tc α₀ 1)) :=
    fun s hs => by
      rw [Set.mem_Ici, invVar, freeBoundary_def, Real.sqrt_one, mul_one]
      have hle : α₀ ≤ Real.sqrt (α₀ * s) := calc
        α₀ = Real.sqrt (α₀ * α₀) := by rw [← sq, Real.sqrt_sq hα₀.le]
        _ ≤ Real.sqrt (α₀ * s) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.out hα₀.le)
      nlinarith [ha]
  have hmaps_Ioi : ∀ s ∈ Set.Ioi α₀, invVar tc α₀ s ∈ Set.Ioi (freeBoundary tc α₀ 1) :=
    fun s hs => by
      rw [Set.mem_Ioi, invVar, freeBoundary_def, Real.sqrt_one, mul_one]
      have hlt : α₀ < Real.sqrt (α₀ * s) := calc
        α₀ = Real.sqrt (α₀ * α₀) := by rw [← sq, Real.sqrt_sq hα₀.le]
        _ < Real.sqrt (α₀ * s) :=
          Real.sqrt_lt_sqrt (mul_self_nonneg α₀) (mul_lt_mul_of_pos_left hs.out hα₀)
      nlinarith [ha]
  have hf1_eq : ∀ s ≥ 0, f₁ s = (liquidTemp tc α₀ f₁ (invVar tc α₀ s) 1 - tc.θm) / tc.θm :=
    fun s hs => by rw [liquidTemp_def, simVar_invVar tc hα₀ hs]; field_simp [htm.ne']; ring
  have hf2_eq : ∀ s ≥ 0, f₂ s = (solidTemp tc α₀ f₂ (invVar tc α₀ s) 1 - tc.θm) / tc.θm :=
    fun s hs => by rw [solidTemp_def, simVar_invVar tc hα₀ hs]; field_simp [htm.ne']; ring
  have hcont2 : ContinuousOn f₂ (Set.Ici α₀) :=
    ((((hpde.cont_solid 1 one_pos).comp hcont_inv.continuousOn hmaps_Ici).sub
      continuousOn_const).div_const tc.θm).congr fun s hs => hf2_eq s (hα₀.le.trans hs)
  have hf1_diff : ∀ η ∈ Set.Ioo 0 α₀, DifferentiableAt ℝ f₁ η := by
    intro η hη
    refine (((hpde.pde_liquid 1 one_pos (invVar tc α₀ η) (hmaps_Ioo η hη)).2.1.comp η
      (hasDerivAt_invVar tc hα₀ hη.1).differentiableAt).sub_const tc.θm |>.div_const
        tc.θm).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hη] with s hs
    exact hf1_eq s hs.1.le
  have hf2_diff : ∀ ξ ∈ Set.Ioi α₀, DifferentiableAt ℝ f₂ ξ := by
    intro ξ hξ
    refine (((hpde.pde_solid 1 one_pos (invVar tc α₀ ξ) (hmaps_Ioi ξ hξ)).2.1.comp ξ
      (hasDerivAt_invVar tc hα₀ (hα₀.trans hξ)).differentiableAt).sub_const tc.θm |>.div_const
        tc.θm).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hξ] with s hs
    exact hf2_eq s (hα₀.trans hs).le
  have hθ1_r : ∀ s ∈ Set.Ioo 0 α₀,
      deriv (fun ρ => tc.θm * f₁ (simVar tc α₀ ρ 1) + tc.θm) (invVar tc α₀ s) =
        tc.θm * deriv f₁ s * (invVar tc α₀ s / (2 * tc.a ^ 2 * α₀)) := fun s hs => by
    have hd := temp_hasDerivAt_r tc (f' := deriv f₁ s) (by
      rw [simVar_invVar tc hα₀ hs.1.le]; exact (hf1_diff s hs).hasDerivAt)
    simpa [simVar_invVar tc hα₀ hs.1.le] using hd.deriv
  have hθ2_r : ∀ s ∈ Set.Ioi α₀,
      deriv (fun ρ => tc.θm * f₂ (simVar tc α₀ ρ 1) + tc.θm) (invVar tc α₀ s) =
        tc.θm * deriv f₂ s * (invVar tc α₀ s / (2 * tc.a ^ 2 * α₀)) := fun s hs => by
    have hd := temp_hasDerivAt_r tc (f' := deriv f₂ s) (by
      rw [simVar_invVar tc hα₀ (hα₀.trans hs).le]; exact (hf2_diff s hs).hasDerivAt)
    simpa [simVar_invVar tc hα₀ (hα₀.trans hs).le] using hd.deriv
  have hdw1 : ∀ η ∈ Set.Ioc 0 α₀,
      HasDerivWithinAt f₁ (derivWithin f₁ (Set.Ioc 0 α₀) η) (Set.Ioc 0 α₀) η := by
    intro η hη
    rcases eq_or_lt_of_le hη.2 with hEq | hlt
    · have hinv_at : invVar tc α₀ α₀ = freeBoundary tc α₀ 1 := by
        rw [invVar, freeBoundary_def, Real.sqrt_one, mul_one, ← sq, Real.sqrt_sq hα₀.le]
      have hθ : DifferentiableWithinAt ℝ (fun ρ => liquidTemp tc α₀ f₁ ρ 1)
          (Set.Ioc 0 (freeBoundary tc α₀ 1)) (invVar tc α₀ α₀) := by
        rw [hinv_at]; exact (hpde.stefan_cond 1 one_pos).1
      have hf := (((hθ.hasDerivWithinAt.comp α₀ (hasDerivAt_invVar tc hα₀ hα₀).hasDerivWithinAt
        hmaps_Ioc).sub_const tc.θm).div_const tc.θm).congr
          (fun s hs => hf1_eq s hs.1.le) (hf1_eq α₀ hα₀.le)
      rw [hEq, hf.derivWithin ((uniqueDiffOn_Ioc 0 α₀) α₀ ⟨hα₀, le_rfl⟩)]
      exact hf
    · exact (hf1_diff η ⟨hη.1, hlt⟩).hasDerivAt.hasDerivWithinAt.congr_deriv
        ((hf1_diff η ⟨hη.1, hlt⟩).derivWithin ((uniqueDiffOn_Ioc 0 α₀) η hη)).symm
  have hdw2 : ∀ ξ ∈ Set.Ici α₀,
      HasDerivWithinAt f₂ (derivWithin f₂ (Set.Ici α₀) ξ) (Set.Ici α₀) ξ := by
    intro ξ hξ
    rcases eq_or_lt_of_le hξ with hEq | hlt
    · have hinv_at : invVar tc α₀ α₀ = freeBoundary tc α₀ 1 := by
        rw [invVar, freeBoundary_def, Real.sqrt_one, mul_one, ← sq, Real.sqrt_sq hα₀.le]
      have hθ : DifferentiableWithinAt ℝ (fun ρ => solidTemp tc α₀ f₂ ρ 1)
          (Set.Ici (freeBoundary tc α₀ 1)) (invVar tc α₀ α₀) := by
        rw [hinv_at]; exact (hpde.stefan_cond 1 one_pos).2.1
      have hf := (((hθ.hasDerivWithinAt.comp α₀ (hasDerivAt_invVar tc hα₀ hα₀).hasDerivWithinAt
        hmaps_Ici).sub_const tc.θm).div_const tc.θm).congr
          (fun s hs => hf2_eq s (hα₀.le.trans hs.out)) (hf2_eq α₀ hα₀.le)
      rw [← hEq, hf.derivWithin ((uniqueDiffOn_Ici α₀) α₀ le_rfl)]
      exact hf
    · exact (hf2_diff ξ hlt).hasDerivAt.hasDerivWithinAt.congr_deriv
        ((hf2_diff ξ hlt).derivWithin ((uniqueDiffOn_Ici α₀) ξ hξ)).symm
  have htop : Tendsto f₂ atTop (𝓝 (-1)) := by
    have hinv_top : Tendsto (invVar tc α₀) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hα₀)).const_mul_atTop
        (mul_pos (by norm_num) ha)
    have hlim := (((hpde.far_field 1 one_pos).comp hinv_top).sub_const tc.θm).div_const tc.θm
    rw [show (0 - tc.θm) / tc.θm = -1 by field_simp [htm.ne']; ring] at hlim
    exact hlim.congr' ((eventually_ge_atTop 0).mono fun s hs => (hf2_eq s hs).symm)
  refine
    { liquid :=
        { cont := (((hpde.cont_liquid 1 one_pos).comp hcont_inv.continuousOn hmaps_Icc).sub
            continuousOn_const).div_const tc.θm |>.congr fun s hs => hf1_eq s hs.1
          hasDerivWithin := hdw1
          ode := fun η hη => by
            simpa only [liquidTemp_def] using ode_of_similarity_pde_region tc hα₀ hη.1 isOpen_Ioo
              Set.Ioo_subset_Ioc_self (uniqueDiffOn_Ioc 0 α₀) hη hf1_diff
              (fun s hs => (hmaps_Ioo s hs).1) hθ1_r
              (hpde.pde_liquid 1 one_pos (invVar tc α₀ η) (hmaps_Ioo η hη))
          flux_axis := by
            have hcont0 : Tendsto (invVar tc α₀) (𝓝[>] 0) (𝓝 0) := by
              have h0 : invVar tc α₀ 0 = 0 := by simp [invVar]
              have hc : Tendsto (invVar tc α₀) (𝓝 0) (𝓝 (invVar tc α₀ 0)) :=
                hcont_inv.continuousAt.tendsto
              rw [h0] at hc
              exact hc.mono_left nhdsWithin_le_nhds
            have hpos0 : ∀ᶠ s in 𝓝[>] 0, invVar tc α₀ s ∈ Set.Ioi 0 := by
              filter_upwards [self_mem_nhdsWithin] with s hs
              exact mul_pos (mul_pos (by norm_num) ha) (Real.sqrt_pos.2 (mul_pos hα₀ hs))
            have hinv_lim : Tendsto (invVar tc α₀) (𝓝[>] 0) (𝓝[>] 0) :=
              tendsto_nhdsWithin_iff.2 ⟨hcont0, hpos0⟩
            have hlim := ((hpde.source_axis 1 one_pos).comp hinv_lim).div_const (tc.lam0 * tc.θm)
            refine hlim.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hα₀] with s hs
            have hd1 : derivWithin f₁ (Set.Ioc 0 α₀) s = deriv f₁ s :=
              (hf1_diff s hs).derivWithin ((uniqueDiffOn_Ioc 0 α₀) s ⟨hs.1, hs.2.le⟩)
            have hθ := hθ1_r s hs
            simp only [← liquidTemp_def] at hθ
            dsimp only [Function.comp_def]
            rw [hθ, simVar_invVar tc hα₀ hs.1.le, hd1]
            have hsq : Real.sqrt (α₀ * s) ^ 2 = α₀ * s := Real.sq_sqrt (mul_pos hα₀ hs.1).le
            have hne : Real.sqrt (α₀ * s) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hα₀ hs.1)).ne'
            dsimp only [invVar]
            field_simp [hlam.ne', htm.ne', ha.ne', hα₀.ne', hne]; rw [hsq]; ring
          at_alpha0 := by
            have h := (hpde.interface_temp 1 one_pos).1
            rw [liquidTemp_def, simVar_at_freeBoundary tc hα₀.ne' one_pos] at h
            nlinarith [htm] }
      solid :=
        { cont := hcont2
          bdd := by
            obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 htop 1 one_pos
            obtain ⟨K, hK⟩ := ((isCompact_Icc (a := α₀) (b := max α₀ M)).image_of_continuousOn
              (continuous_abs.comp_continuousOn
                (hcont2.mono Set.Icc_subset_Ici_self))).bddAbove
            refine ⟨max 2 K, fun ξ hξ => ?_⟩
            rcases le_or_gt ξ (max α₀ M) with hle | hgt
            · exact le_trans (hK ⟨ξ, ⟨hξ, hle⟩, rfl⟩) (le_max_right _ _)
            · have hdist := hM ξ ((le_max_right α₀ M).trans hgt.le)
              rw [Real.dist_eq] at hdist
              have := abs_sub_abs_le_abs_sub (f₂ ξ) (-1)
              rw [abs_neg, abs_one] at this
              exact le_trans (by linarith) (le_max_left _ _)
          hasDerivWithin := hdw2
          ode := fun ξ hξ => by
            simpa only [solidTemp_def] using ode_of_similarity_pde_region tc hα₀ (hα₀.trans hξ)
              isOpen_Ioi Set.Ioi_subset_Ici_self (uniqueDiffOn_Ici α₀) hξ hf2_diff
              (fun s hs => (freeBoundary_pos tc hα₀ one_pos).trans (hmaps_Ioi s hs)) hθ2_r
              (hpde.pde_solid 1 one_pos (invVar tc α₀ ξ) (hmaps_Ioi ξ hξ))
          at_alpha0 := by
            have h := (hpde.interface_temp 1 one_pos).2
            rw [solidTemp_def, simVar_at_freeBoundary tc hα₀.ne' one_pos] at h
            nlinarith [htm]
          at_top := htop }
      stefan := by
        have hsc := hpde.stefan_cond 1 one_pos
        have hfb_pos := freeBoundary_pos tc hα₀ one_pos
        have hsim_eq := simVar_at_freeBoundary tc hα₀.ne' one_pos
        have hcoef : freeBoundary tc α₀ 1 / (2 * tc.a ^ 2 * α₀ * 1) = 1 / tc.a := by
          rw [freeBoundary_def, Real.sqrt_one, mul_one]; field_simp [ha.ne', hα₀.ne']
        have hr_deriv := hasDerivAt_simVar_r tc α₀ (freeBoundary tc α₀ 1) 1
        have hf1_base : HasDerivWithinAt f₁ (derivWithin f₁ (Set.Ioc 0 α₀) α₀) (Set.Ioc 0 α₀)
            (simVar tc α₀ (freeBoundary tc α₀ 1) 1) := by
          rw [hsim_eq]; exact hdw1 α₀ ⟨hα₀, le_rfl⟩
        have ht1_within : HasDerivWithinAt (fun ρ => liquidTemp tc α₀ f₁ ρ 1)
            (tc.θm * derivWithin f₁ (Set.Ioc 0 α₀) α₀ / tc.a)
            (Set.Ioc 0 (freeBoundary tc α₀ 1)) (freeBoundary tc α₀ 1) := by
          refine (((hf1_base.comp (freeBoundary tc α₀ 1) hr_deriv.hasDerivWithinAt
            (simVar_mapsTo_Ioc hα₀ one_pos)).const_mul tc.θm |>.add_const tc.θm).congr
            (fun ρ _ => liquidTemp_def tc α₀ f₁ ρ 1)
            (liquidTemp_def tc α₀ f₁ _ 1)).congr_deriv ?_
          rw [hcoef]; ring
        have hf2_base : HasDerivWithinAt f₂ (derivWithin f₂ (Set.Ici α₀) α₀) (Set.Ici α₀)
            (simVar tc α₀ (freeBoundary tc α₀ 1) 1) := by
          rw [hsim_eq]; exact hdw2 α₀ le_rfl
        have ht2_within : HasDerivWithinAt (fun ρ => solidTemp tc α₀ f₂ ρ 1)
            (tc.θm * derivWithin f₂ (Set.Ici α₀) α₀ / tc.a)
            (Set.Ici (freeBoundary tc α₀ 1)) (freeBoundary tc α₀ 1) := by
          refine (((hf2_base.comp (freeBoundary tc α₀ 1) hr_deriv.hasDerivWithinAt
            (simVar_mapsTo_Ici hα₀ one_pos)).const_mul tc.θm |>.add_const tc.θm).congr
            (fun ρ _ => solidTemp_def tc α₀ f₂ ρ 1)
            (solidTemp_def tc α₀ f₂ _ 1)).congr_deriv ?_
          rw [hcoef]; ring
        have hα_deriv : deriv (freeBoundary tc α₀) 1 = tc.a * α₀ := by
          simpa using (hasDerivAt_freeBoundary tc α₀ one_ne_zero).deriv
        have heq := hsc.2.2.2
        rw [hsim_eq,
          ht1_within.derivWithin ((uniqueDiffOn_Ioc 0 (freeBoundary tc α₀ 1)) _ ⟨hfb_pos, le_rfl⟩),
          ht2_within.derivWithin ((uniqueDiffOn_Ici (freeBoundary tc α₀ 1)) _ le_rfl),
          hα_deriv] at heq
        rw [stefanODECond_def]
        have hfact : tc.lam0 * tc.θm / tc.a *
            (-L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
              L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀) =
            tc.lm * tc.γm * (tc.a * α₀) := by
          calc
            tc.lam0 * tc.θm / tc.a *
                (-L₁ f₁ α₀ * derivWithin f₁ (Set.Ioc 0 α₀) α₀ +
                  L₂ f₂ α₀ * derivWithin f₂ (Set.Ici α₀) α₀) =
                -(tc.lam0 * L₁ f₁ α₀) * (tc.θm * derivWithin f₁ (Set.Ioc 0 α₀) α₀ / tc.a) +
                  tc.lam0 * L₂ f₂ α₀ * (tc.θm * derivWithin f₂ (Set.Ici α₀) α₀ / tc.a) := by ring
            _ = tc.lm * tc.γm * (tc.a * α₀) := heq
        field_simp [hlam.ne', htm.ne', ha.ne'] at hfact ⊢
        linear_combination hfact }

/-- Full reduction from the cylindrical Stefan PDE (`e1`)–(`e7`) back to the integral system
(`e25`), (`e26`), (`e31`) inside the similarity ansatz (`e16`)–(`e17`). -/
theorem similarity_integral_of_stefan_pde (tc : ThermalConstants) {c : GrowthExponents}
    {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀) (f₁ f₂ : ℝ → ℝ)
    (hL1c : ContinuousOn (L₁ f₁) (Set.Ioc 0 α₀))
    (hN1c : ContinuousOn (N₁ f₁) (Set.Ioc 0 α₀))
    (hL1 : ∀ s ∈ Set.Ioc 0 α₀, c.L1m * s ^ (-c.μ) ≤ L₁ f₁ s ∧ L₁ f₁ s ≤ c.L1M * s ^ (-c.μ))
    (hN1 : ∀ s ∈ Set.Ioc 0 α₀, c.N1m * s ^ (-c.ν) ≤ N₁ f₁ s ∧ N₁ f₁ s ≤ c.N1M * s ^ (-c.ν))
    (hL2c : ContinuousOn (L₂ f₂) (Set.Ici α₀))
    (hN2c : ContinuousOn (N₂ f₂) (Set.Ici α₀))
    (hL2 : ∀ s ∈ Set.Ici α₀, c.L2m * s ^ c.β ≤ L₂ f₂ s ∧ L₂ f₂ s ≤ c.L2M * s ^ c.β)
    (hN2 : ∀ s ∈ Set.Ici α₀, c.N2m * s ^ c.σ ≤ N₂ f₂ s ∧ N₂ f₂ s ≤ c.N2M * s ^ c.σ)
    (hpde : IsStefanPDESol tc (liquidTemp tc α₀ f₁) (solidTemp tc α₀ f₂) (freeBoundary tc α₀)
      (fun r t => tc.lam0 * L₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₁ f₁ (simVar tc α₀ r t))
      (fun r t => tc.lam0 * L₂ f₂ (simVar tc α₀ r t))
      (fun r t => tc.c₀ * tc.γ₀ * N₂ f₂ (simVar tc α₀ r t))) :
    (∀ η ∈ Set.Icc 0 α₀, f₁ η = liquidProfile tc L₁ N₁ α₀ f₁ η) ∧
      (∀ ξ ∈ Set.Ici α₀, f₂ ξ = solidProfile tc L₂ N₂ α₀ f₂ ξ) ∧
      Phi tc L₁ N₁ L₂ N₂ α₀ f₁ f₂ = tc.MStar * α₀ ^ 2 :=
  ode_implies_integral (c := c) tc hα₀ f₁ f₂ hL1c hN1c hL1 hN1 hL2c hN2c hL2 hN2
    (similarity_ode_of_stefan_pde tc hα₀ hpde)

end SimilarityTransformAndPDE

end Papers.arxiv_2311_03086

end
