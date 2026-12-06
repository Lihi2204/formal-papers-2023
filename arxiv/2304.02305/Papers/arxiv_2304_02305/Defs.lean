module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Core Definitions for Forward-Backward-Forward Bistable Wavefronts

Core mathematical definitions and foundational API lemmas for reaction-diffusion-convection
equations of forward-backward-forward bistable type, wavefront profiles, singular first-order
boundary value problems, difference quotients and their integral means, and the two-group
biological model with biased movements.

## Main declarations

- `IsForwardBackwardBistable`: general framework assumptions on `(α, γ, β, f, D, g)`.
- `IsWavefront`, `admissibleSpeeds`: decreasing wavefront profiles solving the
  reaction-diffusion-convection ODE and the set of admissible wave speeds.
- `IsSingularBVP`: the reduced singular first-order boundary value problem on `[0, 1]`.
- `diffQuot`, `intMeanDiffQuot`: difference quotient `δ(F, φ₀)` and its integral mean
  `Δ(F, φ₀)`, with continuity, mean value property, supremum comparison, and strict-concavity
  identities.
- `modelF`, `modelD`, `modelG`, `IsModelAdmissible`: functions, dimensionless parameters, and
  admissibility for the biological model.

## Source correspondence

Formalizes definitions and foundational properties from `arXiv:2304.02305v1`
(`BCM5-arxiv-april2023.tex`):
- Assumptions Eq. (1.4), `(f)`, `(D)`, `(g)`: `IsForwardBackwardBistable`.
- Wavefront equations Eqs. (1.2), (1.3): `IsWavefront`, `admissibleSpeeds`,
  `IsWavefront.hasDerivAt_flux_of_D_ne_zero`, `IsWavefront.distributional_ode`,
  `IsWavefront.shift`.
- Singular first-order BVP Eq. (3.13): `IsSingularBVP`, `IsSingularBVP.hasDerivAt_of_mem`.
- Difference quotient Eq. (3.3), integral mean, Eq. (3.4), and
  Remark 3.1 (Eqs. (3.8), (3.9)):
  `diffQuot`, `intMeanDiffQuot`, `exists_intMeanDiffQuot_eq_diffQuot`,
  `sSup_intMeanDiffQuot_le_sSup_diffQuot`, `sSup_sqrt_intMeanDiffQuot_le_sSup_sqrt_diffQuot`,
  `sInf_diffQuot_eq_of_strictConcaveOn`, `sSup_diffQuot_eq_of_strictConcaveOn`,
  `sInf_diffQuot_sub_sSup_diffQuot_pos_of_strictConcaveOn`.
- Biological model coefficients Eqs. (2.10)–(2.12),
  parameters Eqs. (2.13), (2.14), (2.15)–(2.17),
  (2.18), (2.19), (4.1), (4.2)–(4.4),
  and Eq. (4.5).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2304_02305

/-! ## Section 1: General Framework Assumptions -/

/-- General forward-backward-forward bistable assumptions on thresholds `0 < α < γ < β < 1`
and `C¹([0, 1])` coefficients `f`, `D`, `g`:
- `D > 0` on `[0, α) ∪ (β, 1]` and `D < 0` on `(α, β)`;
- `g < 0` on `(0, γ)`, `g > 0` on `(γ, 1)`, and `g(0) = g(γ) = g(1) = 0`. -/
@[nolint defsWithUnderscore]
def IsForwardBackwardBistable (α γ β : ℝ) (f D g : ℝ → ℝ) : Prop :=
  0 < α ∧ α < γ ∧ γ < β ∧ β < 1 ∧
  ContDiffOn ℝ 1 f (Icc 0 1) ∧
  ContDiffOn ℝ 1 D (Icc 0 1) ∧
  (∀ u ∈ Ico 0 α, 0 < D u) ∧ (∀ u ∈ Ioo α β, D u < 0) ∧ (∀ u ∈ Ioc β 1, 0 < D u) ∧
  ContDiffOn ℝ 1 g (Icc 0 1) ∧
  (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u) ∧ g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0

/-- Definitional unfolding of `IsForwardBackwardBistable`. -/
lemma isForwardBackwardBistable_def {α γ β : ℝ} {f D g : ℝ → ℝ} :
    IsForwardBackwardBistable α γ β f D g =
      (0 < α ∧ α < γ ∧ γ < β ∧ β < 1 ∧
        ContDiffOn ℝ 1 f (Icc 0 1) ∧
        ContDiffOn ℝ 1 D (Icc 0 1) ∧
        (∀ u ∈ Ico 0 α, 0 < D u) ∧ (∀ u ∈ Ioo α β, D u < 0) ∧ (∀ u ∈ Ioc β 1, 0 < D u) ∧
        ContDiffOn ℝ 1 g (Icc 0 1) ∧
        (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u) ∧
        g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0) := by
  rfl

@[simp, grind =]
lemma isForwardBackwardBistable_iff {α γ β : ℝ} {f D g : ℝ → ℝ} :
    IsForwardBackwardBistable α γ β f D g ↔
      0 < α ∧ α < γ ∧ γ < β ∧ β < 1 ∧
      ContDiffOn ℝ 1 f (Icc 0 1) ∧
      ContDiffOn ℝ 1 D (Icc 0 1) ∧
      (∀ u ∈ Ico 0 α, 0 < D u) ∧ (∀ u ∈ Ioo α β, D u < 0) ∧ (∀ u ∈ Ioc β 1, 0 < D u) ∧
      ContDiffOn ℝ 1 g (Icc 0 1) ∧
      (∀ u ∈ Ioo 0 γ, g u < 0) ∧ (∀ u ∈ Ioo γ 1, 0 < g u) ∧
      g 0 = 0 ∧ g γ = 0 ∧ g 1 = 0 :=
  Iff.rfl

section GeneralFramework

variable {α γ β : ℝ} {f D g : ℝ → ℝ}

/-- The convection function `f` is continuous on `[0, 1]`. -/
lemma IsForwardBackwardBistable.continuousOn_f (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn f (Icc 0 1) :=
  h.2.2.2.2.1.continuousOn

/-- The diffusivity `D` is continuous on `[0, 1]`. -/
lemma IsForwardBackwardBistable.continuousOn_D (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn D (Icc 0 1) :=
  h.2.2.2.2.2.1.continuousOn

/-- The reaction function `g` is continuous on `[0, 1]`. -/
lemma IsForwardBackwardBistable.continuousOn_g (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn g (Icc 0 1) :=
  h.2.2.2.2.2.2.2.2.2.1.continuousOn

private lemma hasDerivAt_of_contDiffOn_Icc {F : ℝ → ℝ} {a b u : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hu : u ∈ Ioo a b) :
    HasDerivAt F (deriv F u) u :=
  ((hF.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hu.1 hu.2)).hasDerivAt

private lemma continuousOn_deriv_Ioo_of_contDiffOn_Icc {F : ℝ → ℝ} {a b : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) :
    ContinuousOn (deriv F) (Ioo a b) :=
  (hF.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- The convection function `f` is differentiable at every interior point `u ∈ (0, 1)`. -/
lemma IsForwardBackwardBistable.hasDerivAt_f (h : IsForwardBackwardBistable α γ β f D g)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt f (deriv f u) u :=
  hasDerivAt_of_contDiffOn_Icc h.2.2.2.2.1 hu

/-- The diffusivity `D` is differentiable at every interior point `u ∈ (0, 1)`. -/
lemma IsForwardBackwardBistable.hasDerivAt_D (h : IsForwardBackwardBistable α γ β f D g)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt D (deriv D u) u :=
  hasDerivAt_of_contDiffOn_Icc h.2.2.2.2.2.1 hu

/-- The reaction function `g` is differentiable at every interior point `u ∈ (0, 1)`. -/
lemma IsForwardBackwardBistable.hasDerivAt_g (h : IsForwardBackwardBistable α γ β f D g)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt g (deriv g u) u :=
  hasDerivAt_of_contDiffOn_Icc h.2.2.2.2.2.2.2.2.2.1 hu

/-- The derivative `deriv f` is continuous on `(0, 1)`. -/
lemma IsForwardBackwardBistable.continuousOn_deriv_f_Ioo
    (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (deriv f) (Ioo 0 1) :=
  continuousOn_deriv_Ioo_of_contDiffOn_Icc h.2.2.2.2.1

/-- The derivative `deriv D` is continuous on `(0, 1)`. -/
lemma IsForwardBackwardBistable.continuousOn_deriv_D_Ioo
    (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (deriv D) (Ioo 0 1) :=
  continuousOn_deriv_Ioo_of_contDiffOn_Icc h.2.2.2.2.2.1

/-- The derivative `deriv g` is continuous on `(0, 1)`. -/
lemma IsForwardBackwardBistable.continuousOn_deriv_g_Ioo
    (h : IsForwardBackwardBistable α γ β f D g) :
    ContinuousOn (deriv g) (Ioo 0 1) :=
  continuousOn_deriv_Ioo_of_contDiffOn_Icc h.2.2.2.2.2.2.2.2.2.1

/-- The diffusivity `D` vanishes at `α`. -/
lemma IsForwardBackwardBistable.D_alpha_eq_zero (h : IsForwardBackwardBistable α γ β f D g) :
    D α = 0 := by
  rcases h with ⟨h0α, hαγ, hγβ, hβ1, _, hD, hDpos1, hDneg, _, _, _, _, _, _, _⟩
  have hαIcc : α ∈ Icc (0 : ℝ) 1 := ⟨h0α.le, by linarith⟩
  have hcont : ContinuousAt D α := hD.continuousOn.continuousAt (Icc_mem_nhds h0α (by linarith))
  have hle : D α ≤ 0 := by
    have hmem : Ioo α β ∈ 𝓝[>] α := Ioo_mem_nhdsGT (hαγ.trans hγβ)
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem fun u hu ↦ (hDneg u hu).le)
  have hge : 0 ≤ D α := by
    have hmem : Ico 0 α ∈ 𝓝[<] α := Ico_mem_nhdsLT h0α
    exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem fun u hu ↦ (hDpos1 u hu).le)
  exact le_antisymm hle hge

/-- The diffusivity `D` vanishes at `β`. -/
lemma IsForwardBackwardBistable.D_beta_eq_zero (h : IsForwardBackwardBistable α γ β f D g) :
    D β = 0 := by
  rcases h with ⟨h0α, hαγ, hγβ, hβ1, _, hD, _, hDneg, hDpos2, _, _, _, _, _, _⟩
  have hcont : ContinuousAt D β := hD.continuousOn.continuousAt (Icc_mem_nhds (by linarith) hβ1)
  have hle : D β ≤ 0 := by
    have hmem : Ioo α β ∈ 𝓝[<] β := Ioo_mem_nhdsLT (hαγ.trans hγβ)
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem fun u hu ↦ (hDneg u hu).le)
  have hge : 0 ≤ D β := by
    have hmem : Ioc β 1 ∈ 𝓝[>] β := Ioc_mem_nhdsGT hβ1
    exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem fun u hu ↦ (hDpos2 u hu).le)
  exact le_antisymm hle hge

/-- The derivative `deriv D α` is nonpositive since `D` crosses from positive to negative at `α`. -/
lemma IsForwardBackwardBistable.deriv_D_alpha_nonpos (h : IsForwardBackwardBistable α γ β f D g) :
    deriv D α ≤ 0 := by
  have hDα : D α = 0 := h.D_alpha_eq_zero
  rcases h with ⟨h0α, hαγ, hγβ, hβ1, _, hD, _, hDneg, _, _, _, _, _, _, _⟩
  have hd : HasDerivAt D (deriv D α) α :=
    hasDerivAt_of_contDiffOn_Icc hD ⟨h0α, by linarith⟩
  have htend : Tendsto (slope D α) (𝓝[>] α) (𝓝 (deriv D α)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono α fun u hu ↦ ne_of_gt hu)
  have hmem : Ioo α β ∈ 𝓝[>] α := Ioo_mem_nhdsGT (hαγ.trans hγβ)
  refine le_of_tendsto htend (Filter.eventually_of_mem hmem fun u hu ↦ ?_)
  rw [slope_def_field, hDα, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hDneg u hu).le (sub_nonneg.mpr hu.1.le)

/-- The derivative `deriv D β` is nonnegative since `D` crosses from negative to positive at `β`. -/
lemma IsForwardBackwardBistable.deriv_D_beta_nonneg (h : IsForwardBackwardBistable α γ β f D g) :
    0 ≤ deriv D β := by
  have hDβ : D β = 0 := h.D_beta_eq_zero
  rcases h with ⟨h0α, hαγ, hγβ, hβ1, _, hD, _, _, hDpos2, _, _, _, _, _, _⟩
  have hd : HasDerivAt D (deriv D β) β :=
    hasDerivAt_of_contDiffOn_Icc hD ⟨by linarith, hβ1⟩
  have htend : Tendsto (slope D β) (𝓝[>] β) (𝓝 (deriv D β)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono β fun u hu ↦ ne_of_gt hu)
  have hmem : Ioc β 1 ∈ 𝓝[>] β := Ioc_mem_nhdsGT hβ1
  refine ge_of_tendsto htend (Filter.eventually_of_mem hmem fun u hu ↦ ?_)
  rw [slope_def_field, hDβ, sub_zero]
  exact div_nonneg (hDpos2 u hu).le (sub_nonneg.mpr hu.1.le)

/-- The reaction term `g` is strictly negative at `α`. -/
lemma IsForwardBackwardBistable.g_alpha_neg (h : IsForwardBackwardBistable α γ β f D g) :
    g α < 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1 α ⟨h.1, h.2.1⟩

/-- The reaction term `g` is strictly positive at `β`. -/
lemma IsForwardBackwardBistable.g_beta_pos (h : IsForwardBackwardBistable α γ β f D g) :
    0 < g β :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 β ⟨h.2.2.1, h.2.2.2.1⟩

/-- The product `deriv D α * g α` is nonnegative. -/
lemma IsForwardBackwardBistable.deriv_D_mul_g_alpha_nonneg
    (h : IsForwardBackwardBistable α γ β f D g) :
    0 ≤ deriv D α * g α :=
  mul_nonneg_of_nonpos_of_nonpos h.deriv_D_alpha_nonpos h.g_alpha_neg.le

/-- The product `deriv D β * g β` is nonnegative. -/
lemma IsForwardBackwardBistable.deriv_D_mul_g_beta_nonneg
    (h : IsForwardBackwardBistable α γ β f D g) :
    0 ≤ deriv D β * g β :=
  mul_nonneg h.deriv_D_beta_nonneg h.g_beta_pos.le

/-- On `(0, α)`, the product `D u * g u` is strictly negative. -/
lemma IsForwardBackwardBistable.mul_D_g_neg_on_Ioo_zero_alpha
    (h : IsForwardBackwardBistable α γ β f D g) {u : ℝ} (hu : u ∈ Ioo 0 α) :
    D u * g u < 0 := by
  rcases h with ⟨_, hαγ, _, _, _, _, hDpos1, _, _, _, hgneg, _, _, _, _⟩
  exact mul_neg_of_pos_of_neg (hDpos1 u ⟨hu.1.le, hu.2⟩) (hgneg u ⟨hu.1, hu.2.trans hαγ⟩)

/-- On `(α, γ)`, the product `D u * g u` is strictly positive. -/
lemma IsForwardBackwardBistable.mul_D_g_pos_on_Ioo_alpha_gamma
    (h : IsForwardBackwardBistable α γ β f D g) {u : ℝ} (hu : u ∈ Ioo α γ) :
    0 < D u * g u := by
  rcases h with ⟨h0α, _, hγβ, _, _, _, _, hDneg, _, _, hgneg, _, _, _, _⟩
  exact mul_pos_of_neg_of_neg (hDneg u ⟨hu.1, hu.2.trans hγβ⟩) (hgneg u ⟨h0α.trans hu.1, hu.2⟩)

/-- On `(γ, β)`, the product `D u * g u` is strictly negative. -/
lemma IsForwardBackwardBistable.mul_D_g_neg_on_Ioo_gamma_beta
    (h : IsForwardBackwardBistable α γ β f D g) {u : ℝ} (hu : u ∈ Ioo γ β) :
    D u * g u < 0 := by
  rcases h with ⟨_, hαγ, _, hβ1, _, _, _, hDneg, _, _, _, hgpos, _, _, _⟩
  exact mul_neg_of_neg_of_pos (hDneg u ⟨hαγ.trans hu.1, hu.2⟩) (hgpos u ⟨hu.1, hu.2.trans hβ1⟩)

/-- On `(β, 1)`, the product `D u * g u` is strictly positive. -/
lemma IsForwardBackwardBistable.mul_D_g_pos_on_Ioo_beta_one
    (h : IsForwardBackwardBistable α γ β f D g) {u : ℝ} (hu : u ∈ Ioo β 1) :
    0 < D u * g u := by
  rcases h with ⟨_, _, hγβ, _, _, _, _, _, hDpos2, _, _, hgpos, _, _, _⟩
  exact mul_pos (hDpos2 u ⟨hu.1, hu.2.le⟩) (hgpos u ⟨hγβ.trans hu.1, hu.2⟩)

end GeneralFramework

/-! ## Section 2: Wavefront Solutions and Admissible Speeds -/

/-- A decreasing wavefront profile `φ : ℝ → ℝ` with wave speed `c` for the
reaction-diffusion-convection equation `(D(φ) φ')' + (c - f'(φ)) φ' + g(φ) = 0`
subject to `φ(-∞) = 1` and `φ(+∞) = 0`. -/
@[nolint defsWithUnderscore]
def IsWavefront (f D g : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧
  Antitone φ ∧
  (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
  Tendsto φ atBot (𝓝 1) ∧
  Tendsto φ atTop (𝓝 0) ∧
  (∀ ξ : ℝ, D (φ ξ) ≠ 0 → ContDiffAt ℝ 2 φ ξ) ∧
  Continuous (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∧
  (∀ a b : ℝ,
    D (φ b) * deriv φ b - D (φ a) * deriv φ a + c * (φ b - φ a) - (f (φ b) - f (φ a)) +
      ∫ ξ in a..b, g (φ ξ) = 0)

/-- Definitional unfolding of `IsWavefront`. -/
lemma isWavefront_def {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront f D g c φ =
      (Continuous φ ∧
        Antitone φ ∧
        (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
        Tendsto φ atBot (𝓝 1) ∧
        Tendsto φ atTop (𝓝 0) ∧
        (∀ ξ : ℝ, D (φ ξ) ≠ 0 → ContDiffAt ℝ 2 φ ξ) ∧
        Continuous (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∧
        (∀ a b : ℝ,
          D (φ b) * deriv φ b - D (φ a) * deriv φ a + c * (φ b - φ a) - (f (φ b) - f (φ a)) +
            ∫ ξ in a..b, g (φ ξ) = 0)) := by
  rfl

@[simp, grind =]
lemma isWavefront_iff {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ} :
    IsWavefront f D g c φ ↔
      Continuous φ ∧
      Antitone φ ∧
      (∀ ξ : ℝ, φ ξ ∈ Icc (0 : ℝ) 1) ∧
      Tendsto φ atBot (𝓝 1) ∧
      Tendsto φ atTop (𝓝 0) ∧
      (∀ ξ : ℝ, D (φ ξ) ≠ 0 → ContDiffAt ℝ 2 φ ξ) ∧
      Continuous (fun ξ ↦ D (φ ξ) * deriv φ ξ) ∧
      (∀ a b : ℝ,
        D (φ b) * deriv φ b - D (φ a) * deriv φ a + c * (φ b - φ a) - (f (φ b) - f (φ a)) +
          ∫ ξ in a..b, g (φ ξ) = 0) :=
  Iff.rfl

/-- The set of admissible speeds `c` for which a decreasing wavefront exists. -/
@[nolint defsWithUnderscore]
def admissibleSpeeds (f D g : ℝ → ℝ) : Set ℝ :=
  {c | ∃ φ, IsWavefront f D g c φ}

/-- Definitional unfolding of `admissibleSpeeds`. -/
lemma admissibleSpeeds_def {f D g : ℝ → ℝ} :
    admissibleSpeeds f D g = {c | ∃ φ, IsWavefront f D g c φ} := by
  rfl

@[simp, grind =]
lemma mem_admissibleSpeeds {f D g : ℝ → ℝ} {c : ℝ} :
    c ∈ admissibleSpeeds f D g ↔ ∃ φ, IsWavefront f D g c φ :=
  Iff.rfl

section WavefrontAPI

variable {f D g : ℝ → ℝ} {c : ℝ} {φ : ℝ → ℝ}

/-- At any point `ξ` where `D(φ(ξ)) ≠ 0` and `φ(ξ) ∈ (0, 1)`, the diffusive flux
`D(φ) * φ'` satisfies the classical wavefront ODE
`(D(φ) φ')' = -(c - f'(φ)) φ' - g(φ)`. -/
theorem IsWavefront.hasDerivAt_flux_of_D_ne_zero
    (hφ : IsWavefront f D g c φ)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    {ξ : ℝ} (hD : D (φ ξ) ≠ 0) (hmem : φ ξ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ D (φ x) * deriv φ x)
      (-(c - deriv f (φ ξ)) * deriv φ ξ - g (φ ξ)) ξ := by
  rcases hφ with ⟨hcont, _, hrange, _, _, hreg, _, hint⟩
  have hφd : HasDerivAt φ (deriv φ ξ) ξ :=
    ((hreg ξ hD).differentiableAt (by simp)).hasDerivAt
  have hfd : HasDerivAt f (deriv f (φ ξ)) (φ ξ) := hasDerivAt_of_contDiffOn_Icc hf hmem
  have hcomp : HasDerivAt (fun x ↦ f (φ x)) (deriv f (φ ξ) * deriv φ ξ) ξ :=
    hfd.comp ξ hφd
  have hgc : Continuous (fun x ↦ g (φ x)) := hg.comp_continuous hcont hrange
  have hint_d : HasDerivAt (fun x ↦ ∫ t in ξ..x, g (φ t)) (g (φ ξ)) ξ :=
    hgc.integral_hasStrictDerivAt ξ ξ |>.hasDerivAt
  have hlin : HasDerivAt (fun x ↦ -c * (φ x - φ ξ)) (-c * deriv φ ξ) ξ :=
    (hφd.sub_const (φ ξ)).const_mul (-c)
  have hsum :
      HasDerivAt
        (fun x ↦ D (φ ξ) * deriv φ ξ - c * (φ x - φ ξ) + (f (φ x) - f (φ ξ)) -
          ∫ t in ξ..x, g (φ t))
        (0 + (-c * deriv φ ξ) + deriv f (φ ξ) * deriv φ ξ - g (φ ξ)) ξ := by
    have h1 := ((hasDerivAt_const ξ (D (φ ξ) * deriv φ ξ)).add hlin).add
      (hcomp.sub_const (f (φ ξ)))
    have h2 := h1.sub hint_d
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    ring
  have heq :
      (fun x ↦ D (φ x) * deriv φ x) =
        fun x ↦ D (φ ξ) * deriv φ ξ - c * (φ x - φ ξ) + (f (φ x) - f (φ ξ)) -
          ∫ t in ξ..x, g (φ t) := by
    funext x
    linarith [hint ξ x]
  rw [heq]
  convert hsum using 1
  ring

/-- A wavefront profile satisfies the reaction-diffusion-convection ODE in the sense of
distributions against every compactly supported `C¹` test function `ψ`. -/
theorem IsWavefront.distributional_ode
    (hφ : IsWavefront f D g c φ)
    (hg : ContinuousOn g (Icc 0 1))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    ∫ ξ, (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ + g (φ ξ) * ψ ξ = 0 := by
  rcases hφ with ⟨hcont, _, hrange, _, _, _, _, hint⟩
  have hgc : Continuous (fun ξ ↦ g (φ ξ)) := hg.comp_continuous hcont hrange
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  have hR : tsupport ψ ⊆ Metric.closedBall (0 : ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  set A : ℝ := -(R + 1)
  set B : ℝ := R + 1
  have hzero_out : ∀ x : ℝ, x ∉ Ioo A B → ψ x = 0 := by
    intro x hx
    by_contra hne
    have hle : |x| ≤ R := by
      have := hR (subset_tsupport ψ hne)
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    apply hx
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hderiv_zero_out : ∀ x : ℝ, x ∉ Ioo A B → deriv ψ x = 0 := by
    intro x hx
    have habs : R < |x| := by
      by_cases hx' : x ∈ Icc A B
      · rcases eq_or_lt_of_le hx'.1 with rfl | h1
        · rw [abs_of_neg (by linarith : A < 0)]; linarith
        · rcases eq_or_lt_of_le hx'.2 with rfl | h2
          · rw [abs_of_pos (by linarith : 0 < B)]; linarith
          · exact False.elim (hx ⟨h1, h2⟩)
      · rw [mem_Icc, not_and_or, not_le, not_le] at hx'
        rcases hx' with h1 | h2
        · rw [abs_of_neg (by linarith : x < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with y hy
      by_contra hne
      have hle : |y| ≤ R := by
        have := hR (subset_tsupport ψ hne)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    simpa using hev.deriv_eq
  let F : ℝ → ℝ := fun ξ ↦ (-(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ)) * deriv ψ ξ + g (φ ξ) * ψ ξ
  have hF_zero : ∀ x : ℝ, x ∉ Ioc A B → F x = 0 := by
    intro x hx
    have hx' : x ∉ Ioo A B := fun h ↦ hx ⟨h.1, h.2.le⟩
    simp [F, hzero_out x hx', hderiv_zero_out x hx']
  have hAB : A ≤ B := by linarith
  have hEqInt : ∫ ξ, F ξ = ∫ ξ in A..B, F ξ := by
    rw [intervalIntegral.integral_of_le hAB]
    symm
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hx : x ∈ Ioc A B
    · simp [hx]
    · simp [hx, hF_zero x hx]
  rw [hEqInt]
  let u : ℝ → ℝ := fun ξ ↦ ∫ t in A..ξ, g (φ t)
  have hu_deriv : ∀ ξ ∈ uIcc A B, HasDerivAt u (g (φ ξ)) ξ := fun ξ _ ↦
    (hgc.integral_hasStrictDerivAt A ξ).hasDerivAt
  have hψ_deriv : ∀ ξ ∈ uIcc A B, HasDerivAt ψ (deriv ψ ξ) ξ := fun ξ _ ↦
    (hψ.differentiable one_ne_zero ξ).hasDerivAt
  have hibp : ∫ ξ in A..B, u ξ * deriv ψ ξ =
      u B * ψ B - u A * ψ A - ∫ ξ in A..B, g (φ ξ) * ψ ξ :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hψ_deriv
      (hgc.intervalIntegrable A B) (hψ'c.intervalIntegrable A B)
  have hψA : ψ A = 0 := hzero_out A (fun h ↦ lt_irrefl A h.1)
  have hψB : ψ B = 0 := hzero_out B (fun h ↦ lt_irrefl B h.2)
  have hconst_int : ∫ ξ in A..B, deriv ψ ξ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv (hψ'c.intervalIntegrable A B),
      hψA, hψB, sub_self]
  let C₀ : ℝ := -(D (φ A) * deriv φ A) - c * φ A + f (φ A)
  have hF_eq : ∀ ξ, F ξ = (C₀ + u ξ) * deriv ψ ξ + g (φ ξ) * ψ ξ := by
    intro ξ
    have hrel : -(D (φ ξ) * deriv φ ξ) - c * φ ξ + f (φ ξ) = C₀ + u ξ := by
      have h1 := hint A ξ
      dsimp only [C₀, u]
      linarith
    simp only [F, hrel]
  simp_rw [hF_eq, add_mul]
  have hint1 : IntervalIntegrable (fun ξ ↦ C₀ * deriv ψ ξ) volume A B :=
    (continuous_const.mul hψ'c).intervalIntegrable A B
  have huc : Continuous u := by
    rw [continuous_iff_continuousAt]
    exact fun ξ ↦ (hgc.integral_hasStrictDerivAt A ξ).hasDerivAt.continuousAt
  have hint2 : IntervalIntegrable (fun ξ ↦ u ξ * deriv ψ ξ) volume A B :=
    (huc.mul hψ'c).intervalIntegrable A B
  have hint3 : IntervalIntegrable (fun ξ ↦ g (φ ξ) * ψ ξ) volume A B :=
    (hgc.mul hψc).intervalIntegrable A B
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, hconst_int, mul_zero, zero_add,
    hibp, hψA, hψB]
  ring

/-- Wavefront solutions are invariant under spatial translation `ξ ↦ φ (ξ + ξ₀)`. -/
theorem IsWavefront.shift (hφ : IsWavefront f D g c φ) (ξ₀ : ℝ) :
    IsWavefront f D g c (fun ξ ↦ φ (ξ + ξ₀)) := by
  rcases hφ with ⟨hcont, hanti, hrange, hbot, htop, hreg, hflux, hint⟩
  have hderiv_shift : ∀ ξ, deriv (fun x ↦ φ (x + ξ₀)) ξ = deriv φ (ξ + ξ₀) := by
    intro ξ
    simpa using deriv_comp_add_const φ ξ₀ ξ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcont.comp (continuous_id.add continuous_const)
  · intro x y hxy
    exact hanti (add_le_add_left hxy ξ₀)
  · intro ξ
    exact hrange (ξ + ξ₀)
  · exact hbot.comp (tendsto_id.atBot_add tendsto_const_nhds)
  · exact htop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · intro ξ hD
    exact (hreg (ξ + ξ₀) hD).comp ξ (contDiffAt_id.add contDiffAt_const)
  · simp_rw [hderiv_shift]
    exact hflux.comp (continuous_id.add continuous_const)
  · intro a b
    simp_rw [hderiv_shift]
    have hshift_int : ∫ ξ in a..b, g (φ (ξ + ξ₀)) = ∫ ξ in (a + ξ₀)..(b + ξ₀), g (φ ξ) :=
      intervalIntegral.integral_comp_add_right (fun x ↦ g (φ x)) ξ₀
    rw [hshift_int]
    exact hint (a + ξ₀) (b + ξ₀)

end WavefrontAPI

/-! ## Section 3: Singular First-Order Boundary Value Problem -/

/-- The reduced singular first-order boundary value problem on `[0, 1]`:
`z(φ) = (f(φ) - f(0)) - c φ - ∫₀^φ (D(σ) g(σ) / z(σ)) dσ`,
with `z` continuous on `[0, 1]`, vanishing at `{0, α, β, 1}`, negative on `(0, α) ∪ (β, 1)`,
and positive on `(α, β)`. -/
@[nolint defsWithUnderscore]
def IsSingularBVP (α β : ℝ) (f D g : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 1) ∧
  z 0 = 0 ∧ z α = 0 ∧ z β = 0 ∧ z 1 = 0 ∧
  (∀ φ ∈ Ioo 0 α, z φ < 0) ∧
  (∀ φ ∈ Ioo α β, 0 < z φ) ∧
  (∀ φ ∈ Ioo β 1, z φ < 0) ∧
  (∀ φ ∈ Icc 0 1,
    IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 φ ∧
    z φ = (f φ - f 0) - c * φ - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ)

/-- Definitional unfolding of `IsSingularBVP`. -/
lemma isSingularBVP_def {α β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ} :
    IsSingularBVP α β f D g c z =
      (ContinuousOn z (Icc 0 1) ∧
        z 0 = 0 ∧ z α = 0 ∧ z β = 0 ∧ z 1 = 0 ∧
        (∀ φ ∈ Ioo 0 α, z φ < 0) ∧
        (∀ φ ∈ Ioo α β, 0 < z φ) ∧
        (∀ φ ∈ Ioo β 1, z φ < 0) ∧
        (∀ φ ∈ Icc 0 1,
          IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 φ ∧
          z φ = (f φ - f 0) - c * φ - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ)) := by
  rfl

@[simp, grind =]
lemma isSingularBVP_iff {α β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ} :
    IsSingularBVP α β f D g c z ↔
      ContinuousOn z (Icc 0 1) ∧
      z 0 = 0 ∧ z α = 0 ∧ z β = 0 ∧ z 1 = 0 ∧
      (∀ φ ∈ Ioo 0 α, z φ < 0) ∧
      (∀ φ ∈ Ioo α β, 0 < z φ) ∧
      (∀ φ ∈ Ioo β 1, z φ < 0) ∧
      (∀ φ ∈ Icc 0 1,
        IntervalIntegrable (fun σ ↦ D σ * g σ / z σ) volume 0 φ ∧
        z φ = (f φ - f 0) - c * φ - ∫ σ in (0 : ℝ)..φ, D σ * g σ / z σ) :=
  Iff.rfl

/-- Every solution `z` to the singular first-order BVP is differentiable at every point
`φ ∈ (0, α) ∪ (α, β) ∪ (β, 1)`, satisfying `z'(φ) = f'(φ) - c - D(φ) g(φ) / z(φ)`. -/
theorem IsSingularBVP.hasDerivAt_of_mem {α γ β : ℝ} {f D g : ℝ → ℝ} {c : ℝ} {z : ℝ → ℝ}
    (hfb : IsForwardBackwardBistable α γ β f D g)
    (hz : IsSingularBVP α β f D g c z)
    {φ : ℝ} (hφ : φ ∈ Ioo 0 α ∪ Ioo α β ∪ Ioo β 1) :
    HasDerivAt z (deriv f φ - c - D φ * g φ / z φ) φ := by
  rcases hz with ⟨hzcont, _, _, _, _, hz1, hz2, hz3, hzint⟩
  have h0α : 0 < α := hfb.1
  have hαβ : α < β := hfb.2.1.trans hfb.2.2.1
  have hβ1 : β < 1 := hfb.2.2.2.1
  have hφIoo : φ ∈ Ioo (0 : ℝ) 1 := by
    rcases hφ with (h | h) | h
    · exact ⟨h.1, h.2.trans (hαβ.trans hβ1)⟩
    · exact ⟨h0α.trans h.1, h.2.trans hβ1⟩
    · exact ⟨(h0α.trans hαβ).trans h.1, h.2⟩
  have hz_ne : z φ ≠ 0 := by
    rcases hφ with (h | h) | h
    · exact ne_of_lt (hz1 φ h)
    · exact ne_of_gt (hz2 φ h)
    · exact ne_of_lt (hz3 φ h)
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 φ := Icc_mem_nhds hφIoo.1 hφIoo.2
  have hDcont : ContinuousAt D φ := hfb.continuousOn_D.continuousAt hnhds
  have hgcont : ContinuousAt g φ := hfb.continuousOn_g.continuousAt hnhds
  have hzcontAt : ContinuousAt z φ := hzcont.continuousAt hnhds
  have hqcont : ContinuousAt (fun σ ↦ D σ * g σ / z σ) φ :=
    (hDcont.mul hgcont).div hzcontAt hz_ne
  have hopen : IsOpen (Ioo 0 α ∪ Ioo α β ∪ Ioo β 1) :=
    (isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo
  have hcont_on : ContinuousOn (fun σ ↦ D σ * g σ / z σ) (Ioo 0 α ∪ Ioo α β ∪ Ioo β 1) := by
    intro x hx
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := by
      rcases hx with (h | h) | h
      · exact ⟨h.1, h.2.trans (hαβ.trans hβ1)⟩
      · exact ⟨h0α.trans h.1, h.2.trans hβ1⟩
      · exact ⟨(h0α.trans hαβ).trans h.1, h.2⟩
    have hxz : z x ≠ 0 := by
      rcases hx with (h | h) | h
      · exact ne_of_lt (hz1 x h)
      · exact ne_of_gt (hz2 x h)
      · exact ne_of_lt (hz3 x h)
    have hxnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hxIoo.1 hxIoo.2
    exact (((hfb.continuousOn_D.continuousAt hxnhds).mul
      (hfb.continuousOn_g.continuousAt hxnhds)).div
        (hzcont.continuousAt hxnhds) hxz).continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter (fun σ ↦ D σ * g σ / z σ) (𝓝 φ) volume :=
    hcont_on.stronglyMeasurableAtFilter hopen φ hφ
  have hint_deriv :
      HasDerivAt (fun x ↦ ∫ σ in (0 : ℝ)..x, D σ * g σ / z σ) (D φ * g φ / z φ) φ :=
    intervalIntegral.integral_hasDerivAt_right
      (hzint φ ⟨hφIoo.1.le, hφIoo.2.le⟩).1 hmeas hqcont
  have hf_deriv : HasDerivAt (fun x ↦ f x - f 0) (deriv f φ) φ :=
    (hfb.hasDerivAt_f hφIoo).sub_const (f 0)
  have hlin_deriv : HasDerivAt (fun x ↦ c * x) c φ := by
    simpa using (hasDerivAt_id φ).const_mul c
  have hcomb := (hf_deriv.sub hlin_deriv).sub hint_deriv
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with x hx
  exact (hzint x hx).2

/-! ## Section 4: Difference Quotients and Integral Means -/

/-- The difference quotient `δ(F, φ₀)(φ) = (F(φ) - F(φ₀)) / (φ - φ₀)`, extended continuously
at `φ = φ₀` by `deriv F φ₀`. -/
@[nolint defsWithUnderscore]
def diffQuot (F : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ :=
  if φ = φ₀ then deriv F φ₀ else (F φ - F φ₀) / (φ - φ₀)

/-- Definitional unfolding of `diffQuot`. -/
lemma diffQuot_def {F : ℝ → ℝ} {φ₀ φ : ℝ} :
    diffQuot F φ₀ φ = if φ = φ₀ then deriv F φ₀ else (F φ - F φ₀) / (φ - φ₀) := by
  rfl

@[simp, grind =]
lemma diffQuot_self (F : ℝ → ℝ) (φ₀ : ℝ) : diffQuot F φ₀ φ₀ = deriv F φ₀ := by
  simp [diffQuot]

lemma diffQuot_of_ne (F : ℝ → ℝ) {φ₀ φ : ℝ} (h : φ ≠ φ₀) :
    diffQuot F φ₀ φ = (F φ - F φ₀) / (φ - φ₀) := by
  simp [diffQuot, h]

/-- The integral mean of the difference quotient
`Δ(F, φ₀)(φ) = (φ - φ₀)⁻¹ ∫_{φ₀}^{φ} δ(F, φ₀)(ψ) dψ`, extended continuously at `φ = φ₀`
by `deriv F φ₀`. -/
@[nolint defsWithUnderscore]
def intMeanDiffQuot (F : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ :=
  if φ = φ₀ then deriv F φ₀ else (∫ ψ in φ₀..φ, diffQuot F φ₀ ψ) / (φ - φ₀)

/-- Definitional unfolding of `intMeanDiffQuot`. -/
lemma intMeanDiffQuot_def {F : ℝ → ℝ} {φ₀ φ : ℝ} :
    intMeanDiffQuot F φ₀ φ =
      if φ = φ₀ then deriv F φ₀ else (∫ ψ in φ₀..φ, diffQuot F φ₀ ψ) / (φ - φ₀) := by
  rfl

@[simp, grind =]
lemma intMeanDiffQuot_self (F : ℝ → ℝ) (φ₀ : ℝ) : intMeanDiffQuot F φ₀ φ₀ = deriv F φ₀ := by
  simp [intMeanDiffQuot]

lemma intMeanDiffQuot_of_ne (F : ℝ → ℝ) {φ₀ φ : ℝ} (h : φ ≠ φ₀) :
    intMeanDiffQuot F φ₀ φ = (∫ ψ in φ₀..φ, diffQuot F φ₀ ψ) / (φ - φ₀) := by
  simp [intMeanDiffQuot, h]

section DiffQuotAPI

/-- If `F` is `C¹` on `[a, b]` and `φ₀ ∈ (a, b)`, then `diffQuot F φ₀` is continuous on `[a, b]`. -/
theorem continuousOn_diffQuot {F : ℝ → ℝ} {a b φ₀ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) :
    ContinuousOn (diffQuot F φ₀) (Icc a b) := by
  intro φ hφ
  by_cases h : φ = φ₀
  · subst h
    have hd : HasDerivAt F (deriv F φ) φ := hasDerivAt_of_contDiffOn_Icc hF hφ₀
    have hcontAt : ContinuousAt (Function.update (fun x ↦ (F x - F φ) / (x - φ)) φ (deriv F φ)) φ :=
      hd.continuousAt_div
    have heq : diffQuot F φ = Function.update (fun x ↦ (F x - F φ) / (x - φ)) φ (deriv F φ) := by
      funext x
      by_cases hx : x = φ <;> simp [diffQuot, Function.update, hx]
    rw [heq]
    exact hcontAt.continuousWithinAt
  · have hcontF : ContinuousWithinAt F (Icc a b) φ := hF.continuousOn φ hφ
    have hdiv : ContinuousWithinAt (fun x ↦ (F x - F φ₀) / (x - φ₀)) (Icc a b) φ :=
      (hcontF.sub continuousWithinAt_const).div
        (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr h)
    refine hdiv.congr_of_eventuallyEq ?_ (by simp [diffQuot, h])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)] with x hx
    simp [diffQuot, hx]

/-- If `F` is `C¹` on `[a, b]` and `φ₀ ∈ (a, b)`, then `intMeanDiffQuot F φ₀` is continuous on
`[a, b]`. -/
theorem continuousOn_intMeanDiffQuot {F : ℝ → ℝ} {a b φ₀ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) :
    ContinuousOn (intMeanDiffQuot F φ₀) (Icc a b) := by
  have hcont_dq : ContinuousOn (diffQuot F φ₀) (Icc a b) := continuousOn_diffQuot hF hφ₀
  let G : ℝ → ℝ := fun φ ↦ ∫ ψ in φ₀..φ, diffQuot F φ₀ ψ
  have hG_cont : ContinuousOn G (Icc a b) := by
    intro φ hφ
    have hφ₀_Icc : φ₀ ∈ Icc a b := Ioo_subset_Icc_self hφ₀
    have hsub : ∀ x ∈ Icc a b, uIcc φ₀ x ⊆ Icc a b := fun x hx ↦
      uIcc_subset_Icc hφ₀_Icc hx
    have hint : ∀ x ∈ Icc a b, IntervalIntegrable (diffQuot F φ₀) volume φ₀ x := fun x hx ↦
      (hcont_dq.mono (hsub x hx)).intervalIntegrable
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dq
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (max M 1), div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right M 1)), ?_⟩
    intro x hx hdist
    have hsub_φx : uIcc φ x ⊆ Icc a b := uIcc_subset_Icc hφ hx
    have hGx_sub : G x - G φ = ∫ ψ in φ..x, diffQuot F φ₀ ψ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint φ hφ) ((hcont_dq.mono hsub_φx).intervalIntegrable)
      dsimp only [G]
      linarith
    rw [Real.dist_eq, hGx_sub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 1)
      (f := diffQuot F φ₀) (a := φ) (b := x) (fun ψ hψ ↦
        (hM ψ (hsub_φx (uIoc_subset_uIcc hψ))).trans (le_max_left M 1))
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ ψ in φ..x, diffQuot F φ₀ ψ|
        ≤ max M 1 * |x - φ| := hnorm
      _ < max M 1 * (ε / max M 1) := by
          gcongr
          simpa [Real.dist_eq] using hdist
      _ = ε := mul_div_cancel₀ ε (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right M 1)))
  intro φ hφ
  by_cases h : φ = φ₀
  · subst h
    have hnhds : Icc a b ∈ 𝓝 φ := Icc_mem_nhds hφ₀.1 hφ₀.2
    have hmeas : StronglyMeasurableAtFilter (diffQuot F φ) (𝓝 φ) volume :=
      (hcont_dq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo φ hφ₀
    have hG_deriv : HasDerivAt G (diffQuot F φ φ) φ :=
      intervalIntegral.integral_hasDerivAt_right
        (by simp : IntervalIntegrable (diffQuot F φ) volume φ φ)
        hmeas (hcont_dq.continuousAt hnhds)
    rw [diffQuot_self] at hG_deriv
    have hcontAt : ContinuousAt (Function.update (fun x ↦ (G x - G φ) / (x - φ)) φ (deriv F φ)) φ :=
      hG_deriv.continuousAt_div
    have hGφ : G φ = 0 := by simp [G]
    have heq : intMeanDiffQuot F φ =
        Function.update (fun x ↦ (G x - G φ) / (x - φ)) φ (deriv F φ) := by
      funext x
      by_cases hx : x = φ <;> simp [intMeanDiffQuot, Function.update, hx, G]
    rw [heq]
    exact hcontAt.continuousWithinAt
  · have hdiv : ContinuousWithinAt (fun x ↦ G x / (x - φ₀)) (Icc a b) φ :=
      (hG_cont φ hφ).div (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr h)
    refine hdiv.congr_of_eventuallyEq ?_ (by simp [intMeanDiffQuot, G, h])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)] with x hx
    simp [intMeanDiffQuot, G, hx]

/-- Mean value property for the integral mean of the difference quotient: for `F ∈ C¹([a, b])`,
`φ₀ ∈ (a, b)`, and `φ ∈ [a, b]`, there exists `φ₁` between `φ₀` and `φ` such that
`Δ(F, φ₀)(φ) = δ(F, φ₀)(φ₁)`. -/
theorem exists_intMeanDiffQuot_eq_diffQuot {F : ℝ → ℝ} {a b φ₀ φ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) (hφ : φ ∈ Icc a b) :
    ∃ φ₁ ∈ uIcc φ₀ φ, intMeanDiffQuot F φ₀ φ = diffQuot F φ₀ φ₁ := by
  by_cases h : φ = φ₀
  · subst h
    exact ⟨φ, by simp, by simp⟩
  · have hcont : ContinuousOn (diffQuot F φ₀) (uIcc φ₀ φ) :=
      (continuousOn_diffQuot hF hφ₀).mono (uIcc_subset_Icc (Ioo_subset_Icc_self hφ₀) hφ)
    have hne : (uIcc φ₀ φ).Nonempty := nonempty_uIcc
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_uIcc.exists_isMinOn hne hcont
    obtain ⟨M, hM_mem, hM_max⟩ := isCompact_uIcc.exists_isMaxOn hne hcont
    have hlo : diffQuot F φ₀ m ≤ intMeanDiffQuot F φ₀ φ := by
      rw [intMeanDiffQuot_of_ne F h]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [le_div_iff_of_neg (sub_neg.mpr hlt), intervalIntegral.integral_symm φ φ₀]
        have hint_le :
            ∫ ψ in φ..φ₀, diffQuot F φ₀ m ≤ ∫ ψ in φ..φ₀, diffQuot F φ₀ ψ := by
          refine intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
            (hcont.mono (by rw [uIcc_comm])).intervalIntegrable ?_
          intro ψ hψ
          exact hm_min (by rwa [uIcc_of_ge hlt.le])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        linarith
      · rw [le_div_iff₀ (sub_pos.mpr hgt)]
        have hint_le :
            ∫ ψ in φ₀..φ, diffQuot F φ₀ m ≤ ∫ ψ in φ₀..φ, diffQuot F φ₀ ψ := by
          refine intervalIntegral.integral_mono_on hgt.le intervalIntegrable_const
            hcont.intervalIntegrable ?_
          intro ψ hψ
          exact hm_min (by rwa [uIcc_of_le hgt.le])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        linarith
    have hhi : intMeanDiffQuot F φ₀ φ ≤ diffQuot F φ₀ M := by
      rw [intMeanDiffQuot_of_ne F h]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [div_le_iff_of_neg (sub_neg.mpr hlt), intervalIntegral.integral_symm φ φ₀]
        have hint_le :
            ∫ ψ in φ..φ₀, diffQuot F φ₀ ψ ≤ ∫ ψ in φ..φ₀, diffQuot F φ₀ M := by
          refine intervalIntegral.integral_mono_on hlt.le
            (hcont.mono (by rw [uIcc_comm])).intervalIntegrable intervalIntegrable_const ?_
          intro ψ hψ
          exact hM_max (by rwa [uIcc_of_ge hlt.le])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        linarith
      · rw [div_le_iff₀ (sub_pos.mpr hgt)]
        have hint_le :
            ∫ ψ in φ₀..φ, diffQuot F φ₀ ψ ≤ ∫ ψ in φ₀..φ, diffQuot F φ₀ M := by
          refine intervalIntegral.integral_mono_on hgt.le
            hcont.intervalIntegrable intervalIntegrable_const ?_
          intro ψ hψ
          exact hM_max (by rwa [uIcc_of_le hgt.le])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        linarith
    have hsub : uIcc m M ⊆ uIcc φ₀ φ := uIcc_subset_uIcc hm_mem hM_mem
    have hmM : diffQuot F φ₀ m ≤ diffQuot F φ₀ M := hlo.trans hhi
    have hivt := intermediate_value_uIcc (hcont.mono hsub)
      (by rw [uIcc_of_le hmM]; exact ⟨hlo, hhi⟩)
    obtain ⟨φ₁, hφ₁_mem, hφ₁_eq⟩ := hivt
    exact ⟨φ₁, hsub hφ₁_mem, hφ₁_eq.symm⟩

/-- On `[a, b]` with `φ₀ ∈ (a, b)` and `F ∈ C¹([a, b])`,
`sup_{[a, b]} Δ(F, φ₀) ≤ sup_{[a, b]} δ(F, φ₀)`. -/
theorem sSup_intMeanDiffQuot_le_sSup_diffQuot {F : ℝ → ℝ} {a b φ₀ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) :
    sSup (intMeanDiffQuot F φ₀ '' Icc a b) ≤ sSup (diffQuot F φ₀ '' Icc a b) := by
  have hne : (intMeanDiffQuot F φ₀ '' Icc a b).Nonempty :=
    ⟨intMeanDiffQuot F φ₀ φ₀, φ₀, Ioo_subset_Icc_self hφ₀, rfl⟩
  have hbdd : BddAbove (diffQuot F φ₀ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_diffQuot hF hφ₀)).bddAbove
  refine csSup_le hne ?_
  rintro y ⟨φ, hφ, rfl⟩
  obtain ⟨φ₁, hφ₁, heq⟩ := exists_intMeanDiffQuot_eq_diffQuot hF hφ₀ hφ
  rw [heq]
  exact le_csSup hbdd ⟨φ₁, uIcc_subset_Icc (Ioo_subset_Icc_self hφ₀) hφ hφ₁, rfl⟩

/-- On `[a, b]` with `φ₀ ∈ (a, b)` and `F ∈ C¹([a, b])`,
`sup_{[a, b]} √(Δ(F, φ₀)) ≤ sup_{[a, b]} √(δ(F, φ₀))`. -/
theorem sSup_sqrt_intMeanDiffQuot_le_sSup_sqrt_diffQuot {F : ℝ → ℝ} {a b φ₀ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) :
    sSup ((fun φ ↦ Real.sqrt (intMeanDiffQuot F φ₀ φ)) '' Icc a b) ≤
      sSup ((fun φ ↦ Real.sqrt (diffQuot F φ₀ φ)) '' Icc a b) := by
  have hne : ((fun φ ↦ Real.sqrt (intMeanDiffQuot F φ₀ φ)) '' Icc a b).Nonempty :=
    ⟨Real.sqrt (intMeanDiffQuot F φ₀ φ₀), φ₀, Ioo_subset_Icc_self hφ₀, rfl⟩
  have hcont_sqrt : ContinuousOn (fun φ ↦ Real.sqrt (diffQuot F φ₀ φ)) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_diffQuot hF hφ₀)
  have hbdd : BddAbove ((fun φ ↦ Real.sqrt (diffQuot F φ₀ φ)) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont_sqrt).bddAbove
  refine csSup_le hne ?_
  rintro y ⟨φ, hφ, rfl⟩
  dsimp only
  obtain ⟨φ₁, hφ₁, heq⟩ := exists_intMeanDiffQuot_eq_diffQuot hF hφ₀ hφ
  rw [heq]
  exact le_csSup hbdd ⟨φ₁, uIcc_subset_Icc (Ioo_subset_Icc_self hφ₀) hφ hφ₁, rfl⟩

/-- If `δ(F, φ₀) ≥ 0` on `[a, b]`, then `Δ(F, φ₀) ≥ 0` on `[a, b]`. -/
lemma intMeanDiffQuot_nonneg {F : ℝ → ℝ} {a b φ₀ φ : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b)) (hφ₀ : φ₀ ∈ Ioo a b) (hφ : φ ∈ Icc a b)
    (hnonneg : ∀ ψ ∈ Icc a b, 0 ≤ diffQuot F φ₀ ψ) :
    0 ≤ intMeanDiffQuot F φ₀ φ := by
  obtain ⟨φ₁, hφ₁, heq⟩ := exists_intMeanDiffQuot_eq_diffQuot hF hφ₀ hφ
  rw [heq]
  exact hnonneg φ₁ (uIcc_subset_Icc (Ioo_subset_Icc_self hφ₀) hφ hφ₁)

/-- Under the forward-backward-forward bistable assumptions, the difference quotient
`δ(D g, α)` is nonnegative on `[0, γ]`. -/
lemma IsForwardBackwardBistable.diffQuot_mul_D_g_alpha_nonneg {α γ β : ℝ} {f D g : ℝ → ℝ}
    (h : IsForwardBackwardBistable α γ β f D g) {φ : ℝ} (hφ : φ ∈ Icc 0 γ) :
    0 ≤ diffQuot (fun u ↦ D u * g u) α φ := by
  have hDα : D α = 0 := h.D_alpha_eq_zero
  by_cases hEq : φ = α
  · subst hEq
    rw [diffQuot_self]
    have hαIoo : φ ∈ Ioo (0 : ℝ) 1 := ⟨h.1, h.2.1.trans (h.2.2.1.trans h.2.2.2.1)⟩
    have hmul : HasDerivAt (fun u ↦ D u * g u) (deriv D φ * g φ + D φ * deriv g φ) φ :=
      (h.hasDerivAt_D hαIoo).mul (h.hasDerivAt_g hαIoo)
    rw [hmul.deriv, hDα, zero_mul, add_zero]
    exact h.deriv_D_mul_g_alpha_nonneg
  · rw [diffQuot_of_ne _ hEq, hDα, zero_mul, sub_zero]
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · rcases eq_or_lt_of_le hφ.1 with rfl | h0φ
      · simp [h.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · exact div_nonneg_of_nonpos
          (h.mul_D_g_neg_on_Ioo_zero_alpha ⟨h0φ, hlt⟩).le (sub_nonpos.mpr hlt.le)
    · rcases eq_or_lt_of_le hφ.2 with rfl | hφγ
      · simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · exact div_nonneg
          (h.mul_D_g_pos_on_Ioo_alpha_gamma ⟨hgt, hφγ⟩).le (sub_nonneg.mpr hgt.le)

/-- Under the forward-backward-forward bistable assumptions, the difference quotient
`δ(D g, β)` is nonnegative on `[γ, 1]`. -/
lemma IsForwardBackwardBistable.diffQuot_mul_D_g_beta_nonneg {α γ β : ℝ} {f D g : ℝ → ℝ}
    (h : IsForwardBackwardBistable α γ β f D g) {φ : ℝ} (hφ : φ ∈ Icc γ 1) :
    0 ≤ diffQuot (fun u ↦ D u * g u) β φ := by
  have hDβ : D β = 0 := h.D_beta_eq_zero
  by_cases hEq : φ = β
  · subst hEq
    rw [diffQuot_self]
    have hβIoo : φ ∈ Ioo (0 : ℝ) 1 := ⟨h.1.trans (h.2.1.trans h.2.2.1), h.2.2.2.1⟩
    have hmul : HasDerivAt (fun u ↦ D u * g u) (deriv D φ * g φ + D φ * deriv g φ) φ :=
      (h.hasDerivAt_D hβIoo).mul (h.hasDerivAt_g hβIoo)
    rw [hmul.deriv, hDβ, zero_mul, add_zero]
    exact h.deriv_D_mul_g_beta_nonneg
  · rw [diffQuot_of_ne _ hEq, hDβ, zero_mul, sub_zero]
    rcases lt_or_gt_of_ne hEq with hlt | hgt
    · rcases eq_or_lt_of_le hφ.1 with rfl | hγφ
      · simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      · exact div_nonneg_of_nonpos
          (h.mul_D_g_neg_on_Ioo_gamma_beta ⟨hγφ, hlt⟩).le (sub_nonpos.mpr hlt.le)
    · rcases eq_or_lt_of_le hφ.2 with rfl | hφ1
      · simp [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      · exact div_nonneg
          (h.mul_D_g_pos_on_Ioo_beta_one ⟨hgt, hφ1⟩).le (sub_nonneg.mpr hgt.le)

/-- When `f` is `C¹` and strictly concave on `[0, 1]` and `0 < α < γ < β < 1`,
the infimum of `δ(f, α)` over `[0, γ]` is achieved at `γ`. -/
theorem sInf_diffQuot_eq_of_strictConcaveOn {α γ β : ℝ} {f : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγβ : γ < β) (hβ1 : β < 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconc : StrictConcaveOn ℝ (Icc 0 1) f) :
    sInf (diffQuot f α '' Icc 0 γ) = diffQuot f α γ := by
  have hαIcc : α ∈ Icc (0 : ℝ) 1 := ⟨h0α.le, by linarith⟩
  have hγIcc : γ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hne : (diffQuot f α '' Icc 0 γ).Nonempty := ⟨diffQuot f α γ, γ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hle : ∀ φ ∈ Icc 0 γ, diffQuot f α γ ≤ diffQuot f α φ := by
    intro φ hφ
    have hφIcc : φ ∈ Icc (0 : ℝ) 1 := ⟨hφ.1, by linarith [hφ.2]⟩
    by_cases hφγ : φ = γ
    · subst hφγ; exact le_rfl
    · have hlt : φ < γ := lt_of_le_of_ne hφ.2 hφγ
      by_cases hφα : φ = α
      · subst hφα
        rw [diffQuot_self, diffQuot_of_ne f (ne_of_gt hαγ)]
        have hd : HasDerivAt f (deriv f φ) φ := hasDerivAt_of_contDiffOn_Icc hf ⟨h0α, by linarith⟩
        have htend : Tendsto (slope f φ) (𝓝[>] φ) (𝓝 (deriv f φ)) :=
          (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono φ fun u hu ↦ ne_of_gt hu)
        refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hαγ) fun u hu ↦ ?_)
        rw [slope_def_field]
        exact (hconc.secant_strict_mono hαIcc ⟨by linarith [hu.1], by linarith [hu.2]⟩ hγIcc
          (ne_of_gt hu.1) (ne_of_gt hαγ) hu.2).le
      · rw [diffQuot_of_ne f (ne_of_gt hαγ), diffQuot_of_ne f hφα]
        exact (hconc.secant_strict_mono hαIcc hφIcc hγIcc hφα (ne_of_gt hαγ) hlt).le
  refine le_antisymm (csInf_le ⟨diffQuot f α γ, ?_⟩ ⟨γ, ⟨by linarith, le_rfl⟩, rfl⟩)
    (le_csInf hne ?_)
  · rintro y ⟨φ, hφ, rfl⟩
    exact hle φ hφ
  · rintro y ⟨φ, hφ, rfl⟩
    exact hle φ hφ

/-- When `f` is `C¹` and strictly concave on `[0, 1]` and `0 < α < γ < β < 1`,
the supremum of `δ(f, β)` over `[γ, 1]` is achieved at `γ`. -/
theorem sSup_diffQuot_eq_of_strictConcaveOn {α γ β : ℝ} {f : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγβ : γ < β) (hβ1 : β < 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconc : StrictConcaveOn ℝ (Icc 0 1) f) :
    sSup (diffQuot f β '' Icc γ 1) = diffQuot f β γ := by
  have hβIcc : β ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hβ1.le⟩
  have hγIcc : γ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hne : (diffQuot f β '' Icc γ 1).Nonempty := ⟨diffQuot f β γ, γ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hle : ∀ φ ∈ Icc γ 1, diffQuot f β φ ≤ diffQuot f β γ := by
    intro φ hφ
    have hφIcc : φ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hφ.1], hφ.2⟩
    by_cases hφγ : φ = γ
    · subst hφγ; exact le_rfl
    · have hlt : γ < φ := lt_of_le_of_ne hφ.1 (Ne.symm hφγ)
      by_cases hφβ : φ = β
      · subst hφβ
        rw [diffQuot_self, diffQuot_of_ne f (ne_of_lt hγβ)]
        have hd : HasDerivAt f (deriv f φ) φ :=
          hasDerivAt_of_contDiffOn_Icc hf ⟨by linarith, hβ1⟩
        have htend : Tendsto (slope f φ) (𝓝[<] φ) (𝓝 (deriv f φ)) :=
          (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono φ fun u hu ↦ ne_of_lt hu)
        refine le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hγβ) fun u hu ↦ ?_)
        rw [slope_def_field]
        exact (hconc.secant_strict_mono hβIcc hγIcc ⟨by linarith [hu.1], by linarith [hu.2]⟩
          (ne_of_lt hγβ) (ne_of_lt hu.2) hu.1).le
      · rw [diffQuot_of_ne f (ne_of_lt hγβ), diffQuot_of_ne f hφβ]
        exact (hconc.secant_strict_mono hβIcc hγIcc hφIcc (ne_of_lt hγβ) hφβ hlt).le
  refine le_antisymm (csSup_le hne ?_)
    (le_csSup ⟨diffQuot f β γ, ?_⟩ ⟨γ, ⟨le_rfl, by linarith⟩, rfl⟩)
  · rintro y ⟨φ, hφ, rfl⟩
    exact hle φ hφ
  · rintro y ⟨φ, hφ, rfl⟩
    exact hle φ hφ

/-- When `f` is `C¹` and strictly concave on `[0, 1]` and `0 < α < γ < β < 1`,
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β) > 0`. -/
theorem sInf_diffQuot_sub_sSup_diffQuot_pos_of_strictConcaveOn {α γ β : ℝ} {f : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγβ : γ < β) (hβ1 : β < 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconc : StrictConcaveOn ℝ (Icc 0 1) f) :
    0 < sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1) := by
  rw [sInf_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf hconc,
    sSup_diffQuot_eq_of_strictConcaveOn h0α hαγ hγβ hβ1 hf hconc,
    diffQuot_of_ne f (ne_of_gt hαγ), diffQuot_of_ne f (ne_of_lt hγβ)]
  have h1 : (f γ - f β) / (γ - β) = (f β - f γ) / (β - γ) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [h1, sub_pos]
  have hαIcc : α ∈ Icc (0 : ℝ) 1 := ⟨h0α.le, by linarith⟩
  have hβIcc : β ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hβ1.le⟩
  exact hconc.slope_anti_adjacent hαIcc hβIcc hαγ hγβ

end DiffQuotAPI

/-! ## Section 5: Biological Model with Biased Movements -/

/-- Convective flux `f(u) = -(C_i D_i + C_g D_g) u (1 - u)² - C_g D_g u (1 - u)` of the
two-group biased-movement model. -/
@[nolint defsWithUnderscore]
def modelF (Ci Cg Di Dg u : ℝ) : ℝ :=
  -(Ci * Di + Cg * Dg) * u * (1 - u) ^ 2 - Cg * Dg * u * (1 - u)

/-- Definitional unfolding of `modelF`. -/
lemma modelF_def (Ci Cg Di Dg u : ℝ) :
    modelF Ci Cg Di Dg u = -(Ci * Di + Cg * Dg) * u * (1 - u) ^ 2 - Cg * Dg * u * (1 - u) := by
  rfl

/-- Diffusivity `D(u) = D_i (1 - 4u + 3u²) + D_g (4u - 3u²)` of the two-group model. -/
@[nolint defsWithUnderscore]
def modelD (Di Dg u : ℝ) : ℝ :=
  Di * (1 - 4 * u + 3 * u ^ 2) + Dg * (4 * u - 3 * u ^ 2)

/-- Definitional unfolding of `modelD`. -/
lemma modelD_def (Di Dg u : ℝ) :
    modelD Di Dg u = Di * (1 - 4 * u + 3 * u ^ 2) + Dg * (4 * u - 3 * u ^ 2) := by
  rfl

/-- Reaction term `g(u) = λ_g u (1 - u) + (λ_i - λ_g - (k_i - k_g)) u (1 - u)² - k_g u` of the
two-group model. -/
@[nolint defsWithUnderscore]
def modelG (lamI lamG kI kG u : ℝ) : ℝ :=
  lamG * u * (1 - u) + (lamI - lamG - (kI - kG)) * u * (1 - u) ^ 2 - kG * u

/-- Definitional unfolding of `modelG`. -/
lemma modelG_def (lamI lamG kI kG u : ℝ) :
    modelG lamI lamG kI kG u =
      lamG * u * (1 - u) + (lamI - lamG - (kI - kG)) * u * (1 - u) ^ 2 - kG * u := by
  rfl

/-- Auxiliary root parameter `ω = √((D_i - 4 D_g) / (D_i - D_g))`. -/
@[nolint defsWithUnderscore]
def modelOmega (Di Dg : ℝ) : ℝ :=
  Real.sqrt ((Di - 4 * Dg) / (Di - Dg))

/-- Definitional unfolding of `modelOmega`. -/
lemma modelOmega_def (Di Dg : ℝ) :
    modelOmega Di Dg = Real.sqrt ((Di - 4 * Dg) / (Di - Dg)) := by
  rfl

/-- Lower diffusivity zero `α = (2 - ω) / 3`. -/
@[nolint defsWithUnderscore]
def modelAlpha (Di Dg : ℝ) : ℝ :=
  2 / 3 - modelOmega Di Dg / 3

/-- Definitional unfolding of `modelAlpha`. -/
lemma modelAlpha_def (Di Dg : ℝ) :
    modelAlpha Di Dg = 2 / 3 - modelOmega Di Dg / 3 := by
  rfl

/-- Upper diffusivity zero `β = (2 + ω) / 3`. -/
@[nolint defsWithUnderscore]
def modelBeta (Di Dg : ℝ) : ℝ :=
  2 / 3 + modelOmega Di Dg / 3

/-- Definitional unfolding of `modelBeta`. -/
lemma modelBeta_def (Di Dg : ℝ) :
    modelBeta Di Dg = 2 / 3 + modelOmega Di Dg / 3 := by
  rfl

/-- Net decay rate `r_i = k_i - λ_i` of isolated individuals. -/
@[nolint defsWithUnderscore]
def modelRi (kI lamI : ℝ) : ℝ :=
  kI - lamI

/-- Definitional unfolding of `modelRi`. -/
lemma modelRi_def (kI lamI : ℝ) :
    modelRi kI lamI = kI - lamI := by
  rfl

/-- Allee threshold `γ = r_i / (r_i + λ_g)`. -/
@[nolint defsWithUnderscore]
def modelGamma (rI lamG : ℝ) : ℝ :=
  rI / (rI + lamG)

/-- Definitional unfolding of `modelGamma`. -/
lemma modelGamma_def (rI lamG : ℝ) :
    modelGamma rI lamG = rI / (rI + lamG) := by
  rfl

/-- Dimensionless bias ratio `s = C_i / |C_g|`. -/
@[nolint defsWithUnderscore]
def modelS (Ci Cg : ℝ) : ℝ :=
  Ci / |Cg|

/-- Definitional unfolding of `modelS`. -/
lemma modelS_def (Ci Cg : ℝ) :
    modelS Ci Cg = Ci / |Cg| := by
  rfl

/-- Dimensionless diffusivity ratio `d = D_i / D_g`. -/
@[nolint defsWithUnderscore]
def modelRatioD (Di Dg : ℝ) : ℝ :=
  Di / Dg

/-- Definitional unfolding of `modelRatioD`. -/
lemma modelRatioD_def (Di Dg : ℝ) :
    modelRatioD Di Dg = Di / Dg := by
  rfl

/-- Dimensionless rate ratio `μ = r_i / λ_g`. -/
@[nolint defsWithUnderscore]
def modelMu (rI lamG : ℝ) : ℝ :=
  rI / lamG

/-- Definitional unfolding of `modelMu`. -/
lemma modelMu_def (rI lamG : ℝ) :
    modelMu rI lamG = rI / lamG := by
  rfl

/-- Dimensionless grouped parameter `E_g = |C_g| √(D_g / λ_g)`. -/
@[nolint defsWithUnderscore]
def modelEg (Cg Dg lamG : ℝ) : ℝ :=
  |Cg| * Real.sqrt (Dg / lamG)

/-- Definitional unfolding of `modelEg`. -/
lemma modelEg_def (Cg Dg lamG : ℝ) :
    modelEg Cg Dg lamG = |Cg| * Real.sqrt (Dg / lamG) := by
  rfl

/-- Shorthand coefficient `p = C_i D_i + C_g D_g`. -/
@[nolint defsWithUnderscore]
def modelP (Ci Cg Di Dg : ℝ) : ℝ :=
  Ci * Di + Cg * Dg

/-- Definitional unfolding of `modelP`. -/
lemma modelP_def (Ci Cg Di Dg : ℝ) :
    modelP Ci Cg Di Dg = Ci * Di + Cg * Dg := by
  rfl

/-- Shorthand coefficient `q = C_g D_g`. -/
@[nolint defsWithUnderscore]
def modelQ (Cg Dg : ℝ) : ℝ :=
  Cg * Dg

/-- Definitional unfolding of `modelQ`. -/
lemma modelQ_def (Cg Dg : ℝ) :
    modelQ Cg Dg = Cg * Dg := by
  rfl

/-- Admissibility conditions on the eight biological model parameters:
`C_g < 0`, `D_i > 4 D_g > 0`, `r_i = k_i - λ_i > 0`, `k_g = 0`, `λ_g > 0`, and
`(1 - ω) / (2 + ω) < λ_g / r_i < (1 + ω) / (2 - ω)`. -/
@[nolint defsWithUnderscore]
def IsModelAdmissible (_Ci Cg Di Dg lamI lamG kI kG : ℝ) : Prop :=
  Cg < 0 ∧ 0 < Dg ∧ 4 * Dg < Di ∧
  0 < modelRi kI lamI ∧ kG = 0 ∧ 0 < lamG ∧
  (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI ∧
  lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)

/-- Definitional unfolding of `IsModelAdmissible`. -/
lemma isModelAdmissible_def {Ci Cg Di Dg lamI lamG kI kG : ℝ} :
    IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG =
      (Cg < 0 ∧ 0 < Dg ∧ 4 * Dg < Di ∧
        0 < modelRi kI lamI ∧ kG = 0 ∧ 0 < lamG ∧
        (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI ∧
        lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg)) := by
  rfl

@[simp, grind =]
lemma isModelAdmissible_iff {Ci Cg Di Dg lamI lamG kI kG : ℝ} :
    IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ↔
      Cg < 0 ∧ 0 < Dg ∧ 4 * Dg < Di ∧
      0 < modelRi kI lamI ∧ kG = 0 ∧ 0 < lamG ∧
      (1 - modelOmega Di Dg) / (2 + modelOmega Di Dg) < lamG / modelRi kI lamI ∧
      lamG / modelRi kI lamI < (1 + modelOmega Di Dg) / (2 - modelOmega Di Dg) :=
  Iff.rfl


section ModelAPI

/-- Derivative of `modelF Ci Cg Di Dg` at `u`. -/
lemma hasDerivAt_modelF (Ci Cg Di Dg u : ℝ) :
    HasDerivAt (modelF Ci Cg Di Dg)
      (-(Ci * Di + Cg * Dg) * (3 * u ^ 2 - 4 * u + 1) + Cg * Dg * (2 * u - 1)) u := by
  unfold modelF
  have ha : HasDerivAt (fun x : ℝ ↦ -(Ci * Di + Cg * Dg) * x) (-(Ci * Di + Cg * Dg) * 1) u :=
    (hasDerivAt_id u).const_mul _
  have hb : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2)
      ((2 : ℕ) * (1 - u) ^ (2 - 1) * (0 - 1)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).fun_pow 2
  have h1 : HasDerivAt (fun x : ℝ ↦ -(Ci * Di + Cg * Dg) * x * (1 - x) ^ 2)
      (-(Ci * Di + Cg * Dg) * 1 * (1 - u) ^ 2 +
        -(Ci * Di + Cg * Dg) * u * ((2 : ℕ) * (1 - u) ^ (2 - 1) * (0 - 1))) u :=
    ha.mul hb
  have hc : HasDerivAt (fun x : ℝ ↦ Cg * Dg * x) (Cg * Dg * 1) u :=
    (hasDerivAt_id u).const_mul _
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ ↦ Cg * Dg * x * (1 - x))
      (Cg * Dg * 1 * (1 - u) + Cg * Dg * u * (0 - 1)) u :=
    hc.mul hd
  convert h1.sub h2 using 1
  norm_num
  ring

/-- Derivative of `modelD Di Dg` at `u`. -/
lemma hasDerivAt_modelD (Di Dg u : ℝ) :
    HasDerivAt (modelD Di Dg) (-(Di - Dg) * (4 - 6 * u)) u := by
  unfold modelD
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
  have h1 : HasDerivAt (fun x : ℝ ↦ Di * (1 - 4 * x + 3 * x ^ 2))
      (Di * (0 - 4 * 1 + 3 * ((2 : ℕ) * u ^ (2 - 1)))) u :=
    (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 4)).add
      (hsq.const_mul 3)).const_mul Di
  have h2 : HasDerivAt (fun x : ℝ ↦ Dg * (4 * x - 3 * x ^ 2))
      (Dg * (4 * 1 - 3 * ((2 : ℕ) * u ^ (2 - 1)))) u :=
    (((hasDerivAt_id u).const_mul 4).sub (hsq.const_mul 3)).const_mul Dg
  convert h1.add h2 using 1
  norm_num
  ring

/-- Derivative of `modelG lamI lamG kI kG` at `u`. -/
lemma hasDerivAt_modelG (lamI lamG kI kG u : ℝ) :
    HasDerivAt (modelG lamI lamG kI kG)
      (lamG * (1 - 2 * u) + (lamI - lamG - (kI - kG)) * (3 * u ^ 2 - 4 * u + 1) - kG) u := by
  unfold modelG
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
  have h1 : HasDerivAt (fun x : ℝ ↦ lamG * x * (1 - x))
      (lamG * 1 * (1 - u) + lamG * u * (0 - 1)) u :=
    ((hasDerivAt_id u).const_mul lamG).mul hsub
  have h2 : HasDerivAt (fun x : ℝ ↦ (lamI - lamG - (kI - kG)) * x * (1 - x) ^ 2)
      ((lamI - lamG - (kI - kG)) * 1 * (1 - u) ^ 2 +
        (lamI - lamG - (kI - kG)) * u * ((2 : ℕ) * (1 - u) ^ (2 - 1) * (0 - 1))) u :=
    ((hasDerivAt_id u).const_mul (lamI - lamG - (kI - kG))).mul (hsub.fun_pow 2)
  have h3 : HasDerivAt (fun x : ℝ ↦ kG * x) (kG * 1) u :=
    (hasDerivAt_id u).const_mul kG
  convert (h1.add h2).sub h3 using 1
  norm_num
  ring

/-- `modelF Ci Cg Di Dg` is smooth of any order `n`. -/
lemma contDiff_modelF (Ci Cg Di Dg : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (modelF Ci Cg Di Dg) := by
  unfold modelF
  exact (((contDiff_const.mul contDiff_id).mul ((contDiff_const.sub contDiff_id).pow 2)).sub
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)))

/-- `modelD Di Dg` is smooth of any order `n`. -/
lemma contDiff_modelD (Di Dg : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (modelD Di Dg) := by
  unfold modelD
  exact (contDiff_const.mul
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2)))).add
    (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))))

/-- `modelG lamI lamG kI kG` is smooth of any order `n`. -/
lemma contDiff_modelG (lamI lamG kI kG : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (modelG lamI lamG kI kG) := by
  unfold modelG
  exact (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).add
    ((contDiff_const.mul contDiff_id).mul ((contDiff_const.sub contDiff_id).pow 2))).sub
    (contDiff_const.mul contDiff_id)

/-- When `0 < D_g` and `4 D_g < D_i`, we have `0 < ω`. -/
lemma modelOmega_pos {Di Dg : ℝ} (hDg : 0 < Dg) (hDi : 4 * Dg < Di) :
    0 < modelOmega Di Dg := by
  unfold modelOmega
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- When `0 < D_g` and `4 D_g < D_i`, we have `ω < 1`. -/
lemma modelOmega_lt_one {Di Dg : ℝ} (hDg : 0 < Dg) (hDi : 4 * Dg < Di) :
    modelOmega Di Dg < 1 := by
  unfold modelOmega
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- Expressing `ω` in terms of the ratio `d = D_i / D_g`: `ω = √((d - 4) / (d - 1))`. -/
lemma modelOmega_eq_ratio {Di Dg : ℝ} (hDg : Dg ≠ 0) :
    modelOmega Di Dg = Real.sqrt ((modelRatioD Di Dg - 4) / (modelRatioD Di Dg - 1)) := by
  unfold modelOmega modelRatioD
  congr 1
  field_simp [hDg]

/-- Sum of the diffusivity zeros: `α + β = 4 / 3`. -/
lemma modelAlpha_add_modelBeta (Di Dg : ℝ) :
    modelAlpha Di Dg + modelBeta Di Dg = 4 / 3 := by
  unfold modelAlpha modelBeta
  ring

/-- Distance between the diffusivity zeros: `β - α = 2 ω / 3`. -/
lemma modelBeta_sub_modelAlpha (Di Dg : ℝ) :
    modelBeta Di Dg - modelAlpha Di Dg = 2 * modelOmega Di Dg / 3 := by
  unfold modelAlpha modelBeta
  ring

/-- Factorization `D(u) = 3 (D_i - D_g) (u - α) (u - β)` when `0 < D_g` and `4 D_g < D_i`. -/
lemma modelD_factored {Di Dg : ℝ} (hDg : 0 < Dg) (hDi : 4 * Dg < Di) (u : ℝ) :
    modelD Di Dg u = 3 * (Di - Dg) * (u - modelAlpha Di Dg) * (u - modelBeta Di Dg) := by
  have hsq : modelOmega Di Dg ^ 2 = (Di - 4 * Dg) / (Di - Dg) := by
    unfold modelOmega
    exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hne : Di - Dg ≠ 0 := by linarith
  unfold modelD modelAlpha modelBeta
  have h1 : 3 * (Di - Dg) * (u - (2 / 3 - modelOmega Di Dg / 3)) *
      (u - (2 / 3 + modelOmega Di Dg / 3)) =
      (Di - Dg) * (3 * u ^ 2 - 4 * u + 4 / 3 - modelOmega Di Dg ^ 2 / 3) := by
    ring
  rw [h1, hsq]
  field_simp [hne]
  ring

/-- Factorization `g(u) = (r_i + λ_g) u (1 - u) (u - γ)` when `k_g = 0` and `r_i + λ_g ≠ 0`. -/
lemma modelG_factored {lamI lamG kI : ℝ} (hne : modelRi kI lamI + lamG ≠ 0) (u : ℝ) :
    modelG lamI lamG kI 0 u =
      (modelRi kI lamI + lamG) * u * (1 - u) * (u - modelGamma (modelRi kI lamI) lamG) := by
  have hne' : kI - lamI + lamG ≠ 0 := hne
  unfold modelG modelRi modelGamma
  field_simp [hne']
  ring

/-- Explicit polynomial formula for the difference quotient of `modelF`:
`δ(f, φ₀)(φ) = -(p + q) + (2p + q)(φ₀ + φ) - p (φ₀² + φ₀ φ + φ²)`. -/
lemma diffQuot_modelF_eq (Ci Cg Di Dg φ₀ φ : ℝ) :
    diffQuot (modelF Ci Cg Di Dg) φ₀ φ =
      -(modelP Ci Cg Di Dg + modelQ Cg Dg) +
        (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) * (φ₀ + φ) -
        modelP Ci Cg Di Dg * (φ₀ ^ 2 + φ₀ * φ + φ ^ 2) := by
  by_cases h : φ = φ₀
  · subst h
    rw [diffQuot_self, (hasDerivAt_modelF Ci Cg Di Dg φ).deriv]
    unfold modelP modelQ
    ring
  · rw [diffQuot_of_ne _ h]
    have hsub : φ - φ₀ ≠ 0 := sub_ne_zero.mpr h
    unfold modelF modelP modelQ
    field_simp [hsub]
    ring

end ModelAPI

end Papers.arxiv_2304_02305

end
