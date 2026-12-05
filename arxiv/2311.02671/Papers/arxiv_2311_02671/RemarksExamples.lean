module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v1,
   https://arxiv.org/abs/2311.02671v1 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_02671.FiniteExtension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.GradientFlow.MoreauYosida.Derivative

/-!
# Remarks and Explicit Examples on Half-Space Extensions of Convex Functions

This file formalizes the remarks and explicit examples accompanying the half-space convex
extension theorem of Ball and Horner (`arXiv:2311.02671v1`):

1. Moreau's subdifferential integration theorem on any real Hilbert space and the representation of
   every proper lower semicontinuous convex functional as the supremum of its exact affine
   minorants.
2. Rigidity of finite convex extensions of the zero boundary datum (`\Phi = 0`), ruling out strict
   convexity on `(0, \infty) \times \mathbb{R}^n` for `n \ge 1`.
3. Explicit smooth convex extensions of the indicator functional `i_{\{0\}}` via dual power
   suprema and superlinear perspective functionals.
4. Interpolable boundary pairs `(\Phi_0, \Phi_1)` on `[0, 1] \times \mathbb{R}^n`, convexity of the
   set of interpolable pairs, constancy of `\Phi_1` when `\Phi_0 = 0`, and interpolability of
   `(i_{\{0\}}, \Phi_1)` for superlinear convex `\Phi_1 : \mathbb{R}^n \to \mathbb{R}`.
5. Explicit quadratic infimal convolution of `-\ln y` on `(0, \infty)`, its convexity, lower
   semicontinuity, boundary convergence, and smoothness on the open upper half-plane.

## Main declarations

* `Papers.arxiv_2311_02671.moreau_eq_add_const_of_subdifferential_subset`: Moreau's
  subdifferential integration theorem on a real Hilbert space.
* `Papers.arxiv_2311_02671.exactAffineSup`, `Papers.arxiv_2311_02671.exactAffineSup_def`,
  `Papers.arxiv_2311_02671.exactAffineSup_eq_self`: representation of a proper lower
  semicontinuous convex functional as the supremum of its exact affine minorants.
* `Papers.arxiv_2311_02671.eq_of_convex_epigraph_zero_boundary`,
  `Papers.arxiv_2311_02671.not_strictConvexOn_of_zero_boundary`: rigidity of convex extensions of
  `0` and failure of strict convexity when `n \ge 1`.
* `Papers.arxiv_2311_02671.powerIndicatorExt`, `Papers.arxiv_2311_02671.iSup_power_dual_eq`,
  `Papers.arxiv_2311_02671.iSup_power_dual_eq_zero`,
  `Papers.arxiv_2311_02671.contDiffOn_powerIndicatorExt_even`,
  `Papers.arxiv_2311_02671.powerIndicatorExt_eq_perspectiveIndicatorExt`,
  `Papers.arxiv_2311_02671.powerIndicatorExt_properties`: power extensions of `i_{\{0\}}`, dual
  supremum identity, convexity/lower semicontinuity/boundary limits, and smoothness for even
  integer exponents.
* `Papers.arxiv_2311_02671.perspectiveIndicatorExt`,
  `Papers.arxiv_2311_02671.perspectiveIndicatorExt_properties`: perspective extensions of
  `i_{\{0\}}` from superlinear smooth convex functions.
* `Papers.arxiv_2311_02671.IsInterpolablePair`, `Papers.arxiv_2311_02671.isInterpolablePair_def`,
  `Papers.arxiv_2311_02671.isInterpolablePair_iff`,
  `Papers.arxiv_2311_02671.IsInterpolablePair.convex_comb`,
  `Papers.arxiv_2311_02671.eq_const_of_isInterpolablePair_zero`,
  `Papers.arxiv_2311_02671.isInterpolablePair_indicator_zero_of_superlinear`: interpolable
  boundary pairs.
* `Papers.arxiv_2311_02671.negLogEReal`, `Papers.arxiv_2311_02671.negLogEReal_properties`,
  `Papers.arxiv_2311_02671.negLogQuadExt`, `Papers.arxiv_2311_02671.infConv_negLogEReal_eq`,
  `Papers.arxiv_2311_02671.infConv_negLogEReal_zero`,
  `Papers.arxiv_2311_02671.negLogQuadExt_eq_infConvQuadExtension`,
  `Papers.arxiv_2311_02671.contDiffOn_negLogQuadExt`,
  `Papers.arxiv_2311_02671.negLogQuadExt_properties`: explicit infimal convolution of `-\ln y`
  and its convex, semicontinuity, boundary, and smoothness properties on
  `(0, \infty) \times \mathbb{R}`.

## Source correspondence

Read against `main.tex`:

* Remark 1, equations (25)–(26):
  `Papers.arxiv_2311_02671.moreau_eq_add_const_of_subdifferential_subset`,
  `Papers.arxiv_2311_02671.exactAffineSup`, `Papers.arxiv_2311_02671.exactAffineSup_eq_self`.
* Remark 3, equations (27)–(28):
  `Papers.arxiv_2311_02671.eq_of_convex_epigraph_zero_boundary`,
  `Papers.arxiv_2311_02671.not_strictConvexOn_of_zero_boundary`.
* Remark 4, equation (29):
  `Papers.arxiv_2311_02671.IsInterpolablePair`,
  `Papers.arxiv_2311_02671.IsInterpolablePair.convex_comb`,
  `Papers.arxiv_2311_02671.eq_const_of_isInterpolablePair_zero`,
  `Papers.arxiv_2311_02671.isInterpolablePair_indicator_zero_of_superlinear`.
* Example 1, equations (30)–(31):
  `Papers.arxiv_2311_02671.powerIndicatorExt`, `Papers.arxiv_2311_02671.iSup_power_dual_eq`,
  `Papers.arxiv_2311_02671.iSup_power_dual_eq_zero`,
  `Papers.arxiv_2311_02671.contDiffOn_powerIndicatorExt_even`,
  `Papers.arxiv_2311_02671.powerIndicatorExt_eq_perspectiveIndicatorExt`,
  `Papers.arxiv_2311_02671.powerIndicatorExt_properties`,
  `Papers.arxiv_2311_02671.perspectiveIndicatorExt`,
  `Papers.arxiv_2311_02671.perspectiveIndicatorExt_properties`.
* Example 2, equations (32)–(33):
  `Papers.arxiv_2311_02671.negLogEReal`, `Papers.arxiv_2311_02671.negLogEReal_properties`,
  `Papers.arxiv_2311_02671.negLogQuadExt`, `Papers.arxiv_2311_02671.infConv_negLogEReal_eq`,
  `Papers.arxiv_2311_02671.infConv_negLogEReal_zero`,
  `Papers.arxiv_2311_02671.negLogQuadExt_eq_infConvQuadExtension`,
  `Papers.arxiv_2311_02671.contDiffOn_negLogQuadExt`,
  `Papers.arxiv_2311_02671.negLogQuadExt_properties`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff NNReal InnerProductSpace

namespace Papers.arxiv_2311_02671

/-! ### Moreau's subdifferential integration theorem and exact affine minorants -/

section MoreauExactAffine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pointwise supremum of all exact affine minorants
`y ↦ Φ y₀ + ⟪b, y - y₀⟫_ℝ` indexed over pairs `(y₀, b)` with `b ∈ ∂Φ(y₀)`. -/
def exactAffineSup (Φ : H → EReal) (y : H) : EReal :=
  ⨆ (y₀ : H) (b : H) (_ : b ∈ TauCeti.subdifferential (innerₗ H) Φ y₀),
    (Φ y₀ + (⟪b, y - y₀⟫_ℝ : EReal))

/-- Defining formula for `exactAffineSup`. -/
theorem exactAffineSup_def (Φ : H → EReal) (y : H) :
    exactAffineSup Φ y =
      ⨆ (y₀ : H) (b : H) (_ : b ∈ TauCeti.subdifferential (innerₗ H) Φ y₀),
        (Φ y₀ + (⟪b, y - y₀⟫_ℝ : EReal)) :=
  (rfl)

/-- Every exact affine minorant lies below `Φ`, so `exactAffineSup Φ y ≤ Φ y`. -/
private lemma exactAffineSup_le (Φ : H → EReal) (y : H) : exactAffineSup Φ y ≤ Φ y := by
  rw [exactAffineSup_def]
  refine iSup_le fun y₀ ↦ iSup_le fun b ↦ iSup_le fun hb ↦ ?_
  simpa only [innerₗ_apply_apply, real_inner_comm] using
    TauCeti.add_le_of_mem_subdifferential (innerₗ H) hb y

/-- Lower bound for `exactAffineSup Φ y` from a single subgradient `b ∈ ∂Φ(y₀)`. -/
private lemma le_exactAffineSup {Φ : H → EReal} {y₀ b : H}
    (hb : b ∈ TauCeti.subdifferential (innerₗ H) Φ y₀) (y : H) :
    Φ y₀ + (⟪b, y - y₀⟫_ℝ : EReal) ≤ exactAffineSup Φ y := by
  rw [exactAffineSup_def]
  exact le_iSup_of_le y₀ (le_iSup_of_le b (le_iSup_of_le hb le_rfl))

/-- **Moreau's subdifferential integration theorem.** On a real Hilbert space `H`, if `Φ` and `Ψ`
are proper lower semicontinuous functionals with convex real epigraphs satisfying
`∂Φ(y) ⊆ ∂Ψ(y)` for every `y : H`, then `Ψ` differs from `Φ` by a real constant. -/
theorem moreau_eq_add_const_of_subdifferential_subset [CompleteSpace H] {Φ Ψ : H → EReal}
    (hΦ_prop : TauCeti.IsProper Φ) (hΦ_lsc : LowerSemicontinuous Φ)
    (hΦ_conv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hΨ_prop : TauCeti.IsProper Ψ) (hΨ_lsc : LowerSemicontinuous Ψ)
    (hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ p.2})
    (hsub : ∀ y, TauCeti.subdifferential (innerₗ H) Φ y ⊆
      TauCeti.subdifferential (innerₗ H) Ψ y) :
    ∃ c : ℝ, ∀ y, Ψ y = Φ y + (c : EReal) := by
  have hprox : ∀ (τ : ℝ≥0), 0 < τ → ∀ x : H,
      TauCeti.proximalMap Ψ τ x = TauCeti.proximalMap Φ τ x := by
    intro τ hτ x
    have hmemΦ := TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ_prop hΦ_conv hΦ_lsc hτ x
    have hmemΨ := hsub _ hmemΦ
    exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΨ_prop hΨ_conv hΨ_lsc hτ).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΨ_prop hΨ_conv hτ).2
        hmemΨ)).symm
  set y₀ : H := TauCeti.proximalMap Φ 1 0
  set b : H := ((1 : ℝ≥0) : ℝ)⁻¹ • (0 - y₀)
  have hbΦ : b ∈ TauCeti.subdifferential (innerₗ H) Φ y₀ :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ_prop hΦ_conv hΦ_lsc zero_lt_one 0
  have hbΨ : b ∈ TauCeti.subdifferential (innerₗ H) Ψ y₀ := hsub y₀ hbΦ
  refine ⟨(Ψ y₀).toReal - (Φ y₀).toReal, fun y ↦ ?_⟩
  have henv_eq : ∀ (τ : ℝ≥0), 0 < τ → ∀ x : H,
      TauCeti.moreauEnvelope Ψ τ x =
        TauCeti.moreauEnvelope Φ τ x + ((Ψ y₀).toReal - (Φ y₀).toReal) := by
    intro τ hτ x
    have hdiff_grad : ∀ z : H,
        HasFDerivAt (fun w ↦ TauCeti.moreauEnvelope Ψ τ w - TauCeti.moreauEnvelope Φ τ w)
          (0 : H →L[ℝ] ℝ) z := by
      intro z
      have hΨg := hasGradientAt_iff_hasFDerivAt.1
        (TauCeti.hasGradientAt_moreauEnvelope hΨ_prop hΨ_conv hΨ_lsc hτ z)
      have hΦg := hasGradientAt_iff_hasFDerivAt.1
        (TauCeti.hasGradientAt_moreauEnvelope hΦ_prop hΦ_conv hΦ_lsc hτ z)
      rw [hprox τ hτ z] at hΨg
      have hsub_fd := hΨg.sub hΦg
      rw [sub_self] at hsub_fd
      exact hsub_fd
    have hconst := is_const_of_fderiv_eq_zero
      (fun z ↦ (hdiff_grad z).differentiableAt)
      (fun z ↦ (hdiff_grad z).fderiv) x (y₀ + (τ : ℝ) • b)
    have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
    have hz_step : (τ : ℝ)⁻¹ • ((y₀ + (τ : ℝ) • b) - y₀) = b := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hτ_ne]
    have hpΦ : y₀ = TauCeti.proximalMap Φ τ (y₀ + (τ : ℝ) • b) :=
      (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΦ_prop hΦ_conv hΦ_lsc hτ).2
        ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΦ_prop hΦ_conv hτ).2
          (hz_step.symm ▸ hbΦ))
    have hpΨ : y₀ = TauCeti.proximalMap Ψ τ (y₀ + (τ : ℝ) • b) :=
      (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hΨ_prop hΨ_conv hΨ_lsc hτ).2
        ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hΨ_prop hΨ_conv hτ).2
          (hz_step.symm ▸ hbΨ))
    have heΦ :=
      TauCeti.moreauEnvelope_eq_toReal_add_div hΦ_prop hΦ_conv hΦ_lsc hτ (y₀ + (τ : ℝ) • b)
    have heΨ :=
      TauCeti.moreauEnvelope_eq_toReal_add_div hΨ_prop hΨ_conv hΨ_lsc hτ (y₀ + (τ : ℝ) • b)
    rw [← hpΦ] at heΦ; rw [← hpΨ] at heΨ; linarith
  have hMY_eq : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0,
      TauCeti.moreauYosida Ψ τ y =
        TauCeti.moreauYosida Φ τ y + (((Ψ y₀).toReal - (Φ y₀).toReal : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida hΨ_prop hΨ_conv hΨ_lsc hτ y,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hΦ_prop hΦ_conv hΦ_lsc hτ y,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    exact henv_eq τ hτ y
  have htΦ := TauCeti.tendsto_moreauYosida_nhdsGT_zero (hΦ_lsc y) zero_lt_one
    (TauCeti.moreauYosida_ne_bot_of_isProper hΦ_prop hΦ_conv hΦ_lsc zero_lt_one y)
  have htΨ := TauCeti.tendsto_moreauYosida_nhdsGT_zero (hΨ_lsc y) zero_lt_one
    (TauCeti.moreauYosida_ne_bot_of_isProper hΨ_prop hΨ_conv hΨ_lsc zero_lt_one y)
  have hadd_cont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (Φ y, (((Ψ y₀).toReal - (Φ y₀).toReal : ℝ) : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  exact tendsto_nhds_unique htΨ ((hadd_cont.tendsto.comp
    (htΦ.prodMk_nhds tendsto_const_nhds)).congr' (hMY_eq.mono fun _ h ↦ h.symm))

/-- **Exact affine minorant representation.** Every proper lower semicontinuous functional `Φ`
with convex real epigraph on a real Hilbert space `H` equals the pointwise supremum of its exact
affine minorants: `exactAffineSup Φ = Φ`. -/
theorem exactAffineSup_eq_self [CompleteSpace H] {Φ : H → EReal}
    (hΦ_prop : TauCeti.IsProper Φ) (hΦ_lsc : LowerSemicontinuous Φ)
    (hΦ_conv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) :
    exactAffineSup Φ = Φ := by
  set Ψ : H → EReal := exactAffineSup Φ
  set y₁ : H := TauCeti.proximalMap Φ 1 0
  set b₁ : H := ((1 : ℝ≥0) : ℝ)⁻¹ • (0 - y₁)
  have hb₁ : b₁ ∈ TauCeti.subdifferential (innerₗ H) Φ y₁ :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ_prop hΦ_conv hΦ_lsc zero_lt_one 0
  have hΨ_le : ∀ y, Ψ y ≤ Φ y := exactAffineSup_le Φ
  have hΨ_prop : TauCeti.IsProper Ψ := TauCeti.isProper_iff.2
    ⟨fun y hbot ↦ by
      have hle : Φ y₁ + (⟪b₁, y - y₁⟫_ℝ : EReal) ≤ ⊥ := hbot ▸ (le_exactAffineSup hb₁ y : _ ≤ Ψ y)
      rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hb₁)
        (TauCeti.ne_bot_of_mem_subdifferential _ hb₁), ← EReal.coe_add] at hle
      exact EReal.coe_ne_bot _ (le_bot_iff.1 hle),
     y₁, ne_top_of_le_ne_top (TauCeti.ne_top_of_mem_subdifferential _ hb₁) (hΨ_le y₁)⟩
  have hΨ_lsc : LowerSemicontinuous Ψ := by
    refine lowerSemicontinuous_iSup fun y₀ ↦ lowerSemicontinuous_iSup fun b ↦
      lowerSemicontinuous_iSup fun hb ↦ ?_
    have hfin : Φ y₀ = ((Φ y₀).toReal : EReal) :=
      (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hb)
        (TauCeti.ne_bot_of_mem_subdifferential _ hb)).symm
    have heq_fn : (fun y : H ↦ Φ y₀ + (⟪b, y - y₀⟫_ℝ : EReal)) =
        fun y : H ↦ (((Φ y₀).toReal + ⟪b, y - y₀⟫_ℝ : ℝ) : EReal) := by
      ext y
      exact (congrArg (· + (⟪b, y - y₀⟫_ℝ : EReal)) hfin).trans (EReal.coe_add _ _).symm
    rw [heq_fn]
    exact (continuous_coe_real_ereal.comp (continuous_const.add
      (continuous_const.inner (continuous_id.sub continuous_const)))).lowerSemicontinuous
  have hΨ_conv : Convex ℝ {p : H × ℝ | Ψ p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    rw [show Ψ (a • p₁.1 + b • p₂.1) = exactAffineSup Φ (a • p₁.1 + b • p₂.1) from rfl,
      exactAffineSup_def]
    refine iSup_le fun y₀ ↦ iSup_le fun v ↦ iSup_le fun hv ↦ ?_
    have h1 := (le_exactAffineSup hv p₁.1).trans hp₁
    have h2 := (le_exactAffineSup hv p₂.1).trans hp₂
    have hfin : Φ y₀ = ((Φ y₀).toReal : EReal) :=
      (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hv)
        (TauCeti.ne_bot_of_mem_subdifferential _ hv)).symm
    rw [hfin, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2 ⊢
    have hcomb : a • p₁.1 + b • p₂.1 - y₀ = a • (p₁.1 - y₀) + b • (p₂.1 - y₀) := by
      calc a • p₁.1 + b • p₂.1 - y₀ = a • p₁.1 + b • p₂.1 - (a + b) • y₀ := by rw [hab, one_smul]
        _ = a • (p₁.1 - y₀) + b • (p₂.1 - y₀) := by module
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 := mul_le_mul_of_nonneg_left h2 hb
    have hΦsum : a * (Φ y₀).toReal + b * (Φ y₀).toReal = (Φ y₀).toReal := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hsub : ∀ y₀, TauCeti.subdifferential (innerₗ H) Φ y₀ ⊆
      TauCeti.subdifferential (innerₗ H) Ψ y₀ := by
    intro y₀ b hb
    have heq : Ψ y₀ = Φ y₀ := le_antisymm (hΨ_le y₀) <| by
      simpa only [sub_self, inner_zero_right, EReal.coe_zero, add_zero] using
        le_exactAffineSup hb y₀
    refine (TauCeti.mem_subdifferential_iff (innerₗ H)).2
      ⟨heq ▸ TauCeti.ne_bot_of_mem_subdifferential _ hb,
       heq ▸ TauCeti.ne_top_of_mem_subdifferential _ hb, fun y ↦ ?_⟩
    rw [heq, innerₗ_apply_apply, real_inner_comm]
    exact le_exactAffineSup hb y
  obtain ⟨c, hc⟩ := moreau_eq_add_const_of_subdifferential_subset
    hΦ_prop hΦ_lsc hΦ_conv hΨ_prop hΨ_lsc hΨ_conv hsub
  have hc0 : c = 0 := by
    have heq : Ψ y₁ = Φ y₁ := le_antisymm (hΨ_le y₁) <| by
      simpa only [sub_self, inner_zero_right, EReal.coe_zero, add_zero] using
        le_exactAffineSup hb₁ y₁
    have h1 := hc y₁
    rw [heq, ← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hb₁)
      (TauCeti.ne_bot_of_mem_subdifferential _ hb₁), ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
    linarith
  ext y; simpa [hc0] using hc y

end MoreauExactAffine

/-! ### Rigidity of convex extensions of `Φ = 0` -/

section ZeroBoundaryRigidity

private lemma eq_of_convex_epigraph_zero_boundary_Ioo {n : ℕ} {R : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2})
    (hfin : ∀ x ∈ Set.Ioo (0 : ℝ) R, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤)
    (hzero : ∀ y, φ (0, y) = 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) R) (y y' : EuclideanSpace ℝ (Fin n)) :
    φ (x, y) = φ (x, y') := by
  have hle : ∀ u v : EuclideanSpace ℝ (Fin n), (φ (x, v)).toReal ≤ (φ (x, u)).toReal := by
    intro u v
    set g : ℝ → ℝ := fun t ↦ (φ (t, v)).toReal
    have hg_conv : ConvexOn ℝ (Set.Ioo (0 : ℝ) R) g := by
      refine ⟨convex_Ioo 0 R, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
      have hcomb := TauCeti.le_coe_of_convex_epigraph hconv (hfin t₁ ht₁ v).2 (hfin t₂ ht₂ v).2
        ha hb hab
      have hpt : a • (t₁, v) + b • (t₂, v) = (a * t₁ + b * t₂, v) :=
        Prod.ext (by simp [smul_eq_mul]) (by simp [← add_smul, hab])
      rw [hpt] at hcomb
      simpa only [g, smul_eq_mul, EReal.toReal_coe] using
        EReal.toReal_le_toReal hcomb (hfin _ (convex_Ioo 0 R ht₁ ht₂ ha hb hab) v).1
          (EReal.coe_ne_top _)
    have htend_l : Tendsto g (𝓝[<] x) (𝓝 (g x)) :=
      ((hg_conv.continuousOn isOpen_Ioo).continuousAt
        (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
    have htend_r : Tendsto (fun t : ℝ ↦ (t / x) * (φ (x, u)).toReal) (𝓝[<] x)
        (𝓝 ((φ (x, u)).toReal)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (t / x) * (φ (x, u)).toReal) (𝓝 x)
          (𝓝 ((x / x) * (φ (x, u)).toReal)) :=
        ((continuous_id.div_const x).mul continuous_const).tendsto x
      rw [div_self hx.1.ne', one_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto htend_l htend_r ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx.1), self_mem_nhdsWithin] with t ht0 htx
    have hε : 0 < x - t := sub_pos.2 htx
    set z : EuclideanSpace ℝ (Fin n) := (x - t)⁻¹ • (x • v - t • u)
    have ha : 0 ≤ t / x := div_nonneg (le_of_lt ht0) hx.1.le
    have hb : 0 ≤ (x - t) / x := div_nonneg hε.le hx.1.le
    have hab : t / x + (x - t) / x = 1 := by field_simp [hx.1.ne']; ring
    have hpt : (t / x) • (x, u) + ((x - t) / x) • (0, z) = (t, v) := by
      refine Prod.ext (by simp [smul_eq_mul, hx.1.ne']) ?_
      simp only [Prod.snd_add, Prod.smul_snd, z, smul_smul, smul_sub]
      rw [show (x - t) / x * ((x - t)⁻¹ * x) = 1 by field_simp [hε.ne', hx.1.ne'],
        show (x - t) / x * ((x - t)⁻¹ * t) = t / x by field_simp [hε.ne', hx.1.ne'], one_smul]
      abel_nf
    have hcomb := TauCeti.le_coe_of_convex_epigraph hconv (hfin x hx u).2
      (by rw [hzero z]; exact EReal.coe_ne_top 0) ha hb hab
    rw [hpt, hzero z, EReal.toReal_zero, mul_zero, add_zero] at hcomb
    simpa only [g, EReal.toReal_coe] using
      EReal.toReal_le_toReal hcomb (hfin t ⟨ht0, htx.trans hx.2⟩ v).1 (EReal.coe_ne_top _)
  rw [← EReal.coe_toReal (hfin x hx y).2 (hfin x hx y).1,
    ← EReal.coe_toReal (hfin x hx y').2 (hfin x hx y').1, EReal.coe_eq_coe_iff]
  exact le_antisymm (hle y' y) (hle y y')

/-- **Rigidity of convex extensions of `Φ = 0`.** Any convex functional
`φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal` that is finite on `(0, ∞) × ℝⁿ` and vanishes
identically on `{0} × ℝⁿ` depends only on the first coordinate `x` for all `x > 0`. -/
theorem eq_of_convex_epigraph_zero_boundary {n : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2})
    (hfin : ∀ x > 0, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤)
    (hzero : ∀ y, φ (0, y) = 0)
    {x : ℝ} (hx : 0 < x) (y y' : EuclideanSpace ℝ (Fin n)) :
    φ (x, y) = φ (x, y') :=
  eq_of_convex_epigraph_zero_boundary_Ioo (R := x + 1) hconv
    (fun t ht y ↦ hfin t ht.1 y) hzero ⟨hx, lt_add_one x⟩ y y'

/-- For `n ≥ 1`, no finite convex extension of the zero boundary datum on `{0} × ℝⁿ` is strictly
convex on `(0, ∞) × ℝⁿ`. -/
theorem not_strictConvexOn_of_zero_boundary {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal}
    (hconv : Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2})
    (hfin : ∀ x > 0, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤)
    (hzero : ∀ y, φ (0, y) = 0) :
    ¬ StrictConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun p ↦ (φ p).toReal) := by
  intro hstrict
  let y₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
    simp [y₁] at hcoord
  have hlt := hstrict.2
    (show ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ by simp)
    (show ((1 : ℝ), y₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ by simp)
    (fun h ↦ hy₁_ne (congrArg Prod.snd h).symm)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
      (1 / 2 : ℝ) • ((1 : ℝ), y₁) = ((1 : ℝ), (1 / 2 : ℝ) • y₁) :=
    Prod.ext (by simp [smul_eq_mul]; norm_num) (by simp)
  rw [hmid] at hlt
  have htr₁ : (φ (1, (1 / 2 : ℝ) • y₁)).toReal = (φ (1, 0)).toReal :=
    congrArg EReal.toReal (eq_of_convex_epigraph_zero_boundary hconv hfin hzero zero_lt_one _ _)
  have htr₂ : (φ (1, y₁)).toReal = (φ (1, 0)).toReal :=
    congrArg EReal.toReal (eq_of_convex_epigraph_zero_boundary hconv hfin hzero zero_lt_one _ _)
  dsimp only at hlt
  rw [htr₁, htr₂, smul_eq_mul] at hlt
  linarith

end ZeroBoundaryRigidity

/-! ### Explicit extensions of the indicator functional `i_{0}` -/

section PowerAndPerspectiveExt

/-- The power extension `q ↦ ‖q.2‖ ^ p / q.1 ^ (p - 1)` for `q.1 > 0`, `i_{0}(q.2)` for
`q.1 = 0`, and `⊤` for `q.1 < 0`. -/
def powerIndicatorExt (n : ℕ) (p : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  if 0 < q.1 then ((‖q.2‖ ^ p / q.1 ^ (p - 1) : ℝ) : EReal)
  else if q.1 = 0 then TauCeti.erealIndicator {0} q.2
  else ⊤

/-- Defining formula for `powerIndicatorExt`. -/
theorem powerIndicatorExt_def (n : ℕ) (p : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    powerIndicatorExt n p q =
      if 0 < q.1 then ((‖q.2‖ ^ p / q.1 ^ (p - 1) : ℝ) : EReal)
      else if q.1 = 0 then TauCeti.erealIndicator {0} q.2
      else ⊤ :=
  (rfl)

/-- Evaluation of `powerIndicatorExt` on the open half-space `q.1 > 0`. -/
@[simp, grind =]
theorem powerIndicatorExt_of_pos {n : ℕ} {p : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : 0 < q.1) :
    powerIndicatorExt n p q = ((‖q.2‖ ^ p / q.1 ^ (p - 1) : ℝ) : EReal) := by
  simp [powerIndicatorExt_def, hq]

/-- Evaluation of `powerIndicatorExt` on the boundary hyperplane `q.1 = 0`. -/
@[simp, grind =]
theorem powerIndicatorExt_of_zero {n : ℕ} {p : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q.1 = 0) :
    powerIndicatorExt n p q = TauCeti.erealIndicator {0} q.2 := by
  simp [powerIndicatorExt_def, hq]

/-- Evaluation of `powerIndicatorExt` on the negative half-space `q.1 < 0`. -/
@[simp, grind =]
theorem powerIndicatorExt_of_neg {n : ℕ} {p : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q.1 < 0) :
    powerIndicatorExt n p q = ⊤ := by
  simp [powerIndicatorExt_def, not_lt.2 hq.le, hq.ne]

/-- **Dual supremum representation of the power extension.** For `1 < p`, `x > 0`, and
`y : EuclideanSpace ℝ (Fin n)`, with `c_p = (p - 1) * p ^ (-p / (p - 1))`,
`⨆ b, (⟪b, y⟫_ℝ - c_p * ‖b‖ ^ (p / (p - 1)) * x) = ‖y‖ ^ p / x ^ (p - 1)`. -/
theorem iSup_power_dual_eq {n : ℕ} {p x : ℝ} (hp : 1 < p) (hx : 0 < x)
    (y : EuclideanSpace ℝ (Fin n)) :
    ⨆ b : EuclideanSpace ℝ (Fin n),
        ((⟪b, y⟫_ℝ - ((p - 1) * p ^ (-p / (p - 1))) * ‖b‖ ^ (p / (p - 1)) * x : ℝ) : EReal) =
      ((‖y‖ ^ p / x ^ (p - 1) : ℝ) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    simp only [q]; field_simp [hp0.ne', hp1.ne']; ring
  set cp : ℝ := (p - 1) * p ^ (-p / (p - 1))
  have hcp_id : cp = (q * p ^ (q / p))⁻¹ := by
    have hpow : p ^ (-p / (p - 1)) = (p * p ^ (q / p))⁻¹ := by
      rw [neg_div, Real.rpow_neg hp0.le, inv_inj]
      have hexp : 1 + q / p = p / (p - 1) := by simp only [q]; field_simp [hp0.ne', hp1.ne']; ring
      conv_lhs => rw [← hexp]
      rw [Real.rpow_add hp0, Real.rpow_one]
    simp only [cp, q, hpow]
    field_simp [hp0.ne', hp1.ne', (Real.rpow_pos_of_pos hp0 _).ne']
  refine le_antisymm (iSup_le fun b ↦ ?_) ?_
  · rw [EReal.coe_le_coe_iff]
    set s : ℝ := x ^ ((p - 1) / p) / p ^ (1 / p)
    have hs : 0 < s := div_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hp0 _)
    have hyoung := Real.young_inequality_of_nonneg
      (a := ‖y‖ / s) (b := ‖b‖ * s) (div_nonneg (norm_nonneg y) hs.le)
      (mul_nonneg (norm_nonneg b) hs.le) hpq
    have hprod : (‖y‖ / s) * (‖b‖ * s) = ‖b‖ * ‖y‖ := by field_simp [hs.ne']
    have hsp : s ^ p = x ^ (p - 1) / p := by
      simp only [s, Real.div_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hp0.le _),
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hp0.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_one]
    have hterm1 : (‖y‖ / s) ^ p / p = ‖y‖ ^ p / x ^ (p - 1) := by
      rw [Real.div_rpow (norm_nonneg y) hs.le, hsp]
      field_simp [hp0.ne', (Real.rpow_pos_of_pos hx _).ne']
    have hsq : s ^ q = x / p ^ (q / p) := by
      simp only [s, Real.div_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hp0.le _),
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hp0.le,
        show (p - 1) / p * q = 1 by simp only [q]; field_simp [hp0.ne', hp1.ne'],
        show 1 / p * q = q / p by ring, Real.rpow_one]
    have hterm2 : (‖b‖ * s) ^ q / q = cp * ‖b‖ ^ q * x := by
      rw [Real.mul_rpow (norm_nonneg b) hs.le, hsq, hcp_id]
      field_simp [hq0.ne', (Real.rpow_pos_of_pos hp0 _).ne']
    have hcs : ⟪b, y⟫_ℝ ≤ ‖b‖ * ‖y‖ := real_inner_le_norm b y
    linarith
  · by_cases hy : y = 0
    · refine le_iSup_of_le (0 : EuclideanSpace ℝ (Fin n)) ?_
      rw [hy, norm_zero, inner_zero_left, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']; simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      set α : ℝ := p * ‖y‖ ^ (p - 2) / x ^ (p - 1)
      have hα_pos : 0 < α := div_pos (mul_pos hp0 (Real.rpow_pos_of_pos hy_pos _))
        (Real.rpow_pos_of_pos hx _)
      refine le_iSup_of_le (α • y) ?_
      rw [EReal.coe_le_coe_iff]
      have hinner : ⟪α • y, y⟫_ℝ = p * (‖y‖ ^ p / x ^ (p - 1)) := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpow : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
          rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]; simp
        simp only [α]
        calc p * ‖y‖ ^ (p - 2) / x ^ (p - 1) * ‖y‖ ^ 2
            = p * (‖y‖ ^ (p - 2) * ‖y‖ ^ 2) / x ^ (p - 1) := by ring
          _ = p * (‖y‖ ^ p / x ^ (p - 1)) := by rw [hpow]; ring
      have hnorm : ‖α • y‖ = p * ‖y‖ ^ (p - 1) / x ^ (p - 1) := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        have hpow : ‖y‖ ^ (p - 2) * ‖y‖ = ‖y‖ ^ (p - 1) := by
          rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hy_pos, Real.rpow_one]
        simp only [α]
        calc p * ‖y‖ ^ (p - 2) / x ^ (p - 1) * ‖y‖
            = p * (‖y‖ ^ (p - 2) * ‖y‖) / x ^ (p - 1) := by ring
          _ = p * ‖y‖ ^ (p - 1) / x ^ (p - 1) := by rw [hpow]
      have hnorm_q : ‖α • y‖ ^ q = p ^ q * ‖y‖ ^ p / x ^ p := by
        have hqmul : (p - 1) * q = p := by simp only [q]; field_simp [hp1.ne']
        rw [hnorm, Real.div_rpow (mul_nonneg hp0.le (Real.rpow_nonneg hy_pos.le _))
            (Real.rpow_nonneg hx.le _),
          Real.mul_rpow hp0.le (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hx.le, hqmul]
      have hpen : cp * ‖α • y‖ ^ q * x = (p - 1) * (‖y‖ ^ p / x ^ (p - 1)) := by
        rw [hnorm_q]
        have hp_cancel : p ^ (-p / (p - 1)) * p ^ q = 1 := by
          rw [← Real.rpow_add hp0, show -p / (p - 1) + q = 0 by simp only [q]; ring, Real.rpow_zero]
        have hx_split : x ^ p = x ^ (p - 1) * x := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
        simp only [cp]
        calc (p - 1) * p ^ (-p / (p - 1)) * (p ^ q * ‖y‖ ^ p / x ^ p) * x
            = (p - 1) * (p ^ (-p / (p - 1)) * p ^ q) * ‖y‖ ^ p * x / (x ^ (p - 1) * x) := by
              rw [hx_split]; ring
          _ = (p - 1) * (‖y‖ ^ p / x ^ (p - 1)) := by
              rw [hp_cancel, mul_one]; field_simp [hx.ne', (Real.rpow_pos_of_pos hx _).ne']
      rw [hinner, hpen]; linarith

/-- For every even integer exponent `2 * k` (`1 ≤ k`), the real representative of
`powerIndicatorExt n (2 * k)` is `C^∞` on `(0, ∞) × ℝⁿ`. -/
theorem contDiffOn_powerIndicatorExt_even {n k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (powerIndicatorExt n (2 * k : ℝ) q).toReal)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hdiv : ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (⟪q.2, q.2⟫_ℝ) ^ k / q.1 ^ (2 * k - 1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((contDiff_snd.inner ℝ contDiff_snd).pow k).contDiffOn.div
      (contDiff_fst.pow (2 * k - 1)).contDiffOn fun q hq ↦ pow_ne_zero _ (ne_of_gt hq.1)
  refine hdiv.congr fun q hq ↦ ?_
  rw [powerIndicatorExt_of_pos hq.1, EReal.toReal_coe]
  have htop : ‖q.2‖ ^ (2 * (k : ℝ)) = (⟪q.2, q.2⟫_ℝ) ^ k := by
    rw [real_inner_self_eq_norm_sq, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
  have hbot : q.1 ^ (2 * (k : ℝ) - 1) = q.1 ^ (2 * k - 1) := by
    have h1 : 1 ≤ 2 * k := by omega
    rw [show 2 * (k : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h1]; push_cast; ring,
      Real.rpow_natCast]
  rw [htop, hbot]

/-- The perspective extension `q ↦ q.1 * η (q.1⁻¹ • q.2)` for `q.1 > 0`, `i_{0}(q.2)` for
`q.1 = 0`, and `⊤` for `q.1 < 0`. -/
def perspectiveIndicatorExt {n : ℕ} (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  if 0 < q.1 then ((q.1 * η (q.1⁻¹ • q.2) : ℝ) : EReal)
  else if q.1 = 0 then TauCeti.erealIndicator {0} q.2
  else ⊤

/-- Defining formula for `perspectiveIndicatorExt`. -/
theorem perspectiveIndicatorExt_def {n : ℕ} (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    perspectiveIndicatorExt η q =
      if 0 < q.1 then ((q.1 * η (q.1⁻¹ • q.2) : ℝ) : EReal)
      else if q.1 = 0 then TauCeti.erealIndicator {0} q.2
      else ⊤ :=
  (rfl)

/-- Evaluation of `perspectiveIndicatorExt` on the open half-space `q.1 > 0`. -/
@[simp, grind =]
theorem perspectiveIndicatorExt_of_pos {n : ℕ} {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : 0 < q.1) :
    perspectiveIndicatorExt η q = ((q.1 * η (q.1⁻¹ • q.2) : ℝ) : EReal) := by
  simp [perspectiveIndicatorExt_def, hq]

/-- Evaluation of `perspectiveIndicatorExt` on the boundary hyperplane `q.1 = 0`. -/
@[simp, grind =]
theorem perspectiveIndicatorExt_of_zero {n : ℕ} {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q.1 = 0) :
    perspectiveIndicatorExt η q = TauCeti.erealIndicator {0} q.2 := by
  simp [perspectiveIndicatorExt_def, hq]

/-- Evaluation of `perspectiveIndicatorExt` on the negative half-space `q.1 < 0`. -/
@[simp, grind =]
theorem perspectiveIndicatorExt_of_neg {n : ℕ} {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q.1 < 0) :
    perspectiveIndicatorExt η q = ⊤ := by
  simp [perspectiveIndicatorExt_def, not_lt.2 hq.le, hq.ne]

private lemma perspectiveIndicatorExt_zero_pos_le {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {a b x₂ r₁ r₂ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (ha : 0 ≤ a) (hb_pos : 0 < b) (hx₂_pos : 0 < x₂)
    (hp₁ : perspectiveIndicatorExt η (0, y₁) ≤ r₁)
    (hp₂ : perspectiveIndicatorExt η (x₂, y₂) ≤ r₂) :
    perspectiveIndicatorExt η (a • (0, y₁) + b • (x₂, y₂)) ≤
      ((a * r₁ + b * r₂ : ℝ) : EReal) := by
  rw [perspectiveIndicatorExt_of_zero rfl] at hp₁
  have hy₁ : y₁ = 0 := by
    by_contra hne
    rw [TauCeti.erealIndicator_of_notMem (by simpa using hne)] at hp₁
    exact (EReal.coe_lt_top r₁).not_ge hp₁
  subst hy₁
  rw [TauCeti.erealIndicator_of_mem (mem_singleton _), EReal.coe_nonneg] at hp₁
  rw [perspectiveIndicatorExt_of_pos hx₂_pos, EReal.coe_le_coe_iff] at hp₂
  dsimp only at hp₂
  have hfst : 0 < (a • ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + b • (x₂, y₂)).1 := by
    simp [smul_eq_mul, mul_pos hb_pos hx₂_pos]
  rw [perspectiveIndicatorExt_of_pos hfst, EReal.coe_le_coe_iff]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero,
    zero_add, smul_zero, mul_inv_rev, smul_smul,
    show x₂⁻¹ * b⁻¹ * b = x₂⁻¹ by field_simp [hb_pos.ne']]
  nlinarith

private lemma convex_epigraph_perspectiveIndicatorExt {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ η) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
      perspectiveIndicatorExt η p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rcases p₁ with ⟨⟨x₁, y₁⟩, r₁⟩
  rcases p₂ with ⟨⟨x₂, y₂⟩, r₂⟩
  dsimp only at hp₁ hp₂ ⊢
  have hx₁_nn : 0 ≤ x₁ := not_lt.1 fun hlt ↦ by
    rw [perspectiveIndicatorExt_of_neg hlt] at hp₁; exact (EReal.coe_lt_top r₁).not_ge hp₁
  have hx₂_nn : 0 ≤ x₂ := not_lt.1 fun hlt ↦ by
    rw [perspectiveIndicatorExt_of_neg hlt] at hp₂; exact (EReal.coe_lt_top r₂).not_ge hp₂
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hp₁
  rcases eq_or_lt_of_le hx₁_nn with rfl | hx₁_pos <;>
    rcases eq_or_lt_of_le hx₂_nn with rfl | hx₂_pos
  · rw [perspectiveIndicatorExt_of_zero rfl] at hp₁ hp₂
    have hy₁ : y₁ = 0 := by
      by_contra hne; rw [TauCeti.erealIndicator_of_notMem (by simpa using hne)] at hp₁
      exact (EReal.coe_lt_top r₁).not_ge hp₁
    have hy₂ : y₂ = 0 := by
      by_contra hne; rw [TauCeti.erealIndicator_of_notMem (by simpa using hne)] at hp₂
      exact (EReal.coe_lt_top r₂).not_ge hp₂
    subst hy₁; subst hy₂
    rw [TauCeti.erealIndicator_of_mem (mem_singleton _), EReal.coe_nonneg] at hp₁ hp₂
    have hpt : a • ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        b • ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) = (0, 0) := by simp
    rw [hpt, perspectiveIndicatorExt_of_zero rfl, TauCeti.erealIndicator_of_mem (mem_singleton _)]
    exact EReal.coe_nonneg.2 (by nlinarith)
  · exact perspectiveIndicatorExt_zero_pos_le ha hb_pos hx₂_pos hp₁ hp₂
  · rw [add_comm (a • _), add_comm (a * r₁)]
    exact perspectiveIndicatorExt_zero_pos_le hb ha_pos hx₁_pos hp₂ hp₁
  · rw [perspectiveIndicatorExt_of_pos hx₁_pos, EReal.coe_le_coe_iff] at hp₁
    rw [perspectiveIndicatorExt_of_pos hx₂_pos, EReal.coe_le_coe_iff] at hp₂
    dsimp only at hp₁ hp₂
    set s : ℝ := a * x₁ + b * x₂
    have hs_pos : 0 < s := add_pos (mul_pos ha_pos hx₁_pos) (mul_pos hb_pos hx₂_pos)
    have hfst : (a • (x₁, y₁) + b • (x₂, y₂)).1 = s := by simp [s, smul_eq_mul]
    rw [perspectiveIndicatorExt_of_pos (hfst ▸ hs_pos), hfst, EReal.coe_le_coe_iff]
    have hlam_sum : (a * x₁ / s) + (b * x₂ / s) = 1 := by simp only [s]; field_simp [hs_pos.ne']
    have hvec : s⁻¹ • (a • y₁ + b • y₂) =
        (a * x₁ / s) • (x₁⁻¹ • y₁) + (b * x₂ / s) • (x₂⁻¹ • y₂) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; field_simp [hs_pos.ne', hx₁_pos.ne']
      · congr 1; field_simp [hs_pos.ne', hx₂_pos.ne']
    have hη := hconv.2 (mem_univ (x₁⁻¹ • y₁)) (mem_univ (x₂⁻¹ • y₂))
      (div_nonneg (mul_nonneg ha hx₁_pos.le) hs_pos.le)
      (div_nonneg (mul_nonneg hb hx₂_pos.le) hs_pos.le) hlam_sum
    simp only [Prod.snd_add, Prod.smul_snd, hvec, smul_eq_mul] at hη ⊢
    have hmul := mul_le_mul_of_nonneg_left hη hs_pos.le
    have hsimp : s * (a * x₁ / s * η (x₁⁻¹ • y₁) + b * x₂ / s * η (x₂⁻¹ • y₂)) =
        a * (x₁ * η (x₁⁻¹ • y₁)) + b * (x₂ * η (x₂⁻¹ • y₂)) := by field_simp [hs_pos.ne']
    have ha_le := mul_le_mul_of_nonneg_left hp₁ ha
    have hb_le := mul_le_mul_of_nonneg_left hp₂ hb
    linarith

private lemma superlinear_perspective_lower_bound {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {x r M : ℝ} (hx : 0 < x) (hM : 0 ≤ M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : r ≤ ‖y‖)
    {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → M * ‖z‖ ≤ η z) (hxR : x * (max R 0 + 1) ≤ r) :
    M * r ≤ x * η (x⁻¹ • y) := by
  have hnorm : R ≤ ‖x⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le)]
    have h1 : max R 0 + 1 ≤ x⁻¹ * ‖y‖ := by rw [inv_mul_eq_div, le_div_iff₀ hx]; linarith
    linarith [le_max_left R 0]
  have hη := hR (x⁻¹ • y) hnorm
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le)] at hη
  have hmul := mul_le_mul_of_nonneg_left hη hx.le
  have hsimp : x * (M * (x⁻¹ * ‖y‖)) = M * ‖y‖ := by field_simp [hx.ne']
  have hMle : M * r ≤ M * ‖y‖ := mul_le_mul_of_nonneg_left hy hM
  linarith

private lemma tendsto_perspectiveIndicatorExt_nhdsGT_zero {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → M * ‖y‖ ≤ η y)
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x : ℝ ↦ perspectiveIndicatorExt η (x, y))
      (𝓝[>] 0) (𝓝 (TauCeti.erealIndicator {0} y)) := by
  by_cases hy : y = 0
  · subst hy
    rw [TauCeti.erealIndicator_of_mem (mem_singleton _)]
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
        perspectiveIndicatorExt η (x, 0) = ((x * η 0 : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [perspectiveIndicatorExt_of_pos hx, smul_zero]
    have hlim : Tendsto (fun x : ℝ ↦ ((x * η 0 : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (0 : EReal)) := by
      have h1 : Tendsto (fun x : ℝ ↦ x * η 0) (𝓝 0) (𝓝 (0 * η 0)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h1
      exact (continuous_coe_real_ereal.tendsto 0).comp (h1.mono_left nhdsWithin_le_nhds)
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  · rw [TauCeti.erealIndicator_of_notMem (by simpa using hy), EReal.tendsto_nhds_top_iff_real]
    intro C
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    set M : ℝ := (max C 0 + 1) / ‖y‖
    obtain ⟨R, hR⟩ := hsup M
    have hpos : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hy_pos hpos))] with x (hx0 : 0 < x) hxδ
    rw [perspectiveIndicatorExt_of_pos hx0, EReal.coe_lt_coe_iff]
    have hM_nn : 0 ≤ M := div_nonneg (by linarith [le_max_right C 0]) hy_pos.le
    have hlb := superlinear_perspective_lower_bound hx0 hM_nn le_rfl hR
      ((lt_div_iff₀ hpos).1 hxδ).le
    have hMr : M * ‖y‖ = max C 0 + 1 := by simp only [M]; field_simp [hy_pos.ne']
    linarith [le_max_left C 0]

private lemma exists_forall_le_of_convex_superlinear {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ η)
    (hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → M * ‖y‖ ≤ η y) :
    ∃ B : ℝ, ∀ y, B ≤ η y := by
  have hcont : Continuous η := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  obtain ⟨R, hR⟩ := hsup 0
  set R₀ : ℝ := max R 0
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩ hcont.continuousOn
  refine ⟨min (η y₀) 0, fun y ↦ ?_⟩
  by_cases hnorm : ‖y‖ ≤ R₀
  · exact (min_le_left _ _).trans (hy₀ (mem_closedBall_zero_iff.2 hnorm))
  · have h0 := hR y ((le_max_left R 0).trans (le_of_not_ge hnorm))
    rw [zero_mul] at h0
    exact (min_le_right _ _).trans h0

private lemma lowerSemicontinuous_perspectiveIndicatorExt {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ η)
    (hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → M * ‖y‖ ≤ η y) :
    LowerSemicontinuous (perspectiveIndicatorExt η) := by
  have hcont_η : Continuous η := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  intro ⟨x₀, y₀⟩
  rcases lt_trichotomy x₀ 0 with hx₀ | rfl | hx₀
  · intro a ha
    rw [perspectiveIndicatorExt_of_neg hx₀] at ha
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hx₀] with q hq
    rwa [perspectiveIndicatorExt_of_neg hq]
  · by_cases hy₀ : y₀ = 0
    · subst hy₀
      intro a ha
      rw [perspectiveIndicatorExt_of_zero rfl,
        TauCeti.erealIndicator_of_mem (mem_singleton _)] at ha
      obtain ⟨c, hac, hc0⟩ := EReal.lt_iff_exists_real_btwn.1 ha
      have hc_neg : c < 0 := EReal.coe_lt_coe_iff.1 hc0
      obtain ⟨B, hB⟩ := exists_forall_le_of_convex_superlinear hconv hsup
      set B' : ℝ := min B (-1)
      have hB'_neg : B' < 0 := (min_le_right B (-1)).trans_lt (by norm_num)
      set δ : ℝ := c / (2 * B')
      have hδ_pos : 0 < δ := div_pos_of_neg_of_neg hc_neg (by linarith)
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds
        (show (0 : ℝ) < δ from hδ_pos)] with ⟨x, y⟩ hx
      change x < δ at hx
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · rw [perspectiveIndicatorExt_of_neg hx_neg]; exact ha.trans_le le_top
      · rw [perspectiveIndicatorExt_of_zero rfl]
        exact ha.trans_le (TauCeti.erealIndicator_nonneg _ _)
      · rw [perspectiveIndicatorExt_of_pos hx_pos]
        refine hac.trans (EReal.coe_lt_coe_iff.2 ?_)
        have h1 : B' ≤ η (x⁻¹ • y) := (min_le_left _ _).trans (hB _)
        have h2 : x * B' ≤ x * η (x⁻¹ • y) := mul_le_mul_of_nonneg_left h1 hx_pos.le
        have h3 : δ * B' < x * B' := mul_lt_mul_of_neg_right hx hB'_neg
        have h4 : δ * B' = c / 2 := by
          simp only [δ]; field_simp [hB'_neg.ne']; exact mul_div_cancel_right₀ c hB'_neg.ne
        linarith
    · intro a ha
      rw [perspectiveIndicatorExt_of_zero rfl,
        TauCeti.erealIndicator_of_notMem (by simpa using hy₀)] at ha
      obtain ⟨C, haC, -⟩ := EReal.lt_iff_exists_real_btwn.1 ha
      set r : ℝ := ‖y₀‖ / 2
      have hr_eq : r = ‖y₀‖ / 2 := rfl
      have hr_pos : 0 < r := half_pos (norm_pos_iff.2 hy₀)
      set M : ℝ := (max C 0 + 1) / r
      obtain ⟨R, hR⟩ := hsup M
      have hpos : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
      have hnhds : (Set.Iio (r / (max R 0 + 1)) ×ˢ Metric.ball y₀ r) ∈ 𝓝 ((0 : ℝ), y₀) :=
        prod_mem_nhds (Iio_mem_nhds (div_pos hr_pos hpos)) (Metric.ball_mem_nhds y₀ hr_pos)
      filter_upwards [hnhds] with ⟨x, y⟩ ⟨hx, hy⟩
      have hy_norm : r ≤ ‖y‖ := by
        have hdist : ‖y - y₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.1 hy
        have htri := norm_sub_norm_le y₀ y
        rw [norm_sub_rev] at htri
        linarith
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · rw [perspectiveIndicatorExt_of_neg hx_neg]; exact ha
      · have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; linarith
        rw [perspectiveIndicatorExt_of_zero rfl,
          TauCeti.erealIndicator_of_notMem (by simpa using hy_ne)]
        exact ha
      · rw [perspectiveIndicatorExt_of_pos hx_pos]
        refine haC.trans (EReal.coe_lt_coe_iff.2 ?_)
        have hM_nn : 0 ≤ M := div_nonneg (by linarith [le_max_right C 0]) hr_pos.le
        have hlb := superlinear_perspective_lower_bound hx_pos hM_nn hy_norm hR
          ((lt_div_iff₀ hpos).1 hx).le
        have hMr : M * r = max C 0 + 1 := by simp only [M]; field_simp [hr_pos.ne']
        linarith [le_max_left C 0]
  · intro a ha
    rw [perspectiveIndicatorExt_of_pos hx₀] at ha
    have hinv_cont : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1⁻¹) (x₀, y₀) :=
      (continuousAt_inv₀ hx₀.ne').comp continuousAt_fst
    have hsmul_cont : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1⁻¹ • q.2) (x₀, y₀) :=
      hinv_cont.smul continuousAt_snd
    have hcont_at : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((q.1 * η (q.1⁻¹ • q.2) : ℝ) : EReal))
        (x₀, y₀) :=
      continuous_coe_real_ereal.continuousAt.comp <|
        continuousAt_fst.mul (hcont_η.continuousAt.comp hsmul_cont)
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hx₀,
      hcont_at.lowerSemicontinuousAt a ha] with q hq hqa
    rwa [perspectiveIndicatorExt_of_pos hq]

/-- **Properties of the perspective extension of `i_{0}`.** If `η : ℝⁿ → ℝ` is convex, `C^∞`, and
superlinear, then `perspectiveIndicatorExt η` has convex real epigraph, is lower semicontinuous on
`ℝ × ℝⁿ`, agrees with `i_{0}` at `x = 0`, tends to `i_{0}(y)` as `x → 0+`, and has a `C^∞` real
representative on `(0, ∞) × ℝⁿ`. -/
theorem perspectiveIndicatorExt_properties {n : ℕ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ η)
    (hsmooth : ContDiff ℝ ∞ η)
    (hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → M * ‖y‖ ≤ η y) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
        perspectiveIndicatorExt η p.1 ≤ p.2} ∧
      LowerSemicontinuous (perspectiveIndicatorExt η) ∧
      (∀ y, perspectiveIndicatorExt η (0, y) = TauCeti.erealIndicator {0} y) ∧
      (∀ y, Tendsto (fun x : ℝ ↦ perspectiveIndicatorExt η (x, y))
        (𝓝[>] 0) (𝓝 (TauCeti.erealIndicator {0} y))) ∧
      ContDiffOn ℝ ∞ (fun q ↦ (perspectiveIndicatorExt η q).toReal)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  refine ⟨convex_epigraph_perspectiveIndicatorExt hconv,
    lowerSemicontinuous_perspectiveIndicatorExt hconv hsup,
    fun y ↦ perspectiveIndicatorExt_of_zero rfl,
    tendsto_perspectiveIndicatorExt_nhdsGT_zero hsup, ?_⟩
  have hinv : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1⁻¹)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn.inv fun q hq ↦ ne_of_gt hq.1
  have hsmul : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1⁻¹ • q.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    hinv.smul contDiff_snd.contDiffOn
  have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.1 * η (q.1⁻¹ • q.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    contDiff_fst.contDiffOn.mul (hsmooth.comp_contDiffOn hsmul)
  refine hcomp.congr fun q hq ↦ ?_
  rw [perspectiveIndicatorExt_of_pos hq.1, EReal.toReal_coe]

/-- At `x = 0`, the dual supremum `⨆ b, (⟪b, y⟫_ℝ - c_p ‖b‖ ^ (p / (p - 1)) * 0)` reduces to
`TauCeti.erealIndicator {0} y`. -/
theorem iSup_power_dual_eq_zero {n : ℕ} {p : ℝ} (y : EuclideanSpace ℝ (Fin n)) :
    ⨆ b : EuclideanSpace ℝ (Fin n),
        ((⟪b, y⟫_ℝ - ((p - 1) * p ^ (-p / (p - 1))) * ‖b‖ ^ (p / (p - 1)) * 0 : ℝ) : EReal) =
      TauCeti.erealIndicator {0} y := by
  simp only [mul_zero, sub_zero]
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [TauCeti.erealIndicator_of_notMem (by simpa using hy)]
    cases h : (⨆ b : EuclideanSpace ℝ (Fin n), ((⟪b, y⟫_ℝ : ℝ) : EReal)) with
    | top => rfl
    | bot =>
      have h0 := le_iSup (fun b : EuclideanSpace ℝ (Fin n) ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)) 0
      rw [h, inner_zero_left, EReal.coe_zero] at h0
      exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe r =>
      have h1 := le_iSup (fun b : EuclideanSpace ℝ (Fin n) ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal))
        (((r + 1) / ‖y‖ ^ 2) • y)
      rw [h, EReal.coe_le_coe_iff, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
      have hyn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
      field_simp [hyn] at h1
      linarith

/-- Bridge expressing `powerIndicatorExt n p` as a special case of `perspectiveIndicatorExt` with
profile `η y = ‖y‖ ^ p`. -/
theorem powerIndicatorExt_eq_perspectiveIndicatorExt (n : ℕ) (p : ℝ) :
    powerIndicatorExt n p =
      perspectiveIndicatorExt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) := by
  ext ⟨x, y⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [powerIndicatorExt_of_neg hx, perspectiveIndicatorExt_of_neg hx]
  · rw [powerIndicatorExt_of_zero rfl, perspectiveIndicatorExt_of_zero rfl]
  · rw [powerIndicatorExt_of_pos hx, perspectiveIndicatorExt_of_pos hx, EReal.coe_eq_coe_iff]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), Real.mul_rpow (inv_nonneg.2 hx.le)
      (norm_nonneg y), Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← mul_assoc]
    have hpow : x * x ^ (-p) = (x ^ (p - 1))⁻¹ := by
      rw [show -p = -1 + -(p - 1) by ring, Real.rpow_add hx, Real.rpow_neg_one,
        mul_inv_cancel_left₀ hx.ne', Real.rpow_neg hx.le]
    rw [hpow, div_eq_mul_inv, mul_comm]

/-- For every `p > 1`, `powerIndicatorExt n p` has convex real epigraph, is lower semicontinuous on
`ℝ × ℝⁿ`, avoids `⊥`, is finite on `(0, ∞) × ℝⁿ`, equals `i_{0}` at `x = 0`, and converges to
`i_{0}(y)` as `x → 0+`. -/
theorem powerIndicatorExt_properties {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Convex ℝ {q : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
        powerIndicatorExt n p q.1 ≤ q.2} ∧
      LowerSemicontinuous (powerIndicatorExt n p) ∧
      (∀ q, powerIndicatorExt n p q ≠ ⊥) ∧
      (∀ x > 0, ∀ y, powerIndicatorExt n p (x, y) ≠ ⊤) ∧
      (∀ y, powerIndicatorExt n p (0, y) = TauCeti.erealIndicator {0} y) ∧
      (∀ y, Tendsto (fun x : ℝ ↦ powerIndicatorExt n p (x, y))
        (𝓝[>] 0) (𝓝 (TauCeti.erealIndicator {0} y))) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hconv : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ p) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hn : ‖a • y₁ + b • y₂‖ ≤ a * ‖y₁‖ + b * ‖y₂‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hcv := (convexOn_rpow (by linarith : 1 ≤ p)).2 (mem_Ici.2 (norm_nonneg y₁))
      (mem_Ici.2 (norm_nonneg y₂)) ha hb hab
    simp only [smul_eq_mul] at hcv
    exact (Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)).trans hcv
  have hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y : EuclideanSpace ℝ (Fin n), R ≤ ‖y‖ → M * ‖y‖ ≤ ‖y‖ ^ p := by
    intro M
    refine ⟨max (max M 1) 1 ^ (p - 1)⁻¹, fun y hy ↦ ?_⟩
    have hR1 : 1 ≤ max (max M 1) 1 ^ (p - 1)⁻¹ :=
      Real.one_le_rpow (le_max_right _ _) (inv_nonneg.2 hp1.le)
    have hy1 : 1 ≤ ‖y‖ := hR1.trans hy
    have hpow_ge : max (max M 1) 1 ≤ ‖y‖ ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hy hp1.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one] at h1
    have hMy : M ≤ ‖y‖ ^ (p - 1) := (le_max_left M 1).trans ((le_max_left _ 1).trans hpow_ge)
    have hprod : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hMy (norm_nonneg y)
  rw [powerIndicatorExt_eq_perspectiveIndicatorExt]
  refine ⟨convex_epigraph_perspectiveIndicatorExt hconv,
    lowerSemicontinuous_perspectiveIndicatorExt hconv hsup, ?_,
    fun x hx y ↦ by rw [perspectiveIndicatorExt_of_pos hx]; exact EReal.coe_ne_top _,
    fun y ↦ perspectiveIndicatorExt_of_zero rfl,
    tendsto_perspectiveIndicatorExt_nhdsGT_zero hsup⟩
  rintro ⟨x, y⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [perspectiveIndicatorExt_of_neg hx]; exact top_ne_bot
  · rw [perspectiveIndicatorExt_of_zero rfl]
    exact (EReal.bot_lt_coe 0 |>.trans_le (TauCeti.erealIndicator_nonneg _ _)).ne'
  · rw [perspectiveIndicatorExt_of_pos hx]; exact EReal.coe_ne_bot _

end PowerAndPerspectiveExt

/-! ### Interpolable pairs on `[0, 1] × ℝⁿ` -/

section InterpolablePairs

/-- A pair `(Φ₀, Φ₁)` of extended-real functionals on `EuclideanSpace ℝ (Fin n)` is *interpolable*
if there exists a functional `φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal` with convex real epigraph,
finite on `(0, 1) × ℝⁿ`, matching `Φ₀` at `x = 0` and `Φ₁` at `x = 1`, and converging pointwise to
`Φ₀` as `x → 0+` and to `Φ₁` as `x → 1-`. -/
def IsInterpolablePair {n : ℕ} (Φ₀ Φ₁ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤) ∧
    (∀ y, φ (0, y) = Φ₀ y) ∧
    (∀ y, φ (1, y) = Φ₁ y) ∧
    (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ₀ y))) ∧
    (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[<] 1) (𝓝 (Φ₁ y)))

/-- Defining condition for `IsInterpolablePair`. -/
theorem isInterpolablePair_def {n : ℕ} (Φ₀ Φ₁ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsInterpolablePair Φ₀ Φ₁ ↔
      ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
        Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤) ∧
        (∀ y, φ (0, y) = Φ₀ y) ∧
        (∀ y, φ (1, y) = Φ₁ y) ∧
        (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ₀ y))) ∧
        (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[<] 1) (𝓝 (Φ₁ y))) :=
  (Iff.rfl)

/-- Simp characterization of `IsInterpolablePair`. -/
@[simp, grind =]
theorem isInterpolablePair_iff {n : ℕ} {Φ₀ Φ₁ : EuclideanSpace ℝ (Fin n) → EReal} :
    IsInterpolablePair Φ₀ Φ₁ ↔
      ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
        Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤) ∧
        (∀ y, φ (0, y) = Φ₀ y) ∧
        (∀ y, φ (1, y) = Φ₁ y) ∧
        (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ₀ y))) ∧
        (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[<] 1) (𝓝 (Φ₁ y))) :=
  (Iff.rfl)

private lemma coe_mul_ne_bot_of_pos {a : ℝ} (ha : 0 < a) {z : EReal} (hz : z ≠ ⊥) :
    (a : EReal) * z ≠ ⊥ := by
  induction h : z with
  | bot => exact absurd h hz
  | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos ha]; exact top_ne_bot

private lemma tendsto_ereal_convex_comb {ι : Type*} {l : Filter ι} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u v : ι → EReal} {L₁ L₂ : EReal}
    (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥)
    (hu : Tendsto u l (𝓝 L₁)) (hv : Tendsto v l (𝓝 L₂)) :
    Tendsto (fun i ↦ (a : EReal) * u i + (b : EReal) * v i) l
      (𝓝 ((a : EReal) * L₁ + (b : EReal) * L₂)) := by
  have ha_ne : (a : EReal) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_ne : (b : EReal) ≠ 0 := by exact_mod_cast hb.ne'
  have hm₁ : ContinuousAt (fun p : EReal × EReal ↦ p.1 * p.2) ((a : EReal), L₁) :=
    EReal.continuousAt_mul (Or.inl ha_ne) (Or.inl ha_ne)
      (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))
  have hm₂ : ContinuousAt (fun p : EReal × EReal ↦ p.1 * p.2) ((b : EReal), L₂) :=
    EReal.continuousAt_mul (Or.inl hb_ne) (Or.inl hb_ne)
      (Or.inl (EReal.coe_ne_bot b)) (Or.inl (EReal.coe_ne_top b))
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      ((a : EReal) * L₁, (b : EReal) * L₂) :=
    EReal.continuousAt_add (Or.inr (coe_mul_ne_bot_of_pos hb hL₂))
      (Or.inl (coe_mul_ne_bot_of_pos ha hL₁))
  exact hadd.tendsto.comp ((hm₁.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu)).prodMk_nhds
    (hm₂.tendsto.comp (tendsto_const_nhds.prodMk_nhds hv)))

private lemma ne_bot_on_Icc {n : ℕ} {φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal}
    {Φ₀ Φ₁ : EuclideanSpace ℝ (Fin n) → EReal}
    (hfin : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y, φ (x, y) ≠ ⊥ ∧ φ (x, y) ≠ ⊤)
    (h0 : ∀ y, φ (0, y) = Φ₀ y) (h1 : ∀ y, φ (1, y) = Φ₁ y)
    (hΦ₀ : ∀ y, Φ₀ y ≠ ⊥) (hΦ₁ : ∀ y, Φ₁ y ≠ ⊥)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q.1 ∈ Set.Icc (0 : ℝ) 1) : φ q ≠ ⊥ := by
  rcases q with ⟨x, y⟩
  rcases eq_or_lt_of_le hq.1 with rfl | hx0'
  · rw [h0]; exact hΦ₀ y
  rcases eq_or_lt_of_le hq.2 with rfl | hx1'
  · rw [h1]; exact hΦ₁ y
  exact (hfin x ⟨hx0', hx1'⟩ y).1

/-- **Convexity of interpolable pairs.** If `(Φ₀, Φ₁)` and `(Ψ₀, Ψ₁)` are interpolable pairs
avoiding `⊥`, then every convex combination `(a Φ₀ + b Ψ₀, a Φ₁ + b Ψ₁)` (`a, b ≥ 0`,
`a + b = 1`) is interpolable. -/
theorem IsInterpolablePair.convex_comb {n : ℕ}
    {Φ₀ Φ₁ Ψ₀ Ψ₁ : EuclideanSpace ℝ (Fin n) → EReal}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hΦ : IsInterpolablePair Φ₀ Φ₁) (hΨ : IsInterpolablePair Ψ₀ Ψ₁)
    (hΦ₀ : ∀ y, Φ₀ y ≠ ⊥) (hΦ₁ : ∀ y, Φ₁ y ≠ ⊥)
    (hΨ₀ : ∀ y, Ψ₀ y ≠ ⊥) (hΨ₁ : ∀ y, Ψ₁ y ≠ ⊥) :
    IsInterpolablePair (fun y ↦ (a : EReal) * Φ₀ y + (b : EReal) * Ψ₀ y)
      (fun y ↦ (a : EReal) * Φ₁ y + (b : EReal) * Ψ₁ y) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa only [EReal.coe_zero, EReal.zero_mul, zero_add, EReal.coe_one, EReal.one_mul] using hΨ
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simpa only [EReal.coe_zero, EReal.zero_mul, add_zero, EReal.coe_one, EReal.one_mul] using hΦ
  obtain ⟨φ, hφ_conv, hφ_fin, hφ_0, hφ_1, hφ_t0, hφ_t1⟩ := hΦ
  obtain ⟨ψ, hψ_conv, hψ_fin, hψ_0, hψ_1, hψ_t0, hψ_t1⟩ := hΨ
  let χ : ℝ × EuclideanSpace ℝ (Fin n) → EReal := fun q ↦
    if q.1 ∈ Set.Icc (0 : ℝ) 1 then (a : EReal) * φ q + (b : EReal) * ψ q else ⊤
  have hfin_of_le : ∀ {q : ℝ × EuclideanSpace ℝ (Fin n)} {r : ℝ},
      χ q ≤ r → q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ φ q ≠ ⊤ ∧ ψ q ≠ ⊤ ∧
        a * (φ q).toReal + b * (ψ q).toReal ≤ r := by
    intro q r hqr
    have hq_mem : q.1 ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra hnot
      dsimp only [χ] at hqr; rw [ite_eq_right hnot] at hqr
      exact (EReal.coe_lt_top r).not_ge hqr
    simp only [χ, hq_mem, ↓reduceIte] at hqr
    have hφb := ne_bot_on_Icc hφ_fin hφ_0 hφ_1 hΦ₀ hΦ₁ hq_mem
    have hψb := ne_bot_on_Icc hψ_fin hψ_0 hψ_1 hΨ₀ hΨ₁ hq_mem
    have hφt : φ q ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.coe_mul_top_of_pos ha_pos,
        EReal.top_add_of_ne_bot (coe_mul_ne_bot_of_pos hb_pos hψb)] at hqr
      exact (EReal.coe_lt_top r).not_ge hqr
    have hψt : ψ q ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.coe_mul_top_of_pos hb_pos,
        EReal.add_top_of_ne_bot (coe_mul_ne_bot_of_pos ha_pos hφb)] at hqr
      exact (EReal.coe_lt_top r).not_ge hqr
    rw [← EReal.coe_toReal hφt hφb, ← EReal.coe_toReal hψt hψb, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hqr
    exact ⟨hq_mem, hφt, hψt, hqr⟩
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    obtain ⟨hm₁, hφt₁, hψt₁, hr₁⟩ := hfin_of_le hp₁
    obtain ⟨hm₂, hφt₂, hψt₂, hr₂⟩ := hfin_of_le hp₂
    have hm : (t₁ • p₁.1 + t₂ • p₂.1).1 ∈ Set.Icc (0 : ℝ) 1 :=
      convex_Icc (0 : ℝ) 1 hm₁ hm₂ ht₁ ht₂ ht12
    dsimp only [χ]; rw [ite_eq_left hm]
    have h1 : (a : EReal) * φ (t₁ • p₁.1 + t₂ • p₂.1) ≤
        ((a * (t₁ * (φ p₁.1).toReal + t₂ * (φ p₂.1).toReal) : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.le_coe_of_convex_epigraph hφ_conv hφt₁ hφt₂ ht₁ ht₂ ht12) (EReal.coe_nonneg.2 ha)
    have h2 : (b : EReal) * ψ (t₁ • p₁.1 + t₂ • p₂.1) ≤
        ((b * (t₁ * (ψ p₁.1).toReal + t₂ * (ψ p₂.1).toReal) : ℝ) : EReal) := by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.le_coe_of_convex_epigraph hψ_conv hψt₁ hψt₂ ht₁ ht₂ ht12) (EReal.coe_nonneg.2 hb)
    refine (add_le_add h1 h2).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  · intro x hx y
    simp only [χ, Ioo_subset_Icc_self hx, ↓reduceIte]
    rw [← EReal.coe_toReal (hφ_fin x hx y).2 (hφ_fin x hx y).1,
      ← EReal.coe_toReal (hψ_fin x hx y).2 (hψ_fin x hx y).1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · intro y; simp [χ, hφ_0, hψ_0]
  · intro y; simp [χ, hφ_1, hψ_1]
  · intro y
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0,
        χ (x, y) = (a : EReal) * φ (x, y) + (b : EReal) * ψ (x, y) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        x hx0 hx1
      dsimp only [χ]; exact ite_eq_left (Ioo_subset_Icc_self ⟨hx0, hx1⟩)
    exact (tendsto_ereal_convex_comb ha_pos hb_pos (hΦ₀ y) (hΨ₀ y) (hφ_t0 y) (hψ_t0 y)).congr'
      (hev.mono fun _ h ↦ h.symm)
  · intro y
    have hev : ∀ᶠ x : ℝ in 𝓝[<] 1,
        χ (x, y) = (a : EReal) * φ (x, y) + (b : EReal) * ψ (x, y) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        x hx0 hx1
      dsimp only [χ]; exact ite_eq_left (Ioo_subset_Icc_self ⟨hx0, hx1⟩)
    exact (tendsto_ereal_convex_comb ha_pos hb_pos (hΦ₁ y) (hΨ₁ y) (hφ_t1 y) (hψ_t1 y)).congr'
      (hev.mono fun _ h ↦ h.symm)

/-- If `(0, Φ₁)` is an interpolable pair, then `Φ₁` must be constant. -/
theorem eq_const_of_isInterpolablePair_zero {n : ℕ}
    {Φ₁ : EuclideanSpace ℝ (Fin n) → EReal}
    (h : IsInterpolablePair (0 : EuclideanSpace ℝ (Fin n) → EReal) Φ₁) :
    ∀ y y', Φ₁ y = Φ₁ y' := by
  obtain ⟨φ, hconv, hfin, h0, _, _, ht1⟩ := h
  intro y y'
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, φ (x, y) = φ (x, y') := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      x hx0 hx1
    exact eq_of_convex_epigraph_zero_boundary_Ioo hconv hfin h0 ⟨hx0, hx1⟩ y y'
  exact tendsto_nhds_unique (ht1 y) ((ht1 y').congr' (hev.mono fun _ h ↦ h.symm))

/-- If `Φ₁ : ℝⁿ → ℝ` is convex and superlinear, then `(i_{0}, Φ₁)` is an interpolable pair,
witnessed by the perspective functional `perspectiveIndicatorExt Φ₁`. -/
theorem isInterpolablePair_indicator_zero_of_superlinear {n : ℕ}
    {Φ₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ Φ₁)
    (hsup : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → M * ‖y‖ ≤ Φ₁ y) :
    IsInterpolablePair (TauCeti.erealIndicator {0}) (fun y ↦ (Φ₁ y : EReal)) := by
  have hcont : Continuous Φ₁ := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  refine ⟨perspectiveIndicatorExt Φ₁, convex_epigraph_perspectiveIndicatorExt hconv,
    fun x hx y ↦ ?_, fun y ↦ perspectiveIndicatorExt_of_zero rfl,
    (fun y ↦ by rw [perspectiveIndicatorExt_of_pos zero_lt_one]; simp),
    tendsto_perspectiveIndicatorExt_nhdsGT_zero hsup, fun y ↦ ?_⟩
  · rw [perspectiveIndicatorExt_of_pos hx.1]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · have hev : ∀ᶠ x : ℝ in 𝓝[<] 1,
        perspectiveIndicatorExt Φ₁ (x, y) = ((x * Φ₁ (x⁻¹ • y) : ℝ) : EReal) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with x hx
      exact perspectiveIndicatorExt_of_pos hx
    have hcont_at : ContinuousAt (fun x : ℝ ↦ ((x * Φ₁ (x⁻¹ • y) : ℝ) : EReal)) 1 :=
      continuous_coe_real_ereal.continuousAt.comp <|
        continuousAt_id.mul
          (hcont.continuousAt.comp ((continuousAt_inv₀ one_ne_zero).smul continuousAt_const))
    have hlim : Tendsto (fun x : ℝ ↦ ((x * Φ₁ (x⁻¹ • y) : ℝ) : EReal)) (𝓝[<] 1)
        (𝓝 (Φ₁ y : EReal)) := by
      simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

end InterpolablePairs

/-! ### Explicit infimal convolution of `-ln y` -/

section NegLogExample

/-- The extended-real functional `Φ(y) = -ln y` for `y > 0` and `⊤` for `y ≤ 0`. -/
def negLogEReal (y : ℝ) : EReal :=
  if 0 < y then ((-Real.log y : ℝ) : EReal) else ⊤

/-- Defining formula for `negLogEReal`. -/
theorem negLogEReal_def (y : ℝ) :
    negLogEReal y = if 0 < y then ((-Real.log y : ℝ) : EReal) else ⊤ :=
  (rfl)

/-- Evaluation of `negLogEReal` on the positive half-line `y > 0`. -/
@[simp, grind =]
theorem negLogEReal_of_pos {y : ℝ} (hy : 0 < y) :
    negLogEReal y = ((-Real.log y : ℝ) : EReal) := by
  simp [negLogEReal_def, hy]

/-- Evaluation of `negLogEReal` on the nonpositive half-line `y ≤ 0`. -/
@[simp, grind =]
theorem negLogEReal_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    negLogEReal y = ⊤ := by
  simp [negLogEReal_def, not_lt.2 hy]

/-- `negLogEReal` is proper, lower semicontinuous, and has convex real epigraph on `ℝ`. -/
theorem negLogEReal_properties :
    Convex ℝ {p : ℝ × ℝ | negLogEReal p.1 ≤ p.2} ∧
      LowerSemicontinuous negLogEReal ∧
      (∀ y, negLogEReal y ≠ ⊥) ∧
      (∃ y, negLogEReal y ≠ ⊤) := by
  refine ⟨?_, ?_, fun y ↦ ?_, 1, by simp⟩
  · rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hy₁ hy₂ ⊢
    have hy₁_pos : 0 < y₁ := by
      by_contra h
      rw [negLogEReal_of_nonpos (not_lt.1 h)] at hy₁
      exact (EReal.coe_lt_top r₁).not_ge hy₁
    have hy₂_pos : 0 < y₂ := by
      by_contra h
      rw [negLogEReal_of_nonpos (not_lt.1 h)] at hy₂
      exact (EReal.coe_lt_top r₂).not_ge hy₂
    have hy_pos : 0 < a * y₁ + b * y₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hy₂_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁_pos) (mul_nonneg hb hy₂_pos.le)
    rw [negLogEReal_of_pos hy₁_pos, EReal.coe_le_coe_iff] at hy₁
    rw [negLogEReal_of_pos hy₂_pos, EReal.coe_le_coe_iff] at hy₂
    rw [negLogEReal_of_pos hy_pos, EReal.coe_le_coe_iff]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hy₁_pos hy₂_pos ha hb hab
    simp only [smul_eq_mul] at hconc
    have hm₁ := mul_le_mul_of_nonneg_left hy₁ ha
    have hm₂ := mul_le_mul_of_nonneg_left hy₂ hb
    linarith
  · intro y₀ c hc
    simp only [gt_iff_lt] at hc ⊢
    rcases lt_trichotomy y₀ 0 with hy₀ | rfl | hy₀
    · rw [negLogEReal_of_nonpos hy₀.le] at hc
      filter_upwards [(isOpen_Iio : IsOpen (Iio (0 : ℝ))).mem_nhds hy₀] with y hy
      rwa [negLogEReal_of_nonpos hy.le]
    · rw [negLogEReal_of_nonpos le_rfl] at hc
      cases c with
      | bot =>
        exact Eventually.of_forall fun y ↦ by
          by_cases hy : 0 < y
          · rw [negLogEReal_of_pos hy]; exact EReal.bot_lt_coe _
          · rw [negLogEReal_of_nonpos (not_lt.1 hy)]; exact bot_lt_top
      | top => exact absurd hc (lt_irrefl ⊤)
      | coe r =>
        filter_upwards [Iio_mem_nhds (Real.exp_pos (-r - 1))] with y hy
        by_cases hy0 : y ≤ 0
        · rw [negLogEReal_of_nonpos hy0]; exact EReal.coe_lt_top r
        · push Not at hy0
          rw [negLogEReal_of_pos hy0, EReal.coe_lt_coe_iff]
          have hlog : Real.log y < -r - 1 := (Real.log_lt_iff_lt_exp hy0).2 hy
          linarith
    · rw [negLogEReal_of_pos hy₀] at hc
      have hcont : ContinuousAt (fun y : ℝ ↦ ((-Real.log y : ℝ) : EReal)) y₀ :=
        continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log hy₀.ne').neg
      filter_upwards [Ioi_mem_nhds hy₀, hcont.lowerSemicontinuousAt c hc] with y hy hyc
      rwa [negLogEReal_of_pos hy]
  · by_cases hy : 0 < y
    · rw [negLogEReal_of_pos hy]; exact EReal.coe_ne_bot _
    · rw [negLogEReal_of_nonpos (not_lt.1 hy)]; exact top_ne_bot

/-- The explicit quadratic infimal convolution extension of `-ln y`:
`-ln((y + √(y² + 2x)) / 2) + (√(y² + 2x) - y)² / (4x)` for `x > 0`, `negLogEReal y` for
`x = 0`, and `⊤` for `x < 0`. -/
def negLogQuadExt (p : ℝ × ℝ) : EReal :=
  if 0 < p.1 then
    ((-Real.log ((p.2 + √(p.2 ^ 2 + 2 * p.1)) / 2) +
      (√(p.2 ^ 2 + 2 * p.1) - p.2) ^ 2 / (4 * p.1) : ℝ) : EReal)
  else if p.1 = 0 then negLogEReal p.2
  else ⊤

/-- Defining formula for `negLogQuadExt`. -/
theorem negLogQuadExt_def (p : ℝ × ℝ) :
    negLogQuadExt p =
      if 0 < p.1 then
        ((-Real.log ((p.2 + √(p.2 ^ 2 + 2 * p.1)) / 2) +
          (√(p.2 ^ 2 + 2 * p.1) - p.2) ^ 2 / (4 * p.1) : ℝ) : EReal)
      else if p.1 = 0 then negLogEReal p.2
      else ⊤ :=
  (rfl)

/-- Evaluation of `negLogQuadExt` on the open half-plane `p.1 > 0`. -/
@[simp, grind =]
theorem negLogQuadExt_of_pos {p : ℝ × ℝ} (hp : 0 < p.1) :
    negLogQuadExt p =
      ((-Real.log ((p.2 + √(p.2 ^ 2 + 2 * p.1)) / 2) +
        (√(p.2 ^ 2 + 2 * p.1) - p.2) ^ 2 / (4 * p.1) : ℝ) : EReal) := by
  simp [negLogQuadExt_def, hp]

/-- Evaluation of `negLogQuadExt` on the boundary line `p.1 = 0`. -/
@[simp, grind =]
theorem negLogQuadExt_of_zero {p : ℝ × ℝ} (hp : p.1 = 0) :
    negLogQuadExt p = negLogEReal p.2 := by
  simp [negLogQuadExt_def, hp]

/-- Evaluation of `negLogQuadExt` on the negative half-plane `p.1 < 0`. -/
@[simp, grind =]
theorem negLogQuadExt_of_neg {p : ℝ × ℝ} (hp : p.1 < 0) :
    negLogQuadExt p = ⊤ := by
  simp [negLogQuadExt_def, not_lt.2 hp.le, hp.ne]

private lemma add_sqrt_sq_add_two_mul_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    0 < y + √(y ^ 2 + 2 * x) := by
  have hlt : |y| < √(y ^ 2 + 2 * x) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
  linarith [neg_abs_le y]

/-- **Explicit quadratic infimal convolution of `-ln y` for `x > 0`.** For all `x > 0` and `y : ℝ`,
`⨅ y', (negLogEReal y' + ((y - y') ^ 2 / x : ℝ)) = negLogQuadExt (x, y)`. -/
theorem infConv_negLogEReal_eq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ⨅ y' : ℝ, (negLogEReal y' + (((y - y') ^ 2 / x : ℝ) : EReal)) = negLogQuadExt (x, y) := by
  set s : ℝ := √(y ^ 2 + 2 * x)
  set y₀ : ℝ := (y + s) / 2
  have hs_sq : s ^ 2 = y ^ 2 + 2 * x := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hy₀_pos : 0 < y₀ := half_pos (add_sqrt_sq_add_two_mul_pos hx y)
  have hdiff : (y - y₀) ^ 2 / x = (s - y) ^ 2 / (4 * x) := by
    simp only [y₀]; field_simp [hx.ne']; ring
  rw [negLogQuadExt_of_pos hx]
  refine le_antisymm (iInf_le_of_le y₀ ?_) (le_iInf fun y' ↦ ?_)
  · rw [negLogEReal_of_pos hy₀_pos, ← EReal.coe_add, hdiff]
  · rcases le_or_gt y' 0 with hy' | hy'
    · rw [negLogEReal_of_nonpos hy', EReal.top_add_coe]; exact le_top
    · rw [negLogEReal_of_pos hy', ← EReal.coe_add, EReal.coe_le_coe_iff, ← hdiff]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hy' hy₀_pos)
      rw [Real.log_div hy'.ne' hy₀_pos.ne'] at hlog
      have hquad : y₀ * (y₀ - y) = x / 2 := by simp only [y₀]; nlinarith [hs_sq]
      have hinv : (y' - y₀) / y₀ = 2 * (y₀ - y) * (y' - y₀) / x := by
        rw [div_eq_div_iff hy₀_pos.ne' hx.ne']; nlinarith [hquad]
      have hsub : y' / y₀ - 1 = (y' - y₀) / y₀ := by field_simp [hy₀_pos.ne']
      have hsq_id : (y - y') ^ 2 / x - (y - y₀) ^ 2 / x =
          2 * (y₀ - y) * (y' - y₀) / x + (y' - y₀) ^ 2 / x := by field_simp [hx.ne']; ring
      have hsq_nn : 0 ≤ (y' - y₀) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
      linarith

/-- At `x = 0`, the infimal convolution of `negLogEReal` with the boundary kernel
`y' ↦ TauCeti.erealIndicator {0} (y - y')` equals `negLogEReal y` (and `negLogQuadExt (0, y)`). -/
theorem infConv_negLogEReal_zero (y : ℝ) :
    ⨅ y' : ℝ, (negLogEReal y' + TauCeti.erealIndicator {0} (y - y')) = negLogQuadExt (0, y) := by
  rw [negLogQuadExt_of_zero rfl]
  refine le_antisymm (iInf_le_of_le y (by simp)) (le_iInf fun y' ↦ ?_)
  by_cases hy' : y' = y
  · subst hy'; simp
  · rw [TauCeti.erealIndicator_of_notMem (by simp [sub_eq_zero, Ne.symm hy']),
      EReal.add_top_of_ne_bot (negLogEReal_properties.2.2.1 y')]
    exact le_top

private lemma euclideanFin1_norm_sq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

/-- Identification of `negLogQuadExt (x, y)` with
`infConvQuadExtension (fun v ↦ negLogEReal (v 0))` in dimension `n = 1`. -/
theorem negLogQuadExt_eq_infConvQuadExtension (p : ℝ × ℝ) :
    negLogQuadExt p =
      infConvQuadExtension (fun v : EuclideanSpace ℝ (Fin 1) ↦ negLogEReal (v 0))
        (p.1, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ p.2)) := by
  rcases p with ⟨x, y⟩
  let e := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [negLogQuadExt_of_neg hx,
      infConvQuadExtension_of_neg (fun v ↦ negLogEReal_properties.2.2.1 (v 0)) hx]
  · rw [negLogQuadExt_of_zero rfl,
      infConvQuadExtension_zero (fun v ↦ negLogEReal_properties.2.2.1 (v 0))]
    simp [EuclideanSpace.equiv]
  · dsimp only
    rw [← infConv_negLogEReal_eq hx y, infConvQuadExtension_def]
    let e : EuclideanSpace ℝ (Fin 1) ≃ ℝ :=
      (EuclideanSpace.equiv (Fin 1) ℝ).toEquiv.trans (Equiv.funUnique (Fin 1) ℝ)
    refine Equiv.iInf_congr e.symm fun y' ↦ ?_
    have he_sub : (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y) - e.symm y' =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y - y') := by
      ext i; simp [e, EuclideanSpace.equiv]
    rw [benamouBrenierQuad_of_pos hx, he_sub, euclideanFin1_norm_sq]; simp [e, EuclideanSpace.equiv]

/-- The real representative of `negLogQuadExt` is `C^∞` on the open half-plane `(0, ∞) × ℝ`. -/
theorem contDiffOn_negLogQuadExt :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (negLogQuadExt p).toReal)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hsqrt : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ √(p.2 ^ 2 + 2 * p.1))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((contDiff_snd.pow 2).add (contDiff_const.mul contDiff_fst)).contDiffOn.sqrt fun p hp ↦
      ne_of_gt (by nlinarith [mem_Ioi.1 hp.1, sq_nonneg p.2])
  have hlog := (((contDiff_snd.contDiffOn.add hsqrt).div_const 2).log fun p hp ↦
    ne_of_gt (half_pos (add_sqrt_sq_add_two_mul_pos hp.1 p.2))).neg
  have hquad := ((hsqrt.sub contDiff_snd.contDiffOn).pow 2).div
    ((contDiff_const (c := (4 : ℝ))).mul contDiff_fst).contDiffOn
    fun p hp ↦ ne_of_gt (by linarith [mem_Ioi.1 hp.1])
  refine (hlog.add hquad).congr fun p hp ↦ ?_
  simp only [negLogQuadExt_of_pos hp.1, EReal.toReal_coe, Pi.div_apply]

/-- Complete verification that `negLogQuadExt` is a convex, lower semicontinuous extension of
`negLogEReal` to `[0, ∞) × ℝ` with `C^∞` interior and pointwise boundary convergence `x → 0+`. -/
theorem negLogQuadExt_properties :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | negLogQuadExt p.1 ≤ p.2} ∧
      LowerSemicontinuous negLogQuadExt ∧
      (∀ p, negLogQuadExt p ≠ ⊥) ∧
      (∀ x > 0, ∀ y, negLogQuadExt (x, y) ≠ ⊤) ∧
      (∀ y, negLogQuadExt (0, y) = negLogEReal y) ∧
      (∀ y, Tendsto (fun x : ℝ ↦ negLogQuadExt (x, y)) (𝓝[>] 0) (𝓝 (negLogEReal y))) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (negLogQuadExt p).toReal)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let Φ : EuclideanSpace ℝ (Fin 1) → EReal := fun v ↦ negLogEReal (v 0)
  obtain ⟨hlog_conv, hlog_lsc, hlog_bot, y₀, hy₀⟩ := negLogEReal_properties
  have hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | Φ p.1 ≤ p.2} :=
    fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
      hlog_conv (x := (p₁.1 0, p₁.2)) hp₁ (y := (p₂.1 0, p₂.2)) hp₂ ha hb hab
  have hΦ_lsc : LowerSemicontinuous Φ :=
    hlog_lsc.comp ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)
  have hΦ_bot : ∀ v, Φ v ≠ ⊥ := fun v ↦ hlog_bot (v 0)
  let e : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun r ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
  have hΦ_dom : ∃ v₀, Φ v₀ ≠ ⊤ := ⟨e y₀, by simpa [Φ, e, EuclideanSpace.equiv] using hy₀⟩
  have hconv : Convex ℝ {p : (ℝ × ℝ) × ℝ | negLogQuadExt p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, negLogQuadExt_eq_infConvQuadExtension] at hp₁ hp₂ ⊢
    have hcomb := convex_epigraph_infConvQuadExtension hΦ_conv hΦ_bot
      (x := ((p₁.1.1, e p₁.1.2), p₁.2)) hp₁ (y := ((p₂.1.1, e p₂.1.2), p₂.2)) hp₂ ha hb hab
    dsimp only [mem_ofPred_eq] at hcomb
    have hpt : (a • ((p₁.1.1, e p₁.1.2), p₁.2) + b • ((p₂.1.1, e p₂.1.2), p₂.2)).1 =
        ((a • p₁.1 + b • p₂.1).1, e (a • p₁.1 + b • p₂.1).2) := by
      refine Prod.ext (by simp [smul_eq_mul]) ?_
      ext i; simp [e, EuclideanSpace.equiv, smul_eq_mul]
    rw [hpt] at hcomb; exact hcomb
  have hlsc : LowerSemicontinuous negLogQuadExt := by
    rw [funext negLogQuadExt_eq_infConvQuadExtension]
    exact (lowerSemicontinuous_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).comp
      (continuous_fst.prodMk (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)).comp continuous_snd))
  refine ⟨hconv, hlsc,
    fun p ↦ negLogQuadExt_eq_infConvQuadExtension p ▸
      infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot _,
    fun x hx y ↦ negLogQuadExt_eq_infConvQuadExtension (x, y) ▸
      infConvQuadExtension_ne_top_of_pos hΦ_dom hx _,
    fun y ↦ negLogQuadExt_of_zero rfl, fun y ↦ ?_, contDiffOn_negLogQuadExt⟩
  simp_rw [negLogQuadExt_eq_infConvQuadExtension]
  simpa [Φ, e, EuclideanSpace.equiv] using
    tendsto_infConvQuadExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom (e y)

end NegLogExample

end Papers.arxiv_2311_02671

end
