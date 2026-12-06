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

public import Papers.arxiv_2304_02305.SingularODE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Speed Thresholds, Speed Estimates, and Boundary Pasting Estimates

This file develops the threshold speed `c*(σ₁, σ₂)` for the singular first-order ODE
`z'(φ) = h(φ) - c - Q(φ) / z(φ)` on `[σ₁, σ₂]`, proves the existence and uniqueness of
solutions with prescribed negative right-endpoint values, establishes the lower and upper
speed threshold estimates and finiteness criterion, and proves the boundary integrability and
divergence estimates used for pasting traveling-wave subprofiles.

## Main declarations

- `singularThresholdSet`, `singularThreshold`, `nonempty_singularThresholdSet`,
  `singularSubSol_left_eq_zero_iff`, `exists_singularSubSol_eq_zero_iff`,
  `exists_beta_singularSubSol_iff`: threshold speed `c*(σ₁, σ₂)` and vanishing left-endpoint
  solutions.
- `diffQuot_integral_le_singularThreshold`, `add_two_sqrt_le_singularThreshold`,
  `bddAbove_singularThresholdSet_of_hasDerivWithinAt`, `singularThreshold_le_sup_add_two_sqrt`,
  `lemma_0101_c_literal_counterexample`:
  lower and upper estimates on `c*(σ₁, σ₂)`, finiteness when `Q` is right-differentiable at
  `σ₁`, and counterexample showing that `\dot{Q}(0)` does not suffice when `σ₁ ≠ 0`.
- `exists_bound_integral_div_neg_of_pos_left`, `exists_linear_bound_right`,
  `tendsto_integral_div_neg_atTop_of_pos_right`:
  boundary integrability at interior singular zeroes and non-integrability at equilibria.

## Source correspondence

- `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305v1`):
  - Lemma 3.1(b): `singularThreshold`, `exists_beta_singularSubSol_iff`.
  - Eq. (3.15): `diffQuot_integral_le_singularThreshold`,
    `add_two_sqrt_le_singularThreshold`, `singularThreshold_le_sup_add_two_sqrt`.
  - Lemma 3.1(c): `bddAbove_singularThresholdSet_of_hasDerivWithinAt`,
    `lemma_0101_c_literal_counterexample`.
  - Pasting estimates in the proof of Theorem 3.1:
    `exists_bound_integral_div_neg_of_pos_left`, `exists_linear_bound_right`,
    `tendsto_integral_div_neg_atTop_of_pos_right`.

## Formalization notes

- In Lemma 3.1(c) (`BCM5-arxiv-april2023.tex:778`, `arXiv:2304.02305v1`), the
  statement literally prints `\dot{Q}(0)` instead of `\dot{Q}(\sigma_1)` for `Q` on
  `[\sigma_1, \sigma_2]`. Because `\dot{Q}(0)` does not control the behavior of `Q` at `\sigma_1`
  when `\sigma_1 ≠ 0`, the literal condition fails in general (proved in
  `lemma_0101_c_literal_counterexample` on `[1, 2]`), while
  `bddAbove_singularThresholdSet_of_hasDerivWithinAt` and `singularThreshold_le_sup_add_two_sqrt`
  repair this to the right-derivative `HasDerivWithinAt Q q' (Icc σ₁ σ₂) σ₁` at `\sigma_1`
  (matching Eq. (3.15) and Proposition 3.1).
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_02305

/-! ## Private Analytical Helpers -/

private lemma nonneg_of_nonneg_right_of_deriv_nonpos {a b : ℝ} {w w' : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hright : 0 ≤ w b)
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hstep : ∀ t ∈ Ioo a b, w t < 0 → w' t ≤ 0) :
    ∀ φ ∈ Icc a b, 0 ≤ w φ := fun φ₀ hφ₀ ↦ by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {t ∈ Icc φ₀ b | 0 ≤ w t}
  have hS_bdd : BddBelow S := ⟨φ₀, fun t ht ↦ ht.1.1⟩
  have hs_mem : sInf S ∈ S :=
    ((hw_cont.mono (Icc_subset_Icc_left hφ₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨b, ⟨hφ₀.2, le_rfl⟩, hright⟩ hS_bdd
  have hφ₀_lt : φ₀ < sInf S := lt_of_le_of_ne hs_mem.1.1 fun h ↦ by linarith [h ▸ hs_mem.2]
  have hw_neg : ∀ t ∈ Ioo φ₀ (sInf S), w t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans hs_mem.1.2⟩, hge⟩).not_gt ht.2
  have hanti : AntitoneOn w (Icc φ₀ (sInf S)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc φ₀ (sInf S))
      (hw_cont.mono (Icc_subset_Icc hφ₀.1 hs_mem.1.2))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hw_deriv t ⟨hφ₀.1.trans_lt ht.1, ht.2.trans_le hs_mem.1.2⟩).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Ioo a b := ⟨hφ₀.1.trans_lt ht.1, ht.2.trans_le hs_mem.1.2⟩
        rw [(hw_deriv t ht').deriv]; exact hstep t ht' (hw_neg t ht))
  linarith [hanti (left_mem_Icc.mpr hφ₀_lt.le) (right_mem_Icc.mpr hφ₀_lt.le) hφ₀_lt.le, hs_mem.2]

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hf_deriv : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hf'_le : ∀ x ∈ interior D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD hf_cont
    (fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf_deriv x hx).deriv]; exact hf'_le x hx)

private lemma intervalIntegral_nonpos_of_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, f t ≤ 0) : ∫ t in a..b, f t ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hab fun t ht ↦ neg_nonneg.mpr (hf t ht)
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma nonneg_left_of_continuousOn_pos {σ₁ σ₂ : ℝ} {Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) : 0 ≤ Q σ₁ := by
  have hne : (𝓝[Ioo σ₁ σ₂] σ₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ.ne]; exact left_mem_Icc.mpr hσ.le)
  exact ge_of_tendsto ((hQ σ₁ (left_mem_Icc.mpr hσ.le)).mono Ioo_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hQ_pos x hx).le)

private lemma integral_hasDerivAt_right_of_continuousOn {a b φ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hφ : φ ∈ Ioo a b) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f φ) φ :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.intervalIntegrable_of_Icc (hφ.1.trans hφ.2).le).mono_set
      (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (hφ.1.trans hφ.2).le]; exact Ioo_subset_Icc_self hφ)))
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo φ hφ)
    (hf.continuousAt (Icc_mem_nhds hφ.1 hφ.2))

private lemma continuousOn_primitive_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' hf
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  rwa [uIcc_of_le hab] at h1

private lemma hasDerivAt_sub_const_linear {c σ φ : ℝ} :
    HasDerivAt (fun x ↦ c * (x - σ)) c φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).const_mul c

private lemma hasDerivAt_neg_mul_const_sub {r φ₁ t : ℝ} :
    HasDerivAt (fun x ↦ -r * (φ₁ - x)) r t := by
  have h1 := ((hasDerivAt_id t).const_sub φ₁).const_mul (-r)
  have hm : -r * -1 = r := by ring
  rwa [hm] at h1

private lemma hasDerivAt_log_sub_const {σ φ : ℝ} (hφ : σ < φ) :
    HasDerivAt (fun x ↦ Real.log (x - σ)) (1 / (φ - σ)) φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).log (sub_pos.mpr hφ).ne'

private lemma hasDerivAt_sqrt_sub_const {σ φ : ℝ} (hφ : σ < φ) :
    HasDerivAt (fun x ↦ Real.sqrt (x - σ)) (1 / (2 * Real.sqrt (φ - σ))) φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).sqrt (sub_pos.mpr hφ).ne'

/-! ## Section 4: Threshold Speed, Boundary Solutions, and Speed Bounds -/

/-- Set of speeds `c` for which the canonical solution `ζ_c` is strictly negative at `σ₁`. -/
@[nolint defsWithUnderscore]
def singularThresholdSet (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) : Set ℝ :=
  {c | singularSubSol σ₁ σ₂ h Q c σ₁ < 0}

/-- Definitional unfolding of `singularThresholdSet`. -/
theorem singularThresholdSet_def (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) :
    singularThresholdSet σ₁ σ₂ h Q = {c | singularSubSol σ₁ σ₂ h Q c σ₁ < 0} := by rfl

@[simp, grind =]
theorem mem_singularThresholdSet_iff {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ} :
    c ∈ singularThresholdSet σ₁ σ₂ h Q ↔ singularSubSol σ₁ σ₂ h Q c σ₁ < 0 := Iff.rfl

/-- Threshold speed `c*(σ₁, σ₂) = sup {c ∈ ℝ | ζ_c(σ₁) < 0}`. -/
@[nolint defsWithUnderscore]
def singularThreshold (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) : ℝ :=
  sSup (singularThresholdSet σ₁ σ₂ h Q)

/-- Definitional unfolding of `singularThreshold`. -/
theorem singularThreshold_def (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) :
    singularThreshold σ₁ σ₂ h Q = sSup (singularThresholdSet σ₁ σ₂ h Q) := by rfl

private lemma integral_div_nonpos {σ₁ σ₂ c φ : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < Q t) (hQ2 : Q σ₂ = 0)
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hφ : φ ∈ Ioc σ₁ σ₂) :
    ∫ t in σ₁..φ, Q t / z t ≤ 0 := by
  refine intervalIntegral_nonpos_of_nonpos hφ.1.le fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht1
  · exact div_nonpos_of_nonneg_of_nonpos (nonneg_left_of_continuousOn_pos hσ hQ hQ_pos)
      (hz.nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le))
  · rcases eq_or_lt_of_le (ht.2.trans hφ.2) with rfl | ht2
    · simp [hQ2]
    · exact (div_neg_of_pos_of_neg (hQ_pos t ⟨ht1, ht2⟩) (hz.mem_spec t ⟨ht1, ht2⟩).1).le

/-- The threshold set `{c | ζ_c(σ₁) < 0}` is nonempty. -/
theorem nonempty_singularThresholdSet {σ₁ σ₂ : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) :
    (singularThresholdSet σ₁ σ₂ h Q).Nonempty := by
  let c : ℝ := (∫ t in σ₁..σ₂, h t) / (σ₂ - σ₁) - 1
  refine ⟨c, ?_⟩; rw [mem_singularThresholdSet_iff]
  have hζ := isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2
  have hid := hζ.integral_eq hσ hh hQ hQ_pos (left_mem_Icc.mpr hσ.le) (right_mem_Icc.mpr hσ.le)
  rw [singularSubSol_right hσ hh hQ hQ_pos hQ2, zero_sub] at hid
  have hint := integral_div_nonpos hσ hQ hQ_pos hQ2 hζ (right_mem_Ioc.mpr hσ)
  have hcm : c * (σ₂ - σ₁) = (∫ t in σ₁..σ₂, h t) - (σ₂ - σ₁) := by
    dsimp [c]; field_simp [(sub_pos.mpr hσ).ne']
  linarith [sub_pos.mpr hσ]

/-- Characterization of when `ζ_c(σ₁) = 0` in terms of the threshold `c*(σ₁, σ₂)`. -/
theorem singularSubSol_left_eq_zero_iff {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q)) :
    singularSubSol σ₁ σ₂ h Q c σ₁ = 0 ↔ singularThreshold σ₁ σ₂ h Q ≤ c := by
  have hne := nonempty_singularThresholdSet hσ hh hQ hQ_pos hQ2
  have hcont := continuous_singularSubSol_c hσ hh hQ hQ_pos hQ2 (left_mem_Icc.mpr hσ.le)
  constructor
  · intro hc0; refine csSup_le hne fun c' hc' ↦ ?_
    by_contra hlt; push Not at hlt
    have hle := singularSubSol_mono_c hσ hh hQ hQ_pos hQ2 hlt.le σ₁ (left_mem_Icc.mpr hσ.le)
    rw [hc0] at hle; exact (mem_singularThresholdSet_iff.mp hc').not_ge hle
  · intro hge; by_contra hne0
    have hnonpos := (isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2).nonpos_on_Icc
      hσ σ₁ (left_mem_Icc.mpr hσ.le)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.eventually (gt_mem_nhds (lt_of_le_of_ne hnonpos hne0)))
    have hmem : c + δ / 2 ∈ singularThresholdSet σ₁ σ₂ h Q := hball (by
      rw [Real.dist_eq, show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hle_sup : c + δ / 2 ≤ singularThreshold σ₁ σ₂ h Q := le_csSup hbdd hmem
    linarith

/-- Existence of a solution vanishing at both endpoints `σ₁` and `σ₂` holds if and only if
`c ≥ c*(σ₁, σ₂)`. -/
theorem exists_singularSubSol_eq_zero_iff {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q)) :
    (∃ z : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c z ∧ z σ₁ = 0 ∧ z σ₂ = 0) ↔
      singularThreshold σ₁ σ₂ h Q ≤ c := by
  rw [← singularSubSol_left_eq_zero_iff hσ hh hQ hQ_pos hQ2 hbdd]
  exact ⟨fun ⟨z, hz, hz1, hz2⟩ ↦ by
      linarith [eqOn_singularSubSol hσ hh hQ hQ_pos hQ2 hz hz2 (left_mem_Icc.mpr hσ.le)],
    fun h0 ↦ ⟨singularSubSol σ₁ σ₂ h Q c, isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2,
      h0, singularSubSol_right hσ hh hQ hQ_pos hQ2⟩⟩

private lemma continuousOn_singularSubSolRight_left {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) :
    ContinuousOn (fun s ↦ singularSubSolRight σ₁ σ₂ h Q c s σ₁) (Iio 0) := fun s hs ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  refine ⟨ε, hε, fun s' hs' hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
  have h1 := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hs
  have h2 := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hs'
  have hr1 := singularSubSolRight_right (c := c) hσ hh hQ hQ_pos hQ2 hs
  have hr2 := singularSubSolRight_right (c := c) hσ hh hQ hQ_pos hQ2 hs'
  rcases le_total s s' with hle | hle
  · have hm := h1.le_of_le_right hQ_pos h2 le_rfl (by rw [hr1, hr2]; exact hle)
      σ₁ (left_mem_Icc.mpr hσ.le)
    have hsub := h1.sub_le_sub_right hQ_pos h2 (by rw [hr1, hr2]; exact hle)
      σ₁ (left_mem_Icc.mpr hσ.le)
    rw [hr1, hr2] at hsub; rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    exact hsub.trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist)
  · have hm := h2.le_of_le_right hQ_pos h1 le_rfl (by rw [hr1, hr2]; exact hle)
      σ₁ (left_mem_Icc.mpr hσ.le)
    have hsub := h2.sub_le_sub_right hQ_pos h1 (by rw [hr1, hr2]; exact hle)
      σ₁ (left_mem_Icc.mpr hσ.le)
    rw [hr1, hr2] at hsub; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    exact hsub.trans_lt (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist)

/-- When `c*(σ₁, σ₂) < ∞` and `c > c*(σ₁, σ₂)`, there exists `β < 0` such that for every `s < 0`,
a solution satisfying `z(σ₁) = 0` and `z(σ₂) = s` exists if and only if `β ≤ s`. -/
theorem exists_beta_singularSubSol_iff {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q))
    (hc : singularThreshold σ₁ σ₂ h Q < c) :
    ∃ β < 0, ∀ s < 0,
      (∃ z : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c z ∧ z σ₁ = 0 ∧ z σ₂ = s) ↔ β ≤ s := by
  let c₀ : ℝ := (singularThreshold σ₁ σ₂ h Q + c) / 2
  have hc₀_gt : singularThreshold σ₁ σ₂ h Q < c₀ := by dsimp [c₀]; linarith
  have hc₀_lt : c₀ < c := by dsimp [c₀]; linarith
  have hζc₀_sol := isSingularSubSol_singularSubSol (c := c₀) hσ hh hQ hQ_pos hQ2
  have hζc_sol := isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2
  have hζc₀_left := (singularSubSol_left_eq_zero_iff hσ hh hQ hQ_pos hQ2 hbdd).mpr hc₀_gt.le
  let m : ℝ := (σ₁ + σ₂) / 2
  have hm_mem : m ∈ Ioo σ₁ σ₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hζ_strict_m : singularSubSol σ₁ σ₂ h Q c₀ m < singularSubSol σ₁ σ₂ h Q c m := by
    have hle := singularSubSol_mono_c hσ hh hQ hQ_pos hQ2 hc₀_lt.le
    by_contra hnot; push Not at hnot
    have heq_m := le_antisymm (hle m (Ioo_subset_Icc_self hm_mem)) hnot
    let w : ℝ → ℝ := fun φ ↦ singularSubSol σ₁ σ₂ h Q c φ - singularSubSol σ₁ σ₂ h Q c₀ φ
    have hdw_m : HasDerivAt w (c₀ - c) m := by
      have hsub := (hζc_sol.mem_spec m hm_mem).2.sub (hζc₀_sol.mem_spec m hm_mem).2
      have hval : (h m - c - Q m / singularSubSol σ₁ σ₂ h Q c m) -
          (h m - c₀ - Q m / singularSubSol σ₁ σ₂ h Q c₀ m) = c₀ - c := by rw [heq_m]; ring
      rwa [hval] at hsub
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (w (m + t) - w m) < 0 :=
      hdw_m.tendsto_slope_zero_right.eventually (gt_mem_nhds (sub_neg.mpr hc₀_lt))
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ m + t ∈ Icc σ₁ σ₂ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hm_mem.2))] with t ht1 ht2
      have h1 : 0 < t := ht1; have h2 : t < σ₂ - m := ht2
      exact ⟨h1, ⟨by linarith [hm_mem.1], by linarith⟩⟩
    obtain ⟨t, ht_slope, ht_pos, ht_icc⟩ := (hev.and hmem).exists
    rw [show w m = 0 from sub_eq_zero.mpr heq_m.symm, sub_zero] at ht_slope
    have hnn := mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (hle (m + t) ht_icc))
    linarith
  let s₀ : ℝ := (singularSubSol σ₁ σ₂ h Q c₀ m - singularSubSol σ₁ σ₂ h Q c m) / 2
  have hs₀_neg : s₀ < 0 := by dsimp [s₀]; linarith
  have hs₀_left_zero : singularSubSolRight σ₁ σ₂ h Q c s₀ σ₁ = 0 := by
    have hz_sol := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hs₀_neg
    have hdiff_m := hz_sol.sub_le_sub_right hQ_pos hζc_sol
      (by rw [singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs₀_neg,
        singularSubSol_right hσ hh hQ hQ_pos hQ2]; exact hs₀_neg.le)
      m (Ioo_subset_Icc_self hm_mem)
    rw [singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs₀_neg,
      singularSubSol_right hσ hh hQ hQ_pos hQ2, zero_sub] at hdiff_m
    have hsub_ioo : Ioo σ₁ m ⊆ Ioo σ₁ σ₂ := Ioo_subset_Ioo_right hm_mem.2.le
    have h1_sub : IsSingularSubSol σ₁ m h Q c₀ (singularSubSol σ₁ σ₂ h Q c₀) :=
      hζc₀_sol.mono_right hm_mem.2.le
    have h2_sub : IsSingularSubSol σ₁ m h Q c (singularSubSolRight σ₁ σ₂ h Q c s₀) :=
      hz_sol.mono_right hm_mem.2.le
    have hle_left := h1_sub.le_of_le_right (fun φ hφ ↦ hQ_pos φ (hsub_ioo hφ)) h2_sub hc₀_lt.le
      (by dsimp [s₀] at hdiff_m; linarith) σ₁ (left_mem_Icc.mpr hm_mem.1.le)
    rw [hζc₀_left] at hle_left
    exact le_antisymm (hz_sol.nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le)) hle_left
  let S : Set ℝ := {s | s < 0 ∧ singularSubSolRight σ₁ σ₂ h Q c s σ₁ = 0}
  have hS_ne : S.Nonempty := ⟨s₀, hs₀_neg, hs₀_left_zero⟩
  have hS_bdd : BddBelow S := by
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    refine ⟨-((Mh + |c|) * (σ₂ - σ₁)), fun s hs ↦ ?_⟩
    have hz_sol := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hs.1
    have hid := hz_sol.integral_eq hσ hh hQ hQ_pos (left_mem_Icc.mpr hσ.le)
      (right_mem_Icc.mpr hσ.le)
    rw [singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs.1, hs.2, sub_zero] at hid
    have hint := integral_div_nonpos hσ hQ hQ_pos hQ2 hz_sol (right_mem_Ioc.mpr hσ)
    have hbnd : ‖∫ t in σ₁..σ₂, h t‖ ≤ Mh * |σ₂ - σ₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hσ.le] at ht; exact hMh t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hσ)] at hbnd
    have hc_le := mul_le_mul_of_nonneg_right (le_abs_self c) (sub_pos.mpr hσ).le
    linarith [neg_le_abs (∫ t in σ₁..σ₂, h t)]
  let β : ℝ := sInf S
  have hβ_neg : β < 0 := (csInf_le hS_bdd ⟨hs₀_neg, hs₀_left_zero⟩).trans_lt hs₀_neg
  have hβ_zero : singularSubSolRight σ₁ σ₂ h Q c β σ₁ = 0 := by
    have hcont := continuousOn_singularSubSolRight_left (c := c) hσ hh hQ hQ_pos hQ2 β hβ_neg
    have hnonpos := (isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2
      hβ_neg).nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le)
    by_contra hne; have hlt := lt_of_le_of_ne hnonpos hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont
      (-singularSubSolRight σ₁ σ₂ h Q c β σ₁) (neg_pos.mpr hlt)
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right β hδ)
    have hdist_val := hball hs₁_mem.1 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs₁_mem))]; linarith)
    rw [hs₁_mem.2, Real.dist_eq, zero_sub, abs_neg, abs_of_neg hlt] at hdist_val
    exact lt_irrefl _ hdist_val
  refine ⟨β, hβ_neg, fun s hs ↦ ⟨fun ⟨z, hz, hz1, hz2⟩ ↦ ?_, fun hβs ↦ ?_⟩⟩
  · have heq := eqOn_singularSubSolRight hσ hh hQ hQ_pos hQ2 hs hz hz2 (left_mem_Icc.mpr hσ.le)
    exact csInf_le hS_bdd ⟨hs, by linarith⟩
  · have hz_sol := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hs
    have hz_β := isSingularSubSol_singularSubSolRight (c := c) hσ hh hQ hQ_pos hQ2 hβ_neg
    have hle := hz_β.le_of_le_right hQ_pos hz_sol le_rfl
      (by rw [singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hβ_neg,
        singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs]; exact hβs)
      σ₁ (left_mem_Icc.mpr hσ.le)
    rw [hβ_zero] at hle
    exact ⟨singularSubSolRight σ₁ σ₂ h Q c s, hz_sol,
      le_antisymm (hz_sol.nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le)) hle,
      singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs⟩

/-- First lower bound on `c*(σ₁, σ₂)`: for every `φ ∈ (σ₁, σ₂]`, the difference quotient of the
primitive of `h` at `σ₁` is bounded above by `c*(σ₁, σ₂)`. -/
theorem diffQuot_integral_le_singularThreshold {σ₁ σ₂ : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q)) :
    ∀ φ ∈ Ioc σ₁ σ₂, (∫ t in σ₁..φ, h t) / (φ - σ₁) ≤ singularThreshold σ₁ σ₂ h Q := fun φ hφ ↦ by
  set c_star := singularThreshold σ₁ σ₂ h Q
  have hζ := isSingularSubSol_singularSubSol (c := c_star) hσ hh hQ hQ_pos hQ2
  have hζ1 := (singularSubSol_left_eq_zero_iff hσ hh hQ hQ_pos hQ2 hbdd).mpr le_rfl
  have hid := hζ.integral_eq hσ hh hQ hQ_pos (left_mem_Icc.mpr hσ.le) (Ioc_subset_Icc_self hφ)
  rw [hζ1, sub_zero] at hid
  have hζφ := hζ.nonpos_on_Icc hσ φ (Ioc_subset_Icc_self hφ)
  have hint := integral_div_nonpos hσ hQ hQ_pos hQ2 hζ hφ
  exact (div_le_iff₀ (sub_pos.mpr hφ.1)).mpr (by linarith)

/-- Second lower bound on `c*(σ₁, σ₂)`: if `Q(σ₁) = 0` and `Q` has right derivative `q'` at `σ₁`,
then `0 ≤ q'` and `h(σ₁) + 2 √q' ≤ c*(σ₁, σ₂)`. -/
theorem add_two_sqrt_le_singularThreshold {σ₁ σ₂ q' : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ1 : Q σ₁ = 0) (hQ2 : Q σ₂ = 0)
    (hQd : HasDerivWithinAt Q q' (Icc σ₁ σ₂) σ₁)
    (hbdd : BddAbove (singularThresholdSet σ₁ σ₂ h Q)) :
    0 ≤ q' ∧ h σ₁ + 2 * Real.sqrt q' ≤ singularThreshold σ₁ σ₂ h Q := by
  have hslope_Q : Tendsto (fun φ ↦ Q φ / (φ - σ₁)) (𝓝[Ioo σ₁ σ₂] σ₁) (𝓝 q') := by
    have hsub : Ioo σ₁ σ₂ ⊆ Icc σ₁ σ₂ \ {σ₁} := fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp hQd).mono_left
      (nhdsWithin_mono σ₁ hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [slope, hQ1, div_eq_inv_mul]
  have hne_Ioo : (𝓝[Ioo σ₁ σ₂] σ₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ.ne]; exact left_mem_Icc.mpr hσ.le)
  have hq'_nn : 0 ≤ q' := ge_of_tendsto hslope_Q <|
    eventually_nhdsWithin_of_forall fun φ hφ ↦ div_nonneg (hQ_pos φ hφ).le (sub_pos.mpr hφ.1).le
  refine ⟨hq'_nn, ?_⟩; by_contra hlt; push Not at hlt
  set c := singularThreshold σ₁ σ₂ h Q
  have hζ := isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2
  have hζ1 := (singularSubSol_left_eq_zero_iff hσ hh hQ hQ_pos hQ2 hbdd).mpr le_rfl
  rcases eq_or_lt_of_le hq'_nn with rfl | hq'_pos
  · rw [Real.sqrt_zero, mul_zero, add_zero] at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      ((hh σ₁ (left_mem_Icc.mpr hσ.le)).mono Ioo_subset_Icc_self) ((h σ₁ - c) / 2) (by linarith)
    let φ : ℝ := σ₁ + min ((σ₂ - σ₁) / 2) (δ / 2)
    have hφ_gt : σ₁ < φ := by dsimp [φ]; linarith [lt_min (half_pos (sub_pos.mpr hσ)) (half_pos hδ)]
    have hφ_lt : φ < σ₂ := by dsimp [φ]; linarith [min_le_left ((σ₂ - σ₁) / 2) (δ / 2), hσ]
    have hint_ge : ((c + h σ₁) / 2) * (φ - σ₁) ≤ ∫ t in σ₁..φ, h t := by
      rw [← show ∫ _ in σ₁..φ, (c + h σ₁) / 2 = ((c + h σ₁) / 2) * (φ - σ₁) by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
      refine intervalIntegral.integral_mono_on hφ_gt.le intervalIntegrable_const
        ((hh.mono (Icc_subset_Icc_right hφ_lt.le)).intervalIntegrable_of_Icc hφ_gt.le) fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht1
      · linarith
      · have hd := hball ⟨ht1, ht.2.trans_lt hφ_lt⟩ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1)]
          dsimp [φ] at ht; linarith [ht.2, min_le_right ((σ₂ - σ₁) / 2) (δ / 2)])
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    linarith [diffQuot_integral_le_singularThreshold hσ hh hQ hQ_pos hQ2 hbdd φ ⟨hφ_gt, hφ_lt.le⟩,
      (le_div_iff₀ (sub_pos.mpr hφ_gt)).mpr hint_ge]
  let α : ℝ := h σ₁ - c
  have hcont_η : ContinuousAt (fun t ↦ (α - t) + 2 * Real.sqrt (q' - t)) 0 :=
    (continuous_const.sub continuous_id).continuousAt.add
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).continuousAt
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp <| hcont_η.eventually
    (by simpa using lt_mem_nhds (show 0 < α + 2 * Real.sqrt q' by dsimp [α]; linarith))
  let η : ℝ := min (r₀ / 2) (q' / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr₀) (half_pos hq'_pos)
  have hqη_pos : 0 < q' - η := sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hq'_pos))
  let κ : ℝ := (α - η) + 2 * Real.sqrt (q' - η)
  have hκ_pos : 0 < κ := hr₀_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀))
  obtain ⟨δ_h, hδh, hball_h⟩ := Metric.continuousWithinAt_iff.mp
    ((hh σ₁ (left_mem_Icc.mpr hσ.le)).mono Ioo_subset_Icc_self) η hη_pos
  obtain ⟨δ_Q, hδQ, hball_Q⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_Q η hη_pos
  let φ₁ : ℝ := σ₁ + min ((σ₂ - σ₁) / 2) (min (δ_h / 2) (δ_Q / 2))
  have hφ₁_gt : σ₁ < φ₁ := by
    dsimp [φ₁]
    linarith [lt_min (half_pos (sub_pos.mpr hσ)) (lt_min (half_pos hδh) (half_pos hδQ))]
  have hφ₁_lt : φ₁ < σ₂ := by
    dsimp [φ₁]; linarith [min_le_left ((σ₂ - σ₁) / 2) (min (δ_h / 2) (δ_Q / 2)), hσ]
  have hφ₁_props : ∀ φ ∈ Ioc σ₁ φ₁, α - η < h φ - c ∧ q' - η < Q φ / (φ - σ₁) := fun φ hφ ↦ by
    have hφ_ioo : φ ∈ Ioo σ₁ σ₂ := ⟨hφ.1, hφ.2.trans_lt hφ₁_lt⟩
    have hdist_le : dist φ σ₁ ≤ min (δ_h / 2) (δ_Q / 2) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hφ.1)]
      dsimp [φ₁] at hφ
      linarith [hφ.2, min_le_right ((σ₂ - σ₁) / 2) (min (δ_h / 2) (δ_Q / 2))]
    have hh_d := hball_h hφ_ioo (hdist_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδh)))
    have hQ_d := hball_Q hφ_ioo (hdist_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδQ)))
    rw [Real.dist_eq] at hh_d hQ_d
    exact ⟨by dsimp [α]; linarith [(abs_lt.mp hh_d).1], by linarith [(abs_lt.mp hQ_d).1]⟩
  let ζ : ℝ → ℝ := singularSubSol σ₁ σ₂ h Q c; let v : ℝ → ℝ := fun φ ↦ -ζ φ / (φ - σ₁)
  have hv_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < v φ := fun φ hφ ↦
    div_pos (neg_pos.mpr (hζ.mem_spec φ hφ).1) (sub_pos.mpr hφ.1)
  have hv_deriv : ∀ φ ∈ Ioo σ₁ σ₂,
      HasDerivAt v (-(v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ) / (φ - σ₁)) φ := fun φ hφ ↦ by
    have hdiv_d : HasDerivAt v ((-(h φ - c - Q φ / ζ φ) * (φ - σ₁) - -ζ φ * 1) / (φ - σ₁) ^ 2) φ :=
      (hζ.mem_spec φ hφ).2.neg.div ((hasDerivAt_id φ).sub_const σ₁) (sub_pos.mpr hφ.1).ne'
    have hval : (-(h φ - c - Q φ / ζ φ) * (φ - σ₁) - -ζ φ * 1) / (φ - σ₁) ^ 2 =
        -(v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ) / (φ - σ₁) := by
      dsimp [v]; field_simp [(hζ.mem_spec φ hφ).1.ne, (sub_pos.mpr hφ.1).ne']; ring
    rwa [hval] at hdiv_d
  have hv_cont : ContinuousOn v (Ioo σ₁ σ₂) := fun φ hφ ↦
    (hv_deriv φ hφ).continuousAt.continuousWithinAt
  have hv_deriv_le : ∀ φ ∈ Ioc σ₁ φ₁,
      -(v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ) / (φ - σ₁) ≤ -κ / (φ - σ₁) := fun φ hφ ↦ by
    have hv_p := hv_pos φ ⟨hφ.1, hφ.2.trans_lt hφ₁_lt⟩
    have hamgm : 2 * Real.sqrt (q' - η) ≤ v φ + (q' - η) / v φ := by
      have hsq : 0 ≤ (v φ - Real.sqrt (q' - η)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (q' - η) ^ 2 = q' - η := Real.sq_sqrt hqη_pos.le
      have heq : (v φ + (q' - η) / v φ) * v φ = v φ * v φ + (q' - η) := by field_simp [hv_p.ne']
      nlinarith
    have hsum : κ ≤ v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ := by
      dsimp [κ]; linarith [(hφ₁_props φ hφ).1,
        div_le_div_of_nonneg_right (hφ₁_props φ hφ).2.le hv_p.le]
    exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hφ.1).le
  have hsub1 : Ioc σ₁ φ₁ ⊆ Ioo σ₁ σ₂ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hφ₁_lt⟩
  have hg1_anti : AntitoneOn (fun φ ↦ v φ + κ * Real.log (φ - σ₁)) (Ioc σ₁ φ₁) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioc σ₁ φ₁)
      ((hv_cont.mono hsub1).add (continuousOn_const.mul
        (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
          fun x hx ↦ (sub_pos.mpr hx.1).ne')))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        exact (hv_deriv φ (hsub1 (Ioo_subset_Ioc_self hφ))).add
          ((hasDerivAt_log_sub_const hφ.1).const_mul κ))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        have hle := hv_deriv_le φ (Ioo_subset_Ioc_self hφ)
        have heq : κ * (1 / (φ - σ₁)) = κ / (φ - σ₁) := by ring
        have hneg : -κ / (φ - σ₁) = -(κ / (φ - σ₁)) := neg_div (φ - σ₁) κ
        linarith)
  have hv_anti : AntitoneOn v (Ioc σ₁ φ₁) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioc σ₁ φ₁) (hv_cont.mono hsub1)
      (fun φ hφ ↦ by rw [interior_Ioc] at hφ; exact hv_deriv φ (hsub1 (Ioo_subset_Ioc_self hφ)))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        exact (hv_deriv_le φ (Ioo_subset_Ioc_self hφ)).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hφ.1).le))
  let T₀ : ℝ := (|v φ₁| + 2 * |α - η| + 1) / κ
  let φ₂ : ℝ := σ₁ + (φ₁ - σ₁) * Real.exp (-T₀)
  have hexp_pos : 0 < Real.exp (-T₀) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-T₀) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by positivity) hκ_pos))
  have hφ₂_gt : σ₁ < φ₂ := by dsimp [φ₂]; nlinarith [sub_pos.mpr hφ₁_gt]
  have hφ₂_lt : φ₂ < φ₁ := by dsimp [φ₂]; nlinarith [sub_pos.mpr hφ₁_gt]
  have hv_φ₂_ge : 2 * |α - η| + 1 ≤ v φ₂ := by
    have hle : v φ₁ + κ * Real.log (φ₁ - σ₁) ≤ v φ₂ + κ * Real.log (φ₂ - σ₁) :=
      hg1_anti ⟨hφ₂_gt, hφ₂_lt.le⟩ (right_mem_Ioc.mpr hφ₁_gt) hφ₂_lt.le
    have hlog_eq : Real.log (φ₂ - σ₁) = Real.log (φ₁ - σ₁) - T₀ := by
      rw [show φ₂ - σ₁ = (φ₁ - σ₁) * Real.exp (-T₀) by dsimp [φ₂]; ring,
        Real.log_mul (sub_pos.mpr hφ₁_gt).ne' hexp_pos.ne', Real.log_exp]; ring
    rw [hlog_eq] at hle
    have hκT₀ : κ * T₀ = |v φ₁| + 2 * |α - η| + 1 := mul_div_cancel₀ _ hκ_pos.ne'
    nlinarith [neg_abs_le (v φ₁)]
  have hsub2 : Ioc σ₁ φ₂ ⊆ Ioo σ₁ σ₂ := fun x hx ↦ ⟨hx.1, hx.2.trans_lt (hφ₂_lt.trans hφ₁_lt)⟩
  have hg2_anti : AntitoneOn (fun φ ↦ v φ * Real.sqrt (φ - σ₁)) (Ioc σ₁ φ₂) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioc σ₁ φ₂)
      ((hv_cont.mono hsub2).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const)))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        exact (hv_deriv φ (hsub2 (Ioo_subset_Ioc_self hφ))).mul (hasDerivAt_sqrt_sub_const hφ.1))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        have hφ_ioc : φ ∈ Ioc σ₁ φ₁ := ⟨hφ.1, hφ.2.le.trans hφ₂_lt.le⟩
        have hv_ge := hv_φ₂_ge.trans (hv_anti hφ_ioc ⟨hφ₂_gt, hφ₂_lt.le⟩ hφ.2.le)
        have hq_pos := div_pos (div_pos (hQ_pos φ (hsub2 (Ioo_subset_Ioc_self hφ)))
          (sub_pos.mpr hφ.1)) (hv_pos φ (hsub2 (Ioo_subset_Ioc_self hφ)))
        have hsum_ge : v φ / 2 ≤ v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ := by
          linarith [(hφ₁_props φ hφ_ioc).1, neg_abs_le (α - η)]
        have hrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr hφ.1)
        have hterm1 : -(v φ + (h φ - c) + (Q φ / (φ - σ₁)) / v φ) / (φ - σ₁) *
            Real.sqrt (φ - σ₁) ≤ -(v φ / 2) / (φ - σ₁) * Real.sqrt (φ - σ₁) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith)
            (sub_pos.mpr hφ.1).le) hrt_pos.le
        have hcancel : -(v φ / 2) / (φ - σ₁) * Real.sqrt (φ - σ₁) +
            v φ * (1 / (2 * Real.sqrt (φ - σ₁))) = 0 := by
          have hr : Real.sqrt (φ - σ₁) / (φ - σ₁) = 1 / Real.sqrt (φ - σ₁) := by
            rw [div_eq_div_iff (sub_pos.mpr hφ.1).ne' hrt_pos.ne', one_mul,
              Real.mul_self_sqrt (sub_pos.mpr hφ.1).le]
          calc -(v φ / 2) / (φ - σ₁) * Real.sqrt (φ - σ₁) + v φ * (1 / (2 * Real.sqrt (φ - σ₁)))
            _ = -(v φ / 2) * (Real.sqrt (φ - σ₁) / (φ - σ₁)) +
                  v φ * (1 / (2 * Real.sqrt (φ - σ₁))) := by ring
            _ = -(v φ / 2) * (1 / Real.sqrt (φ - σ₁)) + v φ * (1 / (2 * Real.sqrt (φ - σ₁))) := by
                rw [hr]
            _ = 0 := by ring
        linarith)
  let C₀ : ℝ := v φ₂ * Real.sqrt (φ₂ - σ₁)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (hv_pos φ₂ ⟨hφ₂_gt, hφ₂_lt.trans hφ₁_lt⟩) (Real.sqrt_pos.mpr (sub_pos.mpr hφ₂_gt))
  have hnegζ_ge : ∀ φ ∈ Ioc σ₁ φ₂, C₀ * Real.sqrt (φ - σ₁) ≤ -ζ φ := fun φ hφ ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hg2_anti hφ (right_mem_Ioc.mpr hφ₂_gt) hφ.2)
      (Real.sqrt_pos.mpr (sub_pos.mpr hφ.1)).le
    have hlhs : v φ * Real.sqrt (φ - σ₁) * Real.sqrt (φ - σ₁) = -ζ φ := by
      dsimp [v]; rw [mul_assoc, Real.mul_self_sqrt (sub_pos.mpr hφ.1).le,
        div_mul_cancel₀ _ (sub_pos.mpr hφ.1).ne']
    linarith
  let M : ℝ := |α - η| + 1; have hM_pos : 0 < M := by positivity
  have hg3_anti :
      AntitoneOn (fun φ ↦ Real.log (-ζ φ) - (2 * M / C₀) * Real.sqrt (φ - σ₁)) (Ioc σ₁ φ₂) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioc σ₁ φ₂)
      ((ContinuousOn.log (hζ.continuousOn.mono (hsub2.trans Ioo_subset_Icc_self)).neg
          fun x hx ↦ (neg_pos.mpr (hζ.mem_spec x (hsub2 hx)).1).ne').sub
        (continuousOn_const.mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.sub continuousOn_const))))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        have hφ_ioo := hsub2 (Ioo_subset_Ioc_self hφ)
        have hd1 : HasDerivAt (fun x ↦ Real.log (-ζ x)) (-(h φ - c - Q φ / ζ φ) / (-ζ φ)) φ :=
          (hζ.mem_spec φ hφ_ioo).2.neg.log (neg_pos.mpr (hζ.mem_spec φ hφ_ioo).1).ne'
        exact hd1.sub ((hasDerivAt_sqrt_sub_const hφ.1).const_mul (2 * M / C₀)))
      (fun φ hφ ↦ by
        rw [interior_Ioc] at hφ
        have hφ_ioo := hsub2 (Ioo_subset_Ioc_self hφ)
        have hnegζ_pos := neg_pos.mpr (hζ.mem_spec φ hφ_ioo).1
        have hnum_le : -(h φ - c - Q φ / ζ φ) ≤ M := by
          have hQ_neg := div_neg_of_pos_of_neg (hQ_pos φ hφ_ioo) (hζ.mem_spec φ hφ_ioo).1
          dsimp [M]; linarith [(hφ₁_props φ ⟨hφ.1, hφ.2.le.trans hφ₂_lt.le⟩).1, neg_abs_le (α - η)]
        have hrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr hφ.1)
        have h1 : -(h φ - c - Q φ / ζ φ) / (-ζ φ) ≤ M / (C₀ * Real.sqrt (φ - σ₁)) :=
          (div_le_div_of_nonneg_right hnum_le hnegζ_pos.le).trans
            (div_le_div_of_nonneg_left hM_pos.le (mul_pos hC₀_pos hrt_pos)
              (hnegζ_ge φ (Ioo_subset_Ioc_self hφ)))
        have h2 : (2 * M / C₀) * (1 / (2 * Real.sqrt (φ - σ₁))) =
            M / (C₀ * Real.sqrt (φ - σ₁)) := by
          field_simp [hC₀_pos.ne', hrt_pos.ne']
        linarith)
  let L₀ : ℝ := Real.log (-ζ φ₂) - (2 * M / C₀) * Real.sqrt (φ₂ - σ₁)
  have hbound_pos : ∀ φ ∈ Ioo σ₁ φ₂, Real.exp L₀ ≤ -ζ φ := fun φ hφ ↦ by
    have hle := hg3_anti (Ioo_subset_Ioc_self hφ) (right_mem_Ioc.mpr hφ₂_gt) hφ.2.le
    have hlog_ge : L₀ ≤ Real.log (-ζ φ) := by
      dsimp [L₀]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * M / C₀) (Real.sqrt_nonneg (φ - σ₁))]
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_log (neg_pos.mpr (hζ.mem_spec φ (hsub2 (Ioo_subset_Ioc_self hφ))).1)] at hexp
  have hne2 : (𝓝[Ioo σ₁ φ₂] σ₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hφ₂_gt.ne]; exact left_mem_Icc.mpr hφ₂_gt.le)
  have hlim0 : Tendsto (fun φ ↦ -ζ φ) (𝓝[Ioo σ₁ φ₂] σ₁) (𝓝 0) := by
    have h1 : Tendsto (fun φ ↦ ζ φ) (𝓝[Ioo σ₁ φ₂] σ₁) (𝓝 0) := by
      have h2 := ((hζ.continuousOn σ₁ (left_mem_Icc.mpr hσ.le)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hφ₂_lt.trans hφ₁_lt).le))).tendsto
      rwa [hζ1] at h2
    simpa using h1.neg
  linarith [ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall hbound_pos), Real.exp_pos L₀]

private lemma singularSubSol_left_eq_zero_of_ge_upperBound {σ₁ σ₂ q' c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ1 : Q σ₁ = 0) (hQ2 : Q σ₂ = 0)
    (hQd : HasDerivWithinAt Q q' (Icc σ₁ σ₂) σ₁)
    (hc : sSup ((fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁)) '' Ioc σ₁ σ₂) +
      2 * sSup ((fun φ ↦ Real.sqrt ((∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁)) / (φ - σ₁))) '' Ioc σ₁ σ₂) ≤
      c) :
    singularSubSol σ₁ σ₂ h Q c σ₁ = 0 := by
  let qExt : ℝ → ℝ := update (fun φ ↦ Q φ / (φ - σ₁)) σ₁ q'
  have hqExt_cont : ContinuousOn qExt (Icc σ₁ σ₂) := by
    rw [continuousOn_update_iff]; refine ⟨?_, fun _ ↦ ?_⟩
    · rw [Icc_sdiff_left]
      exact (hQ.mono Ioc_subset_Icc_self).div
        (continuousOn_id.sub continuousOn_const) fun φ hφ ↦ (sub_pos.mpr hφ.1).ne'
    · refine (hasDerivWithinAt_iff_tendsto_slope.mp hQd).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _; simp [slope, hQ1, div_eq_inv_mul]
  have hqExt_eq : ∀ φ ∈ Ioc σ₁ σ₂, qExt φ = Q φ / (φ - σ₁) := fun φ hφ ↦ by
    dsimp [qExt]; exact update_of_ne (f := fun ψ ↦ Q ψ / (ψ - σ₁)) hφ.1.ne' q'
  have hqExt_int : IntervalIntegrable qExt volume σ₁ σ₂ :=
    hqExt_cont.intervalIntegrable_of_Icc hσ.le
  have hQ_div_int_eq : ∀ φ ∈ Icc σ₁ σ₂,
      ∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁) = ∫ ψ in σ₁..φ, qExt ψ := fun φ hφ ↦
    intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun ψ hψ ↦ by
      rw [uIoc_of_le hφ.1] at hψ; exact (hqExt_eq ψ ⟨hψ.1, hψ.2.trans hφ.2⟩).symm
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hqExt_cont
  let S_f : ℝ := sSup ((fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁)) '' Ioc σ₁ σ₂)
  let S_Q : ℝ :=
    sSup ((fun φ ↦ Real.sqrt ((∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁)) / (φ - σ₁))) '' Ioc σ₁ σ₂)
  have hSf_bdd : BddAbove ((fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁)) '' Ioc σ₁ σ₂) := by
    refine ⟨Mh, ?_⟩; rintro _ ⟨φ, hφ, rfl⟩
    have hbnd : ‖∫ t in σ₁..φ, h t‖ ≤ Mh * |φ - σ₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le hφ.1.le] at ht; exact hMh t ⟨ht.1.le, ht.2.trans hφ.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hφ.1)] at hbnd
    exact (div_le_iff₀ (sub_pos.mpr hφ.1)).mpr ((le_abs_self _).trans hbnd)
  have hSQ_bdd :
      BddAbove ((fun φ ↦ Real.sqrt ((∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁)) / (φ - σ₁))) '' Ioc σ₁ σ₂) := by
    refine ⟨Real.sqrt Mq, ?_⟩; rintro _ ⟨φ, hφ, rfl⟩
    refine Real.sqrt_le_sqrt ?_; rw [hQ_div_int_eq φ (Ioc_subset_Icc_self hφ)]
    have hbnd : ‖∫ ψ in σ₁..φ, qExt ψ‖ ≤ Mq * |φ - σ₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ ↦ by
        rw [uIoc_of_le hφ.1.le] at hψ; exact hMq ψ ⟨hψ.1.le, hψ.2.trans hφ.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hφ.1)] at hbnd
    exact (div_le_iff₀ (sub_pos.mpr hφ.1)).mpr ((le_abs_self _).trans hbnd)
  have hSQ_pos : 0 < S_Q := by
    have hm : (σ₁ + σ₂) / 2 ∈ Ioo σ₁ σ₂ := ⟨by linarith, by linarith⟩
    have hqExt_pos : ∀ ψ ∈ Ioo σ₁ σ₂, 0 < qExt ψ := fun ψ hψ ↦ by
      rw [hqExt_eq ψ (Ioo_subset_Ioc_self hψ)]; exact div_pos (hQ_pos ψ hψ) (sub_pos.mpr hψ.1)
    have hpos_int : 0 < ∫ ψ in σ₁..σ₂, qExt ψ :=
      intervalIntegral.integral_pos hσ hqExt_cont (fun ψ hψ ↦ by
        rcases eq_or_lt_of_le hψ.2 with rfl | h2
        · rw [hqExt_eq ψ (right_mem_Ioc.mpr hσ)]; simp [hQ2]
        · exact (hqExt_pos ψ ⟨hψ.1, h2⟩).le)
        ⟨(σ₁ + σ₂) / 2, Ioo_subset_Icc_self hm, hqExt_pos _ hm⟩
    have hmem : Real.sqrt ((∫ ψ in σ₁..σ₂, Q ψ / (ψ - σ₁)) / (σ₂ - σ₁)) ≤ S_Q :=
      le_csSup hSQ_bdd ⟨σ₂, right_mem_Ioc.mpr hσ, rfl⟩
    rw [hQ_div_int_eq σ₂ (right_mem_Icc.mpr hσ.le)] at hmem
    exact (Real.sqrt_pos.mpr (div_pos hpos_int (sub_pos.mpr hσ))).trans_le hmem
  let c₀ : ℝ := S_f + 2 * S_Q
  let v : ℝ → ℝ := fun φ ↦
    (∫ t in σ₁..φ, h t) - c₀ * (φ - σ₁) + (1 / S_Q) * ∫ ψ in σ₁..φ, qExt ψ
  have hv_le_neg : ∀ φ ∈ Ioc σ₁ σ₂, v φ ≤ -S_Q * (φ - σ₁) := fun φ hφ ↦ by
    have h1' := (div_le_iff₀ (sub_pos.mpr hφ.1)).mp (le_csSup hSf_bdd ⟨φ, hφ, rfl⟩)
    have h2 : Real.sqrt ((∫ ψ in σ₁..φ, qExt ψ) / (φ - σ₁)) ≤ S_Q := by
      rw [← hQ_div_int_eq φ (Ioc_subset_Icc_self hφ)]
      exact le_csSup hSQ_bdd ⟨φ, hφ, rfl⟩
    have h2' : (∫ ψ in σ₁..φ, qExt ψ) / (φ - σ₁) ≤ S_Q ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h2
      by_cases hnn : 0 ≤ (∫ ψ in σ₁..φ, qExt ψ) / (φ - σ₁)
      · rwa [Real.mul_self_sqrt hnn, ← sq] at hsq
      · push Not at hnn; exact hnn.le.trans (sq_nonneg _)
    have h3 : (1 / S_Q) * ∫ ψ in σ₁..φ, qExt ψ ≤ S_Q * (φ - σ₁) :=
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr hφ.1)).mp h2') (by positivity)).trans_eq
        (by field_simp [hSQ_pos.ne'])
    dsimp [v, c₀]; linarith
  have hv_cont : ContinuousOn v (Icc σ₁ σ₂) :=
    ((continuousOn_primitive_Icc hσ.le (hh.intervalIntegrable_of_Icc hσ.le)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
      (continuousOn_const.mul (continuousOn_primitive_Icc hσ.le hqExt_int))
  have hv_diff : ∀ φ ∈ Ioo σ₁ σ₂,
      v φ < 0 ∧ HasDerivAt v (h φ - c₀ + (1 / S_Q) * qExt φ) φ ∧
        h φ - c - Q φ / v φ ≤ h φ - c₀ + (1 / S_Q) * qExt φ := fun φ hφ ↦ by
    refine ⟨(hv_le_neg φ (Ioo_subset_Ioc_self hφ)).trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hSQ_pos) (sub_pos.mpr hφ.1)),
      ((integral_hasDerivAt_right_of_continuousOn hh hφ).sub hasDerivAt_sub_const_linear).add
        ((integral_hasDerivAt_right_of_continuousOn hqExt_cont hφ).const_mul (1 / S_Q)), ?_⟩
    have hQ_div : -(Q φ / v φ) ≤ (1 / S_Q) * qExt φ := by
      rw [← div_neg, hqExt_eq φ (Ioo_subset_Ioc_self hφ)]
      have h1 := div_le_div_of_nonneg_left (hQ_pos φ hφ).le (mul_pos hSQ_pos (sub_pos.mpr hφ.1))
        (show S_Q * (φ - σ₁) ≤ -v φ by linarith [hv_le_neg φ (Ioo_subset_Ioc_self hφ)])
      have h2 : Q φ / (S_Q * (φ - σ₁)) = (1 / S_Q) * (Q φ / (φ - σ₁)) := by
        field_simp [hSQ_pos.ne', (sub_pos.mpr hφ.1).ne']
      linarith
    have hc_ge : c₀ ≤ c := hc; linarith
  have hζ_sol := isSingularSubSol_singularSubSol (c := c) hσ hh hQ hQ_pos hQ2
  have hv_right : v σ₂ ≤ singularSubSol σ₁ σ₂ h Q c σ₂ := by
    rw [singularSubSol_right hσ hh hQ hQ_pos hQ2]
    exact (hv_le_neg σ₂ (right_mem_Ioc.mpr hσ)).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hSQ_pos.le) (sub_pos.mpr hσ).le)
  have hle_left := hζ_sol.le_of_lower_barrier hQ_pos hv_cont hv_diff hv_right
    σ₁ (left_mem_Icc.mpr hσ.le)
  rw [show v σ₁ = 0 by dsimp [v]; simp] at hle_left
  exact le_antisymm (hζ_sol.nonpos_on_Icc hσ σ₁ (left_mem_Icc.mpr hσ.le)) hle_left

/-- Finiteness of `c*(σ₁, σ₂)`: if `Q(σ₁) = 0` and `Q` is right-differentiable at `σ₁`, then
`{c | ζ_c(σ₁) < 0}` is bounded above. -/
theorem bddAbove_singularThresholdSet_of_hasDerivWithinAt {σ₁ σ₂ q' : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ1 : Q σ₁ = 0) (hQ2 : Q σ₂ = 0)
    (hQd : HasDerivWithinAt Q q' (Icc σ₁ σ₂) σ₁) :
    BddAbove (singularThresholdSet σ₁ σ₂ h Q) := by
  refine ⟨sSup ((fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁)) '' Ioc σ₁ σ₂) +
    2 * sSup ((fun φ ↦ Real.sqrt ((∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁)) / (φ - σ₁))) '' Ioc σ₁ σ₂),
    fun c hc ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have h0 := singularSubSol_left_eq_zero_of_ge_upperBound hσ hh hQ hQ_pos hQ1 hQ2 hQd hgt.le
  rw [mem_singularThresholdSet_iff, h0] at hc; exact lt_irrefl 0 hc

/-- Upper bound on `c*(σ₁, σ₂)`: if `Q(σ₁) = 0` and `Q` is right-differentiable at `σ₁`, then
`c*(σ₁, σ₂) ≤ sup δ(f, σ₁) + 2 sup √(Δ(Q, σ₁))`. -/
theorem singularThreshold_le_sup_add_two_sqrt {σ₁ σ₂ q' : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ1 : Q σ₁ = 0) (hQ2 : Q σ₂ = 0)
    (hQd : HasDerivWithinAt Q q' (Icc σ₁ σ₂) σ₁) :
    singularThreshold σ₁ σ₂ h Q ≤
      sSup ((fun φ ↦ (∫ t in σ₁..φ, h t) / (φ - σ₁)) '' Ioc σ₁ σ₂) +
        2 * sSup ((fun φ ↦ Real.sqrt ((∫ ψ in σ₁..φ, Q ψ / (ψ - σ₁)) / (φ - σ₁))) ''
          Ioc σ₁ σ₂) := by
  refine csSup_le (nonempty_singularThresholdSet hσ hh hQ hQ_pos hQ2) fun c hc ↦ ?_
  by_contra hgt; push Not at hgt
  have h0 := singularSubSol_left_eq_zero_of_ge_upperBound hσ hh hQ hQ_pos hQ1 hQ2 hQd hgt.le
  rw [mem_singularThresholdSet_iff, h0] at hc; exact lt_irrefl 0 hc

/-- Counterexample showing that in Lemma 3.1(c), existence of `\dot{Q}(0)` does not
suffice for finiteness of `c*(σ₁, σ₂)` when `σ₁ ≠ 0`: on `[1, 2]` with `h = 0` and
`Q(φ) = √(φ - 1) (2 - φ)` on `[1, 2]` (extended by `0` on `(-∞, 1]`), `Q` is differentiable at
`0` (`HasDerivAt Q 0 0`), yet `singularThresholdSet 1 2 h Q` is not bounded above
(`c*(1, 2) = +∞`). -/
theorem lemma_0101_c_literal_counterexample :
    ∃ (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ),
      σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₁ = 0 ∧ Q σ₂ = 0 ∧
      HasDerivAt Q 0 0 ∧
      ¬ BddAbove (singularThresholdSet σ₁ σ₂ h Q) := by
  let h : ℝ → ℝ := fun _ ↦ 0
  let Q : ℝ → ℝ := fun φ ↦ if φ ≤ 1 then 0 else Real.sqrt (φ - 1) * (2 - φ)
  have hσ : (1 : ℝ) < 2 := by norm_num
  have hh : ContinuousOn h (Icc (1 : ℝ) 2) := continuousOn_const
  have hQ_eq : EqOn Q (fun φ ↦ Real.sqrt (φ - 1) * (2 - φ)) (Icc (1 : ℝ) 2) := fun φ hφ ↦ by
    dsimp [Q]
    split_ifs with hle
    · have h1 : φ = 1 := le_antisymm hle hφ.1
      simp [h1]
    · rfl
  have hQ : ContinuousOn Q (Icc (1 : ℝ) 2) :=
    (((continuous_id.sub continuous_const).sqrt.mul
      (continuous_const.sub continuous_id)).continuousOn).congr hQ_eq
  have hQ_pos : ∀ φ ∈ Ioo (1 : ℝ) 2, 0 < Q φ := fun φ hφ ↦ by
    dsimp [Q]
    simp only [not_le_of_gt hφ.1, ↓reduceIte]
    exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hφ.1)) (sub_pos.mpr hφ.2)
  have hQ1 : Q 1 = 0 := by dsimp [Q]; simp
  have hQ2 : Q 2 = 0 := by dsimp [Q]; simp
  have hQd0 : HasDerivAt Q 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun x hx ↦ by
        simp [Q, hx.le])
  refine ⟨1, 2, h, Q, hσ, hh, hQ, hQ_pos, hQ1, hQ2, hQd0, ?_⟩
  rintro ⟨B, hB⟩
  set c : ℝ := max B 0 + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith [le_max_right B 0]
  have hc_not_mem : c ∉ singularThresholdSet 1 2 h Q := fun hc ↦ by
    have hle := hB hc
    dsimp [c] at hle
    linarith [le_max_left B 0]
  rw [mem_singularThresholdSet_iff] at hc_not_mem
  let z : ℝ → ℝ := singularSubSol 1 2 h Q c
  have hz : IsSingularSubSol 1 2 h Q c z :=
    isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2
  have hz1 : z 1 = 0 :=
    le_antisymm (hz.nonpos_on_Icc hσ 1 (left_mem_Icc.mpr hσ.le)) (not_lt.mp hc_not_mem)
  have hz_neg_le : ∀ φ ∈ Ioo (1 : ℝ) 2, -z φ ≤ c * (φ - 1) := fun φ hφ ↦ by
    have hcont : ContinuousOn z (Icc 1 φ) := hz.continuousOn.mono (Icc_subset_Icc_right hφ.2.le)
    have hdiff : ∀ t ∈ Ioo 1 φ,
        HasDerivAt z (h t - c - Q t / z t) t := fun t ht ↦
      (hz.mem_spec t ⟨ht.1, ht.2.trans hφ.2⟩).2
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope z _ hφ.1 hcont hdiff
    have ht_ioo : t ∈ Ioo (1 : ℝ) 2 := ⟨ht.1, ht.2.trans hφ.2⟩
    have hQt_pos : 0 < Q t := hQ_pos t ht_ioo
    have hzt_neg : z t < 0 := (hz.mem_spec t ht_ioo).1
    have hdiv_neg : Q t / z t < 0 := div_neg_of_pos_of_neg hQt_pos hzt_neg
    have hderiv_ge : -c ≤ h t - c - Q t / z t := by dsimp [h]; linarith
    have hslope_ge : -c ≤ (z φ - z 1) / (φ - 1) := hslope ▸ hderiv_ge
    rw [hz1, sub_zero, le_div_iff₀ (sub_pos.mpr hφ.1)] at hslope_ge
    linarith
  set δ : ℝ := min (1 / 2) (1 / (4 * c ^ 2 * (c + 1) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_sq : δ ≤ 1 / (4 * c ^ 2 * (c + 1) ^ 2) := min_le_right _ _
  let b : ℝ := 1 + δ / 2
  have hb_gt : 1 < b := by dsimp [b]; linarith
  have hb_lt2 : b < 2 := by dsimp [b]; linarith
  have hcont_b : ContinuousOn z (Icc 1 b) :=
    hz.continuousOn.mono (Icc_subset_Icc_right hb_lt2.le)
  have hderiv_pos : ∀ t ∈ Ioo 1 b,
      HasDerivAt z (h t - c - Q t / z t) t ∧ 0 < h t - c - Q t / z t := fun t ht ↦ by
    have ht_ioo : t ∈ Ioo (1 : ℝ) 2 := ⟨ht.1, ht.2.trans hb_lt2⟩
    refine ⟨(hz.mem_spec t ht_ioo).2, ?_⟩
    have ht_sub_pos : 0 < t - 1 := sub_pos.mpr ht.1
    have ht_sub_lt : t - 1 < 1 / (4 * c ^ 2 * (c + 1) ^ 2) := by
      have ht_lt : t < 1 + δ / 2 := ht.2
      linarith
    have hsqrt_lt : Real.sqrt (t - 1) < 1 / (2 * c * (c + 1)) := by
      have hsq : t - 1 < (1 / (2 * c * (c + 1))) ^ 2 := by
        calc
          t - 1 < 1 / (4 * c ^ 2 * (c + 1) ^ 2) := ht_sub_lt
          _ = (1 / (2 * c * (c + 1))) ^ 2 := by field_simp; ring
      exact (Real.sqrt_lt' (by positivity)).mpr hsq
    have hsqrt_pos : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr ht_sub_pos
    have hden_pos : 0 < 2 * c * Real.sqrt (t - 1) := by positivity
    have hden_lt : 2 * c * Real.sqrt (t - 1) < 1 / (c + 1) := by
      calc
        2 * c * Real.sqrt (t - 1) < 2 * c * (1 / (2 * c * (c + 1))) :=
          mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
        _ = 1 / (c + 1) := by field_simp [hc_pos.ne']
    have hinv_gt : c + 1 < 1 / (2 * c * Real.sqrt (t - 1)) := by
      rw [lt_div_iff₀ hden_pos]
      have hmul := mul_lt_mul_of_pos_left hden_lt (by positivity : 0 < c + 1)
      rwa [mul_one_div_cancel (by positivity : c + 1 ≠ 0)] at hmul
    have hQt_ge : Real.sqrt (t - 1) / 2 ≤ Q t := by
      dsimp [Q]
      simp only [not_le_of_gt ht.1, ↓reduceIte]
      have h2t : 1 / 2 ≤ 2 - t := by dsimp [b] at ht; linarith [ht.2]
      have := mul_le_mul_of_nonneg_left h2t hsqrt_pos.le
      linarith
    have hzt_neg_pos : 0 < -z t := neg_pos.mpr (hz.mem_spec t ht_ioo).1
    have hzt_neg_le : -z t ≤ c * (t - 1) := hz_neg_le t ht_ioo
    have hdiv_ge : 1 / (2 * c * Real.sqrt (t - 1)) ≤ -(Q t / z t) := by
      rw [← div_neg]
      have h1 : (Real.sqrt (t - 1) / 2) / (c * (t - 1)) ≤ Q t / (-z t) :=
        (div_le_div_of_nonneg_left (by positivity) hzt_neg_pos hzt_neg_le).trans
          (div_le_div_of_nonneg_right hQt_ge hzt_neg_pos.le)
      have h2 : (Real.sqrt (t - 1) / 2) / (c * (t - 1)) = 1 / (2 * c * Real.sqrt (t - 1)) := by
        have hsq : Real.sqrt (t - 1) * Real.sqrt (t - 1) = t - 1 :=
          Real.mul_self_sqrt ht_sub_pos.le
        field_simp [hc_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      linarith
    dsimp [h]
    linarith
  obtain ⟨t₀, ht₀, hslope₀⟩ :=
    exists_hasDerivAt_eq_slope z _ hb_gt hcont_b (fun t ht ↦ (hderiv_pos t ht).1)
  have hpos_slope : 0 < (z b - z 1) / (b - 1) := by
    rw [← hslope₀]
    exact (hderiv_pos t₀ ht₀).2
  rw [hz1, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hb_gt)] at hpos_slope
  have hzb_neg : z b < 0 := (hz.mem_spec b ⟨hb_gt, hb_lt2⟩).1
  linarith

/-! ## Section 5: Boundary Integrability and Divergence Estimates for Pasting -/

/-- Left-endpoint integrability for pasting: if `z` solves the singular ODE with `Q = D₀ * g₀`,
`z(σ₁) = 0`, and `g₀(σ₁) > 0`, then `∫_a^{φ₀} D₀(u) / (-z(u)) du` is uniformly bounded as
`a → σ₁⁺`. -/
theorem exists_bound_integral_div_neg_of_pos_left {σ₁ σ₂ c φ₀ : ℝ} {h D₀ g₀ z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂))
    (hD₀ : ContinuousOn D₀ (Icc σ₁ σ₂)) (hg₀ : ContinuousOn g₀ (Icc σ₁ σ₂))
    (hg₀_pos : 0 < g₀ σ₁) (hDg_pos : ∀ u ∈ Ioo σ₁ σ₂, 0 < D₀ u ∧ 0 < g₀ u)
    (hz : IsSingularSubSol σ₁ σ₂ h (fun u ↦ D₀ u * g₀ u) c z)
    (hz1 : z σ₁ = 0) (hφ₀ : φ₀ ∈ Ioo σ₁ σ₂) :
    ∃ C : ℝ, ∀ a ∈ Ioo σ₁ φ₀, ∫ u in a..φ₀, D₀ u / (-z u) ≤ C := by
  have hQ_cont : ContinuousOn (fun u ↦ D₀ u * g₀ u) (Icc σ₁ σ₂) := hD₀.mul hg₀
  have hQ_pos : ∀ u ∈ Ioo σ₁ σ₂, 0 < D₀ u * g₀ u := fun u hu ↦
    mul_pos (hDg_pos u hu).1 (hDg_pos u hu).2
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨σ₁, le_rfl, hφ₀.1.le⟩ (hg₀.mono (Icc_subset_Icc_right hφ₀.2.le))
  let g_min : ℝ := g₀ u_min
  have hg_min_pos : 0 < g_min := by
    rcases eq_or_lt_of_le hu_min_mem.1 with rfl | hgt
    · exact hg₀_pos
    · exact (hDg_pos u_min ⟨hgt, hu_min_mem.2.trans_lt hφ₀.2⟩).2
  have hint_div := hz.intervalIntegrable_div hσ hh hQ_cont hQ_pos
  refine ⟨(-(∫ u in σ₁..φ₀, D₀ u * g₀ u / z u)) / g_min, fun a ha ↦ ?_⟩
  have hI_a : Icc a φ₀ ⊆ Ioo σ₁ σ₂ := fun u hu ↦ ⟨ha.1.trans_le hu.1, hu.2.trans_lt hφ₀.2⟩
  have hcont_lhs : ContinuousOn (fun u ↦ D₀ u / (-z u)) (Icc a φ₀) :=
    (hD₀.mono (hI_a.trans Ioo_subset_Icc_self)).div
      (hz.continuousOn.mono (hI_a.trans Ioo_subset_Icc_self)).neg
      fun u hu ↦ (neg_pos.mpr (hz.mem_spec u (hI_a hu)).1).ne'
  have hcont_rhs : ContinuousOn (fun u ↦ (-(D₀ u * g₀ u / z u)) / g_min) (Icc a φ₀) :=
    ((hQ_cont.mono (hI_a.trans Ioo_subset_Icc_self)).div
      (hz.continuousOn.mono (hI_a.trans Ioo_subset_Icc_self))
      fun u hu ↦ (hz.mem_spec u (hI_a hu)).1.ne).neg.div_const g_min
  have h1 : ∫ u in a..φ₀, D₀ u / (-z u) ≤ ∫ u in a..φ₀, (-(D₀ u * g₀ u / z u)) / g_min :=
    intervalIntegral.integral_mono_on ha.2.le
      (hcont_lhs.intervalIntegrable_of_Icc ha.2.le)
      (hcont_rhs.intervalIntegrable_of_Icc ha.2.le) fun u hu ↦ by
        have hD_pos := (hDg_pos u (hI_a hu)).1
        have hnegz_pos := neg_pos.mpr (hz.mem_spec u (hI_a hu)).1
        have heq : (-(D₀ u * g₀ u / z u)) / g_min = (D₀ u / (-z u)) * (g₀ u / g_min) := by
          field_simp [hnegz_pos.ne', hg_min_pos.ne']
        rw [heq]; nlinarith [div_pos hD_pos hnegz_pos,
          (one_le_div hg_min_pos).mpr (hu_min_le ⟨ha.1.le.trans hu.1, hu.2⟩)]
  have h2 : ∫ u in a..φ₀, (-(D₀ u * g₀ u / z u)) / g_min =
      (-(∫ u in a..φ₀, D₀ u * g₀ u / z u)) / g_min := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg]
  have h3 : -(∫ u in a..φ₀, D₀ u * g₀ u / z u) ≤ -(∫ u in σ₁..φ₀, D₀ u * g₀ u / z u) := by
    have hsub1 : uIcc σ₁ a ⊆ uIcc σ₁ σ₂ :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hσ.le]; exact ⟨ha.1.le, ha.2.le.trans hφ₀.2.le⟩)
    have hsub2 : uIcc a φ₀ ⊆ uIcc σ₁ σ₂ :=
      uIcc_subset_uIcc (by rw [uIcc_of_le hσ.le]; exact ⟨ha.1.le, ha.2.le.trans hφ₀.2.le⟩)
        (by rw [uIcc_of_le hσ.le]; exact Ioo_subset_Icc_self hφ₀)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_div.mono_set hsub1) (hint_div.mono_set hsub2)
    have hnonpos : ∫ u in σ₁..a, D₀ u * g₀ u / z u ≤ 0 :=
      intervalIntegral_nonpos_of_nonpos ha.1.le fun u hu ↦ by
        rcases eq_or_lt_of_le hu.1 with rfl | hu1
        · simp [hz1]
        · exact (div_neg_of_pos_of_neg (hQ_pos u ⟨hu1, hu.2.trans_lt (ha.2.trans hφ₀.2)⟩)
            (hz.mem_spec u ⟨hu1, hu.2.trans_lt (ha.2.trans hφ₀.2)⟩).1).le
    linarith
  linarith [div_le_div_of_nonneg_right h3 hg_min_pos.le]

/-- Linear upper bound on `-z` near `σ₂`: if `z(σ₂) = 0` and `Q(u) ≤ L * (σ₂ - u)` on `[σ₁, σ₂]`,
then there exists `K > 0` such that `-z(u) ≤ K * (σ₂ - u)` for all `u ∈ [σ₁, σ₂]`. -/
theorem exists_linear_bound_right {σ₁ σ₂ c L : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hL : 0 ≤ L)
    (hQ_le : ∀ u ∈ Icc σ₁ σ₂, Q u ≤ L * (σ₂ - u))
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hz2 : z σ₂ = 0) :
    ∃ K > 0, ∀ u ∈ Icc σ₁ σ₂, -z u ≤ K * (σ₂ - u) := by
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hMh_nn : 0 ≤ Mh := (norm_nonneg _).trans (hMh σ₂ (right_mem_Icc.mpr hσ.le))
  let M : ℝ := Mh + |c| + 1; let K : ℝ := M + L + 1
  have hK_pos : 0 < K := by positivity
  have hK_ge1 : 1 ≤ K := by dsimp [K, M]; linarith [abs_nonneg c]
  let b : ℝ → ℝ := fun u ↦ -K * (σ₂ - u)
  refine ⟨K, hK_pos, fun u₀ hu₀ ↦ ?_⟩
  suffices 0 ≤ z u₀ - b u₀ by dsimp [b] at this; linarith
  refine nonneg_of_nonneg_right_of_deriv_nonpos
    (hz.continuousOn.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    (by dsimp [b]; rw [hz2, sub_self, mul_zero, sub_zero])
    (fun u hu ↦ (hz.mem_spec u hu).2.sub hasDerivAt_neg_mul_const_sub) (fun u hu hneg ↦ ?_) u₀ hu₀
  have hzu_lt : z u < b u := sub_neg.mp hneg
  have hneg_zu_gt : K * (σ₂ - u) < -z u := by dsimp [b] at hzu_lt; linarith
  have hKlen_pos : 0 < K * (σ₂ - u) := mul_pos hK_pos (sub_pos.mpr hu.2)
  have hQ_div_le : -(Q u / z u) ≤ L / K := by
    rw [← div_neg]
    by_cases hQ_nn : 0 ≤ Q u
    · calc Q u / (-z u) ≤ Q u / (K * (σ₂ - u)) :=
            div_le_div_of_nonneg_left hQ_nn hKlen_pos hneg_zu_gt.le
        _ ≤ (L * (σ₂ - u)) / (K * (σ₂ - u)) :=
            div_le_div_of_nonneg_right (hQ_le u (Ioo_subset_Icc_self hu)) hKlen_pos.le
        _ = L / K := mul_div_mul_right L K (sub_pos.mpr hu.2).ne'
    · push Not at hQ_nn
      exact (div_nonpos_of_nonpos_of_nonneg hQ_nn.le (hKlen_pos.trans hneg_zu_gt).le).trans
        (div_nonneg hL hK_pos.le)
  have hh_le : h u - c ≤ M := by
    have h1 : |h u| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh u (Ioo_subset_Icc_self hu)
    dsimp [M]; linarith [le_abs_self (h u), neg_le_abs c]
  dsimp [K]; linarith [div_le_self hL hK_ge1]

/-- Right-endpoint non-integrability for pasting: if `z(σ₂) = 0`, `Q(u) ≤ L * (σ₂ - u)` on
`[σ₁, σ₂]`, and `D₀` is continuous and strictly positive at `σ₂` and on `(σ₁, σ₂)`, then
`∫_{φ₀}^b D₀(u) / (-z(u)) du → +∞` as `b → σ₂⁻`. -/
theorem tendsto_integral_div_neg_atTop_of_pos_right {σ₁ σ₂ c L φ₀ : ℝ} {h Q D₀ z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hL : 0 ≤ L)
    (hQ_le : ∀ u ∈ Icc σ₁ σ₂, Q u ≤ L * (σ₂ - u))
    (hD₀ : ContinuousOn D₀ (Icc σ₁ σ₂)) (hD₀2 : 0 < D₀ σ₂)
    (hD₀_pos : ∀ u ∈ Ioo σ₁ σ₂, 0 < D₀ u)
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hz2 : z σ₂ = 0) (hφ₀ : φ₀ ∈ Ioo σ₁ σ₂) :
    Tendsto (fun b ↦ ∫ u in φ₀..b, D₀ u / (-z u)) (𝓝[<] σ₂) atTop := by
  obtain ⟨K, hK_pos, hlin⟩ := exists_linear_bound_right hσ hh hL hQ_le hz hz2
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨φ₀, le_rfl, hφ₀.2.le⟩ (hD₀.mono (Icc_subset_Icc_left hφ₀.1.le))
  let d_min : ℝ := D₀ u_min
  have hd_min_pos : 0 < d_min := by
    rcases eq_or_lt_of_le hu_min_mem.2 with rfl | hlt
    · exact hD₀2
    · exact hD₀_pos u_min ⟨hφ₀.1.trans_le hu_min_mem.1, hlt⟩
  let A : ℝ := d_min / K; have hA_pos : 0 < A := div_pos hd_min_pos hK_pos
  have hlower : ∀ b ∈ Ioo φ₀ σ₂,
      A * Real.log ((σ₂ - φ₀) / (σ₂ - b)) ≤ ∫ u in φ₀..b, D₀ u / (-z u) := fun b hb ↦ by
    have hI_b : Icc φ₀ b ⊆ Ioo σ₁ σ₂ := fun u hu ↦ ⟨hφ₀.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
    have hcont_rhs : ContinuousOn (fun u ↦ D₀ u / (-z u)) (Icc φ₀ b) :=
      (hD₀.mono (hI_b.trans Ioo_subset_Icc_self)).div
        (hz.continuousOn.mono (hI_b.trans Ioo_subset_Icc_self)).neg
        fun u hu ↦ (neg_pos.mpr (hz.mem_spec u (hI_b hu)).1).ne'
    have hcont_lhs : ContinuousOn (fun u ↦ A / (σ₂ - u)) (Icc φ₀ b) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ (sub_pos.mpr (hu.2.trans_lt hb.2)).ne'
    have hmono : ∫ u in φ₀..b, A / (σ₂ - u) ≤ ∫ u in φ₀..b, D₀ u / (-z u) :=
      intervalIntegral.integral_mono_on hb.1.le
        (hcont_lhs.intervalIntegrable_of_Icc hb.1.le)
        (hcont_rhs.intervalIntegrable_of_Icc hb.1.le) fun u hu ↦ by
          have hnegz_pos := neg_pos.mpr (hz.mem_spec u (hI_b hu)).1
          rw [show A / (σ₂ - u) = d_min / (K * (σ₂ - u)) by dsimp [A]; rw [div_div]]
          exact (div_le_div_of_nonneg_left hd_min_pos.le hnegz_pos
            (hlin u (Ioo_subset_Icc_self (hI_b hu)))).trans
            (div_le_div_of_nonneg_right (hu_min_le ⟨hu.1, hu.2.trans hb.2.le⟩) hnegz_pos.le)
    let F : ℝ → ℝ := fun x ↦ -A * Real.log (σ₂ - x)
    have hftc : ∫ u in φ₀..b, A / (σ₂ - u) = F b - F φ₀ :=
      integral_eq_sub_of_hasDerivAt (f := F) (fun u hu ↦ by
        rw [uIcc_of_le hb.1.le] at hu
        have hpos : 0 < σ₂ - u := sub_pos.mpr (hu.2.trans_lt hb.2)
        have h2 : HasDerivAt F (-A * (-1 / (σ₂ - u))) u :=
          (((hasDerivAt_id u).const_sub σ₂).log hpos.ne').const_mul (-A)
        have hval : -A * (-1 / (σ₂ - u)) = A / (σ₂ - u) := by ring
        rwa [hval] at h2) (hcont_lhs.intervalIntegrable_of_Icc hb.1.le)
    rw [hftc] at hmono; dsimp [F] at hmono
    rw [Real.log_div (sub_pos.mpr hφ₀.2).ne' (sub_pos.mpr hb.2).ne']; linarith
  have hlim_sub : Tendsto (fun b ↦ σ₂ - b) (𝓝[<] σ₂) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((show Tendsto (fun b ↦ σ₂ - b) (𝓝 σ₂) (𝓝 0) by
        have h1 : Tendsto (fun b ↦ σ₂ - b) (𝓝 σ₂) (𝓝 (σ₂ - σ₂)) :=
          tendsto_const_nhds.sub tendsto_id
        rwa [sub_self] at h1).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hb ↦ sub_pos.mpr hb)
  have hlim_div : Tendsto (fun b ↦ (σ₂ - φ₀) / (σ₂ - b)) (𝓝[<] σ₂) atTop := by
    simpa [div_eq_mul_inv] using
      Tendsto.const_mul_atTop (sub_pos.mpr hφ₀.2) (tendsto_inv_nhdsGT_zero.comp hlim_sub)
  refine tendsto_atTop_mono' (𝓝[<] σ₂) ?_
    (Tendsto.const_mul_atTop hA_pos (Real.tendsto_log_atTop.comp hlim_div))
  filter_upwards [Ioo_mem_nhdsLT hφ₀.2] with b hb; exact hlower b hb

end Papers.arxiv_2304_02305
