/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.Preliminaries

/-!
# Kurdyka–Łojasiewicz Property and Uniformized KL Lemma

This module formalizes the Kurdyka–Łojasiewicz (KL) definitions, smooth desingularized
reparametrization identity, and compact constant-level uniformized KL lemma in Section 2
(`Preliminaries`) of Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract
convergence framework with application to inertial inexact forward--backward methods*,
Computational Optimization and Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under
standard Lean axioms:

1. **Lazy-slope Kurdyka–Łojasiewicz property**: `HasKLPropertyAt` and `IsKLFunction` formulated via
   `lazySlope` in `ℝ≥0∞`, together with exact equivalences to
   `VariationalAnalysis.SatisfiesSubdiffKLOn`, `VariationalAnalysis.HasLocalSubdiffKLAt`, and
   `VariationalAnalysis.IsSubdiffKLFun`.
2. **Smooth desingularized derivative reformulation**: `one_le_norm_fderiv_comp_iff_lazySlope`
   equating `1 ≤ ‖fderiv ℝ (φ ∘ g) z‖` with the lazy-slope KL inequality when `g` is continuously
   differentiable at `z`.
3. **Uniformized Kurdyka–Łojasiewicz property**: `uniformized_kl_property` and
   `uniformized_kl_property_ereal` on compact constant-level sets.

## Main declarations

- `Papers.arxiv_2302_07545.HasKLPropertyAt`, `Papers.arxiv_2302_07545.IsKLFunction`.
- `Papers.arxiv_2302_07545.satisfiesSubdiffKLOn_iff_lazySlope`,
  `Papers.arxiv_2302_07545.hasKLPropertyAt_iff_hasLocalSubdiffKLAt`,
  `Papers.arxiv_2302_07545.isKLFunction_iff_isSubdiffKLFun`.
- `Papers.arxiv_2302_07545.one_le_norm_fderiv_comp_iff_lazySlope`.
- `Papers.arxiv_2302_07545.uniformized_kl_property`,
  `Papers.arxiv_2302_07545.uniformized_kl_property_ereal`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2302.07545v1`, Section 2,
lines 164–205):

- `paper.tex:164–176` (, `\eqref{eq:ine_KL}`): `HasKLPropertyAt`,
  `hasKLPropertyAt_def`, `hasKLPropertyAt_iff`, `IsKLFunction`, `isKLFunction_def`,
  `isKLFunction_iff`, `satisfiesSubdiffKLOn_iff_lazySlope`,
  `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`, `isKLFunction_iff_isSubdiffKLFun`,
  `one_le_norm_fderiv_comp_iff_lazySlope`.
- `paper.tex:196–204` (, `\eqref{UKL}`, `\eqref{UKLbound}`):
  `uniformized_kl_property`, `uniformized_kl_property_ereal`.
-/

@[expose] public section

namespace Papers.arxiv_2302_07545

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal

section KLProperty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma one_le_ofReal_mul_lazySlope_iff {F : E → EReal} {z : E} {c : ℝ} (hc : 0 < c) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal c * lazySlope F z ↔
      ∀ ξ ∈ limitingSubdiff F z, 1 ≤ c * ‖ξ‖ := by
  constructor
  · intro h ξ hξ
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c * ENNReal.ofReal ‖ξ‖ :=
      h.trans (mul_le_mul_right (lazySlope_le_ofReal_of_mem hξ) _)
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (norm_nonneg ξ))).1 hle
  · intro h
    by_cases hempty : limitingSubdiff F z = ∅
    · have hne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
      rw [lazySlope_eq_top_iff.2 hempty, ENNReal.mul_top hne0]
      exact le_top
    · have hinv : ENNReal.ofReal c⁻¹ ≤ lazySlope F z := by
        rw [lazySlope_def]
        refine le_sInf ?_
        rintro _ ⟨ξ, hξ, rfl⟩
        have hξ_ge : c⁻¹ ≤ ‖ξ‖ := (inv_le_iff_one_le_mul₀' hc).2 (h ξ hξ)
        dsimp only
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal hξ_ge
      calc (1 : ℝ≥0∞)
          = ENNReal.ofReal (c * c⁻¹) := by rw [mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
        _ = ENNReal.ofReal c * ENNReal.ofReal c⁻¹ := ENNReal.ofReal_mul hc.le
        _ ≤ ENNReal.ofReal c * lazySlope F z := mul_le_mul_right hinv _

private lemma ereal_lt_add_iff_toReal_mem_Ioo {a b : EReal} {υ : ℝ}
    (ha_bot : a ≠ ⊥) (ha_top : a ≠ ⊤) :
    (a < b ∧ b < a + (υ : EReal)) ↔
      b ≠ ⊥ ∧ b ≠ ⊤ ∧ b.toReal ∈ Ioo a.toReal (a.toReal + υ) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hb_bot : b ≠ ⊥ := fun hb ↦ by rw [hb] at h1; exact not_lt_bot h1
    have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
    have hb_top : b ≠ ⊤ := by
      intro hb
      rw [hb, ha_coe, ← EReal.coe_add] at h2
      exact not_top_lt h2
    have hb_coe : b = (b.toReal : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
    rw [ha_coe, hb_coe, EReal.coe_lt_coe_iff] at h1
    rw [ha_coe, hb_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
    exact ⟨hb_bot, hb_top, h1, h2⟩
  · rintro ⟨hb_bot, hb_top, h1, h2⟩
    have ha_coe : a = (a.toReal : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
    have hb_coe : b = (b.toReal : EReal) := (EReal.coe_toReal hb_top hb_bot).symm
    rw [ha_coe, hb_coe, ← EReal.coe_add]
    exact ⟨EReal.coe_lt_coe_iff.2 h1, EReal.coe_lt_coe_iff.2 h2⟩

/-- Exact equivalence between `SatisfiesSubdiffKLOn` and the `ℝ≥0∞` lazy-slope inequality
`1 ≤ ENNReal.ofReal (deriv φ ((F z).toReal - c_star)) * lazySlope F z`. -/
theorem satisfiesSubdiffKLOn_iff_lazySlope {F : E → EReal} {U : Set E} {c_star η : ℝ}
    {φ : ℝ → ℝ} :
    SatisfiesSubdiffKLOn F U c_star η φ ↔
      TauCeti.IsDesingularizingOn η φ ∧
        ∀ z ∈ U, F z ≠ ⊥ → F z ≠ ⊤ → (F z).toReal ∈ Ioo c_star (c_star + η) →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((F z).toReal - c_star)) * lazySlope F z := by
  rw [satisfiesSubdiffKLOn_iff]
  refine and_congr_right fun hφ ↦ forall₂_congr fun z _ ↦ forall₃_congr fun _ _ hval ↦ ?_
  have hs : (F z).toReal - c_star ∈ Ioo 0 η := ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  exact (one_le_ofReal_mul_lazySlope_iff (hφ.deriv_pos hs)).symm

/-- A functional `F : E → EReal` has the *Kurdyka–Łojasiewicz (KL) property at `z_bar`* if
`F z_bar` is finite and there exist a positive horizon `υ > 0`, a neighborhood `U ∈ 𝓝 z_bar`, and
a concave desingularizing function `φ : ℝ → ℝ` with `ContDiffOn ℝ 1 φ (Ioo 0 υ)` such that
`1 ≤ ENNReal.ofReal (deriv φ ((F z).toReal - (F z_bar).toReal)) * lazySlope F z` for every
`z ∈ U` satisfying `F z_bar < F z < F z_bar + υ`. -/
def HasKLPropertyAt (F : E → EReal) (z_bar : E) : Prop :=
  F z_bar ≠ ⊥ ∧ F z_bar ≠ ⊤ ∧
    ∃ υ > (0 : ℝ), ∃ U ∈ 𝓝 z_bar, ∃ φ : ℝ → ℝ,
      TauCeti.IsDesingularizingOn υ φ ∧ ContDiffOn ℝ 1 φ (Ioo 0 υ) ∧
        ∀ z ∈ U, F z_bar < F z → F z < F z_bar + (υ : EReal) →
          (1 : ℝ≥0∞) ≤
            ENNReal.ofReal (deriv φ ((F z).toReal - (F z_bar).toReal)) * lazySlope F z

/-- Definitional unfolding of `HasKLPropertyAt`. -/
theorem hasKLPropertyAt_def (F : E → EReal) (z_bar : E) :
    HasKLPropertyAt F z_bar =
      (F z_bar ≠ ⊥ ∧ F z_bar ≠ ⊤ ∧
        ∃ υ > (0 : ℝ), ∃ U ∈ 𝓝 z_bar, ∃ φ : ℝ → ℝ,
          TauCeti.IsDesingularizingOn υ φ ∧ ContDiffOn ℝ 1 φ (Ioo 0 υ) ∧
            ∀ z ∈ U, F z_bar < F z → F z < F z_bar + (υ : EReal) →
              (1 : ℝ≥0∞) ≤
                ENNReal.ofReal (deriv φ ((F z).toReal - (F z_bar).toReal)) * lazySlope F z) := rfl

@[simp, grind =]
theorem hasKLPropertyAt_iff {F : E → EReal} {z_bar : E} :
    HasKLPropertyAt F z_bar ↔
      F z_bar ≠ ⊥ ∧ F z_bar ≠ ⊤ ∧
        ∃ υ > (0 : ℝ), ∃ U ∈ 𝓝 z_bar, ∃ φ : ℝ → ℝ,
          TauCeti.IsDesingularizingOn υ φ ∧ ContDiffOn ℝ 1 φ (Ioo 0 υ) ∧
            ∀ z ∈ U, F z_bar < F z → F z < F z_bar + (υ : EReal) →
              (1 : ℝ≥0∞) ≤
                ENNReal.ofReal (deriv φ ((F z).toReal - (F z_bar).toReal)) * lazySlope F z :=
  Iff.rfl

/-- Exact equivalence between `HasKLPropertyAt` and `HasLocalSubdiffKLAt` on any real normed space
(using `contDiffOn_one_of_isDesingularizingOn` to supply `C¹` regularity on `(0, υ)`). -/
theorem hasKLPropertyAt_iff_hasLocalSubdiffKLAt {F : E → EReal} {z_bar : E} :
    HasKLPropertyAt F z_bar ↔ HasLocalSubdiffKLAt F z_bar := by
  rw [hasKLPropertyAt_iff, hasLocalSubdiffKLAt_iff]
  refine and_congr_right fun hbot₀ ↦ and_congr_right fun htop₀ ↦ ?_
  constructor
  · rintro ⟨υ, _, U, hU, φ, hφ, _, hineq⟩
    refine ⟨U, hU, υ, φ, satisfiesSubdiffKLOn_iff_lazySlope.2 ⟨hφ, fun z hz hbot htop hval ↦ ?_⟩⟩
    obtain ⟨hlt, hgt⟩ := (ereal_lt_add_iff_toReal_mem_Ioo hbot₀ htop₀).2 ⟨hbot, htop, hval⟩
    exact hineq z hz hlt hgt
  · rintro ⟨U, hU, υ, φ, hsat⟩
    obtain ⟨hφ, hineq⟩ := satisfiesSubdiffKLOn_iff_lazySlope.1 hsat
    refine ⟨υ, hφ.eta_pos, U, hU, φ, hφ, contDiffOn_one_of_isDesingularizingOn hφ,
      fun z hz hlt hgt ↦ ?_⟩
    obtain ⟨hbot, htop, hval⟩ := (ereal_lt_add_iff_toReal_mem_Ioo hbot₀ htop₀).1 ⟨hlt, hgt⟩
    exact hineq z hz hbot htop hval

/-- An extended-real functional `F : E → EReal` is a *KL function* if it satisfies
`HasKLPropertyAt F z` at every point `z ∈ effectiveDomain F`. -/
def IsKLFunction (F : E → EReal) : Prop :=
  ∀ z ∈ effectiveDomain F, HasKLPropertyAt F z

/-- Definitional unfolding of `IsKLFunction`. -/
theorem isKLFunction_def (F : E → EReal) :
    IsKLFunction F = (∀ z ∈ effectiveDomain F, HasKLPropertyAt F z) := rfl

@[simp, grind =]
theorem isKLFunction_iff {F : E → EReal} :
    IsKLFunction F ↔ ∀ z ∈ effectiveDomain F, HasKLPropertyAt F z := Iff.rfl

/-- Every `IsKLFunction F` satisfies `IsSubdiffKLFun F`. -/
theorem IsKLFunction.isSubdiffKLFun {F : E → EReal} (h : IsKLFunction F) :
    IsSubdiffKLFun F := by
  rw [isSubdiffKLFun_iff]
  intro z ⟨ξ, hξ⟩
  exact hasKLPropertyAt_iff_hasLocalSubdiffKLAt.1
    (h z (mem_effectiveDomain_of_mem_limitingSubdiff hξ))

/-- For any functional `F` that never takes `⊥`, `IsKLFunction F` (KL at every point of
`effectiveDomain F`) is equivalent to `IsSubdiffKLFun F` (KL at every point with nonempty
`limitingSubdiff`), since nonstationary finite points satisfy KL automatically. -/
theorem isKLFunction_iff_isSubdiffKLFun {F : E → EReal} (hbot : ∀ z, F z ≠ ⊥) :
    IsKLFunction F ↔ IsSubdiffKLFun F := by
  refine ⟨IsKLFunction.isSubdiffKLFun, fun h z hz_dom ↦ ?_⟩
  rw [hasKLPropertyAt_iff_hasLocalSubdiffKLAt]
  by_cases hne : (limitingSubdiff F z).Nonempty
  · exact isSubdiffKLFun_iff.1 h z hne
  · have h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff F z := fun hmem ↦ hne ⟨0, hmem⟩
    exact hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff (hbot z) hz_dom h0

/-- **Smooth desingularized derivative reformulation**: for a `C¹` function `g : E → ℝ` at `z` and
a desingularizing function `φ` on `[0, υ)` with `g z ∈ Ioo 0 υ`, the lazy-slope KL bound for
`w ↦ (g w : EReal)` at level `0` is equivalent to `1 ≤ ‖fderiv ℝ (φ ∘ g) z‖`. -/
theorem one_le_norm_fderiv_comp_iff_lazySlope {g : E → ℝ} {φ : ℝ → ℝ} {υ : ℝ} {z : E}
    (hg : ContDiffAt ℝ 1 g z) (hφ : TauCeti.IsDesingularizingOn υ φ) (hgz : g z ∈ Ioo 0 υ) :
    1 ≤ ‖fderiv ℝ (φ ∘ g) z‖ ↔
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ (g z)) * lazySlope (fun w ↦ (g w : EReal)) z := by
  have hsub := limitingSubdiff_coe_eq_singleton_of_contDiffAt hg
  have hd_pos : 0 < deriv φ (g z) := hφ.deriv_pos hgz
  have hfderiv_comp : fderiv ℝ (φ ∘ g) z = deriv φ (g z) • fderiv ℝ g z := by
    have hg_fd : HasFDerivAt g (fderiv ℝ g z) z :=
      (hg.differentiableAt one_ne_zero).hasFDerivAt
    have hφ_hd : HasDerivAt φ (deriv φ (g z)) (g z) :=
      (hφ.differentiableAt hgz).hasDerivAt
    exact (hφ_hd.comp_hasFDerivAt z hg_fd).fderiv
  rw [one_le_ofReal_mul_lazySlope_iff hd_pos, hsub, hfderiv_comp, norm_smul,
    Real.norm_of_nonneg hd_pos.le]
  simp

/-- **Uniformized Kurdyka–Łojasiewicz property**: if `X ⊆ E` is nonempty and compact, `F` takes a
constant finite value `c_star` on `X`, and `F` satisfies `HasKLPropertyAt` at every point of `X`,
then there exist `μ > 0`, `υ > 0`, and a desingularizing function `φ` with
`ContDiffOn ℝ 1 φ (Ioo 0 υ)` such that `SatisfiesSubdiffKLOn` and the lazy-slope KL inequality hold
uniformly on `{z | Metric.infDist z X < μ ∧ c_star < (F z).toReal < c_star + υ}`. -/
theorem uniformized_kl_property {F : E → EReal} {X : Set E} {c_star : ℝ}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hconst : ∀ x ∈ X, F x = (c_star : EReal))
    (hkl : ∀ x ∈ X, HasKLPropertyAt F x) :
    ∃ μ > (0 : ℝ), ∃ υ > (0 : ℝ), ∃ φ : ℝ → ℝ,
      TauCeti.IsDesingularizingOn υ φ ∧ ContDiffOn ℝ 1 φ (Ioo 0 υ) ∧
        SatisfiesSubdiffKLOn F {z : E | Metric.infDist z X < μ} c_star υ φ ∧
        ∀ z : E, Metric.infDist z X < μ → F z ≠ ⊥ → F z ≠ ⊤ →
          c_star < (F z).toReal → (F z).toReal < c_star + υ →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((F z).toReal - c_star)) * lazySlope F z := by
  have hkl_loc : ∀ x ∈ X, HasLocalSubdiffKLAt F x := fun x hx ↦
    hasKLPropertyAt_iff_hasLocalSubdiffKLAt.1 (hkl x hx)
  obtain ⟨μ, hμ, υ, φ, hsat⟩ :=
    exists_uniform_subdiffKL_of_isCompact hX_comp hX_ne hconst hkl_loc
  obtain ⟨hφ, hsl⟩ := satisfiesSubdiffKLOn_iff_lazySlope.1 hsat
  exact ⟨μ, hμ, υ, hφ.eta_pos, φ, hφ, contDiffOn_one_of_isDesingularizingOn hφ, hsat,
    fun z hz hbot htop hlt hgt ↦ hsl z hz hbot htop ⟨hlt, hgt⟩⟩

/-- Extended-real level-strip formulation of `uniformized_kl_property` over
`{z | Metric.infDist z X < μ ∧ (c_star : EReal) < F z < (c_star : EReal) + (υ : EReal)}`. -/
theorem uniformized_kl_property_ereal {F : E → EReal} {X : Set E} {c_star : ℝ}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hconst : ∀ x ∈ X, F x = (c_star : EReal))
    (hkl : ∀ x ∈ X, HasKLPropertyAt F x) :
    ∃ μ > (0 : ℝ), ∃ υ > (0 : ℝ), ∃ φ : ℝ → ℝ,
      TauCeti.IsDesingularizingOn υ φ ∧ ContDiffOn ℝ 1 φ (Ioo 0 υ) ∧
        ∀ z : E, Metric.infDist z X < μ →
          (c_star : EReal) < F z → F z < (c_star : EReal) + (υ : EReal) →
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal (deriv φ ((F z).toReal - c_star)) * lazySlope F z := by
  obtain ⟨μ, hμ, υ, hυ, φ, hφ, hc1, _, hsl⟩ :=
    uniformized_kl_property hX_comp hX_ne hconst hkl
  refine ⟨μ, hμ, υ, hυ, φ, hφ, hc1, fun z hz hlt hgt ↦ ?_⟩
  obtain ⟨hbot, htop, hval⟩ :=
    (ereal_lt_add_iff_toReal_mem_Ioo (EReal.coe_ne_bot c_star) (EReal.coe_ne_top c_star)).1
      ⟨hlt, hgt⟩
  rw [EReal.toReal_coe] at hval
  exact hsl z hz hbot htop hval.1 hval.2

end KLProperty

end Papers.arxiv_2302_07545
