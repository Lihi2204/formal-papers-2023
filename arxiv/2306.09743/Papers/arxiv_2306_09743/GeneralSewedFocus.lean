/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_09743.AnalyticCase
public import Papers.arxiv_2306_09743.ApproachTime
public import Papers.arxiv_2306_09743.InfOrbitsField
public import Papers.arxiv_2306_09743.LocalCentre

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_09743.InfOrbitsDynamics
import Papers.arxiv_2306_09743.ReturnMap

/-!
# General Sewed Focus Classification (`thm:gensewedfocus`)

Formalizes Theorem `thm:gensewedfocus` (`sewedfocusv6.tex:422-481`), classifying every isolated
`C^k_*` (`1 ≤ k ≤ ∞` or `k = ω`) sewed focus into three mutually exclusive regimes:
(a) stable or unstable sewed focus (`χ(x) < 0` or `χ(x) > 0` for all `x ≠ 0` locally),
(b) local sewed centre (`IsLocalSewedCentre`, `χ ≡ 0` locally), or
(c) sewed centre-focus (`IsSewedCentreFocus`, `χ` has nonzero zeros arbitrarily close to `0`
without vanishing identically near `0`).

Proves that case (c) cannot occur for `C^ω_*` systems (`thm_gensewedfocus_analytic_exclusion`),
verifies `infOrbitsField` is a `C^∞_*` sewed centre-focus (`infOrbitsField_isSewedCentreFocus`),
assembles `thm_gensewedfocus`, and documents issues in the printed Eq. (18) formula
(`sewedfocusv6.tex:449-478`).

## Main declarations

* `IsSewedCentreFocus`: sewed centre-focus predicate (`∃ᶠ x in 𝓝[≠] 0, χ x = 0` and
  `¬ IsLocalSewedCentre F`).
* `returnDiff_eventually_lt_or_gt_of_ne_zero`: local nonvanishing on `𝓝[≠] 0` implies uniform
  punctured sign via continuity, IVT, and Figure 82 reflection symmetry.
* `thm_gensewedfocus_trichotomy`, `thm_gensewedfocus_analytic_exclusion`,
  `infOrbitsField_isSewedCentreFocus`, `thm_gensewedfocus`: complete Theorem `thm:gensewedfocus`.
* `printedInfAboveQPlus`, `printedInfAbove_k2_not_contDiff_one`,
  `printedInfAbove_nonInt_not_zero`, `printedInfAbove_sin2pi_same_sign_near_inv`: counterexamples
  documenting issues in the paper's proof formula Eq. (18) (`sewedfocusv6.tex:449-478`).

## Source correspondence

* Section 4, Theorem `thm:gensewedfocus`, Eq. (17), Eq. (18), and
  Eq. (19) of `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

* For `k = 2`, the term `-x^{2k-2} f'(1/x) = -2π x² cos(2π/x)` in Eq. (18)
  (`sewedfocusv6.tex:449`) fails to be `C¹` at `0` (`printedInfAbove_k2_not_contDiff_one`), and a
  polynomial factor `x^{2k}` does not yield a `C^∞_*` witness for `k = ∞`. Using an exponential
  flatness factor `exp(-1/x²)` in `infOrbitsField` gives a single `C^∞_*` witness valid for all
  `1 ≤ k ≤ ∞`.
* Line 474 claims periodic orbits at `x₀ = 1/n` for all real `n ≥ 4`, whereas non-integer real
  values fail `sin(2π / x₀) = 0` (`printedInfAbove_nonInt_not_zero`). Moreover, with
  `f(x) = sin(2π x)` (`sewedfocusv6.tex:472`), `sin(2π / x)` changes sign from `+` to `-` as `x`
  crosses `1/n` for both even and odd integers `n` (`printedInfAbove_sin2pi_same_sign_near_inv`),
  making odd integers stable as well; replacing `sin(2π x)` with `sin(π x)` restores the stated
  even-stable / odd-unstable alternation (`infOrbitsField`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2306_09743

/-! ### 1. Sewed Centre-Focus Predicate and Trichotomy -/

/-- A planar piecewise field `F` has a sewed centre-focus at `(0, 0)` when its oriented return
difference `χ = returnDiff (orientedField F)` vanishes at nonzero points arbitrarily close to
`0` while `F` is not a local sewed centre. -/
def IsSewedCentreFocus (F : PlanarSwitchedField) : Prop :=
  (∃ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x = 0) ∧ ¬ IsLocalSewedCentre F

/-- Explicit defining formula for `IsSewedCentreFocus`. -/
theorem isSewedCentreFocus_def (F : PlanarSwitchedField) :
    IsSewedCentreFocus F =
      ((∃ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x = 0) ∧
        ¬ IsLocalSewedCentre F) := by rfl

/-- Characterization of frequent occurrence on the punctured neighborhood `𝓝[≠] (0 : ℝ)`. -/
theorem frequently_nhdsNE_zero_iff {P : ℝ → Prop} :
    (∃ᶠ x in 𝓝[≠] (0 : ℝ), P x) ↔
      ∀ δ > 0, ∃ x ∈ Metric.ball (0 : ℝ) δ, x ≠ 0 ∧ P x := by
  rw [Filter.frequently_iff]
  constructor
  · intro h δ hδ
    have hmem : Metric.ball (0 : ℝ) δ ∩ ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin
    obtain ⟨x, hx, hPx⟩ := h hmem
    exact ⟨x, hx.1, mem_compl_singleton_iff.mp hx.2, hPx⟩
  · intro h U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hsub⟩ := hU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨x, hx_ball, hne, hPx⟩ := h δ hδ
    exact ⟨x, hsub ⟨hδ_sub hx_ball, mem_compl_singleton_iff.mpr hne⟩, hPx⟩

/-- `IsSewedCentreFocus` unfolded with explicit `δ`-quantification on `𝓝[≠] 0`. -/
theorem isSewedCentreFocus_iff_frequently_zero_and_ne (F : PlanarSwitchedField) :
    IsSewedCentreFocus F ↔
      (∀ δ > 0, ∃ x ∈ Metric.ball (0 : ℝ) δ, x ≠ 0 ∧ returnDiff (orientedField F) x = 0) ∧
      ¬ IsLocalSewedCentre F := by
  rw [isSewedCentreFocus_def, frequently_nhdsNE_zero_iff]

/-- Time reversal leaves `orientedField F` unchanged whenever `F` is a sewed focus. -/
theorem orientedField_timeReverse_of_isSewedFocus {F : PlanarSwitchedField}
    (hFs : IsSewedFocus F) : orientedField F.timeReverse = orientedField F := by
  rcases hFs with hFf | hFr
  · have htr : IsForwardSewedFocus F.timeReverse.timeReverse := by simpa using hFf
    rw [orientedField_of_isForwardSewedFocus hFf,
      orientedField_of_isForwardSewedFocus_timeReverse htr, F.timeReverse_timeReverse]
  · rw [orientedField_of_isForwardSewedFocus_timeReverse hFr,
      orientedField_of_isForwardSewedFocus hFr]

/-- Time reversal invariance of `IsSewedCentreFocus` for sewed focuses. -/
theorem isSewedCentreFocus_timeReverse_iff {F : PlanarSwitchedField} (hFs : IsSewedFocus F) :
    IsSewedCentreFocus F.timeReverse ↔ IsSewedCentreFocus F := by
  simp only [isSewedCentreFocus_def, orientedField_timeReverse_of_isSewedFocus hFs,
    isLocalSewedCentre_timeReverse_iff]

/-- For a `C¹_*` forward sewed focus, if `χ(x) ≠ 0` on a punctured neighborhood of `0`, then `χ`
has a uniform strict sign (`< 0` or `> 0`) on a punctured neighborhood of `0`. -/
theorem returnDiff_eventually_lt_or_gt_of_ne_zero {F : PlanarSwitchedField}
    (hFm : IsCkStarNearOrigin 1 F) (hFf : IsForwardSewedFocus F)
    (hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff F x ≠ 0) :
    (∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff F x < 0) ∨
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff F x) := by
  obtain ⟨r₀, δ₀, hδ₀, hδ₀_r₀, _, _, _, _, _, _, _, _, _, _, _, hchi_cont, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm hFf zero_lt_one
  have hr₀ : 0 < r₀ := hδ₀.trans_le hδ₀_r₀
  have hne_ev : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → returnDiff F x ≠ 0 :=
    eventually_nhdsWithin_iff.mp hne
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hne_ev.and (Ioo_mem_nhds (neg_lt_zero.mpr hr₀) hr₀))
  have hpos_ne : ∀ x ∈ Ioo 0 δ₁, returnDiff F x ≠ 0 := fun x hx ↦
    (hδ₁_sub (by simpa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2)).1
      hx.1.ne'
  have hpos_cont : ContinuousOn (returnDiff F) (Ioo 0 δ₁) :=
    hchi_cont.mono fun x hx ↦
      ⟨(neg_lt_zero.mpr hr₀).trans hx.1,
        (hδ₁_sub (by simpa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2)).2.2⟩
  let x₁ := δ₁ / 2
  have hx₁ : x₁ ∈ Ioo 0 δ₁ := ⟨half_pos hδ₁_pos, half_lt_self hδ₁_pos⟩
  have hsymm := exists_returnDiff_sign_symm hFm hFf
  rcases lt_or_gt_of_ne (hpos_ne x₁ hx₁) with hlt | hgt
  · left
    have hpos_neg : ∀ x ∈ Ioo 0 δ₁, returnDiff F x < 0 := fun x hx ↦ by
      by_contra hge
      push Not at hge
      rcases le_total x x₁ with hle | hle
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hle
          (hpos_cont.mono (Icc_subset_Ioo hx.1 hx₁.2)) ⟨hlt.le, hge⟩
        exact hpos_ne w ⟨hx.1.trans_le hw.1, hw.2.trans_lt hx₁.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hle
          (hpos_cont.mono (Icc_subset_Ioo hx₁.1 hx.2)) ⟨hlt.le, hge⟩
        exact hpos_ne w ⟨hx₁.1.trans_le hw.1, hw.2.trans_lt hx.2⟩ hw0
    obtain ⟨δ₂, hδ₂, hneg_neg⟩ := hsymm.2.1.mpr ⟨δ₁, hδ₁_pos, hpos_neg⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₁_pos),
      self_mem_nhdsWithin] with x hx hnx
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hnx) with hxn | hxp
    · exact hneg_neg x ⟨hx.1, hxn⟩
    · exact hpos_neg x ⟨hxp, hx.2⟩
  · right
    have hpos_pos : ∀ x ∈ Ioo 0 δ₁, 0 < returnDiff F x := fun x hx ↦ by
      by_contra hle
      push Not at hle
      rcases le_total x x₁ with hle' | hle'
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hle'
          (hpos_cont.mono (Icc_subset_Ioo hx.1 hx₁.2)) ⟨hle, hgt.le⟩
        exact hpos_ne w ⟨hx.1.trans_le hw.1, hw.2.trans_lt hx₁.2⟩ hw0
      · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hle'
          (hpos_cont.mono (Icc_subset_Ioo hx₁.1 hx.2)) ⟨hle, hgt.le⟩
        exact hpos_ne w ⟨hx₁.1.trans_le hw.1, hw.2.trans_lt hx.2⟩ hw0
    obtain ⟨δ₂, hδ₂, hneg_pos⟩ := hsymm.1.mpr ⟨δ₁, hδ₁_pos, hpos_pos⟩
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₁_pos),
      self_mem_nhdsWithin] with x hx hnx
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hnx) with hxn | hxp
    · exact hneg_pos x ⟨hx.1, hxn⟩
    · exact hpos_pos x ⟨hxp, hx.2⟩

/-- **Theorem `thm:gensewedfocus` (trichotomy)**: every `C^k_*` (`1 ≤ k ≤ ∞` or `k = ω`) sewed
focus `F` is an isolated type 3 singularity and satisfies **exactly one** of:
(a) a stable or unstable sewed focus (`χ(x) < 0` or `χ(x) > 0` for all `x ≠ 0` locally),
(b) a local sewed centre (`IsLocalSewedCentre F`, equivalently `χ ≡ 0` locally), or
(c) a sewed centre-focus (`IsSewedCentreFocus F`). -/
theorem thm_gensewedfocus_trichotomy {F : PlanarSwitchedField} {k : ℕ∞ω} (hk : 1 ≤ k)
    (hFk : IsCkStarNearOrigin k F) (hFs : IsSewedFocus F) :
    IsIsolatedType3Origin F ∧
    (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
        (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∨
      IsLocalSewedCentre F ∨
      IsSewedCentreFocus F) ∧
    (¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
        (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsLocalSewedCentre F)) ∧
    (¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
        (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsSewedCentreFocus F)) ∧
    (¬ (IsLocalSewedCentre F ∧ IsSewedCentreFocus F)) := by
  have hG_cd : IsCkStarNearOrigin 1 (orientedField F) :=
    (isCkStarNearOrigin_orientedField hFk).of_le hk
  have hG_sf : IsForwardSewedFocus (orientedField F) := isForwardSewedFocus_orientedField hFs
  have hcen_iff : IsLocalSewedCentre F ↔ ∀ᶠ x in 𝓝 (0 : ℝ), returnDiff (orientedField F) x = 0 := by
    have h1 : IsLocalSewedCentre (orientedField F) ↔ IsLocalSewedCentre F := by
      classical
      rw [orientedField_def]
      split_ifs
      · rfl
      · exact isLocalSewedCentre_timeReverse_iff
    rw [← h1]
    exact isLocalSewedCentre_iff_eventually_returnDiff_zero hG_cd hG_sf
  have hnot_ab : ¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsLocalSewedCentre F) := by
    rintro ⟨hsign, hcen⟩
    have hz : ∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x = 0 :=
      nhdsWithin_le_nhds (hcen_iff.mp hcen)
    rcases hsign with hneg | hpos
    · obtain ⟨x, hx1, hx2⟩ := (hneg.and hz).exists
      linarith
    · obtain ⟨x, hx1, hx2⟩ := (hpos.and hz).exists
      linarith
  have hnot_ac : ¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsSewedCentreFocus F) := by
    rintro ⟨hsign, hcf⟩
    have hne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x ≠ 0 := by
      rcases hsign with hneg | hpos
      · exact hneg.mono fun _ h ↦ h.ne
      · exact hpos.mono fun _ h ↦ h.ne'
    exact (not_frequently.mpr hne) hcf.1
  have hnot_bc : ¬ (IsLocalSewedCentre F ∧ IsSewedCentreFocus F) := fun ⟨hb, hc⟩ ↦ hc.2 hb
  refine ⟨hFs.isIsolatedType3Origin, ?_, hnot_ab, hnot_ac, hnot_bc⟩
  by_cases hfreq : ∃ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x = 0
  · by_cases hcen : IsLocalSewedCentre F
    · exact Or.inr (Or.inl hcen)
    · exact Or.inr (Or.inr ⟨hfreq, hcen⟩)
  · rw [not_frequently] at hfreq
    exact Or.inl (returnDiff_eventually_lt_or_gt_of_ne_zero hG_cd hG_sf hfreq)

/-- **Theorem `thm:gensewedfocus` (analytic exclusion)**: a `C^ω_*` sewed focus cannot be a
sewed centre-focus. -/
theorem thm_gensewedfocus_analytic_exclusion {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFs : IsSewedFocus F) :
    ¬ IsSewedCentreFocus F := by
  intro ⟨hfreq, hnot_cen⟩
  have hGo : IsComegaStarNearOrigin (orientedField F) := by
    classical
    rw [orientedField_def]
    split_ifs
    · exact hFo
    · exact isCkStarNearOrigin_omega_iff.mp (isCkStarNearOrigin_omega_iff.mpr hFo).timeReverse
  have hGf : IsForwardSewedFocus (orientedField F) := isForwardSewedFocus_orientedField hFs
  have hchi_an : AnalyticAt ℝ (returnDiff (orientedField F)) 0 :=
    analyticAt_returnDiff_zero hGo hGf
  have hz : ∀ᶠ x in 𝓝 (0 : ℝ), returnDiff (orientedField F) x = 0 :=
    hchi_an.frequently_zero_iff_eventually_zero.mp hfreq
  have hcen_G : IsLocalSewedCentre (orientedField F) :=
    isLocalSewedCentre_of_returnDiff_eventually_zero
      ((isCkStarNearOrigin_omega_iff.mpr hGo).of_le (by simp)) hGf hz
  have hcen_F : IsLocalSewedCentre F := by
    classical
    rw [orientedField_def] at hcen_G
    split_ifs at hcen_G
    · exact hcen_G
    · exact isLocalSewedCentre_timeReverse_iff.mp hcen_G
  exact hnot_cen hcen_F

/-! ### 2. `infOrbitsField` Sewed Centre-Focus Verification & Unified `thm_gensewedfocus` -/

/-- `infOrbitsField` is a sewed centre-focus (`IsSewedCentreFocus infOrbitsField`). -/
theorem infOrbitsField_isSewedCentreFocus : IsSewedCentreFocus infOrbitsField := by
  have hFf : IsForwardSewedFocus infOrbitsField :=
    infOrbitsField_isForwardSewedFocusStrong.isForwardSewedFocus
  have hFm1 : IsCkStarNearOrigin 1 infOrbitsField :=
    (infOrbitsField_isCkStarNearSigma.of_le (by simp)).isCkStarNearOrigin
  rw [isSewedCentreFocus_iff_frequently_zero_and_ne]
  refine ⟨fun δ hδ ↦ ?_, fun hcen ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hx_ball : (1 / ((N + 1 : ℕ) : ℝ)) ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
      simpa using hN
    refine ⟨1 / ((N + 1 : ℕ) : ℝ), hx_ball, by positivity, ?_⟩
    rw [orientedField_of_isForwardSewedFocus hFf]
    exact (infOrbitsField_periodic_at_inv_nat (by omega)).2.1
  · have hev := (isLocalSewedCentre_iff_eventually_returnDiff_zero hFm1 hFf).mp hcen
    obtain ⟨δ, hδ, hzero⟩ := Metric.mem_nhds_iff.mp hev
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let x : ℝ := 1 / ((N : ℝ) + 3 / 2)
    have hx_pos : 0 < x := by positivity
    have hx_ball : -x ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hx_pos]
      have hle : x < 1 / ((N : ℝ) + 1) := by
        dsimp [x]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hN' : 1 / ((N : ℝ) + 1) < δ := by simpa using hN
      exact hle.trans hN'
    have hchi0 : returnDiff infOrbitsField (-x) = 0 := hzero hx_ball
    have hsin0 : Real.sin (Real.pi / x) = 0 :=
      (infOrbitsField_returnDiff_neg_sign hx_pos).2.1.mp hchi0
    have harg : Real.pi / x = Real.pi / 2 + ((N + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [x]; push_cast; field_simp; ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one] at hsin0
    exact (pow_ne_zero (N + 1) (by norm_num : (-1 : ℝ) ≠ 0)) hsin0

/-- **Theorem `thm:gensewedfocus`** (`sewedfocusv6.tex:422-430`):
1. Every `C^k_*` (`1 ≤ k ≤ ∞` or `k = ω`) sewed focus is an isolated type 3 singularity satisfying
   strictly one of (a) uniform punctured sign of `χ` (stable or unstable sewed focus),
   (b) `IsLocalSewedCentre`, or (c) `IsSewedCentreFocus`.
2. When `k = ω` (`IsComegaStarNearOrigin`), case (c) cannot occur.
3. For every `k : ℕ∞` with `1 ≤ k`, all three cases occur among `C^k_*` isolated sewed focuses
   (`stableAnalyticFocusField`, `harmonicSewedFocusField`, and `infOrbitsField`). -/
theorem thm_gensewedfocus :
    (∀ {F : PlanarSwitchedField} {k : ℕ∞ω}, 1 ≤ k →
      IsCkStarNearOrigin k F → IsSewedFocus F →
      IsIsolatedType3Origin F ∧
      (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
          (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∨
        IsLocalSewedCentre F ∨
        IsSewedCentreFocus F) ∧
      (¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
          (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsLocalSewedCentre F)) ∧
      (¬ (((∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0) ∨
          (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < returnDiff (orientedField F) x)) ∧ IsSewedCentreFocus F)) ∧
      (¬ (IsLocalSewedCentre F ∧ IsSewedCentreFocus F))) ∧
    (∀ {F : PlanarSwitchedField},
      IsComegaStarNearOrigin F → IsSewedFocus F → ¬ IsSewedCentreFocus F) ∧
    (∀ k : ℕ∞, 1 ≤ k →
      (∃ F : PlanarSwitchedField, IsCkStarNearOrigin (k : ℕ∞ω) F ∧ IsSewedFocus F ∧
        IsIsolatedType3Origin F ∧
        (∀ᶠ x in 𝓝[≠] (0 : ℝ), returnDiff (orientedField F) x < 0)) ∧
      (∃ F : PlanarSwitchedField, IsCkStarNearOrigin (k : ℕ∞ω) F ∧ IsSewedFocus F ∧
        IsIsolatedType3Origin F ∧ IsLocalSewedCentre F) ∧
      (∃ F : PlanarSwitchedField, IsCkStarNearOrigin (k : ℕ∞ω) F ∧ IsSewedFocus F ∧
        IsIsolatedType3Origin F ∧ IsSewedCentreFocus F)) := by
  refine ⟨fun {_ _} hk hFk hFs ↦ thm_gensewedfocus_trichotomy hk hFk hFs,
    fun {_} hFo hFs ↦ thm_gensewedfocus_analytic_exclusion hFo hFs, fun k _ ↦ ?_⟩
  have hk_top : (k : ℕ∞ω) ≤ ⊤ := le_top
  refine ⟨?_, ?_, ?_⟩
  · have hFm := (isCkStarNearOrigin_omega_iff.mpr
      stableAnalyticFocusField_isComegaStarNearOrigin).of_le hk_top
    have hFs := stableAnalyticFocusField_isSewedFocusStrong.isSewedFocus
    have hFf : IsForwardSewedFocus stableAnalyticFocusField := by
      rcases stableAnalyticFocusField_isSewedFocusStrong with h | h
      · exact h.isForwardSewedFocus
      · exfalso
        have h1 := h.1
        simp only [PlanarSwitchedField.timeReverse_pPlus, stableAnalyticFocusField_pPlus] at h1
        linarith
    have hchi_neg : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
        returnDiff (orientedField stableAnalyticFocusField) x < 0 := by
      rw [orientedField_of_isForwardSewedFocus hFf]
      obtain ⟨δ, hδ, hpos_neg⟩ := (exists_returnDiff_sign_symm
        ((isCkStarNearOrigin_omega_iff.mpr
          stableAnalyticFocusField_isComegaStarNearOrigin).of_le (by simp)) hFf).2.1.mp
        ⟨1 / 4, by norm_num, stableAnalyticFocusField_returnDiff_neg⟩
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0) hδ),
        self_mem_nhdsWithin] with x hx hne
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hne) with hxn | hxp
      · exact stableAnalyticFocusField_returnDiff_neg x ⟨hx.1, hxn⟩
      · exact hpos_neg x ⟨hxp, hx.2⟩
    exact ⟨stableAnalyticFocusField, hFm, hFs, hFs.isIsolatedType3Origin, hchi_neg⟩
  · have hFm := harmonicSewedFocusField_witness.1.isCkStarNearOrigin.of_le hk_top
    have hFs := harmonicSewedFocusField_witness.2.1.isSewedFocus
    exact ⟨harmonicSewedFocusField, hFm, hFs, hFs.isIsolatedType3Origin,
      harmonicSewedFocus_isLocalSewedCentre.2.2.2⟩
  · have hk_inf : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast (le_top : k ≤ ⊤)
    have hFm := (infOrbitsField_isCkStarNearSigma.isCkStarNearOrigin).of_le hk_inf
    have hFs := infOrbitsField_isSewedFocusStrong.isSewedFocus
    exact ⟨infOrbitsField, hFm, hFs, hFs.isIsolatedType3Origin, infOrbitsField_isSewedCentreFocus⟩

/-! ### 3. Formalization-Note Witnesses for Eq. (18) (`sewedfocusv6.tex:449-478`) -/

/-- Literal `Q⁺(x, 0)` component of Eq. (18) (`sewedfocusv6.tex:449`) for
`f(x) = sin(2π x)` with value `0` at `x = 0`. -/
noncomputable def printedInfAboveQPlus (k : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0
  else -2 * x + 2 * (k : ℝ) * x ^ (2 * k - 1) * Real.sin (2 * Real.pi / x) -
    x ^ (2 * k - 2) * (2 * Real.pi * Real.cos (2 * Real.pi / x))

/-- Explicit defining formula for `printedInfAboveQPlus`. -/
theorem printedInfAboveQPlus_def (k : ℕ) (x : ℝ) :
    printedInfAboveQPlus k x =
      if x = 0 then 0
      else -2 * x + 2 * (k : ℝ) * x ^ (2 * k - 1) * Real.sin (2 * Real.pi / x) -
        x ^ (2 * k - 2) * (2 * Real.pi * Real.cos (2 * Real.pi / x)) := by rfl

private lemma deriv_printedInfAboveQPlus_k2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (printedInfAboveQPlus 2)
      (-2 + 12 * x ^ 2 * Real.sin (2 * Real.pi / x) -
        12 * Real.pi * x * Real.cos (2 * Real.pi / x) -
        4 * Real.pi ^ 2 * Real.sin (2 * Real.pi / x)) x := by
  have hev : printedInfAboveQPlus 2 =ᶠ[𝓝 x] fun y : ℝ ↦
      -2 * y + 4 * y ^ 3 * Real.sin (2 * Real.pi / y) -
        2 * Real.pi * y ^ 2 * Real.cos (2 * Real.pi / y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [printedInfAboveQPlus_def, hy, ↓reduceIte]
    norm_num
    ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have hd_arg : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi / y) (-(2 * Real.pi) / x ^ 2) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hx).const_mul (2 * Real.pi)
  have hd2 := ((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).fun_mul hd_arg.sin
  have hd3 := ((hasDerivAt_pow 2 x).const_mul (2 * Real.pi)).fun_mul hd_arg.cos
  have hsum := ((hd1.fun_add hd2).fun_sub hd3).congr_of_eventuallyEq hev
  refine hsum.congr_deriv ?_
  field_simp [hx]
  ring

/-- For `k = 2`, the printed `Q⁺` formula Eq. (18) (`sewedfocusv6.tex:449`) with
`f(x) = sin(2π x)` fails to be `C¹` at `0` because `deriv (printedInfAboveQPlus 2)` oscillates
between `-2` (along `1 / m`) and `-2 - 4π²` (along `1 / (m + 1/4)`). -/
theorem printedInfAbove_k2_not_contDiff_one :
    ¬ ContDiffAt ℝ 1 (printedInfAboveQPlus 2) 0 := by
  intro hc
  obtain ⟨U, hU, hcU⟩ := hc.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hcont : ContinuousAt (deriv (printedInfAboveQPlus 2)) 0 := by
    have hu : ContDiffOn ℝ 0 (deriv (printedInfAboveQPlus 2)) (ball (0 : ℝ) δ) := by
      simpa using (hcU.mono hδ_sub).deriv_of_isOpen isOpen_ball (m := 0) (by simp)
    exact (contDiffOn_zero.mp hu).continuousAt (Metric.ball_mem_nhds 0 hδ)
  let seq₁ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let seq₂ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 5 / 4)
  have ht1 : Tendsto seq₁ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 : Tendsto seq₂ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim1 : Tendsto (fun m : ℕ ↦ deriv (printedInfAboveQPlus 2) (seq₁ m)) atTop
      (𝓝 (deriv (printedInfAboveQPlus 2) 0)) := hcont.tendsto.comp ht1
  have hlim2 : Tendsto (fun m : ℕ ↦ deriv (printedInfAboveQPlus 2) (seq₂ m)) atTop
      (𝓝 (deriv (printedInfAboveQPlus 2) 0)) := hcont.tendsto.comp ht2
  have hval1 : ∀ m : ℕ, deriv (printedInfAboveQPlus 2) (seq₁ m) =
      -2 - 12 * Real.pi * seq₁ m := fun m ↦ by
    have hne : seq₁ m ≠ 0 := by dsimp [seq₁]; positivity
    rw [(deriv_printedInfAboveQPlus_k2 hne).deriv]
    have harg : 2 * Real.pi / seq₁ m = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [seq₁]; push_cast; field_simp
    have hsin : Real.sin (2 * Real.pi / seq₁ m) = 0 := by
      rw [harg]; exact Real.sin_nat_mul_pi _
    have hcos : Real.cos (2 * Real.pi / seq₁ m) = 1 := by
      rw [harg, Real.cos_nat_mul_pi, Even.neg_one_pow (by exact ⟨m + 1, by ring⟩)]
    rw [hsin, hcos]
    ring
  have hval2 : ∀ m : ℕ, deriv (printedInfAboveQPlus 2) (seq₂ m) =
      -2 + 12 * seq₂ m ^ 2 - 4 * Real.pi ^ 2 := fun m ↦ by
    have hne : seq₂ m ≠ 0 := by dsimp [seq₂]; positivity
    rw [(deriv_printedInfAboveQPlus_k2 hne).deriv]
    have harg : 2 * Real.pi / seq₂ m = (Real.pi / 2) + ((2 * (m + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [seq₂]; push_cast; field_simp; ring
    have hsin : Real.sin (2 * Real.pi / seq₂ m) = 1 := by
      rw [harg, Real.sin_add_nat_mul_pi, Even.neg_one_pow (by exact ⟨m + 1, by ring⟩),
        Real.sin_pi_div_two, mul_one]
    have hcos : Real.cos (2 * Real.pi / seq₂ m) = 0 := by
      rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
      ring
    rw [hsin, hcos]
    ring
  have hL1 : deriv (printedInfAboveQPlus 2) 0 = -2 := by
    have ht : Tendsto (fun m : ℕ ↦ -2 - 12 * Real.pi * seq₁ m) atTop (𝓝 (-2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht1)
    simp_rw [hval1] at hlim1
    exact tendsto_nhds_unique hlim1 ht
  have hL2 : deriv (printedInfAboveQPlus 2) 0 = -2 - 4 * Real.pi ^ 2 := by
    have ht : Tendsto (fun m : ℕ ↦ -2 + 12 * seq₂ m ^ 2 - 4 * Real.pi ^ 2) atTop
        (𝓝 (-2 - 4 * Real.pi ^ 2)) := by
      simpa using (tendsto_const_nhds.add ((ht2.pow 2).const_mul 12)).sub tendsto_const_nhds
    simp_rw [hval2] at hlim2
    exact tendsto_nhds_unique hlim2 ht
  have hpi0 : Real.pi ^ 2 = 0 := by linarith
  exact (pow_ne_zero 2 Real.pi_ne_zero) hpi0

/-- Disproof of the `∀ n ∈ ℝ, n ≥ 4` zero claim at `sewedfocusv6.tex:474` for `f(x) = sin(2π x)`:
at `n = 17 / 4 ≥ 4`, `2 (4/17)^{2k} sin(2π · 17/4) = 2 (4/17)^{2k} > 0 ≠ 0`. -/
theorem printedInfAbove_nonInt_not_zero (k : ℕ) :
    let x₀ : ℝ := 1 / (17 / 4 : ℝ)
    (17 / 4 : ℝ) ≥ 4 ∧
    2 * x₀ ^ (2 * k) * Real.sin (2 * Real.pi / x₀) = 2 * (4 / 17 : ℝ) ^ (2 * k) ∧
    2 * x₀ ^ (2 * k) * Real.sin (2 * Real.pi / x₀) ≠ 0 := by
  intro x₀
  have hx₀ : x₀ = 4 / 17 := by dsimp [x₀]; norm_num
  have harg : 2 * Real.pi / x₀ = Real.pi / 2 + ((8 : ℕ) : ℝ) * Real.pi := by
    rw [hx₀]; push_cast; ring
  have hsin : Real.sin (2 * Real.pi / x₀) = 1 := by
    rw [harg, Real.sin_add_nat_mul_pi, Even.neg_one_pow (by decide), Real.sin_pi_div_two, mul_one]
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [hsin, mul_one, hx₀]
  · rw [hsin, mul_one, hx₀]; positivity

/-- With `f(x) = sin(2π x)` (`sewedfocusv6.tex:472`), `sin(2π / x)` is positive on
`(1/(n+1/2), 1/n)` and negative on `(1/n, 1/(n-1/2))` for **every** integer `n ≥ 1` (both even
and odd), rather than reversing stability orientation at odd integers. -/
theorem printedInfAbove_sin2pi_same_sign_near_inv (n : ℕ) (hn : 1 ≤ n) :
    (∀ x ∈ Ioo (1 / ((n : ℝ) + 1 / 2)) (1 / (n : ℝ)), 0 < Real.sin (2 * Real.pi / x)) ∧
    (∀ x ∈ Ioo (1 / (n : ℝ)) (1 / ((n : ℝ) - 1 / 2)), Real.sin (2 * Real.pi / x) < 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro x hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have h1 : ((2 * n : ℕ) : ℝ) * Real.pi < 2 * Real.pi / x := by
      rw [lt_div_iff₀ hx_pos]
      have hlt := (lt_div_iff₀ hn_pos).mp hx.2
      push_cast
      nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi / x < ((2 * n : ℕ) : ℝ) * Real.pi + Real.pi := by
      rw [div_lt_iff₀ hx_pos]
      have hgt := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1 / 2)).mp hx.1
      push_cast
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi / x -
      ((2 * n : ℕ) : ℝ) * Real.pi) (by linarith)
    have hid : Real.sin (2 * Real.pi / x) =
        (-1 : ℝ) ^ (2 * n) * Real.sin (2 * Real.pi / x - ((2 * n : ℕ) : ℝ) * Real.pi) := by
      simpa [sub_add_cancel] using
        Real.sin_add_nat_mul_pi (2 * Real.pi / x - ((2 * n : ℕ) : ℝ) * Real.pi) (2 * n)
    rw [hid, Even.neg_one_pow (by exact ⟨n, by ring⟩), one_mul]
    exact hsin
  · intro x hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx.1
    have hsub_pos : 0 < (n : ℝ) - 1 / 2 := by linarith
    have h1 : (((2 * n - 1 : ℕ) : ℝ) : ℝ) * Real.pi < 2 * Real.pi / x := by
      have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        have : (2 * n - 1 : ℕ) + 1 = 2 * n := Nat.sub_add_cancel (by omega)
        have h : ((2 * n - 1 : ℕ) : ℝ) + 1 = (2 * n : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast, lt_div_iff₀ hx_pos]
      have hgt := (lt_div_iff₀ hsub_pos).mp hx.2
      nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi / x < (((2 * n - 1 : ℕ) : ℝ) : ℝ) * Real.pi + Real.pi := by
      have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
        have : (2 * n - 1 : ℕ) + 1 = 2 * n := Nat.sub_add_cancel (by omega)
        exact_mod_cast this
      rw [show (((2 * n - 1 : ℕ) : ℝ) : ℝ) * Real.pi + Real.pi =
          (((2 * n - 1 : ℕ) : ℝ) + 1) * Real.pi by ring, hcast, div_lt_iff₀ hx_pos]
      have hlt := (div_lt_iff₀ hn_pos).mp hx.1
      nlinarith [Real.pi_pos]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi / x -
      ((2 * n - 1 : ℕ) : ℝ) * Real.pi) (by linarith)
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    have hid : Real.sin (2 * Real.pi / x) =
        (-1 : ℝ) ^ (2 * n - 1) * Real.sin (2 * Real.pi / x - ((2 * n - 1 : ℕ) : ℝ) * Real.pi) := by
      simpa [sub_add_cancel] using
        Real.sin_add_nat_mul_pi (2 * Real.pi / x - ((2 * n - 1 : ℕ) : ℝ) * Real.pi) (2 * n - 1)
    rw [hid, hodd.neg_one_pow, neg_one_mul]
    linarith

end Papers.arxiv_2306_09743
