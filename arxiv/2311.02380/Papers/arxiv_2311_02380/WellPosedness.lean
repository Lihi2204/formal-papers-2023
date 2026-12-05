module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Herbert Egger and Michael Mandlmayr,
"On implicit interpolation models for nonlinear anisotropic magnetic material behavior",
arXiv:2311.02380 (v1), https://arxiv.org/abs/2311.02380v1.
Original paper copyright (c) 2023 Herbert Egger and Michael Mandlmayr, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2311_02380/README.md.
-/

public import Papers.arxiv_2311_02380.AxisCurves
public import Papers.arxiv_2311_02380.WeightedLp

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Implicit Coenergy Well-Posedness, Variable-Exponent Counterexamples, and Convexity

Formalization of the implicit anisotropic magnetic coenergy contour model, its unique solvability,
continuity, coercivity, symmetry, and principal-axis reproduction for constant positive exponents,
variable-exponent solvability versus smooth non-uniqueness, and contour and functional convexity
results for Egger and Mandlmayr (`arXiv:2311.02380v1`).

## Main declarations

* **Implicit coenergy contour equations**:
  `MagneticAnisotropy.coenergyContourLHS`, `MagneticAnisotropy.coenergyVarContourLHS`,
  `MagneticAnisotropy.coenergyLinftyContourLHS`.
* **Well-posedness and basic properties**:
  `MagneticAnisotropy.strictAntiOn_coenergyContourLHS`,
  `MagneticAnisotropy.continuousOn_coenergyContourLHS`,
  `MagneticAnisotropy.tendsto_coenergyContourLHS_nhdsGT_zero`,
  `MagneticAnisotropy.tendsto_coenergyContourLHS_atTop`,
  `MagneticAnisotropy.existsUnique_pos_coenergyContourLHS_eq_one`,
  `MagneticAnisotropy.implicitCoenergy`,
  `MagneticAnisotropy.implicitCoenergy_pos`,
  `MagneticAnisotropy.coenergyContourLHS_implicitCoenergy`,
  `MagneticAnisotropy.implicitCoenergy_eq_iff`,
  `MagneticAnisotropy.implicitCoenergy_le_iff_coenergyContourLHS_le`,
  `MagneticAnisotropy.implicitCoenergy_le_iff`,
  `MagneticAnisotropy.implicitCoenergy_weightedLpNorm_sq_bounds`,
  `MagneticAnisotropy.exists_norm_sq_bounds_implicitCoenergy`,
  `MagneticAnisotropy.tendsto_implicitCoenergy_zero`,
  `MagneticAnisotropy.tendsto_implicitCoenergy_norm_atTop`,
  `MagneticAnisotropy.tendsto_implicitCoenergy_div_norm_atTop`,
  `MagneticAnisotropy.continuousOn_implicitCoenergy_compl_zero`,
  `MagneticAnisotropy.continuous_implicitCoenergy`,
  `MagneticAnisotropy.implicitCoenergy_neg_fst`,
  `MagneticAnisotropy.implicitCoenergy_neg_snd`,
  `MagneticAnisotropy.implicitCoenergy_neg`,
  `MagneticAnisotropy.implicitCoenergy_planarVec_zero`,
  `MagneticAnisotropy.implicitCoenergy_zero_planarVec`.
* **Variable-exponent uniqueness vs non-uniqueness**:
  `MagneticAnisotropy.existsUnique_pos_coenergyVarContourLHS_of_monotone`,
  `MagneticAnisotropy.exists_smooth_varExponent_multiple_solutions`.
* **Contour and functional convexity**:
  `MagneticAnisotropy.convex_coenergyVarSublevel`,
  `MagneticAnisotropy.convex_coenergyLinftySublevel`,
  `MagneticAnisotropy.coenergyVarContourLHS_planarVec_zero_eq_one_iff`,
  `MagneticAnisotropy.coenergyVarContourLHS_zero_planarVec_eq_one_iff`,
  `MagneticAnisotropy.convex_sublevel_implicitCoenergy`,
  `MagneticAnisotropy.not_convex_levelSet_implicitCoenergy`,
  `MagneticAnisotropy.convexOn_implicitCoenergy_slice_fst`,
  `MagneticAnisotropy.convexOn_implicitCoenergy_slice_snd`,
  `MagneticAnisotropy.implicitCoenergy_eq_axisCoenergy_weightedLpNorm`,
  `MagneticAnisotropy.coenergyPsi`, `MagneticAnisotropy.coenergyPsiInv`,
  `MagneticAnisotropy.coenergyPsiInv_coenergyPsi`,
  `MagneticAnisotropy.coenergyPsi_coenergyPsiInv`,
  `MagneticAnisotropy.implicitCoenergy_eq_coenergyPsiInv`,
  `MagneticAnisotropy.eq_special_pos_exponent_counterexample`,
  `MagneticAnisotropy.convexOn_implicitCoenergy_of_proportional`,
  `MagneticAnisotropy.saturatingBHCurve_proportional_convexOn`.

## Source correspondence

* Section 1 (`\label{eq:3}`, `anisotropic.tex:62–65`): implicit coenergy contour equation and
  reproduction of principal-axis coenergies (`anisotropic.tex:290`).
* Section 2.1 & 2.3 (`\label{ass:1}`, `\label{lem:2}`, `anisotropic.tex:114–129, 298`):
  unique positive solvability, boundary limits, continuity, coercivity, coordinate symmetry, and
  variable-exponent non-uniqueness.
* Section 2.5 (`\label{lem:5}`, `\label{eq:special}`, `anisotropic.tex:177–204`): unlabelled
  contour/axis convexity lemma (`anisotropic.tex:179–181`) and global convexity under proportional
  inverse axis coenergies.

## Formalization notes

* Section 2.5 (`anisotropic.tex:179–181`, `arXiv:2311.02380v1`) states that for
  `1 ≤ n(w_*) ≤ ∞` the implicit coenergy model (`\label{eq:3}`) satisfies items (i)–(ii) of the
  preceding remark, where item (i) refers to exact level sets; for each `s > 0`, the sublevel sets
  `{h : coenergyVarContourLHS b₁ b₂ n h s ≤ 1}` and `{h : coenergyLinftyContourLHS b₁ b₂ h s ≤ 1}`
  are convex (`convex_coenergyVarSublevel`, `convex_coenergyLinftySublevel`), and for constant
  `1 ≤ n` the sublevel sets `{h : implicitCoenergy b₁ b₂ n h ≤ s}` are convex
  (`convex_sublevel_implicitCoenergy`), whereas positive equality level sets
  `{h : implicitCoenergy b₁ b₂ n h = s}` (`s > 0`) are not convex
  (`not_convex_levelSet_implicitCoenergy`).
* In the proof of `\label{lem:5}` (`\label{eq:special}`, `anisotropic.tex:189–197`,
  `arXiv:2311.02380v1`), substituting `ĥ₁(w_*) = λ ĥ₂(w_*)` into
  `|h₁ / ĥ₁(w_*)|^n + |h₂ / ĥ₂(w_*)|^n = 1` yields `(λ^{-n} |h₁|^n + |h₂|^n) / ĥ₂(w_*)^n = 1`
  rather than `(λ^n |h₁|^n + |h₂|^n) / ĥ₂(w_*)^n = 1`, giving the explicit representation
  `w_*(h₁, h₂) = ψ⁻¹(λ^{-n} |h₁|^n + |h₂|^n)` (`implicitCoenergy_eq_coenergyPsiInv`, whereas the
  positive-exponent formula with `λ^n` fails on `eq_special_pos_exponent_counterexample`). The
  convexity conclusion of `\label{lem:5}` holds unchanged
  (`convexOn_implicitCoenergy_of_proportional`).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2311_02380

namespace MagneticAnisotropy

/-! ### 1. Implicit Coenergy Contour Equations -/

section ContourDefs

/-- Left-hand side `(|h 0| / invAxisCoenergy b₁ w) ^ n + (|h 1| / invAxisCoenergy b₂ w) ^ n` of the
constant-exponent implicit coenergy contour equation. -/
noncomputable def coenergyContourLHS (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  (|h 0| / invAxisCoenergy b₁ w) ^ n + (|h 1| / invAxisCoenergy b₂ w) ^ n

/-- Definitional equation for `coenergyContourLHS`. -/
theorem coenergyContourLHS_def (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyContourLHS b₁ b₂ n h w =
      (|h 0| / invAxisCoenergy b₁ w) ^ n + (|h 1| / invAxisCoenergy b₂ w) ^ n := rfl

/-- Evaluation lemma for `coenergyContourLHS`. -/
@[simp, grind =]
theorem coenergyContourLHS_apply (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyContourLHS b₁ b₂ n h w =
      (|h 0| / invAxisCoenergy b₁ w) ^ n + (|h 1| / invAxisCoenergy b₂ w) ^ n := rfl

/-- Left-hand side `coenergyContourLHS b₁ b₂ (n w) h w` of the variable-exponent implicit coenergy
contour equation. -/
noncomputable def coenergyVarContourLHS (b₁ b₂ n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  coenergyContourLHS b₁ b₂ (n w) h w

/-- Definitional equation for `coenergyVarContourLHS`. -/
theorem coenergyVarContourLHS_def (b₁ b₂ n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyVarContourLHS b₁ b₂ n h w = coenergyContourLHS b₁ b₂ (n w) h w := rfl

/-- Evaluation lemma for `coenergyVarContourLHS`. -/
@[simp, grind =]
theorem coenergyVarContourLHS_apply (b₁ b₂ n : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyVarContourLHS b₁ b₂ n h w =
      (|h 0| / invAxisCoenergy b₁ w) ^ n w + (|h 1| / invAxisCoenergy b₂ w) ^ n w := rfl

/-- Left-hand side `max (|h 0| / invAxisCoenergy b₁ w) (|h 1| / invAxisCoenergy b₂ w)` of the
`n = ∞` implicit coenergy contour equation. -/
noncomputable def coenergyLinftyContourLHS (b₁ b₂ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) : ℝ :=
  max (|h 0| / invAxisCoenergy b₁ w) (|h 1| / invAxisCoenergy b₂ w)

/-- Definitional equation for `coenergyLinftyContourLHS`. -/
theorem coenergyLinftyContourLHS_def (b₁ b₂ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyLinftyContourLHS b₁ b₂ h w =
      max (|h 0| / invAxisCoenergy b₁ w) (|h 1| / invAxisCoenergy b₂ w) := rfl

/-- Evaluation lemma for `coenergyLinftyContourLHS`. -/
@[simp, grind =]
theorem coenergyLinftyContourLHS_apply (b₁ b₂ : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    coenergyLinftyContourLHS b₁ b₂ h w =
      max (|h 0| / invAxisCoenergy b₁ w) (|h 1| / invAxisCoenergy b₂ w) := rfl

end ContourDefs

/-! ### 2. Well-Posedness and Basic Properties of the Implicit Coenergy Functional -/

section ContourMonotonicity

private lemma fin2_ne_zero_iff {h : EuclideanSpace ℝ (Fin 2)} :
    h ≠ 0 ↔ h 0 ≠ 0 ∨ h 1 ≠ 0 := by
  conv_lhs => rw [← planarVec_eta h]
  exact planarVec_ne_zero_iff

private lemma antitoneOn_coord_rpow {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {n : ℝ} (hn : 0 < n)
    (a : ℝ) (ha : 0 ≤ a) :
    AntitoneOn (fun w ↦ (a / invAxisCoenergy b w) ^ n) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hle
  have hu₁ : 0 < invAxisCoenergy b w₁ := (invAxisCoenergy_pos_iff hb).2 hw₁
  exact Real.rpow_le_rpow (div_nonneg ha (invAxisCoenergy_nonneg hb w₂))
    (div_le_div_of_nonneg_left ha hu₁
      ((strictMonoOn_invAxisCoenergy hb).monotoneOn hw₁.le hw₂.le hle)) hn.le

private lemma strictAntiOn_coord_rpow {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) {n : ℝ} (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun w ↦ (a / invAxisCoenergy b w) ^ n) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hu₁ : 0 < invAxisCoenergy b w₁ := (invAxisCoenergy_pos_iff hb).2 hw₁
  have hu₂ : 0 < invAxisCoenergy b w₂ := (invAxisCoenergy_pos_iff hb).2 hw₂
  exact Real.rpow_lt_rpow (div_nonneg ha.le hu₂.le)
    (div_lt_div_of_pos_left ha hu₁ (strictMonoOn_invAxisCoenergy hb hw₁.le hw₂.le hlt)) hn

/-- For principal B--H curves `b₁, b₂`, positive exponent `n > 0`, and nonzero field `h ≠ 0`,
`w ↦ coenergyContourLHS b₁ b₂ n h w` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_coenergyContourLHS {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    StrictAntiOn (coenergyContourLHS b₁ b₂ n h) (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  simp only [coenergyContourLHS_apply]
  rcases fin2_ne_zero_iff.1 hh with h0 | h1
  · exact add_lt_add_of_lt_of_le
      (strictAntiOn_coord_rpow hb₁ hn (abs_pos.2 h0) hw₁ hw₂ hlt)
      (antitoneOn_coord_rpow hb₂ hn |h 1| (abs_nonneg _) hw₁ hw₂ hlt.le)
  · exact add_lt_add_of_le_of_lt
      (antitoneOn_coord_rpow hb₁ hn |h 0| (abs_nonneg _) hw₁ hw₂ hlt.le)
      (strictAntiOn_coord_rpow hb₂ hn (abs_pos.2 h1) hw₁ hw₂ hlt)

/-- For principal B--H curves `b₁, b₂` and positive exponent `n > 0`,
`w ↦ coenergyContourLHS b₁ b₂ n h w` is continuous on `(0, ∞)`. -/
theorem continuousOn_coenergyContourLHS {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (coenergyContourLHS b₁ b₂ n h) (Set.Ioi 0) := by
  have hc1 : ContinuousOn (fun w ↦ (|h 0| / invAxisCoenergy b₁ w) ^ n) (Set.Ioi 0) :=
    (continuousOn_const.div (continuous_invAxisCoenergy hb₁).continuousOn
      fun w hw ↦ ((invAxisCoenergy_pos_iff hb₁).2 hw).ne').rpow_const fun _ _ ↦ Or.inr hn.le
  have hc2 : ContinuousOn (fun w ↦ (|h 1| / invAxisCoenergy b₂ w) ^ n) (Set.Ioi 0) :=
    (continuousOn_const.div (continuous_invAxisCoenergy hb₂).continuousOn
      fun w hw ↦ ((invAxisCoenergy_pos_iff hb₂).2 hw).ne').rpow_const fun _ _ ↦ Or.inr hn.le
  exact hc1.add hc2

private lemma tendsto_invAxisCoenergy_nhdsGT_zero {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b) :
    Tendsto (invAxisCoenergy b) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [invAxisCoenergy_zero] using
      ((continuous_invAxisCoenergy hb).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invAxisCoenergy_pos_iff hb).2 hw

private lemma tendsto_coord_rpow_nhdsGT_zero {b : ℝ → ℝ} (hb : IsPrincipalBHCurve b)
    {n : ℝ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun w ↦ (a / invAxisCoenergy b w) ^ n) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have heq : (fun w ↦ (a / invAxisCoenergy b w) ^ n) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun w ↦ a ^ n * (invAxisCoenergy b w) ^ (-n) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hu : 0 < invAxisCoenergy b w := (invAxisCoenergy_pos_iff hb).2 hw
    rw [Real.div_rpow ha.le hu.le, div_eq_mul_inv, Real.rpow_neg hu.le]
  rw [tendsto_congr' heq]
  exact ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hn)).comp
    (tendsto_invAxisCoenergy_nhdsGT_zero hb)).const_mul_atTop (Real.rpow_pos_of_pos ha n)

/-- For principal B--H curves `b₁, b₂`, positive exponent `n > 0`, and nonzero field `h ≠ 0`,
`coenergyContourLHS b₁ b₂ n h w → +∞` as `w → 0⁺`. -/
theorem tendsto_coenergyContourLHS_nhdsGT_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    Tendsto (coenergyContourLHS b₁ b₂ n h) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rcases fin2_ne_zero_iff.1 hh with h0 | h1
  · refine tendsto_atTop_mono (fun w ↦ ?_) (tendsto_coord_rpow_nhdsGT_zero hb₁ hn (abs_pos.2 h0))
    simp only [coenergyContourLHS_apply]
    exact le_add_of_nonneg_right
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w)) n)
  · refine tendsto_atTop_mono (fun w ↦ ?_) (tendsto_coord_rpow_nhdsGT_zero hb₂ hn (abs_pos.2 h1))
    simp only [coenergyContourLHS_apply]
    exact le_add_of_nonneg_left
      (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w)) n)

/-- For principal B--H curves `b₁, b₂` and positive exponent `n > 0`,
`coenergyContourLHS b₁ b₂ n h w → 0` as `w → +∞`. -/
theorem tendsto_coenergyContourLHS_atTop {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (coenergyContourLHS b₁ b₂ n h) atTop (nhds 0) := by
  have hpow (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b) (a : ℝ) :
      Tendsto (fun w ↦ (a / invAxisCoenergy b w) ^ n) atTop (nhds 0) := by
    have hdiv : Tendsto (fun w ↦ a / invAxisCoenergy b w) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_invAxisCoenergy_atTop hb)
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ n) 0 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inr hn.le)
    have hcomp : Tendsto (fun w ↦ (a / invAxisCoenergy b w) ^ n) atTop (nhds ((0 : ℝ) ^ n)) :=
      hrpow.tendsto.comp hdiv
    rwa [Real.zero_rpow hn.ne'] at hcomp
  rw [show coenergyContourLHS b₁ b₂ n h =
      fun w ↦ (|h 0| / invAxisCoenergy b₁ w) ^ n + (|h 1| / invAxisCoenergy b₂ w) ^ n from rfl]
  simpa using (hpow b₁ hb₁ |h 0|).add (hpow b₂ hb₂ |h 1|)

private lemma exists_pos_eq_one_of_tendsto {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hzero : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) atTop)
    (htop : Tendsto f atTop (nhds 0)) :
    ∃ w : ℝ, 0 < w ∧ f w = 1 := by
  have ha_ev : ∀ᶠ w in nhdsWithin 0 (Set.Ioi 0), w ∈ Set.Ioi (0 : ℝ) ∧ 1 ≤ f w :=
    eventually_mem_nhdsWithin.and (hzero.eventually (eventually_ge_atTop 1))
  obtain ⟨a, ha_pos, hfa⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ w in atTop, a ≤ w ∧ f w < 1 :=
    (eventually_ge_atTop a).and (htop.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨b, hab, hfb⟩ := hb_ev.exists
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨w, hw_mem, hfw⟩ := intermediate_value_Icc' hab (hcont.mono hsub) ⟨hfb.le, hfa⟩
  exact ⟨w, hsub hw_mem, hfw⟩

/-- For principal B--H curves `b₁, b₂`, constant positive exponent `n > 0`, and any nonzero field
`h ≠ 0`, the implicit contour equation `coenergyContourLHS b₁ b₂ n h w = 1` admits a unique
positive solution `w > 0`. -/
theorem existsUnique_pos_coenergyContourLHS_eq_one {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    ∃! w : ℝ, 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1 := by
  obtain ⟨w, hw_pos, hfw⟩ := exists_pos_eq_one_of_tendsto
    (continuousOn_coenergyContourLHS hb₁ hb₂ hn h)
    (tendsto_coenergyContourLHS_nhdsGT_zero hb₁ hb₂ hn hh)
    (tendsto_coenergyContourLHS_atTop hb₁ hb₂ hn h)
  refine ⟨w, ⟨hw_pos, hfw⟩, fun w' ⟨hw'_pos, hfw'⟩ ↦ ?_⟩
  exact (strictAntiOn_coenergyContourLHS hb₁ hb₂ hn hh).injOn hw'_pos hw_pos (hfw'.trans hfw.symm)

end ContourMonotonicity

section ImplicitCoenergy

/-- Implicit planar magnetic coenergy functional `w_*(h)`, equal to `0` at `h = 0` and to the
unique positive root `w > 0` of `coenergyContourLHS b₁ b₂ n h w = 1` for `h ≠ 0`. -/
noncomputable def implicitCoenergy (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h = 0 then 0
  else
    @dite _ (∃ w : ℝ, 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1) (Classical.propDecidable _)
      (fun hex ↦ Classical.choose hex) (fun _ ↦ 0)

/-- Definitional equation for `implicitCoenergy`. -/
theorem implicitCoenergy_def (b₁ b₂ : ℝ → ℝ) (n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy b₁ b₂ n h =
      if h = 0 then 0
      else
        @dite _ (∃ w : ℝ, 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1) (Classical.propDecidable _)
          (fun hex ↦ Classical.choose hex) (fun _ ↦ 0) := rfl

/-- `implicitCoenergy` vanishes at the origin. -/
@[simp]
theorem implicitCoenergy_zero (b₁ b₂ : ℝ → ℝ) (n : ℝ) :
    implicitCoenergy b₁ b₂ n 0 = 0 := by
  simp [implicitCoenergy_def]

/-- For `h ≠ 0`, `implicitCoenergy b₁ b₂ n h` is strictly positive. -/
theorem implicitCoenergy_pos {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    0 < implicitCoenergy b₁ b₂ n h := by
  have hex : ∃ w : ℝ, 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1 :=
    (existsUnique_pos_coenergyContourLHS_eq_one hb₁ hb₂ hn hh).exists
  rw [implicitCoenergy_def]
  simp only [hh, hex, ↓reduceIte, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- For `h ≠ 0`, `implicitCoenergy b₁ b₂ n h` satisfies the contour equation
`coenergyContourLHS b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) = 1`. -/
theorem coenergyContourLHS_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    coenergyContourLHS b₁ b₂ n h (implicitCoenergy b₁ b₂ n h) = 1 := by
  have hex : ∃ w : ℝ, 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1 :=
    (existsUnique_pos_coenergyContourLHS_eq_one hb₁ hb₂ hn hh).exists
  rw [implicitCoenergy_def]
  simp only [hh, hex, ↓reduceIte, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

/-- Characterization of `implicitCoenergy b₁ b₂ n h` for `h ≠ 0` as the unique positive root of
`coenergyContourLHS b₁ b₂ n h w = 1`. -/
theorem implicitCoenergy_eq_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) {w : ℝ} :
    implicitCoenergy b₁ b₂ n h = w ↔ 0 < w ∧ coenergyContourLHS b₁ b₂ n h w = 1 := by
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro rfl
    exact ⟨implicitCoenergy_pos hb₁ hb₂ hn hh, coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh⟩
  · exact (existsUnique_pos_coenergyContourLHS_eq_one hb₁ hb₂ hn hh).unique
      ⟨implicitCoenergy_pos hb₁ hb₂ hn hh, coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh⟩ hw

/-- Sublevel comparison: for any `h` and `s > 0`, `implicitCoenergy b₁ b₂ n h ≤ s` if and only if
`coenergyContourLHS b₁ b₂ n h s ≤ 1`. -/
theorem implicitCoenergy_le_iff_coenergyContourLHS_le {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    implicitCoenergy b₁ b₂ n h ≤ s ↔ coenergyContourLHS b₁ b₂ n h s ≤ 1 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hn.ne', hs.le]
  · have hw : 0 < implicitCoenergy b₁ b₂ n h := implicitCoenergy_pos hb₁ hb₂ hn hh
    have hanti := strictAntiOn_coenergyContourLHS hb₁ hb₂ hn hh
    rw [← coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh]
    exact (hanti.le_iff_ge hs hw).symm

/-- Sublevel comparison in coordinate form for all `h` and `s > 0`. -/
theorem implicitCoenergy_le_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    implicitCoenergy b₁ b₂ n h ≤ s ↔
      (|h 0| / invAxisCoenergy b₁ s) ^ n + (|h 1| / invAxisCoenergy b₂ s) ^ n ≤ 1 :=
  implicitCoenergy_le_iff_coenergyContourLHS_le hb₁ hb₂ hn h hs

/-- Strict upper comparison: for any `h` and `s > 0`, `implicitCoenergy b₁ b₂ n h < s` if and only
if `coenergyContourLHS b₁ b₂ n h s < 1`. -/
theorem implicitCoenergy_lt_iff_coenergyContourLHS_lt {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    implicitCoenergy b₁ b₂ n h < s ↔ coenergyContourLHS b₁ b₂ n h s < 1 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hn.ne', hs]
  · have hw : 0 < implicitCoenergy b₁ b₂ n h := implicitCoenergy_pos hb₁ hb₂ hn hh
    have hanti := strictAntiOn_coenergyContourLHS hb₁ hb₂ hn hh
    rw [← coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh]
    exact (hanti.lt_iff_gt hs hw).symm

/-- Superlevel comparison: for any `h` and `s > 0`, `s ≤ implicitCoenergy b₁ b₂ n h` if and only
if `1 ≤ coenergyContourLHS b₁ b₂ n h s`. -/
theorem le_implicitCoenergy_iff_one_le_coenergyContourLHS {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    s ≤ implicitCoenergy b₁ b₂ n h ↔ 1 ≤ coenergyContourLHS b₁ b₂ n h s := by
  rw [← not_lt, implicitCoenergy_lt_iff_coenergyContourLHS_lt hb₁ hb₂ hn h hs, not_lt]

/-- Strict lower comparison: for any `h` and `s > 0`, `s < implicitCoenergy b₁ b₂ n h` if and only
if `1 < coenergyContourLHS b₁ b₂ n h s`. -/
theorem lt_implicitCoenergy_iff_one_lt_coenergyContourLHS {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    s < implicitCoenergy b₁ b₂ n h ↔ 1 < coenergyContourLHS b₁ b₂ n h s := by
  rw [← not_le, implicitCoenergy_le_iff_coenergyContourLHS_le hb₁ hb₂ hn h hs, not_le]

/-- `implicitCoenergy b₁ b₂ n` is everywhere nonnegative. -/
theorem implicitCoenergy_nonneg {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    (h : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ implicitCoenergy b₁ b₂ n h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · exact (implicitCoenergy_pos hb₁ hb₂ hn hh).le

/-- `implicitCoenergy b₁ b₂ n h` is strictly positive if and only if `h ≠ 0`. -/
theorem implicitCoenergy_pos_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} :
    0 < implicitCoenergy b₁ b₂ n h ↔ h ≠ 0 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · exact iff_of_true (implicitCoenergy_pos hb₁ hb₂ hn hh) hh

/-- `implicitCoenergy b₁ b₂ n h = 0` if and only if `h = 0`. -/
theorem implicitCoenergy_eq_zero_iff {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} :
    implicitCoenergy b₁ b₂ n h = 0 ↔ h = 0 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · exact iff_of_false (implicitCoenergy_pos hb₁ hb₂ hn hh).ne' hh

private lemma unit_weightedLpNorm_contour_eq_one {n N : ℝ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin 2)} (hN_eq : N = weightedLpNorm 1 1 n h) (hN : 0 < N) :
    (|h 0| / N) ^ n + (|h 1| / N) ^ n = 1 := by
  have hrpow := weightedLpNorm_rpow zero_lt_one zero_lt_one hn h
  rw [← hN_eq, div_one, div_one] at hrpow
  rw [Real.div_rpow (abs_nonneg _) hN.le, Real.div_rpow (abs_nonneg _) hN.le, ← add_div,
    ← hrpow, div_self (Real.rpow_pos_of_pos hN n).ne']

/-- Explicit quadratic lower bound `(β₁ / 2) * (weightedLpNorm 1 1 n h) ^ 2 ≤ implicitCoenergy`
when both principal derivatives are bounded below by `β₁ > 0`. -/
theorem mul_sq_weightedLpNorm_le_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n β₁ : ℝ}
    (hn : 0 < n) (hβ₁ : 0 < β₁)
    (hderiv₁ : ∀ s : ℝ, β₁ ≤ deriv b₁ s) (hderiv₂ : ∀ s : ℝ, β₁ ≤ deriv b₂ s)
    (h : EuclideanSpace ℝ (Fin 2)) :
    (β₁ / 2) * (weightedLpNorm 1 1 n h) ^ 2 ≤ implicitCoenergy b₁ b₂ n h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [weightedLpNorm_zero hn, implicitCoenergy_zero]; norm_num
  · set N := weightedLpNorm 1 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff zero_lt_one zero_lt_one hn).2 hh
    set s := (β₁ / 2) * N ^ 2
    have hs : 0 < s := mul_pos (div_pos hβ₁ zero_lt_two) (sq_pos_of_pos hN)
    rw [le_implicitCoenergy_iff_one_le_coenergyContourLHS hb₁ hb₂ hn h hs, coenergyContourLHS_apply]
    have hsqrt : Real.sqrt (2 * s / β₁) = N := by
      rw [show 2 * s / β₁ = N ^ 2 by dsimp [s]; field_simp [hβ₁.ne'], Real.sqrt_sq hN.le]
    have hu₁ : invAxisCoenergy b₁ s ≤ N := hsqrt ▸ invAxisCoenergy_le_sqrt hb₁ hβ₁ hderiv₁ hs.le
    have hu₂ : invAxisCoenergy b₂ s ≤ N := hsqrt ▸ invAxisCoenergy_le_sqrt hb₂ hβ₁ hderiv₂ hs.le
    rw [← unit_weightedLpNorm_contour_eq_one hn rfl hN]
    exact add_le_add
      (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hN.le)
        (div_le_div_of_nonneg_left (abs_nonneg _) ((invAxisCoenergy_pos_iff hb₁).2 hs) hu₁) hn.le)
      (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hN.le)
        (div_le_div_of_nonneg_left (abs_nonneg _) ((invAxisCoenergy_pos_iff hb₂).2 hs) hu₂) hn.le)

/-- Explicit quadratic upper bound `implicitCoenergy ≤ (β₂ / 2) * (weightedLpNorm 1 1 n h) ^ 2`
when both principal derivatives are bounded above by `β₂`. -/
theorem implicitCoenergy_le_mul_sq_weightedLpNorm {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n β₂ : ℝ} (hn : 0 < n)
    (hderiv₁ : ∀ s : ℝ, deriv b₁ s ≤ β₂) (hderiv₂ : ∀ s : ℝ, deriv b₂ s ≤ β₂)
    (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy b₁ b₂ n h ≤ (β₂ / 2) * (weightedLpNorm 1 1 n h) ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [weightedLpNorm_zero hn, implicitCoenergy_zero]; norm_num
  · have hβ₂ : 0 < β₂ := (hb₁.deriv_pos 0).trans_le (hderiv₁ 0)
    set N := weightedLpNorm 1 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff zero_lt_one zero_lt_one hn).2 hh
    set s := (β₂ / 2) * N ^ 2
    have hs : 0 < s := mul_pos (div_pos hβ₂ zero_lt_two) (sq_pos_of_pos hN)
    rw [implicitCoenergy_le_iff_coenergyContourLHS_le hb₁ hb₂ hn h hs, coenergyContourLHS_apply]
    have hsqrt : Real.sqrt (2 * s / β₂) = N := by
      rw [show 2 * s / β₂ = N ^ 2 by dsimp [s]; field_simp [hβ₂.ne'], Real.sqrt_sq hN.le]
    have hu₁ : N ≤ invAxisCoenergy b₁ s := hsqrt ▸ sqrt_le_invAxisCoenergy hb₁ hderiv₁ hs.le
    have hu₂ : N ≤ invAxisCoenergy b₂ s := hsqrt ▸ sqrt_le_invAxisCoenergy hb₂ hderiv₂ hs.le
    rw [← unit_weightedLpNorm_contour_eq_one hn rfl hN]
    exact add_le_add
      (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ s))
        (div_le_div_of_nonneg_left (abs_nonneg _) hN hu₁) hn.le)
      (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ s))
        (div_le_div_of_nonneg_left (abs_nonneg _) hN hu₂) hn.le)

/-- Explicit two-sided quadratic bounds on `implicitCoenergy b₁ b₂ n h` in terms of
`weightedLpNorm 1 1 n h` and uniform bounds `0 < β₁ ≤ bᵢ' ≤ β₂`. -/
theorem implicitCoenergy_weightedLpNorm_sq_bounds {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n β₁ β₂ : ℝ}
    (hn : 0 < n) (hβ₁ : 0 < β₁)
    (hderiv₁ : ∀ s : ℝ, β₁ ≤ deriv b₁ s ∧ deriv b₁ s ≤ β₂)
    (hderiv₂ : ∀ s : ℝ, β₁ ≤ deriv b₂ s ∧ deriv b₂ s ≤ β₂)
    (h : EuclideanSpace ℝ (Fin 2)) :
    (β₁ / 2) * (weightedLpNorm 1 1 n h) ^ 2 ≤ implicitCoenergy b₁ b₂ n h ∧
      implicitCoenergy b₁ b₂ n h ≤ (β₂ / 2) * (weightedLpNorm 1 1 n h) ^ 2 :=
  ⟨mul_sq_weightedLpNorm_le_implicitCoenergy hb₁ hb₂ hn hβ₁
      (fun s ↦ (hderiv₁ s).1) (fun s ↦ (hderiv₂ s).1) h,
    implicitCoenergy_le_mul_sq_weightedLpNorm hb₁ hb₂ hn
      (fun s ↦ (hderiv₁ s).2) (fun s ↦ (hderiv₂ s).2) h⟩

/-- Every constant-exponent implicit coenergy functional built from principal B--H curves admits
global two-sided quadratic Euclidean norm bounds `c₁ * ‖h‖² ≤ w_*(h) ≤ c₂ * ‖h‖²`. -/
theorem exists_norm_sq_bounds_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ h : EuclideanSpace ℝ (Fin 2),
        c₁ * ‖h‖ ^ 2 ≤ implicitCoenergy b₁ b₂ n h ∧
          implicitCoenergy b₁ b₂ n h ≤ c₂ * ‖h‖ ^ 2 := by
  obtain ⟨α₁, α₂, hα₁, hα⟩ := hb₁.deriv_bounds
  obtain ⟨γ₁, γ₂, hγ₁, hγ⟩ := hb₂.deriv_bounds
  set β₁ := min α₁ γ₁
  set β₂ := max α₂ γ₂
  have hβ₁ : 0 < β₁ := lt_min hα₁ hγ₁
  have hβ₂ : 0 < β₂ := (hα₁.trans_le ((hα 0).1.trans (hα 0).2)).trans_le (le_max_left _ _)
  set m := (max (1 : ℝ) 1)⁻¹ * min 1 ((2 : ℝ) ^ (1 / n - 1 / 2))
  set M := (min (1 : ℝ) 1)⁻¹ * max 1 ((2 : ℝ) ^ (1 / n - 1 / 2))
  have hm_pos : 0 < m := mul_pos (inv_pos.2 (by norm_num))
    (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
  have hM_pos : 0 < M := mul_pos (inv_pos.2 (by norm_num))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨(β₁ / 2) * m ^ 2, (β₂ / 2) * M ^ 2,
    mul_pos (div_pos hβ₁ zero_lt_two) (sq_pos_of_pos hm_pos),
    mul_pos (div_pos hβ₂ zero_lt_two) (sq_pos_of_pos hM_pos), fun h ↦ ?_⟩
  have hbounds := implicitCoenergy_weightedLpNorm_sq_bounds hb₁ hb₂ hn hβ₁
    (fun s ↦ ⟨(min_le_left _ _).trans (hα s).1, (hα s).2.trans (le_max_left _ _)⟩)
    (fun s ↦ ⟨(min_le_right _ _).trans (hγ s).1, (hγ s).2.trans (le_max_right _ _)⟩) h
  have hlow_norm := mul_norm_le_weightedLpNorm zero_lt_one zero_lt_one hn h
  have hhigh_norm := weightedLpNorm_le_mul_norm zero_lt_one zero_lt_one hn h
  refine ⟨?_, ?_⟩
  · calc
      (β₁ / 2) * m ^ 2 * ‖h‖ ^ 2 = (β₁ / 2) * (m * ‖h‖) ^ 2 := by ring
      _ ≤ (β₁ / 2) * (weightedLpNorm 1 1 n h) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hm_pos.le (norm_nonneg h)) hlow_norm 2)
          (div_nonneg hβ₁.le zero_le_two)
      _ ≤ implicitCoenergy b₁ b₂ n h := hbounds.1
  · calc
      implicitCoenergy b₁ b₂ n h ≤ (β₂ / 2) * (weightedLpNorm 1 1 n h) ^ 2 := hbounds.2
      _ ≤ (β₂ / 2) * (M * ‖h‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (weightedLpNorm_nonneg zero_lt_one zero_lt_one n h) hhigh_norm 2)
          (div_nonneg hβ₂.le zero_le_two)
      _ = (β₂ / 2) * M ^ 2 * ‖h‖ ^ 2 := by ring

/-- `implicitCoenergy b₁ b₂ n h → 0` as `h → 0`. -/
theorem tendsto_implicitCoenergy_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    Tendsto (implicitCoenergy b₁ b₂ n) (nhds 0) (nhds 0) := by
  obtain ⟨_, c₂, _, _, hbounds⟩ := exists_norm_sq_bounds_implicitCoenergy hb₁ hb₂ hn
  have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin 2) ↦ c₂ * ‖h‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hlim : Tendsto (fun h : EuclideanSpace ℝ (Fin 2) ↦ c₂ * ‖h‖ ^ 2) (nhds 0) (nhds 0) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (implicitCoenergy_nonneg hb₁ hb₂ hn) (fun h ↦ (hbounds h).2)

/-- `implicitCoenergy b₁ b₂ n h → +∞` as `‖h‖ → +∞`. -/
theorem tendsto_implicitCoenergy_norm_atTop {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    Tendsto (implicitCoenergy b₁ b₂ n) (comap norm atTop) atTop := by
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ := exists_norm_sq_bounds_implicitCoenergy hb₁ hb₂ hn
  exact tendsto_atTop_mono (fun h ↦ (hbounds h).1)
    (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hc₁).comp tendsto_comap)

/-- Superlinear coercivity: `implicitCoenergy b₁ b₂ n h / ‖h‖ → +∞` as `‖h‖ → +∞`. -/
theorem tendsto_implicitCoenergy_div_norm_atTop {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    Tendsto (fun h ↦ implicitCoenergy b₁ b₂ n h / ‖h‖) (comap norm atTop) atTop := by
  obtain ⟨c₁, _, hc₁, _, hbounds⟩ := exists_norm_sq_bounds_implicitCoenergy hb₁ hb₂ hn
  refine tendsto_atTop_mono' (comap norm atTop) ?_
    ((tendsto_id.const_mul_atTop hc₁).comp tendsto_comap)
  filter_upwards [preimage_mem_comap (eventually_gt_atTop (0 : ℝ))] with h (hh : 0 < ‖h‖)
  calc
    c₁ * ‖h‖ = (c₁ * ‖h‖ ^ 2) / ‖h‖ := by field_simp [hh.ne']
    _ ≤ implicitCoenergy b₁ b₂ n h / ‖h‖ := div_le_div_of_nonneg_right (hbounds h).1 hh.le

private lemma continuous_coenergyContourLHS_fst (b₁ b₂ : ℝ → ℝ) {n : ℝ} (hn : 0 < n) (w : ℝ) :
    Continuous (fun h : EuclideanSpace ℝ (Fin 2) ↦ coenergyContourLHS b₁ b₂ n h w) := by
  have hc0 : Continuous fun h : EuclideanSpace ℝ (Fin 2) ↦ (|h 0| / invAxisCoenergy b₁ w) ^ n :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs).div_const _).rpow_const
      fun _ ↦ Or.inr hn.le
  have hc1 : Continuous fun h : EuclideanSpace ℝ (Fin 2) ↦ (|h 1| / invAxisCoenergy b₂ w) ^ n :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs).div_const _).rpow_const
      fun _ ↦ Or.inr hn.le
  exact hc0.add hc1

private lemma continuousAt_implicitCoenergy_of_ne_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n)
    {h₀ : EuclideanSpace ℝ (Fin 2)} (hh₀ : h₀ ≠ 0) :
    ContinuousAt (implicitCoenergy b₁ b₂ n) h₀ := by
  rw [ContinuousAt, tendsto_order]
  set w₀ := implicitCoenergy b₁ b₂ n h₀
  have hw₀ : 0 < w₀ := implicitCoenergy_pos hb₁ hb₂ hn hh₀
  have hfw₀ : coenergyContourLHS b₁ b₂ n h₀ w₀ = 1 :=
    coenergyContourLHS_implicitCoenergy hb₁ hb₂ hn hh₀
  have hanti := strictAntiOn_coenergyContourLHS hb₁ hb₂ hn hh₀
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha_pos
    · filter_upwards [isOpen_compl_singleton.mem_nhds hh₀] with h hh
      exact ha0.trans_lt (implicitCoenergy_pos hb₁ hb₂ hn hh)
    · have hgt : 1 < coenergyContourLHS b₁ b₂ n h₀ a := hfw₀ ▸ hanti ha_pos hw₀ ha
      filter_upwards [((continuous_coenergyContourLHS_fst b₁ b₂ hn a).continuousAt).eventually
        (Ioi_mem_nhds hgt)] with h hh
      exact (lt_implicitCoenergy_iff_one_lt_coenergyContourLHS hb₁ hb₂ hn h ha_pos).2 hh
  · have hb_pos : 0 < b := hw₀.trans hb
    have hlt : coenergyContourLHS b₁ b₂ n h₀ b < 1 := hfw₀ ▸ hanti hw₀ hb_pos hb
    filter_upwards [((continuous_coenergyContourLHS_fst b₁ b₂ hn b).continuousAt).eventually
      (Iio_mem_nhds hlt)] with h hh
    exact (implicitCoenergy_lt_iff_coenergyContourLHS_lt hb₁ hb₂ hn h hb_pos).2 hh

/-- `implicitCoenergy b₁ b₂ n` is continuous on `ℝ² \ {0}`. -/
theorem continuousOn_implicitCoenergy_compl_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    ContinuousOn (implicitCoenergy b₁ b₂ n) {0}ᶜ :=
  fun _ hh ↦ (continuousAt_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh).continuousWithinAt

/-- `implicitCoenergy b₁ b₂ n` is globally continuous on `ℝ²`. -/
theorem continuous_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) :
    Continuous (implicitCoenergy b₁ b₂ n) := by
  refine continuous_iff_continuousAt.2 fun h ↦ ?_
  rcases eq_or_ne h 0 with rfl | hh
  · rw [ContinuousAt, implicitCoenergy_zero]
    exact tendsto_implicitCoenergy_zero hb₁ hb₂ hn
  · exact continuousAt_implicitCoenergy_of_ne_zero hb₁ hb₂ hn hh

private lemma implicitCoenergy_congr_abs (b₁ b₂ : ℝ → ℝ) (n : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (h0 : |x 0| = |y 0|) (h1 : |x 1| = |y 1|) :
    implicitCoenergy b₁ b₂ n x = implicitCoenergy b₁ b₂ n y := by
  have hzero0 : (x 0 = 0) ↔ (y 0 = 0) := by rw [← abs_eq_zero, h0, abs_eq_zero]
  have hzero1 : (x 1 = 0) ↔ (y 1 = 0) := by rw [← abs_eq_zero, h1, abs_eq_zero]
  have hzero : (x = 0) ↔ (y = 0) := by
    conv_lhs => rw [← planarVec_eta x]
    conv_rhs => rw [← planarVec_eta y]
    rw [planarVec_eq_zero_iff, planarVec_eq_zero_iff, hzero0, hzero1]
  have hcontour : coenergyContourLHS b₁ b₂ n x = coenergyContourLHS b₁ b₂ n y :=
    funext fun w ↦ by simp [h0, h1]
  by_cases hx : x = 0
  · rw [hx, hzero.1 hx]
  · have hy : y ≠ 0 := fun hy0 ↦ hx (hzero.2 hy0)
    rw [implicitCoenergy_def, implicitCoenergy_def, hcontour]
    simp only [hx, hy, ↓reduceIte]

/-- Coordinate reflection symmetry of `implicitCoenergy` in the first component. -/
theorem implicitCoenergy_neg_fst (b₁ b₂ : ℝ → ℝ) (n h₁ h₂ : ℝ) :
    implicitCoenergy b₁ b₂ n (planarVec (-h₁) h₂) = implicitCoenergy b₁ b₂ n (planarVec h₁ h₂) :=
  implicitCoenergy_congr_abs b₁ b₂ n _ _ (by simp) (by simp)

/-- Coordinate reflection symmetry of `implicitCoenergy` in the second component. -/
theorem implicitCoenergy_neg_snd (b₁ b₂ : ℝ → ℝ) (n h₁ h₂ : ℝ) :
    implicitCoenergy b₁ b₂ n (planarVec h₁ (-h₂)) = implicitCoenergy b₁ b₂ n (planarVec h₁ h₂) :=
  implicitCoenergy_congr_abs b₁ b₂ n _ _ (by simp) (by simp)

/-- Central symmetry `w_*(-h) = w_*(h)` of `implicitCoenergy`. -/
theorem implicitCoenergy_neg (b₁ b₂ : ℝ → ℝ) (n : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy b₁ b₂ n (-h) = implicitCoenergy b₁ b₂ n h :=
  implicitCoenergy_congr_abs b₁ b₂ n _ _ (by simp) (by simp)

/-- Along the first principal axis, `implicitCoenergy` exactly reproduces `axisCoenergy b₁`. -/
theorem implicitCoenergy_planarVec_zero {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) (h₁ : ℝ) :
    implicitCoenergy b₁ b₂ n (planarVec h₁ 0) = axisCoenergy b₁ h₁ := by
  rcases eq_or_ne h₁ 0 with rfl | hh₁
  · rw [planarVec_zero_zero, implicitCoenergy_zero, axisCoenergy_zero]
  · have hh : planarVec h₁ 0 ≠ 0 := planarVec_ne_zero_iff.2 (Or.inl hh₁)
    refine (implicitCoenergy_eq_iff hb₁ hb₂ hn hh).2 ⟨(axisCoenergy_pos_iff hb₁).2 hh₁, ?_⟩
    rw [coenergyContourLHS_apply, planarVec_apply_zero, planarVec_apply_one,
      invAxisCoenergy_axisCoenergy_abs hb₁ h₁, div_self (abs_ne_zero.2 hh₁), Real.one_rpow,
      abs_zero, zero_div, Real.zero_rpow hn.ne', add_zero]

/-- Along the second principal axis, `implicitCoenergy` exactly reproduces `axisCoenergy b₂`. -/
theorem implicitCoenergy_zero_planarVec {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 0 < n) (h₂ : ℝ) :
    implicitCoenergy b₁ b₂ n (planarVec 0 h₂) = axisCoenergy b₂ h₂ := by
  rcases eq_or_ne h₂ 0 with rfl | hh₂
  · rw [planarVec_zero_zero, implicitCoenergy_zero, axisCoenergy_zero]
  · have hh : planarVec 0 h₂ ≠ 0 := planarVec_ne_zero_iff.2 (Or.inr hh₂)
    refine (implicitCoenergy_eq_iff hb₁ hb₂ hn hh).2 ⟨(axisCoenergy_pos_iff hb₂).2 hh₂, ?_⟩
    rw [coenergyContourLHS_apply, planarVec_apply_zero, planarVec_apply_one,
      invAxisCoenergy_axisCoenergy_abs hb₂ h₂, div_self (abs_ne_zero.2 hh₂), Real.one_rpow,
      abs_zero, zero_div, Real.zero_rpow hn.ne', zero_add]

end ImplicitCoenergy

/-! ### 3. Variable-Exponent Uniqueness vs Smooth Non-Uniqueness -/

section VariableExponent

private lemma rpow_le_rpow_of_exponent_ge_of_nonneg {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 < z) (hyz : z ≤ y) :
    x ^ y ≤ x ^ z := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (hz.trans_le hyz).ne', Real.zero_rpow hz.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hyz

private lemma varContour_strict_lt_of_le_one {b₁ b₂ n : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    (hn_mono : MonotoneOn n (Set.Ioi 0)) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hn_lb : ∀ w > 0, n₀ ≤ n w) {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hlt : w₁ < w₂)
    (hle : coenergyVarContourLHS b₁ b₂ n h w₁ ≤ 1) :
    coenergyVarContourLHS b₁ b₂ n h w₂ < coenergyVarContourLHS b₁ b₂ n h w₁ := by
  have hw₂ : 0 < w₂ := hw₁.trans hlt
  have hnw₁ : 0 < n w₁ := hn₀.trans_le (hn_lb w₁ hw₁)
  have hn_le : n w₁ ≤ n w₂ := hn_mono hw₁ hw₂ hlt.le
  have hterm0_nn : 0 ≤ (|h 0| / invAxisCoenergy b₁ w₁) ^ n w₁ :=
    Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w₁)) _
  have hterm1_nn : 0 ≤ (|h 1| / invAxisCoenergy b₂ w₁) ^ n w₁ :=
    Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w₁)) _
  rw [coenergyVarContourLHS_apply] at hle
  have hquot_le (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b) (a : ℝ) (ha : 0 ≤ a)
      (ht : (a / invAxisCoenergy b w₁) ^ n w₁ ≤ 1) :
      a / invAxisCoenergy b w₁ ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    exact not_lt_of_ge ht (Real.one_lt_rpow hgt hnw₁)
  have hstep_le (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b) (a : ℝ) (ha : 0 ≤ a)
      (ht : (a / invAxisCoenergy b w₁) ^ n w₁ ≤ 1) :
      (a / invAxisCoenergy b w₂) ^ n w₂ ≤ (a / invAxisCoenergy b w₁) ^ n w₁ := by
    have hq₁ : a / invAxisCoenergy b w₁ ≤ 1 := hquot_le b hb a ha ht
    have hq_le : a / invAxisCoenergy b w₂ ≤ a / invAxisCoenergy b w₁ :=
      div_le_div_of_nonneg_left ha ((invAxisCoenergy_pos_iff hb).2 hw₁)
        ((strictMonoOn_invAxisCoenergy hb).monotoneOn hw₁.le hw₂.le hlt.le)
    calc
      (a / invAxisCoenergy b w₂) ^ n w₂ ≤ (a / invAxisCoenergy b w₂) ^ n w₁ :=
        rpow_le_rpow_of_exponent_ge_of_nonneg (div_nonneg ha (invAxisCoenergy_nonneg hb w₂))
          (hq_le.trans hq₁) hnw₁ hn_le
      _ ≤ (a / invAxisCoenergy b w₁) ^ n w₁ :=
        Real.rpow_le_rpow (div_nonneg ha (invAxisCoenergy_nonneg hb w₂)) hq_le hnw₁.le
  have hstep_lt (b : ℝ → ℝ) (hb : IsPrincipalBHCurve b) {a : ℝ} (ha : 0 < a)
      (ht : (a / invAxisCoenergy b w₁) ^ n w₁ ≤ 1) :
      (a / invAxisCoenergy b w₂) ^ n w₂ < (a / invAxisCoenergy b w₁) ^ n w₁ := by
    have hq₁ : a / invAxisCoenergy b w₁ ≤ 1 := hquot_le b hb a ha.le ht
    have hq_lt : a / invAxisCoenergy b w₂ < a / invAxisCoenergy b w₁ :=
      div_lt_div_of_pos_left ha ((invAxisCoenergy_pos_iff hb).2 hw₁)
        (strictMonoOn_invAxisCoenergy hb hw₁.le hw₂.le hlt)
    calc
      (a / invAxisCoenergy b w₂) ^ n w₂ ≤ (a / invAxisCoenergy b w₂) ^ n w₁ :=
        Real.rpow_le_rpow_of_exponent_ge
          (div_pos ha ((invAxisCoenergy_pos_iff hb).2 hw₂)) (hq_lt.le.trans hq₁) hn_le
      _ < (a / invAxisCoenergy b w₁) ^ n w₁ :=
        Real.rpow_lt_rpow (div_nonneg ha.le (invAxisCoenergy_nonneg hb w₂)) hq_lt hnw₁
  have ht0 : (|h 0| / invAxisCoenergy b₁ w₁) ^ n w₁ ≤ 1 := by linarith
  have ht1 : (|h 1| / invAxisCoenergy b₂ w₁) ^ n w₁ ≤ 1 := by linarith
  simp only [coenergyVarContourLHS_apply]
  rcases fin2_ne_zero_iff.1 hh with h0 | h1
  · exact add_lt_add_of_lt_of_le
      (hstep_lt b₁ hb₁ (abs_pos.2 h0) ht0) (hstep_le b₂ hb₂ |h 1| (abs_nonneg _) ht1)
  · exact add_lt_add_of_le_of_lt
      (hstep_le b₁ hb₁ |h 0| (abs_nonneg _) ht0) (hstep_lt b₂ hb₂ (abs_pos.2 h1) ht1)

/-- If the exponent profile `n` is continuous, nondecreasing, and uniformly bounded away from `0`
on `(0, ∞)`, then for every nonzero field `h ≠ 0` the variable-exponent contour equation
`coenergyVarContourLHS b₁ b₂ n h w = 1` admits a unique positive root `w > 0`. -/
theorem existsUnique_pos_coenergyVarContourLHS_of_monotone {b₁ b₂ n : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    (hn_cont : ContinuousOn n (Set.Ioi 0)) (hn_mono : MonotoneOn n (Set.Ioi 0))
    (hn_pos : ∃ n₀ > 0, ∀ w > 0, n₀ ≤ n w)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : h ≠ 0) :
    ∃! w : ℝ, 0 < w ∧ coenergyVarContourLHS b₁ b₂ n h w = 1 := by
  obtain ⟨n₀, hn₀, hn_lb⟩ := hn_pos
  have hcont : ContinuousOn (coenergyVarContourLHS b₁ b₂ n h) (Set.Ioi 0) := by
    have hc1 : ContinuousOn (fun w ↦ (|h 0| / invAxisCoenergy b₁ w) ^ n w) (Set.Ioi 0) :=
      (continuousOn_const.div (continuous_invAxisCoenergy hb₁).continuousOn
        fun w hw ↦ ((invAxisCoenergy_pos_iff hb₁).2 hw).ne').rpow hn_cont
        fun w hw ↦ Or.inr (hn₀.trans_le (hn_lb w hw))
    have hc2 : ContinuousOn (fun w ↦ (|h 1| / invAxisCoenergy b₂ w) ^ n w) (Set.Ioi 0) :=
      (continuousOn_const.div (continuous_invAxisCoenergy hb₂).continuousOn
        fun w hw ↦ ((invAxisCoenergy_pos_iff hb₂).2 hw).ne').rpow hn_cont
        fun w hw ↦ Or.inr (hn₀.trans_le (hn_lb w hw))
    exact hc1.add hc2
  have hzero : Tendsto (coenergyVarContourLHS b₁ b₂ n h) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    rcases fin2_ne_zero_iff.1 hh with h0 | h1
    · have hbase := tendsto_coord_rpow_nhdsGT_zero hb₁ hn₀ (abs_pos.2 h0)
      refine tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ hbase
      filter_upwards [self_mem_nhdsWithin, hbase.eventually (eventually_ge_atTop 1)] with w hw hge1
      have hquot : 1 ≤ |h 0| / invAxisCoenergy b₁ w := by
        by_contra hlt; rw [not_le] at hlt
        exact not_lt_of_ge hge1 (Real.rpow_lt_one
          (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w)) hlt hn₀)
      simp only [coenergyVarContourLHS_apply]
      exact (Real.rpow_le_rpow_of_exponent_le hquot (hn_lb w hw)).trans
        (le_add_of_nonneg_right
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w)) _))
    · have hbase := tendsto_coord_rpow_nhdsGT_zero hb₂ hn₀ (abs_pos.2 h1)
      refine tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ hbase
      filter_upwards [self_mem_nhdsWithin, hbase.eventually (eventually_ge_atTop 1)] with w hw hge1
      have hquot : 1 ≤ |h 1| / invAxisCoenergy b₂ w := by
        by_contra hlt; rw [not_le] at hlt
        exact not_lt_of_ge hge1 (Real.rpow_lt_one
          (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w)) hlt hn₀)
      simp only [coenergyVarContourLHS_apply]
      exact (Real.rpow_le_rpow_of_exponent_le hquot (hn_lb w hw)).trans
        (le_add_of_nonneg_left
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w)) _))
  have htop : Tendsto (coenergyVarContourLHS b₁ b₂ n h) atTop (nhds 0) := by
    have hq0 : Tendsto (fun w ↦ |h 0| / invAxisCoenergy b₁ w) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_invAxisCoenergy_atTop hb₁)
    have hq1 : Tendsto (fun w ↦ |h 1| / invAxisCoenergy b₂ w) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_invAxisCoenergy_atTop hb₂)
    have hlim0 := tendsto_coenergyContourLHS_atTop hb₁ hb₂ hn₀ h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun w ↦ add_nonneg
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w)) _)
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w)) _)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hq0.eventually (Iio_mem_nhds zero_lt_one),
      hq1.eventually (Iio_mem_nhds zero_lt_one)] with w hw hle0 hle1
    simp only [coenergyVarContourLHS_apply, coenergyContourLHS_apply]
    exact add_le_add
      (rpow_le_rpow_of_exponent_ge_of_nonneg
        (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₁ w)) hle0.le hn₀ (hn_lb w hw))
      (rpow_le_rpow_of_exponent_ge_of_nonneg
        (div_nonneg (abs_nonneg _) (invAxisCoenergy_nonneg hb₂ w)) hle1.le hn₀ (hn_lb w hw))
  obtain ⟨w, hw_pos, hfw⟩ := exists_pos_eq_one_of_tendsto hcont hzero htop
  refine ⟨w, ⟨hw_pos, hfw⟩, fun w' ⟨hw'_pos, hfw'⟩ ↦ ?_⟩
  rcases lt_trichotomy w' w with hlt | heq | hgt
  · exfalso
    have := varContour_strict_lt_of_le_one hb₁ hb₂ hn_mono hn₀ hn_lb hh hw'_pos hlt hfw'.le
    linarith
  · exact heq
  · exfalso
    have := varContour_strict_lt_of_le_one hb₁ hb₂ hn_mono hn₀ hn_lb hh hw_pos hgt hfw.le
    linarith

/-- Smooth variable-exponent non-uniqueness counterexample: there exists a smooth (`C^∞`) exponent
profile `n : ℝ → ℝ` with `1 ≤ n w` everywhere such that for `linearBHCurve 1` on both principal
axes and `h = planarVec 1 1 ≠ 0`, the contour equation `coenergyVarContourLHS ... w = 1` has at
least three distinct positive solutions `0 < w₁ < w₂ < w₃`. -/
theorem exists_smooth_varExponent_multiple_solutions :
    IsPrincipalBHCurve (linearBHCurve 1) ∧ planarVec 1 1 ≠ 0 ∧
      ∃ n : ℝ → ℝ, ContDiff ℝ ∞ n ∧ (∀ w : ℝ, 1 ≤ n w) ∧
        ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < w₃ ∧
          coenergyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) n (planarVec 1 1) w₁ = 1 ∧
          coenergyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) n (planarVec 1 1) w₂ = 1 ∧
          coenergyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) n (planarVec 1 1) w₃ = 1 := by
  have hb : IsPrincipalBHCurve (linearBHCurve 1) := isPrincipalBHCurve_linearBHCurve one_ne_zero
  have hh : planarVec 1 1 ≠ 0 := planarVec_ne_zero_iff.2 (Or.inl one_ne_zero)
  let n : ℝ → ℝ := fun w ↦ 1 + 4 / (1 + 1000 * (w - 1) ^ 2)
  have hden_pos (w : ℝ) : 0 < 1 + 1000 * (w - 1) ^ 2 := by nlinarith [sq_nonneg (w - 1)]
  have hn_smooth : ContDiff ℝ ∞ n :=
    contDiff_const.add (contDiff_const.div
      (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))
      fun w ↦ (hden_pos w).ne')
  have hn_ge_one (w : ℝ) : 1 ≤ n w :=
    le_add_of_nonneg_right (div_nonneg (by norm_num) (hden_pos w).le)
  let F : ℝ → ℝ := coenergyVarContourLHS (linearBHCurve 1) (linearBHCurve 1) n (planarVec 1 1)
  have hF_cont : ContinuousOn F (Set.Ioi 0) := by
    have hc : ContinuousOn (fun w ↦ (|(planarVec 1 1) 0| /
        invAxisCoenergy (linearBHCurve 1) w) ^ n w) (Set.Ioi 0) :=
      (continuousOn_const.div (continuous_invAxisCoenergy hb).continuousOn
        fun w hw ↦ ((invAxisCoenergy_pos_iff hb).2 hw).ne').rpow hn_smooth.continuous.continuousOn
        fun w _ ↦ Or.inr (zero_lt_one.trans_le (hn_ge_one w))
    have hc' : ContinuousOn (fun w ↦ (|(planarVec 1 1) 1| /
        invAxisCoenergy (linearBHCurve 1) w) ^ n w) (Set.Ioi 0) :=
      (continuousOn_const.div (continuous_invAxisCoenergy hb).continuousOn
        fun w hw ↦ ((invAxisCoenergy_pos_iff hb).2 hw).ne').rpow hn_smooth.continuous.continuousOn
        fun w _ ↦ Or.inr (zero_lt_one.trans_le (hn_ge_one w))
    exact hc.add hc'
  have hF_val {w : ℝ} (hw : 0 < w) : F w = 2 * (1 / (2 * w)) ^ (n w / 2) := by
    have hinv : invAxisCoenergy (linearBHCurve 1) w = Real.sqrt (2 * w) := by
      simpa using invAxisCoenergy_linearBHCurve zero_lt_one hw.le
    have hterm : (1 / Real.sqrt (2 * w)) ^ n w = (1 / (2 * w)) ^ (n w / 2) := by
      have hsq : 1 / Real.sqrt (2 * w) = (1 / (2 * w)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, one_div,
          ← Real.inv_rpow (mul_nonneg zero_le_two hw.le), ← one_div]
      rw [hsq, ← Real.rpow_mul (div_nonneg zero_le_one (mul_nonneg zero_le_two hw.le)),
        one_div_mul_eq_div]
    simp only [F, coenergyVarContourLHS_apply, planarVec_apply_zero, planarVec_apply_one, abs_one,
      hinv, hterm]
    ring
  have hF_half : 1 < F (1 / 2) := by
    rw [hF_val (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hF_one : F 1 < 1 := by
    rw [hF_val zero_lt_one]
    have hn1 : n 1 / 2 = 5 / 2 := by dsimp [n]; norm_num
    rw [hn1]
    have hnn : 0 ≤ 2 * (1 / (2 * (1 : ℝ))) ^ (5 / 2 : ℝ) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num) _)
    have hsq : (2 * (1 / (2 * (1 : ℝ))) ^ (5 / 2 : ℝ)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ _)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  have hF_five_fourths : 1 < F (5 / 4) := by
    rw [hF_val (by norm_num : (0 : ℝ) < 5 / 4)]
    have hn_le : n (5 / 4) / 2 ≤ 3 / 5 := by dsimp [n]; norm_num
    have hbase_le : (2 / 5 : ℝ) ^ (3 / 5 : ℝ) ≤ (1 / (2 * (5 / 4 : ℝ))) ^ (n (5 / 4) / 2) := by
      rw [show (1 / (2 * (5 / 4 : ℝ)) : ℝ) = 2 / 5 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn_le
    have hgt : 1 < 2 * (2 / 5 : ℝ) ^ (3 / 5 : ℝ) := by
      have hpow : (1 : ℝ) ^ 5 < (2 * (2 / 5 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ _)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5
        (mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num) _)) hpow
    linarith
  have hF_nine_halves : F (9 / 2) < 1 := by
    rw [hF_val (by norm_num : (0 : ℝ) < 9 / 2)]
    have hn_ge : (1 / 2 : ℝ) ≤ n (9 / 2) / 2 := by linarith [hn_ge_one (9 / 2)]
    have hbase_le :
        (1 / (2 * (9 / 2 : ℝ))) ^ (n (9 / 2) / 2) ≤ (1 / 9 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1 / (2 * (9 / 2 : ℝ)) : ℝ) = 1 / 9 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hn_ge
    have hsqrt9 : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨w₁, hw₁_mem, hFw₁⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (hF_cont.mono fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1) ⟨hF_one.le, hF_half.le⟩
  obtain ⟨w₂, hw₂_mem, hFw₂⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 5 / 4)
    (hF_cont.mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1) ⟨hF_one.le, hF_five_fourths.le⟩
  obtain ⟨w₃, hw₃_mem, hFw₃⟩ := intermediate_value_Icc' (by norm_num : (5 / 4 : ℝ) ≤ 9 / 2)
    (hF_cont.mono fun x hx ↦ lt_of_lt_of_le (by norm_num) hx.1)
    ⟨hF_nine_halves.le, hF_five_fourths.le⟩
  have hw₁_lt_one : w₁ < 1 := lt_of_le_of_ne hw₁_mem.2 fun h1 ↦ by subst h1; linarith
  have hw₂_lt : w₂ < 5 / 4 := lt_of_le_of_ne hw₂_mem.2 fun h1 ↦ by subst h1; linarith
  exact ⟨hb, hh, n, hn_smooth, hn_ge_one, w₁, w₂, w₃,
    lt_of_lt_of_le (by norm_num) hw₁_mem.1,
    lt_of_lt_of_le hw₁_lt_one hw₂_mem.1,
    lt_of_lt_of_le hw₂_lt hw₃_mem.1,
    hFw₁, hFw₂, hFw₃⟩

end VariableExponent

/-! ### 4. Contour and Coenergy Functional Convexity -/

section ContourAndAxisConvexity

/-- For any positive coenergy level `s > 0` with `1 ≤ n s`, the variable-exponent contour sublevel
set `{h | coenergyVarContourLHS b₁ b₂ n h s ≤ 1}` is convex. -/
theorem convex_coenergyVarSublevel {b₁ b₂ n : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {s : ℝ} (hs : 0 < s) (hn : 1 ≤ n s) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | coenergyVarContourLHS b₁ b₂ n h s ≤ 1} :=
  convex_weightedLpSublevel ((invAxisCoenergy_pos_iff hb₁).2 hs)
    ((invAxisCoenergy_pos_iff hb₂).2 hs) hn

/-- For any positive coenergy level `s > 0`, the `n = ∞` contour sublevel set
`{h | coenergyLinftyContourLHS b₁ b₂ h s ≤ 1}` is convex. -/
theorem convex_coenergyLinftySublevel {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {s : ℝ} (hs : 0 < s) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | coenergyLinftyContourLHS b₁ b₂ h s ≤ 1} :=
  convex_weightedLinftySublevel ((invAxisCoenergy_pos_iff hb₁).2 hs)
    ((invAxisCoenergy_pos_iff hb₂).2 hs)

/-- Along the first principal axis (`h₁ ≠ 0`), for any positive exponent profile `0 < n w` on
`(0, ∞)`, `w = axisCoenergy b₁ h₁` is the unique positive root of
`coenergyVarContourLHS b₁ b₂ n (planarVec h₁ 0) w = 1`. -/
theorem coenergyVarContourLHS_planarVec_zero_eq_one_iff {b₁ b₂ n : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hn : ∀ w > 0, 0 < n w)
    {h₁ : ℝ} (hh₁ : h₁ ≠ 0) {w : ℝ} :
    0 < w ∧ coenergyVarContourLHS b₁ b₂ n (planarVec h₁ 0) w = 1 ↔ w = axisCoenergy b₁ h₁ := by
  refine ⟨fun ⟨hw, heq⟩ ↦ ?_, ?_⟩
  · have hnw : 0 < n w := hn w hw
    rw [coenergyVarContourLHS_apply, planarVec_apply_zero, planarVec_apply_one, abs_zero,
      zero_div, Real.zero_rpow hnw.ne', add_zero] at heq
    have hu_pos : 0 < invAxisCoenergy b₁ w := (invAxisCoenergy_pos_iff hb₁).2 hw
    have hdiv_pos : 0 < |h₁| / invAxisCoenergy b₁ w := div_pos (abs_pos.2 hh₁) hu_pos
    have hdiv_eq : |h₁| / invAxisCoenergy b₁ w = 1 := by
      have hpow := congrArg (fun x : ℝ ↦ x ^ (n w)⁻¹) heq
      simpa [← Real.rpow_mul hdiv_pos.le, mul_inv_cancel₀ hnw.ne'] using hpow
    have hu_eq : invAxisCoenergy b₁ w = |h₁| := (div_eq_one_iff_eq hu_pos.ne').1 hdiv_eq |>.symm
    rw [← axisCoenergy_invAxisCoenergy hb₁ hw.le, hu_eq, axisCoenergy_abs hb₁]
  · rintro rfl
    have hw : 0 < axisCoenergy b₁ h₁ := (axisCoenergy_pos_iff hb₁).2 hh₁
    refine ⟨hw, ?_⟩
    rw [coenergyVarContourLHS_apply, planarVec_apply_zero, planarVec_apply_one,
      invAxisCoenergy_axisCoenergy_abs hb₁ h₁, div_self (abs_ne_zero.2 hh₁), Real.one_rpow,
      abs_zero, zero_div, Real.zero_rpow (hn _ hw).ne', add_zero]

/-- Along the second principal axis (`h₂ ≠ 0`), for any positive exponent profile `0 < n w` on
`(0, ∞)`, `w = axisCoenergy b₂ h₂` is the unique positive root of
`coenergyVarContourLHS b₁ b₂ n (planarVec 0 h₂) w = 1`. -/
theorem coenergyVarContourLHS_zero_planarVec_eq_one_iff {b₁ b₂ n : ℝ → ℝ}
    (hb₂ : IsPrincipalBHCurve b₂) (hn : ∀ w > 0, 0 < n w)
    {h₂ : ℝ} (hh₂ : h₂ ≠ 0) {w : ℝ} :
    0 < w ∧ coenergyVarContourLHS b₁ b₂ n (planarVec 0 h₂) w = 1 ↔ w = axisCoenergy b₂ h₂ := by
  refine ⟨fun ⟨hw, heq⟩ ↦ ?_, ?_⟩
  · have hnw : 0 < n w := hn w hw
    rw [coenergyVarContourLHS_apply, planarVec_apply_zero, planarVec_apply_one, abs_zero,
      zero_div, Real.zero_rpow hnw.ne', zero_add] at heq
    have hu_pos : 0 < invAxisCoenergy b₂ w := (invAxisCoenergy_pos_iff hb₂).2 hw
    have hdiv_pos : 0 < |h₂| / invAxisCoenergy b₂ w := div_pos (abs_pos.2 hh₂) hu_pos
    have hdiv_eq : |h₂| / invAxisCoenergy b₂ w = 1 := by
      have hpow := congrArg (fun x : ℝ ↦ x ^ (n w)⁻¹) heq
      simpa [← Real.rpow_mul hdiv_pos.le, mul_inv_cancel₀ hnw.ne'] using hpow
    have hu_eq : invAxisCoenergy b₂ w = |h₂| := (div_eq_one_iff_eq hu_pos.ne').1 hdiv_eq |>.symm
    rw [← axisCoenergy_invAxisCoenergy hb₂ hw.le, hu_eq, axisCoenergy_abs hb₂]
  · rintro rfl
    have hw : 0 < axisCoenergy b₂ h₂ := (axisCoenergy_pos_iff hb₂).2 hh₂
    refine ⟨hw, ?_⟩
    rw [coenergyVarContourLHS_apply, planarVec_apply_zero, planarVec_apply_one,
      invAxisCoenergy_axisCoenergy_abs hb₂ h₂, div_self (abs_ne_zero.2 hh₂), Real.one_rpow,
      abs_zero, zero_div, Real.zero_rpow (hn _ hw).ne', zero_add]

/-- For constant exponent `1 ≤ n`, every sublevel set `{h | implicitCoenergy b₁ b₂ n h ≤ s}` is
convex in `ℝ²`. -/
theorem convex_sublevel_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 ≤ n) (s : ℝ) :
    Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h ≤ s} := by
  have hn_pos : 0 < n := zero_lt_one.trans_le hn
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hemp : {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h ≤ s} = ∅ := by
      ext h; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hs.trans_le (implicitCoenergy_nonneg hb₁ hb₂ hn_pos h)
    rw [hemp]; exact convex_empty
  · have hsing : {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h ≤ 0} = {0} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hle ↦ (implicitCoenergy_eq_zero_iff hb₁ hb₂ hn_pos).1
        (le_antisymm hle (implicitCoenergy_nonneg hb₁ hb₂ hn_pos h)),
        fun h0 ↦ by rw [h0, implicitCoenergy_zero]⟩
    rw [hsing]; exact convex_singleton 0
  · have hset : {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h ≤ s} =
        {h : EuclideanSpace ℝ (Fin 2) |
          (|h 0| / invAxisCoenergy b₁ s) ^ n + (|h 1| / invAxisCoenergy b₂ s) ^ n ≤ 1} := by
      ext h; exact implicitCoenergy_le_iff hb₁ hb₂ hn_pos h hs
    rw [hset]
    exact convex_weightedLpSublevel ((invAxisCoenergy_pos_iff hb₁).2 hs)
      ((invAxisCoenergy_pos_iff hb₂).2 hs) hn

/-- For any principal B--H curves `b₁, b₂`, positive exponent `n > 0`, and positive coenergy level
`s > 0`, the exact equality level set `{h | implicitCoenergy b₁ b₂ n h = s}` is not convex. -/
theorem not_convex_levelSet_implicitCoenergy {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n s : ℝ}
    (hn : 0 < n) (hs : 0 < s) :
    ¬ Convex ℝ {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h = s} := by
  intro hconv
  set x : EuclideanSpace ℝ (Fin 2) := planarVec (invAxisCoenergy b₁ s) 0
  have hx : x ∈ {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h = s} := by
    change implicitCoenergy b₁ b₂ n (planarVec (invAxisCoenergy b₁ s) 0) = s
    rw [implicitCoenergy_planarVec_zero hb₁ hb₂ hn, axisCoenergy_invAxisCoenergy hb₁ hs.le]
  have hnx : -x ∈ {h : EuclideanSpace ℝ (Fin 2) | implicitCoenergy b₁ b₂ n h = s} := by
    change implicitCoenergy b₁ b₂ n (-x) = s
    rwa [implicitCoenergy_neg]
  have hmid := hconv hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [smul_neg, add_neg_cancel] at hmid
  change implicitCoenergy b₁ b₂ n 0 = s at hmid
  rw [implicitCoenergy_zero] at hmid
  exact hs.ne hmid

/-- For constant exponent `1 ≤ n`, restricting `implicitCoenergy b₁ b₂ n` to the first principal
axis yields a convex function on `ℝ`. -/
theorem convexOn_implicitCoenergy_slice_fst {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (fun h₁ : ℝ ↦ implicitCoenergy b₁ b₂ n (planarVec h₁ 0)) := by
  rw [show (fun h₁ : ℝ ↦ implicitCoenergy b₁ b₂ n (planarVec h₁ 0)) = axisCoenergy b₁ from
    funext (implicitCoenergy_planarVec_zero hb₁ hb₂ (zero_lt_one.trans_le hn))]
  exact convexOn_axisCoenergy hb₁

/-- For constant exponent `1 ≤ n`, restricting `implicitCoenergy b₁ b₂ n` to the second principal
axis yields a convex function on `ℝ`. -/
theorem convexOn_implicitCoenergy_slice_snd {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂) {n : ℝ} (hn : 1 ≤ n) :
    ConvexOn ℝ Set.univ (fun h₂ : ℝ ↦ implicitCoenergy b₁ b₂ n (planarVec 0 h₂)) := by
  rw [show (fun h₂ : ℝ ↦ implicitCoenergy b₁ b₂ n (planarVec 0 h₂)) = axisCoenergy b₂ from
    funext (implicitCoenergy_zero_planarVec hb₁ hb₂ (zero_lt_one.trans_le hn))]
  exact convexOn_axisCoenergy hb₂

end ContourAndAxisConvexity

section ProportionalConvexity

/-- When `invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` for all `w > 0` (`lam > 0`, `n > 0`),
`implicitCoenergy b₁ b₂ n h` equals `axisCoenergy b₂ (weightedLpNorm lam 1 n h)` everywhere. -/
theorem implicitCoenergy_eq_axisCoenergy_weightedLpNorm {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {n lam : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w)
    (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy b₁ b₂ n h = axisCoenergy b₂ (weightedLpNorm lam 1 n h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [implicitCoenergy_zero, weightedLpNorm_zero hn, axisCoenergy_zero]
  · set N := weightedLpNorm lam 1 n h
    have hN : 0 < N := (weightedLpNorm_pos_iff hlam zero_lt_one hn).2 hh
    set w := axisCoenergy b₂ N
    have hw : 0 < w := (axisCoenergy_pos_iff hb₂).2 hN.ne'
    have hu₂ : invAxisCoenergy b₂ w = N := invAxisCoenergy_axisCoenergy hb₂ hN.le
    have hu₁ : invAxisCoenergy b₁ w = lam * N := (hprop w hw).trans (by rw [hu₂])
    refine (implicitCoenergy_eq_iff hb₁ hb₂ hn hh).2 ⟨hw, ?_⟩
    have hrpow := weightedLpNorm_rpow hlam zero_lt_one hn h
    rw [div_one] at hrpow
    rw [coenergyContourLHS_apply, hu₁, hu₂, ← div_div,
      Real.div_rpow (div_nonneg (abs_nonneg _) hlam.le) hN.le,
      Real.div_rpow (abs_nonneg _) hN.le, ← add_div, ← hrpow,
      div_self (Real.rpow_pos_of_pos hN n).ne']

/-- Auxiliary strictly increasing power-coenergy map `ψ(w) = (invAxisCoenergy b₂ w) ^ n` on
`(0, ∞)`, extended by `0` on `(-∞, 0]`. -/
noncomputable def coenergyPsi (b₂ : ℝ → ℝ) (n w : ℝ) : ℝ :=
  if 0 < w then (invAxisCoenergy b₂ w) ^ n else 0

/-- Definitional equation for `coenergyPsi`. -/
theorem coenergyPsi_def (b₂ : ℝ → ℝ) (n w : ℝ) :
    coenergyPsi b₂ n w = if 0 < w then (invAxisCoenergy b₂ w) ^ n else 0 := rfl

/-- `coenergyPsi` vanishes on `(-∞, 0]`. -/
@[simp]
theorem coenergyPsi_of_nonpos {b₂ : ℝ → ℝ} {n w : ℝ} (hw : w ≤ 0) :
    coenergyPsi b₂ n w = 0 := by
  simp [coenergyPsi_def, not_lt.2 hw]

/-- Formula for `coenergyPsi` at `w > 0`. -/
theorem coenergyPsi_of_pos {b₂ : ℝ → ℝ} {n w : ℝ} (hw : 0 < w) :
    coenergyPsi b₂ n w = (invAxisCoenergy b₂ w) ^ n := by
  simp [coenergyPsi_def, hw]

/-- Inverse map `ψ⁻¹(y) = axisCoenergy b₂ (y ^ (1 / n))` on `(0, ∞)`, extended by `0` on
`(-∞, 0]`. -/
noncomputable def coenergyPsiInv (b₂ : ℝ → ℝ) (n y : ℝ) : ℝ :=
  if 0 < y then axisCoenergy b₂ (y ^ (1 / n)) else 0

/-- Definitional equation for `coenergyPsiInv`. -/
theorem coenergyPsiInv_def (b₂ : ℝ → ℝ) (n y : ℝ) :
    coenergyPsiInv b₂ n y = if 0 < y then axisCoenergy b₂ (y ^ (1 / n)) else 0 := rfl

/-- `coenergyPsiInv` vanishes on `(-∞, 0]`. -/
@[simp]
theorem coenergyPsiInv_of_nonpos {b₂ : ℝ → ℝ} {n y : ℝ} (hy : y ≤ 0) :
    coenergyPsiInv b₂ n y = 0 := by
  simp [coenergyPsiInv_def, not_lt.2 hy]

/-- Formula for `coenergyPsiInv` at `y > 0`. -/
theorem coenergyPsiInv_of_pos {b₂ : ℝ → ℝ} {n y : ℝ} (hy : 0 < y) :
    coenergyPsiInv b₂ n y = axisCoenergy b₂ (y ^ (1 / n)) := by
  simp [coenergyPsiInv_def, hy]

/-- `coenergyPsi b₂ n` is strictly increasing on `[0, ∞)` for `n > 0`. -/
theorem strictMonoOn_coenergyPsi {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (coenergyPsi b₂ n) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hw₂_pos : 0 < w₂ := lt_of_le_of_lt hw₁ hlt
  rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos
  · rw [coenergyPsi_of_nonpos le_rfl, coenergyPsi_of_pos hw₂_pos]
    exact Real.rpow_pos_of_pos ((invAxisCoenergy_pos_iff hb₂).2 hw₂_pos) n
  · rw [coenergyPsi_of_pos hw₁_pos, coenergyPsi_of_pos hw₂_pos]
    exact Real.rpow_lt_rpow (invAxisCoenergy_nonneg hb₂ w₁)
      (strictMonoOn_invAxisCoenergy hb₂ hw₁ hw₂ hlt) hn

/-- Left inverse identity `coenergyPsiInv b₂ n (coenergyPsi b₂ n w) = w` on `[0, ∞)`. -/
theorem coenergyPsiInv_coenergyPsi {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {n : ℝ} (hn : 0 < n) {w : ℝ} (hw : 0 ≤ w) :
    coenergyPsiInv b₂ n (coenergyPsi b₂ n w) = w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · simp
  · have hu : 0 < invAxisCoenergy b₂ w := (invAxisCoenergy_pos_iff hb₂).2 hw_pos
    have hy : 0 < (invAxisCoenergy b₂ w) ^ n := Real.rpow_pos_of_pos hu n
    rw [coenergyPsi_of_pos hw_pos, coenergyPsiInv_of_pos hy, ← Real.rpow_mul hu.le,
      mul_one_div_cancel hn.ne', Real.rpow_one, axisCoenergy_invAxisCoenergy hb₂ hw]

/-- Right inverse identity `coenergyPsi b₂ n (coenergyPsiInv b₂ n y) = y` on `[0, ∞)`. -/
theorem coenergyPsi_coenergyPsiInv {b₂ : ℝ → ℝ} (hb₂ : IsPrincipalBHCurve b₂)
    {n : ℝ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    coenergyPsi b₂ n (coenergyPsiInv b₂ n y) = y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp
  · have hr : 0 < y ^ (1 / n) := Real.rpow_pos_of_pos hy_pos _
    have hw : 0 < axisCoenergy b₂ (y ^ (1 / n)) := (axisCoenergy_pos_iff hb₂).2 hr.ne'
    rw [coenergyPsiInv_of_pos hy_pos, coenergyPsi_of_pos hw,
      invAxisCoenergy_axisCoenergy hb₂ hr.le, ← Real.rpow_mul hy_pos.le,
      one_div_mul_cancel hn.ne', Real.rpow_one]

/-- Explicit closed-form representation `w_*(h) = ψ⁻¹(lam ^ (-n) * |h 0| ^ n + |h 1| ^ n)` when
`invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w` for all `w > 0`. -/
theorem implicitCoenergy_eq_coenergyPsiInv {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {n lam : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w)
    (h : EuclideanSpace ℝ (Fin 2)) :
    implicitCoenergy b₁ b₂ n h = coenergyPsiInv b₂ n (lam ^ (-n) * |h 0| ^ n + |h 1| ^ n) := by
  rw [implicitCoenergy_eq_axisCoenergy_weightedLpNorm hb₁ hb₂ hn hlam hprop h]
  have hsum : lam ^ (-n) * |h 0| ^ n + |h 1| ^ n =
      (|h 0| / lam) ^ n + (|h 1| / 1) ^ n := by
    rw [Real.rpow_neg hlam.le, inv_mul_eq_div, ← Real.div_rpow (abs_nonneg _) hlam.le, div_one]
  rw [hsum]
  rcases eq_or_ne h 0 with rfl | hh
  · rw [weightedLpNorm_zero hn, axisCoenergy_zero]
    simp [Real.zero_rpow hn.ne']
  · have hy : 0 < (|h 0| / lam) ^ n + (|h 1| / 1) ^ n := by
      rw [← weightedLpNorm_rpow hlam zero_lt_one hn h]
      exact Real.rpow_pos_of_pos ((weightedLpNorm_pos_iff hlam zero_lt_one hn).2 hh) n
    rw [coenergyPsiInv_of_pos hy, weightedLpNorm_apply]

/-- Counterexample refuting the uninverted positive exponent `lam ^ n` in `ψ⁻¹(lam ^ n |h₁|^n +
|h₂|^n)`: for `b₁ = linearBHCurve 2`, `b₂ = linearBHCurve 1`, `lam = 2`, `n = 2`, and
`h = planarVec 2 0`, all standing assumptions hold while `implicitCoenergy = 1 / 2 ≠ 8`. -/
theorem eq_special_pos_exponent_counterexample :
    IsPrincipalBHCurve (linearBHCurve 2) ∧
      IsPrincipalBHCurve (linearBHCurve 1) ∧
      (∀ w > 0, invAxisCoenergy (linearBHCurve 2) w =
        2 * invAxisCoenergy (linearBHCurve 1) w) ∧
      implicitCoenergy (linearBHCurve 2) (linearBHCurve 1) 2 (planarVec 2 0) ≠
        coenergyPsiInv (linearBHCurve 1) 2
          ((2 : ℝ) ^ (2 : ℝ) * |(planarVec 2 0) 0| ^ (2 : ℝ) +
            |(planarVec 2 0) 1| ^ (2 : ℝ)) := by
  have hb₁ : IsPrincipalBHCurve (linearBHCurve 2) := isPrincipalBHCurve_linearBHCurve two_ne_zero
  have hb₂ : IsPrincipalBHCurve (linearBHCurve 1) := isPrincipalBHCurve_linearBHCurve one_ne_zero
  refine ⟨hb₁, hb₂, fun w hw ↦ ?_, ?_⟩
  · rw [invAxisCoenergy_linearBHCurve zero_lt_two hw.le,
      invAxisCoenergy_linearBHCurve zero_lt_one hw.le, one_mul]
  · have hlhs : implicitCoenergy (linearBHCurve 2) (linearBHCurve 1) 2 (planarVec 2 0) = 1 / 2 := by
      rw [implicitCoenergy_planarVec_zero hb₁ hb₂ zero_lt_two 2, axisCoenergy_linearBHCurve]
      norm_num
    have hrhs : coenergyPsiInv (linearBHCurve 1) 2
        ((2 : ℝ) ^ (2 : ℝ) * |(planarVec 2 0) 0| ^ (2 : ℝ) +
          |(planarVec 2 0) 1| ^ (2 : ℝ)) = 8 := by
      have harg : (2 : ℝ) ^ (2 : ℝ) * |(planarVec 2 0) 0| ^ (2 : ℝ) +
          |(planarVec 2 0) 1| ^ (2 : ℝ) = 16 := by
        rw [planarVec_apply_zero, planarVec_apply_one]; norm_num
      rw [harg, coenergyPsiInv_of_pos (by norm_num : (0 : ℝ) < 16),
        show (16 : ℝ) ^ (1 / (2 : ℝ)) = 4 by
          rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)],
        axisCoenergy_linearBHCurve]
      norm_num
    rw [hlhs, hrhs]; norm_num

/-- Global convexity of `implicitCoenergy b₁ b₂ n` on `ℝ²` for constant exponent `1 ≤ n` when the
inverse principal-axis coenergies are proportional (`invAxisCoenergy b₁ w = lam * invAxisCoenergy
b₂ w` for all `w > 0` with `0 < lam`). -/
theorem convexOn_implicitCoenergy_of_proportional {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IsPrincipalBHCurve b₁) (hb₂ : IsPrincipalBHCurve b₂)
    {n lam : ℝ} (hn : 1 ≤ n) (hlam : 0 < lam)
    (hprop : ∀ w > 0, invAxisCoenergy b₁ w = lam * invAxisCoenergy b₂ w) :
    ConvexOn ℝ Set.univ (implicitCoenergy b₁ b₂ n) := by
  have hn_pos : 0 < n := zero_lt_one.trans_le hn
  rw [show implicitCoenergy b₁ b₂ n = fun h ↦ axisCoenergy b₂ (weightedLpNorm lam 1 n h) from
    funext (implicitCoenergy_eq_axisCoenergy_weightedLpNorm hb₁ hb₂ hn_pos hlam hprop)]
  have hnorm_conv := convexOn_weightedLpNorm hlam zero_lt_one hn
  have haxis_conv := convexOn_axisCoenergy hb₂
  have haxis_mono := (strictMonoOn_axisCoenergy hb₂).monotoneOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnx : 0 ≤ weightedLpNorm lam 1 n x := weightedLpNorm_nonneg hlam zero_lt_one n x
  have hny : 0 ≤ weightedLpNorm lam 1 n y := weightedLpNorm_nonneg hlam zero_lt_one n y
  have hcomb_nn : 0 ≤ a * weightedLpNorm lam 1 n x + b * weightedLpNorm lam 1 n y :=
    add_nonneg (mul_nonneg ha hnx) (mul_nonneg hb hny)
  have hnorm_le : weightedLpNorm lam 1 n (a • x + b • y) ≤
      a * weightedLpNorm lam 1 n x + b * weightedLpNorm lam 1 n y :=
    hnorm_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  calc
    axisCoenergy b₂ (weightedLpNorm lam 1 n (a • x + b • y)) ≤
        axisCoenergy b₂ (a * weightedLpNorm lam 1 n x + b * weightedLpNorm lam 1 n y) :=
      haxis_mono (weightedLpNorm_nonneg hlam zero_lt_one n _) hcomb_nn hnorm_le
    _ ≤ a • axisCoenergy b₂ (weightedLpNorm lam 1 n x) +
          b • axisCoenergy b₂ (weightedLpNorm lam 1 n y) :=
      haxis_conv.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Non-vacuity witness on genuinely nonlinear, non-quadratic saturating B--H curves:
`b₁ s = 2⁻¹ * saturatingBHCurve 1 1 (2⁻¹ * s)` and `b₂ = saturatingBHCurve 1 1` satisfy all
hypotheses of `convexOn_implicitCoenergy_of_proportional` with `n = 13 / 3` and `lam = 2`. -/
theorem saturatingBHCurve_proportional_convexOn :
    IsPrincipalBHCurve (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) ∧
      IsPrincipalBHCurve (saturatingBHCurve 1 1) ∧
      (1 : ℝ) ≤ 13 / 3 ∧
      (0 : ℝ) < 2 ∧
      (∀ w > 0,
        invAxisCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
          2 * invAxisCoenergy (saturatingBHCurve 1 1) w) ∧
      ConvexOn ℝ Set.univ
        (implicitCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s))
          (saturatingBHCurve 1 1) (13 / 3)) := by
  have hb₂ : IsPrincipalBHCurve (saturatingBHCurve 1 1) :=
    isPrincipalBHCurve_saturatingBHCurve zero_lt_one zero_le_one
  have hb₁ : IsPrincipalBHCurve (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) :=
    hb₂.rescale zero_lt_two
  have hn : (1 : ℝ) ≤ 13 / 3 := by norm_num
  have hprop : ∀ w > 0,
      invAxisCoenergy (fun s ↦ (2 : ℝ)⁻¹ * saturatingBHCurve 1 1 ((2 : ℝ)⁻¹ * s)) w =
        2 * invAxisCoenergy (saturatingBHCurve 1 1) w :=
    fun w _ ↦ invAxisCoenergy_rescale hb₂ zero_lt_two w
  exact ⟨hb₁, hb₂, hn, zero_lt_two, hprop,
    convexOn_implicitCoenergy_of_proportional hb₁ hb₂ hn zero_lt_two hprop⟩

end ProportionalConvexity

end MagneticAnisotropy

end Papers.arxiv_2311_02380
