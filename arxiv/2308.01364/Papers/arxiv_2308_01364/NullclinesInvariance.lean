module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga,
   Josep Sardanyés, Daniel Pérez-Palau, "Dispersal-enhanced resilience in two-patch
   metapopulations: origin's instability type matters", arXiv:2308.01364 (v2),
   https://arxiv.org/abs/2308.01364, DOI: https://doi.org/10.1007/s12064-023-00411-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2308_01364.Defs
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nullclines, Positive Invariance, and Forward Well-Posedness (`arXiv:2308.01364v2`, Section 2.1)

This module formalizes the nullcline geometry, positive invariance, and global forward ODE
well-posedness results of Section 2.1 (`lem:RI` and `rmk:pir`) in Marc Jorba-Cuscó, Ruth I.
Oliva-Zúniga, Josep Sardanyés, and Daniel Pérez-Palau, *Optimal dispersal and diffusion-enhanced
robustness in two-patch metapopulations: origin's saddle-source nature matters*
(`arXiv:2308.01364v2`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_01364.metapopField_fst_eq_sub_vertNullcline`,
  `Papers.arxiv_2308_01364.metapopField_snd_eq_sub_horizNullcline`,
  `Papers.arxiv_2308_01364.vertNullcline_zero`,
  `Papers.arxiv_2308_01364.vertNullcline_one_sub`,
  `Papers.arxiv_2308_01364.horizNullcline_zero`,
  `Papers.arxiv_2308_01364.horizNullcline_intercept`,
  `Papers.arxiv_2308_01364.hasDerivAt_vertNullcline_intercept`,
  `Papers.arxiv_2308_01364.hasDerivAt_horizNullcline_intercept`: exact nullcline factorizations,
  axis intercepts, and intercept derivatives.
- `Papers.arxiv_2308_01364.coexistenceEq_mem_posNullclineRegion`,
  `Papers.arxiv_2308_01364.isCompact_nullclineRegion`,
  `Papers.arxiv_2308_01364.isCompact_posNullclineRegion`: coexistence equilibrium containment and
  compactness of the nullcline-enclosed regions.
- `Papers.arxiv_2308_01364.isPositivelyInvariant_nullclineRegion`,
  `Papers.arxiv_2308_01364.isPositivelyInvariant_closedQuadrant`,
  `Papers.arxiv_2308_01364.isPositivelyInvariant_openQuadrant`,
  `Papers.arxiv_2308_01364.isPositivelyInvariant_closedThirdQuadrant`,
  `Papers.arxiv_2308_01364.isPositivelyInvariant_posNullclineRegion`,
  `Papers.arxiv_2308_01364.isPositivelyInvariant_Icc_prod`: positive invariance via smooth
  one-sided quadratic barrier functions and compact trapping rectangles.
- `Papers.arxiv_2308_01364.nullclineRegion_not_subset_closedQuadrant_iff`,
  `Papers.arxiv_2308_01364.rmk_pir_containment_counterexample`: exact characterization of when
  `nullclineRegion r k D` fails to lie in `closedQuadrant` (`D < 1 ∨ D < r`).
- `Papers.arxiv_2308_01364.existsUnique_globalForwardODESol_closedQuadrant`,
  `Papers.arxiv_2308_01364.existsUnique_globalForwardODESol_openQuadrant`: global forward
  existence and uniqueness on `[0, ∞)` in `closedQuadrant` and `openQuadrant`.

## Source correspondence

- `lem:RI` (`def_arXive.tex:281-322`): `metapopField_fst_eq_sub_vertNullcline`,
  `metapopField_snd_eq_sub_horizNullcline`, `vertNullcline_one_sub`, `horizNullcline_intercept`,
  `hasDerivAt_vertNullcline_intercept`, `hasDerivAt_horizNullcline_intercept`,
  `isCompact_nullclineRegion`, `isPositivelyInvariant_nullclineRegion`.
- `rmk:pir` (`def_arXive.tex:340-346`): `isPositivelyInvariant_closedQuadrant`,
  `isPositivelyInvariant_openQuadrant`, `isPositivelyInvariant_posNullclineRegion`,
  `nullclineRegion_not_subset_closedQuadrant_iff`, `rmk_pir_containment_counterexample`.

## Formalization Notes

In `def_arXive.tex:295-297`, the derivatives of `g_v` and `g_h` at their nonzero axis intercepts
`N₁ = (1 - D, 0)` and `N₂ = (0, k (r - D) / r)` are printed with misplaced `D` factors; the
exact slopes are `(1 - D) / D` and `(r - D) / D` (`hasDerivAt_vertNullcline_intercept` and
`hasDerivAt_horizNullcline_intercept`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2308_01364

/-! ### 1. Nullcline Equations, Intercepts, Derivatives, and Compactness -/

/-- For `D ≠ 0`, the first component of `metapopField r k D p` factors as
`D * (p.2 - vertNullcline D p.1)`. -/
theorem metapopField_fst_eq_sub_vertNullcline {r k D : ℝ} (hD : D ≠ 0) (p : ℝ × ℝ) :
    (metapopField r k D p).1 = D * (p.2 - vertNullcline D p.1) := by
  rw [metapopField_fst, vertNullcline_apply]
  field_simp [hD]
  ring

/-- For `D ≠ 0`, the second component of `metapopField r k D p` factors as
`D * (p.1 - horizNullcline r k D p.2)`. -/
theorem metapopField_snd_eq_sub_horizNullcline {r k D : ℝ} (hD : D ≠ 0) (p : ℝ × ℝ) :
    (metapopField r k D p).2 = D * (p.1 - horizNullcline r k D p.2) := by
  rw [metapopField_snd, horizNullcline_apply]
  field_simp [hD]
  ring

/-- The vertical nullcline passes through the origin: `vertNullcline D 0 = 0`. -/
theorem vertNullcline_zero (D : ℝ) : vertNullcline D 0 = 0 := by
  simp [vertNullcline_apply]

/-- The vertical nullcline vanishes at `x₁ = 1 - D`. -/
theorem vertNullcline_one_sub (D : ℝ) : vertNullcline D (1 - D) = 0 := by
  rw [vertNullcline_apply]
  ring_nf

/-- The horizontal nullcline passes through the origin: `horizNullcline r k D 0 = 0`. -/
theorem horizNullcline_zero (r k D : ℝ) : horizNullcline r k D 0 = 0 := by
  simp [horizNullcline_apply]

/-- The horizontal nullcline vanishes at `x₂ = k * (r - D) / r` for `r ≠ 0` and `D ≠ 0`. -/
theorem horizNullcline_intercept {r k D : ℝ} (hr : r ≠ 0) (hD : D ≠ 0) :
    horizNullcline r k D (k * (r - D) / r) = 0 := by
  rw [horizNullcline_apply]
  field_simp [hr, hD]
  ring

/-- Derivative of `vertNullcline D` at any `x₁ : ℝ`. -/
theorem hasDerivAt_vertNullcline (D x₁ : ℝ) :
    HasDerivAt (vertNullcline D) ((2 * x₁ - (1 - D)) / D) x₁ := by
  rw [vertNullcline_def]
  have hnum : HasDerivAt (fun z : ℝ ↦ z ^ 2 - (1 - D) * z) (2 * x₁ - (1 - D)) x₁ := by
    have hp := (hasDerivAt_pow 2 x₁).sub ((hasDerivAt_id x₁).const_mul (1 - D))
    exact hp.congr_deriv (by ring)
  exact (hnum.div_const D).congr_deriv (by ring)

/-- Derivative of `vertNullcline D` at the origin. -/
theorem hasDerivAt_vertNullcline_zero (D : ℝ) :
    HasDerivAt (vertNullcline D) ((D - 1) / D) 0 := by
  convert hasDerivAt_vertNullcline D 0 using 1
  ring

/-- Exact derivative of `vertNullcline D` at the nonzero intercept `1 - D`. -/
theorem hasDerivAt_vertNullcline_intercept {D : ℝ} (hD : D ≠ 0) :
    HasDerivAt (vertNullcline D) ((1 - D) / D) (1 - D) := by
  convert hasDerivAt_vertNullcline D (1 - D) using 1
  field_simp [hD]
  ring

/-- Derivative of `horizNullcline r k D` at any `x₂ : ℝ`. -/
theorem hasDerivAt_horizNullcline (r k D x₂ : ℝ) :
    HasDerivAt (horizNullcline r k D) ((2 * (r / k) * x₂ - (r - D)) / D) x₂ := by
  rw [horizNullcline_def]
  have hnum : HasDerivAt (fun z : ℝ ↦ r / k * z ^ 2 - (r - D) * z)
      (2 * (r / k) * x₂ - (r - D)) x₂ := by
    have hp := ((hasDerivAt_pow 2 x₂).const_mul (r / k)).sub
      ((hasDerivAt_id x₂).const_mul (r - D))
    exact hp.congr_deriv (by ring)
  exact (hnum.div_const D).congr_deriv (by ring)

/-- Derivative of `horizNullcline r k D` at the origin. -/
theorem hasDerivAt_horizNullcline_zero (r k D : ℝ) :
    HasDerivAt (horizNullcline r k D) ((D - r) / D) 0 := by
  convert hasDerivAt_horizNullcline r k D 0 using 1
  ring

/-- Exact derivative of `horizNullcline r k D` at the intercept `k * (r - D) / r`. -/
theorem hasDerivAt_horizNullcline_intercept {r k D : ℝ} (hr : r ≠ 0) (hk : k ≠ 0) (hD : D ≠ 0) :
    HasDerivAt (horizNullcline r k D) ((r - D) / D) (k * (r - D) / r) := by
  convert hasDerivAt_horizNullcline r k D (k * (r - D) / r) using 1
  field_simp [hr, hk, hD]
  ring

/-- The coexistence equilibrium `coexistenceEq r k D` lies in `nullclineRegion r k D` for
`r, k, D > 0`. -/
theorem coexistenceEq_mem_nullclineRegion {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    coexistenceEq r k D ∈ nullclineRegion r k D := by
  have heq := metapopField_coexistenceEq hr hk hD.le
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rw [metapopField_fst_eq_sub_vertNullcline hD.ne'] at h1
  rw [metapopField_snd_eq_sub_horizNullcline hD.ne'] at h2
  have hv : vertNullcline D (coexistenceEq r k D).1 = (coexistenceEq r k D).2 := by
    nlinarith [(mul_eq_zero.mp h1).resolve_left hD.ne']
  have hh : horizNullcline r k D (coexistenceEq r k D).2 = (coexistenceEq r k D).1 := by
    nlinarith [(mul_eq_zero.mp h2).resolve_left hD.ne']
  rw [mem_nullclineRegion_iff]
  exact ⟨hv.le, hh.le⟩

/-- The coexistence equilibrium `coexistenceEq r k D` lies in `posNullclineRegion r k D` for
`r, k, D > 0`. -/
theorem coexistenceEq_mem_posNullclineRegion {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    coexistenceEq r k D ∈ posNullclineRegion r k D := by
  rw [posNullclineRegion_def, mem_inter_iff, mem_closedQuadrant_iff]
  exact ⟨coexistenceEq_mem_nullclineRegion hr hk hD,
    (coexistenceEq_fst_pos hr hk hD.le).le, (coexistenceEq_snd_pos hr hk hD.le).le⟩

/-- For `r, k, D > 0`, `nullclineRegion r k D` is compact. -/
theorem isCompact_nullclineRegion {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    IsCompact (nullclineRegion r k D) := by
  rw [nullclineRegion_def]
  have hclosed :
      IsClosed {p : ℝ × ℝ | vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1} :=
    (isClosed_le (by rw [vertNullcline_def]; fun_prop) continuous_snd).inter
      (isClosed_le (by rw [horizNullcline_def]; fun_prop) continuous_fst)
  let R : ℝ := (1 + r * k) / 4
  let B : ℝ := max (1 / 2 + Real.sqrt R) (k / 2 + Real.sqrt (k / r * R))
  have hsub : {p : ℝ × ℝ | vertNullcline D p.1 ≤ p.2 ∧ horizNullcline r k D p.2 ≤ p.1} ⊆
      Icc (-B) B ×ˢ Icc (-B) B := by
    rintro p ⟨hv, hh⟩
    rw [vertNullcline_apply, div_le_iff₀ hD] at hv
    rw [horizNullcline_apply, div_le_iff₀ hD] at hh
    have hsum : p.1 ^ 2 - p.1 + r / k * p.2 ^ 2 - r * p.2 ≤ 0 := by linarith
    have hsq : (p.1 - 1 / 2) ^ 2 + r / k * (p.2 - k / 2) ^ 2 ≤ R := by
      have hid : (p.1 - 1 / 2) ^ 2 + r / k * (p.2 - k / 2) ^ 2 =
          p.1 ^ 2 - p.1 + r / k * p.2 ^ 2 - r * p.2 + (1 + r * k) / 4 := by
        field_simp [hk.ne']
        ring
      dsimp [R]
      linarith
    have hp1_sq : (p.1 - 1 / 2) ^ 2 ≤ R := by
      have hterm : 0 ≤ r / k * (p.2 - k / 2) ^ 2 := by positivity
      linarith
    have hp2_sq : (p.2 - k / 2) ^ 2 ≤ k / r * R := by
      have hterm : 0 ≤ (p.1 - 1 / 2) ^ 2 := sq_nonneg _
      have hrk : r / k * (p.2 - k / 2) ^ 2 ≤ R := by linarith
      calc (p.2 - k / 2) ^ 2 = (k / r) * (r / k * (p.2 - k / 2) ^ 2) := by
            field_simp [hr.ne', hk.ne']
        _ ≤ k / r * R := mul_le_mul_of_nonneg_left hrk (by positivity)
    have h1_abs : |p.1 - 1 / 2| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hp1_sq
    have h2_abs : |p.2 - k / 2| ≤ Real.sqrt (k / r * R) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hp2_sq
    have h1_abs' : |p.1| ≤ 1 / 2 + Real.sqrt R :=
      abs_le.mpr ⟨by linarith [(abs_le.mp h1_abs).1], by linarith [(abs_le.mp h1_abs).2]⟩
    have h2_abs' : |p.2| ≤ k / 2 + Real.sqrt (k / r * R) :=
      abs_le.mpr ⟨by linarith [(abs_le.mp h2_abs).1], by linarith [(abs_le.mp h2_abs).2]⟩
    have hp1B : |p.1| ≤ B := h1_abs'.trans (le_max_left _ _)
    have hp2B : |p.2| ≤ B := h2_abs'.trans (le_max_right _ _)
    exact ⟨⟨(abs_le.mp hp1B).1, (abs_le.mp hp1B).2⟩, ⟨(abs_le.mp hp2B).1, (abs_le.mp hp2B).2⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- For `r, k, D > 0`, `posNullclineRegion r k D` is compact. -/
theorem isCompact_posNullclineRegion {r k D : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 < D) :
    IsCompact (posNullclineRegion r k D) := by
  rw [posNullclineRegion_def, closedQuadrant_def]
  exact (isCompact_nullclineRegion hr hk hD).inter_right (isClosed_Ici.prod isClosed_Ici)

/-! ### 2. Smooth Barrier Grönwall Helper and Positive Invariance (`lem:RI`, `rmk:pir`) -/

private lemma hasDerivAt_sq_max_zero (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ max z 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : (fun z : ℝ ↦ max z 0 ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      simp [max_eq_right hz.le]
    rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with z hz
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
    rw [sub_zero, max_self, zero_pow two_ne_zero, sub_zero, smul_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    have hle : |max z 0| ≤ |z| := by
      rcases le_total z 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]
    calc |max z 0| ^ 2 ≤ |z| ^ 2 := by gcongr
      _ = |z| * |z| := sq |z|
      _ ≤ c * |z| := mul_le_mul_of_nonneg_right hz.le (abs_nonneg z)
  · have hEq : (fun z : ℝ ↦ max z 0 ^ 2) =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      simp [max_eq_left hz.le]
    rw [max_eq_left hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq hEq

private lemma max_zero_mul_self (u : ℝ) : max u 0 * u = max u 0 ^ 2 := by
  rcases le_total u 0 with h | h
  · simp [h]
  · simp [h, sq]

private lemma max_zero_mul_le (u v : ℝ) :
    max u 0 * v ≤ (max u 0 ^ 2 + max v 0 ^ 2) / 2 := by
  have h1 : max u 0 * v ≤ max u 0 * max v 0 :=
    mul_le_mul_of_nonneg_left (le_max_left v 0) (le_max_right u 0)
  nlinarith [sq_nonneg (max u 0 - max v 0)]

private lemma max_zero_sub_mul_le (a b : ℝ) :
    max a 0 * (b - a) + max b 0 * (a - b) ≤ 0 := by
  have hid : max a 0 * (b - a) + max b 0 * (a - b) = (max a 0 - max b 0) * (b - a) := by ring
  rw [hid]
  rcases le_total a b with hab | hba
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (max_le_max_right 0 hab))
      (sub_nonneg.mpr hab)
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (max_le_max_right 0 hba))
      (sub_nonpos.mpr hba)

private lemma eq_zero_of_hasDerivWithinAt_le_mul {E E' : ℝ → ℝ} {T C : ℝ}
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hE0 : E 0 ≤ 0)
    (hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t)
    (hE_le : ∀ t ∈ Ico 0 T, E' t ≤ C * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  intro t ht
  have hcont : ContinuousOn E (Icc 0 T) := fun s hs ↦ (hE_deriv s hs).continuousWithinAt
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt E (E' s) (Ici s) s := fun s hs ↦
    (hE_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -C) hcont hVd
    (fun s hs ↦ by simpa [neg_mul, neg_neg] using hE_le s hs) ht
  have hnonpos : E t ≤ 0 := hle.trans (mul_nonpos_of_nonpos_of_nonneg hE0 (Real.exp_pos _).le)
  exact le_antisymm hnonpos (hE_nonneg t ht)

private lemma bddAbove_abs_comp_Icc {T : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, |φ t| ≤ M := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, fun t ht ↦ False.elim (by linarith [ht.1, ht.2])⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.abs).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
    exact (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)

private lemma localForward_fst_hasDerivWithinAt {r k D : ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (x s).1) (metapopField r k D (x t)).1 (Icc 0 T) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private lemma localForward_snd_hasDerivWithinAt {r k D : ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (x s).2) (metapopField r k D (x t)).2 (Icc 0 T) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private lemma localForward_mem_nullclineRegion {r k D : ℝ} (hD : 0 < D) {T : ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (hx₀ : x 0 ∈ nullclineRegion r k D) :
    ∀ t ∈ Icc 0 T, x t ∈ nullclineRegion r k D := by
  rw [mem_nullclineRegion_iff] at hx₀
  let u : ℝ → ℝ := fun t ↦ vertNullcline D (x t).1 - (x t).2
  let v : ℝ → ℝ := fun t ↦ horizNullcline r k D (x t).2 - (x t).1
  let a : ℝ → ℝ := fun t ↦ 2 * (x t).1 - (1 - D)
  let b : ℝ → ℝ := fun t ↦ 2 * (r / k) * (x t).2 - (r - D)
  have hx1_cont : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hx2_cont : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have ha_cont : ContinuousOn a (Icc 0 T) := by
    dsimp [a]
    exact (continuousOn_const.mul hx1_cont).sub continuousOn_const
  have hb_cont : ContinuousOn b (Icc 0 T) := by
    dsimp [b]
    exact (continuousOn_const.mul hx2_cont).sub continuousOn_const
  obtain ⟨M₁, hM₁, ha_bd⟩ := bddAbove_abs_comp_Icc ha_cont
  obtain ⟨M₂, _, hb_bd⟩ := bddAbove_abs_comp_Icc hb_cont
  let M : ℝ := max M₁ M₂
  have hM : 0 ≤ M := hM₁.trans (le_max_left _ _)
  let E : ℝ → ℝ := fun t ↦ max (u t) 0 ^ 2 + max (v t) 0 ^ 2
  let E' : ℝ → ℝ := fun t ↦
    2 * max (u t) 0 * (-a t * u t + D * v t) + 2 * max (v t) 0 * (-b t * v t + D * u t)
  have hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (-a t * u t + D * v t) (Icc 0 T) t := by
    intro t ht
    have h1 := (hasDerivAt_vertNullcline D (x t).1).comp_hasDerivWithinAt t
      (localForward_fst_hasDerivWithinAt hx ht)
    have h2 := localForward_snd_hasDerivWithinAt hx ht
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [metapopField_fst_eq_sub_vertNullcline hD.ne',
      metapopField_snd_eq_sub_horizNullcline hD.ne']
    change (2 * (x t).1 - (1 - D)) / D * (D * ((x t).2 - vertNullcline D (x t).1)) -
        D * ((x t).1 - horizNullcline r k D (x t).2) =
      -a t * u t + D * v t
    dsimp [a, u, v]
    field_simp [hD.ne']
    ring
  have hv_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (-b t * v t + D * u t) (Icc 0 T) t := by
    intro t ht
    have h1 := (hasDerivAt_horizNullcline r k D (x t).2).comp_hasDerivWithinAt t
      (localForward_snd_hasDerivWithinAt hx ht)
    have h2 := localForward_fst_hasDerivWithinAt hx ht
    refine (h1.fun_sub h2).congr_deriv ?_
    rw [metapopField_fst_eq_sub_vertNullcline hD.ne',
      metapopField_snd_eq_sub_horizNullcline hD.ne']
    change (2 * (r / k) * (x t).2 - (r - D)) / D *
        (D * ((x t).1 - horizNullcline r k D (x t).2)) -
        D * ((x t).2 - vertNullcline D (x t).1) =
      -b t * v t + D * u t
    dsimp [b, u, v]
    field_simp [hD.ne']
    ring
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t := fun t ht ↦
    ((hasDerivAt_sq_max_zero (u t)).comp_hasDerivWithinAt t (hu_deriv t ht)).fun_add
      ((hasDerivAt_sq_max_zero (v t)).comp_hasDerivWithinAt t (hv_deriv t ht))
  have hE0 : E 0 ≤ 0 := by
    have h01 : u 0 ≤ 0 := sub_nonpos.mpr hx₀.1
    have h02 : v 0 ≤ 0 := sub_nonpos.mpr hx₀.2
    dsimp [E]
    rw [max_eq_right h01, max_eq_right h02]
    norm_num
  have hE_le : ∀ t ∈ Ico 0 T, E' t ≤ 2 * (M + D) * E t := by
    intro t ht
    have ht_icc := Ico_subset_Icc_self ht
    have ha_le : -a t ≤ M := (neg_le_abs (a t)).trans ((ha_bd t ht_icc).trans (le_max_left _ _))
    have hb_le : -b t ≤ M := (neg_le_abs (b t)).trans ((hb_bd t ht_icc).trans (le_max_right _ _))
    have h1 : 2 * max (u t) 0 * (-a t * u t) ≤ 2 * M * max (u t) 0 ^ 2 := by
      rw [show 2 * max (u t) 0 * (-a t * u t) = 2 * (-a t) * (max (u t) 0 * u t) by ring,
        max_zero_mul_self]
      have hsq : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
      nlinarith
    have h2 : 2 * max (v t) 0 * (-b t * v t) ≤ 2 * M * max (v t) 0 ^ 2 := by
      rw [show 2 * max (v t) 0 * (-b t * v t) = 2 * (-b t) * (max (v t) 0 * v t) by ring,
        max_zero_mul_self]
      have hsq : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
      nlinarith
    have h3 : 2 * max (u t) 0 * (D * v t) ≤ D * E t := by
      have hm := max_zero_mul_le (u t) (v t)
      dsimp [E]
      nlinarith [hD.le]
    have h4 : 2 * max (v t) 0 * (D * u t) ≤ D * E t := by
      have hm := max_zero_mul_le (v t) (u t)
      dsimp [E]
      nlinarith [hD.le]
    dsimp [E', E] at h3 h4 ⊢
    linarith
  have hE_zero := eq_zero_of_hasDerivWithinAt_le_mul (fun _ _ ↦ by positivity) hE0 hE_deriv hE_le
  intro t ht
  have hEt := hE_zero t ht
  have hu_le : max (u t) 0 ^ 2 = 0 := by
    have : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
    dsimp [E] at hEt
    linarith
  have hv_le : max (v t) 0 ^ 2 = 0 := by
    have : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
    dsimp [E] at hEt
    linarith
  have hu0 : u t ≤ 0 := max_eq_right_iff.mp (sq_eq_zero_iff.mp hu_le)
  have hv0 : v t ≤ 0 := max_eq_right_iff.mp (sq_eq_zero_iff.mp hv_le)
  rw [mem_nullclineRegion_iff]
  exact ⟨sub_nonpos.mp hu0, sub_nonpos.mp hv0⟩

/-- **Positive invariance of the nullcline-enclosed region** (`lem:RI`): for `D > 0`,
`nullclineRegion r k D` is positively invariant under `metapopField r k D`. -/
theorem isPositivelyInvariant_nullclineRegion {r k D : ℝ} (hD : 0 < D) :
    ODE.IsPositivelyInvariant (metapopField r k D) (nullclineRegion r k D) :=
  fun _ hx hx0 t ht ↦
    localForward_mem_nullclineRegion hD (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

private lemma localForward_mem_quadrant_sign {r k D : ℝ} (hD : 0 ≤ D) (s : ℝ) {T : ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (h01 : s * (x 0).1 ≤ 0) (h02 : s * (x 0).2 ≤ 0) :
    ∀ t ∈ Icc 0 T, s * (x t).1 ≤ 0 ∧ s * (x t).2 ≤ 0 := by
  let u : ℝ → ℝ := fun t ↦ s * (x t).1
  let v : ℝ → ℝ := fun t ↦ s * (x t).2
  let a : ℝ → ℝ := fun t ↦ 1 - (x t).1 - D
  let b : ℝ → ℝ := fun t ↦ r * (1 - (x t).2 / k) - D
  have hx1_cont : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hx2_cont : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have ha_cont : ContinuousOn a (Icc 0 T) := by
    dsimp [a]
    exact (continuousOn_const.sub hx1_cont).sub continuousOn_const
  have hb_cont : ContinuousOn b (Icc 0 T) := by
    dsimp [b]
    exact (continuousOn_const.mul (continuousOn_const.sub (hx2_cont.div_const k))).sub
      continuousOn_const
  obtain ⟨M₁, hM₁, ha_bd⟩ := bddAbove_abs_comp_Icc ha_cont
  obtain ⟨M₂, _, hb_bd⟩ := bddAbove_abs_comp_Icc hb_cont
  let M : ℝ := max M₁ M₂
  have hM : 0 ≤ M := hM₁.trans (le_max_left _ _)
  let E : ℝ → ℝ := fun t ↦ max (u t) 0 ^ 2 + max (v t) 0 ^ 2
  let E' : ℝ → ℝ := fun t ↦
    2 * max (u t) 0 * (a t * u t + D * v t) + 2 * max (v t) 0 * (b t * v t + D * u t)
  have hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (a t * u t + D * v t) (Icc 0 T) t := by
    intro t ht
    refine ((localForward_fst_hasDerivWithinAt hx ht).const_mul s).congr_deriv ?_
    rw [metapopField_fst]
    dsimp [a, u, v]
    ring
  have hv_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (b t * v t + D * u t) (Icc 0 T) t := by
    intro t ht
    refine ((localForward_snd_hasDerivWithinAt hx ht).const_mul s).congr_deriv ?_
    rw [metapopField_snd]
    dsimp [b, u, v]
    ring
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t := fun t ht ↦
    ((hasDerivAt_sq_max_zero (u t)).comp_hasDerivWithinAt t (hu_deriv t ht)).fun_add
      ((hasDerivAt_sq_max_zero (v t)).comp_hasDerivWithinAt t (hv_deriv t ht))
  have hE0 : E 0 ≤ 0 := by
    dsimp [E, u, v]
    rw [max_eq_right h01, max_eq_right h02]
    norm_num
  have hE_le : ∀ t ∈ Ico 0 T, E' t ≤ 2 * (M + D) * E t := by
    intro t ht
    have ht_icc := Ico_subset_Icc_self ht
    have ha_le : a t ≤ M := (le_abs_self (a t)).trans ((ha_bd t ht_icc).trans (le_max_left _ _))
    have hb_le : b t ≤ M := (le_abs_self (b t)).trans ((hb_bd t ht_icc).trans (le_max_right _ _))
    have h1 : 2 * max (u t) 0 * (a t * u t) ≤ 2 * M * max (u t) 0 ^ 2 := by
      rw [show 2 * max (u t) 0 * (a t * u t) = 2 * a t * (max (u t) 0 * u t) by ring,
        max_zero_mul_self]
      have hsq : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
      nlinarith
    have h2 : 2 * max (v t) 0 * (b t * v t) ≤ 2 * M * max (v t) 0 ^ 2 := by
      rw [show 2 * max (v t) 0 * (b t * v t) = 2 * b t * (max (v t) 0 * v t) by ring,
        max_zero_mul_self]
      have hsq : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
      nlinarith
    have h3 : 2 * max (u t) 0 * (D * v t) ≤ D * E t := by
      have hm := max_zero_mul_le (u t) (v t)
      dsimp [E]
      nlinarith [hD]
    have h4 : 2 * max (v t) 0 * (D * u t) ≤ D * E t := by
      have hm := max_zero_mul_le (v t) (u t)
      dsimp [E]
      nlinarith [hD]
    dsimp [E', E] at h3 h4 ⊢
    linarith
  have hE_zero := eq_zero_of_hasDerivWithinAt_le_mul (fun _ _ ↦ by positivity) hE0 hE_deriv hE_le
  intro t ht
  have hEt := hE_zero t ht
  have hu_le : max (u t) 0 ^ 2 = 0 := by
    have : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
    dsimp [E] at hEt
    linarith
  have hv_le : max (v t) 0 ^ 2 = 0 := by
    have : 0 ≤ max (u t) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (v t) 0 ^ 2 := sq_nonneg _
    dsimp [E] at hEt
    linarith
  exact ⟨max_eq_right_iff.mp (sq_eq_zero_iff.mp hu_le),
    max_eq_right_iff.mp (sq_eq_zero_iff.mp hv_le)⟩

/-- Local forward trajectories starting in `closedQuadrant` stay in `closedQuadrant`. -/
theorem localForward_mem_closedQuadrant {r k D : ℝ} (hD : 0 ≤ D) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (hx₀ : x 0 ∈ closedQuadrant) :
    ∀ t ∈ Icc 0 T, x t ∈ closedQuadrant := by
  rw [mem_closedQuadrant_iff] at hx₀
  have h := localForward_mem_quadrant_sign hD (-1) hx
    (by linarith [hx₀.1]) (by linarith [hx₀.2])
  intro t ht
  rw [mem_closedQuadrant_iff]
  exact ⟨by linarith [(h t ht).1], by linarith [(h t ht).2]⟩

/-- **Positive invariance of the closed first quadrant** (`rmk:pir`): for `D ≥ 0`,
`closedQuadrant` is positively invariant under `metapopField r k D`. -/
theorem isPositivelyInvariant_closedQuadrant {r k D : ℝ} (hD : 0 ≤ D) :
    ODE.IsPositivelyInvariant (metapopField r k D) closedQuadrant :=
  fun _ hx hx0 t ht ↦ localForward_mem_closedQuadrant hD (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Local forward trajectories starting in `closedThirdQuadrant` stay in `closedThirdQuadrant`. -/
theorem localForward_mem_closedThirdQuadrant {r k D : ℝ} (hD : 0 ≤ D) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (hx₀ : x 0 ∈ closedThirdQuadrant) :
    ∀ t ∈ Icc 0 T, x t ∈ closedThirdQuadrant := by
  rw [mem_closedThirdQuadrant_iff] at hx₀
  have h := localForward_mem_quadrant_sign hD 1 hx
    (by linarith [hx₀.1]) (by linarith [hx₀.2])
  intro t ht
  rw [mem_closedThirdQuadrant_iff]
  exact ⟨by linarith [(h t ht).1], by linarith [(h t ht).2]⟩

/-- **Positive invariance of the closed third quadrant**: for `D ≥ 0`, `closedThirdQuadrant` is
positively invariant under `metapopField r k D`. -/
theorem isPositivelyInvariant_closedThirdQuadrant {r k D : ℝ} (hD : 0 ≤ D) :
    ODE.IsPositivelyInvariant (metapopField r k D) closedThirdQuadrant :=
  fun _ hx hx0 t ht ↦
    localForward_mem_closedThirdQuadrant hD (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Local forward trajectories starting in `openQuadrant` stay in `openQuadrant`. -/
theorem localForward_mem_openQuadrant {r k D : ℝ} (hD : 0 ≤ D) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (hx₀ : x 0 ∈ openQuadrant) :
    ∀ t ∈ Icc 0 T, x t ∈ openQuadrant := by
  rw [mem_openQuadrant_iff] at hx₀
  have hclosed := localForward_mem_closedQuadrant hD hx
    (mem_closedQuadrant_iff.mpr ⟨hx₀.1.le, hx₀.2.le⟩)
  have hx1_cont : ContinuousOn (fun t ↦ (x t).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hx2_cont : ContinuousOn (fun t ↦ (x t).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  let a : ℝ → ℝ := fun t ↦ 1 - (x t).1 - D
  let b : ℝ → ℝ := fun t ↦ r * (1 - (x t).2 / k) - D
  have ha_cont : ContinuousOn a (Icc 0 T) := by
    dsimp [a]
    exact (continuousOn_const.sub hx1_cont).sub continuousOn_const
  have hb_cont : ContinuousOn b (Icc 0 T) := by
    dsimp [b]
    exact (continuousOn_const.mul (continuousOn_const.sub (hx2_cont.div_const k))).sub
      continuousOn_const
  obtain ⟨M₁, _, hbd₁⟩ := bddAbove_abs_comp_Icc ha_cont
  obtain ⟨M₂, _, hbd₂⟩ := bddAbove_abs_comp_Icc hb_cont
  have hV1 : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ -(x s).1) (-(metapopField r k D (x t)).1) (Ici t) t := by
    intro t ht
    refine ((localForward_fst_hasDerivWithinAt hx
      (Ico_subset_Icc_self ht)).neg).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun u hu ↦
      ⟨ht.1.trans hu.1, hu.2.le⟩
  have hle1 : ∀ t ∈ Ico 0 T, -(metapopField r k D (x t)).1 ≤ -M₁ * -(x t).1 := by
    intro t ht
    have ht_icc := Ico_subset_Icc_self ht
    have hc := mem_closedQuadrant_iff.mp (hclosed t ht_icc)
    have ha : -M₁ ≤ a t := (abs_le.mp (hbd₁ t ht_icc)).1
    have hmul : -M₁ * (x t).1 ≤ a t * (x t).1 := mul_le_mul_of_nonneg_right ha hc.1
    rw [metapopField_fst]
    dsimp [a] at hmul
    nlinarith [mul_nonneg hD hc.2]
  have hV2 : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ -(x s).2) (-(metapopField r k D (x t)).2) (Ici t) t := by
    intro t ht
    refine ((localForward_snd_hasDerivWithinAt hx
      (Ico_subset_Icc_self ht)).neg).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun u hu ↦
      ⟨ht.1.trans hu.1, hu.2.le⟩
  have hle2 : ∀ t ∈ Ico 0 T, -(metapopField r k D (x t)).2 ≤ -M₂ * -(x t).2 := by
    intro t ht
    have ht_icc := Ico_subset_Icc_self ht
    have hc := mem_closedQuadrant_iff.mp (hclosed t ht_icc)
    have hb : -M₂ ≤ b t := (abs_le.mp (hbd₂ t ht_icc)).1
    have hmul : -M₂ * (x t).2 ≤ b t * (x t).2 := mul_le_mul_of_nonneg_right hb hc.2
    rw [metapopField_snd]
    dsimp [b] at hmul
    nlinarith [mul_nonneg hD hc.1]
  intro t ht
  have hb1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hx1_cont.fun_neg hV1 hle1 ht
  have hb2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hx2_cont.fun_neg hV2 hle2 ht
  have hp1 : 0 < (x 0).1 * Real.exp (-(M₁ * (t - 0))) := mul_pos hx₀.1 (Real.exp_pos _)
  have hp2 : 0 < (x 0).2 * Real.exp (-(M₂ * (t - 0))) := mul_pos hx₀.2 (Real.exp_pos _)
  rw [mem_openQuadrant_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Positive invariance of the open first quadrant**: for all `r, k : ℝ` and `D ≥ 0`,
`openQuadrant` is positively invariant under `metapopField r k D`. -/
theorem isPositivelyInvariant_openQuadrant {r k D : ℝ} (hD : 0 ≤ D) :
    ODE.IsPositivelyInvariant (metapopField r k D) openQuadrant :=
  fun _ hx hx0 t ht ↦ localForward_mem_openQuadrant hD (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- **Positive invariance of `ℐ⁺ = nullclineRegion r k D ∩ closedQuadrant`** (`rmk:pir`). -/
theorem isPositivelyInvariant_posNullclineRegion {r k D : ℝ} (hD : 0 < D) :
    ODE.IsPositivelyInvariant (metapopField r k D) (posNullclineRegion r k D) := by
  rw [posNullclineRegion_def]
  exact (isPositivelyInvariant_nullclineRegion (r := r) (k := k) hD).inter
    (isPositivelyInvariant_closedQuadrant (r := r) (k := k) hD.le)

/-- Local forward trajectories starting in a box `Icc m M ×ˢ Icc m M` (`0 ≤ m ≤ min (1/2) (k/2)`
and `max 1 k ≤ M`) stay inside `Icc m M ×ˢ Icc m M`. -/
theorem localForward_mem_Icc_prod {r k D m M : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    (hm0 : 0 ≤ m) (hm1 : m ≤ min (1 / 2) (k / 2)) (hM : max 1 k ≤ M)
    {T : ℝ} {x : ℝ → ℝ × ℝ} (hx : ODE.IsLocalForwardODESol (metapopField r k D) univ (x 0) T x)
    (hx₀ : x 0 ∈ Icc m M ×ˢ Icc m M) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc m M ×ˢ Icc m M := by
  have hclosed := localForward_mem_closedQuadrant hD hx
    (mem_closedQuadrant_iff.mpr ⟨hm0.trans hx₀.1.1, hm0.trans hx₀.2.1⟩)
  have h1M : 1 ≤ M := (le_max_left 1 k).trans hM
  have hkM : k ≤ M := (le_max_right 1 k).trans hM
  have hm_one : m ≤ 1 := hm1.trans ((min_le_left _ _).trans (by norm_num))
  have hm_k : m ≤ k := hm1.trans ((min_le_right _ _).trans (by linarith))
  -- Upper barrier `Ehi = max (x₁ - M) 0 ^ 2 + max (x₂ - M) 0 ^ 2`
  let Ehi : ℝ → ℝ := fun t ↦ max ((x t).1 - M) 0 ^ 2 + max ((x t).2 - M) 0 ^ 2
  let Ehi' : ℝ → ℝ := fun t ↦
    2 * max ((x t).1 - M) 0 * (metapopField r k D (x t)).1 +
      2 * max ((x t).2 - M) 0 * (metapopField r k D (x t)).2
  have hhi_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ehi (Ehi' t) (Icc 0 T) t := by
    intro t ht
    have h1 := (hasDerivAt_sq_max_zero ((x t).1 - M)).comp_hasDerivWithinAt t
      ((localForward_fst_hasDerivWithinAt hx ht).sub_const M)
    have h2 := (hasDerivAt_sq_max_zero ((x t).2 - M)).comp_hasDerivWithinAt t
      ((localForward_snd_hasDerivWithinAt hx ht).sub_const M)
    exact h1.fun_add h2
  have hhi0 : Ehi 0 ≤ 0 := by
    dsimp [Ehi]
    rw [max_eq_right (sub_nonpos.mpr hx₀.1.2), max_eq_right (sub_nonpos.mpr hx₀.2.2)]
    norm_num
  have hhi_le : ∀ t ∈ Ico 0 T, Ehi' t ≤ 0 * Ehi t := by
    intro t _
    have ht1 : max ((x t).1 - M) 0 * ((x t).1 * (1 - (x t).1)) ≤ 0 := by
      rcases le_or_gt (x t).1 M with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · have hpos : 0 < (x t).1 := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h1M) h.le
        have hnonpos : (x t).1 * (1 - (x t).1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hnonpos
    have ht2 : max ((x t).2 - M) 0 * (r * (x t).2 * (1 - (x t).2 / k)) ≤ 0 := by
      rcases le_or_gt (x t).2 M with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · have hpos : 0 < (x t).2 := lt_of_lt_of_le (hk.trans_le hkM) h.le
        have hklt : 1 < (x t).2 / k := (one_lt_div hk).mpr (lt_of_le_of_lt hkM h)
        have hnonpos : r * (x t).2 * (1 - (x t).2 / k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hpos.le) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hnonpos
    have hdiff : max ((x t).1 - M) 0 * ((x t).2 - (x t).1) +
        max ((x t).2 - M) 0 * ((x t).1 - (x t).2) ≤ 0 := by
      simpa only [sub_sub_sub_cancel_right] using
        max_zero_sub_mul_le ((x t).1 - M) ((x t).2 - M)
    dsimp [Ehi']
    rw [metapopField_fst, metapopField_snd, zero_mul]
    have hexp : 2 * max ((x t).1 - M) 0 * ((x t).1 * (1 - (x t).1) + D * ((x t).2 - (x t).1)) +
        2 * max ((x t).2 - M) 0 *
          (r * (x t).2 * (1 - (x t).2 / k) + D * ((x t).1 - (x t).2)) =
        2 * (max ((x t).1 - M) 0 * ((x t).1 * (1 - (x t).1)) +
          max ((x t).2 - M) 0 * (r * (x t).2 * (1 - (x t).2 / k))) +
        2 * D * (max ((x t).1 - M) 0 * ((x t).2 - (x t).1) +
          max ((x t).2 - M) 0 * ((x t).1 - (x t).2)) := by ring
    rw [hexp]
    nlinarith
  have hhi_zero :=
    eq_zero_of_hasDerivWithinAt_le_mul (fun _ _ ↦ by positivity) hhi0 hhi_deriv hhi_le
  -- Lower barrier `Elo = max (m - x₁) 0 ^ 2 + max (m - x₂) 0 ^ 2`
  let Elo : ℝ → ℝ := fun t ↦ max (m - (x t).1) 0 ^ 2 + max (m - (x t).2) 0 ^ 2
  let Elo' : ℝ → ℝ := fun t ↦
    2 * max (m - (x t).1) 0 * (-(metapopField r k D (x t)).1) +
      2 * max (m - (x t).2) 0 * (-(metapopField r k D (x t)).2)
  have hlo_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt Elo (Elo' t) (Icc 0 T) t := by
    intro t ht
    have h1 := (hasDerivAt_sq_max_zero (m - (x t).1)).comp_hasDerivWithinAt t
      ((localForward_fst_hasDerivWithinAt hx ht).const_sub m)
    have h2 := (hasDerivAt_sq_max_zero (m - (x t).2)).comp_hasDerivWithinAt t
      ((localForward_snd_hasDerivWithinAt hx ht).const_sub m)
    exact h1.fun_add h2
  have hlo0 : Elo 0 ≤ 0 := by
    dsimp [Elo]
    rw [max_eq_right (sub_nonpos.mpr hx₀.1.1), max_eq_right (sub_nonpos.mpr hx₀.2.1)]
    norm_num
  have hlo_le : ∀ t ∈ Ico 0 T, Elo' t ≤ 0 * Elo t := by
    intro t ht
    have hc := mem_closedQuadrant_iff.mp (hclosed t (Ico_subset_Icc_self ht))
    have ht1 : max (m - (x t).1) 0 * (-((x t).1 * (1 - (x t).1))) ≤ 0 := by
      rcases le_or_gt m (x t).1 with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · have hnonneg : 0 ≤ (x t).1 * (1 - (x t).1) := mul_nonneg hc.1 (by linarith [hm_one])
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (neg_nonpos.mpr hnonneg)
    have ht2 : max (m - (x t).2) 0 * (-(r * (x t).2 * (1 - (x t).2 / k))) ≤ 0 := by
      rcases le_or_gt m (x t).2 with h | h
      · simp [max_eq_right (sub_nonpos.mpr h)]
      · have hk_le : (x t).2 / k ≤ 1 := (div_le_one hk).mpr (h.le.trans hm_k)
        have hnonneg : 0 ≤ r * (x t).2 * (1 - (x t).2 / k) :=
          mul_nonneg (mul_nonneg hr.le hc.2) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (neg_nonpos.mpr hnonneg)
    have hdiff : max (m - (x t).1) 0 * ((x t).1 - (x t).2) +
        max (m - (x t).2) 0 * ((x t).2 - (x t).1) ≤ 0 := by
      simpa only [sub_sub_sub_cancel_left] using
        max_zero_sub_mul_le (m - (x t).1) (m - (x t).2)
    dsimp [Elo']
    rw [metapopField_fst, metapopField_snd, zero_mul]
    have hexp : 2 * max (m - (x t).1) 0 * -((x t).1 * (1 - (x t).1) + D * ((x t).2 - (x t).1)) +
        2 * max (m - (x t).2) 0 *
          -(r * (x t).2 * (1 - (x t).2 / k) + D * ((x t).1 - (x t).2)) =
        2 * (max (m - (x t).1) 0 * (-((x t).1 * (1 - (x t).1))) +
          max (m - (x t).2) 0 * (-(r * (x t).2 * (1 - (x t).2 / k)))) +
        2 * D * (max (m - (x t).1) 0 * ((x t).1 - (x t).2) +
          max (m - (x t).2) 0 * ((x t).2 - (x t).1)) := by ring
    rw [hexp]
    nlinarith
  have hlo_zero :=
    eq_zero_of_hasDerivWithinAt_le_mul (fun _ _ ↦ by positivity) hlo0 hlo_deriv hlo_le
  intro t ht
  have hhi_t := hhi_zero t ht
  have hlo_t := hlo_zero t ht
  have hx1_le : (x t).1 ≤ M := sub_nonpos.mp <| max_eq_right_iff.mp <| sq_eq_zero_iff.mp <| by
    have : 0 ≤ max ((x t).1 - M) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max ((x t).2 - M) 0 ^ 2 := sq_nonneg _
    dsimp [Ehi] at hhi_t; linarith
  have hx2_le : (x t).2 ≤ M := sub_nonpos.mp <| max_eq_right_iff.mp <| sq_eq_zero_iff.mp <| by
    have : 0 ≤ max ((x t).1 - M) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max ((x t).2 - M) 0 ^ 2 := sq_nonneg _
    dsimp [Ehi] at hhi_t; linarith
  have hm_le1 : m ≤ (x t).1 := sub_nonpos.mp <| max_eq_right_iff.mp <| sq_eq_zero_iff.mp <| by
    have : 0 ≤ max (m - (x t).1) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (m - (x t).2) 0 ^ 2 := sq_nonneg _
    dsimp [Elo] at hlo_t; linarith
  have hm_le2 : m ≤ (x t).2 := sub_nonpos.mp <| max_eq_right_iff.mp <| sq_eq_zero_iff.mp <| by
    have : 0 ≤ max (m - (x t).1) 0 ^ 2 := sq_nonneg _
    have : 0 ≤ max (m - (x t).2) 0 ^ 2 := sq_nonneg _
    dsimp [Elo] at hlo_t; linarith
  exact ⟨⟨hm_le1, hx1_le⟩, ⟨hm_le2, hx2_le⟩⟩

/-- **Positive invariance of compact trapping boxes**: for `r, k > 0`, `D ≥ 0`,
`0 ≤ m ≤ min (1 / 2) (k / 2)`, and `max 1 k ≤ M`, the box `Icc m M ×ˢ Icc m M` is positively
invariant under `metapopField r k D`. -/
theorem isPositivelyInvariant_Icc_prod {r k D m M : ℝ} (hr : 0 < r) (hk : 0 < k) (hD : 0 ≤ D)
    (hm0 : 0 ≤ m) (hm1 : m ≤ min (1 / 2) (k / 2)) (hM : max 1 k ≤ M) :
    ODE.IsPositivelyInvariant (metapopField r k D) (Icc m M ×ˢ Icc m M) :=
  fun _ hx hx0 t ht ↦
    localForward_mem_Icc_prod hr hk hD hm0 hm1 hM (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-! ### 3. Sharp Non-Containment Characterization for `rmk:pir` -/

/-- Exact characterization of when `nullclineRegion r k D` fails to be contained in
`closedQuadrant` (`rmk:pir`): for `r, k, D > 0`, `¬ (nullclineRegion r k D ⊆ closedQuadrant)` if
and only if `D < 1 ∨ D < r`. -/
theorem nullclineRegion_not_subset_closedQuadrant_iff {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : 0 < D) :
    ¬ (nullclineRegion r k D ⊆ closedQuadrant) ↔ D < 1 ∨ D < r := by
  constructor
  · intro hnot
    by_contra hge
    push Not at hge
    refine hnot fun p hp ↦ ?_
    rcases mem_nullclineRegion_iff.mp hp with ⟨hv, hh⟩
    rw [vertNullcline_apply, div_le_iff₀ hD] at hv
    rw [horizNullcline_apply, div_le_iff₀ hD] at hh
    have hsum : p.1 ^ 2 - p.1 + r / k * p.2 ^ 2 - r * p.2 ≤ 0 := by linarith
    have hp1 : 0 ≤ p.1 := by
      by_contra hp1_lt
      push Not at hp1_lt
      rcases lt_or_ge p.2 0 with hp2_lt | hp2_ge
      · have h1 : 0 < p.1 ^ 2 - p.1 := by nlinarith [sq_pos_of_neg hp1_lt]
        have h2 : 0 < r / k * p.2 ^ 2 - r * p.2 := by
          have hrk : 0 < r / k * p.2 ^ 2 := mul_pos (div_pos hr hk) (sq_pos_of_neg hp2_lt)
          have hrp : 0 < -(r * p.2) := neg_pos.mpr (mul_neg_of_pos_of_neg hr hp2_lt)
          linarith
        linarith
      · have hid2 : r / k * p.2 ^ 2 - (r - D) * p.2 = r / k * p.2 ^ 2 + (D - r) * p.2 := by ring
        have hterm1 : 0 ≤ r / k * p.2 ^ 2 := mul_nonneg (div_pos hr hk).le (sq_nonneg _)
        have hterm2 : 0 ≤ (D - r) * p.2 := mul_nonneg (sub_nonneg.mpr hge.2) hp2_ge
        have hDp1 : p.1 * D < 0 := mul_neg_of_neg_of_pos hp1_lt hD
        linarith
    have hp2 : 0 ≤ p.2 := by
      by_contra hp2_lt
      push Not at hp2_lt
      have hid1 : p.1 ^ 2 - (1 - D) * p.1 = p.1 ^ 2 + (D - 1) * p.1 := by ring
      have hterm1 : 0 ≤ p.1 ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ (D - 1) * p.1 := mul_nonneg (sub_nonneg.mpr hge.1) hp1
      have hDp2 : p.2 * D < 0 := mul_neg_of_neg_of_pos hp2_lt hD
      linarith
    exact mem_closedQuadrant_iff.mpr ⟨hp1, hp2⟩
  · rintro (hD1 | hDr) hsub
    · let x₁ : ℝ := (1 - D) / 2
      have hx₁ : 0 < x₁ := by dsimp [x₁]; linarith
      have hv_neg : vertNullcline D x₁ < 0 := by
        rw [vertNullcline_apply]
        have hnum : x₁ ^ 2 - (1 - D) * x₁ = -((1 - D) ^ 2 / 4) := by dsimp [x₁]; ring
        rw [hnum]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (sq_pos_of_pos (sub_pos.mpr hD1))
          (by norm_num))) hD
      have hcont : Continuous (horizNullcline r k D) := by rw [horizNullcline_def]; fun_prop
      have hev := (hcont.tendsto 0).eventually (Iio_mem_nhds (by simpa using hx₁))
      obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp hev
      let x₂ : ℝ := max (vertNullcline D x₁ / 2) (-δ / 2)
      have hx₂_neg : x₂ < 0 := max_lt (by linarith) (by linarith)
      have hx₂_ball : dist x₂ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hx₂_neg]
        have : -δ / 2 ≤ x₂ := le_max_right _ _
        linarith
      have hmem : (x₁, x₂) ∈ nullclineRegion r k D := mem_nullclineRegion_iff.mpr
        ⟨by dsimp [x₂]; linarith [le_max_left (vertNullcline D x₁ / 2) (-δ / 2)],
          (hball hx₂_ball).le⟩
      exact hx₂_neg.not_ge (mem_closedQuadrant_iff.mp (hsub hmem)).2
    · let x₂ : ℝ := k * (r - D) / (2 * r)
      have hx₂ : 0 < x₂ := div_pos (mul_pos hk (sub_pos.mpr hDr)) (by positivity)
      have hh_neg : horizNullcline r k D x₂ < 0 := by
        rw [horizNullcline_apply]
        have hnum : r / k * x₂ ^ 2 - (r - D) * x₂ = -(k * (r - D) ^ 2 / (4 * r)) := by
          dsimp [x₂]; field_simp [hr.ne', hk.ne']; ring
        rw [hnum]
        exact div_neg_of_neg_of_pos
          (neg_neg_of_pos (div_pos (mul_pos hk (sq_pos_of_pos (sub_pos.mpr hDr))) (by positivity)))
          hD
      have hcont : Continuous (vertNullcline D) := by rw [vertNullcline_def]; fun_prop
      have hev := (hcont.tendsto 0).eventually (Iio_mem_nhds (by simpa using hx₂))
      obtain ⟨δ, _, hball⟩ := Metric.eventually_nhds_iff.mp hev
      let x₁ : ℝ := max (horizNullcline r k D x₂ / 2) (-δ / 2)
      have hx₁_neg : x₁ < 0 := max_lt (by linarith) (by linarith)
      have hx₁_ball : dist x₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hx₁_neg]
        have : -δ / 2 ≤ x₁ := le_max_right _ _
        linarith
      have hmem : (x₁, x₂) ∈ nullclineRegion r k D := mem_nullclineRegion_iff.mpr
        ⟨(hball hx₁_ball).le,
          by dsimp [x₁]; linarith [le_max_left (horizNullcline r k D x₂ / 2) (-δ / 2)]⟩
      exact hx₁_neg.not_ge (mem_closedQuadrant_iff.mp (hsub hmem)).1

/-- Witness (`rmk:pir`): at `(r, k, D) = (1, 1, 2)`, `(1 / 2, 1 / 2)` belongs to
`nullclineRegion 1 1 2` and `nullclineRegion 1 1 2 ⊆ closedQuadrant`. -/
theorem rmk_pir_containment_counterexample :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ nullclineRegion 1 1 2 ∧
      nullclineRegion 1 1 2 ⊆ closedQuadrant := by
  refine ⟨?_, ?_⟩
  · simp [mem_nullclineRegion_iff, vertNullcline_apply, horizNullcline_apply]
    norm_num
  · by_contra hnot
    have hlt := (nullclineRegion_not_subset_closedQuadrant_iff (r := 1) (k := 1) (D := 2)
      zero_lt_one zero_lt_one (by norm_num)).mp hnot
    norm_num at hlt

/-! ### 4. Global Forward ODE Existence and Uniqueness on the First Quadrant -/

/-- **Global forward ODE existence and uniqueness on `closedQuadrant`**: for `r, k > 0`, `D ≥ 0`,
and any initial state `x₀ ∈ closedQuadrant`, `metapopField r k D` admits a global forward solution
on `[0, ∞)` staying in `closedQuadrant`, unique on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_closedQuadrant {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : 0 ≤ D) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ closedQuadrant) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (metapopField r k D) closedQuadrant x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (metapopField r k D) closedQuadrant x₀ y →
          EqOn y x (Ici 0) := by
  rw [mem_closedQuadrant_iff] at hx₀
  let M : ℝ := max (max 1 k) (max x₀.1 x₀.2)
  let K : Set (ℝ × ℝ) := Icc 0 M ×ˢ Icc 0 M
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hx₀K : x₀ ∈ K :=
    ⟨⟨hx₀.1, (le_max_left _ _).trans (le_max_right _ _)⟩,
      ⟨hx₀.2, (le_max_right _ _).trans (le_max_right _ _)⟩⟩
  have hm1 : (0 : ℝ) ≤ min (1 / 2) (k / 2) := le_min (by norm_num) (by linarith)
  have hM : max 1 k ≤ M := le_max_left _ _
  have htrap : ∀ T ≥ 0, ∀ y : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (metapopField r k D) univ x₀ T y →
      ∀ t ∈ Icc 0 T, y t ∈ K := fun T _ y hy t ht ↦
    localForward_mem_Icc_prod hr hk hD le_rfl hm1 hM
      (by rwa [hy.apply_zero]) (by rwa [hy.apply_zero]) t ht
  obtain ⟨x, hx_sol, hx_K, hx_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_metapopField r k D univ) hK (subset_univ K) hx₀K htrap
  have hx_quad : ODE.IsGlobalForwardODESol (metapopField r k D) closedQuadrant x₀ x :=
    ⟨hx_sol.apply_zero, fun t ht ↦ mem_closedQuadrant_iff.mpr ⟨(hx_K t ht).1.1, (hx_K t ht).2.1⟩,
      hx_sol.2.2⟩
  exact ⟨x, hx_quad, fun y hy ↦ hx_uniq y (hy.mono_domain (subset_univ _))⟩

/-- **Global forward ODE existence and uniqueness on `openQuadrant`**: for `r, k > 0`, `D ≥ 0`,
and any initial state `x₀ ∈ openQuadrant`, `metapopField r k D` admits a global forward solution on
`[0, ∞)` staying in `openQuadrant`, unique on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_openQuadrant {r k D : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hD : 0 ≤ D) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ openQuadrant) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol (metapopField r k D) openQuadrant x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (metapopField r k D) openQuadrant x₀ y →
          EqOn y x (Ici 0) := by
  have hx₀' := mem_openQuadrant_iff.mp hx₀
  obtain ⟨x, hx_quad, hx_uniq⟩ := existsUnique_globalForwardODESol_closedQuadrant hr hk hD
    (mem_closedQuadrant_iff.mpr ⟨hx₀'.1.le, hx₀'.2.le⟩)
  have hx_univ : ODE.IsGlobalForwardODESol (metapopField r k D) univ (x 0) x := by
    rw [hx_quad.apply_zero]
    exact hx_quad.mono_domain (subset_univ _)
  have hx_open : ODE.IsGlobalForwardODESol (metapopField r k D) openQuadrant x₀ x :=
    ⟨hx_quad.apply_zero, fun t ht ↦
      isPositivelyInvariant_openQuadrant (r := r) (k := k) hD x hx_univ
        (by rwa [hx_quad.apply_zero]) t ht,
      hx_quad.2.2⟩
  exact ⟨x, hx_open, fun y hy ↦
    hx_uniq y (hy.mono_domain fun p hp ↦
      mem_closedQuadrant_iff.mpr ⟨(mem_openQuadrant_iff.mp hp).1.le,
        (mem_openQuadrant_iff.mp hp).2.le⟩)⟩

end Papers.arxiv_2308_01364
