/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.CentnerBounds

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The Degree One Optimal Polynomial Approximant in $H^p(\mathbb{D})$

This module formalizes Sections 4.1–4.2 (`OPAs_ACT_I_FINAL.tex:464-535`, `\label{deg_1}`) of
Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

1. **Reduction to linear OPAs (`\label{linearsuffprop}`)**: `opa_eq_zero_iff_eval_zero`,
   `opa_eval_zero_eq_zero_iff`, `leading_ne_zero_of_opa_one_eq`,
   `exists_linear_opa_of_eval_eq_zero`, and `exists_opa_eval_eq_zero_iff_exists_linear`.
2. **Difference-quotient operator and root lower bounds (`\label{fromdiffquot}`)**: `diffQuotient`,
   `norm_diffQuotient_le`, `norm_diffQuotient_two_le`, `norm_root_ge_of_linear_two`,
   `norm_root_ge_of_linear_repaired`, and `not_fromdiffquot_four`.

Pythagorean root bounds and the leading-coefficient bound (`\label{aboundfora}`) live in
`Papers.«arxiv-2305.16068».DegreeOneBounds`, and the boundary integral formulas
(`\label{formulasforw}`) live in `Papers.«arxiv-2305.16068».DegreeOneFormulas`.

## Formalization notes

- **Proposition 4.2 (`OPAs_ACT_I_FINAL.tex:506-515`)**: Holds on $H^2$
  (`norm_root_ge_of_linear_two`) but fails for $p = 4$ (`not_fromdiffquot_four`).
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section DegreeOneShared

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma polyMulHardy_C_eq_smul (f : DiskHardySpace p) (c : ℂ) :
    polyMulHardy p f (C c) = c • f := by
  ext z hz; simp [hz]

private lemma mul_circleChar_mem_ball_dq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hr1

/-- A.e. boundary value of `monomial p 0` on the unit circle is `1`. -/
theorem boundaryLp_monomial_zero_ae_eq :
    (boundaryLp p (DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure] fun _ ↦ 1 := by
  have hconst : ∀ r : ℝ, ∀ hr : r ∈ Set.Ico (0 : ℝ) 1,
      radialSliceLp p r hr.1 hr.2 (DiskHardySpace.monomial p 0) =
        radialSliceLp p 0 le_rfl zero_lt_one (DiskHardySpace.monomial p 0) := fun r hr ↦ by
    ext1
    filter_upwards [radialSliceLp_ae_eq r hr.1 hr.2 (DiskHardySpace.monomial p 0),
      radialSliceLp_ae_eq (0 : ℝ) le_rfl zero_lt_one (DiskHardySpace.monomial p 0)] with θ h1 h2
    rw [h1, h2, monomial_apply_of_mem 0 (mul_circleChar_mem_ball_dq hr.1 hr.2 θ),
      monomial_apply_of_mem 0 (mul_circleChar_mem_ball_dq le_rfl zero_lt_one θ), pow_zero, pow_zero]
  have hlim : Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
      radialSliceLp p r hr.1 hr.2 (DiskHardySpace.monomial p 0) else 0) (𝓝[<] (1 : ℝ))
      (𝓝 (radialSliceLp p 0 le_rfl zero_lt_one (DiskHardySpace.monomial p 0))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      rw [dite_eq_left hr, hconst r hr])
  rw [tendsto_nhds_unique (tendsto_radialSliceLp_boundaryLp p (DiskHardySpace.monomial p 0)) hlim]
  filter_upwards [radialSliceLp_ae_eq (0 : ℝ) le_rfl zero_lt_one (DiskHardySpace.monomial p 0)]
    with θ hθ
  rw [hθ, monomial_apply_of_mem 0 (mul_circleChar_mem_ball_dq le_rfl zero_lt_one θ), pow_zero]

/-- A.e. boundary value of `polyToHardy p P` on the unit circle is `P(e^{iθ})`. -/
theorem boundaryLp_polyToHardy_ae_eq (P : ℂ[X]) :
    (boundaryLp p (polyToHardy p P) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
      PolydiscHardyCore.unitCircleMeasure] fun θ ↦ P.eval (circleChar θ) := by
  filter_upwards [boundaryLp_polyMulHardy_ae_eq (DiskHardySpace.monomial p 0) P,
    boundaryLp_monomial_zero_ae_eq (p := p)] with θ hP h1
  rw [polyMulHardy_one_left] at hP; rw [hP, h1, mul_one]

/-! ### Section 4.1: Reduction from General Degree to Linear OPAs -/

/-- For any degree `n : ℕ` and `1 < p`, `opa p n f = 0 ↔ f 0 = 0`. -/
theorem opa_eq_zero_iff_eval_zero (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p) :
    opa p n f = 0 ↔ f 0 = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · constructor
    · intro h0
      have hortho := one_sub_opa_isBirkhoffOrthogonal hp n f (R := 1) (by simp)
      rw [h0, polyMulHardy_zero_right, sub_zero, polyMulHardy_one_right] at hortho
      exact (one_isBirkhoffOrthogonal_iff hp f).mp hortho
    · intro hf0; symm; rw [eq_opa_iff hp n hf]
      refine ⟨by simp, fun R _ ↦ ?_⟩
      rw [polyMulHardy_zero_right, sub_zero]
      have hRf0 : (polyMulHardy p f R) 0 = 0 := by
        rw [polyMulHardy_apply_of_mem f R (mem_ball_self zero_lt_one), hf0, mul_zero]
      have h := (isBirkhoffOrthogonal_def (𝕜 := ℂ) (x := _) (y := _)).mp
        ((one_isBirkhoffOrthogonal_iff hp (polyMulHardy p f R)).mpr hRf0) (-1)
      simpa [neg_smul, sub_eq_add_neg] using h

/-- For `1 < p`, `(opa p n f).eval 0 = 0 ↔ f 0 = 0`. -/
theorem opa_eval_zero_eq_zero_iff (hp : 1 < p) (n : ℕ) (f : DiskHardySpace p) :
    (opa p n f).eval 0 = 0 ↔ f 0 = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf0 ↦ by rw [(opa_eq_zero_iff_eval_zero hp n f).mpr hf0, eval_zero]⟩
  by_contra hf0
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hmin := norm_one_sub_opa_le hp n f (R := 0) (by simp)
  rw [polyMulHardy_zero_right, sub_zero, norm_monomial] at hmin
  have hev := norm_eval_rpow_le_div_one_sub_sq
    (DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)) (mem_ball_self zero_lt_one)
  have hval : (DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)) 0 = 1 := by
    rw [DiskHardySpace.sub_apply, monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero,
      polyMulHardy_apply_of_mem f _ (mem_ball_self zero_lt_one), h0, zero_mul, sub_zero]
  rw [hval, norm_one, Real.one_rpow, norm_zero, sq, mul_zero, sub_zero, inv_one, one_mul] at hev
  have hp0 : 0 < p := zero_lt_one.trans hp
  have heq1 : ‖DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)‖ ^ p = 1 :=
    le_antisymm ((Real.rpow_le_rpow (norm_nonneg _) hmin hp0.le).trans_eq (Real.one_rpow p)) hev
  have hnorm1 : ‖DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)‖ = 1 := by
    calc ‖DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)‖
        = (‖DiskHardySpace.monomial p 0 - polyMulHardy p f (opa p n f)‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = 1 := by rw [heq1, Real.one_rpow]
  have h0eq : (0 : ℂ[X]) = opa p n f := (eq_opa_iff hp n hf).mpr ⟨by simp, fun R hR ↦ by
    rw [polyMulHardy_zero_right, sub_zero, norm_monomial, ← hnorm1]
    exact norm_one_sub_opa_le hp n f hR⟩
  exact hf0 ((opa_eq_zero_iff_eval_zero hp n f).mp h0eq.symm)

/-- If `f 0 ≠ 0` and `opa p 1 f = C a * (X - C w)`, then `a ≠ 0`. -/
theorem leading_ne_zero_of_opa_one_eq (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0)
    {a w : ℂ} (hQ : opa p 1 f = C a * (X - C w)) : a ≠ 0 := fun ha ↦ by
  rw [ha, map_zero, zero_mul] at hQ; exact hf0 ((opa_eq_zero_iff_eval_zero hp 1 f).mp hQ)

/-- **Proposition (`\label{linearsuffprop}`, forward factorization)**: if `1 < p`, `f 0 ≠ 0`, and
`(opa p n f).eval w = 0`, then `X - C w` is the linear OPA of `Q₀ * f` where
`opa p n f = (X - C w) * Q₀`. -/
theorem exists_linear_opa_of_eval_eq_zero (hp : 1 < p) (n : ℕ) {f : DiskHardySpace p}
    (hf0 : f 0 ≠ 0) {w : ℂ} (hw : (opa p n f).eval w = 0) :
    ∃ g : DiskHardySpace p, g 0 ≠ 0 ∧ opa p 1 g = X - C w ∧ (opa p 1 g).eval w = 0 := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hQ_ne : opa p n f ≠ 0 := fun h ↦ hf0 ((opa_eq_zero_iff_eval_zero hp n f).mp h)
  obtain ⟨Q₀, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hw
  have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ hQ_ne (by simp [hQ_eq, h])
  have hdeg_add : (opa p n f).natDegree = 1 + Q₀.natDegree := by
    rw [hQ_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hQ₀_ne,
      Polynomial.natDegree_X_sub_C]
  have hQ₀_deg : Q₀.natDegree + 1 ≤ n := by have hle := opa_natDegree_le hp n f; omega
  let g : DiskHardySpace p := polyMulHardy p f Q₀
  have hg_ne : g ≠ 0 := fun h ↦ (polyMulHardy_eq_zero_iff.mp h).elim hQ₀_ne hf
  have hopa1 : X - C w = opa p 1 g := (eq_opa_iff hp 1 hg_ne).mpr ⟨by simp, fun R hR ↦ by
    have hRQ₀_deg : (R * Q₀).natDegree ≤ n := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · exact (Polynomial.natDegree_mul_le).trans (by omega)
    have hmin := norm_one_sub_opa_le hp n f hRQ₀_deg
    have h1 : polyMulHardy p g (X - C w) = polyMulHardy p f (opa p n f) := by
      dsimp [g]; rw [← polyMulHardy_mul_right, ← hQ_eq]
    have h2 : polyMulHardy p g R = polyMulHardy p f (R * Q₀) := by
      dsimp [g]; rw [← polyMulHardy_mul_right]
    rwa [h1, h2]⟩
  have hg0 : g 0 ≠ 0 := by
    rw [ne_eq, ← opa_eq_zero_iff_eval_zero hp 1 g, ← hopa1]; exact Polynomial.X_sub_C_ne_zero w
  exact ⟨g, hg0, hopa1.symm, by simp [← hopa1]⟩

/-- **Proposition (`\label{linearsuffprop}`)**: for `1 < p` and `w : ℂ`, `w` is a root of some
non-trivial OPA in $H^p(\mathbb{D})$ if and only if `w` is a root of some non-trivial linear
OPA in $H^p(\mathbb{D})$. -/
theorem exists_opa_eval_eq_zero_iff_exists_linear (hp : 1 < p) (w : ℂ) :
    (∃ (m : ℕ) (f : DiskHardySpace p), f 0 ≠ 0 ∧ (opa p m f).eval w = 0) ↔
      (∃ g : DiskHardySpace p, g 0 ≠ 0 ∧ (opa p 1 g).eval w = 0) := by
  refine ⟨fun ⟨m, f, hf0, hw⟩ ↦ ?_, fun ⟨g, hg0, hgw⟩ ↦ ⟨1, g, hg0, hgw⟩⟩
  obtain ⟨g, hg0, -, hgw⟩ := exists_linear_opa_of_eval_eq_zero hp m hf0 hw
  exact ⟨g, hg0, hgw⟩

end DegreeOneShared

/-! ### Section 4.2: Difference-Quotient Operator and Linear Root Bounds -/

private lemma add_rpow_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 := Real.rpow_le_rpow (add_nonneg ha hb) h1 hq.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha q]
  · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb q]

private lemma diffQuotient_satisfiesHardyBound (p : ℝ) [Fact (1 ≤ p)] (w : ℂ)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) (f : DiskHardySpace p) :
    SatisfiesHardyBound p (dslope f w) := by
  have hdiff : DifferentiableOn ℂ (dslope f w) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr f.differentiableOn
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let r₀ : ℝ := (‖w‖ + 1) / 2
  have hr₀_gt : ‖w‖ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono (Metric.closedBall_subset_ball hr₀_lt))
  let M₁ : ℝ := max M₀ 0; let M₂ : ℝ := (2 / (r₀ - ‖w‖)) ^ p * (‖f‖ ^ p + ‖f w‖ ^ p)
  refine ⟨max (M₁ ^ p) M₂, fun r hr ↦ ?_⟩
  have hcont : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      ‖dslope f w ((r : ℂ) * circleChar θ)‖ ^ p) :=
    ((hdiff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      (mul_circleChar_mem_ball_dq hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr hp0.le
  rcases le_or_gt r r₀ with hle | hgt
  · refine ((integral_mono (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const (M₁ ^ p)) fun θ ↦ ?_).trans_eq
      (by simp)).trans (le_max_left _ _)
    have hmem : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hle
    exact Real.rpow_le_rpow (norm_nonneg _) ((hM₀ _ hmem).trans (le_max_left M₀ 0)) hp0.le
  · have hf_cont : Continuous (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p) :=
      ((f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        (mul_circleChar_mem_ball_dq hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr hp0.le
    have hsub_pos : 0 < r₀ - ‖w‖ := sub_pos.mpr hr₀_gt
    have hmono : radialMean p (dslope f w) r ≤ ∫ θ : AddCircle (1 : ℝ),
        (2 / (r₀ - ‖w‖)) ^ p * (‖f ((r : ℂ) * circleChar θ)‖ ^ p + ‖f w‖ ^ p)
        ∂PolydiscHardyCore.unitCircleMeasure := by
      refine integral_mono (hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (((hf_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).add (integrable_const _)).const_mul _) fun θ ↦ ?_
      set z : ℂ := (r : ℂ) * circleChar θ
      have hz_norm : ‖z‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
      have hzw_low : r₀ - ‖w‖ ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      have hzw_ne : z ≠ w := fun h ↦ by
        have : 0 < ‖z - w‖ := lt_of_lt_of_le hsub_pos hzw_low; simp [h] at this
      rw [dslope_of_ne f hzw_ne, slope_def_field, norm_div]
      have hquot : ‖f z - f w‖ / ‖z - w‖ ≤ (r₀ - ‖w‖)⁻¹ * (‖f z‖ + ‖f w‖) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ hsub_pos hzw_low) (norm_sub_le (f z) (f w))
          (norm_nonneg _) (inv_nonneg.mpr hsub_pos.le)
      calc (‖f z - f w‖ / ‖z - w‖) ^ p
          ≤ ((r₀ - ‖w‖)⁻¹ * (‖f z‖ + ‖f w‖)) ^ p :=
            Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (norm_nonneg _)) hquot hp0.le
        _ ≤ (r₀ - ‖w‖)⁻¹ ^ p * ((2 : ℝ) ^ p * (‖f z‖ ^ p + ‖f w‖ ^ p)) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hsub_pos.le)
              (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_left
              (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp0)
              (Real.rpow_nonneg (inv_nonneg.mpr hsub_pos.le) p)
        _ = (2 / (r₀ - ‖w‖)) ^ p * (‖f z‖ ^ p + ‖f w‖ ^ p) := by
            rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hsub_pos.le)]; ring
    calc radialMean p (dslope f w) r
        ≤ (2 / (r₀ - ‖w‖)) ^ p * (radialMean p f r + ‖f w‖ ^ p) := hmono.trans_eq (by
          rw [integral_const_mul, integral_add (hf_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _), radialMean_def]; simp)
      _ ≤ M₂ := mul_le_mul_of_nonneg_left (add_le_add_left (radialMean_le_norm_rpow f hr) _)
          (Real.rpow_nonneg (div_nonneg zero_le_two hsub_pos.le) p)
      _ ≤ max (M₁ ^ p) M₂ := le_max_right _ _

/-- The difference-quotient operator `(D_w f)(z) = (f(z) - f(w)) / (z - w)` on `DiskHardySpace p`
for `w ∈ Metric.ball (0 : ℂ) 1`. -/
def diffQuotient (p : ℝ) [Fact (1 ≤ p)] (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) : DiskHardySpace p :=
  mkOfDifferentiableOn (dslope f w)
    ((differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr f.differentiableOn)
    (diffQuotient_satisfiesHardyBound p w hw f)

section DiffQuotientLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp]
theorem diffQuotient_apply_of_mem (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diffQuotient p w hw f z = dslope f w z := by
  dsimp [diffQuotient]; exact mkOfDifferentiableOn_apply_of_mem _ _ hz

theorem diffQuotient_apply_of_ne (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w) :
    diffQuotient p w hw f z = (f z - f w) / (z - w) := by
  rw [diffQuotient_apply_of_mem w hw f hz, dslope_of_ne f hzw, slope_def_field]

theorem diffQuotient_apply_self (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) : diffQuotient p w hw f w = deriv f w := by
  rw [diffQuotient_apply_of_mem w hw f hw, dslope_same]

/-- Algebraic identity `(X - C w) * D_w f = f - f(w) • 1` in `DiskHardySpace p`. -/
theorem polyMulHardy_diffQuotient_X_sub_C (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) :
    polyMulHardy p (diffQuotient p w hw f) (X - C w) =
      f - f w • DiskHardySpace.monomial p 0 := by
  ext z hz
  simp only [polyMulHardy_apply_of_mem _ _ hz, eval_sub, eval_X, eval_C,
    diffQuotient_apply_of_mem w hw f hz, DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
    monomial_apply_of_mem 0 hz, pow_zero, mul_one]
  simpa [smul_eq_mul] using sub_smul_dslope f w z

/-- General-`p` (`1 ≤ p`) difference-quotient bound
`(1 - ‖w‖) * ‖D_w f‖_p ≤ ‖f - f(w)‖_p`. -/
theorem norm_diffQuotient_le (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace p) :
    (1 - ‖w‖) * ‖diffQuotient p w hw f‖ ≤ ‖f - f w • DiskHardySpace.monomial p 0‖ := by
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  set dq := diffQuotient p w hw f
  have hmul : ‖polyMulHardy p dq (X - C w)‖ = ‖f - f w • DiskHardySpace.monomial p 0‖ :=
    congrArg norm (polyMulHardy_diffQuotient_X_sub_C w hw f)
  rw [← hmul, ← (boundaryLp p).norm_map dq, ← (boundaryLp p).norm_map (polyMulHardy p dq _),
    Lp.norm_def, Lp.norm_def]
  have h_enorm : ENNReal.ofReal (1 - ‖w‖) *
      eLpNorm (boundaryLp p dq) (ENNReal.ofReal p) PolydiscHardyCore.unitCircleMeasure ≤
      eLpNorm (boundaryLp p (polyMulHardy p dq (X - C w))) (ENNReal.ofReal p)
        PolydiscHardyCore.unitCircleMeasure := by
    rw [← Real.eNorm_eq_ofReal h1w.le, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).const_smul (1 - ‖w‖)) ?_
    filter_upwards [boundaryLp_polyMulHardy_ae_eq dq (X - C w)] with θ hθ
    rw [hθ, Pi.smul_apply, norm_smul, Real.norm_of_nonneg h1w.le, norm_mul, eval_sub, eval_X,
      eval_C]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have htri := norm_sub_norm_le (circleChar θ) w; rwa [norm_circleChar] at htri
  have hreal := ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top h_enorm
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1w.le] at hreal

private lemma taylorCoeffCLM_polyMulHardy_X (g : DiskHardySpace p) (n : ℕ) :
    taylorCoeffCLM p (n + 1) (polyMulHardy p g X) = taylorCoeffCLM p n g := by
  rw [← integral_boundaryLp_mul_star_fourier p (n + 1),
    ← integral_boundaryLp_mul_star_fourier p n]
  refine integral_congr_ae ?_
  filter_upwards [boundaryLp_polyMulHardy_ae_eq g X] with θ hθ
  rw [hθ, eval_X, Nat.cast_add, Nat.cast_one, fourier_add, star_mul, ← circleChar_def]
  have hunit : circleChar θ * star (circleChar θ) = 1 := by
    rw [← circleChar_inv, mul_inv_cancel₀ (circleChar_ne_zero θ)]
  linear_combination ((boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ *
    star ((fourier (T := 1) (n : ℤ) θ : ℂ))) * hunit

/-- On $H^2(\mathbb{D})$, $\|D_w f\|_2 \le (1 - |w|)^{-1} \|f\|_2$ (`OPAs_ACT_I_FINAL.tex:501`). -/
theorem norm_diffQuotient_two_le (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace 2) :
    (1 - ‖w‖) * ‖diffQuotient 2 w hw f‖ ≤ ‖f‖ := by
  set dq := diffQuotient 2 w hw f
  have hrel : ∀ n : ℕ, taylorCoeffCLM 2 n dq =
      taylorCoeffCLM 2 (n + 1) f + w * taylorCoeffCLM 2 (n + 1) dq := fun n ↦ by
    have hmul : polyMulHardy 2 dq X - w • dq = f - f w • DiskHardySpace.monomial 2 0 := by
      have hid := polyMulHardy_diffQuotient_X_sub_C w hw f
      rwa [polyMulHardy_sub_right, polyMulHardy_C_eq_smul] at hid
    have hc := congrArg (taylorCoeffCLM 2 (n + 1)) hmul
    rw [map_sub, map_smul, map_sub, map_smul, taylorCoeffCLM_polyMulHardy_X,
      taylorCoeffCLM_monomial, smul_eq_mul, smul_eq_mul] at hc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, sub_zero] at hc
    exact sub_eq_iff_eq_add.mp hc
  have htail : ∀ (g : DiskHardySpace 2) (N : ℕ),
      Real.sqrt (∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 (i + 1) g‖ ^ 2) ≤ ‖g‖ := fun g N ↦ by
    have hs1 : ∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 (i + 1) g‖ ^ 2 ≤
        ∑ i ∈ Finset.range (N + 1), ‖taylorCoeffCLM 2 i g‖ ^ 2 := by
      rw [Finset.sum_range_succ']; linarith [sq_nonneg ‖taylorCoeffCLM 2 0 g‖]
    exact (Real.sqrt_le_sqrt (hs1.trans (sum_le_hasSum (Finset.range (N + 1))
      (fun _ _ ↦ sq_nonneg _) (parseval_diskHardySpace_two g)))).trans_eq
      (Real.sqrt_sq (norm_nonneg g))
  have hfin : ∀ N : ℕ,
      Real.sqrt (∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 i dq‖ ^ 2) ≤ ‖f‖ + ‖w‖ * ‖dq‖ := fun N ↦ by
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ taylorCoeffCLM 2 (i.1 + 1) f)
    let y : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun i : Fin N ↦ w * taylorCoeffCLM 2 (i.1 + 1) dq)
    have hxy : x + y = WithLp.toLp 2 (fun i : Fin N ↦ taylorCoeffCLM 2 i.1 dq) := by
      ext i; exact (hrel i.1).symm
    have htri := norm_add_le x y
    rw [hxy, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at htri
    have hs_xy : ∑ i : Fin N, ‖taylorCoeffCLM 2 i.1 dq‖ ^ 2 =
        ∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 i dq‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ ‖taylorCoeffCLM 2 i dq‖ ^ 2) N
    have hs_x : ∑ i : Fin N, ‖taylorCoeffCLM 2 (i.1 + 1) f‖ ^ 2 =
        ∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 (i + 1) f‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ ‖taylorCoeffCLM 2 (i + 1) f‖ ^ 2) N
    have hs_y : ∑ i : Fin N, ‖w * taylorCoeffCLM 2 (i.1 + 1) dq‖ ^ 2 =
        ∑ i ∈ Finset.range N, ‖w * taylorCoeffCLM 2 (i + 1) dq‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun i ↦ ‖w * taylorCoeffCLM 2 (i + 1) dq‖ ^ 2) N
    change Real.sqrt (∑ i : Fin N, ‖taylorCoeffCLM 2 i.1 dq‖ ^ 2) ≤
      Real.sqrt (∑ i : Fin N, ‖taylorCoeffCLM 2 (i.1 + 1) f‖ ^ 2) +
      Real.sqrt (∑ i : Fin N, ‖w * taylorCoeffCLM 2 (i.1 + 1) dq‖ ^ 2) at htri
    rw [hs_xy, hs_x, hs_y] at htri
    have hy_le : Real.sqrt (∑ i ∈ Finset.range N, ‖w * taylorCoeffCLM 2 (i + 1) dq‖ ^ 2) ≤
        ‖w‖ * ‖dq‖ := by
      have hf : ∑ i ∈ Finset.range N, ‖w * taylorCoeffCLM 2 (i + 1) dq‖ ^ 2 =
          ‖w‖ ^ 2 * ∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 (i + 1) dq‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, mul_pow]
      rw [hf, Real.sqrt_mul (sq_nonneg ‖w‖), Real.sqrt_sq (norm_nonneg w)]
      exact mul_le_mul_of_nonneg_left (htail dq N) (norm_nonneg w)
    exact htri.trans (add_le_add (htail f N) hy_le)
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (∑ i ∈ Finset.range N, ‖taylorCoeffCLM 2 i dq‖ ^ 2))
      atTop (𝓝 ‖dq‖) := by
    rw [← Real.sqrt_sq (norm_nonneg dq)]
    exact (Real.continuous_sqrt.tendsto (‖dq‖ ^ 2)).comp
      (parseval_diskHardySpace_two dq).tendsto_sum_nat
  have hle_sum : ‖dq‖ ≤ ‖f‖ + ‖w‖ * ‖dq‖ :=
    le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall hfin)
  linarith

private lemma diffQuotient_linear_root_eq (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) (hw0 : w ≠ 0)
    (Q₀ : ℂ) (f : DiskHardySpace p) :
    diffQuotient p w hw
        (polyMulHardy p f (C Q₀ * (1 - C w⁻¹ * X)) - DiskHardySpace.monomial p 0) =
      (-Q₀ / w) • f := by
  ext z hz
  set Q : ℂ[X] := C Q₀ * (1 - C w⁻¹ * X)
  have hQw : Q.eval w = 0 := by simp [Q, inv_mul_cancel₀ hw0]
  have hgw : (polyMulHardy p f Q - DiskHardySpace.monomial p 0) w = -1 := by
    rw [DiskHardySpace.sub_apply, polyMulHardy_apply_of_mem f Q hw, hQw, zero_mul,
      monomial_apply_of_mem 0 hw, pow_zero, zero_sub]
  by_cases hzw : z = w
  · rw [hzw, diffQuotient_apply_self w hw, DiskHardySpace.smul_apply]
    have hd_sub : deriv (polyMulHardy p f Q - DiskHardySpace.monomial p 0) w =
        deriv (fun x ↦ Q.eval x * f x - 1) w := Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      rw [DiskHardySpace.sub_apply, polyMulHardy_apply_of_mem f Q hx,
        monomial_apply_of_mem 0 hx, pow_zero])
    have hd_prod : HasDerivAt (fun x ↦ Q.eval x * f x)
        (deriv (fun x ↦ Q.eval x) w * f w + Q.eval w * deriv f w) w :=
      (Q.differentiable.differentiableAt.hasDerivAt).mul
        ((f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
    rw [hd_sub, deriv_sub_const, hd_prod.deriv, hQw, zero_mul, add_zero]
    have hQd : deriv (fun x ↦ Q.eval x) w = -Q₀ / w := by
      have hdQ : HasDerivAt (fun x ↦ Q₀ * (1 - w⁻¹ * x)) (Q₀ * -(w⁻¹ * 1)) w :=
        ((hasDerivAt_id w).const_mul w⁻¹ |>.const_sub 1).const_mul Q₀
      rw [show (fun x ↦ Q.eval x) = (fun x ↦ Q₀ * (1 - w⁻¹ * x)) from funext fun x ↦ by simp [Q],
        hdQ.deriv]; ring
    rw [hQd]
  · rw [diffQuotient_apply_of_ne w hw _ hz hzw, hgw, DiskHardySpace.sub_apply,
      polyMulHardy_apply_of_mem f Q hz, monomial_apply_of_mem 0 hz, pow_zero,
      DiskHardySpace.smul_apply]
    have hQz : Q.eval z = (-Q₀ / w) * (z - w) := by
      simp only [Q, eval_mul, eval_C, eval_sub, eval_one, eval_X]; field_simp [hw0]; ring
    rw [hQz]; have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw; field_simp [hzw']; ring

/-- **Proposition (`\label{fromdiffquot}`, exact for $p = 2$)**: if $Q(z) = Q_0 (1 - z/z_0)$ with
$z_0 \in \mathbb{D} \setminus \{0\}$ and $Q_0 \neq 0$, then
`|z₀| ≥ ‖Q₀ f‖₂ / (‖Q₀ f‖₂ + ‖Q f - 1‖₂)`. -/
theorem norm_root_ge_of_linear_two (f : DiskHardySpace 2) {Q₀ z₀ : ℂ} (hQ₀ : Q₀ ≠ 0)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀0 : z₀ ≠ 0) :
    ‖polyMulHardy 2 f (C Q₀)‖ /
        (‖polyMulHardy 2 f (C Q₀)‖ +
          ‖polyMulHardy 2 f (C Q₀ * (1 - C z₀⁻¹ * X)) - DiskHardySpace.monomial 2 0‖) ≤
      ‖z₀‖ := by
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  set Q : ℂ[X] := C Q₀ * (1 - C z₀⁻¹ * X)
  have hbd := norm_diffQuotient_two_le z₀ hz₀ (polyMulHardy 2 f Q - DiskHardySpace.monomial 2 0)
  rw [diffQuotient_linear_root_eq z₀ hz₀ hz₀0 Q₀ f, norm_smul, norm_div, norm_neg] at hbd
  have hQ₀f : ‖polyMulHardy 2 f (C Q₀)‖ = ‖Q₀‖ * ‖f‖ := by rw [polyMulHardy_C_eq_smul, norm_smul]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← hQ₀f, div_le_iff₀ hz₀_pos] at hbd
  have hden_pos :
      0 < ‖polyMulHardy 2 f (C Q₀)‖ + ‖polyMulHardy 2 f Q - DiskHardySpace.monomial 2 0‖ := by
    by_contra hle; push Not at hle
    have h0a : ‖polyMulHardy 2 f (C Q₀)‖ = 0 := le_antisymm
      (by linarith [norm_nonneg (polyMulHardy 2 f Q - DiskHardySpace.monomial 2 0)]) (norm_nonneg _)
    have h0b : ‖polyMulHardy 2 f Q - DiskHardySpace.monomial 2 0‖ = 0 := le_antisymm
      (by linarith [norm_nonneg (polyMulHardy 2 f (C Q₀))]) (norm_nonneg _)
    rw [hQ₀f, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h0a
    rcases h0a with rfl | rfl
    · exact hQ₀ rfl
    · rw [polyMulHardy_zero_left, zero_sub, norm_neg, norm_monomial] at h0b; norm_num at h0b
  rw [div_le_iff₀ hden_pos]; nlinarith

/-- **Repaired Proposition (`\label{fromdiffquot}`, general $1 \le p$)**: for all $1 \le p$,
`‖Q₀ f‖_p / (‖Q₀ f‖_p + ‖Q f - 1‖_p + 1) ≤ ‖z₀‖`. -/
theorem norm_root_ge_of_linear_repaired (f : DiskHardySpace p) {Q₀ z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀0 : z₀ ≠ 0) :
    ‖polyMulHardy p f (C Q₀)‖ /
        (‖polyMulHardy p f (C Q₀)‖ +
          ‖polyMulHardy p f (C Q₀ * (1 - C z₀⁻¹ * X)) - DiskHardySpace.monomial p 0‖ + 1) ≤
      ‖z₀‖ := by
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  set Q : ℂ[X] := C Q₀ * (1 - C z₀⁻¹ * X)
  have hbd := norm_diffQuotient_le z₀ hz₀ (polyMulHardy p f Q - DiskHardySpace.monomial p 0)
  have hQw : Q.eval z₀ = 0 := by simp [Q, inv_mul_cancel₀ hz₀0]
  have hgw : (polyMulHardy p f Q - DiskHardySpace.monomial p 0) z₀ = -1 := by
    rw [DiskHardySpace.sub_apply, polyMulHardy_apply_of_mem f Q hz₀, hQw, zero_mul,
      monomial_apply_of_mem 0 hz₀, pow_zero, zero_sub]
  rw [diffQuotient_linear_root_eq z₀ hz₀ hz₀0 Q₀ f, hgw, norm_smul, norm_div, norm_neg,
    neg_one_smul, sub_neg_eq_add] at hbd
  have hQ₀f : ‖polyMulHardy p f (C Q₀)‖ = ‖Q₀‖ * ‖f‖ := by rw [polyMulHardy_C_eq_smul, norm_smul]
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← hQ₀f, div_le_iff₀ hz₀_pos] at hbd
  have htri : ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0 + DiskHardySpace.monomial p 0‖ ≤
      ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ + 1 := by
    simpa [norm_monomial] using
      norm_add_le (polyMulHardy p f Q - DiskHardySpace.monomial p 0) (DiskHardySpace.monomial p 0)
  have hden_pos :
      0 < ‖polyMulHardy p f (C Q₀)‖ +
        ‖polyMulHardy p f Q - DiskHardySpace.monomial p 0‖ + 1 := by
    linarith [norm_nonneg (polyMulHardy p f (C Q₀)),
      norm_nonneg (polyMulHardy p f Q - DiskHardySpace.monomial p 0)]
  rw [div_le_iff₀ hden_pos]; nlinarith

local instance instFactOneLeFour : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩

/-- Exact $H^4$ norm-fourth-power formula for polynomials of degree `≤ d`. -/
theorem norm_polyToHardy_four_rpow_four_of_natDegree_le (P : ℂ[X]) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    ‖polyToHardy 4 P‖ ^ (4 : ℝ) = ∑ n ∈ Finset.range (2 * d + 1), ‖(P ^ 2).coeff n‖ ^ 2 := by
  have h2_eq : ‖polyToHardy 4 P‖ ^ (4 : ℝ) = ‖polyToHardy 2 (P ^ 2)‖ ^ 2 := by
    rw [← (boundaryLp 4).norm_map, ← (boundaryLp 2).norm_map, Lp.norm_def, Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable _),
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (1 / (4 : ℝ)) * 4 = 1 by norm_num, show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
      Real.rpow_one, Real.rpow_one]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [boundaryLp_polyToHardy_ae_eq (p := 4) P,
      boundaryLp_polyToHardy_ae_eq (p := 2) (P ^ 2)] with θ hθ4 hθ2
    rw [hθ4, hθ2, eval_pow, eNorm_pow, ← ENNReal.rpow_natCast (‖eval (circleChar θ) P‖ₑ) 2,
      ← ENNReal.rpow_mul]; norm_num
  have hsum := parseval_diskHardySpace_two (polyToHardy 2 (P ^ 2))
  simp only [taylorCoeffCLM_polyToHardy] at hsum
  have hdeg2 : ∀ n ≥ 2 * d + 1, (P ^ 2).coeff n = 0 := fun n hn ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have := Polynomial.natDegree_pow_le (p := P) (n := 2); omega)
  rw [h2_eq, hsum.unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ by
    rw [hdeg2 n (not_lt.mp (Finset.mem_range.not.mp hn)), norm_zero, sq, mul_zero])]

private lemma coeff_sq_eq_sum_range (P : ℂ[X]) (n : ℕ) :
    (P ^ 2).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * P.coeff (n - i) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **Counterexample (`OPAs_ACT_I_FINAL.tex:506-515`)**: the raw unguarded inequality of
Proposition `\label{fromdiffquot}` fails at $p = 4$ for $f(z) = 3 - 2z$, $Q_0 = 1/100$,
$z_0 = 1/100$. -/
theorem not_fromdiffquot_four :
    let f : DiskHardySpace 4 := polyToHardy 4 (C 3 - C 2 * X)
    let Q₀ : ℂ := 1 / 100
    let z₀ : ℂ := 1 / 100
    let Q : ℂ[X] := C Q₀ * (1 - C z₀⁻¹ * X)
    ¬ (‖polyMulHardy 4 f (C Q₀)‖ /
        (‖polyMulHardy 4 f (C Q₀)‖ +
          ‖polyMulHardy 4 f Q - DiskHardySpace.monomial 4 0‖) ≤ ‖z₀‖) := by
  intro f Q₀ z₀ Q hle
  let P₁ : ℂ[X] := C (3 / 100 : ℂ) - C (2 / 100 : ℂ) * X
  let P₂ : ℂ[X] := C (-97 / 100 : ℂ) - C (302 / 100 : ℂ) * X + C (200 / 100 : ℂ) * X ^ 2
  have h1 : polyMulHardy 4 f (C Q₀) = polyToHardy 4 P₁ := by
    ext z hz; simp only [f, Q₀, P₁, polyMulHardy_apply_of_mem _ _ hz, polyToHardy_apply_of_mem _ hz,
      eval_sub, eval_mul, eval_C, eval_X]; ring
  have h2 : polyMulHardy 4 f Q - DiskHardySpace.monomial 4 0 = polyToHardy 4 P₂ := by
    ext z hz; simp only [f, Q, Q₀, z₀, P₂, DiskHardySpace.sub_apply,
      polyMulHardy_apply_of_mem _ _ hz, polyToHardy_apply_of_mem _ hz,
      monomial_apply_of_mem 0 hz, pow_zero, eval_add, eval_sub, eval_mul, eval_pow, eval_one,
      eval_C, eval_X]; ring
  have hz₀_norm : ‖z₀‖ = 1 / 100 := by
    dsimp [z₀]; rw [show (1 / 100 : ℂ) = ((1 / 100 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  set n₁ := ‖polyMulHardy 4 f (C Q₀)‖; set n₂ := ‖polyMulHardy 4 f Q - DiskHardySpace.monomial 4 0‖
  have hn₁_nn : 0 ≤ n₁ := norm_nonneg _; have hn₂_nn : 0 ≤ n₂ := norm_nonneg _
  have hdeg₁ : P₁.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hdeg₂ : P₂.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hn₁4 : n₁ ^ (4 : ℝ) = 241 / 100000000 := by
    dsimp [n₁]; rw [h1, norm_polyToHardy_four_rpow_four_of_natDegree_le P₁ hdeg₁]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sq_eq_sum_range, P₁,
      coeff_sub, coeff_C_mul, coeff_X, coeff_C, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hn₂4 : n₂ ^ (4 : ℝ) = 22459902241 / 100000000 := by
    dsimp [n₂]; rw [h2, norm_polyToHardy_four_rpow_four_of_natDegree_le P₂ hdeg₂]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sq_eq_sum_range, P₂,
      coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hden_pos : 0 < n₁ + n₂ := by
    by_contra hle0; push Not at hle0
    have hn₁0 : n₁ = 0 := le_antisymm (by linarith) hn₁_nn
    have h40 : n₁ ^ (4 : ℝ) = 0 := by rw [hn₁0]; norm_num
    linarith
  rw [hz₀_norm, div_le_iff₀ hden_pos] at hle
  have hpow4 := Real.rpow_le_rpow (mul_nonneg (by norm_num) hn₁_nn)
    (by linarith : 99 * n₁ ≤ n₂) (by norm_num : (0 : ℝ) ≤ 4)
  rw [Real.mul_rpow (by norm_num) hn₁_nn, hn₁4, hn₂4] at hpow4; norm_num at hpow4

end DiffQuotientLemmas

end Papers.arxiv_2305_16068
