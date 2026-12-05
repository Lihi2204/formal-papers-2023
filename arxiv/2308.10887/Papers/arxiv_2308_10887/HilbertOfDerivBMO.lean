module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.HilbertTransformSmooth

import PaperLib.Analysis.HarmonicAnalysis.DavidJourneCorollaries
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert Transform of $A'$ and $\mathrm{BMO}(\mathbb{R})$ Membership for Lipschitz $A$

This module constructs the canonical $\mathrm{BMO}(\mathbb{R})$ extension `hilbertOfDeriv A hA`
representing $H(A')$ for an arbitrary $L$-Lipschitz profile $A : \mathbb{R} \to \mathbb{R}$ by
splitting $A'$ across growing centered balls $B(0, 2^{n+1})$ and subtracting a convergent
zero-centered tail kernel, proves local integrability and overlap compatibility across scales, and
establishes `TauCeti.MemBMO (hilbertOfDeriv A hA) volume` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.integrableOn_abs_rpow_neg_two_compl_ball`,
  `Papers.arxiv_2308_10887.integral_abs_rpow_neg_two_compl_ball`: integrability and exact
  value $2 R^{-1}$ of $\int_{|y| \ge R} |y|^{-2} \, dy$.
* `Papers.arxiv_2308_10887.integrableOn_hilbertKernel_sub_compl_ball`: exterior integrability
  of the subtracted Hilbert kernel $(\pi (x - y))^{-1} - (\pi (0 - y))^{-1}$ for $|x| < R$.
* `Papers.arxiv_2308_10887.memLp_indicator_deriv_complex`,
  `Papers.arxiv_2308_10887.derivIndicatorLp`,
  `Papers.arxiv_2308_10887.coeFn_derivIndicatorLp`: $L^2(\mathbb{R}; \mathbb{C})$ truncation
  of $A'$ on finite-measure measurable sets.
* `Papers.arxiv_2308_10887.hilbertOfDerivPiece`, `Papers.arxiv_2308_10887.hilbertOfDeriv`,
  `Papers.arxiv_2308_10887.ae_hilbertOfDeriv_eq_piece`: scale-consistent construction of
  $H(A')$ modulo constants.
* `Papers.arxiv_2308_10887.locallyIntegrable_hilbertOfDeriv`,
  `Papers.arxiv_2308_10887.memBMO_hilbertOfDeriv`: local integrability and
  $\mathrm{BMO}(\mathbb{R})$ membership of `hilbertOfDeriv A hA`.

## Source correspondence

* `main.tex`: §1.4 and §4.1 (`\label{t_com}`, $\mathcal{C}_A(1)
  = H(A') \in \mathrm{BMO}(\mathbb{R})$ for Lipschitz $A$).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2308_10887

/-! ### 1. Kernel Tail Estimates and Truncated Derivative $L^2$ Elements -/

/-- The function $y \mapsto |y|^{-2}$ is integrable on the exterior $(B(0, R))^c$ for every
$R > 0$. -/
theorem integrableOn_abs_rpow_neg_two_compl_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Metric.ball (0 : ℝ) R)ᶜ volume := by
  have hpos : IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Set.Ici R) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) hR).congr_set_ae
        MeasureTheory.Ioi_ae_eq_Ici.symm)
      (fun y (hy : R ≤ y) ↦ by rw [abs_of_pos (hR.trans_le hy)]) measurableSet_Ici
  have hneg : IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Set.Iic (-R)) volume := by
    have hcomp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hpos
    exact (hcomp.mono_set (s := Set.Iic (-R)) fun y (hy : y ≤ -R) ↦
      show R ≤ -y by linarith).congr_fun (fun y _ ↦ by simp) measurableSet_Iic
  have hunion : (Metric.ball (0 : ℝ) R)ᶜ ⊆ Set.Iic (-R) ∪ Set.Ici R := fun y hy ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
    rcases le_abs.mp hy with hge | hle
    · exact Or.inr hge
    · exact Or.inl (Set.mem_Iic.mpr (by linarith))
  exact IntegrableOn.mono_set (hneg.union hpos) hunion

/-- Exact exterior integral $\int_{|y| \ge R} |y|^{-2} \, dy = 2 R^{-1}$ for $R > 0$. -/
theorem integral_abs_rpow_neg_two_compl_ball {R : ℝ} (hR : 0 < R) :
    ∫ y in (Metric.ball (0 : ℝ) R)ᶜ, |y| ^ (-(2 : ℝ)) = 2 * R⁻¹ := by
  have hpos : IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Set.Ioi R) volume :=
    (integrableOn_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) hR).congr_fun
      (fun y (hy : R < y) ↦ by rw [abs_of_pos (hR.trans hy)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun y : ℝ ↦ |y| ^ (-(2 : ℝ))) (Set.Iic (-R)) volume :=
    (integrableOn_abs_rpow_neg_two_compl_ball hR).mono_set fun y (hy : y ≤ -R) ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
      exact (neg_le_abs y).trans' (by linarith)
  have hev_pos : ∫ y in Set.Ioi R, |y| ^ (-(2 : ℝ)) = R⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y (hy : R < y) ↦ by
        rw [abs_of_pos (hR.trans hy)],
      integral_Ioi_rpow_of_lt (show -(2 : ℝ) < -1 by norm_num) hR]
    norm_num [Real.rpow_neg_one]
  have hev_neg : ∫ y in Set.Iic (-R), |y| ^ (-(2 : ℝ)) = R⁻¹ := by
    have hcomp := integral_comp_neg_Ioi R (fun y : ℝ ↦ |y| ^ (-(2 : ℝ)))
    rw [← hcomp, ← hev_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by simp
  have hae_set : (Metric.ball (0 : ℝ) R)ᶜ =ᵐ[volume] Set.Iic (-R) ∪ Set.Ioi R := by
    have hdiff : ((Metric.ball (0 : ℝ) R)ᶜ \ (Set.Iic (-R) ∪ Set.Ioi R)) ∪
        ((Set.Iic (-R) ∪ Set.Ioi R) \ (Metric.ball (0 : ℝ) R)ᶜ) ⊆ ({R} : Set ℝ) := by
      intro y hy
      simp only [mem_union, Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs,
        not_lt, Set.mem_Iic, Set.mem_Ioi, not_or, not_le, mem_singleton_iff] at hy ⊢
      rcases hy with ⟨h1, h2, h3⟩ | ⟨h1 | h1, h2⟩
      · rcases le_abs.mp h1 with hge | hle <;> linarith
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    exact ae_eq_set.mpr ⟨measure_mono_null (subset_union_left.trans hdiff) (measure_singleton R),
      measure_mono_null (subset_union_right.trans hdiff) (measure_singleton R)⟩
  rw [setIntegral_congr_set hae_set,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      linarith [show _ ≤ _ from h1, show _ < _ from h2])
    measurableSet_Ioi hneg hpos, hev_neg, hev_pos]
  ring

private lemma measurable_hilbertKernel_sub_mul_deriv (A : ℝ → ℝ) (x x₀ : ℝ) :
    Measurable fun y : ℝ ↦
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) :=
  (Complex.measurable_ofReal.comp ((measurable_const.mul
    (measurable_const.sub measurable_id)).inv.sub
    (measurable_const.mul (measurable_const.sub measurable_id)).inv)).mul
    (Complex.measurable_ofReal.comp (measurable_deriv A))

private lemma measurable_hilbertKernel_mul_deriv (A : ℝ → ℝ) (x : ℝ) :
    Measurable fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ) :=
  (Complex.measurable_ofReal.comp (measurable_const.mul
    (measurable_const.sub measurable_id)).inv).mul
    (Complex.measurable_ofReal.comp (measurable_deriv A))

private lemma integrableOn_hilbertKernel_mul_deriv_of_dist_le {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {x δ : ℝ} (hδ : 0 < δ) {s : Set ℝ} (hs : MeasurableSet s)
    (hs_fin : volume s < ∞) (hbound : ∀ y ∈ s, δ ≤ |x - y|) :
    IntegrableOn (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) s volume := by
  refine (integrableOn_const (C := (Real.pi * δ)⁻¹ * (L : ℝ)) hs_fin.ne).mono'
    (measurable_hilbertKernel_mul_deriv A x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_mul,
    abs_of_pos Real.pi_pos]
  exact mul_le_mul (inv_anti₀ (mul_pos Real.pi_pos hδ)
    (mul_le_mul_of_nonneg_left (hbound y hy) Real.pi_pos.le))
    (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
    (abs_nonneg _) (by positivity)

private lemma hilbertKernel_sub_eq {x x₀ y : ℝ} (hxy : x - y ≠ 0) (hx0y : x₀ - y ≠ 0) :
    (Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ =
      -Real.pi⁻¹ * (x - x₀) / ((x - y) * (x₀ - y)) := by
  field_simp [Real.pi_ne_zero, hxy, hx0y]
  ring

private lemma norm_hilbertKernel_sub_mul_deriv_le {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {x x₀ y r : ℝ} (hr : 0 < r) (hx : |x - x₀| < r) (hy : 2 * r ≤ |y - x₀|) :
    ‖(((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)‖ ≤
      (2 * Real.pi⁻¹ * (L : ℝ) * r) * |y - x₀| ^ (-(2 : ℝ)) := by
  have hy_pos : 0 < |y - x₀| := lt_of_lt_of_le (by positivity) hy
  have hxy_ge : |y - x₀| / 2 ≤ |x - y| := by
    have htri : |y - x₀| ≤ |x - y| + |x - x₀| := by
      simpa [Real.dist_eq, abs_sub_comm] using dist_triangle y x x₀
    linarith
  have hxy_pos : 0 < |x - y| := lt_of_lt_of_le (half_pos hy_pos) hxy_ge
  have hxy_ne : x - y ≠ 0 := fun h ↦ hxy_pos.ne' (by rw [h, abs_zero])
  have hx0y_ne : x₀ - y ≠ 0 := fun h ↦ hy_pos.ne' (by rw [abs_sub_comm, h, abs_zero])
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    hilbertKernel_sub_eq hxy_ne hx0y_ne, abs_div, abs_mul, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr Real.pi_pos), abs_sub_comm x₀ y, Real.rpow_neg hy_pos.le,
    Real.rpow_two, div_eq_mul_inv]
  have h1 : Real.pi⁻¹ * |x - x₀| * (|x - y| * |y - x₀|)⁻¹ ≤
      2 * Real.pi⁻¹ * r * (|y - x₀| ^ 2)⁻¹ := by
    have hle1 : Real.pi⁻¹ * |x - x₀| * (|x - y| * |y - x₀|)⁻¹ ≤
        Real.pi⁻¹ * r * (|y - x₀| / 2 * |y - x₀|)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx.le (inv_nonneg.mpr Real.pi_pos.le))
        (inv_anti₀ (mul_pos (half_pos hy_pos) hy_pos)
          (mul_le_mul_of_nonneg_right hxy_ge (abs_nonneg _)))
        (by positivity) (by positivity)
    have heq2 : Real.pi⁻¹ * r * (|y - x₀| / 2 * |y - x₀|)⁻¹ =
        2 * Real.pi⁻¹ * r * (|y - x₀| ^ 2)⁻¹ := by
      field_simp [hy_pos.ne']
    linarith
  calc Real.pi⁻¹ * |x - x₀| * (|x - y| * |y - x₀|)⁻¹ * |deriv A y|
      ≤ (2 * Real.pi⁻¹ * r * (|y - x₀| ^ 2)⁻¹) * (L : ℝ) :=
        mul_le_mul h1
          (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
          (abs_nonneg _) (by positivity)
    _ = (2 * Real.pi⁻¹ * (L : ℝ) * r) * (|y - x₀| ^ 2)⁻¹ := by ring

private lemma compl_eq_sdiff_union_compl {s t : Set ℝ} (hst : s ⊆ t) :
    sᶜ = (t \ s) ∪ tᶜ := by
  ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]; constructor
  · intro h; by_cases hm : y ∈ t
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr hm
  · rintro (⟨_, h⟩ | h)
    · exact h
    · exact fun hm ↦ h (hst hm)

private lemma integrableOn_abs_sub_rpow_neg_two_compl_ball (x₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℝ ↦ |y - x₀| ^ (-(2 : ℝ))) (Metric.ball x₀ R)ᶜ volume := by
  have hpre : (fun y : ℝ ↦ y - x₀) ⁻¹' (Metric.ball (0 : ℝ) R)ᶜ = (Metric.ball x₀ R)ᶜ := by
    ext y; simp [Real.dist_eq]
  rw [← hpre]
  exact ((measurePreserving_sub_right (volume : Measure ℝ) x₀).integrableOn_comp_preimage
    (Homeomorph.subRight x₀).measurableEmbedding).mpr (integrableOn_abs_rpow_neg_two_compl_ball hR)

private lemma integral_abs_sub_rpow_neg_two_compl_ball (x₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ y in (Metric.ball x₀ R)ᶜ, |y - x₀| ^ (-(2 : ℝ)) = 2 * R⁻¹ := by
  have hpre : (fun y : ℝ ↦ y - x₀) ⁻¹' (Metric.ball (0 : ℝ) R)ᶜ = (Metric.ball x₀ R)ᶜ := by
    ext y; simp [Real.dist_eq]
  have hcov := ((measurePreserving_sub_right (volume : Measure ℝ) x₀).setIntegral_preimage_emb
    (Homeomorph.subRight x₀).measurableEmbedding (fun u : ℝ ↦ |u| ^ (-(2 : ℝ)))
    (Metric.ball (0 : ℝ) R)ᶜ)
  rw [hpre] at hcov
  rw [hcov, integral_abs_rpow_neg_two_compl_ball hR]

private lemma integrableOn_hilbertKernel_sub_mul_deriv_compl_ball_of_lt {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {x x₀ r : ℝ} (hr : 0 < r) (hx : |x - x₀| < r) :
    IntegrableOn
      (fun y : ℝ ↦
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ))
      (Metric.ball x₀ (2 * r))ᶜ volume := by
  have hdom : IntegrableOn
      (fun y : ℝ ↦ (2 * Real.pi⁻¹ * (L : ℝ) * r) * |y - x₀| ^ (-(2 : ℝ)))
      (Metric.ball x₀ (2 * r))ᶜ volume :=
    (integrableOn_abs_sub_rpow_neg_two_compl_ball x₀ (by positivity : 0 < 2 * r)).const_mul _
  refine hdom.mono' (measurable_hilbertKernel_sub_mul_deriv A x x₀).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball, Real.dist_eq, not_lt] at hy
  exact norm_hilbertKernel_sub_mul_deriv_le hA hr hx hy

private lemma norm_integral_hilbertKernel_sub_compl_ball_le {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {x x₀ r : ℝ} (hr : 0 < r) (hx : |x - x₀| < r) :
    ‖∫ y in (Metric.ball x₀ (2 * r))ᶜ,
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)‖ ≤
      2 * Real.pi⁻¹ * (L : ℝ) := by
  have hint := integrableOn_hilbertKernel_sub_mul_deriv_compl_ball_of_lt hA hr hx
  have hdom : IntegrableOn
      (fun y : ℝ ↦ (2 * Real.pi⁻¹ * (L : ℝ) * r) * |y - x₀| ^ (-(2 : ℝ)))
      (Metric.ball x₀ (2 * r))ᶜ volume :=
    (integrableOn_abs_sub_rpow_neg_two_compl_ball x₀ (by positivity : 0 < 2 * r)).const_mul _
  calc ‖∫ y in (Metric.ball x₀ (2 * r))ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)‖
      ≤ ∫ y in (Metric.ball x₀ (2 * r))ᶜ,
          ‖(((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) *
            ((deriv A y : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in (Metric.ball x₀ (2 * r))ᶜ,
          (2 * Real.pi⁻¹ * (L : ℝ) * r) * |y - x₀| ^ (-(2 : ℝ)) := by
        refine setIntegral_mono_on hint.norm hdom measurableSet_ball.compl fun y hy ↦ ?_
        rw [mem_compl_iff, mem_ball, Real.dist_eq, not_lt] at hy
        exact norm_hilbertKernel_sub_mul_deriv_le hA hr hx hy
    _ = 2 * Real.pi⁻¹ * (L : ℝ) := by
        rw [integral_const_mul, integral_abs_sub_rpow_neg_two_compl_ball x₀
          (by positivity : 0 < 2 * r)]
        field_simp [hr.ne']

/-- Integrability of the subtracted Hilbert kernel $y \mapsto (\pi(x - y))^{-1} -
(\pi(0 - y))^{-1}$ on the exterior $(B(0, R))^c$ whenever $|x| < R$. -/
theorem integrableOn_hilbertKernel_sub_compl_ball {x R : ℝ} (hR : 0 < R) (hx : |x| < R) :
    IntegrableOn (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ))
      (Metric.ball (0 : ℝ) R)ᶜ volume := by
  have hdelta : 0 < R - |x| := sub_pos.mpr hx
  have hdom : IntegrableOn (fun y : ℝ ↦ (Real.pi⁻¹ * |x| * R / (R - |x|)) * |y| ^ (-(2 : ℝ)))
      (Metric.ball (0 : ℝ) R)ᶜ volume :=
    (integrableOn_abs_rpow_neg_two_compl_ball hR).const_mul _
  refine hdom.mono'
    (((continuous_const.mul (continuous_const.sub continuous_id)).measurable.inv.sub
      (continuous_const.mul
        (continuous_const.sub continuous_id)).measurable.inv).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at hy
  have hy_pos : 0 < |y| := lt_of_lt_of_le hR hy
  have hxy_ge : ((R - |x|) / R) * |y| ≤ |x - y| := by
    have htri : |y| ≤ |x - y| + |x| := by
      simpa [Real.dist_eq, abs_sub_comm] using dist_triangle y x 0
    have hdiv : |x| ≤ (|x| / R) * |y| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg x)
    nlinarith [show ((R - |x|) / R) * |y| = |y| - (|x| / R) * |y| by field_simp [hR.ne']]
  have hxy_pos : 0 < |x - y| := lt_of_lt_of_le (by positivity) hxy_ge
  have hxy_ne : x - y ≠ 0 := fun h ↦ hxy_pos.ne' (by rw [h, abs_zero])
  have h0y_ne : (0 : ℝ) - y ≠ 0 := fun h ↦
    hy_pos.ne' (by rw [zero_sub, neg_eq_zero] at h; rw [h, abs_zero])
  rw [Real.norm_eq_abs, hilbertKernel_sub_eq hxy_ne h0y_ne, abs_div, abs_mul, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr Real.pi_pos), sub_zero, zero_sub, abs_neg,
    Real.rpow_neg hy_pos.le, Real.rpow_two, div_eq_mul_inv]
  have hden : ((R - |x|) / R) * (|y| * |y|) ≤ |x - y| * |y| := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hxy_ge (abs_nonneg y)
  calc Real.pi⁻¹ * |x| * (|x - y| * |y|)⁻¹
      ≤ Real.pi⁻¹ * |x| * (((R - |x|) / R) * (|y| * |y|))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
    _ = (Real.pi⁻¹ * |x| * R / (R - |x|)) * (|y| ^ 2)⁻¹ := by
        rw [sq]; field_simp [hR.ne', hdelta.ne', hy_pos.ne']

private lemma integrableOn_hilbertKernel_sub_mul_deriv_compl_ball {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {x R : ℝ} (hR : 0 < R) (hx : |x| < R) :
    IntegrableOn
      (fun y : ℝ ↦
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ))
      (Metric.ball (0 : ℝ) R)ᶜ volume := by
  refine ((integrableOn_hilbertKernel_sub_compl_ball hR hx).norm.const_mul (L : ℝ)).mono'
    (measurable_hilbertKernel_sub_mul_deriv A x 0).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hA (x₀ := y))
    (abs_nonneg _)

/-- For an $L$-Lipschitz profile $A : \mathbb{R} \to \mathbb{R}$ and any measurable set $s$ of
finite Lebesgue measure, the truncated derivative $\mathbf{1}_s A'$ lies in
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_indicator_deriv_complex {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_fin : volume s ≠ ⊤) :
    MemLp (s.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ)) 2 volume := by
  have hbase : MemLp (s.indicator fun _ : ℝ ↦ (L : ℝ)) 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet (L : ℝ) (Or.inr hs_fin)
  refine hbase.mono'
    ((Complex.measurable_ofReal.comp (measurable_deriv A)).indicator hs).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.norm_real]
    exact norm_deriv_le_of_lipschitz hA (x₀ := y)
  · simp [hy]

/-- The $L^2(\mathbb{R}; \mathbb{C})$ class of the truncated derivative $\mathbf{1}_s A'$ on a
finite-measure measurable set $s \subseteq \mathbb{R}$. -/
@[expose] noncomputable def derivIndicatorLp {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_fin : volume s ≠ ⊤) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_indicator_deriv_complex hA hs hs_fin).toLp
    (s.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ))

/-- Definitional unfolding of `derivIndicatorLp`. -/
theorem derivIndicatorLp_def {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_fin : volume s ≠ ⊤) :
    derivIndicatorLp hA hs hs_fin =
      (memLp_indicator_deriv_complex hA hs hs_fin).toLp
        (s.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ)) :=
  rfl

/-- Almost-everywhere representative of `derivIndicatorLp hA hs hs_fin`. -/
theorem coeFn_derivIndicatorLp {A : ℝ → ℝ} {L : ℝ≥0} (hA : LipschitzWith L A)
    {s : Set ℝ} (hs : MeasurableSet s) (hs_fin : volume s ≠ ⊤) :
    (derivIndicatorLp hA hs hs_fin : ℝ → ℂ) =ᵐ[volume]
      s.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ) :=
  (memLp_indicator_deriv_complex hA hs hs_fin).coeFn_toLp

/-! ### 2. Scale-Consistent Construction of $H(A')$ and $\mathrm{BMO}(\mathbb{R})$ Bound -/

private lemma ae_hilbertTransform_derivIndicatorLp_sub {A : ℝ → ℝ} {L : ℝ≥0}
    (hA : LipschitzWith L A) {s₁ s₂ : Set ℝ} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    (hs₁_open : IsOpen s₁) (hs₂_fin : volume s₂ ≠ ⊤) (hs₁_fin : volume s₁ ≠ ⊤)
    (hs₁_sub : s₁ ⊆ s₂) {R : ℝ} (hs₂_sub : s₂ ⊆ Metric.closedBall (0 : ℝ) R) :
    ∀ᵐ x : ℝ, x ∉ Metric.closedBall (0 : ℝ) R \ s₁ →
      MeasureTheory.hilbertTransform (derivIndicatorLp hA hs₂ hs₂_fin) x -
        MeasureTheory.hilbertTransform (derivIndicatorLp hA hs₁ hs₁_fin) x =
        ∫ y in s₂ \ s₁, ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ) := by
  let d₁ := derivIndicatorLp hA hs₁ hs₁_fin
  let d₂ := derivIndicatorLp hA hs₂ hs₂_fin
  have hs_comp : IsCompact (Metric.closedBall (0 : ℝ) R \ s₁) :=
    (isCompact_closedBall 0 R).diff hs₁_open
  have hvan : ∀ᵐ y : ℝ, y ∉ Metric.closedBall (0 : ℝ) R \ s₁ → (d₂ - d₁) y = 0 := by
    filter_upwards [Lp.coeFn_sub d₂ d₁, coeFn_derivIndicatorLp hA hs₂ hs₂_fin,
      coeFn_derivIndicatorLp hA hs₁ hs₁_fin] with y hsub h2 h1 hys
    rw [hsub, Pi.sub_apply, h2, h1]
    by_cases hmem1 : y ∈ s₁
    · simp [hmem1, hs₁_sub hmem1]
    · by_cases hmem2 : y ∈ s₂
      · exact False.elim (hys ⟨hs₂_sub hmem2, hmem1⟩)
      · simp [hmem1, hmem2]
  filter_upwards [MeasureTheory.ae_hilbertTransform_eq_integral (d₂ - d₁) hs_comp hvan,
    Lp.coeFn_sub (MeasureTheory.hilbertTransform d₂) (MeasureTheory.hilbertTransform d₁)]
    with x hxT hxsub hx_out
  rw [← Pi.sub_apply, ← hxsub, ← map_sub, hxT hx_out, ← integral_indicator (hs₂.diff hs₁)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub d₂ d₁, coeFn_derivIndicatorLp hA hs₂ hs₂_fin,
    coeFn_derivIndicatorLp hA hs₁ hs₁_fin] with y hsub h2 h1
  rw [hsub, Pi.sub_apply, h2, h1]
  by_cases hmem1 : y ∈ s₁
  · simp [hmem1, hs₁_sub hmem1]
  · by_cases hmem2 : y ∈ s₂
    · simp [hmem1, hmem2, Complex.real_smul]
    · simp [hmem1, hmem2]

/-- Level-$n$ local-plus-tail representation of $H(A')$ normalized at the origin on the ball
$B(0, 2^{n+1})$. -/
@[expose] noncomputable def hilbertOfDerivPiece (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (n : ℕ) (x : ℝ) : ℂ :=
  let B : Set ℝ := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (n + 1))
  let dA_n := derivIndicatorLp hA (measurableSet_ball : MeasurableSet B) measure_ball_lt_top.ne
  MeasureTheory.hilbertTransform dA_n x +
    (∫ y in Bᶜ,
      (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) -
    ∫ y in B \ Metric.ball (0 : ℝ) 2,
      (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)

/-- Definitional unfolding of `hilbertOfDerivPiece`. -/
theorem hilbertOfDerivPiece_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (n : ℕ)
    (x : ℝ) :
    hilbertOfDerivPiece A hA n x =
      let B : Set ℝ := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (n + 1))
      let dA_n := derivIndicatorLp hA (measurableSet_ball : MeasurableSet B) measure_ball_lt_top.ne
      MeasureTheory.hilbertTransform dA_n x +
        (∫ y in Bᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) -
        ∫ y in B \ Metric.ball (0 : ℝ) 2,
          (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) :=
  rfl

/-- Canonical pointwise realization of $H(A')$ for an $L$-Lipschitz profile $A : \mathbb{R} \to
\mathbb{R}$, assembled across dyadic scales via `hilbertOfDerivPiece`. -/
@[expose] noncomputable def hilbertOfDeriv (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (x : ℝ) : ℂ :=
  hilbertOfDerivPiece A hA (Nat.floor |x|) x

/-- Definitional unfolding of `hilbertOfDeriv`. -/
theorem hilbertOfDeriv_def (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (x : ℝ) :
    hilbertOfDeriv A hA x = hilbertOfDerivPiece A hA (Nat.floor |x|) x :=
  rfl

/-- Almost everywhere on $B(0, 2^N)$, `hilbertOfDeriv A hA` agrees with the level-$N$ piece
`hilbertOfDerivPiece A hA N`. -/
theorem ae_hilbertOfDeriv_eq_piece (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) (N : ℕ) :
    ∀ᵐ x : ℝ, x ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ N) →
      hilbertOfDeriv A hA x = hilbertOfDerivPiece A hA N x := by
  have hcompat : ∀ {n m : ℕ}, n ≤ m → ∀ᵐ x : ℝ, x ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ n) →
      hilbertOfDerivPiece A hA m x = hilbertOfDerivPiece A hA n x := by
    intro n m hnm
    let Bn := Metric.ball (0 : ℝ) ((2 : ℝ) ^ n)
    let Bn1 := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (n + 1))
    let Bm1 := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (m + 1))
    have hBn1_sub : Bn1 ⊆ Bm1 :=
      Metric.ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hnm))
    filter_upwards [ae_hilbertTransform_derivIndicatorLp_sub hA measurableSet_ball
      measurableSet_ball Metric.isOpen_ball measure_ball_lt_top.ne measure_ball_lt_top.ne
      hBn1_sub (Metric.ball_subset_closedBall (x := (0 : ℝ)) (ε := (2 : ℝ) ^ (m + 1)))]
      with x hxT hxBn
    have hTdiff := hxT fun hm ↦ hm.2 (Metric.ball_subset_ball
      (pow_le_pow_right₀ one_le_two (Nat.le_succ n)) hxBn)
    have hx_abs : |x| < (2 : ℝ) ^ (n + 1) :=
      (by simpa [Bn, mem_ball_zero_iff] using hxBn : |x| < (2 : ℝ) ^ n).trans_le
        (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
    have hint_n := integrableOn_hilbertKernel_sub_mul_deriv_compl_ball hA
      (by positivity : 0 < (2 : ℝ) ^ (n + 1)) hx_abs
    have hcompl_eq : Bn1ᶜ = (Bm1 \ Bn1) ∪ Bm1ᶜ := compl_eq_sdiff_union_compl hBn1_sub
    have htail_split : ∫ y in Bn1ᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) =
        (∫ y in Bm1 \ Bn1,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) +
        ∫ y in Bm1ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) := by
      rw [hcompl_eq]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1)
        measurableSet_ball.compl (hint_n.mono_set (by rw [hcompl_eq]; exact subset_union_left))
        (hint_n.mono_set (by rw [hcompl_eq]; exact subset_union_right))
    have hfin_ann : volume (Bm1 \ Bn1) < ∞ :=
      (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have hint_Kx : IntegrableOn
        (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) (Bm1 \ Bn1) volume := by
      refine integrableOn_hilbertKernel_mul_deriv_of_dist_le hA (by positivity : 0 < (2 : ℝ) ^ n)
        (measurableSet_ball.diff measurableSet_ball) hfin_ann fun y hy ↦ ?_
      have hy_ge : (2 : ℝ) ^ (n + 1) ≤ |y| := by
        have := hy.2; rw [mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at this; exact this
      have hx_lt : |x| < (2 : ℝ) ^ n := by simpa [Bn, mem_ball_zero_iff] using hxBn
      have h2n : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by ring
      have htri : |y| ≤ |x - y| + |x| := by
        simpa [Real.dist_eq, abs_sub_comm] using dist_triangle y x 0
      linarith
    have hint_K0 : IntegrableOn
        (fun y : ℝ ↦ ((Real.pi * (0 - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) (Bm1 \ Bn1) volume := by
      refine integrableOn_hilbertKernel_mul_deriv_of_dist_le hA
        (by positivity : 0 < (2 : ℝ) ^ (n + 1)) (measurableSet_ball.diff measurableSet_ball)
        hfin_ann fun y hy ↦ ?_
      have hy_ge : (2 : ℝ) ^ (n + 1) ≤ |y| := by
        have := hy.2; rw [mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at this; exact this
      simpa only [zero_sub, abs_neg] using hy_ge
    have hann_sub : ∫ y in Bm1 \ Bn1,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) =
        (∫ y in Bm1 \ Bn1, ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) -
        ∫ y in Bm1 \ Bn1, ((Real.pi * (0 - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ) := by
      rw [← integral_sub hint_Kx hint_K0]
      exact setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y _ ↦ by
        push_cast; ring
    have hc_eq : Bm1 \ Metric.ball (0 : ℝ) 2 =
        (Bn1 \ Metric.ball (0 : ℝ) 2) ∪ (Bm1 \ Bn1) := by
      ext y; simp only [Set.mem_sdiff, mem_union]
      have h2_sub : Metric.ball (0 : ℝ) 2 ⊆ Bn1 := by
        simpa [Bn1, pow_one] using Metric.ball_subset_ball
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (Nat.zero_le n)))
      tauto
    have hint_c_all : IntegrableOn
        (fun y : ℝ ↦ ((Real.pi * (0 - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ))
        (Bm1 \ Metric.ball (0 : ℝ) 2) volume := by
      refine integrableOn_hilbertKernel_mul_deriv_of_dist_le hA two_pos
        (measurableSet_ball.diff measurableSet_ball)
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top) fun y hy ↦ ?_
      have hy_ge : 2 ≤ |y| := by
        have := hy.2; rw [mem_ball_zero_iff, Real.norm_eq_abs, not_lt] at this; exact this
      simpa only [zero_sub, abs_neg] using hy_ge
    have hc_split : ∫ y in Bm1 \ Metric.ball (0 : ℝ) 2,
        (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) =
        (∫ y in Bn1 \ Metric.ball (0 : ℝ) 2,
          (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) +
        ∫ y in Bm1 \ Bn1, (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) := by
      rw [hc_eq]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
        (measurableSet_ball.diff measurableSet_ball)
        (hint_c_all.mono_set (by rw [hc_eq]; exact subset_union_left))
        (hint_c_all.mono_set (by rw [hc_eq]; exact subset_union_right))
    dsimp only [hilbertOfDerivPiece, Bn1, Bm1]
    linear_combination hTdiff - htail_split - hann_sub - hc_split
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦
    (hcompat (le_max_left k N)).and (hcompat (le_max_right k N))] with x hx hxN
  have hxk : x ∈ Metric.ball (0 : ℝ) ((2 : ℝ) ^ (Nat.floor |x|)) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have hlt : Nat.floor |x| + 1 ≤ 2 ^ Nat.floor |x| := Nat.lt_two_pow_self
    exact lt_of_lt_of_le (Nat.lt_floor_add_one |x|) (by exact_mod_cast hlt)
  exact ((hx (Nat.floor |x|)).1 hxk).symm.trans ((hx (Nat.floor |x|)).2 hxN)

/-- Local integrability of `hilbertOfDeriv A hA` on $\mathbb{R}$. -/
theorem locallyIntegrable_hilbertOfDeriv (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    LocallyIntegrable (hilbertOfDeriv A hA) volume := by
  intro x₀
  let N : ℕ := Nat.floor |x₀|
  refine ⟨Metric.ball (0 : ℝ) ((2 : ℝ) ^ N), Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have hlt : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
    exact lt_of_lt_of_le (Nat.lt_floor_add_one |x₀|) (by exact_mod_cast hlt)), ?_⟩
  let B : Set ℝ := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (N + 1))
  let dA_N := derivIndicatorLp hA (measurableSet_ball : MeasurableSet B) measure_ball_lt_top.ne
  have htail_int : IntegrableOn
      (fun x : ℝ ↦ ∫ y in Bᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ))
      (Metric.ball (0 : ℝ) ((2 : ℝ) ^ N)) volume := by
    have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ y in Bᶜ,
        (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) := by
      have hm_prod : Measurable fun p : ℝ × ℝ ↦
          (Set.univ ×ˢ Bᶜ).indicator
            (fun q : ℝ × ℝ ↦
              (((Real.pi * (q.1 - q.2))⁻¹ - (Real.pi * (0 - q.2))⁻¹ : ℝ) : ℂ) *
                ((deriv A q.2 : ℝ) : ℂ)) p :=
        ((Complex.measurable_ofReal.comp ((measurable_const.mul
          (measurable_fst.sub measurable_snd)).inv.sub
          (measurable_const.mul (measurable_const.sub measurable_snd)).inv)).mul
          (Complex.measurable_ofReal.comp ((measurable_deriv A).comp measurable_snd))).indicator
          (MeasurableSet.univ.prod measurableSet_ball.compl)
      convert hm_prod.stronglyMeasurable.integral_prod_right' (ν := volume) using 1
      ext x; rw [← integral_indicator measurableSet_ball.compl]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [B]
      by_cases hy : y ∈ (Metric.ball (0 : ℝ) ((2 : ℝ) ^ (N + 1)))ᶜ <;> simp [hy]
    refine (integrableOn_const (C := (2 * Real.pi⁻¹ * (L : ℝ)))
      measure_ball_lt_top.ne).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hxB
    have hx_lt : |x| < (2 : ℝ) ^ N := by simpa [mem_ball_zero_iff] using hxB
    have h2n : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by ring
    simpa only [B, h2n, sub_zero] using norm_integral_hilbertKernel_sub_compl_ball_le hA
      (x := x) (x₀ := 0) (r := (2 : ℝ) ^ N) (by positivity) (by simpa [sub_zero] using hx_lt)
  have huN_int : IntegrableOn (hilbertOfDerivPiece A hA N)
      (Metric.ball (0 : ℝ) ((2 : ℝ) ^ N)) volume :=
    ((((Lp.memLp (MeasureTheory.hilbertTransform dA_N)).locallyIntegrable
      (by norm_num)).integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set
      Metric.ball_subset_closedBall |>.add htail_int).sub
      (integrableOn_const measure_ball_lt_top.ne)
  exact huN_int.congr_fun_ae ((ae_restrict_iff' measurableSet_ball).mpr
    ((ae_hilbertOfDeriv_eq_piece A hA N).mono fun x hx hxB ↦ (hx hxB).symm))

/-- **BMO Membership of $H(A')$**: for every $L$-Lipschitz profile $A : \mathbb{R} \to
\mathbb{R}$, the canonical realization `hilbertOfDeriv A hA` belongs to
`TauCeti.MemBMO · volume`. -/
theorem memBMO_hilbertOfDeriv (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A) :
    TauCeti.MemBMO (hilbertOfDeriv A hA) (volume : Measure ℝ) := by
  have hb_loc := locallyIntegrable_hilbertOfDeriv A hA
  obtain ⟨C_H, hC_H⟩ := MeasureTheory.exists_bmoSeminorm_hilbertTransform_le
  rw [TauCeti.memBMO_iff]; refine ⟨hb_loc, ?_⟩
  set M_bmo : ℝ≥0∞ := 2 * ((C_H : ℝ≥0∞) * (L : ℝ≥0∞) + ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)))
  have hM_lt : M_bmo < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top,
      ENNReal.ofReal_lt_top⟩)
  refine (TauCeti.bmoSeminorm_le fun x₀ r ↦ ?_).trans_lt hM_lt
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · let Q := Metric.ball x₀ r
    let Q2 := Metric.ball x₀ (2 * r)
    let N : ℕ := Nat.floor (|x₀| + 2 * r)
    let BN := Metric.ball (0 : ℝ) ((2 : ℝ) ^ N)
    let BN1 := Metric.ball (0 : ℝ) ((2 : ℝ) ^ (N + 1))
    have hQ2_sub_BN : Q2 ⊆ BN := fun y hy ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      have hy' : |y - x₀| < 2 * r := by simpa [Q2, Real.dist_eq] using hy
      have htri : |y| ≤ |y - x₀| + |x₀| := by
        simpa [Real.dist_eq] using dist_triangle y x₀ 0
      have hlt : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      have hfl : |x₀| + 2 * r < (2 : ℝ) ^ N :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hlt)
      linarith
    have hQ_sub_Q2 : Q ⊆ Q2 := Metric.ball_subset_ball (by linarith)
    have hQ_sub_BN : Q ⊆ BN := hQ_sub_Q2.trans hQ2_sub_BN
    have hQ2_sub_BN1 : Q2 ⊆ BN1 :=
      hQ2_sub_BN.trans (Metric.ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))
    let χ_loc : Lp ℂ 2 (volume : Measure ℝ) :=
      derivIndicatorLp hA (measurableSet_ball (x := x₀) (ε := 2 * r)) measure_ball_lt_top.ne
    have hχ_ae : (χ_loc : ℝ → ℂ) =ᵐ[volume]
        Q2.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ) :=
      coeFn_derivIndicatorLp hA measurableSet_ball measure_ball_lt_top.ne
    have hχ_top : eLpNorm (χ_loc : ℝ → ℂ) ∞ volume ≤ (L : ℝ≥0∞) := by
      have hm : AEStronglyMeasurable
          (Q2.indicator fun y : ℝ ↦ ((deriv A y : ℝ) : ℂ)) volume :=
        ((Complex.measurable_ofReal.comp (measurable_deriv A)).indicator
          measurableSet_ball).aestronglyMeasurable
      rw [eLpNorm_congr_ae hχ_ae, eLpNorm_exponent_top hm, ← ENNReal.ofReal_coe_nnreal]
      refine eLpNormEssSup_le_of_ae_bound (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Q2
      · rw [indicator_of_mem hy, Complex.norm_real]
        exact norm_deriv_le_of_lipschitz hA (x₀ := y)
      · rw [indicator_of_notMem hy, norm_zero]; exact L.coe_nonneg
    let cN : ℂ := ∫ y in BN1 \ Metric.ball (0 : ℝ) 2,
      (((Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)
    let a₀ : ℂ := (⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y) +
      (∫ y in BN1 \ Q2, ((Real.pi * (x₀ - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) +
      (∫ y in BN1ᶜ, (((Real.pi * (x₀ - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
        ((deriv A y : ℝ) : ℂ)) - cN
    have hpt : ∀ᵐ x ∂volume.restrict Q,
        ‖hilbertOfDeriv A hA x - a₀‖ₑ ≤
          ‖MeasureTheory.hilbertTransform χ_loc x -
            ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ +
            ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [ae_hilbertOfDeriv_eq_piece A hA N,
        ae_hilbertTransform_derivIndicatorLp_sub hA measurableSet_ball measurableSet_ball
          Metric.isOpen_ball measure_ball_lt_top.ne measure_ball_lt_top.ne hQ2_sub_BN1
          (Metric.ball_subset_closedBall (x := (0 : ℝ)) (ε := (2 : ℝ) ^ (N + 1)))]
        with x hbx hxT hxQ
      have hTdiff : MeasureTheory.hilbertTransform
          (derivIndicatorLp hA (measurableSet_ball : MeasurableSet BN1) measure_ball_lt_top.ne)
          x - MeasureTheory.hilbertTransform χ_loc x =
          ∫ y in BN1 \ Q2, ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ) :=
        hxT fun hm ↦ hm.2 (hQ_sub_Q2 hxQ)
      have hfin_ann : volume (BN1 \ Q2) < ∞ :=
        (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
      have hint_ann_x : IntegrableOn
          (fun y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) (BN1 \ Q2) volume := by
        refine integrableOn_hilbertKernel_mul_deriv_of_dist_le hA hr
          (measurableSet_ball.diff measurableSet_ball) hfin_ann fun y hy ↦ ?_
        have hy_ge : 2 * r ≤ |y - x₀| := by
          have := hy.2; rw [mem_ball, Real.dist_eq, not_lt] at this; exact this
        have hx_lt : |x - x₀| < r := by simpa [Q, Real.dist_eq] using hxQ
        have htri : |y - x₀| ≤ |x - y| + |x - x₀| := by
          simpa [Real.dist_eq, abs_sub_comm] using dist_triangle y x x₀
        linarith
      have hint_ann_x0 : IntegrableOn
          (fun y : ℝ ↦ ((Real.pi * (x₀ - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ))
          (BN1 \ Q2) volume := by
        refine integrableOn_hilbertKernel_mul_deriv_of_dist_le hA (by positivity : 0 < 2 * r)
          (measurableSet_ball.diff measurableSet_ball) hfin_ann fun y hy ↦ ?_
        have hy_ge : 2 * r ≤ |y - x₀| := by
          have := hy.2; rw [mem_ball, Real.dist_eq, not_lt] at this; exact this
        rwa [abs_sub_comm x₀ y]
      have htail_x := integrableOn_hilbertKernel_sub_mul_deriv_compl_ball hA
        (by positivity : 0 < (2 : ℝ) ^ (N + 1))
        ((by simpa [BN, mem_ball_zero_iff] using hQ_sub_BN hxQ : |x| < (2 : ℝ) ^ N).trans_le
          (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))
      have htail_x0 := integrableOn_hilbertKernel_sub_mul_deriv_compl_ball hA
        (by positivity : 0 < (2 : ℝ) ^ (N + 1))
        ((by simpa [BN, mem_ball_zero_iff] using hQ_sub_BN (Metric.mem_ball_self hr) :
          |x₀| < (2 : ℝ) ^ N).trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ N)))
      have hQ2_compl_eq : Q2ᶜ = (BN1 \ Q2) ∪ BN1ᶜ := compl_eq_sdiff_union_compl hQ2_sub_BN1
      have hx_lt : |x - x₀| < r := by simpa [Q, Real.dist_eq] using hxQ
      have hint_Q2c := integrableOn_hilbertKernel_sub_mul_deriv_compl_ball_of_lt hA hr hx_lt
      have hQ2c_split : ∫ y in Q2ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ) =
          ((∫ y in BN1 \ Q2, ((Real.pi * (x - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) -
            ∫ y in BN1 \ Q2, ((Real.pi * (x₀ - y))⁻¹ : ℝ) * ((deriv A y : ℝ) : ℂ)) +
          ((∫ y in BN1ᶜ,
            (((Real.pi * (x - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) * ((deriv A y : ℝ) : ℂ)) -
            ∫ y in BN1ᶜ,
            (((Real.pi * (x₀ - y))⁻¹ - (Real.pi * (0 - y))⁻¹ : ℝ) : ℂ) *
              ((deriv A y : ℝ) : ℂ)) := by
        have hdisj : Disjoint (BN1 \ Q2) BN1ᶜ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1.1
        rw [hQ2_compl_eq, setIntegral_union hdisj measurableSet_ball.compl
            (hint_Q2c.mono_set (by rw [hQ2_compl_eq]; exact subset_union_left))
            (hint_Q2c.mono_set (by rw [hQ2_compl_eq]; exact subset_union_right)),
          ← integral_sub hint_ann_x hint_ann_x0, ← integral_sub htail_x htail_x0]
        congr 1
        · exact setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y _ ↦ by
            push_cast; ring
        · exact setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ by push_cast; ring
      have hx_decomp : hilbertOfDeriv A hA x - a₀ =
          (MeasureTheory.hilbertTransform χ_loc x -
            ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y) +
            ∫ y in Q2ᶜ,
              (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) *
                ((deriv A y : ℝ) : ℂ) := by
        rw [hbx (hQ_sub_BN hxQ)]
        dsimp only [hilbertOfDerivPiece, a₀, cN, BN1]
        linear_combination hTdiff - hQ2c_split
      have htail_bd : ‖∫ y in Q2ᶜ,
          (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) *
            ((deriv A y : ℝ) : ℂ)‖ ≤
          2 * Real.pi⁻¹ * (L : ℝ) :=
        norm_integral_hilbertKernel_sub_compl_ball_le hA hr hx_lt
      calc ‖hilbertOfDeriv A hA x - a₀‖ₑ
          ≤ ‖MeasureTheory.hilbertTransform χ_loc x -
                ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ +
              ‖∫ y in Q2ᶜ,
                (((Real.pi * (x - y))⁻¹ - (Real.pi * (x₀ - y))⁻¹ : ℝ) : ℂ) *
                  ((deriv A y : ℝ) : ℂ)‖ₑ := by
            rw [hx_decomp]; exact eNorm_add_le _ _
        _ ≤ ‖MeasureTheory.hilbertTransform χ_loc x -
                ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ +
              ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) := by
            gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal htail_bd
    have hQ_int : IntegrableOn (hilbertOfDeriv A hA) Q volume :=
      (hb_loc.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    refine (TauCeti.setLAverage_enorm_sub_setAverage_le hQ_int a₀).trans (mul_le_mul_right ?_ 2)
    have hloc_avg : ⨍⁻ x in Q,
        ‖MeasureTheory.hilbertTransform χ_loc x -
          ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ ≤
        (C_H : ℝ≥0∞) * (L : ℝ≥0∞) :=
      (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm
        (MeasureTheory.hilbertTransform χ_loc) volume x₀ r).trans
        ((hC_H χ_loc).trans (by gcongr))
    have hconst_avg : ⨍⁻ _ in Q, ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) ≤
        ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) := by
      rw [setLAverage_eq, setLIntegral_const]; exact ENNReal.div_le_of_le_mul le_rfl
    calc ⨍⁻ x in Q, ‖hilbertOfDeriv A hA x - a₀‖ₑ
        ≤ ⨍⁻ x in Q,
            (‖MeasureTheory.hilbertTransform χ_loc x -
              ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ +
              ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ))) :=
          laverage_mono_ae hpt
      _ = (⨍⁻ x in Q,
            ‖MeasureTheory.hilbertTransform χ_loc x -
              ⨍ y in Q, MeasureTheory.hilbertTransform χ_loc y‖ₑ) +
            ⨍⁻ _ in Q, ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) := by
          rw [setLAverage_eq, lintegral_add_right _ measurable_const, ENNReal.add_div,
            ← setLAverage_eq, ← setLAverage_eq]
      _ ≤ (C_H : ℝ≥0∞) * (L : ℝ≥0∞) + ENNReal.ofReal (2 * Real.pi⁻¹ * (L : ℝ)) :=
          add_le_add hloc_avg hconst_avg

end Papers.arxiv_2308_10887

end
