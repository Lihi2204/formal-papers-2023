module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09592.BSplineKernel.CentralBSpline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Divided-Difference Commutation with Central B-Splines

This module formalizes under standard Lean axioms the commutation identity between iterated
central/backward divided differences and convolution against central B-splines from Section 3 of
Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial Superconvergence of Discontinuous
Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- `centralStepDiff`, `backwardStepDiff`, `forwardStepDiff`.
- `integral_scaledCentralBSpline_mul_iteratedDeriv`:
  $\int_{\mathbb{R}} \frac{1}{|h|}\psi^{(k)}((x-y)/h) f^{(k)}(y)\,dy = h^{-k} \delta_h^k f(x)$.
- `iterate_centralStepDiff_eq_pow_mul_iterate_backwardStepDiff`,
  `integral_scaledCentralBSpline_mul_iteratedDeriv_eq_backwardStepDiff`:
  backward divided-difference form $(\partial_h^-)^k f(x + k h / 2)$.

## Source correspondence

`TimeDG_PP2023.tex` (Section 3, Eq. (3.1)–(3.3)).
-/

@[expose] public section

namespace Papers.arxiv_2312_09592

open MeasureTheory Set Filter
open scoped Interval Topology

/-- Central step-`h` difference operator $\delta_h f(x) = f(x + h/2) - f(x - h/2)$. -/
noncomputable def centralStepDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + h / 2) - f (x - h / 2)

/-- Backward step-`h` divided difference $\partial_h^- f(x) = \frac{f(x) - f(x - h)}{h}$
(equal to `0` when `h = 0`). -/
noncomputable def backwardStepDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f x - f (x - h)) / h

/-- Forward step-`h` divided difference $\partial_h^+ f(x) = \frac{f(x + h) - f x}{h}$
(equal to `0` when `h = 0`). -/
noncomputable def forwardStepDiff (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + h) - f x) / h

/-- Definitional unfolding of `centralStepDiff`. -/
@[simp, grind =]
theorem centralStepDiff_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    centralStepDiff h f x = f (x + h / 2) - f (x - h / 2) := rfl

/-- Definitional unfolding of `backwardStepDiff`. -/
@[simp, grind =]
theorem backwardStepDiff_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    backwardStepDiff h f x = (f x - f (x - h)) / h := rfl

/-- Definitional unfolding of `forwardStepDiff`. -/
@[simp, grind =]
theorem forwardStepDiff_apply (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    forwardStepDiff h f x = (f (x + h) - f x) / h := rfl

/-- Scaled central difference $\frac{1}{h} \delta_h f$ commutes with integration
against `iterConvBSpline 1`. -/
private lemma integral_iterConvBSpline_one_mul_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfc : Continuous (deriv f)) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    ∫ y : ℝ, (1 / |h|) * iterConvBSpline 1 ((x - y) / h) * deriv f y =
      ((f (x + h / 2) - f (x - h / 2)) / h) := by
  have hpos : 0 < |h| := abs_pos.mpr hh
  have h_sub : ∫ y : ℝ, (1 / |h|) * iterConvBSpline 1 ((x - y) / h) * deriv f y =
      (1 / |h|) * ∫ z : ℝ, iterConvBSpline 1 (z / h) * deriv f (x - z) := by
    have h_neg :
        (∫ y : ℝ, (1 / |h|) * iterConvBSpline 1 ((x - y) / h) * deriv f y) =
        ∫ y : ℝ, (1 / |h|) * iterConvBSpline 1 ((x + y) / h) * deriv f (-y) := by
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ (1 / |h|) * iterConvBSpline 1 ((x + t) / h) * deriv f (-t)) (-1)
      simpa [sub_eq_add_neg] using h1
    have h_shift :
        (∫ y : ℝ, (1 / |h|) * iterConvBSpline 1 ((x + y) / h) * deriv f (-y)) =
        ∫ z : ℝ, (1 / |h|) * iterConvBSpline 1 (z / h) * deriv f (x - z) := by
      have h1 := integral_add_left_eq_self (μ := volume)
        (fun z : ℝ ↦ (1 / |h|) * iterConvBSpline 1 (z / h) * deriv f (x - z)) x
      have heq : (fun y : ℝ ↦ (1 / |h|) * iterConvBSpline 1 ((x + y) / h) * deriv f (-y)) =
          fun y ↦ (1 / |h|) * iterConvBSpline 1 ((x + y) / h) * deriv f (x - (x + y)) := by
        ext y; ring_nf
      rw [heq]
      simpa [add_comm x] using h1
    rw [h_neg, h_shift]
    simp_rw [mul_assoc, integral_const_mul]
  have h_scale : ∫ z : ℝ, iterConvBSpline 1 (z / h) * deriv f (x - z) =
      |h| * ∫ u : ℝ, iterConvBSpline 1 u * deriv f (x - h * u) := by
    have hcv2 := Measure.integral_comp_div
      (fun u : ℝ ↦ iterConvBSpline 1 u * deriv f (x - h * u)) h
    have hsimp : (fun z : ℝ ↦ iterConvBSpline 1 (z / h) * deriv f (x - h * (z / h))) =
        fun z ↦ iterConvBSpline 1 (z / h) * deriv f (x - z) := by
      ext z; rw [mul_div_cancel₀ _ hh]
    rw [hsimp, smul_eq_mul] at hcv2
    exact hcv2
  rw [h_sub, h_scale, ← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]
  have hint_ind : ∀ u : ℝ,
      iterConvBSpline 1 u * deriv f (x - h * u) =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun u ↦ deriv f (x - h * u)) u := by
    intro u
    rw [iterConvBSpline_one_apply]
    by_cases hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, one_mul]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]
  simp_rw [hint_ind]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hd : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -f (x - h * t) / h) (deriv f (x - h * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ ↦ x - h * t) (-h) u := by
      have hmul : HasDerivAt (fun t : ℝ ↦ h * t) h u := by
        simpa using (hasDerivAt_id u).const_mul h
      have hsub := (hasDerivAt_const u x).fun_sub hmul
      convert hsub using 1; ring
    have hf_comp : HasDerivAt (fun t : ℝ ↦ f (x - h * t)) (deriv f (x - h * u) * (-h)) u :=
      (hf (x - h * u)).hasDerivAt.comp u hlin
    convert (hf_comp.neg.div_const h) using 1
    field_simp [hh]
  have hint_c : IntervalIntegrable (fun u : ℝ ↦ deriv f (x - h * u))
      volume (-1 / 2 : ℝ) (1 / 2) := by
    have hcont : Continuous (fun u : ℝ ↦ deriv f (x - h * u)) :=
      hfc.comp (continuous_const.sub (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c]
  have hp1 : x - h * (1 / 2 : ℝ) = x - h / 2 := by ring
  have hm1 : x - h * (-1 / 2 : ℝ) = x + h / 2 := by ring
  rw [hp1, hm1]
  ring

/-- Quasi-measure preservation of the affine map `y ↦ (x - y) / h` on `ℝ`. -/
private lemma quasiMeasurePreserving_sub_div (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    QuasiMeasurePreserving (fun y : ℝ ↦ (x - y) / h) volume volume := by
  have h0 : QuasiMeasurePreserving (fun y : ℝ ↦ (-1 : ℝ) • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have h1 : QuasiMeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
    have ha : QuasiMeasurePreserving (fun z : ℝ ↦ x + z) volume volume :=
      (measurePreserving_add_left volume x).quasiMeasurePreserving
    convert ha.comp h0 using 1
    ext y; simp [sub_eq_add_neg]
  have h2 : QuasiMeasurePreserving (fun z : ℝ ↦ z / h) volume volume := by
    have hsm : QuasiMeasurePreserving (fun z : ℝ ↦ h⁻¹ • z) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hh)
    convert hsm using 1
    ext z; rw [div_eq_inv_mul, smul_eq_mul]
  exact h2.comp h1

/-- Fundamental B-spline commutation identity with iterated derivatives:
for $k \ge 1$ and $f \in C^k$,
$\int_{\mathbb{R}} \frac{1}{|h|}\psi^{(k)}\!\left(\frac{x-y}{h}\right) f^{(k)}(y)\,dy
 = \frac{1}{h^k} (\delta_h^k f)(x)$, where $\delta_h = \mathrm{centralStepDiff}\;h$. -/
theorem integral_scaledCentralBSpline_mul_iteratedDeriv :
    ∀ (k : ℕ), 1 ≤ k → ∀ {f : ℝ → ℝ}, ContDiff ℝ k f → ∀ {h : ℝ}, h ≠ 0 → ∀ x : ℝ,
      ∫ y : ℝ, (1 / |h|) * centralBSpline k ((x - y) / h) * iteratedDeriv k f y =
        (1 / h ^ k) * (centralStepDiff h)^[k] f x
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, f, hf, h, hh, x => by
    simp only [pow_one, Function.iterate_one, centralStepDiff_apply]
    have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ ((0 : ℕ) + 1) f := by simpa using hf
    have hcd : Continuous (deriv f) := (contDiff_succ_iff_deriv (n := 0)).mp hf1 |>.2.2.continuous
    have h_eq : centralBSpline 1 = iterConvBSpline 1 := rfl
    simp_rw [iteratedDeriv_one]
    rw [h_eq, integral_iterConvBSpline_one_mul_deriv hdiff hcd hh x]
    ring
  | k + 2, _, f, hf, h, hh, x => by
    have hk1 : 1 ≤ k + 1 := by omega
    have hf_succ : ContDiff ℝ ((k + 1 : ℕ) + 1) f := by
      convert hf using 2
      norm_cast
    have ih := integral_scaledCentralBSpline_mul_iteratedDeriv (k + 1) hk1
      ((contDiff_succ_iff_deriv (n := k + 1)).mp hf_succ).2.2 hh
    have h_ae : (fun y : ℝ ↦ (1 / |h|) * centralBSpline (k + 2) ((x - y) / h) *
          iteratedDeriv (k + 2) f y) =ᵐ[volume]
        fun y ↦ (1 / |h|) * iterConvBSpline (k + 2) ((x - y) / h) *
          iteratedDeriv (k + 2) f y := by
      have hqmp := quasiMeasurePreserving_sub_div x hh
      filter_upwards [hqmp.ae_eq_comp (centralBSpline_ae_eq_iterConvBSpline (k + 1))] with y hy
      change centralBSpline (k + 2) ((x - y) / h) = iterConvBSpline (k + 2) ((x - y) / h) at hy
      rw [hy]
    rw [integral_congr_ae h_ae]
    have hcd_k2 : Continuous (iteratedDeriv (k + 2) f) :=
      hf.continuous_iteratedDeriv (k + 2) (by exact_mod_cast le_rfl)
    have h_eq_fub : ∀ y : ℝ,
        (1 / |h|) * iterConvBSpline (k + 2) ((x - y) / h) * iteratedDeriv (k + 2) f y =
        ∫ z : ℝ,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z *
            ((1 / |h|) * iterConvBSpline (k + 1) ((x - h * z - y) / h) *
              iteratedDeriv (k + 2) f y) := by
      intro y
      rw [iterConvBSpline_succ_succ_apply]
      have h_sub_arg : ∀ z : ℝ, (x - y) / h - z = (x - h * z - y) / h := fun z ↦ by
        field_simp [hh]; ring
      simp_rw [h_sub_arg]
      have hint_ind : ∀ z : ℝ,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z *
            ((1 / |h|) * iterConvBSpline (k + 1) ((x - h * z - y) / h) *
              iteratedDeriv (k + 2) f y) =
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
            (fun z ↦ iterConvBSpline (k + 1) ((x - h * z - y) / h)) z *
              ((1 / |h|) * iteratedDeriv (k + 2) f y) := by
        intro z
        by_cases hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; ring
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; ring
      simp_rw [hint_ind, integral_mul_const]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      ring
    simp_rw [h_eq_fub]
    let R : ℝ := |x| + |h| * (((k + 2 : ℕ) : ℝ) / 2) + 1
    have h_bdd : ∃ M : ℝ, ∀ y ∈ Set.Icc (-R) R, |iteratedDeriv (k + 2) f y| ≤ M := by
      have hc := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hcd_k2.abs.continuousOn
      rcases hc with ⟨M, hM⟩
      refine ⟨max M 0, fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
    rcases h_bdd with ⟨M, hM⟩
    let F : ℝ × ℝ → ℝ := fun p ↦
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) p.2 *
        ((1 / |h|) * iterConvBSpline (k + 1) ((x - h * p.2 - p.1) / h) *
          iteratedDeriv (k + 2) f p.1)
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      have hm1 : Measurable fun p : ℝ × ℝ ↦
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) p.2 :=
        (measurable_const.indicator measurableSet_Icc).comp measurable_snd
      have hm2 : Measurable fun p : ℝ × ℝ ↦
          iterConvBSpline (k + 1) ((x - h * p.2 - p.1) / h) :=
        (measurable_iterConvBSpline (k + 1)).comp
          (((measurable_const.sub (measurable_const.mul measurable_snd)).sub
            measurable_fst).div_const h)
      have hm3 : Measurable fun p : ℝ × ℝ ↦ iteratedDeriv (k + 2) f p.1 :=
        hcd_k2.measurable.comp measurable_fst
      exact (hm1.mul ((measurable_const.mul hm2).mul hm3)).aestronglyMeasurable
    have hF_supp : ∀ p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), F p = 0 := by
      rintro ⟨y, z⟩ hp
      dsimp [F]
      by_cases hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · have hy : y ∉ Set.Icc (-R) R := fun hy_mem ↦ hp ⟨hy_mem, hz⟩
        have hy_gt : R < |y| := by
          by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
        have hgt : ((k + 1 : ℕ) : ℝ) / 2 < |(x - h * z - y) / h| := by
          rw [abs_div, lt_div_iff₀ (abs_pos.mpr hh)]
          have hz_abs : |z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have h1 : |y| - (|x| + |h| * (1 / 2)) ≤ |x - h * z - y| := by
            have htri1 := abs_sub_abs_le_abs_sub y (x - h * z)
            rw [abs_sub_comm y (x - h * z)] at htri1
            have htri2 := abs_add_le x (-(h * z))
            rw [abs_neg, abs_mul, ← sub_eq_add_neg] at htri2
            have hmul : |h| * |z| ≤ |h| * (1 / 2) :=
              mul_le_mul_of_nonneg_left hz_abs (abs_nonneg h)
            linarith
          dsimp [R] at hy_gt
          push_cast at hy_gt ⊢
          linarith
        rw [iterConvBSpline_eq_zero_of_abs_gt k hgt, mul_zero, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem hz, zero_mul]
    have hF_on : IntegrableOn F (Set.Icc (-R) R ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
        (volume.prod volume) := by
      have h_fin : (volume.prod volume) (Set.Icc (-R) R ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ≠ ⊤ :=
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      refine (integrableOn_const (C := (1 / |h|) * M) h_fin :
        IntegrableOn (fun _ : ℝ × ℝ ↦ (1 / |h|) * M)
          (Set.Icc (-R) R ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (volume.prod volume)).mono'
          hF_meas.restrict ?_
      rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      refine ae_of_all _ fun ⟨y, z⟩ ⟨hy, hz⟩ ↦ ?_
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy)
      have h_le : ‖F (y, z)‖ ≤ (1 / |h|) * M := by
        rw [Real.norm_eq_abs]
        dsimp [F]
        rw [Set.indicator_of_mem hz, one_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (iterConvBSpline_nonneg k _)]
        calc (1 / |h|) * iterConvBSpline (k + 1) ((x - h * z - y) / h) * |iteratedDeriv (k + 2) f y|
            ≤ (1 / |h|) * 1 * M := by
              gcongr
              · exact iterConvBSpline_le_one k _
              · exact hM y hy
          _ = (1 / |h|) * M := by ring
      simpa [Real.norm_of_nonneg (mul_nonneg (div_nonneg zero_le_one (abs_nonneg h)) hM0)] using
        h_le
    have hF_int : Integrable F (volume.prod volume) :=
      hF_on.integrable_of_forall_notMem_eq_zero hF_supp
    have h_swap : (∫ y : ℝ, ∫ z : ℝ, F (y, z)) = ∫ z : ℝ, ∫ y : ℝ, F (y, z) := by
      rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
    change (∫ y : ℝ, ∫ z : ℝ, F (y, z)) = _
    rw [h_swap]
    have h_inner : ∀ z : ℝ,
        (∫ y : ℝ, F (y, z)) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z *
          ((1 / h ^ (k + 1)) * (centralStepDiff h)^[k + 1] (deriv f) (x - h * z)) := by
      intro z
      dsimp [F]
      rw [integral_const_mul]
      congr 1
      have h_deriv_eq : ∀ y : ℝ, iteratedDeriv (k + 2) f y = iteratedDeriv (k + 1) (deriv f) y :=
        fun y ↦ congrFun (iteratedDeriv_succ' (f := f) (n := k + 1)) y
      simp_rw [h_deriv_eq]
      have h_ae_sub :
          (fun y : ℝ ↦ (1 / |h|) * iterConvBSpline (k + 1) ((x - h * z - y) / h) *
            iteratedDeriv (k + 1) (deriv f) y) =ᵐ[volume]
          fun y ↦ (1 / |h|) * centralBSpline (k + 1) ((x - h * z - y) / h) *
            iteratedDeriv (k + 1) (deriv f) y := by
        have hqmp := quasiMeasurePreserving_sub_div (x - h * z) hh
        filter_upwards [hqmp.ae_eq_comp (centralBSpline_ae_eq_iterConvBSpline k)] with y hy
        change centralBSpline (k + 1) ((x - h * z - y) / h) =
          iterConvBSpline (k + 1) ((x - h * z - y) / h) at hy
        rw [hy]
      rw [integral_congr_ae h_ae_sub]
      exact ih (x - h * z)
    simp_rw [h_inner]
    have h_comm : ∀ (n : ℕ) {g : ℝ → ℝ}, Differentiable ℝ g →
        (centralStepDiff h)^[n] (deriv g) = deriv ((centralStepDiff h)^[n] g) ∧
        Differentiable ℝ ((centralStepDiff h)^[n] g) := by
      intro n
      induction n with
      | zero => intro g hg; exact ⟨rfl, hg⟩
      | succ n ihn =>
        intro g hg
        have hstep1 : Differentiable ℝ (centralStepDiff h g) := by
          intro u
          have hp := (hg (u + h / 2)).comp u ((differentiableAt_id).add (differentiableAt_const _))
          have hm := (hg (u - h / 2)).comp u ((differentiableAt_id).sub (differentiableAt_const _))
          exact hp.sub hm
        have h_deriv_step : centralStepDiff h (deriv g) = deriv (centralStepDiff h g) := by
          ext u
          rw [centralStepDiff_apply]
          have hp : HasDerivAt (fun t : ℝ ↦ g (t + h / 2)) (deriv g (u + h / 2)) u := by
            have h0 := (hg (u + h / 2)).hasDerivAt.comp u ((hasDerivAt_id u).add_const (h / 2))
            simpa [Function.comp_def] using h0
          have hm : HasDerivAt (fun t : ℝ ↦ g (t - h / 2)) (deriv g (u - h / 2)) u := by
            have h0 := (hg (u - h / 2)).hasDerivAt.comp u ((hasDerivAt_id u).sub_const (h / 2))
            simpa [Function.comp_def] using h0
          exact (hp.fun_sub hm).deriv.symm
        obtain ⟨ih_eq, ih_diff⟩ := ihn hstep1
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h_deriv_step]
        exact ⟨ih_eq, ih_diff⟩
    have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
    obtain ⟨h_cd_eq, h_cd_diff⟩ := h_comm (k + 1) hf_diff
    rw [h_cd_eq]
    have h_ind_eq :
        (∫ z : ℝ, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z *
          ((1 / h ^ (k + 1)) * deriv ((centralStepDiff h)^[k + 1] f) (x - h * z))) =
        (1 / h ^ (k + 1)) * ∫ z in (-1 / 2 : ℝ)..(1 / 2),
          deriv ((centralStepDiff h)^[k + 1] f) (x - h * z) := by
      have hint_ind : ∀ z : ℝ,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z *
            ((1 / h ^ (k + 1)) * deriv ((centralStepDiff h)^[k + 1] f) (x - h * z)) =
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
            (fun z ↦ deriv ((centralStepDiff h)^[k + 1] f) (x - h * z)) z *
              (1 / h ^ (k + 1)) := by
        intro z
        by_cases hz : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; ring
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; ring
      simp_rw [hint_ind, integral_mul_const]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      ring
    rw [h_ind_eq]
    have h_cont_deriv : Continuous (deriv ((centralStepDiff h)^[k + 1] f)) := by
      have hf1 : ContDiff ℝ ((0 : ℕ) + 1) f :=
        hf.of_le (by
          have hle : (0 + 1 : ℕ) ≤ k + 2 := by omega
          exact_mod_cast hle)
      have h1 : Continuous (deriv f) := (contDiff_succ_iff_deriv (n := 0)).mp hf1 |>.2.2.continuous
      rw [← h_cd_eq]
      clear h_ind_eq h_cd_eq h_cd_diff
      induction (k + 1) with
      | zero => exact h1
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact (ihm.comp (continuous_id.add continuous_const)).sub
          (ihm.comp (continuous_id.sub continuous_const))
    have hd_antideriv : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ -((centralStepDiff h)^[k + 1] f (x - h * t)) / h)
          (deriv ((centralStepDiff h)^[k + 1] f) (x - h * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun t : ℝ ↦ x - h * t) (-h) u := by
        have hmul : HasDerivAt (fun t : ℝ ↦ h * t) h u := by
          simpa using (hasDerivAt_id u).const_mul h
        convert (hasDerivAt_const u x).fun_sub hmul using 1; ring
      have hcomp := ((h_cd_diff (x - h * u)).hasDerivAt.comp u hlin).neg.div_const h
      have heq_f : (fun t : ℝ ↦ -((centralStepDiff h)^[k + 1] f (x - h * t)) / h) =
          fun t ↦ (-(centralStepDiff h)^[k + 1] f ∘ fun t ↦ x - h * t) t / h := rfl
      rw [heq_f]
      convert hcomp using 1
      field_simp [hh]
    have hint_c : IntervalIntegrable
        (fun u : ℝ ↦ deriv ((centralStepDiff h)^[k + 1] f) (x - h * u))
        volume (-1 / 2 : ℝ) (1 / 2) :=
      (h_cont_deriv.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_antideriv hint_c]
    have hp1 : x - h * (1 / 2 : ℝ) = x - h / 2 := by ring
    have hm1 : x - h * (-1 / 2 : ℝ) = x + h / 2 := by ring
    have heq_it : (centralStepDiff h)^[k + 2] f x =
        (centralStepDiff h)^[k + 1] f (x + h / 2) - (centralStepDiff h)^[k + 1] f (x - h / 2) := by
      rw [Function.iterate_succ_apply', centralStepDiff_apply]
    rw [hp1, hm1, heq_it]
    have hpow : (1 / h ^ (k + 2)) = (1 / h ^ (k + 1)) * (1 / h) := by
      rw [pow_succ]; ring
    rw [hpow]
    ring

/-- Equivalence between `centralStepDiff` iterated `k` times and `backwardStepDiff`
iterated `k` times with a half-integer shift:
`(centralStepDiff h)^[k] f x = h ^ k * (backwardStepDiff h)^[k] f (x + k * h / 2)`. -/
theorem iterate_centralStepDiff_eq_pow_mul_iterate_backwardStepDiff :
    ∀ (k : ℕ) {h : ℝ}, h ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ),
      (centralStepDiff h)^[k] f x =
        h ^ k * (backwardStepDiff h)^[k] f (x + (k : ℝ) * h / 2)
  | 0, _, _, f, x => by simp
  | k + 1, h, hh, f, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := iterate_centralStepDiff_eq_pow_mul_iterate_backwardStepDiff k hh
      (centralStepDiff h f) x
    have h_step : ∀ (n : ℕ) (g : ℝ → ℝ) (u : ℝ),
        (backwardStepDiff h)^[n] (centralStepDiff h g) u =
        h * (backwardStepDiff h)^[n + 1] g (u + h / 2) := by
      intro n
      induction n with
      | zero =>
        intro g u
        simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply',
          centralStepDiff_apply, backwardStepDiff_apply]
        have harg1 : u + h / 2 - h = u - h / 2 := by ring
        rw [harg1]
        field_simp [hh]
      | succ n ihn =>
        intro g u
        rw [Function.iterate_succ_apply', backwardStepDiff_apply, ihn g u, ihn g (u - h)]
        have hsucc : (backwardStepDiff h)^[n + 2] g (u + h / 2) =
            backwardStepDiff h ((backwardStepDiff h)^[n + 1] g) (u + h / 2) :=
          congr_fun (Function.iterate_succ_apply' (backwardStepDiff h) (n + 1) g) (u + h / 2)
        rw [hsucc, backwardStepDiff_apply]
        have harg : u + h / 2 - h = u - h + h / 2 := by ring
        rw [harg]
        field_simp [hh]
    rw [h1, h_step k f (x + (k : ℝ) * h / 2)]
    rw [Function.iterate_succ_apply]
    have harg : x + ((k + 1 : ℕ) : ℝ) * h / 2 = x + (k : ℝ) * h / 2 + h / 2 := by
      push_cast; ring
    rw [harg, pow_succ]
    ring

/-- Backward divided-difference form of the B-spline commutation identity (`k ≥ 1`):
$\int_{\mathbb{R}} \frac{1}{|h|}\psi^{(k)}\!\left(\frac{x-y}{h}\right) f^{(k)}(y)\,dy
 = (\partial_h^-)^k f(x + k h / 2)$. -/
theorem integral_scaledCentralBSpline_mul_iteratedDeriv_eq_backwardStepDiff
    {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : ContDiff ℝ k f) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    ∫ y : ℝ, (1 / |h|) * centralBSpline k ((x - y) / h) * iteratedDeriv k f y =
      (backwardStepDiff h)^[k] f (x + (k : ℝ) * h / 2) := by
  rw [integral_scaledCentralBSpline_mul_iteratedDeriv k hk hf hh x,
    iterate_centralStepDiff_eq_pow_mul_iterate_backwardStepDiff k hh f x]
  field_simp [pow_ne_zero k hh]

end Papers.arxiv_2312_09592
