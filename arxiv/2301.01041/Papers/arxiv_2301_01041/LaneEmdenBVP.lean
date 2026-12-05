module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01041.LaneEmdenModels

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Radial Lane–Emden Existence, Comparison, and Chawla–Shivakumar Theorem

This module formalizes under standard Lean axioms the radial BVP Green's operator fixed-point
framework, unified weighted radial maximum/comparison principle, positive-solution existence and
uniqueness theorem, and the Chawla–Shivakumar Dirichlet existence and uniqueness theorem
($m = 2$, $M < \pi^2$) from Section 3.2.1 of Seiler and Seiss (`arXiv:2301.01041v1`).

## Main declarations

* `Papers.arxiv_2301_01041.nonpos_of_radial_subsolution_weighted`,
  `Papers.arxiv_2301_01041.exists_radialLaneEmdenBVP_of_apriori`.
* `Papers.arxiv_2301_01041.existsUnique_positive_radialLaneEmdenBVP`.
* `Papers.arxiv_2301_01041.existsUnique_chawla_shivakumar_m2`.

## Source correspondence

* Section 3.2.1, lines 517–548 (`eq:sle`, `eq:sleic`, `eq:slebc`): Chawla–Shivakumar Dirichlet
  existence and uniqueness theorem ($m = 2$, $M < \pi^2$), together with the general positive-
  solution existence and uniqueness theorem on $[0, 1]$ used by the biocatalyst and oxygen-uptake
  applications.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

private lemma clamp01_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min x 1) = x := by
  rw [min_eq_left hx.2, max_eq_right hx.1]

private lemma clamp01_mem (x : ℝ) : max 0 (min x 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Unified radial maximum and comparison principle on $[0, 1]$ for $m = 2$, parameterized by a
positive weight $w > 0$ (so $(x^2 w(x) d'(x))' \ge 0$ holds wherever $d > 0$). -/
lemma nonpos_of_radial_subsolution_weighted {α β : ℝ} {d d' w : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hd_cont : ContinuousOn d (Icc 0 1))
    (hd1_cont : ContinuousOn d' (Icc 0 1))
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t)
    (hd'_eq : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t → HasDerivAt d (d' t) t)
    (hd_end : α * d 1 + β * d' 1 ≤ 0)
    (hd_sub : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x →
      ∃ q' ≥ 0, HasDerivAt (fun t ↦ t ^ 2 * w t * d' t) q' x) :
    ∀ x ∈ Icc (0 : ℝ) 1, d x ≤ 0 := by
  intro x₀ hx₀
  by_contra hpos; push Not at hpos
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀⟩ hd_cont
  let Md : ℝ := d xm
  have hMd : 0 < Md := hpos.trans_le (hmax hx₀)
  let S : Set ℝ := Icc 0 1 ∩ d ⁻¹' {Md}
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : S.Nonempty := ⟨xm, hxm, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun s hs ↦ hs.1.2⟩
  let xs : ℝ := sSup S
  have hxs_mem : xs ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hxs_Icc : xs ∈ Icc (0 : ℝ) 1 := hxs_mem.1
  have hd_xs : d xs = Md := hxs_mem.2
  rcases eq_or_lt_of_le hxs_Icc.2 with hxs_eq1 | hxs_lt1
  · have hderiv1_nonneg : 0 ≤ d' 1 := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hd1_cont 1 ⟨zero_le_one, le_rfl⟩) (-d' 1 / 2) (by linarith)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp
        (hd_cont 1 ⟨zero_le_one, le_rfl⟩) (Md / 2) (half_pos hMd)
      let b : ℝ := max (1 / 2) (max (1 - δ / 2) (1 - δ₂ / 2))
      have hb_lt1 : b < 1 := max_lt (by norm_num) (max_lt (by linarith) (by linarith))
      have hb_pos : 0 < b := lt_max_of_lt_left (by norm_num)
      have hd1_eq : d 1 = Md := by rw [← hxs_eq1, hd_xs]
      have hd_pos_b : ∀ t ∈ Ioo b 1, 0 < d t := by
        intro t ht
        have hdist : dist t 1 < δ₂ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
          have hb2 : 1 - δ₂ / 2 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
          linarith [ht.1]
        have hc := hball₂ ⟨(hb_pos.trans ht.1).le, ht.2.le⟩ hdist
        rw [Real.dist_eq, hd1_eq] at hc
        linarith [(abs_lt.mp hc).1]
      have hsub_b : Icc b 1 ⊆ Icc 0 1 := fun t ht ↦ ⟨hb_pos.le.trans ht.1, ht.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope d hb_lt1 (hd_cont.mono hsub_b)
        (fun t ht ↦ (hd'_eq t ⟨hb_pos.trans ht.1, ht.2⟩
          (hd_pos_b t ht)).differentiableAt.differentiableWithinAt)
      have hc_dist : dist c 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc.2)]
        have hb2 : 1 - δ / 2 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
        linarith [hc.1]
      have hcd := hball ⟨(hb_pos.trans hc.1).le, hc.2.le⟩ hc_dist
      rw [Real.dist_eq] at hcd
      have hdc_neg : d' c < 0 := by linarith [(abs_lt.mp hcd).2]
      have hdb_le : d b ≤ d 1 := by rw [hd1_eq]; exact hmax ⟨hb_pos.le, hb_lt1.le⟩
      have hsl_nonneg : 0 ≤ (d 1 - d b) / (1 - b) :=
        div_nonneg (sub_nonneg.mpr hdb_le) (sub_pos.mpr hb_lt1).le
      rw [(hd'_eq c ⟨hb_pos.trans hc.1, hc.2⟩ (hd_pos_b c hc)).deriv] at hslope
      linarith
    have hd1_eq : d 1 = Md := by rw [← hxs_eq1, hd_xs]
    have hprod : 0 < α * d 1 + β * d' 1 :=
      add_pos_of_pos_of_nonneg (mul_pos hα (hd1_eq ▸ hMd)) (mul_nonneg hβ hderiv1_nonneg)
    linarith
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hd_cont xs hxs_Icc) (Md / 2) (half_pos hMd)
    let x₁ : ℝ := min 1 (xs + δ / 2)
    have hxs_lt_x₁ : xs < x₁ := lt_min hxs_lt1 (by linarith)
    have hx₁_le1 : x₁ ≤ 1 := min_le_left _ _
    have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hxs_Icc.1.trans hxs_lt_x₁.le, hx₁_le1⟩
    have hd_pos_seg : ∀ t ∈ Icc xs x₁, 0 < d t := by
      intro t ht
      have hdist : dist t xs < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hx₁_d : x₁ ≤ xs + δ / 2 := min_le_right _ _
        linarith [ht.2]
      have hc := hball ⟨hxs_Icc.1.trans ht.1, ht.2.trans hx₁_le1⟩ hdist
      rw [Real.dist_eq, hd_xs] at hc
      linarith [(abs_lt.mp hc).1]
    have hx₁_lt_Md : d x₁ < Md := by
      refine lt_of_le_of_ne (hmax hx₁_Icc) fun heq ↦ ?_
      have hx₁_S : x₁ ∈ S := ⟨hx₁_Icc, heq⟩
      linarith [le_csSup hS_bdd hx₁_S]
    have hsub_seg : Icc xs x₁ ⊆ Icc 0 1 :=
      fun t ht ↦ ⟨hxs_Icc.1.trans ht.1, ht.2.trans hx₁_le1⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope d hxs_lt_x₁ (hd_cont.mono hsub_seg)
      (fun t ht ↦ (hd'_eq t ⟨hxs_Icc.1.trans_lt ht.1, ht.2.trans_le hx₁_le1⟩
        (hd_pos_seg t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    have hc_pos : 0 < c := hxs_Icc.1.trans_lt hc.1
    have hc_lt1 : c < 1 := hc.2.trans_le hx₁_le1
    have hdc_neg : d' c < 0 := by
      rw [(hd'_eq c ⟨hc_pos, hc_lt1⟩ (hd_pos_seg c (Ioo_subset_Icc_self hc))).deriv] at hslope
      rw [hslope, hd_xs]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hx₁_lt_Md) (sub_pos.mpr hxs_lt_x₁)
    have hq_c_neg : c ^ 2 * w c * d' c < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hc_pos) (hw_pos c ⟨hc_pos.le, hc_lt1.le⟩))
        hdc_neg
    have hq_xs_zero : xs ^ 2 * w xs * d' xs = 0 := by
      rcases eq_or_lt_of_le hxs_Icc.1 with hxs_eq0 | hxs_pos
      · rw [← hxs_eq0]; simp
      · have hloc : IsLocalMax d xs :=
          (isMaxOn_iff.mpr fun t ht ↦ by rw [hd_xs]; exact hmax ht).isLocalMax
            (Icc_mem_nhds hxs_pos hxs_lt1)
        have hdz : d' xs = 0 := by
          rw [← (hd'_eq xs ⟨hxs_pos, hxs_lt1⟩ (hd_xs ▸ hMd)).deriv]
          exact hloc.deriv_eq_zero
        rw [hdz, mul_zero]
    let q : ℝ → ℝ := fun t ↦ t ^ 2 * w t * d' t
    have hq_cont : ContinuousOn q (Icc xs c) :=
      ((continuousOn_pow 2).mul (hw_cont.mono fun (t : ℝ) (ht : t ∈ Icc xs c) ↦
        ⟨hxs_Icc.1.trans ht.1, ht.2.trans hc_lt1.le⟩)).mul
        (hd1_cont.mono fun (t : ℝ) (ht : t ∈ Icc xs c) ↦
          ⟨hxs_Icc.1.trans ht.1, ht.2.trans hc_lt1.le⟩)
    obtain ⟨ξ, hξ, hq_slope⟩ := exists_deriv_eq_slope q hc.1 hq_cont fun t ht ↦
      (hd_sub t ⟨hxs_Icc.1.trans_lt ht.1, ht.2.trans hc_lt1⟩
        (hd_pos_seg t ⟨ht.1.le, (ht.2.trans hc.2).le⟩)).choose_spec.2
        |>.differentiableAt.differentiableWithinAt
    obtain ⟨q', hq'_nn, hq'_d⟩ := hd_sub ξ ⟨hxs_Icc.1.trans_lt hξ.1, hξ.2.trans hc_lt1⟩
      (hd_pos_seg ξ ⟨hξ.1.le, (hξ.2.trans hc.2).le⟩)
    rw [hq'_d.deriv] at hq_slope
    have hqc_eq : q xs = 0 := hq_xs_zero
    rw [hqc_eq, sub_zero] at hq_slope
    have hqc_nn : 0 ≤ q c := by
      have hm := mul_nonneg hq'_nn (sub_pos.mpr hc.1).le
      rw [hq_slope, div_mul_cancel₀ _ (sub_pos.mpr hc.1).ne'] at hm
      exact hm
    dsimp only [q] at hqc_nn
    linarith

private lemma nonpos_of_radial_subsolution_with {α β : ℝ} {d d' : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hd_cont : ContinuousOn d (Icc 0 1))
    (hd1_cont : ContinuousOn d' (Icc 0 1))
    (hd'_eq : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t → HasDerivAt d (d' t) t)
    (hd_end : α * d 1 + β * d' 1 ≤ 0)
    (hd_sub : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x →
      DifferentiableAt ℝ d' x ∧ 0 ≤ deriv d' x + 2 / x * d' x) :
    ∀ x ∈ Icc (0 : ℝ) 1, d x ≤ 0 :=
  nonpos_of_radial_subsolution_weighted (w := fun _ ↦ 1) hα hβ hd_cont hd1_cont
    continuousOn_const (fun _ _ ↦ zero_lt_one) hd'_eq hd_end fun x hx hdx ↦ by
      obtain ⟨hd'd, hineq⟩ := hd_sub x hx hdx
      refine ⟨x ^ 2 * (deriv d' x + 2 / x * d' x), mul_nonneg (sq_nonneg x) hineq, ?_⟩
      have hmul := (hasDerivAt_pow 2 x).mul hd'd.hasDerivAt
      have heq : (fun t : ℝ ↦ t ^ 2 * 1 * d' t) = (fun t ↦ t ^ 2) * d' := by
        ext t; simp
      rw [heq]
      refine hmul.congr_deriv ?_
      field_simp [hx.1.ne']; ring

private lemma nonpos_of_radial_subsolution {α β : ℝ} {d : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hd_cont : ContinuousOn d (Icc 0 1))
    (hd1_cont : ContinuousOn (deriv d) (Icc 0 1))
    (hd_end : α * d 1 + β * deriv d 1 ≤ 0)
    (hd_sub : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x →
      DifferentiableAt ℝ d x ∧ DifferentiableAt ℝ (deriv d) x ∧
        0 ≤ deriv (deriv d) x + 2 / x * deriv d x) :
    ∀ x ∈ Icc (0 : ℝ) 1, d x ≤ 0 :=
  nonpos_of_radial_subsolution_with hα hβ hd_cont hd1_cont
    (fun t ht hdt ↦ (hd_sub t ht hdt).1.hasDerivAt) hd_end
    (fun t ht hdt ↦ ⟨(hd_sub t ht hdt).2.1, (hd_sub t ht hdt).2.2⟩)

/-- Schaefer fixed-point existence theorem for scalar radial Lane–Emden BVPs ($m = 2$,
$\alpha > 0$) given an a priori $L^\infty([0, 1])$ bound $R \ge 0$ on all homotopy solutions. -/
lemma exists_radialLaneEmdenBVP_of_apriori {α β γ R : ℝ}
    (hα : 0 < α) (hR : 0 ≤ R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ univ))
    (hapriori : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w : ℝ → ℝ,
      ContDiff ℝ 2 w → deriv w 0 = 0 → α * w 1 + β * deriv w 1 = 0 →
      (∀ x ∈ Ioc (0 : ℝ) 1,
        deriv (deriv w) x + 2 / x * deriv w x = θ * F (x, γ / α + w x)) →
      ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ R) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧
      IsScalarLaneEmdenBVPSol 2 α β γ F u := by
  let cl : ℝ → Icc (0 : ℝ) 1 := fun s ↦ ⟨max 0 (min s 1), clamp01_mem s⟩
  have hcl_cont : Continuous cl :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let Fext : ℝ × ℝ → ℝ := fun p ↦ F ((cl p.1).1, γ / α + p.2)
  have hFext_cont : Continuous Fext :=
    hF.comp_continuous (continuous_subtype_val.comp (hcl_cont.comp continuous_fst) |>.prodMk
      (continuous_const.add continuous_snd)) fun p ↦ ⟨(cl p.1).2, trivial⟩
  let rhs : C(Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun v s ↦ Fext (s, v (cl s))
  have hrhs_cont (v : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (rhs v) :=
    hFext_cont.comp (continuous_id.prodMk (v.continuous.comp hcl_cont))
  let V : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ) := fun v ↦
    ⟨fun x ↦ radialBVPOp α β 0 (rhs v) x.1,
      (contDiff_two_radialBVPOp hα.ne' (hrhs_cont v)).1.continuous.comp continuous_subtype_val⟩
  have hS : SchaeferBounded V R := by
    intro v θ hθ0 hθ1 hv
    let w : ℝ → ℝ := radialBVPOp α β 0 (fun s ↦ θ * rhs v s)
    obtain ⟨hw_c2, _, hw_bvp⟩ :=
      contDiff_two_radialBVPOp hα.ne' (continuous_const.mul (hrhs_cont v))
    have hw_lin (x : Icc (0 : ℝ) 1) : w x.1 = v x := by
      rw [hv]
      have hsl_lin (r : ℝ) :
          radialSlopeOp (fun s ↦ θ * rhs v s) r = θ * radialSlopeOp (rhs v) r := by
        rw [radialSlopeOp_def, radialSlopeOp_def, segmentAverage_def_eq]
        have h1 : (∫ t in (0 : ℝ)..1, t ^ 2 • (θ * rhs v (0 + t • r))) =
            θ * ∫ t in (0 : ℝ)..1, t ^ 2 • rhs v (0 + t • r) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [zero_add, smul_eq_mul]; ring
        rw [segmentAverage_def_eq, h1]; ring
      change radialBVPOp α β 0 (fun s ↦ θ * rhs v s) x.1 = θ * radialBVPOp α β 0 (rhs v) x.1
      simp only [radialBVPOp_def, zero_div, hsl_lin, intervalIntegral.integral_const_mul]
      ring
    have hb := hapriori θ ⟨hθ0, hθ1⟩ w hw_c2 hw_bvp.2.2.1 hw_bvp.2.2.2.1 fun x hx ↦ by
      have hode := (hw_bvp.2.2.2.2 x hx).2.2
      have hclx : cl x = ⟨x, ⟨hx.1.le, hx.2⟩⟩ := Subtype.ext (clamp01_eq ⟨hx.1.le, hx.2⟩)
      change deriv (deriv w) x + 2 / x * deriv w x = θ * F (x, γ / α + w x)
      change deriv (deriv w) x + 2 / x * deriv w x = θ * rhs v x at hode
      rw [hode]
      simp only [rhs, Fext, hclx, hw_lin ⟨x, ⟨hx.1.le, hx.2⟩⟩]
    refine (ContinuousMap.norm_le _ hR).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, ← hw_lin x]
    exact hb x.1 x.2
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]; intro v₀ ε hε
    let Ck : ℝ := |β / α| + 2
    have hCk_pos : 0 < Ck := by dsimp [Ck]; positivity
    let Kset : Set (ℝ × ℝ) := Icc 0 1 ×ˢ closedBall 0 (‖v₀‖ + 1)
    have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 _)
    obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hFext_cont.continuousOn)
      (ε / Ck) (div_pos hε hCk_pos)
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun v hv ↦ ?_⟩
    have hv1 : dist v v₀ < 1 := hv.trans_le (min_le_left _ _)
    have hvδ : dist v v₀ < δ₁ := hv.trans_le (min_le_right _ _)
    have hdiff_rhs : ∀ s ∈ Icc (0 : ℝ) 1, |rhs v s - rhs v₀ s| ≤ ε / Ck := by
      intro s hs
      have hpt : ‖v ⟨s, hs⟩ - v₀ ⟨s, hs⟩‖ ≤ dist v v₀ := by
        rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (v - v₀) ⟨s, hs⟩
      have hv_mem : (s, v ⟨s, hs⟩) ∈ Kset := ⟨hs, mem_closedBall_zero_iff.mpr (by
        linarith [norm_le_insert' (v ⟨s, hs⟩) (v₀ ⟨s, hs⟩),
          ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩])⟩
      have hv₀_mem : (s, v₀ ⟨s, hs⟩) ∈ Kset := ⟨hs, mem_closedBall_zero_iff.mpr
        ((ContinuousMap.norm_coe_le_norm v₀ ⟨s, hs⟩).trans (by linarith))⟩
      have hcl_s : cl s = ⟨s, hs⟩ := Subtype.ext (clamp01_eq hs)
      have hu_lt := huc (s, v ⟨s, hs⟩) hv_mem (s, v₀ ⟨s, hs⟩) hv₀_mem (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        exact hpt.trans_lt hvδ)
      rw [Real.dist_eq] at hu_lt
      simpa [rhs, hcl_s] using hu_lt.le
    let dg : ℝ → ℝ := fun s ↦ rhs v s - rhs v₀ s
    have hdg_cont : Continuous dg := (hrhs_cont v).sub (hrhs_cont v₀)
    have hsl_sub (r : ℝ) :
        radialSlopeOp (rhs v) r - radialSlopeOp (rhs v₀) r = radialSlopeOp dg r := by
      simp only [radialSlopeOp_def, segmentAverage_def_eq, dg]
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 • rhs v (0 + t • r)) volume 0 1 :=
        ((continuous_pow 2).smul
          ((hrhs_cont v).comp (continuous_const.add (continuous_id.smul continuous_const)))
        ).intervalIntegrable 0 1
      have hi0 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 • rhs v₀ (0 + t • r)) volume 0 1 :=
        ((continuous_pow 2).smul
          ((hrhs_cont v₀).comp (continuous_const.add (continuous_id.smul continuous_const)))
        ).intervalIntegrable 0 1
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi0]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by
        simp only [zero_add, smul_eq_mul]; ring
    have hsl_le (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |radialSlopeOp dg r| ≤ ε / Ck := by
      calc |radialSlopeOp dg r|
          ≤ (ε / Ck) * r / 3 := abs_radialSlopeOp_le hdg_cont (by positivity) hdiff_rhs hr
        _ ≤ ε / Ck := by
            have he0 : 0 ≤ ε / Ck := by positivity
            nlinarith [hr.2]
    rw [dist_eq_norm]
    have hnorm_le : ‖V v - V v₀‖ ≤ (|β / α| + 1) * (ε / Ck) := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
      change |radialBVPOp α β 0 (rhs v) x.1 - radialBVPOp α β 0 (rhs v₀) x.1| ≤ _
      have hbvp_sub : radialBVPOp α β 0 (rhs v) x.1 - radialBVPOp α β 0 (rhs v₀) x.1 =
          -(β / α) * radialSlopeOp dg 1 - ∫ r in x.1..1, radialSlopeOp dg r := by
        simp only [radialBVPOp_def, zero_div]
        have hi_v : IntervalIntegrable (radialSlopeOp (rhs v)) volume x.1 1 :=
          (continuous_id.mul (continuous_segmentAverage_sq (hrhs_cont v))).intervalIntegrable x.1 1
        have hi_v0 : IntervalIntegrable (radialSlopeOp (rhs v₀)) volume x.1 1 :=
          (continuous_id.mul (continuous_segmentAverage_sq (hrhs_cont v₀))).intervalIntegrable
            x.1 1
        have hint_s := intervalIntegral.integral_sub hi_v hi_v0
        have hint_eq : (∫ r in x.1..1, radialSlopeOp (rhs v) r) -
            (∫ r in x.1..1, radialSlopeOp (rhs v₀) r) = ∫ r in x.1..1, radialSlopeOp dg r := by
          rw [← hint_s]; exact intervalIntegral.integral_congr fun r _ ↦ hsl_sub r
        rw [← hint_eq, ← hsl_sub 1]; ring
      rw [hbvp_sub]
      have hint_abs : |∫ r in x.1..1, radialSlopeOp dg r| ≤ ε / Ck := by
        have hdg_sl_cont : Continuous (radialSlopeOp dg) :=
          continuous_id.mul (continuous_segmentAverage_sq hdg_cont)
        have he0 : 0 ≤ ε / Ck := by positivity
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · calc -(ε / Ck)
              ≤ ∫ _ in x.1..1, -(ε / Ck) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]
                  nlinarith [x.2.1, x.2.2]
            _ ≤ ∫ r in x.1..1, radialSlopeOp dg r :=
                intervalIntegral.integral_mono_on x.2.2 intervalIntegrable_const
                  (hdg_sl_cont.intervalIntegrable x.1 1) fun r hr ↦
                    (abs_le.mp (hsl_le r ⟨x.2.1.trans hr.1, hr.2⟩)).1
        · calc ∫ r in x.1..1, radialSlopeOp dg r
              ≤ ∫ _ in x.1..1, (ε / Ck) :=
                intervalIntegral.integral_mono_on x.2.2 (hdg_sl_cont.intervalIntegrable x.1 1)
                  intervalIntegrable_const fun r hr ↦
                    (abs_le.mp (hsl_le r ⟨x.2.1.trans hr.1, hr.2⟩)).2
            _ ≤ ε / Ck := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                nlinarith [x.2.1, x.2.2]
      have h1_abs : |-(β / α) * radialSlopeOp dg 1| ≤ |β / α| * (ε / Ck) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hsl_le 1 ⟨zero_le_one, le_rfl⟩) (abs_nonneg _)
      calc |-(β / α) * radialSlopeOp dg 1 - ∫ r in x.1..1, radialSlopeOp dg r|
          ≤ |-(β / α) * radialSlopeOp dg 1| + |∫ r in x.1..1, radialSlopeOp dg r| := abs_sub _ _
        _ ≤ |β / α| * (ε / Ck) + ε / Ck := add_le_add h1_abs hint_abs
        _ = (|β / α| + 1) * (ε / Ck) := by ring
    refine hnorm_le.trans_lt ?_
    have hlt_c : |β / α| + 1 < Ck := by dsimp [Ck]; linarith
    calc (|β / α| + 1) * (ε / Ck)
        = ε * ((|β / α| + 1) / Ck) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hCk_pos).mpr hlt_c) hε
      _ = ε := mul_one ε
  let Bball : Set C(Icc (0 : ℝ) 1, ℝ) := closedBall 0 (R + 1)
  obtain ⟨M', hM'⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ) (R + 1)) |>.image
    hFext_cont.norm).bddAbove
  let B₀ : ℝ := max M' 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hrhs_B (v : Bball) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |rhs v.1 s| ≤ B₀ := by
    have hv_norm : |v.1 ⟨s, hs⟩| ≤ R + 1 := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousMap.norm_coe_le_norm v.1 ⟨s, hs⟩).trans (mem_closedBall_zero_iff.mp v.2)
    have hm : ‖Fext (s, v.1 ⟨s, hs⟩)‖ ≤ M' :=
      hM' ⟨(s, v.1 ⟨s, hs⟩), ⟨hs, mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs])⟩, rfl⟩
    have hcl_s : cl s = ⟨s, hs⟩ := Subtype.ext (clamp01_eq hs)
    rw [Real.norm_eq_abs] at hm
    change |Fext (s, v.1 (cl s))| ≤ B₀
    rw [hcl_s]
    exact hm.trans (le_max_left M' 0)
  let Kl : ℝ≥0 := ⟨B₀, hB₀_nn⟩
  have hLip (v : Bball) : LipschitzWith Kl (V v.1) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    obtain ⟨hu_c2, hdu_eq, -⟩ := contDiff_two_radialBVPOp hα.ne' (hrhs_cont v.1)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := radialBVPOp α β 0 (rhs v.1)) (f' := radialSlopeOp (rhs v.1)) (C := B₀)
      (fun r _ ↦ (hdu_eq ▸ (hu_c2.differentiable (by simp) r).hasDerivAt).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [Real.norm_eq_abs]
        calc |radialSlopeOp (rhs v.1) r|
            ≤ B₀ * r / 3 := abs_radialSlopeOp_le (hrhs_cont v.1) hB₀_nn (hrhs_B v) hr
          _ ≤ B₀ := by nlinarith [hr.2])
      (convex_Icc 0 1) x₂.2 x₁.2
    change dist ((V v.1) x₁) ((V v.1) x₂) ≤ (Kl : ℝ) * dist x₁ x₂
    have hcoe : (Kl : ℝ) = B₀ := rfl
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hcoe]
    exact hmv
  have hEqui : Equicontinuous fun v : Bball ↦ ⇑(V v.1) := by
    intro x
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    refine ⟨ball x (ε / (2 * (B₀ + 1))), ball_mem_nhds x (div_pos hε (by positivity)),
      fun x' hx' x'' hx'' v ↦ ?_⟩
    have hlt := (hLip v).dist_le_mul x' x''
    have hdist : dist x' x'' ≤ dist x' x + dist x'' x := dist_triangle_right x' x'' x
    have hB_le : (Kl : ℝ) * dist x' x'' < (B₀ + 1) * (2 * (ε / (2 * (B₀ + 1)))) := by
      calc (Kl : ℝ) * dist x' x''
          ≤ B₀ * (dist x' x + dist x'' x) :=
            (mul_le_mul_of_nonneg_right (by change B₀ ≤ B₀; rfl) dist_nonneg).trans
              (mul_le_mul_of_nonneg_left hdist hB₀_nn)
        _ ≤ (B₀ + 1) * (dist x' x + dist x'' x) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (B₀ + 1) * (2 * (ε / (2 * (B₀ + 1)))) :=
            mul_lt_mul_of_pos_left
              ((add_lt_add (mem_ball.mp hx') (mem_ball.mp hx'')).trans_eq (two_mul _).symm)
              (by positivity)
    have heq_eps : (B₀ + 1) * (2 * (ε / (2 * (B₀ + 1)))) = ε := by
      field_simp [show (B₀ + 1 : ℝ) ≠ 0 by positivity]
    exact hlt.trans_lt (hB_le.trans_eq heq_eps)
  have hK_compact : IsCompact (closure (range fun v : Bball ↦ V v.1)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hEqui
      fun x ↦ ⟨closedBall 0 ((|β / α| + 1) * B₀), isCompact_closedBall 0 _, fun v ↦ by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        change |radialBVPOp α β 0 (rhs v.1) x.1| ≤ _
        rw [radialBVPOp_def, zero_div, zero_sub]
        have hsl1 : |radialSlopeOp (rhs v.1) 1| ≤ B₀ := by
          calc |radialSlopeOp (rhs v.1) 1|
              ≤ B₀ * 1 / 3 := abs_radialSlopeOp_le (hrhs_cont v.1) hB₀_nn (hrhs_B v)
                  ⟨zero_le_one, le_rfl⟩
            _ ≤ B₀ := by linarith
        have hint_b : |∫ r in x.1..1, radialSlopeOp (rhs v.1) r| ≤ B₀ := by
          have hsl_c : Continuous (radialSlopeOp (rhs v.1)) :=
            continuous_id.mul (continuous_segmentAverage_sq (hrhs_cont v.1))
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · calc -B₀ ≤ ∫ _ in x.1..1, -B₀ := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [x.2.1, x.2.2]
              _ ≤ ∫ r in x.1..1, radialSlopeOp (rhs v.1) r :=
                  intervalIntegral.integral_mono_on x.2.2 intervalIntegrable_const
                    (hsl_c.intervalIntegrable x.1 1) fun r hr ↦ by
                      have hb := (abs_le.mp (abs_radialSlopeOp_le (hrhs_cont v.1) hB₀_nn (hrhs_B v)
                        ⟨x.2.1.trans hr.1, hr.2⟩)).1
                      nlinarith [hr.2]
          · calc ∫ r in x.1..1, radialSlopeOp (rhs v.1) r
                ≤ ∫ _ in x.1..1, B₀ :=
                  intervalIntegral.integral_mono_on x.2.2 (hsl_c.intervalIntegrable x.1 1)
                    intervalIntegrable_const fun r hr ↦ by
                      have hb := (abs_le.mp (abs_radialSlopeOp_le (hrhs_cont v.1) hB₀_nn (hrhs_B v)
                        ⟨x.2.1.trans hr.1, hr.2⟩)).2
                      nlinarith [hr.2]
              _ ≤ B₀ := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [x.2.1, x.2.2]
        calc |-(β / α * radialSlopeOp (rhs v.1) 1) - ∫ r in x.1..1, radialSlopeOp (rhs v.1) r|
            ≤ |β / α| * |radialSlopeOp (rhs v.1) 1| +
                |∫ r in x.1..1, radialSlopeOp (rhs v.1) r| := by
                simpa [abs_mul] using abs_sub (-(β / α * radialSlopeOp (rhs v.1) 1))
                  (∫ r in x.1..1, radialSlopeOp (rhs v.1) r)
          _ ≤ |β / α| * B₀ + B₀ :=
              add_le_add (mul_le_mul_of_nonneg_left hsl1 (abs_nonneg _)) hint_b
          _ = (|β / α| + 1) * B₀ := by ring⟩
  obtain ⟨v, -, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR hS hV_cont hK_compact
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  let u : ℝ → ℝ := radialBVPOp α β γ (rhs v)
  obtain ⟨hu_c2, _, hu_bvp⟩ := contDiff_two_radialBVPOp hα.ne' (hrhs_cont v)
  have hu_shift (x : Icc (0 : ℝ) 1) : u x.1 = γ / α + v x := by
    have hfp_x := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f x) hv_fp
    dsimp only [V, u] at hfp_x ⊢
    change γ / α - β / α * radialSlopeOp (rhs v) 1 - ∫ r in x.1..1, radialSlopeOp (rhs v) r =
      γ / α + v x
    change radialBVPOp α β 0 (rhs v) x.1 = v x at hfp_x
    rw [radialBVPOp_def, zero_div] at hfp_x
    linarith
  refine ⟨u, hu_c2, hu_bvp.1, hu_bvp.2.1, hu_bvp.2.2.1, hu_bvp.2.2.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hu_bvp.2.2.2.2 x hx
  refine ⟨hd1, hd2, ?_⟩
  have hclx : cl x = ⟨x, ⟨hx.1.le, hx.2⟩⟩ := Subtype.ext (clamp01_eq ⟨hx.1.le, hx.2⟩)
  rw [hode]
  simp only [rhs, Fext, hclx, ← hu_shift ⟨x, ⟨hx.1.le, hx.2⟩⟩]

/-- Global existence, uniqueness among solutions valued in $[0, 1]$, strict positivity
$0 < u(x) \le 1$, and monotonicity on $[0, 1]$ for radial reaction-diffusion BVPs
$u'' + \frac{2}{x} u' = f(u)$ with $u'(0) = 0$ and $\alpha u(1) + \beta u'(1) = \alpha$
($\alpha > 0, \beta \ge 0$), whenever $f$ is continuous and non-decreasing on $[0, 1]$ with
$f(0) = 0$ and linear upper bound $f(u) \le M_1 u$ on $[0, 1]$. -/
theorem existsUnique_positive_radialLaneEmdenBVP {α β M₁ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hM₁ : 0 ≤ M₁)
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hf_mono : MonotoneOn f (Icc 0 1))
    (hf_lin : ∀ w ∈ Icc (0 : ℝ) 1, f w ≤ M₁ * w) :
    (∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧
      IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u ∧
      MonotoneOn u (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x ∧ u x ≤ 1) ∧
    ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u₁ →
      IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
      EqOn u₁ u₂ (Icc 0 1) := by
  let ftr : ℝ → ℝ := fun w ↦ f (max 0 (min w 1))
  have hftr_cont : Continuous ftr :=
    hf_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clamp01_mem
  have hftr_nn (w : ℝ) : 0 ≤ ftr w := by
    rw [← hf0]; exact hf_mono ⟨le_rfl, zero_le_one⟩ (clamp01_mem w) (le_max_left 0 _)
  have hftr_le (w : ℝ) : ftr w ≤ f 1 :=
    hf_mono (clamp01_mem w) ⟨zero_le_one, le_rfl⟩ (max_le zero_le_one (min_le_right w 1))
  let R₀ : ℝ := 1 + (β / α + 1) * f 1
  have hR₀ : 0 ≤ R₀ := by
    have hf1_nn : 0 ≤ f 1 := (hftr_nn 1).trans (hftr_le 1)
    positivity
  obtain ⟨u, hu_c2, hu_bvp_tr⟩ := exists_radialLaneEmdenBVP_of_apriori (α := α) (β := β) (γ := α)
    (R := R₀) hα hR₀ (F := fun p ↦ ftr p.2) (hftr_cont.comp continuous_snd).continuousOn
    fun θ hθ w hw_c2 _ hw_bc hw_ode x hx ↦ by
      have hw1_cont : Continuous (deriv w) := hw_c2.continuous_deriv (by norm_num)
      have hw1_diff (t : ℝ) : DifferentiableAt ℝ (deriv w) t := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hw_c2
        exact hw_c2.2.2.differentiable (by simp) t
      have hw_le0 : ∀ t ∈ Icc (0 : ℝ) 1, w t ≤ 0 := by
        refine nonpos_of_radial_subsolution hα hβ hw_c2.continuous.continuousOn
          hw1_cont.continuousOn (by linarith) fun t ht _ ↦ ?_
        refine ⟨hw_c2.differentiable (by simp) t, hw1_diff t, ?_⟩
        rw [hw_ode t ⟨ht.1, ht.2.le⟩]
        exact mul_nonneg hθ.1 (hftr_nn _)
      have hw_ge : ∀ t ∈ Icc (0 : ℝ) 1, -1 ≤ w t := by
        have heq_d : deriv (fun r ↦ -(1 + w r)) = fun r ↦ -deriv w r := by
          ext r
          exact (((hasDerivAt_const r (1 : ℝ)).add
            (hw_c2.differentiable (by simp) r).hasDerivAt).neg.congr_deriv (by ring)).deriv
        have hd_sub := nonpos_of_radial_subsolution (d := fun s ↦ -(1 + w s)) hα hβ
          (continuous_const.add hw_c2.continuous).neg.continuousOn
          (by rw [heq_d]; exact hw1_cont.neg.continuousOn)
          (by have hd1 := congrFun heq_d 1; rw [hd1]; linarith)
          fun s hs hds_pos ↦ by
            have hws_neg : 1 + w s < 0 := by linarith
            have hftr_z : ftr (1 + w s) = 0 := by
              simp [ftr, min_eq_left (hws_neg.le.trans zero_le_one), max_eq_left hws_neg.le, hf0]
            have hdd_neg : deriv (fun r ↦ -deriv w r) s = -deriv (deriv w) s :=
              (hw1_diff s).hasDerivAt.neg.deriv
            refine ⟨((differentiableAt_const (1 : ℝ)).add (hw_c2.differentiable (by simp) s)).neg,
              by rw [heq_d]; exact (hw1_diff s).neg, ?_⟩
            rw [heq_d, hdd_neg]
            have hode_s := hw_ode s ⟨hs.1, hs.2.le⟩
            change deriv (deriv w) s + 2 / s * deriv w s = θ * ftr (α / α + w s) at hode_s
            rw [div_self hα.ne', hftr_z, mul_zero] at hode_s
            linarith
        exact fun t ht ↦ by linarith [hd_sub t ht]
      have habs : |w x| ≤ 1 := abs_le.mpr ⟨hw_ge x hx, (hw_le0 x hx).trans zero_le_one⟩
      have hf1_nn : 0 ≤ (β / α + 1) * f 1 :=
        mul_nonneg (by positivity) ((hftr_nn 1).trans (hftr_le 1))
      dsimp [R₀]; linarith
  have hu_c1_cont : Continuous (deriv u) := hu_c2.continuous_deriv (by norm_num)
  have hu1_diff (t : ℝ) : DifferentiableAt ℝ (deriv u) t := by
    have h := hu_c2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h
    exact h.2.2.differentiable (by simp) t
  have hu_le1 : ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ 1 := by
    have heq : deriv (fun x ↦ u x - 1) = deriv u := by ext x; exact deriv_sub_const 1
    have hd := nonpos_of_radial_subsolution (d := fun x ↦ u x - 1) hα hβ
      (hu_c2.continuous.sub continuous_const).continuousOn
      (by rw [heq]; exact hu_bvp_tr.2.1)
      (by have hd1 := congrFun heq 1; rw [hd1]; linarith [hu_bvp_tr.2.2.2.1])
      fun x hx _ ↦ by
        refine ⟨(hu_c2.differentiable (by simp) x).sub (differentiableAt_const 1),
          by rw [heq]; exact hu1_diff x, ?_⟩
        rw [heq, (hu_bvp_tr.2.2.2.2 x ⟨hx.1, hx.2.le⟩).2.2]
        exact hftr_nn (u x)
    exact fun x hx ↦ sub_nonpos.mp (hd x hx)
  have hu_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u x := by
    have heq : deriv (fun x ↦ -u x) = fun x ↦ -deriv u x := by ext x; exact deriv.neg
    have hd := nonpos_of_radial_subsolution (d := fun x ↦ -u x) hα hβ
      hu_c2.continuous.neg.continuousOn
      (by rw [heq]; exact hu_bvp_tr.2.1.neg)
      (by have hd1 := congrFun heq 1; rw [hd1]; linarith [hu_bvp_tr.2.2.2.1])
      fun x hx hux_neg ↦ by
        have hux0 : u x < 0 := neg_pos.mp hux_neg
        have hftr_z : ftr (u x) = 0 := by
          simp [ftr, min_eq_left (hux0.le.trans zero_le_one), max_eq_left hux0.le, hf0]
        have hdd_neg : deriv (fun r ↦ -deriv u r) x = -deriv (deriv u) x :=
          (hu1_diff x).hasDerivAt.neg.deriv
        refine ⟨(hu_c2.differentiable (by simp) x).neg,
          by rw [heq]; exact (hu1_diff x).neg, ?_⟩
        rw [heq, hdd_neg]
        have hode := (hu_bvp_tr.2.2.2.2 x ⟨hx.1, hx.2.le⟩).2.2
        dsimp only at hode; rw [hftr_z] at hode; linarith
    exact fun x hx ↦ neg_nonpos.mp (hd x hx)
  have hu_bvp : IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u := by
    refine ⟨hu_bvp_tr.1, hu_bvp_tr.2.1, hu_bvp_tr.2.2.1, hu_bvp_tr.2.2.2.1, fun x hx ↦ ?_⟩
    obtain ⟨hd1, hd2, hode⟩ := hu_bvp_tr.2.2.2.2 x hx
    refine ⟨hd1, hd2, ?_⟩
    rw [hode]; dsimp only [ftr]
    rw [clamp01_eq ⟨hu_nn x ⟨hx.1.le, hx.2⟩, hu_le1 x ⟨hx.1.le, hx.2⟩⟩]
  have hu_mono : MonotoneOn u (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hu_bvp.1
      (fun x _ ↦ (hu_c2.differentiable (by simp) x).differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    let q : ℝ → ℝ := fun t ↦ t ^ 2 * deriv u t
    have hq_d (t : ℝ) (ht : t ∈ Ioo 0 x) : HasDerivAt q (t ^ 2 * f (u t)) t := by
      have hode := (hu_bvp.2.2.2.2 t ⟨ht.1, ht.2.le.trans hx.2.le⟩).2.2
      refine (((hasDerivAt_pow 2 t)).mul (hu1_diff t).hasDerivAt).congr_deriv ?_
      calc 2 * t ^ (2 - 1) * deriv u t + t ^ 2 * deriv (deriv u) t
          = t ^ 2 * (deriv (deriv u) t + 2 / t * deriv u t) := by field_simp [ht.1.ne']; ring
        _ = t ^ 2 * f (u t) := by rw [hode]
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope q hx.1
      ((continuous_pow 2).mul hu_c1_cont).continuousOn
      (fun t ht ↦ (hq_d t ht).differentiableAt.differentiableWithinAt)
    have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans hx.2.le⟩
    have hfξ_nn : 0 ≤ f (u ξ) := by
      rw [← hf0]; exact hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu_nn ξ hξ_Icc, hu_le1 ξ hξ_Icc⟩
        (hu_nn ξ hξ_Icc)
    have hq0 : q 0 = 0 := by simp [q]
    rw [(hq_d ξ hξ).deriv, hq0, sub_zero, sub_zero] at hsl
    have hqx_nn : 0 ≤ q x := by
      have hm := mul_nonneg (mul_nonneg (sq_nonneg ξ) hfξ_nn) hx.1.le
      rw [hsl, div_mul_cancel₀ _ hx.1.ne'] at hm
      exact hm
    exact nonneg_of_mul_nonneg_right hqx_nn (sq_pos_of_pos hx.1)
  have hu_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x := by
    suffices hu0_pos : 0 < u 0 by
      intro x hx; exact hu0_pos.trans_le (hu_mono ⟨le_rfl, zero_le_one⟩ hx hx.1)
    refine lt_of_le_of_ne (hu_nn 0 ⟨le_rfl, zero_le_one⟩) fun hu0_eq ↦ ?_
    let δ : ℝ := 1 / (2 * (M₁ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hstep : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) (min 1 (k * δ)), u x = 0 := by
      intro k
      induction k with
      | zero =>
        intro x hx; simp only [Nat.cast_zero, zero_mul, min_eq_right zero_le_one] at hx
        rw [le_antisymm hx.2 hx.1]; exact hu0_eq.symm
      | succ k ih =>
        intro x hx
        by_cases hxk : x ≤ min 1 (k * δ)
        · exact ih x ⟨hx.1, hxk⟩
        push Not at hxk
        have hk_lt1 : (k : ℝ) * δ < 1 := by
          by_contra hge; push Not at hge
          rw [min_eq_left hge] at hxk
          linarith [hx.2.trans (min_le_left 1 _)]
        have ha_eq : min 1 ((k : ℝ) * δ) = (k : ℝ) * δ := min_eq_right hk_lt1.le
        rw [ha_eq] at hxk ih
        let a : ℝ := (k : ℝ) * δ
        have ha_nn : 0 ≤ a := by positivity
        have hx_le1 : x ≤ 1 := hx.2.trans (min_le_left _ _)
        have hlen : x - a ≤ δ := by
          have hb : x ≤ ((k : ℝ) + 1) * δ := by
            simpa [Nat.cast_add, Nat.cast_one] using hx.2.trans (min_le_right _ _)
          dsimp [a]; linarith
        have hdu_le (r : ℝ) (hr : r ∈ Ioo a x) : deriv u r ≤ M₁ * u x := by
          let q : ℝ → ℝ := fun t ↦ t ^ 2 * deriv u t
          have hq0 : q 0 = 0 := by simp [q]
          have hr_pos : 0 < r := ha_nn.trans_lt hr.1
          have hq_d (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt q (t ^ 2 * f (u t)) t := by
            have hode := (hu_bvp.2.2.2.2 t ⟨ht.1, (ht.2.trans hr.2).le.trans hx_le1⟩).2.2
            refine (((hasDerivAt_pow 2 t)).mul (hu1_diff t).hasDerivAt).congr_deriv ?_
            calc 2 * t ^ (2 - 1) * deriv u t + t ^ 2 * deriv (deriv u) t
                = t ^ 2 * (deriv (deriv u) t + 2 / t * deriv u t) := by
                    field_simp [ht.1.ne']; ring
              _ = t ^ 2 * f (u t) := by rw [hode]
          have hfg_int : IntervalIntegrable (fun s ↦ s ^ 2 * f (u s)) volume 0 r := by
            have hcomp : ContinuousOn (fun s ↦ f (u s)) (Icc 0 r) :=
              hf_cont.comp (hu_bvp.1.mono fun s hs ↦ ⟨hs.1, hs.2.trans (hr.2.le.trans hx_le1)⟩)
                fun s hs ↦ ⟨hu_nn s ⟨hs.1, hs.2.trans (hr.2.le.trans hx_le1)⟩,
                  hu_le1 s ⟨hs.1, hs.2.trans (hr.2.le.trans hx_le1)⟩⟩
            exact ((continuousOn_pow 2).mul hcomp).intervalIntegrable_of_Icc hr_pos.le
          have hqr : q r = ∫ s in (0 : ℝ)..r, s ^ 2 * f (u s) := by
            have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
              ((continuous_pow 2).mul hu_c1_cont).continuousOn hq_d hfg_int
            have hsub1 : ((fun t : ℝ ↦ t ^ 2) * deriv u) r = q r := rfl
            have hsub0 : ((fun t : ℝ ↦ t ^ 2) * deriv u) 0 = q 0 := rfl
            rw [hsub1, hsub0, hq0, sub_zero] at hint
            exact hint.symm
          have hint_le : ∫ s in (0 : ℝ)..r, s ^ 2 * f (u s) ≤ r ^ 2 * (M₁ * u x) := by
            calc ∫ s in (0 : ℝ)..r, s ^ 2 * f (u s)
                ≤ ∫ _ in (0 : ℝ)..r, r * (M₁ * u x) := by
                  refine intervalIntegral.integral_mono_on hr_pos.le hfg_int
                    intervalIntegrable_const fun s hs ↦ ?_
                  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hr.2.le.trans hx_le1)⟩
                  have hus_le : u s ≤ u x :=
                    hu_mono hs_Icc ⟨hx.1, hx_le1⟩ (hs.2.trans hr.2.le)
                  have hfu_le : f (u s) ≤ M₁ * u x :=
                    (hf_lin (u s) ⟨hu_nn s hs_Icc, hu_le1 s hs_Icc⟩).trans
                      (mul_le_mul_of_nonneg_left hus_le hM₁)
                  have hs2_le : s ^ 2 ≤ r := by
                    calc s ^ 2 = s * s := sq s
                      _ ≤ r * r := mul_self_le_mul_self hs.1 hs.2
                      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (hr.2.le.trans hx_le1) hr_pos.le
                      _ = r := mul_one r
                  have hfs_nn : 0 ≤ f (u s) := by
                    rw [← hf0]; exact hf_mono ⟨le_rfl, zero_le_one⟩
                      ⟨hu_nn s hs_Icc, hu_le1 s hs_Icc⟩ (hu_nn s hs_Icc)
                  exact mul_le_mul hs2_le hfu_le hfs_nn hr_pos.le
              _ = r ^ 2 * (M₁ * u x) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hqr] at hint_le
          exact le_of_mul_le_mul_left hint_le (sq_pos_of_pos hr_pos)
        obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope u hxk
          (hu_bvp.1.mono fun t ht ↦ ⟨ha_nn.trans ht.1, ht.2.trans hx_le1⟩)
          (fun t _ ↦ (hu_c2.differentiable (by simp) t).differentiableWithinAt)
        have hua0 : u a = 0 := ih a ⟨ha_nn, le_rfl⟩
        rw [hua0, sub_zero] at hsl
        have hux_le : u x ≤ (x - a) * (M₁ * u x) := by
          have hmul : deriv u c * (x - a) = u x := (eq_div_iff (sub_pos.mpr hxk).ne').mp hsl
          calc u x = (x - a) * deriv u c := by linarith
            _ ≤ (x - a) * (M₁ * u x) :=
                mul_le_mul_of_nonneg_left (hdu_le c hc) (sub_pos.mpr hxk).le
        have hux_nn : 0 ≤ u x := hu_nn x ⟨hx.1, hx_le1⟩
        have hhalf : (x - a) * (M₁ * u x) ≤ u x / 2 := by
          calc (x - a) * (M₁ * u x)
              ≤ δ * ((M₁ + 1) * u x) :=
                mul_le_mul hlen (mul_le_mul_of_nonneg_right (by linarith) hux_nn)
                  (mul_nonneg hM₁ hux_nn) hδ_pos.le
            _ = u x / 2 := by dsimp [δ]; field_simp [show M₁ + 1 ≠ 0 by linarith]
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    have h1_le : 1 ≤ (K : ℝ) * δ := by
      have h := (div_lt_iff₀ hδ_pos).mp hK; linarith
    have hu_zero : ∀ x ∈ Icc (0 : ℝ) 1, u x = 0 :=
      fun x hx ↦ hstep K x ⟨hx.1, hx.2.trans (le_min le_rfl h1_le)⟩
    have hdu1_zero : deriv u 1 = 0 := by
      by_contra hne
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
        (hu_bvp.2.1 1 ⟨zero_le_one, le_rfl⟩) (|deriv u 1| / 2) (half_pos (abs_pos.mpr hne))
      let t₁ : ℝ := max (1 / 2) (1 - δ₁ / 2)
      have ht₁ : t₁ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩
      have hdt₁ : deriv u t₁ = 0 := by
        have hev : u =ᶠ[𝓝 t₁] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (Icc_mem_nhds ht₁.1 ht₁.2) hu_zero
        rw [hev.deriv_eq, deriv_const]
      have hdist : dist t₁ 1 < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁.2)]
        have hle : 1 - δ₁ / 2 ≤ t₁ := le_max_right _ _
        linarith
      have hlt := hb₁ ⟨ht₁.1.le, ht₁.2.le⟩ hdist
      rw [Real.dist_eq, hdt₁, zero_sub, abs_neg] at hlt
      linarith [abs_pos.mpr hne]
    have hbc := hu_bvp.2.2.2.1
    rw [hu_zero 1 ⟨zero_le_one, le_rfl⟩, hdu1_zero] at hbc
    linarith
  have hle_sol : ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u₁ →
      IsScalarLaneEmdenBVPSol 2 α β α (fun p ↦ f p.2) u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
      ∀ x ∈ Icc (0 : ℝ) 1, u₁ x ≤ u₂ x := by
    intro u₁ u₂ hb₁ hb₂ hr₁ hr₂ x hx
    let d : ℝ → ℝ := fun t ↦ u₁ t - u₂ t
    let d' : ℝ → ℝ := fun t ↦ deriv u₁ t - deriv u₂ t
    have hd'_eq : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t → HasDerivAt d (d' t) t := fun t ht _ ↦
      (hb₁.2.2.2.2 t ⟨ht.1, ht.2.le⟩).1.hasDerivAt.sub (hb₂.2.2.2.2 t ⟨ht.1, ht.2.le⟩).1.hasDerivAt
    have hd_sub : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t →
        DifferentiableAt ℝ d' t ∧ 0 ≤ deriv d' t + 2 / t * d' t := by
      intro t ht hdt
      obtain ⟨_, hddu1, hode1⟩ := hb₁.2.2.2.2 t ⟨ht.1, ht.2.le⟩
      obtain ⟨_, hddu2, hode2⟩ := hb₂.2.2.2.2 t ⟨ht.1, ht.2.le⟩
      have hd'd : DifferentiableAt ℝ d' t := hddu1.sub hddu2
      have hderiv_sub : deriv d' t = deriv (deriv u₁) t - deriv (deriv u₂) t :=
        (hddu1.hasDerivAt.sub hddu2.hasDerivAt).deriv
      have hdiff_f : 0 ≤ f (u₁ t) - f (u₂ t) :=
        sub_nonneg.mpr (hf_mono (hr₂ t ⟨ht.1.le, ht.2.le⟩) (hr₁ t ⟨ht.1.le, ht.2.le⟩)
          (by linarith [hdt]))
      refine ⟨hd'd, ?_⟩
      change 0 ≤ deriv d' t + 2 / t * (deriv u₁ t - deriv u₂ t)
      rw [hderiv_sub]
      linarith
    have hd := nonpos_of_radial_subsolution_with hα hβ (hb₁.1.sub hb₂.1) (hb₁.2.1.sub hb₂.2.1)
      hd'_eq (by
        change α * (u₁ 1 - u₂ 1) + β * (deriv u₁ 1 - deriv u₂ 1) ≤ 0
        linarith [hb₁.2.2.2.1, hb₂.2.2.2.1]) hd_sub x hx
    exact sub_nonpos.mp hd
  refine ⟨⟨u, hu_c2, hu_bvp, hu_mono, fun x hx ↦ ⟨hu_pos x hx, hu_le1 x hx⟩⟩, ?_⟩
  intro u₁ u₂ hb₁ hb₂ hr₁ hr₂ x hx
  exact le_antisymm (hle_sol u₁ u₂ hb₁ hb₂ hr₁ hr₂ x hx) (hle_sol u₂ u₁ hb₂ hb₁ hr₂ hr₁ x hx)

/-- **Chawla–Shivakumar existence and uniqueness theorem ($m = 2$, $M < \pi^2$)**: if $f$ is
continuous on $[0, 1] \times \mathbb{R}$, differentiable in $u$ on $[0, 1] \times \mathbb{R}$, and
satisfies $-f_u(x, u) \le M$ everywhere on $[0, 1] \times \mathbb{R}$ for some $M < \pi^2$, then
the singular spherical Dirichlet BVP $u'' + \frac{2}{x} u' = f(x, u)$, $u'(0) = 0$, $u(1) = \gamma$
possesses a unique solution on $[0, 1]$ (which is $C^2(\mathbb{R})$). -/
theorem existsUnique_chawla_shivakumar_m2 {M γ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1 ×ˢ univ))
    (hf_diff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, DifferentiableAt ℝ (fun u : ℝ ↦ f (x, u)) y)
    (hM_lt : M < Real.pi ^ 2)
    (hM_bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, -deriv (fun u : ℝ ↦ f (x, u)) y ≤ M) :
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ IsScalarLaneEmdenBVPSol 2 1 0 γ f u) ∧
      ∀ u₁ u₂ : ℝ → ℝ,
        IsScalarLaneEmdenBVPSol 2 1 0 γ f u₁ →
        IsScalarLaneEmdenBVPSol 2 1 0 γ f u₂ →
        EqOn u₁ u₂ (Icc 0 1) := by
  let Mpos : ℝ := max M 0
  have hMpos_nn : 0 ≤ Mpos := le_max_right M 0
  have hMpos_lt : Mpos < Real.pi ^ 2 := max_lt hM_lt (sq_pos_of_pos Real.pi_pos)
  let σ : ℝ := Real.sqrt Mpos
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg Mpos
  have hσ_sq : σ ^ 2 = Mpos := Real.sq_sqrt hMpos_nn
  have hσ_lt_pi : σ < Real.pi := by
    have h1 : σ ^ 2 < Real.pi ^ 2 := by rw [hσ_sq]; exact hMpos_lt
    nlinarith [Real.pi_pos]
  let σhi : ℝ := (σ + Real.pi) / 2
  have hσ_lt_hi : σ < σhi := by dsimp [σhi]; linarith
  have hhi_lt_pi : σhi < Real.pi := by dsimp [σhi]; linarith
  have hσhi_pos : 0 < σhi := hσ_nn.trans_lt hσ_lt_hi
  let Mhi : ℝ := σhi ^ 2
  have hMpos_lt_hi : Mpos < Mhi := hσ_sq ▸ sq_lt_sq' (by linarith) hσ_lt_hi
  have hgap_pos : 0 < Mhi - Mpos := sub_pos.mpr hMpos_lt_hi
  let ψ : ℝ → ℝ := fun x ↦ Real.sinc (σhi * x)
  have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_sinc.comp (contDiff_const.mul contDiff_id)
  have hψ_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < ψ x := by
    intro x hx
    apply Real.sinc_pos
    rw [abs_of_nonneg (mul_nonneg hσhi_pos.le hx.1)]
    calc σhi * x ≤ σhi * 1 := mul_le_mul_of_nonneg_left hx.2 hσhi_pos.le
      _ < Real.pi := by linarith
  have hψ_ode (x : ℝ) (hx : x ≠ 0) :
      deriv (deriv ψ) x + 2 / x * deriv ψ x = -Mhi * ψ x := by
    have hsemi := laneEmdenPolyOne_exact.2.2.2.1 (σhi * x)
    have hmul_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ σhi * s) σhi t := by
      simpa using (hasDerivAt_id t).const_mul σhi
    have hd1 : deriv ψ x = σhi * deriv Real.sinc (σhi * x) := by
      have hc := (contDiff_sinc.differentiable (by simp) (σhi * x)).hasDerivAt.comp x (hmul_d x)
      have heq : ψ = Real.sinc ∘ fun s ↦ σhi * s := rfl
      rw [heq, hc.deriv]; ring
    have hd1_fun : deriv ψ = fun t ↦ σhi * deriv Real.sinc (σhi * t) := funext fun t ↦ by
      have hc := (contDiff_sinc.differentiable (by simp) (σhi * t)).hasDerivAt.comp t (hmul_d t)
      have heq : ψ = Real.sinc ∘ fun s ↦ σhi * s := rfl
      rw [heq, hc.deriv]; ring
    have hd2 : deriv (deriv ψ) x = σhi ^ 2 * deriv (deriv Real.sinc) (σhi * x) := by
      rw [hd1_fun]
      have h := (((contDiff_sinc.iterate_deriv 1).differentiable (by simp)
        (σhi * x)).hasDerivAt.comp x (hmul_d x)).const_mul σhi
      have hsub : (fun y ↦ σhi * deriv Real.sinc (σhi * y)) =
          fun y ↦ σhi * (deriv^[1] Real.sinc ∘ fun z ↦ σhi * z) y := rfl
      have hsinc1 : deriv^[1] Real.sinc = deriv Real.sinc := rfl
      rw [hsub, h.deriv, hsinc1]; ring
    rw [hd1, hd2]
    apply mul_left_cancel₀ (mul_ne_zero hσhi_pos.ne' hx)
    calc (σhi * x) * (σhi ^ 2 * deriv (deriv Real.sinc) (σhi * x) +
            2 / x * (σhi * deriv Real.sinc (σhi * x)))
        = σhi ^ 2 * ((σhi * x) * deriv (deriv Real.sinc) (σhi * x) +
            2 * deriv Real.sinc (σhi * x)) := by field_simp [hx]
      _ = σhi ^ 2 * (-(σhi * x) * Real.sinc (σhi * x)) := by rw [hsemi]
      _ = (σhi * x) * (-Mhi * ψ x) := by dsimp [ψ, Mhi]; ring
  obtain ⟨cₘ, hcm, hcm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    hψ_sm.continuous.continuousOn
  let c₀ : ℝ := ψ cₘ
  have hc₀_pos : 0 < c₀ := hψ_pos cₘ hcm
  have hψ_ge (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : c₀ ≤ ψ x := hcm_min hx
  obtain ⟨cₘ', -, hcm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    hψ_sm.continuous.continuousOn
  let C₁ : ℝ := ψ cₘ'
  have hψ_le (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ψ x ≤ C₁ := hcm_max hx
  have hC₁_pos : 0 < C₁ := hc₀_pos.trans_le (hψ_le cₘ hcm)
  have hlinear_bound : ∀ d d' : ℝ → ℝ, ∀ F₀ : ℝ, 0 ≤ F₀ →
      ContinuousOn d (Icc 0 1) → ContinuousOn d' (Icc 0 1) → d 1 ≤ 0 →
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t → HasDerivAt d (d' t) t) →
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < d x →
        DifferentiableAt ℝ d' x ∧ -Mpos * d x - F₀ ≤ deriv d' x + 2 / x * d' x) →
      ∀ x ∈ Icc (0 : ℝ) 1, d x ≤ C₁ * (F₀ / ((Mhi - Mpos) * c₀)) := by
    intro d d' F₀ hF₀_nn hd_cont hd'_cont hd1_le hd'_eq hd_sub x hx
    let K : ℝ := F₀ / ((Mhi - Mpos) * c₀)
    have hK_nn : 0 ≤ K := by positivity
    let q : ℝ → ℝ := fun t ↦ d t / ψ t - K
    let q' : ℝ → ℝ := fun t ↦ (d' t * ψ t - d t * deriv ψ t) / (ψ t) ^ 2
    have hψ_ne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ t ≠ 0 := (hψ_pos t ht).ne'
    have hq_cont : ContinuousOn q (Icc 0 1) :=
      (hd_cont.div hψ_sm.continuous.continuousOn hψ_ne).sub continuousOn_const
    have hq'_cont : ContinuousOn q' (Icc 0 1) :=
      ((hd'_cont.mul hψ_sm.continuous.continuousOn).sub
        (hd_cont.mul (hψ_sm.iterate_deriv 1).continuous.continuousOn)).div
        ((hψ_sm.continuous.pow 2).continuousOn) fun t ht ↦ pow_ne_zero 2 (hψ_ne t ht)
    have hq_end : 1 * q 1 + 0 * q' 1 ≤ 0 := by
      have hq1_le : d 1 / ψ 1 - K ≤ 0 :=
        sub_nonpos.mpr
          ((div_nonpos_of_nonpos_of_nonneg hd1_le (hψ_pos 1 ⟨zero_le_one, le_rfl⟩).le).trans hK_nn)
      simpa [q] using hq1_le
    have hq'_eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hqt : 0 < q t) :
        HasDerivAt q (q' t) t := by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hdt : 0 < d t := by
        have h1 : 0 < d t / ψ t := hK_nn.trans_lt (sub_pos.mp hqt)
        exact ((div_pos_iff.mp h1).resolve_right (fun hc ↦ (hψ_pos t ht_Icc).not_gt hc.2)).1
      have hd_at := hd'_eq t ht hdt
      have hψ_at := (hψ_sm.differentiable (by simp) t).hasDerivAt
      simpa [q, q'] using (hd_at.div hψ_at (hψ_ne t ht_Icc)).sub_const K
    have hq_sub (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (hqt : 0 < q t) :
        ∃ qp ≥ 0, HasDerivAt (fun s ↦ s ^ 2 * (ψ s) ^ 2 * q' s) qp t := by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hdt : 0 < d t := by
        have h1 : 0 < d t / ψ t := hK_nn.trans_lt (sub_pos.mp hqt)
        exact ((div_pos_iff.mp h1).resolve_right (fun hc ↦ (hψ_pos t ht_Icc).not_gt hc.2)).1
      obtain ⟨hd'd, hineq⟩ := hd_sub t ht hdt
      have hd_at := hd'_eq t ht hdt
      have hψ_at := (hψ_sm.differentiable (by simp) t).hasDerivAt
      have hdψ_at := ((hψ_sm.iterate_deriv 1).differentiable (by simp) t).hasDerivAt
      have hdt_ne : t ≠ 0 := ht.1.ne'
      have hev : (fun s ↦ s ^ 2 * (ψ s) ^ 2 * q' s) =ᶠ[𝓝 t]
          fun s ↦ s ^ 2 * (d' s * ψ s - d s * deriv ψ s) := by
        filter_upwards [(hψ_sm.continuous.continuousAt (x := t)).eventually_ne
          (hψ_ne t ht_Icc)] with s hψs
        dsimp [q']; field_simp [hψs]
      have hnum_d : HasDerivAt (fun s ↦ s ^ 2 * (d' s * ψ s - d s * deriv ψ s))
          (2 * t * (d' t * ψ t - d t * deriv ψ t) +
            t ^ 2 * ((deriv d' t * ψ t + d' t * deriv ψ t) -
              (d' t * deriv ψ t + d t * deriv (deriv ψ) t))) t :=
        ((hasDerivAt_pow 2 t).congr_deriv (by ring)).mul
          ((hd'd.hasDerivAt.mul hψ_at).sub (hd_at.mul hdψ_at))
      let qp : ℝ := t ^ 2 * ψ t * ((deriv d' t + 2 / t * d' t) + Mhi * d t)
      have hqp_eq : 2 * t * (d' t * ψ t - d t * deriv ψ t) +
            t ^ 2 * ((deriv d' t * ψ t + d' t * deriv ψ t) -
              (d' t * deriv ψ t + d t * deriv (deriv ψ) t)) = qp := by
        have hode := hψ_ode t hdt_ne
        have hddψ : deriv (deriv ψ) t = -Mhi * ψ t - 2 / t * deriv ψ t := by linarith
        rw [hddψ]; dsimp [qp]; field_simp [hdt_ne]; ring
      have hqp_nn : 0 ≤ qp := by
        have hdt_ge : K * ψ t ≤ d t := by
          have hk : K < d t / ψ t := sub_pos.mp hqt
          exact (le_div_iff₀ (hψ_pos t ht_Icc)).mp hk.le
        have hgap_ge : F₀ ≤ (Mhi - Mpos) * d t := by
          calc F₀ = ((Mhi - Mpos) * c₀) * K := by
                dsimp [K]; field_simp [hgap_pos.ne', hc₀_pos.ne']
            _ ≤ ((Mhi - Mpos) * ψ t) * K :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hψ_ge t ht_Icc) hgap_pos.le) hK_nn
            _ = (Mhi - Mpos) * (K * ψ t) := by ring
            _ ≤ (Mhi - Mpos) * d t := mul_le_mul_of_nonneg_left hdt_ge hgap_pos.le
        have hfac_nn : 0 ≤ (deriv d' t + 2 / t * d' t) + Mhi * d t := by linarith
        exact mul_nonneg (mul_nonneg (sq_nonneg t) (hψ_pos t ht_Icc).le) hfac_nn
      exact ⟨qp, hqp_nn, (hnum_d.congr_deriv hqp_eq).congr_of_eventuallyEq hev⟩
    have hq_nonpos := nonpos_of_radial_subsolution_weighted (w := fun s ↦ (ψ s) ^ 2)
      zero_lt_one le_rfl hq_cont hq'_cont ((hψ_sm.continuous.pow 2).continuousOn)
      (fun t ht ↦ sq_pos_of_pos (hψ_pos t ht)) hq'_eq hq_end hq_sub x hx
    have hdx_le : d x ≤ K * ψ x := (div_le_iff₀ (hψ_pos x hx)).mp (sub_nonpos.mp hq_nonpos)
    calc d x ≤ K * ψ x := hdx_le
      _ ≤ K * C₁ := mul_le_mul_of_nonneg_left (hψ_le x hx) hK_nn
      _ = C₁ * (F₀ / ((Mhi - Mpos) * c₀)) := by ring
  have huniq : ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 1 0 γ f u₁ →
      IsScalarLaneEmdenBVPSol 2 1 0 γ f u₂ →
      EqOn u₁ u₂ (Icc 0 1) := by
    have hle : ∀ u₁ u₂ : ℝ → ℝ,
        IsScalarLaneEmdenBVPSol 2 1 0 γ f u₁ →
        IsScalarLaneEmdenBVPSol 2 1 0 γ f u₂ →
        ∀ x ∈ Icc (0 : ℝ) 1, u₁ x ≤ u₂ x := by
      intro u₁ u₂ hb₁ hb₂ x hx
      let d : ℝ → ℝ := fun t ↦ u₁ t - u₂ t
      let d' : ℝ → ℝ := fun t ↦ deriv u₁ t - deriv u₂ t
      have hd1 : d 1 ≤ 0 := by dsimp [d]; linarith [hb₁.2.2.2.1, hb₂.2.2.2.1]
      have hd'_eq : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t → HasDerivAt d (d' t) t := fun t ht _ ↦
        (hb₁.2.2.2.2 t ⟨ht.1, ht.2.le⟩).1.hasDerivAt.sub
          (hb₂.2.2.2.2 t ⟨ht.1, ht.2.le⟩).1.hasDerivAt
      have hd_sub : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < d t →
          DifferentiableAt ℝ d' t ∧ -Mpos * d t - 0 ≤ deriv d' t + 2 / t * d' t := by
        intro t ht hdt
        obtain ⟨_, hddu1, hode1⟩ := hb₁.2.2.2.2 t ⟨ht.1, ht.2.le⟩
        obtain ⟨_, hddu2, hode2⟩ := hb₂.2.2.2.2 t ⟨ht.1, ht.2.le⟩
        have htu : u₂ t < u₁ t := sub_pos.mp hdt
        obtain ⟨c, _, hsl⟩ := exists_deriv_eq_slope (fun y ↦ f (t, y)) htu
          (fun y _ ↦ (hf_diff t ⟨ht.1.le, ht.2.le⟩ y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (hf_diff t ⟨ht.1.le, ht.2.le⟩ y).differentiableWithinAt)
        have hm_le : -M * (u₁ t - u₂ t) ≤ f (t, u₁ t) - f (t, u₂ t) := by
          have hc_b := hM_bound t ⟨ht.1.le, ht.2.le⟩ c
          have hm1 : -M ≤ (f (t, u₁ t) - f (t, u₂ t)) / (u₁ t - u₂ t) := by
            rw [← hsl]; linarith
          calc -M * (u₁ t - u₂ t)
              ≤ ((f (t, u₁ t) - f (t, u₂ t)) / (u₁ t - u₂ t)) * (u₁ t - u₂ t) :=
                mul_le_mul_of_nonneg_right hm1 hdt.le
            _ = f (t, u₁ t) - f (t, u₂ t) := div_mul_cancel₀ _ hdt.ne'
        have hm_pos : -Mpos * d t ≤ f (t, u₁ t) - f (t, u₂ t) :=
          (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left M 0)) hdt.le).trans hm_le
        have hderiv_sub : deriv d' t = deriv (deriv u₁) t - deriv (deriv u₂) t :=
          (hddu1.hasDerivAt.sub hddu2.hasDerivAt).deriv
        refine ⟨hddu1.sub hddu2, ?_⟩
        dsimp only [d']
        rw [hderiv_sub]
        linarith
      have hres := hlinear_bound d d' 0 le_rfl (hb₁.1.sub hb₂.1) (hb₁.2.1.sub hb₂.2.1)
        hd1 hd'_eq hd_sub x hx
      simp only [zero_div, mul_zero] at hres
      exact sub_nonpos.mp hres
    intro u₁ u₂ hb₁ hb₂ x hx
    exact le_antisymm (hle u₁ u₂ hb₁ hb₂ x hx) (hle u₂ u₁ hb₂ hb₁ x hx)
  obtain ⟨Mγ, hMγ⟩ :=
    (isCompact_Icc.image_of_continuousOn
      ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, trivial⟩).norm)).bddAbove
  let F₀ : ℝ := max Mγ 0
  have hF₀_nn : 0 ≤ F₀ := le_max_right Mγ 0
  let R_ap : ℝ := C₁ * (F₀ / ((Mhi - Mpos) * c₀))
  have hR_ap : 0 ≤ R_ap := by positivity
  obtain ⟨u, hu_c2, hu_bvp⟩ := exists_radialLaneEmdenBVP_of_apriori (α := 1) (β := 0) (γ := γ)
    (R := R_ap) zero_lt_one hR_ap hf_cont fun θ hθ w hw_c2 _ hw_bc hw_ode x hx ↦ by
      have hw1 : w 1 = 0 := by linarith
      have hw1_cont : Continuous (deriv w) := hw_c2.continuous_deriv (by norm_num)
      have hw1_diff (t : ℝ) : DifferentiableAt ℝ (deriv w) t := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hw_c2
        exact hw_c2.2.2.differentiable (by simp) t
      have hfγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f (t, γ)| ≤ F₀ := by
        have hm : ‖f (t, γ)‖ ≤ Mγ := hMγ ⟨t, ht, rfl⟩
        rw [Real.norm_eq_abs] at hm
        exact hm.trans (le_max_left Mγ 0)
      have hup : w x ≤ R_ap := by
        refine hlinear_bound w (deriv w) F₀ hF₀_nn hw_c2.continuous.continuousOn
          hw1_cont.continuousOn hw1.le
          (fun t _ _ ↦ (hw_c2.differentiable (by simp) t).hasDerivAt)
          (fun t ht hwt ↦ ?_) x hx
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        obtain ⟨c, _, hsl⟩ := exists_deriv_eq_slope (fun z ↦ f (t, z)) (by linarith : γ < γ + w t)
          (fun z _ ↦ (hf_diff t ht_Icc z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hf_diff t ht_Icc z).differentiableWithinAt)
        have hslope_le : -Mpos * w t ≤ f (t, γ + w t) - f (t, γ) := by
          have hc_b := hM_bound t ht_Icc c
          have h1 : -Mpos ≤ (f (t, γ + w t) - f (t, γ)) / w t := by
            have hsub : γ + w t - γ = w t := by ring
            calc -Mpos ≤ -M := neg_le_neg (le_max_left M 0)
              _ ≤ deriv (fun z ↦ f (t, z)) c := by linarith
              _ = (f (t, γ + w t) - f (t, γ)) / w t := by rw [hsl, hsub]
          calc -Mpos * w t ≤ ((f (t, γ + w t) - f (t, γ)) / w t) * w t :=
                mul_le_mul_of_nonneg_right h1 hwt.le
            _ = f (t, γ + w t) - f (t, γ) := div_mul_cancel₀ _ hwt.ne'
        have hθ_f : -Mpos * w t - F₀ ≤ θ * f (t, γ + w t) := by
          have hfγ_l := (abs_le.mp (hfγ t ht_Icc)).1
          have hbase : -Mpos * w t - F₀ ≤ f (t, γ + w t) := by linarith
          have hrem : 0 ≤ (1 - θ) * (Mpos * w t + F₀) :=
            mul_nonneg (by linarith [hθ.2]) (add_nonneg (mul_nonneg hMpos_nn hwt.le) hF₀_nn)
          nlinarith [mul_le_mul_of_nonneg_left hbase hθ.1]
        refine ⟨hw1_diff t, ?_⟩
        rw [hw_ode t ⟨ht.1, ht.2.le⟩]
        simpa using hθ_f
      have hlo : -w x ≤ R_ap := by
        refine hlinear_bound (fun t ↦ -w t) (fun t ↦ -deriv w t) F₀ hF₀_nn
          hw_c2.continuous.neg.continuousOn hw1_cont.neg.continuousOn
          (by linarith)
          (fun t _ _ ↦ (hw_c2.differentiable (by simp) t).hasDerivAt.neg)
          (fun t ht hwt ↦ ?_) x hx
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        have hwt_neg : w t < 0 := neg_pos.mp hwt
        obtain ⟨c, _, hsl⟩ := exists_deriv_eq_slope (fun z ↦ f (t, z)) (by linarith : γ + w t < γ)
          (fun z _ ↦ (hf_diff t ht_Icc z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hf_diff t ht_Icc z).differentiableWithinAt)
        have hslope_le : f (t, γ + w t) - f (t, γ) ≤ -Mpos * w t := by
          have hc_b := hM_bound t ht_Icc c
          have h1 : -Mpos ≤ (f (t, γ) - f (t, γ + w t)) / (-w t) := by
            have hsub : γ - (γ + w t) = -w t := by ring
            calc -Mpos ≤ -M := neg_le_neg (le_max_left M 0)
              _ ≤ deriv (fun z ↦ f (t, z)) c := by linarith
              _ = (f (t, γ) - f (t, γ + w t)) / (-w t) := by rw [hsl, hsub]
          have h2 : -Mpos * (-w t) ≤ f (t, γ) - f (t, γ + w t) := by
            calc -Mpos * (-w t) ≤ ((f (t, γ) - f (t, γ + w t)) / (-w t)) * (-w t) :=
                  mul_le_mul_of_nonneg_right h1 hwt.le
              _ = f (t, γ) - f (t, γ + w t) := div_mul_cancel₀ _ hwt.ne'
          linarith
        have hθ_f : -Mpos * (-w t) - F₀ ≤ -(θ * f (t, γ + w t)) := by
          have hfγ_u := (abs_le.mp (hfγ t ht_Icc)).2
          have hbase : f (t, γ + w t) ≤ -Mpos * w t + F₀ := by linarith
          have hrem : 0 ≤ (1 - θ) * (Mpos * (-w t) + F₀) :=
            mul_nonneg (by linarith [hθ.2]) (add_nonneg (mul_nonneg hMpos_nn hwt.le) hF₀_nn)
          nlinarith [mul_le_mul_of_nonneg_left hbase hθ.1]
        have heq_d : deriv (fun s ↦ -deriv w s) t = -deriv (deriv w) t :=
          (hw1_diff t).hasDerivAt.neg.deriv
        refine ⟨(hw1_diff t).neg, ?_⟩
        rw [heq_d, show -deriv (deriv w) t + 2 / t * -deriv w t =
          -(deriv (deriv w) t + 2 / t * deriv w t) by ring, hw_ode t ⟨ht.1, ht.2.le⟩]
        simpa using hθ_f
      exact abs_le.mpr ⟨by linarith, hup⟩
  exact ⟨⟨u, hu_c2, hu_bvp⟩, huniq⟩

end Papers.arxiv_2301_01041
