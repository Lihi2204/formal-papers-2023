module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
public import Papers.arxiv_2310_12413.GaugeLyz

import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
import PaperLib.Geometry.Convex.LpProjectionBody.Polytope
import PaperLib.Geometry.Convex.LpProjectionBody.Probabilistic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Property 4.2, Linear-Gauge LYZ Ellipsoids, and Corollary 4.2

This module completes Section 4 (`\label{Sec.4}`, `L573--630`) of Zengle Zhang and Jiazu Zhou,
*An affine isoperimetric inequality for log-concave functions* (`arXiv:2310.12413`), together with
the linear-gauge LYZ calculation used in Section 5 (`L870--898`):

- **BV coarea for $\nabla \|y\|_K$**: reduced-boundary outer normal identification
  (`outerNormal_eq_normalize_gradient_gauge`), boundary Rademacher differentiability
  (`ae_differentiableAt_gauge_variationMeasure`), and master radial-gradient coarea formula
  (`lintegral_inner_gradient_gauge_sq_mul_exp`).
- **Property 4.2 (`\label{Property.|x|K}`, `L574--620`)**: for every $K \in \mathcal{K}_o^n$ and
  $f(x) = e^{-\|x\|_K^2 / 2}$, $\Gamma_{-2} f(x) = e^{-\|x\|_{\Gamma_{-2} K}^2 / 2}$
  (`functionalLyzEllipsoid_exp_neg_half_gauge_sq`).
- **Linear-gauge LYZ formula (`L870--898`)**: for $f(x) = e^{-\|x\|_K + c_0}$ ($c_0 > 0$),
  $-\log \Gamma_{-2} f(x) = \frac{n}{8 c_0^2} \|x\|_{\Gamma_{-2} K}^2$ (`lyzExponent_gauge_sub`)
  and $J(\Gamma_{-2}(e^{-\|x\|_K + 1})) = (8/n)^{n/2} \Gamma(n/2 + 1) |\Gamma_{-2} K|$
  (`totalMass_functionalLyzEllipsoid_gauge_sub_one`).
- **Corollary 4.2 (`L624--629`)**: $\Gamma_{-2} B^n = B^n$ (`lyzEllipsoidBody_unitBall`) and
  $\Gamma_{-2} \gamma_n = \gamma_n$ (`functionalLyzEllipsoid_gaussian`).

## Main declarations

- `Papers.arxiv_2310_12413.lyzExponent_half_gauge_sq`,
  `Papers.arxiv_2310_12413.functionalLyzEllipsoid_exp_neg_half_gauge_sq`
- `Papers.arxiv_2310_12413.lyzExponent_gauge_sub`,
  `Papers.arxiv_2310_12413.totalMass_functionalLyzEllipsoid_gauge_sub_one`
- `Papers.arxiv_2310_12413.lyzEllipsoidBody_unitBall`,
  `Papers.arxiv_2310_12413.functionalLyzEllipsoid_gaussian`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 4 (`L573--630`) and
Section 5 (`L870--898`):

- `\label{Property.|x|K}` (`L574--620`): `lyzExponent_half_gauge_sq`,
  `functionalLyzEllipsoid_exp_neg_half_gauge_sq`.
- Corollary 4.2 (`L624--629`): `lyzEllipsoidBody_unitBall`, `functionalLyzEllipsoid_gaussian`.
- Section 5 (`L870--898`): `lyzExponent_gauge_sub`,
  `totalMass_functionalLyzEllipsoid_gauge_sub_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Pointwise RealInnerProductSpace
  symmDiff Topology

/-! ### 1. BV coarea for $\nabla \|y\|_K$ -/

/-- At every reduced-boundary point $x \in \partial^* K$ ($n \ge 2$) where `gauge K` is
differentiable, the BV outer unit normal equals $\nabla \|x\|_K / \|\nabla \|x\|_K\|$. -/
private lemma outerNormal_eq_normalize_gradient_gauge {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (K : Set _))
    (hd : DifferentiableAt ℝ (gauge (K : Set _)) x) :
    TauCeti.outerNormal volume ⊤ (K : Set _) x =
      ‖gradient (gauge (K : Set _)) x‖⁻¹ • gradient (gauge (K : Set _)) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let g := gauge (K : Set E)
  have hfront : x ∈ frontier (K : Set E) := by
    simpa using TauCeti.reducedBoundary_subset_frontier hx
  have hxK : x ∈ (K : Set E) := by
    have h1 := hfront.1; rwa [K.isClosed.closure_eq] at h1
  have hx_ne : x ≠ 0 := fun h0 ↦ hfront.2 (h0 ▸ hK)
  have hg1 : g x = 1 := by
    refine le_antisymm
      ((ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr (by simpa [one_smul] using hxK)) ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {y : E | g y < 1} :=
      isOpen_lt (continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1)
        continuous_const
    have hsub : {y : E | g y < 1} ⊆ (K : Set E) := fun y hy ↦ by
      have hm := (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mp (le_of_lt hy)
      rwa [one_smul] at hm
    exact hfront.2 (interior_maximal hsub hopen hlt)
  have hg_props := gradient_gauge_properties K hK hx_ne hd
  have hg_ne : gradient g x ≠ 0 := by
    intro h0
    have h1 := hg_props.2.1
    rw [h0, K.innerSupportFun_eq_supportFun_toDual, map_zero] at h1
    have h00 := K.supportFun_smul_of_nonneg (0 : _) le_rfl
    simp only [zero_smul, zero_mul] at h00
    linarith
  have hgnorm_pos : 0 < ‖gradient g x‖ := norm_pos_iff.mpr hg_ne
  set w : E := ‖gradient g x‖⁻¹ • gradient g x
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgnorm_pos.le),
      inv_mul_cancel₀ hgnorm_pos.ne']
  set ν := TauCeti.outerNormal volume ⊤ (K : Set E) x
  have hν_norm : ‖ν‖ = 1 := TauCeti.norm_outerNormal hx
  by_contra hne
  have hlt_inner : ⟪w, ν⟫ < 1 := by
    by_contra hge; push Not at hge
    have hcs : ⟪w, ν⟫ ≤ 1 := by
      calc ⟪w, ν⟫ ≤ |⟪w, ν⟫| := le_abs_self _
        _ ≤ ‖w‖ * ‖ν‖ := abs_real_inner_le_norm w ν
        _ = 1 := by rw [hw_norm, hν_norm, mul_one]
    have hnorm_sub : ‖ν - w‖ ^ 2 = 0 := by
      rw [norm_sub_pow_two_real, hν_norm, hw_norm, real_inner_comm w ν, le_antisymm hcs hge]; ring
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub)))
  let y₀ : E := ((1 : ℝ) / 2) • (w - ν)
  have hy₀_ν : ⟪y₀, ν⟫ < 0 := by
    simp only [y₀, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hν_norm,
      one_pow]; linarith
  have hy₀_w : 0 < ⟪y₀, w⟫ := by
    simp only [y₀, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hw_norm,
      one_pow]; rw [real_inner_comm w ν]; linarith
  have hy₀_ball : y₀ ∈ Metric.ball (0 : E) 2 := by
    rw [mem_ball_zero_iff]
    calc ‖y₀‖ = (1 / 2 : ℝ) * ‖w - ν‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (‖w‖ + ‖ν‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le w ν) (by positivity)
      _ < 2 := by rw [hw_norm, hν_norm]; norm_num
  have hpos : (0 : ℝ≥0∞) < (volume : Measure E)
      ({y | ⟪y, ν⟫ < 0 ∧ 0 < ⟪y, w⟫} ∩ Metric.closedBall 0 2) := by
    have hopen : IsOpen ({y : E | ⟪y, ν⟫ < 0} ∩ ({y | 0 < ⟪y, w⟫} ∩ Metric.ball 0 2)) :=
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
          Metric.isOpen_ball)
    refine (hopen.measure_pos volume ⟨y₀, hy₀_ν, hy₀_w, hy₀_ball⟩).trans_le
      (measure_mono fun y hy ↦ ⟨⟨hy.1, hy.2.1⟩, Metric.ball_subset_closedBall hy.2.2⟩)
  have hsupp_half : ∀ r : ℝ, 0 < r → ∀ y : E, x + r • y ∈ (K : Set E) → ⟪y, w⟫ ≤ 0 := by
    intro r hr y hy
    have hcurve : HasDerivAt (fun s : ℝ ↦ x + s • (r • y)) (r • y) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r • y)).const_add x
    have hd_line : HasDerivAt (fun s : ℝ ↦ g (x + s • (r • y)))
        ⟪gradient g x, r • y⟫ (0 : ℝ) := by
      have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (r • y)) := by
        simpa using hd.hasFDerivAt
      have hc := hf.comp_hasDerivAt (0 : ℝ) hcurve
      rwa [← inner_gradient_left] at hc
    have hslope : ∀ s : ℝ, 0 < s → s ≤ 1 → (g (x + s • (r • y)) - g x) / s ≤ 0 := by
      intro s hs hs1
      have hmem_s : x + s • (r • y) ∈ (K : Set E) := by
        have hcomb : x + s • (r • y) = (1 - s) • x + s • (x + r • y) := by module
        rw [hcomb]
        exact K.convex hxK hy (sub_nonneg.mpr hs1) hs.le (by ring)
      have hle1 : g (x + s • (r • y)) ≤ 1 :=
        (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr (by simpa [one_smul] using hmem_s)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg1]) hs.le
    have hderiv_le : ⟪gradient g x, r • y⟫ ≤ 0 := by
      have hsub_nhds : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun s hs ↦ hs.1
      have htend := hd_line.tendsto_slope_zero_right.mono_left (nhdsWithin_mono 0 hsub_nhds)
      have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioo zero_ne_one])
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [smul_eq_mul, div_eq_inv_mul] using hslope s hs.1 hs.2.le
    rw [real_inner_smul_right, real_inner_comm] at hderiv_le
    simpa [w, real_inner_smul_right] using mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hgnorm_pos.le) (nonpos_of_mul_nonpos_right hderiv_le hr)
  have hfinrank : 2 ≤ finrank ℝ E := by rwa [finrank_euclideanSpace_fin]
  have hblow := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    hfinrank hx (isCompact_closedBall (0 : E) 2)
  refine not_le_of_gt hpos (ge_of_tendsto hblow ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact measure_mono fun y ⟨⟨hyν, hyw⟩, hyB⟩ ↦
    ⟨Or.inr ⟨hyν, fun hmem ↦ not_le_of_gt hyw (hsupp_half r hr y hmem)⟩, hyB⟩

private lemma indicator_lt_exp_neg_gauge_ae_eq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ({y : EuclideanSpace ℝ (Fin n) | t < Real.exp (-gauge (K : Set _) y)}.indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
      (((-Real.log t) • K : ConvexBody _) : Set _).indicator 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [Opens.coe_top, Measure.restrict_univ]
  set r : ℝ := -Real.log t
  have hr_pos : 0 < r := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hlt_eq : {y : E | t < Real.exp (-gauge (K : Set E) y)} =
      {y : E | gauge (K : Set E) y < r} := by
    ext y
    change t < Real.exp (-gauge (K : Set E) y) ↔ gauge (K : Set E) y < -Real.log t
    rw [← Real.log_lt_iff_lt_exp ht.1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsmul_eq : (((r • K : ConvexBody E) : Set E)) = {y : E | gauge (K : Set E) y ≤ r} := by
    rw [ConvexBody.coe_smul]
    ext y; exact (ConvexBody.gauge_le_iff_mem_smul hK hr_pos).symm
  have hdiff_sub : ({y : E | t < Real.exp (-gauge (K : Set E) y)} ∆
      ((r • K : ConvexBody E) : Set E)) ⊆ frontier ((r • K : ConvexBody E) : Set E) := by
    intro y hy
    rw [hlt_eq, hsmul_eq] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (show gauge (K : Set E) y ≤ r from le_of_lt h1) h2
    · have heq_r : gauge (K : Set E) y = r := le_antisymm h1 (not_lt.mp h2)
      refine ⟨subset_closure (by rwa [hsmul_eq]), fun hint ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hy_ne : y ≠ 0 := by intro h0; simp [h0] at heq_r; linarith
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let z : E := (1 + δ / (2 * ‖y‖)) • y
      have hz_ball : z ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, dist_eq_norm, show z - y = (δ / (2 * ‖y‖)) • y by dsimp [z]; module,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp [hy_pos.ne']
        linarith
      have hz_mem := hball hz_ball
      rw [hsmul_eq, mem_ofPred_eq] at hz_mem
      have hc_gt1 : 1 < 1 + δ / (2 * ‖y‖) := lt_add_of_pos_right 1 (by positivity)
      have hgz : gauge (K : Set E) z = (1 + δ / (2 * ‖y‖)) * r := by
        dsimp [z]
        rw [gauge_smul_of_nonneg (zero_lt_one.trans hc_gt1).le, smul_eq_mul, heq_r]
      linarith [lt_mul_of_one_lt_left hr_pos hc_gt1]
  have hnull : volume ({y : E | t < Real.exp (-gauge (K : Set E) y)} ∆
      ((r • K : ConvexBody E) : Set E)) = 0 :=
    measure_mono_null hdiff_sub ((r • K : ConvexBody E).convex.addHaar_frontier volume)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  by_cases h1 : y ∈ {z : E | t < Real.exp (-gauge (K : Set E) z)}
  · have h2 : y ∈ ((r • K : ConvexBody E) : Set E) := by
      by_contra hnot; exact hy (Or.inl ⟨h1, hnot⟩)
    rw [indicator_of_mem h1, indicator_of_mem h2]
  · have h2 : y ∉ ((r • K : ConvexBody E) : Set E) := fun hmem ↦ hy (Or.inr ⟨hmem, h1⟩)
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

private lemma hasWeakFDerivOn_exp_neg_gauge {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gauge (K : Set _) y))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gauge (K : Set _) y))) := by
  obtain ⟨L_g, hLip_g⟩ := (convexOn_and_lipschitz_gauge K hK).2
  have hLip_exp : LipschitzWith L_g (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-gauge (K : Set _) y)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hexp_lip : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
      intro a b ha hb
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm, abs_sub_comm a b]
        exact this b a hb ha (le_of_not_ge hab)
      have hge : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
      rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hprod : Real.exp (-a) - Real.exp (-b) =
          Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have h1_le : 1 - Real.exp (-(b - a)) ≤ b - a := by
        linarith [Real.add_one_le_exp (-(b - a))]
      have hea_le1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
      rw [hprod]
      calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
          ≤ 1 * (b - a) := mul_le_mul hea_le1 h1_le (sub_nonneg.mpr
              (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
        _ = b - a := one_mul _
    rw [Real.dist_eq]
    exact (hexp_lip _ _ (gauge_nonneg x) (gauge_nonneg y)).trans
      (by simpa [Real.dist_eq] using hLip_g.dist_le_mul x y)
  exact (hLip_exp.locallyLipschitz.locallyLipschitzOn
    (s := ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))).hasWeakFDerivOn_fderiv

private lemma ae_differentiableAt_gauge_variationMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    ∀ᵐ w : (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      ∂(TauCeti.variationMeasure volume ⊤
        ((K : Set (EuclideanSpace ℝ (Fin n))).indicator 1)),
      DifferentiableAt ℝ (gauge (K : Set (EuclideanSpace ℝ (Fin n))))
        (w : EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let g := gauge (K : Set E)
  let u : E → ℝ := fun y ↦ Real.exp (-g y)
  have hweak := hasWeakFDerivOn_exp_neg_gauge K hK
  let S_bad : Set E := {y : E | ¬DifferentiableAt ℝ g y}
  have hnull_S : volume S_bad = 0 :=
    ae_iff.mp (ae_differentiableAt_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1)
  let B : Set E := toMeasurable volume S_bad
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume S_bad
  have hS_sub_B : S_bad ⊆ B := subset_toMeasurable volume S_bad
  have hB_null : volume B = 0 := by rw [measure_toMeasurable, hnull_S]
  let s_top : Set (⊤ : Opens E) := Subtype.val ⁻¹' B
  have hs_meas : MeasurableSet s_top := hB_meas.preimage measurable_subtype_coe
  have hvar_u_zero : TauCeti.variationMeasure volume (⊤ : Opens E) u s_top = 0 := by
    rw [hweak.variationMeasure_eq_withDensity, withDensity_apply _ hs_meas,
      ← lintegral_indicator hs_meas]
    have hsub := lintegral_subtype_comap (μ := (volume : Measure E))
      (⊤ : Opens E).isOpen.measurableSet
      (fun y : E ↦ B.indicator (fun z ↦ ‖fderiv ℝ u z‖ₑ) y)
    rw [Measure.restrict_eq_self_of_ae_mem (Eventually.of_forall fun _ ↦ trivial)] at hsub
    refine (lintegral_congr fun w ↦ ?_).trans (hsub.trans ?_)
    · by_cases hw : (w : E) ∈ B
      · have hw' : w ∈ s_top := hw
        rw [indicator_of_mem hw', indicator_of_mem hw]
      · have hw' : w ∉ s_top := hw
        rw [indicator_of_notMem hw', indicator_of_notMem hw]
    · rw [lintegral_indicator hB_meas]
      exact setLIntegral_measure_zero B _ hB_null
  have hcoarea := TauCeti.variationMeasure_apply_eq_lintegral hweak.locallyIntegrableOn
    (fun C hC hCΩ ↦ hweak.exists_totalVariationOn_ne_top hC hCΩ) hs_meas
  rw [hvar_u_zero] at hcoarea
  have hmeas_t : Measurable (fun t : ℝ ↦
      TauCeti.variationMeasure volume (⊤ : Opens E) ({y : E | t < u y}.indicator 1) s_top) :=
    (Measure.measurable_coe hs_meas).comp
      (TauCeti.measurable_variationMeasure_indicator_setOf_lt
        hweak.locallyIntegrableOn.aestronglyMeasurable.aemeasurable)
  have hae_t : ∀ᵐ t : ℝ ∂volume,
      TauCeti.variationMeasure volume (⊤ : Opens E) ({y : E | t < u y}.indicator 1) s_top = 0 :=
    (lintegral_eq_zero_iff hmeas_t).mp hcoarea.symm
  have hex_t : ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      TauCeti.variationMeasure volume (⊤ : Opens E) ({y : E | t₀ < u y}.indicator 1) s_top = 0 := by
    by_contra hall
    push Not at hall
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ |
        TauCeti.variationMeasure volume (⊤ : Opens E)
          ({y : E | t < u y}.indicator 1) s_top ≠ 0} := fun t ht ↦ hall t ht
    have hpos : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by simp
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_t))
  obtain ⟨t₀, ht₀, hzero_t₀⟩ := hex_t
  set r₀ : ℝ := -Real.log t₀
  have hr₀_pos : 0 < r₀ := neg_pos.mpr (Real.log_neg ht₀.1 ht₀.2)
  rw [TauCeti.variationMeasure_congr_ae (indicator_lt_exp_neg_gauge_ae_eq K hK ht₀)] at hzero_t₀
  let φ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun w ↦ ⟨r₀⁻¹ • (w : E), trivial⟩
  have hφ_meas : Measurable φ_r :=
    (Continuous.subtype_mk
      ((continuous_const_smul r₀⁻¹).comp continuous_subtype_val) _).measurable
  let ψ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun w ↦ ⟨r₀ • (w : E), trivial⟩
  have hψ_meas : Measurable ψ_r :=
    (Continuous.subtype_mk
      ((continuous_const_smul r₀).comp continuous_subtype_val) _).measurable
  have hmap_eq := K.map_inv_smul_variationMeasure_smul hr₀_pos
  have hpre_ψ : φ_r ⁻¹' (ψ_r ⁻¹' s_top) = s_top := by
    ext w; simp [φ_r, ψ_r, s_top, smul_inv_smul₀ hr₀_pos.ne']
  have happly := congrArg (fun μ : Measure (⊤ : Opens E) ↦ μ (ψ_r ⁻¹' s_top)) hmap_eq
  rw [Measure.map_apply hφ_meas (hs_meas.preimage hψ_meas), hpre_ψ, hzero_t₀,
    smul_apply, smul_eq_mul, finrank_euclideanSpace_fin] at happly
  have hr_ne0 : ENNReal.ofReal (r₀ ^ (n - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hr₀_pos _)).ne'
  have hK_zero : TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)
      (ψ_r ⁻¹' s_top) = 0 :=
    (mul_eq_zero.mp happly.symm).resolve_left hr_ne0
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK_zero] with w hw
  have hdiff_rw : DifferentiableAt ℝ g (r₀ • (w : E)) := by
    by_contra hnot; exact hw (hS_sub_B hnot)
  have hscale : g = fun z : E ↦ r₀⁻¹ * g (r₀ • z) := by
    ext z
    dsimp only [g]
    rw [gauge_smul_of_nonneg hr₀_pos.le, smul_eq_mul, inv_mul_cancel_left₀ hr₀_pos.ne']
  let L_r : E →L[ℝ] E := r₀ • ContinuousLinearMap.id ℝ E
  have hd_comp : DifferentiableAt ℝ (fun z : E ↦ g (r₀ • z)) (w : E) :=
    hdiff_rw.comp (w : E) L_r.differentiableAt
  change DifferentiableAt ℝ g (w : E)
  rw [hscale]
  exact hd_comp.const_mul r₀⁻¹

/-- Master boundary-coarea formula for $\nabla \|y\|_K$ ($n \ge 1$): for any measurable nonnegative
radial weight $\eta : \mathbb{R} \to \mathbb{R}$,
$$\int_{\mathbb{R}^n}^- \mathrm{ofReal}\!\left(|\langle x, \nabla \|y\|_K \rangle|^2
  e^{-\|y\|_K} \eta(\|y\|_K)\right) \mathrm{d}y
  = \left(\int_0^\infty r^{n-1} e^{-r} \eta(r) \, \mathrm{d}r\right)
    \mathrm{ofReal}(|K| \, \mathrm{lyzSupportSq}\,K\,x).$$ -/
lemma lintegral_inner_gradient_gauge_sq_mul_exp {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {η : ℝ → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ r : ℝ, 0 < r → 0 ≤ η r)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|⟪x, gradient (gauge (K : Set _)) y⟫| ^ 2 *
        Real.exp (-gauge (K : Set _) y) * η (gauge (K : Set _) y))) =
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r)) *
        ENNReal.ofReal
          (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) * lyzSupportSq K x) := by
  have hvol_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_real_pos_of_zero_mem_interior K hK
  have hlyz_eq : volume.real (K : Set (EuclideanSpace ℝ (Fin n))) * lyzSupportSq K x =
      2 * (K.lpProjectionSupport 2 x) ^ 2 := by
    rw [lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq K hK x]
    field_simp [hvol_pos.ne']
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · -- Case `n = 1`: 1D interval `[-b⁻¹, a⁻¹]`
    subst hn1
    let E := EuclideanSpace ℝ (Fin 1)
    let g := gauge (K : Set E)
    let e₀ : E := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have he₀_apply : e₀ 0 = 1 := rfl
    have he₀_smul : ∀ t : ℝ, (t • e₀) 0 = t := fun t ↦ by change t * 1 = t; exact mul_one t
    have he₀_neg : (-e₀) 0 = -1 := rfl
    have he₀_neg_smul : ∀ t : ℝ, (-(t • e₀)) 0 = -t := fun t ↦ by
      change -(t * 1) = -t; rw [mul_one]
    have hinner_e₀ : ∀ z : E, ⟪z, e₀⟫ = z 0 := fun z ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_unique]
      simp [e₀]
    have hinner_e₀_left : ∀ z : E, ⟪e₀, z⟫ = z 0 := fun z ↦ by rw [real_inner_comm, hinner_e₀]
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e₀), ← real_inner_self_eq_norm_sq, hinner_e₀, he₀_apply,
        Real.sqrt_one]
    have he₀_ne : e₀ ≠ 0 := by intro h; simpa [e₀] using congrArg (fun v : E ↦ v 0) h
    have hne₀_ne : -e₀ ≠ 0 := neg_ne_zero.mpr he₀_ne
    set a : ℝ := g e₀
    set b : ℝ := g (-e₀)
    have ha_pos : 0 < a := (ConvexBody.gauge_pos_iff hK).mpr he₀_ne
    have hb_pos : 0 < b := (ConvexBody.gauge_pos_iff hK).mpr hne₀_ne
    have hy_decomp : ∀ y : E, y = (y 0) • e₀ := fun y ↦ by
      ext i; rw [Subsingleton.elim i 0, he₀_smul]
    let iso1 : ℝ ≃ₗᵢ[ℝ] E :=
      { toFun := fun t ↦ t • e₀
        map_add' := fun s t ↦ add_smul s t e₀
        map_smul' := fun c t ↦ by simp [smul_smul]
        invFun := fun y ↦ y 0
        left_inv := he₀_smul
        right_inv := fun y ↦ (hy_decomp y).symm
        norm_map' := fun t ↦ by change ‖t • e₀‖ = ‖t‖; rw [norm_smul, he₀_norm, mul_one] }
    have hgrad_pos : ∀ t : ℝ, 0 < t → gradient g (t • e₀) = a • e₀ := fun t ht ↦ by
      have heq : g =ᶠ[𝓝 (t • e₀)] innerSL ℝ (a • e₀) := by
        have hopen : IsOpen {z : E | 0 < z 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
        refine eventuallyEq_of_mem
          (hopen.mem_nhds (by change 0 < (t • e₀) 0; rwa [he₀_smul])) fun z hz ↦ ?_
        have hz_pos : 0 < z 0 := hz
        change g z = ⟪a • e₀, z⟫
        conv_lhs => rw [hy_decomp z]
        dsimp [g]
        rw [gauge_smul_of_nonneg hz_pos.le, smul_eq_mul, real_inner_smul_left, hinner_e₀_left]
        dsimp [a, g]; ring
      have hd : HasFDerivAt g (innerSL ℝ (a • e₀)) (t • e₀) :=
        (innerSL ℝ (a • e₀)).hasFDerivAt.congr_of_eventuallyEq heq
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hd.fderiv, innerSL_apply_apply]
    have hgrad_neg : ∀ t : ℝ, t < 0 → gradient g (t • e₀) = (-b) • e₀ := fun t ht ↦ by
      have heq : g =ᶠ[𝓝 (t • e₀)] innerSL ℝ ((-b) • e₀) := by
        have hopen : IsOpen {z : E | z 0 < 0} :=
          isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
        refine eventuallyEq_of_mem
          (hopen.mem_nhds (by change (t • e₀) 0 < 0; rwa [he₀_smul])) fun z hz ↦ ?_
        have hz_neg : z 0 < 0 := hz
        have hzn : z = (-z 0) • (-e₀) := by rw [neg_smul_neg, ← hy_decomp z]
        change g z = ⟪(-b) • e₀, z⟫
        conv_lhs => rw [hzn]
        dsimp [g]
        rw [gauge_smul_of_nonneg (neg_pos.mpr hz_neg).le, smul_eq_mul, real_inner_smul_left,
          hinner_e₀_left]
        dsimp [b, g]; ring
      have hd : HasFDerivAt g (innerSL ℝ ((-b) • e₀)) (t • e₀) :=
        (innerSL ℝ ((-b) • e₀)).hasFDerivAt.congr_of_eventuallyEq heq
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hd.fderiv, innerSL_apply_apply]
    -- Evaluate LHS on `ℝ` via `iso1`
    have hg_cont := continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
    have hF_meas : Measurable (fun y : E ↦
        ENNReal.ofReal (|⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y))) :=
      (((((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
        (measurable_gradient g)).pow_const 2).mul
        (Real.continuous_exp.comp hg_cont.neg).measurable).mul
        (hη_meas.comp hg_cont.measurable)).ennreal_ofReal
    rw [← iso1.measurePreserving.lintegral_comp hF_meas]
    let f1 : ℝ → ℝ≥0∞ := fun t ↦
      ENNReal.ofReal (|⟪x, gradient g (t • e₀)⟫| ^ 2 * Real.exp (-g (t • e₀)) * η (g (t • e₀)))
    have hf1_meas : Measurable f1 := hF_meas.comp iso1.continuous.measurable
    have hsplit : (∫⁻ t : ℝ, f1 t) = (∫⁻ t in Iio (0 : ℝ), f1 t) + ∫⁻ t in Ioi (0 : ℝ), f1 t := by
      rw [← lintegral_add_compl f1 measurableSet_Iio]
      congr 1
      have hdiff : (Iio (0 : ℝ))ᶜ = Ioi (0 : ℝ) ∪ {0} := by
        ext t; simp [le_iff_lt_or_eq, eq_comm]
      rw [hdiff]
      exact setLIntegral_congr (ae_eq_set.mpr ⟨by simp, by simp⟩)
    have hpos_int : (∫⁻ t in Ioi (0 : ℝ), f1 t) =
        ENNReal.ofReal (a * (x 0) ^ 2) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * η r) := by
      let φ_a : ℝ → ℝ := fun t ↦ a * t
      have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (s := Ioi (0 : ℝ))
        measurableSet_Ioi (f' := fun _ ↦ a)
        (fun t _ ↦ (by simpa [φ_a] using (hasDerivAt_id t).const_mul a :
          HasDerivAt φ_a a t).hasDerivWithinAt)
        (fun s _ t _ hst ↦ mul_le_mul_of_nonneg_left hst ha_pos.le)
        (fun r ↦ ENNReal.ofReal (a * (x 0) ^ 2) * ENNReal.ofReal (Real.exp (-r) * η r))
      have himg : φ_a '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext r; simp only [mem_image, mem_Ioi, φ_a]
        exact ⟨fun ⟨t, ht, htr⟩ ↦ htr ▸ mul_pos ha_pos ht,
          fun hr ↦ ⟨a⁻¹ * r, mul_pos (inv_pos.mpr ha_pos) hr, mul_inv_cancel_left₀ ha_pos.ne' r⟩⟩
      have hm_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r) * η r)) :=
        ((Real.continuous_exp.comp continuous_neg).measurable.mul hη_meas).ennreal_ofReal
      rw [himg, lintegral_const_mul _ hm_r] at hcov
      rw [hcov]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      dsimp only [f1, φ_a]
      have hgt : g (t • e₀) = a * t := by
        dsimp [g, a]; rw [gauge_smul_of_nonneg ht_pos.le, smul_eq_mul, mul_comm]
      have hinner_x : |⟪x, a • e₀⟫| ^ 2 = a ^ 2 * (x 0) ^ 2 := by
        rw [sq_abs, real_inner_smul_right, hinner_e₀]; ring
      rw [hgrad_pos t ht_pos, hgt, hinner_x, ← mul_assoc,
        ← ENNReal.ofReal_mul ha_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hneg_int : (∫⁻ t in Iio (0 : ℝ), f1 t) =
        ENNReal.ofReal (b * (x 0) ^ 2) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * η r) := by
      have hneg_mp : (∫⁻ t in Iio (0 : ℝ), f1 t) = ∫⁻ t in Ioi (0 : ℝ), f1 (-t) := by
        have h1 := (Measure.measurePreserving_neg
          (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding f1 (Iio (0 : ℝ))
        simpa [neg_Iio] using h1.symm
      rw [hneg_mp]
      let φ_b : ℝ → ℝ := fun t ↦ b * t
      have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (s := Ioi (0 : ℝ))
        measurableSet_Ioi (f' := fun _ ↦ b)
        (fun t _ ↦ (by simpa [φ_b] using (hasDerivAt_id t).const_mul b :
          HasDerivAt φ_b b t).hasDerivWithinAt)
        (fun s _ t _ hst ↦ mul_le_mul_of_nonneg_left hst hb_pos.le)
        (fun r ↦ ENNReal.ofReal (b * (x 0) ^ 2) * ENNReal.ofReal (Real.exp (-r) * η r))
      have himg : φ_b '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext r; simp only [mem_image, mem_Ioi, φ_b]
        exact ⟨fun ⟨t, ht, htr⟩ ↦ htr ▸ mul_pos hb_pos ht,
          fun hr ↦ ⟨b⁻¹ * r, mul_pos (inv_pos.mpr hb_pos) hr, mul_inv_cancel_left₀ hb_pos.ne' r⟩⟩
      have hm_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-r) * η r)) :=
        ((Real.continuous_exp.comp continuous_neg).measurable.mul hη_meas).ennreal_ofReal
      rw [himg, lintegral_const_mul _ hm_r] at hcov
      rw [hcov]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      dsimp only [f1, φ_b]
      have hgt : g ((-t) • e₀) = b * t := by
        have hsm : (-t) • e₀ = t • (-e₀) := by rw [smul_neg, neg_smul]
        dsimp [g, b]; rw [hsm, gauge_smul_of_nonneg ht_pos.le, smul_eq_mul, mul_comm]
      have hinner_x : |⟪x, (-b) • e₀⟫| ^ 2 = b ^ 2 * (x 0) ^ 2 := by
        rw [sq_abs, real_inner_smul_right, hinner_e₀]; ring
      rw [hgrad_neg (-t) (neg_lt_zero.mpr ht_pos), hgt, hinner_x, ← mul_assoc,
        ← ENNReal.ofReal_mul hb_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    -- Evaluate `2 * (K.lpProjectionSupport 2 x)^2 = (a + b) * (x 0)^2` via polytope formula
    let u_b : Bool → E := fun q ↦ if q then e₀ else -e₀
    let h_b : Bool → ℝ := fun q ↦ if q then a⁻¹ else b⁻¹
    have hu_norm : ∀ q : Bool, ‖u_b q‖ = 1 := fun q ↦ by cases q <;> simp [u_b, he₀_norm]
    have hu_inj : Function.Injective u_b := by
      intro q₁ q₂ hq
      cases q₁ <;> cases q₂
      · rfl
      · exfalso
        have hval := congrArg (fun v : E ↦ v 0) hq
        simp only [u_b, Bool.false_eq_true, ↓reduceIte, he₀_apply, he₀_neg] at hval
        norm_num at hval
      · exfalso
        have hval := congrArg (fun v : E ↦ v 0) hq
        simp only [u_b, Bool.false_eq_true, ↓reduceIte, he₀_apply, he₀_neg] at hval
        norm_num at hval
      · rfl
    have hK_poly : (K : Set E) = ⋂ q : Bool, {z : E | ⟪z, u_b q⟫ ≤ h_b q} := by
      ext z
      have hmem : z ∈ (K : Set E) ↔ g z ≤ 1 := by
        have hm := ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one (x := z)
        rw [one_smul] at hm
        exact hm.symm
      rw [hmem, mem_iInter, Bool.forall_bool]
      simp only [u_b, h_b, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, inner_neg_right,
        hinner_e₀]
      rcases le_or_gt 0 (z 0) with hz0 | hz0
      · have hgz : g z = z 0 * a := by
          conv_lhs => rw [hy_decomp z]
          dsimp [g, a]; rw [gauge_smul_of_nonneg hz0, smul_eq_mul]
        rw [hgz]
        have hneg_le : -z 0 ≤ b⁻¹ := le_trans (neg_nonpos.mpr hz0) (inv_nonneg.mpr hb_pos.le)
        exact ⟨fun h ↦ ⟨hneg_le, by rwa [← le_div_iff₀ ha_pos, one_div] at h⟩,
          fun ⟨_, h⟩ ↦ by rwa [← le_div_iff₀ ha_pos, one_div]⟩
      · have hgz : g z = (-z 0) * b := by
          have hzn : z = (-z 0) • (-e₀) := by rw [neg_smul_neg, ← hy_decomp z]
          conv_lhs => rw [hzn]
          dsimp [g, b]; rw [gauge_smul_of_nonneg (neg_pos.mpr hz0).le, smul_eq_mul]
        rw [hgz]
        have hpos_le : z 0 ≤ a⁻¹ := le_trans hz0.le (inv_nonneg.mpr ha_pos.le)
        exact ⟨fun h ↦ ⟨by rwa [← le_div_iff₀ hb_pos, one_div] at h, hpos_le⟩,
          fun ⟨h, _⟩ ↦ by rwa [← le_div_iff₀ hb_pos, one_div]⟩
    have hsupp_b : ∀ q : Bool, K.innerSupportFun (u_b q) = h_b q := fun q ↦ by
      refine le_antisymm (K.innerSupportFun_le_iff.mpr fun z hz ↦ ?_) ?_
      · have hm : z ∈ (K : Set E) := hz
        rw [hK_poly, mem_iInter] at hm
        exact hm q
      · cases q
        · have hm : (-b⁻¹) • e₀ ∈ K := by
            change (-b⁻¹) • e₀ ∈ (K : Set E)
            rw [hK_poly, mem_iInter, Bool.forall_bool]
            simp only [u_b, h_b, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, inner_neg_right,
              hinner_e₀, he₀_smul, neg_neg, le_refl, true_and]
            exact le_trans (neg_nonpos.mpr (inv_nonneg.mpr hb_pos.le)) (inv_nonneg.mpr ha_pos.le)
          have hle := K.inner_le_innerSupportFun (-e₀) hm
          rw [real_inner_smul_left, inner_neg_right, hinner_e₀, he₀_apply, mul_neg_one,
            neg_neg] at hle
          simpa [u_b, h_b] using hle
        · have hm : a⁻¹ • e₀ ∈ K := by
            change a⁻¹ • e₀ ∈ (K : Set E)
            rw [hK_poly, mem_iInter, Bool.forall_bool]
            simp only [u_b, h_b, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq, inner_neg_right,
              hinner_e₀, he₀_smul, le_refl, and_true]
            exact le_trans (neg_nonpos.mpr (inv_nonneg.mpr ha_pos.le)) (inv_nonneg.mpr hb_pos.le)
          have hle := K.inner_le_innerSupportFun e₀ hm
          rw [real_inner_smul_left, hinner_e₀, he₀_apply, mul_one] at hle
          simpa [u_b, h_b] using hle
    have hfacet_1 : ∀ q : Bool,
        μHE[finrank ℝ E - 1].real ((K : Set E) ∩ {z : E | ⟪z, u_b q⟫ = h_b q}) = 1 := fun q ↦ by
      have hmeas_K : MeasurableSet (K : Set E) := K.isClosed.measurableSet
      have hvol_eq : μHE[finrank ℝ E - 1] ((K : Set E) ∩ {z : E | ⟪z, u_b q⟫ = h_b q}) =
          (volume : Measure (EuclideanSpace ℝ (Fin 0)))
            (ConvexBody.linfUnitBall 0 : Set _) := by
        rw [← Measure.restrict_apply hmeas_K,
          TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq (hu_norm q) (h_b q),
          Measure.map_apply (TauCeti.isometry_smul_add_coe (h_b q)).continuous.measurable hmeas_K]
        let e_orth : (ℝ ∙ u_b q)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
          { toFun := fun _ ↦ 0
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp
            invFun := fun _ ↦ 0
            left_inv := fun y ↦ by
              apply Subtype.ext
              have hy0 : ⟪(y : E), u_b q⟫ = 0 :=
                Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
              ext i; rw [Subsingleton.elim i 0]; symm
              cases q <;> simpa [u_b, hinner_e₀] using hy0
            right_inv := fun z ↦ Subsingleton.elim _ _
            norm_map' := fun y ↦ by
              have hy0 : (y : E) = 0 := by
                have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
                ext i; rw [Subsingleton.elim i 0]
                cases q <;> simpa [u_b, hinner_e₀] using h
              change ‖(0 : EuclideanSpace ℝ (Fin 0))‖ = ‖(y : E)‖
              rw [hy0, norm_zero, norm_zero] }
        have hpre : e_orth ⁻¹' (ConvexBody.linfUnitBall 0 : Set _) =
            (fun y : (ℝ ∙ u_b q)ᗮ ↦ (h_b q) • u_b q + (y : E)) ⁻¹' (K : Set E) := by
          ext y
          have hy0 : (y : E) = 0 := by
            have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
            ext i; rw [Subsingleton.elim i 0]
            cases q <;> simpa [u_b, hinner_e₀] using h
          simp only [mem_preimage, ConvexBody.coe_linfUnitBall, mem_ofPred_eq, IsEmpty.forall_iff,
            true_iff, hy0, add_zero, hK_poly, mem_iInter, Bool.forall_bool]
          cases q
          · simp only [u_b, h_b, Bool.false_eq_true, ↓reduceIte, inner_neg_right, smul_neg,
              hinner_e₀, he₀_neg_smul, neg_neg]
            exact ⟨le_rfl,
              le_trans (neg_nonpos.mpr (inv_nonneg.mpr hb_pos.le)) (inv_nonneg.mpr ha_pos.le)⟩
          · simp only [u_b, h_b, Bool.false_eq_true, ↓reduceIte, inner_neg_right, hinner_e₀,
              he₀_smul]
            exact ⟨le_trans (neg_nonpos.mpr (inv_nonneg.mpr ha_pos.le))
              (inv_nonneg.mpr hb_pos.le), le_rfl⟩
        rw [← hpre]
        exact e_orth.measurePreserving.measure_preimage
          (ConvexBody.linfUnitBall 0).isClosed.measurableSet.nullMeasurableSet
      rw [measureReal_def, hvol_eq, ← measureReal_def, ConvexBody.volume_real_linfUnitBall 0,
        pow_zero]
    have hpoly := ConvexBody.lpProjectionSupport_rpow_of_polytope K hK u_b h_b hu_norm hu_inj
      hK_poly two_pos x
    have hf_true := hfacet_1 true
    have hf_false := hfacet_1 false
    simp only [u_b, h_b, ↓reduceIte, Bool.false_eq_true, inner_neg_right] at hf_true hf_false
    simp only [Real.rpow_two, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, hsupp_b,
      Fintype.sum_bool, u_b, h_b, ↓reduceIte, Bool.false_eq_true, inv_inv, sq_abs,
      inner_neg_right] at hpoly
    change (K.lpProjectionSupport 2 x) ^ 2 =
      1 / 2 * (μHE[finrank ℝ E - 1].real ((K : Set E) ∩ {z : E | ⟪z, e₀⟫ = a⁻¹}) * a * ⟪x, e₀⟫ ^ 2 +
        μHE[finrank ℝ E - 1].real ((K : Set E) ∩ {z : E | -⟪z, e₀⟫ = b⁻¹}) * b *
          (-⟪x, e₀⟫) ^ 2) at hpoly
    rw [hf_true, hf_false, hinner_e₀] at hpoly
    have h2proj : volume.real (K : Set E) * lyzSupportSq K x = (a + b) * (x 0) ^ 2 := by
      rw [hlyz_eq, hpoly]
      ring
    change ∫⁻ t : ℝ, f1 t = _
    rw [hsplit, hneg_int, hpos_int, ← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg hb_pos.le (sq_nonneg _))
        (mul_nonneg ha_pos.le (sq_nonneg _)),
      show b * x 0 ^ 2 + a * x 0 ^ 2 = (a + b) * x 0 ^ 2 by ring,
      h2proj, Nat.sub_self, mul_comm]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [pow_zero, one_mul]
  · -- Case `n ≥ 2`: BV coarea on `u(y) = exp(-gauge K y)`
    have hn_ge2 : 2 ≤ n := hn2
    let E := EuclideanSpace ℝ (Fin n)
    have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    let g := gauge (K : Set E)
    let u : E → ℝ := fun y ↦ Real.exp (-g y)
    have hg_cont : Continuous g :=
      continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
    have hgrad_meas : Measurable (gradient g) := measurable_gradient g
    have hweak := hasWeakFDerivOn_exp_neg_gauge K hK
    let f_raw : E → ℝ := fun y ↦
      |⟪x, gradient g y⟫| ^ 2 * η (g y) * ‖gradient g y‖⁻¹
    have hf_raw_meas : Measurable f_raw :=
      ((((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
        hgrad_meas).pow_const 2).mul (hη_meas.comp hg_cont.measurable)).mul hgrad_meas.norm.inv
    let f_top : (⊤ : Opens E) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (f_raw (w : E))
    have hf_top_meas : Measurable f_top :=
      (hf_raw_meas.comp measurable_subtype_coe).ennreal_ofReal
    -- LHS of coarea equals our target `volume` integral
    have hlhs : ∫⁻ w : (⊤ : Opens E), f_top w ∂(TauCeti.variationMeasure volume ⊤ u) =
        ∫⁻ y : E, ENNReal.ofReal (|⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y)) := by
      have hw_meas : Measurable (fun w : (⊤ : Opens E) ↦ ‖fderiv ℝ u (w : E)‖ₑ) :=
        ((measurable_fderiv ℝ u).comp measurable_subtype_coe).eNorm
      rw [hweak.variationMeasure_eq_withDensity,
        lintegral_withDensity_eq_lintegral_mul _ hw_meas hf_top_meas]
      have hsub := lintegral_subtype_comap (μ := (volume : Measure E))
        (⊤ : Opens E).isOpen.measurableSet
        (fun y : E ↦ ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (f_raw y))
      rw [Measure.restrict_eq_self_of_ae_mem (Eventually.of_forall fun _ ↦ trivial)] at hsub
      change (∫⁻ w : (⊤ : Opens E), ‖fderiv ℝ u (w : E)‖ₑ * ENNReal.ofReal (f_raw (w : E))
        ∂Measure.comap Subtype.val volume) = _
      have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by
        rw [ae_iff]; simp
      refine hsub.trans (lintegral_congr_ae ?_)
      filter_upwards [ae_differentiableAt_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1,
        hne0_ae] with y hd hy0
      have hu_fd : HasFDerivAt u (innerSL ℝ ((-u y) • gradient g y)) y := by
        have h1 := HasFDerivAt.exp (hd.hasFDerivAt.neg)
        convert h1 using 1
        ext v
        rw [innerSL_apply_apply, real_inner_smul_left, smul_apply, neg_apply,
          ← inner_gradient_left]
        dsimp only [u, g, Pi.neg_apply]
        ring
      have hnorm_u : ‖fderiv ℝ u y‖ₑ = ENNReal.ofReal (u y * ‖gradient g y‖) := by
        rw [hu_fd.fderiv, ← ofReal_norm, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (Real.exp_pos _)]
      have hg_props := gradient_gauge_properties K hK hy0 hd
      have hgnorm_ne : ‖gradient g y‖ ≠ 0 := by
        intro h0
        have h1 := hg_props.2.1
        rw [norm_eq_zero.mp h0, K.innerSupportFun_eq_supportFun_toDual, map_zero] at h1
        have h00 := K.supportFun_smul_of_nonneg (0 : _) le_rfl
        simp only [zero_smul, zero_mul] at h00
        linarith
      have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hK).mpr hy0
      have hraw_nn : 0 ≤ f_raw y := by
        dsimp [f_raw]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (hη_nn (g y) hgy_pos))
          (inv_nonneg.mpr (norm_nonneg _))
      rw [hnorm_u, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      congr 1
      dsimp [f_raw, u]
      calc Real.exp (-g y) * ‖gradient g y‖ *
            (|⟪x, gradient g y⟫| ^ 2 * η (g y) * ‖gradient g y‖⁻¹)
          = (‖gradient g y‖ * ‖gradient g y‖⁻¹) *
              (|⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y)) := by ring
        _ = |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) * η (g y) := by
            rw [mul_inv_cancel₀ hgnorm_ne, one_mul]
    -- RHS of coarea
    have hcoarea := TauCeti.lintegral_variationMeasure_eq_lintegral_lintegral
      hweak.locallyIntegrableOn (fun C hC hCΩ ↦ hweak.exists_totalVariationOn_ne_top hC hCΩ)
      hf_top_meas.aemeasurable
    have hout : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 →
        (∫⁻ w : (⊤ : Opens E), f_top w
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) = 0 := by
      intro t ht
      rw [mem_Ioo, not_and_or] at ht
      rcases ht with ht0 | ht1
      · push Not at ht0
        have hset : {y : E | t < u y} = Set.univ :=
          eq_univ_of_forall fun _ ↦ lt_of_le_of_lt ht0 (Real.exp_pos _)
        have hconst : ({y : E | t < u y}.indicator (1 : E → ℝ)) = fun _ ↦ 1 := by
          rw [hset]; ext; simp
        have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens E) (fun _ : E ↦ (1 : ℝ)) = 0 := by
          have hw0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (fun _ : E ↦ (1 : ℝ))
              (fun _ ↦ (0 : E →L[ℝ] ℝ)) := by
            have hd0 : fderiv ℝ (fun _ : E ↦ (1 : ℝ)) = fun _ ↦ 0 :=
              funext fun z ↦ (hasFDerivAt_const (1 : ℝ) z).fderiv
            rw [← hd0]
            refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_
              (fun _ _ ↦ differentiableAt_const 1)
            rw [hd0]; exact locallyIntegrableOn_const 0
          rw [hw0.variationMeasure_eq_withDensity]; simp
        rw [hconst, hvar0, lintegral_zero_measure]
      · push Not at ht1
        have hset : {y : E | t < u y} = ∅ := by
          ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gauge_nonneg y))).trans ht1
        have hconst : ({y : E | t < u y}.indicator (1 : E → ℝ)) = fun _ ↦ 0 := by
          rw [hset]; ext; simp
        have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens E) (fun _ : E ↦ (0 : ℝ)) = 0 := by
          have hw0 : TauCeti.HasWeakFDerivOn volume (⊤ : Opens E) (fun _ : E ↦ (0 : ℝ))
              (fun _ ↦ (0 : E →L[ℝ] ℝ)) := by
            have hd0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 :=
              funext fun z ↦ (hasFDerivAt_const (0 : ℝ) z).fderiv
            rw [← hd0]
            refine TauCeti.hasWeakFDerivOn_of_differentiableOn ?_
              (fun _ _ ↦ differentiableAt_const 0)
            rw [hd0]; exact locallyIntegrableOn_const 0
          rw [hw0.variationMeasure_eq_withDensity]; simp
        rw [hconst, hvar0, lintegral_zero_measure]
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∫⁻ w : (⊤ : Opens E), f_top w
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
          ENNReal.ofReal ((-Real.log t) ^ (n - 1) * η (-Real.log t)) *
            ENNReal.ofReal (volume.real (K : Set E) * lyzSupportSq K x) := by
      intro t ht
      set r : ℝ := -Real.log t
      have hr_pos : 0 < r := neg_pos.mpr (Real.log_neg ht.1 ht.2)
      rw [TauCeti.variationMeasure_congr_ae (indicator_lt_exp_neg_gauge_ae_eq K hK ht)]
      let φ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun w ↦ ⟨r⁻¹ • (w : E), trivial⟩
      let ψ_r : (⊤ : Opens E) → (⊤ : Opens E) := fun w ↦ ⟨r • (w : E), trivial⟩
      have hφ_meas : Measurable φ_r :=
        (Continuous.subtype_mk
          ((continuous_const_smul r⁻¹).comp continuous_subtype_val) _).measurable
      have hψ_meas : Measurable ψ_r :=
        (Continuous.subtype_mk
          ((continuous_const_smul r).comp continuous_subtype_val) _).measurable
      have hmap_int :
          (∫⁻ w : (⊤ : Opens E), f_top w
            ∂TauCeti.variationMeasure volume ⊤ (((r • K : ConvexBody E) : Set E).indicator 1)) =
          ∫⁻ w : (⊤ : Opens E), (f_top ∘ ψ_r) w
            ∂(TauCeti.variationMeasure volume ⊤
              (((r • K : ConvexBody E) : Set E).indicator 1)).map φ_r := by
        rw [lintegral_map (hf_top_meas.comp hψ_meas) hφ_meas]
        refine lintegral_congr fun w ↦ ?_
        change f_top w = f_top ⟨r • (r⁻¹ • (w : E)), trivial⟩
        simp [smul_inv_smul₀ hr_pos.ne']
      rw [hmap_int, K.map_inv_smul_variationMeasure_smul hr_pos, lintegral_smul_measure,
        smul_eq_mul, finrank_euclideanSpace_fin]
      have hae_K : (f_top ∘ ψ_r) =ᵐ[TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)]
          fun w : (⊤ : Opens E) ↦ ENNReal.ofReal (η r) *
            ENNReal.ofReal (|⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
              (K.innerSupportFun
                (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ))) := by
        filter_upwards [TauCeti.ae_mem_reducedBoundary,
          ae_differentiableAt_gauge_variationMeasure hn K hK] with w hw_rb hw_diff
        have hfront : (w : E) ∈ frontier (K : Set E) := by
          simpa using TauCeti.reducedBoundary_subset_frontier hw_rb
        have hwK : (w : E) ∈ (K : Set E) := by
          have h1 := hfront.1; rwa [K.isClosed.closure_eq] at h1
        have hw_ne : (w : E) ≠ 0 := fun h0 ↦ hfront.2 (h0 ▸ hK)
        have hg1 : g (w : E) = 1 := by
          refine le_antisymm
            ((ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr
              (by simpa [one_smul] using hwK)) ?_
          by_contra hlt; push Not at hlt
          have hsub : {z : E | g z < 1} ⊆ (K : Set E) := fun z hz ↦ by
            have hm := (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mp (le_of_lt hz)
            rwa [one_smul] at hm
          exact hfront.2 (interior_maximal hsub (isOpen_lt hg_cont continuous_const) hlt)
        have hg_props := gradient_gauge_properties K hK hw_ne hw_diff
        have hν_eq := outerNormal_eq_normalize_gradient_gauge hn_ge2 K hK hw_rb hw_diff
        have hg_ne : gradient g (w : E) ≠ 0 := by
          intro h0
          have h1 := hg_props.2.1
          rw [h0, K.innerSupportFun_eq_supportFun_toDual, map_zero] at h1
          have h00 := K.supportFun_smul_of_nonneg (0 : _) le_rfl
          simp only [zero_smul, zero_mul] at h00
          linarith
        have hgnorm_pos : 0 < ‖gradient g (w : E)‖ := norm_pos_iff.mpr hg_ne
        have hgrw : g (r • (w : E)) = r := by
          dsimp [g] at hg1 ⊢; rw [gauge_smul_of_nonneg hr_pos.le, smul_eq_mul, hg1, mul_one]
        have hgrad_rw : gradient g (r • (w : E)) = gradient g (w : E) :=
          (hg_props.2.2.2 r hr_pos).2
        have hsupp_ν : K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w) =
            ‖gradient g (w : E)‖⁻¹ := by
          rw [hν_eq, K.innerSupportFun_eq_supportFun_toDual, map_smul,
            K.supportFun_smul_of_nonneg _ (inv_nonneg.mpr hgnorm_pos.le),
            ← K.innerSupportFun_eq_supportFun_toDual, hg_props.2.1, mul_one]
        have hinner_ν : |⟪x, gradient g (w : E)⟫| ^ 2 =
            ‖gradient g (w : E)‖ ^ 2 *
              |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ 2 := by
          rw [hν_eq, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hgnorm_pos),
            mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hgnorm_pos.ne'),
            one_mul]
        change ENNReal.ofReal (f_raw (r • (w : E))) = _
        dsimp only [f_raw]
        rw [hgrad_rw, hgrw, hinner_ν, Real.rpow_two, show (1 : ℝ) - 2 = -1 by ring,
          Real.rpow_neg_one, hsupp_ν, inv_inv, ← ENNReal.ofReal_mul (hη_nn r hr_pos)]
        congr 1
        have hnorm_cancel : ‖gradient g (w : E)‖ ^ 2 * ‖gradient g (w : E)‖⁻¹ =
            ‖gradient g (w : E)‖ := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hgnorm_pos.ne', mul_one]
        calc ‖gradient g (w : E)‖ ^ 2 *
              |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ 2 * η r *
              ‖gradient g (w : E)‖⁻¹
            = η r * (|⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ 2 *
                (‖gradient g (w : E)‖ ^ 2 * ‖gradient g (w : E)‖⁻¹)) := by ring
          _ = η r * (|⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ 2 *
                ‖gradient g (w : E)‖) := by rw [hnorm_cancel]
      rw [lintegral_congr_ae hae_K]
      -- Pull out `ofReal (η r)` and identify the boundary integral with `2 h_{\Pi_2 K}^2`
      have hraw_polar_meas : Measurable (fun w : (⊤ : Opens E) ↦
          |⟪x, -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) w⟫| ^ (2 : ℝ) *
            (K.innerSupportFun
              (-TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) w)) ^
                (1 - (2 : ℝ))) := by
        have hν : Measurable (fun w : (⊤ : Opens E) ↦
            -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) w) :=
          TauCeti.measurable_polarDensity.neg
        have hcont_h : Continuous K.innerSupportFun := by
          have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
              K.innerSupportFun :=
            LipschitzWith.of_dist_le_mul fun u v ↦ by
              rw [Real.dist_eq, dist_eq_norm, K.innerSupportFun_eq_supportFun_toDual,
                K.innerSupportFun_eq_supportFun_toDual]
              have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E u)
                (InnerProductSpace.toDual ℝ E v)
              rwa [← map_sub, LinearIsometryEquiv.norm_map] at h
          exact hlip.continuous
        exact (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
          hν).pow measurable_const).mul ((hcont_h.measurable.comp hν).pow measurable_const)
      have hae_polar : (fun w : (⊤ : Opens E) ↦
          ENNReal.ofReal (|⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ)))) =ᵐ[
          TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)]
          fun w ↦ ENNReal.ofReal
            (|⟪x, -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) w⟫| ^ (2 : ℝ) *
              (K.innerSupportFun
                (-TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) w)) ^
                (1 - (2 : ℝ))) :=
        TauCeti.ae_outerNormal_eq.mono fun w hw ↦ by simp [hw]
      rw [lintegral_const_mul'' _
        (hraw_polar_meas.ennreal_ofReal.aemeasurable.congr hae_polar.symm)]
      -- Use `K.lpProjectionSupport_rpow hK two_pos x`
      have hrpow := K.lpProjectionSupport_rpow hK two_pos x
      -- Convert `∫⁻` to `ofReal (∫ ...)`
      have hint_proj : Integrable
          (fun w : (⊤ : Opens E) ↦
            |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
              (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ)))
          (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
        have : IsFiniteMeasure (TauCeti.variationMeasure volume (⊤ : Opens E)
            ((K : Set E).indicator 1)) := by
          obtain ⟨hloc, hfin_var⟩ :=
            (show LocallyIntegrableOn ((K : Set E).indicator (1 : E → ℝ)) (⊤ : Opens E) volume ∧
              ∀ C, IsCompact C → C ⊆ (⊤ : Opens E) →
                ∃ U : Opens E, C ⊆ (U : Set E) ∧
                  TauCeti.totalVariationOn volume U ((K : Set E).indicator 1) ≠ ∞ from
              ⟨(integrable_indicator_iff K.isClosed.measurableSet).mpr
                (integrableOn_const (hs := K.isCompact.measure_lt_top.ne) (C := 1))
                  |>.locallyIntegrable.locallyIntegrableOn _,
                fun C _ _ ↦ ⟨⊤, subset_univ C, by
                  rw [← TauCeti.perimeter_def]
                  exact (K.convex.perimeter_lt_top K.isBounded).ne⟩⟩)
          refine ⟨?_⟩
          rw [TauCeti.variationMeasure_univ hloc hfin_var, ← TauCeti.perimeter_def]
          exact K.convex.perimeter_lt_top K.isBounded
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
        have hae_meas_p : AEStronglyMeasurable
            (fun w : (⊤ : Opens E) ↦
              |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
                (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ)))
            (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) :=
          hraw_polar_meas.aestronglyMeasurable.congr
            (TauCeti.ae_outerNormal_eq.mono fun w hw ↦ by dsimp only; rw [hw])
        refine Integrable.of_bound hae_meas_p (‖x‖ ^ 2 * (δ / 2)⁻¹) ?_
        filter_upwards [TauCeti.ae_mem_reducedBoundary] with w hw
        have hν1 : ‖TauCeti.outerNormal volume ⊤ (K : Set E) w‖ = 1 := TauCeti.norm_outerNormal hw
        have hlow : δ / 2 ≤ K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w) := by
          have hmem : (δ / 2) • TauCeti.outerNormal volume ⊤ (K : Set E) w ∈ (K : Set E) := by
            refine hball ?_
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ).le,
              hν1, mul_one]
            linarith
          have hle :=
            K.inner_le_innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w) hmem
          rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hν1, one_pow, mul_one] at hle
        rw [Real.rpow_two, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (inv_nonneg.mpr (le_trans (half_pos hδ).le hlow))]
        have hcs : |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ≤ ‖x‖ := by
          simpa [hν1] using abs_real_inner_le_norm x (TauCeti.outerNormal volume ⊤ (K : Set E) w)
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcs 2)
          (inv_anti₀ (half_pos hδ) hlow)
          (inv_nonneg.mpr (le_trans (half_pos hδ).le hlow)) (sq_nonneg _)
      have hnn_proj : 0 ≤ᶠ[ae (TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))]
          fun w : (⊤ : Opens E) ↦
            |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
              (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ)) := by
        filter_upwards [TauCeti.ae_mem_reducedBoundary] with w _
        have hsupp0 : 0 ≤ K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w) := by
          simpa using K.inner_le_innerSupportFun _ (interior_subset hK)
        exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hsupp0 _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_proj hnn_proj]
      have hint_val : ∫ w : (⊤ : Opens E),
          |⟪x, TauCeti.outerNormal volume ⊤ (K : Set E) w⟫| ^ (2 : ℝ) *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) w)) ^ (1 - (2 : ℝ))
          ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) =
          volume.real (K : Set E) * lyzSupportSq K x := by
        rw [hlyz_eq, show (K.lpProjectionSupport 2 x) ^ 2 =
          (K.lpProjectionSupport 2 x) ^ (2 : ℝ) from (Real.rpow_two _).symm, hrpow]
        ring
      rw [hint_val, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
    -- Assemble coarea integral over `t ∈ Ioo 0 1` and substitute `t = exp(-r)`
    rw [← hlhs, hcoarea]
    have hsplit_t : (∫⁻ t : ℝ, ∫⁻ w : (⊤ : Opens E), f_top w
          ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((-Real.log t) ^ (n - 1) * η (-Real.log t)) *
            ENNReal.ofReal (volume.real (K : Set E) * lyzSupportSq K x) := by
      have hind_eq : (fun t : ℝ ↦ ∫⁻ w : (⊤ : Opens E), f_top w
            ∂TauCeti.variationMeasure volume ⊤ ({y : E | t < u y}.indicator 1)) =
          (Ioo (0 : ℝ) 1).indicator (fun t ↦
            ENNReal.ofReal ((-Real.log t) ^ (n - 1) * η (-Real.log t)) *
              ENNReal.ofReal (volume.real (K : Set E) * lyzSupportSq K x)) := by
        ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem ht, hin t ht]
        · rw [indicator_of_notMem ht, hout t ht]
      rw [hind_eq, lintegral_indicator measurableSet_Ioo]
    have hm_t : Measurable
        (fun t : ℝ ↦ ENNReal.ofReal ((-Real.log t) ^ (n - 1) * η (-Real.log t))) :=
      (((measurable_neg.comp Real.measurable_log).pow_const (n - 1)).mul
        (hη_meas.comp (measurable_neg.comp Real.measurable_log))).ennreal_ofReal
    rw [hsplit_t, lintegral_mul_const _ hm_t]
    congr 1
    -- Change of variables `t = exp(-r)` (`r ∈ Ioi 0 ↔ t ∈ Ioo 0 1`)
    let φ_e : ℝ → ℝ := fun r ↦ Real.exp (-r)
    let φ_e' : ℝ → ℝ := fun r ↦ -Real.exp (-r)
    have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ_e (φ_e' r) (Ioi 0) r := fun r _ ↦ by
      have hd : HasDerivAt φ_e (φ_e' r) r := by
        simpa [φ_e, φ_e', mul_neg_one] using HasDerivAt.exp (hasDerivAt_neg r)
      exact hd.hasDerivWithinAt
    have hφ_anti : AntitoneOn φ_e (Ioi (0 : ℝ)) := fun a _ b _ hab ↦
      Real.exp_le_exp.mpr (neg_le_neg hab)
    have hφ_img : φ_e '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_image, mem_Ioi, mem_Ioo, φ_e]
      refine ⟨fun ⟨r, hr, ht⟩ ↦ ⟨ht ▸ Real.exp_pos _,
        ht ▸ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)⟩,
        fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩⟩
      rw [neg_neg, Real.exp_log ht0]
    have hcov := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi
      hφ_deriv hφ_anti
      (fun t ↦ ENNReal.ofReal ((-Real.log t) ^ (n - 1) * η (-Real.log t)))
    rw [hφ_img] at hcov
    rw [hcov]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    dsimp only [φ_e, φ_e']
    rw [neg_neg, Real.log_exp, neg_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring

/-! ### 2. Property 4.2, Linear-Gauge LYZ Formula, and Corollary 4.2 -/

/-- **Property 4.2** (`\label{Property.|x|K}`, exponent form): for every origin-interior convex body
$K \in \mathcal{K}_o^n$ and $x \in \mathbb{R}^n$,
$$\mathrm{lyzExponent}\!\left(\frac{\|\cdot\|_K^2}{2}\right)(x)
  = \frac{\|x\|_{\Gamma_{-2} K}^2}{2}.$$ -/
theorem lyzExponent_half_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (x : EuclideanSpace ℝ (Fin n)) :
    lyzExponent (fun y ↦ gauge (K : Set _) y ^ 2 / 2) x =
      gauge (lyzEllipsoidBody K hK : Set _) x ^ 2 / 2 := by
  cases n with
  | zero =>
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx; simp [lyzExponent_def]
  | succ m =>
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let E := EuclideanSpace ℝ (Fin n)
    let g := gauge (K : Set E)
    let φ : E → ℝ := fun y ↦ g y ^ 2 / 2
    have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub K hK 0).1
    have hvol_pos : 0 < volume.real (K : Set E) := volume_real_pos_of_zero_mem_interior K hK
    have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    have hgrad_φ_ae : ∀ᵐ y : E ∂volume,
        y ≠ 0 ∧ DifferentiableAt ℝ g y ∧ gradient φ y = g y • gradient g y ∧
          (legendreTransform φ (gradient φ y)).toReal = g y ^ 2 / 2 := by
      filter_upwards [hne0_ae,
        ae_differentiableAt_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1] with y hy0 hd
      have hfd : HasFDerivAt φ (innerSL ℝ (g y • gradient g y)) y := by
        have hφ_eq : φ = (1 / 2 : ℝ) • fun z : E ↦ g z ^ 2 := by
          ext z; dsimp [φ]; ring
        have h1 : HasFDerivAt φ ((1 / 2 : ℝ) • ((2 • g y ^ (2 - 1)) • fderiv ℝ g y)) y := by
          rw [hφ_eq]; exact (hd.hasFDerivAt.pow 2).const_smul (1 / 2 : ℝ)
        refine h1.congr_fderiv ?_
        ext v
        rw [smul_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
          ← inner_gradient_left]
        simp [smul_eq_mul]; ring
      have hgrad_eq : gradient φ y = g y • gradient g y := by
        apply ext_inner_right ℝ; intro v
        rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]
      have hlt_eq : (legendreTransform φ (gradient φ y)).toReal = g y ^ 2 / 2 := by
        rw [hgrad_eq, legendreTransform_half_gauge_sq K hK, EReal.toReal_coe,
          gauge_smul_of_nonneg (gauge_nonneg y), smul_eq_mul,
          (gradient_gauge_properties K hK hy0 hd).2.2.1, mul_one]
      exact ⟨hy0, hd, hgrad_eq, hlt_eq⟩
    -- 1. Compute `firstVariation φ φ` (`L609--614`)
    have hfv : firstVariation φ φ =
        ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
          volume.real (K : Set E) := by
      have hlsc : Measurable (fun z ↦ (legendreTransform φ z).toReal) :=
        (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
      rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc.aestronglyMeasurable]
      have hae_fv : (fun y : E ↦ Real.exp (-φ y) • (legendreTransform φ (gradient φ y)).toReal) =ᵐ[
          volume] fun y ↦ (1 / 2 : ℝ) * (g y ^ 2 * Real.exp (-g y ^ 2 / 2)) := by
        filter_upwards [hgrad_φ_ae] with y ⟨_, _, _, hlt⟩
        rw [smul_eq_mul, hlt]; dsimp [φ]; rw [neg_div]; ring
      rw [integral_congr_ae hae_fv, integral_const_mul,
        (integral_gauge_sq_exp_neg_half_gauge_sq K hK).2]
      ring
    -- 2. Compute numerator integral via `lintegral_inner_gradient_gauge_sq_mul_exp` with
    -- `η r = exp(r - r^2 / 2)`
    let η : ℝ → ℝ := fun r ↦ Real.exp (r - r ^ 2 / 2)
    have hη_meas : Measurable η := by fun_prop
    have hlint_num := lintegral_inner_gradient_gauge_sq_mul_exp hn K hK hη_meas
      (fun _ _ ↦ (Real.exp_pos _).le) x
    have hrad_1d : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2)) := by
      have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r) * η r) =
            ENNReal.ofReal (r ^ ((n : ℝ) - 1) * Real.exp (-r ^ 2 / 2)) := fun r hr ↦ by
        have hr_pos : 0 < r := hr
        dsimp [η]
        congr 1
        have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
          rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
        rw [hpow, mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r]
      -- Substitute `t = r^2 / 2`
      let ψ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
      let ψ' : ℝ → ℝ := fun r ↦ r
      have hψ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' r) (Ioi 0) r := fun r _ ↦ by
        have hd : HasDerivAt ψ (ψ' r) r := by
          convert (hasDerivAt_pow 2 r).div_const 2 using 1
          dsimp [ψ']; ring
        exact hd.hasDerivWithinAt
      have hψ_mono : MonotoneOn ψ (Ioi (0 : ℝ)) := fun a ha b _ hab ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ha) hab 2) zero_le_two
      have hψ_img : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext t; simp only [mem_image, mem_Ioi, ψ]
        refine ⟨fun ⟨r, hr, hrt⟩ ↦ hrt ▸ div_pos (pow_pos hr 2) two_pos, fun ht ↦ ?_⟩
        refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (mul_pos two_pos ht), ?_⟩
        rw [Real.sq_sqrt (mul_pos two_pos ht).le, mul_div_cancel_left₀ _ two_ne_zero]
      let G : ℝ → ℝ≥0∞ := fun t ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (Real.exp (-t) * t ^ ((n : ℝ) / 2 - 1)))
      have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
        hψ_deriv hψ_mono G
      rw [hψ_img] at hcov
      have hcs : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ ((n : ℝ) - 1) * Real.exp (-r ^ 2 / 2)) =
            ENNReal.ofReal (ψ' r) * G (ψ r) := fun r hr ↦ by
        have hr_pos : 0 < r := hr
        dsimp only [ψ, ψ', G]
        rw [← ENNReal.ofReal_mul hr_pos.le]
        congr 1
        have hr_pow : (r ^ 2 / 2) ^ ((n : ℝ) / 2 - 1) =
            r ^ ((n : ℝ) - 2) * ((2 : ℝ) ^ ((n : ℝ) / 2 - 1))⁻¹ := by
          rw [div_eq_mul_inv (r ^ 2) 2,
            Real.mul_rpow (sq_nonneg r) (inv_nonneg.mpr zero_le_two),
            Real.inv_rpow zero_le_two, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
            show (2 : ℕ) * ((n : ℝ) / 2 - 1) = (n : ℝ) - 2 by push_cast; ring]
        rw [hr_pow]
        set c2 : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2 - 1)
        have h2c : c2 * c2⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne'
        have hrc : r * r ^ ((n : ℝ) - 2) = r ^ ((n : ℝ) - 1) := by
          calc r * r ^ ((n : ℝ) - 2)
              = r ^ (1 : ℝ) * r ^ ((n : ℝ) - 2) := by rw [Real.rpow_one]
            _ = r ^ ((n : ℝ) - 1) := by rw [← Real.rpow_add hr_pos]; congr 1; ring
        calc r ^ ((n : ℝ) - 1) * Real.exp (-r ^ 2 / 2)
            = (c2 * c2⁻¹) * ((r * r ^ ((n : ℝ) - 2)) * Real.exp (-(r ^ 2 / 2))) := by
              rw [h2c, one_mul, hrc, neg_div]
          _ = r * (c2 * (Real.exp (-(r ^ 2 / 2)) * (r ^ ((n : ℝ) - 2) * c2⁻¹))) := by ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hcs, ← hcov]
      have hs_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
      have hint_g := (Real.GammaIntegral_convergent hs_pos).const_mul
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 1))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))),
        integral_const_mul, ← Real.Gamma_eq_integral hs_pos]
    rw [hrad_1d] at hlint_num
    -- Convert `hlint_num` to Bochner integral of `2 * |⟪x, gradient g y⟫|^2 * exp(-g y ^ 2 / 2)`
    have hcongr_vol : ∀ y : E,
        |⟪x, gradient (gauge (K : Set E)) y⟫| ^ 2 *
          Real.exp (-gauge (K : Set E) y) * η (gauge (K : Set E) y) =
          |⟪x, gradient (gauge (K : Set E)) y⟫| ^ 2 *
            Real.exp (-gauge (K : Set E) y ^ 2 / 2) := fun y ↦ by
      dsimp [η]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hcongr_vol] at hlint_num
    have hg_cont := continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
    have hgrad_meas := measurable_gradient g
    have hfn_meas : Measurable (fun y : E ↦
        |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y ^ 2 / 2)) :=
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
        hgrad_meas).pow_const 2).mul
        (Real.continuous_exp.comp ((hg_cont.pow 2).neg.div_const 2)).measurable
    have hint_g2 : Integrable (fun y : E ↦
        |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y ^ 2 / 2)) volume :=
      ⟨hfn_meas.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
          (by rw [hlint_num]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
    have hval_g2 : ∫ y : E, |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y ^ 2 / 2) =
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) *
          (volume.real (K : Set E) * lyzSupportSq K x) := by
      have hlyz_nn : 0 ≤ volume.real (K : Set E) * lyzSupportSq K x := by
        rw [lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq K hK x]
        positivity
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_g2 (ae_of_all _ fun _ ↦ by positivity),
        hlint_num,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (Real.Gamma_pos_of_pos (by positivity)).le),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
          (Real.Gamma_pos_of_pos (by positivity)).le) hlyz_nn)]
    have hae_num : (fun y : E ↦
        |⟪x, gradient φ y⟫| ^ 2 *
          ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) =ᵐ[volume]
        fun y ↦ 2 * (|⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y ^ 2 / 2)) := by
      filter_upwards [hgrad_φ_ae] with y ⟨hy0, _, hgr, hlt⟩
      have hgy_pos : 0 < g y := (ConvexBody.gauge_pos_iff hK).mpr hy0
      have hgy_ne : g y ≠ 0 := hgy_pos.ne'
      rw [hlt, hgr, real_inner_smul_right, abs_mul, abs_of_pos hgy_pos, mul_pow]
      dsimp only [φ]
      field_simp [hgy_ne]
    rw [lyzExponent_eq_integral_gradient hφ x, hfv, integral_congr_ae hae_num,
      integral_const_mul, hval_g2, gauge_lyzEllipsoidBody_sq K hK x]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrec_G : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
      Real.Gamma_add_one (by positivity)
    have hpow2 : (2 : ℝ) ^ ((n : ℝ) / 2) = 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) := by
      conv_lhs => rw [show (n : ℝ) / 2 = 1 + ((n : ℝ) / 2 - 1) by ring,
        Real.rpow_add two_pos, Real.rpow_one]
    have hG_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2_ne : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [hrec_G, hpow2]
    field_simp [hn_pos.ne', hG_ne, h2_ne, hvol_pos.ne']
    ring

/-- **Property 4.2** (`\label{Property.|x|K}`, `L574--620`): for every $K \in \mathcal{K}_o^n$ and
$f(x) = e^{-\|x\|_K^2 / 2}$,
$$\Gamma_{-2} f(x) = e^{-\frac{\|x\|_{\Gamma_{-2} K}^2}{2}}.$$ -/
theorem functionalLyzEllipsoid_exp_neg_half_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (x : EuclideanSpace ℝ (Fin n)) :
    functionalLyzEllipsoid (fun y ↦ gauge (K : Set _) y ^ 2 / 2) x =
      Real.exp (-gauge (lyzEllipsoidBody K hK : Set _) x ^ 2 / 2) := by
  rw [functionalLyzEllipsoid_def, lyzExponent_half_gauge_sq K hK x, neg_div]

/-- Linear-gauge LYZ exponent (`L870--895`): for $n \ge 1$, $K \in \mathcal{K}_o^n$, and $c_0 > 0$,
$$-\log \Gamma_{-2}(e^{-\|\cdot\|_K + c_0})(x) = \frac{n}{8 c_0^2} \|x\|_{\Gamma_{-2} K}^2.$$ -/
theorem lyzExponent_gauge_sub {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (x : EuclideanSpace ℝ (Fin n)) :
    lyzExponent (fun y ↦ gauge (K : Set _) y - c₀) x =
      ((n : ℝ) / (8 * c₀ ^ 2)) * gauge (lyzEllipsoidBody K hK : Set _) x ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let g := gauge (K : Set E)
  let φ : E → ℝ := fun y ↦ g y - c₀
  have hφ : IsLogConcavePotential φ := (isLogConcavePotential_half_gauge_sq_and_sub K hK c₀).2
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hvol_pos : 0 < volume.real (K : Set E) := volume_real_pos_of_zero_mem_interior K hK
  have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
  have hgrad_φ_ae : ∀ᵐ y : E ∂volume,
      gradient φ y = gradient g y ∧ (legendreTransform φ (gradient φ y)).toReal = c₀ := by
    filter_upwards [hne0_ae,
      ae_differentiableAt_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1] with y hy0 hd
    have hfd : HasFDerivAt φ (fderiv ℝ g y) y := hd.hasFDerivAt.sub_const c₀
    have hgrad_eq : gradient φ y = gradient g y := by
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hfd.fderiv, ← inner_gradient_left]
    have hlt_eq : (legendreTransform φ (gradient φ y)).toReal = c₀ := by
      have hd_φ : DifferentiableAt ℝ φ y := hfd.differentiableAt
      rw [legendreTransform_gradient_eq hφ.convexOn hd_φ, EReal.toReal_coe, hgrad_eq,
        (gradient_gauge_properties K hK hy0 hd).1]
      dsimp [φ]; ring
    exact ⟨hgrad_eq, hlt_eq⟩
  -- 1. `firstVariation φ φ = c₀ * exp(c₀) * n! * |K|` (`L893`)
  have hfv : firstVariation φ φ =
      c₀ * Real.exp c₀ * (n.factorial : ℝ) * volume.real (K : Set E) := by
    have hlsc : Measurable (fun z ↦ (legendreTransform φ z).toReal) :=
      (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
    rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc.aestronglyMeasurable]
    have hae_fv : (fun y : E ↦ Real.exp (-φ y) • (legendreTransform φ (gradient φ y)).toReal) =ᵐ[
        volume] fun y ↦ (c₀ * Real.exp c₀) * Real.exp (-g y) := by
      filter_upwards [hgrad_φ_ae] with y ⟨_, hlt⟩
      rw [smul_eq_mul, hlt]; dsimp [φ]
      rw [show -(g y - c₀) = c₀ + -g y by ring, Real.exp_add]
      ring
    rw [integral_congr_ae hae_fv, integral_const_mul, (integral_exp_neg_gauge K hK).2]
    ring
  -- 2. Numerator via `lintegral_inner_gradient_gauge_sq_mul_exp` with `η = 1` (`L884`)
  have hlint_num := lintegral_inner_gradient_gauge_sq_mul_exp hn K hK measurable_const
    (fun _ _ ↦ zero_le_one) x
  simp only [mul_one] at hlint_num
  have hrad_1d : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r))) =
      ENNReal.ofReal (((n - 1).factorial : ℝ)) := by
    have hs_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) + 1 := by positivity
    have hcongr_r : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1) * Real.exp (-r)) =
          ENNReal.ofReal (Real.exp (-r) * r ^ ((((n - 1 : ℕ) : ℝ) + 1) - 1)) := fun r _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hs_pos)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _)),
      ← Real.Gamma_eq_integral hs_pos, Real.Gamma_nat_eq_factorial]
  rw [hrad_1d] at hlint_num
  have hg_cont := continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
  have hfn_meas : Measurable (fun y : E ↦ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y)) :=
    (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
      (measurable_gradient g)).pow_const 2).mul
      (Real.continuous_exp.comp hg_cont.neg).measurable
  have hint_g1 : Integrable (fun y : E ↦ |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y)) volume :=
    ⟨hfn_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
        (by rw [hlint_num]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  have hval_g1 : ∫ y : E, |⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y) =
      ((n - 1).factorial : ℝ) * (volume.real (K : Set E) * lyzSupportSq K x) := by
    have hlyz_nn : 0 ≤ volume.real (K : Set E) * lyzSupportSq K x := by
      rw [lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq K hK x]; positivity
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_g1 (ae_of_all _ fun _ ↦ by positivity),
      hlint_num, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hlyz_nn)]
  have hae_num : (fun y : E ↦
      |⟪x, gradient φ y⟫| ^ 2 *
        ((legendreTransform φ (gradient φ y)).toReal)⁻¹ * Real.exp (-φ y)) =ᵐ[volume]
      fun y ↦ (c₀⁻¹ * Real.exp c₀) * (|⟪x, gradient g y⟫| ^ 2 * Real.exp (-g y)) := by
    filter_upwards [hgrad_φ_ae] with y ⟨hgr, hlt⟩
    rw [hlt, hgr]; dsimp [φ]
    rw [show -(g y - c₀) = c₀ + -g y by ring, Real.exp_add]
    ring
  rw [lyzExponent_eq_integral_gradient hφ x, hfv, integral_congr_ae hae_num,
    integral_const_mul, hval_g1, gauge_lyzEllipsoidBody_sq K hK x]
  have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hkm1_ne : (((n - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_ne : Real.exp c₀ ≠ 0 := (Real.exp_pos c₀).ne'
  rw [hn_fac]
  field_simp [hc₀.ne', hexp_ne, hkm1_ne, hn_ne, hvol_pos.ne']

/-- Total mass of $\Gamma_{-2}(e^{-\|\cdot\|_K + 1})$ (`L898`):
$$J\!\left(\Gamma_{-2}(e^{-\|\cdot\|_K + 1})\right)
  = \left(\frac{8}{n}\right)^{n/2} \Gamma\!\left(\frac{n}{2} + 1\right) |\Gamma_{-2} K|.$$ -/
theorem totalMass_functionalLyzEllipsoid_gauge_sub_one {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    Integrable (functionalLyzEllipsoid
      (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - 1)) volume ∧
      totalMass (functionalLyzEllipsoid
        (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - 1)) =
        ((8 : ℝ) / n) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
          volume.real (lyzEllipsoidBody K hK : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0L := zero_mem_interior_lyzEllipsoidBody K hK
  have hrad := integral_exp_neg_mul_gauge_sq (lyzEllipsoidBody K hK) h0L
    (c := (n : ℝ) / 8) (div_pos hn_pos (by norm_num))
  have heq : functionalLyzEllipsoid
      (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - 1) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-((n : ℝ) / 8) * gauge (lyzEllipsoidBody K hK : Set _) x ^ 2) := by
    ext x
    rw [functionalLyzEllipsoid_def, lyzExponent_gauge_sub hn K hK zero_lt_one x]
    congr 1; ring
  have hpow : ((n : ℝ) / 8) ^ (-(n : ℝ) / 2) = ((8 : ℝ) / n) ^ ((n : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (div_nonneg hn_pos.le (by norm_num)),
      ← Real.inv_rpow (div_nonneg hn_pos.le (by norm_num)), inv_div]
  rw [heq, totalMass_def]
  exact ⟨hrad.1, hpow ▸ hrad.2⟩

/-- Classical LYZ ellipsoid of the Euclidean unit ball: $\Gamma_{-2} B^n = B^n$ (`L623`). -/
theorem lyzEllipsoidBody_unitBall (n : ℕ) :
    lyzEllipsoidBody (ConvexBody.unitBall n) (ConvexBody.zero_mem_interior_unitBall n) =
      ConvexBody.unitBall n := by
  cases n with
  | zero =>
    apply ConvexBody.ext; ext x
    simp [Subsingleton.elim x 0, mem_lyzEllipsoidBody_iff, lyzSupportSq_def]
  | succ m =>
    let n := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    have hball_eq : ConvexBody.unitBall n = ConvexBody.lpUnitBall n 2 one_le_two := by
      apply ConvexBody.ext; ext x
      change x ∈ ConvexBody.unitBall n ↔ x ∈ ConvexBody.lpUnitBall n 2 one_le_two
      rw [ConvexBody.mem_unitBall, ConvexBody.mem_lpUnitBall]
      have hsq : ∑ i : Fin n, |x i| ^ (2 : ℝ) = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs]
      rw [hsq]
      exact ⟨fun h ↦ pow_le_one₀ (norm_nonneg x) h,
        fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using h)⟩
    have hlyz_sq : ∀ x : EuclideanSpace ℝ (Fin n),
        lyzSupportSq (ConvexBody.unitBall n) x = ‖x‖ ^ 2 := fun x ↦ by
      rw [lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq _
        (ConvexBody.zero_mem_interior_unitBall n) x]
      have hprob := ConvexBody.lpProjectionSupport_rpow_lpUnitBall_symGenGammaLaw hn one_le_two
        one_lt_two x
      rw [← hball_eq, Real.rpow_two,
        ConvexBody.integral_sq_sum_pi_symGenGammaLaw n one_lt_two x,
        ProbabilityTheory.integral_rpow_abs_symGenGammaLaw one_lt_two (by norm_num)] at hprob
      rw [hprob, ConvexBody.lpProjectionFactor_def,
        ConvexBody.lpProjectionNormConst_eq one_lt_two,
        ConvexBody.volume_real_unitBall_eq n, ConvexBody.unitBallVol_def,
        volume_real_unitBall_eq n, unitBallVolume_def]
      have hexp1 : ((n : ℝ) - 1 + (2 - 1) * (2 - 1)) / 2 + 1 = (n : ℝ) / 2 + 1 := by ring
      have hexp2 : (1 : ℝ) / 2 + 2 * (2 - 1) / 2 = (1 / 2 : ℝ) + 1 := by ring
      rw [hexp1, hexp2, show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, one_mul,
        show (2 : ℝ) - 1 = 1 by norm_num, div_one,
        Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num), Real.Gamma_one_half_eq,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
        one_div_mul_eq_div]
      have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have hG_ne : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGhalf_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      field_simp [hpi_ne, hG_ne, hGhalf_ne]
    apply ConvexBody.ext; ext x
    change x ∈ lyzEllipsoidBody _ _ ↔ x ∈ ConvexBody.unitBall n
    rw [mem_lyzEllipsoidBody_iff, hlyz_sq x, ConvexBody.mem_unitBall]
    exact ⟨fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa using h),
      fun h ↦ pow_le_one₀ (norm_nonneg x) h⟩

/-- **Corollary 4.2** (`L624--629`): the standard Gaussian $\gamma_n(x) = e^{-\|x\|^2 / 2}$ is a
fixed point of $\Gamma_{-2}$:
$$\Gamma_{-2}(e^{-\|\cdot\|^2 / 2})(x) = e^{-\frac{\|x\|^2}{2}}.$$ -/
theorem functionalLyzEllipsoid_gaussian {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    functionalLyzEllipsoid (fun y ↦ ‖y‖ ^ 2 / 2) x = Real.exp (-‖x‖ ^ 2 / 2) := by
  have hgauge_ball : ∀ y : EuclideanSpace ℝ (Fin n),
      gauge (ConvexBody.unitBall n : Set _) y = ‖y‖ := fun y ↦ by
    rw [(ConvexBody.unitBall n).gauge_eq_innerSupportFun_polarBody
      (ConvexBody.zero_mem_interior_unitBall n)]
    have hpol : (ConvexBody.unitBall n).polarBody (ConvexBody.zero_mem_interior_unitBall n) =
        ConvexBody.unitBall n := by
      apply ConvexBody.ext; ext z
      change z ∈ (ConvexBody.unitBall n).polarBody _ ↔ z ∈ ConvexBody.unitBall n
      rw [ConvexBody.mem_polarBody, ConvexBody.mem_unitBall]
      constructor
      · intro hz
        by_cases hz0 : z = 0
        · simp [hz0]
        · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hm : ‖z‖⁻¹ • z ∈ ConvexBody.unitBall n := by
            rw [ConvexBody.mem_unitBall, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
          have hle := hz _ hm
          rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            inv_mul_cancel_left₀ hz_pos.ne'] at hle
      · intro hz w hw
        rw [ConvexBody.mem_unitBall] at hw
        calc ⟪w, z⟫ ≤ ‖w‖ * ‖z‖ := real_inner_le_norm w z
          _ ≤ 1 * 1 := mul_le_mul hw hz (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
    rw [hpol, ConvexBody.innerSupportFun_unitBall]
  have hpot : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2) =
      fun y ↦ gauge (ConvexBody.unitBall n : Set _) y ^ 2 / 2 := by
    ext y; rw [hgauge_ball y]
  rw [hpot, functionalLyzEllipsoid_exp_neg_half_gauge_sq (ConvexBody.unitBall n)
    (ConvexBody.zero_mem_interior_unitBall n) x, lyzEllipsoidBody_unitBall n, hgauge_ball x]

end Papers.arxiv_2310_12413
