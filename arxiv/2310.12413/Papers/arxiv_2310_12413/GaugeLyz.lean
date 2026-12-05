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

public import Papers.arxiv_2310_12413.LyzEllipsoid

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Minkowski Gauge Calculus and Radial Volume Integrals

This module develops the Minkowski gauge calculus and radial Cavalieri/Tonelli volume integrals for
origin-interior convex bodies $K \in \mathcal{K}_o^n$ used in Section 4 (`L581--620`) and Section 5
(`L870--898`) of Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for log-concave
functions* (`arXiv:2310.12413`):

- **Gauge calculus**: convexity and Lipschitz continuity of $\|x\|_K$
  (`convexOn_and_lipschitz_gauge`), Euler homogeneity, unit polar-norm, and $0$-homogeneity of
  $\nabla \|x\|_K$ (`gradient_gauge_properties`), and Legendre transforms of
  $\frac{1}{2}\|x\|_K^2$ and $\|x\|_K - c_0$ (`legendreTransform_half_gauge_sq`,
  `legendreTransform_gauge_sub`).
- **Radial volume integrals**: exact integrals $\int_{\mathbb{R}^n} e^{-\|y\|_K} \, \mathrm{d}y =
  n! |K|$ (`integral_exp_neg_gauge`), $\int_{\mathbb{R}^n} e^{-c \|y\|_K^2} \, \mathrm{d}y =
  c^{-n/2} \Gamma(n/2 + 1) |K|$ (`integral_exp_neg_mul_gauge_sq`), second-moment identity
  (`integral_gauge_sq_exp_neg_half_gauge_sq`), and `IsLogConcavePotential` membership
  (`isLogConcavePotential_half_gauge_sq_and_sub`).

## Main declarations

- `Papers.arxiv_2310_12413.convexOn_and_lipschitz_gauge`,
  `Papers.arxiv_2310_12413.gradient_gauge_properties`
- `Papers.arxiv_2310_12413.legendreTransform_half_gauge_sq`,
  `Papers.arxiv_2310_12413.legendreTransform_gauge_sub`
- `Papers.arxiv_2310_12413.integral_exp_neg_gauge`,
  `Papers.arxiv_2310_12413.integral_exp_neg_mul_gauge_sq`,
  `Papers.arxiv_2310_12413.integral_gauge_sq_exp_neg_half_gauge_sq`,
  `Papers.arxiv_2310_12413.isLogConcavePotential_half_gauge_sq_and_sub`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 4 (`L581--615`) and
Section 5 (`L870--898`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Pointwise RealInnerProductSpace
  symmDiff Topology

/-! ### 1. Minkowski gauge calculus and radial volume integrals -/

/-- Convexity and global Lipschitz continuity of `gauge (K : Set E)` for an origin-interior
convex body $K \in \mathcal{K}_o^n$. -/
theorem convexOn_and_lipschitz_gauge {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    ConvexOn ℝ Set.univ (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∃ L : NNReal, LipschitzWith L (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) := by
  let P := K.polarBody hK
  have hg_eq : gauge (K : Set (EuclideanSpace ℝ (Fin n))) = P.innerSupportFun :=
    funext fun y ↦ K.gauge_eq_innerSupportFun_polarBody hK y
  rw [hg_eq]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, ?_⟩
  · simp only [P.innerSupportFun_eq_supportFun_toDual, map_add, map_smul]
    calc P.supportFun (a • InnerProductSpace.toDual ℝ _ x + b • InnerProductSpace.toDual ℝ _ y)
        ≤ P.supportFun (a • InnerProductSpace.toDual ℝ _ x) +
            P.supportFun (b • InnerProductSpace.toDual ℝ _ y) := P.supportFun_add_le _ _
      _ = a * P.supportFun (InnerProductSpace.toDual ℝ _ x) +
            b * P.supportFun (InnerProductSpace.toDual ℝ _ y) := by
          rw [P.supportFun_smul_of_nonneg _ ha, P.supportFun_smul_of_nonneg _ hb]
  · refine ⟨⟨sSup ((‖·‖) '' (P : Set (EuclideanSpace ℝ (Fin n)))), P.sSup_norm_image_nonneg⟩,
      LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm, P.innerSupportFun_eq_supportFun_toDual,
      P.innerSupportFun_eq_supportFun_toDual]
    have h := P.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ _ u)
      (InnerProductSpace.toDual ℝ _ v)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at h

/-- Euler homogeneity, unit polar-norm, and $0$-homogeneity of $\nabla \|y\|_K$ at
differentiability points $y \neq 0$ (`\cite[Remark 1.7.14]{SchneiderR2014}`). -/
theorem gradient_gauge_properties {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hd : DifferentiableAt ℝ (gauge (K : Set _)) y) :
    ⟪y, gradient (gauge (K : Set _)) y⟫ = gauge (K : Set _) y ∧
      K.innerSupportFun (gradient (gauge (K : Set _)) y) = 1 ∧
      gauge (K.polarBody hK : Set _) (gradient (gauge (K : Set _)) y) = 1 ∧
      ∀ r : ℝ, 0 < r →
        DifferentiableAt ℝ (gauge (K : Set _)) (r • y) ∧
          gradient (gauge (K : Set _)) (r • y) = gradient (gauge (K : Set _)) y := by
  let g := gauge (K : Set (EuclideanSpace ℝ (Fin n)))
  have hg_pos : 0 < g y := (ConvexBody.gauge_pos_iff hK).mpr hy
  have heuler : ⟪y, gradient g y⟫ = g y := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ s • y) y 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
    have hcomp : HasDerivAt (fun s : ℝ ↦ g (s • y)) ⟪gradient g y, y⟫ 1 := by
      have hf : HasFDerivAt g (fderiv ℝ g y) ((1 : ℝ) • y) := by
        simpa [one_smul] using hd.hasFDerivAt
      have hc := hf.comp_hasDerivAt (1 : ℝ) hcurve
      rwa [← inner_gradient_left] at hc
    have heq_pos : (fun s : ℝ ↦ g (s • y)) =ᶠ[𝓝 (1 : ℝ)] fun s : ℝ ↦ s * g y := by
      filter_upwards [lt_mem_nhds zero_lt_one] with s hs
      dsimp only [g]
      rw [gauge_smul_of_nonneg hs.le y, smul_eq_mul]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * g y) (g y) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (g y)
    rw [real_inner_comm]
    exact hcomp.unique (hlin.congr_of_eventuallyEq heq_pos)
  have hsupp_eq1 : K.innerSupportFun (gradient g y) = 1 := by
    refine le_antisymm ?_ ?_
    · refine K.innerSupportFun_le_iff.mpr fun z hz ↦ ?_
      have hgz : g z ≤ 1 := (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr
        (by simpa [one_smul] using hz)
      have hcurve : HasDerivAt (fun s : ℝ ↦ y + s • z) z 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add y
      have hcomp : HasDerivAt (fun s : ℝ ↦ g (y + s • z)) ⟪gradient g y, z⟫ 0 := by
        have hf : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • z) := by simpa using hd.hasFDerivAt
        have hc := hf.comp_hasDerivAt (0 : ℝ) hcurve
        rwa [← inner_gradient_left] at hc
      have hsub_add : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin n), g (w₁ + w₂) ≤ g w₁ + g w₂ :=
          fun w₁ w₂ ↦ by
        dsimp [g]
        rw [K.gauge_eq_innerSupportFun_polarBody hK, K.gauge_eq_innerSupportFun_polarBody hK,
          K.gauge_eq_innerSupportFun_polarBody hK,
          ConvexBody.innerSupportFun_eq_supportFun_toDual,
          ConvexBody.innerSupportFun_eq_supportFun_toDual,
          ConvexBody.innerSupportFun_eq_supportFun_toDual, map_add]
        exact (K.polarBody hK).supportFun_add_le _ _
      have hslope : ∀ᶠ s : ℝ in 𝓝[>] 0,
          s⁻¹ • (g (y + (0 + s) • z) - g (y + (0 : ℝ) • z)) ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_le_iff₀ hs, mul_one]
        calc g (y + s • z) - g y ≤ g (s • z) := sub_le_iff_le_add'.mpr (hsub_add y (s • z))
          _ = s * g z := by dsimp only [g]; rw [gauge_smul_of_nonneg hs.le z, smul_eq_mul]
          _ ≤ s * 1 := mul_le_mul_of_nonneg_left hgz hs.le
          _ = s := mul_one s
      rw [real_inner_comm]
      exact le_of_tendsto hcomp.tendsto_slope_zero_right hslope
    · let z₀ : EuclideanSpace ℝ (Fin n) := (g y)⁻¹ • y
      have hz₀_mem : z₀ ∈ K := by
        change z₀ ∈ (K : Set _)
        have hgz₀ : g z₀ ≤ 1 := by
          dsimp [z₀, g]
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul,
            inv_mul_cancel₀ hg_pos.ne']
        have hmem := (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mp hgz₀
        rwa [one_smul] at hmem
      have hinner_z₀ : ⟪z₀, gradient g y⟫ = 1 := by
        dsimp [z₀]
        rw [real_inner_smul_left, heuler, inv_mul_cancel₀ hg_pos.ne']
      exact hinner_z₀ ▸ K.inner_le_innerSupportFun (gradient g y) hz₀_mem
  have hpolar_eq1 : gauge (K.polarBody hK : Set _) (gradient g y) = 1 := by
    rw [K.gauge_polarBody_eq_innerSupportFun hK, hsupp_eq1]
  refine ⟨heuler, hsupp_eq1, hpolar_eq1, fun r hr ↦ ?_⟩
  have hscale' : g = r • fun w ↦ g (r⁻¹ • w) := by
    ext w
    dsimp only [g, Pi.smul_apply]
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hr.ne']
  let L_inv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hd_ry : HasFDerivAt g (r • (fderiv ℝ g y).comp L_inv) (r • y) := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ g (r⁻¹ • w))
        ((fderiv ℝ g y).comp L_inv) (r • y) := by
      have hLy : L_inv (r • y) = y := by
        dsimp only [L_inv]
        rw [smul_apply, ContinuousLinearMap.id_apply, inv_smul_smul₀ hr.ne']
      have hf : HasFDerivAt g (fderiv ℝ g y) (L_inv (r • y)) :=
        hLy.symm ▸ hd.hasFDerivAt
      exact hf.comp (r • y) L_inv.hasFDerivAt
    have h2 := h1.const_smul r
    rwa [← hscale'] at h2
  refine ⟨hd_ry.differentiableAt, ?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd_ry.fderiv, smul_apply, ContinuousLinearMap.comp_apply]
  dsimp only [L_inv]
  rw [smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul,
    mul_inv_cancel₀ hr.ne', one_smul, ← inner_gradient_left]

/-- Legendre transform of $\frac{1}{2} \|x\|_K^2$ (`L591`):
$$\left(\frac{\|x\|_K^2}{2}\right)^*(z) = \frac{\|z\|_{K^\circ}^2}{2}.$$ -/
theorem legendreTransform_half_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (z : EuclideanSpace ℝ (Fin n)) :
    legendreTransform (fun x ↦ gauge (K : Set _) x ^ 2 / 2) z =
      ((gauge (K.polarBody hK : Set _) z ^ 2 / 2 : ℝ) : EReal) := by
  rw [legendreTransform_apply, K.gauge_polarBody_eq_innerSupportFun hK]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    by_cases hx0 : x = 0
    · subst hx0
      simp only [inner_zero_left, gauge_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero]
      exact div_nonneg (sq_nonneg _) zero_le_two
    · have hgx_pos : 0 < gauge (K : Set _) x := (ConvexBody.gauge_pos_iff hK).mpr hx0
      let w : EuclideanSpace ℝ (Fin n) := (gauge (K : Set _) x)⁻¹ • x
      have hw_mem : w ∈ K := by
        change w ∈ (K : Set _)
        have hgw : gauge (K : Set _) w ≤ 1 := by
          dsimp [w]
          rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx_pos.le), smul_eq_mul,
            inv_mul_cancel₀ hgx_pos.ne']
        have hm := (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mp hgw
        rwa [one_smul] at hm
      have hle_supp : ⟪w, z⟫ ≤ K.innerSupportFun z := K.inner_le_innerSupportFun z hw_mem
      have hinner_x : ⟪x, z⟫ ≤ gauge (K : Set _) x * K.innerSupportFun z := by
        have hwz : ⟪x, z⟫ = gauge (K : Set _) x * ⟪w, z⟫ := by
          dsimp [w]; rw [real_inner_smul_left, mul_inv_cancel_left₀ hgx_pos.ne']
        rw [hwz]
        exact mul_le_mul_of_nonneg_left hle_supp hgx_pos.le
      nlinarith [sq_nonneg (gauge (K : Set _) x - K.innerSupportFun z)]
  · obtain ⟨w, hwK, hw_max⟩ := K.isCompact.exists_isMaxOn K.nonempty
      ((continuous_id.inner (𝕜 := ℝ)
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ z)).continuousOn)
    have hsupp_eq : K.innerSupportFun z = ⟪w, z⟫ := by
      refine le_antisymm (K.innerSupportFun_le_iff.mpr fun x hx ↦ by simpa using hw_max hx) ?_
      exact K.inner_le_innerSupportFun z hwK
    have hsupp_nn : 0 ≤ K.innerSupportFun z := by
      have h0 : ⟪(0 : EuclideanSpace ℝ (Fin n)), z⟫ ≤ K.innerSupportFun z :=
        K.inner_le_innerSupportFun z (interior_subset hK)
      simpa using h0
    have hgw_le1 : gauge (K : Set _) w ≤ 1 :=
      (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr (by simpa [one_smul] using hwK)
    let x₀ : EuclideanSpace ℝ (Fin n) := K.innerSupportFun z • w
    refine le_trans ?_
      (le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((⟪x, z⟫ - gauge (K : Set _) x ^ 2 / 2 : ℝ) : EReal)) x₀)
    rw [EReal.coe_le_coe_iff]
    have hgx₀ : gauge (K : Set _) x₀ ≤ K.innerSupportFun z := by
      dsimp [x₀]
      rw [gauge_smul_of_nonneg hsupp_nn, smul_eq_mul]
      exact mul_le_of_le_one_right hsupp_nn hgw_le1
    have hinner_x₀ : ⟪x₀, z⟫ = K.innerSupportFun z ^ 2 := by
      dsimp [x₀]; rw [real_inner_smul_left, ← hsupp_eq, sq]
    rw [hinner_x₀]
    have hsq_le : gauge (K : Set _) x₀ ^ 2 ≤ K.innerSupportFun z ^ 2 :=
      pow_le_pow_left₀ (gauge_nonneg _) hgx₀ 2
    linarith

/-- Legendre transform of $\|x\|_K - c_0$: equals $c_0$ on $K^\circ$ and $\top$ outside
$K^\circ$. -/
theorem legendreTransform_gauge_sub {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (c₀ : ℝ) (z : EuclideanSpace ℝ (Fin n)) [Decidable (z ∈ K.polarBody hK)] :
    legendreTransform (fun x ↦ gauge (K : Set _) x - c₀) z =
      if z ∈ K.polarBody hK then (c₀ : EReal) else ⊤ := by
  rw [legendreTransform_apply]
  split_ifs with hz
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_
      have hle : ⟪x, z⟫ ≤ gauge (K : Set _) x := by
        rw [real_inner_comm, K.gauge_eq_innerSupportFun_polarBody hK]
        exact (K.polarBody hK).inner_le_innerSupportFun x hz
      linarith
    · refine le_trans ?_
        (le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((⟪x, z⟫ - (gauge (K : Set _) x - c₀) : ℝ) : EReal)) 0)
      simp
  · rw [ConvexBody.mem_polarBody] at hz
    push Not at hz
    obtain ⟨w, hwK, hwz⟩ := hz
    have hgw_le1 : gauge (K : Set _) w ≤ 1 :=
      (ConvexBody.gauge_le_iff_mem_smul hK zero_lt_one).mpr (by simpa [one_smul] using hwK)
    by_contra hne_top
    have hne_bot : (⨆ x : EuclideanSpace ℝ (Fin n),
        ((⟪x, z⟫ - (gauge (K : Set _) x - c₀) : ℝ) : EReal)) ≠ ⊥ := by
      intro hb
      have hle := le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((⟪x, z⟫ - (gauge (K : Set _) x - c₀) : ℝ) : EReal)) 0
      rw [hb, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    lift (⨆ x : EuclideanSpace ℝ (Fin n),
      ((⟪x, z⟫ - (gauge (K : Set _) x - c₀) : ℝ) : EReal)) to ℝ using ⟨hne_top, hne_bot⟩ with M hM
    let t : ℝ := (max 0 (M - c₀) + 1) / (⟪w, z⟫ - 1)
    have hd_pos : 0 < ⟪w, z⟫ - 1 := sub_pos.mpr hwz
    have ht_pos : 0 < t := div_pos (by positivity) hd_pos
    have hle_M := le_iSup (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((⟪x, z⟫ - (gauge (K : Set _) x - c₀) : ℝ) : EReal)) (t • w)
    rw [← hM, EReal.coe_le_coe_iff, real_inner_smul_left,
      gauge_smul_of_nonneg ht_pos.le, smul_eq_mul] at hle_M
    have hgt : t * gauge (K : Set _) w ≤ t := mul_le_of_le_one_right ht_pos.le hgw_le1
    have ht_mul : t * (⟪w, z⟫ - 1) = max 0 (M - c₀) + 1 := div_mul_cancel₀ _ hd_pos.ne'
    have hM_le : M - c₀ ≤ max 0 (M - c₀) := le_max_right _ _
    linarith

private lemma volume_gauge_lt {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {s : ℝ} (hs : 0 < s) :
    volume {y : EuclideanSpace ℝ (Fin n) | gauge (K : Set _) y < s} =
      ENNReal.ofReal (s ^ n) * volume (K : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hle_set : {y : E | gauge (K : Set E) y ≤ s} = s • (K : Set E) := by
    ext y; exact ConvexBody.gauge_le_iff_mem_smul hK hs
  have hint_sub : interior (s • (K : Set E)) ⊆ {y : E | gauge (K : Set E) y < s} := by
    intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    by_cases hy0 : y = 0
    · subst hy0; simpa using hs
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hgy_pos : 0 < gauge (K : Set E) y := (ConvexBody.gauge_pos_iff hK).mpr hy0
      set lam : ℝ := 1 + δ / (2 * ‖y‖)
      have hlam_gt : 1 < lam := lt_add_of_pos_right 1 (by positivity)
      have hmem_ball : lam • y ∈ Metric.ball y δ := by
        rw [Metric.mem_ball, dist_eq_norm, show lam • y - y = (δ / (2 * ‖y‖)) • y by
          dsimp [lam]; module, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp [hy_pos.ne']
        linarith
      have hle_s : gauge (K : Set E) (lam • y) ≤ s := by
        change lam • y ∈ {z : E | gauge (K : Set E) z ≤ s}
        rw [hle_set]
        exact hball hmem_ball
      rw [gauge_smul_of_nonneg (zero_lt_one.trans hlam_gt).le, smul_eq_mul] at hle_s
      exact lt_of_lt_of_le (lt_mul_of_one_lt_left hgy_pos hlam_gt) hle_s
  have hlt_sub : {y : E | gauge (K : Set E) y < s} ⊆ s • (K : Set E) := fun y hy ↦ by
    rw [← hle_set]
    have hy' : gauge (K : Set E) y < s := hy
    exact le_of_lt hy'
  have hnull_diff : volume ((s • (K : Set E)) \ interior (s • (K : Set E))) = 0 := by
    have hsub_fr : (s • (K : Set E)) \ interior (s • (K : Set E)) ⊆
        frontier (s • (K : Set E)) := fun y ⟨hy1, hy2⟩ ↦ ⟨subset_closure hy1, hy2⟩
    exact measure_mono_null hsub_fr ((K.convex.smul s).addHaar_frontier volume)
  have hvol_eq : volume {y : E | gauge (K : Set E) y < s} = volume (s • (K : Set E)) := by
    refine le_antisymm (measure_mono hlt_sub) ?_
    calc volume (s • (K : Set E))
        = volume (interior (s • (K : Set E)) ∪
            ((s • (K : Set E)) \ interior (s • (K : Set E)))) :=
          congrArg volume (union_sdiff_cancel interior_subset).symm
      _ ≤ volume (interior (s • (K : Set E))) +
            volume ((s • (K : Set E)) \ interior (s • (K : Set E))) :=
          measure_union_le _ _
      _ = volume (interior (s • (K : Set E))) := by rw [hnull_diff, add_zero]
      _ ≤ volume {y : E | gauge (K : Set E) y < s} := measure_mono hint_sub
  rw [hvol_eq, Measure.addHaar_smul_of_nonneg volume hs.le, finrank_euclideanSpace_fin]

private lemma lintegral_radial_gauge {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {F f' : ℝ → ℝ} (hf'_meas : Measurable f')
    (hftc : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (F u) = ∫⁻ s in Ioi u, ENNReal.ofReal (f' s)) :
    (∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (F (gauge (K : Set (EuclideanSpace ℝ (Fin n))) y))) =
      volume (K : Set (EuclideanSpace ℝ (Fin n))) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ n * f' s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g := gauge (K : Set E)
  have hg_meas : Measurable g :=
    (continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1).measurable
  have h1 : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (F (gauge (K : Set (EuclideanSpace ℝ (Fin n))) y)) =
        ∫⁻ s in Ioi (0 : ℝ), (Ioi (g y)).indicator (fun s ↦ ENNReal.ofReal (f' s)) s := by
    intro y
    rw [hftc (g y) (gauge_nonneg y), lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left (gauge_nonneg y)]
  simp_rw [h1]
  have hmeas_pair : Measurable (fun p : E × ℝ ↦
      (Ioi (g p.1)).indicator (fun s ↦ ENNReal.ofReal (f' s)) p.2) := by
    have hset : MeasurableSet {p : E × ℝ | g p.1 < p.2} :=
      measurableSet_lt (hg_meas.comp measurable_fst) measurable_snd
    have heq : (fun p : E × ℝ ↦ (Ioi (g p.1)).indicator (fun s ↦ ENNReal.ofReal (f' s)) p.2) =
        {p : E × ℝ | g p.1 < p.2}.indicator (fun p ↦ ENNReal.ofReal (f' p.2)) := by
      ext ⟨y, s⟩; by_cases hys : g y < s <;> simp [hys]
    rw [heq]
    exact (hf'_meas.ennreal_ofReal.comp measurable_snd).indicator hset
  rw [lintegral_lintegral_swap hmeas_pair.aemeasurable]
  have hinner : ∀ s : ℝ, s ∈ Ioi (0 : ℝ) →
      (∫⁻ y : E, (Ioi (g y)).indicator (fun s ↦ ENNReal.ofReal (f' s)) s) =
        ENNReal.ofReal (s ^ n * f' s) * volume (K : Set E) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hind_y : (fun y : E ↦ (Ioi (g y)).indicator (fun t ↦ ENNReal.ofReal (f' t)) s) =
        {y : E | g y < s}.indicator (fun _ ↦ ENNReal.ofReal (f' s)) := by
      ext y; by_cases hys : g y < s <;> simp [hys]
    rw [hind_y, lintegral_indicator (measurableSet_lt hg_meas measurable_const),
      setLIntegral_const, volume_gauge_lt K hK hs_pos, ← mul_assoc]
    congr 1
    by_cases hf0 : 0 ≤ f' s
    · rw [← ENNReal.ofReal_mul hf0, mul_comm]
    · push Not at hf0
      rw [ENNReal.ofReal_of_nonpos hf0.le,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs_pos.le n) hf0.le),
        zero_mul]
  have hsn_m : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ n * f' s)) :=
    ((measurable_id.pow_const n).mul hf'_meas).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_mul_const _ hsn_m, mul_comm]

private lemma integrable_and_integral_of_lintegral_gauge {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y)
    {C : ℝ} (hC : 0 ≤ C)
    (hlint : (∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f y)) =
      volume (K : Set (EuclideanSpace ℝ (Fin n))) * ENNReal.ofReal C) :
    Integrable f volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), f y =
        C * volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hfin : volume (K : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hint : Integrable f volume :=
    ⟨hf_cont.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr
        (by rw [hlint]; exact ENNReal.mul_lt_top hfin.lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.toReal_ofReal (integral_nonneg hf_nn),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
    hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, mul_comm, measureReal_def]

private lemma lintegral_pow_mul_exp_neg_Ioi (n : ℕ) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ n * Real.exp (-s))) =
      ENNReal.ofReal (n.factorial : ℝ) := by
  have hs_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcongr : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n * Real.exp (-s)) =
        ENNReal.ofReal (Real.exp (-s) * s ^ (((n : ℝ) + 1) - 1)) := fun s _ ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    ← ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hs_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _)),
    ← Real.Gamma_eq_integral hs_pos, Real.Gamma_nat_eq_factorial]

/-- Radial integral $\int_{\mathbb{R}^n} e^{-\|y\|_K} \, \mathrm{d}y = n! \, |K|$. -/
theorem integral_exp_neg_gauge {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-gauge (K : Set _) y)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-gauge (K : Set _) y) =
        (n.factorial : ℝ) * volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hftc : ∀ u : ℝ, 0 ≤ u →
      ENNReal.ofReal (Real.exp (-u)) = ∫⁻ s in Ioi u, ENNReal.ofReal (Real.exp (-s)) := by
    intro u _
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi u) := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) u
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le),
      integral_exp_neg_Ioi u]
  have hf'_m : Measurable (fun s : ℝ ↦ Real.exp (-s)) :=
    Real.continuous_exp.measurable.comp measurable_neg
  have hlint := lintegral_radial_gauge K hK hf'_m hftc
  rw [lintegral_pow_mul_exp_neg_Ioi n] at hlint
  have hg_c : Continuous (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
  exact integrable_and_integral_of_lintegral_gauge K
    (Real.continuous_exp.comp (continuous_neg.comp hg_c))
    (fun _ ↦ (Real.exp_pos _).le) (Nat.cast_nonneg _) hlint

private lemma hftc_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (Real.exp (-c * u ^ 2)) =
      ∫⁻ s in Ioi u, ENNReal.ofReal (2 * c * s * Real.exp (-c * s ^ 2)) := by
  have hint_s : IntegrableOn (fun s : ℝ ↦ 2 * c * s * Real.exp (-c * s ^ 2)) (Ioi u) := by
    have h0 : IntegrableOn (fun s : ℝ ↦ s ^ (1 : ℝ) * Real.exp (-c * s ^ 2)) (Ioi u) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq hc (s := 1) (by norm_num)).mono_set
        (Ioi_subset_Ioi hu)
    refine IntegrableOn.congr_fun (h0.const_mul (2 * c)) (fun s _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_one]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
      have : 0 ≤ s := le_trans hu (le_of_lt hs); positivity)]
  congr 1
  have htend : Tendsto (fun R : ℝ ↦ -Real.exp (-c * R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -c * R ^ 2) atTop atBot :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hderiv : ∀ s ∈ Ici u,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-c * x ^ 2))
        (2 * c * s * Real.exp (-c * s ^ 2)) s := fun s _ ↦ by
    have hd := (HasDerivAt.exp (((hasDerivAt_pow 2 s).const_mul (-c)))).neg
    convert hd using 1; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_s htend]
  ring

private lemma lintegral_pow_mul_exp_neg_mul_sq_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n * (2 * c * s * Real.exp (-c * s ^ 2)))) =
      ENNReal.ofReal (c ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  let φ : ℝ → ℝ := fun s ↦ c * s ^ 2
  let φ' : ℝ → ℝ := fun s ↦ 2 * c * s
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := fun s _ ↦ by
    have hd : HasDerivAt φ (φ' s) s := by
      convert (hasDerivAt_pow 2 s).const_mul c using 1
      dsimp [φ']; ring
    exact hd.hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioi (0 : ℝ)) := fun a ha b _ hab ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt ha) hab 2) hc.le
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, φ]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ mul_pos hc (pow_pos hs 2), fun ht ↦ ?_⟩
    refine ⟨Real.sqrt (t / c), Real.sqrt_pos.mpr (div_pos ht hc), ?_⟩
    rw [Real.sq_sqrt (div_pos ht hc).le, mul_div_cancel₀ _ hc.ne']
  let G : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (c ^ (-(n : ℝ) / 2) * (Real.exp (-t) * t ^ (((n : ℝ) / 2 + 1) - 1)))
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    hφ_deriv hφ_mono G
  rw [hφ_img] at hcov
  have hcongr_s : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n * (2 * c * s * Real.exp (-c * s ^ 2))) =
        ENNReal.ofReal (φ' s) * G (φ s) := fun s hs ↦ by
    have hs_pos : 0 < s := hs
    dsimp only [φ, φ', G]
    rw [add_sub_cancel_right, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsrpow : (s ^ 2) ^ ((n : ℝ) / 2) = s ^ n := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
        show (2 : ℕ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast s n]
    rw [Real.mul_rpow hc.le (sq_nonneg s), hsrpow]
    have hc_cancel : c ^ (-(n : ℝ) / 2) * c ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hc, neg_div, neg_add_cancel, Real.rpow_zero]
    calc s ^ n * (2 * c * s * Real.exp (-c * s ^ 2))
        = (c ^ (-(n : ℝ) / 2) * c ^ ((n : ℝ) / 2)) *
            ((2 * c * s) * Real.exp (-(c * s ^ 2)) * s ^ n) := by
          rw [hc_cancel, one_mul, neg_mul]; ring
      _ = 2 * c * s *
            (c ^ (-(n : ℝ) / 2) *
              (Real.exp (-(c * s ^ 2)) * (c ^ ((n : ℝ) / 2) * s ^ n))) := by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_s, ← hcov]
  have hs_pos : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  have hint_g := (Real.GammaIntegral_convergent hs_pos).const_mul (c ^ (-(n : ℝ) / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg hc.le _)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))),
    integral_const_mul, ← Real.Gamma_eq_integral hs_pos]

/-- Radial Gaussian integral $\int_{\mathbb{R}^n} e^{-c \|y\|_K^2} \, \mathrm{d}y =
c^{-n/2} \Gamma(n/2 + 1) |K|$ for $c > 0$. -/
theorem integral_exp_neg_mul_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-c * gauge (K : Set _) y ^ 2)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-c * gauge (K : Set _) y ^ 2) =
        c ^ (-(n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hf'_meas : Measurable (fun s : ℝ ↦ 2 * c * s * Real.exp (-c * s ^ 2)) :=
    ((measurable_const.mul measurable_id).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
  have hlint := lintegral_radial_gauge K hK hf'_meas fun _ hu ↦ hftc_exp_neg_mul_sq hc hu
  rw [lintegral_pow_mul_exp_neg_mul_sq_Ioi n hc] at hlint
  have hg_c : Continuous (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
  exact integrable_and_integral_of_lintegral_gauge K
    (Real.continuous_exp.comp (continuous_const.mul (hg_c.pow 2)))
    (fun _ ↦ (Real.exp_pos _).le)
    (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.Gamma_pos_of_pos (by positivity)).le) hlint

private lemma hftc_sq_add_two_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal ((u ^ 2 + 2) * Real.exp (-u ^ 2 / 2)) =
      ∫⁻ s in Ioi u, ENNReal.ofReal (s ^ 3 * Real.exp (-s ^ 2 / 2)) := by
  have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ 3 * Real.exp (-s ^ 2 / 2)) (Ioi u) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (3 : ℝ) * Real.exp (-(1 / 2 : ℝ) * s ^ 2))
        (Ioi u) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
        (s := 3) (by norm_num)).mono_set (Ioi_subset_Ioi hu)
    refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
      have : 0 ≤ s := le_trans hu (le_of_lt hs); positivity)]
  congr 1
  have htend : Tendsto (fun R : ℝ ↦ -((R ^ 2 + 2) * Real.exp (-R ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -(1 / 4 : ℝ) * R ^ 2) atTop atBot :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num)
    have h0 : Tendsto (fun R : ℝ ↦ 6 * Real.exp (-(1 / 4 : ℝ) * R ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 6
    have hsqz : Tendsto (fun R : ℝ ↦ (R ^ 2 + 2) * Real.exp (-R ^ 2 / 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h0
      filter_upwards [Filter.Ici_mem_atTop (2 : ℝ)] with R hR
      have hexp_ge : R ^ 2 / 4 + 1 ≤ Real.exp (R ^ 2 / 4) := by
        linarith [Real.add_one_le_exp (R ^ 2 / 4)]
      have hR2 : R ^ 2 + 2 ≤ 6 * Real.exp (R ^ 2 / 4) := by nlinarith [mem_Ici.mp hR]
      calc (R ^ 2 + 2) * Real.exp (-R ^ 2 / 2)
          ≤ 6 * Real.exp (R ^ 2 / 4) * Real.exp (-R ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hR2 (Real.exp_pos _).le
        _ = 6 * Real.exp (-(1 / 4 : ℝ) * R ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using hsqz.neg
  have hderiv : ∀ s ∈ Ici u,
      HasDerivAt (fun x : ℝ ↦ -((x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)))
        (s ^ 3 * Real.exp (-s ^ 2 / 2)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
        (Real.exp (-s ^ 2 / 2) * (-s)) s := by
      have h_in : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-s) s := by
        have h := ((hasDerivAt_pow 2 s).const_mul (-1 : ℝ)).div_const 2
        refine (h.congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by dsimp; ring)).congr_deriv ?_
        dsimp; ring
      exact HasDerivAt.exp h_in
    convert (hd1.mul hd2).neg using 1
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_s htend]
  ring

private lemma lintegral_pow_mul_cube_exp_Ioi (n : ℕ) :
    (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n * (s ^ 3 * Real.exp (-s ^ 2 / 2)))) =
      ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ ((n : ℝ) / 2) *
        Real.Gamma ((n : ℝ) / 2 + 1)) := by
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 / 2
  let φ' : ℝ → ℝ := fun s ↦ s
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Ioi 0) s := fun s _ ↦ by
    have hd : HasDerivAt φ (φ' s) s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1
      dsimp [φ']; ring
    exact hd.hasDerivWithinAt
  have hφ_mono : MonotoneOn φ (Ioi (0 : ℝ)) := fun a ha b _ hab ↦
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ha) hab 2) zero_le_two
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, φ]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ div_pos (pow_pos hs 2) two_pos, fun ht ↦ ?_⟩
    refine ⟨Real.sqrt (2 * t), Real.sqrt_pos.mpr (mul_pos two_pos ht), ?_⟩
    rw [Real.sq_sqrt (mul_pos two_pos ht).le, mul_div_cancel_left₀ _ two_ne_zero]
  let G : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2 + 1) *
      (Real.exp (-t) * t ^ (((n : ℝ) / 2 + 2) - 1)))
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    hφ_deriv hφ_mono G
  rw [hφ_img] at hcov
  have hcongr_s : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ n * (s ^ 3 * Real.exp (-s ^ 2 / 2))) =
        ENNReal.ofReal (φ' s) * G (φ s) := fun s hs ↦ by
    have hs_pos : 0 < s := hs
    dsimp only [φ, φ', G]
    rw [← ENNReal.ofReal_mul hs_pos.le]
    congr 1
    have hsrpow : (s ^ 2 / 2) ^ (((n : ℝ) / 2 + 2) - 1) =
        s ^ (n + 2) * ((2 : ℝ) ^ ((n : ℝ) / 2 + 1))⁻¹ := by
      have hexp_t : ((n : ℝ) / 2 + 2) - 1 = (n : ℝ) / 2 + 1 := by ring
      rw [hexp_t, div_eq_mul_inv (s ^ 2) 2,
        Real.mul_rpow (sq_nonneg s) (inv_nonneg.mpr zero_le_two),
        Real.inv_rpow zero_le_two, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
        show (2 : ℕ) * ((n : ℝ) / 2 + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast s (n + 2)]
    rw [hsrpow]
    set c2 : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2 + 1)
    have h2_cancel : c2 * c2⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne'
    calc s ^ n * (s ^ 3 * Real.exp (-s ^ 2 / 2))
        = (c2 * c2⁻¹) * (s * (Real.exp (-(s ^ 2 / 2)) * s ^ (n + 2))) := by
          rw [h2_cancel, one_mul, pow_add, neg_div]; ring
      _ = s * (c2 * (Real.exp (-(s ^ 2 / 2)) * (s ^ (n + 2) * c2⁻¹))) := by ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_s, ← hcov]
  have hs_pos : (0 : ℝ) < (n : ℝ) / 2 + 2 := by positivity
  have hint_g := (Real.GammaIntegral_convergent hs_pos).const_mul ((2 : ℝ) ^ ((n : ℝ) / 2 + 1))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))),
    integral_const_mul, ← Real.Gamma_eq_integral hs_pos]
  congr 1
  have hrec : Real.Gamma ((n : ℝ) / 2 + 2) =
      ((n : ℝ) / 2 + 1) * Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [show (n : ℝ) / 2 + 2 = ((n : ℝ) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  rw [hrec, Real.rpow_add two_pos, Real.rpow_one]
  ring

private lemma integral_gauge_sq_add_two_exp_neg_half_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (gauge (K : Set _) y ^ 2 + 2) * Real.exp (-gauge (K : Set _) y ^ 2 / 2)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
        (gauge (K : Set _) y ^ 2 + 2) * Real.exp (-gauge (K : Set _) y ^ 2 / 2) =
        ((n : ℝ) + 2) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hf3_meas : Measurable (fun s : ℝ ↦ s ^ 3 * Real.exp (-s ^ 2 / 2)) :=
    (measurable_id.pow_const 3).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_neg.comp (measurable_id.pow_const 2)).div_const 2))
  have hlint := lintegral_radial_gauge K hK hf3_meas fun _ hu ↦ hftc_sq_add_two_mul_exp hu
  rw [lintegral_pow_mul_cube_exp_Ioi n] at hlint
  have hg_c : Continuous (gauge (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    continuous_of_convexOn_univ (convexOn_and_lipschitz_gauge K hK).1
  exact integrable_and_integral_of_lintegral_gauge K
    (f := fun y ↦ (gauge (K : Set _) y ^ 2 + 2) * Real.exp (-gauge (K : Set _) y ^ 2 / 2))
    (((hg_c.pow 2).add continuous_const).mul
      (Real.continuous_exp.comp ((continuous_neg.comp (hg_c.pow 2)).div_const 2)))
    (fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg zero_le_two _))
      (Real.Gamma_pos_of_pos (by positivity)).le) hlint

/-- Second-moment radial integral
$\int_{\mathbb{R}^n} \|y\|_K^2 e^{-\|y\|_K^2 / 2} \, \mathrm{d}y =
n \cdot 2^{n/2} \Gamma(n/2 + 1) |K|$. -/
theorem integral_gauge_sq_exp_neg_half_gauge_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y ^ 2 *
      Real.exp (-gauge (K : Set _) y ^ 2 / 2)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n),
        gauge (K : Set _) y ^ 2 * Real.exp (-gauge (K : Set _) y ^ 2 / 2) =
        (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1) *
          volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hbase := integral_exp_neg_mul_gauge_sq K hK (c := 1 / 2) (by norm_num)
  have hbase_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / 2 : ℝ) * gauge (K : Set _) y ^ 2)) =
      fun y ↦ Real.exp (-gauge (K : Set _) y ^ 2 / 2) := by
    ext y; congr 1; ring
  rw [hbase_eq, show ((1 / 2 : ℝ) ^ (-(n : ℝ) / 2)) = (2 : ℝ) ^ ((n : ℝ) / 2) by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div, neg_neg]] at hbase
  have hsum := integral_gauge_sq_add_two_exp_neg_half_gauge_sq K hK
  have heq_sub : (fun y : EuclideanSpace ℝ (Fin n) ↦
      gauge (K : Set _) y ^ 2 * Real.exp (-gauge (K : Set _) y ^ 2 / 2)) =
      fun y ↦ (gauge (K : Set _) y ^ 2 + 2) * Real.exp (-gauge (K : Set _) y ^ 2 / 2) -
        2 * Real.exp (-gauge (K : Set _) y ^ 2 / 2) := by
    ext y; ring
  refine ⟨by rw [heq_sub]; exact hsum.1.sub (hbase.1.const_mul 2), ?_⟩
  rw [heq_sub, integral_sub hsum.1 (hbase.1.const_mul 2), integral_const_mul, hsum.2, hbase.2]
  ring

/-- Both $\varphi(y) = \frac{1}{2}\|y\|_K^2$ and $\varphi(y) = \|y\|_K - c_0$ belong to
`IsLogConcavePotential`. -/
theorem isLogConcavePotential_half_gauge_sq_and_sub {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) (c₀ : ℝ) :
    IsLogConcavePotential (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y ^ 2 / 2) ∧
      IsLogConcavePotential (fun y : EuclideanSpace ℝ (Fin n) ↦ gauge (K : Set _) y - c₀) := by
  have hg := (convexOn_and_lipschitz_gauge K hK).1
  rw [isLogConcavePotential_iff, isLogConcavePotential_iff]
  refine ⟨⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩,
    ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩⟩
  · have h1 := hg.2 trivial trivial ha hb hab (x := x) (y := y)
    have hsq1 : gauge (K : Set _) (a • x + b • y) ^ 2 ≤
        (a * gauge (K : Set _) x + b * gauge (K : Set _) y) ^ 2 :=
      pow_le_pow_left₀ (gauge_nonneg _) h1 2
    have hsq2 : (a * gauge (K : Set _) x + b * gauge (K : Set _) y) ^ 2 ≤
        a * gauge (K : Set _) x ^ 2 + b * gauge (K : Set _) y ^ 2 := by
      have hnn : 0 ≤ a * b * (gauge (K : Set _) x - gauge (K : Set _) y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hident : a * gauge (K : Set _) x ^ 2 + b * gauge (K : Set _) y ^ 2 -
          (a * gauge (K : Set _) x + b * gauge (K : Set _) y) ^ 2 =
          a * b * (gauge (K : Set _) x - gauge (K : Set _) y) ^ 2 := by
        calc a * gauge (K : Set _) x ^ 2 + b * gauge (K : Set _) y ^ 2 -
              (a * gauge (K : Set _) x + b * gauge (K : Set _) y) ^ 2
            = (a + b) * (a * gauge (K : Set _) x ^ 2 + b * gauge (K : Set _) y ^ 2) -
                (a * gauge (K : Set _) x + b * gauge (K : Set _) y) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (gauge (K : Set _) x - gauge (K : Set _) y) ^ 2 := by ring
      linarith
    dsimp only [smul_eq_mul]
    linarith
  · have h := (integral_exp_neg_mul_gauge_sq K hK (c := 1 / 2) (by norm_num)).1
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    congr 1; ring
  · have h1 := hg.2 trivial trivial ha hb hab (x := x) (y := y)
    dsimp only [smul_eq_mul] at h1 ⊢
    calc gauge (K : Set _) (a • x + b • y) - c₀
        ≤ (a * gauge (K : Set _) x + b * gauge (K : Set _) y) - (a + b) * c₀ := by
          rw [hab, one_mul]; linarith
      _ = a * (gauge (K : Set _) x - c₀) + b * (gauge (K : Set _) y - c₀) := by ring
  · have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(gauge (K : Set _) y - c₀))) =
        fun y ↦ Real.exp c₀ * Real.exp (-gauge (K : Set _) y) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integral_exp_neg_gauge K hK).1.const_mul (Real.exp c₀)

end Papers.arxiv_2310_12413
