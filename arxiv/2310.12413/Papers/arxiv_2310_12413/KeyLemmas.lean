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

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Section 5 Preparatory Lemmas and Gaussian-Exponential Transport Function

This module formalizes the first part of Section 5 (`\label{Sec.5}`, `L636--725`) of Zengle Zhang
and Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions* (`arXiv:2310.12413`):

- **Lemma 5.1 (`\label{Le.contain}`, `L638--662`)**: for any finite positive Borel measure $\nu$ on
  $\mathbb{R}^n$, if $\varphi^*(x / \varphi^*(x)) \le -\log t$ across $\mathrm{supp}(\nu)$, then
  $\int_{\mathbb{R}^n} \varphi^*(x)^{-1} x \, \mathrm{d}\nu(x) \in |\nu| K_t(f^\circ)$
  (`integral_inv_legendreTransform_smul_mem_smul_upperLevelSet`), together with the finiteness
  criterion (`exists_pos_level_of_finite_legendreTransform`, `L664--683`).
- **Lemma 5.2 (`\label{Le.eqcase}`, `L686--709`)**: if $\varphi : \mathbb{R}^n \to \mathbb{R}$ is
  convex, satisfies $\varphi(x) > \varphi(0)$ for all $x \neq 0$, and satisfies
  $\varphi(x) = \langle x, \nabla \varphi(x) \rangle - c$ a.e. on $\mathbb{R}^n$, then
  $\varphi(x) = \|x\|_K - c$ for some $K \in \mathcal{K}_o^n$
  (`exists_convexBody_gauge_sub_of_ae_gradient_eq`).
- **Transport function $\tau : \mathbb{R} \to (0, \infty)$ (`\label{def.tau}`, `L716--720`,
  `L743--746`)**: explicit construction `transportTau`, defining integral equation
  `transportTau_integral_eq`, positivity, surjectivity onto $(0, \infty)$, ODE
  `neg_transportTau_add_log_deriv`, second derivative, and strict monotonicity of $\tau$ and
  $\tau'$ (`strictMono_transportTau`, `strictMono_deriv_transportTau`).

## Main declarations

- `Papers.arxiv_2310_12413.integral_inv_legendreTransform_smul_mem_smul_upperLevelSet`,
  `Papers.arxiv_2310_12413.exists_pos_level_of_finite_legendreTransform`
- `Papers.arxiv_2310_12413.exists_convexBody_gauge_sub_of_ae_gradient_eq`
- `Papers.arxiv_2310_12413.transportTau`,
  `Papers.arxiv_2310_12413.transportTau_integral_eq`,
  `Papers.arxiv_2310_12413.neg_transportTau_add_log_deriv`,
  `Papers.arxiv_2310_12413.strictMono_deriv_transportTau`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 5:

- `\label{Le.contain}` (`L638--662`):
  `integral_inv_legendreTransform_smul_mem_smul_upperLevelSet`.
- Finiteness remark (`L664--683`): `exists_pos_level_of_finite_legendreTransform`.
- `\label{Le.eqcase}`, `\label{Eq.MinkowskiF}` (`L686--709`):
  `exists_convexBody_gauge_sub_of_ae_gradient_eq`.
- `\label{def.tau}` (`L716--720`, `L743--746`): `transportTau`, `transportTau_integral_eq`,
  `neg_transportTau_add_log_deriv`, `strictMono_deriv_transportTau`.

## Formalization Notes

- Minor display typo at `L716`: the paper writes $\tau : (0, +\infty) \to \mathbb{R}$ with domain
  and codomain transposed; equation `(5.3)` defines a bijection
  $\tau : \mathbb{R} \to (0, +\infty)$, which is how $\tau(y \cdot h(x))$ is used throughout
  `L722--839`.
- Minor proof-end typo at `L661`: writes $r K_t(f)$ on the final line after deriving
  $r \{x : f^\circ(x) \ge t\}$ on `L659`, whereas the statement of Lemma 5.1 (`L641`) and its
  application (`L847`) state $r K_t(f^\circ)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal Gradient InnerProductSpace Pointwise RealInnerProductSpace
  Topology

/-! ### 1. Lemma 5.1 and finiteness of $-\log t$ -/

/-- **Lemma 5.1** (`\label{Le.contain}`, `L638--662`): for $f = e^{-\varphi} \in \mathrm{LC}_n$,
any finite positive Borel measure $\nu$ on $\mathbb{R}^n$ (`\nu(\mathbb{R}^n) > 0`), and any level
$t \ge 0$ such that $\varphi^*(x / \varphi^*(x)) \le -\log t$ on $\mathrm{supp}(\nu)$ (when
$t > 0$; for $t = 0$, $-\log t = +\infty$ and $K_0(f^\circ) = \mathbb{R}^n$),
$$\int_{\mathbb{R}^n} \varphi^*(x)^{-1} x \, \mathrm{d}\nu(x)
  \in (\nu(\mathbb{R}^n)).\mathrm{toReal} \cdot K_t(f^\circ).$$ -/
theorem integral_inv_legendreTransform_smul_mem_smul_upperLevelSet {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν]
    (hν_pos : ν Set.univ ≠ 0)
    {t : ℝ} (ht_nn : 0 ≤ t)
    (hsupp : 0 < t → ∀ x ∈ ν.support,
      legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) ≤ (-Real.log t : ℝ)) :
    (∫ x, ((legendreTransform φ x).toReal)⁻¹ • x ∂ν) ∈
      (ν Set.univ).toReal • upperLevelSet (polarLogConcave φ) t := by
  have hr_pos : 0 < (ν Set.univ).toReal :=
    ENNReal.toReal_pos hν_pos (measure_lt_top ν Set.univ).ne
  rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
  · rw [upperLevelSet_polarLogConcave_zero, Set.smul_set_univ₀ hr_pos.ne']
    exact trivial
  · obtain ⟨hcpt, hconv⟩ := isCompact_and_convex_upperLevelSet_polarLogConcave hφ.convexOn ht_pos
    obtain ⟨R, _, hR⟩ := hcpt.isBounded.exists_pos_norm_le
    let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ ((legendreTransform φ x).toReal)⁻¹ • x
    have hw_meas : Measurable w :=
      ((lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal.inv).smul measurable_id
    have hae_supp : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
    have hae_mem : ∀ᵐ x ∂ν, w x ∈ upperLevelSet (polarLogConcave φ) t :=
      hae_supp.mono fun x hx ↦ (mem_upperLevelSet_polarLogConcave_iff φ ht_pos).mpr
        (hsupp ht_pos x hx)
    have hw_int : Integrable w ν :=
      Integrable.of_bound hw_meas.aestronglyMeasurable R (hae_mem.mono fun x hx ↦ hR (w x) hx)
    have hν_ne : ν ≠ 0 := fun h0 ↦ hν_pos (by simp [h0])
    have : NeZero ν := ⟨hν_ne⟩
    have havg : (⨍ x, w x ∂ν) ∈ upperLevelSet (polarLogConcave φ) t :=
      hconv.average_mem hcpt.isClosed hae_mem hw_int
    rw [average_eq, measureReal_def] at havg
    exact ⟨((ν Set.univ).toReal)⁻¹ • ∫ x, w x ∂ν, havg, smul_inv_smul₀ hr_pos.ne' _⟩

/-- Finiteness remark (`L664--683`): if $f = e^{-\varphi} \in \mathrm{LC}_n$ and
$\mathrm{dom}(\varphi^*) = \mathbb{R}^n$, then $f^\circ \in \mathrm{LC}_n$ (`polarLogConcave φ` is
integrable and log-concave); if moreover $\varphi^*(x) > 0$ for all $x \in \mathbb{R}^n$, then
there exists $t > 0$ such that $\varphi^*(x / \varphi^*(x)) \le -\log t$ for every
$x \in \mathbb{R}^n$. -/
theorem exists_pos_level_of_finite_legendreTransform {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hdom : ∀ x : EuclideanSpace ℝ (Fin n), legendreTransform φ x ≠ ⊤) :
    IsLCFun (polarLogConcave φ) ∧
      ((∀ x : EuclideanSpace ℝ (Fin n), 0 < legendreTransform φ x) →
        ∃ t : ℝ, 0 < t ∧ ∀ x : EuclideanSpace ℝ (Fin n),
          legendreTransform φ (((legendreTransform φ x).toReal)⁻¹ • x) ≤ (-Real.log t : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ψ : E → ℝ := fun x ↦ (legendreTransform φ x).toReal
  have hψ_coe : ∀ x : E, legendreTransform φ x = (ψ x : EReal) := fun x ↦
    (EReal.coe_toReal (hdom x) (legendreTransform_ne_bot φ x)).symm
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [smul_eq_mul]
    rw [← EReal.coe_le_coe_iff, ← hψ_coe (a • x + b • y), legendreTransform_apply]
    refine iSup_le fun z ↦ EReal.coe_le_coe_iff.mpr ?_
    have hzx : ⟪z, x⟫ - φ z ≤ ψ x := by
      rw [← EReal.coe_le_coe_iff, ← hψ_coe x, legendreTransform_apply]
      exact le_iSup (fun w : E ↦ ((⟪w, x⟫ - φ w : ℝ) : EReal)) z
    have hzy : ⟪z, y⟫ - φ z ≤ ψ y := by
      rw [← EReal.coe_le_coe_iff, ← hψ_coe y, legendreTransform_apply]
      exact le_iSup (fun w : E ↦ ((⟪w, y⟫ - φ w : ℝ) : EReal)) z
    have hlin : ⟪z, a • x + b • y⟫ - φ z =
        a * (⟪z, x⟫ - φ z) + b * (⟪z, y⟫ - φ z) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * ⟪z, x⟫ + b * ⟪z, y⟫ - φ z
          = a * ⟪z, x⟫ + b * ⟪z, y⟫ - (a + b) * φ z := by rw [hab, one_mul]
        _ = a * (⟪z, x⟫ - φ z) + b * (⟪z, y⟫ - φ z) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hzx ha) (mul_le_mul_of_nonneg_left hzy hb)
  obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_of_convexOn_univ hφ.convexOn).continuousOn
  have hψ_coer : ∀ y : E, ‖y‖ - φ x_max ≤ ψ y := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0
      have hle : ((-φ 0 : ℝ) : EReal) ≤ legendreTransform φ 0 := by
        rw [legendreTransform_apply]
        simpa using le_iSup (fun z : E ↦ ((⟪z, 0⟫ - φ z : ℝ) : EReal)) 0
      rw [hψ_coe 0, EReal.coe_le_coe_iff] at hle
      have h0_le : φ 0 ≤ φ x_max := hmax (Metric.mem_closedBall_self zero_le_one)
      simp only [norm_zero, zero_sub]
      linarith
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : E := ‖y‖⁻¹ • y
      have hu_ball : u ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hfy := inner_le_add_legendreTransform φ u y
      have hinner : ⟪u, y⟫ = ‖y‖ := by
        dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
          inv_mul_cancel_left₀ hy_pos.ne']
      rw [hinner, hψ_coe y, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
      have hφu : φ u ≤ φ x_max := hmax hu_ball
      linarith
  have hpolar_eq : polarLogConcave φ = fun y ↦ Real.exp (-ψ y) := by
    ext y; simp only [polarLogConcave_def, hdom y, ↓reduceIte]; rfl
  have hint_polar : Integrable (fun y ↦ Real.exp (-ψ y)) volume := by
    have hcont : Continuous (fun y ↦ Real.exp (-ψ y)) :=
      Real.continuous_exp.comp (continuous_of_convexOn_univ hψ_conv).neg
    have hgauge_le : ∀ y : E, gauge (ConvexBody.unitBall n : Set E) y ≤ ‖y‖ := fun y ↦ by
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        refine (ConvexBody.gauge_le_iff_mem_smul
          (ConvexBody.zero_mem_interior_unitBall n) hy_pos).mpr ?_
        refine ⟨‖y‖⁻¹ • y, ?_, smul_inv_smul₀ hy_pos.ne' y⟩
        change ‖y‖⁻¹ • y ∈ ConvexBody.unitBall n
        rw [ConvexBody.mem_unitBall, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    refine (((integral_exp_neg_gauge (ConvexBody.unitBall n)
      (ConvexBody.zero_mem_interior_unitBall n)).1).const_mul
        (Real.exp (φ x_max))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hψ_coer y, hgauge_le y])
  refine ⟨by
    rw [isLCFun_def]
    exact ⟨ψ, isLogConcavePotential_iff.mpr ⟨hψ_conv, hint_polar⟩, hpolar_eq⟩,
    fun hpos_all ↦ ?_⟩
  have hψ_cont : Continuous ψ := continuous_of_convexOn_univ hψ_conv
  let M : ℝ := max 1 (2 * |φ x_max| + 2)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨x_min, _, hmin⟩ := (isCompact_closedBall (0 : E) M).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hM_pos.le⟩ hψ_cont.continuousOn
  have hm_pos : 0 < ψ x_min := EReal.toReal_pos (hpos_all x_min) (hdom x_min)
  let R_img : ℝ := max 2 (M / ψ x_min)
  have hR_img_pos : 0 < R_img := lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall (0 : E) R_img).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR_img_pos.le⟩ hψ_cont.continuousOn
  refine ⟨Real.exp (-max 1 (ψ z_max)), Real.exp_pos _, fun x ↦ ?_⟩
  rw [Real.log_exp, neg_neg, hψ_coe, EReal.coe_le_coe_iff]
  have hmem_ball : (ψ x)⁻¹ • x ∈ Metric.closedBall (0 : E) R_img := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hψx_pos : 0 < ψ x := EReal.toReal_pos (hpos_all x) (hdom x)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hψx_pos.le)]
    by_cases hxM : ‖x‖ ≤ M
    · have hge_m : ψ x_min ≤ ψ x := hmin (by simpa using hxM)
      calc (ψ x)⁻¹ * ‖x‖ ≤ (ψ x_min)⁻¹ * M :=
            mul_le_mul (inv_anti₀ hm_pos hge_m) hxM (norm_nonneg x) (inv_nonneg.mpr hm_pos.le)
        _ = M / ψ x_min := by rw [div_eq_inv_mul]
        _ ≤ R_img := le_max_right _ _
    · push Not at hxM
      have hM_ge : 2 * |φ x_max| + 2 ≤ M := le_max_right _ _
      have hψ_half : ‖x‖ / 2 ≤ ψ x := by linarith [hψ_coer x, le_abs_self (φ x_max)]
      have hle2 : (ψ x)⁻¹ * ‖x‖ ≤ 2 := by
        rw [inv_mul_le_iff₀ hψx_pos]; linarith
      exact hle2.trans (le_max_left _ _)
  exact (hz_max hmem_ball).trans (le_max_right 1 _)

/-! ### 2. Lemma 5.2 -/

/-- **Lemma 5.2** (`\label{Le.eqcase}`, `L686--709`): let
$\varphi : \mathbb{R}^n \to \mathbb{R}$ be convex on $\mathbb{R}^n$ with $\varphi(x) > \varphi(0)$
for all $x \neq 0$. If $\varphi(x) = \langle x, \nabla \varphi(x) \rangle - c$ for Lebesgue-a.e.
$x \in \mathbb{R}^n$, then there exists an origin-interior convex body $K \in \mathcal{K}_o^n$ such
that $\varphi(x) = \|x\|_K - c$ for all $x \in \mathbb{R}^n$. -/
theorem exists_convexBody_gauge_sub_of_ae_gradient_eq {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hgt : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → φ 0 < φ x) {c : ℝ}
    (hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, φ x = ⟪x, gradient φ x⟫ - c) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), φ x = gauge (K : Set _) x - c := by
  let E := EuclideanSpace ℝ (Fin n)
  let ψ : E → ℝ := fun x ↦ φ x + c
  have hψ_cont : Continuous ψ := (continuous_of_convexOn_univ hφ).add continuous_const
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 := hφ.2 trivial trivial ha hb hab (x := x) (y := y)
    dsimp only [ψ, smul_eq_mul] at h1 ⊢
    calc φ (a • x + b • y) + c
        ≤ (a * φ x + b * φ y) + (a + b) * c := by rw [hab, one_mul]; linarith
      _ = a * (φ x + c) + b * (φ y + c) := by ring
  -- Step 1: `ψ 0 = 0` (`L698`)
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨L, hL_ball⟩ :=
      (hφ.subset (subset_univ _) (convex_ball (0 : E) 4)).exists_lipschitzOnWith_of_isBounded
        (r' := 3) (by norm_num)
        (((isCompact_closedBall (0 : E) 4).image
          (continuous_of_convexOn_univ hφ)).isBounded.subset
            (Set.image_mono Metric.ball_subset_closedBall))
    have hL_lip : LipschitzOnWith L φ (Metric.closedBall (0 : E) 2) :=
      hL_ball.mono fun z hz ↦ Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by norm_num : (2 : ℝ) < 3))
    have hgrad_le : ∀ y ∈ Metric.ball (0 : E) 1, DifferentiableAt ℝ φ y →
        ‖gradient φ y‖ ≤ (L : ℝ) := by
      intro y hy hd
      rw [show ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ from
        (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ φ y)]
      refine ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun v ↦ ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖fderiv ℝ φ y (‖v‖⁻¹ • v)‖ ≤ (L : ℝ) := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let w : E := ‖v‖⁻¹ • v
          have hw_norm : ‖w‖ = 1 := by
            dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              inv_mul_cancel₀ hv_pos.ne']
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
            (Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO hε)
          set t : ℝ := min 1 (δ / 2)
          have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ_pos)
          have ht_le1 : t ≤ 1 := min_le_left _ _
          have hyt_ball : y + t • w ∈ Metric.ball y δ := by
            rw [Metric.mem_ball, dist_self_add_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one]
            exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
          have herr : ‖φ (y + t • w) - φ y - (fderiv ℝ φ y) (y + t • w - y)‖ ≤
              ε * ‖y + t • w - y‖ := hδ hyt_ball
          rw [add_sub_cancel_left, map_smul, norm_smul,
            Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one] at herr
          have hy1 : ‖y‖ < 1 := by simpa using hy
          have hm1 : y + t • w ∈ Metric.closedBall (0 : E) 2 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖y + t • w‖ ≤ ‖y‖ + ‖t • w‖ := norm_add_le _ _
              _ = ‖y‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one]
              _ ≤ 2 := by linarith
          have hm2 : y ∈ Metric.closedBall (0 : E) 2 := by
            rw [Metric.mem_closedBall, dist_zero_right]; linarith
          have hdist := hL_lip.dist_le_mul _ hm1 _ hm2
          rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one, ← Real.norm_eq_abs] at hdist
          have h1 : ‖t • fderiv ℝ φ y w‖ ≤
              ‖φ (y + t • w) - φ y‖ + ‖φ (y + t • w) - φ y - t • fderiv ℝ φ y w‖ := by
            have heq : t • fderiv ℝ φ y w =
                (φ (y + t • w) - φ y) - (φ (y + t • w) - φ y - t • fderiv ℝ φ y w) := by ring
            exact (congrArg norm heq).le.trans (norm_sub_le _ _)
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
          exact le_of_mul_le_mul_right (by nlinarith) ht_pos
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hunit
        exact mul_comm ‖v‖ (L : ℝ) ▸ (inv_mul_le_iff₀ hv_pos).mp hunit
    -- Approximate `0` inside `ball 0 (min (1/2) (ε / (L + 1)))`
    by_contra hne0
    have hpos_eps : 0 < |ψ 0| / 2 := half_pos (abs_pos.mpr hne0)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt
      (|ψ 0| / 2) hpos_eps
    set r : ℝ := min (1 / 2) (min δ₁ ((|ψ 0| / 4) / ((L : ℝ) + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (lt_min hδ₁_pos (div_pos (by positivity)
      (by positivity)))
    have hgood_ae : ∀ᵐ y : E ∂volume, DifferentiableAt ℝ φ y ∧ ψ y = ⟪y, gradient φ y⟫ := by
      filter_upwards [ae_differentiableAt_of_convexOn_univ hφ, hae] with y hd hy
      have hy' : φ y = ⟪y, gradient φ y⟫ - c := hy
      exact ⟨hd, by dsimp [ψ]; linarith⟩
    have hex_y : ∃ y ∈ Metric.ball (0 : E) r,
        DifferentiableAt ℝ φ y ∧ ψ y = ⟪y, gradient φ y⟫ := by
      by_contra hall
      push Not at hall
      have hsub : Metric.ball (0 : E) r ⊆
          {y : E | ¬(DifferentiableAt ℝ φ y ∧ ψ y = ⟪y, gradient φ y⟫)} :=
        fun y hy h ↦ hall y hy h.1 h.2
      exact (Metric.measure_ball_pos volume (0 : E) hr_pos).ne'
        (measure_mono_null hsub (ae_iff.mp hgood_ae))
    obtain ⟨y, hy_r, hd_y, hψ_y⟩ := hex_y
    have hy_norm : ‖y‖ < r := by simpa using hy_r
    have hy_ball1 : y ∈ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hy_norm ((min_le_left _ _).trans (by norm_num))
    have hy_δ₁ : dist y 0 < δ₁ := by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hy_norm ((min_le_right _ _).trans (min_le_left _ _))
    have hclose : |ψ y - ψ 0| < |ψ 0| / 2 := by simpa [Real.dist_eq] using hδ₁ hy_δ₁
    have hsmall : |ψ y| ≤ |ψ 0| / 4 := by
      rw [hψ_y]
      have hcs : |⟪y, gradient φ y⟫| ≤ ‖y‖ * (L : ℝ) :=
        (abs_real_inner_le_norm y _).trans
          (mul_le_mul_of_nonneg_left (hgrad_le y hy_ball1 hd_y) (norm_nonneg y))
      have hr_bound : r ≤ (|ψ 0| / 4) / ((L : ℝ) + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul : ‖y‖ * (L : ℝ) ≤ r * ((L : ℝ) + 1) :=
        mul_le_mul hy_norm.le (by linarith) L.coe_nonneg hr_pos.le
      have hdiv : ((|ψ 0| / 4) / ((L : ℝ) + 1)) * ((L : ℝ) + 1) = |ψ 0| / 4 :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith [L.coe_nonneg]
    have htri : |ψ 0| ≤ |ψ y - ψ 0| + |ψ y| := by
      have : ψ 0 = -(ψ y - ψ 0) + ψ y := by ring
      conv_lhs => rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have hψ_pos : ∀ x : E, x ≠ 0 → 0 < ψ x := fun x hx ↦ by
    have h1 := hgt x hx
    dsimp [ψ] at hψ0 ⊢
    linarith
  -- Step 2: `n = 0` vs `n ≥ 1`
  cases n with
  | zero =>
    refine ⟨ConvexBody.unitBall 0, ConvexBody.zero_mem_interior_unitBall 0, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    simp only [gauge_zero, zero_sub]
    dsimp [ψ] at hψ0
    linarith
  | succ m =>
    -- Positive `1`-homogeneity `ψ (lam • x) = lam * ψ x` for all `lam ≥ 0`
    have hhom_pair : ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x : E, ψ (b • x) / b = ψ (a • x) / a := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · intro _; rfl
      · let S_bad : Set E := {z : E | ¬(DifferentiableAt ℝ φ z ∧ ψ z = ⟪z, gradient φ z⟫)}
        have hnull_S : volume S_bad = 0 := by
          refine ae_iff.mp ?_
          filter_upwards [ae_differentiableAt_of_convexOn_univ hφ, hae] with z hd hz
          have hz' : φ z = ⟪z, gradient φ z⟫ - c := hz
          exact ⟨hd, by dsimp [ψ]; linarith⟩
        let B : Set E := toMeasurable volume S_bad
        have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume S_bad
        have hS_sub_B : S_bad ⊆ B := subset_toMeasurable volume S_bad
        have hB_null : volume B = 0 := by rw [measure_toMeasurable, hnull_S]
        have hprod_zero :
            (∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ), B.indicator (1 : E → ℝ≥0∞) (t • y)) = 0 := by
          have hmeas_p : Measurable
              (fun p : E × ℝ ↦ B.indicator (1 : E → ℝ≥0∞) (p.2 • p.1)) :=
            (measurable_one.indicator hB_meas).comp (measurable_snd.smul measurable_fst)
          rw [lintegral_lintegral_swap hmeas_p.aemeasurable]
          have hinner0 : ∀ t ∈ Ioi (0 : ℝ),
              (∫⁻ y : E, B.indicator (1 : E → ℝ≥0∞) (t • y)) = 0 := fun t ht ↦ by
            have ht_pos : 0 < t := ht
            have hind : (fun y : E ↦ B.indicator (1 : E → ℝ≥0∞) (t • y)) =
                ((t • ·) ⁻¹' B).indicator 1 := by
              ext y; by_cases hy : t • y ∈ B <;> simp [hy]
            rw [hind, lintegral_indicator (hB_meas.preimage (continuous_const_smul t).measurable)]
            simp only [Pi.one_apply, setLIntegral_one]
            rw [Measure.addHaar_preimage_smul volume ht_pos.ne', hB_null, mul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioi hinner0, lintegral_zero]
        have hmeas_y : Measurable
            (fun y : E ↦ ∫⁻ t in Ioi (0 : ℝ), B.indicator (1 : E → ℝ≥0∞) (t • y)) :=
          Measurable.lintegral_prod_right'
            ((measurable_one.indicator hB_meas).comp (measurable_snd.smul measurable_fst))
        have hae_y : ∀ᵐ y : E ∂volume,
            (∫⁻ t in Ioi (0 : ℝ), B.indicator (1 : E → ℝ≥0∞) (t • y)) = 0 :=
          (lintegral_eq_zero_iff hmeas_y).mp hprod_zero
        have hne0_ae : ∀ᵐ y : E ∂volume, y ≠ 0 := by rw [ae_iff]; simp
        have hae_eq_ab : ∀ᵐ y : E ∂volume, ψ (b • y) / b = ψ (a • y) / a := by
          filter_upwards [hae_y, hne0_ae] with y hy_zero hy0
          have hae_t : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
              DifferentiableAt ℝ φ (t • y) ∧ ψ (t • y) = ⟪t • y, gradient φ (t • y)⟫ := by
            have h0 := (lintegral_eq_zero_iff
              ((measurable_one.indicator hB_meas).comp
                (measurable_id.smul measurable_const))).mp hy_zero
            filter_upwards [h0] with t ht
            by_contra hnot
            have hm : t • y ∈ B := hS_sub_B hnot
            simp [hm] at ht
          let h : ℝ → ℝ := fun t ↦ ψ (t • y)
          have hh_conv : ConvexOn ℝ Set.univ h := by
            refine ⟨convex_univ, fun t₁ _ t₂ _ u w hu hw huw ↦ ?_⟩
            have hlin : (u * t₁ + w * t₂) • y = u • (t₁ • y) + w • (t₂ • y) := by module
            dsimp [h, smul_eq_mul]; rw [hlin]
            exact hψ_conv.2 trivial trivial hu hw huw
          have hh_pos : ∀ t : ℝ, 0 < t → 0 < h t := fun t ht ↦
            hψ_pos (t • y) (smul_ne_zero ht.ne' hy0)
          let hR : ℝ → ℝ := fun t ↦ derivWithin h (Ioi t) t
          let L_fn : ℝ → ℝ := fun t ↦ Real.log (h t) - Real.log t
          have hL_cont : ContinuousOn L_fn (Icc a b) := by
            refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun t ht ↦
              (lt_of_lt_of_le ha ht.1).ne')
            exact ContinuousOn.log (hψ_cont.comp (continuous_id.smul continuous_const)).continuousOn
              fun t ht ↦ (hh_pos t (lt_of_lt_of_le ha ht.1)).ne'
          have hL_deriv : ∀ t ∈ Ico a b,
              HasDerivWithinAt L_fn (hR t / h t - t⁻¹) (Ioi t) t := fun t ht ↦ by
            have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
            have hd_h : HasDerivWithinAt h (hR t) (Ioi t) t :=
              hh_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
            exact (hd_h.log (hh_pos t ht_pos).ne').sub
              ((Real.hasDerivAt_log ht_pos.ne').hasDerivWithinAt)
          have hae_d0 : (fun t : ℝ ↦ hR t / h t - t⁻¹) =ᵐ[volume.restrict (Ioc a b)] 0 := by
            have hsub_Ioi : Ioc a b ⊆ Ioi 0 := fun t ht ↦ lt_trans ha ht.1
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioi hae_t,
              ae_restrict_mem measurableSet_Ioc] with t ⟨hd_ty, heq_ty⟩ ht_mem
            have ht_pos : 0 < t := lt_trans ha ht_mem.1
            have hcurve : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
              simpa using (hasDerivAt_id t).smul_const y
            have hd_ψ : HasFDerivAt ψ (fderiv ℝ φ (t • y)) (t • y) :=
              show HasFDerivAt (fun x ↦ φ x + c) (fderiv ℝ φ (t • y)) (t • y) from
                hd_ty.hasFDerivAt.add_const c
            have hcomp : HasDerivAt h ⟪gradient φ (t • y), y⟫ t := by
              have hc := hd_ψ.comp_hasDerivAt t hcurve
              rwa [← inner_gradient_left] at hc
            have hhR_eq : hR t = h t / t := by
              rw [show hR t = derivWithin h (Ioi t) t from rfl,
                hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t),
                real_inner_comm]
              rw [real_inner_smul_left] at heq_ty
              exact eq_div_of_mul_eq ht_pos.ne' (by dsimp [h]; linarith)
            dsimp only [Pi.zero_apply]
            rw [hhR_eq, div_right_comm, div_self (hh_pos t ht_pos).ne', one_div, sub_self]
          have hivl_int : IntervalIntegrable (fun t ↦ hR t / h t - t⁻¹) volume a b := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
            exact integrableOn_zero.congr_fun_ae hae_d0.symm
          have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
            hL_cont (fun t ht ↦ hL_deriv t (Ioo_subset_Ico_self ht)) hivl_int
          have hint0 : (∫ t in a..b, (hR t / h t - t⁻¹)) = 0 := by
            rw [intervalIntegral.integral_of_le hab, setIntegral_congr_ae measurableSet_Ioc
              (ae_imp_of_ae_restrict hae_d0)]
            simp
          rw [hint0] at hftc
          have hL_eq : L_fn b = L_fn a := sub_eq_zero.mp hftc.symm
          have hlog_eq : Real.log (h b / b) = Real.log (h a / a) := by
            have hb_pos : 0 < b := lt_trans ha hab_lt
            rw [Real.log_div (hh_pos b hb_pos).ne' hb_pos.ne',
              Real.log_div (hh_pos a ha).ne' ha.ne']
            exact hL_eq
          have hb_pos : 0 < b := lt_trans ha hab_lt
          exact Real.log_injOn_pos (div_pos (hh_pos b hb_pos) hb_pos)
            (div_pos (hh_pos a ha) ha) hlog_eq
        intro x
        by_contra hne_x
        have hopen : IsOpen {y : E | ψ (b • y) / b ≠ ψ (a • y) / a} :=
          isOpen_ne_fun ((hψ_cont.comp (continuous_const_smul b)).div_const b)
            ((hψ_cont.comp (continuous_const_smul a)).div_const a)
        exact (hopen.measure_pos volume ⟨x, hne_x⟩).ne' (ae_iff.mp hae_eq_ab)
    have hψ_hom : ∀ (lam : ℝ), 0 ≤ lam → ∀ x : E, ψ (lam • x) = lam * ψ x := by
      intro lam hlam x
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · simp [hψ0]
      · rcases le_total lam 1 with hle1 | hge1
        · have h := hhom_pair hlam_pos hle1 x
          simp only [one_smul, div_one] at h
          exact ((div_eq_iff hlam_pos.ne').mp h.symm).trans (mul_comm _ _)
        · have h := hhom_pair zero_lt_one hge1 x
          simp only [one_smul, div_one] at h
          exact ((div_eq_iff hlam_pos.ne').mp h).trans (mul_comm _ _)
    -- Construct `K = {x : E | ψ x ≤ 1}`
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    obtain ⟨u_min, hu_mem, hu_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS_ne
      hψ_cont.continuousOn
    have hu_ne : u_min ≠ 0 := by
      intro h0; have := mem_sphere_zero_iff_norm.mp hu_mem; simp [h0] at this
    have hm_pos : 0 < ψ u_min := hψ_pos u_min hu_ne
    have hK_bdd : IsBounded {x : E | ψ x ≤ 1} := by
      refine isBounded_iff_forall_norm_le.mpr ⟨(ψ u_min)⁻¹, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, inv_nonneg.mpr hm_pos.le]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hu_x : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
        have hmin_x : ψ u_min ≤ ψ (‖x‖⁻¹ • x) := hu_min hu_x
        rw [hψ_hom ‖x‖⁻¹ (inv_nonneg.mpr hx_pos.le) x] at hmin_x
        have h1 : ψ u_min * ‖x‖ ≤ ψ x := by
          have := mul_le_mul_of_nonneg_left hmin_x hx_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul, mul_comm] at this
        have h2 : ψ u_min * ‖x‖ ≤ 1 := h1.trans hx
        rwa [← le_inv_mul_iff₀ hm_pos, mul_one] at h2
    have hK_closed : IsClosed {x : E | ψ x ≤ 1} := isClosed_le hψ_cont continuous_const
    let K : ConvexBody E :=
      { carrier := {x : E | ψ x ≤ 1}
        convex' := by simpa using hψ_conv.convex_le 1
        isCompact' := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
        nonempty' := ⟨0, by rw [mem_ofPred_eq, hψ0]; exact zero_le_one⟩ }
    have h0K : (0 : E) ∈ interior (K : Set E) := by
      have hopen : IsOpen {x : E | ψ x < 1} := isOpen_lt hψ_cont continuous_const
      have hsub : {x : E | ψ x < 1} ⊆ (K : Set E) :=
        fun _ (hx : ψ _ < 1) ↦ show ψ _ ≤ 1 from le_of_lt hx
      have h0lt : (0 : E) ∈ {x : E | ψ x < 1} := by change ψ 0 < 1; rw [hψ0]; norm_num
      exact interior_maximal hsub hopen h0lt
    refine ⟨K, h0K, fun x ↦ ?_⟩
    have hg_eq : gauge (K : Set E) x = ψ x := by
      by_cases hx0 : x = 0
      · subst hx0; rw [gauge_zero, hψ0]
      · have hψx_pos : 0 < ψ x := hψ_pos x hx0
        refine le_antisymm ?_ ?_
        · refine (ConvexBody.gauge_le_iff_mem_smul h0K hψx_pos).mpr ?_
          refine ⟨(ψ x)⁻¹ • x, ?_, smul_inv_smul₀ hψx_pos.ne' x⟩
          change ψ ((ψ x)⁻¹ • x) ≤ 1
          rw [hψ_hom _ (inv_nonneg.mpr hψx_pos.le), inv_mul_cancel₀ hψx_pos.ne']
        · have hgx_pos : 0 < gauge (K : Set E) x := (ConvexBody.gauge_pos_iff h0K).mpr hx0
          obtain ⟨z, hzK, hzx⟩ :=
            (ConvexBody.gauge_le_iff_mem_smul h0K hgx_pos).mp (le_rfl : gauge (K : Set E) x ≤ _)
          have hψz : ψ z ≤ 1 := hzK
          have hzx' : gauge (K : Set E) x • z = x := hzx
          calc ψ x = ψ (gauge (K : Set E) x • z) := by rw [hzx']
            _ = gauge (K : Set E) x * ψ z := hψ_hom _ hgx_pos.le z
            _ ≤ gauge (K : Set E) x * 1 := mul_le_mul_of_nonneg_left hψz hgx_pos.le
            _ = gauge (K : Set E) x := mul_one _
    rw [hg_eq]
    dsimp [ψ]; ring

/-! ### 3. Gaussian-exponential transport function $\tau$ -/

/-- Upper Gaussian tail probability $Q(t) = \frac{1}{\sqrt{\pi}} \int_t^\infty e^{-s^2} \,
\mathrm{d}s \in (0, 1)$. -/
def gaussianTailProb (t : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * ∫ s in Ioi t, Real.exp (-s ^ 2)

/-- Strict bounds $0 < Q(t) < 1$ and decomposition $Q(t) + \frac{1}{\sqrt{\pi}} \int_{-\infty}^t
e^{-s^2} \, \mathrm{d}s = 1$. -/
theorem gaussianTailProb_bounds (t : ℝ) :
    0 < gaussianTailProb t ∧ gaussianTailProb t < 1 ∧
      gaussianTailProb t + (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic t, Real.exp (-s ^ 2)) = 1 := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have htot : ∫ s : ℝ, Real.exp (-s ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  have hsplit : (∫ s in Iic t, Real.exp (-s ^ 2)) + (∫ s in Ioi t, Real.exp (-s ^ 2)) =
      Real.sqrt Real.pi := by
    have hc : (Iic t)ᶜ = Ioi t := compl_Iic
    rw [← hc, integral_add_compl measurableSet_Iic hint, htot]
  have hsum1 : gaussianTailProb t +
      (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic t, Real.exp (-s ^ 2)) = 1 := by
    rw [gaussianTailProb, ← mul_add, add_comm, hsplit,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hpos_Ioi : 0 < ∫ s in Ioi t, Real.exp (-s ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint.integrableOn]
    have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-s ^ 2)) = Set.univ :=
      Set.ext fun s ↦ by simp [(Real.exp_pos _).ne']
    rw [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isOpen_Ioi.measure_pos volume ⟨t + 1, mem_Ioi.mpr (lt_add_one t)⟩
  have hpos_Iic : 0 < ∫ s in Iic t, Real.exp (-s ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint.integrableOn]
    have hsupp : Function.support (fun s : ℝ ↦ Real.exp (-s ^ 2)) = Set.univ :=
      Set.ext fun s ↦ by simp [(Real.exp_pos _).ne']
    rw [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (isOpen_Iio.measure_pos volume ⟨t - 1, mem_Iio.mpr (sub_one_lt t)⟩).trans_le
      (measure_mono Iio_subset_Iic_self)
  have hQ_pos : 0 < gaussianTailProb t :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) hpos_Ioi
  have hIic_pos : 0 < (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic t, Real.exp (-s ^ 2)) :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) hpos_Iic
  exact ⟨hQ_pos, by linarith, hsum1⟩

/-- Interval-integral formula $Q(t) = \frac{1}{2} - \frac{1}{\sqrt{\pi}} \int_0^t e^{-s^2} \,
\mathrm{d}s$. -/
private lemma gaussianTailProb_eq_half_sub_intervalIntegral (t : ℝ) :
    gaussianTailProb t =
      1 / 2 - (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h0 : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [gaussianTailProb]
  rcases le_total 0 t with ht | ht
  · rw [intervalIntegral.integral_of_le ht]
    have hunion : Ioc 0 t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi ht
    have hdisj : Disjoint (Ioc 0 t) (Ioi t) := Ioc_disjoint_Ioi_same
    have hadd := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [hunion, h0] at hadd
    have hsub : (∫ s in Ioi t, Real.exp (-s ^ 2)) =
        Real.sqrt Real.pi / 2 - ∫ s in Ioc 0 t, Real.exp (-s ^ 2) := by linarith
    rw [hsub, mul_sub, inv_mul_eq_div, div_right_comm,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
  · rw [intervalIntegral.integral_of_ge ht, integral_Ioc_eq_integral_Ioo]
    have hunion : Ioc t 0 ∪ Ioi 0 = Ioi t := Ioc_union_Ioi_eq_Ioi ht
    have hdisj : Disjoint (Ioc t 0) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
    have hadd := setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn
    rw [hunion, h0, integral_Ioc_eq_integral_Ioo] at hadd
    rw [hadd, mul_add, add_comm, inv_mul_eq_div, div_right_comm,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring

private lemma hasDerivAt_gaussianTailProb (t : ℝ) :
    HasDerivAt gaussianTailProb (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2)) t := by
  have heq : gaussianTailProb =
      fun x : ℝ ↦ 1 / 2 - (Real.sqrt Real.pi)⁻¹ * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2) :=
    funext gaussianTailProb_eq_half_sub_intervalIntegral
  rw [heq]
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2)) := by fun_prop
  have hd_ivl : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2))
      (Real.exp (-t ^ 2)) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt).hasDerivAt
  convert (hd_ivl.const_mul (Real.sqrt Real.pi)⁻¹).const_sub (1 / 2 : ℝ) using 1
  ring

/-- **Gaussian-exponential transport function** $\tau : \mathbb{R} \to (0, \infty)$
(`\label{def.tau}`, `L716--720`): defined by
$$\int_0^{\tau(t)} e^{-l} \, \mathrm{d}l
  = \frac{1}{\sqrt{\pi}} \int_{-\infty}^t e^{-l^2} \, \mathrm{d}l.$$ -/
def transportTau (t : ℝ) : ℝ :=
  -Real.log (gaussianTailProb t)

/-- Definitional unfolding of `transportTau`. -/
theorem transportTau_def (t : ℝ) :
    transportTau t = -Real.log (gaussianTailProb t) := by
  rfl

/-- Strict positivity $\tau(t) > 0$ for all $t \in \mathbb{R}$. -/
theorem transportTau_pos (t : ℝ) : 0 < transportTau t := by
  obtain ⟨hpos, hlt1, _⟩ := gaussianTailProb_bounds t
  rw [transportTau_def]
  exact neg_pos.mpr (Real.log_neg hpos hlt1)

/-- Defining integral equation (`\label{def.tau}`, equation `(5.3)`):
$$\int_0^{\tau(t)} e^{-l} \, \mathrm{d}l
  = \frac{1}{\sqrt{\pi}} \int_{-\infty}^t e^{-l^2} \, \mathrm{d}l.$$ -/
theorem transportTau_integral_eq (t : ℝ) :
    (∫ l in (0 : ℝ)..transportTau t, Real.exp (-l)) =
      (Real.sqrt Real.pi)⁻¹ * ∫ l in Iic t, Real.exp (-l ^ 2) := by
  obtain ⟨hQ_pos, _, hsum1⟩ := gaussianTailProb_bounds t
  have hftc : ∀ x : ℝ, HasDerivAt (fun l : ℝ ↦ -Real.exp (-l)) (Real.exp (-x)) x := fun x ↦ by
    convert (HasDerivAt.exp (hasDerivAt_neg x)).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hftc x)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp only [neg_zero, Real.exp_zero, sub_neg_eq_add]
  rw [transportTau_def, neg_neg, Real.exp_log hQ_pos]
  linarith

/-- Exact first derivative of `transportTau`:
$\tau'(t) = \frac{1}{\sqrt{\pi}} \exp(\tau(t) - t^2)$. -/
theorem hasDerivAt_transportTau (t : ℝ) :
    HasDerivAt transportTau ((Real.sqrt Real.pi)⁻¹ * Real.exp (transportTau t - t ^ 2)) t := by
  obtain ⟨hQ_pos, _, _⟩ := gaussianTailProb_bounds t
  have hd_log : HasDerivAt transportTau
      (-(-(Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) / gaussianTailProb t)) t :=
    ((hasDerivAt_gaussianTailProb t).log hQ_pos.ne').neg
  refine hd_log.congr_deriv ?_
  have hexp_tau : Real.exp (transportTau t) = (gaussianTailProb t)⁻¹ := by
    rw [transportTau_def, Real.exp_neg, Real.exp_log hQ_pos]
  rw [sub_eq_add_neg, Real.exp_add, hexp_tau]
  ring

/-- Formula for `deriv transportTau` and strict positivity $\tau'(t) > 0$. -/
theorem deriv_transportTau_eq_and_pos (t : ℝ) :
    deriv transportTau t = (Real.sqrt Real.pi)⁻¹ * Real.exp (transportTau t - t ^ 2) ∧
      0 < deriv transportTau t := by
  have hd := (hasDerivAt_transportTau t).deriv
  exact ⟨hd, hd ▸ mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)⟩

/-- Differential equation of $\tau$ (`L745`):
$$-\tau(t) + \log \tau'(t) = -\log \sqrt{\pi} - t^2.$$ -/
theorem neg_transportTau_add_log_deriv (t : ℝ) :
    -transportTau t + Real.log (deriv transportTau t) =
      -Real.log (Real.sqrt Real.pi) - t ^ 2 := by
  rw [(deriv_transportTau_eq_and_pos t).1,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]
  ring

/-- Exact second derivative of `transportTau`:
$\tau''(t) = \tau'(t) (\tau'(t) - 2 t)$. -/
theorem hasDerivAt_deriv_transportTau (t : ℝ) :
    HasDerivAt (deriv transportTau)
      (deriv transportTau t * (deriv transportTau t - 2 * t)) t := by
  have hfun : deriv transportTau =
      fun s : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (transportTau s - s ^ 2) :=
    funext fun s ↦ (deriv_transportTau_eq_and_pos s).1
  rw [hfun]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ transportTau s - s ^ 2)
      ((Real.sqrt Real.pi)⁻¹ * Real.exp (transportTau t - t ^ 2) - 2 * t) t := by
    convert (hasDerivAt_transportTau t).sub (hasDerivAt_pow 2 t) using 1
    simp
  convert (HasDerivAt.exp hd_inner).const_mul (Real.sqrt Real.pi)⁻¹ using 1
  ring

/-- Continuity of `transportTau`, `deriv transportTau`, and `deriv (deriv transportTau)`. -/
theorem continuous_transportTau_and_derivs :
    Continuous transportTau ∧ Continuous (deriv transportTau) ∧
      Continuous (deriv (deriv transportTau)) := by
  have hc0 : Continuous transportTau :=
    (show Differentiable ℝ transportTau from
      fun t ↦ (hasDerivAt_transportTau t).differentiableAt).continuous
  have hc1 : Continuous (deriv transportTau) :=
    (show Differentiable ℝ (deriv transportTau) from
      fun t ↦ (hasDerivAt_deriv_transportTau t).differentiableAt).continuous
  have heq2 : deriv (deriv transportTau) =
      fun t : ℝ ↦ deriv transportTau t * (deriv transportTau t - 2 * t) :=
    funext fun t ↦ (hasDerivAt_deriv_transportTau t).deriv
  exact ⟨hc0, hc1, heq2 ▸ hc1.mul (hc1.sub (continuous_const.mul continuous_id))⟩

/-- Strict monotonicity of `transportTau : ℝ → ℝ`. -/
theorem strictMono_transportTau : StrictMono transportTau :=
  strictMono_of_deriv_pos fun t ↦ (deriv_transportTau_eq_and_pos t).2

/-- Surjectivity of `transportTau` onto $(0, \infty)$:
$\mathrm{range}(\tau) = (0, \infty)$. -/
theorem range_transportTau : Set.range transportTau = Ioi (0 : ℝ) := by
  refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact transportTau_pos t) fun y hy ↦ ?_
  have hp_pos : 0 < Real.exp (-y) := Real.exp_pos _
  have hp_lt1 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  set p := Real.exp (-y)
  have hint_half : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have htot_half : ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) =
      Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [integral_gaussian, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
      Real.sqrt_mul (by norm_num)]
  have hint1 : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have htail_hi : ∀ u : ℝ, 0 ≤ u →
      gaussianTailProb u ≤ Real.sqrt 2 / (1 + u ^ 2 / 2) := by
    intro u _
    have hdom : ∀ s ∈ Ioi u, Real.exp (-s ^ 2) ≤
        Real.exp (-u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      intro s hs
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsu : u < s := hs
      nlinarith
    have hint_le : (∫ s in Ioi u, Real.exp (-s ^ 2)) ≤
        Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) := by
      calc (∫ s in Ioi u, Real.exp (-s ^ 2))
          ≤ ∫ s in Ioi u, Real.exp (-u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
            setIntegral_mono_on hint1.integrableOn
              (hint_half.integrableOn.const_mul _) measurableSet_Ioi hdom
        _ = Real.exp (-u ^ 2 / 2) * ∫ s in Ioi u, Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
            integral_const_mul _ _
        _ ≤ Real.exp (-u ^ 2 / 2) * ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact setIntegral_le_integral hint_half (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) := by rw [htot_half]
    have hQ : gaussianTailProb u ≤ Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := by
      rw [gaussianTailProb]
      calc (Real.sqrt Real.pi)⁻¹ * ∫ s in Ioi u, Real.exp (-s ^ 2)
          ≤ (Real.sqrt Real.pi)⁻¹ *
              (Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := by
            have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [hne]
    have hexp_ge : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 2)]
    calc gaussianTailProb u ≤ Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := hQ
      _ = Real.sqrt 2 / Real.exp (u ^ 2 / 2) := by
          rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ Real.sqrt 2 / (1 + u ^ 2 / 2) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hexp_ge
  have htail_lo : ∀ u : ℝ, 0 ≤ u →
      1 - Real.sqrt 2 / (1 + u ^ 2 / 2) ≤ gaussianTailProb (-u) := by
    intro u hu
    obtain ⟨_, _, hsum1⟩ := gaussianTailProb_bounds (-u)
    have hdom : ∀ s ∈ Iic (-u), Real.exp (-s ^ 2) ≤
        Real.exp (-u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
      intro s hs
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsu : s ≤ -u := hs
      nlinarith
    have hint_le : (∫ s in Iic (-u), Real.exp (-s ^ 2)) ≤
        Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) := by
      calc (∫ s in Iic (-u), Real.exp (-s ^ 2))
          ≤ ∫ s in Iic (-u), Real.exp (-u ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
            setIntegral_mono_on hint1.integrableOn
              (hint_half.integrableOn.const_mul _) measurableSet_Iic hdom
        _ = Real.exp (-u ^ 2 / 2) * ∫ s in Iic (-u), Real.exp (-(1 / 2 : ℝ) * s ^ 2) :=
            integral_const_mul _ _
        _ ≤ Real.exp (-u ^ 2 / 2) * ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact setIntegral_le_integral hint_half (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        _ = Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi) := by rw [htot_half]
    have hIic : (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic (-u), Real.exp (-s ^ 2)) ≤
        Real.sqrt 2 / (1 + u ^ 2 / 2) := by
      have h1 : (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic (-u), Real.exp (-s ^ 2)) ≤
          Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := by
        calc (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic (-u), Real.exp (-s ^ 2))
            ≤ (Real.sqrt Real.pi)⁻¹ *
                (Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * Real.sqrt Real.pi)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := by
              have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
              field_simp [hne]
      have hexp_ge : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (u ^ 2 / 2)]
      calc (Real.sqrt Real.pi)⁻¹ * (∫ s in Iic (-u), Real.exp (-s ^ 2))
          ≤ Real.sqrt 2 * Real.exp (-u ^ 2 / 2) := h1
        _ = Real.sqrt 2 / Real.exp (u ^ 2 / 2) := by
            rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        _ ≤ Real.sqrt 2 / (1 + u ^ 2 / 2) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hexp_ge
    linarith
  have hsqrt2_lt2 : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  set u_hi : ℝ := 2 / p
  set u_lo : ℝ := 2 / (1 - p)
  have hu_hi_pos : 0 < u_hi := div_pos (by norm_num) hp_pos
  have hu_lo_pos : 0 < u_lo := div_pos (by norm_num) (sub_pos.mpr hp_lt1)
  have hQ_hi : gaussianTailProb u_hi ≤ p := by
    have h1 := htail_hi u_hi hu_hi_pos.le
    have hden : 2 / p < 1 + u_hi ^ 2 / 2 := by
      have hp2 : p < 1 := hp_lt1
      have : 1 / p < 1 / p ^ 2 := by
        rw [one_div, one_div]
        exact inv_strictAnti₀ (pow_pos hp_pos 2) (by nlinarith)
      dsimp [u_hi]
      have hsq : (2 / p) ^ 2 / 2 = 2 * (1 / p ^ 2) := by field_simp [hp_pos.ne']
      rw [hsq]
      have : 2 / p = 2 * (1 / p) := by ring
      linarith
    have h2 : Real.sqrt 2 / (1 + u_hi ^ 2 / 2) < 2 / (2 / p) := by
      calc Real.sqrt 2 / (1 + u_hi ^ 2 / 2) < 2 / (1 + u_hi ^ 2 / 2) :=
            div_lt_div_of_pos_right hsqrt2_lt2 (by positivity)
        _ < 2 / (2 / p) :=
            div_lt_div_of_pos_left (by norm_num) (div_pos (by norm_num) hp_pos) hden
    have h2_eq : 2 / (2 / p) = p := by field_simp [hp_pos.ne']
    linarith
  have hQ_lo : p ≤ gaussianTailProb (-u_lo) := by
    have h1 := htail_lo u_lo hu_lo_pos.le
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    have h1mp_lt1 : 1 - p < 1 := by linarith
    have hden : 2 / (1 - p) < 1 + u_lo ^ 2 / 2 := by
      have : 1 / (1 - p) < 1 / (1 - p) ^ 2 := by
        rw [one_div, one_div]
        exact inv_strictAnti₀ (pow_pos h1mp_pos 2) (by nlinarith)
      dsimp [u_lo]
      have hsq : (2 / (1 - p)) ^ 2 / 2 = 2 * (1 / (1 - p) ^ 2) := by field_simp [h1mp_pos.ne']
      rw [hsq]
      have : 2 / (1 - p) = 2 * (1 / (1 - p)) := by ring
      linarith
    have h2 : Real.sqrt 2 / (1 + u_lo ^ 2 / 2) < 2 / (2 / (1 - p)) := by
      calc Real.sqrt 2 / (1 + u_lo ^ 2 / 2) < 2 / (1 + u_lo ^ 2 / 2) :=
            div_lt_div_of_pos_right hsqrt2_lt2 (by positivity)
        _ < 2 / (2 / (1 - p)) :=
            div_lt_div_of_pos_left (by norm_num) (div_pos (by norm_num) h1mp_pos) hden
    have h2_eq : 2 / (2 / (1 - p)) = 1 - p := by field_simp [h1mp_pos.ne']
    linarith
  have hcont_Q : Continuous gaussianTailProb :=
    (show Differentiable ℝ gaussianTailProb from
      fun t ↦ (hasDerivAt_gaussianTailProb t).differentiableAt).continuous
  obtain ⟨t, _, htQ⟩ := intermediate_value_Icc' (by linarith : -u_lo ≤ u_hi)
    hcont_Q.continuousOn ⟨hQ_hi, hQ_lo⟩
  refine ⟨t, ?_⟩
  rw [transportTau_def, htQ, Real.log_exp (-y), neg_neg]

/-- Mill's ratio inequality `2 * t < deriv transportTau t` and strict monotonicity of
`deriv transportTau` (`\tau''(t) > 0`, used for equality rigidity in Proposition 3.1 and
Lemma 5.3). -/
theorem strictMono_deriv_transportTau : StrictMono (deriv transportTau) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_deriv_transportTau t).deriv]
  refine mul_pos (deriv_transportTau_eq_and_pos t).2 (sub_pos.mpr ?_)
  rcases le_or_gt t 0 with ht | ht
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht).trans_lt
      (deriv_transportTau_eq_and_pos t).2
  · obtain ⟨hQ_pos, _, _⟩ := gaussianTailProb_bounds t
    have hint1 : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq one_pos
    have hint_lin : IntegrableOn
        (fun s : ℝ ↦ Real.exp (t ^ 2) * Real.exp ((-2 * t) * s)) (Ioi t) :=
      (integrableOn_exp_mul_Ioi (by linarith : -2 * t < 0) t).const_mul _
    have hdiff_pos : 0 < ∫ s in Ioi t,
        (Real.exp (t ^ 2) * Real.exp ((-2 * t) * s) - Real.exp (-s ^ 2)) := by
      have hnn : ∀ s : ℝ,
          0 ≤ Real.exp (t ^ 2) * Real.exp ((-2 * t) * s) - Real.exp (-s ^ 2) := fun s ↦ by
        rw [← Real.exp_add, sub_nonneg, Real.exp_le_exp]
        have hsq : 0 ≤ (s - t) ^ 2 := sq_nonneg (s - t)
        linarith
      rw [integral_pos_iff_support_of_nonneg hnn (hint_lin.sub hint1.integrableOn)]
      have hsub : Ioi t ⊆ Function.support
          (fun s : ℝ ↦ Real.exp (t ^ 2) * Real.exp ((-2 * t) * s) - Real.exp (-s ^ 2)) := by
        intro s hs
        have hst : t < s := hs
        rw [Function.mem_support, sub_ne_zero, ← Real.exp_add]
        refine (Real.exp_lt_exp.mpr ?_).ne'
        have hsq : 0 < (s - t) ^ 2 := pow_pos (sub_pos.mpr hst) 2
        linarith
      exact (isOpen_Ioi.measure_pos volume ⟨t + 1, mem_Ioi.mpr (lt_add_one t)⟩).trans_le
        (by rw [Measure.restrict_apply' measurableSet_Ioi]
            exact measure_mono (subset_inter hsub Subset.rfl))
    rw [integral_sub hint_lin hint1.integrableOn, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -2 * t < 0) t] at hdiff_pos
    have hlin_eval : Real.exp (t ^ 2) * (-Real.exp ((-2 * t) * t) / (-2 * t)) =
        Real.exp (-t ^ 2) / (2 * t) := by
      have h1 : (-2 * t) * t = -(2 * t ^ 2) := by ring
      have h2 : -Real.exp (-(2 * t ^ 2)) / (-2 * t) =
          Real.exp (-(2 * t ^ 2)) / (2 * t) := by field_simp [ht.ne']
      rw [h1, h2, mul_div_assoc', ← Real.exp_add]
      congr 2
      ring
    rw [hlin_eval, sub_pos] at hdiff_pos
    have hI_pos : 0 < ∫ s in Ioi t, Real.exp (-s ^ 2) := by
      have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have := mul_pos hsqrt_pos hQ_pos
      rwa [gaussianTailProb, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
    have hmul_lt : 2 * t * (∫ s in Ioi t, Real.exp (-s ^ 2)) < Real.exp (-t ^ 2) := by
      have := mul_lt_mul_of_pos_left hdiff_pos (by positivity : 0 < 2 * t)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * t : ℝ) ≠ 0)] at this
    have hderiv_eq : deriv transportTau t =
        Real.exp (-t ^ 2) / ∫ s in Ioi t, Real.exp (-s ^ 2) := by
      rw [(deriv_transportTau_eq_and_pos t).1, sub_eq_add_neg, Real.exp_add,
        transportTau_def, Real.exp_neg, Real.exp_log hQ_pos, gaussianTailProb]
      have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hne, hI_pos.ne']
    rw [hderiv_eq, lt_div_iff₀ hI_pos]
    exact hmul_lt

end Papers.arxiv_2310_12413
