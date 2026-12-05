module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzo Maruyama, Takeru Matsuda, "Minimaxity
   under half-Cauchy type priors", arXiv:2308.09339, https://arxiv.org/abs/2308.09339. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09339.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Properties of the Prior and Marginal Density for Half-Cauchy Type Priors

Properties of the shrinkage-weight prior `\pi(\kappa)` and the induced marginal density `m(y)`
from Section 2 of Maruyama and Matsuda (`arXiv:2308.09339v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.halfCauchyPriorKappa_changeOfVariables`: Jacobian identity transforming
  `\pi(\kappa) = \kappa^{-1/2}(1-\kappa)^{-1/2}` under `\kappa = 1/(1 + \lambda^2)` to the
  half-Cauchy density `2 / (1 + \lambda^2)` on `(0, \infty)`.
- `Papers.arxiv_2308_09339.integral_halfCauchyPriorKappa`: total mass
  `\int_0^1 \pi(\kappa)\,d\kappa = \pi` of the unnormalized half-Cauchy shrinkage prior.
- `Papers.arxiv_2308_09339.integrableOn_rpow_sub_mul_h`,
  `Papers.arxiv_2308_09339.integral_rpow_sub_mul_h_pos`: integrability and strict positivity on
  `(0, 1)` of `\kappa^{\alpha-1}(1-\kappa)^{b-1}h(\kappa)` under standing regularity assumptions.
- `Papers.arxiv_2308_09339.priorKappa_integrableOn`,
  `Papers.arxiv_2308_09339.integral_priorKappa_pos`: propriety and positive total mass of the
  shrinkage-weight prior `\pi(\kappa)`.
- `Papers.arxiv_2308_09339.norm_sub_sq_add_div_norm_sq`,
  `Papers.arxiv_2308_09339.marginalDensity_eq_integral`,
  `Papers.arxiv_2308_09339.marginalDensity_pos`,
  `Papers.arxiv_2308_09339.marginalDensity_le_zero`: quadratic completion identity, marginal
  density representation `m(y) = m_*(\|y\|^2)`, positivity, and finiteness for all
  `y \in \mathbb{R}^p`.
- `Papers.arxiv_2308_09339.hasDerivAt_radialMarginal`,
  `Papers.arxiv_2308_09339.hasDerivAt_radialMarginalDeriv`,
  `Papers.arxiv_2308_09339.radialMarginalDeriv_neg`,
  `Papers.arxiv_2308_09339.radialMarginalSecondDeriv_pos`,
  `Papers.arxiv_2308_09339.hasFDerivAt_log_marginalDensity`,
  `Papers.arxiv_2308_09339.tweedie_bayesEstimator`: differentiation under the integral sign for
  `m_*(s)` and Tweedie's formula `\hat{\beta}(y) = y + \nabla \log m(y)`.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 2,
  `\eqref{prior.half}`, `\ref{lem.prop.prior}` (`\ref{lem.prop.prior.3}`,
  `\ref{lem.prop.prior.5}`), `\eqref{my.1}`, `\eqref{marginal.0}`, `\eqref{hat.beta}`.

## Formalization Notes

None for the results in this file.
-/

public section

namespace Papers.arxiv_2308_09339

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

/-! ### Half-Cauchy scale parameterization -/

/-- Under the scale parameterization `\lambda = \sqrt{(1-\kappa)/\kappa}` with inverse
`\kappa(\lambda) = 1/(1 + \lambda^2)` for `\lambda > 0`, the unnormalized half-Cauchy shrinkage
prior transforms to `2 / (1 + \lambda^2)`. -/
theorem halfCauchyPriorKappa_changeOfVariables {lam : ℝ} (hlam : 0 < lam) :
    halfCauchyPriorKappa (1 / (1 + lam ^ 2)) *
        |deriv (fun t : ℝ ↦ 1 / (1 + t ^ 2)) lam| =
      2 / (1 + lam ^ 2) := by
  have hden : 0 < 1 + lam ^ 2 := by positivity
  have hden_ne : 1 + lam ^ 2 ≠ 0 := hden.ne'
  have hsub : 1 - 1 / (1 + lam ^ 2) = lam ^ 2 / (1 + lam ^ 2) := by
    field_simp [hden_ne]
    ring
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t ^ 2)) (-2 * lam / (1 + lam ^ 2) ^ 2) lam := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * lam) lam := by
      simpa using ((hasDerivAt_pow 2 lam).const_add (1 : ℝ))
    have h2 := h1.inv hden_ne
    convert h2 using 1
    · ext t; simp [one_div]
    · ring
  rw [halfCauchyPriorKappa_apply, hsub, hderiv.deriv]
  have hrpow1 : (1 / (1 + lam ^ 2)) ^ (-(1 / 2 : ℝ)) = (1 + lam ^ 2) ^ (1 / 2 : ℝ) := by
    rw [one_div, Real.inv_rpow hden.le, Real.rpow_neg hden.le, inv_inv]
  have hrpow2 : (lam ^ 2 / (1 + lam ^ 2)) ^ (-(1 / 2 : ℝ)) =
      (1 + lam ^ 2) ^ (1 / 2 : ℝ) / lam := by
    rw [Real.div_rpow (sq_nonneg lam) hden.le, Real.rpow_neg (sq_nonneg lam),
      Real.rpow_neg hden.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hlam.le, one_div,
      div_inv_eq_mul, mul_comm, ← div_eq_mul_inv]
  have habs : |-2 * lam / (1 + lam ^ 2) ^ 2| = 2 * lam / (1 + lam ^ 2) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hden)]
    have hnum : |-2 * lam| = 2 * lam := by
      rw [show (-2 : ℝ) * lam = -(2 * lam) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [hnum]
  rw [hrpow1, hrpow2, habs]
  have hsq : (1 + lam ^ 2) ^ (1 / 2 : ℝ) * (1 + lam ^ 2) ^ (1 / 2 : ℝ) = 1 + lam ^ 2 := by
    rw [← Real.rpow_add hden]
    norm_num
  calc
    (1 + lam ^ 2) ^ (1 / 2 : ℝ) * ((1 + lam ^ 2) ^ (1 / 2 : ℝ) / lam) *
        (2 * lam / (1 + lam ^ 2) ^ 2)
      = ((1 + lam ^ 2) ^ (1 / 2 : ℝ) * (1 + lam ^ 2) ^ (1 / 2 : ℝ)) / lam *
          (2 * lam / (1 + lam ^ 2) ^ 2) := by ring
    _ = (1 + lam ^ 2) / lam * (2 * lam / (1 + lam ^ 2) ^ 2) := by rw [hsq]
    _ = 2 / (1 + lam ^ 2) := by
        have hlam_ne : lam ≠ 0 := hlam.ne'
        field_simp [hlam_ne, hden_ne]

/-- The unnormalized half-Cauchy shrinkage prior is integrable on `(0, 1)`. -/
theorem halfCauchyPriorKappa_integrableOn :
    MeasureTheory.IntegrableOn halfCauchyPriorKappa (Set.Ioo 0 1) := by
  rw [halfCauchyPriorKappa_def, priorKappa_def]
  simpa using (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 / 2) (b := 1 / 2)).mpr
    ⟨by norm_num, by norm_num⟩

/-- The integral of the unnormalized half-Cauchy shrinkage prior over `(0, 1)` equals `\pi`. -/
theorem integral_halfCauchyPriorKappa :
    (∫ κ in (0 : ℝ)..1, halfCauchyPriorKappa κ) = Real.pi := by
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hbeta] at h
  simpa [halfCauchyPriorKappa_def, priorKappa_def, mul_one] using h

/-! ### General integrability criterion and propriety of `\pi(\kappa)` -/

private theorem integrableOn_rpow_sub_mul_h_upper {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    MeasureTheory.IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioo (1 / 2) 1) := by
  have hsub_ioc : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ioc 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], hx.2⟩
  have hcont_h : ContinuousOn h (Set.Icc (1 / 2 : ℝ) 1) :=
    H.contDiffOn.continuousOn.mono hsub_ioc
  obtain ⟨κ₁, _, hmax_h⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont_h
  have hcont_rpow : ContinuousOn (fun κ : ℝ ↦ κ ^ (α - 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (show x ≠ 0 by linarith [hx.1])
  obtain ⟨κ₂, hκ₂_mem, hmax_rpow⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont_rpow
  have hbase : MeasureTheory.IntegrableOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo (1 / 2) 1) := by
    have h01 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := b)).mpr
      ⟨zero_lt_one, H.b_pos⟩
    have h01' : MeasureTheory.IntegrableOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo 0 1) := by
      simpa using h01
    exact h01'.mono_set (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
  have haesm : AEStronglyMeasurable (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (volume.restrict (Set.Ioo (1 / 2) 1)) := by
    refine (((hcont_rpow.mono Set.Ioo_subset_Icc_self).mul ?_).mul
      (hcont_h.mono Set.Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2))
  refine (hbase.const_mul (κ₂ ^ (α - 1) * h κ₁)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ_icc : κ ∈ Set.Icc (1 / 2 : ℝ) 1 := Set.Ioo_subset_Icc_self hκ
  have hκ_pos : 0 < κ := by linarith [hκ.1]
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hh_pos : 0 < h κ := H.h_pos (hsub_ioc hκ_icc)
  have hr1 : 0 ≤ κ ^ (α - 1) := Real.rpow_nonneg hκ_pos.le _
  have hr2 : 0 ≤ (1 - κ) ^ (b - 1) := Real.rpow_nonneg h1κ_pos.le _
  have hκ₂_nonneg : 0 ≤ κ₂ ^ (α - 1) := Real.rpow_nonneg (by linarith [hκ₂_mem.1]) _
  have hle1 : κ ^ (α - 1) ≤ κ₂ ^ (α - 1) := hmax_rpow hκ_icc
  have hle2 : h κ ≤ h κ₁ := hmax_h hκ_icc
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr1 hr2) hh_pos.le)]
  calc
    κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
      = (κ ^ (α - 1) * h κ) * (1 - κ) ^ (b - 1) := by ring
    _ ≤ (κ₂ ^ (α - 1) * h κ₁) * (1 - κ) ^ (b - 1) := by gcongr

private theorem exists_rpow_bound_near_zero_of_regular {a b δ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hδ : 0 < δ) :
    ∃ C > 0, ∃ u₀ > 0, u₀ ≤ 1 / 2 ∧ ∀ κ ∈ Set.Ioc (0 : ℝ) u₀, h κ ≤ C * κ ^ (-δ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp H.tendsto_logDerivRatio δ hδ
  set u₀ : ℝ := min (1 / 2) (r / 2)
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (half_pos hr_pos)
  have hu₀_half : u₀ ≤ 1 / 2 := min_le_left _ _
  have hu₀_ioc : u₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu₀_pos, by linarith⟩
  refine ⟨h u₀ * u₀ ^ δ, mul_pos (H.h_pos hu₀_ioc) (Real.rpow_pos_of_pos hu₀_pos _),
    u₀, hu₀_pos, hu₀_half, fun κ hκ ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ Real.log (h x) + δ * Real.log x
  have hsub_ioc : Set.Icc κ u₀ ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le hκ.1 hx.1, le_trans hx.2 (by linarith)⟩
  have hcont_g : ContinuousOn g (Set.Icc κ u₀) := by
    refine ((H.contDiffOn.continuousOn.mono hsub_ioc).log fun x hx ↦
      (H.h_pos (hsub_ioc hx)).ne').add (continuousOn_const.mul ?_)
    exact continuousOn_id.log fun x hx ↦ (hsub_ioc hx).1.ne'
  have hderiv_g : ∀ x ∈ Set.Ioo κ u₀,
      HasDerivAt g (deriv h x / h x + δ * x⁻¹) x := by
    intro x hx
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := hsub_ioc (Set.Ioo_subset_Icc_self hx)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_ioc.1, lt_of_lt_of_le hx.2 (by linarith)⟩
    have hdiff_h : DifferentiableAt ℝ h x :=
      ((H.contDiffOn.mono Set.Ioo_subset_Ioc_self).differentiableOn one_ne_zero x
        hx_ioo).differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
    have h1 : HasDerivAt (fun t ↦ Real.log (h t)) (deriv h x / h x) x :=
      hdiff_h.hasDerivAt.log (H.h_pos hx_ioc).ne'
    have h2 : HasDerivAt (fun t ↦ δ * Real.log t) (δ * x⁻¹) x :=
      (Real.hasDerivAt_log hx_ioc.1.ne').const_mul δ
    exact h1.add h2
  have hmono : MonotoneOn g (Set.Icc κ u₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc κ u₀) hcont_g
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hderiv_g x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv_g x hx).deriv]
    have hx_pos : 0 < x := lt_trans hκ.1 hx.1
    have hx_dist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      calc
        x < u₀ := hx.2
        _ ≤ r / 2 := min_le_right _ _
        _ < r := half_lt_self hr_pos
    have hbound : |x * deriv h x / h x| < δ := by
      have h1 := hr hx_pos hx_dist
      rwa [Real.dist_eq, sub_zero] at h1
    have hneg : -δ ≤ x * deriv h x / h x := neg_le_of_abs_le hbound.le
    have hrew : deriv h x / h x + δ * x⁻¹ = x⁻¹ * (x * deriv h x / h x + δ) := by
      field_simp [hx_pos.ne']
    rw [hrew]
    exact mul_nonneg (inv_nonneg.mpr hx_pos.le) (by linarith)
  have hg_le : g κ ≤ g u₀ :=
    hmono ⟨le_rfl, hκ.2⟩ ⟨hκ.2, le_rfl⟩ hκ.2
  have hexp_le : Real.exp (g κ) ≤ Real.exp (g u₀) := Real.exp_le_exp.mpr hg_le
  have hexp_κ : Real.exp (g κ) = h κ * κ ^ δ := by
    simp only [g]
    rw [Real.exp_add, Real.exp_log (H.h_pos (hsub_ioc ⟨le_rfl, hκ.2⟩)),
      mul_comm δ, Real.rpow_def_of_pos hκ.1]
  have hexp_u₀ : Real.exp (g u₀) = h u₀ * u₀ ^ δ := by
    simp only [g]
    rw [Real.exp_add, Real.exp_log (H.h_pos hu₀_ioc),
      mul_comm δ, Real.rpow_def_of_pos hu₀_pos]
  rw [hexp_κ, hexp_u₀] at hexp_le
  have hrpow_nonneg : 0 ≤ κ ^ (-δ) := Real.rpow_nonneg hκ.1.le _
  calc
    h κ = (h κ * κ ^ δ) * κ ^ (-δ) := by
      rw [mul_assoc, ← Real.rpow_add hκ.1, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (h u₀ * u₀ ^ δ) * κ ^ (-δ) := by gcongr

private theorem integrableOn_rpow_sub_mul_h_lower {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))) :
    MeasureTheory.IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioo 0 (1 / 2)) := by
  have hb1 : b - 1 ≤ 0 := by linarith [H.b_lt_one]
  rcases hα with hα_pos | ⟨rfl, hint⟩
  · obtain ⟨C, hC_pos, u₀, hu₀_pos, hu₀_half, hbound⟩ :=
      exists_rpow_bound_near_zero_of_regular H (half_pos hα_pos)
    have h_low : MeasureTheory.IntegrableOn
        (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) (Set.Ioo 0 u₀) := by
      have hbase : MeasureTheory.IntegrableOn (fun κ : ℝ ↦ κ ^ (α / 2 - 1)) (Set.Ioo 0 u₀) := by
        have h01 := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
          (a := α / 2) (b := 1)).mpr ⟨half_pos hα_pos, zero_lt_one⟩
        have h01' : MeasureTheory.IntegrableOn (fun κ : ℝ ↦ κ ^ (α / 2 - 1)) (Set.Ioo 0 1) := by
          simpa using h01
        exact h01'.mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith))
      have haesm : AEStronglyMeasurable (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
          (volume.restrict (Set.Ioo 0 u₀)) := by
        have hsub : Set.Ioo 0 u₀ ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
        refine (((continuousOn_id.rpow_const fun x hx ↦
          Or.inl (fun h0 ↦ by dsimp at h0; linarith [hx.1])).mul
          ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (sub_ne_zero.mpr fun h1 ↦ by dsimp at h1; linarith [hx.2]))).mul
          (H.contDiffOn.continuousOn.mono hsub)).aestronglyMeasurable measurableSet_Ioo
      refine (hbase.const_mul (C * (1 / 2 : ℝ) ^ (b - 1))).mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
      have hκ_pos : 0 < κ := hκ.1
      have h1κ_half : (1 / 2 : ℝ) ≤ 1 - κ := by linarith [hκ.2]
      have h1κ_pos : 0 < 1 - κ := by linarith
      have hh_pos : 0 < h κ := H.h_pos ⟨hκ_pos, by linarith [hκ.2]⟩
      have h1κ_le : (1 - κ) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h1κ_half hb1
      have hh_le : h κ ≤ C * κ ^ (-(α / 2)) := hbound κ (Set.Ioo_subset_Ioc_self hκ)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
        (Real.rpow_nonneg h1κ_pos.le _)) hh_pos.le)]
      calc
        κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
          ≤ κ ^ (α - 1) * (1 / 2 : ℝ) ^ (b - 1) * (C * κ ^ (-(α / 2))) := by
            gcongr
        _ = (C * (1 / 2 : ℝ) ^ (b - 1)) * (κ ^ (α - 1) * κ ^ (-(α / 2))) := by ring
        _ = (C * (1 / 2 : ℝ) ^ (b - 1)) * κ ^ (α / 2 - 1) := by
            rw [← Real.rpow_add hκ_pos]
            ring_nf
    have h_mid : MeasureTheory.IntegrableOn
        (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) (Set.Ico u₀ (1 / 2)) := by
      have hsub : Set.Icc u₀ (1 / 2 : ℝ) ⊆ Set.Ioc 0 1 := fun x hx ↦
        ⟨lt_of_lt_of_le hu₀_pos hx.1, by linarith [hx.2]⟩
      have hcont : ContinuousOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
          (Set.Icc u₀ (1 / 2 : ℝ)) := by
        refine ((continuousOn_id.rpow_const fun x hx ↦
          Or.inl (fun h0 ↦ by dsimp at h0; linarith [hu₀_pos, hx.1])).mul
          ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
            Or.inl (sub_ne_zero.mpr fun h1 ↦ by dsimp at h1; linarith [hx.2]))).mul
          (H.contDiffOn.continuousOn.mono hsub)
      exact hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hunion : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 u₀ ∪ Set.Ico u₀ (1 / 2) := by
      intro κ hκ
      rcases lt_or_ge κ u₀ with hlt | hge
      · exact Or.inl ⟨hκ.1, hlt⟩
      · exact Or.inr ⟨hge, hκ.2⟩
    exact (h_low.union h_mid).mono_set hunion
  · have haesm : AEStronglyMeasurable (fun κ ↦ κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ)
        (volume.restrict (Set.Ioo 0 (1 / 2))) := by
      have hsub : Set.Ioo 0 (1 / 2 : ℝ) ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
      refine (((continuousOn_id.rpow_const fun x hx ↦
        Or.inl (fun h0 ↦ by dsimp at h0; linarith [hx.1])).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
          Or.inl (sub_ne_zero.mpr fun h1 ↦ by dsimp at h1; linarith [hx.2]))).mul
        (H.contDiffOn.continuousOn.mono hsub)).aestronglyMeasurable measurableSet_Ioo
    have hint_sub : MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 (1 / 2)) :=
      hint.mono_set (Set.Ioo_subset_Ioo le_rfl (by norm_num))
    refine (hint_sub.const_mul ((1 / 2 : ℝ) ^ (b - 1))).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hκ_pos : 0 < κ := hκ.1
    have h1κ_half : (1 / 2 : ℝ) ≤ 1 - κ := by linarith [hκ.2]
    have h1κ_pos : 0 < 1 - κ := by linarith
    have hh_pos : 0 < h κ := H.h_pos ⟨hκ_pos, by linarith [hκ.2]⟩
    have h1κ_le : (1 - κ) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1κ_half hb1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
      (Real.rpow_nonneg h1κ_pos.le _)) hh_pos.le)]
    have hrpow_inv : κ ^ ((0 : ℝ) - 1) = κ⁻¹ := by
      rw [zero_sub, Real.rpow_neg_one]
    rw [hrpow_inv]
    calc
      κ⁻¹ * (1 - κ) ^ (b - 1) * h κ
        = (1 - κ) ^ (b - 1) * (κ⁻¹ * h κ) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (b - 1) * (κ⁻¹ * h κ) := by gcongr

/-- General integrability criterion on `(0, 1)`: under `RegularPriorAssumptions a b h`, the
weighted density `\kappa^{\alpha - 1}(1 - \kappa)^{b - 1} h(\kappa)` is integrable on `(0, 1)`
whenever `\alpha > 0`, or `\alpha = 0` and `\int_0^1 \kappa^{-1} h(\kappa)\,d\kappa < \infty`. -/
theorem integrableOn_rpow_sub_mul_h {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))) :
    MeasureTheory.IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) (Set.Ioo 0 1) := by
  have h1 : MeasureTheory.IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioc 0 (1 / 2)) :=
    (integrableOn_rpow_sub_mul_h_lower H hα).congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)).symm
  have h2 := integrableOn_rpow_sub_mul_h_upper (α := α) H
  have hunion : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 (1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
    intro κ hκ
    rcases le_or_gt κ (1 / 2 : ℝ) with hle | hgt
    · exact Or.inl ⟨hκ.1, hle⟩
    · exact Or.inr ⟨hgt, hκ.2⟩
  exact (h1.union h2).mono_set hunion

/-- Under `RegularPriorAssumptions a b h` and the integrability condition on `\alpha`, the integral
`\int_0^1 \kappa^{\alpha - 1}(1 - \kappa)^{b - 1} h(\kappa)\,d\kappa` is strictly positive. -/
theorem integral_rpow_sub_mul_h_pos {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))) :
    0 < ∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ := by
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
  let f : ℝ → ℝ := fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ
  have hint_ioo : MeasureTheory.IntegrableOn f (Set.Ioo 0 1) := integrableOn_rpow_sub_mul_h H hα
  have hint_ioc : MeasureTheory.IntegrableOn f (Set.Ioc 0 1) :=
    hint_ioo.congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)).symm
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioc 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn f (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])
    have h2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_ne_zero.mpr (by dsimp; linarith [hx.2]))
    exact (h1.mul h2).mul (H.contDiffOn.continuousOn.mono hsub)
  obtain ⟨κ₀, hκ₀_mem, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont
  have hf_pos_κ₀ : 0 < f κ₀ := by
    have hκ₀_ioc := hsub hκ₀_mem
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hκ₀_ioc.1 _)
      (Real.rpow_pos_of_pos (by linarith [hκ₀_mem.2]) _)) (H.h_pos hκ₀_ioc)
  have hconst_le : (1 / 2 : ℝ) * f κ₀ ≤ ∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ := by
    have hlin : (∫ _ in (1 / 4 : ℝ)..(3 / 4), f κ₀) = (1 / 2 : ℝ) * f κ₀ := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hlin]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc (by norm_num)) fun κ hκ ↦ hmin hκ
  have hmid_le : (∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ) ≤ ∫ κ in (0 : ℝ)..1, f κ := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set hint_ioc ?_ (Eventually.of_forall fun κ hκ ↦
      ⟨by linarith [hκ.1], by linarith [hκ.2]⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
    rcases eq_or_lt_of_le hκ.2 with rfl | hlt
    · simp [f, Real.zero_rpow hb1_ne]
    · exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hκ.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)) (H.h_pos hκ)).le
  linarith

/-- Lemma 2.1, Part 1: the shrinkage-weight prior `\pi(\kappa)` is
integrable on `(0, 1)` (proper) if either `a > 0`, or `a = 0` and
`\int_0^1 \kappa^{-1} h(\kappa)\,d\kappa < \infty`. -/
theorem priorKappa_integrableOn {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (ha : 0 < a ∨ (a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))) :
    MeasureTheory.IntegrableOn (priorKappa a b h) (Set.Ioo 0 1) := by
  rw [priorKappa_def]
  exact integrableOn_rpow_sub_mul_h H ha

/-- Under the propriety conditions of Lemma 2.1 Part 1, `\int_0^1 \pi(\kappa)\,d\kappa > 0`. -/
theorem integral_priorKappa_pos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (ha : 0 < a ∨ (a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1))) :
    0 < ∫ κ in (0 : ℝ)..1, priorKappa a b h κ := by
  rw [priorKappa_def]
  exact integral_rpow_sub_mul_h_pos H ha

/-! ### Marginal density representation, positivity, and finiteness -/

/-- Quadratic completion identity (`\eqref{2.6}`):
`\|y - \beta\|^2 + \frac{\kappa}{1 - \kappa}\|\beta\|^2` equals
`\frac{1}{1 - \kappa}\|\beta - (1 - \kappa)y\|^2 + \kappa\|y\|^2`. -/
theorem norm_sub_sq_add_div_norm_sq {p : ℕ} {κ : ℝ} (hκ : κ ≠ 1)
    (y β : EuclideanSpace ℝ (Fin p)) :
    ‖y - β‖ ^ 2 + (κ / (1 - κ)) * ‖β‖ ^ 2 =
      (1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2 + κ * ‖y‖ ^ 2 := by
  have h1κ : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, real_inner_comm β y,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [h1κ]
  ring

private theorem gaussian_isotropic_shift_pdf_eq {p : ℕ} {κ : ℝ}
    (hκ1 : κ < 1) (y β : EuclideanSpace ℝ (Fin p)) :
    TauCeti.Probability.multivariateGaussianPDFReal
        ((1 - κ) • y) ((1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)) β =
      (2 * Real.pi) ^ (-(p : ℝ) / 2) *
        ((1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  let S : Matrix (Fin p) (Fin p) ℝ := (1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hS_det : S.det = (1 - κ) ^ p := by simp [S]
  have hS_inv : S⁻¹ = (1 - κ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← smul_assoc, smul_eq_mul,
      mul_inv_cancel₀ h1κ.ne', one_smul]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (1 - κ) ^ (-(p : ℝ) / 2) := by
    rw [hS_det, ← Real.rpow_natCast (1 - κ) p, ← Real.rpow_mul h1κ.le]
    congr 1
    ring
  have hinner : inner ℝ (β - (1 - κ) • y) (S⁻¹.toEuclideanLin (β - (1 - κ) • y)) =
      (1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2 := by
    have hvec : S⁻¹.toEuclideanLin (β - (1 - κ) • y) = (1 - κ)⁻¹ • (β - (1 - κ) • y) := by
      rw [hS_inv, map_smul, LinearMap.smul_apply]
      congr 1
      ext i
      simp
    rw [hvec, real_inner_smul_right, real_inner_self_eq_norm_sq, one_div]
  change (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-inner ℝ (β - (1 - κ) • y) (S⁻¹.toEuclideanLin (β - (1 - κ) • y)) / 2) =
    (2 * Real.pi) ^ (-(p : ℝ) / 2) *
      ((1 - κ) ^ (-(p : ℝ) / 2) *
        Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2))
  rw [hdet_rpow, hinner]
  ring

private theorem integral_gaussian_isotropic_shift {p : ℕ} {κ : ℝ}
    (hκ1 : κ < 1) (y : EuclideanSpace ℝ (Fin p)) :
    (∫ β : EuclideanSpace ℝ (Fin p),
      (1 - κ) ^ (-(p : ℝ) / 2) *
        Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) =
      (2 * Real.pi) ^ ((p : ℝ) / 2) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  let S : Matrix (Fin p) (Fin p) ℝ := (1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)
  let m : EuclideanSpace ℝ (Fin p) := (1 - κ) • y
  have hS_posdef : S.PosDef := Matrix.PosDef.one.smul h1κ
  have hint_one : (∫ _ : EuclideanSpace ℝ (Fin p), (1 : ℝ)
      ∂(ProbabilityTheory.multivariateGaussian m S)) = 1 := by
    simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_posdef m,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
      (Eventually.of_forall fun β ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S β)]
    at hint_one
  have hint_pdf : (∫ β : EuclideanSpace ℝ (Fin p),
      (2 * Real.pi) ^ (-(p : ℝ) / 2) *
        ((1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2))) = 1 := by
    simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_one]
      at hint_one
    have hfun : (fun β : EuclideanSpace ℝ (Fin p) ↦
        TauCeti.Probability.multivariateGaussianPDFReal m S β) =
        fun β ↦ (2 * Real.pi) ^ (-(p : ℝ) / 2) *
          ((1 - κ) ^ (-(p : ℝ) / 2) *
            Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) :=
      funext fun β ↦ gaussian_isotropic_shift_pdf_eq hκ1 y β
    rw [hfun] at hint_one
    exact hint_one
  rw [integral_const_mul] at hint_pdf
  have hpi_pos : 0 < (2 * Real.pi) ^ ((p : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hpi_neg : (2 * Real.pi) ^ (-(p : ℝ) / 2) = ((2 * Real.pi) ^ ((p : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [hpi_neg, inv_mul_eq_iff_eq_mul₀ hpi_pos.ne', mul_one] at hint_pdf
  exact hint_pdf

private theorem integrable_gaussian_isotropic_shift {p : ℕ} {κ : ℝ}
    (hκ1 : κ < 1) (y : EuclideanSpace ℝ (Fin p)) :
    MeasureTheory.Integrable (fun β : EuclideanSpace ℝ (Fin p) ↦
      (1 - κ) ^ (-(p : ℝ) / 2) *
        Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  let S : Matrix (Fin p) (Fin p) ℝ := (1 - κ) • (1 : Matrix (Fin p) (Fin p) ℝ)
  let m : EuclideanSpace ℝ (Fin p) := (1 - κ) • y
  have hS_posdef : S.PosDef := Matrix.PosDef.one.smul h1κ
  have hint_one : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ (Fin p) ↦ (1 : ℝ))
      (ProbabilityTheory.multivariateGaussian m S) := integrable_const 1
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_posdef m,
    integrable_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF m S)
      (Eventually.of_forall fun β ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S β)]
    at hint_one
  have hint_pdf : MeasureTheory.Integrable (fun β : EuclideanSpace ℝ (Fin p) ↦
      TauCeti.Probability.multivariateGaussianPDFReal m S β) := by
    simpa only [one_mul, TauCeti.Probability.toReal_multivariateGaussianPDF] using hint_one
  have hpdf_eq : (fun β : EuclideanSpace ℝ (Fin p) ↦
      TauCeti.Probability.multivariateGaussianPDFReal m S β) =
      fun β ↦ (2 * Real.pi) ^ (-(p : ℝ) / 2) *
        ((1 - κ) ^ (-(p : ℝ) / 2) *
          Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) := by
    ext β
    exact gaussian_isotropic_shift_pdf_eq hκ1 y β
  rw [hpdf_eq] at hint_pdf
  have hmul := hint_pdf.const_mul ((2 * Real.pi) ^ ((p : ℝ) / 2))
  refine hmul.congr (Eventually.of_forall fun β ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero,
    one_mul]

private theorem aestronglyMeasurable_exp_rpow_sub_mul_h {a b r s : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    AEStronglyMeasurable
      (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ)
      (volume.restrict (Set.Ioo 0 1)) := by
  have h0 : ContinuousOn (fun κ : ℝ ↦ Real.exp (-κ * (s / 2))) (Set.Ioo 0 1) :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
  have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ r) (Set.Ioo 0 1) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx.1)
  have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo 0 1) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
      Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2))
  exact (((h0.mul h1).mul h2).mul
    (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)).aestronglyMeasurable
    measurableSet_Ioo

private theorem integrableOn_exp_rpow_sub_mul_h {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) (hs : 0 ≤ s) :
    MeasureTheory.IntegrableOn
      (fun κ ↦ Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioo 0 1) := by
  have hα : 0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hbase := integrableOn_rpow_sub_mul_h H hα
  refine hbase.mono' (aestronglyMeasurable_exp_rpow_sub_mul_h H) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ_pos : 0 < κ := hκ.1
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hh_pos : 0 < h κ := H.h_pos (Set.Ioo_subset_Ioc_self hκ)
  have hexp_le : Real.exp (-κ * (s / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hκ_pos.le _)) (Real.rpow_nonneg h1κ_pos.le _)) hh_pos.le)]
  calc
    Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
      = Real.exp (-κ * (s / 2)) * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by
        ring
    _ ≤ 1 * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by gcongr
    _ = κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := one_mul _

/-- Lemma 2.1, Part 2 (`\label{lem.prop.prior.5}`, `\eqref{my.1}`): integrating the normal
likelihood against the induced prior `\pi(\beta)` yields the radial marginal density
`m(y) = m_*(\|y\|^2)`. -/
theorem marginalDensity_eq_integral {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    (1 / (2 * Real.pi) ^ ((p : ℝ) / 2)) *
        ∫ β : EuclideanSpace ℝ (Fin p),
          Real.exp (-‖y - β‖ ^ 2 / 2) * priorBeta p a b h β =
      marginalDensity p a b h y := by
  let c : ℝ := 1 / (2 * Real.pi) ^ ((p : ℝ) / 2)
  let G : ℝ → EuclideanSpace ℝ (Fin p) → ℝ := fun κ β ↦
    ((1 - κ) ^ (-(p : ℝ) / 2) *
        Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) *
      (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)
  have hpoint : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ β : EuclideanSpace ℝ (Fin p),
      Real.exp (-‖y - β‖ ^ 2 / 2) *
          ((κ / (1 - κ)) ^ ((p : ℝ) / 2) *
            Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) * priorKappa a b h κ) =
        G κ β := by
    intro κ hκ β
    have hκ_pos : 0 < κ := hκ.1
    have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
    have hquad := norm_sub_sq_add_div_norm_sq (ne_of_lt hκ.2) y β
    have hexp : Real.exp (-‖y - β‖ ^ 2 / 2) * Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) =
        Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2) *
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith
    have hrpow : (κ / (1 - κ)) ^ ((p : ℝ) / 2) * κ ^ (a - 1) =
        (1 - κ) ^ (-(p : ℝ) / 2) * κ ^ ((p : ℝ) / 2 + a - 1) := by
      rw [Real.div_rpow hκ_pos.le h1κ_pos.le, div_eq_mul_inv, neg_div,
        Real.rpow_neg h1κ_pos.le]
      calc
        κ ^ ((p : ℝ) / 2) * ((1 - κ) ^ ((p : ℝ) / 2))⁻¹ * κ ^ (a - 1)
          = ((1 - κ) ^ ((p : ℝ) / 2))⁻¹ * (κ ^ ((p : ℝ) / 2) * κ ^ (a - 1)) := by ring
        _ = ((1 - κ) ^ ((p : ℝ) / 2))⁻¹ * κ ^ ((p : ℝ) / 2 + a - 1) := by
            rw [← Real.rpow_add hκ_pos, add_sub_assoc]
    rw [priorKappa_apply]
    calc
      Real.exp (-‖y - β‖ ^ 2 / 2) *
          ((κ / (1 - κ)) ^ ((p : ℝ) / 2) *
            Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2)) *
            (κ ^ (a - 1) * (1 - κ) ^ (b - 1) * h κ))
        = (Real.exp (-‖y - β‖ ^ 2 / 2) * Real.exp (-(κ / (1 - κ)) * (‖β‖ ^ 2 / 2))) *
            ((κ / (1 - κ)) ^ ((p : ℝ) / 2) * κ ^ (a - 1)) * (1 - κ) ^ (b - 1) * h κ := by ring
      _ = (Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2) *
            Real.exp (-κ * (‖y‖ ^ 2 / 2))) *
            ((1 - κ) ^ (-(p : ℝ) / 2) * κ ^ ((p : ℝ) / 2 + a - 1)) *
            (1 - κ) ^ (b - 1) * h κ := by rw [hexp, hrpow]
      _ = G κ β := by dsimp [G]; ring
  have hprod_int : MeasureTheory.Integrable (Function.uncurry G)
      ((volume.restrict (Set.uIoc 0 1)).prod volume) := by
    rw [Set.uIoc_of_le zero_le_one]
    let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
    have hdiff_set : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ioc 0 1 = {1} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt,
        Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h2, h3, h4⟩ <;> linarith
      · rintro rfl
        exact ⟨Or.inr le_rfl, zero_lt_one, le_rfl⟩
    have hμ₀_compl : μ₀ (Set.Ioo 0 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo.compl, hdiff_set, measure_singleton]
    have hae_set : (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))) =ᵐ[
        μ₀.prod volume] Set.univ := by
      have hcompl : (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p))))ᶜ =
          (Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by
        ext ⟨κ, β⟩
        simp
      have hnull :
          (μ₀.prod volume)
            ((Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))) = 0 := by
        rw [Measure.prod_prod, hμ₀_compl, zero_mul]
      exact ae_eq_univ.mpr (by rwa [hcompl])
    have haesm_prod : AEStronglyMeasurable (Function.uncurry G) (μ₀.prod volume) := by
      let S_prod : Set (ℝ × EuclideanSpace ℝ (Fin p)) :=
        Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))
      have hcont_on : ContinuousOn (Function.uncurry G) S_prod := by
        dsimp only [S_prod]
        have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
            (1 - q.1) ^ (-(p : ℝ) / 2) *
              Real.exp (-((1 / (1 - q.1)) * ‖q.2 - (1 - q.1) • y‖ ^ 2) / 2))
            (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))) := by
          refine ((continuousOn_const.sub continuous_fst.continuousOn).rpow_const
            fun q hq ↦ ?_).mul ?_
          · rcases Set.mem_prod.mp hq with ⟨hq1, _⟩
            exact Or.inl (sub_ne_zero.mpr (by linarith [hq1.2]))
          · refine Real.continuous_exp.comp_continuousOn ?_
            refine (((continuousOn_const.div (continuousOn_const.sub continuous_fst.continuousOn)
              fun q hq ↦ ?_).mul ?_).neg.div_const 2)
            · rcases Set.mem_prod.mp hq with ⟨hq1, _⟩
              exact sub_ne_zero.mpr (by linarith [hq1.2])
            · exact ((continuous_snd.sub ((continuous_const.sub continuous_fst).smul
                continuous_const)).norm.pow 2).continuousOn
        have h2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
            Real.exp (-q.1 * (‖y‖ ^ 2 / 2)) * q.1 ^ ((p : ℝ) / 2 + a - 1) *
              (1 - q.1) ^ (b - 1) * h q.1)
            (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))) := by
          let U : Set (ℝ × EuclideanSpace ℝ (Fin p)) :=
            Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin p)))
          have h2a : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
              Real.exp (-q.1 * (‖y‖ ^ 2 / 2))) U :=
            (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_const)).continuousOn
          have h2b : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
              q.1 ^ ((p : ℝ) / 2 + a - 1)) U :=
            ContinuousOn.rpow_const continuous_fst.continuousOn fun q hq ↦ by
              rcases Set.mem_prod.mp hq with ⟨hq1, _⟩
              exact Or.inl (show q.1 ≠ 0 by linarith [hq1.1])
          have h2c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
              (1 - q.1) ^ (b - 1)) U :=
            ContinuousOn.rpow_const (continuousOn_const.sub continuous_fst.continuousOn)
              fun q hq ↦ by
                rcases Set.mem_prod.mp hq with ⟨hq1, _⟩
                exact Or.inl (sub_ne_zero.mpr (by linarith [hq1.2]))
          have h2d : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ h q.1) U :=
            H.contDiffOn.continuousOn.comp
              (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin p))).continuousOn
              fun q hq ↦ by
                rcases Set.mem_prod.mp hq with ⟨hq1, _⟩
                exact Set.Ioo_subset_Ioc_self hq1
          exact ((h2a.mul h2b).mul h2c).mul h2d
        exact h1.mul h2
      have haesm_rest :
          AEStronglyMeasurable (Function.uncurry G) ((μ₀.prod volume).restrict S_prod) :=
        hcont_on.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
      rwa [Measure.restrict_eq_self_of_ae_mem (ae_eq_univ.mp hae_set)] at haesm_rest
    have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
    rw [MeasureTheory.integrable_prod_iff haesm_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
      rcases eq_or_lt_of_le hκ.2 with rfl | hlt
      · have hzero_fn : (fun β ↦ Function.uncurry G (1, β)) = 0 := by
          ext β
          simp [Function.uncurry, G, Real.zero_rpow hb1_ne]
        rw [hzero_fn]
        exact integrable_zero _ _ _
      · exact (integrable_gaussian_isotropic_shift hlt y).mul_const
          (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)
    · have hnorm_eq : ∀ᵐ κ ∂μ₀, (∫ β, ‖G κ β‖) =
          (2 * Real.pi) ^ ((p : ℝ) / 2) *
            (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
              (1 - κ) ^ (b - 1) * h κ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
        rcases eq_or_lt_of_le hκ.2 with rfl | hlt
        · simp [G, Real.zero_rpow hb1_ne]
        · have hnonneg_c : 0 ≤ Real.exp (-κ * (‖y‖ ^ 2 / 2)) *
              κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (Real.rpow_nonneg hκ.1.le _))
              (Real.rpow_nonneg (sub_pos.mpr hlt).le _))
              (H.h_pos hκ).le
          have hnorm_β : ∀ β : EuclideanSpace ℝ (Fin p), ‖G κ β‖ =
              ((1 - κ) ^ (-(p : ℝ) / 2) *
                Real.exp (-((1 / (1 - κ)) * ‖β - (1 - κ) • y‖ ^ 2) / 2)) *
              (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
                (1 - κ) ^ (b - 1) * h κ) := by
            intro β
            dsimp [G]
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (sub_pos.mpr hlt).le _) (Real.exp_pos _).le) hnonneg_c)]
          simp_rw [hnorm_β, integral_mul_const, integral_gaussian_isotropic_shift hlt y]
      have hint_rhs : MeasureTheory.Integrable
          (fun κ ↦ (2 * Real.pi) ^ ((p : ℝ) / 2) *
            (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
              (1 - κ) ^ (b - 1) * h κ)) μ₀ :=
        ((integrableOn_exp_rpow_sub_mul_h H hfin (‖y‖ ^ 2) (sq_nonneg _)).congr_set_ae
          (Ioo_ae_eq_Ioc (μ := volume)).symm).const_mul _
      exact hint_rhs.congr (hnorm_eq.mono fun _ h ↦ h.symm)
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := (0 : ℝ)) (b := 1) hprod_int
  have hinner_κ : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (∫ β, G κ β) =
      (2 * Real.pi) ^ ((p : ℝ) / 2) *
        (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
          (1 - κ) ^ (b - 1) * h κ) := by
    intro κ hκ
    dsimp [G]
    rw [integral_mul_const, integral_gaussian_isotropic_shift hκ.2 y]
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
  have hκ_int : (∫ κ in (0 : ℝ)..1, ∫ β, G κ β) =
      (2 * Real.pi) ^ ((p : ℝ) / 2) *
        ∫ κ in (0 : ℝ)..1,
          Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ := by
    have hcongr : (∫ κ in (0 : ℝ)..1, ∫ β, G κ β) =
        ∫ κ in (0 : ℝ)..1, (2 * Real.pi) ^ ((p : ℝ) / 2) *
          (Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun κ hκ ↦ ?_)
      rcases eq_or_lt_of_le hκ.2 with rfl | hlt
      · simp [G, Real.zero_rpow hb1_ne]
      · exact hinner_κ κ ⟨hκ.1, hlt⟩
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hβ_eq : ∀ β : EuclideanSpace ℝ (Fin p),
      Real.exp (-‖y - β‖ ^ 2 / 2) * priorBeta p a b h β =
        c * ∫ κ in (0 : ℝ)..1, G κ β := by
    intro β
    rw [priorBeta_apply, ← mul_assoc, mul_comm (Real.exp _) c, mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_ae measurableSet_Ioc (Eventually.of_forall fun κ hκ ↦ ?_)
    rcases eq_or_lt_of_le hκ.2 with rfl | hlt
    · simp [G, priorKappa_apply, Real.zero_rpow hb1_ne]
    · exact hpoint κ ⟨hκ.1, hlt⟩ β
  simp_rw [hβ_eq, integral_const_mul]
  rw [← hswap, hκ_int, marginalDensity_apply]
  dsimp only [c]
  set piPow := (2 * Real.pi) ^ ((p : ℝ) / 2)
  set I_marg := ∫ κ in (0 : ℝ)..1,
    Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
  have hpi_ne : piPow ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  change (1 / piPow) * ((1 / piPow) * (piPow * I_marg)) = (1 / piPow) * I_marg
  field_simp [hpi_ne]

private theorem radialMarginal_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) :
    0 < radialMarginal p a b h s := by
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
  rw [radialMarginal_apply]
  refine mul_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)) ?_
  let f : ℝ → ℝ := fun κ ↦
    Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
  have hα : 0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hint_ioo : MeasureTheory.IntegrableOn f (Set.Ioo 0 1) := by
    have hbase := integrableOn_rpow_sub_mul_h H hα
    refine (hbase.const_mul (Real.exp (|s| / 2))).mono'
      (aestronglyMeasurable_exp_rpow_sub_mul_h H) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    have hexp_le : Real.exp (-κ * (s / 2)) ≤ Real.exp (|s| / 2) := by
      rw [Real.exp_le_exp]
      calc -κ * (s / 2) ≤ κ * (|s| / 2) := by nlinarith [hκ.1, neg_le_abs s]
        _ ≤ 1 * (|s| / 2) := by nlinarith [hκ.2, abs_nonneg s]
        _ = |s| / 2 := one_mul _
    have hnonneg_base : 0 ≤ κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _))
        (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
    have hrew : f κ = Real.exp (-κ * (s / 2)) *
        (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by
      dsimp [f]; ring
    rw [hrew, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnonneg_base)]
    gcongr
  have hint_ioc : MeasureTheory.IntegrableOn f (Set.Ioc 0 1) :=
    hint_ioo.congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)).symm
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioc 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn f (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    have h0 : ContinuousOn (fun κ : ℝ ↦ Real.exp (-κ * (s / 2))) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    have h1 :
        ContinuousOn (fun κ : ℝ ↦ κ ^ ((p : ℝ) / 2 + a - 1)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by dsimp; linarith [hx.1])
    have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_ne_zero.mpr (by dsimp; linarith [hx.2]))
    exact (((h0.mul h1).mul h2).mul (H.contDiffOn.continuousOn.mono hsub))
  obtain ⟨κ₀, hκ₀_mem, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont
  have hf_pos_κ₀ : 0 < f κ₀ := by
    have hκ₀_ioc := hsub hκ₀_mem
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hκ₀_ioc.1 _))
      (Real.rpow_pos_of_pos (by linarith [hκ₀_mem.2]) _)) (H.h_pos hκ₀_ioc)
  have hconst_le : (1 / 2 : ℝ) * f κ₀ ≤ ∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ := by
    have hlin : (∫ _ in (1 / 4 : ℝ)..(3 / 4), f κ₀) = (1 / 2 : ℝ) * f κ₀ := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hlin]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc (by norm_num)) fun κ hκ ↦ hmin hκ
  have hmid_le : (∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ) ≤ ∫ κ in (0 : ℝ)..1, f κ := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set hint_ioc ?_ (Eventually.of_forall fun κ hκ ↦
      ⟨by linarith [hκ.1], by linarith [hκ.2]⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
    rcases eq_or_lt_of_le hκ.2 with rfl | hlt
    · simp [f, Real.zero_rpow hb1_ne]
    · exact (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hκ.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hlt) _)) (H.h_pos hκ)).le
  linarith

/-- The marginal density `m(y)` is strictly positive for every `y \in \mathbb{R}^p`. -/
theorem marginalDensity_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    0 < marginalDensity p a b h y :=
  radialMarginal_pos H hfin (‖y‖ ^ 2)

/-- Finiteness bound (`\eqref{marginal.0}`): `m(y) \le m(0)` for every `y \in \mathbb{R}^p`. -/
theorem marginalDensity_le_zero {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    marginalDensity p a b h y ≤ marginalDensity p a b h 0 := by
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
  rw [marginalDensity_apply, marginalDensity_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero, Real.exp_zero, one_mul]
  refine mul_le_mul_of_nonneg_left ?_
    (one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
  have hint_y : IntervalIntegrable
      (fun κ ↦ Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
        (1 - κ) ^ (b - 1) * h κ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_exp_rpow_sub_mul_h H hfin (‖y‖ ^ 2) (sq_nonneg _)).congr_set_ae
      (Ioo_ae_eq_Ioc (μ := volume)).symm
  have hint_0 : IntervalIntegrable
      (fun κ ↦ κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using (integrableOn_exp_rpow_sub_mul_h H hfin 0 le_rfl).congr_set_ae
      (Ioo_ae_eq_Ioc (μ := volume)).symm
  refine intervalIntegral.integral_mono_on zero_le_one hint_y hint_0 fun κ hκ ↦ ?_
  rcases eq_or_lt_of_le hκ.1 with rfl | hκ_pos
  · simp
  · rcases eq_or_lt_of_le hκ.2 with rfl | hκ1
    · simp [Real.zero_rpow hb1_ne]
    · have hexp_le : Real.exp (-κ * (‖y‖ ^ 2 / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖y‖]
      have hnonneg : 0 ≤ κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ_pos.le _)
          (Real.rpow_nonneg (sub_pos.mpr hκ1).le _))
          (H.h_pos ⟨hκ_pos, hκ1.le⟩).le
      calc
        Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) *
            (1 - κ) ^ (b - 1) * h κ
          = Real.exp (-κ * (‖y‖ ^ 2 / 2)) *
              (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
        _ ≤ 1 * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ) := by gcongr
        _ = κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := one_mul _

/-! ### Radial derivatives and Tweedie's formula -/

private theorem hasDerivAt_integral_exp_rpow {a b r : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hr : 0 < r + 1 ∨ (r + 1 = 0 ∧ MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    (hr1 : 0 < r + 2) (s₀ : ℝ) :
    HasDerivAt
      (fun s ↦ ∫ κ in (0 : ℝ)..1, Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ)
      (-(1 / 2) * ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s₀ / 2)) * κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ)
      s₀ := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℝ → ℝ → ℝ := fun s κ ↦
    Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ
  let F' : ℝ → ℝ → ℝ := fun s κ ↦
    -(1 / 2) * (Real.exp (-κ * (s / 2)) * κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ)
  let bound : ℝ → ℝ := fun κ ↦
    (1 / 2) * Real.exp ((|s₀| + 1) / 2) * (κ ^ ((r + 2) - 1) * (1 - κ) ^ (b - 1) * h κ)
  have hb1_ne : b - 1 ≠ 0 := sub_ne_zero.mpr H.b_lt_one.ne
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ₀ := by
    refine Eventually.of_forall fun s ↦ ?_
    have haesm : AEStronglyMeasurable (F s) (volume.restrict (Set.Ioo 0 1)) :=
      aestronglyMeasurable_exp_rpow_sub_mul_h H
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at haesm
  have hF_int : MeasureTheory.Integrable (F s₀) μ₀ := by
    have hbase := integrableOn_rpow_sub_mul_h H (α := r + 1)
      (by simpa [add_sub_cancel_right] using hr)
    have hbase_ioc : MeasureTheory.IntegrableOn (fun κ ↦ κ ^ r * (1 - κ) ^ (b - 1) * h κ)
        (Set.Ioc 0 1) := by
      simpa [add_sub_cancel_right] using hbase.congr_set_ae (Ioo_ae_eq_Ioc (μ := volume)).symm
    have hbase' : MeasureTheory.Integrable (fun κ ↦ κ ^ r * (1 - κ) ^ (b - 1) * h κ) μ₀ :=
      hbase_ioc
    refine (hbase'.const_mul (Real.exp ((|s₀| + 1) / 2))).mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
    rcases eq_or_lt_of_le hκ.2 with rfl | hlt
    · simp [F, Real.zero_rpow hb1_ne]
    · have hexp_le : Real.exp (-κ * (s₀ / 2)) ≤ Real.exp ((|s₀| + 1) / 2) := by
        rw [Real.exp_le_exp]
        have h1 : -s₀ ≤ |s₀| + 1 := by linarith [neg_le_abs s₀]
        have hpos_rhs : 0 ≤ (|s₀| + 1) / 2 := by positivity
        calc -κ * (s₀ / 2) ≤ κ * ((|s₀| + 1) / 2) := by nlinarith [hκ.1]
          _ ≤ 1 * ((|s₀| + 1) / 2) := by nlinarith [hlt]
          _ = (|s₀| + 1) / 2 := one_mul _
      have hnonneg_base : 0 ≤ κ ^ r * (1 - κ) ^ (b - 1) * h κ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hlt).le _)) (H.h_pos hκ).le
      have hrew : F s₀ κ = Real.exp (-κ * (s₀ / 2)) * (κ ^ r * (1 - κ) ^ (b - 1) * h κ) := by
        dsimp [F]; ring
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnonneg_base)]
      gcongr
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ₀ := by
    have haesm : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioo 0 1)) :=
      (aestronglyMeasurable_exp_rpow_sub_mul_h H).const_mul _
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))] at haesm
  have h_bound : ∀ᵐ κ ∂μ₀, ∀ s ∈ Metric.ball s₀ 1, ‖F' s κ‖ ≤ bound κ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ s hs
    rcases eq_or_lt_of_le hκ.2 with rfl | hlt
    · simp [F', bound, Real.zero_rpow hb1_ne]
    · have hs_abs : -s ≤ |s₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        linarith [neg_le_abs s₀]
      have hexp_le : Real.exp (-κ * (s / 2)) ≤ Real.exp ((|s₀| + 1) / 2) := by
        rw [Real.exp_le_exp]
        have hpos_rhs : 0 ≤ (|s₀| + 1) / 2 := by positivity
        calc -κ * (s / 2) ≤ κ * ((|s₀| + 1) / 2) := by nlinarith [hκ.1]
          _ ≤ 1 * ((|s₀| + 1) / 2) := by nlinarith [hlt]
          _ = (|s₀| + 1) / 2 := one_mul _
      have hpos_inner : 0 ≤ Real.exp (-κ * (s / 2)) * κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hκ.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hlt).le _))
          (H.h_pos hκ).le
      have hnonneg_tail : 0 ≤ κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hlt).le _)) (H.h_pos hκ).le
      dsimp [F', bound]
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg hpos_inner, show (r + 2) - 1 = r + 1 by ring]
      calc
        (1 / 2 : ℝ) * (Real.exp (-κ * (s / 2)) * κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ)
          = ((1 / 2 : ℝ) * Real.exp (-κ * (s / 2))) *
              (κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
        _ ≤ ((1 / 2 : ℝ) * Real.exp ((|s₀| + 1) / 2)) *
              (κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hnonneg_tail
        _ = (1 / 2 : ℝ) * Real.exp ((|s₀| + 1) / 2) *
              (κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
  have hbound_int : MeasureTheory.Integrable bound μ₀ :=
    ((integrableOn_rpow_sub_mul_h H (α := r + 2) (Or.inl hr1)).congr_set_ae
      (Ioo_ae_eq_Ioc (μ := volume)).symm).const_mul _
  have h_diff : ∀ᵐ κ ∂μ₀, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun u ↦ F u κ) (F' s κ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ s _
    have hexp : HasDerivAt (fun u ↦ Real.exp (-κ * (u / 2)))
        (Real.exp (-κ * (s / 2)) * (-κ * (1 / 2))) s := by
      simpa using (((hasDerivAt_id s).div_const 2).const_mul (-κ)).exp
    have hmul := hexp.mul_const (κ ^ r * (1 - κ) ^ (b - 1) * h κ)
    have hfun : (fun u ↦ F u κ) =
        fun y ↦ Real.exp (-κ * (y / 2)) * (κ ^ r * (1 - κ) ^ (b - 1) * h κ) := by
      ext u; dsimp [F]; ring
    rw [hfun]
    refine hmul.congr_deriv ?_
    dsimp only [F']
    have hrpow_split : κ ^ (r + 1) = κ * κ ^ r := by
      rw [add_comm, Real.rpow_add hκ.1, Real.rpow_one]
    rw [hrpow_split]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hmain' : HasDerivAt
      (fun s ↦ ∫ κ in (0 : ℝ)..1, Real.exp (-κ * (s / 2)) * κ ^ r * (1 - κ) ^ (b - 1) * h κ)
      (-(1 / 2) * ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s₀ / 2)) * κ ^ (r + 1) * (1 - κ) ^ (b - 1) * h κ)
      s₀ := by
    simpa only [F', F, μ₀, intervalIntegral.integral_of_le zero_le_one,
      integral_const_mul] using hmain
  exact hmain'

/-- First derivative `m'_*(s)` of the radial marginal profile `m_*(s)` obtained by differentiating
under the integral sign. -/
theorem hasDerivAt_radialMarginal {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) :
    HasDerivAt (radialMarginal p a b h) (radialMarginalDeriv p a b h s) s := by
  have hr : 0 < ((p : ℝ) / 2 + a - 1) + 1 ∨
      (((p : ℝ) / 2 + a - 1) + 1 = 0 ∧
        MeasureTheory.IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
    rcases hfin with hgt | ⟨heq, hint⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hint⟩
  have hr1 : 0 < ((p : ℝ) / 2 + a - 1) + 2 := by
    rcases hfin with hgt | ⟨heq, _⟩ <;> linarith
  have h1 := (hasDerivAt_integral_exp_rpow H hr hr1 s).const_mul
    (1 / (2 * Real.pi) ^ ((p : ℝ) / 2))
  convert h1 using 1
  · ext u; exact radialMarginal_apply p a b h u
  · rw [radialMarginalDeriv_apply, sub_add_cancel]
    ring

/-- Second derivative `m''_*(s)` of the radial marginal profile `m_*(s)` obtained by differentiating
under the integral sign. -/
theorem hasDerivAt_radialMarginalDeriv {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) :
    HasDerivAt (radialMarginalDeriv p a b h) (radialMarginalSecondDeriv p a b h s) s := by
  have hr : 0 < ((p : ℝ) / 2 + a) + 1 := by
    rcases hfin with hgt | ⟨heq, _⟩ <;> linarith
  have hr1 : 0 < ((p : ℝ) / 2 + a) + 2 := by linarith
  have h1 := (hasDerivAt_integral_exp_rpow H (Or.inl hr) hr1 s).const_mul
    (-(1 / (2 * (2 * Real.pi) ^ ((p : ℝ) / 2))))
  convert h1 using 1
  · ext u; exact radialMarginalDeriv_apply p a b h u
  · rw [radialMarginalSecondDeriv_apply]
    ring

/-- Strict monotonicity of the radial marginal profile: `m'_*(s) < 0` for all `s \in \mathbb{R}`. -/
theorem radialMarginalDeriv_neg {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) :
    radialMarginalDeriv p a b h s < 0 := by
  have hpos : 0 < radialMarginal (p + 2) a b h s := by
    refine radialMarginal_pos H ?_ s
    rcases hfin with hgt | ⟨heq, _⟩
    · exact Or.inl (by push_cast; linarith)
    · exact Or.inl (by push_cast; linarith)
  rw [radialMarginalDeriv_apply]
  rw [radialMarginal_apply] at hpos
  have hexp_eq : (∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s / 2)) * κ ^ (((p + 2 : ℕ) : ℝ) / 2 + a - 1) *
          (1 - κ) ^ (b - 1) * h κ) =
      ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ := by
    congr 1 with κ
    have hpow : (((p + 2 : ℕ) : ℝ) / 2 + a - 1) = (p : ℝ) / 2 + a := by
      push_cast; ring
    rw [hpow]
  rw [hexp_eq] at hpos
  have hint_pos : 0 < ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ := by
    have hc : 0 < (1 / (2 * Real.pi) ^ (((p + 2 : ℕ) : ℝ) / 2)) :=
      one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    exact pos_of_mul_pos_right hpos hc.le
  have hc2 : 0 < 1 / (2 * (2 * Real.pi) ^ ((p : ℝ) / 2)) :=
    one_div_pos.mpr (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) _))
  nlinarith

/-- Strict convexity of the radial marginal profile: `m''_*(s) > 0` for all `s \in \mathbb{R}`. -/
theorem radialMarginalSecondDeriv_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (s : ℝ) :
    0 < radialMarginalSecondDeriv p a b h s := by
  have hpos : 0 < radialMarginal (p + 4) a b h s := by
    refine radialMarginal_pos H ?_ s
    rcases hfin with hgt | ⟨heq, _⟩
    · exact Or.inl (by push_cast; linarith)
    · exact Or.inl (by push_cast; linarith)
  rw [radialMarginalSecondDeriv_apply]
  rw [radialMarginal_apply] at hpos
  have hexp_eq : (∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s / 2)) * κ ^ (((p + 4 : ℕ) : ℝ) / 2 + a - 1) *
          (1 - κ) ^ (b - 1) * h κ) =
      ∫ κ in (0 : ℝ)..1,
        Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ := by
    congr 1 with κ
    have hpow : (((p + 4 : ℕ) : ℝ) / 2 + a - 1) = (p : ℝ) / 2 + a + 1 := by
      push_cast; ring
    rw [hpow]
  rw [hexp_eq] at hpos
  have hint_pos : 0 < ∫ κ in (0 : ℝ)..1,
      Real.exp (-κ * (s / 2)) * κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ := by
    have hc : 0 < (1 / (2 * Real.pi) ^ (((p + 4 : ℕ) : ℝ) / 2)) :=
      one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
    exact pos_of_mul_pos_right hpos hc.le
  have hc4 : 0 < 1 / (4 * (2 * Real.pi) ^ ((p : ℝ) / 2)) :=
    one_div_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
  exact mul_pos hc4 hint_pos

/-- Fréchet derivative of `\log m(y)` on `\mathbb{R}^p`:
`D(\log m)(y) = \frac{2 m'_*(\|y\|^2)}{m(y)} \langle y, \cdot \rangle`. -/
theorem hasFDerivAt_log_marginalDensity {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun x ↦ Real.log (marginalDensity p a b h x))
      ((2 * radialMarginalDeriv p a b h (‖y‖ ^ 2) / marginalDensity p a b h y) •
        innerSL ℝ y) y := by
  have hnorm_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ y) y := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin p)) y).norm_sq
    refine h1.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hm_deriv : HasFDerivAt (marginalDensity p a b h)
      (radialMarginalDeriv p a b h (‖y‖ ^ 2) • ((2 : ℝ) • innerSL ℝ y)) y :=
    (hasDerivAt_radialMarginal H hfin (‖y‖ ^ 2)).comp_hasFDerivAt y hnorm_sq
  have hm_pos : 0 < marginalDensity p a b h y := marginalDensity_pos H hfin y
  have hlog := (Real.hasDerivAt_log hm_pos.ne').comp_hasFDerivAt y hm_deriv
  refine hlog.congr_fderiv ?_
  ext v
  change (marginalDensity p a b h y)⁻¹ *
      (radialMarginalDeriv p a b h (‖y‖ ^ 2) * (2 * innerSL ℝ y v)) =
    (2 * radialMarginalDeriv p a b h (‖y‖ ^ 2) / marginalDensity p a b h y) *
      innerSL ℝ y v
  ring

/-- Tweedie's formula (`\eqref{hat.beta}`): the (generalized) Bayes estimator `\hat{\beta}(y)`
satisfies `\hat{\beta}(y) = y + \nabla \log m(y)`, where
`\nabla \log m(y) = \frac{2 m'_*(\|y\|^2)}{m(y)} y`. -/
theorem tweedie_bayesEstimator {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (y : EuclideanSpace ℝ (Fin p)) :
    bayesEstimator p a b h y =
      y + (2 * radialMarginalDeriv p a b h (‖y‖ ^ 2) / marginalDensity p a b h y) • y := by
  rw [bayesEstimator_eq_ratio_smul, sub_smul, one_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [radialMarginalDeriv_apply, marginalDensity_apply]
  set num := ∫ κ in (0 : ℝ)..1,
    Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ
  set den := ∫ κ in (0 : ℝ)..1,
    Real.exp (-κ * (‖y‖ ^ 2 / 2)) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ
  set c := (2 * Real.pi) ^ ((p : ℝ) / 2)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hden : den ≠ 0 := by
    intro hzero
    have hm_pos := marginalDensity_pos H hfin y
    rw [marginalDensity_apply] at hm_pos
    change (1 / c) * den > 0 at hm_pos
    rw [hzero, mul_zero] at hm_pos
    exact lt_irrefl 0 hm_pos
  field_simp [hc, hden]

end Papers.arxiv_2308_09339
