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
public import Papers.arxiv_2308_09339.PriorProperties
public import Papers.arxiv_2308_09339.GaussianMinimaxRisk
public import Papers.arxiv_2308_09339.Minimaxity

import PaperLib.Analysis.Asymptotics.LaplaceAbelian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# SURE Decomposition, Minimaxity Criterion, and Monotone Corollaries

Integration-by-parts decomposition `\Delta(w) = p/2 - a - 2 + (1 - b)\Delta_1(w) + \Delta_2(w)`,
lower bounds on `\Delta_1(w)` and `\Delta_2(w)`, Theorem 3.1, and
Corollary 3.1 from Section 3 of Maruyama and
Matsuda (`arXiv:2308.09339`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.sureDeltaOne`,
  `Papers.arxiv_2308_09339.sureDeltaTwo`: auxiliary SURE discrepancy terms `\Delta_1(w)` and
  `\Delta_2(w)` in `\eqref{D.D1.D2}`–`\eqref{D2}`.
- `Papers.arxiv_2308_09339.integral_rpow_mul_exp_one_sub_eq`,
  `Papers.arxiv_2308_09339.sureDelta_eq_decomposition`: integration-by-parts identities
  `\eqref{int.part.1}`–`\eqref{int.part.2}` and decomposition `\eqref{D.D1.D2}` of `\Delta(w)`.
- `Papers.arxiv_2308_09339.sureDeltaOne_ge`,
  `Papers.arxiv_2308_09339.sureDeltaTwo_ge`: lower bounds `\eqref{D1.final}` and
  `\eqref{D2.final}` via weighted monotone/antitone correlation inequalities.
- `Papers.arxiv_2308_09339.sureDelta_ge_of_regularPriorAssumptions`,
  `minimax_of_regularPriorAssumptions`: Theorem 3.1 lower bound and minimaxity criterion.
- `Papers.arxiv_2308_09339.runningInfH_eq_logDerivRatio_of_antitone`,
  `Papers.arxiv_2308_09339.maxExcessH_eq_zero_of_antitone`,
  `Papers.arxiv_2308_09339.runningInfH_eq_zero_of_monotone`,
  `Papers.arxiv_2308_09339.maxExcessH_eq_logDerivRatio_one_of_monotone`,
  `Papers.arxiv_2308_09339.minimax_of_antitone_logDerivRatio`,
  `minimax_of_monotone_logDerivRatio`: Corollary 3.1 extreme-value reductions and minimaxity
  criteria for monotone `H`.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 3,
  `\eqref{key.derivative}`–`\eqref{D2.final}`, Theorem 3.1 (`\label{thm.minimax}`,
  `\eqref{thm.minimax.eq.1}`), and Corollary 3.1 (`\label{cor.minimax}`, `\ref{cor.minimax.1}`,
  `\ref{cor.minimax.2}`).

## Formalization Notes

None for the results in this file.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2308_09339

/-! ### Analytical, boundary, and weighted-correlation helpers -/

private theorem abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp ht
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    rw [Real.exp_zero] at hξ_eq
    have h1 : 1 - Real.exp t = -t * Real.exp ξ := by
      linarith [(eq_div_iff (sub_ne_zero.mpr ht.ne')).mp hξ_eq]
    have hξ_le : Real.exp ξ ≤ Real.exp (-t) := by
      simpa [abs_of_neg ht] using Real.exp_le_exp.mpr (hξ.2.le.trans (abs_nonneg t))
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht.le)), neg_sub, h1,
      abs_of_neg ht]
    exact mul_le_mul_of_nonneg_left hξ_le (by linarith)
  · simp
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp ht
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    rw [Real.exp_zero, sub_zero] at hξ_eq
    have h1 : Real.exp t - 1 = t * Real.exp ξ := by linarith [(eq_div_iff ht.ne').mp hξ_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht.le)), h1, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hξ.2.le) ht.le

private theorem continuous_exp_one_sub (w : ℝ) :
    Continuous (fun κ : ℝ ↦ Real.exp (w * (1 - κ))) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))

private theorem exp_one_sub_le_abs (w : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (w * (1 - κ)) ≤ Real.exp |w| := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_pos (sub_pos.mpr hκ.2)]
  exact mul_le_of_le_one_right (abs_nonneg w) (by linarith [hκ.1])

private theorem abs_exp_one_sub_sub_one_le (w : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.exp (w * (1 - κ)) - 1| ≤ Real.exp |w| + 1 := by
  have hexp := exp_one_sub_le_abs w hκ
  rw [abs_le]; constructor <;> linarith [Real.exp_pos (w * (1 - κ)), Real.exp_pos |w|]

private theorem abs_exp_one_sub_sub_one_div_le (w : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    |(Real.exp (w * (1 - κ)) - 1) / (1 - κ)| ≤ |w| * Real.exp |w| := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ.2
  rw [abs_div, abs_of_pos h1κ, div_le_iff₀ h1κ]
  have hbound := abs_exp_sub_one_le (w * (1 - κ))
  rw [abs_mul, abs_of_pos h1κ] at hbound
  have hexp : Real.exp (|w| * (1 - κ)) ≤ Real.exp |w| :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg w) (by linarith [hκ.1]))
  calc |Real.exp (w * (1 - κ)) - 1|
    _ ≤ |w| * (1 - κ) * Real.exp (|w| * (1 - κ)) := hbound
    _ ≤ |w| * (1 - κ) * Real.exp |w| := by gcongr
    _ = |w| * Real.exp |w| * (1 - κ) := by ring

private theorem abs_mul_le_of_Ioo {κ x C : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hx : |x| ≤ C) :
    |κ * x| ≤ C := by
  rw [abs_mul, abs_of_pos hκ.1]
  exact (mul_le_mul hκ.2.le hx (abs_nonneg x) zero_le_one).trans_eq (one_mul C)

private theorem abs_mul_one_sub_le_one {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    |κ * (1 - κ)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hκ.1.le (sub_pos.mpr hκ.2).le)]; nlinarith [hκ.1, hκ.2]

private theorem rpow_sub_add_one (r : ℝ) {κ : ℝ} (hκ : 0 < κ) : κ ^ r = κ * κ ^ (r - 1) := by
  rw [mul_comm, ← Real.rpow_add_one hκ.ne', sub_add_cancel]

private theorem rpow_sub_add_two (r : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (r + 1) = κ ^ 2 * κ ^ (r - 1) := by
  rw [← Real.rpow_two κ, ← Real.rpow_add hκ]; congr 1; ring

private theorem one_sub_rpow_b (b : ℝ) {κ : ℝ} (hκ : κ < 1) :
    (1 - κ) ^ b = (1 - κ) * (1 - κ) ^ (b - 1) := by
  rw [mul_comm, ← Real.rpow_add_one (sub_pos.mpr hκ).ne', sub_add_cancel]

private theorem one_sub_rpow_b_sub_two (b : ℝ) {κ : ℝ} (hκ : κ < 1) :
    (1 - κ) ^ (b - 2) = (1 - κ)⁻¹ * (1 - κ) ^ (b - 1) := by
  rw [← Real.rpow_neg_one (1 - κ), ← Real.rpow_add (sub_pos.mpr hκ)]; congr 1; ring

private theorem exists_rpow_bound_near_zero_of_regular {a b δ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hδ : 0 < δ) :
    ∃ C > 0, ∃ u₀ > 0, ∀ κ ∈ Set.Ioc (0 : ℝ) u₀, h κ ≤ C * κ ^ (-δ) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp H.tendsto_logDerivRatio δ hδ
  set u₀ : ℝ := min (1 / 2) (r / 2)
  have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (half_pos hr_pos)
  have hu₀_ioc : u₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu₀_pos, (min_le_left _ _).trans (by norm_num)⟩
  refine ⟨h u₀ * u₀ ^ δ, mul_pos (H.h_pos hu₀_ioc) (Real.rpow_pos_of_pos hu₀_pos _),
    u₀, hu₀_pos, fun κ hκ ↦ ?_⟩
  let g : ℝ → ℝ := fun x ↦ Real.log (h x) + δ * Real.log x
  have hsub_ioc : Set.Icc κ u₀ ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hx ↦
    ⟨lt_of_lt_of_le hκ.1 hx.1, hx.2.trans hu₀_ioc.2⟩
  have hcont_g : ContinuousOn g (Set.Icc κ u₀) :=
    ((H.contDiffOn.continuousOn.mono hsub_ioc).log fun _ hx ↦ (H.h_pos (hsub_ioc hx)).ne').add
      (continuousOn_const.mul (continuousOn_id.log fun _ hx ↦ (hsub_ioc hx).1.ne'))
  have hderiv_g : ∀ x ∈ Set.Ioo κ u₀, HasDerivAt g (deriv h x / h x + δ * x⁻¹) x := by
    intro x hx
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := hsub_ioc (Set.Ioo_subset_Icc_self hx)
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_ioc.1, hx.2.trans_le hu₀_ioc.2⟩
    have hdiff_h : DifferentiableAt ℝ h x :=
      ((H.contDiffOn.mono Set.Ioo_subset_Ioc_self).differentiableOn one_ne_zero x
        hx_ioo).differentiableAt (Ioo_mem_nhds hx_ioo.1 hx_ioo.2)
    exact (hdiff_h.hasDerivAt.log (H.h_pos hx_ioc).ne').add
      ((Real.hasDerivAt_log hx_ioc.1.ne').const_mul δ)
  have hmono : MonotoneOn g (Set.Icc κ u₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc κ u₀) hcont_g
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hderiv_g x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hderiv_g x hx).deriv]
    have hx_pos : 0 < x := lt_trans hκ.1 hx.1
    have hx_dist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact hx.2.trans_le ((min_le_right _ _).trans_lt (half_lt_self hr_pos)).le
    have hbound : |x * deriv h x / h x| < δ := by
      simpa only [Real.dist_eq, sub_zero] using hr hx_pos hx_dist
    have hneg : -δ ≤ x * deriv h x / h x := neg_le_of_abs_le hbound.le
    rw [show deriv h x / h x + δ * x⁻¹ = x⁻¹ * (x * deriv h x / h x + δ) by
      field_simp [hx_pos.ne']]
    exact mul_nonneg (inv_nonneg.mpr hx_pos.le) (by linarith)
  have hexp_le := Real.exp_le_exp.mpr (hmono ⟨le_rfl, hκ.2⟩ ⟨hκ.2, le_rfl⟩ hκ.2)
  have hexp_κ : Real.exp (g κ) = h κ * κ ^ δ := by
    simp only [g]
    rw [Real.exp_add, Real.exp_log (H.h_pos (hsub_ioc ⟨le_rfl, hκ.2⟩)),
      mul_comm δ, Real.rpow_def_of_pos hκ.1]
  have hexp_u₀ : Real.exp (g u₀) = h u₀ * u₀ ^ δ := by
    simp only [g]
    rw [Real.exp_add, Real.exp_log (H.h_pos hu₀_ioc), mul_comm δ, Real.rpow_def_of_pos hu₀_pos]
  rw [hexp_κ, hexp_u₀] at hexp_le
  have hrpow_nn : 0 ≤ κ ^ (-δ) := Real.rpow_nonneg hκ.1.le _
  calc h κ = (h κ * κ ^ δ) * κ ^ (-δ) := by
        rw [mul_assoc, ← Real.rpow_add hκ.1, add_neg_cancel, Real.rpow_zero, mul_one]
    _ ≤ (h u₀ * u₀ ^ δ) * κ ^ (-δ) := by gcongr

private theorem tendsto_rpow_mul_h_zero_of_pos {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < α) :
    Tendsto (fun κ ↦ κ ^ α * h κ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, u₀, hu₀_pos, hbound⟩ := exists_rpow_bound_near_zero_of_regular H (half_pos hα)
  have hzero : Tendsto (fun κ : ℝ ↦ C * κ ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun κ : ℝ ↦ C * κ ^ (α / 2)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα).le))
    simpa [Real.zero_rpow (half_pos hα).ne'] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hu₀_pos zero_lt_one)] with κ hκ
    exact mul_nonneg (Real.rpow_nonneg hκ.1.le _)
      (H.h_pos ⟨hκ.1, (hκ.2.trans_le (min_le_right _ _)).le⟩).le
  · filter_upwards [Ioo_mem_nhdsGT hu₀_pos] with κ hκ
    calc
      κ ^ α * h κ ≤ κ ^ α * (C * κ ^ (-(α / 2))) :=
          mul_le_mul_of_nonneg_left (hbound κ (Set.Ioo_subset_Ioc_self hκ))
            (Real.rpow_nonneg hκ.1.le _)
      _ = C * (κ ^ α * κ ^ (-(α / 2))) := by ring
      _ = C * κ ^ (α / 2) := by rw [← Real.rpow_add hκ.1]; congr 2; ring

private theorem tendsto_h_zero_of_integrableOn_inv_mul {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hint : IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) :
    Tendsto h (𝓝[>] 0) (𝓝 0) :=
  (Asymptotics.isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div zero_lt_one
    (fun _ hu ↦ H.h_pos hu) (H.contDiffOn.differentiableOn one_ne_zero)
    H.tendsto_logDerivRatio).tendsto_zero_of_integrableOn_inv_mul hint

private theorem exists_abs_logDerivRatio_bound {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1) :
    ∃ M ≥ 0, ∀ κ ∈ Set.Icc (0 : ℝ) 1, |logDerivRatio h κ| ≤ M := by
  obtain ⟨κ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuousOn_logDerivRatio H hh1).abs
  exact ⟨|logDerivRatio h κ₀|, abs_nonneg _, fun κ hκ ↦ hmax hκ⟩

private noncomputable def kernelG (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ

private theorem kernelG_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < kernelG p a b h κ :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hκ.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hκ.2) _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ))

private theorem continuousOn_kernelG {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    ContinuousOn (kernelG p a b h) (Set.Ioo 0 1) :=
  ((continuousOn_id.rpow_const (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne')).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (sub_ne_zero.mpr hx.2.ne')))).mul
    (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)

private theorem marginalFiniteCond_rpow {p : ℕ} {a : ℝ} {h : ℝ → ℝ}
    (hfin : MarginalFiniteCond p a h) :
    0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
  rcases hfin with hgt | ⟨heq, hint⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, hint⟩

private theorem intervalIntegral_eq_setIntegral_Ioo {f : ℝ → ℝ} :
    (∫ κ in (0 : ℝ)..1, f κ) = ∫ κ in Set.Ioo 0 1, f κ := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem integrableOn_of_interval {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntegrableOn f (Set.Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hf

private theorem intervalIntegral_mono_on_Ioo {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, f κ ≤ g κ) :
    (∫ κ in (0 : ℝ)..1, f κ) ≤ ∫ κ in (0 : ℝ)..1, g κ := by
  rw [intervalIntegral_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo]
  exact setIntegral_mono_on (integrableOn_of_interval hf) (integrableOn_of_interval hg)
    measurableSet_Ioo hfg

private theorem intervalIntegral_nonneg_of_Ioo {f : ℝ → ℝ}
    (hf : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f κ) :
    0 ≤ ∫ κ in (0 : ℝ)..1, f κ := by
  rw [intervalIntegral_eq_setIntegral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo hf

private theorem intervalIntegral_Ioo_congr {f g : ℝ → ℝ}
    (hfg : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, f κ = g κ) :
    (∫ κ in (0 : ℝ)..1, f κ) = ∫ κ in (0 : ℝ)..1, g κ := by
  rw [intervalIntegral_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hfg

private theorem intervalIntegrable_mul_rpow_sub_mul_h {a b α β C : ℝ} {h : ℝ → ℝ} (φ : ℝ → ℝ)
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    (hαβ : α ≤ β) (hφ_cont : ContinuousOn φ (Set.Ioo 0 1))
    (hφ_bound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |φ κ| ≤ C) :
    IntervalIntegrable (fun κ ↦ φ κ * (κ ^ (β - 1) * (1 - κ) ^ (b - 1) * h κ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hbase := integrableOn_rpow_sub_mul_h H hα
  have haesm : AEStronglyMeasurable
      (fun κ ↦ φ κ * (κ ^ (β - 1) * (1 - κ) ^ (b - 1) * h κ))
      (volume.restrict (Set.Ioo 0 1)) := by
    have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ (β - 1)) (Set.Ioo 0 1) :=
      continuousOn_id.rpow_const fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hx.1.ne'
    have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const
        fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (sub_ne_zero.mpr hx.2.ne')
    exact (hφ_cont.mul ((h1.mul h2).mul
      (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self))).aestronglyMeasurable
      measurableSet_Ioo
  refine (hbase.const_mul C).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have htail_nn : 0 ≤ (1 - κ) ^ (b - 1) * h κ :=
    mul_nonneg (Real.rpow_nonneg h1κ_pos.le _) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
  have hκ_le : κ ^ (β - 1) ≤ κ ^ (α - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le (by linarith)
  have hprod_nn : 0 ≤ κ ^ (β - 1) * (1 - κ) ^ (b - 1) * h κ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _) (Real.rpow_nonneg h1κ_pos.le _))
      (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn]
  have hC_nn : 0 ≤ C := (abs_nonneg (φ κ)).trans (hφ_bound κ hκ)
  calc
    |φ κ| * (κ ^ (β - 1) * (1 - κ) ^ (b - 1) * h κ)
      ≤ C * (κ ^ (β - 1) * (1 - κ) ^ (b - 1) * h κ) :=
        mul_le_mul_of_nonneg_right (hφ_bound κ hκ) hprod_nn
    _ = C * (κ ^ (β - 1) * ((1 - κ) ^ (b - 1) * h κ)) := by ring
    _ ≤ C * (κ ^ (α - 1) * ((1 - κ) ^ (b - 1) * h κ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_le htail_nn) hC_nn
    _ = C * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) := by ring

private theorem intervalIntegrable_mul_kernelG {p : ℕ} {a b C : ℝ} {h : ℝ → ℝ} (φ : ℝ → ℝ)
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hφ_cont : ContinuousOn φ (Set.Ioo 0 1))
    (hφ_bound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |φ κ| ≤ C) :
    IntervalIntegrable (fun κ ↦ φ κ * kernelG p a b h κ) volume 0 1 :=
  intervalIntegrable_mul_rpow_sub_mul_h φ H (marginalFiniteCond_rpow hfin) le_rfl hφ_cont hφ_bound

private theorem integrableOn_mul_kernelG {p : ℕ} {a b C : ℝ} {h : ℝ → ℝ} (φ : ℝ → ℝ)
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hφ_cont : ContinuousOn φ (Set.Ioo 0 1))
    (hφ_bound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |φ κ| ≤ C) :
    IntegrableOn (fun κ ↦ φ κ * kernelG p a b h κ) (Set.Ioo 0 1) :=
  integrableOn_of_interval (intervalIntegrable_mul_kernelG φ H hfin hφ_cont hφ_bound)

private theorem intervalIntegrable_mul_two_kernelG {p : ℕ} {a b C₁ C₂ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (u v : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Ioo 0 1))
    (hv_cont : ContinuousOn v (Set.Ioo 0 1))
    (hu_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |u κ| ≤ C₁)
    (hv_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |v κ| ≤ C₂) :
    IntervalIntegrable (fun κ ↦ u κ * v κ * kernelG p a b h κ) volume 0 1 := by
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hu_bdd (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩)
  exact (intervalIntegrable_mul_kernelG (fun κ ↦ u κ * v κ) H hfin (hu_cont.mul hv_cont)
    (C := C₁ * C₂) fun κ hκ ↦ by
      rw [abs_mul]; exact mul_le_mul (hu_bdd κ hκ) (hv_bdd κ hκ) (abs_nonneg _) hC₁).congr_uIoo
    fun _ _ ↦ by ring

private theorem intervalIntegrable_id_mul {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun κ ↦ κ * f κ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hf ⊢
  refine hf.norm.mono'
    ((continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hκ.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hκ.2.le

private theorem intervalIntegrable_mul_exp_sub_one_kernelG {p : ℕ} {a b C : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ)
    (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Ioo 0 1))
    (hu_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |u κ| ≤ C) :
    IntervalIntegrable (fun κ ↦ u κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ)
      volume 0 1 :=
  intervalIntegrable_mul_two_kernelG H hfin u (fun κ ↦ Real.exp (w * (1 - κ)) - 1)
    hu_cont ((continuous_exp_one_sub w).sub continuous_const).continuousOn
    hu_bdd fun _ hκ ↦ abs_exp_one_sub_sub_one_le w hκ

private theorem intervalIntegrable_mul_exp_kernelG {p : ℕ} {a b C : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ)
    (u : ℝ → ℝ) (hu_cont : ContinuousOn u (Set.Ioo 0 1))
    (hu_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |u κ| ≤ C) :
    IntervalIntegrable (fun κ ↦ u κ * (Real.exp (w * (1 - κ)) * kernelG p a b h κ))
      volume 0 1 :=
  (intervalIntegrable_mul_two_kernelG H hfin u (fun κ ↦ Real.exp (w * (1 - κ))) hu_cont
    (continuous_exp_one_sub w).continuousOn hu_bdd fun κ hκ ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact exp_one_sub_le_abs w hκ).congr_uIoo
    fun _ _ ↦ by ring

private theorem integral_mul_kernelG_pos {p : ℕ} {a b C : ℝ} {h : ℝ → ℝ} (φ : ℝ → ℝ)
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hφ_cont : ContinuousOn φ (Set.Ioo 0 1))
    (hφ_bound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |φ κ| ≤ C)
    (hφ_pos : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 < φ κ) :
    0 < ∫ κ in (0 : ℝ)..1, φ κ * kernelG p a b h κ := by
  let f : ℝ → ℝ := fun κ ↦ φ κ * kernelG p a b h κ
  have hf_int := intervalIntegrable_mul_kernelG φ H hfin hφ_cont hφ_bound
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo 0 1 := fun _ hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont_sub : ContinuousOn f (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    (hφ_cont.mul (continuousOn_kernelG H)).mono hsub
  obtain ⟨κ₀, hκ₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ hcont_sub
  have hf_κ₀ : 0 < f κ₀ := mul_pos (hφ_pos κ₀ (hsub hκ₀)) (kernelG_pos H (hsub hκ₀))
  have hconst_le : (1 / 2 : ℝ) * f κ₀ ≤ ∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ := by
    have hlin : (∫ _ in (1 / 4 : ℝ)..(3 / 4), f κ₀) = (1 / 2 : ℝ) * f κ₀ := by
      rw [intervalIntegral.integral_const]; norm_num
    rw [← hlin]
    exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont_sub.intervalIntegrable_of_Icc (by norm_num)) fun κ hκ ↦ hmin hκ
  have hmid_le : (∫ κ in (1 / 4 : ℝ)..(3 / 4), f κ) ≤ ∫ κ in (0 : ℝ)..1, f κ := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral_eq_setIntegral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set (integrableOn_of_interval hf_int) ?_
      (Eventually.of_forall fun _ hx ↦ hsub (Set.Ioo_subset_Icc_self hx))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    exact (mul_pos (hφ_pos κ hκ) (kernelG_pos H hκ)).le
  linarith

private theorem intervalIntegrable_G {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    IntervalIntegrable (kernelG p a b h) volume 0 1 :=
  (intervalIntegrable_mul_kernelG (fun _ ↦ (1 : ℝ)) H hfin continuousOn_const (C := 1)
    fun _ _ ↦ by norm_num).congr_uIoo fun _ _ ↦ one_mul _

private theorem intervalIntegrable_mul_G {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    IntervalIntegrable (fun κ ↦ κ * kernelG p a b h κ) volume 0 1 :=
  intervalIntegrable_id_mul (intervalIntegrable_G H hfin)

private theorem intervalIntegrable_exp_G {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ) :
    IntervalIntegrable (fun κ ↦ Real.exp (w * (1 - κ)) * kernelG p a b h κ) volume 0 1 :=
  (intervalIntegrable_mul_exp_kernelG H hfin w (fun _ ↦ (1 : ℝ)) continuousOn_const (C := 1)
    fun _ _ ↦ by norm_num).congr_uIoo fun _ _ ↦ one_mul _

private theorem intervalIntegrable_mul_exp_G {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ) :
    IntervalIntegrable (fun κ ↦ κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ) volume 0 1 :=
  (intervalIntegrable_id_mul (intervalIntegrable_exp_G H hfin w)).congr_uIoo fun _ _ ↦ by ring

private theorem intervalIntegrable_mul_exp_sub_one_G {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ) :
    IntervalIntegrable (fun κ ↦ κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ)
      volume 0 1 :=
  intervalIntegrable_mul_exp_sub_one_kernelG H hfin w (fun κ ↦ κ) continuousOn_id (C := 1)
    fun κ hκ ↦ by rw [abs_of_pos hκ.1]; exact hκ.2.le

private theorem integral_exp_G_pos_of_nonneg {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    {w : ℝ} (hw : 0 ≤ w) :
    0 < ∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * kernelG p a b h κ := by
  have hbase : 0 < ∫ κ in (0 : ℝ)..1, kernelG p a b h κ :=
    integral_rpow_sub_mul_h_pos H (marginalFiniteCond_rpow hfin)
  have hle := intervalIntegral_mono_on_Ioo (intervalIntegrable_G H hfin)
    (intervalIntegrable_exp_G H hfin w) fun κ hκ ↦ by
      have hexp : 1 ≤ Real.exp (w * (1 - κ)) :=
        Real.one_le_exp (mul_nonneg hw (sub_pos.mpr hκ.2).le)
      nlinarith [(kernelG_pos (p := p) H hκ).le]
  linarith

private theorem integral_mul_exp_G_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) (w : ℝ) :
    0 < ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ := by
  have h0 := integral_mul_kernelG_pos (fun κ ↦ κ * Real.exp (w * (1 - κ))) H hfin
    (continuousOn_id.mul (continuous_exp_one_sub w).continuousOn) (C := Real.exp |w|)
    (fun κ hκ ↦ abs_mul_le_of_Ioo hκ (by
      rw [abs_of_pos (Real.exp_pos _)]; exact exp_one_sub_le_abs w hκ))
    fun κ hκ ↦ mul_pos hκ.1 (Real.exp_pos _)
  exact h0.trans_eq (intervalIntegral_Ioo_congr fun _ _ ↦ by ring)

private theorem hasDerivAt_h_of_mem_Ioo {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt h (deriv h κ) κ :=
  (((H.contDiffOn.mono Set.Ioo_subset_Ioc_self).differentiableOn one_ne_zero κ
    hκ).differentiableAt (Ioo_mem_nhds hκ.1 hκ.2)).hasDerivAt

private theorem tendsto_h_nhdsLT_one {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) : Tendsto h (𝓝[<] 1) (𝓝 (h 1)) := by
  refine (H.contDiffOn.continuousOn 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  exact Filter.mem_of_superset (inter_mem (Ioo_mem_nhdsLT zero_lt_one) self_mem_nhdsWithin)
    fun _ hx ↦ ⟨hx.1.1, hx.2.le⟩

private theorem tendsto_one_sub_rpow_nhdsGT_zero (r : ℝ) :
    Tendsto (fun κ : ℝ ↦ (1 - κ) ^ r) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun κ : ℝ ↦ (1 - κ) ^ r) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
  simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

private theorem tendsto_one_sub_rpow_nhdsLT_one {r : ℝ} (hr : 0 < r) :
    Tendsto (fun κ : ℝ ↦ (1 - κ) ^ r) (𝓝[<] 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun κ : ℝ ↦ (1 - κ) ^ r) 1 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hr.le)
  simpa [Real.zero_rpow hr.ne'] using
    hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))

private theorem correlation_le_of_monotone_antitone_weighted {wgt f g : ℝ → ℝ}
    (hwgt_cont : ContinuousOn wgt (Set.Ioo 0 1))
    (hwgt_nonneg : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ wgt κ)
    (hwgt_int : IntegrableOn wgt (Set.Ioo 0 1))
    (hf_mono : MonotoneOn f (Set.Ioo 0 1)) (hg_anti : AntitoneOn g (Set.Ioo 0 1))
    (hf_int : IntegrableOn (fun κ ↦ f κ * wgt κ) (Set.Ioo 0 1))
    (hg_int : IntegrableOn (fun κ ↦ g κ * wgt κ) (Set.Ioo 0 1))
    (hfg_int : IntegrableOn (fun κ ↦ f κ * g κ * wgt κ) (Set.Ioo 0 1)) :
    (∫ κ in (0 : ℝ)..1, f κ * g κ * wgt κ) * (∫ κ in (0 : ℝ)..1, wgt κ) ≤
      (∫ κ in (0 : ℝ)..1, f κ * wgt κ) * (∫ κ in (0 : ℝ)..1, g κ * wgt κ) := by
  let wgtNN : ℝ → NNReal := fun κ ↦ (wgt κ).toNNReal
  let μ : Measure ℝ := volume.withDensity (fun κ ↦ (wgtNN κ : ℝ≥0∞))
  have hwgt_aem : AEMeasurable wgtNN (volume.restrict (Set.Ioo 0 1)) :=
    measurable_real_toNNReal.comp_aemeasurable
      (hwgt_cont.aestronglyMeasurable measurableSet_Ioo).aemeasurable
  have hμ_fin : IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [MeasureTheory.restrict_withDensity measurableSet_Ioo]
    exact MeasureTheory.isFiniteMeasure_withDensity_ofReal hwgt_int.hasFiniteIntegral
  have hwgt_toReal : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (wgtNN κ : ℝ) = wgt κ :=
    fun κ hκ ↦ Real.coe_toNNReal (wgt κ) (hwgt_nonneg κ hκ)
  have hsmul_int : ∀ u : ℝ → ℝ, IntegrableOn (fun κ ↦ u κ * wgt κ) (Set.Ioo 0 1) →
      IntegrableOn u (Set.Ioo 0 1) μ := by
    intro u hu
    rw [IntegrableOn, MeasureTheory.restrict_withDensity measurableSet_Ioo,
      MeasureTheory.integrable_withDensity_iff_integrable_smul₀ hwgt_aem]
    refine hu.congr_fun (fun κ hκ ↦ ?_) measurableSet_Ioo
    rw [NNReal.smul_def, smul_eq_mul, hwgt_toReal κ hκ, mul_comm]
  have hcor := integral_mul_le_mul_integral_of_monotone_antitone hf_mono hg_anti
    (hsmul_int f hf_int) (hsmul_int g hg_int) (hsmul_int (fun κ ↦ f κ * g κ) hfg_int)
  have hset_eq : ∀ u : ℝ → ℝ, (∫ κ in Set.Ioo 0 1, u κ ∂μ) = ∫ κ in (0 : ℝ)..1, u κ * wgt κ := by
    intro u
    rw [setIntegral_withDensity_eq_setIntegral_smul₀ hwgt_aem u measurableSet_Ioo,
      intervalIntegral_eq_setIntegral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun κ hκ ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul, hwgt_toReal κ hκ, mul_comm]
  have hreal_eq : μ.real (Set.Ioo 0 1) = ∫ κ in (0 : ℝ)..1, wgt κ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.withDensity_apply _ measurableSet_Ioo,
      intervalIntegral_eq_setIntegral_Ioo]
    have heq : (fun κ ↦ (wgtNN κ : ℝ≥0∞)) = fun κ ↦ ENNReal.ofReal (wgt κ) := rfl
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hwgt_int
      ((ae_restrict_mem measurableSet_Ioo).mono hwgt_nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hwgt_nonneg)]
  rw [hset_eq (fun κ ↦ f κ * g κ), hset_eq f, hset_eq g, hreal_eq] at hcor
  exact hcor

/-! ### Auxiliary SURE discrepancies `\Delta_1` and `\Delta_2` -/

/-- Auxiliary discrepancy `\Delta_1(w)` (`\eqref{D.D1.D2}`) in the integration-by-parts
decomposition of `\Delta(w)`. -/
@[expose] noncomputable def sureDeltaOne (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  (∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
    (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
  2 * (∫ κ in (0 : ℝ)..1, κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
    (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ))

theorem sureDeltaOne_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    sureDeltaOne p a b h = fun w ↦
      (∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      2 * (∫ κ in (0 : ℝ)..1, κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) :=
  rfl

@[simp]
theorem sureDeltaOne_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    sureDeltaOne p a b h w =
      (∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      2 * (∫ κ in (0 : ℝ)..1, κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) :=
  rfl

/-- Auxiliary discrepancy `\Delta_2(w)` (`\eqref{D2}`) in the integration-by-parts decomposition
of `\Delta(w)`. -/
@[expose] noncomputable def sureDeltaTwo (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1,
      κ * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ))) /
    (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
  (((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1,
      κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
    (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) +
  (∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
    (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
  2 * (∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
    (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
      (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ))

theorem sureDeltaTwo_def (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) :
    sureDeltaTwo p a b h = fun w ↦
      2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1,
          κ * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ))) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      (((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1,
          κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) +
      (∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      2 * (∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) :=
  rfl

@[simp]
theorem sureDeltaTwo_apply (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    sureDeltaTwo p a b h w =
      2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1,
          κ * (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ))) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      (((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1,
          κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) +
      (∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) -
      2 * (∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) *
          (κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ)) :=
  rfl

private theorem sureDeltaOne_eq_kernelG (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    sureDeltaOne p a b h w =
      (∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * kernelG p a b h κ) -
      2 * (∫ κ in (0 : ℝ)..1,
          κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ) :=
  rfl

private theorem sureDeltaTwo_eq_kernelG (p : ℕ) (a b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    sureDeltaTwo p a b h w =
      2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1, κ * kernelG p a b h κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ) -
      (((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1, kernelG p a b h κ)) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * kernelG p a b h κ) +
      (∫ κ in (0 : ℝ)..1,
          logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * kernelG p a b h κ) -
      2 * (∫ κ in (0 : ℝ)..1,
          κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ) :=
  rfl

/-! ### Integration by parts and SURE decomposition (`\eqref{int.part.1}`–`\eqref{D.D1.D2}`) -/

/-- Integration-by-parts identity (`\eqref{int.part.1}`, `\eqref{int.part.2}`) for
`w \int_0^1 \kappa^\alpha (1-\kappa)^{b-1} h(\kappa) \exp(w(1-\kappa))\,d\kappa`. -/
theorem integral_rpow_mul_exp_one_sub_eq {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hα : 0 < α ∨ (α = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    (w : ℝ) :
    w * (∫ κ in (0 : ℝ)..1, κ ^ α * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))) =
      α * (∫ κ in (0 : ℝ)..1,
          κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ * (Real.exp (w * (1 - κ)) - 1)) +
        (∫ κ in (0 : ℝ)..1,
          κ ^ (α - 1) * (1 - κ) ^ (b - 1) * logDerivRatio h κ * h κ *
            (Real.exp (w * (1 - κ)) - 1)) -
        (b - 1) * (∫ κ in (0 : ℝ)..1,
          κ ^ α * (1 - κ) ^ (b - 2) * h κ * (Real.exp (w * (1 - κ)) - 1)) := by
  let F : ℝ → ℝ := fun κ ↦ κ ^ α * (1 - κ) ^ (b - 1) * h κ * (1 - Real.exp (w * (1 - κ)))
  let t1 : ℝ → ℝ := fun κ ↦ κ ^ α * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))
  let t2 : ℝ → ℝ := fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ * (Real.exp (w * (1 - κ)) - 1)
  let t3 : ℝ → ℝ := fun κ ↦
    κ ^ (α - 1) * (1 - κ) ^ (b - 1) * logDerivRatio h κ * h κ * (Real.exp (w * (1 - κ)) - 1)
  let t4 : ℝ → ℝ := fun κ ↦ κ ^ α * (1 - κ) ^ (b - 2) * h κ * (Real.exp (w * (1 - κ)) - 1)
  let F' : ℝ → ℝ := fun κ ↦ w * t1 κ - α * t2 κ - t3 κ + (b - 1) * t4 κ
  have hderiv : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' κ) κ := by
    intro κ hκ
    have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * κ ^ (α - 1)) κ :=
      Real.hasDerivAt_rpow_const (Or.inl hκ.1.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b - 1))
        ((b - 1) * (1 - κ) ^ (b - 2) * (-1)) κ := by
      have h2' := (Real.hasDerivAt_rpow_const (p := b - 1) (Or.inl h1κ_pos.ne')).comp κ
        ((hasDerivAt_id κ).const_sub 1)
      rw [show b - 1 - 1 = b - 2 by ring] at h2'
      exact h2'.congr_deriv (by ring)
    have h4 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (w * (1 - x)))
        (w * Real.exp (w * (1 - κ))) κ :=
      (((Real.hasDerivAt_exp _).comp κ
        (((hasDerivAt_id κ).const_sub 1).const_mul w)).const_sub 1).congr_deriv
        (by dsimp only [id_eq]; ring)
    have hprod := ((h1.mul h2).mul (hasDerivAt_h_of_mem_Ioo H hκ)).mul h4
    dsimp only [Pi.mul_apply] at hprod
    refine hprod.congr_deriv ?_
    have hderiv_h : deriv h κ = κ⁻¹ * logDerivRatio h κ * h κ := by
      rw [logDerivRatio_of_ne_zero h hκ.1.ne']
      field_simp [hκ.1.ne', (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).ne']
    dsimp only [F', t1, t2, t3, t4]
    rw [rpow_sub_add_one α hκ.1, one_sub_rpow_b_sub_two b hκ.2, hderiv_h]
    field_simp [hκ.1.ne', h1κ_pos.ne']; ring
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_logDerivRatio_bound H hh1
  have ht1_int : IntervalIntegrable t1 volume 0 1 :=
    (intervalIntegrable_mul_rpow_sub_mul_h (fun κ ↦ Real.exp (w * (1 - κ))) H hα
      (by linarith : α ≤ α + 1) (continuous_exp_one_sub w).continuousOn (C := Real.exp |w|)
      fun κ hκ ↦ by
        rw [abs_of_pos (Real.exp_pos _)]; exact exp_one_sub_le_abs w hκ).congr_uIoo
      fun _ _ ↦ by dsimp only [t1]; rw [add_sub_cancel_right]; ring
  have ht2_int : IntervalIntegrable t2 volume 0 1 :=
    (intervalIntegrable_mul_rpow_sub_mul_h (fun κ ↦ Real.exp (w * (1 - κ)) - 1) H hα le_rfl
      ((continuous_exp_one_sub w).sub continuous_const).continuousOn (C := Real.exp |w| + 1)
      fun _ hκ ↦ abs_exp_one_sub_sub_one_le w hκ).congr_uIoo fun _ _ ↦ by dsimp only [t2]; ring
  have ht3_int : IntervalIntegrable t3 volume 0 1 :=
    (intervalIntegrable_mul_rpow_sub_mul_h
      (fun κ ↦ logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1)) H hα le_rfl
      (((continuousOn_logDerivRatio H hh1).mono Set.Ioo_subset_Icc_self).mul
        ((continuous_exp_one_sub w).sub continuous_const).continuousOn)
      (C := M * (Real.exp |w| + 1)) fun κ hκ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM κ (Set.Ioo_subset_Icc_self hκ))
          (abs_exp_one_sub_sub_one_le w hκ) (abs_nonneg _) hM_nn).congr_uIoo
      fun _ _ ↦ by dsimp only [t3]; ring
  have ht4_int : IntervalIntegrable t4 volume 0 1 :=
    (intervalIntegrable_mul_rpow_sub_mul_h
      (fun κ ↦ (Real.exp (w * (1 - κ)) - 1) / (1 - κ)) H hα (by linarith : α ≤ α + 1)
      (((continuous_exp_one_sub w).sub continuous_const).continuousOn.div
        (continuousOn_const.sub continuousOn_id)
        fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ sub_ne_zero.mpr hx.2.ne')
      (C := |w| * Real.exp |w|) fun _ hκ ↦ abs_exp_one_sub_sub_one_div_le w hκ).congr_uIoo
      fun κ hκ ↦ by
        rw [uIoo_of_le zero_le_one] at hκ; dsimp only [t4]
        rw [add_sub_cancel_right, one_sub_rpow_b_sub_two b hκ.2]; ring
  have hF'_int : IntervalIntegrable F' volume 0 1 :=
    (((ht1_int.const_mul w).sub (ht2_int.const_mul α)).sub ht3_int).add
      (ht4_int.const_mul (b - 1))
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hpow_h : Tendsto (fun κ ↦ κ ^ α * h κ) (𝓝[>] 0) (𝓝 0) := by
      rcases hα with hpos | ⟨rfl, hint⟩
      · exact tendsto_rpow_mul_h_zero_of_pos H hpos
      · exact (tendsto_h_zero_of_integrableOn_inv_mul H hint).congr'
          (Eventually.of_forall fun κ ↦ by dsimp only; rw [Real.rpow_zero, one_mul])
    have hexp_lim : Tendsto (fun κ : ℝ ↦ 1 - Real.exp (w * (1 - κ))) (𝓝[>] 0)
        (𝓝 (1 - Real.exp w)) := by
      have hcont : ContinuousAt (fun κ : ℝ ↦ 1 - Real.exp (w * (1 - κ))) 0 :=
        continuousAt_const.sub (continuous_exp_one_sub w).continuousAt
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hprod := (hpow_h.mul (tendsto_one_sub_rpow_nhdsGT_zero (b - 1))).mul hexp_lim
    rw [zero_mul, zero_mul] at hprod
    exact hprod.congr fun κ ↦ by dsimp only [F]; ring
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hκ_lim : Tendsto (fun κ : ℝ ↦ κ ^ α) (𝓝[<] 1) (𝓝 1) :=
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1)) |>.trans (by simp)
    have hrem_zero : Tendsto (fun κ : ℝ ↦ (1 - κ) ^ (b - 1) * (1 - Real.exp (w * (1 - κ))))
        (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (((tendsto_one_sub_rpow_nhdsLT_one H.b_pos).const_mul (|w| * Real.exp |w|)).trans
          (by simp))
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with κ hκ
      have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1κ_pos.le _),
        show |1 - Real.exp (w * (1 - κ))| = |Real.exp (w * (1 - κ)) - 1| by rw [abs_sub_comm]]
      have hdiv := (div_le_iff₀ h1κ_pos).mp
        (by simpa [abs_div, abs_of_pos h1κ_pos] using abs_exp_one_sub_sub_one_div_le w hκ)
      calc (1 - κ) ^ (b - 1) * |Real.exp (w * (1 - κ)) - 1|
        _ ≤ (1 - κ) ^ (b - 1) * (|w| * Real.exp |w| * (1 - κ)) :=
            mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg h1κ_pos.le _)
        _ = (|w| * Real.exp |w|) * (1 - κ) ^ b := by
            rw [show (1 - κ) ^ (b - 1) * (|w| * Real.exp |w| * (1 - κ)) =
              (|w| * Real.exp |w|) * ((1 - κ) * (1 - κ) ^ (b - 1)) by ring,
              ← one_sub_rpow_b b hκ.2]
    have hprod := (hκ_lim.mul (tendsto_h_nhdsLT_one H)).mul hrem_zero
    rw [mul_zero] at hprod
    exact hprod.congr fun κ ↦ by dsimp only [F]; ring
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv hF'_int hlim0 hlim1
  rw [sub_self] at hibp
  dsimp only [F'] at hibp
  rw [intervalIntegral.integral_add
      (((ht1_int.const_mul w).sub (ht2_int.const_mul α)).sub ht3_int) (ht4_int.const_mul (b - 1)),
    intervalIntegral.integral_sub ((ht1_int.const_mul w).sub (ht2_int.const_mul α)) ht3_int,
    intervalIntegral.integral_sub (ht1_int.const_mul w) (ht2_int.const_mul α),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hibp
  linarith [hibp]

/-- Decomposition of the SURE discrepancy (`\eqref{D.D1.D2}`):
`\Delta(w) = p/2 - a - 2 + (1 - b)\Delta_1(w) + \Delta_2(w)`. -/
theorem sureDelta_eq_decomposition {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (w : ℝ) (hw : 0 ≤ w) :
    sureDelta p a b h w =
      (p : ℝ) / 2 - a - 2 + (1 - b) * sureDeltaOne p a b h w + sureDeltaTwo p a b h w := by
  let G := kernelG p a b h
  have hD0_pos := integral_exp_G_pos_of_nonneg (p := p) H hfin hw
  have hD1_pos := integral_mul_exp_G_pos (p := p) H hfin w
  have hJ1_eq : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 1) * h κ *
      Real.exp (w * (1 - κ))) = ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ :=
    intervalIntegral_Ioo_congr fun κ hκ ↦ by
      dsimp only [G, kernelG]; rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1]; ring
  have hJ0_eq : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ *
      Real.exp (w * (1 - κ))) = ∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ :=
    intervalIntegral_Ioo_congr fun _ _ ↦ by dsimp only [G, kernelG]; ring
  have hibp1 := integral_rpow_mul_exp_one_sub_eq H hh1
    (α := (p : ℝ) / 2 + a + 1) (Or.inl (by linarith [ha_low])) w
  have hibp2 := integral_rpow_mul_exp_one_sub_eq H hh1
    (α := (p : ℝ) / 2 + a) (marginalFiniteCond_rpow hfin) w
  have he1_a : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a + 1 - 1) * (1 - κ) ^ (b - 1) * h κ *
      (Real.exp (w * (1 - κ)) - 1)) =
      (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) - (∫ κ in (0 : ℝ)..1, κ * G κ) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_exp_G H hfin w)
      (intervalIntegrable_mul_G H hfin)]
    exact intervalIntegral_Ioo_congr fun κ hκ ↦ by
      rw [add_sub_cancel_right]; dsimp only [G, kernelG]
      rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1]; ring
  have he1_b : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a + 1 - 1) * (1 - κ) ^ (b - 1) *
      logDerivRatio h κ * h κ * (Real.exp (w * (1 - κ)) - 1)) =
      ∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
    intervalIntegral_Ioo_congr fun κ hκ ↦ by
      rw [add_sub_cancel_right]; dsimp only [G, kernelG]
      rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1]; ring
  have he1_c : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 2) * h κ *
      (Real.exp (w * (1 - κ)) - 1)) =
      ∫ κ in (0 : ℝ)..1, κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
    intervalIntegral_Ioo_congr fun κ hκ ↦ by
      dsimp only [G, kernelG]
      rw [rpow_sub_add_two ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b_sub_two b hκ.2]; ring
  have he2_a : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ *
      (Real.exp (w * (1 - κ)) - 1)) =
      (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) - (∫ κ in (0 : ℝ)..1, G κ) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_G H hfin w)
      (intervalIntegrable_G H hfin)]
    exact intervalIntegral_Ioo_congr fun _ _ ↦ by dsimp only [G, kernelG]; ring
  have he2_b : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) *
      logDerivRatio h κ * h κ * (Real.exp (w * (1 - κ)) - 1)) =
      ∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
    intervalIntegral_Ioo_congr fun _ _ ↦ by dsimp only [G, kernelG]; ring
  have he2_c : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ (b - 2) * h κ *
      (Real.exp (w * (1 - κ)) - 1)) =
      ∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
    intervalIntegral_Ioo_congr fun κ hκ ↦ by
      dsimp only [G, kernelG]
      rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b_sub_two b hκ.2]; ring
  rw [he1_a, he1_b, he1_c] at hibp1
  rw [hJ1_eq, he2_a, he2_b, he2_c] at hibp2
  dsimp only [G] at hibp1 hibp2 hJ1_eq hJ0_eq
  set D0 := ∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * kernelG p a b h κ
  set D1 := ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * kernelG p a b h κ
  set I0 := ∫ κ in (0 : ℝ)..1, kernelG p a b h κ
  set I1 := ∫ κ in (0 : ℝ)..1, κ * kernelG p a b h κ
  set A1 := ∫ κ in (0 : ℝ)..1, κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ
  set A2 :=
    ∫ κ in (0 : ℝ)..1, κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ
  set B0 :=
    ∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ
  set B1 :=
    ∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * kernelG p a b h κ
  set J2 := ∫ κ in (0 : ℝ)..1,
    κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ * Real.exp (w * (1 - κ))
  rw [sureDelta_apply, sureDeltaOne_eq_kernelG, sureDeltaTwo_eq_kernelG]
  change (p : ℝ) - 2 * w * J2 / _ + w * _ / _ = _
  rw [hJ1_eq, hJ0_eq]
  change (p : ℝ) - 2 * w * J2 / D1 + w * D1 / D0 = (p : ℝ) / 2 - a - 2 +
    (1 - b) * (A1 / D0 - 2 * A2 / D1) +
    (2 * (((p : ℝ) / 2 + a + 1) * I1) / D1 - ((p : ℝ) / 2 + a) * I0 / D0 + B0 / D0 - 2 * B1 / D1)
  rw [show 2 * w * J2 = 2 * (w * J2) by ring, hibp1, hibp2]
  field_simp [hD0_pos.ne', hD1_pos.ne']; ring

/-! ### Lower bounds on `\Delta_1(w)` and `\Delta_2(w)` -/

private theorem antitoneOn_exp_sub_one_div_one_sub (w : ℝ) :
    AntitoneOn (fun κ ↦ (Real.exp (w * (1 - κ)) - 1) / (1 - κ)) (Set.Ioo 0 1) := by
  let ψ : ℝ → ℝ := fun t ↦ (Real.exp (w * t) - 1) / t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ψ (((w * t - 1) * Real.exp (w * t) + 1) / t ^ 2) t := by
    intro t ht
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.exp (w * x) - 1) (w * Real.exp (w * t)) t :=
      (((Real.hasDerivAt_exp (w * t)).comp t
        ((hasDerivAt_id t).const_mul w)).sub_const 1).congr_deriv (by ring)
    exact (hnum.div (hasDerivAt_id t) ht.ne').congr_deriv (by dsimp only [id_eq]; ring)
  have hmono : MonotoneOn ψ (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hderiv t ht).differentiableAt.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht
        exact (hderiv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hderiv t ht).deriv]
    refine div_nonneg ?_ (sq_nonneg t)
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(w * t)))
      (Real.exp_pos (w * t)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (w * t)).ne'] at h1
    linarith
  intro x hx y hy hxy
  exact hmono (sub_pos.mpr hy.2) (sub_pos.mpr hx.2) (by linarith)

private theorem integral_rpow_one_sub_mul_h_ibp {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a) :
    b * (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ) =
      ((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ) +
        (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * logDerivRatio h κ * h κ) := by
  let F : ℝ → ℝ := fun κ ↦ -κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ b * h κ
  let t1 : ℝ → ℝ := fun κ ↦ κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ
  let t2 : ℝ → ℝ := fun κ ↦ κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ
  let t3 : ℝ → ℝ := fun κ ↦ κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * logDerivRatio h κ * h κ
  let F' : ℝ → ℝ := fun κ ↦ b * t1 κ - ((p : ℝ) / 2 + a + 1) * t2 κ - t3 κ
  have hpa1 : 0 < (p : ℝ) / 2 + a + 1 := by linarith [ha_low]
  have hderiv : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' κ) κ := by
    intro κ hκ
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ ((p : ℝ) / 2 + a + 1))
        (-(((p : ℝ) / 2 + a + 1) * κ ^ ((p : ℝ) / 2 + a))) κ := by
      have h1' := (Real.hasDerivAt_rpow_const (p := (p : ℝ) / 2 + a + 1) (Or.inl hκ.1.ne')).neg
      rwa [add_sub_cancel_right] at h1'
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ b) (-(b * (1 - κ) ^ (b - 1))) κ :=
      ((Real.hasDerivAt_rpow_const (p := b) (Or.inl (sub_pos.mpr hκ.2).ne')).comp κ
        ((hasDerivAt_id κ).const_sub 1)).congr_deriv (by ring)
    have hprod := (h1.mul h2).mul (hasDerivAt_h_of_mem_Ioo H hκ)
    dsimp only [Pi.mul_apply] at hprod
    refine hprod.congr_deriv ?_
    have hderiv_h : deriv h κ = κ⁻¹ * logDerivRatio h κ * h κ := by
      rw [logDerivRatio_of_ne_zero h hκ.1.ne']
      field_simp [hκ.1.ne', (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).ne']
    have hκ_pow : κ ^ ((p : ℝ) / 2 + a + 1) = κ * κ ^ ((p : ℝ) / 2 + a) := by
      rw [mul_comm, ← Real.rpow_add_one hκ.1.ne']
    dsimp only [F', t1, t2, t3]
    rw [hκ_pow, one_sub_rpow_b b hκ.2, hderiv_h]
    field_simp [hκ.1.ne']; ring
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_logDerivRatio_bound H hh1
  have ht1_ii : IntervalIntegrable t1 volume 0 1 :=
    (intervalIntegrable_mul_kernelG (fun κ ↦ κ ^ 2) H hfin (continuousOn_id.pow 2) (C := 1)
      fun κ hκ ↦ by rw [abs_of_nonneg (sq_nonneg κ)]; nlinarith [hκ.1, hκ.2]).congr_uIoo
      fun κ hκ ↦ by
        rw [uIoo_of_le zero_le_one] at hκ; dsimp only [t1, kernelG]
        rw [rpow_sub_add_two ((p : ℝ) / 2 + a) hκ.1]; ring
  have ht2_ii : IntervalIntegrable t2 volume 0 1 :=
    (intervalIntegrable_mul_kernelG (fun κ ↦ κ * (1 - κ)) H hfin
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) (C := 1)
      fun _ hκ ↦ abs_mul_one_sub_le_one hκ).congr_uIoo fun κ hκ ↦ by
        rw [uIoo_of_le zero_le_one] at hκ; dsimp only [t2, kernelG]
        rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring
  have ht3_ii : IntervalIntegrable t3 volume 0 1 :=
    (intervalIntegrable_mul_kernelG (fun κ ↦ κ * (1 - κ) * logDerivRatio h κ) H hfin
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
        ((continuousOn_logDerivRatio H hh1).mono Set.Ioo_subset_Icc_self)) (C := M)
      fun κ hκ ↦ by
        rw [abs_mul]; exact (mul_le_mul (abs_mul_one_sub_le_one hκ)
          (hM κ (Set.Ioo_subset_Icc_self hκ)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul M)).congr_uIoo fun κ hκ ↦ by
        rw [uIoo_of_le zero_le_one] at hκ; dsimp only [t3, kernelG]
        rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring
  have hF'_ii : IntervalIntegrable F' volume 0 1 :=
    ((ht1_ii.const_mul b).sub (ht2_ii.const_mul _)).sub ht3_ii
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hprod := (tendsto_rpow_mul_h_zero_of_pos H hpa1).mul (tendsto_one_sub_rpow_nhdsGT_zero b)
    rw [zero_mul] at hprod
    exact (hprod.neg.congr' (Eventually.of_forall fun κ ↦ by dsimp only [F]; ring)).trans
      (by simp)
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hκ_lim : Tendsto (fun κ : ℝ ↦ -κ ^ ((p : ℝ) / 2 + a + 1)) (𝓝[<] 1) (𝓝 (-1)) := by
      have hcont : ContinuousAt (fun κ : ℝ ↦ -κ ^ ((p : ℝ) / 2 + a + 1)) 1 :=
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)).neg
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hprod := (hκ_lim.mul (tendsto_one_sub_rpow_nhdsLT_one H.b_pos)).mul
      (tendsto_h_nhdsLT_one H)
    rw [mul_zero, zero_mul] at hprod
    exact hprod
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv hF'_ii hlim0 hlim1
  rw [sub_self] at hibp
  dsimp only [F'] at hibp
  rw [intervalIntegral.integral_sub ((ht1_ii.const_mul b).sub (ht2_ii.const_mul _)) ht3_ii,
    intervalIntegral.integral_sub (ht1_ii.const_mul b) (ht2_ii.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp
  linarith [hibp]

/-- Lower bound (`\eqref{D1.final}`) on the first auxiliary term `\Delta_1(w)`. -/
theorem sureDeltaOne_ge {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (w : ℝ) (hw : 0 ≤ w) :
    -2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b ≤ sureDeltaOne p a b h w := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · have hzero : sureDeltaOne p a b h 0 = 0 := by simp [sureDeltaOne_apply]
    have hneg : 0 ≤ 2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b :=
      div_nonneg (mul_nonneg zero_le_two (add_nonneg (by linarith [ha_low])
        (maxExcessH_nonneg H hh1))) H.b_pos.le
    rw [hzero, show -2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b =
      -(2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b) by ring]
    linarith
  · let G := kernelG p a b h
    have hD0_pos := integral_exp_G_pos_of_nonneg (p := p) H hfin hw
    have hexp_nn : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Real.exp (w * (1 - κ)) - 1 := fun _ hκ ↦
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw (sub_pos.mpr hκ.2).le))
    have hterm1_nn : 0 ≤ (∫ κ in (0 : ℝ)..1,
        κ * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) :=
      div_nonneg (intervalIntegral_nonneg_of_Ioo fun κ hκ ↦ mul_nonneg (mul_nonneg
        (mul_nonneg hκ.1.le (inv_nonneg.mpr (sub_pos.mpr hκ.2).le)) (hexp_nn κ hκ))
        (kernelG_pos (p := p) H hκ).le) hD0_pos.le
    have hnum2_nn : 0 ≤ ∫ κ in (0 : ℝ)..1,
        κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
      intervalIntegral_nonneg_of_Ioo fun κ hκ ↦ mul_nonneg (mul_nonneg
        (mul_nonneg (sq_nonneg κ) (inv_nonneg.mpr (sub_pos.mpr hκ.2).le)) (hexp_nn κ hκ))
        (kernelG_pos (p := p) H hκ).le
    have hD1'_pos : 0 < ∫ κ in (0 : ℝ)..1, κ * (Real.exp (w * (1 - κ)) - 1) * G κ :=
      (integral_mul_kernelG_pos (fun κ ↦ κ * (Real.exp (w * (1 - κ)) - 1)) H hfin
        (continuousOn_id.mul ((continuous_exp_one_sub w).sub continuous_const).continuousOn)
        (C := Real.exp |w| + 1)
        (fun κ hκ ↦ abs_mul_le_of_Ioo hκ (abs_exp_one_sub_sub_one_le w hκ))
        fun κ hκ ↦ mul_pos hκ.1
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hw_pos (sub_pos.mpr hκ.2))))).trans_eq
        (intervalIntegral_Ioo_congr fun _ _ ↦ by ring)
    have hD1'_le : (∫ κ in (0 : ℝ)..1, κ * (Real.exp (w * (1 - κ)) - 1) * G κ) ≤
        ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ :=
      intervalIntegral_mono_on_Ioo (intervalIntegrable_mul_exp_sub_one_G H hfin w)
        (intervalIntegrable_mul_exp_G H hfin w) fun κ hκ ↦ by
          have hκG_nn : 0 ≤ κ * G κ := mul_nonneg hκ.1.le (kernelG_pos (p := p) H hκ).le
          nlinarith [show Real.exp (w * (1 - κ)) - 1 ≤ Real.exp (w * (1 - κ)) by linarith]
    have hdiv1 := div_le_div_of_nonneg_left hnum2_nn hD1'_pos hD1'_le
    have hint_wgt : IntegrableOn
        (fun κ ↦ κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ) (Set.Ioo 0 1) :=
      (integrableOn_mul_kernelG (fun κ ↦ κ * (1 - κ)) H hfin
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) (C := 1)
        fun _ hκ ↦ abs_mul_one_sub_le_one hκ).congr_fun
        (fun κ hκ ↦ by
          dsimp only [kernelG]
          rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring)
        measurableSet_Ioo
    have hwgt_int : IntegrableOn (fun κ ↦ κ * (1 - κ) * G κ) (Set.Ioo 0 1) :=
      hint_wgt.congr_fun (fun κ hκ ↦ by
        dsimp only [G, kernelG]
        rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring)
        measurableSet_Ioo
    have hf_mono : MonotoneOn (fun κ : ℝ ↦ κ / (1 - κ)) (Set.Ioo 0 1) := by
      intro x hx y hy hxy
      rw [div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]; nlinarith
    have hf_int : IntegrableOn (fun κ ↦ (κ / (1 - κ)) * (κ * (1 - κ) * G κ)) (Set.Ioo 0 1) :=
      (integrableOn_mul_kernelG (fun κ ↦ κ ^ 2) H hfin (continuousOn_id.pow 2) (C := 1)
        fun κ hκ ↦ by rw [abs_of_nonneg (sq_nonneg κ)]; nlinarith [hκ.1, hκ.2]).congr_fun
        (fun κ hκ ↦ by field_simp [(sub_pos.mpr hκ.2).ne']; ring) measurableSet_Ioo
    have hg_int : IntegrableOn (fun κ ↦ ((Real.exp (w * (1 - κ)) - 1) / (1 - κ)) *
        (κ * (1 - κ) * G κ)) (Set.Ioo 0 1) :=
      (integrableOn_of_interval (intervalIntegrable_mul_exp_sub_one_G H hfin w)).congr_fun
        (fun κ hκ ↦ by field_simp [(sub_pos.mpr hκ.2).ne']; ring) measurableSet_Ioo
    have hfg_int : IntegrableOn
        (fun κ ↦ (κ / (1 - κ)) * ((Real.exp (w * (1 - κ)) - 1) / (1 - κ)) *
          (κ * (1 - κ) * G κ)) (Set.Ioo 0 1) :=
      (integrableOn_mul_kernelG (fun κ ↦ κ ^ 2 * ((Real.exp (w * (1 - κ)) - 1) / (1 - κ))) H hfin
        ((continuousOn_id.pow 2).mul
          (((continuous_exp_one_sub w).sub continuous_const).continuousOn.div
            (continuousOn_const.sub continuousOn_id)
            fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ sub_ne_zero.mpr hx.2.ne'))
        (C := |w| * Real.exp |w|) fun κ hκ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]
          exact (mul_le_mul (by nlinarith [hκ.1, hκ.2])
            (abs_exp_one_sub_sub_one_div_le w hκ) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)).congr_fun
        (fun κ hκ ↦ by field_simp [(sub_pos.mpr hκ.2).ne']; ring) measurableSet_Ioo
    have hcor := correlation_le_of_monotone_antitone_weighted (wgt := fun κ ↦ κ * (1 - κ) * G κ)
      ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
        (continuousOn_kernelG H))
      (fun κ hκ ↦ mul_nonneg (mul_nonneg hκ.1.le (sub_pos.mpr hκ.2).le)
        (kernelG_pos (p := p) H hκ).le)
      hwgt_int hf_mono (antitoneOn_exp_sub_one_div_one_sub w) hf_int hg_int hfg_int
    have hwgt_eq : (∫ κ in (0 : ℝ)..1, κ * (1 - κ) * G κ) =
        ∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ :=
      intervalIntegral_Ioo_congr fun κ hκ ↦ by
        dsimp only [G, kernelG]
        rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring
    rw [intervalIntegral_Ioo_congr fun κ hκ ↦ show (κ / (1 - κ)) *
          ((Real.exp (w * (1 - κ)) - 1) / (1 - κ)) * (κ * (1 - κ) * G κ) =
          κ ^ 2 * (1 - κ)⁻¹ * (Real.exp (w * (1 - κ)) - 1) * G κ by
          field_simp [(sub_pos.mpr hκ.2).ne'],
      intervalIntegral_Ioo_congr fun κ hκ ↦ show ((Real.exp (w * (1 - κ)) - 1) / (1 - κ)) *
          (κ * (1 - κ) * G κ) = κ * (Real.exp (w * (1 - κ)) - 1) * G κ by
          field_simp [(sub_pos.mpr hκ.2).ne'],
      intervalIntegral_Ioo_congr fun κ hκ ↦ show (κ / (1 - κ)) * (κ * (1 - κ) * G κ) =
          κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ by
          dsimp only [G, kernelG]; rw [rpow_sub_add_two ((p : ℝ) / 2 + a) hκ.1]
          field_simp [(sub_pos.mpr hκ.2).ne'],
      hwgt_eq] at hcor
    have hwgt_pos : 0 < ∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ :=
      (integral_mul_kernelG_pos (fun κ ↦ κ * (1 - κ)) H hfin
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) (C := 1)
        (fun _ hκ ↦ abs_mul_one_sub_le_one hκ)
        fun κ hκ ↦ mul_pos hκ.1 (sub_pos.mpr hκ.2)).trans_eq hwgt_eq
    have hdiv2 := (div_le_div_iff₀ hD1'_pos hwgt_pos).mpr hcor
    have hibp := integral_rpow_one_sub_mul_h_ibp H hh1 hfin ha_low
    obtain ⟨M, hM_nn, hM⟩ := exists_abs_logDerivRatio_bound H hh1
    have hint_H : IntegrableOn (fun κ ↦ κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b *
        logDerivRatio h κ * h κ) (Set.Ioo 0 1) :=
      (integrableOn_mul_kernelG (fun κ ↦ κ * (1 - κ) * logDerivRatio h κ) H hfin
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
          ((continuousOn_logDerivRatio H hh1).mono Set.Ioo_subset_Icc_self)) (C := M)
        fun κ hκ ↦ by
          rw [abs_mul]; exact (mul_le_mul (abs_mul_one_sub_le_one hκ)
            (hM κ (Set.Ioo_subset_Icc_self hκ)) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul M)).congr_fun
        (fun κ hκ ↦ by
          dsimp only [kernelG]
          rw [rpow_sub_add_one ((p : ℝ) / 2 + a) hκ.1, one_sub_rpow_b b hκ.2]; ring)
        measurableSet_Ioo
    have hH_le_max :
        (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * logDerivRatio h κ * h κ) ≤
          maxExcessH h * ∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral_eq_setIntegral_Ioo,
        intervalIntegral_eq_setIntegral_Ioo]
      refine setIntegral_mono_on hint_H (hint_wgt.const_mul (maxExcessH h))
        measurableSet_Ioo fun κ hκ ↦ ?_
      have hH_le : logDerivRatio h κ ≤ maxExcessH h := by
        have h1 := runningInfH_nonpos H hh1 (Set.Ioo_subset_Icc_self hκ)
        have h2 := excessH_le_maxExcessH H hh1 (Set.Ioo_subset_Icc_self hκ)
        rw [excessH_apply] at h2; linarith
      have hnn : 0 ≤ κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
      nlinarith
    have hdiv3 : (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a + 1) * (1 - κ) ^ (b - 1) * h κ) /
          (∫ κ in (0 : ℝ)..1, κ ^ ((p : ℝ) / 2 + a) * (1 - κ) ^ b * h κ) ≤
        ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b := by
      rw [div_le_div_iff₀ hwgt_pos H.b_pos]; nlinarith
    have hratio := (hdiv1.trans hdiv2).trans hdiv3
    dsimp only [G] at hterm1_nn hratio
    rw [sureDeltaOne_eq_kernelG, mul_div_assoc, mul_div_assoc]
    linarith

/-- Lower bound (`\eqref{D2.final}`) on the second auxiliary term `\Delta_2(w)`. -/
theorem sureDeltaTwo_ge {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (w : ℝ) (hw : 0 ≤ w) :
    min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) - 2 * maxExcessH h ≤
      sureDeltaTwo p a b h w := by
  let G := kernelG p a b h
  have hG_int := integrableOn_of_interval (intervalIntegrable_G (p := p) H hfin)
  have hκG_ii := intervalIntegrable_mul_G (p := p) H hfin
  have hκG_int := integrableOn_of_interval hκG_ii
  have hexp_G_int := integrableOn_of_interval (intervalIntegrable_exp_G (p := p) H hfin w)
  have hκ_exp_G_int := integrableOn_of_interval (intervalIntegrable_mul_exp_G (p := p) H hfin w)
  have hD0_pos : 0 < ∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ :=
    integral_exp_G_pos_of_nonneg (p := p) H hfin hw
  have hD1_pos : 0 < ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ :=
    integral_mul_exp_G_pos (p := p) H hfin w
  have hcor1 : (∫ κ in (0 : ℝ)..1, G κ) / (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) ≤
      (∫ κ in (0 : ℝ)..1, κ * G κ) / (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) := by
    have hcor := correlation_le_of_monotone_antitone_weighted (continuousOn_kernelG H)
      (fun κ hκ ↦ (kernelG_pos (p := p) H hκ).le) hG_int (fun _ _ _ _ hxy ↦ hxy)
      (fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (by nlinarith [hw])) hκG_int hexp_G_int
      (hκ_exp_G_int.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo)
    rw [div_le_div_iff₀ hD0_pos hD1_pos]; nlinarith
  have hd2_1 : ((p : ℝ) / 2 + a + 2) * (∫ κ in (0 : ℝ)..1, κ * G κ) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) ≤
      2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1, κ * G κ)) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) -
        (((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1, G κ)) /
          (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) := by
    have hmul := mul_le_mul_of_nonneg_left hcor1 (by linarith [ha_low] : 0 ≤ (p : ℝ) / 2 + a)
    rw [← mul_div_assoc, ← mul_div_assoc] at hmul
    have hlhs : ((p : ℝ) / 2 + a + 2) * (∫ κ in (0 : ℝ)..1, κ * G κ) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) =
        2 * (((p : ℝ) / 2 + a + 1) * (∫ κ in (0 : ℝ)..1, κ * G κ)) /
            (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) -
          ((p : ℝ) / 2 + a) * (∫ κ in (0 : ℝ)..1, κ * G κ) /
            (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) := by ring
    linarith
  obtain ⟨κ₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ (continuousOn_runningInfH H hh1).abs
  set M₁ : ℝ := |runningInfH h κ₁|
  have hH1_cont : ContinuousOn (runningInfH h) (Set.Ioo 0 1) :=
    (continuousOn_runningInfH H hh1).mono Set.Ioo_subset_Icc_self
  have hH2_cont : ContinuousOn (excessH h) (Set.Ioo 0 1) :=
    (continuousOn_excessH H hh1).mono Set.Ioo_subset_Icc_self
  have hH1_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |runningInfH h κ| ≤ M₁ :=
    fun κ hκ ↦ hmax₁ (Set.Ioo_subset_Icc_self hκ)
  have hH2_bdd : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, |excessH h κ| ≤ maxExcessH h := fun κ hκ ↦ by
    rw [abs_of_nonneg (excessH_nonneg H hh1 (Set.Ioo_subset_Icc_self hκ))]
    exact excessH_le_maxExcessH H hh1 (Set.Ioo_subset_Icc_self hκ)
  have hH1_sub_ii := intervalIntegrable_mul_exp_sub_one_kernelG (p := p) H hfin w
    (runningInfH h) hH1_cont hH1_bdd
  have hH2_sub_ii := intervalIntegrable_mul_exp_sub_one_kernelG (p := p) H hfin w
    (excessH h) hH2_cont hH2_bdd
  have hκ_H1_sub_ii : IntervalIntegrable
      (fun κ ↦ κ * runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) volume 0 1 :=
    (intervalIntegrable_id_mul hH1_sub_ii).congr_uIoo fun _ _ ↦ by ring
  have hκ_H2_sub_ii : IntervalIntegrable
      (fun κ ↦ κ * excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) volume 0 1 :=
    (intervalIntegrable_id_mul hH2_sub_ii).congr_uIoo fun _ _ ↦ by ring
  have hH1_exp_ii := intervalIntegrable_mul_exp_kernelG (p := p) H hfin w
    (runningInfH h) hH1_cont hH1_bdd
  have hκ_H1_exp_ii : IntervalIntegrable
      (fun κ ↦ κ * runningInfH h κ * (Real.exp (w * (1 - κ)) * G κ)) volume 0 1 :=
    (intervalIntegrable_id_mul hH1_exp_ii).congr_uIoo fun _ _ ↦ by ring
  have hκ_H1_G_ii : IntervalIntegrable (fun κ ↦ runningInfH h κ * (κ * G κ)) volume 0 1 :=
    (intervalIntegrable_mul_kernelG (fun κ ↦ κ * runningInfH h κ) H hfin
      (continuousOn_id.mul hH1_cont) (C := M₁)
      fun κ hκ ↦ abs_mul_le_of_Ioo hκ (hH1_bdd κ hκ)).congr_uIoo fun _ _ ↦ by ring
  have hsplit1 : (∫ κ in (0 : ℝ)..1, logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) =
      (∫ κ in (0 : ℝ)..1, runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) +
        ∫ κ in (0 : ℝ)..1, excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ := by
    rw [← intervalIntegral.integral_add hH1_sub_ii hH2_sub_ii]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by
      rw [excessH_apply]; ring)
  have hsplit2 :
      (∫ κ in (0 : ℝ)..1, κ * logDerivRatio h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) =
        (∫ κ in (0 : ℝ)..1, κ * runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) +
          ∫ κ in (0 : ℝ)..1, κ * excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ := by
    rw [← intervalIntegral.integral_add hκ_H1_sub_ii hκ_H2_sub_ii]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by
      rw [excessH_apply]; ring)
  have hd2_2 : (∫ κ in (0 : ℝ)..1, runningInfH h κ * (κ * G κ)) /
        (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) ≤
      (∫ κ in (0 : ℝ)..1, runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
          (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) -
        2 * (∫ κ in (0 : ℝ)..1, κ * runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) := by
    have hdrop1 := intervalIntegral_mono_on_Ioo hH1_exp_ii hH1_sub_ii fun κ hκ ↦ by
      have hHG : runningInfH h κ * G κ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (runningInfH_nonpos H hh1 (Set.Ioo_subset_Icc_self hκ)) (kernelG_pos (p := p) H hκ).le
      nlinarith [show Real.exp (w * (1 - κ)) - 1 ≤ Real.exp (w * (1 - κ)) by linarith]
    have hcor2 : (∫ κ in (0 : ℝ)..1, κ * runningInfH h κ * (Real.exp (w * (1 - κ)) * G κ)) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) ≤
        (∫ κ in (0 : ℝ)..1, runningInfH h κ * (Real.exp (w * (1 - κ)) * G κ)) /
          (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) := by
      let wgt : ℝ → ℝ := fun κ ↦ Real.exp (w * (1 - κ)) * G κ
      have hcor := correlation_le_of_monotone_antitone_weighted (wgt := wgt)
        ((continuous_exp_one_sub w).continuousOn.mul (continuousOn_kernelG H))
        (fun κ hκ ↦ mul_nonneg (Real.exp_pos _).le (kernelG_pos (p := p) H hκ).le) hexp_G_int
        (fun _ _ _ _ hxy ↦ hxy) ((runningInfH_antitone H hh1).mono Set.Ioo_subset_Icc_self)
        (hκ_exp_G_int.congr_fun (fun _ _ ↦ by dsimp only [wgt]; ring) measurableSet_Ioo)
        (integrableOn_of_interval hH1_exp_ii) (integrableOn_of_interval hκ_H1_exp_ii)
      rw [div_le_div_iff₀ hD1_pos hD0_pos]
      rw [intervalIntegral_Ioo_congr (f := fun κ ↦ κ * wgt κ)
        (g := fun κ ↦ κ * Real.exp (w * (1 - κ)) * G κ) fun _ _ ↦ by dsimp only [wgt]; ring]
        at hcor
      linarith
    have hnum_split :
        (∫ κ in (0 : ℝ)..1, κ * runningInfH h κ * (Real.exp (w * (1 - κ)) * G κ)) -
            2 * (∫ κ in (0 : ℝ)..1, κ * runningInfH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) =
          (∫ κ in (0 : ℝ)..1, runningInfH h κ * (κ * G κ)) +
            ∫ κ in (0 : ℝ)..1, -(runningInfH h κ) * (Real.exp (w * (1 - κ)) - 1) * (κ * G κ) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hκ_H1_exp_ii (hκ_H1_sub_ii.const_mul 2),
        ← intervalIntegral.integral_add hκ_H1_G_ii
          (hκ_H1_sub_ii.neg.congr_uIoo fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring)]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by ring)
    have hrem_nn : 0 ≤
        ∫ κ in (0 : ℝ)..1, -(runningInfH h κ) * (Real.exp (w * (1 - κ)) - 1) * (κ * G κ) :=
      intervalIntegral_nonneg_of_Ioo fun κ hκ ↦
        mul_nonneg (mul_nonneg (neg_nonneg.mpr (runningInfH_nonpos H hh1
          (Set.Ioo_subset_Icc_self hκ))) (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hw (sub_pos.mpr hκ.2).le))))
          (mul_nonneg hκ.1.le (kernelG_pos (p := p) H hκ).le)
    have h2 := div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (a := ∫ κ in (0 : ℝ)..1, runningInfH h κ * (κ * G κ)) hrem_nn)
      hD1_pos.le
    rw [← hnum_split, sub_div] at h2
    linarith [div_le_div_of_nonneg_right hdrop1 hD0_pos.le]
  have hd2_3 : -(2 * maxExcessH h) ≤
      (∫ κ in (0 : ℝ)..1, excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
          (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) -
        2 * (∫ κ in (0 : ℝ)..1, κ * excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) := by
    have h1_nn : 0 ≤ (∫ κ in (0 : ℝ)..1, excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
        (∫ κ in (0 : ℝ)..1, Real.exp (w * (1 - κ)) * G κ) :=
      div_nonneg (intervalIntegral_nonneg_of_Ioo fun κ hκ ↦
        mul_nonneg (mul_nonneg (excessH_nonneg H hh1 (Set.Ioo_subset_Icc_self hκ))
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw (sub_pos.mpr hκ.2).le))))
          (kernelG_pos (p := p) H hκ).le) hD0_pos.le
    have h2_le : (∫ κ in (0 : ℝ)..1, κ * excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) ≤
        maxExcessH h * ∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral_mono_on_Ioo hκ_H2_sub_ii
        ((intervalIntegrable_mul_exp_G H hfin w).const_mul (maxExcessH h)) fun κ hκ ↦ by
          have hexp0 : 0 ≤ Real.exp (w * (1 - κ)) - 1 :=
            sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw (sub_pos.mpr hκ.2).le))
          have hκG_nn : 0 ≤ κ * G κ := mul_nonneg hκ.1.le (kernelG_pos (p := p) H hκ).le
          nlinarith [mul_le_mul (excessH_le_maxExcessH H hh1 (Set.Ioo_subset_Icc_self hκ))
            (show Real.exp (w * (1 - κ)) - 1 ≤ Real.exp (w * (1 - κ)) by linarith)
            hexp0 (maxExcessH_nonneg H hh1)]
    have h2_div : 2 * (∫ κ in (0 : ℝ)..1, κ * excessH h κ * (Real.exp (w * (1 - κ)) - 1) * G κ) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) ≤ 2 * maxExcessH h := by
      rw [mul_div_assoc]; nlinarith [(div_le_iff₀ hD1_pos).mpr h2_le]
    linarith
  have hd2_comb : ((p : ℝ) / 2 + a + 2) * (∫ κ in (0 : ℝ)..1, κ * G κ) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) +
        (∫ κ in (0 : ℝ)..1, runningInfH h κ * (κ * G κ)) /
          (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) -
        2 * maxExcessH h ≤ sureDeltaTwo p a b h w := by
    rw [sureDeltaTwo_eq_kernelG, hsplit1, hsplit2, add_div, mul_add, add_div]; linarith
  let m : ℝ := min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1)
  have hm_int : m * (∫ κ in (0 : ℝ)..1, κ * G κ) ≤
      ((p : ℝ) / 2 + a + 2) * (∫ κ in (0 : ℝ)..1, κ * G κ) +
        ∫ κ in (0 : ℝ)..1, runningInfH h κ * (κ * G κ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hκG_ii.const_mul _) hκ_H1_G_ii]
    exact intervalIntegral_mono_on_Ioo (hκG_ii.const_mul m)
      ((hκG_ii.const_mul _).add hκ_H1_G_ii) fun κ hκ ↦ by
        have hH1_ge := runningInfH_antitone H hh1 (Set.Ioo_subset_Icc_self hκ)
          (right_mem_Icc.mpr zero_le_one) hκ.2.le
        have hm_le : m ≤ (p : ℝ) / 2 + a + 2 + runningInfH h κ :=
          (min_le_right _ _).trans (by linarith)
        nlinarith [mul_nonneg hκ.1.le (kernelG_pos (p := p) H hκ).le]
  have hratio_le_one : (∫ κ in (0 : ℝ)..1, κ * G κ) /
      (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ) ≤ 1 := by
    rw [div_le_one hD1_pos]
    refine intervalIntegral_mono_on_Ioo hκG_ii (intervalIntegrable_mul_exp_G H hfin w)
      fun κ hκ ↦ ?_
    have hexp1 : 1 ≤ Real.exp (w * (1 - κ)) :=
      Real.one_le_exp (mul_nonneg hw (sub_pos.mpr hκ.2).le)
    dsimp only [G]
    nlinarith [mul_nonneg hκ.1.le (kernelG_pos (p := p) H hκ).le]
  have hm_mul : m ≤ m * ((∫ κ in (0 : ℝ)..1, κ * G κ) /
      (∫ κ in (0 : ℝ)..1, κ * Real.exp (w * (1 - κ)) * G κ)) :=
    (mul_one m).symm.trans_le (mul_le_mul_of_nonpos_left hratio_le_one (min_le_left _ _))
  have hm_div := div_le_div_of_nonneg_right hm_int hD1_pos.le
  rw [add_div, mul_div_assoc] at hm_div
  linarith

/-! ### Theorem 3.1 and Corollary 3.1 -/

/-- Theorem 3.1, lower bound on `\Delta(w)`: for `-p/2 \le a` and
`w \ge 0`, `\Delta(w)` is bounded below by the constant in `\eqref{thm.minimax.eq.1}`. -/
theorem sureDelta_ge_of_regularPriorAssumptions {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (w : ℝ) (hw : 0 ≤ w) :
    3 * (p : ℝ) / 2 + a - ((p : ℝ) + 2 * a + 2 + 2 * maxExcessH h) / b +
        min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) ≤
      sureDelta p a b h w := by
  have hdecomp := sureDelta_eq_decomposition H hh1 hfin ha_low w hw
  have hd1 := sureDeltaOne_ge H hh1 hfin ha_low w hw
  have hd2 := sureDeltaTwo_ge H hh1 hfin ha_low w hw
  have hmul1 : (1 - b) * (-2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b) ≤
      (1 - b) * sureDeltaOne p a b h w :=
    mul_le_mul_of_nonneg_left hd1 (sub_pos.mpr H.b_lt_one).le
  have hident : (p : ℝ) / 2 - a - 2 + (1 - b) * (-2 * ((p : ℝ) / 2 + a + 1 + maxExcessH h) / b) +
      (min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) - 2 * maxExcessH h) =
      3 * (p : ℝ) / 2 + a - ((p : ℝ) + 2 * a + 2 + 2 * maxExcessH h) / b +
        min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) := by
    field_simp [H.b_pos.ne']
    ring
  linarith

/-- Theorem 3.1: sufficient condition `\eqref{thm.minimax.eq.1}` for
minimaxity of the (generalized) Bayes estimator `\hat{\beta}(y)` under quadratic loss (note that
`-p/2 \le a`, `0 < b < 1`, and `\eqref{thm.minimax.eq.1}` automatically imply `a < p/2 - 2`). -/
theorem minimax_of_regularPriorAssumptions {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (hsuff : 0 ≤ 3 * (p : ℝ) / 2 + a - ((p : ℝ) + 2 * a + 2 + 2 * maxExcessH h) / b +
      min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1)) :
    IsMinimaxGaussianMean p (bayesEstimator p a b h) :=
  isMinimaxGaussianMean_bayesEstimator_of_sure_nonneg H hfin fun y ↦
    hsuff.trans (sureDelta_ge_of_regularPriorAssumptions H hh1 hfin ha_low
      (‖y‖ ^ 2 / 2) (by positivity))

/-- When `H(\kappa)` is monotone non-increasing on `[0, 1]`, `H_1(\kappa) = H(\kappa)` for all
`\kappa \in [0, 1]` (`\eqref{cor.1}`). -/
theorem runningInfH_eq_logDerivRatio_of_antitone {h : ℝ → ℝ}
    (hH_anti : AntitoneOn (logDerivRatio h) (Set.Icc 0 1))
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    runningInfH h κ = logDerivRatio h κ := by
  rw [runningInfH_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨logDerivRatio h κ, ?_⟩ ⟨κ, ⟨hκ.1, le_rfl⟩, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hH_anti ⟨ht.1, ht.2.trans hκ.2⟩ hκ ht.2
  · refine le_csInf ⟨logDerivRatio h κ, ⟨κ, ⟨hκ.1, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hH_anti ⟨ht.1, ht.2.trans hκ.2⟩ hκ ht.2

/-- When `H(\kappa)` is monotone non-increasing on `[0, 1]`, `\max_{[0, 1]} H_2 = 0`
(`\eqref{cor.1}`). -/
theorem maxExcessH_eq_zero_of_antitone {h : ℝ → ℝ}
    (hH_anti : AntitoneOn (logDerivRatio h) (Set.Icc 0 1)) :
    maxExcessH h = 0 := by
  rw [maxExcessH_def]
  have himg : excessH h '' Set.Icc 0 1 = {0} := by
    ext y
    constructor
    · rintro ⟨κ, hκ, rfl⟩
      rw [excessH_apply, runningInfH_eq_logDerivRatio_of_antitone hH_anti hκ, sub_self,
        Set.mem_singleton_iff]
    · rintro rfl
      exact ⟨0, left_mem_Icc.mpr zero_le_one, excessH_zero h⟩
  rw [himg, csSup_singleton]

/-- When `H(\kappa)` is monotone non-decreasing on `[0, 1]`, `H_1(\kappa) = 0` for all
`\kappa \in [0, 1]` (`\eqref{cor.2}`). -/
theorem runningInfH_eq_zero_of_monotone {h : ℝ → ℝ}
    (hH_mono : MonotoneOn (logDerivRatio h) (Set.Icc 0 1))
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    runningInfH h κ = 0 := by
  rw [runningInfH_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨0, ⟨le_rfl, hκ.1⟩, logDerivRatio_zero h⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [← logDerivRatio_zero h]
    exact hH_mono (left_mem_Icc.mpr zero_le_one) ⟨ht.1, ht.2.trans hκ.2⟩ ht.1
  · refine le_csInf ⟨0, ⟨0, ⟨le_rfl, hκ.1⟩, logDerivRatio_zero h⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [← logDerivRatio_zero h]
    exact hH_mono (left_mem_Icc.mpr zero_le_one) ⟨ht.1, ht.2.trans hκ.2⟩ ht.1

/-- When `H(\kappa)` is monotone non-decreasing on `[0, 1]`, `\max_{[0, 1]} H_2 = H(1)`
(`\eqref{cor.2}`). -/
theorem maxExcessH_eq_logDerivRatio_one_of_monotone {h : ℝ → ℝ}
    (hH_mono : MonotoneOn (logDerivRatio h) (Set.Icc 0 1)) :
    maxExcessH h = logDerivRatio h 1 := by
  rw [maxExcessH_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨excessH h 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [excessH_apply, runningInfH_eq_zero_of_monotone hH_mono hκ, sub_zero]
    exact hH_mono hκ (right_mem_Icc.mpr zero_le_one) hκ.2
  · refine le_csSup ⟨logDerivRatio h 1, ?_⟩ ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    · rintro _ ⟨κ, hκ, rfl⟩
      rw [excessH_apply, runningInfH_eq_zero_of_monotone hH_mono hκ, sub_zero]
      exact hH_mono hκ (right_mem_Icc.mpr zero_le_one) hκ.2
    · rw [excessH_apply, runningInfH_eq_zero_of_monotone hH_mono (right_mem_Icc.mpr zero_le_one),
        sub_zero]

/-- Corollary 3.1, Part 1: minimaxity when `H(\kappa)` is monotone
non-increasing on `[0, 1]`, `-(p/2 + a + 2) \le H(1)`, and
`(p + 2a + 2)/(3p/2 + a) \le b < 1`. -/
theorem minimax_of_antitone_logDerivRatio {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (ha_high : a < (p : ℝ) / 2 - 2)
    (hH_anti : AntitoneOn (logDerivRatio h) (Set.Icc 0 1))
    (hH1 : -((p : ℝ) / 2 + a + 2) ≤ logDerivRatio h 1)
    (hb_low : ((p : ℝ) + 2 * a + 2) / (3 * (p : ℝ) / 2 + a) ≤ b) :
    IsMinimaxGaussianMean p (bayesEstimator p a b h) := by
  have h3pa_pos : 0 < 3 * (p : ℝ) / 2 + a := by linarith [ha_low, ha_high]
  have hinf1 := runningInfH_eq_logDerivRatio_of_antitone hH_anti (right_mem_Icc.mpr zero_le_one)
  have hmin0 : min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) = 0 := min_eq_left (by linarith)
  have hmax0 : maxExcessH h = 0 := maxExcessH_eq_zero_of_antitone hH_anti
  have hb_mul : (p : ℝ) + 2 * a + 2 ≤ b * (3 * (p : ℝ) / 2 + a) :=
    (div_le_iff₀ h3pa_pos).mp hb_low
  have hdiv_le : ((p : ℝ) + 2 * a + 2) / b ≤ 3 * (p : ℝ) / 2 + a := by
    rw [div_le_iff₀ H.b_pos]
    linarith
  refine minimax_of_regularPriorAssumptions H hh1 hfin ha_low ?_
  rw [hmin0, hmax0]
  simp only [mul_zero, add_zero]
  linarith

/-- Corollary 3.1, Part 2: minimaxity when `H(\kappa)` is monotone
non-decreasing on `[0, 1]` and `(p + 2a + 2 + 2H(1))/(3p/2 + a) \le b < 1` (which
automatically implies `H(1) < (p/2 - a - 2)/2`). -/
theorem minimax_of_monotone_logDerivRatio {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hh1 : DifferentiableAt ℝ h 1)
    (hfin : MarginalFiniteCond p a h) (ha_low : -(p : ℝ) / 2 ≤ a)
    (ha_high : a < (p : ℝ) / 2 - 2)
    (hH_mono : MonotoneOn (logDerivRatio h) (Set.Icc 0 1))
    (hb_low : ((p : ℝ) + 2 * a + 2 + 2 * logDerivRatio h 1) / (3 * (p : ℝ) / 2 + a) ≤ b) :
    IsMinimaxGaussianMean p (bayesEstimator p a b h) := by
  have h3pa_pos : 0 < 3 * (p : ℝ) / 2 + a := by linarith [ha_low, ha_high]
  have hinf1 := runningInfH_eq_zero_of_monotone hH_mono (right_mem_Icc.mpr zero_le_one)
  have hmin0 : min 0 ((p : ℝ) / 2 + a + 2 + runningInfH h 1) = 0 := by
    rw [hinf1, add_zero]
    exact min_eq_left (by linarith [ha_low])
  have hmax1 : maxExcessH h = logDerivRatio h 1 :=
    maxExcessH_eq_logDerivRatio_one_of_monotone hH_mono
  have hb_mul : (p : ℝ) + 2 * a + 2 + 2 * logDerivRatio h 1 ≤ b * (3 * (p : ℝ) / 2 + a) :=
    (div_le_iff₀ h3pa_pos).mp hb_low
  have hdiv_le : ((p : ℝ) + 2 * a + 2 + 2 * logDerivRatio h 1) / b ≤ 3 * (p : ℝ) / 2 + a := by
    rw [div_le_iff₀ H.b_pos]
    linarith
  refine minimax_of_regularPriorAssumptions H hh1 hfin ha_low ?_
  rw [hmin0, hmax1]
  linarith

end Papers.arxiv_2308_09339
