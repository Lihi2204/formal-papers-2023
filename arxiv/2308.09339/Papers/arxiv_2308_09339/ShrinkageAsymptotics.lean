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
public import Papers.arxiv_2308_09339.Minimaxity

import PaperLib.Analysis.Asymptotics.LaplaceAbelian
import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shrinkage Factor Asymptotics and Non-Monotonicity

Large-norm asymptotics and non-monotonicity of the Bayes shrinkage factor `\phi(\|y\|^2)` from
Section 3 of Maruyama and Matsuda (`arXiv:2308.09339v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09339.tendsto_shrinkageFactor_atTop`:
  `\lim_{s \to \infty} \phi(s) = p + 2a` (Lemma 3.2, Part 1).
- `Papers.arxiv_2308_09339.tendsto_shrinkageFactor_norm_sq`:
  Euclidean-norm form `\lim_{\|y\|^2 \to \infty} \phi(\|y\|^2) = p + 2a`.
- `Papers.arxiv_2308_09339.not_monotone_shrinkageFactor_of_liminf_pos`:
  under `1 - b + \liminf_{\kappa \to 0^+} h'(\kappa)/h(\kappa) > 0`, `\phi(s)` approaches
  `p + 2a` from above (`\liminf_{s \to \infty} s(\phi(s) - (p + 2a)) > 0`) and is neither
  monotone non-decreasing nor monotone non-increasing on `(0, \infty)` (Lemma 3.2, Part 2).
- `Papers.arxiv_2308_09339.not_monotone_shrinkageFactor_of_monotone_logDerivRatio`:
  non-monotonicity of `\phi` whenever `H(\kappa) = \kappa h'(\kappa)/h(\kappa)` is monotone
  non-decreasing on `[0, 1]`.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Section 3,
  `\eqref{phi}`, Lemma 3.2 (`\label{lem.non.monotonicity}`,
  `\eqref{b.h}`), and the monotone-`H` corollary remark (lines 702--712).

## Formalization Notes

None for the results in this file.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2308_09339

/-! ### Truncated slowly varying modifier and integral helpers -/

private def truncH (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  if κ ∈ Set.Ioc (0 : ℝ) 1 then h κ else 0

private theorem truncH_eq_of_mem_Ioc {h : ℝ → ℝ} {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    truncH h κ = h κ :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hκ hnot

private theorem truncH_pos {a b : ℝ} {h : ℝ → ℝ} (H : RegularPriorAssumptions a b h)
    {κ : ℝ} (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    0 < truncH h κ := by
  rw [truncH_eq_of_mem_Ioc hκ]
  exact H.h_pos hκ

private theorem measurable_truncH {a b : ℝ} {h : ℝ → ℝ} (H : RegularPriorAssumptions a b h) :
    Measurable (truncH h) := by
  change Measurable ((Set.Ioc (0 : ℝ) 1).piecewise h 0)
  exact H.contDiffOn.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioc

private theorem isSlowlyVaryingAtZero_truncH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    Asymptotics.IsSlowlyVaryingAtZero (truncH h) := by
  refine Asymptotics.isSlowlyVaryingAtZero_of_tendsto_mul_deriv_div
    (u₀ := 1 / 2) (by norm_num) (fun κ hκ ↦ truncH_pos H ⟨hκ.1, by linarith [hκ.2]⟩) ?_ ?_
  · intro κ hκ
    have hκ_ioo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ.1, by linarith [hκ.2]⟩
    have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 κ := isOpen_Ioo.mem_nhds hκ_ioo
    have hdiff_h : DifferentiableAt ℝ h κ :=
      (H.contDiffOn.differentiableOn one_ne_zero κ
        (Set.Ioo_subset_Ioc_self hκ_ioo)).differentiableAt
        (Filter.mem_of_superset hnhds Set.Ioo_subset_Ioc_self)
    have heq : truncH h =ᶠ[𝓝 κ] h :=
      Filter.eventually_of_mem hnhds fun x hx ↦ truncH_eq_of_mem_Ioc (Set.Ioo_subset_Ioc_self hx)
    exact (hdiff_h.congr_of_eventuallyEq heq).differentiableWithinAt
  · refine H.tendsto_logDerivRatio.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
    have heq : truncH h =ᶠ[𝓝 κ] h :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hκ) fun x hx ↦
        truncH_eq_of_mem_Ioc (Set.Ioo_subset_Ioc_self hx)
    rw [truncH_eq_of_mem_Ioc (Set.Ioo_subset_Ioc_self hκ), heq.deriv_eq]

private def denInt (α b : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ κ in (0 : ℝ)..1, Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ

private theorem denInt_eq_truncH (α b : ℝ) (h : ℝ → ℝ) (w : ℝ) :
    denInt α b h w =
      ∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * Real.exp (-κ * w) * (1 - κ) ^ (b - 1) * truncH h κ := by
  rw [denInt, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun κ hκ ↦ by
    rw [truncH_eq_of_mem_Ioc hκ]
    ring

private theorem shrinkageFactor_eq_two_mul {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) :
    shrinkageFactor p a b h s =
      2 * ((s / 2) * denInt ((p : ℝ) / 2 + a + 1) b h (s / 2) /
        denInt ((p : ℝ) / 2 + a) b h (s / 2)) := by
  rw [shrinkageFactor_of_pos p a b h hs]
  simp only [denInt, add_sub_cancel_right]
  ring

private theorem marginalFiniteCond_alpha {p : ℕ} {a : ℝ} {h : ℝ → ℝ}
    (hfin : MarginalFiniteCond p a h) :
    0 < (p : ℝ) / 2 + a ∨
      ((p : ℝ) / 2 + a = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) := by
  rcases hfin with hgt | ⟨heq, hint⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, hint⟩

private theorem integrableOn_abs_truncH {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < α) :
    IntegrableOn (fun κ ↦ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * |truncH h κ|) (Set.Ioo 0 1) := by
  refine (integrableOn_rpow_sub_mul_h H (Or.inl hα)).congr_fun (fun κ hκ ↦ ?_) measurableSet_Ioo
  have hκ_ioc := Set.Ioo_subset_Ioc_self hκ
  rw [truncH_eq_of_mem_Ioc hκ_ioc, abs_of_pos (H.h_pos hκ_ioc)]

private theorem integrableOn_exp_rpow_sub_mul_h {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn (fun κ ↦ Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (Set.Ioo 0 1) := by
  have haesm : AEStronglyMeasurable
      (fun κ ↦ Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      (volume.restrict (Set.Ioo 0 1)) := by
    have h0 : ContinuousOn (fun κ : ℝ ↦ Real.exp (-κ * w)) (Set.Ioo 0 1) :=
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ (α - 1)) (Set.Ioo 0 1) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx.1)
    have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (Set.Ioo 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun x hx ↦
        Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2))
    exact (((h0.mul h1).mul h2).mul
      (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self)).aestronglyMeasurable
      measurableSet_Ioo
  refine (integrableOn_rpow_sub_mul_h H hα).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hexp_le : Real.exp (-κ * w) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ.1])
  have hbase_nn : 0 ≤ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
  have hrew : Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ =
      Real.exp (-κ * w) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
  rw [hrew, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hbase_nn)]
  calc
    Real.exp (-κ * w) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
      ≤ 1 * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) := by gcongr
    _ = κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ := one_mul _

private theorem intervalIntegrable_exp_rpow_sub_mul_h {a b α : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable
      (fun κ ↦ Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_exp_rpow_sub_mul_h H hα hw)

private theorem denInt_pos {a b α : ℝ} {h : ℝ → ℝ} (H : RegularPriorAssumptions a b h)
    (hα : 0 < α ∨ (α = 0 ∧ IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)))
    {w : ℝ} (hw : 0 ≤ w) :
    0 < denInt α b h w := by
  have hbase_pos := integral_rpow_sub_mul_h_pos H hα
  have h0 := (integrableOn_rpow_sub_mul_h H hα).const_mul (Real.exp (-w))
  have hw_int := integrableOn_exp_rpow_sub_mul_h H hα hw
  have hle : Real.exp (-w) * ∫ κ in (0 : ℝ)..1, κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ ≤
      denInt α b h w := by
    rw [denInt, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_mono_on h0 hw_int measurableSet_Ioo fun κ hκ ↦ ?_
    have hexp : Real.exp (-w) ≤ Real.exp (-κ * w) := Real.exp_le_exp.mpr (by nlinarith [hκ.2])
    have hfac : 0 ≤ κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
    calc
      Real.exp (-w) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)
        ≤ Real.exp (-κ * w) * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) :=
          mul_le_mul_of_nonneg_right hexp hfac
      _ = Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ := by ring
  exact (mul_pos (Real.exp_pos _) hbase_pos).trans_le hle

private theorem denInt_succ_le {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    {w : ℝ} (hw : 0 ≤ w) :
    denInt ((p : ℝ) / 2 + a + 1) b h w ≤ denInt ((p : ℝ) / 2 + a) b h w := by
  have hα := marginalFiniteCond_alpha hfin
  have hα1 : 0 < (p : ℝ) / 2 + a + 1 := by rcases hα with hgt | ⟨heq, _⟩ <;> linarith
  have h1 := integrableOn_exp_rpow_sub_mul_h H (Or.inl hα1) hw
  have h0 := integrableOn_exp_rpow_sub_mul_h H hα hw
  rw [denInt, denInt, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on h1 h0 measurableSet_Ioo fun κ hκ ↦ ?_
  have hpow : κ ^ ((p : ℝ) / 2 + a + 1 - 1) ≤ κ ^ ((p : ℝ) / 2 + a - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hκ.1 hκ.2.le (by linarith)
  have hfac : 0 ≤ Real.exp (-κ * w) * ((1 - κ) ^ (b - 1) * h κ) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)
      (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le)
  calc
    Real.exp (-κ * w) * κ ^ ((p : ℝ) / 2 + a + 1 - 1) * (1 - κ) ^ (b - 1) * h κ
      = (Real.exp (-κ * w) * ((1 - κ) ^ (b - 1) * h κ)) * κ ^ ((p : ℝ) / 2 + a + 1 - 1) := by ring
    _ ≤ (Real.exp (-κ * w) * ((1 - κ) ^ (b - 1) * h κ)) * κ ^ ((p : ℝ) / 2 + a - 1) :=
        mul_le_mul_of_nonneg_left hpow hfac
    _ = Real.exp (-κ * w) * κ ^ ((p : ℝ) / 2 + a - 1) * (1 - κ) ^ (b - 1) * h κ := by ring

private theorem shrinkageFactor_pos_and_le {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    {s : ℝ} (hs : 0 < s) :
    0 < shrinkageFactor p a b h s ∧ shrinkageFactor p a b h s ≤ s := by
  have hα := marginalFiniteCond_alpha hfin
  have hα1 : 0 < (p : ℝ) / 2 + a + 1 := by rcases hα with hgt | ⟨heq, _⟩ <;> linarith
  have hnum_pos : 0 < denInt ((p : ℝ) / 2 + a + 1) b h (s / 2) :=
    denInt_pos H (Or.inl hα1) (half_pos hs).le
  have hden_pos : 0 < denInt ((p : ℝ) / 2 + a) b h (s / 2) :=
    denInt_pos H hα (half_pos hs).le
  have hratio : denInt ((p : ℝ) / 2 + a + 1) b h (s / 2) /
      denInt ((p : ℝ) / 2 + a) b h (s / 2) ≤ 1 :=
    (div_le_one hden_pos).mpr (denInt_succ_le H hfin (half_pos hs).le)
  rw [shrinkageFactor_eq_two_mul hs]
  refine ⟨mul_pos two_pos (div_pos (mul_pos (half_pos hs) hnum_pos) hden_pos), ?_⟩
  calc
    2 * ((s / 2) * denInt ((p : ℝ) / 2 + a + 1) b h (s / 2) /
        denInt ((p : ℝ) / 2 + a) b h (s / 2))
      = s * (denInt ((p : ℝ) / 2 + a + 1) b h (s / 2) /
          denInt ((p : ℝ) / 2 + a) b h (s / 2)) := by ring
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left hratio hs.le
    _ = s := mul_one s

private theorem tendsto_rpow_mul_exp_neg_div_truncH {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Tendsto (fun w : ℝ ↦ w ^ r * Real.exp (-c * w) / truncH h w⁻¹) atTop (𝓝 0) := by
  have hL_top : Asymptotics.IsSlowlyVarying (fun x ↦ truncH h x⁻¹) :=
    Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp (isSlowlyVaryingAtZero_truncH H)
  have hpot := hL_top.tendsto_rpow_mul_atTop ((measurable_truncH H).comp measurable_inv) zero_lt_one
  have h_inv_le : ∀ᶠ w in atTop, 0 < truncH h w⁻¹ ∧ (truncH h w⁻¹)⁻¹ ≤ w := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hpot.eventually_ge_atTop 1] with w hw1 hmul
    have hh_pos : 0 < truncH h w⁻¹ :=
      truncH_pos H ⟨inv_pos.mpr (zero_lt_one.trans_le hw1), inv_le_one_of_one_le₀ hw1⟩
    rw [Real.rpow_one] at hmul
    exact ⟨hh_pos, by rw [inv_eq_one_div, div_le_iff₀ hh_pos]; exact hmul⟩
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r + 1) c hc)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h_inv_le] with w hw ⟨hh_pos, _⟩
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_pos _).le) hh_pos.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ), h_inv_le] with w hw ⟨_, hle⟩
    have hnn : 0 ≤ w ^ r * Real.exp (-c * w) :=
      mul_nonneg (Real.rpow_nonneg hw.le _) (Real.exp_pos _).le
    calc
      w ^ r * Real.exp (-c * w) / truncH h w⁻¹
        = (w ^ r * Real.exp (-c * w)) * (truncH h w⁻¹)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (w ^ r * Real.exp (-c * w)) * w := mul_le_mul_of_nonneg_left hle hnn
      _ = (w ^ r * w) * Real.exp (-c * w) := by ring
      _ = w ^ (r + 1) * Real.exp (-c * w) := by rw [Real.rpow_add_one hw.ne']

private theorem tendsto_const_mul_exp_div_scale {a b α c : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hc : 0 < c) (C r : ℝ) :
    Tendsto (fun w : ℝ ↦ C * (w ^ r * Real.exp (-c * w)) / (w ^ (-(α + 1)) * truncH h w⁻¹))
      atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_div_truncH H hc (α + 1 + r)).const_mul C
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [Real.rpow_add hw, Real.rpow_neg hw.le, div_mul_eq_div_div, div_inv_eq_mul]
  ring

private theorem tendsto_denInt_div_truncH_atTop_of_zero {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hint : IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) :
    Tendsto (fun w ↦ denInt 0 b h w / truncH h w⁻¹) atTop atTop := by
  have hL_top : Asymptotics.IsSlowlyVarying (fun x ↦ truncH h x⁻¹) :=
    Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp (isSlowlyVaryingAtZero_truncH H)
  have hmeas : Measurable (fun x : ℝ ↦ truncH h x⁻¹) := (measurable_truncH H).comp measurable_inv
  rw [tendsto_atTop]
  intro C
  set M : ℝ := max 2 (Real.exp (2 * Real.exp 1 * max C 0))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1 : 1 < M := by linarith
  have hM_pos : 0 < M := by linarith
  have hC_le : C ≤ (Real.exp (-1) / 2) * Real.log M := by
    have hlog_ge : 2 * Real.exp 1 * max C 0 ≤ Real.log M := by
      rw [← Real.log_exp (2 * Real.exp 1 * max C 0)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hstep : (Real.exp (-1) / 2) * (2 * Real.exp 1 * max C 0) ≤
        (Real.exp (-1) / 2) * Real.log M := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hcalc : (Real.exp (-1) / 2) * (2 * Real.exp 1 * max C 0) = max C 0 := by
      calc
        (Real.exp (-1) / 2) * (2 * Real.exp 1 * max C 0)
          = (Real.exp (-1) * Real.exp 1) * max C 0 := by ring
        _ = max C 0 := by rw [hexp_mul, one_mul]
    rw [hcalc] at hstep
    exact (le_max_left C 0).trans hstep
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hL_top.tendstoUniformlyOn_div hmeas (a := 1) (b := M) zero_lt_one) (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hunif] with w hw2 hwu
  have hw_pos : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hhw_pos : 0 < truncH h w⁻¹ :=
    truncH_pos H ⟨inv_pos.mpr hw_pos, inv_le_one_of_one_le₀ hw1⟩
  have ha_pos : 0 < 1 / (M * w) := by positivity
  have hab : 1 / (M * w) ≤ 1 / w :=
    one_div_le_one_div_of_le hw_pos (le_mul_of_one_le_left hw_pos.le hM1.le)
  have hb_lt1 : 1 / w < 1 := (one_div_le_one_div_of_le (by norm_num) hw2).trans_lt (by norm_num)
  have hint_full := integrableOn_exp_rpow_sub_mul_h H (Or.inr ⟨rfl, hint⟩) hw_pos.le
  let g : ℝ → ℝ := fun κ ↦ Real.exp (-κ * w) * κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ
  have hsub_le : (∫ κ in (1 / (M * w))..(1 / w), g κ) ≤ denInt 0 b h w := by
    rw [denInt, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
    conv_rhs => rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall fun κ hκ ↦
      ⟨ha_pos.trans hκ.1, hκ.2.trans_lt hb_lt1⟩)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    exact (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hκ.1 _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hκ.2) _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ))).le
  have hcont_h : ContinuousOn (fun κ : ℝ ↦ κ⁻¹ * truncH h κ) (Set.Icc (1 / (M * w)) (1 / w)) := by
    have hsub_ioc : Set.Icc (1 / (M * w)) (1 / w) ⊆ Set.Ioc 0 1 := fun κ hκ ↦
      ⟨ha_pos.trans_le hκ.1, hκ.2.trans hb_lt1.le⟩
    exact (continuousOn_id.inv₀ fun x (hx : x ∈ Set.Icc (1 / (M * w)) (1 / w)) ↦
      (ha_pos.trans_le hx.1).ne').mul ((H.contDiffOn.continuousOn.mono hsub_ioc).congr fun κ hκ ↦
        truncH_eq_of_mem_Ioc (hsub_ioc hκ))
  have hlow_int : Real.exp (-1) * ∫ κ in (1 / (M * w))..(1 / w), κ⁻¹ * truncH h κ ≤
      ∫ κ in (1 / (M * w))..(1 / w), g κ := by
    rw [← intervalIntegral.integral_const_mul]
    have hint_g_sub : IntervalIntegrable g volume (1 / (M * w)) (1 / w) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_full |>.mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc ha_pos.le hb_lt1.le)
    refine intervalIntegral.integral_mono_on hab
      ((continuousOn_const.mul hcont_h).intervalIntegrable_of_Icc hab) hint_g_sub fun κ hκ ↦ ?_
    have hκ_pos : 0 < κ := ha_pos.trans_le hκ.1
    have hκ_lt1 : κ < 1 := hκ.2.trans_lt hb_lt1
    have hκ_ioc : κ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hκ_pos, hκ_lt1.le⟩
    have hexp : Real.exp (-1) ≤ Real.exp (-κ * w) := Real.exp_le_exp.mpr (by
      have hκw : κ * w ≤ 1 :=
        (mul_le_mul_of_nonneg_right hκ.2 hw_pos.le).trans_eq (one_div_mul_cancel hw_pos.ne')
      linarith)
    have hb_ge1 : 1 ≤ (1 - κ) ^ (b - 1) :=
      (Real.one_rpow (b - 1)).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hκ_lt1) (by linarith) (by linarith [H.b_lt_one]))
    have hh_pos : 0 < truncH h κ := truncH_pos H hκ_ioc
    dsimp only [g]
    rw [zero_sub, Real.rpow_neg_one, ← truncH_eq_of_mem_Ioc (h := h) hκ_ioc]
    calc
      Real.exp (-1) * (κ⁻¹ * truncH h κ)
        ≤ Real.exp (-κ * w) * (κ⁻¹ * truncH h κ) := by gcongr
      _ = (Real.exp (-κ * w) * κ⁻¹ * truncH h κ) * 1 := by ring
      _ ≤ (Real.exp (-κ * w) * κ⁻¹ * truncH h κ) * (1 - κ) ^ (b - 1) := by gcongr
      _ = Real.exp (-κ * w) * κ⁻¹ * (1 - κ) ^ (b - 1) * truncH h κ := by ring
  have hcov : (∫ κ in (1 / (M * w))..(1 / w), κ⁻¹ * truncH h κ) =
      ∫ u in (1 / M)..1, u⁻¹ * truncH h (u * w⁻¹) := by
    have hcomp := intervalIntegral.integral_comp_mul_right (fun κ ↦ κ⁻¹ * truncH h κ)
      (inv_ne_zero hw_pos.ne') (a := 1 / M) (b := 1)
    rw [show (1 / M) * w⁻¹ = 1 / (M * w) by ring,
      show (1 : ℝ) * w⁻¹ = 1 / w by rw [one_mul, one_div], inv_inv, smul_eq_mul] at hcomp
    have hrew : (∫ u in (1 / M)..1, u⁻¹ * truncH h (u * w⁻¹)) =
        w⁻¹ * ∫ u in (1 / M)..1, (u * w⁻¹)⁻¹ * truncH h (u * w⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      · rw [mul_inv_rev]; field_simp [hu0, hw_pos.ne']
    rw [hrew, hcomp, inv_mul_cancel_left₀ hw_pos.ne']
  have h1M_le : 1 / M ≤ 1 := (div_le_one hM_pos).mpr hM1.le
  have h1M_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u⁻¹ * (truncH h (u * w⁻¹) / truncH h w⁻¹))
      volume (1 / M) 1 := by
    rw [show (fun u : ℝ ↦ u⁻¹ * (truncH h (u * w⁻¹) / truncH h w⁻¹)) =
        fun u ↦ (truncH h w⁻¹)⁻¹ * (u⁻¹ * truncH h (u * w⁻¹)) by ext u; ring]
    have hcont_u : ContinuousOn (fun u : ℝ ↦ u⁻¹ * truncH h (u * w⁻¹)) (Set.Icc (1 / M) 1) := by
      refine (continuousOn_id.inv₀ fun u (hu : u ∈ Set.Icc (1 / M) 1) ↦
        (h1M_pos.trans_le hu.1).ne').mul ?_
      have hmap : Set.MapsTo (fun u : ℝ ↦ u * w⁻¹) (Set.Icc (1 / M) 1) (Set.Ioc 0 1) := fun u hu ↦
        ⟨mul_pos (h1M_pos.trans_le hu.1) (inv_pos.mpr hw_pos),
          (mul_le_of_le_one_left (inv_nonneg.mpr hw_pos.le) hu.2).trans (inv_le_one_of_one_le₀ hw1)⟩
      exact (H.contDiffOn.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        hmap).congr fun u hu ↦ truncH_eq_of_mem_Ioc (hmap hu)
    exact (hcont_u.intervalIntegrable_of_Icc h1M_le).const_mul _
  have hlow_u : (1 / 2 : ℝ) * Real.log M ≤
      (∫ u in (1 / M)..1, u⁻¹ * truncH h (u * w⁻¹)) / truncH h w⁻¹ := by
    have hdiv_eq : (∫ u in (1 / M)..1, u⁻¹ * truncH h (u * w⁻¹)) / truncH h w⁻¹ =
        ∫ u in (1 / M)..1, u⁻¹ * (truncH h (u * w⁻¹) / truncH h w⁻¹) := by
      rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hlog_eq : (1 / 2 : ℝ) * Real.log M = ∫ u in (1 / M)..1, (1 / 2 : ℝ) * u⁻¹ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1M_pos zero_lt_one,
        one_div_div, div_one]
    have hint_half : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * u⁻¹) volume (1 / M) 1 :=
      (continuousOn_const.mul (continuousOn_id.inv₀ fun u (hu : u ∈ Set.Icc (1 / M) 1) ↦
        (h1M_pos.trans_le hu.1).ne')).intervalIntegrable_of_Icc h1M_le
    rw [hdiv_eq, hlog_eq]
    refine intervalIntegral.integral_mono_on h1M_le hint_half hint_u fun u hu ↦ ?_
    have hu_pos : 0 < u := h1M_pos.trans_le hu.1
    have hdist := hwu u⁻¹ ⟨one_le_inv₀ hu_pos |>.mpr hu.2,
      (inv_le_comm₀ hu_pos hM_pos).mpr (by simpa [one_div] using hu.1)⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hratio_ge : 1 / 2 ≤ truncH h (u * w⁻¹) / truncH h w⁻¹ := by
      have heq : truncH h (u⁻¹ * w)⁻¹ / truncH h w⁻¹ = truncH h (u * w⁻¹) / truncH h w⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm w⁻¹ u]
      rw [← heq]
      linarith [hdist.1]
    rw [mul_comm (1 / 2 : ℝ) u⁻¹]
    exact mul_le_mul_of_nonneg_left hratio_ge (inv_nonneg.mpr hu_pos.le)
  calc
    C ≤ (Real.exp (-1) / 2) * Real.log M := hC_le
    _ = Real.exp (-1) * ((1 / 2 : ℝ) * Real.log M) := by ring
    _ ≤ Real.exp (-1) * ((∫ u in (1 / M)..1, u⁻¹ * truncH h (u * w⁻¹)) / truncH h w⁻¹) :=
        mul_le_mul_of_nonneg_left hlow_u (Real.exp_pos _).le
    _ = (Real.exp (-1) * ∫ κ in (1 / (M * w))..(1 / w), κ⁻¹ * truncH h κ) / truncH h w⁻¹ := by
        rw [hcov]; ring
    _ ≤ (∫ κ in (1 / (M * w))..(1 / w), g κ) / truncH h w⁻¹ :=
        div_le_div_of_nonneg_right hlow_int hhw_pos.le
    _ ≤ denInt 0 b h w / truncH h w⁻¹ := div_le_div_of_nonneg_right hsub_le hhw_pos.le

private theorem tendsto_one_mul_denInt_one {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    Tendsto (fun w ↦ w * denInt 1 b h w / truncH h w⁻¹) atTop (𝓝 1) := by
  have hlim := (isSlowlyVaryingAtZero_truncH H).tendsto_integral_rpow_exp_mul
    zero_lt_one (measurable_truncH H) (integrableOn_abs_truncH H zero_lt_one)
  rw [Real.Gamma_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [denInt_eq_truncH, Real.rpow_neg_one, mul_comm (w⁻¹), ← div_div, div_inv_eq_mul]
  ring

/-! ### Lemma 3.2, Part 1 (`\label{lem.non.monotonicity}` item 1) -/

/-- Lemma 3.2, Part 1: as `s \to \infty`, the shrinkage factor
`\phi(s)` converges to `p + 2a`. -/
theorem tendsto_shrinkageFactor_atTop {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    Tendsto (shrinkageFactor p a b h) atTop (𝓝 ((p : ℝ) + 2 * a)) := by
  have hhalf : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  rcases marginalFiniteCond_alpha hfin with hα | ⟨hα0, hint⟩
  · set α : ℝ := (p : ℝ) / 2 + a
    have hratio := (isSlowlyVaryingAtZero_truncH H).tendsto_ratio_rpow_exp_mul hα
      (measurable_truncH H) (integrableOn_abs_truncH H hα)
    have hscaled : Tendsto (fun w ↦ 2 * (w * denInt (α + 1) b h w / denInt α b h w))
        atTop (𝓝 (2 * α)) := by
      refine (hratio.const_mul 2).congr fun w ↦ ?_
      rw [denInt_eq_truncH (α + 1), denInt_eq_truncH α, add_sub_cancel_right]
    have hcomp := hscaled.comp hhalf
    rw [show 2 * α = (p : ℝ) + 2 * a by dsimp only [α]; ring] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (shrinkageFactor_eq_two_mul hs).symm
  · have hquot : Tendsto (fun w ↦ 2 * (w * denInt 1 b h w / denInt 0 b h w)) atTop (𝓝 0) := by
      have hmul := ((tendsto_one_mul_denInt_one H).div_atTop
        (tendsto_denInt_div_truncH_atTop_of_zero H hint)).const_mul 2
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      have hh_ne : truncH h w⁻¹ ≠ 0 :=
        (truncH_pos H ⟨inv_pos.mpr (zero_lt_one.trans_le hw), inv_le_one_of_one_le₀ hw⟩).ne'
      field_simp [hh_ne]
    have hcomp := hquot.comp hhalf
    rw [show (p : ℝ) + 2 * a = 0 by linarith]
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_apply]
    rw [shrinkageFactor_eq_two_mul hs, hα0, zero_add]

/-- Euclidean-norm formulation of Lemma 3.2, Part 1: `\lim_{\|y\|^2 \to \infty} \phi(\|y\|^2) =
p + 2a`. -/
theorem tendsto_shrinkageFactor_norm_sq {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin p) ↦ shrinkageFactor p a b h (‖y‖ ^ 2))
      (comap (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2) atTop) (𝓝 ((p : ℝ) + 2 * a)) :=
  (tendsto_shrinkageFactor_atTop H hfin).comp tendsto_comap

/-! ### Lemma 3.2, Part 2 (`\label{lem.non.monotonicity2}`, `\eqref{b.h}`) -/

private theorem exists_lower_bound_logDeriv_of_liminf_pos {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h)
    (hlim : (0 : EReal) < ((1 - b : ℝ) : EReal) +
      liminf (fun κ ↦ ((deriv h κ / h κ : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) :
    ∃ κ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ ε > 0,
      ∀ κ ∈ Set.Ioc (0 : ℝ) κ₀,
        ε ≤ (1 - b) / (1 - κ) + deriv h κ / h κ ∧ |κ * deriv h κ / h κ| < 1 := by
  have h_exists : ∀ L : EReal, (0 : EReal) < ((1 - b : ℝ) : EReal) + L →
      ∃ m : ℝ, b - 1 < m ∧ (m : EReal) < L := by
    intro L hL
    induction L using EReal.rec with
    | bot => exfalso; rw [EReal.add_bot] at hL; exact not_lt_bot hL
    | coe r =>
        have hlt : (0 : ℝ) < (1 - b) + r := by
          rw [← EReal.coe_lt_coe_iff, EReal.coe_add, EReal.coe_zero]; exact hL
        exact ⟨(b - 1 + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨b, by linarith, EReal.coe_lt_top b⟩
  obtain ⟨m, hm_gt, hm_lt⟩ := h_exists _ hlim
  have hev_m : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0), m < deriv h κ / h κ :=
    (eventually_lt_of_lt_liminf hm_lt).mono fun _ hκ ↦ EReal.coe_lt_coe_iff.mp hκ
  have hev_H : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |κ * deriv h κ / h κ| < 1 := by
    filter_upwards [H.tendsto_logDerivRatio.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with
      κ hκ
    rwa [Real.dist_eq, sub_zero] at hκ
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hev_m.and hev_H))
  set κ₀ : ℝ := min (1 / 4) (δ / 2)
  have hκ₀_half : κ₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨κ₀, ⟨lt_min (by norm_num) (half_pos hδ_pos), hκ₀_half⟩, (1 - b) + m, by linarith,
    fun κ hκ ↦ ?_⟩
  have hκ_dist : dist κ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hκ.1]
    exact hκ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  obtain ⟨hmκ, hHκ⟩ := hδ hκ_dist hκ.1
  have hdiv_ge : 1 - b ≤ (1 - b) / (1 - κ) :=
    (le_div_iff₀ (by linarith [hκ.2, hκ₀_half])).mpr
      (mul_le_of_le_one_right (sub_pos.mpr H.b_lt_one).le (by linarith [hκ.1]))
  exact ⟨by linarith, hHκ⟩

private def gWeight (b : ℝ) (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (1 - κ) ^ (b - 1) * h κ

private def gWeightDeriv (b : ℝ) (h : ℝ → ℝ) (κ : ℝ) : ℝ :=
  -(b - 1) * (1 - κ) ^ (b - 2) * h κ + (1 - κ) ^ (b - 1) * deriv h κ

private theorem hasDerivAt_gWeight {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (gWeight b h) (gWeightDeriv b h κ) κ := by
  have h1κ_ne : 1 - κ ≠ 0 := (sub_pos.mpr hκ.2).ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) κ := by
    simpa using (hasDerivAt_id κ).const_sub (1 : ℝ)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (-(b - 1) * (1 - κ) ^ (b - 2)) κ :=
    (hsub.rpow_const (p := b - 1) (Or.inl h1κ_ne)).congr_deriv (by ring_nf)
  have hh : HasDerivAt h (deriv h κ) κ :=
    ((H.contDiffOn.differentiableOn one_ne_zero κ
      (Set.Ioo_subset_Ioc_self hκ)).differentiableAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hκ) Set.Ioo_subset_Ioc_self)).hasDerivAt
  exact hrpow.mul hh

private theorem continuousOn_gWeightDeriv {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) :
    ContinuousOn (gWeightDeriv b h) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun κ : ℝ ↦ -(b - 1) * (1 - κ) ^ (b - 2) * h κ) (Set.Ioo 0 1) :=
    ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2)))).mul
      (H.contDiffOn.continuousOn.mono Set.Ioo_subset_Ioc_self))
  have h2 : ContinuousOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1) * deriv h κ) (Set.Ioo 0 1) := by
    refine ((continuousOn_const.sub continuousOn_id).rpow_const
      fun x (hx : x ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (sub_ne_zero.mpr (ne_of_gt hx.2))).mul ?_
    refine ((H.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) le_rfl).mono
      Set.Ioo_subset_Ioc_self).congr fun κ hκ ↦ ?_
    exact (derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hκ⟩)).symm
  exact h1.add h2

private theorem gWeightDeriv_eq_mul {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    gWeightDeriv b h κ = ((1 - b) / (1 - κ) + deriv h κ / h κ) * gWeight b h κ := by
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hh_pos : 0 < h κ := H.h_pos (Set.Ioo_subset_Ioc_self hκ)
  have hpow : (1 - κ) ^ (b - 2) = (1 - κ) ^ (b - 1) * (1 - κ)⁻¹ := by
    rw [show b - 2 = (b - 1) + (-1 : ℝ) by ring, Real.rpow_add h1κ_pos, Real.rpow_neg_one]
  simp only [gWeightDeriv, gWeight, hpow]
  field_simp [h1κ_pos.ne', hh_pos.ne']
  ring

private theorem exp_neg_mul_sub_exp_neg_le {κ κ₀ w : ℝ}
    (hκ₀ : κ₀ ≤ κ) (hκ1 : κ ≤ 1) (hw : 0 ≤ w) :
    0 ≤ Real.exp (-κ * w) - Real.exp (-w) ∧
      Real.exp (-κ * w) - Real.exp (-w) ≤ w * Real.exp (-κ₀ * w) * (1 - κ) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)), ?_⟩
  have hid : Real.exp (-κ * w) - Real.exp (-w) =
      Real.exp (-κ * w) * (1 - Real.exp (-((1 - κ) * w))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1m : 1 - Real.exp (-((1 - κ) * w)) ≤ (1 - κ) * w := by
    linarith [Real.add_one_le_exp (-((1 - κ) * w))]
  have h1m_nn : 0 ≤ 1 - Real.exp (-((1 - κ) * w)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hκ1]))
  have hexp : Real.exp (-κ * w) ≤ Real.exp (-κ₀ * w) := Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp (-κ * w) - Real.exp (-w)
      = Real.exp (-κ * w) * (1 - Real.exp (-((1 - κ) * w))) := hid
    _ ≤ Real.exp (-κ₀ * w) * ((1 - κ) * w) := mul_le_mul hexp h1m h1m_nn (Real.exp_pos _).le
    _ = w * Real.exp (-κ₀ * w) * (1 - κ) := by ring

private theorem intervalIntegrable_rpow_mul_gWeightDeriv_lower {a b α κ₀ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < α) (hκ₀ : κ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_bound : ∀ κ ∈ Set.Ioc (0 : ℝ) κ₀, |κ * deriv h κ / h κ| < 1) :
    IntervalIntegrable (fun κ ↦ κ ^ α * gWeightDeriv b h κ) volume 0 κ₀ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.1.le]
  let C : ℝ := (1 - b) / (1 - κ₀) + 1
  have hbase : IntegrableOn (fun κ ↦ C * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ))
      (Set.Ioo 0 κ₀) :=
    ((integrableOn_rpow_sub_mul_h H (Or.inl hα)).mono_set
      (Set.Ioo_subset_Ioo_right hκ₀.2.le)).const_mul C
  have haesm : AEStronglyMeasurable (fun κ ↦ κ ^ α * gWeightDeriv b h κ)
      (volume.restrict (Set.Ioo 0 κ₀)) := by
    have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ α) (Set.Ioo 0 κ₀) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx.1)
    exact (h1.mul ((continuousOn_gWeightDeriv H).mono
      (Set.Ioo_subset_Ioo_right hκ₀.2.le))).aestronglyMeasurable measurableSet_Ioo
  refine hbase.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ_ioo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ.1, hκ.2.trans hκ₀.2⟩
  have hg_pos : 0 < gWeight b h κ :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hκ_ioo.2) _)
      (H.h_pos (Set.Ioo_subset_Ioc_self hκ_ioo))
  have hκ_pow : κ ^ α = κ ^ (α - 1) * κ := by rw [← Real.rpow_add_one hκ.1.ne', sub_add_cancel]
  rw [gWeightDeriv_eq_mul H hκ_ioo, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hκ.1.le _), abs_of_pos hg_pos, hκ_pow]
  have hterm : κ * |(1 - b) / (1 - κ) + deriv h κ / h κ| ≤ C := by
    have h1b_pos : 0 < 1 - b := sub_pos.mpr H.b_lt_one
    have hfirst : κ * |(1 - b) / (1 - κ)| ≤ (1 - b) / (1 - κ₀) := by
      rw [abs_of_pos (div_pos h1b_pos (sub_pos.mpr hκ_ioo.2))]
      calc
        κ * ((1 - b) / (1 - κ)) ≤ 1 * ((1 - b) / (1 - κ)) :=
            mul_le_mul_of_nonneg_right hκ_ioo.2.le (div_pos h1b_pos (sub_pos.mpr hκ_ioo.2)).le
        _ = (1 - b) / (1 - κ) := one_mul _
        _ ≤ (1 - b) / (1 - κ₀) :=
            div_le_div_of_nonneg_left h1b_pos.le (sub_pos.mpr hκ₀.2) (by linarith [hκ.2])
    have hsecond : κ * |deriv h κ / h κ| < 1 := by
      have habs : |κ * deriv h κ / h κ| = κ * |deriv h κ / h κ| := by
        rw [mul_div_assoc, abs_mul, abs_of_pos hκ.1]
      exact habs ▸ hH_bound κ (Set.Ioo_subset_Ioc_self hκ)
    calc
      κ * |(1 - b) / (1 - κ) + deriv h κ / h κ|
        ≤ κ * (|(1 - b) / (1 - κ)| + |deriv h κ / h κ|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hκ.1.le
      _ = κ * |(1 - b) / (1 - κ)| + κ * |deriv h κ / h κ| := by ring
      _ ≤ C := by dsimp only [C]; linarith
  calc
    κ ^ (α - 1) * κ * (|(1 - b) / (1 - κ) + deriv h κ / h κ| * gWeight b h κ)
      = (κ * |(1 - b) / (1 - κ) + deriv h κ / h κ|) * (κ ^ (α - 1) * gWeight b h κ) := by ring
    _ ≤ C * (κ ^ (α - 1) * gWeight b h κ) :=
        mul_le_mul_of_nonneg_right hterm (mul_nonneg (Real.rpow_nonneg hκ.1.le _) hg_pos.le)
    _ = C * (κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) := by dsimp only [gWeight]; ring

private theorem intervalIntegrable_rpow_mul_gWeightDeriv_upper {a b α κ₀ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hκ₀ : κ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun κ ↦ κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) volume κ₀ 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.2.le]
  have hsub_ioc : Set.Icc κ₀ 1 ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨hκ₀.1.trans_le hx.1, hx.2⟩
  obtain ⟨κ₁, _, hmax_d⟩ := isCompact_Icc.exists_isMaxOn ⟨κ₀, left_mem_Icc.mpr hκ₀.2.le⟩
    ((H.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 1) le_rfl).mono hsub_ioc).norm
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Icc κ₀ 1) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (hκ₀.1.trans_le hx.1).ne'
  obtain ⟨κ₂, hκ₂_mem, hmax_pow⟩ := isCompact_Icc.exists_isMaxOn ⟨κ₀, left_mem_Icc.mpr hκ₀.2.le⟩
    hcont_pow
  let M_d : ℝ := ‖derivWithin h (Set.Ioc 0 1) κ₁‖
  let M_p : ℝ := κ₂ ^ α
  have hbase_b : IntegrableOn (fun κ : ℝ ↦ (1 - κ) ^ (b - 1) * h κ) (Set.Ioo κ₀ 1) :=
    ((integrableOn_rpow_sub_mul_h H (α := 1) (Or.inl zero_lt_one)).mono_set
      (Set.Ioo_subset_Ioo_left hκ₀.1.le)).congr_fun (fun κ _ ↦ by simp) measurableSet_Ioo
  have hdom_int : IntegrableOn (fun κ ↦ M_p * ((1 - b) * ((1 - κ) ^ (b - 1) * h κ) + M_d))
      (Set.Ioo κ₀ 1) :=
    ((hbase_b.const_mul (1 - b)).add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul M_p
  have haesm : AEStronglyMeasurable (fun κ ↦ κ ^ α * |gWeightDeriv b h κ| * (1 - κ))
      (volume.restrict (Set.Ioo κ₀ 1)) := by
    have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ α) (Set.Ioo κ₀ 1) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hκ₀.1.trans hx.1).ne'
    exact ((h1.mul ((continuousOn_gWeightDeriv H).mono
      (Set.Ioo_subset_Ioo_left hκ₀.1.le)).abs).mul
      (continuousOn_const.sub continuousOn_id)).aestronglyMeasurable measurableSet_Ioo
  refine hdom_int.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
  have hκ_icc : κ ∈ Set.Icc κ₀ 1 := Set.Ioo_subset_Icc_self hκ
  have hκ_ioo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ₀.1.trans hκ.1, hκ.2⟩
  have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
  have hpow_1κ : (1 - κ) ^ (b - 2) * (1 - κ) = (1 - κ) ^ (b - 1) := by
    rw [show b - 2 = (b - 1) + (-1 : ℝ) by ring, Real.rpow_add h1κ_pos, Real.rpow_neg_one,
      mul_assoc, inv_mul_cancel₀ h1κ_pos.ne', mul_one]
  have hpow_b : (1 - κ) ^ (b - 1) * (1 - κ) = (1 - κ) ^ b := by
    rw [← Real.rpow_add_one h1κ_pos.ne', sub_add_cancel]
  have hd_eq : deriv h κ = derivWithin h (Set.Ioc 0 1) κ :=
    (derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Ioc_self, isOpen_Ioo, hκ_ioo⟩)).symm
  have hd_le : |deriv h κ| ≤ M_d := hd_eq ▸ hmax_d hκ_icc
  have hh_pos : 0 < h κ := H.h_pos (Set.Ioo_subset_Ioc_self hκ_ioo)
  have hg_le : |gWeightDeriv b h κ| * (1 - κ) ≤ (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + M_d := by
    have hsplit : gWeightDeriv b h κ * (1 - κ) =
        (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + (1 - κ) ^ b * deriv h κ := by
      dsimp only [gWeightDeriv]
      calc
        (-(b - 1) * (1 - κ) ^ (b - 2) * h κ + (1 - κ) ^ (b - 1) * deriv h κ) * (1 - κ)
          = (1 - b) * (((1 - κ) ^ (b - 2) * (1 - κ)) * h κ) +
              ((1 - κ) ^ (b - 1) * (1 - κ)) * deriv h κ := by ring
        _ = (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + (1 - κ) ^ b * deriv h κ := by
            rw [hpow_1κ, hpow_b]
    have hfirst_pos : 0 < (1 - b) * ((1 - κ) ^ (b - 1) * h κ) :=
      mul_pos (sub_pos.mpr H.b_lt_one) (mul_pos (Real.rpow_pos_of_pos h1κ_pos _) hh_pos)
    have hb_le1 : (1 - κ) ^ b ≤ 1 := Real.rpow_le_one h1κ_pos.le (by linarith [hκ_ioo.1]) H.b_pos.le
    calc
      |gWeightDeriv b h κ| * (1 - κ)
        = |gWeightDeriv b h κ * (1 - κ)| := by rw [abs_mul, abs_of_pos h1κ_pos]
      _ = |(1 - b) * ((1 - κ) ^ (b - 1) * h κ) + (1 - κ) ^ b * deriv h κ| := by rw [hsplit]
      _ ≤ |(1 - b) * ((1 - κ) ^ (b - 1) * h κ)| + |(1 - κ) ^ b * deriv h κ| := abs_add_le _ _
      _ = (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + (1 - κ) ^ b * |deriv h κ| := by
          rw [abs_of_pos hfirst_pos, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1κ_pos b)]
      _ ≤ (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + 1 * M_d := by gcongr
      _ = (1 - b) * ((1 - κ) ^ (b - 1) * h κ) + M_d := by rw [one_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hκ_ioo.1.le _),
    abs_abs, abs_of_pos h1κ_pos, mul_assoc]
  exact mul_le_mul (hmax_pow hκ_icc) hg_le (mul_nonneg (abs_nonneg _) h1κ_pos.le)
    (Real.rpow_nonneg (hκ₀.1.trans_le hκ₂_mem.1).le _)

private theorem ibp_denInt_eq {a b α κ₀ : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < α) (hκ₀ : κ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hH_bound : ∀ κ ∈ Set.Ioc (0 : ℝ) κ₀, |κ * deriv h κ / h κ| < 1)
    {w : ℝ} (hw : 0 ≤ w) :
    w * denInt (α + 1) b h w =
      α * denInt α b h w -
        Real.exp (-w) * (α * denInt α b h 0 + ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ) +
        (∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) +
        (∫ κ in κ₀..1, κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) := by
  let F : ℝ → ℝ := fun κ ↦ κ ^ α * gWeight b h κ * (Real.exp (-w) - Real.exp (-κ * w))
  let F' : ℝ → ℝ := fun κ ↦
    w * (Real.exp (-κ * w) * κ ^ (α + 1 - 1) * (1 - κ) ^ (b - 1) * h κ) -
      α * (Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) +
      α * Real.exp (-w) * (Real.exp (-κ * 0) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ) -
      κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))
  have hderiv : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' κ) κ := by
    intro κ hκ
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * κ ^ (α - 1)) κ := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id κ).rpow_const (p := α) (Or.inl hκ.1.ne')
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-w) - Real.exp (-x * w))
        (w * Real.exp (-κ * w)) κ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x * w) (-w) κ := by
        simpa using (hasDerivAt_id κ).neg.mul_const w
      exact (h1.exp.const_sub (Real.exp (-w))).congr_deriv (by ring)
    refine ((hrpow.mul (hasDerivAt_gWeight H hκ)).mul hexp).congr_deriv ?_
    dsimp only [F', gWeight, Pi.mul_apply]
    rw [add_sub_cancel_right, mul_zero, Real.exp_zero, one_mul]
    ring
  have hint_num := (intervalIntegrable_exp_rpow_sub_mul_h H (α := α + 1)
    (Or.inl (by linarith)) hw).const_mul w
  have hint_den := (intervalIntegrable_exp_rpow_sub_mul_h H (Or.inl hα) hw).const_mul α
  have hint_den0 : IntervalIntegrable
      (fun κ ↦ α * Real.exp (-w) * (Real.exp (-κ * 0) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ))
      volume 0 1 := by
    simpa only [mul_assoc] using
      (intervalIntegrable_exp_rpow_sub_mul_h H (Or.inl hα) le_rfl).const_mul (α * Real.exp (-w))
  have hint_low0 := intervalIntegrable_rpow_mul_gWeightDeriv_lower H hα hκ₀ hH_bound
  have hint_low_exp : IntervalIntegrable
      (fun κ ↦ κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) volume 0 κ₀ := by
    rw [show (fun κ ↦ κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) =
        fun κ ↦ Real.exp (-κ * w) * (κ ^ α * gWeightDeriv b h κ) by ext κ; ring]
    exact hint_low0.continuousOn_mul (Real.continuous_exp.continuousOn.comp
      (continuousOn_id.neg.mul continuousOn_const) (Set.mapsTo_univ _ _))
  have hint_low_diff : IntervalIntegrable
      (fun κ ↦ κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) volume 0 κ₀ := by
    rw [show (fun κ ↦ κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) =
        fun κ ↦ κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w) -
          Real.exp (-w) * (κ ^ α * gWeightDeriv b h κ) by ext κ; ring]
    exact hint_low_exp.sub (hint_low0.const_mul _)
  have hint_up_diff : IntervalIntegrable
      (fun κ ↦ κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) volume κ₀ 1 := by
    have hbase := (intervalIntegrable_rpow_mul_gWeightDeriv_upper (α := α) H hκ₀).const_mul w
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.2.le] at hbase ⊢
    have haesm : AEStronglyMeasurable
        (fun κ ↦ κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w)))
        (volume.restrict (Set.Ioo κ₀ 1)) := by
      have h1 : ContinuousOn (fun κ : ℝ ↦ κ ^ α) (Set.Ioo κ₀ 1) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (hκ₀.1.trans hx.1).ne'
      have h3 : ContinuousOn (fun κ : ℝ ↦ Real.exp (-κ * w) - Real.exp (-w)) (Set.Ioo κ₀ 1) :=
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn.sub
          continuousOn_const
      exact ((h1.mul ((continuousOn_gWeightDeriv H).mono
        (Set.Ioo_subset_Ioo_left hκ₀.1.le))).mul h3).aestronglyMeasurable measurableSet_Ioo
    refine hbase.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with κ hκ
    obtain ⟨hd_nn, hd_le⟩ := exp_neg_mul_sub_exp_neg_le (hκ₀.1.trans hκ.1).le hκ.2.le hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hκ₀.1.trans hκ.1).le _), abs_of_nonneg hd_nn]
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at hd_le
    have hnn : 0 ≤ κ ^ α * |gWeightDeriv b h κ| :=
      mul_nonneg (Real.rpow_nonneg (hκ₀.1.trans hκ.1).le _) (abs_nonneg _)
    calc
      κ ^ α * |gWeightDeriv b h κ| * (Real.exp (-κ * w) - Real.exp (-w))
        ≤ κ ^ α * |gWeightDeriv b h κ| * (w * (1 - κ)) := by gcongr
      _ = w * (κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) := by ring
  have hint_diff := hint_low_diff.trans hint_up_diff
  have hint_F' : IntervalIntegrable F' volume 0 1 :=
    ((hint_num.sub hint_den).add hint_den0).sub hint_diff
  have ha_tend : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    obtain ⟨C, _, u₀, hu₀, hbound⟩ := (isSlowlyVaryingAtZero_truncH H).exists_rpow_bound_near_zero
      (measurable_truncH H) (half_pos hα)
    have hpow_h : Tendsto (fun κ : ℝ ↦ κ ^ α * h κ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hrpow_lim : Tendsto (fun κ : ℝ ↦ C * κ ^ (α / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (C * 0)) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (α / 2)) 0 :=
          Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα).le)
        simp only [ContinuousAt, Real.zero_rpow (half_pos hα).ne'] at hcont
        exact tendsto_const_nhds.mul (hcont.mono_left nhdsWithin_le_nhds)
      rw [mul_zero] at hrpow_lim
      refine squeeze_zero' ?_ ?_ hrpow_lim
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
        exact mul_nonneg (Real.rpow_nonneg hκ.1.le _) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
      · filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hu₀)] with κ hκ
        have hh := (hbound κ ⟨hκ.1, hκ.2.le.trans (min_le_right _ _)⟩).2
        rw [truncH_eq_of_mem_Ioc ⟨hκ.1, hκ.2.le.trans (min_le_left _ _)⟩] at hh
        calc
          κ ^ α * h κ ≤ κ ^ α * (C * κ ^ (-(α / 2))) :=
              mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hκ.1.le _)
          _ = C * (κ ^ α * κ ^ (-(α / 2))) := by ring
          _ = C * κ ^ (α / 2) := by rw [← Real.rpow_add hκ.1]; congr 2; ring
    have h1κ_lim : Tendsto (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hcont : ContinuousAt (fun κ : ℝ ↦ (1 - κ) ^ (b - 1)) 0 :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hexp_lim : Tendsto (fun κ : ℝ ↦ Real.exp (-w) - Real.exp (-κ * w))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.exp (-w) - 1)) := by
      have hcont : ContinuousAt (fun κ : ℝ ↦ Real.exp (-w) - Real.exp (-κ * w)) 0 :=
        continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          (continuousAt_id.neg.mul continuousAt_const))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := (hpow_h.mul h1κ_lim).mul hexp_lim
    rw [zero_mul, zero_mul] at hprod
    exact hprod.congr fun κ ↦ by dsimp only [F, gWeight]; ring
  have hb_tend : Tendsto F (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
    have hpow_lim : Tendsto (fun κ : ℝ ↦ κ ^ α) (nhdsWithin 1 (Set.Iio 1)) (𝓝 1) := by
      simpa using (continuousAt_id.rpow_const (p := α) (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hh_lim : Tendsto h (nhdsWithin 1 (Set.Iio 1)) (𝓝 (h 1)) :=
      (H.contDiffOn.continuousOn 1 ⟨zero_lt_one, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Ioc_self))
    have hrem_lim : Tendsto (fun κ : ℝ ↦ (1 - κ) ^ (b - 1) * (Real.exp (-w) - Real.exp (-κ * w)))
        (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
      have hdom_lim : Tendsto (fun κ : ℝ ↦ w * (1 - κ) ^ b) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
        have hcont : ContinuousAt (fun κ : ℝ ↦ (1 - κ) ^ b) 1 :=
          (Real.continuousAt_rpow_const 0 b (Or.inr H.b_pos.le)).comp_of_eq
            (continuousAt_const.sub continuousAt_id) (sub_self 1)
        simp only [ContinuousAt, sub_self, Real.zero_rpow H.b_pos.ne'] at hcont
        simpa using (tendsto_const_nhds (x := w)).mul (hcont.mono_left nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ hdom_lim
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with κ hκ
      have h1κ_pos : 0 < 1 - κ := sub_pos.mpr hκ.2
      obtain ⟨hd_nn, hd_le⟩ := exp_neg_mul_sub_exp_neg_le hκ.1.le hκ.2.le hw
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at hd_le
      have hd_abs : |Real.exp (-w) - Real.exp (-κ * w)| ≤ w * (1 - κ) := by
        rwa [abs_sub_comm, abs_of_nonneg hd_nn]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1κ_pos _)]
      calc
        (1 - κ) ^ (b - 1) * |Real.exp (-w) - Real.exp (-κ * w)|
          ≤ (1 - κ) ^ (b - 1) * (w * (1 - κ)) :=
            mul_le_mul_of_nonneg_left hd_abs (Real.rpow_pos_of_pos h1κ_pos _).le
        _ = w * ((1 - κ) ^ (b - 1) * (1 - κ)) := by ring
        _ = w * (1 - κ) ^ b := by rw [← Real.rpow_add_one h1κ_pos.ne', sub_add_cancel]
    have hprod := (hpow_lim.mul hh_lim).mul hrem_lim
    rw [one_mul, mul_zero] at hprod
    exact hprod.congr fun κ ↦ by dsimp only [F, gWeight]; ring
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    hint_F' ha_tend hb_tend
  rw [sub_self] at hibp
  have hsplit_F' : (∫ κ in (0 : ℝ)..1, F' κ) =
      w * denInt (α + 1) b h w - α * denInt α b h w + α * Real.exp (-w) * denInt α b h 0 -
        ((∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w) -
            Real.exp (-w) * (κ ^ α * gWeightDeriv b h κ)) +
          ∫ κ in κ₀..1, κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) := by
    have h1 : (∫ κ in (0 : ℝ)..1, F' κ) =
        ((∫ κ in (0 : ℝ)..1, w * (Real.exp (-κ * w) * κ ^ (α + 1 - 1) * (1 - κ) ^ (b - 1) * h κ)) -
          (∫ κ in (0 : ℝ)..1, α * (Real.exp (-κ * w) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ)) +
          (∫ κ in (0 : ℝ)..1,
            α * Real.exp (-w) * (Real.exp (-κ * 0) * κ ^ (α - 1) * (1 - κ) ^ (b - 1) * h κ))) -
          ∫ κ in (0 : ℝ)..1, κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w)) := by
      dsimp only [F']
      rw [intervalIntegral.integral_sub ((hint_num.sub hint_den).add hint_den0) hint_diff,
        intervalIntegral.integral_add (hint_num.sub hint_den) hint_den0,
        intervalIntegral.integral_sub hint_num hint_den]
    rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_low_diff hint_up_diff]
    have hlow_eq : (∫ κ in (0 : ℝ)..κ₀,
        κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))) =
        ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w) -
          Real.exp (-w) * (κ ^ α * gWeightDeriv b h κ) :=
      intervalIntegral.integral_congr fun κ _ ↦ by ring
    rw [hlow_eq]
    rfl
  have hlow_sub : (∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w) -
        Real.exp (-w) * (κ ^ α * gWeightDeriv b h κ)) =
      (∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) -
        Real.exp (-w) * ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ := by
    rw [intervalIntegral.integral_sub hint_low_exp (hint_low0.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hibp, hlow_sub] at hsplit_F'
  linarith

private theorem ibp_denInt_lower_bound {a b α κ₀ ε : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < α) (hκ₀ : κ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : 0 < ε)
    (h_low : ∀ κ ∈ Set.Ioc (0 : ℝ) κ₀,
      ε ≤ (1 - b) / (1 - κ) + deriv h κ / h κ ∧ |κ * deriv h κ / h κ| < 1)
    {w : ℝ} (hw : 0 ≤ w) :
    ε * denInt (α + 1) b h w -
        |α * denInt α b h 0 + ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ| * Real.exp (-w) -
        (ε * ∫ κ in κ₀..1, κ ^ α * gWeight b h κ) * Real.exp (-κ₀ * w) -
        (∫ κ in κ₀..1, κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) * (w * Real.exp (-κ₀ * w)) ≤
      w * denInt (α + 1) b h w - α * denInt α b h w := by
  have hibp := ibp_denInt_eq H hα hκ₀ (fun κ hκ ↦ (h_low κ hκ).2) hw
  have hint_num_full := intervalIntegrable_exp_rpow_sub_mul_h H (α := α + 1)
    (Or.inl (by linarith)) hw
  have hint_num_low : IntervalIntegrable
      (fun κ ↦ Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ) volume 0 κ₀ := by
    simpa [add_sub_cancel_right] using hint_num_full.mono_set (by
      rw [Set.uIcc_of_le hκ₀.1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hκ₀.2.le)
  have hint_num_up : IntervalIntegrable
      (fun κ ↦ Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ) volume κ₀ 1 := by
    simpa [add_sub_cancel_right] using hint_num_full.mono_set (by
      rw [Set.uIcc_of_le hκ₀.2.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc hκ₀.1.le le_rfl)
  have hint_low_exp : IntervalIntegrable
      (fun κ ↦ κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) volume 0 κ₀ := by
    rw [show (fun κ ↦ κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w)) =
        fun κ ↦ Real.exp (-κ * w) * (κ ^ α * gWeightDeriv b h κ) by ext κ; ring]
    exact (intervalIntegrable_rpow_mul_gWeightDeriv_lower H hα hκ₀
      (fun κ hκ ↦ (h_low κ hκ).2)).continuousOn_mul (Real.continuous_exp.continuousOn.comp
        (continuousOn_id.neg.mul continuousOn_const) (Set.mapsTo_univ _ _))
  have hlow_mono :
      ε * ∫ κ in (0 : ℝ)..κ₀, Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ ≤
        ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ * Real.exp (-κ * w) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hκ₀.1.le,
      intervalIntegral.integral_of_le hκ₀.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.1.le).mp (hint_num_low.const_mul ε))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.1.le).mp hint_low_exp)
      measurableSet_Ioo fun κ hκ ↦ ?_
    have hκ_ioo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ.1, hκ.2.trans hκ₀.2⟩
    have hg_nn : 0 ≤ gWeight b h κ :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hκ_ioo.2).le _)
        (H.h_pos (Set.Ioo_subset_Ioc_self hκ_ioo)).le
    rw [gWeightDeriv_eq_mul H hκ_ioo]
    have hle_g : ε * gWeight b h κ ≤ ((1 - b) / (1 - κ) + deriv h κ / h κ) * gWeight b h κ :=
      mul_le_mul_of_nonneg_right (h_low κ (Set.Ioo_subset_Ioc_self hκ)).1 hg_nn
    calc
      ε * (Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ)
        = (κ ^ α * Real.exp (-κ * w)) * (ε * gWeight b h κ) := by dsimp only [gWeight]; ring
      _ ≤ (κ ^ α * Real.exp (-κ * w)) *
            (((1 - b) / (1 - κ) + deriv h κ / h κ) * gWeight b h κ) :=
          mul_le_mul_of_nonneg_left hle_g
            (mul_nonneg (Real.rpow_nonneg hκ.1.le _) (Real.exp_pos _).le)
      _ = κ ^ α * (((1 - b) / (1 - κ) + deriv h κ / h κ) * gWeight b h κ) *
            Real.exp (-κ * w) := by ring
  have hsplit_num :
      (∫ κ in (0 : ℝ)..κ₀, Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ) +
        (∫ κ in κ₀..1, Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ) =
        denInt (α + 1) b h w := by
    simpa only [denInt, add_sub_cancel_right] using
      intervalIntegral.integral_add_adjacent_intervals hint_num_low hint_num_up
  have hint_g_sub : IntervalIntegrable (fun κ ↦ κ ^ α * gWeight b h κ) volume κ₀ 1 := by
    have h1 := (intervalIntegrable_exp_rpow_sub_mul_h H (α := α + 1)
      (Or.inl (by linarith)) le_rfl).mono_set (by
        rw [Set.uIcc_of_le hκ₀.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hκ₀.1.le le_rfl)
    simpa [gWeight, mul_assoc] using h1
  have hup_num : (∫ κ in κ₀..1, Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ) ≤
      Real.exp (-κ₀ * w) * ∫ κ in κ₀..1, κ ^ α * gWeight b h κ := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hκ₀.2.le,
      intervalIntegral.integral_of_le hκ₀.2.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.2.le).mp hint_num_up)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hκ₀.2.le).mp (hint_g_sub.const_mul _))
      measurableSet_Ioo fun κ hκ ↦ ?_
    have hexp : Real.exp (-κ * w) ≤ Real.exp (-κ₀ * w) := Real.exp_le_exp.mpr (by nlinarith [hκ.1])
    have hg_nn : 0 ≤ κ ^ α * gWeight b h κ :=
      mul_nonneg (Real.rpow_nonneg (hκ₀.1.trans hκ.1).le _)
        (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)
          (H.h_pos ⟨hκ₀.1.trans hκ.1, hκ.2.le⟩).le)
    calc
      Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ
        = Real.exp (-κ * w) * (κ ^ α * gWeight b h κ) := by dsimp only [gWeight]; ring
      _ ≤ Real.exp (-κ₀ * w) * (κ ^ α * gWeight b h κ) := mul_le_mul_of_nonneg_right hexp hg_nn
  have hbound_tail :
      |∫ κ in κ₀..1, κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))| ≤
        (∫ κ in κ₀..1, κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) * (w * Real.exp (-κ₀ * w)) := by
    have hdom := (intervalIntegrable_rpow_mul_gWeightDeriv_upper (α := α) H hκ₀).const_mul
      (w * Real.exp (-κ₀ * w))
    have hle_norm :
        ‖∫ κ in κ₀..1, κ ^ α * gWeightDeriv b h κ * (Real.exp (-κ * w) - Real.exp (-w))‖ ≤
          ∫ κ in κ₀..1, (w * Real.exp (-κ₀ * w)) * (κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hκ₀.2.le
        (Eventually.of_forall fun κ hκ ↦ ?_) hdom
      obtain ⟨hd_nn, hd_le⟩ := exp_neg_mul_sub_exp_neg_le hκ.1.le hκ.2 hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hκ₀.1.trans hκ.1).le _), abs_of_nonneg hd_nn]
      have hnn : 0 ≤ κ ^ α * |gWeightDeriv b h κ| :=
        mul_nonneg (Real.rpow_nonneg (hκ₀.1.trans hκ.1).le _) (abs_nonneg _)
      calc
        κ ^ α * |gWeightDeriv b h κ| * (Real.exp (-κ * w) - Real.exp (-w))
          ≤ κ ^ α * |gWeightDeriv b h κ| * (w * Real.exp (-κ₀ * w) * (1 - κ)) := by gcongr
        _ = (w * Real.exp (-κ₀ * w)) * (κ ^ α * |gWeightDeriv b h κ| * (1 - κ)) := by ring
    rw [intervalIntegral.integral_const_mul] at hle_norm
    exact hle_norm.trans_eq (by ring)
  set C₁ := α * denInt α b h 0 + ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ
  have hC₁_le : -(|C₁| * Real.exp (-w)) ≤ -(Real.exp (-w) * C₁) := by
    have := mul_le_mul_of_nonneg_left (le_abs_self C₁) (Real.exp_pos (-w)).le; linarith
  have hC₃_le : ε * (denInt (α + 1) b h w -
        Real.exp (-κ₀ * w) * ∫ κ in κ₀..1, κ ^ α * gWeight b h κ) ≤
      ε * ∫ κ in (0 : ℝ)..κ₀, Real.exp (-κ * w) * κ ^ α * (1 - κ) ^ (b - 1) * h κ := by nlinarith
  linarith [(abs_le.mp hbound_tail).1]

private theorem eventually_linear_lower_shrinkageFactor_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα : 0 < (p : ℝ) / 2 + a)
    (hlim : (0 : EReal) < ((1 - b : ℝ) : EReal) +
      liminf (fun κ ↦ ((deriv h κ / h κ : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) :
    ∃ c > 0, ∀ᶠ s in atTop,
      c ≤ s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a)) := by
  set α : ℝ := (p : ℝ) / 2 + a
  obtain ⟨κ₀, ⟨hκ₀_pos, hκ₀_half⟩, ε, hε, h_low⟩ :=
    exists_lower_bound_logDeriv_of_liminf_pos H hlim
  have hκ₀ : κ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ₀_pos, hκ₀_half.trans (by norm_num)⟩
  let C₁ : ℝ := α * denInt α b h 0 + ∫ κ in (0 : ℝ)..κ₀, κ ^ α * gWeightDeriv b h κ
  let C₂ : ℝ := ∫ κ in κ₀..1, κ ^ α * |gWeightDeriv b h κ| * (1 - κ)
  let C₃ : ℝ := ∫ κ in κ₀..1, κ ^ α * gWeight b h κ
  have hden_lim : Tendsto (fun w ↦ denInt α b h w / (w ^ (-α) * truncH h w⁻¹))
      atTop (𝓝 (Real.Gamma α)) := by
    refine ((isSlowlyVaryingAtZero_truncH H).tendsto_integral_rpow_exp_mul hα
      (measurable_truncH H) (integrableOn_abs_truncH H hα)).congr fun w ↦ ?_
    rw [denInt_eq_truncH]
  have hnum_lim : Tendsto (fun w ↦ denInt (α + 1) b h w / (w ^ (-(α + 1)) * truncH h w⁻¹))
      atTop (𝓝 (Real.Gamma (α + 1))) := by
    refine ((isSlowlyVaryingAtZero_truncH H).tendsto_integral_rpow_exp_mul (by linarith : 0 < α + 1)
      (measurable_truncH H) (integrableOn_abs_truncH H (by linarith))).congr fun w ↦ ?_
    rw [denInt_eq_truncH]
  have herr1 := tendsto_const_mul_exp_div_scale (α := α) H zero_lt_one |C₁| 0
  have herr2 := tendsto_const_mul_exp_div_scale (α := α) H hκ₀_pos (ε * C₃) 0
  have herr3 := tendsto_const_mul_exp_div_scale (α := α) H hκ₀_pos C₂ 1
  simp only [Real.rpow_zero, Real.rpow_one, one_mul] at herr1 herr2 herr3
  have hmain_lim : Tendsto (fun w ↦
      (ε * denInt (α + 1) b h w - |C₁| * Real.exp (-w) -
        (ε * C₃) * Real.exp (-κ₀ * w) - C₂ * (w * Real.exp (-κ₀ * w))) /
        (w ^ (-(α + 1)) * truncH h w⁻¹))
      atTop (𝓝 (ε * Real.Gamma (α + 1))) := by
    have h1 := (((hnum_lim.const_mul ε).sub herr1).sub herr2).sub herr3
    rw [sub_zero, sub_zero, sub_zero] at h1
    exact h1.congr fun w ↦ by ring
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hG1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hev_w : ∀ᶠ w in atTop,
      (ε / 2) * Real.Gamma (α + 1) ≤
        (w * denInt (α + 1) b h w - α * denInt α b h w) / (w ^ (-(α + 1)) * truncH h w⁻¹) ∧
      0 < denInt α b h w / (w ^ (-α) * truncH h w⁻¹) ∧
      denInt α b h w / (w ^ (-α) * truncH h w⁻¹) ≤ 2 * Real.Gamma α := by
    have hlt_main : (ε / 2) * Real.Gamma (α + 1) < ε * Real.Gamma (α + 1) := by
      linarith [mul_pos hε hG1_pos]
    have h1 := hmain_lim.eventually (lt_mem_nhds hlt_main)
    have h2 := hden_lim.eventually (lt_mem_nhds hG_pos)
    have h3 := hden_lim.eventually (gt_mem_nhds (by linarith : Real.Gamma α < 2 * Real.Gamma α))
    filter_upwards [eventually_ge_atTop (1 : ℝ), h1, h2, h3] with w hw1 hlow hdp hdu
    have hw_pos : 0 < w := zero_lt_one.trans_le hw1
    have hscale_pos : 0 < w ^ (-(α + 1)) * truncH h w⁻¹ := mul_pos
      (Real.rpow_pos_of_pos hw_pos _) (truncH_pos H ⟨inv_pos.mpr hw_pos, inv_le_one_of_one_le₀ hw1⟩)
    have hstep := div_le_div_of_nonneg_right (ibp_denInt_lower_bound H hα hκ₀ hε h_low hw_pos.le)
      hscale_pos.le
    exact ⟨hlow.le.trans hstep, hdp, hdu.le⟩
  refine ⟨ε * α, mul_pos hε hα, ?_⟩
  have hhalf : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ),
    hhalf.eventually hev_w] with s hs hs2 ⟨htn, htd_pos, htd_le⟩
  set w := s / 2
  have hw_pos : 0 < w := half_pos hs
  have hh_ne : truncH h w⁻¹ ≠ 0 :=
    (truncH_pos H ⟨inv_pos.mpr hw_pos, inv_le_one_of_one_le₀ (by dsimp [w]; linarith)⟩).ne'
  have hden_pos : 0 < denInt α b h w := denInt_pos H (Or.inl hα) hw_pos.le
  have hpow_ne : w ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hw_pos (-α)).ne'
  have hpow1_eq : w ^ (-(α + 1)) = w⁻¹ * w ^ (-α) := by
    rw [neg_add, Real.rpow_add hw_pos, Real.rpow_neg_one, mul_comm]
  have hid_s : s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a)) =
      4 * ((w * denInt (α + 1) b h w - α * denInt α b h w) / (w ^ (-(α + 1)) * truncH h w⁻¹)) /
        (denInt α b h w / (w ^ (-α) * truncH h w⁻¹)) := by
    have hα_def : (p : ℝ) / 2 + a = α := rfl
    rw [shrinkageFactor_eq_two_mul hs, hα_def]
    have hs_eq : s = 2 * w := by dsimp [w]; ring
    have hp_eq : (p : ℝ) + 2 * a = 2 * α := by dsimp [α]; ring
    rw [hs_eq, hp_eq, hpow1_eq]
    field_simp [hw_pos.ne', hden_pos.ne', hh_ne, hpow_ne]
    ring
  rw [hid_s]
  have hdiv_ge : ((ε / 2) * Real.Gamma (α + 1)) / (2 * Real.Gamma α) ≤
      ((w * denInt (α + 1) b h w - α * denInt α b h w) / (w ^ (-(α + 1)) * truncH h w⁻¹)) /
        (denInt α b h w / (w ^ (-α) * truncH h w⁻¹)) :=
    (div_le_div_of_nonneg_left (mul_nonneg (half_pos hε).le hG1_pos.le) htd_pos htd_le).trans
      (div_le_div_of_nonneg_right htn htd_pos.le)
  have h4 : 4 * (((ε / 2) * Real.Gamma (α + 1)) / (2 * Real.Gamma α)) = ε * α := by
    rw [Real.Gamma_add_one hα.ne']
    field_simp [hG_pos.ne']
    ring
  calc
    ε * α = 4 * (((ε / 2) * Real.Gamma (α + 1)) / (2 * Real.Gamma α)) := h4.symm
    _ ≤ 4 * (((w * denInt (α + 1) b h w - α * denInt α b h w) / (w ^ (-(α + 1)) * truncH h w⁻¹)) /
          (denInt α b h w / (w ^ (-α) * truncH h w⁻¹))) :=
        mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
    _ = 4 * ((w * denInt (α + 1) b h w - α * denInt α b h w) / (w ^ (-(α + 1)) * truncH h w⁻¹)) /
          (denInt α b h w / (w ^ (-α) * truncH h w⁻¹)) := by ring

private theorem eventually_linear_lower_shrinkageFactor_zero {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hα0 : (p : ℝ) / 2 + a = 0)
    (hint : IntegrableOn (fun κ ↦ κ⁻¹ * h κ) (Set.Ioo 0 1)) :
    ∃ c > 0, ∀ᶠ s in atTop,
      c ≤ s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a)) := by
  have hL_top : Asymptotics.IsSlowlyVarying (fun x ↦ truncH h x⁻¹) :=
    Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp (isSlowlyVaryingAtZero_truncH H)
  let D₀ : ℝ := denInt 0 b h 0
  have hD₀_pos : 0 < D₀ := denInt_pos H (Or.inr ⟨rfl, hint⟩) le_rfl
  have hpot := hL_top.tendsto_rpow_mul_atTop ((measurable_truncH H).comp measurable_inv) zero_lt_one
  have hev_w : ∀ᶠ w in atTop,
      1 / 2 ≤ w * denInt 1 b h w / truncH h w⁻¹ ∧ D₀ ≤ w * truncH h w⁻¹ := by
    filter_upwards
      [(tendsto_one_mul_denInt_one H).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hpot.eventually_ge_atTop D₀] with w h1 h2
    rw [Real.rpow_one] at h2
    exact ⟨h1.le, h2⟩
  refine ⟨1, zero_lt_one, ?_⟩
  have hhalf : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ),
    hhalf.eventually hev_w] with s hs hs2 ⟨hnum_ge, hwh_ge⟩
  set w := s / 2
  have hw_pos : 0 < w := half_pos hs
  have hh_pos : 0 < truncH h w⁻¹ :=
    truncH_pos H ⟨inv_pos.mpr hw_pos, inv_le_one_of_one_le₀ (by dsimp [w]; linarith)⟩
  have hden_pos : 0 < denInt 0 b h w := denInt_pos H (Or.inr ⟨rfl, hint⟩) hw_pos.le
  have hden_le : denInt 0 b h w ≤ D₀ := by
    dsimp only [D₀]
    rw [denInt, denInt, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (integrableOn_exp_rpow_sub_mul_h H (Or.inr ⟨rfl, hint⟩) hw_pos.le)
      (integrableOn_exp_rpow_sub_mul_h H (Or.inr ⟨rfl, hint⟩) le_rfl) measurableSet_Ioo
      fun κ hκ ↦ ?_
    have hexp_le : Real.exp (-κ * w) ≤ Real.exp (-κ * 0) :=
      Real.exp_le_exp.mpr (by nlinarith [hκ.1])
    have hfac : 0 ≤ κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr hκ.2).le _)) (H.h_pos (Set.Ioo_subset_Ioc_self hκ)).le
    calc
      Real.exp (-κ * w) * κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ
        = Real.exp (-κ * w) * (κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ) := by ring
      _ ≤ Real.exp (-κ * 0) * (κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ) :=
          mul_le_mul_of_nonneg_right hexp_le hfac
      _ = Real.exp (-κ * 0) * κ ^ ((0 : ℝ) - 1) * (1 - κ) ^ (b - 1) * h κ := by ring
  have hid_s : s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a)) =
      4 * ((w * truncH h w⁻¹) * (w * denInt 1 b h w / truncH h w⁻¹)) / denInt 0 b h w := by
    rw [shrinkageFactor_eq_two_mul hs, hα0, zero_add]
    have hp_eq : (p : ℝ) + 2 * a = 0 := by linarith
    have hs_eq : s = 2 * w := by dsimp [w]; ring
    rw [hp_eq, sub_zero, hs_eq]
    field_simp [hh_pos.ne', hden_pos.ne']
    ring
  rw [hid_s]
  have hprod_ge : D₀ * (1 / 2) ≤ (w * truncH h w⁻¹) * (w * denInt 1 b h w / truncH h w⁻¹) :=
    mul_le_mul hwh_ge hnum_ge (by norm_num) (hD₀_pos.le.trans hwh_ge)
  have hdiv_ge : 4 * (D₀ * (1 / 2)) / D₀ ≤
      4 * ((w * truncH h w⁻¹) * (w * denInt 1 b h w / truncH h w⁻¹)) / denInt 0 b h w :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge (by norm_num)) hD₀_pos.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))) hden_pos hden_le)
  have hval : 4 * (D₀ * (1 / 2)) / D₀ = 2 := by field_simp [hD₀_pos.ne']; norm_num
  linarith

/-- Lemma 3.2, Part 2 (`\label{lem.non.monotonicity2}`, `\eqref{b.h}`): under
`1 - b + \liminf_{\kappa \to 0^+} h'(\kappa)/h(\kappa) > 0`, the shrinkage factor `\phi(s)`
approaches `p + 2a` strictly from above (`\liminf_{s \to \infty} s(\phi(s) - (p + 2a)) > 0`)
and is neither monotone non-decreasing nor monotone non-increasing on `(0, \infty)`. -/
theorem not_monotone_shrinkageFactor_of_liminf_pos {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hlim : (0 : EReal) < ((1 - b : ℝ) : EReal) +
      liminf (fun κ ↦ ((deriv h κ / h κ : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))) :
    (∃ c > 0, ∀ᶠ s in atTop,
      c ≤ s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a))) ∧
      ¬ MonotoneOn (shrinkageFactor p a b h) (Set.Ioi 0) ∧
      ¬ AntitoneOn (shrinkageFactor p a b h) (Set.Ioi 0) := by
  have hev_c : ∃ c > 0, ∀ᶠ s in atTop,
      c ≤ s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a)) := by
    rcases marginalFiniteCond_alpha hfin with hα | ⟨hα0, hint⟩
    · exact eventually_linear_lower_shrinkageFactor_pos H hα hlim
    · exact eventually_linear_lower_shrinkageFactor_zero H hα0 hint
  refine ⟨hev_c, ?_, ?_⟩
  · intro hmono
    obtain ⟨c, hc, hev⟩ := hev_c
    obtain ⟨s₁, hs₁_pos, hs₁_bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
    have hgt : (p : ℝ) + 2 * a < shrinkageFactor p a b h s₁ := by
      have hdiv : 0 < c / s₁ := div_pos hc hs₁_pos
      have hle : c / s₁ ≤ shrinkageFactor p a b h s₁ - ((p : ℝ) + 2 * a) :=
        (div_le_iff₀' hs₁_pos).mpr hs₁_bound
      linarith
    obtain ⟨s₂, hs₂_ge, hs₂_lt⟩ := ((eventually_ge_atTop s₁).and
      ((tendsto_shrinkageFactor_atTop H hfin).eventually (gt_mem_nhds hgt))).exists
    exact (hmono hs₁_pos (hs₁_pos.trans_le hs₂_ge) hs₂_ge).not_gt hs₂_lt
  · intro hanti
    obtain ⟨hy₁_pos, _⟩ := shrinkageFactor_pos_and_le H hfin zero_lt_one
    set s : ℝ := min (1 / 2) (shrinkageFactor p a b h 1 / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hy₁_pos)
    obtain ⟨_, hφs_le⟩ := shrinkageFactor_pos_and_le H hfin hs_pos
    have hanti_le := hanti hs_pos zero_lt_one ((min_le_left _ _).trans (by norm_num))
    linarith [min_le_right (1 / 2 : ℝ) (shrinkageFactor p a b h 1 / 2)]

/-- Corollary remark to Lemma 3.2 (lines 702--712): if `H(\kappa) = \kappa h'(\kappa)/h(\kappa)`
is monotone non-decreasing on `[0, 1]`, then the shrinkage factor `\phi(s)` approaches `p + 2a`
strictly from above and is neither monotone non-decreasing nor monotone non-increasing on
`(0, \infty)`. -/
theorem not_monotone_shrinkageFactor_of_monotone_logDerivRatio {p : ℕ} {a b : ℝ} {h : ℝ → ℝ}
    (H : RegularPriorAssumptions a b h) (hfin : MarginalFiniteCond p a h)
    (hH_mono : MonotoneOn (logDerivRatio h) (Set.Icc 0 1)) :
    (∃ c > 0, ∀ᶠ s in atTop,
      c ≤ s * (shrinkageFactor p a b h s - ((p : ℝ) + 2 * a))) ∧
      ¬ MonotoneOn (shrinkageFactor p a b h) (Set.Ioi 0) ∧
      ¬ AntitoneOn (shrinkageFactor p a b h) (Set.Ioi 0) := by
  have hnonneg : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : EReal) ≤ ((deriv h κ / h κ : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ hκ
    have hle := hH_mono (left_mem_Icc.mpr zero_le_one) ⟨hκ.1.le, hκ.2.le⟩ hκ.1.le
    rw [logDerivRatio_zero, logDerivRatio_of_ne_zero h hκ.1.ne', mul_div_assoc] at hle
    exact EReal.coe_nonneg.mpr (nonneg_of_mul_nonneg_right hle hκ.1)
  have hlim_nonneg : (0 : EReal) ≤
      liminf (fun κ ↦ ((deriv h κ / h κ : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
    le_liminf_of_le (by isBoundedDefault) hnonneg
  have hlim : (0 : EReal) < ((1 - b : ℝ) : EReal) +
      liminf (fun κ ↦ ((deriv h κ / h κ : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) :=
    add_pos_of_pos_of_nonneg (EReal.coe_pos.mpr (sub_pos.mpr H.b_lt_one)) hlim_nonneg
  exact not_monotone_shrinkageFactor_of_liminf_pos H hfin hlim

end Papers.arxiv_2308_09339
