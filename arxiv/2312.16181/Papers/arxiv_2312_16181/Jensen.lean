module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "On generalized Li-Yau inequalities", arXiv:2312.16181,
https://arxiv.org/abs/2312.16181. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2312.16181/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Jensen's Inequality via Hölder's Inequality

This module formalizes Jensen's inequality for weighted $L^p$ norms and its quadratic special
case proved via Hölder's inequality in Li-Chang Hung, *On generalized Li-Yau inequalities*
(`arXiv:2312.16181v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_16181

open MeasureTheory

private theorem abs_mul_eq_rpow_split {a b p q : ℝ} (hpq : p.HolderConjugate q) :
    |a * b| = (|a| * |b| ^ (1 / p)) * |b| ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hpq_sum : 1 / p + 1 / q = 1 := by
    simpa only [one_div] using hpq.inv_add_inv_eq_one
  rw [abs_mul, mul_assoc, ← Real.rpow_add' (abs_nonneg b) (by linarith), hpq_sum, Real.rpow_one]

private theorem rpow_mul_rpow_inv_self {a b p : ℝ} (hp : 0 < p) :
    (|a| * |b| ^ (1 / p)) ^ p = |a| ^ p * |b| := by
  rw [Real.mul_rpow (abs_nonneg a) (Real.rpow_nonneg (abs_nonneg b) _),
    ← Real.rpow_mul (abs_nonneg b), one_div_mul_cancel hp.ne', Real.rpow_one]

private theorem memLp_abs_mul_rpow_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hfg_int : Integrable (fun x ↦ |f x| ^ p * |g x|) μ) :
    MemLp (fun x ↦ |f x| * |g x| ^ (1 / p)) (ENNReal.ofReal p) μ := by
  let h : α → ℝ := fun x ↦ |f x| * |g x| ^ (1 / p)
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hh_pow : ∀ x, h x ^ p = |f x| ^ p * |g x| := fun x ↦ rpow_mul_rpow_inv_self hp
  have hh_eq : h = fun x ↦ (|f x| ^ p * |g x|) ^ (1 / p) := by
    funext x
    rw [← hh_pow x, one_div, Real.rpow_rpow_inv (hh_nonneg x) hp.ne']
  have hh_meas : AEStronglyMeasurable h μ := by
    rw [hh_eq]
    exact (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      hfg_int.aestronglyMeasurable
  have hh_int_pow : Integrable (fun x ↦ ‖h x‖ ^ (ENNReal.ofReal p).toReal) μ := by
    have h_eq_fn : (fun x ↦ ‖h x‖ ^ (ENNReal.ofReal p).toReal) = fun x ↦ |f x| ^ p * |g x| := by
      funext x
      rw [Real.norm_of_nonneg (hh_nonneg x), ENNReal.toReal_ofReal hp.le, hh_pow x]
    rw [h_eq_fn]
    exact hfg_int
  exact (integrable_norm_rpow_iff hh_meas (by simp [hp]) ENNReal.ofReal_ne_top).mp hh_int_pow

private theorem memLp_abs_rpow_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {q : ℝ} (hq : 0 < q) (hg_int : Integrable g μ) :
    MemLp (fun x ↦ |g x| ^ (1 / q)) (ENNReal.ofReal q) μ := by
  let h : α → ℝ := fun x ↦ |g x| ^ (1 / q)
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hg_abs_int : Integrable (fun x ↦ |g x|) μ := by
    simpa only [Real.norm_eq_abs] using hg_int.norm
  have hh_meas : AEStronglyMeasurable h μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      hg_abs_int.aestronglyMeasurable
  have hh_int_pow : Integrable (fun x ↦ ‖h x‖ ^ (ENNReal.ofReal q).toReal) μ := by
    have h_eq_fn : (fun x ↦ ‖h x‖ ^ (ENNReal.ofReal q).toReal) = fun x ↦ |g x| := by
      funext x
      rw [Real.norm_of_nonneg (hh_nonneg x), ENNReal.toReal_ofReal hq.le,
        ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hq.ne', Real.rpow_one]
    rw [h_eq_fn]
    exact hg_abs_int
  exact (integrable_norm_rpow_iff hh_meas (by simp [hq]) ENNReal.ofReal_ne_top).mp hh_int_pow

/-- Weighted Jensen inequality for $L^p$ norms ($p \ge 1$) proved via Hölder's inequality: if
$\int |g|\,d\mu = 1$, then $(\int |fg|\,d\mu)^p \le \int |f|^p |g|\,d\mu$. -/
theorem jensen_abs_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun x ↦ |f x| ^ p * |g x|) μ)
    (hg_norm : ∫ x, |g x| ∂μ = 1) :
    (∫ x, |f x * g x| ∂μ) ^ p ≤ ∫ x, |f x| ^ p * |g x| ∂μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have h_int_eq : ∫ x, |f x * g x| ∂μ = ∫ x, |f x| ^ (1 : ℝ) * |g x| ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_mul, Real.rpow_one]
    rw [Real.rpow_one, h_int_eq]
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
    have hp_pos : 0 < p := hpq.pos
    have hq_pos : 0 < q := hpq.symm.pos
    have h_split : ∫ x, |f x * g x| ∂μ =
        ∫ x, (|f x| * |g x| ^ (1 / p)) * |g x| ^ (1 / q) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact abs_mul_eq_rpow_split hpq
    have h_holder : ∫ x, (|f x| * |g x| ^ (1 / p)) * |g x| ^ (1 / q) ∂μ ≤
        (∫ x, (|f x| * |g x| ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
          (∫ x, (|g x| ^ (1 / q)) ^ q ∂μ) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (memLp_abs_mul_rpow_inv hp_pos hfg_int)
        (memLp_abs_rpow_inv hq_pos hg_int)
    have h_lhs_simp : ∫ x, (|f x| * |g x| ^ (1 / p)) ^ p ∂μ = ∫ x, |f x| ^ p * |g x| ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact rpow_mul_rpow_inv_self hp_pos
    have h_rhs_simp : ∫ x, (|g x| ^ (1 / q)) ^ q ∂μ = ∫ x, |g x| ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    have h_le_rpow : ∫ x, |f x * g x| ∂μ ≤ (∫ x, |f x| ^ p * |g x| ∂μ) ^ (1 / p) := by
      calc
        ∫ x, |f x * g x| ∂μ
            = ∫ x, (|f x| * |g x| ^ (1 / p)) * |g x| ^ (1 / q) ∂μ := h_split
        _ ≤ (∫ x, (|f x| * |g x| ^ (1 / p)) ^ p ∂μ) ^ (1 / p) *
              (∫ x, (|g x| ^ (1 / q)) ^ q ∂μ) ^ (1 / q) := h_holder
        _ = (∫ x, |f x| ^ p * |g x| ∂μ) ^ (1 / p) * (1 : ℝ) ^ (1 / q) := by
              rw [h_lhs_simp, h_rhs_simp, hg_norm]
        _ = (∫ x, |f x| ^ p * |g x| ∂μ) ^ (1 / p) := by
              rw [Real.one_rpow, mul_one]
    have h_int_nonneg : 0 ≤ ∫ x, |f x * g x| ∂μ :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have h_rhs_nonneg : 0 ≤ ∫ x, |f x| ^ p * |g x| ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
    calc
      (∫ x, |f x * g x| ∂μ) ^ p
          ≤ ((∫ x, |f x| ^ p * |g x| ∂μ) ^ (1 / p)) ^ p :=
            Real.rpow_le_rpow h_int_nonneg h_le_rpow hp_pos.le
      _ = ∫ x, |f x| ^ p * |g x| ∂μ := by
            rw [one_div]
            exact Real.rpow_inv_rpow h_rhs_nonneg hp_pos.ne'

/-- Quadratic special case of Jensen's inequality for a normalized nonnegative weight $w$:
$(\int f w\,d\mu)^2 \le \int f^2 w\,d\mu$. -/
theorem sq_integral_mul_le_integral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w : α → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w μ)
    (hfw_int : Integrable (fun x ↦ f x ^ 2 * w x) μ)
    (hw_norm : ∫ x, w x ∂μ = 1) :
    (∫ x, f x * w x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 * w x ∂μ := by
  have hw_norm' : ∫ x, |w x| ∂μ = 1 := by
    have h_eq : (fun x ↦ |w x|) = w := funext fun x ↦ abs_of_nonneg (hw_nonneg x)
    rw [h_eq]
    exact hw_norm
  have hfw_eq : (fun x ↦ |f x| ^ (2 : ℝ) * |w x|) = fun x ↦ f x ^ 2 * w x := by
    funext x
    rw [Real.rpow_two, sq_abs, abs_of_nonneg (hw_nonneg x)]
  have hfw_int' : Integrable (fun x ↦ |f x| ^ (2 : ℝ) * |w x|) μ := by
    rw [hfw_eq]
    exact hfw_int
  have h_jensen : (∫ x, |f x * w x| ∂μ) ^ (2 : ℝ) ≤ ∫ x, |f x| ^ (2 : ℝ) * |w x| ∂μ :=
    jensen_abs_mul_le (by norm_num : (1 : ℝ) ≤ 2) hw_int hfw_int' hw_norm'
  rw [Real.rpow_two, hfw_eq] at h_jensen
  have h_abs_sq : (∫ x, f x * w x ∂μ) ^ 2 ≤ (∫ x, |f x * w x| ∂μ) ^ 2 := by
    rw [← sq_abs (∫ x, f x * w x ∂μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
  exact h_abs_sq.trans h_jensen

end Papers.arxiv_2312_16181
