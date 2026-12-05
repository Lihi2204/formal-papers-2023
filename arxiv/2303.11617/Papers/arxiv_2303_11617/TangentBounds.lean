module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2303_11617.CPWLisation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Tangent Error Bounds (`arXiv:2303.11617`, Lemma 2 `\label{lem:bound}`)

Formalization of repaired Lemma 2 for `L^p` (`0 < p < ∞` and `p = ∞`)
tangent approximation errors `‖ρ - T[ρ, x, y]‖_{L^p(J)}` and
`‖ρ' - T[ρ, x, y]'‖_{L^p(J)}` on compatible subintervals `J = (x, y)`:

- Pointwise quadratic value bounds (`abs_sub_twoTangentApprox_le`) and a.e. linear derivative
  bounds (`abs_deriv_sub_twoTangentApprox_le_ae`) on bounded intervals;
- Global `L^∞` derivative bound `‖ρ' - T[ρ, x, y]'‖_{L^∞(J)} ≤ ‖ρ''‖_{L^1(J)}` for all
  `ρ ∈ \mathcal{A}^\alpha` (`α > 0`) and all `J = (x, y) ⊂ ℝ`
  (`eLpNorm_top_deriv_sub_twoTangentApprox_le`);
- Repaired Lemma 2 for bounded intervals with interior pinching (`lem_bound_of_pinched`:
  `m ≤ |ρ''| ≤ M`) or endpoint analytic-zero power-law curvature (`lem_bound_of_left_power` and
  `lem_bound_of_right_power`: `c₁ (t - a)^n ≤ |ρ''(t)| ≤ c₂ (t - a)^n` and its right-endpoint
  reflection).

The global Lemma 2 instantiations (including unbounded subintervals) for `Real.tanh` and
`reluSmoothSqrt ε` (`ε > 0`), together with the unbounded `C^∞` counterexample showing general
failure of Lemma 2 on non-compact intervals, are proved in `TanhTangentBounds.lean`,
`ReluSqrtTangentBounds.lean`, and `UnboundedCounterexample.lean`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 55–70.
- `src/9.proofs.tex`: lines 14–62.

## Formalization Notes

- Lemma 2 (`4.cpwlisation.tex` lines 55–67, `9.proofs.tex` lines 14–62) fails globally on
  unbounded compatible intervals for general `ρ ∈ \mathcal{A}^\alpha` (a `C^∞` counterexample is
  formalized in `UnboundedCounterexample.lean`), contains a typo `B_q(\rho)` for `B_p(\rho)` on
  line 60, and asserts diagonal continuity of the normalized error ratio at endpoint zeros of order
  `k > 2`. Here the lemma is proved on general regularity-controlled bounded intervals (covering
  both interior pinched regions and finite-order endpoint zeros) and globally for the `L^∞`
  derivative norm.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Pointwise Tangent Value and Derivative Bounds -/

section PointwiseBounds

lemma abs_deriv_sub_deriv_left_le {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc x y) : |deriv ρ t - deriv ρ x| ≤ M * (t - x) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hxt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ρ) (deriv (deriv ρ)) hxt
      hρ.continuous_deriv.continuousOn (fun s _ ↦ (hρ.diff_two s).hasDerivAt)
    have hden : 0 < t - x := sub_pos.mpr hxt
    have hdiff : deriv ρ t - deriv ρ x = deriv (deriv ρ) c * (t - x) := by
      rw [hslope, div_mul_cancel₀ _ hden.ne']
    rw [hdiff, abs_mul, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨hc.1, hc.2.trans_le ht.2⟩) hden.le

lemma abs_deriv_sub_deriv_right_le {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc x y) : |deriv ρ t - deriv ρ y| ≤ M * (y - t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hty
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ρ) (deriv (deriv ρ)) hty
      hρ.continuous_deriv.continuousOn (fun s _ ↦ (hρ.diff_two s).hasDerivAt)
    have hden : 0 < y - t := sub_pos.mpr hty
    have hdiff : deriv ρ t - deriv ρ y = -(deriv (deriv ρ) c * (y - t)) := by
      have : deriv ρ y - deriv ρ t = deriv (deriv ρ) c * (y - t) := by
        rw [hslope, div_mul_cancel₀ _ hden.ne']
      linarith
    rw [hdiff, abs_neg, abs_mul, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨ht.1.trans_lt hc.1, hc.2⟩) hden.le

lemma abs_sub_extTangent_left_le {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc x y) :
    |ρ t - extTangent ρ x t| ≤ (M / 2) * (t - x) ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hxt
  · simp
  · let D : ℝ := ρ t - extTangent ρ x t
    let φ : ℝ → ℝ := fun s ↦ (ρ s - extTangent ρ x s) * (t - x) ^ 2 - D * (s - x) ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc x t) :=
      (((hρ.continuous.sub (continuous_extTangent ρ x)).mul continuous_const).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn
    have hφ_x : φ x = 0 := by simp [φ]
    have hφ_t : φ t = 0 := by dsimp [φ, D]; ring
    have hφ_deriv : ∀ s ∈ Set.Ioo x t,
        HasDerivAt φ ((deriv ρ s - deriv ρ x) * (t - x) ^ 2 - D * (2 * (s - x))) s := by
      intro s _
      have hd1 : HasDerivAt (fun u ↦ ρ u - extTangent ρ x u) (deriv ρ s - deriv ρ x) s := by
        simpa [extSlope_coe] using (hρ.diff_one s).hasDerivAt.fun_sub (hasDerivAt_extTangent ρ x s)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u - x) ^ 2) (2 * (s - x)) s := by
        convert ((hasDerivAt_id' s).sub_const x).fun_pow 2 using 1; ring
      exact (hd1.mul_const _).fun_sub (hd2.const_mul D)
    obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hxt hφ_cont (hφ_x.trans hφ_t.symm) hφ_deriv
    have hcx : 0 < c - x := sub_pos.mpr hc.1
    have hc_mem : c ∈ Set.Icc x y := ⟨hc.1.le, hc.2.le.trans ht.2⟩
    have hdc := abs_deriv_sub_deriv_left_le hρ hbound hc_mem
    have hDeq : 2 * (c - x) * |D| = |deriv ρ c - deriv ρ x| * (t - x) ^ 2 := by
      have h1 : D * (2 * (c - x)) = (deriv ρ c - deriv ρ x) * (t - x) ^ 2 := by linarith
      have hpos : 0 < 2 * (c - x) := by linarith
      calc 2 * (c - x) * |D| = |(2 * (c - x)) * D| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |D * (2 * (c - x))| := by rw [mul_comm]
        _ = |(deriv ρ c - deriv ρ x) * (t - x) ^ 2| := by rw [h1]
        _ = |deriv ρ c - deriv ρ x| * (t - x) ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (t - x))]
    have hmul : 2 * (c - x) * |D| ≤ 2 * (c - x) * ((M / 2) * (t - x) ^ 2) := by
      rw [hDeq]
      calc |deriv ρ c - deriv ρ x| * (t - x) ^ 2
          ≤ (M * (c - x)) * (t - x) ^ 2 := mul_le_mul_of_nonneg_right hdc (sq_nonneg _)
        _ = 2 * (c - x) * ((M / 2) * (t - x) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul (by linarith)

lemma abs_sub_extTangent_right_le {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc x y) :
    |ρ t - extTangent ρ y t| ≤ (M / 2) * (y - t) ^ 2 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hty
  · simp
  · let D : ℝ := ρ t - extTangent ρ y t
    let φ : ℝ → ℝ := fun s ↦ (ρ s - extTangent ρ y s) * (y - t) ^ 2 - D * (y - s) ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc t y) :=
      (((hρ.continuous.sub (continuous_extTangent ρ y)).mul continuous_const).sub
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn
    have hφ_t : φ t = 0 := by dsimp [φ, D]; ring
    have hφ_y : φ y = 0 := by simp [φ]
    have hφ_deriv : ∀ s ∈ Set.Ioo t y,
        HasDerivAt φ ((deriv ρ s - deriv ρ y) * (y - t) ^ 2 + D * (2 * (y - s))) s := by
      intro s _
      have hd1 : HasDerivAt (fun u ↦ ρ u - extTangent ρ y u) (deriv ρ s - deriv ρ y) s := by
        simpa [extSlope_coe] using (hρ.diff_one s).hasDerivAt.fun_sub (hasDerivAt_extTangent ρ y s)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (y - u) ^ 2) (-(2 * (y - s))) s := by
        convert (((hasDerivAt_id' s).const_sub y).fun_pow 2) using 1; ring
      convert (hd1.mul_const _).fun_sub (hd2.const_mul D) using 1; ring
    obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hty hφ_cont (hφ_t.trans hφ_y.symm) hφ_deriv
    have hcy : 0 < y - c := sub_pos.mpr hc.2
    have hc_mem : c ∈ Set.Icc x y := ⟨ht.1.trans hc.1.le, hc.2.le⟩
    have hdc := abs_deriv_sub_deriv_right_le hρ hbound hc_mem
    have hDeq : 2 * (y - c) * |D| = |deriv ρ c - deriv ρ y| * (y - t) ^ 2 := by
      have h1 : D * (2 * (y - c)) = -(deriv ρ c - deriv ρ y) * (y - t) ^ 2 := by linarith
      have hpos : 0 < 2 * (y - c) := by linarith
      calc 2 * (y - c) * |D| = |(2 * (y - c)) * D| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |D * (2 * (y - c))| := by rw [mul_comm]
        _ = |-(deriv ρ c - deriv ρ y) * (y - t) ^ 2| := by rw [h1]
        _ = |deriv ρ c - deriv ρ y| * (y - t) ^ 2 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (y - t))]
    have hmul : 2 * (y - c) * |D| ≤ 2 * (y - c) * ((M / 2) * (y - t) ^ 2) := by
      rw [hDeq]
      calc |deriv ρ c - deriv ρ y| * (y - t) ^ 2
          ≤ (M * (y - c)) * (y - t) ^ 2 := mul_le_mul_of_nonneg_right hdc (sq_nonneg _)
        _ = 2 * (y - c) * ((M / 2) * (y - t) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul (by linarith)

lemma abs_sub_twoTangentApprox_le {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc x y) :
    |ρ t - twoTangentApprox ρ x y t| ≤ (M / 2) * (y - x) ^ 2 := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with rfl | hxy
  · obtain rfl : t = x := le_antisymm ht.2 ht.1
    rw [twoTangentApprox_def]; split_ifs <;> simp
  · have hM : 0 ≤ M := (abs_nonneg _).trans
      (hbound ((x + y) / 2) ⟨by linarith, by linarith⟩)
    rw [twoTangentApprox_def]
    split_ifs
    · refine (abs_sub_extTangent_left_le hρ hbound ht).trans ?_
      have h1 : t - x ≤ y - x := by linarith [ht.2]
      have h0 : 0 ≤ t - x := sub_nonneg.mpr ht.1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by linarith)
    · refine (abs_sub_extTangent_right_le hρ hbound ht).trans ?_
      have h1 : y - t ≤ y - x := by linarith [ht.1]
      have h0 : 0 ≤ y - t := sub_nonneg.mpr ht.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by linarith)

lemma ae_deriv_twoTangentApprox_eq (ρ : ℝ → ℝ) (x y : EReal) (s : Set ℝ) :
    ∀ᵐ t ∂(volume.restrict s),
      deriv (twoTangentApprox ρ x y) t =
        if t < tangentCross ρ x y then extSlope ρ x else extSlope ρ y := by
  have hne : ∀ᵐ t ∂(volume.restrict s), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton (tangentCross ρ x y))
  refine hne.mono fun t ht ↦ ?_
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [hlt, ↓reduceIte]; exact (hasDerivAt_twoTangentApprox_of_lt hlt).deriv
  · simp only [hgt.not_gt, ↓reduceIte]; exact (hasDerivAt_twoTangentApprox_of_gt hgt).deriv

lemma aestronglyMeasurable_deriv_twoTangentApprox (ρ : ℝ → ℝ) (x y : EReal) (s : Set ℝ) :
    AEStronglyMeasurable (deriv (twoTangentApprox ρ x y)) (volume.restrict s) := by
  have hm : Measurable fun t : ℝ ↦
      if t < tangentCross ρ x y then extSlope ρ x else extSlope ρ y :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  exact hm.aestronglyMeasurable.congr (EventuallyEq.symm (ae_deriv_twoTangentApprox_eq ρ x y s))

lemma abs_deriv_sub_twoTangentApprox_le_ae {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {x y M : ℝ} (hM : 0 ≤ M) (hbound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo x y)),
      |deriv ρ t - deriv (twoTangentApprox ρ x y) t| ≤ M * (y - x) := by
  have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioo x y)), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with t ht htc
  have htcc : t ∈ Set.Icc x y := Set.Ioo_subset_Icc_self ht
  rcases lt_or_gt_of_ne htc with hlt | hgt
  · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv, extSlope_coe]
    exact (abs_deriv_sub_deriv_left_le hρ hbound htcc).trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM)
  · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv, extSlope_coe]
    exact (abs_deriv_sub_deriv_right_le hρ hbound htcc).trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hM)

end PointwiseBounds

/-! ### Global `L^\infty` Derivative Bound (`B_\infty = 1`) -/

section GlobalLInfDeriv

private lemma deriv_neg_apply {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  simpa [Function.comp_def] using ((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).deriv

private lemma secondDeriv_neg_apply {ρ : ℝ → ℝ}
    (h₁ : Differentiable ℝ ρ) (h₂ : Differentiable ℝ (deriv ρ)) (x : ℝ) :
    deriv (deriv (fun t ↦ ρ (-t))) x = deriv (deriv ρ) (-x) := by
  rw [show deriv (fun t ↦ ρ (-t)) = fun t ↦ -deriv ρ (-t) from funext (deriv_neg_apply h₁)]
  simpa [Function.comp_def] using ((h₂ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg.deriv

private lemma deriv_sub_slantSlopePos_eq_neg_integral {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (t : ℝ) :
    deriv ρ t - slantSlopePos ρ = -∫ s in Set.Ioi t, deriv (deriv ρ) s := by
  have hint : IntegrableOn (deriv (deriv ρ)) (Set.Ioi t) :=
    (integrable_secondDeriv hα hρ).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ ↦ (hρ.diff_two s).hasDerivAt) hint (tendsto_deriv_atTop_slantSlopePos hα hρ)
  linarith

private lemma deriv_sub_slantSlopeNeg_eq_integral {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (t : ℝ) :
    deriv ρ t - slantSlopeNeg ρ = ∫ s in Set.Iic t, deriv (deriv ρ) s := by
  have hpos := deriv_sub_slantSlopePos_eq_neg_integral hα hρ.comp_neg (-t)
  rw [deriv_neg_apply hρ.diff_one (-t), neg_neg, slantSlopePos_comp_neg hρ] at hpos
  have hpre : (fun s : ℝ ↦ -s) ⁻¹' Set.Iio t = Set.Ioi (-t) := by ext s; simp
  have heq : ∫ s in Set.Ioi (-t), deriv (deriv fun u ↦ ρ (-u)) s =
      ∫ s in Set.Iic t, deriv (deriv ρ) s := by
    have hcongr : ∫ s in Set.Ioi (-t), deriv (deriv fun u ↦ ρ (-u)) s =
        ∫ s in Set.Ioi (-t), deriv (deriv ρ) (-s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
        secondDeriv_neg_apply hρ.diff_one hρ.diff_two s
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (deriv (deriv ρ)) (Set.Iio t)
    rw [hcongr, ← hpre, hmp, MeasureTheory.restrict_Iio_eq_restrict_Iic]
  rw [heq] at hpos
  linarith

/-- Global `L^∞` derivative bound for `twoTangentApprox`: for all `α > 0`, `ρ ∈ \mathcal{A}^\alpha`,
and all extended open intervals `J = (x, y) ⊂ ℝ`, `‖ρ' - T[ρ, x, y]'‖_{L^∞(J)} ≤ ‖ρ''‖_{L^1(J)}`. -/
theorem eLpNorm_top_deriv_sub_twoTangentApprox_le {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) (x y : EReal) :
    eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) ⊤
        (volume.restrict (erealIoo x y)) ≤
      eLpNorm (deriv (deriv ρ)) 1 (volume.restrict (erealIoo x y)) := by
  have hint_all : IntegrableOn (deriv (deriv ρ)) (erealIoo x y) :=
    (integrable_secondDeriv hα hρ).integrableOn
  have hm_diff : AEStronglyMeasurable (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t)
      (volume.restrict (erealIoo x y)) :=
    hρ.continuous_deriv.aestronglyMeasurable.sub
      (aestronglyMeasurable_deriv_twoTangentApprox ρ x y (erealIoo x y))
  rw [eLpNorm_exponent_top hm_diff, eLpNorm_one_eq_lintegral_eNorm
    (measurable_secondDeriv hρ).aestronglyMeasurable]
  have heq_l1 : ∫⁻ s in erealIoo x y, ‖deriv (deriv ρ) s‖ₑ =
      ENNReal.ofReal (∫ s in erealIoo x y, |deriv (deriv ρ) s|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_all]
    simp [Real.norm_eq_abs]
  rw [heq_l1]
  refine eLpNormEssSup_le_of_ae_bound ?_
  have hne : ∀ᵐ t ∂(volume.restrict (erealIoo x y)), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [ae_restrict_mem (isOpen_erealIoo x y).measurableSet, hne] with t ht htc
  rw [Real.norm_eq_abs]
  rcases lt_or_gt_of_ne htc with hlt | hgt
  · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv]
    cases x using EReal.rec with
    | bot =>
      rw [extSlope_bot, deriv_sub_slantSlopeNeg_eq_integral hα hρ t]
      calc |∫ s in Set.Iic t, deriv (deriv ρ) s|
          ≤ ∫ s in Set.Iic t, |deriv (deriv ρ) s| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv (deriv ρ))
        _ ≤ ∫ s in erealIoo ⊥ y, |deriv (deriv ρ) s| := by
            refine setIntegral_mono_set hint_all.norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun s hs ↦ ?_)
            exact ⟨EReal.bot_lt_coe s, (EReal.coe_le_coe_iff.mpr hs).trans_lt ht.2⟩
    | top => exact absurd ht.1 (not_lt_of_ge le_top)
    | coe r =>
      have hrt : r < t := EReal.coe_lt_coe_iff.mp ht.1
      rw [extSlope_coe, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hρ.diff_two s).hasDerivAt) (intervalIntegrable_secondDeriv hρ r t),
        intervalIntegral.integral_of_le hrt.le]
      calc |∫ s in Set.Ioc r t, deriv (deriv ρ) s|
          ≤ ∫ s in Set.Ioc r t, |deriv (deriv ρ) s| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv (deriv ρ))
        _ ≤ ∫ s in erealIoo (r : EReal) y, |deriv (deriv ρ) s| := by
            refine setIntegral_mono_set hint_all.norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun s hs ↦ ?_)
            exact ⟨EReal.coe_lt_coe_iff.mpr hs.1,
              (EReal.coe_le_coe_iff.mpr hs.2).trans_lt ht.2⟩
  · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv]
    cases y using EReal.rec with
    | bot => exact absurd ht.2 (not_lt_of_ge bot_le)
    | top =>
      rw [extSlope_top, deriv_sub_slantSlopePos_eq_neg_integral hα hρ t, abs_neg]
      calc |∫ s in Set.Ioi t, deriv (deriv ρ) s|
          ≤ ∫ s in Set.Ioi t, |deriv (deriv ρ) s| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv (deriv ρ))
        _ ≤ ∫ s in erealIoo x ⊤, |deriv (deriv ρ) s| := by
            refine setIntegral_mono_set hint_all.norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun s hs ↦ ?_)
            exact ⟨ht.1.trans (EReal.coe_lt_coe_iff.mpr hs), EReal.coe_lt_top s⟩
    | coe q =>
      have htq : t < q := EReal.coe_lt_coe_iff.mp ht.2
      rw [extSlope_coe, show deriv ρ t - deriv ρ q = -(deriv ρ q - deriv ρ t) by ring, abs_neg,
        ← intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hρ.diff_two s).hasDerivAt) (intervalIntegrable_secondDeriv hρ t q),
        intervalIntegral.integral_of_le htq.le, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      calc |∫ s in Set.Ioo t q, deriv (deriv ρ) s|
          ≤ ∫ s in Set.Ioo t q, |deriv (deriv ρ) s| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv (deriv ρ))
        _ ≤ ∫ s in erealIoo x (q : EReal), |deriv (deriv ρ) s| := by
            refine setIntegral_mono_set hint_all.norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun s hs ↦ ?_)
            exact ⟨ht.1.trans (EReal.coe_lt_coe_iff.mpr hs.1),
              EReal.coe_lt_coe_iff.mpr hs.2⟩

end GlobalLInfDeriv

/-! ### Repaired Lemma 2 on Bounded Power-Law and Pinched Intervals -/

section BoundedEndpointBounds

private lemma eLpNorm_secondDeriv_ge_of_left_power {ρ : ℝ → ℝ}
    {a c₁ x y r : ℝ} (hc₁ : 0 < c₁) (hr : 0 < r)
    (hax : a ≤ x) (hxy : x < y) (n : ℕ)
    (hlow : ∀ s ∈ Set.Ioo x y, c₁ * (s - a) ^ n ≤ |deriv (deriv ρ) s|) :
    ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-((n : ℝ) + r⁻¹)) * (y - a) ^ n * (y - x) ^ r⁻¹) ≤
      eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal r) (volume.restrict (Set.Ioo x y)) := by
  let m : ℝ := (x + y) / 2
  have hm_lt : m < y := by dsimp [m]; linarith
  have hx_lt_m : x < m := by dsimp [m]; linarith
  have hsub : Set.Ioo m y ⊆ Set.Ioo x y := fun s hs ↦ ⟨hx_lt_m.trans hs.1, hs.2⟩
  let C : ℝ := c₁ * ((y - a) / 2) ^ n
  have hC_pos : 0 < C := by
    have hya : 0 < y - a := by linarith
    positivity
  have hmono_meas := eLpNorm_mono_measure (deriv (deriv ρ)) (p := ENNReal.ofReal r)
    (Measure.restrict_mono hsub (le_refl (volume : Measure ℝ)))
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioo m y)), ‖C‖ ≤ ‖deriv (deriv ρ) s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsm : s ∈ Set.Ioo x y := hsub hs
    have hsa : (y - a) / 2 ≤ s - a := by dsimp [m] at hs; linarith [hs.1]
    have hpow : ((y - a) / 2) ^ n ≤ (s - a) ^ n :=
      pow_le_pow_left₀ (by linarith) hsa n
    rw [Real.norm_eq_abs, abs_of_pos hC_pos, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans (hlow s hsm)
  have hconst_le : eLpNorm (fun _ : ℝ ↦ C) (ENNReal.ofReal r) (volume.restrict (Set.Ioo m y)) ≤
      eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal r) (volume.restrict (Set.Ioo m y)) :=
    eLpNorm_mono_ae aestronglyMeasurable_const hae
  have hconst_eq : eLpNorm (fun _ : ℝ ↦ C) (ENNReal.ofReal r) (volume.restrict (Set.Ioo m y)) =
      ENNReal.ofReal (c₁ * (2 : ℝ) ^ (-((n : ℝ) + r⁻¹)) * (y - a) ^ n * (y - x) ^ r⁻¹) := by
    rw [eLpNorm_const' C (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal hr.le, one_div, Real.eNorm_eq_ofReal_abs, abs_of_pos hC_pos,
      ENNReal.ofReal_rpow_of_pos (by dsimp [m]; linarith : 0 < y - m),
      ← ENNReal.ofReal_mul hC_pos.le]
    congr 1
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hlen : y - m = (y - x) / 2 := by dsimp [m]; ring
    rw [hlen, div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
      Real.inv_rpow h2pos.le]
    dsimp [C]
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg h2pos.le,
      ← Real.rpow_neg h2pos.le]
    have hexp : (2 : ℝ) ^ (-((n : ℝ) + r⁻¹)) = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-r⁻¹) := by
      rw [neg_add, Real.rpow_add h2pos]
    rw [hexp]; ring
  exact hconst_eq ▸ (hconst_le.trans hmono_meas)

lemma measurable_twoTangentApprox (ρ : ℝ → ℝ) (x y : EReal) :
    Measurable (twoTangentApprox ρ x y) := by
  rw [show twoTangentApprox ρ x y = fun t ↦
      if t ≤ tangentCross ρ x y then extTangent ρ x t else extTangent ρ y t from
    funext (twoTangentApprox_def ρ x y)]
  exact Measurable.ite measurableSet_Iic (continuous_extTangent ρ x).measurable
    (continuous_extTangent ρ y).measurable

private lemma eLpNorm_twoTangentApprox_le_of_left_power {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : InAsymptoticClass α ρ) {a c₂ x y : ℝ} (hc₂ : 0 ≤ c₂)
    (hax : a ≤ x) (hxy : x < y) (n : ℕ)
    (hup : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ c₂ * (s - a) ^ n) :
    (∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((c₂ / 2) * (y - a) ^ n * (y - x) ^ (2 + p.toReal⁻¹)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal (c₂ * (y - a) ^ n * (y - x) ^ (1 + p.toReal⁻¹))) ∧
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) ⊤
        (volume.restrict (Set.Ioo x y)) ≤
      ENNReal.ofReal ((c₂ / 2) * (y - a) ^ n * (y - x) ^ 2) := by
  let M : ℝ := c₂ * (y - a) ^ n
  have hM_nonneg : 0 ≤ M := mul_nonneg hc₂ (pow_nonneg (by linarith) n)
  have hM_bound : ∀ s ∈ Set.Ioo x y, |deriv (deriv ρ) s| ≤ M := fun s hs ↦
    (hup s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.1])
      (by linarith [hs.2]) n) hc₂)
  have hm_val : AEStronglyMeasurable
      (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t)
      (volume.restrict (Set.Ioo x y)) :=
    (hρ.continuous.measurable.sub
      (measurable_twoTangentApprox ρ (x : EReal) (y : EReal))).aestronglyMeasurable
  have hm_der : AEStronglyMeasurable
      (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t)
      (volume.restrict (Set.Ioo x y)) :=
    hρ.continuous_deriv.aestronglyMeasurable.sub
      (aestronglyMeasurable_deriv_twoTangentApprox ρ (x : EReal) (y : EReal) (Set.Ioo x y))
  have hae_val : ∀ᵐ t ∂(volume.restrict (Set.Ioo x y)),
      ‖ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t‖ ≤ (M / 2) * (y - x) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact abs_sub_twoTangentApprox_le hρ hM_bound (Set.Ioo_subset_Icc_self ht)
  have hae_der : ∀ᵐ t ∂(volume.restrict (Set.Ioo x y)),
      ‖deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t‖ ≤ M * (y - x) := by
    filter_upwards [abs_deriv_sub_twoTangentApprox_le_ae hρ hM_nonneg hM_bound] with t ht
    simpa [Real.norm_eq_abs] using ht
  have hvol : (volume.restrict (Set.Ioo x y)) Set.univ = ENNReal.ofReal (y - x) := by
    simp [Measure.restrict_apply, Real.volume_Ioo]
  refine ⟨fun p hp0 hptop ↦ ⟨?_, ?_⟩, ?_⟩
  · refine (eLpNorm_le_of_ae_bound hm_val hae_val).trans_eq ?_
    rw [hvol, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hxy),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hxy).le _)]
    congr 1
    dsimp [M]
    have hexp : (y - x) ^ p.toReal⁻¹ * (y - x) ^ (2 : ℕ) = (y - x) ^ (2 + p.toReal⁻¹) := by
      rw [← Real.rpow_natCast (y - x) 2, ← Real.rpow_add (sub_pos.mpr hxy), add_comm]; norm_num
    calc (y - x) ^ p.toReal⁻¹ * (c₂ * (y - a) ^ n / 2 * (y - x) ^ (2 : ℕ))
        = (c₂ / 2 * (y - a) ^ n) * ((y - x) ^ p.toReal⁻¹ * (y - x) ^ (2 : ℕ)) := by ring
      _ = c₂ / 2 * (y - a) ^ n * (y - x) ^ (2 + p.toReal⁻¹) := by rw [hexp]
  · refine (eLpNorm_le_of_ae_bound hm_der hae_der).trans_eq ?_
    rw [hvol, ENNReal.ofReal_rpow_of_pos (sub_pos.mpr hxy),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hxy).le _)]
    congr 1
    dsimp [M]
    have hexp : (y - x) ^ p.toReal⁻¹ * (y - x) = (y - x) ^ (1 + p.toReal⁻¹) := by
      conv_lhs => rhs; rw [← Real.rpow_one (y - x)]
      rw [← Real.rpow_add (sub_pos.mpr hxy), add_comm]
    calc (y - x) ^ p.toReal⁻¹ * (c₂ * (y - a) ^ n * (y - x))
        = (c₂ * (y - a) ^ n) * ((y - x) ^ p.toReal⁻¹ * (y - x)) := by ring
      _ = c₂ * (y - a) ^ n * (y - x) ^ (1 + p.toReal⁻¹) := by rw [hexp]
  · rw [eLpNorm_exponent_top hm_val]
    refine eLpNormEssSup_le_of_ae_bound hae_val |>.trans_eq ?_
    dsimp [M]; ring_nf

/-- **Repaired Lemma 2, left-endpoint power-law version**: on any bounded
interval `(a, b)` where `c₁ (t - a)^n ≤ |ρ''(t)| ≤ c₂ (t - a)^n` (`0 < c₁ ≤ c₂`, `n : ℕ`,
covering both interior pinched intervals `n = 0` and finite-order endpoint zeros `n ≥ 1`), both
the `L^p` (`0 < p < ∞`) and `L^∞` value and derivative bounds hold uniformly over all
`a ≤ x < y ≤ b`. -/
theorem lem_bound_of_left_power {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {a b c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (n : ℕ)
    (hbound : ∀ t ∈ Set.Ioo a b,
      c₁ * (t - a) ^ n ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ c₂ * (t - a) ^ n)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) :
    (∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (2 * p.toReal + 1)))
            (volume.restrict (Set.Ioo x y)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (p.toReal + 1)))
            (volume.restrict (Set.Ioo x y))) ∧
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) ⊤
        (volume.restrict (Set.Ioo x y)) ≤
      ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ (n + 2)) *
        eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (1 / 2))
          (volume.restrict (Set.Ioo x y)) := by
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hsub : ∀ s ∈ Set.Ioo x y,
      c₁ * (s - a) ^ n ≤ |deriv (deriv ρ) s| ∧ |deriv (deriv ρ) s| ≤ c₂ * (s - a) ^ n :=
    fun s hs ↦ hbound s ⟨hax.trans_lt hs.1, hs.2.trans_le hyb⟩
  obtain ⟨hup_fin, hup_top⟩ := eLpNorm_twoTangentApprox_le_of_left_power hρ
    hc₂_pos.le hax hxy n fun s hs ↦ (hsub s hs).2
  have hlow_fun : ∀ s ∈ Set.Ioo x y, c₁ * (s - a) ^ n ≤ |deriv (deriv ρ) s| :=
    fun s hs ↦ (hsub s hs).1
  refine ⟨fun p hp0 hptop ↦ ⟨?_, ?_⟩, ?_⟩
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    let r₂ : ℝ := p.toReal / (2 * p.toReal + 1)
    have hr₂_pos : 0 < r₂ := by dsimp [r₂]; positivity
    have hr₂_inv : r₂⁻¹ = 2 + p.toReal⁻¹ := by dsimp [r₂]; field_simp [hp_pos.ne']
    have hlow := eLpNorm_secondDeriv_ge_of_left_power hc₁ hr₂_pos hax hxy n hlow_fun
    rw [hr₂_inv] at hlow
    have hC_pos : 0 ≤ (c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow
      (zero_le (a := ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹))))
    refine (hup_fin p hp0 hptop).1.trans (le_trans ?_ hmul)
    rw [← ENNReal.ofReal_mul hC_pos]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow : (2 : ℝ) ^ ((n : ℝ) + (2 + p.toReal⁻¹)) *
        (2 : ℝ) ^ (-((n : ℝ) + (2 + p.toReal⁻¹))) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    have hpow' : (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹) =
        (2 : ℝ) ^ ((n : ℝ) + (2 + p.toReal⁻¹)) := by congr 1; ring
    rw [hpow']
    calc (c₂ / 2) * (y - a) ^ n * (y - x) ^ (2 + p.toReal⁻¹)
        = (c₂ / (2 * c₁)) * (c₁ * (y - a) ^ n * (y - x) ^ (2 + p.toReal⁻¹)) := by
            field_simp [hc₁.ne']
      _ = (c₂ / (2 * c₁)) * ((2 : ℝ) ^ ((n : ℝ) + (2 + p.toReal⁻¹)) *
            (2 : ℝ) ^ (-((n : ℝ) + (2 + p.toReal⁻¹)))) *
            (c₁ * (y - a) ^ n * (y - x) ^ (2 + p.toReal⁻¹)) := by rw [hpow, mul_one]
      _ = (c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + (2 + p.toReal⁻¹)) *
            (c₁ * (2 : ℝ) ^ (-((n : ℝ) + (2 + p.toReal⁻¹))) * (y - a) ^ n *
              (y - x) ^ (2 + p.toReal⁻¹)) := by ring
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    let r₁ : ℝ := p.toReal / (p.toReal + 1)
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
    have hr₁_inv : r₁⁻¹ = 1 + p.toReal⁻¹ := by dsimp [r₁]; field_simp [hp_pos.ne']
    have hlow := eLpNorm_secondDeriv_ge_of_left_power hc₁ hr₁_pos hax hxy n hlow_fun
    rw [hr₁_inv] at hlow
    have hC_pos : 0 ≤ (c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow
      (zero_le (a := ENNReal.ofReal ((c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹))))
    refine (hup_fin p hp0 hptop).2.trans (le_trans ?_ hmul)
    rw [← ENNReal.ofReal_mul hC_pos]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow : (2 : ℝ) ^ ((n : ℝ) + (1 + p.toReal⁻¹)) *
        (2 : ℝ) ^ (-((n : ℝ) + (1 + p.toReal⁻¹))) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    have hpow' : (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹) =
        (2 : ℝ) ^ ((n : ℝ) + (1 + p.toReal⁻¹)) := by congr 1; ring
    rw [hpow']
    calc c₂ * (y - a) ^ n * (y - x) ^ (1 + p.toReal⁻¹)
        = (c₂ / c₁) * (c₁ * (y - a) ^ n * (y - x) ^ (1 + p.toReal⁻¹)) := by
            field_simp [hc₁.ne']
      _ = (c₂ / c₁) * ((2 : ℝ) ^ ((n : ℝ) + (1 + p.toReal⁻¹)) *
            (2 : ℝ) ^ (-((n : ℝ) + (1 + p.toReal⁻¹)))) *
            (c₁ * (y - a) ^ n * (y - x) ^ (1 + p.toReal⁻¹)) := by rw [hpow, mul_one]
      _ = (c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + (1 + p.toReal⁻¹)) *
            (c₁ * (2 : ℝ) ^ (-((n : ℝ) + (1 + p.toReal⁻¹))) * (y - a) ^ n *
              (y - x) ^ (1 + p.toReal⁻¹)) := by ring
  · have hlow := eLpNorm_secondDeriv_ge_of_left_power hc₁ (by norm_num : (0 : ℝ) < 1 / 2)
      hax hxy n hlow_fun
    have hinv : (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
    rw [hinv] at hlow
    have hC_pos : 0 ≤ (c₂ / (2 * c₁)) * (2 : ℝ) ^ (n + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlow
      (zero_le (a := ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ (n + 2))))
    refine hup_top.trans (le_trans ?_ hmul)
    rw [← ENNReal.ofReal_mul hC_pos]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpow_nat : ((2 : ℝ) ^ (n + 2)) = (2 : ℝ) ^ ((n : ℝ) + 2) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hpow : (2 : ℝ) ^ ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 2)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    rw [hpow_nat]
    calc (c₂ / 2) * (y - a) ^ n * (y - x) ^ 2
        = (c₂ / (2 * c₁)) * (c₁ * (y - a) ^ n * (y - x) ^ 2) := by field_simp [hc₁.ne']
      _ = (c₂ / (2 * c₁)) * ((2 : ℝ) ^ ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 2))) *
            (c₁ * (y - a) ^ n * (y - x) ^ 2) := by rw [hpow, mul_one]
      _ = (c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2) *
            (c₁ * (2 : ℝ) ^ (-((n : ℝ) + 2)) * (y - a) ^ n * (y - x) ^ (2 : ℝ)) := by
            rw [Real.rpow_two]; ring

private lemma tangentCross_comp_neg {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (x y : EReal) :
    tangentCross (fun s ↦ ρ (-s)) (-y) (-x) = -tangentCross ρ x y := by
  rw [tangentCross_def, tangentCross_def, extIntercept_comp_neg hρ x, extIntercept_comp_neg hρ y,
    extSlope_comp_neg hρ x, extSlope_comp_neg hρ y]
  ring

private lemma twoTangentApprox_comp_neg_ae {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    (x y : EReal) (s : Set ℝ) :
    ∀ᵐ t ∂(volume.restrict s),
      twoTangentApprox (fun u ↦ ρ (-u)) (-y) (-x) (-t) = twoTangentApprox ρ x y t := by
  have hne : ∀ᵐ t ∂(volume.restrict s), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  refine hne.mono fun t ht ↦ ?_
  rw [twoTangentApprox_def, twoTangentApprox_def, tangentCross_comp_neg hρ x y]
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hlt' : ¬ (-t ≤ -tangentCross ρ x y) := by linarith
    simp only [hlt.le, ↓reduceIte, hlt', extTangent_comp_neg hρ x t]
  · have hlt' : -t ≤ -tangentCross ρ x y := by linarith
    simp only [hgt.not_ge, ↓reduceIte, hlt', extTangent_comp_neg hρ y t]

private lemma deriv_twoTangentApprox_comp_neg_ae {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : InAsymptoticClass α ρ) (x y : EReal) (s : Set ℝ) :
    ∀ᵐ t ∂(volume.restrict s),
      deriv (twoTangentApprox (fun u ↦ ρ (-u)) (-y) (-x)) (-t) =
        -deriv (twoTangentApprox ρ x y) t := by
  have hne : ∀ᵐ t ∂(volume.restrict s), t ≠ tangentCross ρ x y :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  refine hne.mono fun t ht ↦ ?_
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hgt' : tangentCross (fun u ↦ ρ (-u)) (-y) (-x) < -t := by
      rw [tangentCross_comp_neg hρ x y]; linarith
    rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv,
      (hasDerivAt_twoTangentApprox_of_gt hgt').deriv, extSlope_comp_neg hρ x]
  · have hlt' : -t < tangentCross (fun u ↦ ρ (-u)) (-y) (-x) := by
      rw [tangentCross_comp_neg hρ x y]; linarith
    rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv,
      (hasDerivAt_twoTangentApprox_of_lt hlt').deriv, extSlope_comp_neg hρ y]

private lemma measurePreserving_neg_Ioo (x y : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ -t)
      (volume.restrict (Set.Ioo x y)) (volume.restrict (Set.Ioo (-y) (-x))) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioo (-y) (-x) = Set.Ioo x y := by
    ext t; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (Set.Ioo (-y) (-x))

/-- **Repaired Lemma 2, right-endpoint power-law version**: symmetric to
`lem_bound_of_left_power` when `c₁ (b - t)^n ≤ |ρ''(t)| ≤ c₂ (b - t)^n` on `(a, b)`. -/
theorem lem_bound_of_right_power {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {a b c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (n : ℕ)
    (hbound : ∀ t ∈ Set.Ioo a b,
      c₁ * (b - t) ^ n ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ c₂ * (b - t) ^ n)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) :
    (∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ ((n : ℝ) + 2 + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (2 * p.toReal + 1)))
            (volume.restrict (Set.Ioo x y)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((c₂ / c₁) * (2 : ℝ) ^ ((n : ℝ) + 1 + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (p.toReal + 1)))
            (volume.restrict (Set.Ioo x y))) ∧
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) ⊤
        (volume.restrict (Set.Ioo x y)) ≤
      ENNReal.ofReal ((c₂ / (2 * c₁)) * (2 : ℝ) ^ (n + 2)) *
        eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (1 / 2))
          (volume.restrict (Set.Ioo x y)) := by
  let ρ₁ : ℝ → ℝ := fun t ↦ ρ (-t)
  have hbound₁ : ∀ u ∈ Set.Ioo (-b) (-a),
      c₁ * (u - -b) ^ n ≤ |deriv (deriv ρ₁) u| ∧ |deriv (deriv ρ₁) u| ≤ c₂ * (u - -b) ^ n := by
    intro u hu
    have hu_mem : -u ∈ Set.Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd : deriv (deriv ρ₁) u = deriv (deriv ρ) (-u) :=
      secondDeriv_neg_apply hρ.diff_one hρ.diff_two u
    rw [hd, show u - -b = b - -u by ring]
    exact hbound (-u) hu_mem
  obtain ⟨hfin, htop⟩ := lem_bound_of_left_power hρ.comp_neg hc₁ hc₂ n hbound₁
    (x := -y) (y := -x) (by linarith) (by linarith) (by linarith)
  have mp := measurePreserving_neg_Ioo x y
  have h_val : ∀ q : ℝ≥0∞,
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) q
          (volume.restrict (Set.Ioo x y)) =
        eLpNorm (fun u ↦ ρ₁ u - twoTangentApprox ρ₁ ((-y : ℝ) : EReal) ((-x : ℝ) : EReal) u) q
          (volume.restrict (Set.Ioo (-y) (-x))) := fun q ↦ by
    have hm1 : AEStronglyMeasurable (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t)
        (volume.restrict (Set.Ioo x y)) :=
      (hρ.continuous.measurable.sub
        (measurable_twoTangentApprox ρ (x : EReal) (y : EReal))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun u ↦ ρ₁ u - twoTangentApprox ρ₁ ((-y : ℝ) : EReal) ((-x : ℝ) : EReal) u)
        (volume.restrict (Set.Ioo (-y) (-x))) :=
      (hρ.comp_neg.continuous.measurable.sub
        (measurable_twoTangentApprox ρ₁ _ _)).aestronglyMeasurable
    rw [← MeasureTheory.eLpNorm_comp_measurePreserving hm2 mp]
    refine eLpNorm_congr_norm_ae hm1 (hm2.comp_quasiMeasurePreserving mp.quasiMeasurePreserving) ?_
    filter_upwards [twoTangentApprox_comp_neg_ae hρ (x : EReal) (y : EReal) (Set.Ioo x y)]
      with t ht
    simp only [Function.comp_apply, ρ₁, EReal.coe_neg] at ht ⊢
    rw [ht, neg_neg]
  have h_der : ∀ q : ℝ≥0∞,
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) q
          (volume.restrict (Set.Ioo x y)) =
        eLpNorm (fun u ↦ deriv ρ₁ u -
            deriv (twoTangentApprox ρ₁ ((-y : ℝ) : EReal) ((-x : ℝ) : EReal)) u) q
          (volume.restrict (Set.Ioo (-y) (-x))) := fun q ↦ by
    have hm1 : AEStronglyMeasurable
        (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t)
        (volume.restrict (Set.Ioo x y)) :=
      hρ.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox ρ _ _ _)
    have hm2 : AEStronglyMeasurable (fun u ↦ deriv ρ₁ u -
          deriv (twoTangentApprox ρ₁ ((-y : ℝ) : EReal) ((-x : ℝ) : EReal)) u)
        (volume.restrict (Set.Ioo (-y) (-x))) :=
      hρ.comp_neg.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox ρ₁ _ _ _)
    rw [← MeasureTheory.eLpNorm_comp_measurePreserving hm2 mp]
    refine eLpNorm_congr_norm_ae hm1 (hm2.comp_quasiMeasurePreserving mp.quasiMeasurePreserving) ?_
    filter_upwards [deriv_twoTangentApprox_comp_neg_ae hρ (x : EReal) (y : EReal) (Set.Ioo x y)]
      with t ht
    have hd1 : deriv ρ₁ (-t) = -deriv ρ t := by
      dsimp [ρ₁]; rw [deriv_neg_apply hρ.diff_one (-t), neg_neg]
    simp only [Function.comp_apply, EReal.coe_neg] at ht ⊢
    rw [hd1, ht, Real.norm_eq_abs, Real.norm_eq_abs,
      show -deriv ρ t - -deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t =
        -(deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) by ring, abs_neg]
  have h_sec : ∀ q : ℝ≥0∞,
      eLpNorm (deriv (deriv ρ₁)) q (volume.restrict (Set.Ioo (-y) (-x))) =
        eLpNorm (deriv (deriv ρ)) q (volume.restrict (Set.Ioo x y)) := fun q ↦ by
    have hm1 : AEStronglyMeasurable (deriv (deriv ρ₁)) (volume.restrict (Set.Ioo (-y) (-x))) :=
      (measurable_secondDeriv hρ.comp_neg).aestronglyMeasurable
    rw [← MeasureTheory.eLpNorm_comp_measurePreserving hm1 mp]
    refine eLpNorm_congr_norm_ae (hm1.comp_quasiMeasurePreserving mp.quasiMeasurePreserving)
      (measurable_secondDeriv hρ).aestronglyMeasurable ?_
    filter_upwards with t
    have hd : deriv (deriv ρ₁) (-t) = deriv (deriv ρ) t := by
      dsimp [ρ₁]; rw [secondDeriv_neg_apply hρ.diff_one hρ.diff_two (-t), neg_neg]
    simp only [Function.comp_apply, hd]
  refine ⟨fun p hp0 hptop ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hfin p hp0 hptop
    rw [h_val p, h_der p, ← h_sec _, ← h_sec _]
    exact ⟨h1, h2⟩
  · rw [h_val ⊤, ← h_sec _]
    exact htop

/-- **Repaired Lemma 2, interior pinched version**: specialization of
`lem_bound_of_left_power` with `n = 0` to any subinterval `(a, b)` where `0 < m ≤ |ρ''| ≤ M`. -/
theorem lem_bound_of_pinched {α : ℝ} {ρ : ℝ → ℝ} (hρ : InAsymptoticClass α ρ)
    {a b m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hbound : ∀ t ∈ Set.Ioo a b, m ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ M)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) :
    (∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((M / (2 * m)) * (2 : ℝ) ^ ((2 : ℝ) + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (2 * p.toReal + 1)))
            (volume.restrict (Set.Ioo x y)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x : EReal) (y : EReal)) t) p
          (volume.restrict (Set.Ioo x y)) ≤
        ENNReal.ofReal ((M / m) * (2 : ℝ) ^ ((1 : ℝ) + p.toReal⁻¹)) *
          eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (p.toReal / (p.toReal + 1)))
            (volume.restrict (Set.Ioo x y))) ∧
    eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x : EReal) (y : EReal) t) ⊤
        (volume.restrict (Set.Ioo x y)) ≤
      ENNReal.ofReal ((M / (2 * m)) * 4) *
        eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal (1 / 2))
          (volume.restrict (Set.Ioo x y)) := by
  have h := lem_bound_of_left_power hρ hm hM 0 (fun t ht ↦ by simpa using hbound t ht) hax hxy hyb
  refine ⟨fun p hp0 hptop ↦ ?_, ?_⟩
  · simpa using h.1 p hp0 hptop
  · simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h.2

end BoundedEndpointBounds

end Papers.arxiv_2303_11617
