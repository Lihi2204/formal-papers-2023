module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Comparison Principles for Radiative Heat Conduction

Second-order two-point boundary-value comparison theorems, first-order backward initial-value
comparison theorems, and residue criteria for the one-dimensional steady radiative heat-conduction
ODE.

## Main declarations

* Parameters & BVP predicates: `Papers.arxiv_2311_04065.scaledParam`,
  `Papers.arxiv_2311_04065.radResidue`, `Papers.arxiv_2311_04065.IsHeatBVP`,
  `Papers.arxiv_2311_04065.IsHeatSolution`,
  `Papers.arxiv_2311_04065.isHeatSolution_iff_isHeatBVP`,
  `Papers.arxiv_2311_04065.IsZeroAmbientHeatBVP`.
* Second-order BVP comparison: `Papers.arxiv_2311_04065.secondOrderBVP_comparison_le`,
  `Papers.arxiv_2311_04065.secondOrderBVP_comparison_ge`,
  `Papers.arxiv_2311_04065.heatBVP_le_of_residue_nonpos`,
  `Papers.arxiv_2311_04065.le_heatBVP_of_residue_nonneg`.
* First-order backward IVP comparison & integrated residue:
  `Papers.arxiv_2311_04065.firstOrderIVP_backward_comparison_le`,
  `Papers.arxiv_2311_04065.firstOrderIVP_backward_comparison_ge`,
  `Papers.arxiv_2311_04065.firstOrderIVP_backward_comparison_ge_of_mem`,
  `Papers.arxiv_2311_04065.le_of_sq_deriv_le`, `Papers.arxiv_2311_04065.ge_of_sq_deriv_ge`.

## Source correspondence

- `heat-arxiv.tex`: Proposition 2.4, Equation (3.3).

## Formalization Notes

None in the comparison principles formalized here.
-/

public section

namespace Papers.arxiv_2311_04065

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Scaled Parameters, Residue Functional, and BVP Predicates -/

/-- Scaled radiative parameter `B = b * t ^ (3 / 2) / √5`. -/
@[expose] noncomputable def scaledParam (b t : ℝ) : ℝ := b * t ^ ((3 : ℝ) / 2) / Real.sqrt 5

lemma scaledParam_def (b t : ℝ) : scaledParam b t = b * t ^ ((3 : ℝ) / 2) / Real.sqrt 5 := rfl

@[simp] lemma scaledParam_zero_left (t : ℝ) : scaledParam 0 t = 0 := by simp [scaledParam]

@[simp] lemma scaledParam_zero_right (b : ℝ) : scaledParam b 0 = 0 := by
  rw [scaledParam, Real.zero_rpow (by norm_num), mul_zero, zero_div]

/-- Positivity of `scaledParam b t` for `0 < b` and `0 < t`. -/
theorem scaledParam_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : 0 < scaledParam b t := by
  unfold scaledParam; positivity

/-- Nonnegativity of `scaledParam b t` for `0 ≤ b` and `0 ≤ t`. -/
theorem scaledParam_nonneg {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ scaledParam b t := by
  unfold scaledParam; positivity

/-- Algebraic identity `5 * (scaledParam b t) ^ 2 = b ^ 2 * t ^ 3` for `0 ≤ t`. -/
theorem five_mul_scaledParam_sq {b t : ℝ} (ht : 0 ≤ t) :
    5 * scaledParam b t ^ 2 = b ^ 2 * t ^ 3 := by
  have hpow : (t ^ ((3 : ℝ) / 2)) ^ 2 = t ^ 3 := by
    rw [← Real.rpow_natCast (t ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul ht]; norm_num
  rw [scaledParam, div_pow, mul_pow, hpow, Real.sq_sqrt (by norm_num)]; ring

/-- Radiative ODE residue functional `resd(y)(x) = y''(x) - 5 B² (y(x)⁴ - 1)`. -/
@[expose] noncomputable def radResidue (B : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv y) x - 5 * B ^ 2 * (y x ^ 4 - 1)

lemma radResidue_def (B : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    radResidue B y x = deriv (deriv y) x - 5 * B ^ 2 * (y x ^ 4 - 1) := rfl

/-- BVP predicate for `y'' = 5 B² (y⁴ - 1)` on `[0, 1]` with `1 ≤ y ≤ T`, `y(0) = 1`, `y(1) = T`. -/
@[expose] def IsHeatBVP (B T : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 1 ≤ y x ∧ y x ≤ T) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt y (deriv y x) x ∧
      HasDerivAt (deriv y) (5 * B ^ 2 * (y x ^ 4 - 1)) x) ∧ y 0 = 1 ∧ y 1 = T

lemma isHeatBVP_def (B T : ℝ) (y : ℝ → ℝ) :
    IsHeatBVP B T y ↔ ContinuousOn y (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 1 ≤ y x ∧ y x ≤ T) ∧
      (∀ x ∈ Ioo 0 1, HasDerivAt y (deriv y x) x ∧
        HasDerivAt (deriv y) (5 * B ^ 2 * (y x ^ 4 - 1)) x) ∧ y 0 = 1 ∧ y 1 = T := Iff.rfl

/-- BVP predicate for `u'' = b² (u⁴ - t⁴)` on `[0, 1]` with `t ≤ u ≤ 1`, `u(0) = 1`, `u(1) = t`. -/
@[expose] def IsHeatSolution (b t : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, t ≤ u x ∧ u x ≤ 1) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt u (deriv u x) x ∧
      HasDerivAt (deriv u) (b ^ 2 * (u x ^ 4 - t ^ 4)) x) ∧ u 0 = 1 ∧ u 1 = t

lemma isHeatSolution_def (b t : ℝ) (u : ℝ → ℝ) :
    IsHeatSolution b t u ↔ ContinuousOn u (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, t ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∈ Ioo 0 1, HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (b ^ 2 * (u x ^ 4 - t ^ 4)) x) ∧ u 0 = 1 ∧ u 1 = t := Iff.rfl

/-- BVP predicate for `u'' = b² u⁴` on `[0, 1]` with `0 ≤ u ≤ 1`, `u(0) = 1`, `u(1) = 0`. -/
@[expose] def IsZeroAmbientHeatBVP (b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 ≤ u x ∧ u x ≤ 1) ∧
    (∀ x ∈ Ioo 0 1, HasDerivAt u (deriv u x) x ∧
      HasDerivAt (deriv u) (b ^ 2 * u x ^ 4) x) ∧ u 0 = 1 ∧ u 1 = 0

lemma isZeroAmbientHeatBVP_def (b : ℝ) (u : ℝ → ℝ) :
    IsZeroAmbientHeatBVP b u ↔ ContinuousOn u (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∈ Ioo 0 1, HasDerivAt u (deriv u x) x ∧
        HasDerivAt (deriv u) (b ^ 2 * u x ^ 4) x) ∧ u 0 = 1 ∧ u 1 = 0 := Iff.rfl

/-- Equivalence between `IsHeatSolution b t u` and `IsHeatBVP (scaledParam b t) t⁻¹` under
`y(x) = u(1 - x) / t` for `0 < t`. -/
theorem isHeatSolution_iff_isHeatBVP {b t : ℝ} (ht : 0 < t) {u : ℝ → ℝ} :
    IsHeatSolution b t u ↔ IsHeatBVP (scaledParam b t) t⁻¹ (fun x ↦ u (1 - x) / t) := by
  have ht_ne : t ≠ 0 := ht.ne'
  set y : ℝ → ℝ := fun x ↦ u (1 - x) / t
  have hr_c : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 :=
    fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hr_o : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → 1 - x ∈ Ioo (0 : ℝ) 1 :=
    fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_sub 1
  constructor
  · rintro ⟨hcont, hbds, hderiv, hu0, hu1⟩
    have hy_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt y (-deriv u (1 - z) / t) z := fun z hz ↦
      (((hderiv (1 - z) (hr_o hz)).1.comp z (h1 z)).div_const t).congr_deriv (by ring)
    refine ⟨(hcont.comp (continuous_const.sub continuous_id).continuousOn fun _ ↦ hr_c).div_const t,
      fun x hx ↦ ⟨(le_div_iff₀ ht).2 (by linarith [(hbds _ (hr_c hx)).1]),
        (div_le_iff₀ ht).2 (by rw [inv_mul_cancel₀ ht_ne]; exact (hbds _ (hr_c hx)).2)⟩,
      fun x hx ↦ ⟨(hy_d x hx).deriv ▸ hy_d x hx, ?_⟩,
      by simp [y, sub_zero, hu1, div_self ht_ne], by simp [y, sub_self, hu0, one_div]⟩
    have hdu2 : HasDerivAt (fun w ↦ -deriv u (1 - w) / t)
        (b ^ 2 * (u (1 - x) ^ 4 - t ^ 4) / t) x := by
      simpa [smul_eq_mul, neg_div] using
        ((HasDerivAt.scomp x (hderiv (1 - x) (hr_o hx)).2 (h1 x)).neg).div_const t
    have hcongr : deriv y =ᶠ[𝓝 x] fun w ↦ -deriv u (1 - w) / t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using (hy_d w hw).deriv
    refine (hdu2.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [five_mul_scaledParam_sq ht.le]; dsimp [y]; field_simp [ht_ne]
  · rintro ⟨hcont, hbds, hderiv, hy0, hy1⟩
    have hu_eq : ∀ z, u z = y (1 - z) * t := fun z ↦ by
      dsimp [y]; rw [sub_sub_cancel, div_mul_cancel₀ _ ht_ne]
    have hu_d : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt u (-deriv y (1 - z) * t) z := fun z hz ↦ by
      have h3 : HasDerivAt (fun w ↦ y (1 - w) * t) (-deriv y (1 - z) * t) z := by
        simpa [smul_eq_mul] using
          (HasDerivAt.scomp z (hderiv (1 - z) (hr_o hz)).1 (h1 z)).mul_const t
      exact h3.congr_of_eventuallyEq (Eventually.of_forall hu_eq)
    refine ⟨((hcont.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ↦ hr_c).mul continuousOn_const).congr (fun z _ ↦ hu_eq z),
      fun x hx ↦ by
        rw [hu_eq x]; obtain ⟨hl, hr⟩ := hbds (1 - x) (hr_c hx)
        exact ⟨by nlinarith,
          (mul_le_mul_of_nonneg_right hr ht.le).trans_eq (inv_mul_cancel₀ ht_ne)⟩,
      fun x hx ↦ ⟨(hu_d x hx).deriv ▸ hu_d x hx, ?_⟩,
      by rw [hu_eq 0, sub_zero, hy1, inv_mul_cancel₀ ht_ne],
      by rw [hu_eq 1, sub_self, hy0, one_mul]⟩
    have hdy2 : HasDerivAt (fun w ↦ -deriv y (1 - w) * t)
        (5 * scaledParam b t ^ 2 * (y (1 - x) ^ 4 - 1) * t) x := by
      simpa [smul_eq_mul] using
        ((HasDerivAt.scomp x (hderiv (1 - x) (hr_o hx)).2 (h1 x)).neg).mul_const t
    have hcongr : deriv u =ᶠ[𝓝 x] fun w ↦ -deriv y (1 - w) * t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw using (hu_d w hw).deriv
    refine (hdy2.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [five_mul_scaledParam_sq ht.le]; dsimp [y]; rw [sub_sub_cancel]; field_simp [ht_ne]

/-! ### 2. Second-Order BVP Comparison Theorem and Residue Criteria -/

private lemma second_deriv_nonpos_of_isLocalMax {u u' : ℝ → ℝ} {t₀ u''₀ : ℝ}
    (hmax : IsLocalMax u t₀) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (u' t) t)
    (hu' : HasDerivAt u' u''₀ t₀) : u' t₀ = 0 ∧ u''₀ ≤ 0 := by
  have hzero : u' t₀ = 0 := hmax.hasDerivAt_eq_zero hu.self_of_nhds
  refine ⟨hzero, ?_⟩; by_contra hpos; push Not at hpos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hu.and hmax)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hu'.tendsto_slope_zero_right u''₀ hpos
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ₂' : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
  have hu_Icc : ∀ t ∈ Icc t₀ (t₀ + δ), HasDerivAt u (u' t) t := fun t ht ↦
    (hball₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : t₀ < t₀ + δ)
    (fun t ht ↦ (hu_Icc t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hu_Icc t (Ioo_subset_Icc_self ht))
  have hcd : 0 < c - t₀ := sub_pos.mpr hc.1
  have hlt := hball₂ hcd (by rw [Real.dist_eq, sub_zero, abs_of_pos hcd]; linarith [hc.2])
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hzero, sub_zero] at hlt
  have huc : 0 < u' c :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hcd)).mp (by linarith [(abs_lt.mp hlt).1])
  have hle : u (t₀ + δ) ≤ u t₀ :=
    (hball₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ₁')).2
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith : 0 ≤ t₀ + δ - t₀)]

private lemma interior_max_diff_deriv2_nonpos {a b : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hv_cont : ContinuousOn v (Icc a b))
    (ha : u a ≤ v a) (hb : u b ≤ v b) (hx : x ∈ Icc a b) (hlt : v x < u x) :
    ∃ x₀ ∈ Ioo a b, IsLocalMax (fun t ↦ u t - v t) x₀ ∧ v x₀ < u x₀ := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ (hu_cont.sub hv_cont)
  have hw_pos : 0 < u x₀ - v x₀ := lt_of_lt_of_le (sub_pos.mpr hlt) (hmax hx)
  have hx₀_Ioo : x₀ ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by rw [← h] at hw_pos; linarith,
     lt_of_le_of_ne hx₀.2 fun h ↦ by rw [h] at hw_pos; linarith⟩
  exact ⟨x₀, hx₀_Ioo, hmax.isLocalMax (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2), by linarith⟩

/-- Second-order boundary-value comparison principle (`y ≤ y₀`): if `y₀'' = f(y₀)` and
`y'' = g(y)` on `(a, b)` with values in `[m, M]`, `f ≤ g` on `[m, M]` with either `f` or `g`
strictly increasing on `[m, M]`, and `y(a) ≤ y₀(a)`, `y(b) ≤ y₀(b)`, then `y ≤ y₀` on `[a, b]`. -/
theorem secondOrderBVP_comparison_le {a b m M : ℝ} {f g y₀ y : ℝ → ℝ}
    (_hab : a < b) (_hmM : m ≤ M)
    (hy₀_cont : ContinuousOn y₀ (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hy₀_mem : ∀ x ∈ Icc a b, y₀ x ∈ Icc m M) (hy_mem : ∀ x ∈ Icc a b, y x ∈ Icc m M)
    (hy₀_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt y₀ (deriv y₀ x) x ∧ HasDerivAt (deriv y₀) (f (y₀ x)) x)
    (hy_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (g (y x)) x)
    (hmono : StrictMonoOn f (Icc m M) ∨ StrictMonoOn g (Icc m M))
    (hfg : ∀ z ∈ Icc m M, f z ≤ g z) (ha : y a ≤ y₀ a) (hb : y b ≤ y₀ b) :
    ∀ x ∈ Icc a b, y x ≤ y₀ x := by
  intro x hx; by_contra hlt; push Not at hlt
  obtain ⟨x₀, hx₀, hloc, hy_gt⟩ :=
    interior_max_diff_deriv2_nonpos hy_cont hy₀_cont ha hb hx hlt
  have hw1 : ∀ᶠ t in 𝓝 x₀, HasDerivAt (fun s ↦ y s - y₀ s) (deriv y t - deriv y₀ t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with t ht
    exact (hy_deriv t ht).1.sub (hy₀_deriv t ht).1
  have hd2 := (second_deriv_nonpos_of_isLocalMax hloc hw1
    ((hy_deriv x₀ hx₀).2.sub (hy₀_deriv x₀ hx₀).2)).2
  have hx₀_c := Ioo_subset_Icc_self hx₀
  rcases hmono with hf_mono | hg_mono
  · linarith [hf_mono (hy₀_mem x₀ hx₀_c) (hy_mem x₀ hx₀_c) hy_gt, hfg (y x₀) (hy_mem x₀ hx₀_c)]
  · linarith [hfg (y₀ x₀) (hy₀_mem x₀ hx₀_c), hg_mono (hy₀_mem x₀ hx₀_c) (hy_mem x₀ hx₀_c) hy_gt]

/-- Dual second-order boundary-value comparison principle (`y₀ ≤ y`). -/
theorem secondOrderBVP_comparison_ge {a b m M : ℝ} {f g y₀ y : ℝ → ℝ}
    (hab : a < b) (hmM : m ≤ M)
    (hy₀_cont : ContinuousOn y₀ (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hy₀_mem : ∀ x ∈ Icc a b, y₀ x ∈ Icc m M) (hy_mem : ∀ x ∈ Icc a b, y x ∈ Icc m M)
    (hy₀_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt y₀ (deriv y₀ x) x ∧ HasDerivAt (deriv y₀) (f (y₀ x)) x)
    (hy_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (g (y x)) x)
    (hmono : StrictMonoOn f (Icc m M) ∨ StrictMonoOn g (Icc m M))
    (hgf : ∀ z ∈ Icc m M, g z ≤ f z) (ha : y₀ a ≤ y a) (hb : y₀ b ≤ y b) :
    ∀ x ∈ Icc a b, y₀ x ≤ y x :=
  secondOrderBVP_comparison_le hab hmM hy_cont hy₀_cont hy_mem hy₀_mem hy_deriv hy₀_deriv
    hmono.symm hgf ha hb

lemma pow_four_strictMonoOn {B : ℝ} (hB : 0 < B) :
    StrictMonoOn (fun z : ℝ ↦ 5 * B ^ 2 * (z ^ 4 - 1)) (Ici 0) := fun u hu _ _ huv ↦
  mul_lt_mul_of_pos_left (by linarith [pow_lt_pow_left₀ huv hu (by decide : 4 ≠ 0)])
    (by positivity)

/-- Global majorant residue criterion: if `y₀` solves `IsHeatBVP B T y₀`, `y ≥ 0` on `[0, 1]`,
`y(0) ≥ 1`, `y(1) ≥ T`, and `radResidue B y ≤ 0` on `(0, 1)`, then `y₀ ≤ y` on `[0, 1]`. -/
theorem heatBVP_le_of_residue_nonpos {B T : ℝ} {y₀ y : ℝ → ℝ}
    (hB : 0 < B) (_hT : 1 < T) (hy₀ : IsHeatBVP B T y₀)
    (hy_cont : ContinuousOn y (Icc 0 1)) (hy_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ y x)
    (hy_deriv : ∀ x ∈ Ioo 0 1,
      HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x)
    (h0 : 1 ≤ y 0) (h1 : T ≤ y 1) (hres : ∀ x ∈ Ioo 0 1, radResidue B y x ≤ 0) :
    ∀ x ∈ Icc 0 1, y₀ x ≤ y x := by
  rcases hy₀ with ⟨hy₀_cont, hy₀_bds, hy₀_deriv, hy₀_0, hy₀_1⟩
  intro x hx; by_contra hlt; push Not at hlt
  obtain ⟨x₀, hx₀, hloc, hy_lt⟩ := interior_max_diff_deriv2_nonpos hy₀_cont hy_cont
    (hy₀_0.symm ▸ h0) (hy₀_1.symm ▸ h1) hx hlt
  have hw1 : ∀ᶠ t in 𝓝 x₀, HasDerivAt (fun s ↦ y₀ s - y s) (deriv y₀ t - deriv y t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with t ht
    exact (hy₀_deriv t ht).1.sub (hy_deriv t ht).1
  have hd2 := (second_deriv_nonpos_of_isLocalMax hloc hw1
    ((hy₀_deriv x₀ hx₀).2.sub (hy_deriv x₀ hx₀).2)).2
  have hx₀_c := Ioo_subset_Icc_self hx₀
  have hstrict := pow_four_strictMonoOn hB (hy_nonneg x₀ hx₀_c)
    (le_trans zero_le_one (hy₀_bds x₀ hx₀_c).1) hy_lt
  have hr := hres x₀ hx₀; rw [radResidue_def] at hr; linarith

/-- Global minorant residue criterion: if `y₀` solves `IsHeatBVP B T y₀`, `y(0) ≤ 1`, `y(1) ≤ T`,
and `radResidue B y ≥ 0` on `(0, 1)` wherever `1 ≤ y x`, then `y ≤ y₀` on `[0, 1]`. -/
theorem le_heatBVP_of_residue_nonneg {B T : ℝ} {y₀ y : ℝ → ℝ}
    (hB : 0 < B) (_hT : 1 < T) (hy₀ : IsHeatBVP B T y₀)
    (hy_cont : ContinuousOn y (Icc 0 1)) (h0 : y 0 ≤ 1) (h1 : y 1 ≤ T)
    (hres : ∀ x ∈ Ioo 0 1, 1 ≤ y x →
      HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x ∧
      0 ≤ radResidue B y x) :
    ∀ x ∈ Icc 0 1, y x ≤ y₀ x := by
  rcases hy₀ with ⟨hy₀_cont, hy₀_bds, hy₀_deriv, hy₀_0, hy₀_1⟩
  intro x hx; by_contra hlt; push Not at hlt
  obtain ⟨x₀, hx₀, hloc, hy_gt⟩ := interior_max_diff_deriv2_nonpos hy_cont hy₀_cont
    (hy₀_0.symm ▸ h0) (hy₀_1.symm ▸ h1) hx hlt
  have hx₀_c := Ioo_subset_Icc_self hx₀
  have hy_gt_one : 1 < y x₀ := lt_of_le_of_lt (hy₀_bds x₀ hx₀_c).1 hy_gt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hy_cont.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)).eventually (lt_mem_nhds hy_gt_one))
  have hw1 : ∀ᶠ t in 𝓝 x₀, HasDerivAt (fun s ↦ y s - y₀ s) (deriv y t - deriv y₀ t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀, Metric.ball_mem_nhds x₀ hδ_pos] with t ht htb
    exact (hres t ht (le_of_lt (hball (mem_ball.mp htb)))).1.sub (hy₀_deriv t ht).1
  obtain ⟨_, hy2, hr⟩ := hres x₀ hx₀ hy_gt_one.le
  have hd2 := (second_deriv_nonpos_of_isLocalMax hloc hw1 (hy2.sub (hy₀_deriv x₀ hx₀).2)).2
  have hstrict := pow_four_strictMonoOn hB (le_trans zero_le_one (hy₀_bds x₀ hx₀_c).1)
    (le_trans zero_le_one hy_gt_one.le) hy_gt
  rw [radResidue_def] at hr; linarith

/-! ### 3. First-Order Backward IVP Comparison and Integrated Residue Criterion -/

private lemma backward_ivp_time_integral {r T : ℝ} {G y : ℝ → ℝ} {x : ℝ}
    (hG_cont : ContinuousOn G (Icc r T)) (hG_pos : ∀ z ∈ Icc r T, 0 < G z)
    (hy_cont : ContinuousOn y (Icc 0 1)) (hy_mono : MonotoneOn y (Icc 0 1)) (hy1 : y 1 = T)
    (hy_deriv : ∀ t ∈ Ioo 0 1, y t ∈ Icc r T → HasDerivAt y (Real.sqrt 2 * G (y t)) t)
    (hx : x ∈ Icc 0 1) (hyx : y x ∈ Icc r T) :
    ∫ z in y x..T, (Real.sqrt 2 * G z)⁻¹ = 1 - x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [hy1, intervalIntegral.integral_same, sub_self]
  have hy_in : ∀ t ∈ Icc x 1, y t ∈ Icc r T := fun t ht ↦
    ⟨le_trans hyx.1 (hy_mono hx ⟨le_trans hx.1 ht.1, ht.2⟩ ht.1),
     hy1 ▸ hy_mono ⟨le_trans hx.1 ht.1, ht.2⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  let g : ℝ → ℝ := fun z ↦ (Real.sqrt 2 * G (max r (min T z)))⁻¹
  have hg_cont : Continuous g :=
    (continuous_const.mul (hG_cont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun z ↦
      ⟨le_max_left r _, max_le (hyx.1.trans hyx.2) (min_le_left T z)⟩)).inv₀ fun z ↦
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
        (hG_pos _ ⟨le_max_left r _, max_le (hyx.1.trans hyx.2) (min_le_left T z)⟩)).ne'
  have hg_eq : ∀ z ∈ Icc r T, g z = (Real.sqrt 2 * G z)⁻¹ := fun z hz ↦ by
    dsimp [g]; rw [min_eq_right hz.2, max_eq_right hz.1]
  let H : ℝ → ℝ := fun u ↦ ∫ z in u..T, g z
  have hH_deriv : ∀ u, HasDerivAt H (-g u) u := fun u ↦
    ((hg_cont.integral_hasStrictDerivAt T u).hasDerivAt.fun_neg).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ intervalIntegral.integral_symm T v)
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun u ↦ (hH_deriv u).continuousAt
  have hcomp_deriv : ∀ t ∈ Ioo x 1, HasDerivAt (fun s ↦ H (y s)) (-1) t := by
    intro t ht; have hyt : y t ∈ Icc r T := hy_in t ⟨ht.1.le, ht.2.le⟩
    have hd := (hH_deriv (y t)).comp t (hy_deriv t ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩ hyt)
    refine hd.congr_deriv ?_
    rw [hg_eq (y t) hyt, neg_mul, inv_mul_cancel₀
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hG_pos (y t) hyt)).ne']
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1.le
    (hH_cont.comp_continuousOn (hy_cont.mono (Icc_subset_Icc hx.1 le_rfl))) hcomp_deriv
    (intervalIntegrable_const (c := (-1 : ℝ)))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg_one] at hint; dsimp at hint
  have hH1 : H (y 1) = 0 := by simp [H, hy1]
  rw [← (by linarith : H (y x) = 1 - x)]; refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hyx.2]; exact fun z hz ↦ (hg_eq z ⟨le_trans hyx.1 hz.1, hz.2⟩).symm

/-- First-order backward IVP comparison principle (`y ≤ y₀`): if `y₀' = √2 F(y₀)` and
`y' = √2 G(y)` on `(0, 1)` wherever values lie in `[r, T]`, with `y₀, y` monotone on `[0, 1]`,
`y₀(1) = y(1) = T`, and `0 < F ≤ G` on `[r, T]`, then `y x ≤ y₀ x` whenever `x ∈ [0, 1]` and
`y x ∈ [r, T]`. -/
theorem firstOrderIVP_backward_comparison_le {r T : ℝ} {F G y₀ y : ℝ → ℝ} (_hrT : r ≤ T)
    (hF_cont : ContinuousOn F (Icc r T)) (hG_cont : ContinuousOn G (Icc r T))
    (hF_pos : ∀ z ∈ Icc r T, 0 < F z) (hG_pos : ∀ z ∈ Icc r T, 0 < G z)
    (hy₀_cont : ContinuousOn y₀ (Icc 0 1)) (hy_cont : ContinuousOn y (Icc 0 1))
    (hy₀_mono : MonotoneOn y₀ (Icc 0 1)) (hy_mono : MonotoneOn y (Icc 0 1))
    (hy₀_1 : y₀ 1 = T) (hy_1 : y 1 = T)
    (hy₀_deriv : ∀ x ∈ Ioo 0 1, y₀ x ∈ Icc r T → HasDerivAt y₀ (Real.sqrt 2 * F (y₀ x)) x)
    (hy_deriv : ∀ x ∈ Ioo 0 1, y x ∈ Icc r T → HasDerivAt y (Real.sqrt 2 * G (y x)) x)
    (hFG : ∀ z ∈ Icc r T, F z ≤ G z) :
    ∀ x ∈ Icc 0 1, y x ∈ Icc r T → y x ≤ y₀ x := by
  intro x hx hyx; by_contra hlt; push Not at hlt
  have h1x := (backward_ivp_time_integral hG_cont hG_pos hy_cont hy_mono hy_1 hy_deriv hx hyx).symm
  have hint_F : ContinuousOn (fun z ↦ (Real.sqrt 2 * F z)⁻¹) (Icc r T) :=
    (continuousOn_const.mul hF_cont).inv₀ fun z hz ↦
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hF_pos z hz)).ne'
  have hint_G : ContinuousOn (fun z ↦ (Real.sqrt 2 * G z)⁻¹) (Icc r T) :=
    (continuousOn_const.mul hG_cont).inv₀ fun z hz ↦
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hG_pos z hz)).ne'
  have hmono_part :
      (∫ z in y x..T, (Real.sqrt 2 * G z)⁻¹) ≤ ∫ z in y x..T, (Real.sqrt 2 * F z)⁻¹ := by
    refine intervalIntegral.integral_mono_on hyx.2
      ((hint_G.mono (Icc_subset_Icc hyx.1 le_rfl)).intervalIntegrable_of_Icc hyx.2)
      ((hint_F.mono (Icc_subset_Icc hyx.1 le_rfl)).intervalIntegrable_of_Icc hyx.2) fun z hz ↦ ?_
    have hz_in : z ∈ Icc r T := ⟨le_trans hyx.1 hz.1, hz.2⟩
    exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (hF_pos z hz_in))
      (mul_le_mul_of_nonneg_left (hFG z hz_in) (Real.sqrt_nonneg 2))
  by_cases hy₀x_ge : r ≤ y₀ x
  · have hy₀x_mem : y₀ x ∈ Icc r T := ⟨hy₀x_ge, by linarith [hyx.2]⟩
    have h1x₀ := (backward_ivp_time_integral hF_cont hF_pos hy₀_cont hy₀_mono hy₀_1 hy₀_deriv hx
      hy₀x_mem).symm
    have hpos_part : 0 < ∫ z in y₀ x..y x, (Real.sqrt 2 * F z)⁻¹ :=
      intervalIntegral.integral_pos hlt (hint_F.mono (Icc_subset_Icc hy₀x_ge hyx.2))
        (fun z hz ↦ inv_nonneg.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
          (hF_pos z ⟨le_trans hy₀x_ge hz.1.le, le_trans hz.2 hyx.2⟩)).le)
        ⟨y₀ x, ⟨le_rfl, hlt.le⟩, inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
          (hF_pos (y₀ x) hy₀x_mem))⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hint_F.mono (Icc_subset_Icc hy₀x_ge hyx.2)).intervalIntegrable_of_Icc (μ := volume) hlt.le)
      ((hint_F.mono (Icc_subset_Icc hyx.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hyx.2)
    linarith
  · push Not at hy₀x_ge
    obtain ⟨c, hc_Icc, hy₀c⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
      (hy₀_cont.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hy₀x_ge.le, hy₀_1 ▸ (le_trans hyx.1 hyx.2)⟩
    have hxc : x < c := lt_of_le_of_ne hc_Icc.1 fun h ↦ by rw [← h] at hy₀c; linarith
    have h1c : 1 - c = ∫ z in r..T, (Real.sqrt 2 * F z)⁻¹ := by
      rw [← hy₀c]
      exact (backward_ivp_time_integral hF_cont hF_pos hy₀_cont hy₀_mono hy₀_1 hy₀_deriv
        ⟨le_trans hx.1 hc_Icc.1, hc_Icc.2⟩ (by rw [hy₀c]; exact ⟨le_rfl, hyx.1.trans hyx.2⟩)).symm
    have hnonneg_part : 0 ≤ ∫ z in r..y x, (Real.sqrt 2 * F z)⁻¹ :=
      intervalIntegral.integral_nonneg hyx.1 fun z hz ↦
        inv_nonneg.mpr (mul_pos (Real.sqrt_pos.mpr zero_lt_two)
          (hF_pos z ⟨hz.1, le_trans hz.2 hyx.2⟩)).le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hint_F.mono (Icc_subset_Icc le_rfl hyx.2)).intervalIntegrable_of_Icc (μ := volume) hyx.1)
      ((hint_F.mono (Icc_subset_Icc hyx.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hyx.2)
    linarith

/-- Dual first-order backward IVP comparison principle (`y₀ ≤ y` when `y x ∈ [r, T]`). -/
theorem firstOrderIVP_backward_comparison_ge {r T : ℝ} {F G y₀ y : ℝ → ℝ} (hrT : r ≤ T)
    (hF_cont : ContinuousOn F (Icc r T)) (hG_cont : ContinuousOn G (Icc r T))
    (hF_pos : ∀ z ∈ Icc r T, 0 < F z) (hG_pos : ∀ z ∈ Icc r T, 0 < G z)
    (hy₀_cont : ContinuousOn y₀ (Icc 0 1)) (hy_cont : ContinuousOn y (Icc 0 1))
    (hy₀_mono : MonotoneOn y₀ (Icc 0 1)) (hy_mono : MonotoneOn y (Icc 0 1))
    (hy₀_1 : y₀ 1 = T) (hy_1 : y 1 = T)
    (hy₀_deriv : ∀ x ∈ Ioo 0 1, y₀ x ∈ Icc r T → HasDerivAt y₀ (Real.sqrt 2 * F (y₀ x)) x)
    (hy_deriv : ∀ x ∈ Ioo 0 1, y x ∈ Icc r T → HasDerivAt y (Real.sqrt 2 * G (y x)) x)
    (hGF : ∀ z ∈ Icc r T, G z ≤ F z) :
    ∀ x ∈ Icc 0 1, y x ∈ Icc r T → y₀ x ≤ y x := by
  intro x hx hyx
  by_cases hy₀x : y₀ x ∈ Icc r T
  · exact firstOrderIVP_backward_comparison_le hrT hG_cont hF_cont hG_pos hF_pos hy_cont hy₀_cont
      hy_mono hy₀_mono hy_1 hy₀_1 hy_deriv hy₀_deriv hGF x hx hy₀x
  · have hy₀_le_T : y₀ x ≤ T := hy₀_1 ▸ hy₀_mono hx ⟨zero_le_one, le_rfl⟩ hx.2
    linarith [lt_of_not_ge fun h ↦ hy₀x ⟨h, hy₀_le_T⟩, hyx.1]

/-- First-order backward IVP comparison (`y₀ ≤ y` when `y₀ x ∈ [r, T]`). -/
theorem firstOrderIVP_backward_comparison_ge_of_mem {r T : ℝ} {F G y₀ y : ℝ → ℝ} (hrT : r ≤ T)
    (hF_cont : ContinuousOn F (Icc r T)) (hG_cont : ContinuousOn G (Icc r T))
    (hF_pos : ∀ z ∈ Icc r T, 0 < F z) (hG_pos : ∀ z ∈ Icc r T, 0 < G z)
    (hy₀_cont : ContinuousOn y₀ (Icc 0 1)) (hy_cont : ContinuousOn y (Icc 0 1))
    (hy₀_mono : MonotoneOn y₀ (Icc 0 1)) (hy_mono : MonotoneOn y (Icc 0 1))
    (hy₀_1 : y₀ 1 = T) (hy_1 : y 1 = T)
    (hy₀_deriv : ∀ x ∈ Ioo 0 1, y₀ x ∈ Icc r T → HasDerivAt y₀ (Real.sqrt 2 * F (y₀ x)) x)
    (hy_deriv : ∀ x ∈ Ioo 0 1, y x ∈ Icc r T → HasDerivAt y (Real.sqrt 2 * G (y x)) x)
    (hGF : ∀ z ∈ Icc r T, G z ≤ F z) :
    ∀ x ∈ Icc 0 1, y₀ x ∈ Icc r T → y₀ x ≤ y x :=
  firstOrderIVP_backward_comparison_le hrT hG_cont hF_cont hG_pos hF_pos hy_cont hy₀_cont
    hy_mono hy₀_mono hy_1 hy₀_1 hy_deriv hy₀_deriv hGF

/-- Integrated residue criterion (`F ≤ G`): if `F, G ≥ 0` are continuous on `[r, T]`, `F r ≤ G r`,
and `(G² - F²)' ≥ 0` on `(r, T)`, then `F ≤ G` on `[r, T]`. -/
theorem le_of_sq_deriv_le {r T : ℝ} {F G d : ℝ → ℝ} (_hrT : r ≤ T)
    (hF_cont : ContinuousOn F (Icc r T)) (hG_cont : ContinuousOn G (Icc r T))
    (hF_nonneg : ∀ z ∈ Icc r T, 0 ≤ F z) (hG_nonneg : ∀ z ∈ Icc r T, 0 ≤ G z) (hr : F r ≤ G r)
    (hderiv : ∀ z ∈ Ioo r T, HasDerivAt (fun u ↦ G u ^ 2 - F u ^ 2) (d z) z)
    (hd : ∀ z ∈ Ioo r T, 0 ≤ d z) :
    ∀ z ∈ Icc r T, F z ≤ G z := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc r T)
    ((hG_cont.pow 2).sub (hF_cont.pow 2))
    (by rw [interior_Icc]; exact fun z hz ↦ (hderiv z hz).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hd)
  intro z hz
  have hle := hmono ⟨le_rfl, hz.1.trans hz.2⟩ hz hz.1
  dsimp [Pi.sub_apply, Pi.pow_apply] at hle
  have h0 : 0 ≤ G r ^ 2 - F r ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (hF_nonneg r ⟨le_rfl, hz.1.trans hz.2⟩) hr 2)
  nlinarith [le_trans h0 hle, hF_nonneg z hz, hG_nonneg z hz]

/-- Dual integrated residue criterion (`G ≤ F`): if `F, G ≥ 0` are continuous on `[r, T]`,
`G T ≤ F T`, and `(G² - F²)' ≥ 0` on `(r, T)`, then `G ≤ F` on `[r, T]`. -/
theorem ge_of_sq_deriv_ge {r T : ℝ} {F G d : ℝ → ℝ} (_hrT : r ≤ T)
    (hF_cont : ContinuousOn F (Icc r T)) (hG_cont : ContinuousOn G (Icc r T))
    (hF_nonneg : ∀ z ∈ Icc r T, 0 ≤ F z) (hG_nonneg : ∀ z ∈ Icc r T, 0 ≤ G z) (hT : G T ≤ F T)
    (hderiv : ∀ z ∈ Ioo r T, HasDerivAt (fun u ↦ G u ^ 2 - F u ^ 2) (d z) z)
    (hd : ∀ z ∈ Ioo r T, 0 ≤ d z) :
    ∀ z ∈ Icc r T, G z ≤ F z := by
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc r T)
    ((hG_cont.pow 2).sub (hF_cont.pow 2))
    (by rw [interior_Icc]; exact fun z hz ↦ (hderiv z hz).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hd)
  intro z hz
  have hle := hmono hz ⟨hz.1.trans hz.2, le_rfl⟩ hz.2
  dsimp [Pi.sub_apply, Pi.pow_apply] at hle
  have hT0 : G T ^ 2 - F T ^ 2 ≤ 0 :=
    sub_nonpos.mpr (pow_le_pow_left₀ (hG_nonneg T ⟨hz.1.trans hz.2, le_rfl⟩) hT 2)
  nlinarith [le_trans hle hT0, hF_nonneg z hz, hG_nonneg z hz]

end Papers.arxiv_2311_04065
