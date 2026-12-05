/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.EnergyConservation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Levine Concavity Differential Inequality and Integration-by-Parts Helpers (Section 4)

This module proves the analytic and differential-inequality lemmas used in the Levine concavity
blow-up argument for Section 4 of Korzyuk–Rudzko (`arXiv:2303.17483v1`, 2023-03-21):

* `Papers.arxiv_2303_17483.integrableOn_truncated_of_eq_zero`: reduction of half-line integrals
  `∫ x in (0, ∞), h x` to compact intervals `∫ x in 0..X, h x` for functions vanishing past `X`.
* `Papers.arxiv_2303_17483.hasDerivAt_integral_zero_of_contDiffOn`: differentiation under the
  integral sign on `[0, X]` for `C¹(Q̄)` integrands.
* `Papers.arxiv_2303_17483.integral_sq_partialX_eq_neg_integral_mul_partialXX`: spatial
  integration by parts on `[0, X]` under homogeneous boundary flux.
* `Papers.arxiv_2303_17483.concave_le_tangent_at_zero`,
  `Papers.arxiv_2303_17483.levine_concavity_contradiction`: Levine's finite-time blow-up lemma
  for positive `C²` functions satisfying `r * (M')² ≤ M * M''` with `r > 1` and `M'(0) > 0`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  concavity method differential inequality (`M(t)^{1-r}` convexity/concavity blow-up).
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section LevineConcavity

/-- Reduction of a half-line integral `∫ x in (0, ∞), h x` to `∫ x in 0..X, h x` when `h` is
continuous on `[0, X]` and vanishes identically for `x ≥ X`. -/
theorem integrableOn_truncated_of_eq_zero {h : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hc : ContinuousOn h (Set.Icc 0 X)) (hz : ∀ x ≥ X, h x = 0) :
    ∫ x in Set.Ioi (0 : ℝ), h x = ∫ x in (0 : ℝ)..X, h x := by
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) X ∪ Set.Ioi X := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x X with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hX.trans_lt hx
  have hint1 : IntegrableOn h (Set.Ioc 0 X) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
    exact (hc.mono (by rw [Set.uIcc_of_le hX])).intervalIntegrable
  have hint2 : IntegrableOn h (Set.Ioi X) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi X)).congr_fun
      (fun x hx ↦ (hz x (le_of_lt hx)).symm) measurableSet_Ioi
  rw [hIoi, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hz0 : ∫ x in Set.Ioi X, h x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hz x (le_of_lt hx)
  rw [hz0, add_zero, intervalIntegral.integral_of_le hX]

/-- Differentiation under the integral sign on `[0, X]` for a `C¹(Q̄)` integrand, using
`X < X + 1` so `(0, X]` lies strictly inside `(0, X + 1)`. -/
theorem hasDerivAt_integral_zero_of_contDiffOn {K dK : ℝ × ℝ → ℝ} {T₀ X t₀ : ℝ}
    (hX : 0 < X) (ht₀ : t₀ ∈ Set.Ioo 0 T₀)
    (hK : ContinuousOn K closedQuadrant) (hdK_cont : ContinuousOn dK closedQuadrant)
    (hdK : ∀ t ∈ Set.Ioo 0 T₀, ∀ x ∈ Set.Ioo 0 (X + 1),
      HasDerivAt (fun s ↦ K (s, x)) (dK (t, x)) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..X, K (t, x)) (∫ x in (0 : ℝ)..X, dK (t₀, x)) t₀ := by
  set δ : ℝ := min t₀ (T₀ - t₀) / 2
  have hδ : 0 < δ := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
  set a₀ : ℝ := t₀ - δ
  set b₀ : ℝ := t₀ + δ
  have ha₀ : 0 < a₀ := by
    have h1 : δ ≤ t₀ / 2 := by dsimp [δ]; linarith [min_le_left t₀ (T₀ - t₀)]
    dsimp [a₀]
    linarith [ht₀.1]
  have hb₀ : b₀ < T₀ := by
    have h1 : δ ≤ (T₀ - t₀) / 2 := by dsimp [δ]; linarith [min_le_right t₀ (T₀ - t₀)]
    dsimp [b₀]
    linarith [sub_pos.mpr ht₀.2]
  have hbox_sub : Set.Icc a₀ b₀ ×ˢ Set.Icc 0 X ⊆ closedQuadrant := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact mem_closedQuadrant.mpr ⟨ha₀.le.trans ht.1, hx.1⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hdK_cont.mono hbox_sub)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (t₀, 0) ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hX.le⟩⟩)
  have hball_sub : Metric.ball t₀ δ ⊆ Set.Icc a₀ b₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by linarith⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := (0 : ℝ)) (b := X) (F := fun t x ↦ K (t, x))
    (F' := fun x ↦ dK (t₀, x)) (bound := fun _ ↦ M) (s := Metric.ball t₀ δ)
    (Metric.ball_mem_nhds t₀ hδ) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have ht_cc : t ∈ Set.Icc a₀ b₀ := hball_sub ht
    have hct : ContinuousOn (fun x ↦ K (t, x)) (Set.Ioc 0 X) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ha₀.le.trans ht_cc.1, hx.1.le⟩
    rw [Set.uIoc_of_le hX.le]
    exact hct.aestronglyMeasurable measurableSet_Ioc
  · have hct : ContinuousOn (fun x ↦ K (t₀, x)) (Set.Icc 0 X) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht₀.1.le, hx.1⟩
    exact (hct.mono (by rw [Set.uIcc_of_le hX.le])).intervalIntegrable
  · have hct : ContinuousOn (fun x ↦ dK (t₀, x)) (Set.Ioc 0 X) :=
      hdK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht₀.1.le, hx.1.le⟩
    rw [Set.uIoc_of_le hX.le]
    exact hct.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards with x hx
    rw [Set.uIoc_of_le hX.le] at hx
    have hx_oo : x ∈ Set.Ioo 0 (X + 1) := ⟨hx.1, hx.2.trans_lt (by linarith)⟩
    have hlip : LipschitzOnWith (Real.nnabs M) (fun t ↦ K (t, x)) (Set.Icc a₀ b₀) := by
      refine (convex_Icc a₀ b₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t ↦ dK (t, x)) ?_ (fun t ht ↦ ?_)
      · intro t ht
        have ht_oo : t ∈ Set.Ioo 0 T₀ := ⟨lt_of_lt_of_le ha₀ ht.1, lt_of_le_of_lt ht.2 hb₀⟩
        exact (hdK t ht_oo x hx_oo).hasDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, abs_of_nonneg hM0]
        exact hM (t, x) ⟨ht, hx.1.le, hx.2⟩
    exact hlip.mono hball_sub
  · filter_upwards with x hx
    rw [Set.uIoc_of_le hX.le] at hx
    exact hdK t₀ ht₀ x ⟨hx.1, hx.2.trans_lt (by linarith)⟩

/-- Integration by parts identity for spatial derivatives on `[0, X]` when `u` vanishes past `X`
and `u(t, 0) * ∂_x u(t, 0) = 0`. -/
theorem integral_sq_partialX_eq_neg_integral_mul_partialXX {u : ℝ × ℝ → ℝ}
    {t X : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hu : ContDiffOn ℝ 2 u closedQuadrant)
    (hvanX : u (t, X) = 0) (hbd0 : u (t, 0) * partialX u (t, 0) = 0) :
    ∫ x in (0 : ℝ)..X, partialX u (t, x) ^ 2 =
      -(∫ x in (0 : ℝ)..X, u (t, x) * partialXX u (t, x)) := by
  have h1u : ContDiffOn ℝ 1 u closedQuadrant := hu.of_le (by norm_num)
  have h2u : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu
  have hpx1 : ContDiffOn ℝ 1 (partialX u) closedQuadrant := contDiffOn_partialX h2u
  have h_sum_deriv : ∀ x ∈ Set.Icc 0 X,
      HasDerivWithinAt (fun y ↦ u (t, y) * partialX u (t, y))
        (partialX u (t, x) ^ 2 + u (t, x) * partialXX u (t, x)) (Set.Icc 0 X) x := by
    intro x hx
    have hp : (t, x) ∈ closedQuadrant := mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩
    have hd_u : HasDerivWithinAt (fun y ↦ u (t, y)) (partialX u (t, x)) (Set.Icc 0 X) x := by
      have hd := hasDerivWithinAt_partialX h1u hp
      rw [← partialX_eq_fderivWithin h1u hp] at hd
      exact hd.mono Set.Icc_subset_Ici_self
    have hd_px : HasDerivWithinAt (fun y ↦ partialX u (t, y)) (partialXX u (t, x))
        (Set.Icc 0 X) x := by
      have hfd := (hpx1.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) (Set.Ici 0) x :=
        (hasDerivWithinAt_const x (Set.Ici 0) t).prodMk (hasDerivWithinAt_id x (Set.Ici 0))
      have hd_ici : HasDerivWithinAt (fun y ↦ partialX u (t, y))
          (fderivWithin ℝ (partialX u) closedQuadrant (t, x) (0, 1)) (Set.Ici 0) x :=
        hfd.comp_hasDerivWithinAt x hline fun y hy ↦ mem_closedQuadrant.mpr ⟨ht.le, hy⟩
      have heq : partialXX u (t, x) =
          fderivWithin ℝ (partialX u) closedQuadrant (t, x) (0, 1) := by
        rw [partialXX_def]
        exact hd_ici.derivWithin ((uniqueDiffOn_Ici 0) x hx.1)
      rw [← heq] at hd_ici
      exact hd_ici.mono Set.Icc_subset_Ici_self
    have hmul := hd_u.mul hd_px
    convert hmul using 1
    ring
  have h_sum_cont : ContinuousOn
      (fun x ↦ partialX u (t, x) ^ 2 + u (t, x) * partialXX u (t, x)) (Set.Icc 0 X) := by
    have h1 : ContinuousOn (fun x ↦ partialX u (t, x)) (Set.Icc 0 X) :=
      hpx1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩
    have h2' : ContinuousOn (fun x ↦ u (t, x)) (Set.Icc 0 X) :=
      hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩
    have h3 : ContinuousOn (fun x ↦ partialXX u (t, x)) (Set.Icc 0 X) :=
      (continuousOn_partialXX hu).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩
    exact (h1.pow 2).add (h2'.mul h3)
  have h_ftc :
      ∫ x in (0 : ℝ)..X, (partialX u (t, x) ^ 2 + u (t, x) * partialXX u (t, x)) =
        u (t, X) * partialX u (t, X) - u (t, 0) * partialX u (t, 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX.le
      (f := fun y ↦ u (t, y) * partialX u (t, y))
      (f' := fun y ↦ partialX u (t, y) ^ 2 + u (t, y) * partialXX u (t, y)) ?_ ?_ ?_
    · exact (hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y (hy : y ∈ Set.Icc 0 X) ↦ mem_closedQuadrant.mpr ⟨ht.le, hy.1⟩).mul
        (hpx1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y (hy : y ∈ Set.Icc 0 X) ↦ mem_closedQuadrant.mpr ⟨ht.le, hy.1⟩)
    · intro x hx
      exact (h_sum_deriv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX.le]
      exact h_sum_cont.integrableOn_Icc
  have hint1 : IntervalIntegrable (fun x ↦ partialX u (t, x) ^ 2) volume 0 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX.le]
    exact ((hpx1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x (hx : x ∈ Set.Icc 0 X) ↦
        mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩).pow 2).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun x ↦ u (t, x) * partialXX u (t, x)) volume 0 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX.le]
    exact ((hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x (hx : x ∈ Set.Icc 0 X) ↦ mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩).mul
      ((continuousOn_partialXX hu).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x (hx : x ∈ Set.Icc 0 X) ↦
          mem_closedQuadrant.mpr ⟨ht.le, hx.1⟩)).integrableOn_Icc
  rw [intervalIntegral.integral_add hint1 hint2, hvanX, zero_mul, hbd0, sub_zero] at h_ftc
  linarith

/-- Nonpositive second derivative forces concavity on `[0, T₀]`:
`y T ≤ y 0 + y' 0 * T` for all `T ∈ [0, T₀]`. -/
theorem concave_le_tangent_at_zero {y y' : ℝ → ℝ} {T₀ T : ℝ}
    (hT₀ : 0 < T₀) (hT : T ∈ Set.Icc 0 T₀)
    (hy_cont : ContinuousOn y (Set.Icc 0 T₀))
    (hy'_cont : ContinuousOn y' (Set.Icc 0 T₀))
    (hy_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt y (y' t) t)
    (hy'_anti : ∀ t ∈ Set.Ioo 0 T₀, ∃ y'' : ℝ, HasDerivAt y' y'' t ∧ y'' ≤ 0) :
    y T ≤ y 0 + y' 0 * T := by
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · simp
  have hy'_le_0 : ∀ t ∈ Set.Ioo 0 T₀, y' t ≤ y' 0 := by
    intro t ht
    have hanti : AntitoneOn y' (Set.Icc 0 T₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₀) hy'_cont (fun s hs ↦ ?_) ?_
      · rw [interior_Icc] at hs
        obtain ⟨d, hd, _⟩ := hy'_anti s hs
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hle⟩ := hy'_anti s hs
        simpa [hd.deriv] using hle
    exact hanti ⟨le_rfl, hT₀.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope y y' hTpos
    (hy_cont.mono (Set.Icc_subset_Icc le_rfl hT.2))
    fun t ht ↦ hy_deriv t ⟨ht.1, lt_of_lt_of_le ht.2 hT.2⟩
  have hc' : y' c ≤ y' 0 := hy'_le_0 c ⟨hc.1, lt_of_lt_of_le hc.2 hT.2⟩
  have hdiv : (y T - y 0) / T ≤ y' 0 := by
    simpa [sub_zero, hmv] using hc'
  have : y T - y 0 ≤ y' 0 * T := (div_le_iff₀ hTpos).mp hdiv
  linarith

/-- Levine concavity contradiction: if `M, Mp` are positive at `0` with `Mp 0 > 0`, `M > 0`,
`M' = Mp`, `Mp' = Mpp`, and `r * Mp^2 ≤ M * Mpp` for `r > 1` on `[0, T₀]` with
`T₀ > M 0 / ((r - 1) * Mp 0)`, no such `(M, Mp)` can exist. -/
theorem levine_concavity_contradiction {M Mp Mpp : ℝ → ℝ} {r T₀ : ℝ}
    (hr1 : 1 < r) (hM0 : 0 < M 0) (hMp0 : 0 < Mp 0)
    (hT₀_gt : M 0 / ((r - 1) * Mp 0) < T₀)
    (hM_pos : ∀ t ∈ Set.Icc 0 T₀, 0 < M t)
    (hM_cont : ContinuousOn M (Set.Icc 0 T₀))
    (hMp_cont : ContinuousOn Mp (Set.Icc 0 T₀))
    (hM_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt M (Mp t) t)
    (hMp_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt Mp (Mpp t) t)
    (hlevine : ∀ t ∈ Set.Ioo 0 T₀, r * Mp t ^ 2 ≤ M t * Mpp t) :
    False := by
  set tStar : ℝ := M 0 / ((r - 1) * Mp 0)
  have htStar_pos : 0 < tStar := div_pos hM0 (mul_pos (sub_pos.mpr hr1) hMp0)
  have hT₀ : 0 < T₀ := htStar_pos.trans hT₀_gt
  let y : ℝ → ℝ := fun t ↦ M t ^ (1 - r)
  let y' : ℝ → ℝ := fun t ↦ (1 - r) * M t ^ (-r) * Mp t
  have hy_cont : ContinuousOn y (Set.Icc 0 T₀) :=
    hM_cont.rpow continuousOn_const fun t ht ↦ Or.inl (hM_pos t ht).ne'
  have hy'_cont : ContinuousOn y' (Set.Icc 0 T₀) :=
    (continuousOn_const.mul
      (hM_cont.rpow continuousOn_const fun t ht ↦ Or.inl (hM_pos t ht).ne')).mul hMp_cont
  have hy_deriv : ∀ t ∈ Set.Ioo 0 T₀, HasDerivAt y (y' t) t := by
    intro t ht
    have hr_pow : HasDerivAt (fun m : ℝ ↦ m ^ (1 - r)) ((1 - r) * M t ^ ((1 - r) - 1)) (M t) :=
      Real.hasDerivAt_rpow_const (Or.inl (hM_pos t ⟨ht.1.le, ht.2.le⟩).ne')
    have hcomp : HasDerivAt (fun s ↦ M s ^ (1 - r)) ((1 - r) * M t ^ ((1 - r) - 1) * Mp t) t :=
      hr_pow.comp t (hM_deriv t ht)
    have hexp : (1 - r) - 1 = -r := by ring
    dsimp [y, y']
    rwa [hexp] at hcomp
  have hy'_anti : ∀ t ∈ Set.Ioo 0 T₀, ∃ y'' : ℝ, HasDerivAt y' y'' t ∧ y'' ≤ 0 := by
    intro t ht
    have hMpos_t : 0 < M t := hM_pos t ⟨ht.1.le, ht.2.le⟩
    have hd_Mr : HasDerivAt (fun s ↦ M s ^ (-r)) ((-r) * M t ^ (-r - 1) * Mp t) t := by
      have hrp : HasDerivAt (fun m : ℝ ↦ m ^ (-r)) ((-r) * M t ^ (-r - 1)) (M t) :=
        Real.hasDerivAt_rpow_const (Or.inl hMpos_t.ne')
      exact hrp.comp t (hM_deriv t ht)
    have hd_y' : HasDerivAt y'
        ((1 - r) * (((-r) * M t ^ (-r - 1) * Mp t) * Mp t + M t ^ (-r) * Mpp t)) t := by
      simpa [y', Function.comp_def, mul_assoc] using (hd_Mr.mul (hMp_deriv t ht)).const_mul (1 - r)
    refine ⟨_, hd_y', ?_⟩
    have hexp : M t ^ (-r) = M t ^ (1 : ℝ) * M t ^ (-r - 1) := by
      rw [← Real.rpow_add hMpos_t]
      ring_nf
    rw [Real.rpow_one] at hexp
    have hfactor :
        (1 - r) * (((-r) * M t ^ (-r - 1) * Mp t) * Mp t + M t ^ (-r) * Mpp t) =
          -(r - 1) * M t ^ (-r - 1) * (M t * Mpp t - r * Mp t ^ 2) := by
      rw [hexp]
      ring
    rw [hfactor]
    have hpow_nonneg : 0 ≤ M t ^ (-r - 1) := (Real.rpow_pos_of_pos hMpos_t _).le
    have hdiff_nonneg : 0 ≤ M t * Mpp t - r * Mp t ^ 2 := sub_nonneg.mpr (hlevine t ht)
    have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
    nlinarith [mul_nonneg hpow_nonneg hdiff_nonneg]
  have hconc := concave_le_tangent_at_zero hT₀ ⟨htStar_pos.le, hT₀_gt.le⟩ hy_cont hy'_cont
    hy_deriv hy'_anti
  have hy_pos_tStar : 0 < y tStar :=
    Real.rpow_pos_of_pos (hM_pos tStar ⟨htStar_pos.le, hT₀_gt.le⟩) _
  have hy_lin_zero : y 0 + y' 0 * tStar = 0 := by
    have hpow_eq : M 0 ^ (1 - r) = M 0 ^ (1 : ℝ) * M 0 ^ (-r) := by
      rw [← Real.rpow_add hM0]
      ring_nf
    rw [Real.rpow_one] at hpow_eq
    dsimp [y, y']
    rw [hpow_eq]
    have hne : (r - 1) * Mp 0 ≠ 0 := mul_ne_zero (sub_pos.mpr hr1).ne' hMp0.ne'
    dsimp [tStar]
    field_simp [hne]
    ring
  linarith [hconc, hy_pos_tStar, hy_lin_zero]

end LevineConcavity

end Papers.arxiv_2303_17483
