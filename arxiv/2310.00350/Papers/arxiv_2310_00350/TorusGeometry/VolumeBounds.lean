module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.BooleanPercolation.Subcritical

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclidean Ball-Union Volume Lower Bounds

Elementary volume lower bounds for crescents, two-ball unions with separated centers, and
diameter-endpoint unions minus the lens in `EuclideanSpace ℝ (Fin d)`, supporting the random
geometric graph connectivity proofs in Section 6.1 and Appendix A of Bobrowski–Skraba
(`arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.crescentConst`, `Papers.arxiv_2310_00350.crescentConst_pos`,
  `Papers.arxiv_2310_00350.crescent_volume_lower_bound_unit`,
  `Papers.arxiv_2310_00350.crescent_volume_lower_bound`: linear-in-displacement volume lower
  bound for `Metric.closedBall y r \ Metric.closedBall 0 r`.
- `Papers.arxiv_2310_00350.two_balls_union_volume_lower_bound`: `(1 + 2^{-d}) r^d ω_d` lower
  bound for `Metric.closedBall x r ∪ Metric.closedBall y r` whenever `r < dist x y`.
- `Papers.arxiv_2310_00350.diameter_endpoint_empty_volume_lower_bound`: for `d ≥ 2` and
  `δ₀ * r < dist x y ≤ R₀ * r`, a uniform `(1 + 2 * η) r^d ω_d` lower bound for the union of
  radius-`r` balls around `x, y` outside the diameter lens
  `Metric.closedBall x (dist x y) ∩ Metric.closedBall y (dist x y)`.

## Source correspondence

- `main.tex` Section 6.1 and Appendix A (lines 475–528, 649–660): geometric volume estimates for
  connectivity and component-count second-moment bounds in $G(n, r)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section EuclideanVolumeBounds

private lemma norm_euclideanSpace_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 i

/-- Existence of a linear isometry of `EuclideanSpace ℝ (Fin d)` mapping the first standard basis
vector to any prescribed unit vector `u` (constructed by Householder reflection). -/
private lemma exists_linearIsometryEquiv_single_zero {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) = u := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSpace_single_one ⟨0, hd⟩
  by_cases h : u = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simpa [e₀] using h.symm⟩
  · let v : EuclideanSpace ℝ (Fin d) := e₀ - u
    have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
    let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v).toLinearMap).smulRight v
    have hf_apply (x : EuclideanSpace ℝ (Fin d)) :
        f x = x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v := by
      simp [f, div_mul_eq_mul_div, mul_div_assoc]
    have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖f x‖ = ‖x‖ := by
      rw [hf_apply]
      have hsq : ‖x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x v]
        field_simp [hv_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (x - (2 * ⟪v, x⟫ / ‖v‖ ^ 2) • v), norm_nonneg x]
    have hinv (x : EuclideanSpace ℝ (Fin d)) : f (f x) = x := by
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (⟪v, x⟫ - 2 * ⟪v, x⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * ⟪v, x⟫ / ‖v‖ ^ 2) := by
        field_simp [hv_sq_pos.ne']
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hinv
        norm_map' := hnorm }
    refine ⟨U, ?_⟩
    change f e₀ = u
    rw [hf_apply]
    have hve₀ : 2 * ⟪v, e₀⟫ = ‖v‖ ^ 2 := by
      have hvsq : ‖v‖ ^ 2 = ‖e₀‖ ^ 2 - 2 * ⟪e₀, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real e₀ u
      have hin : ⟪v, e₀⟫ = ‖e₀‖ ^ 2 - ⟪u, e₀⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm e₀ u] at hin
      rw [hvsq, hin, he₀, hu]
      ring
    rw [hve₀, div_self hv_sq_pos.ne', one_smul]
    simp [v]

/-- Measure-preserving splitting of `EuclideanSpace ℝ (Fin (m + 1))` into `ℝ × EuclideanSpace ℝ
(Fin m)` along the first coordinate. -/
private noncomputable def splitFirstEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ)))

private lemma splitFirstEquiv_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitFirstEquiv m x = (x.ofLp 0, WithLp.toLp 2 fun i : Fin m ↦ x.ofLp i.succ) := by
  rfl

private lemma splitFirstEquiv_symm_zero (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ((splitFirstEquiv m).symm (a, y)).ofLp 0 = a := by
  change Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) a y.ofLp 0 = a
  rfl

private lemma splitFirstEquiv_symm_succ (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ((splitFirstEquiv m).symm (a, y)).ofLp j.succ = y.ofLp j := by
  change Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) a y.ofLp j.succ = y.ofLp j
  rfl

private lemma splitFirstEquiv_symm_norm_sq (m : ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖(splitFirstEquiv m).symm (a, y)‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, splitFirstEquiv_symm_zero, splitFirstEquiv_symm_succ]

private lemma norm_sq_eq_splitFirst (m : ℕ) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + ‖(splitFirstEquiv m z).2‖ ^ 2 := by
  have h := splitFirstEquiv_symm_norm_sq m (splitFirstEquiv m z).1 (splitFirstEquiv m z).2
  rw [MeasurableEquiv.symm_apply_apply] at h
  exact h

private lemma measurePreserving_splitFirstEquiv (m : ℕ) :
    MeasurePreserving (splitFirstEquiv m)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))
  exact h3.comp (h2.comp h1)

/-- Explicit positive constant in the Euclidean crescent volume lower bound. -/
noncomputable def crescentConst (d : ℕ) : ℝ :=
  min ((1 / 2 : ℝ) ^ (d - 1) * unitBallVolume (d - 1)) ((1 / 4 : ℝ) ^ d * unitBallVolume d)

/-- Definitional formula for `crescentConst`. -/
theorem crescentConst_def (d : ℕ) :
    crescentConst d =
      min ((1 / 2 : ℝ) ^ (d - 1) * unitBallVolume (d - 1))
        ((1 / 4 : ℝ) ^ d * unitBallVolume d) := by
  rfl

/-- `crescentConst d` is strictly positive for every `d : ℕ`. -/
theorem crescentConst_pos (d : ℕ) : 0 < crescentConst d :=
  lt_min (mul_pos (by positivity) (unitBallVolume_pos (d - 1)))
    (mul_pos (by positivity) (unitBallVolume_pos d))

/-- Unit-radius Euclidean crescent volume lower bound: for `1 ≤ d` and every `y ∈ ℝ^d`,
`volume (closedBall y 1 \ closedBall 0 1) ≥ crescentConst d * min 1 ‖y‖`. -/
theorem crescent_volume_lower_bound_unit {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (crescentConst d * min 1 ‖y‖) ≤
      volume (Metric.closedBall y 1 \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  by_cases hy : y = 0
  · subst hy
    simp
  have ht_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set t : ℝ := ‖y‖ with ht_def
  let u : EuclideanSpace ℝ (Fin d) := t⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← ht_def,
      inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hd hu
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hUe₀ : U (t • e₀) = y := by
    rw [map_smul, hU, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hvol_rot : volume (Metric.closedBall y 1 \ Metric.closedBall 0 1) =
      volume (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1) := by
    have hpre : U ⁻¹' (Metric.closedBall y 1 \ Metric.closedBall 0 1) =
        Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1 := by
      ext z
      have h0 : dist (U z) 0 = dist z 0 := by simp
      have h1 : dist (U z) y = dist z (t • e₀) := by rw [← hUe₀, U.dist_map]
      simp only [mem_preimage, mem_sdiff, Metric.mem_closedBall, h0, h1]
    rw [← hpre]
    exact (U.measurePreserving.measure_preimage
      (measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet).symm
  rw [hvol_rot]
  by_cases ht1 : 1 < t
  · have hsub : Metric.closedBall ((t + 1 / 4) • e₀) (1 / 4) ⊆
        Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1 := by
      intro z hz
      have hz' : ‖z - (t + 1 / 4) • e₀‖ ≤ 1 / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have he₀ : ‖e₀‖ = 1 := norm_euclideanSpace_single_one ⟨0, hd⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : ‖z - t • e₀‖ ≤ ‖z - (t + 1 / 4) • e₀‖ + ‖(1 / 4 : ℝ) • e₀‖ := by
          simpa [add_smul, sub_add_eq_sub_sub] using
            norm_add_le (z - (t + 1 / 4) • e₀) ((1 / 4 : ℝ) • e₀)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one] at htri
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right, not_le]
        have htri : ‖(t + 1 / 4) • e₀‖ ≤ ‖z‖ + ‖z - (t + 1 / 4) • e₀‖ := by
          have h1 := norm_add_le z ((t + 1 / 4) • e₀ - z)
          rw [add_sub_cancel, norm_sub_rev] at h1
          exact h1
        rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one] at htri
        linarith
    calc ENNReal.ofReal (crescentConst d * min 1 t)
        = ENNReal.ofReal (crescentConst d * 1) := by rw [min_eq_left ht1.le]
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ d * unitBallVolume d) := by
          rw [mul_one]
          exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = volume (Metric.closedBall ((t + 1 / 4) • e₀) (1 / 4)) :=
          (volume_closedBall_eq_unitBallVolume _ (by norm_num)).symm
      _ ≤ volume (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1) := measure_mono hsub
  · push Not at ht1
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
    let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      {p | p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / 2) ∧
        Real.sqrt (1 - ‖p.2‖ ^ 2) < p.1 ∧ p.1 ≤ Real.sqrt (1 - ‖p.2‖ ^ 2) + t}
    have hSm : MeasurableSet S := by
      have h1 : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin m) |
          p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / 2)} :=
        measurableSet_closedBall.preimage measurable_snd
      have hrt : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          Real.sqrt (1 - ‖p.2‖ ^ 2) :=
        Real.continuous_sqrt.measurable.comp
          (measurable_const.sub ((continuous_norm.measurable.comp measurable_snd).pow_const 2))
      exact h1.inter ((measurableSet_lt hrt measurable_fst).inter
        (measurableSet_le measurable_fst (hrt.add measurable_const)))
    have hS_sub : S ⊆ (splitFirstEquiv m).symm ⁻¹'
        (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1) := by
      rintro ⟨a, x'⟩ ⟨hx', hlo, hhi⟩
      have hx'_le : ‖x'‖ ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx'
      have h1sub : 3 / 4 ≤ 1 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
      set h := Real.sqrt (1 - ‖x'‖ ^ 2)
      have hh_sq : h ^ 2 = 1 - ‖x'‖ ^ 2 := Real.sq_sqrt (by linarith)
      have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
      have h2h : 1 < 2 * h := by nlinarith
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub_eq : (splitFirstEquiv m).symm (a, x') - t • e₀ =
            (splitFirstEquiv m).symm (a - t, x') := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [PiLp.sub_apply, splitFirstEquiv_symm_zero, e₀]
          · intro j
            simp [PiLp.sub_apply, splitFirstEquiv_symm_succ, e₀]
        rw [hsub_eq]
        have hsq_le : ‖(splitFirstEquiv m).symm (a - t, x')‖ ^ 2 ≤ 1 := by
          rw [splitFirstEquiv_symm_norm_sq]
          have hsq_at : (a - t) ^ 2 ≤ h ^ 2 := by nlinarith
          linarith
        nlinarith [norm_nonneg ((splitFirstEquiv m).symm (a - t, x'))]
      · rw [Metric.mem_closedBall, dist_zero_right, not_le]
        have hsq_gt : 1 < ‖(splitFirstEquiv m).symm (a, x')‖ ^ 2 := by
          rw [splitFirstEquiv_symm_norm_sq]
          nlinarith
        nlinarith [norm_nonneg ((splitFirstEquiv m).symm (a, x'))]
    have hvolS : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) S =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m * unitBallVolume m * t) := by
      rw [Measure.prod_apply_symm hSm]
      have hfib (x' : EuclideanSpace ℝ (Fin m)) :
          volume ((fun a : ℝ ↦ (a, x')) ⁻¹' S) =
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / 2)).indicator
              (fun _ ↦ ENNReal.ofReal t) x' := by
        by_cases hx' : x' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (1 / 2)
        · rw [indicator_of_mem hx']
          have hpre : (fun a : ℝ ↦ (a, x')) ⁻¹' S =
              Set.Ioc (Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2) + t) := by
            ext a
            simp only [S, mem_preimage, mem_ofPred_eq, mem_Ioc, hx', true_and]
          rw [hpre, Real.volume_Ioc, add_sub_cancel_left]
        · rw [indicator_of_notMem hx']
          have hpre : (fun a : ℝ ↦ (a, x')) ⁻¹' S = ∅ := by
            ext a
            simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, hx', false_and]
          rw [hpre, measure_empty]
      simp_rw [hfib]
      rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
        Measure.restrict_apply_univ, volume_closedBall_eq_unitBallVolume _ (by norm_num),
        ← ENNReal.ofReal_mul ht_pos.le, mul_comm t]
    have hmp_symm := (measurePreserving_splitFirstEquiv m).symm (splitFirstEquiv m)
    have hvol_eq : volume (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1) =
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m))))
          ((splitFirstEquiv m).symm ⁻¹'
            (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1)) :=
      (hmp_symm.measure_preimage
        (measurableSet_closedBall.diff measurableSet_closedBall).nullMeasurableSet).symm
    calc ENNReal.ofReal (crescentConst (m + 1) * min 1 t)
        = ENNReal.ofReal (crescentConst (m + 1) * t) := by rw [min_eq_right ht1]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m * unitBallVolume m * t) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ht_pos.le)
          simp [crescentConst_def]
      _ = ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) S :=
          hvolS.symm
      _ ≤ volume (Metric.closedBall (t • e₀) 1 \ Metric.closedBall 0 1) := by
          rw [hvol_eq]
          exact measure_mono hS_sub

/-- Scaled Euclidean crescent volume lower bound: for `1 ≤ d`, `0 < r`, and every `y ∈ ℝ^d`,
`volume (closedBall y r \ closedBall 0 r) ≥ crescentConst d * r ^ (d - 1) * min r ‖y‖`. -/
theorem crescent_volume_lower_bound {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (crescentConst d * r ^ (d - 1) * min r ‖y‖) ≤
      volume (Metric.closedBall y r \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have himg : Metric.closedBall y r \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      r • (Metric.closedBall (r⁻¹ • y) 1 \ Metric.closedBall 0 1) := by
    ext z
    simp only [mem_sdiff, Metric.mem_closedBall, dist_eq_norm, sub_zero, Set.mem_smul_set]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ⟨r⁻¹ • z, ⟨?_, ?_⟩, smul_inv_smul₀ hr.ne' z⟩,
      fun ⟨w, ⟨hw1, hw2⟩, hrz⟩ ↦ ?_⟩
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, mul_one]
      exact hz1
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), not_le,
        lt_inv_mul_iff₀ hr, mul_one]
      exact lt_of_not_ge hz2
    · subst hrz
      refine ⟨?_, ?_⟩
      · have h2 : r • w - y = r • (w - r⁻¹ • y) := by rw [smul_sub, smul_inv_smul₀ hr.ne']
        rw [h2, norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith
      · rw [norm_smul, Real.norm_of_nonneg hr.le, not_le]
        nlinarith [lt_of_not_ge hw2]
  rw [himg, Measure.addHaar_smul volume r, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]
  have h1 := crescent_volume_lower_bound_unit hd (r⁻¹ • y)
  have hmul : ENNReal.ofReal (r ^ d) * ENNReal.ofReal (crescentConst d * min 1 ‖r⁻¹ • y‖) ≤
      ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (r⁻¹ • y) 1 \ Metric.closedBall 0 1) := by
    gcongr
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le d)] at hmul
  refine le_trans (le_of_eq ?_) hmul
  congr 1
  have hr_pow : r ^ d = r ^ (d - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hr_pow]
  have hmin : r * min 1 (r⁻¹ * ‖y‖) = min r ‖y‖ := by
    rw [mul_min_of_nonneg _ _ hr.le, mul_one, mul_inv_cancel_left₀ hr.ne']
  calc crescentConst d * r ^ (d - 1) * min r ‖y‖
      = crescentConst d * r ^ (d - 1) * (r * min 1 (r⁻¹ * ‖y‖)) := by rw [hmin]
    _ = r ^ (d - 1) * r * (crescentConst d * min 1 (r⁻¹ * ‖y‖)) := by ring

/-- **Two-disjoint-centers ball-union volume lower bound**: whenever `0 < r < dist x y` in
`EuclideanSpace ℝ (Fin d)`, `volume (closedBall x r ∪ closedBall y r) ≥ (1 + 2^{-d}) r^d ω_d`. -/
theorem two_balls_union_volume_lower_bound {d : ℕ} {r : ℝ} (hr : 0 < r)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : r < dist x y) :
    ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ d) * r ^ d * unitBallVolume d) ≤
      volume (Metric.closedBall x r ∪ Metric.closedBall y r) := by
  have hd_pos : 0 < dist x y := hr.trans hxy
  let u : EuclideanSpace ℝ (Fin d) := (dist x y)⁻¹ • (y - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm y x,
      inv_mul_cancel₀ hd_pos.ne']
  let c : EuclideanSpace ℝ (Fin d) := y + (r / 2) • u
  let B' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c (r / 2)
  have hB'_sub : B' ⊆ Metric.closedBall y r := by
    intro z hz
    rw [Metric.mem_closedBall]
    have hzc : dist z c < r / 2 := Metric.mem_ball.mp hz
    have hcy : dist c y = r / 2 := by
      simp [c, dist_eq_norm, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2), hu]
    linarith [dist_triangle z c y]
  have hdisj : Disjoint (Metric.closedBall x r) B' := by
    rw [Set.disjoint_left]
    intro z hzx hzB
    have hzx' : dist z x ≤ r := Metric.mem_closedBall.mp hzx
    have hzc : dist z c < r / 2 := Metric.mem_ball.mp hzB
    have hcx : dist c x = dist x y + r / 2 := by
      have hsub : c - x = (dist x y + r / 2) • u := by
        have hyx : y - x = dist x y • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hd_pos.ne']
        calc c - x = (y - x) + (r / 2) • u := by simp [c]; abel
          _ = dist x y • u + (r / 2) • u := by rw [hyx]
          _ = (dist x y + r / 2) • u := (add_smul _ _ _).symm
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    linarith [dist_triangle c z x, dist_comm c z]
  have hunion : Metric.closedBall x r ∪ B' ⊆ Metric.closedBall x r ∪ Metric.closedBall y r :=
    union_subset_union_right _ hB'_sub
  have hvolB' : volume B' = ENNReal.ofReal ((r / 2) ^ d * unitBallVolume d) := by
    have hr2 : 0 < r / 2 := by linarith
    have hsub : Metric.closedBall c (r / 2) ⊆ Metric.ball c (r / 2) ∪ Metric.sphere c (r / 2) :=
      fun z hz ↦ (lt_or_eq_of_le (Metric.mem_closedBall.mp hz)).imp id id
    have hle : volume (Metric.closedBall c (r / 2)) ≤ volume B' :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans_eq
        (by rw [Measure.addHaar_sphere_of_ne_zero volume c hr2.ne', add_zero]))
    rw [le_antisymm (measure_mono Metric.ball_subset_closedBall) hle,
      volume_closedBall_eq_unitBallVolume c hr2.le]
  have hnn1 : 0 ≤ r ^ d * unitBallVolume d :=
    mul_nonneg (pow_nonneg hr.le d) (unitBallVolume_nonneg d)
  have hnn2 : 0 ≤ (r / 2) ^ d * unitBallVolume d :=
    mul_nonneg (pow_nonneg (by linarith) d) (unitBallVolume_nonneg d)
  calc ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ d) * r ^ d * unitBallVolume d)
      = ENNReal.ofReal (r ^ d * unitBallVolume d + (r / 2) ^ d * unitBallVolume d) := by
          congr 1
          rw [div_eq_mul_inv, mul_pow, inv_eq_one_div]
          ring
    _ = volume (Metric.closedBall x r) + volume B' := by
          rw [ENNReal.ofReal_add hnn1 hnn2, volume_closedBall_eq_unitBallVolume x hr.le, hvolB']
    _ = volume (Metric.closedBall x r ∪ B') := (measure_union hdisj measurableSet_ball).symm
    _ ≤ volume (Metric.closedBall x r ∪ Metric.closedBall y r) := measure_mono hunion

/-- **Diameter-endpoint empty-volume lower bound** (`d ≥ 2`): for `0 < δ₀` and `0 < R₀`, there
exists `η > 0` depending only on `d, δ₀, R₀` such that whenever `0 < r` and
`δ₀ * r < dist x y ≤ R₀ * r` in `EuclideanSpace ℝ (Fin d)`, the union of radius-`r` balls around
`x` and `y` minus the lens `closedBall x (dist x y) ∩ closedBall y (dist x y)` has volume at least
`(1 + 2 * η) * r ^ d * unitBallVolume d`. -/
theorem diameter_endpoint_empty_volume_lower_bound {d : ℕ} (hd : 2 ≤ d) {δ₀ R₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hR₀ : 0 < R₀) :
    ∃ η > 0, ∀ {r : ℝ}, 0 < r → ∀ x y : EuclideanSpace ℝ (Fin d),
      δ₀ * r < dist x y → dist x y ≤ R₀ * r →
      ENNReal.ofReal ((1 + 2 * η) * r ^ d * unitBallVolume d) ≤
        volume ((Metric.closedBall x r ∪ Metric.closedBall y r) \
          (Metric.closedBall x (dist x y) ∩ Metric.closedBall y (dist x y))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let h : ℝ := min (min (δ₀ / 2) (1 / (9 * R₀))) (1 / 4)
  have hh_pos : 0 < h := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hann_pos : 0 < ((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m) * unitBallVolume m := by
    have hpow : (1 / 2 : ℝ) ^ m < (3 / 4 : ℝ) ^ m :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    exact mul_pos (sub_pos.mpr hpow) (unitBallVolume_pos m)
  let η : ℝ := h * (((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m) * unitBallVolume m) /
    unitBallVolume (m + 1)
  have hη_pos : 0 < η := div_pos (mul_pos hh_pos hann_pos) (unitBallVolume_pos (m + 1))
  refine ⟨η, hη_pos, fun {r} hr x y hlo hhi ↦ ?_⟩
  set D : ℝ := dist x y / r
  have hD_lo : δ₀ < D := (lt_div_iff₀ hr).mpr hlo
  have hD_hi : D ≤ R₀ := (div_le_iff₀ hr).mpr hhi
  have hD_pos : 0 < D := hδ₀.trans hD_lo
  have hd_pos : 0 < dist x y := by linarith [mul_pos hδ₀ hr]
  let u : EuclideanSpace ℝ (Fin (m + 1)) := (dist x y)⁻¹ • (y - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm, dist_comm y x,
      inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero (by omega : 1 ≤ m + 1) hu
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hUe₀ : x + r • U (D • e₀) = y := by
    rw [map_smul, hU, smul_smul, show r * D = dist x y from mul_div_cancel₀ _ hr.ne',
      smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, add_sub_cancel]
  let A₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (Metric.closedBall 0 1 ∪ Metric.closedBall (D • e₀) 1) \
      (Metric.closedBall 0 D ∩ Metric.closedBall (D • e₀) D)
  have hred : (Metric.closedBall x r ∪ Metric.closedBall y r) \
      (Metric.closedBall x (dist x y) ∩ Metric.closedBall y (dist x y)) =
      (x + ·) '' (r • (U '' A₀)) := by
    ext z
    simp only [mem_sdiff, mem_union, mem_inter_iff, Metric.mem_closedBall, mem_image,
      Set.mem_smul_set]
    have hdist0 (w : EuclideanSpace ℝ (Fin (m + 1))) :
        dist (x + r • U w) x = r * dist w 0 := by
      simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.le, U.norm_map]
    have hdist1 (w : EuclideanSpace ℝ (Fin (m + 1))) :
        dist (x + r • U w) y = r * dist w (D • e₀) := by
      rw [← hUe₀, dist_add_left, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_of_nonneg hr.le, U.norm_map, ← dist_eq_norm]
    have hrD : dist x y = r * D := (mul_div_cancel₀ _ hr.ne').symm
    have hmul1 (a : ℝ) : r * a ≤ r ↔ a ≤ 1 := by
      simpa [mul_one] using mul_le_mul_iff_right₀ hr (b := a) (c := 1)
    have hmulD (a : ℝ) : r * a ≤ r * D ↔ a ≤ D := mul_le_mul_iff_right₀ hr
    constructor
    · intro hz
      let w : EuclideanSpace ℝ (Fin (m + 1)) := U.symm (r⁻¹ • (z - x))
      have hwz : x + r • U w = z := by simp [w, smul_inv_smul₀ hr.ne']
      refine ⟨r • U w, ⟨U w, ⟨w, ?_, rfl⟩, rfl⟩, hwz⟩
      rw [← hwz, hdist0, hdist1, hrD] at hz
      simpa only [A₀, mem_sdiff, mem_union, mem_inter_iff, Metric.mem_closedBall, hmul1, hmulD]
        using hz
    · rintro ⟨_, ⟨_, ⟨w, hwA, rfl⟩, rfl⟩, rfl⟩
      rw [hdist0, hdist1, hrD]
      simpa only [A₀, mem_sdiff, mem_union, mem_inter_iff, Metric.mem_closedBall, hmul1, hmulD]
        using hwA
  have hvol_red : volume ((Metric.closedBall x r ∪ Metric.closedBall y r) \
      (Metric.closedBall x (dist x y) ∩ Metric.closedBall y (dist x y))) =
      ENNReal.ofReal (r ^ (m + 1)) * volume A₀ := by
    rw [hred]
    have h1 : volume ((x + ·) '' (r • (U '' A₀))) = volume (r • (U '' A₀)) := by
      have heq : (x + ·) '' (r • (U '' A₀)) = (-x + ·) ⁻¹' (r • (U '' A₀)) := by
        ext z; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ by rw [← hax, neg_add_cancel_left]; exact ha,
          fun hz ↦ ⟨-x + z, hz, add_neg_cancel_left x z⟩⟩
      rw [heq, measure_preimage_add]
    rw [h1, Measure.addHaar_smul volume r, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr (m + 1))]
    congr 1
    have hUimg : U '' A₀ = U.symm ⁻¹' A₀ := U.toEquiv.image_eq_preimage_symm A₀
    rw [hUimg]
    exact U.symm.measurePreserving.measure_preimage
      (((measurableSet_closedBall.union measurableSet_closedBall).diff
        (measurableSet_closedBall.inter measurableSet_closedBall)).nullMeasurableSet)
  rw [hvol_red]
  let H₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {z | z ∈ Metric.closedBall 0 1 ∧ z.ofLp 0 < 0}
  let A_ann : Set (EuclideanSpace ℝ (Fin m)) :=
    Metric.closedBall 0 (3 / 4) \ Metric.closedBall 0 (1 / 2)
  let S₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (splitFirstEquiv m) ⁻¹' (Set.Ioo 0 h ×ˢ A_ann)
  let U₁ : Set (EuclideanSpace ℝ (Fin (m + 1))) := H₁ ∪ S₁
  let refl : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ D • e₀ - z
  let U₂ : Set (EuclideanSpace ℝ (Fin (m + 1))) := refl '' U₁
  have hH₁m : MeasurableSet H₁ :=
    measurableSet_closedBall.inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).measurable
        measurable_const)
  have hAnn_m : MeasurableSet A_ann := measurableSet_closedBall.diff measurableSet_closedBall
  have hS₁m : MeasurableSet S₁ := (splitFirstEquiv m).measurable (measurableSet_Ioo.prod hAnn_m)
  have hU₁m : MeasurableSet U₁ := hH₁m.union hS₁m
  have hU₁_left : ∀ z ∈ U₁, z.ofLp 0 < D / 2 := by
    rintro z (hzH | hzS)
    · linarith [hzH.2]
    · have hz0 : z.ofLp 0 < h := hzS.1.2
      have hh1 : h ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
  have he₀_zero : e₀.ofLp 0 = 1 := by simp [e₀]
  have hU₁_sub : U₁ ⊆ A₀ := by
    rintro z (⟨hzB, hz0⟩ | ⟨⟨hz0_pos, hz0_lt⟩, hz_in, hz_out⟩)
    · refine ⟨Or.inl hzB, fun ⟨_, hzD⟩ ↦ ?_⟩
      have hsq : dist z (D • e₀) ^ 2 ≤ D ^ 2 := by
        have h1 : dist z (D • e₀) ≤ D := Metric.mem_closedBall.mp hzD
        nlinarith [dist_nonneg (x := z) (y := D • e₀)]
      have hge : D ^ 2 < dist z (D • e₀) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one,
          Real.norm_eq_abs, sq_abs]
        have hrest : 0 ≤ ∑ i : Fin m, (z.ofLp i.succ - D * e₀.ofLp i.succ) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        nlinarith
      linarith
    · change 0 < z.ofLp 0 at hz0_pos
      change z.ofLp 0 < h at hz0_lt
      have hh1 : h ≤ 1 / 4 := min_le_right _ _
      have hh2 : h ≤ 1 / (9 * R₀) := (min_le_left _ _).trans (min_le_right _ _)
      have hz_norm_le : ‖(splitFirstEquiv m z).2‖ ≤ 3 / 4 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_in
      have hz_norm_gt : 1 / 2 < ‖(splitFirstEquiv m z).2‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz_out
      have hnorm_eq : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + ‖(splitFirstEquiv m z).2‖ ^ 2 :=
        norm_sq_eq_splitFirst m z
      refine ⟨Or.inl ?_, fun ⟨_, hzD⟩ ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z‖ ^ 2 ≤ 1 := by
          rw [hnorm_eq]
          nlinarith [norm_nonneg (splitFirstEquiv m z).2]
        nlinarith [norm_nonneg z]
      · have hsq : dist z (D • e₀) ^ 2 ≤ D ^ 2 := by
          have h1 : dist z (D • e₀) ≤ D := Metric.mem_closedBall.mp hzD
          nlinarith [dist_nonneg (x := z) (y := D • e₀)]
        have hge : D ^ 2 < dist z (D • e₀) ^ 2 := by
          have hsub : z - D • e₀ =
              (splitFirstEquiv m).symm (z.ofLp 0 - D, (splitFirstEquiv m z).2) := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [PiLp.sub_apply, splitFirstEquiv_symm_zero, he₀_zero]
            · intro j
              have he₀j : e₀.ofLp j.succ = 0 := by simp [e₀]
              simp [PiLp.sub_apply, splitFirstEquiv_symm_succ, splitFirstEquiv_apply, he₀j]
          rw [dist_eq_norm, hsub, splitFirstEquiv_symm_norm_sq]
          have hDz : 2 * D * z.ofLp 0 < 2 / 9 := by
            have h1 : 2 * D * z.ofLp 0 < 2 * R₀ * (1 / (9 * R₀)) := by
              calc 2 * D * z.ofLp 0 < 2 * D * h := by nlinarith
                _ ≤ 2 * R₀ * (1 / (9 * R₀)) := by
                    have := mul_le_mul_of_nonneg_left hh2 (by linarith : 0 ≤ 2 * D)
                    nlinarith
            have h2 : 2 * R₀ * (1 / (9 * R₀)) = 2 / 9 := by field_simp [hR₀.ne']
            linarith
          nlinarith [norm_nonneg (splitFirstEquiv m z).2]
        linarith
  have hU₂_sub : U₂ ⊆ A₀ := by
    rintro z ⟨w, hwU₁, rfl⟩
    have hwA := hU₁_sub hwU₁
    have hd0 : dist (D • e₀ - w) 0 = dist w (D • e₀) := by simp [dist_eq_norm, norm_sub_rev]
    have hd1 : dist (D • e₀ - w) (D • e₀) = dist w 0 := by simp [dist_eq_norm]
    simp only [A₀, refl, mem_sdiff, mem_union, mem_inter_iff, Metric.mem_closedBall, hd0, hd1]
      at hwA ⊢
    exact ⟨hwA.1.symm, fun ⟨h1, h2⟩ ↦ hwA.2 ⟨h2, h1⟩⟩
  have hdisj_HS : Disjoint H₁ S₁ := Set.disjoint_left.mpr fun z hzH hzS ↦ by
    have h1 : z.ofLp 0 < 0 := hzH.2
    have h2 : 0 < z.ofLp 0 := hzS.1.1
    linarith
  have hdisj_U : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro z hz1 ⟨w, hw1, rfl⟩
    have h1 : (D • e₀ - w).ofLp 0 < D / 2 := hU₁_left _ hz1
    have h2 : w.ofLp 0 < D / 2 := hU₁_left w hw1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one] at h1
    linarith
  have hvolH₁ : volume H₁ = ENNReal.ofReal ((1 / 2 : ℝ) * unitBallVolume (m + 1)) := by
    let H₁' : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {z | z ∈ Metric.closedBall 0 1 ∧ 0 < z.ofLp 0}
    have hH₁'_eq : H₁' = Neg.neg ⁻¹' H₁ := by
      ext z
      simp [H₁, H₁', Metric.mem_closedBall, dist_zero_right]
    have hH₁'_vol : volume H₁' = volume H₁ := by
      rw [hH₁'_eq]
      exact (LinearIsometryEquiv.neg ℝ).measurePreserving.measure_preimage hH₁m.nullMeasurableSet
    have hnull0 : volume {z : EuclideanSpace ℝ (Fin (m + 1)) | z.ofLp 0 = 0} = 0 := by
      have hpre : {z : EuclideanSpace ℝ (Fin (m + 1)) | z.ofLp 0 = 0} =
          splitFirstEquiv m ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
        ext z; simp [splitFirstEquiv_apply]
      rw [hpre, (measurePreserving_splitFirstEquiv m).measure_preimage
        ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hcov : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆
        (H₁ ∪ H₁') ∪ {z | z.ofLp 0 = 0} := by
      intro z hz
      rcases lt_trichotomy (z.ofLp 0) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hz, hlt⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inr ⟨hz, hgt⟩)
    have hvol_union : volume (H₁ ∪ H₁') =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
      le_antisymm (measure_mono (union_subset (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.1)))
        ((measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hnull0, add_zero])))
    have hdisj_H : Disjoint H₁ H₁' := Set.disjoint_left.mpr fun z h1 h2 ↦ by linarith [h1.2, h2.2]
    have h2vol : 2 * volume H₁ = 2 * ENNReal.ofReal ((1 / 2 : ℝ) * unitBallVolume (m + 1)) := by
      calc 2 * volume H₁ = volume H₁ + volume H₁ := two_mul _
        _ = volume H₁ + volume H₁' := by rw [hH₁'_vol]
        _ = volume (H₁ ∪ H₁') := (measure_union hdisj_H (hH₁'_eq ▸ measurable_neg hH₁m)).symm
        _ = ENNReal.ofReal (unitBallVolume (m + 1)) := by
            rw [hvol_union, volume_closedBall_zero_one_eq_ofReal]
        _ = ENNReal.ofReal (2 * ((1 / 2 : ℝ) * unitBallVolume (m + 1))) := by congr 1; ring
        _ = 2 * ENNReal.ofReal ((1 / 2 : ℝ) * unitBallVolume (m + 1)) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2vol
  have hvolS₁ : volume S₁ = ENNReal.ofReal (η * unitBallVolume (m + 1)) := by
    rw [(measurePreserving_splitFirstEquiv m).measure_preimage
      (measurableSet_Ioo.prod hAnn_m).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ioo, sub_zero]
    have hnn_half : 0 ≤ (1 / 2 : ℝ) ^ m * unitBallVolume m :=
      mul_nonneg (by positivity) (unitBallVolume_nonneg m)
    have hvol_ann : volume A_ann =
        ENNReal.ofReal (((3 / 4 : ℝ) ^ m - (1 / 2 : ℝ) ^ m) * unitBallVolume m) := by
      rw [measure_sdiff (Metric.closedBall_subset_closedBall (by norm_num))
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
        volume_closedBall_eq_unitBallVolume _ (by norm_num),
        volume_closedBall_eq_unitBallVolume _ (by norm_num),
        ← ENNReal.ofReal_sub _ hnn_half]
      congr 1; ring
    rw [hvol_ann, ← ENNReal.ofReal_mul hh_pos.le]
    congr 1
    dsimp only [η]
    field_simp [(unitBallVolume_pos (m + 1)).ne']
  have hnn_H₁ : 0 ≤ (1 / 2 : ℝ) * unitBallVolume (m + 1) :=
    mul_nonneg (by norm_num) (unitBallVolume_nonneg _)
  have hnn_S₁ : 0 ≤ η * unitBallVolume (m + 1) :=
    mul_nonneg hη_pos.le (unitBallVolume_nonneg _)
  have hvolU₁ : volume U₁ = ENNReal.ofReal ((1 / 2 + η) * unitBallVolume (m + 1)) := by
    rw [measure_union hdisj_HS hS₁m, hvolH₁, hvolS₁, ← ENNReal.ofReal_add hnn_H₁ hnn_S₁]
    congr 1; ring
  have hU₂_pre : U₂ = refl ⁻¹' U₁ := by
    ext z
    simp only [U₂, mem_image, mem_preimage, refl]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, sub_sub_cancel]; exact hw,
      fun hz ↦ ⟨D • e₀ - z, hz, sub_sub_cancel _ _⟩⟩
  have hU₂m : MeasurableSet U₂ := by
    rw [hU₂_pre]
    exact (measurable_const.sub measurable_id) hU₁m
  have hvolU₂ : volume U₂ = volume U₁ := by
    have hmp_refl : MeasurePreserving refl volume volume := by
      have hcomp : refl = (D • e₀ + ·) ∘ Neg.neg := funext fun z ↦ sub_eq_add_neg _ _
      rw [hcomp]
      exact (MeasureTheory.measurePreserving_add_left volume (D • e₀)).comp
        (LinearIsometryEquiv.neg ℝ).measurePreserving
    rw [hU₂_pre]
    exact hmp_refl.measure_preimage hU₁m.nullMeasurableSet
  have hnn_U₁ : 0 ≤ (1 / 2 + η) * unitBallVolume (m + 1) :=
    mul_nonneg (by linarith) (unitBallVolume_nonneg _)
  have hA₀_lb : ENNReal.ofReal ((1 + 2 * η) * unitBallVolume (m + 1)) ≤ volume A₀ := by
    calc ENNReal.ofReal ((1 + 2 * η) * unitBallVolume (m + 1))
        = volume U₁ + volume U₂ := by
            rw [hvolU₂, hvolU₁, ← ENNReal.ofReal_add hnn_U₁ hnn_U₁]
            congr 1; ring
      _ = volume (U₁ ∪ U₂) := (measure_union hdisj_U hU₂m).symm
      _ ≤ volume A₀ := measure_mono (union_subset hU₁_sub hU₂_sub)
  calc ENNReal.ofReal ((1 + 2 * η) * r ^ (m + 1) * unitBallVolume (m + 1))
      = ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ((1 + 2 * η) * unitBallVolume (m + 1)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hr.le (m + 1))]
          congr 1; ring
    _ ≤ ENNReal.ofReal (r ^ (m + 1)) * volume A₀ := by gcongr

end EuclideanVolumeBounds

end Papers.arxiv_2310_00350
