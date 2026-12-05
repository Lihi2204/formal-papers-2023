/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas T. Pfeffer, J. Darby Smith, William
   Severa, "Induced Distributions from Generalized Unfair Dice", arXiv:2309.07366 (v1),
   https://arxiv.org/abs/2309.07366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiconformal.ZygmundGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.LeftRightLim

/-!
# Graph Arclength Characterization for Continuous Monotone Functions

This module proves elementary graph arclength formulas for monotone and piecewise-affine functions
on closed intervals using `eVariationOn (Complex.graphEmbedding F) (Set.Icc a b)`, together with
the equivalence between maximal arclength `2` on `[0, 1]` and singularity (`F' = 0` almost
everywhere) for continuous monotone functions with `F 0 = 0` and `F 1 = 1`. All results are proved
under standard Lean axioms.

## Main declarations

* `eVariationOn_graphEmbedding_le_add`, `boundedVariationOn_graphEmbedding_of_monotoneOn`:
  upper bound `(b - a) + (F b - F a)` and bounded variation for monotone graphs.
* `eVariationOn_graphEmbedding_affine`, `eVariationOn_graphEmbedding_id_Icc_zero_one`,
  `toReal_eVariationOn_graphEmbedding_id_Icc_zero_one`,
  `eVariationOn_graphEmbedding_sum_grid`, `eVariationOn_graphEmbedding_piecewise_affine`:
  exact arclength formulas on affine segments, the diagonal `y = x`, and piecewise-affine grids.
* `eVariationOn_graphEmbedding_le_two_sub_integral`: sharp Lebesgue-decomposition upper bound
  in terms of `deriv F`.
* `lemma_arclength_ennreal`, `lemma_arclength`: equivalence between graph arclength `2` on
  `[0, 1]` and almost-everywhere vanishing derivative.

## Source correspondence

* `_e_comparisons.tex`
-/

public section

namespace Papers.arxiv_2309_07366

open Filter MeasureTheory Set
open scoped Topology

/-! ### Basic and Piecewise-Affine Graph Arclength Lemmas -/

section PiecewiseAffine

/-- For a monotone function `F` on `[a, b]`, the graph arclength on `[a, b]` is bounded above by
`(b - a) + (F b - F a)`. -/
theorem eVariationOn_graphEmbedding_le_add {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn F (Icc a b)) :
    eVariationOn (Complex.graphEmbedding F) (Icc a b) ≤
      ENNReal.ofReal ((b - a) + (F b - F a)) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      edist (Complex.graphEmbedding F (u (i + 1))) (Complex.graphEmbedding F (u i)) ≤
        ENNReal.ofReal ((u (i + 1) - u i) + (F (u (i + 1)) - F (u i))) := fun i _ ↦ by
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hui : u i ≤ u (i + 1) := hu (Nat.le_succ i)
    have hFi : F (u i) ≤ F (u (i + 1)) := hmono (hus i) (hus (i + 1)) hui
    calc ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖
        ≤ |u (i + 1) - u i| + |F (u (i + 1)) - F (u i)| :=
          Complex.norm_graphEmbedding_sub_le F _ _
      _ = (u (i + 1) - u i) + (F (u (i + 1)) - F (u i)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hui), abs_of_nonneg (sub_nonneg.mpr hFi)]
  calc ∑ i ∈ Finset.range n,
        edist (Complex.graphEmbedding F (u (i + 1))) (Complex.graphEmbedding F (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((u (i + 1) - u i) + (F (u (i + 1)) - F (u i))) :=
        Finset.sum_le_sum hstep
    _ = ENNReal.ofReal
          (∑ i ∈ Finset.range n, ((u (i + 1) - u i) + (F (u (i + 1)) - F (u i)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        have hui := hu (Nat.le_succ i)
        exact add_nonneg (sub_nonneg.mpr hui) (sub_nonneg.mpr (hmono (hus i) (hus (i + 1)) hui))
    _ = ENNReal.ofReal ((u n - u 0) + (F (u n) - F (u 0))) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_range_sub (fun i ↦ F (u i))]
    _ ≤ ENNReal.ofReal ((b - a) + (F b - F a)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hF0 := hmono ⟨le_rfl, hab⟩ (hus 0) (hus 0).1
        have hFn := hmono (hus n) ⟨hab, le_rfl⟩ (hus n).2
        linarith [(hus 0).1, (hus n).2]

/-- The graph embedding of any function monotone on `[a, b]` has bounded variation on `[a, b]`. -/
theorem boundedVariationOn_graphEmbedding_of_monotoneOn {F : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn F (Icc a b)) :
    BoundedVariationOn (Complex.graphEmbedding F) (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_graphEmbedding_le_add hab hmono)
  · have hempty : eVariationOn (Complex.graphEmbedding F) ∅ = 0 := by
      unfold eVariationOn
      exact eq_bot_iff.mpr (iSup_le fun ⟨_, _, _, hus⟩ ↦ False.elim (hus 0))
    rw [BoundedVariationOn, Icc_eq_empty_of_lt hba, hempty]
    exact ENNReal.zero_ne_top

/-- On a closed interval `[a, b]` where `F` is affine with slope `m`, the graph arclength equals
the Euclidean chord length `√((b - a)^2 + (F b - F a)^2)`. -/
theorem eVariationOn_graphEmbedding_affine {F : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (haff : ∀ x ∈ Icc a b, F x = F a + m * (x - a)) :
    eVariationOn (Complex.graphEmbedding F) (Icc a b) =
      ENNReal.ofReal (Real.sqrt ((b - a) ^ 2 + (F b - F a) ^ 2)) := by
  apply le_antisymm
  · unfold eVariationOn
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (Complex.graphEmbedding F (u (i + 1))) (Complex.graphEmbedding F (u i)) =
          ENNReal.ofReal (Real.sqrt (1 + m ^ 2) * (u (i + 1) - u i)) := fun i _ ↦ by
      rw [edist_dist, dist_eq_norm, Complex.norm_graphEmbedding_sub]
      congr 1
      have hdiff : F (u (i + 1)) - F (u i) = m * (u (i + 1) - u i) := by
        rw [haff _ (hus (i + 1)), haff _ (hus i)]; ring
      have hsq : (u (i + 1) - u i) ^ 2 + (F (u (i + 1)) - F (u i)) ^ 2 =
          (1 + m ^ 2) * (u (i + 1) - u i) ^ 2 := by rw [hdiff]; ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr (hu (Nat.le_succ i)))]
    calc ∑ i ∈ Finset.range n,
          edist (Complex.graphEmbedding F (u (i + 1))) (Complex.graphEmbedding F (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.sqrt (1 + m ^ 2) * (u (i + 1) - u i)) :=
          Finset.sum_congr rfl hterm
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, Real.sqrt (1 + m ^ 2) * (u (i + 1) - u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          exact fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (hu (Nat.le_succ i)))
      _ = ENNReal.ofReal (Real.sqrt (1 + m ^ 2) * (u n - u 0)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub]
      _ ≤ ENNReal.ofReal (Real.sqrt (1 + m ^ 2) * (b - a)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (by linarith [(hus 0).1, (hus n).2]) (Real.sqrt_nonneg _))
      _ = ENNReal.ofReal (Real.sqrt ((b - a) ^ 2 + (F b - F a) ^ 2)) := by
          congr 1
          have hFb : F b - F a = m * (b - a) := by rw [haff b ⟨hab, le_rfl⟩]; ring
          have hsq : (b - a) ^ 2 + (F b - F a) ^ 2 = (1 + m ^ 2) * (b - a) ^ 2 := by rw [hFb]; ring
          rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr hab)]
  · calc ENNReal.ofReal (Real.sqrt ((b - a) ^ 2 + (F b - F a) ^ 2))
        = ENNReal.ofReal ‖Complex.graphEmbedding F b - Complex.graphEmbedding F a‖ := by
          rw [Complex.norm_graphEmbedding_sub]
      _ = edist (Complex.graphEmbedding F b) (Complex.graphEmbedding F a) := by
          rw [edist_dist, dist_eq_norm]
      _ ≤ eVariationOn (Complex.graphEmbedding F) (Icc a b) :=
          eVariationOn.edist_le _ ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩

/-- The graph arclength of the identity function on `[0, 1]` is `ENNReal.ofReal (Real.sqrt 2)`. -/
theorem eVariationOn_graphEmbedding_id_Icc_zero_one :
    eVariationOn (Complex.graphEmbedding id) (Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 2) := by
  have h := eVariationOn_graphEmbedding_affine (F := id) (a := 0) (b := 1) (m := 1) zero_le_one
    (fun x _ ↦ by simp)
  have h2 : (1 - (0 : ℝ)) ^ 2 + (id (1 : ℝ) - id 0) ^ 2 = 2 := by norm_num
  rwa [h2] at h

/-- The real graph arclength of the identity function on `[0, 1]` is `Real.sqrt 2`. -/
theorem toReal_eVariationOn_graphEmbedding_id_Icc_zero_one :
    (eVariationOn (Complex.graphEmbedding id) (Icc (0 : ℝ) 1)).toReal = Real.sqrt 2 := by
  rw [eVariationOn_graphEmbedding_id_Icc_zero_one, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]

/-- Graph arclength is additive across a monotone grid `t 0 ≤ t 1 ≤ ... ≤ t N`. -/
theorem eVariationOn_graphEmbedding_sum_grid (F : ℝ → ℝ) {t : ℕ → ℝ} {N : ℕ}
    (ht : Monotone t) :
    eVariationOn (Complex.graphEmbedding F) (Icc (t 0) (t N)) =
      ∑ i ∈ Finset.range N, eVariationOn (Complex.graphEmbedding F) (Icc (t i) (t (i + 1))) :=
  (eVariationOn.sum' (Complex.graphEmbedding F) ht).symm

/-- For a function `F` that is affine on each subinterval `[t i, t (i + 1)]` of a monotone grid,
the real graph arclength on `[t 0, t N]` is the sum of the segment lengths. -/
theorem eVariationOn_graphEmbedding_piecewise_affine {F : ℝ → ℝ} {t : ℕ → ℝ} {N : ℕ}
    (ht : Monotone t)
    (haff : ∀ i < N, ∃ m : ℝ, ∀ x ∈ Icc (t i) (t (i + 1)), F x = F (t i) + m * (x - t i)) :
    (eVariationOn (Complex.graphEmbedding F) (Icc (t 0) (t N))).toReal =
      ∑ i ∈ Finset.range N,
        Real.sqrt ((t (i + 1) - t i) ^ 2 + (F (t (i + 1)) - F (t i)) ^ 2) := by
  rw [eVariationOn_graphEmbedding_sum_grid F ht]
  have hcongr :
      ∑ i ∈ Finset.range N, eVariationOn (Complex.graphEmbedding F) (Icc (t i) (t (i + 1))) =
        ∑ i ∈ Finset.range N,
          ENNReal.ofReal
            (Real.sqrt ((t (i + 1) - t i) ^ 2 + (F (t (i + 1)) - F (t i)) ^ 2)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨m, hm⟩ := haff i (Finset.mem_range.mp hi)
      exact eVariationOn_graphEmbedding_affine (ht (Nat.le_succ i)) hm
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ ↦ Real.sqrt_nonneg _))]

end PiecewiseAffine

/-! ### Clamped Stieltjes Extension Helpers -/

section StieltjesHelpers

private noncomputable def clampExt (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  F (max 0 (min 1 x))

private lemma clamp_mem_Icc (x : ℝ) : max (0 : ℝ) (min 1 x) ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampExt_eq_of_mem_Icc (F : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    clampExt F x = F x := by
  simp [clampExt, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampExt_eq_of_le_zero (F : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    clampExt F x = F 0 := by
  simp [clampExt, min_eq_right (hx.trans zero_le_one), max_eq_left hx]

private lemma clampExt_eq_of_one_le (F : ℝ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    clampExt F x = F 1 := by
  simp [clampExt, min_eq_left hx]

private lemma continuous_clampExt {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1)) :
    Continuous (clampExt F) :=
  hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp_mem_Icc

private noncomputable def clampStieltjes {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) : StieltjesFunction ℝ where
  toFun := clampExt F
  mono' _ _ hxy := hmono (clamp_mem_Icc _) (clamp_mem_Icc _)
    (max_le_max_left 0 (min_le_min_left 1 hxy))
  right_continuous' _ := (continuous_clampExt hcont).continuousAt.continuousWithinAt

private lemma clampStieltjes_apply {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) (x : ℝ) :
    clampStieltjes hcont hmono x = clampExt F x := rfl

private lemma isFiniteMeasure_clampStieltjes {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) :
    IsFiniteMeasure (clampStieltjes hcont hmono).measure := by
  refine (clampStieltjes hcont hmono).isFiniteMeasure (l := F 0) (u := F 1) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (clampExt_eq_of_le_zero F hx).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (clampExt_eq_of_one_le F hx).symm

private lemma clampStieltjes_leftLim {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) (x : ℝ) :
    Function.leftLim (clampStieltjes hcont hmono) x = clampStieltjes hcont hmono x :=
  (continuous_clampExt hcont).continuousAt.continuousWithinAt.leftLim_eq

private lemma clampStieltjes_measure_Icc {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) (a b : ℝ) :
    (clampStieltjes hcont hmono).measure (Icc a b) =
      ENNReal.ofReal (clampStieltjes hcont hmono b - clampStieltjes hcont hmono a) := by
  rw [StieltjesFunction.measure_Icc, clampStieltjes_leftLim]

private lemma clampStieltjes_measure_Ioo_zero_one {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) (h0 : F 0 = 0) (h1 : F 1 = 1) :
    (clampStieltjes hcont hmono).measure (Ioo 0 1) = 1 := by
  have hsing : (clampStieltjes hcont hmono).measure {1} = 0 := by
    rw [StieltjesFunction.measure_singleton, clampStieltjes_leftLim, sub_self, ENNReal.ofReal_zero]
  have hmeas := (clampStieltjes hcont hmono).measure_Ioc 0 1
  rw [← Set.Ioo_union_right zero_lt_one,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 1),
    hsing, add_zero] at hmeas
  rw [hmeas, clampStieltjes_apply, clampStieltjes_apply,
    clampExt_eq_of_mem_Icc F ⟨zero_le_one, le_rfl⟩,
    clampExt_eq_of_mem_Icc F ⟨le_rfl, zero_le_one⟩, h1, h0, sub_zero, ENNReal.ofReal_one]

private lemma hasDerivAt_clampStieltjes_iff {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) {x c : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (clampStieltjes hcont hmono) c x ↔ HasDerivAt F c x := by
  have heq : (clampStieltjes hcont hmono : ℝ → ℝ) =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact clampExt_eq_of_mem_Icc F (Ioo_subset_Icc_self hy)
  exact ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩

private lemma norm_one_add_mul_I (r : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * Complex.I‖ = Real.sqrt (1 + r ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp

private lemma one_add_sub_sqrt_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 1 + r - Real.sqrt (1 + r ^ 2) := by
  have hle : Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

private lemma eq_zero_of_one_add_sub_sqrt_eq_zero {r : ℝ} (hr : 0 ≤ r)
    (heq : 1 + r - Real.sqrt (1 + r ^ 2) = 0) : r = 0 := by
  have hsqrt : Real.sqrt (1 + r ^ 2) = 1 + r := by linarith
  have hsq : 1 + r ^ 2 = (1 + r) ^ 2 := by
    calc 1 + r ^ 2 = (Real.sqrt (1 + r ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = (1 + r) ^ 2 := by rw [hsqrt]
  nlinarith

private lemma clampStieltjes_integrable_rnDeriv {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) :
    Integrable (fun t ↦ ((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal) volume := by
  let G := clampStieltjes hcont hmono
  have : IsFiniteMeasure G.measure := isFiniteMeasure_clampStieltjes hcont hmono
  simpa [IntegrableOn, Measure.restrict_univ] using
    G.measure.integrableOn_toReal_rnDeriv (measure_ne_top G.measure univ)

private lemma clampStieltjes_intervalIntegrable_complex {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1)) (a b : ℝ) :
    IntervalIntegrable
      (fun t ↦ (1 : ℂ) + (((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal : ℂ) *
        Complex.I) volume a b := by
  have hg : Integrable (fun t ↦ (((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal :
      ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (clampStieltjes_integrable_rnDeriv hcont hmono)
  exact intervalIntegrable_const.add (hg.intervalIntegrable.mul_const Complex.I)

private lemma clampStieltjes_intervalIntegrable_sqrt {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1)) (a b : ℝ) :
    IntervalIntegrable
      (fun t ↦ Real.sqrt (1 + ((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal ^ 2))
      volume a b := by
  simpa only [norm_one_add_mul_I] using
    (clampStieltjes_intervalIntegrable_complex hcont hmono a b).norm

private lemma clampStieltjes_deriv_integral_eq {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, (1 + deriv F t - Real.sqrt (1 + deriv F t ^ 2)) =
      ∫ t in (0 : ℝ)..1, (1 + ((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal -
        Real.sqrt (1 + ((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal ^ 2)) := by
  let G := clampStieltjes hcont hmono
  refine intervalIntegral.integral_congr_ae ?_
  have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [G.ae_hasDerivAt, hne1] with t hGt ht1 htmem
  rw [uIoc_of_le zero_le_one] at htmem
  have hFt := (hasDerivAt_clampStieltjes_iff hcont hmono
    ⟨htmem.1, lt_of_le_of_ne htmem.2 ht1⟩).mp hGt
  rw [hFt.deriv]

private lemma intervalIntegral_rnDeriv_le {F : ℝ → ℝ} (hcont : ContinuousOn F (Icc 0 1))
    (hmono : MonotoneOn F (Icc 0 1)) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ((clampStieltjes hcont hmono).measure.rnDeriv volume t).toReal ≤
      clampStieltjes hcont hmono b - clampStieltjes hcont hmono a := by
  let G := clampStieltjes hcont hmono
  have : IsFiniteMeasure G.measure := isFiniteMeasure_clampStieltjes hcont hmono
  have hg_int :=
    G.measure.integrableOn_toReal_rnDeriv (ν := volume) (measure_ne_top G.measure (Ioc a b))
  have hofReal :
      ENNReal.ofReal (∫ t in a..b, (G.measure.rnDeriv volume t).toReal) =
        ∫⁻ t in Ioc a b, G.measure.rnDeriv volume t := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top G.measure volume)] with t ht
    exact ENNReal.ofReal_toReal ht.ne
  have hle_enn :
      ENNReal.ofReal (∫ t in a..b, (G.measure.rnDeriv volume t).toReal) ≤
        ENNReal.ofReal (G b - G a) := by
    rw [hofReal, ← withDensity_apply _ measurableSet_Ioc]
    have hdecomp := congrArg (fun ν : Measure ℝ ↦ ν (Ioc a b))
      (G.measure.singularPart_add_rnDeriv volume)
    simp only [add_apply] at hdecomp
    calc volume.withDensity (G.measure.rnDeriv volume) (Ioc a b)
        ≤ G.measure.singularPart volume (Ioc a b) +
            volume.withDensity (G.measure.rnDeriv volume) (Ioc a b) := le_add_self
      _ = G.measure (Ioc a b) := hdecomp
      _ = ENNReal.ofReal (G b - G a) := G.measure_Ioc a b
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (G.mono hab))).mp hle_enn

end StieltjesHelpers

/-! ### Lebesgue-Decomposition Upper Bound and Arclength Singularity Equivalence -/

section ArclengthCharacterization

/-- Upper bound for the graph arclength of a continuous monotone function `F` on `[0, 1]` with
`F 0 = 0` and `F 1 = 1` via its Lebesgue decomposition. -/
theorem eVariationOn_graphEmbedding_le_two_sub_integral {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    eVariationOn (Complex.graphEmbedding F) (Icc 0 1) ≤
      ENNReal.ofReal
        (2 - ∫ t in (0 : ℝ)..1, (1 + deriv F t - Real.sqrt (1 + deriv F t ^ 2))) := by
  let G := clampStieltjes hcont hmono
  let g : ℝ → ℝ := fun t ↦ (G.measure.rnDeriv volume t).toReal
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ (clampStieltjes_integrable_rnDeriv hcont hmono).intervalIntegrable
  have hsqrt_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ Real.sqrt (1 + g t ^ 2)) volume a b :=
    clampStieltjes_intervalIntegrable_sqrt hcont hmono
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  let S : ℝ → ℝ := fun x ↦ G x - H x
  have hH_sub : ∀ a b : ℝ, H b - H a = ∫ t in a..b, g t := fun a b ↦ by
    have := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a) (hg_int a b)
    dsimp only [H]; linarith
  have hS_mono : Monotone S := fun a b hab ↦ by
    have hle := intervalIntegral_rnDeriv_le hcont hmono hab
    have hHb := hH_sub a b
    dsimp only [S]; linarith
  have hseg : ∀ {a b : ℝ}, a ≤ b →
      ‖Complex.graphEmbedding G b - Complex.graphEmbedding G a‖ ≤
        (∫ t in a..b, Real.sqrt (1 + g t ^ 2)) + (S b - S a) := fun {a b} hab ↦ by
    have hsplit : Complex.graphEmbedding G b - Complex.graphEmbedding G a =
        (Complex.graphEmbedding H b - Complex.graphEmbedding H a) +
          ((S b - S a : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.graphEmbedding_apply, S]; push_cast; ring
    have hHint : Complex.graphEmbedding H b - Complex.graphEmbedding H a =
        ∫ t in a..b, ((1 : ℂ) + (g t : ℂ) * Complex.I) := by
      have hgC : IntervalIntegrable (fun t ↦ (g t : ℂ) * Complex.I) volume a b :=
        (Complex.ofRealCLM.integrable_comp
          (clampStieltjes_integrable_rnDeriv hcont hmono)).intervalIntegrable.mul_const Complex.I
      rw [intervalIntegral.integral_add intervalIntegrable_const hgC,
        intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, ← hH_sub a b]
      simp only [Complex.graphEmbedding_apply, mul_one, Complex.real_smul]; push_cast; ring
    have hHnorm : ‖Complex.graphEmbedding H b - Complex.graphEmbedding H a‖ ≤
        ∫ t in a..b, Real.sqrt (1 + g t ^ 2) := by
      rw [hHint]
      simpa only [norm_one_add_mul_I] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun t ↦ (1 : ℂ) + (g t : ℂ) * Complex.I) hab
    have hSnorm : ‖((S b - S a : ℝ) : ℂ) * Complex.I‖ = S b - S a := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hS_mono hab))]
    calc ‖Complex.graphEmbedding G b - Complex.graphEmbedding G a‖
        ≤ ‖Complex.graphEmbedding H b - Complex.graphEmbedding H a‖ +
            ‖((S b - S a : ℝ) : ℂ) * Complex.I‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (∫ t in a..b, Real.sqrt (1 + g t ^ 2)) + (S b - S a) := by rw [hSnorm]; linarith
  have heq_int :
      (∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2)) + (S 1 - S 0) =
        2 - ∫ t in (0 : ℝ)..1, (1 + g t - Real.sqrt (1 + g t ^ 2)) := by
    have hS0 : S 0 = 0 := by
      simp [S, H, G, clampStieltjes_apply, clampExt_eq_of_mem_Icc F ⟨le_rfl, zero_le_one⟩, h0]
    have hS1 : S 1 = 1 - ∫ t in (0 : ℝ)..1, g t := by
      simp [S, H, G, clampStieltjes_apply, clampExt_eq_of_mem_Icc F ⟨zero_le_one, le_rfl⟩, h1]
    have hsub : ∫ t in (0 : ℝ)..1, (1 + g t - Real.sqrt (1 + g t ^ 2)) =
        (1 + ∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hg_int 0 1)) (hsqrt_int 0 1),
        intervalIntegral.integral_add intervalIntegrable_const (hg_int 0 1),
        intervalIntegral.integral_const]
      norm_num
    rw [hS0, hS1, hsub]; ring
  rw [clampStieltjes_deriv_integral_eq hcont hmono, ← heq_int]
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hsum_le :
      ∑ i ∈ Finset.range n,
          ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖ ≤
        (∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2)) + (S 1 - S 0) := by
    have hterm_le : ∀ i ∈ Finset.range n,
        ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖ ≤
          (∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2)) + (S (u (i + 1)) - S (u i)) := by
      intro i _
      have hGF : ∀ k, Complex.graphEmbedding F (u k) = Complex.graphEmbedding G (u k) := fun k ↦ by
        simp [Complex.graphEmbedding_apply, G, clampStieltjes_apply,
          clampExt_eq_of_mem_Icc F (hus k)]
      rw [hGF (i + 1), hGF i]
      exact hseg (hu (Nat.le_succ i))
    have htel := intervalIntegral.sum_integral_adjacent_intervals (n := n)
      (fun i _ ↦ hsqrt_int (u i) (u (i + 1)))
    have hint_le :
        ∫ t in u 0..u n, Real.sqrt (1 + g t ^ 2) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2) := by
      have h1_eq := intervalIntegral.integral_add_adjacent_intervals
        (hsqrt_int 0 (u 0)) (hsqrt_int (u 0) (u n))
      have h2_eq := intervalIntegral.integral_add_adjacent_intervals
        (hsqrt_int 0 (u n)) (hsqrt_int (u n) 1)
      have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u 0, Real.sqrt (1 + g t ^ 2) :=
        intervalIntegral.integral_nonneg (hus 0).1 (fun _ _ ↦ Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ ∫ t in u n..1, Real.sqrt (1 + g t ^ 2) :=
        intervalIntegral.integral_nonneg (hus n).2 (fun _ _ ↦ Real.sqrt_nonneg _)
      linarith
    have hS_le : S (u n) - S (u 0) ≤ S 1 - S 0 := by
      linarith [hS_mono (hus 0).1, hS_mono (hus n).2]
    calc ∑ i ∈ Finset.range n,
          ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖
        ≤ ∑ i ∈ Finset.range n,
            ((∫ t in u i..u (i + 1), Real.sqrt (1 + g t ^ 2)) + (S (u (i + 1)) - S (u i))) :=
          Finset.sum_le_sum hterm_le
      _ = (∫ t in u 0..u n, Real.sqrt (1 + g t ^ 2)) + (S (u n) - S (u 0)) := by
          rw [Finset.sum_add_distrib, htel, Finset.sum_range_sub (fun i ↦ S (u i))]
      _ ≤ (∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2)) + (S 1 - S 0) := by linarith
  calc ∑ i ∈ Finset.range n,
        edist (Complex.graphEmbedding F (u (i + 1))) (Complex.graphEmbedding F (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖Complex.graphEmbedding F (u (i + 1)) - Complex.graphEmbedding F (u i)‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..1, Real.sqrt (1 + g t ^ 2)) + (S 1 - S 0)) :=
        ENNReal.ofReal_le_ofReal hsum_le

private lemma singular_of_eVariationOn_eq_two {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hlen : eVariationOn (Complex.graphEmbedding F) (Icc 0 1) = ENNReal.ofReal 2) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F 0 x := by
  let G := clampStieltjes hcont hmono
  let g : ℝ → ℝ := fun t ↦ (G.measure.rnDeriv volume t).toReal
  have hφ_int : IntervalIntegrable (fun t ↦ 1 + g t - Real.sqrt (1 + g t ^ 2)) volume 0 1 :=
    (intervalIntegrable_const.add
      (clampStieltjes_integrable_rnDeriv hcont hmono).intervalIntegrable).sub
      (clampStieltjes_intervalIntegrable_sqrt hcont hmono 0 1)
  have hupper := eVariationOn_graphEmbedding_le_two_sub_integral hcont hmono h0 h1
  rw [hlen, clampStieltjes_deriv_integral_eq hcont hmono] at hupper
  have hI_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (1 + g t - Real.sqrt (1 + g t ^ 2)) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      one_add_sub_sqrt_nonneg ENNReal.toReal_nonneg
  have hI_zero : ∫ t in (0 : ℝ)..1, (1 + g t - Real.sqrt (1 + g t ^ 2)) = 0 := by
    refine le_antisymm ?_ hI_nonneg
    by_contra hpos
    push Not at hpos
    have hlt : ENNReal.ofReal (2 - ∫ t in (0 : ℝ)..1, (1 + g t - Real.sqrt (1 + g t ^ 2))) <
        ENNReal.ofReal 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    exact not_lt_of_ge hupper hlt
  have hφ_ae_zero :
      (fun t ↦ 1 + g t - Real.sqrt (1 + g t ^ 2)) =ᵐ[volume.restrict (Ioc 0 1 ∪ Ioc 1 0)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ one_add_sub_sqrt_nonneg ENNReal.toReal_nonneg) hφ_int).mp
      hI_zero
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioc 1 0 = Ioc 0 1 := by simp
  rw [hunion] at hφ_ae_zero
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hg_ae_zero : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), g t = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hφ_ae_zero] with t ht
    exact eq_zero_of_one_add_sub_sqrt_eq_zero ENNReal.toReal_nonneg ht
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae G.ae_hasDerivAt, hg_ae_zero] with t htIoo hGt hgt
  change HasDerivAt G (g t) t at hGt
  rw [hgt] at hGt
  exact (hasDerivAt_clampStieltjes_iff hcont hmono htIoo).mp hGt

private lemma exists_null_full_subset_Ioo {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hsing : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F 0 x) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Ioo 0 1 ∧
      volume S = 0 ∧ (clampStieltjes hcont hmono).measure S = 1 := by
  let G := clampStieltjes hcont hmono
  have : IsFiniteMeasure G.measure := isFiniteMeasure_clampStieltjes hcont hmono
  have hsingIoo : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), HasDerivAt F 0 x := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hsing
  have hrn_zero : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), G.measure.rnDeriv volume x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hsingIoo,
      ae_restrict_of_ae G.ae_hasDerivAt,
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.measure volume)] with x hx hFx hGx hlt
    have htoReal : (G.measure.rnDeriv volume x).toReal = 0 :=
      hGx.unique ((hasDerivAt_clampStieltjes_iff hcont hmono hx).mpr hFx)
    exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right hlt.ne
  have hac_zero : volume.withDensity (G.measure.rnDeriv volume) (Ioo 0 1) = 0 := by
    rw [withDensity_apply _ measurableSet_Ioo, lintegral_congr_ae hrn_zero, lintegral_zero]
  have hsingPart_one : G.measure.singularPart volume (Ioo 0 1) = 1 := by
    have hdecomp := congrArg (fun ν : Measure ℝ ↦ ν (Ioo 0 1))
      (G.measure.singularPart_add_rnDeriv volume)
    simp only [add_apply, hac_zero, add_zero] at hdecomp
    rw [hdecomp, clampStieltjes_measure_Ioo_zero_one hcont hmono h0 h1]
  obtain ⟨T, hTm, hT_sing, hT_vol⟩ := Measure.mutuallySingular_singularPart G.measure volume
  refine ⟨Ioo 0 1 ∩ Tᶜ, measurableSet_Ioo.inter hTm.compl, inter_subset_left,
    measure_mono_null inter_subset_right hT_vol, ?_⟩
  have hsing_S : G.measure.singularPart volume (Ioo 0 1 ∩ Tᶜ) = 1 := by
    have hadd := measure_inter_add_sdiff (Ioo (0 : ℝ) 1) hTm (μ := G.measure.singularPart volume)
    rw [measure_mono_null inter_subset_right hT_sing, zero_add] at hadd
    rw [← Set.sdiff_eq, hadd, hsingPart_one]
  refine le_antisymm
    ((measure_mono inter_subset_left).trans_eq
      (clampStieltjes_measure_Ioo_zero_one hcont hmono h0 h1))
    (hsing_S.symm.trans_le (Measure.singularPart_le G.measure volume _))

private lemma eVariationOn_ge_two_sub_two_eps {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hsing : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F 0 x)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (2 - 2 * ε) ≤ eVariationOn (Complex.graphEmbedding F) (Icc 0 1) := by
  classical
  let G := clampStieltjes hcont hmono
  have : IsFiniteMeasure G.measure := isFiniteMeasure_clampStieltjes hcont hmono
  obtain ⟨S, hSm, hS_sub, hS_vol, hS_G⟩ :=
    exists_null_full_subset_Ioo hcont hmono h0 h1 hsing
  obtain ⟨K, hKS, hK_comp, hK_G⟩ :=
    hSm.exists_isCompact_lt_add (measure_ne_top G.measure S) (ENNReal.ofReal_pos.mpr hε).ne'
  rw [hS_G] at hK_G
  have hK_Ioo : K ⊆ Ioo 0 1 := hKS.trans hS_sub
  obtain ⟨U₀, hKU₀, hU₀_open, hU₀_vol⟩ :=
    Set.exists_isOpen_lt_of_lt (μ := volume) K (ENNReal.ofReal ε)
      (by rw [measure_mono_null hKS hS_vol]; exact ENNReal.ofReal_pos.mpr hε)
  let U : Set ℝ := U₀ ∩ Ioo 0 1
  have hU_vol : volume U < ENNReal.ofReal ε := (measure_mono inter_subset_left).trans_lt hU₀_vol
  let ι := {p : ℝ × ℝ // p.1 < p.2 ∧ Ioo p.1 p.2 ⊆ U}
  have hcover : K ⊆ ⋃ p : ι, Ioo p.1.1 p.1.2 := fun x hx ↦ by
    obtain ⟨l, u, hxIoo, hluU⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hU₀_open.inter isOpen_Ioo).mem_nhds ⟨hKU₀ hx, hK_Ioo hx⟩)
    exact mem_iUnion.mpr ⟨⟨(l, u), hxIoo.1.trans hxIoo.2, hluU⟩, hxIoo⟩
  obtain ⟨J, hKJ⟩ :=
    hK_comp.elim_finite_subcover (fun p : ι ↦ Ioo p.1.1 p.1.2) (fun _ ↦ isOpen_Ioo) hcover
  let P : Finset ℝ := ({0, 1} : Finset ℝ) ∪ J.image (fun p ↦ p.1.1) ∪ J.image (fun p ↦ p.1.2)
  have h0P : (0 : ℝ) ∈ P := by simp [P]
  have h1P : (1 : ℝ) ∈ P := by simp [P]
  have hP_Icc : ∀ x ∈ P, x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx
    rcases hx with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have hlu := (Ioo_subset_Ioo_iff p.2.1).mp (p.2.2.trans inter_subset_right)
      exact ⟨hlu.1, p.2.1.le.trans hlu.2⟩
    · have hlu := (Ioo_subset_Ioo_iff p.2.1).mp (p.2.2.trans inter_subset_right)
      exact ⟨hlu.1.trans p.2.1.le, hlu.2⟩
  have hcard_ge : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
    calc 2 = ({0, 1} : Finset ℝ).card := by norm_num
      _ ≤ P.card := Finset.card_le_card hsub
  let m : ℕ := P.card - 1
  have hm_card : P.card = m + 1 := by omega
  let e : Fin (m + 1) ↪o ℝ := P.orderEmbOfFin hm_card
  have he_mem : ∀ k : Fin (m + 1), e k ∈ P := Finset.orderEmbOfFin_mem P hm_card
  have he_range : Set.range e = (P : Set ℝ) := Finset.range_orderEmbOfFin P hm_card
  let t : ℕ → ℝ := fun i ↦ if h : i ≤ m then e ⟨i, Nat.lt_succ_of_le h⟩ else 1
  have ht_eq : ∀ {i : ℕ} (hi : i ≤ m), t i = e ⟨i, Nat.lt_succ_of_le hi⟩ := fun hi ↦ by
    simp [t, hi]
  have ht_zero : t 0 = 0 := by
    rw [ht_eq (Nat.zero_le m)]
    obtain ⟨k, hk⟩ : (0 : ℝ) ∈ Set.range e := he_range.symm ▸ Finset.mem_coe.mpr h0P
    exact le_antisymm (hk ▸ e.monotone (Fin.zero_le k)) (hP_Icc _ (he_mem _)).1
  have ht_m : t m = 1 := by
    rw [ht_eq le_rfl]
    obtain ⟨k, hk⟩ : (1 : ℝ) ∈ Set.range e := he_range.symm ▸ Finset.mem_coe.mpr h1P
    exact le_antisymm (hP_Icc _ (he_mem _)).2
      (hk ▸ e.monotone (show k ≤ ⟨m, Nat.lt_succ_self m⟩ from Nat.le_of_lt_succ k.isLt))
  have ht_mono : MonotoneOn t (Iic m) := fun _ hi _ hj hij ↦ by
    rw [ht_eq hi, ht_eq hj]; exact e.monotone hij
  have ht_strict : ∀ {i : ℕ}, i < m → t i < t (i + 1) := fun hi ↦ by
    rw [ht_eq hi.le, ht_eq hi]; exact e.strictMono (Nat.lt_succ_self _)
  have ht_mem_Icc : ∀ i ≤ m, t i ∈ Icc (0 : ℝ) 1 := fun i hi ↦ by
    rw [ht_eq hi]; exact hP_Icc _ (he_mem _)
  have hno_between : ∀ {i : ℕ}, i < m → ∀ x ∈ P, ¬ (t i < x ∧ x < t (i + 1)) := by
    intro i hi x hx ⟨h1x, h2x⟩
    obtain ⟨k, rfl⟩ : x ∈ Set.range e := he_range.symm ▸ Finset.mem_coe.mpr hx
    rw [ht_eq hi.le] at h1x; rw [ht_eq hi] at h2x
    have hk1 : i < k.val := e.lt_iff_lt.mp h1x
    have hk2 : k.val < i + 1 := e.lt_iff_lt.mp h2x
    omega
  let B : Finset ℕ := (Finset.range m).filter (fun i ↦ Ioo (t i) (t (i + 1)) ⊆ U)
  let G_idx : Finset ℕ := (Finset.range m).filter (fun i ↦ ¬ Ioo (t i) (t (i + 1)) ⊆ U)
  have hB_disj : (B : Set ℕ).PairwiseDisjoint (fun i ↦ Ioo (t i) (t (i + 1))) := by
    intro i hi j hj hij
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [ht_mono hi' hj'.le hlt, hxi.2, hxj.1]
    · linarith [ht_mono hj' hi'.le hgt, hxj.2, hxi.1]
  have hsum_B_lt : ∑ i ∈ B, (t (i + 1) - t i) < ε := by
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_
    calc ENNReal.ofReal (∑ i ∈ B, (t (i + 1) - t i))
        = ∑ i ∈ B, volume (Ioo (t i) (t (i + 1))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            sub_nonneg.mpr (ht_strict (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).le]
          exact Finset.sum_congr rfl fun _ _ ↦ (Real.volume_Ioo).symm
      _ = volume (⋃ i ∈ B, Ioo (t i) (t (i + 1))) :=
          (measure_biUnion_finset hB_disj (fun _ _ ↦ measurableSet_Ioo)).symm
      _ ≤ volume U := measure_mono (iUnion₂_subset fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      _ < ENNReal.ofReal ε := hU_vol
  have hsum_G_gt : 1 - ε < ∑ i ∈ G_idx, (t (i + 1) - t i) := by
    have htotal : (∑ i ∈ B, (t (i + 1) - t i)) + (∑ i ∈ G_idx, (t (i + 1) - t i)) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_range_sub, ht_m, ht_zero, sub_zero]
    linarith
  have hK_sub_B : K ⊆ ⋃ i ∈ B, Icc (t i) (t (i + 1)) := by
    intro x hxK
    obtain ⟨p, hpJ, hxp⟩ := mem_iUnion₂.mp (hKJ hxK)
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := hK_Ioo hxK
    let Sx : Finset ℕ := (Finset.range (m + 1)).filter (fun k ↦ x < t k)
    have hm_Sx : m ∈ Sx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self m), by rw [ht_m]; exact hxIoo.2⟩
    have hk_Sx : Sx.min' ⟨m, hm_Sx⟩ ∈ Sx := Finset.min'_mem Sx ⟨m, hm_Sx⟩
    have hk_le : Sx.min' ⟨m, hm_Sx⟩ ≤ m :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_Sx).1)
    have hx_lt_tk : x < t (Sx.min' ⟨m, hm_Sx⟩) := (Finset.mem_filter.mp hk_Sx).2
    have hk_ne_zero : Sx.min' ⟨m, hm_Sx⟩ ≠ 0 := fun hk0 ↦ by
      rw [hk0, ht_zero] at hx_lt_tk; linarith [hxIoo.1]
    obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
    have hi_lt : i < m := by omega
    have hx_lt_ti1 : x < t (i + 1) := by simpa [hi_eq] using hx_lt_tk
    have hti_le_x : t i ≤ x := by
      by_contra hlt; push Not at hlt
      have hi_Sx : i ∈ Sx :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hi_lt), hlt⟩
      have hmin := Finset.min'_le Sx i hi_Sx
      omega
    have hp1P : p.1.1 ∈ P := by
      simp only [P, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨p, hpJ, rfl⟩)
    have hp2P : p.1.2 ∈ P := by
      simp only [P, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨p, hpJ, rfl⟩
    have hp1_le : p.1.1 ≤ t i := by
      by_contra hgt; push Not at hgt
      exact hno_between hi_lt p.1.1 hp1P ⟨hgt, hxp.1.trans hx_lt_ti1⟩
    have ht_le_p2 : t (i + 1) ≤ p.1.2 := by
      by_contra hgt; push Not at hgt
      exact hno_between hi_lt p.1.2 hp2P ⟨hti_le_x.trans_lt hxp.2, hgt⟩
    have hiB : i ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi_lt, (Ioo_subset_Ioo hp1_le ht_le_p2).trans p.2.2⟩
    exact mem_iUnion₂.mpr ⟨i, hiB, hti_le_x, hx_lt_ti1.le⟩
  have hF_term_nn : ∀ i ∈ B, 0 ≤ F (t (i + 1)) - F (t i) := fun i hi ↦ by
    have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact sub_nonneg.mpr (hmono (ht_mem_Icc i hi'.le) (ht_mem_Icc (i + 1) hi') (ht_strict hi').le)
  have hsum_F_gt : 1 - ε < ∑ i ∈ B, (F (t (i + 1)) - F (t i)) := by
    have hG_le : G.measure K ≤ ENNReal.ofReal (∑ i ∈ B, (F (t (i + 1)) - F (t i))) := by
      calc G.measure K ≤ G.measure (⋃ i ∈ B, Icc (t i) (t (i + 1))) := measure_mono hK_sub_B
        _ ≤ ∑ i ∈ B, G.measure (Icc (t i) (t (i + 1))) := measure_biUnion_finset_le B _
        _ = ENNReal.ofReal (∑ i ∈ B, (F (t (i + 1)) - F (t i))) := by
            rw [ENNReal.ofReal_sum_of_nonneg hF_term_nn]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            rw [clampStieltjes_measure_Icc, clampStieltjes_apply, clampStieltjes_apply,
              clampExt_eq_of_mem_Icc F (ht_mem_Icc (i + 1) hi'),
              clampExt_eq_of_mem_Icc F (ht_mem_Icc i hi'.le)]
    have hF_nn : 0 ≤ ∑ i ∈ B, (F (t (i + 1)) - F (t i)) := Finset.sum_nonneg hF_term_nn
    have hlt_enn : ENNReal.ofReal 1 <
        ENNReal.ofReal ((∑ i ∈ B, (F (t (i + 1)) - F (t i))) + ε) := by
      rw [ENNReal.ofReal_one, ENNReal.ofReal_add hF_nn hε.le]
      exact hK_G.trans_le (add_le_add hG_le le_rfl)
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_enn]
  have hpoly_ge :
      2 - 2 * ε ≤ ∑ i ∈ Finset.range m,
        ‖Complex.graphEmbedding F (t (i + 1)) - Complex.graphEmbedding F (t i)‖ := by
    have hB_le : ∑ i ∈ B, (F (t (i + 1)) - F (t i)) ≤
        ∑ i ∈ B, ‖Complex.graphEmbedding F (t (i + 1)) - Complex.graphEmbedding F (t i)‖ :=
      Finset.sum_le_sum fun _ _ ↦
        (le_abs_self _).trans (Complex.abs_f_sub_le_norm_graphEmbedding_sub F _ _)
    have hG_le : ∑ i ∈ G_idx, (t (i + 1) - t i) ≤
        ∑ i ∈ G_idx, ‖Complex.graphEmbedding F (t (i + 1)) - Complex.graphEmbedding F (t i)‖ :=
      Finset.sum_le_sum fun _ _ ↦
        (le_abs_self _).trans (Complex.abs_sub_le_norm_graphEmbedding_sub F _ _)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range m)
      (fun i ↦ Ioo (t i) (t (i + 1)) ⊆ U)
      (fun i ↦ ‖Complex.graphEmbedding F (t (i + 1)) - Complex.graphEmbedding F (t i)‖)
    linarith
  calc ENNReal.ofReal (2 - 2 * ε)
      ≤ ENNReal.ofReal (∑ i ∈ Finset.range m,
          ‖Complex.graphEmbedding F (t (i + 1)) - Complex.graphEmbedding F (t i)‖) :=
        ENNReal.ofReal_le_ofReal hpoly_ge
    _ = ∑ i ∈ Finset.range m,
          edist (Complex.graphEmbedding F (t (i + 1))) (Complex.graphEmbedding F (t i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]
    _ ≤ eVariationOn (Complex.graphEmbedding F) (Icc 0 1) :=
        eVariationOn.sum_le_of_monotoneOn_Iic ht_mono ht_mem_Icc

/-- A continuous monotone function `F` on `[0, 1]` with `F 0 = 0` and `F 1 = 1` has extended
graph arclength `ENNReal.ofReal 2` if and only if its derivative vanishes almost everywhere on
`[0, 1]`. -/
theorem lemma_arclength_ennreal {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    eVariationOn (Complex.graphEmbedding F) (Icc 0 1) = ENNReal.ofReal 2 ↔
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F 0 x := by
  constructor
  · exact singular_of_eVariationOn_eq_two hcont hmono h0 h1
  · intro hsing
    have hle : eVariationOn (Complex.graphEmbedding F) (Icc 0 1) ≤ ENNReal.ofReal 2 := by
      have h := eVariationOn_graphEmbedding_le_add zero_le_one hmono
      have h2 : (1 - (0 : ℝ)) + (F 1 - F 0) = 2 := by linarith
      rwa [h2] at h
    refine le_antisymm hle ?_
    have hfin : eVariationOn (Complex.graphEmbedding F) (Icc 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have htoReal : 2 ≤ (eVariationOn (Complex.graphEmbedding F) (Icc 0 1)).toReal := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hge := eVariationOn_ge_two_sub_two_eps hcont hmono h0 h1 hsing (ε := δ / 2) (by linarith)
      have hge_real : 2 - 2 * (δ / 2) ≤
          (eVariationOn (Complex.graphEmbedding F) (Icc 0 1)).toReal := by
        rcases le_or_gt (2 - 2 * (δ / 2)) 0 with hneg | _
        · exact hneg.trans ENNReal.toReal_nonneg
        · exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hge
      linarith
    calc ENNReal.ofReal 2
        ≤ ENNReal.ofReal (eVariationOn (Complex.graphEmbedding F) (Icc 0 1)).toReal :=
          ENNReal.ofReal_le_ofReal htoReal
      _ = eVariationOn (Complex.graphEmbedding F) (Icc 0 1) := ENNReal.ofReal_toReal hfin

/-- A continuous monotone function `F` on `[0, 1]` with `F 0 = 0` and `F 1 = 1` has real graph
arclength `2` if and only if its derivative vanishes almost everywhere on `[0, 1]`. -/
theorem lemma_arclength {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Icc 0 1)) (hmono : MonotoneOn F (Icc 0 1))
    (h0 : F 0 = 0) (h1 : F 1 = 1) :
    (eVariationOn (Complex.graphEmbedding F) (Icc 0 1)).toReal = 2 ↔
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F 0 x := by
  have hfin : eVariationOn (Complex.graphEmbedding F) (Icc 0 1) ≠ ⊤ :=
    boundedVariationOn_graphEmbedding_of_monotoneOn hmono
  rw [← lemma_arclength_ennreal hcont hmono h0 h1]
  exact ⟨fun h ↦ by rw [← ENNReal.ofReal_toReal hfin, h],
    fun h ↦ by rw [h, ENNReal.toReal_ofReal (by norm_num)]⟩

end ArclengthCharacterization

end Papers.arxiv_2309_07366
