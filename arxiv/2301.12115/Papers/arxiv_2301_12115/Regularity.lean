module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2301_12115.Results

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Continuity and Piecewise `C^∞` Regularity of `u₃(x) = 𝔼[E₂(0, x)]`

This module establishes the full Section 4 regularity claims (`\label{sec:4}`, line 353) for the
expected pairwise cosine sum `u₃(x) = 𝔼[E₂(0, x)]` across all integer blocks `[k, k + 1]`
(`k ≥ 1`) and on the half-line `[1, ∞)`. Because `u₃` solves the scalar delayed Volterra
equation with kernel `M(x, y) = 2` and forcing `g₃(x)` depending quadratically on `u₂(y)` and
`u₂(x - 1 - y)`, we decompose the forcing integral at integer breakpoints `y = 1, 2, …` where
`u₂` transitions between smooth polynomial-trigonometric pieces, prove `ContinuousOn` on `[1, ∞)`
and `ContDiffOn ℝ ⊤` on every `[k, k + 1]` (`k ≥ 1`), and deduce global continuity and piecewise
smoothness of `u₃`.

## Main declarations

* `Papers.arxiv_2301_12115.continuousOn_pairCosForcing_Ici_one`: continuity of the forcing term
  `pairCosForcing` on `[1, ∞)`.
* `Papers.arxiv_2301_12115.continuousOn_expectedRenyiPairCosSum_Ici_one`: continuity of
  `u₃(x) = 𝔼[E₂(0, x)]` on the entire half-line `[1, ∞)` (Section 4 line 353).
* `Papers.arxiv_2301_12115.contDiffOn_pairCosForcing_Icc`: piecewise `C^∞` smoothness of
  `pairCosForcing` on every closed integer block `[k, k + 1]` for `k ≥ 1`.
* `Papers.arxiv_2301_12115.contDiffOn_expectedRenyiPairCosSum_Ico_zero_one`: `C^∞` smoothness of
  `u₃(x)` on `[0, 1)` (block `j = 1`, Section 4 line 353).
* `Papers.arxiv_2301_12115.contDiffOn_expectedRenyiPairCosSum_Icc`: piecewise `C^∞` smoothness
  of `u₃(x)` on every closed integer block `[k, k + 1]` for `k ≥ 1` (blocks `j = k + 1 ≥ 2`,
  Section 4 line 353).

## Source correspondence

* `main.tex` (arXiv:2301.12115v1):
  - Section 3.3 (`\label{u3Eqn}`, lines 298–307) and Section 4 (lines 341–354): continuity of
    `u₃(x) = 𝔼[E₂(0, x)]` on `[1, ∞)` and `C^∞` smoothness on `[0, 1)` (`j = 1`) and on every
    closed interval `[j - 1, j]` for `j = 2, 3, …` (`[k, k + 1]` for `k ≥ 1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12115

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Integrability and Breakpoint Decomposition of `pairCosSourceTerm` -/

private noncomputable def pairCosLinIntegrand (y : ℝ) : ℝ :=
  inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
    inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)

private noncomputable def pairCosCrossIntegrand (x y : ℝ) : ℝ :=
  inner ℝ (expectedRenyiVectorSum y)
    (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)))

private lemma measurable_expectedRenyiVectorSum' : Measurable expectedRenyiVectorSum := by
  have hm : Measurable fun p : ℝ × (List Bool → ℝ) ↦ renyiVectorSum 0 p.1 p.2 :=
    measurable_renyiVectorSum_uncurry.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma contDiffOn_inner_real {α E : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E} {s : Set α}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ inner ℝ (f x) (g x)) s :=
  ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.of_le le_top).comp_contDiffOn
    (hf.prodMk hg)

private lemma integrableOn_pairCosLinIntegrand_Ioc {a b : ℝ} :
    IntegrableOn pairCosLinIntegrand (Set.Ioc a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hm1 : Measurable fun y : ℝ ↦ inner ℝ (circleVec y) (expectedRenyiVectorSum y) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      (measurable_circleVec.prodMk measurable_expectedRenyiVectorSum')
  have hm2 : Measurable fun y : ℝ ↦ inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y) :=
    (innerSL ℝ (circleVec (-1))).continuous.measurable.comp measurable_expectedRenyiVectorSum'
  refine Integrable.of_bound (hm1.add hm2).aestronglyMeasurable
    (2 * max (Nat.floor b : ℝ) 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hny : ‖expectedRenyiVectorSum y‖ ≤ max (Nat.floor b : ℝ) 0 :=
    (norm_expectedRenyiVectorSum_le_floor y).trans
      ((Nat.cast_le.mpr (Nat.floor_mono hy.2)).trans (le_max_left _ _))
  calc
    ‖pairCosLinIntegrand y‖ ≤
        ‖inner ℝ (circleVec y) (expectedRenyiVectorSum y)‖ +
          ‖inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)‖ := norm_add_le _ _
    _ ≤ ‖circleVec y‖ * ‖expectedRenyiVectorSum y‖ +
          ‖circleVec (-1)‖ * ‖expectedRenyiVectorSum y‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * ‖expectedRenyiVectorSum y‖ := by rw [norm_circleVec, norm_circleVec]; ring
    _ ≤ 2 * max (Nat.floor b : ℝ) 0 := by gcongr

private lemma intervalIntegrable_pairCosLinIntegrand (a b : ℝ) :
    IntervalIntegrable pairCosLinIntegrand volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      integrableOn_pairCosLinIntegrand_Ioc
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      integrableOn_pairCosLinIntegrand_Ioc).symm

private lemma integrableOn_pairCosCrossIntegrand_Ioc {x a b : ℝ} :
    IntegrableOn (pairCosCrossIntegrand x) (Set.Ioc a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hm_u : Measurable expectedRenyiVectorSum := measurable_expectedRenyiVectorSum'
  have hm : Measurable (pairCosCrossIntegrand x) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      (hm_u.prodMk (contDiff_circleRot_uncurry.continuous.measurable.comp
        ((measurable_id.add measurable_const).prodMk
          (hm_u.comp (measurable_const.sub measurable_id)))))
  set B := max (Nat.floor b : ℝ) 0 * max (Nat.floor (x - 1 - a) : ℝ) 0
  refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hn1 : ‖expectedRenyiVectorSum y‖ ≤ max (Nat.floor b : ℝ) 0 :=
    (norm_expectedRenyiVectorSum_le_floor y).trans
      ((Nat.cast_le.mpr (Nat.floor_mono hy.2)).trans (le_max_left _ _))
  have hn2 : ‖expectedRenyiVectorSum (x - 1 - y)‖ ≤ max (Nat.floor (x - 1 - a) : ℝ) 0 :=
    (norm_expectedRenyiVectorSum_le_floor _).trans
      ((Nat.cast_le.mpr (Nat.floor_mono (by linarith [hy.1]))).trans (le_max_left _ _))
  calc
    ‖pairCosCrossIntegrand x y‖ ≤
        ‖expectedRenyiVectorSum y‖ *
          ‖circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))‖ := norm_inner_le_norm _ _
    _ = ‖expectedRenyiVectorSum y‖ * ‖expectedRenyiVectorSum (x - 1 - y)‖ := by
        rw [norm_circleRot]
    _ ≤ B := mul_le_mul hn1 hn2 (norm_nonneg _) (le_max_right _ _)

private lemma intervalIntegrable_pairCosCrossIntegrand (x a b : ℝ) :
    IntervalIntegrable (pairCosCrossIntegrand x) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      integrableOn_pairCosCrossIntegrand_Ioc
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      integrableOn_pairCosCrossIntegrand_Ioc).symm

private lemma pairCosSourceTerm_eq_split {x : ℝ} :
    pairCosSourceTerm x =
      (1 / (x - 1)) * ((∫ y in (1 : ℝ)..(x - 1), pairCosLinIntegrand y) +
        ∫ y in (1 : ℝ)..(x - 2), pairCosCrossIntegrand x y) := by
  rw [pairCosSourceTerm_def]
  congr 1
  have h_eq :
      (fun y : ℝ ↦ inner ℝ (expectedRenyiVectorSum y)
          (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
        inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
        inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) =
      fun y : ℝ ↦ pairCosLinIntegrand y + pairCosCrossIntegrand x y := by
    funext y
    simp only [pairCosLinIntegrand, pairCosCrossIntegrand]
    ring
  rw [h_eq, intervalIntegral.integral_add
      (intervalIntegrable_pairCosLinIntegrand 0 (x - 1))
      (intervalIntegrable_pairCosCrossIntegrand x 0 (x - 1))]
  have hlin_split :
      ∫ y in (0 : ℝ)..(x - 1), pairCosLinIntegrand y =
        (∫ y in (0 : ℝ)..1, pairCosLinIntegrand y) +
          ∫ y in (1 : ℝ)..(x - 1), pairCosLinIntegrand y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pairCosLinIntegrand 0 1)
      (intervalIntegrable_pairCosLinIntegrand 1 (x - 1))).symm
  have hlin_zero : ∫ y in (0 : ℝ)..1, pairCosLinIntegrand y = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ y in Set.Ioo (0 : ℝ) 1, pairCosLinIntegrand y =
        ∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp [pairCosLinIntegrand, expectedRenyiVectorSum_of_lt_one hy.2]
    rw [h0, integral_zero]
  have hcross_split1 :
      ∫ y in (0 : ℝ)..(x - 1), pairCosCrossIntegrand x y =
        (∫ y in (0 : ℝ)..1, pairCosCrossIntegrand x y) +
          ∫ y in (1 : ℝ)..(x - 1), pairCosCrossIntegrand x y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pairCosCrossIntegrand x 0 1)
      (intervalIntegrable_pairCosCrossIntegrand x 1 (x - 1))).symm
  have hcross_zero1 : ∫ y in (0 : ℝ)..1, pairCosCrossIntegrand x y = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ y in Set.Ioo (0 : ℝ) 1, pairCosCrossIntegrand x y =
        ∫ _ in Set.Ioo (0 : ℝ) 1, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp [pairCosCrossIntegrand, expectedRenyiVectorSum_of_lt_one hy.2]
    rw [h0, integral_zero]
  have hcross_split2 :
      ∫ y in (1 : ℝ)..(x - 1), pairCosCrossIntegrand x y =
        (∫ y in (1 : ℝ)..(x - 2), pairCosCrossIntegrand x y) +
          ∫ y in (x - 2)..(x - 1), pairCosCrossIntegrand x y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pairCosCrossIntegrand x 1 (x - 2))
      (intervalIntegrable_pairCosCrossIntegrand x (x - 2) (x - 1))).symm
  have hcross_zero2 : ∫ y in (x - 2)..(x - 1), pairCosCrossIntegrand x y = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ y in Set.Ioo (x - 2) (x - 1), pairCosCrossIntegrand x y =
        ∫ _ in Set.Ioo (x - 2) (x - 1), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_lt : x - 1 - y < 1 := by linarith [hy.1]
      simp [pairCosCrossIntegrand, expectedRenyiVectorSum_of_lt_one hy_lt]
    rw [h0, integral_zero]
  rw [hlin_split, hlin_zero, zero_add, hcross_split1, hcross_zero1, zero_add,
    hcross_split2, hcross_zero2, add_zero, add_comm]

private lemma pairCosForcing_eq_zero_of_le_two {x : ℝ} (hx : x ≤ 2) :
    pairCosForcing x = 0 := by
  by_cases hx1 : x ≤ 1
  · exact pairCosForcing_of_le_one hx1
  · push Not at hx1
    rw [pairCosForcing_of_one_lt hx1, pairCosSourceTerm_def,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ y in Set.Ioo (0 : ℝ) (x - 1),
        (inner ℝ (expectedRenyiVectorSum y)
            (circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y))) +
          inner ℝ (circleVec y) (expectedRenyiVectorSum y) +
          inner ℝ (circleVec (-1)) (expectedRenyiVectorSum y)) =
        ∫ _ in Set.Ioo (0 : ℝ) (x - 1), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [expectedRenyiVectorSum_of_lt_one (lt_of_lt_of_le hy.2 (by linarith)),
        expectedRenyiVectorSum_of_lt_one (by linarith [hy.1])]
      simp
    rw [h0, integral_zero, mul_zero]

/-! ### 2. Global Continuity of `pairCosForcing` and `expectedRenyiPairCosSum` on `[1, ∞)` -/

private lemma continuousOn_pairCosLinIntegrand_Ici_one :
    ContinuousOn pairCosLinIntegrand (Set.Ici 1) :=
  (continuous_circleVec.continuousOn.inner continuousOn_expectedRenyiVectorSum_Ici_one).add
    (continuousOn_const.inner continuousOn_expectedRenyiVectorSum_Ici_one)

private lemma integral_linear_reparam {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, f y) = (b - a) * ∫ s in (0 : ℝ)..(1 : ℝ), f (a + s * (b - a)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hc : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hsub := intervalIntegral.integral_comp_mul_add f (a := (0 : ℝ)) (b := (1 : ℝ)) hc a
    have hb0 : (b - a) * 0 + a = a := by ring
    have hb1 : (b - a) * 1 + a = b := by ring
    rw [hb0, hb1, smul_eq_mul] at hsub
    calc
      ∫ y in a..b, f y = (b - a) * ((b - a)⁻¹ * ∫ y in a..b, f y) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      _ = (b - a) * ∫ s in (0 : ℝ)..(1 : ℝ), f ((b - a) * s + a) := by rw [← hsub]
      _ = (b - a) * ∫ s in (0 : ℝ)..(1 : ℝ), f (a + s * (b - a)) := by
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hs : (b - a) * s + a = a + s * (b - a) := by ring
        rw [hs]

/-- Continuity of the forcing term `pairCosForcing` on `[2, ∞)`. -/
private lemma continuousOn_pairCosForcing_Ici_two :
    ContinuousOn pairCosForcing (Set.Ici 2) := by
  have hlin_prim : Continuous (fun z : ℝ ↦ ∫ y in (1 : ℝ)..z, pairCosLinIntegrand y) :=
    intervalIntegral.continuous_primitive intervalIntegrable_pairCosLinIntegrand 1
  have hlin_cont : ContinuousOn (fun x : ℝ ↦ ∫ y in (1 : ℝ)..(x - 1), pairCosLinIntegrand y)
      (Set.Ici 2) :=
    hlin_prim.continuousOn.comp (continuousOn_id.sub continuousOn_const) fun _ _ ↦ Set.mem_univ _
  have hcross_cont : ContinuousOn
      (fun x : ℝ ↦ ∫ y in (1 : ℝ)..(x - 2), pairCosCrossIntegrand x y) (Set.Ici 2) := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt x
    set M : ℕ := max N 3
    have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast le_max_right N 3
    have hxM : x < M := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 3)
    have hnhds : Set.Icc 2 (M : ℝ) ∈ nhdsWithin x (Set.Ici 2) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (M : ℝ), isOpen_Iio, hxM, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
    have hsplit_2M : Set.Icc (2 : ℝ) (M : ℝ) = Set.Icc 2 3 ∪ Set.Icc 3 (M : ℝ) :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) hM3).symm
    have hx_mem : x ∈ Set.Icc 2 3 ∪ Set.Icc 3 (M : ℝ) := hsplit_2M ▸ ⟨hx, le_of_lt hxM⟩
    suffices hcont_M : ContinuousOn (fun z : ℝ ↦ ∫ y in (1 : ℝ)..(z - 2), pairCosCrossIntegrand z y)
        (Set.Icc 2 3 ∪ Set.Icc 3 (M : ℝ)) from hsplit_2M ▸ hcont_M x hx_mem
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
      rw [intervalIntegral.integral_of_ge (by linarith [hz.2]), integral_Ioc_eq_integral_Ioo]
      have h0 : ∫ y in Set.Ioo (z - 2) (1 : ℝ), pairCosCrossIntegrand z y =
          ∫ _ in Set.Ioo (z - 2) (1 : ℝ), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        simp [pairCosCrossIntegrand, expectedRenyiVectorSum_of_lt_one hy.2]
      rw [h0, integral_zero, neg_zero]
    · have hF_cont : ContinuousOn
          (fun q : ℝ × ℝ ↦ (q.1 - 3) * pairCosCrossIntegrand q.1 (1 + q.2 * (q.1 - 3)))
          (Set.Icc 3 (M : ℝ) ×ˢ Set.Icc 0 1) := by
        have hu1 : ContinuousOn (fun q : ℝ × ℝ ↦ expectedRenyiVectorSum (1 + q.2 * (q.1 - 3)))
            (Set.Icc 3 (M : ℝ) ×ˢ Set.Icc 0 1) :=
          continuousOn_expectedRenyiVectorSum_Ici_one.comp
            (continuousOn_const.add
              (continuousOn_snd.mul (continuousOn_fst.sub continuousOn_const)))
            fun q hq ↦ Set.mem_Ici.mpr (by
              have : 0 ≤ q.2 * (q.1 - 3) := mul_nonneg hq.2.1 (by linarith [hq.1.1])
              linarith)
        have hu2 : ContinuousOn
            (fun q : ℝ × ℝ ↦ expectedRenyiVectorSum (q.1 - 1 - (1 + q.2 * (q.1 - 3))))
            (Set.Icc 3 (M : ℝ) ×ˢ Set.Icc 0 1) :=
          continuousOn_expectedRenyiVectorSum_Ici_one.comp
            ((continuousOn_fst.sub continuousOn_const).sub
              (continuousOn_const.add (continuousOn_snd.mul
                (continuousOn_fst.sub continuousOn_const))))
            fun q hq ↦ Set.mem_Ici.mpr (by
              have : q.2 * (q.1 - 3) ≤ 1 * (q.1 - 3) :=
                mul_le_mul_of_nonneg_right hq.2.2 (by linarith [hq.1.1])
              linarith [hq.1.1])
        have hrot : ContinuousOn
            (fun q : ℝ × ℝ ↦ circleRot ((1 + q.2 * (q.1 - 3)) + 1)
              (expectedRenyiVectorSum (q.1 - 1 - (1 + q.2 * (q.1 - 3)))))
            (Set.Icc 3 (M : ℝ) ×ˢ Set.Icc 0 1) :=
          contDiff_circleRot_uncurry.continuous.continuousOn.comp
            (((continuousOn_const.add (continuousOn_snd.mul
              (continuousOn_fst.sub continuousOn_const))).add continuousOn_const).prodMk hu2)
            fun _ _ ↦ Set.mem_univ _
        exact (continuousOn_fst.sub continuousOn_const).mul (hu1.inner hrot)
      refine (continuousOn_intervalIntegral_param hF_cont continuousOn_const
        fun _ _ ↦ ⟨zero_le_one, le_rfl⟩).congr fun z hz ↦ ?_
      dsimp only
      rw [integral_linear_reparam (a := (1 : ℝ)) (b := z - 2) (by linarith [hz.1]),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hb : z - 2 - 1 = z - 3 := by ring
      rw [hb]
  have h_inv : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / (x - 1)) (Set.Ici 2) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx ↦ by
      linarith [Set.mem_Ici.mp hx]
  refine (h_inv.mul (hlin_cont.add hcross_cont)).congr fun x hx ↦ ?_
  dsimp only [Pi.mul_apply, Pi.add_apply]
  rw [pairCosForcing_of_one_lt (by linarith [Set.mem_Ici.mp hx])]
  exact pairCosSourceTerm_eq_split

/-- Continuity of the forcing term `pairCosForcing` on `[1, ∞)`. -/
theorem continuousOn_pairCosForcing_Ici_one :
    ContinuousOn pairCosForcing (Set.Ici 1) := by
  have hsplit : Set.Ici (1 : ℝ) = Set.Icc 1 2 ∪ Set.Ici 2 :=
    (Set.Icc_union_Ici_eq_Ici (by norm_num)).symm
  rw [hsplit]
  refine ContinuousOn.union_of_isClosed ?_ continuousOn_pairCosForcing_Ici_two
    isClosed_Icc isClosed_Ici
  exact (continuousOn_const (c := (0 : ℝ))).congr fun _ hx ↦ pairCosForcing_eq_zero_of_le_two hx.2

/-- Continuity of `u₃(x) = 𝔼[E₂(0, x)]` on `[1, ∞)` (Section 4 line 353). -/
theorem continuousOn_expectedRenyiPairCosSum_Ici_one :
    ContinuousOn expectedRenyiPairCosSum (Set.Ici 1) :=
  isDelayedVolterraSol_continuousOn_Ici_one isDelayedVolterraSol_expectedRenyiPairCosSum
    continuousOn_pairCosForcing_Ici_one (continuous_scalarVolterraKernel ℝ)

/-! ### 3. Piecewise `C^∞` Smoothness on Every Integer Block `[k, k + 1]` (`k ≥ 1`) -/

private lemma contDiffOn_pairCosLinIntegrand_Icc {j : ℕ} (hj : 1 ≤ j) :
    ContDiffOn ℝ ∞ pairCosLinIntegrand (Set.Icc (j : ℝ) (j + 1 : ℝ)) := by
  have hu : ContDiffOn ℝ ∞ expectedRenyiVectorSum (Set.Icc (j : ℝ) (j + 1 : ℝ)) :=
    contDiffOn_expectedRenyiVectorSum_Icc hj
  exact (contDiffOn_inner_real (contDiff_circleVec.contDiffOn.of_le le_top) hu).add
    (contDiffOn_inner_real contDiffOn_const hu)

private lemma contDiffOn_linIntegral_Icc {k : ℕ} (hk : 2 ≤ k) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ y in (1 : ℝ)..(x - 1), pairCosLinIntegrand y)
      (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  set S := Set.Icc (k : ℝ) ((k : ℝ) + 1)
  have hS_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hblock_lt : (k : ℝ) - 1 < (k : ℝ) := by linarith
  have hvar : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ ∫ y in ((k : ℝ) - 1)..(x - 1), pairCosLinIntegrand y) S := by
    have hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ pairCosLinIntegrand p.2)
        (S ×ˢ Set.Icc ((k : ℝ) - 1) (k : ℝ)) := by
      have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have h_eq : Set.Icc ((k : ℝ) - 1) (k : ℝ) =
          Set.Icc (((k - 1 : ℕ) : ℝ)) (((k - 1 : ℕ) : ℝ) + 1) := by
        rw [hc]
        ring_nf
      rw [h_eq]
      exact (contDiffOn_pairCosLinIntegrand_Icc (by omega : 1 ≤ k - 1)).comp contDiffOn_snd
        fun _ hp ↦ hp.2
    have hφ_maps : Set.MapsTo (fun x : ℝ ↦ x - 1) S (Set.Icc ((k : ℝ) - 1) (k : ℝ)) := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact contDiffOn_intervalIntegral_param hS_lt hblock_lt hΦ
      (contDiffOn_id.sub contDiffOn_const) hφ_maps
  refine ((contDiffOn_const (c := ∫ y in (1 : ℝ)..((k : ℝ) - 1), pairCosLinIntegrand y)).add
    hvar).congr fun x _ ↦ ?_
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pairCosLinIntegrand 1 ((k : ℝ) - 1))
    (intervalIntegrable_pairCosLinIntegrand ((k : ℝ) - 1) (x - 1))).symm

private lemma contDiffOn_crossBlock_Icc {k j : ℕ} (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hjk : j + 1 ≤ k - 2) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ y in (j : ℝ)..(j + 1 : ℝ), pairCosCrossIntegrand x y)
      (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  set S := Set.Icc (k : ℝ) ((k : ℝ) + 1)
  have hS_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hunit_lt : (0 : ℝ) < 1 := zero_lt_one
  set m : ℕ := k - 2 - j
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) - 2 - (j : ℝ) := by
    dsimp [m]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hfirst : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ ∫ y in (j : ℝ)..(x - (k : ℝ) + (j : ℝ)), pairCosCrossIntegrand x y) S := by
    have hΦ : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ (p.1 - (k : ℝ)) *
          pairCosCrossIntegrand p.1 ((j : ℝ) + p.2 * (p.1 - (k : ℝ))))
        (S ×ˢ Set.Icc 0 1) := by
      have hy_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (j : ℝ) + p.2 * (p.1 - (k : ℝ)))
          (S ×ˢ Set.Icc 0 1) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
        intro p hp
        dsimp only
        have hlo : 0 ≤ p.2 * (p.1 - (k : ℝ)) :=
          mul_nonneg hp.2.1 (by linarith [hp.1.1])
        have hhi : p.2 * (p.1 - (k : ℝ)) ≤ 1 * 1 :=
          mul_le_mul hp.2.2 (by linarith [hp.1.2]) (by linarith [hp.1.1]) zero_le_one
        exact ⟨by linarith, by linarith⟩
      have hu1 : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum ((j : ℝ) + p.2 * (p.1 - (k : ℝ))))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiffOn_expectedRenyiVectorSum_Icc hj1).comp
          (contDiffOn_const.add (contDiffOn_snd.mul (contDiffOn_fst.sub contDiffOn_const)))
          hy_maps
      have hz_maps : Set.MapsTo
          (fun p : ℝ × ℝ ↦ p.1 - 1 - ((j : ℝ) + p.2 * (p.1 - (k : ℝ))))
          (S ×ˢ Set.Icc 0 1)
          (Set.Icc (((m + 1 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ) + 1)) := by
        intro p hp
        dsimp only
        have hlo : 0 ≤ p.2 * (p.1 - (k : ℝ)) :=
          mul_nonneg hp.2.1 (by linarith [hp.1.1])
        have hhi : p.2 * (p.1 - (k : ℝ)) ≤ 1 * (p.1 - (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hp.2.2 (by linarith [hp.1.1])
        push_cast
        rw [hm_cast]
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hu2 : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum (p.1 - 1 - ((j : ℝ) + p.2 * (p.1 - (k : ℝ)))))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiffOn_expectedRenyiVectorSum_Icc (by omega : 1 ≤ m + 1)).comp
          ((contDiffOn_fst.sub contDiffOn_const).sub
            (contDiffOn_const.add (contDiffOn_snd.mul (contDiffOn_fst.sub contDiffOn_const))))
          hz_maps
      have hrot : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ circleRot (((j : ℝ) + p.2 * (p.1 - (k : ℝ))) + 1)
            (expectedRenyiVectorSum (p.1 - 1 - ((j : ℝ) + p.2 * (p.1 - (k : ℝ))))))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiff_circleRot_uncurry.of_le le_top).comp_contDiffOn
          (((contDiffOn_const.add (contDiffOn_snd.mul
            (contDiffOn_fst.sub contDiffOn_const))).add contDiffOn_const).prodMk hu2)
      exact (contDiffOn_fst.sub contDiffOn_const).mul (contDiffOn_inner_real hu1 hrot)
    refine (contDiffOn_intervalIntegral_Icc hS_lt hunit_lt hΦ).congr fun x hx ↦ ?_
    dsimp only
    rw [integral_linear_reparam (a := (j : ℝ)) (b := x - (k : ℝ) + (j : ℝ)) (by linarith [hx.1]),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hb : x - (k : ℝ) + (j : ℝ) - (j : ℝ) = x - (k : ℝ) := by ring
    rw [hb]
  have hsecond : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ ∫ y in (x - (k : ℝ) + (j : ℝ))..((j : ℝ) + 1), pairCosCrossIntegrand x y) S := by
    have hΦ : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ ((k : ℝ) + 1 - p.1) *
          pairCosCrossIntegrand p.1 ((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1)))
        (S ×ˢ Set.Icc 0 1) := by
      have hy_maps : Set.MapsTo
          (fun p : ℝ × ℝ ↦ (p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1))
          (S ×ˢ Set.Icc 0 1) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
        intro p hp
        dsimp only
        have hlo : 0 ≤ p.2 * ((k : ℝ) + 1 - p.1) :=
          mul_nonneg hp.2.1 (by linarith [hp.1.2])
        have hhi : p.2 * ((k : ℝ) + 1 - p.1) ≤ 1 * ((k : ℝ) + 1 - p.1) :=
          mul_le_mul_of_nonneg_right hp.2.2 (by linarith [hp.1.2])
        exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      have hu1 : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum
            ((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1)))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiffOn_expectedRenyiVectorSum_Icc hj1).comp
          (((contDiffOn_fst.sub contDiffOn_const).add contDiffOn_const).add
            (contDiffOn_snd.mul (contDiffOn_const.sub contDiffOn_fst)))
          hy_maps
      have hz_maps : Set.MapsTo
          (fun p : ℝ × ℝ ↦
            p.1 - 1 - ((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1)))
          (S ×ˢ Set.Icc 0 1)
          (Set.Icc ((m : ℝ)) ((m : ℝ) + 1)) := by
        intro p hp
        dsimp only
        have hlo : 0 ≤ p.2 * ((k : ℝ) + 1 - p.1) :=
          mul_nonneg hp.2.1 (by linarith [hp.1.2])
        have hhi : p.2 * ((k : ℝ) + 1 - p.1) ≤ 1 * 1 :=
          mul_le_mul hp.2.2 (by linarith [hp.1.1]) (by linarith [hp.1.2]) zero_le_one
        rw [hm_cast]
        exact ⟨by linarith, by linarith⟩
      have hu2 : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum
            (p.1 - 1 - ((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1))))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiffOn_expectedRenyiVectorSum_Icc hm1).comp
          ((contDiffOn_fst.sub contDiffOn_const).sub
            (((contDiffOn_fst.sub contDiffOn_const).add contDiffOn_const).add
              (contDiffOn_snd.mul (contDiffOn_const.sub contDiffOn_fst))))
          hz_maps
      have hrot : ContDiffOn ℝ ∞
          (fun p : ℝ × ℝ ↦ circleRot
            (((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1)) + 1)
            (expectedRenyiVectorSum
              (p.1 - 1 - ((p.1 - (k : ℝ) + (j : ℝ)) + p.2 * ((k : ℝ) + 1 - p.1)))))
          (S ×ˢ Set.Icc 0 1) :=
        (contDiff_circleRot_uncurry.of_le le_top).comp_contDiffOn
          (((((contDiffOn_fst.sub contDiffOn_const).add contDiffOn_const).add
            (contDiffOn_snd.mul (contDiffOn_const.sub contDiffOn_fst))).add
            contDiffOn_const).prodMk hu2)
      exact (contDiffOn_const.sub contDiffOn_fst).mul (contDiffOn_inner_real hu1 hrot)
    refine (contDiffOn_intervalIntegral_Icc hS_lt hunit_lt hΦ).congr fun x hx ↦ ?_
    dsimp only
    rw [integral_linear_reparam (a := x - (k : ℝ) + (j : ℝ)) (b := (j : ℝ) + 1)
        (by linarith [hx.2]), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hb : (j : ℝ) + 1 - (x - (k : ℝ) + (j : ℝ)) = (k : ℝ) + 1 - x := by ring
    rw [hb]
  refine (hfirst.add hsecond).congr fun x hx ↦ ?_
  have hcont_y : ContinuousOn (pairCosCrossIntegrand x) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h1 : ContinuousOn expectedRenyiVectorSum (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
      continuousOn_expectedRenyiVectorSum_Ici_one.mono fun _ hy ↦
        Set.mem_Ici.mpr (le_trans hj_ge1 hy.1)
    have h2 : ContinuousOn (fun y : ℝ ↦ expectedRenyiVectorSum (x - 1 - y))
        (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
      continuousOn_expectedRenyiVectorSum_Ici_one.comp
        (continuousOn_const.sub continuousOn_id) fun y hy ↦ by
          have hk_ge : (k : ℝ) ≤ x := hx.1
          have hjk_le : (j : ℝ) + 1 ≤ (k : ℝ) - 2 := by
            have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hjk
            rw [Nat.cast_sub (by omega)] at h1
            push_cast at h1 ⊢
            linarith
          exact Set.mem_Ici.mpr (by linarith [hy.2])
    have hrot : ContinuousOn
        (fun y : ℝ ↦ circleRot (y + 1) (expectedRenyiVectorSum (x - 1 - y)))
        (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
      contDiff_circleRot_uncurry.continuous.continuousOn.comp
        ((continuousOn_id.add continuousOn_const).prodMk h2) fun _ _ ↦ Set.mem_univ _
    exact h1.inner hrot
  have hint1 :
      IntervalIntegrable (pairCosCrossIntegrand x) volume (j : ℝ) (x - (k : ℝ) + (j : ℝ)) :=
    (hcont_y.mono (Set.Icc_subset_Icc_right (by linarith [hx.2]))).intervalIntegrable_of_Icc
      (by linarith [hx.1])
  have hint2 :
      IntervalIntegrable (pairCosCrossIntegrand x) volume (x - (k : ℝ) + (j : ℝ)) ((j : ℝ) + 1) :=
    (hcont_y.mono (Set.Icc_subset_Icc_left (by linarith [hx.1]))).intervalIntegrable_of_Icc
      (by linarith [hx.2])
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm

private lemma contDiffOn_crossTail_Icc {k : ℕ} (hk : 3 ≤ k) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ y in ((k : ℝ) - 2)..(x - 2), pairCosCrossIntegrand x y)
      (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  set S := Set.Icc (k : ℝ) ((k : ℝ) + 1)
  have hS_lt : (k : ℝ) < (k : ℝ) + 1 := by linarith
  have hunit_lt : (0 : ℝ) < 1 := zero_lt_one
  have hΦ : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (p.1 - (k : ℝ)) *
        pairCosCrossIntegrand p.1 (((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ))))
      (S ×ˢ Set.Icc 0 1) := by
    have hy_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ ((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ)))
        (S ×ˢ Set.Icc 0 1) (Set.Icc (((k - 2 : ℕ) : ℝ)) (((k - 2 : ℕ) : ℝ) + 1)) := by
      intro p hp
      dsimp only
      have hc : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hlo : 0 ≤ p.2 * (p.1 - (k : ℝ)) :=
        mul_nonneg hp.2.1 (by linarith [hp.1.1])
      have hhi : p.2 * (p.1 - (k : ℝ)) ≤ 1 * 1 :=
        mul_le_mul hp.2.2 (by linarith [hp.1.2]) (by linarith [hp.1.1]) zero_le_one
      rw [hc]
      exact ⟨by linarith, by linarith⟩
    have hu1 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum (((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ))))
        (S ×ˢ Set.Icc 0 1) :=
      (contDiffOn_expectedRenyiVectorSum_Icc (by omega : 1 ≤ k - 2)).comp
        (contDiffOn_const.add (contDiffOn_snd.mul (contDiffOn_fst.sub contDiffOn_const)))
        hy_maps
    have hz_maps : Set.MapsTo
        (fun p : ℝ × ℝ ↦ p.1 - 1 - (((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ))))
        (S ×ˢ Set.Icc 0 1) (Set.Icc ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1)) := by
      intro p hp
      dsimp only
      have hlo : 0 ≤ p.2 * (p.1 - (k : ℝ)) :=
        mul_nonneg hp.2.1 (by linarith [hp.1.1])
      have hhi : p.2 * (p.1 - (k : ℝ)) ≤ 1 * (p.1 - (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hp.2.2 (by linarith [hp.1.1])
      norm_num
      exact ⟨by linarith, by linarith [hp.1.2]⟩
    have hu2 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ expectedRenyiVectorSum
          (p.1 - 1 - (((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ)))))
        (S ×ˢ Set.Icc 0 1) :=
      (contDiffOn_expectedRenyiVectorSum_Icc (by omega : 1 ≤ 1)).comp
        ((contDiffOn_fst.sub contDiffOn_const).sub
          (contDiffOn_const.add (contDiffOn_snd.mul (contDiffOn_fst.sub contDiffOn_const))))
        hz_maps
    have hrot : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ circleRot ((((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ))) + 1)
          (expectedRenyiVectorSum
            (p.1 - 1 - (((k : ℝ) - 2) + p.2 * (p.1 - (k : ℝ))))))
        (S ×ˢ Set.Icc 0 1) :=
      (contDiff_circleRot_uncurry.of_le le_top).comp_contDiffOn
        (((contDiffOn_const.add (contDiffOn_snd.mul
          (contDiffOn_fst.sub contDiffOn_const))).add contDiffOn_const).prodMk hu2)
    exact (contDiffOn_fst.sub contDiffOn_const).mul (contDiffOn_inner_real hu1 hrot)
  refine (contDiffOn_intervalIntegral_Icc hS_lt hunit_lt hΦ).congr fun x hx ↦ ?_
  dsimp only
  rw [integral_linear_reparam (a := (k : ℝ) - 2) (b := x - 2) (by linarith [hx.1]),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hb : x - 2 - ((k : ℝ) - 2) = x - (k : ℝ) := by ring
  rw [hb]

private lemma integral_cross_eq_sum_blocks {x : ℝ} :
    ∀ {m : ℕ}, 1 ≤ m →
      (∫ y in (1 : ℝ)..(m : ℝ), pairCosCrossIntegrand x y) =
        ∑ j ∈ Finset.Ico 1 m, ∫ y in (j : ℝ)..(j + 1 : ℝ), pairCosCrossIntegrand x y
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 1, hm => by
    rcases eq_or_lt_of_le hm with h1 | hgt
    · cases h1
      simp
    · have hm1 : 1 ≤ m := by omega
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pairCosCrossIntegrand x 1 (m : ℝ))
        (intervalIntegrable_pairCosCrossIntegrand x (m : ℝ) ((m : ℝ) + 1))
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, ← h_adj, integral_cross_eq_sum_blocks hm1, Finset.sum_Ico_succ_top hm1]

private lemma contDiffOn_crossIntegral_Icc {k : ℕ} (hk : 2 ≤ k) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ y in (1 : ℝ)..(x - 2), pairCosCrossIntegrand x y)
      (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have h23 : Set.Icc ((2 : ℕ) : ℝ) ((2 : ℕ) + 1 : ℝ) = Set.Icc 2 3 := by norm_num
    rw [h23]
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_ge (by linarith [hx.2]), integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ y in Set.Ioo (x - 2) (1 : ℝ), pairCosCrossIntegrand x y =
        ∫ _ in Set.Ioo (x - 2) (1 : ℝ), (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      have hy_lt : y < 1 := hy.2
      simp [pairCosCrossIntegrand, expectedRenyiVectorSum_of_lt_one hy_lt]
    rw [h0, integral_zero, neg_zero]
  · have hk_ge3 : 3 ≤ k := by omega
    have hsum_smooth : ContDiffOn ℝ ∞
        (fun x : ℝ ↦ ∑ j ∈ Finset.Ico 1 (k - 2),
          ∫ y in (j : ℝ)..(j + 1 : ℝ), pairCosCrossIntegrand x y)
        (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
      refine ContDiffOn.sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact contDiffOn_crossBlock_Icc hk_ge3 hj.1 (by omega)
    refine (hsum_smooth.add (contDiffOn_crossTail_Icc hk_ge3)).congr fun x hx ↦ ?_
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pairCosCrossIntegrand x 1 (((k - 2 : ℕ) : ℝ)))
      (intervalIntegrable_pairCosCrossIntegrand x (((k - 2 : ℕ) : ℝ)) (x - 2))
    rw [← h_adj, integral_cross_eq_sum_blocks (by omega : 1 ≤ k - 2), hk2_cast]

/-- Piecewise `C^∞` smoothness of `pairCosForcing` on every closed integer block `[k, k + 1]`
for `k ≥ 1`. -/
theorem contDiffOn_pairCosForcing_Icc {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ pairCosForcing (Set.Icc (k : ℝ) (k + 1 : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h12 : Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) = Set.Icc 1 2 := by norm_num
    rw [h12]
    refine (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    exact pairCosForcing_eq_zero_of_le_two hx.2
  · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h_inv : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (1 : ℝ) / (x - 1)) (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
      contDiffOn_const.div (contDiffOn_id.sub contDiffOn_const) fun x hx ↦ by
        linarith [hx.1]
    refine (h_inv.mul ((contDiffOn_linIntegral_Icc hk2).add
      (contDiffOn_crossIntegral_Icc hk2))).congr fun x hx ↦ ?_
    have hx2 : 2 ≤ x := hk_ge2.trans hx.1
    rw [pairCosForcing_of_one_lt (by linarith)]
    exact pairCosSourceTerm_eq_split

/-- `C^∞` smoothness of `u₃(x) = 𝔼[E₂(0, x)]` on `[0, 1)` (block `j = 1`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiPairCosSum_Ico_zero_one :
    ContDiffOn ℝ ⊤ expectedRenyiPairCosSum (Set.Ico 0 1) :=
  isDelayedVolterraSol_contDiffOn_Ico_zero_one isDelayedVolterraSol_expectedRenyiPairCosSum

/-- Piecewise `C^∞` smoothness of `u₃(x) = 𝔼[E₂(0, x)]` on every closed integer block `[k, k + 1]`
for `k ≥ 1` (blocks `j = k + 1 ≥ 2`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiPairCosSum_Icc {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ expectedRenyiPairCosSum (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
  isDelayedVolterraSol_contDiffOn_Icc_of_piecewise isDelayedVolterraSol_expectedRenyiPairCosSum
    continuousOn_pairCosForcing_Ici_one contDiffOn_pairCosForcing_Icc
    ((contDiff_scalarVolterraKernel ℝ).of_le le_top) hk

end Papers.arxiv_2301_12115
