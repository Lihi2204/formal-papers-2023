module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.Power

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disconnected-Support Counterexample to Multivariate Power Bounds

This module formalizes the two-dimensional disconnected-support counterexample showing that without
`OrdConnected (superLevelSet τ P.regFun ∩ P.marginal.support)`, both the high-probability tail bound
(Theorem 10) and expected regret bound (Corollary 11) fail over `classMon 2 1 ∩ classReg 2 0 1 1 4`
for Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».not_thm_powerBound_disconnected_support`:
  existence of `P ∈ classMon 2 1 ∩ classReg 2 0 1 1 4` on three disjoint unit squares in `ℝ²`
  for which `issSelectionSet` incurs regret at least `1 / 3` with probability at least `7 / 8` for
  arbitrarily large sample sizes `n`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section


private def disconnCornerL : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 6
private def disconnCornerB : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 3
private def disconnCornerR : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 8

private def shiftCube2 (c : Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {x | x - c ∈ unitCube 2}

private noncomputable def shiftUnif2 (c : Fin 2 → ℝ) : Measure (Fin 2 → ℝ) :=
  (unitCubeUnif 2).map (fun x ↦ x + c)

private def disconnAL : Set (Fin 2 → ℝ) := shiftCube2 disconnCornerL
private def disconnBP : Set (Fin 2 → ℝ) := shiftCube2 disconnCornerB
private def disconnAR : Set (Fin 2 → ℝ) := shiftCube2 disconnCornerR

private lemma isClosed_shiftCube2 (c : Fin 2 → ℝ) : IsClosed (shiftCube2 c) :=
  (isClosed_unitCube 2).preimage (continuous_id.sub continuous_const)

private instance instIsProbabilityMeasureShiftUnif2 (c : Fin 2 → ℝ) :
    IsProbabilityMeasure (shiftUnif2 c) :=
  ⟨by
    have hm_add : Measurable fun x : Fin 2 → ℝ ↦ x + c := measurable_id.add measurable_const
    rw [shiftUnif2, Measure.map_apply hm_add MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma shiftUnif2_shiftCube2 (c : Fin 2 → ℝ) : shiftUnif2 c (shiftCube2 c) = 1 := by
  have hpre : (fun x : Fin 2 → ℝ ↦ x + c) ⁻¹' shiftCube2 c = unitCube 2 := by
    ext z; simp [shiftCube2]
  have hm_add : Measurable fun x : Fin 2 → ℝ ↦ x + c := measurable_id.add measurable_const
  rw [shiftUnif2, Measure.map_apply hm_add (isClosed_shiftCube2 c).measurableSet,
    hpre, unitCubeUnif_def, Measure.restrict_apply (measurableSet_unitCube 2),
    Set.inter_self, volume_unitCube]

private noncomputable def disconnMarginal : Measure (Fin 2 → ℝ) :=
  (1 / 3 : ℝ≥0∞) • shiftUnif2 disconnCornerL + (1 / 3 : ℝ≥0∞) • shiftUnif2 disconnCornerB +
    (1 / 3 : ℝ≥0∞) • shiftUnif2 disconnCornerR

private instance instIsProbabilityMeasureDisconnMarginal :
    IsProbabilityMeasure disconnMarginal :=
  ⟨by
    simp only [disconnMarginal, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)⟩

private lemma disconnMarginal_real_apply (S : Set (Fin 2 → ℝ)) :
    disconnMarginal.real S =
      ((shiftUnif2 disconnCornerL).real S + (shiftUnif2 disconnCornerB).real S +
        (shiftUnif2 disconnCornerR).real S) / 3 := by
  have hne : ∀ c : Fin 2 → ℝ, shiftUnif2 c S ≠ ⊤ := fun c ↦ measure_ne_top _ _
  simp only [Measure.real, disconnMarginal, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) (hne disconnCornerL),
        ENNReal.mul_ne_top (by norm_num) (hne disconnCornerB)⟩)
      (ENNReal.mul_ne_top (by norm_num) (hne disconnCornerR)),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (hne disconnCornerL))
      (ENNReal.mul_ne_top (by norm_num) (hne disconnCornerB))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

private lemma support_disconnMarginal_subset :
    disconnMarginal.support ⊆ disconnAL ∪ disconnBP ∪ disconnAR := by
  refine Measure.support_subset_of_isClosed
    (((isClosed_shiftCube2 disconnCornerL).union (isClosed_shiftCube2 disconnCornerB)).union
      (isClosed_shiftCube2 disconnCornerR))
    (mem_ae_iff.mpr ?_)
  have h0 : ∀ c : Fin 2 → ℝ, shiftCube2 c ⊆ disconnAL ∪ disconnBP ∪ disconnAR →
      shiftUnif2 c ((disconnAL ∪ disconnBP ∪ disconnAR)ᶜ) = 0 := fun c hsub ↦
    measure_mono_null (Set.compl_subset_compl.mpr hsub)
      ((prob_compl_eq_zero_iff (isClosed_shiftCube2 c).measurableSet).mpr (shiftUnif2_shiftCube2 c))
  simp only [disconnMarginal, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h0 disconnCornerL (Set.subset_union_left.trans Set.subset_union_left),
    h0 disconnCornerB (Set.subset_union_right.trans Set.subset_union_left),
    h0 disconnCornerR Set.subset_union_right, mul_zero, add_zero]

private lemma disconnMarginal_real_cube_ge :
    (1 / 3 : ℝ) ≤ disconnMarginal.real disconnAL ∧
      (1 / 3 : ℝ) ≤ disconnMarginal.real disconnBP ∧
      (1 / 3 : ℝ) ≤ disconnMarginal.real disconnAR := by
  have hself : ∀ c : Fin 2 → ℝ, (shiftUnif2 c).real (shiftCube2 c) = 1 := fun c ↦ by
    rw [Measure.real, shiftUnif2_shiftCube2 c, ENNReal.toReal_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [disconnMarginal_real_apply, show disconnAL = shiftCube2 disconnCornerL from rfl,
      hself disconnCornerL]
    linarith [measureReal_nonneg (μ := shiftUnif2 disconnCornerB) (s := shiftCube2 disconnCornerL),
      measureReal_nonneg (μ := shiftUnif2 disconnCornerR) (s := shiftCube2 disconnCornerL)]
  · rw [disconnMarginal_real_apply, show disconnBP = shiftCube2 disconnCornerB from rfl,
      hself disconnCornerB]
    linarith [measureReal_nonneg (μ := shiftUnif2 disconnCornerL) (s := shiftCube2 disconnCornerB),
      measureReal_nonneg (μ := shiftUnif2 disconnCornerR) (s := shiftCube2 disconnCornerB)]
  · rw [disconnMarginal_real_apply, show disconnAR = shiftCube2 disconnCornerR from rfl,
      hself disconnCornerR]
    linarith [measureReal_nonneg (μ := shiftUnif2 disconnCornerL) (s := shiftCube2 disconnCornerR),
      measureReal_nonneg (μ := shiftUnif2 disconnCornerB) (s := shiftCube2 disconnCornerR)]

private lemma mem_disconnAL_coords {x : Fin 2 → ℝ} (hx : x ∈ disconnAL) :
    (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (6 ≤ x 1 ∧ x 1 ≤ 7) := by
  have h := mem_unitCube_iff.mp hx
  have h0 := h 0; have h1 := h 1
  dsimp [disconnCornerL] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mem_disconnBP_coords {x : Fin 2 → ℝ} (hx : x ∈ disconnBP) :
    (5 ≤ x 0 ∧ x 0 ≤ 6) ∧ (3 ≤ x 1 ∧ x 1 ≤ 4) := by
  have h := mem_unitCube_iff.mp hx
  have h0 := h 0; have h1 := h 1
  dsimp [disconnCornerB] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mem_disconnAR_coords {x : Fin 2 → ℝ} (hx : x ∈ disconnAR) :
    (8 ≤ x 0 ∧ x 0 ≤ 9) ∧ (8 ≤ x 1 ∧ x 1 ≤ 9) := by
  have h := mem_unitCube_iff.mp hx
  have h0 := h 0; have h1 := h 1
  dsimp [disconnCornerR] at h0 h1; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

private def disconnRegFun (x : Fin 2 → ℝ) : ℝ :=
  40 * (max (clamp01 (x 0 - 7)) (clamp01 (x 1 - 5)) - 1) + clamp01 (x 0) + clamp01 (x 1 - 6)

private lemma continuous_disconnRegFun : Continuous disconnRegFun := by
  have hg : Continuous clamp01 := continuous_const.min (continuous_const.max continuous_id)
  have hs : Continuous (fun x : Fin 2 → ℝ ↦ max (clamp01 (x 0 - 7)) (clamp01 (x 1 - 5))) :=
    (hg.comp ((continuous_apply 0).sub continuous_const)).max
      (hg.comp ((continuous_apply 1).sub continuous_const))
  exact ((continuous_const.mul (hs.sub continuous_const)).add
    (hg.comp (continuous_apply 0))).add
    (hg.comp ((continuous_apply 1).sub continuous_const))

private lemma monotone_disconnRegFun : Monotone disconnRegFun := fun a b hab ↦ by
  have hg : Monotone clamp01 := fun _ _ h ↦ min_le_min_left 1 (max_le_max_left 0 h)
  have hs : max (clamp01 (a 0 - 7)) (clamp01 (a 1 - 5)) ≤
      max (clamp01 (b 0 - 7)) (clamp01 (b 1 - 5)) :=
    max_le_max (hg (by linarith [hab 0])) (hg (by linarith [hab 1]))
  have h0 := hg (hab 0)
  have h1 := hg (by linarith [hab 1] : a 1 - 6 ≤ b 1 - 6)
  dsimp [disconnRegFun]; linarith

private lemma disconnRegFun_of_mem_AL {x : Fin 2 → ℝ} (hx : x ∈ disconnAL) :
    disconnRegFun x = x 0 + (x 1 - 6) := by
  obtain ⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩ := mem_disconnAL_coords hx
  have hs1 : max (clamp01 (x 0 - 7)) (clamp01 (x 1 - 5)) = 1 := by
    dsimp [clamp01]
    rw [max_eq_left (by linarith : x 0 - 7 ≤ 0), min_eq_right zero_le_one,
      max_eq_right (by linarith : 0 ≤ x 1 - 5), min_eq_left (by linarith : 1 ≤ x 1 - 5),
      max_eq_right zero_le_one]
  have hg0 : clamp01 (x 0) = x 0 := by
    dsimp [clamp01]; rw [max_eq_right hx00, min_eq_right hx01]
  have hg1 : clamp01 (x 1 - 6) = x 1 - 6 := by
    dsimp [clamp01]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  dsimp [disconnRegFun]; rw [hs1, hg0, hg1]; ring

private lemma disconnRegFun_of_mem_BP {x : Fin 2 → ℝ} (hx : x ∈ disconnBP) :
    disconnRegFun x ≤ -39 := by
  obtain ⟨⟨_, hx01⟩, ⟨_, hx11⟩⟩ := mem_disconnBP_coords hx
  have hs0 : max (clamp01 (x 0 - 7)) (clamp01 (x 1 - 5)) = 0 := by
    dsimp [clamp01]
    rw [max_eq_left (by linarith : x 0 - 7 ≤ 0), min_eq_right zero_le_one,
      max_eq_left (by linarith : x 1 - 5 ≤ 0), min_eq_right zero_le_one, max_self]
  have hg0 : clamp01 (x 0) ≤ 1 := min_le_left _ _
  have hg1 : clamp01 (x 1 - 6) = 0 := by
    dsimp [clamp01]; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  dsimp [disconnRegFun]; linarith

private lemma disconnRegFun_of_mem_AR {x : Fin 2 → ℝ} (hx : x ∈ disconnAR) :
    disconnRegFun x = 2 := by
  obtain ⟨⟨hx00, _⟩, ⟨hx10, _⟩⟩ := mem_disconnAR_coords hx
  have hs1 : max (clamp01 (x 0 - 7)) (clamp01 (x 1 - 5)) = 1 := by
    dsimp [clamp01]
    rw [max_eq_right (by linarith : 0 ≤ x 0 - 7), min_eq_left (by linarith : 1 ≤ x 0 - 7),
      max_eq_right (by linarith : 0 ≤ x 1 - 5), min_eq_left (by linarith : 1 ≤ x 1 - 5), max_self]
  have hg0 : clamp01 (x 0) = 1 := by
    dsimp [clamp01]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hg1 : clamp01 (x 1 - 6) = 1 := by
    dsimp [clamp01]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  dsimp [disconnRegFun]; rw [hs1, hg0, hg1]; norm_num

private noncomputable def disconnLaw : CovariateResponseLaw 2 :=
  ⟨disconnMarginal, Kernel.deterministic disconnRegFun continuous_disconnRegFun.measurable⟩

private lemma disconnLaw_mem_classes :
    disconnLaw.regFun = disconnRegFun ∧
      disconnLaw ∈ classMon 2 1 ∩ classReg 2 0 1 1 4 ∧
      ∀ {n : ℕ} (X : Fin n → (Fin 2 → ℝ)) {E : Set (Sample 2 n)}, MeasurableSet E →
        (fun i ↦ (X i, disconnRegFun (X i))) ∈ E →
        (disconnLaw.condSampleMeasure X).real E = 1 := by
  obtain ⟨hreg, hmon, hdet⟩ := deterministicLaw_props (μ := disconnMarginal)
    continuous_disconnRegFun.measurable monotone_disconnRegFun 1
  change disconnLaw.regFun = disconnRegFun at hreg
  refine ⟨hreg, ⟨hmon, ?_⟩, hdet⟩
  have hshift_ball : ∀ (c x : Fin 2 → ℝ) (ρ : ℝ),
      (shiftUnif2 c).real (Metric.closedBall x ρ) =
        (unitCubeUnif 2).real (Metric.closedBall (x - c) ρ) := fun c x ρ ↦ by
    have hpre : (fun z : Fin 2 → ℝ ↦ z + c) ⁻¹' Metric.closedBall x ρ =
        Metric.closedBall (x - c) ρ := by
      ext z; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      exact Eq.to_iff (congrArg (· ≤ ρ) (congrArg norm (by abel)))
    have hm_add : Measurable fun z : Fin 2 → ℝ ↦ z + c := measurable_id.add measurable_const
    rw [Measure.real, shiftUnif2,
      Measure.map_apply hm_add Metric.isClosed_closedBall.measurableSet, hpre, ← Measure.real]
  refine mem_classReg_iff.mpr ⟨(mem_classMon_iff.mp hmon).1, ?_, ?_⟩
  · intro x hx ρ hρ
    have hx_AR_AL : x ∈ disconnAL ∪ disconnAR := by
      rcases support_disconnMarginal_subset hx.2 with (hxL | hxB) | hxR
      · exact Or.inl hxL
      · exfalso
        have hsup : 0 ≤ disconnRegFun x := hreg ▸ mem_superLevelSet_iff.mp hx.1
        linarith [disconnRegFun_of_mem_BP hxB]
      · exact Or.inr hxR
    rw [show disconnLaw.marginal = disconnMarginal from rfl, disconnMarginal_real_apply]
    have hub : ∀ z : Fin 2 → ℝ, (unitCubeUnif 2).real (Metric.closedBall z ρ) ≤ (2 * ρ) ^ 2 :=
      fun z ↦ by
        have hbox : Metric.closedBall z ρ =
            Set.pi Set.univ fun i : Fin 2 ↦ Set.Icc (z i - ρ) (z i + ρ) := by
          ext w; rw [← supClosedBall_def, mem_supClosedBall_iff hρ.1.le]
          simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, abs_le]
          exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
            fun h ↦ ⟨by linarith, by linarith⟩⟩
        have hv : (unitCubeUnif 2) (Metric.closedBall z ρ) ≤ ENNReal.ofReal ((2 * ρ) ^ 2) := by
          rw [unitCubeUnif_def]
          refine (Measure.restrict_apply_le _ _).trans_eq ?_
          rw [hbox, volume_pi, Measure.pi_pi]
          have ht : ∀ i : Fin 2, (volume : Measure ℝ) (Set.Icc (z i - ρ) (z i + ρ)) =
              ENNReal.ofReal (2 * ρ) := fun _ ↦ by rw [Real.volume_Icc]; congr 1; ring
          simp_rw [ht]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (mul_nonneg zero_le_two hρ.1.le)]
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
          (ENNReal.toReal_ofReal (sq_nonneg _))
    have hub_all : ((shiftUnif2 disconnCornerL).real (Metric.closedBall x ρ) +
        (shiftUnif2 disconnCornerB).real (Metric.closedBall x ρ) +
        (shiftUnif2 disconnCornerR).real (Metric.closedBall x ρ)) / 3 ≤ 4 * (2 * ρ) ^ 2 := by
      rw [hshift_ball disconnCornerL, hshift_ball disconnCornerB, hshift_ball disconnCornerR]
      linarith [hub (x - disconnCornerL), hub (x - disconnCornerB), hub (x - disconnCornerR),
        sq_nonneg (2 * ρ)]
    refine ⟨?_, hub_all⟩
    rcases hx_AR_AL with hxL | hxR
    · have hlo := (unitCubeUnif_real_closedBall_bounds hxL hρ).1
      rw [← hshift_ball disconnCornerL x ρ] at hlo
      linarith [measureReal_nonneg (μ := shiftUnif2 disconnCornerB) (s := Metric.closedBall x ρ),
        measureReal_nonneg (μ := shiftUnif2 disconnCornerR) (s := Metric.closedBall x ρ),
        sq_nonneg ρ]
    · have hlo := (unitCubeUnif_real_closedBall_bounds hxR hρ).1
      rw [← hshift_ball disconnCornerR x ρ] at hlo
      linarith [measureReal_nonneg (μ := shiftUnif2 disconnCornerL) (s := Metric.closedBall x ρ),
        measureReal_nonneg (μ := shiftUnif2 disconnCornerB) (s := Metric.closedBall x ρ),
        sq_nonneg ρ]
  · intro x hx ρ hρ
    rcases support_disconnMarginal_subset hx.2 with (hxL | hxB) | hxR
    · obtain ⟨⟨hx00, hx01⟩, ⟨hx10, hx11⟩⟩ := mem_disconnAL_coords hxL
      let w : Fin 2 → ℝ := fun i ↦ if i = 0 then min 1 (x 0 + ρ) else min 7 (x 1 + ρ)
      have hw_AL : w ∈ disconnAL := by
        refine mem_unitCube_iff.mpr fun i ↦ ?_
        fin_cases i
        · dsimp [w, disconnCornerL]
          have hw0_ge : 0 ≤ min 1 (x 0 + ρ) := le_min zero_le_one (by linarith [hρ.1])
          exact ⟨by linarith, by linarith [min_le_left 1 (x 0 + ρ)]⟩
        · dsimp [w, disconnCornerL]
          have hw1_ge : 6 ≤ min 7 (x 1 + ρ) := le_min (by norm_num) (by linarith [hρ.1])
          exact ⟨by linarith, by linarith [min_le_left 7 (x 1 + ρ)]⟩
      refine ⟨w, ?_, ?_⟩
      · rw [← supClosedBall_def, mem_supClosedBall_iff hρ.1.le]; intro i
        fin_cases i
        · change |min 1 (x 0 + ρ) - x 0| ≤ ρ; rw [abs_le]
          rcases le_total 1 (x 0 + ρ) with h1 | h1
          · rw [min_eq_left h1]; exact ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
          · rw [min_eq_right h1]; exact ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
        · change |min 7 (x 1 + ρ) - x 1| ≤ ρ; rw [abs_le]
          rcases le_total 7 (x 1 + ρ) with h1 | h1
          · rw [min_eq_left h1]; exact ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
          · rw [min_eq_right h1]; exact ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
      · rw [mem_superLevelSet_iff, hreg, disconnRegFun_of_mem_AL hw_AL, Real.rpow_one]
        have hw0 : ρ ≤ w 0 := le_min hρ.2 (by linarith)
        have hw1 : 6 ≤ w 1 := le_min (by norm_num) (by linarith [hρ.1])
        linarith
    · exfalso
      have hsup : 0 ≤ disconnRegFun x := hreg ▸ mem_superLevelSet_iff.mp hx.1
      linarith [disconnRegFun_of_mem_BP hxB]
    · refine ⟨x, Metric.mem_closedBall_self hρ.1.le, ?_⟩
      rw [mem_superLevelSet_iff, hreg, disconnRegFun_of_mem_AR hxR, Real.rpow_one]; linarith [hρ.2]

private lemma exists_nat_disconnRate_le_one_twelfth (C : ℝ) :
    ∃ n : ℕ, 96 ≤ n ∧
      min n ⌈(n : ℝ) * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2⌉₊ = n ∧
      min 1 (C *
        (((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
            logPlus ((n : ℝ) * logPlus (n : ℝ) / min (1 / 1000) (1 / 4))) ^
          (1 / (2 * (1 : ℝ) + 2)) +
          (logPlus ((n : ℝ) / (1 / 4)) / (n : ℝ)) ^ (1 / (2 : ℝ)))) ≤ 1 / 12 ∧
      min 1 (4 * C *
        (((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
            logPlus ((n : ℝ) * (1 : ℝ) ^ 2 * logPlus (n : ℝ) / ((1 : ℝ) ^ 2 * (1 / 1000)))) ^
          (1 / (2 * (1 : ℝ) + 2)) +
          (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (2 : ℝ)))) ≤ 1 / 12 := by
  let C_abs : ℝ := max 1 (4 * |C|)
  have hC_abs_pos : 0 < C_abs := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ε : ℝ := min ((1 / (24 * C_abs)) ^ 4) ((1 / (24 * C_abs)) ^ 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let n : ℕ := max 96 (⌈(32 / ε) ^ 2⌉₊ + 1)
  have hn_ge96 : 96 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm₀_eq : min n ⌈(n : ℝ) * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2⌉₊ = n := by
    rw [show (n : ℝ) * (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = (n : ℝ) by ring, Nat.ceil_natCast, min_self]
  have hsmall : ∀ {c : ℝ}, 1 ≤ c → c ≤ 4000 →
      logPlus (c * (n : ℝ) * logPlus (n : ℝ)) / (n : ℝ) < ε ∧
        logPlus (c * (n : ℝ)) / (n : ℝ) < ε := fun {c} hc1 hc_hi ↦ by
    have hn_gt_sq : (32 / ε) ^ 2 < (n : ℝ) := by
      have h1 : ⌈(32 / ε) ^ 2⌉₊ + 1 ≤ n := le_max_right _ _
      have h2 : (32 / ε) ^ 2 ≤ (⌈(32 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(32 / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hsqrt_gt : 32 / ε < Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 32 / ε)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by positivity) hn_gt_sq)
    have h32_lt : 32 / Real.sqrt (n : ℝ) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have hm := (div_lt_iff₀ hε_pos).mp hsqrt_gt
      linarith
    have hlog4 : ∀ {x : ℝ}, 1 ≤ x → logPlus x ≤ 4 * Real.sqrt (Real.sqrt x) := fun {x} hx1 ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      let q : ℝ := Real.sqrt (Real.sqrt x)
      have hq_ge1 : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1)
      rcases le_or_gt x (Real.exp 1) with hxe | hxe
      · rw [logPlus_of_le_exp_one hxe]; linarith
      · rw [logPlus_of_exp_one_le hxe.le]
        have hq4 : q ^ 4 = x := by
          dsimp [q]
          calc Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
            _ = x := by rw [Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx_pos.le]
        change Real.log x ≤ 4 * q
        rw [← hq4, Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq_ge1)]
    have hln_le_n : logPlus (n : ℝ) ≤ (n : ℝ) := by
      have hn96_r : (96 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge96
      have he : Real.exp 1 ≤ (n : ℝ) :=
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 96)).trans hn96_r
      rw [logPlus_of_exp_one_le he]; linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hX_ge1 : 1 ≤ c * (n : ℝ) * logPlus (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hc1 (by exact_mod_cast hn1)) (one_le_logPlus _)
    have hX_le : c * (n : ℝ) * logPlus (n : ℝ) ≤ (64 * (n : ℝ)) ^ 2 := by
      calc c * (n : ℝ) * logPlus (n : ℝ) ≤ 4000 * (n : ℝ) * (n : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_hi hn_pos.le) hln_le_n
            (logPlus_pos _).le (by positivity)
        _ ≤ (64 * (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hqq_le : Real.sqrt (Real.sqrt (c * (n : ℝ) * logPlus (n : ℝ))) ≤
        8 * Real.sqrt (n : ℝ) := by
      have h1 : Real.sqrt (c * (n : ℝ) * logPlus (n : ℝ)) ≤ 64 * (n : ℝ) :=
        (Real.sqrt_le_sqrt hX_le).trans_eq (Real.sqrt_sq (by positivity))
      exact (Real.sqrt_le_sqrt h1).trans_eq (by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
          show Real.sqrt 64 = 8 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; norm_num])
    have hb1 : logPlus (c * (n : ℝ) * logPlus (n : ℝ)) / (n : ℝ) < ε := by
      have hnum : logPlus (c * (n : ℝ) * logPlus (n : ℝ)) ≤ 32 * Real.sqrt (n : ℝ) :=
        (hlog4 hX_ge1).trans (by linarith)
      refine ((div_le_div_of_nonneg_right hnum hn_pos.le).trans_eq ?_).trans_lt h32_lt
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc 32 * Real.sqrt (n : ℝ) / (n : ℝ)
          = 32 * Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) ^ 2) := by rw [Real.sq_sqrt hn_pos.le]
        _ = 32 / Real.sqrt (n : ℝ) := by field_simp [hsn_ne]
    refine ⟨hb1, (div_le_div_of_nonneg_right
      (monotone_logPlus (le_mul_of_one_le_right (by positivity) (one_le_logPlus _)))
      hn_pos.le).trans_lt hb1⟩
  have h1000 := hsmall (c := 1000) (by norm_num) (by norm_num)
  have h4 := hsmall (c := 4) (by norm_num) (by norm_num)
  have h1 := hsmall (c := 1) le_rfl (by norm_num)
  have hε_rpow4 : ∀ {u : ℝ}, 0 ≤ u → u ≤ ε → u ^ (1 / (4 : ℝ)) ≤ 1 / (24 * C_abs) :=
    fun {u} hu hle ↦ by
      refine (Real.rpow_le_rpow hu (hle.trans (min_le_left _ _)) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hε_rpow2 : ∀ {u : ℝ}, 0 ≤ u → u ≤ ε → u ^ (1 / (2 : ℝ)) ≤ 1 / (24 * C_abs) :=
    fun {u} hu hle ↦ by
      refine (Real.rpow_le_rpow hu (hle.trans (min_le_right _ _)) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨n, hn_ge96, hm₀_eq, min_le_of_right_le ?_, min_le_of_right_le ?_⟩
  · have ht1 : ((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
        logPlus ((n : ℝ) * logPlus (n : ℝ) / min (1 / 1000) (1 / 4))) ^
        (1 / (2 * (1 : ℝ) + 2)) ≤ 1 / (24 * C_abs) := by
      rw [min_eq_left (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 4),
        show (n : ℝ) * logPlus (n : ℝ) / (1 / 1000) = 1000 * (n : ℝ) * logPlus (n : ℝ) by ring,
        show (1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus (1000 * (n : ℝ) * logPlus (n : ℝ)) =
          logPlus (1000 * (n : ℝ) * logPlus (n : ℝ)) / (n : ℝ) by ring,
        show (2 : ℝ) * 1 + 2 = 4 by norm_num]
      exact hε_rpow4 (div_nonneg (logPlus_pos _).le hn_pos.le) h1000.1.le
    have ht2 : (logPlus ((n : ℝ) / (1 / 4)) / (n : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1 / (24 * C_abs) := by
      rw [show (n : ℝ) / (1 / 4 : ℝ) = 4 * (n : ℝ) by ring]
      exact hε_rpow2 (div_nonneg (logPlus_pos _).le hn_pos.le) h4.2.le
    have hC_le : C ≤ C_abs :=
      (le_abs_self C).trans ((by linarith [abs_nonneg C] : |C| ≤ 4 * |C|).trans (le_max_right _ _))
    have hsum_nn : 0 ≤ ((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus ((n : ℝ) * logPlus (n : ℝ) / min (1 / 1000) (1 / 4))) ^
          (1 / (2 * (1 : ℝ) + 2)) + (logPlus ((n : ℝ) / (1 / 4)) / (n : ℝ)) ^ (1 / (2 : ℝ)) :=
      add_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (logPlus_pos _).le) _)
        (Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hn_pos.le) _)
    calc C * (((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus ((n : ℝ) * logPlus (n : ℝ) / min (1 / 1000) (1 / 4))) ^
          (1 / (2 * (1 : ℝ) + 2)) + (logPlus ((n : ℝ) / (1 / 4)) / (n : ℝ)) ^ (1 / (2 : ℝ)))
        ≤ C_abs * (1 / (24 * C_abs) + 1 / (24 * C_abs)) :=
          mul_le_mul hC_le (add_le_add ht1 ht2) hsum_nn hC_abs_pos.le
      _ = 1 / 12 := by field_simp [hC_abs_pos.ne']; ring
  · have ht1 : ((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
        logPlus ((n : ℝ) * (1 : ℝ) ^ 2 * logPlus (n : ℝ) / ((1 : ℝ) ^ 2 * (1 / 1000)))) ^
        (1 / (2 * (1 : ℝ) + 2)) ≤ 1 / (24 * C_abs) := by
      rw [show (n : ℝ) * (1 : ℝ) ^ 2 * logPlus (n : ℝ) / ((1 : ℝ) ^ 2 * (1 / 1000)) =
          1000 * (n : ℝ) * logPlus (n : ℝ) by ring,
        show (1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus (1000 * (n : ℝ) * logPlus (n : ℝ)) =
          logPlus (1000 * (n : ℝ) * logPlus (n : ℝ)) / (n : ℝ) by ring,
        show (2 : ℝ) * 1 + 2 = 4 by norm_num]
      exact hε_rpow4 (div_nonneg (logPlus_pos _).le hn_pos.le) h1000.1.le
    have ht2 : (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1 / (24 * C_abs) := by
      have h1' : logPlus (n : ℝ) / (n : ℝ) ≤ ε := by simpa only [one_mul] using h1.2.le
      exact hε_rpow2 (div_nonneg (logPlus_pos _).le hn_pos.le) h1'
    have h4C_le : 4 * C ≤ C_abs :=
      (by linarith [le_abs_self C] : 4 * C ≤ 4 * |C|).trans (le_max_right _ _)
    have hsum_nn : 0 ≤ ((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus ((n : ℝ) * (1 : ℝ) ^ 2 * logPlus (n : ℝ) / ((1 : ℝ) ^ 2 * (1 / 1000)))) ^
          (1 / (2 * (1 : ℝ) + 2)) + (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (2 : ℝ)) :=
      add_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (logPlus_pos _).le) _)
        (Real.rpow_nonneg (div_nonneg (logPlus_pos _).le hn_pos.le) _)
    calc 4 * C * (((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
          logPlus ((n : ℝ) * (1 : ℝ) ^ 2 * logPlus (n : ℝ) / ((1 : ℝ) ^ 2 * (1 / 1000)))) ^
          (1 / (2 * (1 : ℝ) + 2)) + (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (2 : ℝ)))
        ≤ C_abs * (1 / (24 * C_abs) + 1 / (24 * C_abs)) :=
          mul_le_mul h4C_le (add_le_add ht1 ht2) hsum_nn hC_abs_pos.le
      _ = 1 / 12 := by field_simp [hC_abs_pos.ne']; ring

private lemma exists_disconnGoodCovariates {n : ℕ} (hn_ge96 : 96 ≤ n) :
    ∃ Ω₀ : Set (Fin n → (Fin 2 → ℝ)),
      MeasurableSet Ω₀ ∧
      (7 / 8 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ disconnMarginal).real Ω₀ ∧
      ∀ X ∈ Ω₀,
        (∀ i : Fin n, X i ∈ disconnAL ∨ X i ∈ disconnBP ∨ X i ∈ disconnAR) ∧
        (∀ {a b : Fin n}, a ≠ b → X a ≠ X b) ∧
        (n : ℝ) / 6 ≤ ∑ i : Fin n, disconnBP.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i) ∧
        (∃ i : Fin n, X i ∈ disconnAR) := by
  classical
  have hprob : IsJointProbLaw disconnLaw := (mem_classMon_iff.mp disconnLaw_mem_classes.2.1.1).1
  let μX : Measure (Fin n → (Fin 2 → ℝ)) := Measure.pi fun _ : Fin n ↦ disconnMarginal
  let Ω_supp : Set (Fin n → (Fin 2 → ℝ)) :=
    Set.pi Set.univ fun _ : Fin n ↦ (disconnAL ∪ disconnBP ∪ disconnAR)
  have hU_closed : IsClosed (disconnAL ∪ disconnBP ∪ disconnAR) :=
    ((isClosed_shiftCube2 disconnCornerL).union (isClosed_shiftCube2 disconnCornerB)).union
      (isClosed_shiftCube2 disconnCornerR)
  have hΩ_supp_meas : MeasurableSet Ω_supp :=
    MeasurableSet.univ_pi fun _ ↦ hU_closed.measurableSet
  have hΩ_supp_bad : μX.real Ω_suppᶜ = 0 := by
    have hμU : disconnMarginal (disconnAL ∪ disconnBP ∪ disconnAR) = 1 :=
      (prob_compl_eq_zero_iff hU_closed.measurableSet).mp
        (measure_mono_null (Set.compl_subset_compl.mpr support_disconnMarginal_subset)
          disconnMarginal.measure_compl_support)
    have hpi : μX Ω_supp = 1 := by rw [Measure.pi_pi]; simp [hμU]
    rw [Measure.real, (prob_compl_eq_zero_iff hΩ_supp_meas).mpr hpi, ENNReal.toReal_zero]
  let Ω_inj : Set (Fin n → (Fin 2 → ℝ)) := {X | ∀ a b : Fin n, a ≠ b → X a 0 ≠ X b 0}
  have hΩ_inj_eq : Ω_inj = ⋂ a : Fin n, ⋂ b : Fin n,
      if a ≠ b then {X : Fin n → (Fin 2 → ℝ) | X a 0 ≠ X b 0} else Set.univ := by
    ext X; simp only [Ω_inj, Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall₂_congr fun a b ↦ ⟨fun h ↦ by by_cases hab : a ≠ b <;> simp [hab, h],
      fun h hab ↦ by simpa [hab] using h⟩
  have hΩ_inj_meas : MeasurableSet Ω_inj := by
    rw [hΩ_inj_eq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    split_ifs with hab
    · exact (isClosed_eq ((continuous_apply 0).comp (continuous_apply a))
        ((continuous_apply 0).comp (continuous_apply b))).isOpen_compl.measurableSet
    · exact MeasurableSet.univ
  have hΩ_inj_bad : μX.real Ω_injᶜ = 0 := by
    have hμ_slice : ∀ t : ℝ, disconnMarginal {x : Fin 2 → ℝ | x 0 = t} = 0 := fun t ↦ by
      have hm_sl : MeasurableSet {x : Fin 2 → ℝ | x 0 = t} :=
        (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
      have hsh0 : ∀ c : Fin 2 → ℝ, shiftUnif2 c {x : Fin 2 → ℝ | x 0 = t} = 0 := fun c ↦ by
        have hm_add : Measurable fun x : Fin 2 → ℝ ↦ x + c := measurable_id.add measurable_const
        rw [shiftUnif2, Measure.map_apply hm_add hm_sl, unitCubeUnif_def]
        have hsub : (fun x : Fin 2 → ℝ ↦ x + c) ⁻¹' {x : Fin 2 → ℝ | x 0 = t} ⊆
            Set.pi Set.univ fun i : Fin 2 ↦ if i = 0 then {t - c 0} else Set.univ := by
          intro z hz i; fin_cases i
          · simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply] at hz
            simp [show z 0 = t - c 0 by linarith]
          · simp
        refine measure_mono_null hsub
          (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq ?_))
        rw [volume_pi, Measure.pi_pi]
        simp [Fin.prod_univ_two]
      simp [disconnMarginal, hsh0 disconnCornerL, hsh0 disconnCornerB, hsh0 disconnCornerR]
    have hpair0 : ∀ a b : Fin n, a ≠ b → μX {X : Fin n → (Fin 2 → ℝ) | X a 0 = X b 0} = 0 :=
      fun a b hab ↦ by
        let fa : (Fin n → (Fin 2 → ℝ)) → ℝ := (· 0) ∘ Function.eval a
        let fb : (Fin n → (Fin 2 → ℝ)) → ℝ := (· 0) ∘ Function.eval b
        have hfa_m : Measurable fa := (measurable_pi_apply 0).comp (measurable_pi_apply a)
        have hfb_m : Measurable fb := (measurable_pi_apply 0).comp (measurable_pi_apply b)
        have hind : fa ⟂ᵢ[μX] fb :=
          (iIndepFun_pi fun _ : Fin n ↦ (measurable_pi_apply 0).aemeasurable).indepFun hab
        have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map hfa_m.aemeasurable
          hfb_m.aemeasurable).mp hind
        have hdiag_m : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          (isClosed_eq continuous_fst continuous_snd).measurableSet
        have hpre : {X : Fin n → (Fin 2 → ℝ) | X a 0 = X b 0} =
            (fun X ↦ (fa X, fb X)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
        have hmap_b : ∀ t : ℝ, (μX.map fb) {t} = 0 := fun t ↦ by
          have hmp := (measurePreserving_eval (fun _ : Fin n ↦ disconnMarginal) b).map_eq
          have hcomp : μX.map fb = disconnMarginal.map (· 0) := by
            rw [show fb = (· 0) ∘ Function.eval b from rfl,
              ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply b), hmp]
          rw [hcomp, Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton t)]
          exact hμ_slice t
        have : IsProbabilityMeasure (μX.map fa) :=
          ⟨by rw [Measure.map_apply hfa_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have : IsProbabilityMeasure (μX.map fb) :=
          ⟨by rw [Measure.map_apply hfb_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        rw [hpre, ← Measure.map_apply (hfa_m.prodMk hfb_m) hdiag_m, hmap_eq,
          Measure.prod_apply hdiag_m]
        simp [hmap_b]
    have hc_sub : Ω_injᶜ ⊆ ⋃ a : Fin n, ⋃ b : Fin n,
        if a ≠ b then {X : Fin n → (Fin 2 → ℝ) | X a 0 = X b 0} else ∅ := by
      intro X hX; rw [Set.mem_compl_iff] at hX
      change ¬∀ a b : Fin n, a ≠ b → X a 0 ≠ X b 0 at hX; push Not at hX
      obtain ⟨a, b, hab, heq⟩ := hX
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, by simp [hab, heq]⟩⟩
    have hnull : μX Ω_injᶜ = 0 := measure_mono_null hc_sub
      (measure_iUnion_null_iff.mpr fun a ↦ measure_iUnion_null_iff.mpr fun b ↦ by
        by_cases hab : a ≠ b
        · simpa [hab] using hpair0 a b hab
        · simp [hab])
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  let E_B_bad : Set (Fin n → (Fin 2 → ℝ)) :=
    {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
      disconnBP.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i)) < (n : ℝ) * (1 / 3) / 2}
  let E_R_bad : Set (Fin n → (Fin 2 → ℝ)) :=
    {X | (∑ i ∈ (Finset.univ : Finset (Fin n)),
      disconnAR.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i)) < (n : ℝ) * (1 / 3) / 2}
  have hEB_meas : MeasurableSet E_B_bad := measurableSet_lt
    (Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator (isClosed_shiftCube2 disconnCornerB).measurableSet).comp
        (measurable_pi_apply i))
    measurable_const
  have hER_meas : MeasurableSet E_R_bad := measurableSet_lt
    (Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator (isClosed_shiftCube2 disconnCornerR).measurableSet).comp
        (measurable_pi_apply i))
    measurable_const
  have hexp_n24 : Real.exp (-(n : ℝ) * (1 / 3) / 8) ≤ 1 / 16 := by
    have hn96_r : (96 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge96
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two h2e 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (-(n : ℝ) * (1 / 3) / 8)
        ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by positivity) he4
  have hEB_bad : μX.real E_B_bad ≤ 1 / 16 := by
    have h := pi_marginal_count_lt_half_le_exp hprob (Finset.univ : Finset (Fin n))
      (isClosed_shiftCube2 disconnCornerB).measurableSet disconnMarginal_real_cube_ge.2.1
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans hexp_n24
  have hER_bad : μX.real E_R_bad ≤ 1 / 16 := by
    have h := pi_marginal_count_lt_half_le_exp hprob (Finset.univ : Finset (Fin n))
      (isClosed_shiftCube2 disconnCornerR).measurableSet disconnMarginal_real_cube_ge.2.2
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans hexp_n24
  let Ω₀ : Set (Fin n → (Fin 2 → ℝ)) := ((Ω_supp ∩ Ω_inj) ∩ E_B_badᶜ) ∩ E_R_badᶜ
  have hΩ₀_meas : MeasurableSet Ω₀ :=
    ((hΩ_supp_meas.inter hΩ_inj_meas).inter hEB_meas.compl).inter hER_meas.compl
  have hΩ₀_bad : μX.real Ω₀ᶜ ≤ 1 / 8 := by
    rw [show Ω₀ᶜ = ((Ω_suppᶜ ∪ Ω_injᶜ) ∪ E_B_bad) ∪ E_R_bad by simp [Ω₀, compl_compl]]
    have h1 := measureReal_union_le (μ := μX) (Ω_suppᶜ ∪ Ω_injᶜ ∪ E_B_bad) E_R_bad
    have h2 := measureReal_union_le (μ := μX) (Ω_suppᶜ ∪ Ω_injᶜ) E_B_bad
    have h3 := measureReal_union_le (μ := μX) Ω_suppᶜ Ω_injᶜ
    linarith
  have hΩ₀_ge : (7 / 8 : ℝ) ≤ μX.real Ω₀ := by
    have htot : μX.real Ω₀ᶜ = 1 - μX.real Ω₀ := probReal_compl_eq_one_sub hΩ₀_meas
    linarith
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_ge, ?_⟩
  rintro X ⟨⟨⟨hX_supp, hX_inj⟩, hX_EB⟩, hX_ER⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨fun i ↦ ?_, fun hab h ↦ hX_inj _ _ hab (congrFun h 0), ?_, ?_⟩
  · rcases hX_supp i (Set.mem_univ i) with (hL | hB) | hR
    · exact Or.inl hL
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr hR)
  · have hle : (n : ℝ) * (1 / 3) / 2 ≤
        ∑ i : Fin n, disconnBP.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i) :=
      not_lt.mp hX_EB
    linarith
  · have hle : (n : ℝ) * (1 / 3) / 2 ≤
        ∑ i : Fin n, disconnAR.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i) :=
      not_lt.mp hX_ER
    rw [sum_indicator_one_eq_card_filter] at hle
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
      exact_mod_cast (by linarith : (0 : ℝ) <
        ((Finset.univ.filter fun i : Fin n ↦ X i ∈ disconnAR).card : ℝ)))
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma disconn_pHat_gt_on_BP_and_minAR {n : ℕ} (hn_ge96 : 96 ≤ n)
    (X : Fin n → (Fin 2 → ℝ))
    (hX_tri : ∀ i : Fin n, X i ∈ disconnAL ∨ X i ∈ disconnBP ∨ X i ∈ disconnAR)
    (hX_ne : ∀ {a b : Fin n}, a ≠ b → X a ≠ X b)
    (hNB_ge : (n : ℝ) / 6 ≤ ∑ i : Fin n, disconnBP.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i)) :
    let 𝒟_X : Sample 2 n := fun i ↦ (X i, disconnRegFun (X i))
    (∀ i : Fin n, X i ∈ disconnBP → (1 / 1000 : ℝ) < pHat (X i) 1 0 𝒟_X) ∧
      (∀ w : Fin n, X w ∈ disconnAR → (∀ v : Fin n, X v ∈ disconnAR → ¬covLexLt X v w) →
        (1 / 1000 : ℝ) < pHat (X w) 1 0 𝒟_X) := by
  classical
  intro 𝒟_X
  have hcov_X : sampleCovariates 𝒟_X = X := sampleCovariates_mk X _
  let B_set : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ∈ disconnBP
  have hB_card_ge : (n : ℝ) / 6 ≤ (B_set.card : ℝ) := by
    rwa [sum_indicator_one_eq_card_filter] at hNB_ge
  refine ⟨fun i hiB ↦ ?_, fun w hwR hw_min ↦ ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨k, hk_Icc, hk_term⟩ := (pHat_le_iff (by norm_num : (1 / 1000 : ℝ) < 1)).mp hle
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_Icc
    have hms_ge := (pHatTerm_le_iff_issLILBoundary_le hk1 (by norm_num) (by norm_num)).mp hk_term
    have hlil_pos : 0 < issLILBoundary (1 / 1000) k :=
      issLILBoundary_pos (by norm_num) (by norm_num) hk1
    have hms_np : martingaleSum (X i) 1 0 𝒟_X k ≤ 0 := by
      rw [martingaleSum_def, hcov_X]
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hj_le : X j ≤ X i := mem_orderedLowerIndex.mp (List.mem_of_mem_take
        (List.mem_toFinset.mp hj))
      have hjB : X j ∈ disconnBP := by
        rcases hX_tri j with hjL | hjB | hjR
        · exfalso; linarith [(mem_disconnAL_coords hjL).2.1, (mem_disconnBP_coords hiB).2.2,
            hj_le 1]
        · exact hjB
        · exfalso; linarith [(mem_disconnAR_coords hjR).1.1, (mem_disconnBP_coords hiB).1.2,
            hj_le 0]
      change (disconnRegFun (X j) - 0) / 1 ≤ 0
      linarith [disconnRegFun_of_mem_BP hjB]
    linarith
  · have hlow_sub : ∀ j ∈ lowerIndices (X w) X,
        j = w ∨ X j ∈ disconnBP ∨ X j ∈ disconnAL := by
      intro j hj
      by_cases hjw : j = w
      · exact Or.inl hjw
      · rcases hX_tri j with hjL | hjB | hjR
        · exact Or.inr (Or.inr hjL)
        · exact Or.inr (Or.inl hjB)
        · exfalso
          exact hw_min j hjR
            ((covLexLt_def X j w).mpr (Or.inl ⟨mem_lowerIndices_iff.mp hj, hX_ne hjw⟩))
    have hball0 : lowerBallIndices (X w) 0 X = {w} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_lowerBallIndices_iff.mpr ⟨le_rfl, by simp⟩, fun j hj ↦ ?_⟩
      by_contra hjw
      have h0 := (mem_lowerBallIndices_iff.mp hj).2
      exact hX_ne hjw (sub_eq_zero.mp (norm_le_zero_iff.mp h0))
    have hball6 : lowerBallIndices (X w) 6 X = insert w B_set := by
      ext j; rw [mem_lowerBallIndices_iff, Finset.mem_insert]
      constructor
      · rintro ⟨hj_le, hj_norm⟩
        rcases hlow_sub j (mem_lowerIndices_iff.mpr hj_le) with rfl | hjB | hjL
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩)
        · exfalso
          have hc0 := abs_le.mp ((norm_le_pi_norm (X j - X w) 0).trans hj_norm)
          simp only [Pi.sub_apply] at hc0
          linarith [(mem_disconnAL_coords hjL).1.2, (mem_disconnAR_coords hwR).1.1]
      · rintro (rfl | hjB)
        · exact ⟨le_rfl, by simp⟩
        · have hjB' : X j ∈ disconnBP := (Finset.mem_filter.mp hjB).2
          have hcB := mem_disconnBP_coords hjB'
          have hcR := mem_disconnAR_coords hwR
          refine ⟨fun c ↦ ?_, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun c ↦ ?_⟩
          · fin_cases c
            · change X j 0 ≤ X w 0; linarith [hcB.1.2, hcR.1.1]
            · change X j 1 ≤ X w 1; linarith [hcB.2.2, hcR.2.1]
          · rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
            fin_cases c
            · change -6 ≤ X j 0 - X w 0 ∧ X j 0 - X w 0 ≤ 6
              exact ⟨by linarith [hcB.1.1, hcR.1.2], by linarith [hcB.1.2, hcR.1.1]⟩
            · change -6 ≤ X j 1 - X w 1 ∧ X j 1 - X w 1 ≤ 6
              exact ⟨by linarith [hcB.2.1, hcR.2.2], by linarith [hcB.2.2, hcR.2.1]⟩
    have hw_not_B : w ∉ B_set := fun hm ↦ by
      linarith [(mem_disconnBP_coords (Finset.mem_filter.mp hm).2).1.2,
        (mem_disconnAR_coords hwR).1.1]
    have hcard6 : (lowerBallIndices (X w) 6 X).card = 1 + B_set.card := by
      rw [hball6, Finset.card_insert_of_notMem hw_not_B, add_comm]
    by_contra hle; push Not at hle
    obtain ⟨k, hk_Icc, hk_term⟩ := (pHat_le_iff (by norm_num : (1 / 1000 : ℝ) < 1)).mp hle
    obtain ⟨hk1, hk_lc⟩ := Finset.mem_Icc.mp hk_Icc
    rw [hcov_X] at hk_lc
    have hms_ge := (pHatTerm_le_iff_issLILBoundary_le hk1 (by norm_num) (by norm_num)).mp hk_term
    let L_w := orderedLowerIndex (X w) X
    let T_k := (L_w.take k).toFinset
    have hTk_card : T_k.card = k := by
      rw [List.toFinset_card_of_nodup (nodup_orderedLowerIndex (X w) X).take,
        List.length_take_of_le (by rwa [length_orderedLowerIndex])]
    have hT1_eq : (L_w.take 1).toFinset = {w} := by
      have h := toFinset_take_orderedLowerIndex_eq_lowerBallIndices (X w) 0 X
      rwa [hball0, Finset.card_singleton] at h
    have hT6_eq : (L_w.take (1 + B_set.card)).toFinset = insert w B_set := by
      have h := toFinset_take_orderedLowerIndex_eq_lowerBallIndices (X w) 6 X
      rwa [hcard6, hball6] at h
    have htake_mono : ∀ {a b : ℕ}, a ≤ b → (L_w.take a).toFinset ⊆ (L_w.take b).toFinset :=
      fun hab z hz ↦ List.mem_toFinset.mpr
        (List.Sublist.subset (List.take_sublist_take_left hab) (List.mem_toFinset.mp hz))
    have hms_eq : martingaleSum (X w) 1 0 𝒟_X k = ∑ j ∈ T_k, disconnRegFun (X j) := by
      rw [martingaleSum_def, hcov_X]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (disconnRegFun (X j) - 0) / 1 = disconnRegFun (X j); ring
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
    · have hms_1 : martingaleSum (X w) 1 0 𝒟_X 1 = 2 := by
        rw [hms_eq]; dsimp [T_k]; rw [hT1_eq, Finset.sum_singleton, disconnRegFun_of_mem_AR hwR]
      have hlil_gt2 : 2 < issLILBoundary (1 / 1000) 1 := by
        rw [issLILBoundary_def, Nat.cast_one, one_mul, mul_one,
          show (5.2 : ℝ) / (1 / 1000) = 5200 by norm_num]
        have hll2 : -(1 / 2 : ℝ) ≤ Real.log (Real.log 2) := by
          have hl2 : (2 / 3 : ℝ) ≤ Real.log 2 :=
            (by norm_num : (2 / 3 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
          have h23 : -(1 / 2 : ℝ) ≤ Real.log (2 / 3 : ℝ) := by
            rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
          exact h23.trans (Real.log_le_log (by norm_num) hl2)
        have hl5200 : (8 : ℝ) ≤ Real.log 5200 := by
          have he8 : Real.exp 8 ≤ 5200 := by
            calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ (2.7182818286 : ℝ) ^ 8 :=
                  pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 8
              _ ≤ 5200 := by norm_num
          exact (Real.log_exp 8).symm.le.trans (Real.log_le_log (Real.exp_pos 8) he8)
        have hsq : (2 : ℝ) < (1.7 : ℝ) * Real.sqrt 4 := by
          rw [show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq zero_le_two]; norm_num]; norm_num
        exact hsq.trans_le (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
      linarith
    · have hlil_pos : 0 < issLILBoundary (1 / 1000) k :=
        issLILBoundary_pos (by norm_num) (by norm_num) hk1
      rcases le_or_gt k (1 + B_set.card) with hk_mid | hk_hi
      · have hw_Tk : w ∈ T_k :=
          htake_mono hk1 (hT1_eq.symm ▸ Finset.mem_singleton_self w)
        have hsub_B : T_k.erase w ⊆ B_set := fun j hj ↦ by
          obtain ⟨hjw, hjT⟩ := Finset.mem_erase.mp hj
          have hj6 := htake_mono hk_mid hjT; rw [hT6_eq] at hj6
          rcases Finset.mem_insert.mp hj6 with rfl | hjB
          · exact absurd rfl hjw
          · exact hjB
        have herase_card : 1 ≤ (T_k.erase w).card := by
          rw [Finset.card_erase_of_mem hw_Tk, hTk_card]; omega
        have hsum_neg : ∑ j ∈ T_k, disconnRegFun (X j) < 0 := by
          rw [← Finset.add_sum_erase _ _ hw_Tk, disconnRegFun_of_mem_AR hwR]
          have hle_er : ∑ j ∈ T_k.erase w, disconnRegFun (X j) ≤
              ∑ _j ∈ T_k.erase w, (-39 : ℝ) :=
            Finset.sum_le_sum fun j hj ↦
              disconnRegFun_of_mem_BP (Finset.mem_filter.mp (hsub_B hj)).2
          rw [Finset.sum_const, nsmul_eq_mul] at hle_er
          have hc1 : (1 : ℝ) ≤ ((T_k.erase w).card : ℝ) := by exact_mod_cast herase_card
          linarith
        linarith [hms_eq]
      · have hsub6 : insert w B_set ⊆ T_k := by
          rw [← hT6_eq]; exact htake_mono hk_hi.le
        have hrest_AL : ∀ j ∈ T_k \ insert w B_set, disconnRegFun (X j) ≤ 2 := fun j hj ↦ by
          obtain ⟨hjT, hj_not⟩ := Finset.mem_sdiff.mp hj
          have hj_low : j ∈ lowerIndices (X w) X :=
            mem_lowerIndices_iff.mpr (mem_orderedLowerIndex.mp
              (List.mem_of_mem_take (List.mem_toFinset.mp hjT)))
          rcases hlow_sub j hj_low with rfl | hjB | hjL
          · exact absurd (Finset.mem_insert_self _ B_set) hj_not
          · exact absurd
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩)) hj_not
          · rw [disconnRegFun_of_mem_AL hjL]
            obtain ⟨⟨_, hx01⟩, ⟨_, hx11⟩⟩ := mem_disconnAL_coords hjL; linarith
        have hsum_neg : ∑ j ∈ T_k, disconnRegFun (X j) < 0 := by
          rw [← Finset.sum_sdiff hsub6, Finset.sum_insert hw_not_B, disconnRegFun_of_mem_AR hwR]
          have hB_sum : ∑ j ∈ B_set, disconnRegFun (X j) ≤ (B_set.card : ℝ) * (-39) :=
            (Finset.sum_le_sum fun j hj ↦
              disconnRegFun_of_mem_BP (Finset.mem_filter.mp hj).2).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])
          have hrest_sum : ∑ j ∈ T_k \ insert w B_set, disconnRegFun (X j) ≤ 2 * (n : ℝ) := by
            calc ∑ j ∈ T_k \ insert w B_set, disconnRegFun (X j)
                ≤ ∑ _j ∈ T_k \ insert w B_set, (2 : ℝ) := Finset.sum_le_sum hrest_AL
              _ = ((T_k \ insert w B_set).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
                  zero_le_two
              _ = 2 * (n : ℝ) := by ring
          have hn96_r : (96 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge96
          linarith
        linarith [hms_eq]

private lemma disconn_regret_ge_one_third_of_good {n : ℕ} (hn_ge96 : 96 ≤ n)
    (X : Fin n → (Fin 2 → ℝ))
    (hX_tri : ∀ i : Fin n, X i ∈ disconnAL ∨ X i ∈ disconnBP ∨ X i ∈ disconnAR)
    (hX_ne : ∀ {a b : Fin n}, a ≠ b → X a ≠ X b)
    (hNB_ge : (n : ℝ) / 6 ≤ ∑ i : Fin n, disconnBP.indicator (1 : (Fin 2 → ℝ) → ℝ) (X i))
    (hR_ne : ∃ i : Fin n, X i ∈ disconnAR) :
    let 𝒟_X : Sample 2 n := fun i ↦ (X i, disconnRegFun (X i))
    (1 / 3 : ℝ) ≤ disconnLaw.marginal.real
      (superLevelSet 0 disconnLaw.regFun \
        issSelectionSet 1 0 (1 / 1000) (le_rfl : n ≤ n) 𝒟_X) := by
  classical
  intro 𝒟_X
  let R_set : Finset (Fin n) := Finset.univ.filter fun i ↦ X i ∈ disconnAR
  let M_right : Finset (Fin n) := R_set.filter fun w ↦ ∀ v ∈ R_set, ¬covLexLt X v w
  have hex_min_R : ∀ u ∈ R_set, u ∉ M_right → ∃ w ∈ M_right, covLexLt X w u :=
    fun u huR huM ↦ by
      let S_u : Finset (Fin n) := R_set.filter fun v ↦ v = u ∨ covLexLt X v u
      have hSu_ne : S_u.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huR, Or.inl rfl⟩⟩
      obtain ⟨w, hw_Su, hw_sink⟩ := (isDAG_inducedDAG X).exists_sink_in_finset hSu_ne
      obtain ⟨hwR, hwu⟩ := Finset.mem_filter.mp hw_Su
      have hwM : w ∈ M_right := by
        refine Finset.mem_filter.mpr ⟨hwR, fun v hvR hvw ↦ ?_⟩
        have hv_Su : v ∈ S_u := Finset.mem_filter.mpr ⟨hvR, Or.inr (by
          rcases hwu with rfl | hwu'
          · exact hvw
          · exact covLexLt_trans hvw hwu')⟩
        exact hw_sink v hv_Su
          (WeightedDigraph.mem_descendants_iff.mpr (ancestors_inducedDAG_iff_covLexLt.mpr hvw))
      rcases hwu with rfl | hlt
      · exact absurd hwM huM
      · exact ⟨w, hwM, hlt⟩
  let G := inducedWeightedDAG X
  let p_val : Fin n → ℝ := fun i ↦ pHat (X i) 1 0 𝒟_X
  have hbud_le_α : ∀ (R : Finset (Fin n)) (i : Fin n),
      rISSBudget (1 / 1000) G R i ≤ 1 / 1000 := fun R i ↦ by
    rw [rISSBudget_def]; dsimp only
    split_ifs with hc
    · have hle_c : (((insert i (G.unitSubgraph.descendants i)) ∩
          (G.unitSubgraph.leaves \ R)).card : ℝ) ≤
          ((G.unitSubgraph.leaves \ R).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hpos_L : (0 : ℝ) < ((G.unitSubgraph.leaves \ R).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hc.2)
      rw [div_le_iff₀ hpos_L]; linarith
    · norm_num
  have hp_both := disconn_pHat_gt_on_BP_and_minAR hn_ge96 X hX_tri hX_ne hNB_ge
  have hp_BP : ∀ i : Fin n, X i ∈ disconnBP → (1 / 1000 : ℝ) < p_val i := hp_both.1
  have hp_M : ∀ w ∈ M_right, (1 / 1000 : ℝ) < p_val w := fun w hwM ↦ by
    obtain ⟨hwR, hw_min⟩ := Finset.mem_filter.mp hwM
    exact hp_both.2 w (Finset.mem_filter.mp hwR).2
      fun v hvR ↦ hw_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR⟩)
  let S_keep : Finset (Fin n) :=
    (Finset.univ.filter fun i ↦ X i ∈ disconnAL ∪ disconnBP) ∪ M_right
  have hlex_AL_AR : ∀ {a b : Fin n}, X a ∈ disconnAL → X b ∈ disconnAR → covLexLt X a b :=
    fun {a b} haL hbR ↦ by
      have hcL := mem_disconnAL_coords haL
      have hcR := mem_disconnAR_coords hbR
      refine (covLexLt_def X a b).mpr (Or.inl ⟨fun c ↦ ?_, fun h ↦ ?_⟩)
      · fin_cases c
        · change X a 0 ≤ X b 0; linarith [hcL.1.2, hcR.1.1]
        · change X a 1 ≤ X b 1; linarith [hcL.2.2, hcR.2.1]
      · have h0 := congrFun h 0; linarith [hcL.1.2, hcR.1.1]
  have hpar_AL : ∀ i : Fin n, X i ∈ disconnAL →
      ∃ q ∈ S_keep, q ∈ G.unitSubgraph.parents i := fun i hiL ↦ by
    obtain ⟨w₀, hw₀R⟩ := hR_ne
    have hw₀_anc : w₀ ∈ (inducedDAG X).ancestors i :=
      ancestors_inducedDAG_iff_covLexLt.mpr (hlex_AL_AR hiL hw₀R)
    have hpar_ne : ((inducedDAG X).parents i).Nonempty := by
      rw [WeightedDigraph.mem_ancestors_iff_parent_or_exists] at hw₀_anc
      rcases hw₀_anc with hp | ⟨u, hu, _⟩
      · exact ⟨w₀, hp⟩
      · exact ⟨u, hu⟩
    have hcard1 := card_parents_inducedPolyforest_of_nonempty hpar_ne
    obtain ⟨q, hq_par⟩ := Finset.card_pos.mp (by omega : 0 < ((inducedPolyforest X).parents i).card)
    have hq_unit : q ∈ G.unitSubgraph.parents i := by
      rw [WeightedDigraph.mem_parents_iff] at hq_par ⊢
      rw [inducedPolyforest_edges] at hq_par
      rwa [unitSubgraph_inducedWeightedDAG_edges X]
    have hq_edge : (q, i) ∈ inducedEdges X :=
      inducedPolyforestEdges_subset_inducedEdges X
        (by rwa [WeightedDigraph.mem_parents_iff, inducedPolyforest_edges] at hq_par)
    obtain ⟨hiq_lex, hiq_cov⟩ := mem_inducedEdges_iff.mp hq_edge
    have hiq_le := covLexLt_le hiq_lex
    refine ⟨q, ?_, hq_unit⟩
    rcases hX_tri q with hqL | hqB | hqR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl hqL⟩)
    · exfalso; linarith [(mem_disconnAL_coords hiL).2.1, (mem_disconnBP_coords hqB).2.2, hiq_le 1]
    · refine Finset.mem_union_right _ ?_
      by_contra hq_notM
      obtain ⟨w, hwM, hwq⟩ := hex_min_R q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqR⟩) hq_notM
      have hwR : X w ∈ disconnAR := (Finset.mem_filter.mp (Finset.mem_filter.mp hwM).1).2
      exact hiq_cov w ⟨hlex_AL_AR hiL hwR, hwq⟩
  have hdisj_iter : ∀ t : ℕ, Disjoint ((rISSStep (1 / 1000) G p_val)^[t] ∅) S_keep := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', rISSStep_eq_union]; dsimp only
      let R_t := (rISSStep (1 / 1000) G p_val)^[t] ∅
      let I_step := Finset.univ.filter fun i ↦ p_val i ≤ rISSBudget (1 / 1000) G R_t i
      have hI_disj : Disjoint I_step S_keep := by
        refine Finset.disjoint_left.mpr fun i hi_step hi_keep ↦ ?_
        have hp_le_b : p_val i ≤ rISSBudget (1 / 1000) G R_t i := (Finset.mem_filter.mp hi_step).2
        rcases Finset.mem_union.mp hi_keep with hiLB | hiM
        · rcases (Finset.mem_filter.mp hiLB).2 with hiL | hiB
          · obtain ⟨q, hq_keep, hq_par⟩ := hpar_AL i hiL
            have hq_notR : q ∉ R_t := Finset.disjoint_right.mp ih hq_keep
            have hbud0 : rISSBudget (1 / 1000) G R_t i = 0 := by
              rw [rISSBudget_def]; dsimp only
              split_ifs with hc
              · exact False.elim (hq_notR ((Finset.mem_filter.mp hc.1).2.2 hq_par))
              · rfl
            linarith [pHat_pos (X i) 1 0 𝒟_X]
          · linarith [hp_BP i hiB, hbud_le_α R_t i]
        · linarith [hp_M i hiM, hbud_le_α R_t i]
      have hanc_disj : Disjoint (I_step.biUnion G.ancestors) S_keep := by
        refine Finset.disjoint_left.mpr fun v hv_anc hv_keep ↦ ?_
        obtain ⟨u, hu_step, huv⟩ := Finset.mem_biUnion.mp hv_anc
        have hu_not_keep : u ∉ S_keep := Finset.disjoint_left.mp hI_disj hu_step
        have huR : X u ∈ disconnAR := by
          rcases hX_tri u with huL | huB | huR
          · exact absurd (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl huL⟩)) hu_not_keep
          · exact absurd (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr huB⟩)) hu_not_keep
          · exact huR
        rw [inducedWeightedDAG_ancestors, ancestors_inducedDAG_iff_covLexLt] at huv
        have huv_le := covLexLt_le huv
        have hvR : X v ∈ disconnAR := by
          rcases hX_tri v with hvL | hvB | hvR
          · exfalso; linarith [(mem_disconnAR_coords huR).1.1, (mem_disconnAL_coords hvL).1.2,
              huv_le 0]
          · exfalso; linarith [(mem_disconnAR_coords huR).1.1, (mem_disconnBP_coords hvB).1.2,
              huv_le 0]
          · exact hvR
        rcases Finset.mem_union.mp hv_keep with hvLB | hvM
        · rcases (Finset.mem_filter.mp hvLB).2 with hvL | hvB
          · linarith [(mem_disconnAR_coords hvR).1.1, (mem_disconnAL_coords hvL).1.2]
          · linarith [(mem_disconnAR_coords hvR).1.1, (mem_disconnBP_coords hvB).1.2]
        · exact (Finset.mem_filter.mp hvM).2 u
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huR⟩) huv
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨ih, hI_disj⟩,
        hanc_disj⟩
  have hrISS_AR : ∀ i ∈ rISS (1 / 1000) G p_val, X i ∈ disconnAR := fun i hi ↦ by
    rw [rISS_def] at hi
    have hnot_keep : i ∉ S_keep := Finset.disjoint_left.mp (hdisj_iter n) hi
    rcases hX_tri i with hiL | hiB | hiR
    · exact absurd (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hiL⟩)) hnot_keep
    · exact absurd (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hiB⟩)) hnot_keep
    · exact hiR
  have hAL_miss : disconnAL ⊆ superLevelSet 0 disconnLaw.regFun \
      issSelectionSet 1 0 (1 / 1000) (le_rfl : n ≤ n) 𝒟_X := fun x hxL ↦ by
    refine ⟨mem_superLevelSet_iff.mpr ?_, fun hsel ↦ ?_⟩
    · rw [disconnLaw_mem_classes.1, disconnRegFun_of_mem_AL hxL]
      obtain ⟨⟨hx00, _⟩, ⟨hx10, _⟩⟩ := mem_disconnAL_coords hxL; linarith
    · obtain ⟨i, hi_rISS, hix⟩ := mem_issSelectionSet_iff.mp hsel
      have hcast : (fun j : Fin n ↦ (𝒟_X (Fin.castLE (le_rfl : n ≤ n) j)).1) = X := by
        ext j c; rfl
      have hi_rISS' : i ∈ rISS (1 / 1000) G p_val := by
        dsimp only [G, p_val]; rwa [hcast] at hi_rISS
      have hiR := hrISS_AR i hi_rISS'
      have hi0 : X i 0 ≤ x 0 := hix 0
      linarith [(mem_disconnAR_coords hiR).1.1, (mem_disconnAL_coords hxL).1.2]
  have hprob : IsJointProbLaw disconnLaw := (mem_classMon_iff.mp disconnLaw_mem_classes.2.1.1).1
  have : IsProbabilityMeasure disconnLaw.marginal := ((isJointProbLaw_def _).mp hprob).1
  exact disconnMarginal_real_cube_ge.1.trans
    (measureReal_mono hAL_miss (measure_ne_top disconnLaw.marginal _))

/-- Two-dimensional counterexample to Theorem 10 and Corollary 11 without order-connectedness of
`superLevelSet τ P.regFun ∩ P.marginal.support`: there exist `P ∈ classMon 2 1 ∩ classReg 2 0 1 1 4`
and `α = 1 / 1000` such that for every putative constant `C : ℝ`, there exists `n ≥ 1` (with
`m = m₀ = n`) violating both the high-probability tail bound at `δ = 1 / 4` and the `4 * C`
expectation bound. -/
theorem not_thm_powerBound_disconnected_support :
    ∃ P : CovariateResponseLaw 2,
      let σ : ℝ := 1
      let τ : ℝ := 0
      let γ : ℝ := 1
      let lam : ℝ := 1
      let θ : ℝ := 4
      let α : ℝ := 1 / 1000
      let δ : ℝ := 1 / 4
      P ∈ classMon 2 σ ∩ classReg 2 τ γ lam θ ∧
      ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        min n ⌈(n : ℝ) * lam ^ 2 / σ ^ 2⌉₊ = n ∧
        δ < (P.sampleMeasure n).real {𝒟 : Sample 2 n |
          min 1 (C *
            ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
                logPlus ((n : ℝ) * logPlus (n : ℝ) / min α δ)) ^ (1 / (2 * γ + 2)) +
              (logPlus ((n : ℝ) / δ) / (n : ℝ)) ^ (1 / (2 : ℝ)))) <
            P.marginal.real
              (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)} ∧
        min 1 (4 * C *
          ((σ ^ 2 / ((n : ℝ) * lam ^ 2) *
              logPlus ((n : ℝ) * lam ^ 2 * logPlus (n : ℝ) / (σ ^ 2 * α))) ^ (1 / (2 * γ + 2)) +
            (logPlus (n : ℝ) / (n : ℝ)) ^ (1 / (2 : ℝ)))) <
          ∫ 𝒟, P.marginal.real
              (superLevelSet τ P.regFun \ issSelectionSet σ τ α (le_rfl : n ≤ n) 𝒟)
              ∂(P.sampleMeasure n) := by
  classical
  obtain ⟨_, hP_classes, hdet⟩ := disconnLaw_mem_classes
  refine ⟨disconnLaw, ?_⟩; dsimp only
  refine ⟨hP_classes, fun C ↦ ?_⟩
  obtain ⟨n, hn_ge96, hm₀_eq, hrhs_tail_le, hrhs_exp_le⟩ := exists_nat_disconnRate_le_one_twelfth C
  have hn1 : 1 ≤ n := by omega
  have hprob : IsJointProbLaw disconnLaw := (mem_classMon_iff.mp hP_classes.1).1
  have : IsProbabilityMeasure (disconnLaw.sampleMeasure n) :=
    hprob.isProbabilityMeasure_sampleMeasure n
  let Z_reg : Sample 2 n → ℝ := fun 𝒟 ↦
    disconnLaw.marginal.real
      (superLevelSet 0 disconnLaw.regFun \ issSelectionSet 1 0 (1 / 1000) (le_rfl : n ≤ n) 𝒟)
  obtain ⟨hZ_meas, hZ_int⟩ := measurable_regret_of_isBorelSelectionRule
    (isBorelSelectionRule_issSelectionSet 1 0 (1 / 1000) le_rfl) hprob
    (measurableSet_superLevelSet_regFun disconnLaw 0)
  let E_good : Set (Sample 2 n) := {𝒟 : Sample 2 n | (1 / 3 : ℝ) ≤ Z_reg 𝒟}
  have hE_good_meas : MeasurableSet E_good := measurableSet_le measurable_const hZ_meas
  suffices h78 : (7 / 8 : ℝ) ≤ (disconnLaw.sampleMeasure n).real E_good by
    refine ⟨n, hn1, hm₀_eq, ?_, ?_⟩
    · have hsub : E_good ⊆ {𝒟 : Sample 2 n |
          min 1 (C *
            (((1 : ℝ) ^ 2 / ((n : ℝ) * (1 : ℝ) ^ 2) *
                logPlus ((n : ℝ) * logPlus (n : ℝ) / min (1 / 1000) (1 / 4))) ^
              (1 / (2 * (1 : ℝ) + 2)) +
              (logPlus ((n : ℝ) / (1 / 4)) / (n : ℝ)) ^ (1 / (2 : ℝ)))) < Z_reg 𝒟} :=
        fun 𝒟 h𝒟 ↦ lt_of_le_of_lt hrhs_tail_le (lt_of_lt_of_le (by norm_num) h𝒟)
      exact lt_of_lt_of_le (by norm_num)
        (h78.trans (measureReal_mono hsub (measure_ne_top (disconnLaw.sampleMeasure n) _)))
    · have hind_int : Integrable (E_good.indicator (fun _ : Sample 2 n ↦ (1 / 3 : ℝ)))
          (disconnLaw.sampleMeasure n) := (integrable_const _).indicator hE_good_meas
      have hint_ge : (7 / 24 : ℝ) ≤ ∫ 𝒟, Z_reg 𝒟 ∂(disconnLaw.sampleMeasure n) := by
        have hpt : ∀ 𝒟 : Sample 2 n,
            E_good.indicator (fun _ ↦ (1 / 3 : ℝ)) 𝒟 ≤ Z_reg 𝒟 := fun 𝒟 ↦ by
          by_cases h𝒟 : 𝒟 ∈ E_good
          · rw [Set.indicator_of_mem h𝒟]; exact h𝒟
          · rw [Set.indicator_of_notMem h𝒟]; exact measureReal_nonneg
        have hi := integral_mono hind_int hZ_int hpt
        rw [integral_indicator_const _ hE_good_meas, smul_eq_mul] at hi
        linarith
      exact lt_of_le_of_lt hrhs_exp_le (lt_of_lt_of_le (by norm_num) hint_ge)
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_ge, hΩ₀_spec⟩ := exists_disconnGoodCovariates hn_ge96
  let μX : Measure (Fin n → (Fin 2 → ℝ)) := Measure.pi fun _ : Fin n ↦ disconnMarginal
  have hgood_cond : ∀ X ∈ Ω₀, (disconnLaw.condSampleMeasure X).real E_good = 1 := fun X hX ↦ by
    obtain ⟨hX_tri, hX_ne, hNB_ge, hR_ne⟩ := hΩ₀_spec X hX
    exact hdet X hE_good_meas (disconn_regret_ge_one_third_of_good hn_ge96 X hX_tri hX_ne
      hNB_ge hR_ne)
  rw [hprob.sampleMeasure_real_apply_eq_integral hE_good_meas]
  have hmeas_c : Measurable fun X : Fin n → (Fin 2 → ℝ) ↦
      (disconnLaw.condSampleMeasure X).real E_good :=
    ((Measure.measurable_coe hE_good_meas).comp
      (hprob.measurable_condSampleMeasure n)).ennreal_toReal
  have hint_c : Integrable (fun X : Fin n → (Fin 2 → ℝ) ↦
      (disconnLaw.condSampleMeasure X).real E_good) μX :=
    Integrable.of_mem_Icc 0 1 hmeas_c.aemeasurable (Eventually.of_forall fun X ↦ by
      have : IsProbabilityMeasure (disconnLaw.condSampleMeasure X) :=
        hprob.isProbabilityMeasure_condSampleMeasure X
      exact ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
  have hint_ind : Integrable (Ω₀.indicator (1 : (Fin n → (Fin 2 → ℝ)) → ℝ)) μX :=
    (integrable_const (1 : ℝ)).indicator hΩ₀_meas
  have hpt : ∀ X : Fin n → (Fin 2 → ℝ),
      Ω₀.indicator (1 : (Fin n → (Fin 2 → ℝ)) → ℝ) X ≤
        (disconnLaw.condSampleMeasure X).real E_good := fun X ↦ by
    by_cases hX : X ∈ Ω₀
    · rw [Set.indicator_of_mem hX, Pi.one_apply, hgood_cond X hX]
    · rw [Set.indicator_of_notMem hX]; exact measureReal_nonneg
  calc (7 / 8 : ℝ) ≤ μX.real Ω₀ := hΩ₀_ge
    _ = ∫ X, Ω₀.indicator (1 : (Fin n → (Fin 2 → ℝ)) → ℝ) X ∂μX :=
        (integral_indicator_one hΩ₀_meas).symm
    _ ≤ ∫ X, (disconnLaw.condSampleMeasure X).real E_good ∂μX := integral_mono hint_ind hint_c hpt

end

end Papers.arxiv_2305_04852
