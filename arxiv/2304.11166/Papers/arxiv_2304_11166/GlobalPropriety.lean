module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Molinari, "A global accuracy
   characterisation of trust", arXiv:2304.11166 (v1), https://arxiv.org/abs/2304.11166. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11166.GlobalAccuracy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Global Strict Propriety, Integrability Equivalence, and Non-Vacuity Witnesses

This module proves that Konek's global inaccuracy score `globalInaccuracy μ` is strictly proper over
coherent previsions for every admissible global inaccuracy measure `μ`, shows that coordinatewise
`μ`-integrability is equivalent to integrability of `|X w|` on all type 1 and type 2 error sets, and
constructs explicit nondegenerate two-world witnesses for both `TotallyTrusts` and its negation.

## Main declarations

* `Papers.arxiv_2304_11166.isGloballyStrictlyProper_globalInaccuracy`: strict propriety of
  `globalInaccuracy μ` over coherent previsions for every admissible `μ`.
* `Papers.arxiv_2304_11166.integrable_coord_iff_globalInaccuracy_integrable`: equivalence between
  coordinatewise `μ`-integrability and integrability of `|X w|` on `typeOneErrorSet p w` and
  `typeTwoErrorSet p w` for all `p` and `w`.
* `Papers.arxiv_2304_11166.exists_nondegenerate_totallyTrusts_witness`: nondegenerate witness of a
  coherent agent, a non-constant coherent expert, and an admissible global inaccuracy measure
  satisfying `TotallyTrusts`.
* `Papers.arxiv_2304_11166.exists_nondegenerate_not_totallyTrusts_witness`: nondegenerate witness
  of a coherent agent and a non-constant coherent expert violating `TotallyTrusts`.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace Papers.arxiv_2304_11166

private lemma integrable_coherentPrevision {W : Type*} [Fintype W]
    {p : Prevision W} (hp : IsCoherentPrevision p)
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) :
    Integrable p μ := by
  classical
  rcases hp with ⟨μ_p, hμ_p⟩
  have heq : p = fun X : W → ℝ ↦ ∑ w : W, (μ_p w).toReal * X w := funext fun X ↦ hμ_p X
  rw [heq]
  induction (Finset.univ : Finset W) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hμ.2.2.2 a).const_mul (μ_p a).toReal).add ih

/-- For every admissible global inaccuracy measure `μ`, Konek's global inaccuracy score
`globalInaccuracy μ` is strictly proper over coherent previsions. -/
theorem isGloballyStrictlyProper_globalInaccuracy {W : Type*} [Fintype W]
    {μ : Measure (W → ℝ)} (hμ : IsGlobalInaccuracyMeasure μ) :
    IsGloballyStrictlyProper (globalInaccuracy μ) := by
  classical
  rw [isGloballyStrictlyProper_iff]
  intro p q hp hq
  let A : Set (W → ℝ) := {X : W → ℝ | 0 ≤ q X ∧ p X < 0}
  let B : Set (W → ℝ) := {X : W → ℝ | q X < 0 ∧ 0 ≤ p X}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const hq.continuous).measurableSet.inter
      (isOpen_lt hp.continuous continuous_const).measurableSet
  have hB_meas : MeasurableSet B :=
    (isOpen_lt hq.continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const hp.continuous).measurableSet
  have hS1 : {X : W → ℝ |
      p ((expertGeEvent (fun _ : W ↦ q) X 0).indicator 1) ≠ 0 ∧ X ∉ desirableSet p} = A := by
    ext X
    simp only [Set.mem_ofPred_eq, mem_desirableSet, not_le, A]
    by_cases hqX : 0 ≤ q X
    · have hev : expertGeEvent (fun _ : W ↦ q) X 0 = Set.univ := by
        ext w; simp [hqX]
      simp [hev, hp.apply_one, hqX]
    · have hev : expertGeEvent (fun _ : W ↦ q) X 0 = ∅ := by
        ext w; simp [hqX]
      simp [hev, hp.apply_const 0, hqX]
  have hS2 : {X : W → ℝ |
      p ((expertLtEvent (fun _ : W ↦ q) X 0).indicator 1) ≠ 0 ∧ X ∈ desirableSet p} = B := by
    ext X
    simp only [Set.mem_ofPred_eq, mem_desirableSet, B]
    by_cases hqX : q X < 0
    · have hev : expertLtEvent (fun _ : W ↦ q) X 0 = Set.univ := by
        ext w; simp [hqX]
      simp [hev, hp.apply_one, hqX]
    · have hev : expertLtEvent (fun _ : W ↦ q) X 0 = ∅ := by
        ext w; simp [hqX]
      simp [hev, hp.apply_const 0, hqX]
  have hdiff : p (fun w ↦ globalInaccuracy μ q w) - p (fun w ↦ globalInaccuracy μ p w) =
      (∫ X in A, (-p X) ∂μ) + ∫ X in B, p X ∂μ := by
    have hsub := expected_globalInaccuracy_diff_eq hp (fun _ ↦ hq) hμ
    rw [show (fun w ↦ globalInaccuracy μ q w - globalInaccuracy μ p w) =
        (fun w ↦ globalInaccuracy μ q w) - (fun w ↦ globalInaccuracy μ p w) from rfl,
      hp.map_sub] at hsub
    rw [hsub, hS1, hS2]
    have h1 : -(∫ X in A, p ((expertGeEvent (fun _ : W ↦ q) X 0).indicator X) ∂μ) =
        ∫ X in A, (-p X) ∂μ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hA_meas fun X hX ↦ ?_
      have hev : expertGeEvent (fun _ : W ↦ q) X 0 = Set.univ := by
        ext w; simp [hX.1]
      simp [hev]
    have h2 : ∫ X in B, p ((expertLtEvent (fun _ : W ↦ q) X 0).indicator X) ∂μ =
        ∫ X in B, p X ∂μ := by
      refine setIntegral_congr_fun hB_meas fun X hX ↦ ?_
      have hev : expertLtEvent (fun _ : W ↦ q) X 0 = Set.univ := by
        ext w; simp [hX.1]
      simp [hev]
    rw [h1, h2]
  have hA_nonneg : 0 ≤ ∫ X in A, (-p X) ∂μ :=
    setIntegral_nonneg hA_meas fun X hX ↦ by linarith [hX.2]
  have hB_nonneg : 0 ≤ ∫ X in B, p X ∂μ :=
    setIntegral_nonneg hB_meas fun X hX ↦ hX.2
  refine ⟨by linarith, ⟨?_, fun h ↦ by rw [h]⟩⟩
  intro heq
  by_contra hne
  have hex : ∃ Y : W → ℝ, p Y < q Y := by
    have hne' : ∃ Y : W → ℝ, p Y ≠ q Y := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨Y, hY⟩ := hne'
    rcases lt_or_gt_of_ne hY with hlt | hgt
    · exact ⟨Y, hlt⟩
    · refine ⟨-Y, ?_⟩
      rw [hp.map_neg, hq.map_neg]
      linarith
  obtain ⟨Y, hY⟩ := hex
  let X₀ : W → ℝ := Y - fun _ : W ↦ (p Y + q Y) / 2
  have hpX₀ : p X₀ < 0 := by
    simp only [X₀, hp.map_sub, hp.apply_const]
    linarith
  have hqX₀ : 0 < q X₀ := by
    simp only [X₀, hq.map_sub, hq.apply_const]
    linarith
  let U : Set (W → ℝ) := {X : W → ℝ | 0 < q X ∧ p X < 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hq.continuous).inter (isOpen_lt hp.continuous continuous_const)
  have hU_ne : U.Nonempty := ⟨X₀, hqX₀, hpX₀⟩
  have hU_sub : U ⊆ A := fun X hX ↦ ⟨hX.1.le, hX.2⟩
  have hU_pos : 0 < μ U := hμ.2.1 U hU_open hU_ne
  have hint_neg : Integrable (fun X : W → ℝ ↦ -p X) μ :=
    (integrable_coherentPrevision hp hμ).neg
  have hU_int_pos : 0 < ∫ X in U, (-p X) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hU_open.measurableSet fun X hX ↦ neg_nonneg.mpr hX.2.le)
      hint_neg.integrableOn]
    refine hU_pos.trans_le (measure_mono fun X hX ↦ ?_)
    exact ⟨by simp only [Function.mem_support, ne_eq]; linarith [hX.2], hX⟩
  have hU_le_A : ∫ X in U, (-p X) ∂μ ≤ ∫ X in A, (-p X) ∂μ :=
    setIntegral_mono_set hint_neg.integrableOn
      (ae_restrict_of_forall_mem hA_meas fun X hX ↦ neg_nonneg.mpr hX.2.le)
      (Filter.Eventually.of_forall hU_sub)
  linarith

/-- Coordinatewise `μ`-integrability holds for every world `w` if and only if `|X w|` is
`μ`-integrable on both the type 1 and type 2 error sets for every prevision `p` and world `w`. -/
theorem integrable_coord_iff_globalInaccuracy_integrable {W : Type*}
    (μ : Measure (W → ℝ)) :
    (∀ w : W, Integrable (fun X : W → ℝ ↦ X w) μ) ↔
      ∀ (p : Prevision W) (w : W),
        IntegrableOn (fun X : W → ℝ ↦ |X w|) (typeOneErrorSet p w) μ ∧
          IntegrableOn (fun X : W → ℝ ↦ |X w|) (typeTwoErrorSet p w) μ := by
  constructor
  · intro h p w
    exact ⟨(h w).abs.integrableOn, (h w).abs.integrableOn⟩
  · intro h w
    let p₁ : Prevision W := fun _ ↦ (1 : ℝ)
    let p₂ : Prevision W := fun _ ↦ (-1 : ℝ)
    have h1 : IntegrableOn (fun X : W → ℝ ↦ |X w|) {X : W → ℝ | X w < 0} μ := by
      have hset : typeOneErrorSet p₁ w = {X : W → ℝ | X w < 0} := by
        ext X
        simp [p₁]
      simpa only [hset] using (h p₁ w).1
    have h2 : IntegrableOn (fun X : W → ℝ ↦ |X w|) {X : W → ℝ | 0 ≤ X w} μ := by
      have hset : typeTwoErrorSet p₂ w = {X : W → ℝ | 0 ≤ X w} := by
        ext X
        simp [p₂]
      simpa only [hset] using (h p₂ w).2
    have hunion : {X : W → ℝ | X w < 0} ∪ {X : W → ℝ | 0 ≤ X w} = Set.univ := by
      ext X
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact lt_or_ge (X w) 0
    have habs : Integrable (fun X : W → ℝ ↦ |X w|) μ := by
      rw [← integrableOn_univ, ← hunion]
      exact h1.union h2
    have hmeas : AEStronglyMeasurable (fun X : W → ℝ ↦ X w) μ :=
      (measurable_pi_apply w).aestronglyMeasurable
    refine (integrable_norm_iff hmeas).mp ?_
    simpa only [Real.norm_eq_abs] using habs

/-- Explicit nondegenerate two-world witness exhibiting a coherent agent `π`, a non-constant
coherent expert `P`, and an admissible global inaccuracy measure `μ` such that `π` totally trusts
`P`. -/
theorem exists_nondegenerate_totallyTrusts_witness :
    ∃ (π : Prevision Bool) (P : Bool → Prevision Bool) (μ : Measure (Bool → ℝ)),
      IsCoherentPrevision π ∧ (∀ w, IsCoherentPrevision (P w)) ∧ P false ≠ P true ∧
        (∀ w : Bool, 0 < π (({w} : Set Bool).indicator 1)) ∧ TotallyTrusts π P ∧
          IsGlobalInaccuracyMeasure μ := by
  let π : Prevision Bool := fun Y ↦ (1 - (1 / 2 : ℝ)) * Y false + (1 / 2 : ℝ) * Y true
  let P : Bool → Prevision Bool := fun b Y ↦ Y b
  let μ : Measure (Bool → ℝ) := stdGaussianProductMeasure Bool
  have hπ : IsCoherentPrevision π :=
    (isCoherentPrevision_eval false).convex_combo (isCoherentPrevision_eval true)
      (by norm_num) (by norm_num)
  refine ⟨π, P, μ, hπ, fun w ↦ isCoherentPrevision_eval w, ?_, ?_, ?_,
    isGlobalInaccuracyMeasure_stdGaussianProduct Bool⟩
  · intro heq
    have hval := congrFun heq (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    simp [P] at hval
  · intro w
    cases w <;> norm_num [π]
  · intro X
    constructor
    · intro t ht
      have hpos : 0 < π ((expertGeEvent P X t).indicator 1) :=
        lt_of_le_of_ne
          (hπ.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) ht.symm
      rw [condPrevision_apply, le_div_iff₀ hpos, ← hπ.map_smul]
      refine hπ.monotone fun w ↦ ?_
      by_cases hw : w ∈ expertGeEvent P X t
      · simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hw, Pi.one_apply, mul_one]
        exact hw
      · simp [hw]
    · intro t ht
      have hpos : 0 < π ((expertLeEvent P X t).indicator 1) :=
        lt_of_le_of_ne
          (hπ.map_nonneg fun w ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w) ht.symm
      rw [condPrevision_apply, div_le_iff₀ hpos, ← hπ.map_smul]
      refine hπ.monotone fun w ↦ ?_
      by_cases hw : w ∈ expertLeEvent P X t
      · simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hw, Pi.one_apply, mul_one]
        exact hw
      · simp [hw]

/-- Explicit nondegenerate two-world witness exhibiting a coherent agent `π` and a non-constant
coherent expert `P` such that `π` does not totally trust `P`. -/
theorem exists_nondegenerate_not_totallyTrusts_witness :
    ∃ (π : Prevision Bool) (P : Bool → Prevision Bool),
      IsCoherentPrevision π ∧ (∀ w, IsCoherentPrevision (P w)) ∧ P false ≠ P true ∧
        (∀ w : Bool, 0 < π (({w} : Set Bool).indicator 1)) ∧ ¬ TotallyTrusts π P := by
  let π : Prevision Bool := fun Y ↦ (1 - (1 / 2 : ℝ)) * Y false + (1 / 2 : ℝ) * Y true
  let P : Bool → Prevision Bool := fun b Y ↦ Y (!b)
  have hπ : IsCoherentPrevision π :=
    (isCoherentPrevision_eval false).convex_combo (isCoherentPrevision_eval true)
      (by norm_num) (by norm_num)
  refine ⟨π, P, hπ, fun w ↦ isCoherentPrevision_eval (!w), ?_, ?_, ?_⟩
  · intro heq
    have hval := congrFun heq (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    simp [P] at hval
  · intro w
    cases w <;> norm_num [π]
  · intro hTT
    let X : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hev : expertGeEvent P X 0 = {false} := by
      ext w
      cases w <;> simp [P, X]
    have hdef : π ((expertGeEvent P X 0).indicator 1) ≠ 0 := by
      rw [hev]
      simp [π]
      norm_num
    have hcond : 0 ≤ condPrevision π (expertGeEvent P X 0) X := (hTT X).1 0 hdef
    rw [hev, condPrevision_apply] at hcond
    simp [π, X] at hcond
    linarith

end Papers.arxiv_2304_11166
