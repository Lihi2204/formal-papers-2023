module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.SymmetrizationEnvelope

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases

/-!
# Offset Empirical Symmetrization under Local Norms

This module formalizes Lemma `lem:offset_symmetrization` and its Appendix ghost-sample Rademacher
symmetrization proof for Puchkin and Zhivotovskiy (2023), *Exploring Local Norms in Exp-concave
Statistical Learning* (`arXiv:2302.10726v2`, COLT 2023), building on `SymmetrizationEnvelope` and
proved completely under `HasLocalNormCondition` using standard Lean axioms:

* `integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup`: ghost-sample desymmetrization,
  coordinate Rademacher swap, and sign-symmetry averaging bounding
  $\mathbb{E}[\Phi(\mathrm{excessRiskSymEnvelope}(S))]$ by
  $\mathbb{E}_S \mathbb{E}_\varepsilon[\Phi(4 \, \mathrm{offsetRademacherSup}(S, \varepsilon))]$
  for any convex monotone $\Phi : \mathbb{R} \to \mathbb{R}$.
* `integral_comp_excessRisk_le_offsetRademacherSup` and
  `integral_comp_excessRisk_le_offsetRademacherSup_of_measurable`: offset empirical Rademacher
  symmetrization for any almost surely ERM selector (both under direct
  `AEStronglyMeasurable (fun S ↦ populationRisk P f (wHat S))` and for Borel-measurable `wHat`).

## Main declarations

* `Papers.arxiv_2302_10726.integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup`: offset
  Rademacher symmetrization bound for `excessRiskSymEnvelope`.
* `Papers.arxiv_2302_10726.integral_comp_excessRisk_le_offsetRademacherSup`,
  `Papers.arxiv_2302_10726.integral_comp_excessRisk_le_offsetRademacherSup_of_measurable`:
  offset symmetrization bounds.

## Source correspondence

* `main.tex`:
  -  (lines 257–266) and
     (lines 745–782):
    `integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup`,
    `integral_comp_excessRisk_le_offsetRademacherSup`,
    `integral_comp_excessRisk_le_offsetRademacherSup_of_measurable`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### Offset Rademacher Symmetrization via Ghost Samples -/

section OffsetSymmetrization

variable {d n : ℕ} {𝒵 : Type*}

private def sampleCoordSwap (ε : Fin n → ℤˣ) (p : (Fin n → 𝒵) × (Fin n → 𝒵)) :
    (Fin n → 𝒵) × (Fin n → 𝒵) :=
  (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)

private theorem measurePreserving_sampleCoordSwap [MeasurableSpace 𝒵] (P : Measure 𝒵)
    [IsProbabilityMeasure P] (ε : Fin n → ℤˣ) :
    MeasurePreserving (sampleCoordSwap (𝒵 := 𝒵) ε)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow 𝒵 𝒵 (Fin n)
  let sw (i : Fin n) : 𝒵 × 𝒵 → 𝒵 × 𝒵 := if ε i = 1 then id else Prod.swap
  have mp_sw : ∀ i : Fin n, MeasurePreserving (sw i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : ε i = 1 <;> simp [sw, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow 𝒵 𝒵 (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e1 ∘ (fun (z : Fin n → 𝒵 × 𝒵) i ↦ sw i (z i)) ∘ e1.symm) = sampleCoordSwap ε := by
    ext p i <;> by_cases h : ε i = 1 <;>
      simp [e1, sw, sampleCoordSwap, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← heq]
  exact mp2.comp ((measurePreserving_pi _ _ mp_sw).comp mp2.symm)

private noncomputable def ghostDiffObj (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (S S' : Fin n → 𝒵) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (empiricalRisk f S' w - empiricalRisk f S' wStar) -
    (empiricalRisk f S w - empiricalRisk f S wStar) -
    ProbabilityTheory.empiricalExpectation S' (midpointDefect f wStar w) -
    ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)

private noncomputable def ghostDiffSup (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) : ℝ :=
  2 * sSup (ghostDiffObj f wStar p.1 p.2 '' W)

private noncomputable def signedMidpointSup (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (S : Fin n → 𝒵) (ε : Fin n → ℝ) : ℝ :=
  sSup ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
    ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) '' W)

private theorem ghostDiffObj_self (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (S S' : Fin n → 𝒵) :
    ghostDiffObj f wStar S S' wStar = 0 := by
  have hzero : midpointDefect f wStar wStar = (0 : 𝒵 → ℝ) := funext (midpointDefect_self f wStar)
  dsimp only [ghostDiffObj]; rw [hzero]; simp

private theorem integral_ghostDiffObj_eq [MeasurableSpace 𝒵] {P : Measure 𝒵}
    [IsProbabilityMeasure P] (hn : 1 ≤ n) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hf_int : ∀ w ∈ W, Integrable (fun z ↦ f w z) P)
    {wStar w : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (hw : w ∈ W) (S : Fin n → 𝒵) :
    (∫ S', ghostDiffObj f wStar S S' w ∂(Measure.pi fun _ : Fin n ↦ P)) =
      (ProbabilityTheory.populationRisk P f w - ProbabilityTheory.populationRisk P f wStar) -
        (empiricalRisk f S w - empiricalRisk f S wStar) -
        (∫ z, midpointDefect f wStar w z ∂P) -
        ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hint_emp {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ W) :
      Integrable (fun S' : Fin n → 𝒵 ↦ empiricalRisk f S' u) μ := by
    have heq : (fun S' : Fin n → 𝒵 ↦ empiricalRisk f S' u) =
        fun S' ↦ ProbabilityTheory.empiricalExpectation S' (fun z ↦ f u z) :=
      funext fun S' ↦ congr_fun (empiricalRisk_def f S') u
    rw [heq]
    exact ProbabilityTheory.integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) (hf_int u hu)
  have hint_mid : Integrable
      (fun S' : Fin n → 𝒵 ↦ ProbabilityTheory.empiricalExpectation S' (midpointDefect f wStar w))
      μ :=
    ProbabilityTheory.integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq)
      (integrable_midpointDefect hW hf_int hwStar hw)
  have h1 : Integrable (fun S' ↦ empiricalRisk f S' w - empiricalRisk f S' wStar) μ :=
    (hint_emp hw).sub (hint_emp hwStar)
  have h2 : Integrable (fun S' ↦ (empiricalRisk f S' w - empiricalRisk f S' wStar) -
      (empiricalRisk f S w - empiricalRisk f S wStar)) μ :=
    h1.sub (integrable_const _)
  have h3 : Integrable (fun S' ↦ (empiricalRisk f S' w - empiricalRisk f S' wStar) -
      (empiricalRisk f S w - empiricalRisk f S wStar) -
      ProbabilityTheory.empiricalExpectation S' (midpointDefect f wStar w)) μ :=
    h2.sub hint_mid
  dsimp only [ghostDiffObj]
  rw [integral_sub h3 (integrable_const _), integral_sub h2 hint_mid,
    integral_sub h1 (integrable_const _), integral_const, integral_const, probReal_univ, one_smul,
    one_smul]
  have hint_eq {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ W) :
      (∫ S', empiricalRisk f S' u ∂μ) = ProbabilityTheory.populationRisk P f u := by
    have heq : (fun S' : Fin n → 𝒵 ↦ empiricalRisk f S' u) =
        fun S' ↦ ProbabilityTheory.empiricalExpectation S' (fun z ↦ f u z) :=
      funext fun S' ↦ congr_fun (empiricalRisk_def f S') u
    rw [heq, ProbabilityTheory.populationRisk_apply]
    exact ProbabilityTheory.integral_empiricalExpectation_pi (hf_int u hu)
  rw [integral_sub (hint_emp hw) (hint_emp hwStar), hint_eq hw, hint_eq hwStar,
    ProbabilityTheory.integral_empiricalExpectation_pi
      (integrable_midpointDefect hW hf_int hwStar hw)]

private theorem abs_ghostDiffObj_le_twenty_mul_sq_div {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W) (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) {S S' : Fin n → 𝒵}
    (hbS : ∀ u ∈ W, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ)
    (hbS' : ∀ u ∈ W, ∀ i : Fin n, |f u (S' i) - f wStar (S' i)| ≤ 4 * L ^ 2 / σ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    |ghostDiffObj f wStar S S' w| ≤ 20 * L ^ 2 / σ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hemp {T : Fin n → 𝒵}
      (hbT : ∀ u ∈ W, ∀ i : Fin n, |f u (T i) - f wStar (T i)| ≤ 4 * L ^ 2 / σ) :
      |empiricalRisk f T w - empiricalRisk f T wStar| ≤ 4 * L ^ 2 / σ := by
    rw [congr_fun (empiricalRisk_def f T) w, congr_fun (empiricalRisk_def f T) wStar,
      ← ProbabilityTheory.empiricalExpectation_sub]
    exact abs_empiricalExpectation_le_of_forall (hbT w hw)
  have hmid {T : Fin n → 𝒵}
      (hbT : ∀ u ∈ W, ∀ i : Fin n, |f u (T i) - f wStar (T i)| ≤ 4 * L ^ 2 / σ) :
      |ProbabilityTheory.empiricalExpectation T (midpointDefect f wStar w)| ≤ 6 * L ^ 2 / σ :=
    abs_empiricalExpectation_le_of_forall fun i ↦
      (abs_midpointDefect_le hW hwStar hw (fun u hu ↦ hbT u hu i)).trans_eq (by ring)
  let A := empiricalRisk f S' w - empiricalRisk f S' wStar
  let B := empiricalRisk f S w - empiricalRisk f S wStar
  let C := ProbabilityTheory.empiricalExpectation S' (midpointDefect f wStar w)
  let D := ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)
  change |A - B - C - D| ≤ 20 * L ^ 2 / σ
  linarith [hemp hbS, hemp hbS', hmid hbS, hmid hbS',
    abs_sub A B, abs_sub (A - B) C, abs_sub (A - B - C) D,
    show 4 * L ^ 2 / σ + 4 * L ^ 2 / σ + 6 * L ^ 2 / σ + 6 * L ^ 2 / σ = 20 * L ^ 2 / σ by ring]

private theorem aestronglyMeasurable_ghostDiffSup [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) :
    AEStronglyMeasurable (ghostDiffSup f W wStar)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  obtain ⟨hP, hn, hW_ne, hW_conv, _, hL, hf_meas, _, _, _, hH_psd, hae⟩ :=
    hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hm_w : ∀ w ∈ W₀,
      Measurable (fun p : (Fin n → 𝒵) × (Fin n → 𝒵) ↦ ghostDiffObj f wStar p.1 p.2 w) :=
    fun w hw₀ ↦ by
      have hw : w ∈ W := hW₀_sub hw₀
      have hmw := ProbabilityTheory.measurable_empiricalExpectation (κ := Fin n) (hf_meas w hw)
      have hms :=
        ProbabilityTheory.measurable_empiricalExpectation (κ := Fin n) (hf_meas wStar hwStar)
      have hmm := ProbabilityTheory.measurable_empiricalExpectation (κ := Fin n)
        (measurable_midpointDefect hW_conv hf_meas hwStar hw)
      exact ((((hmw.comp measurable_snd).sub (hms.comp measurable_snd)).sub
        ((hmw.comp measurable_fst).sub (hms.comp measurable_fst))).sub
        (hmm.comp measurable_snd)).sub (hmm.comp measurable_fst)
  have hae_S := hae.and (ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar)
  refine ((Measurable.sSup hW₀_count hm_w).const_mul (2 : ℝ)).aestronglyMeasurable.congr ?_
  filter_upwards
    [measurePreserving_fst (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_S,
     measurePreserving_snd (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_S]
    with p ⟨hS1, hb1⟩ ⟨hS2, hb2⟩
  have hbdd : BddAbove (ghostDiffObj f wStar p.1 p.2 '' W) :=
    ⟨20 * L ^ 2 / σ, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (abs_ghostDiffObj_le_twenty_mul_sq_div hW_conv hn hwStar hb1 hb2 hu)⟩
  have hcS := continuousOn_empiricalRisk_of_empiricalExpectation_sq_le (hH_psd p.1) hL.le hS1.2
  have hcS' := continuousOn_empiricalRisk_of_empiricalExpectation_sq_le (hH_psd p.2) hL.le hS2.2
  have hcont : ContinuousOn (ghostDiffObj f wStar p.1 p.2) W :=
    ((((hcS'.sub continuousOn_const).sub (hcS.sub continuousOn_const)).sub
      (continuousOn_empiricalMidpointDefect hW_conv (hH_psd p.2) hL.le hwStar hS2.2)).sub
      (continuousOn_empiricalMidpointDefect hW_conv (hH_psd p.1) hL.le hwStar hS1.2))
  dsimp only [ghostDiffSup]
  rw [csSup_eq_of_dense_subset hW₀_sub (fun u hu ↦ hW₀_dense hu) hW_ne hcont hbdd]

private theorem ghostDiffObj_sampleCoordSwap (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ε : Fin n → ℤˣ)
    (p : (Fin n → 𝒵) × (Fin n → 𝒵)) (w : EuclideanSpace ℝ (Fin d)) :
    ghostDiffObj f wStar (sampleCoordSwap ε p).1 (sampleCoordSwap ε p).2 w =
      (rademacherMultiplierAvg p.2 (fun i ↦ ((ε i : ℤ) : ℝ)) (fun z ↦ f w z - f wStar z) -
        ProbabilityTheory.empiricalExpectation p.2 (midpointDefect f wStar w)) +
      (rademacherMultiplierAvg p.1 (fun i ↦ (((-ε i : ℤˣ) : ℤ) : ℝ))
          (fun z ↦ f w z - f wStar z) -
        ProbabilityTheory.empiricalExpectation p.1 (midpointDefect f wStar w)) := by
  dsimp only [ghostDiffObj]
  simp only [empiricalRisk_apply, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
    rademacherMultiplierAvg_apply, Units.val_neg, Int.cast_neg]
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hdiff : ∑ i : Fin n,
        (f w ((sampleCoordSwap ε p).2 i) - f wStar ((sampleCoordSwap ε p).2 i)) -
      ∑ i : Fin n,
        (f w ((sampleCoordSwap ε p).1 i) - f wStar ((sampleCoordSwap ε p).1 i)) =
      (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f w (p.2 i) - f wStar (p.2 i))) +
      (∑ i : Fin n, -((ε i : ℤ) : ℝ) * (f w (p.1 i) - f wStar (p.1 i))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sampleCoordSwap, h] <;> ring
  have hmid : ∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).2 i) +
      ∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).1 i) =
      ∑ i : Fin n, midpointDefect f wStar w (p.2 i) +
      ∑ i : Fin n, midpointDefect f wStar w (p.1 i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sampleCoordSwap, h, add_comm]
  have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n,
        (f w ((sampleCoordSwap ε p).2 i) - f wStar ((sampleCoordSwap ε p).2 i)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (f w ((sampleCoordSwap ε p).1 i) - f wStar ((sampleCoordSwap ε p).1 i)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).2 i) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).1 i) =
      (n : ℝ)⁻¹ * (∑ i : Fin n,
          (f w ((sampleCoordSwap ε p).2 i) - f wStar ((sampleCoordSwap ε p).2 i)) -
        ∑ i : Fin n,
          (f w ((sampleCoordSwap ε p).1 i) - f wStar ((sampleCoordSwap ε p).1 i))) -
      (n : ℝ)⁻¹ * (∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).2 i) +
        ∑ i : Fin n, midpointDefect f wStar w ((sampleCoordSwap ε p).1 i)) := by ring
  rw [hlin, hdiff, hmid]; ring

private theorem signedMidpointSup_bounds {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Convex ℝ W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {S : Fin n → 𝒵} (hbS : ∀ u ∈ W, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ)
    {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    BddAbove ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) '' W) ∧
      0 ≤ signedMidpointSup f W wStar S ε ∧
      signedMidpointSup f W wStar S ε ≤ 10 * L ^ 2 / σ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hterm : ∀ w ∈ W, |rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)| ≤ 10 * L ^ 2 / σ :=
    fun w hw ↦ by
      have hrad := abs_rademacherMultiplierAvg_le_of_sign hn hε (g := fun z ↦ f w z - f wStar z)
        (hbS w hw)
      have hmid : |ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)| ≤
          6 * L ^ 2 / σ :=
        abs_empiricalExpectation_le_of_forall fun i ↦
          (abs_midpointDefect_le hW hwStar hw (fun u hu ↦ hbS u hu i)).trans_eq (by ring)
      exact (abs_sub _ _).trans (by
        linarith [show 4 * L ^ 2 / σ + 6 * L ^ 2 / σ = 10 * L ^ 2 / σ by ring])
  have hbdd : BddAbove ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) '' W) :=
    ⟨10 * L ^ 2 / σ, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans (hterm w hw)⟩
  have hzero : rademacherMultiplierAvg S ε (fun z ↦ f wStar z - f wStar z) -
      ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar wStar) = 0 := by
    have hm0 : midpointDefect f wStar wStar = (0 : 𝒵 → ℝ) := funext (midpointDefect_self f wStar)
    simp [hm0]
  exact ⟨hbdd, hzero.symm.trans_le (le_csSup hbdd ⟨wStar, hwStar, rfl⟩),
    csSup_le ⟨0, wStar, hwStar, hzero⟩ fun _ ⟨w, hw, hEq⟩ ↦
      hEq ▸ (le_abs_self _).trans (hterm w hw)⟩

private theorem signedMidpointSup_le_offsetRademacherSup {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ} (hσ : 0 < σ)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {S : Fin n → 𝒵} (hsc : StrongConvexWithSeminorm W H σ (empiricalRisk f S))
    (hbS : ∀ u ∈ W, ∀ i : Fin n, |f u (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ)
    {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    signedMidpointSup f W wStar S ε ≤ offsetRademacherSup f W H wStar σ S ε := by
  have hb_off := (offsetRademacherSup_bounds hn hH hσ hwStar hbS hε).1
  rw [offsetRademacherSup_def]
  refine csSup_le (Set.Nonempty.image _ ⟨wStar, hwStar⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (sub_le_sub_left (seminorm_le_empiricalExpectation_midpointDefect hsc hwStar hw) _).trans
    (le_csSup hb_off ⟨w, hw, rfl⟩)

private theorem aestronglyMeasurable_signedMidpointSup [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W)
    {ε : Fin n → ℝ} (hε : ∀ i, |ε i| ≤ 1) :
    AEStronglyMeasurable (fun S ↦ signedMidpointSup f W wStar S ε)
      (Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨_, hn, hW_ne, hW_conv, _, hL, hf_meas, _, _, _, hH_psd, hae⟩ :=
    hasLocalNormCondition_iff.mp h
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hm_w : ∀ w ∈ W₀, Measurable (fun S : Fin n → 𝒵 ↦
      rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w)) := fun w hw₀ ↦
    (measurable_rademacherMultiplierAvg_diff (hf_meas w (hW₀_sub hw₀)) (hf_meas wStar hwStar)
      ε).sub (ProbabilityTheory.measurable_empiricalExpectation
        (measurable_midpointDefect hW_conv hf_meas hwStar (hW₀_sub hw₀)))
  refine (Measurable.sSup hW₀_count hm_w).aestronglyMeasurable.congr ?_
  filter_upwards [hae, ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar] with S hS hbS
  exact (csSup_eq_of_dense_subset (g := fun w ↦
      rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        ProbabilityTheory.empiricalExpectation S (midpointDefect f wStar w))
    hW₀_sub (fun u hu ↦ hW₀_dense hu) hW_ne
    ((continuousOn_rademacherMultiplierAvg_diff (hH_psd S) hL.le hS.2 wStar ε).sub
      (continuousOn_empiricalMidpointDefect hW_conv (hH_psd S) hL.le hwStar hS.2))
    (signedMidpointSup_bounds hn hW_conv hwStar hbS hε).1).symm

/-- **Offset Rademacher symmetrization for `excessRiskSymEnvelope`**: under
`HasLocalNormCondition`, for any convex monotone function $\Phi : \mathbb{R} \to \mathbb{R}$ and
any $w^* \in \mathcal{W}$,
$\mathbb{E}_{S \sim P^{\otimes n}}[\Phi(\mathrm{excessRiskSymEnvelope}(S))] \le
\mathbb{E}_{S \sim P^{\otimes n}} \mathbb{E}_{\varepsilon}[\Phi(4 \,
\mathrm{offsetRademacherSup}(S, \varepsilon))]$. -/
theorem integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_mono : Monotone Φ) :
    (∫ S, Φ (excessRiskSymEnvelope P f W wStar S) ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      ∫ S, ∫ ε, Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨hP, hn, hW_ne, hW_conv, hσ, _, _, hf_int, _, _, hH_psd, hae⟩ :=
    hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  let μR : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp (hΦ_conv.continuousOn isOpen_univ)
  have hae_bdd := ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar
  have hint_env : Integrable (fun S ↦ Φ (excessRiskSymEnvelope P f W wStar S)) μ :=
    integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono
      (aestronglyMeasurable_excessRiskSymEnvelope h hwStar)
      (ae_excessRiskSymEnvelope_bounds h hwStar)
  have hghost_bdd : ∀ᵐ p ∂(μ.prod μ), ghostDiffSup f W wStar p ∈ Icc 0 (40 * L ^ 2 / σ) := by
    filter_upwards
      [measurePreserving_fst (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_bdd,
       measurePreserving_snd (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_bdd]
      with p hb1 hb2
    have hbdd : BddAbove (ghostDiffObj f wStar p.1 p.2 '' W) :=
      ⟨20 * L ^ 2 / σ, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
        (abs_ghostDiffObj_le_twenty_mul_sq_div hW_conv hn hwStar hb1 hb2 hw)⟩
    have h0 : 0 ≤ sSup (ghostDiffObj f wStar p.1 p.2 '' W) :=
      (ghostDiffObj_self f wStar p.1 p.2).symm.trans_le (le_csSup hbdd ⟨wStar, hwStar, rfl⟩)
    have hle : sSup (ghostDiffObj f wStar p.1 p.2 '' W) ≤ 20 * L ^ 2 / σ :=
      csSup_le ⟨0, wStar, hwStar, ghostDiffObj_self f wStar p.1 p.2⟩ fun _ ⟨w, hw, hEq⟩ ↦
        hEq ▸ (le_abs_self _).trans
          (abs_ghostDiffObj_le_twenty_mul_sq_div hW_conv hn hwStar hb1 hb2 hw)
    exact ⟨mul_nonneg zero_le_two h0, by
      dsimp only [ghostDiffSup]
      exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq (by ring)⟩
  have hghost_meas := aestronglyMeasurable_ghostDiffSup h hwStar
  have hint_ghost : Integrable (ghostDiffSup f W wStar) (μ.prod μ) :=
    Integrable.of_bound hghost_meas (40 * L ^ 2 / σ) (hghost_bdd.mono fun p hp ↦ by
      rw [Real.norm_of_nonneg hp.1]; exact hp.2)
  have hint_Φghost : Integrable (fun p ↦ Φ (ghostDiffSup f W wStar p)) (μ.prod μ) :=
    integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono hghost_meas hghost_bdd
  -- Step 1: Desymmetrization via ghost sample S' and Jensen's inequality
  have hstep1 : (∫ S, Φ (excessRiskSymEnvelope P f W wStar S) ∂μ) ≤
      ∫ p, Φ (ghostDiffSup f W wStar p) ∂(μ.prod μ) := by
    refine (integral_mono_ae hint_env hint_Φghost.integral_prod_left ?_).trans_eq
      (integral_prod _ hint_Φghost).symm
    have hae_S' : ∀ᵐ _S ∂μ, ∀ᵐ S' ∂μ,
        ∀ u ∈ W, ∀ i : Fin n, |f u (S' i) - f wStar (S' i)| ≤ 4 * L ^ 2 / σ :=
      Eventually.of_forall fun _ ↦ hae_bdd
    filter_upwards [hae_bdd, hint_ghost.prod_right_ae, hint_Φghost.prod_right_ae, hae_S']
      with S hbS hint_g hint_Φg hae_b'
    have hsup_le : excessRiskSymEnvelope P f W wStar S ≤
        ∫ S', ghostDiffSup f W wStar (S, S') ∂μ := by
      rw [excessRiskSymEnvelope_def]
      have hhalf_eq : (∫ S', ghostDiffSup f W wStar (S, S') ∂μ) =
          2 * ∫ S', sSup (ghostDiffObj f wStar S S' '' W) ∂μ := by
        dsimp only [ghostDiffSup]; exact integral_const_mul 2 _
      rw [hhalf_eq]
      have hint_half : Integrable (fun S' ↦ sSup (ghostDiffObj f wStar S S' '' W)) μ := by
        have heq : (fun S' ↦ sSup (ghostDiffObj f wStar S S' '' W)) =
            fun S' ↦ (1 / 2 : ℝ) * ghostDiffSup f W wStar (S, S') := by
          ext S'; dsimp only [ghostDiffSup]; ring
        exact heq ▸ hint_g.const_mul (1 / 2 : ℝ)
      refine mul_le_mul_of_nonneg_left (csSup_le (hW_ne.image _) ?_) zero_le_two
      rintro _ ⟨w, hw, rfl⟩
      dsimp only
      rw [← integral_ghostDiffObj_eq hn hW_conv hf_int hwStar hw S]
      have hint_w : Integrable (fun S' ↦ ghostDiffObj f wStar S S' w) μ := by
        have hm_w := ProbabilityTheory.integrable_empiricalExpectation (κ := Fin n)
          (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) (hf_int w hw)
        have hm_s := ProbabilityTheory.integrable_empiricalExpectation (κ := Fin n)
          (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) (hf_int wStar hwStar)
        have hm_m := ProbabilityTheory.integrable_empiricalExpectation (κ := Fin n)
          (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq)
          (integrable_midpointDefect hW_conv hf_int hwStar hw)
        exact (((hm_w.sub hm_s).sub (integrable_const _)).sub hm_m).sub (integrable_const _)
      refine integral_mono_ae hint_w hint_half ?_
      filter_upwards [hae_b'] with S' hbS'
      exact le_csSup ⟨20 * L ^ 2 / σ, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
        (abs_ghostDiffObj_le_twenty_mul_sq_div hW_conv hn hwStar hbS hbS' hu)⟩ ⟨w, hw, rfl⟩
    exact (hΦ_mono hsup_le).trans
      (hΦ_conv.map_integral_le hΦ_cont.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) hint_g hint_Φg)
  -- Step 2: Coordinate Rademacher swap for each sign vector u : Fin n → ℤˣ
  let signVec (u : Fin n → ℤˣ) : Fin n → ℝ := fun i ↦ ((u i : ℤ) : ℝ)
  have hsign_abs : ∀ (u : Fin n → ℤˣ) (i : Fin n), |signVec u i| ≤ 1 := fun u i ↦ by
    rcases Int.units_eq_one_or (u i) with hu | hu <;> simp [signVec, hu]
  have hint_signed : ∀ u : Fin n → ℤˣ,
      Integrable (fun S ↦ Φ (4 * signedMidpointSup f W wStar S (signVec u))) μ := fun u ↦ by
    refine integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono
      ((aestronglyMeasurable_signedMidpointSup h hwStar (hsign_abs u)).const_mul 4)
      (a := 0) (b := 40 * L ^ 2 / σ) ?_
    filter_upwards [hae_bdd] with S hbS
    have hb := signedMidpointSup_bounds hn hW_conv hwStar hbS (hsign_abs u)
    exact ⟨mul_nonneg (by norm_num) hb.2.1,
      (mul_le_mul_of_nonneg_left hb.2.2 (by norm_num)).trans_eq (by ring)⟩
  have hint_off : ∀ u : Fin n → ℤˣ,
      Integrable (fun S ↦ Φ (4 * offsetRademacherSup f W (H S) wStar σ S (signVec u))) μ :=
    fun u ↦ by
      refine integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono
        ((aestronglyMeasurable_offsetRademacherSup h hwStar (hsign_abs u)).const_mul 4)
        (a := 0) (b := 16 * L ^ 2 / σ) ?_
      filter_upwards [hae_bdd] with S hbS
      have hb := offsetRademacherSup_bounds hn (hH_psd S) hσ hwStar hbS (hsign_abs u)
      exact ⟨mul_nonneg (by norm_num) hb.2.1,
        (mul_le_mul_of_nonneg_left hb.2.2 (by norm_num)).trans_eq (by ring)⟩
  have hswap_u : ∀ u : Fin n → ℤˣ, ∫ p, Φ (ghostDiffSup f W wStar p) ∂(μ.prod μ) ≤
      (1 / 2 : ℝ) * ∫ S', Φ (4 * signedMidpointSup f W wStar S' (signVec u)) ∂μ +
      (1 / 2 : ℝ) * ∫ S, Φ (4 * signedMidpointSup f W wStar S (signVec (-u))) ∂μ := fun u ↦ by
    have hmp := measurePreserving_sampleCoordSwap P u
    have hinv : Function.Involutive (sampleCoordSwap (𝒵 := 𝒵) u) := fun p ↦ by
      ext i <;> by_cases hi : u i = 1 <;> simp [sampleCoordSwap, hi]
    have hemb : MeasurableEmbedding (sampleCoordSwap (𝒵 := 𝒵) u) :=
      ({ toEquiv := hinv.toPerm
         measurable_toFun := hmp.measurable
         measurable_invFun := hmp.measurable } :
        ((Fin n → 𝒵) × (Fin n → 𝒵)) ≃ᵐ ((Fin n → 𝒵) × (Fin n → 𝒵))).measurableEmbedding
    rw [← hmp.integral_comp hemb (fun p ↦ Φ (ghostDiffSup f W wStar p))]
    have hi1 : Integrable (fun p : (Fin n → 𝒵) × (Fin n → 𝒵) ↦
        (1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.2 (signVec u))) (μ.prod μ) :=
      ((hint_signed u).comp_snd μ).const_mul (1 / 2 : ℝ)
    have hi2 : Integrable (fun p : (Fin n → 𝒵) × (Fin n → 𝒵) ↦
        (1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.1 (signVec (-u)))) (μ.prod μ) :=
      ((hint_signed (-u)).comp_fst μ).const_mul (1 / 2 : ℝ)
    have hcomp_int : Integrable
        (fun p ↦ Φ (ghostDiffSup f W wStar (sampleCoordSwap u p))) (μ.prod μ) :=
      (hemb.integrable_map_iff (g := fun q ↦ Φ (ghostDiffSup f W wStar q))).mp
        (by rwa [hmp.map_eq])
    refine (integral_mono_ae hcomp_int (hi1.add hi2) ?_).trans_eq ?_
    · filter_upwards
        [measurePreserving_fst (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_bdd,
         measurePreserving_snd (μ := μ) (ν := μ).quasiMeasurePreserving.tendsto_ae hae_bdd]
        with p hb1 hb2
      have hbu' := signedMidpointSup_bounds hn hW_conv hwStar hb2 (hsign_abs u)
      have hbnu := signedMidpointSup_bounds hn hW_conv hwStar hb1 (hsign_abs (-u))
      have hsup_split : ghostDiffSup f W wStar (sampleCoordSwap u p) ≤
          2 * signedMidpointSup f W wStar p.2 (signVec u) +
          2 * signedMidpointSup f W wStar p.1 (signVec (-u)) := by
        dsimp only [ghostDiffSup]
        have hle_sup : sSup (ghostDiffObj f wStar (sampleCoordSwap u p).1
            (sampleCoordSwap u p).2 '' W) ≤
            signedMidpointSup f W wStar p.2 (signVec u) +
            signedMidpointSup f W wStar p.1 (signVec (-u)) := by
          refine csSup_le (hW_ne.image _) ?_
          rintro _ ⟨w, hw, rfl⟩
          rw [ghostDiffObj_sampleCoordSwap]
          exact add_le_add (le_csSup hbu'.1 ⟨w, hw, rfl⟩) (le_csSup hbnu.1 ⟨w, hw, rfl⟩)
        linarith [mul_le_mul_of_nonneg_left hle_sup zero_le_two]
      rcases hΦ_conv with ⟨_, hΦ_ineq⟩
      have hmid_conv := hΦ_ineq
        (mem_univ (4 * signedMidpointSup f W wStar p.2 (signVec u)))
        (mem_univ (4 * signedMidpointSup f W wStar p.1 (signVec (-u))))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hmid_conv
      rw [show (1 / 2 : ℝ) * (4 * signedMidpointSup f W wStar p.2 (signVec u)) +
          (1 / 2 : ℝ) * (4 * signedMidpointSup f W wStar p.1 (signVec (-u))) =
          2 * signedMidpointSup f W wStar p.2 (signVec u) +
          2 * signedMidpointSup f W wStar p.1 (signVec (-u)) by ring] at hmid_conv
      change Φ (ghostDiffSup f W wStar (sampleCoordSwap u p)) ≤
        (1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.2 (signVec u)) +
        (1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.1 (signVec (-u)))
      exact (hΦ_mono hsup_split).trans hmid_conv
    · change ∫ p, ((1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.2 (signVec u)) +
          (1 / 2 : ℝ) * Φ (4 * signedMidpointSup f W wStar p.1 (signVec (-u)))) ∂(μ.prod μ) = _
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_prod _ ((hint_signed u).comp_snd μ),
        integral_prod _ ((hint_signed (-u)).comp_fst μ)]
      simp
  -- Step 3: Average over u : Fin n → ℤˣ, cancel -u via sign symmetry, and bound by offset process
  have havg := Finset.le_expect Finset.univ_nonempty fun u (_ : u ∈ Finset.univ) ↦ hswap_u u
  have hneg_sym : (𝔼 u : Fin n → ℤˣ,
      ∫ S, Φ (4 * signedMidpointSup f W wStar S (signVec (-u))) ∂μ) =
      𝔼 u : Fin n → ℤˣ, ∫ S, Φ (4 * signedMidpointSup f W wStar S (signVec u)) ∂μ :=
    Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ rfl
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, hneg_sym] at havg
  have hghost_le_signed : ∫ p, Φ (ghostDiffSup f W wStar p) ∂(μ.prod μ) ≤
      𝔼 u : Fin n → ℤˣ, ∫ S, Φ (4 * signedMidpointSup f W wStar S (signVec u)) ∂μ := by
    linarith [havg]
  have hexp_le : (𝔼 u : Fin n → ℤˣ,
      ∫ S, Φ (4 * signedMidpointSup f W wStar S (signVec u)) ∂μ) ≤
      𝔼 u : Fin n → ℤˣ,
        ∫ S, Φ (4 * offsetRademacherSup f W (H S) wStar σ S (signVec u)) ∂μ :=
    Finset.expect_le_expect fun u _ ↦ integral_mono_ae (hint_signed u) (hint_off u) <| by
      filter_upwards [hae, hae_bdd] with S hS hbS
      exact hΦ_mono (mul_le_mul_of_nonneg_left
        (signedMidpointSup_le_offsetRademacherSup hn (hH_psd S) hσ hwStar hS.1 hbS (hsign_abs u))
        (by norm_num : (0 : ℝ) ≤ 4))
  have hcomm : (𝔼 u : Fin n → ℤˣ,
      ∫ S, Φ (4 * offsetRademacherSup f W (H S) wStar σ S (signVec u)) ∂μ) =
      ∫ S, (∫ ε, Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε) ∂μR) ∂μ := by
    rw [Fintype.expect_eq_sum_div_card, ← integral_finsetSum Finset.univ fun u _ ↦ hint_off u,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun S ↦ ?_)
    dsimp only [μR]
    have hrad_eq := ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect (κ := Fin n)
      (fun ε ↦ Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε))
    dsimp only at hrad_eq
    rw [hrad_eq]
    convert (Fintype.expect_eq_sum_div_card _).symm
  exact hstep1.trans ((hghost_le_signed.trans hexp_le).trans_eq hcomm)

/-- **Lemma `lem:offset_symmetrization` (Offset empirical symmetrization)**: under
`HasLocalNormCondition`, for any population risk minimizer $w^*$, any selector
$\widehat{w} : \mathcal{Z}^n \to \mathbb{R}^d$ that is almost surely an empirical risk minimizer
with `AEStronglyMeasurable (fun S ↦ populationRisk P f (wHat S))`, and any convex monotone
function $\Phi : \mathbb{R} \to \mathbb{R}$,
$\mathbb{E}[\Phi(F(\widehat{w}) - F(w^*))] \le \mathbb{E} \mathbb{E}_\varepsilon \Phi\big(4
\sup_{w \in \mathcal{W}} [P_n \varepsilon (f(w, Z) - f(w^*, Z)) -
\frac{\sigma}{8} \|w - w^*\|_{\mathsf{H}}^2]\big)$. -/
theorem integral_comp_excessRisk_le_offsetRademacherSup
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {wHat : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)}
    (hwHat_meas : AEStronglyMeasurable
      (fun S ↦ ProbabilityTheory.populationRisk P f (wHat S)) (Measure.pi fun _ : Fin n ↦ P))
    (hwHat_erm : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), IsERM f W S (wHat S))
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_mono : Monotone Φ) :
    (∫ S, Φ (ProbabilityTheory.populationRisk P f (wHat S) -
        ProbabilityTheory.populationRisk P f wStar) ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      ∫ S, ∫ ε, Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨hP, _, _, _, _, _, _, _, _, _, _, _⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hwStar : wStar ∈ W := (isPopMinimizer_iff.mp hmin).1
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp (hΦ_conv.continuousOn isOpen_univ)
  have hexcess_bdd : ∀ᵐ S ∂μ,
      ProbabilityTheory.populationRisk P f (wHat S) - ProbabilityTheory.populationRisk P f wStar ∈
        Icc 0 (4 * L ^ 2 / σ) := by
    filter_upwards [hwHat_erm] with S herm
    have hwHat_mem : wHat S ∈ W := (isERM_iff.mp herm).1
    exact ⟨sub_nonneg.mpr ((isPopMinimizer_iff.mp hmin).2 (wHat S) hwHat_mem),
      (le_abs_self _).trans (abs_populationRisk_sub_le_four_mul_sq_div h hwStar hwHat_mem)⟩
  have hint_lhs : Integrable (fun S ↦ Φ (ProbabilityTheory.populationRisk P f (wHat S) -
      ProbabilityTheory.populationRisk P f wStar)) μ :=
    integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono (hwHat_meas.sub aestronglyMeasurable_const)
      hexcess_bdd
  have hint_env : Integrable (fun S ↦ Φ (excessRiskSymEnvelope P f W wStar S)) μ :=
    integrable_comp_of_ae_mem_Icc hΦ_cont hΦ_mono
      (aestronglyMeasurable_excessRiskSymEnvelope h hwStar)
      (ae_excessRiskSymEnvelope_bounds h hwStar)
  refine (integral_mono_ae hint_lhs hint_env ?_).trans
    (integral_comp_excessRiskSymEnvelope_le_offsetRademacherSup h hwStar hΦ_conv hΦ_mono)
  filter_upwards [hwHat_erm, ae_excessRisk_le_excessRiskSymEnvelope h hmin] with S herm hdom
  exact hΦ_mono (hdom (wHat S) herm)

/-- **Lemma `lem:offset_symmetrization` for a Borel-measurable ERM selector**: specialization of
`integral_comp_excessRisk_le_offsetRademacherSup` deriving `AEStronglyMeasurable` of
`S ↦ populationRisk P f (wHat S)` automatically from `Measurable wHat`. -/
theorem integral_comp_excessRisk_le_offsetRademacherSup_of_measurable
    [MeasurableSpace 𝒵] {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ}
    {σ L : ℝ} (h : HasLocalNormCondition P W f H σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {wHat : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)} (hwHat_meas : Measurable wHat)
    (hwHat_erm : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), IsERM f W S (wHat S))
    {Φ : ℝ → ℝ} (hΦ_conv : ConvexOn ℝ Set.univ Φ) (hΦ_mono : Monotone Φ) :
    (∫ S, Φ (ProbabilityTheory.populationRisk P f (wHat S) -
        ProbabilityTheory.populationRisk P f wStar) ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      ∫ S, ∫ ε, Φ (4 * offsetRademacherSup f W (H S) wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨_, _, _, _, _, hL, _, _, _, hH_int, hH_psd, _⟩ := hasLocalNormCondition_iff.mp h
  have hEH_psd : (expectedMatrix P H).PosSemidef := posSemidef_expectedMatrix hH_int hH_psd
  let K : ℝ := L * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (expectedMatrix P H))‖
  have hK : 0 ≤ K := mul_nonneg hL.le (norm_nonneg _)
  have hlip_pop : LipschitzOnWith (Real.toNNReal K) (ProbabilityTheory.populationRisk P f) W := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
    refine (populationRisk_sub_le_of_hasLocalNormCondition h hu hv).trans ?_
    rw [integral_psdSeminormSq_eq_expectedMatrix hH_int (u - v), ← psdSeminorm_apply]
    exact (mul_le_mul_of_nonneg_left (psdSeminorm_le_opNorm_cfc_sqrt_mul hEH_psd (u - v))
      hL.le).trans_eq (by ring)
  obtain ⟨Fext, hFext_lip, hFext_eq⟩ := hlip_pop.extend_real
  have hae_meas : AEStronglyMeasurable
      (fun S ↦ ProbabilityTheory.populationRisk P f (wHat S))
      (Measure.pi fun _ : Fin n ↦ P) := by
    refine (hFext_lip.continuous.measurable.comp hwHat_meas).aestronglyMeasurable.congr ?_
    filter_upwards [hwHat_erm] with S herm
    exact (hFext_eq (isERM_iff.mp herm).1).symm
  exact integral_comp_excessRisk_le_offsetRademacherSup h hmin hae_meas hwHat_erm hΦ_conv hΦ_mono

end OffsetSymmetrization

end Papers.arxiv_2302_10726

end
