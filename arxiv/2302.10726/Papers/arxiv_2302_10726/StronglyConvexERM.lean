module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v1),
   https://arxiv.org/abs/2302.10726v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import Papers.arxiv_2302_10726.ExcessRisk

import PaperLib.Probability.Concentration.ConditionalMomentBound
import PaperLib.Probability.Concentration.MomentEfronStein
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2302_10726.Properties
import Papers.arxiv_2302_10726.SymmetrizationEnvelope
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Strongly Convex and Lipschitz Losses: Unique Measurable ERM, Stability, and Corollary

This module proves the Klochkov--Zhivotovskiy (2021) uniform-stability high-probability excess risk
bound and combines it with Theorem `th:excess_risk` to obtain Corollary
`co:strongly_convex` of Puchkin and Zhivotovskiy (2023), *Exploring Local Norms in Exp-concave
Statistical Learning* (`arXiv:2302.10726v1`, COLT 2023), completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_10726.hasLocalNormCondition_of_strongConvexLipCondition`:
  `StrongConvexLipCondition` implies `HasLocalNormCondition` with `H = fun _ ↦ 1`.
* `Papers.arxiv_2302_10726.existsUnique_isERM_of_strongConvexLip`,
  `Papers.arxiv_2302_10726.uniqueERM`: unique empirical risk minimizer on compact convex `W`.
* `Papers.arxiv_2302_10726.measurable_uniqueERM`,
  `Papers.arxiv_2302_10726.measurable_loss_prod_uniqueERM`,
  `Papers.arxiv_2302_10726.measurable_loss_comp_uniqueERM`: Borel and joint measurability.
* `Papers.arxiv_2302_10726.norm_uniqueERM_update_sub_le`,
  `Papers.arxiv_2302_10726.integral_excessRisk_uniqueERM_le`,
  `Papers.arxiv_2302_10726.integral_norm_uniqueERM_sub_le`: uniform stability and expectation
  bounds.
* `Papers.arxiv_2302_10726.klzhCoeff`,
  `Papers.arxiv_2302_10726.klochkovZhivotovskiy_excessRisk_bounded_max_bound`,
  `Papers.arxiv_2302_10726.klochkovZhivotovskiy_excessRisk_high_prob_bound`:
  Klochkov--Zhivotovskiy dimension-free excess risk bounds.
* `Papers.arxiv_2302_10726.stronglyConvexLip_excessRisk_min_bound`,
  `Papers.arxiv_2302_10726.stronglyConvexLip_excessRisk_min_bound_of_two_le`:
  Corollary `co:strongly_convex`.

## Source correspondence

* `main.tex`:
  - : `klochkovZhivotovskiy_excessRisk_bounded_max_bound`,
    `klochkovZhivotovskiy_excessRisk_high_prob_bound`.
  - : `stronglyConvexLip_excessRisk_min_bound`,
    `stronglyConvexLip_excessRisk_min_bound_of_two_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Reduction to Local Norms and Unique Empirical Risk Minimizer -/

section UniqueERM

variable {d n : ℕ} {𝒵 : Type*}

private lemma strongConvexWithSeminorm_empiricalRisk_one
    {W : Set (EuclideanSpace ℝ (Fin d))} (hn : 1 ≤ n) {σ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (S : Fin n → 𝒵) :
    StrongConvexWithSeminorm W 1 σ (empiricalRisk f S) := by
  rw [strongConvexWithSeminorm_iff]
  intro u hu v hv α hα0 hα1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, f (α • u + (1 - α) • v) (S i) ≤
      ∑ i : Fin n, (α * f u (S i) + (1 - α) * f v (S i) -
        σ * α * (1 - α) / 2 * psdSeminormSq 1 (u - v)) :=
    Finset.sum_le_sum fun i _ ↦ hf_sc (S i) u hu v hv α hα0 hα1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  rw [empiricalRisk_apply, empiricalRisk_apply, empiricalRisk_apply]
  refine hmul.trans_eq ?_
  have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

private lemma empiricalExpectation_sq_le_one
    {W : Set (EuclideanSpace ℝ (Fin d))} (hn : 1 ≤ n) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (S : Fin n → 𝒵) :
    ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq 1 (u - v) := by
  intro u hu v hv
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  calc
    ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2)
        ≤ ProbabilityTheory.empiricalExpectation S (fun _ ↦ L ^ 2 * psdSeminormSq 1 (u - v)) := by
          refine ProbabilityTheory.empiricalExpectation_mono fun i ↦ ?_
          rw [← sq_abs (f u (S i) - f v (S i)), psdSeminormSq_one, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf_lip (S i) u hu v hv) 2
    _ = L ^ 2 * psdSeminormSq 1 (u - v) := ProbabilityTheory.empiricalExpectation_const S _

/-- Under `StrongConvexLipCondition P W f σ L` and `1 ≤ n`, the loss satisfies
`HasLocalNormCondition` with the constant identity matrix `H = fun _ ↦ 1`. -/
theorem hasLocalNormCondition_of_strongConvexLipCondition [MeasurableSpace 𝒵]
    {P : Measure 𝒵} {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L) :
    HasLocalNormCondition P W f (fun _ : Fin n → 𝒵 ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) σ L := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, hf_meas, hf_int, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  refine hasLocalNormCondition_iff.mpr ⟨hP, hn, hW_ne, hW_conv, hσ, hL, hf_meas, hf_int,
    measurable_const, fun _ _ ↦ integrable_const _, fun _ ↦ Matrix.PosSemidef.one, ?_⟩
  exact ae_of_all _ fun S ↦
    ⟨strongConvexWithSeminorm_empiricalRisk_one hn hf_sc S,
      empiricalExpectation_sq_le_one hn hf_lip S⟩

/-- Existence and uniqueness of the empirical risk minimizer on any nonempty compact convex set `W`
when every sample loss is Euclidean `σ`-strongly convex and `L`-Lipschitz on `W` and `1 ≤ n`. -/
theorem existsUnique_isERM_of_strongConvexLip {W : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (S : Fin n → 𝒵) :
    ∃! wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat := by
  have hsc_emp := strongConvexWithSeminorm_empiricalRisk_one hn hf_sc S
  have hlip_emp := empiricalExpectation_sq_le_one hn hf_lip S
  obtain ⟨w0, hw0⟩ := exists_isERM_of_isCompact hW_comp hW_ne Matrix.PosSemidef.one hL hlip_emp
  refine ⟨w0, hw0, fun w1 hw1 ↦ ?_⟩
  have hgrowth := psdSeminorm_sub_erm_sq_le hW_conv hσ hsc_emp hw0 (isERM_iff.mp hw1).1
  have hmin0 : empiricalRisk f S w1 ≤ empiricalRisk f S w0 :=
    (isERM_iff.mp hw1).2 w0 (isERM_iff.mp hw0).1
  have hmin1 : empiricalRisk f S w0 ≤ empiricalRisk f S w1 :=
    (isERM_iff.mp hw0).2 w1 (isERM_iff.mp hw1).1
  have hdiff0 : empiricalRisk f S w1 - empiricalRisk f S w0 = 0 :=
    sub_eq_zero.mpr (le_antisymm hmin0 hmin1)
  rw [hdiff0, mul_zero, psdSeminormSq_one] at hgrowth
  have hnorm0 : ‖w1 - w0‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hgrowth (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Canonical empirical risk minimizer selector for a sample `S : Fin n → 𝒵`. -/
noncomputable def uniqueERM (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (S : Fin n → 𝒵) : EuclideanSpace ℝ (Fin d) :=
  Classical.epsilon (fun w ↦ IsERM f W S w)

/-- Definitional expansion of `uniqueERM`. -/
theorem uniqueERM_def (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (S : Fin n → 𝒵) :
    uniqueERM f W S = Classical.epsilon (fun w ↦ IsERM f W S w) := by rfl

/-- `uniqueERM f W S` is an empirical risk minimizer on `W` under strong convexity and Lipschitz
continuity. -/
theorem isERM_uniqueERM {W : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (S : Fin n → 𝒵) :
    IsERM f W S (uniqueERM f W S) := by
  obtain ⟨w0, hw0, _⟩ :=
    existsUnique_isERM_of_strongConvexLip hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S
  rw [uniqueERM_def]
  exact Classical.epsilon_spec ⟨w0, hw0⟩

/-- `uniqueERM f W S` belongs to `W`. -/
theorem uniqueERM_mem {W : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (S : Fin n → 𝒵) :
    uniqueERM f W S ∈ W :=
  (isERM_iff.mp
    (isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S)).1

/-- Any empirical risk minimizer `wHat` of `S` on `W` equals `uniqueERM f W S`. -/
theorem uniqueERM_eq_of_isERM {W : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    {S : Fin n → 𝒵} {wHat : EuclideanSpace ℝ (Fin d)} (herm : IsERM f W S wHat) :
    uniqueERM f W S = wHat := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isERM_of_strongConvexLip hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S
  exact (huniq _ (isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S)).trans
    (huniq _ herm).symm

end UniqueERM

/-! ### 2. Borel Measurability and Carathéodory Joint Measurability -/

section Measurability

variable {d n : ℕ} {𝒵 : Type*}

private lemma measurable_empiricalRisk_of_mem [MeasurableSpace 𝒵]
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_meas : ∀ w ∈ W, Measurable (fun z ↦ f w z))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ W) :
    Measurable (fun S : Fin n → 𝒵 ↦ empiricalRisk f S w) := by
  have heq : (fun S : Fin n → 𝒵 ↦ empiricalRisk f S w) =
      fun S : Fin n → 𝒵 ↦ ProbabilityTheory.empiricalExpectation S (fun z ↦ f w z) := by
    ext S; exact congr_fun (empiricalRisk_def f S) w
  rw [heq]
  exact ProbabilityTheory.measurable_empiricalExpectation (hf_meas w hw)

/-- Borel measurability of `S ↦ uniqueERM f W S` under `StrongConvexLipCondition`, compact `W`,
and `1 ≤ n`. -/
theorem measurable_uniqueERM [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L) :
    Measurable (uniqueERM f W : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨_, hW_ne, hW_conv, hσ, hL, hf_meas, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  refine measurable_of_isClosed fun F hF ↦ ?_
  by_cases hWF_empty : (W ∩ F) = ∅
  · have hpre : ((uniqueERM f W : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)) ⁻¹' F) = ∅ := by
      ext S; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have h : uniqueERM f W S ∈ W ∩ F :=
        ⟨uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S, hmem⟩
      rw [hWF_empty] at h; exact h
    rw [hpre]; exact MeasurableSet.empty
  · obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
    obtain ⟨F₀, hF₀_count, hF₀_sub, hF₀_dense⟩ :=
      TopologicalSpace.exists_countable_dense_subset (W ∩ F)
    have hchar : ∀ S : Fin n → 𝒵, uniqueERM f W S ∈ F ↔
        ∀ m : ℕ, ∃ wF ∈ F₀, ∀ w ∈ W₀,
          empiricalRisk f S wF ≤ empiricalRisk f S w + (1 : ℝ) / ((m : ℝ) + 1) := by
      intro S
      have herm := isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S
      have hsc_emp := strongConvexWithSeminorm_empiricalRisk_one hn hf_sc S
      have hlip_emp := empiricalExpectation_sq_le_one hn hf_lip S
      constructor
      · intro hmem m
        obtain ⟨wF, hwF_mem, hwF_dist⟩ := Metric.mem_closure_iff.mp
          (hF₀_dense ⟨(isERM_iff.mp herm).1, hmem⟩) (1 / (L * ((m : ℝ) + 1))) (by positivity)
        refine ⟨wF, hwF_mem, fun w hw₀ ↦ ?_⟩
        have hnorm_lt : ‖uniqueERM f W S - wF‖ < 1 / (L * ((m : ℝ) + 1)) := by
          rwa [← dist_eq_norm]
        have hdiff_le : |empiricalRisk f S wF - empiricalRisk f S (uniqueERM f W S)| ≤
            (1 : ℝ) / ((m : ℝ) + 1) := by
          have habs := abs_empiricalRisk_sub_le Matrix.PosSemidef.one hL.le
            (hlip_emp wF (hF₀_sub hwF_mem).1 (uniqueERM f W S) (isERM_iff.mp herm).1)
          rw [psdSeminorm_one, norm_sub_rev] at habs
          refine habs.trans ((mul_le_mul_of_nonneg_left hnorm_lt.le hL.le).trans_eq ?_)
          have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hL.ne', hm_ne]
        linarith [(abs_le.mp hdiff_le).2, (isERM_iff.mp herm).2 w (hW₀_sub hw₀)]
      · intro happrox
        choose wF_seq hwF_mem hwF_le using happrox
        have hwithin : ContinuousWithinAt (empiricalRisk f S) W₀ (uniqueERM f W S) :=
          ((continuousOn_empiricalRisk_of_empiricalExpectation_sq_le Matrix.PosSemidef.one hL.le
            hlip_emp) _ (isERM_iff.mp herm).1).mono hW₀_sub
        have hnebot : (𝓝[W₀] (uniqueERM f W S)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (hW₀_dense (isERM_iff.mp herm).1)
        have hle_at_erm : ∀ m : ℕ, empiricalRisk f S (wF_seq m) ≤
            empiricalRisk f S (uniqueERM f W S) + (1 : ℝ) / ((m : ℝ) + 1) := fun m ↦
          ge_of_tendsto (hwithin.tendsto.add (tendsto_const_nhds (x := (1 : ℝ) / ((m : ℝ) + 1))))
            (eventually_nhdsWithin_of_forall fun w hw₀ ↦ hwF_le m w hw₀)
        have hnorm_sq : ∀ m : ℕ, ‖wF_seq m - uniqueERM f W S‖ ^ 2 ≤
            (4 / σ) * ((1 : ℝ) / ((m : ℝ) + 1)) := fun m ↦ by
          have hqg := psdSeminorm_sub_erm_sq_le hW_conv hσ hsc_emp herm (hF₀_sub (hwF_mem m)).1
          rw [psdSeminormSq_one] at hqg
          exact hqg.trans (mul_le_mul_of_nonneg_left (by linarith [hle_at_erm m]) (by positivity))
        have htend_rhs : Tendsto (fun m : ℕ ↦
            Real.sqrt ((4 / σ) * ((1 : ℝ) / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have ht2 : Tendsto (fun m : ℕ ↦ (4 / σ) * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul ht1
          have ht3 := (Real.continuous_sqrt.tendsto 0).comp ht2
          rw [Real.sqrt_zero] at ht3
          exact ht3
        have htend_wF : Tendsto wF_seq atTop (𝓝 (uniqueERM f W S)) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ Real.le_sqrt_of_sq_le (hnorm_sq m)) htend_rhs)
        exact hF.mem_of_tendsto htend_wF (Eventually.of_forall fun m ↦ (hF₀_sub (hwF_mem m)).2)
    have hpre_eq : ((uniqueERM f W : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)) ⁻¹' F) =
        ⋂ m : ℕ, ⋃ wF ∈ F₀, ⋂ w ∈ W₀,
          {S : Fin n → 𝒵 |
            empiricalRisk f S wF ≤ empiricalRisk f S w + (1 : ℝ) / ((m : ℝ) + 1)} := by
      ext S
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
      exact hchar S
    rw [hpre_eq]
    refine MeasurableSet.iInter fun m ↦
      MeasurableSet.biUnion hF₀_count fun wF hwF ↦
        MeasurableSet.biInter hW₀_count fun w hw₀ ↦ ?_
    exact measurableSet_le
      (measurable_empiricalRisk_of_mem hf_meas (hF₀_sub hwF).1)
      ((measurable_empiricalRisk_of_mem hf_meas (hW₀_sub hw₀)).add measurable_const)

/-- Carathéodory joint measurability of `(S, z) ↦ f (uniqueERM f W S) z` on `(Fin n → 𝒵) × 𝒵`. -/
theorem measurable_loss_prod_uniqueERM [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L) :
    Measurable (fun p : (Fin n → 𝒵) × 𝒵 ↦ f (uniqueERM f W p.1) p.2) := by
  classical
  obtain ⟨_, hW_ne, hW_conv, hσ, hL, hf_meas, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have herm_meas : Measurable (uniqueERM f W : (Fin n → 𝒵) → EuclideanSpace ℝ (Fin d)) :=
    measurable_uniqueERM hW_comp hn h
  obtain ⟨W₀, hW₀_count, hW₀_sub, hW₀_dense⟩ := TopologicalSpace.exists_countable_dense_subset W
  have hW₀_ne : W₀.Nonempty := by
    obtain ⟨w0, hw0⟩ := hW_ne
    exact closure_nonempty_iff.mp ⟨w0, hW₀_dense hw0⟩
  have : Countable W₀ := hW₀_count.to_subtype
  have : Nonempty W₀ := hW₀_ne.to_subtype
  obtain ⟨u', hu'⟩ := exists_surjective_nat W₀
  let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (u' k).1
  have hu_mem : ∀ k : ℕ, u k ∈ W := fun k ↦ hW₀_sub (u' k).2
  have hex : ∀ (m : ℕ) (S : Fin n → 𝒵),
      ∃ k : ℕ, ‖uniqueERM f W S - u k‖ < (1 : ℝ) / ((m : ℝ) + 1) := fun m S ↦ by
    have hmem := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨w0, hw0_mem, hw0_dist⟩ :=
      Metric.mem_closure_iff.mp (hW₀_dense hmem) (1 / ((m : ℝ) + 1)) hpos
    obtain ⟨k, hk⟩ := hu' ⟨w0, hw0_mem⟩
    refine ⟨k, ?_⟩
    have huk : u k = w0 := congrArg Subtype.val hk
    rw [huk, ← dist_eq_norm]
    exact hw0_dist
  let km : ℕ → (Fin n → 𝒵) → ℕ := fun m S ↦ Nat.find (hex m S)
  have hkm_meas : ∀ (m k : ℕ), MeasurableSet {S : Fin n → 𝒵 | km m S = k} := fun m k ↦ by
    have hset : {S : Fin n → 𝒵 | km m S = k} =
        {S : Fin n → 𝒵 | ‖uniqueERM f W S - u k‖ < (1 : ℝ) / ((m : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range k,
            {S : Fin n → 𝒵 | (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖uniqueERM f W S - u j‖} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, km,
        Nat.find_eq_iff, not_lt]
    rw [hset]
    refine (measurableSet_lt
      ((herm_meas.sub measurable_const).norm) measurable_const).inter ?_
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const ((herm_meas.sub measurable_const).norm)
  let approx : ℕ → (Fin n → 𝒵) × 𝒵 → ℝ := fun m p ↦ f (u (km m p.1)) p.2
  have happrox_meas : ∀ m : ℕ, Measurable (approx m) := fun m s hs ↦ by
    have hpre : (approx m) ⁻¹' s =
        ⋃ k : ℕ, (Prod.fst ⁻¹' {S : Fin n → 𝒵 | km m S = k}) ∩
          (Prod.snd ⁻¹' ((fun z ↦ f (u k) z) ⁻¹' s)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, approx]
      exact ⟨fun hps ↦ ⟨km m p.1, rfl, hps⟩, fun ⟨k, hk, hps⟩ ↦ hk ▸ hps⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      ((hkm_meas m k).preimage measurable_fst).inter
        (((hf_meas (u k) (hu_mem k)) hs).preimage measurable_snd)
  have htend : Tendsto approx atTop (𝓝 fun p : (Fin n → 𝒵) × 𝒵 ↦ f (uniqueERM f W p.1) p.2) := by
    rw [tendsto_pi_nhds]
    intro p
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hbound : ∀ m : ℕ,
        ‖approx m p - f (uniqueERM f W p.1) p.2‖ ≤ L * ((1 : ℝ) / ((m : ℝ) + 1)) := fun m ↦ by
      rw [Real.norm_eq_abs]
      have hmem1 : u (km m p.1) ∈ W := hu_mem (km m p.1)
      have hmem2 : uniqueERM f W p.1 ∈ W :=
        uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip p.1
      have hfind := Nat.find_spec (hex m p.1)
      have hlip_p := hf_lip p.2 (u (km m p.1)) hmem1 (uniqueERM f W p.1) hmem2
      rw [norm_sub_rev] at hlip_p
      exact hlip_p.trans (mul_le_mul_of_nonneg_left hfind.le hL.le)
    have htend_rhs : Tendsto (fun m : ℕ ↦ L * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
    exact squeeze_zero (fun m ↦ norm_nonneg _) hbound htend_rhs
  exact measurable_of_tendsto_metrizable happrox_meas htend

/-- Measurability of the leave-in sample loss `S ↦ f (uniqueERM f W S) (S i)` for every
`i : Fin n`. -/
theorem measurable_loss_comp_uniqueERM [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L) (i : Fin n) :
    Measurable (fun S : Fin n → 𝒵 ↦ f (uniqueERM f W S) (S i)) :=
  (measurable_loss_prod_uniqueERM hW_comp hn h).comp
    (measurable_id.prodMk (measurable_pi_apply i))

end Measurability

/-! ### 3. Uniform Stability, Expected Excess Risk, and L1 Estimation Error -/

section StabilityAndExpectation

variable {d n : ℕ} {𝒵 : Type*}

/-- Uniform stability of the unique empirical risk minimizer: replacing coordinate `i` of sample
`S` by `z` moves `uniqueERM f W S` by at most `4 * L / (σ * n)`. -/
theorem norm_uniqueERM_update_sub_le {W : Set (EuclideanSpace ℝ (Fin d))}
    (hn : 1 ≤ n) (hW_comp : IsCompact W) (hW_ne : W.Nonempty) (hW_conv : Convex ℝ W)
    {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hf_sc : ∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z))
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (S : Fin n → 𝒵) (i : Fin n) (z : 𝒵) :
    ‖uniqueERM f W (Function.update S i z) - uniqueERM f W S‖ ≤ 4 * L / (σ * (n : ℝ)) := by
  let S' := Function.update S i z
  let wHat := uniqueERM f W S
  let wHat' := uniqueERM f W S'
  have herm := isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S
  have herm' := isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL hf_sc hf_lip S'
  have hwHat : wHat ∈ W := (isERM_iff.mp herm).1
  have hwHat' : wHat' ∈ W := (isERM_iff.mp herm').1
  have hsc := strongConvexWithSeminorm_empiricalRisk_one hn hf_sc S
  have hsc' := strongConvexWithSeminorm_empiricalRisk_one hn hf_sc S'
  have hq1 := psdSeminorm_sub_erm_sq_le hW_conv hσ hsc herm hwHat'
  have hq2 := psdSeminorm_sub_erm_sq_le hW_conv hσ hsc' herm' hwHat
  rw [psdSeminormSq_one] at hq1 hq2
  rw [norm_sub_rev] at hq2
  have hsum_qg : ‖wHat' - wHat‖ ^ 2 + ‖wHat' - wHat‖ ^ 2 ≤
      (4 / σ) * ((empiricalRisk f S wHat' - empiricalRisk f S wHat) +
        (empiricalRisk f S' wHat - empiricalRisk f S' wHat')) := by
    linarith [hq1, hq2]
  have hdiff_emp :
      (empiricalRisk f S wHat' - empiricalRisk f S wHat) +
        (empiricalRisk f S' wHat - empiricalRisk f S' wHat') =
      (n : ℝ)⁻¹ * ((f wHat' (S i) - f wHat (S i)) - (f wHat' z - f wHat z)) := by
    simp only [empiricalRisk_apply, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [S', Function.update_self]; ring
    · intro k _ hki; simp [S', Function.update_of_ne hki]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hterm1 : |f wHat' (S i) - f wHat (S i)| ≤ L * ‖wHat' - wHat‖ :=
    hf_lip (S i) wHat' hwHat' wHat hwHat
  have hterm2 : |f wHat' z - f wHat z| ≤ L * ‖wHat' - wHat‖ :=
    hf_lip z wHat' hwHat' wHat hwHat
  have hrhs_le : (n : ℝ)⁻¹ * ((f wHat' (S i) - f wHat (S i)) - (f wHat' z - f wHat z)) ≤
      (n : ℝ)⁻¹ * (2 * L * ‖wHat' - wHat‖) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hterm1).2, (abs_le.mp hterm2).1])
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hquad : 2 * ‖wHat' - wHat‖ ^ 2 ≤ (4 / σ) * ((n : ℝ)⁻¹ * (2 * L * ‖wHat' - wHat‖)) := by
    rw [← hdiff_emp] at hrhs_le
    have hmul := mul_le_mul_of_nonneg_left hrhs_le (by positivity : (0 : ℝ) ≤ 4 / σ)
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (norm_nonneg (wHat' - wHat)) with hzero | hpos
  · rw [← hzero]; positivity
  · have h1 : ‖wHat' - wHat‖ * ‖wHat' - wHat‖ ≤ (4 * L / (σ * (n : ℝ))) * ‖wHat' - wHat‖ := by
      have hrew1 : 2 * ‖wHat' - wHat‖ ^ 2 = 2 * (‖wHat' - wHat‖ * ‖wHat' - wHat‖) := by ring
      have hrew2 : (4 / σ) * ((n : ℝ)⁻¹ * (2 * L * ‖wHat' - wHat‖)) =
          2 * ((4 * L / (σ * (n : ℝ))) * ‖wHat' - wHat‖) := by
        field_simp [hσ.ne', hn_pos.ne']
      rw [hrew1, hrew2] at hquad
      linarith
    exact le_of_mul_le_mul_right h1 hpos

private lemma exists_diam_bound_of_isCompact {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW_comp : IsCompact W) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D := by
  obtain ⟨C, hC⟩ := hW_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨2 * max C 0, by positivity, fun u hu v hv ↦ ?_⟩
  have hu' : ‖u‖ ≤ max C 0 := by
    have := hC hu
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hv' : ‖v‖ ≤ max C 0 := by
    have := hC hv
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  calc
    ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    _ ≤ max C 0 + max C 0 := add_le_add hu' hv'
    _ = 2 * max C 0 := by ring

private lemma measurable_populationRisk_uniqueERM [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L) :
    Measurable (fun S : Fin n → 𝒵 ↦ ProbabilityTheory.populationRisk P f (uniqueERM f W S)) := by
  have : IsProbabilityMeasure P := (strongConvexLipCondition_iff.mp h).1
  have hprod := measurable_loss_prod_uniqueERM hW_comp hn h
  simpa only [ProbabilityTheory.populationRisk_apply] using
    (hprod.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private lemma abs_populationRisk_sub_le_mul_diam [MeasurableSpace 𝒵] {P : Measure 𝒵}
    [IsProbabilityMeasure P] {W : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {L D : ℝ} (hL : 0 ≤ L)
    (hf_int : ∀ w ∈ W, Integrable (fun z ↦ f w z) P)
    (hf_lip : ∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)
    (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ W) (hv : v ∈ W) :
    |ProbabilityTheory.populationRisk P f u - ProbabilityTheory.populationRisk P f v| ≤ L * D := by
  rw [ProbabilityTheory.populationRisk_apply, ProbabilityTheory.populationRisk_apply,
    ← integral_sub (hf_int u hu) (hf_int v hv)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    ∫ z, |f u z - f v z| ∂P ≤ ∫ _z : 𝒵, L * D ∂P :=
      integral_mono ((hf_int u hu).sub (hf_int v hv)).abs (integrable_const _) fun z ↦
        (hf_lip z u hu v hv).trans (mul_le_mul_of_nonneg_left (hD u hu v hv) hL)
    _ = L * D := by rw [integral_const, probReal_univ, one_smul]

private noncomputable def klzhTerm [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (W : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) (S : Fin n → 𝒵) : ℝ :=
  (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) -
    (f (uniqueERM f W S) (S i) - f wStar (S i))

private lemma integrable_loss_sub_update [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (i : Fin n) (S : Fin n → 𝒵) :
    Integrable (fun z ↦ f (uniqueERM f W (Function.update S i z)) z - f wStar z) P := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, hf_meas, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hprod := measurable_loss_prod_uniqueERM hW_comp hn h
  have hmeas : Measurable (fun z : 𝒵 ↦
      f (uniqueERM f W (Function.update S i z)) z - f wStar z) :=
    (hprod.comp (((measurable_update' (a := i)).comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_id)).sub (hf_meas wStar hwStar)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (L * D) (ae_of_all _ fun z ↦ ?_)
  have hm := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip (Function.update S i z)
  exact (hf_lip z _ hm _ hwStar).trans (mul_le_mul_of_nonneg_left (hD _ hm _ hwStar) hL.le)

private lemma klzhTerm_measurable [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) (i : Fin n) :
    Measurable (klzhTerm P f W wStar i) := by
  obtain ⟨hP, _, _, _, _, hf_meas, _, _, _⟩ := strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hprod_upd : Measurable (fun p : (Fin n → 𝒵) × 𝒵 ↦
      f (uniqueERM f W (Function.update p.1 i p.2)) p.2 - f wStar p.2) :=
    ((measurable_loss_prod_uniqueERM hW_comp hn h).comp
      ((measurable_update' (a := i)).prodMk measurable_snd)).sub
      ((hf_meas wStar hwStar).comp measurable_snd)
  have h1 := (hprod_upd.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have h2 := (measurable_loss_comp_uniqueERM hW_comp hn h i).sub
    ((hf_meas wStar hwStar).comp (measurable_pi_apply i))
  exact h1.sub h2

private lemma klzhTerm_abs_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (i : Fin n) (S : Fin n → 𝒵) :
    |klzhTerm P f W wStar i S| ≤ 2 * (L * D) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hbdd : ∀ (T : Fin n → 𝒵) (z : 𝒵), |f (uniqueERM f W T) z - f wStar z| ≤ L * D :=
    fun T z ↦ by
      have hm := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip T
      exact (hf_lip z _ hm _ hwStar).trans (mul_le_mul_of_nonneg_left (hD _ hm _ hwStar) hL.le)
  have h1 : |∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P| ≤ L * D := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      ∫ z, |f (uniqueERM f W (Function.update S i z)) z - f wStar z| ∂P
          ≤ ∫ _z : 𝒵, L * D ∂P :=
            integral_mono (integrable_loss_sub_update hW_comp hn h hwStar hD i S).abs
              (integrable_const _) fun z ↦ hbdd _ z
      _ = L * D := by rw [integral_const, probReal_univ, one_smul]
  calc
    |klzhTerm P f W wStar i S|
        ≤ |∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P| +
            |f (uniqueERM f W S) (S i) - f wStar (S i)| := abs_sub _ _
    _ ≤ L * D + L * D := add_le_add h1 (hbdd S (S i))
    _ = 2 * (L * D) := by ring

private lemma klzhTerm_condMeanZero [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (i : Fin n) (S : Fin n → 𝒵) :
    ∫ w : 𝒵, klzhTerm P f W wStar i (Function.update S i w) ∂P = 0 := by
  have : IsProbabilityMeasure P := (strongConvexLipCondition_iff.mp h).1
  have hrew : (fun w : 𝒵 ↦ klzhTerm P f W wStar i (Function.update S i w)) = fun w : 𝒵 ↦
      (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) -
        (f (uniqueERM f W (Function.update S i w)) w - f wStar w) := by
    ext w
    simp only [klzhTerm, Function.update_idem, Function.update_self]
  rw [hrew, integral_sub (integrable_const _)
      (integrable_loss_sub_update hW_comp hn h hwStar hD i S),
    integral_const, probReal_univ, one_smul, sub_self]

private lemma excessRisk_le_avg_klzhTerm_add [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (S : Fin n → 𝒵) :
    ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar ≤
      (n : ℝ)⁻¹ * (∑ i : Fin n, klzhTerm P f W wStar i S) + 4 * L ^ 2 / (σ * (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, hf_int, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmemS := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S
  have hsum_g : (n : ℝ)⁻¹ * ∑ i : Fin n, klzhTerm P f W wStar i S =
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) -
        (empiricalRisk f S (uniqueERM f W S) - empiricalRisk f S wStar) := by
    simp only [klzhTerm, Finset.sum_sub_distrib, mul_sub, empiricalRisk_apply]
  have herm_neg : 0 ≤ -(empiricalRisk f S (uniqueERM f W S) - empiricalRisk f S wStar) := by
    have hermS := isERM_uniqueERM hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S
    linarith [(isERM_iff.mp hermS).2 wStar hwStar]
  have h1 : Integrable (fun z ↦ f (uniqueERM f W S) z - f wStar z) P :=
    (hf_int _ hmemS).sub (hf_int wStar hwStar)
  have hpop_diff : ∀ i : Fin n,
      ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
          ProbabilityTheory.populationRisk P f wStar ≤
        (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) +
          4 * L ^ 2 / (σ * (n : ℝ)) := fun i ↦ by
    rw [ProbabilityTheory.populationRisk_apply, ProbabilityTheory.populationRisk_apply,
      ← integral_sub (hf_int _ hmemS) (hf_int wStar hwStar)]
    have hdiff_z :
        (∫ z, (f (uniqueERM f W S) z - f wStar z) ∂P) -
          (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) ≤
        4 * L ^ 2 / (σ * (n : ℝ)) := by
      rw [← integral_sub h1 (integrable_loss_sub_update hW_comp hn h hwStar hD i S)]
      calc
        ∫ z, (f (uniqueERM f W S) z - f wStar z -
            (f (uniqueERM f W (Function.update S i z)) z - f wStar z)) ∂P
            ≤ ∫ _z : 𝒵, 4 * L ^ 2 / (σ * (n : ℝ)) ∂P := by
              refine integral_mono
                (h1.sub (integrable_loss_sub_update hW_comp hn h hwStar hD i S))
                (integrable_const _) fun z ↦ ?_
              have hmSz := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip
                (Function.update S i z)
              have hrew : f (uniqueERM f W S) z - f wStar z -
                  (f (uniqueERM f W (Function.update S i z)) z - f wStar z) =
                  f (uniqueERM f W S) z - f (uniqueERM f W (Function.update S i z)) z := by ring
              rw [hrew]
              have hlip_z := (abs_le.mp (hf_lip z _ hmemS _ hmSz)).2
              have hstab := norm_uniqueERM_update_sub_le hn hW_comp hW_ne hW_conv hσ hL.le
                hf_sc hf_lip S i z
              rw [norm_sub_rev] at hstab
              exact hlip_z.trans ((mul_le_mul_of_nonneg_left hstab hL.le).trans_eq (by ring))
        _ = 4 * L ^ 2 / (σ * (n : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
    linarith
  have havg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpop_diff i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hn_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
  linarith [hsum_g, herm_neg, hmul]

/-- Expected excess risk bound via uniform stability:
`∫ S, (populationRisk P f (uniqueERM f W S) - populationRisk P f wStar) ∂P^⊗n ≤ 4 * L ^ 2 / (σ * n)`
for any `wStar ∈ W`. -/
theorem integral_excessRisk_uniqueERM_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W) :
    (∫ S, ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      4 * L ^ 2 / (σ * (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, hf_int, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_of_isCompact hW_comp
  have hpop_meas : Measurable (fun S ↦
      ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar) :=
    (measurable_populationRisk_uniqueERM hW_comp hn h).sub measurable_const
  have hpop_int : Integrable (fun S ↦
      ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar) μ := by
    refine Integrable.of_bound hpop_meas.aestronglyMeasurable (L * D) (ae_of_all _ fun S ↦ ?_)
    have hmem := uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S
    exact abs_populationRisk_sub_le_mul_diam hL.le hf_int hf_lip hD hmem hwStar
  have hg_int : ∀ i : Fin n, Integrable (klzhTerm P f W wStar i) μ := fun i ↦
    Integrable.of_bound (klzhTerm_measurable hW_comp hn h hwStar i).aestronglyMeasurable
      (2 * (L * D)) (ae_of_all _ fun S ↦ klzhTerm_abs_le hW_comp hn h hwStar hD i S)
  have hg_mean : ∀ i : Fin n, ∫ S, klzhTerm P f W wStar i S ∂μ = 0 := fun i ↦ by
    rw [← TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ P) i (hg_int i)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun S ↦
      klzhTerm_condMeanZero hW_comp hn h hwStar hD i S)
  have hrhs_int : Integrable (fun S : Fin n → 𝒵 ↦
      (n : ℝ)⁻¹ * (∑ i : Fin n, klzhTerm P f W wStar i S) + 4 * L ^ 2 / (σ * (n : ℝ))) μ :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).const_mul _).add (integrable_const _)
  calc
    ∫ S, (ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar) ∂μ
        ≤ ∫ S, ((n : ℝ)⁻¹ * (∑ i : Fin n, klzhTerm P f W wStar i S) +
            4 * L ^ 2 / (σ * (n : ℝ))) ∂μ :=
          integral_mono hpop_int hrhs_int fun S ↦
            excessRisk_le_avg_klzhTerm_add hW_comp hn h hwStar hD S
    _ = 4 * L ^ 2 / (σ * (n : ℝ)) := by
          rw [integral_add ((integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).const_mul _)
              (integrable_const _),
            integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hg_int i,
            integral_const, probReal_univ, one_smul]
          simp [hg_mean]

/-- $L^1$ estimation error bound for `uniqueERM`:
`∫ S, ‖uniqueERM f W S - wStar‖ ∂P^⊗n ≤ 4 * L / (σ * √n)`. -/
theorem integral_norm_uniqueERM_sub_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar) :
    (∫ S, ‖uniqueERM f W S - wStar‖ ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      4 * L / (σ * Real.sqrt (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, hf_int, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨D, _, hD⟩ := exists_diam_bound_of_isCompact hW_comp
  have hwStar : wStar ∈ W := (isPopMinimizer_iff.mp hmin).1
  have hmem_erm : ∀ S, uniqueERM f W S ∈ W :=
    uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip
  have hloc := hasLocalNormCondition_of_strongConvexLipCondition hn h
  have hE_eq : expectedMatrix P (fun _ : Fin n → 𝒵 ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    ext i j; rw [expectedMatrix_apply, integral_const, probReal_univ, one_smul]
  have hmeas_norm : Measurable (fun S : Fin n → 𝒵 ↦ ‖uniqueERM f W S - wStar‖) :=
    ((measurable_uniqueERM hW_comp hn h).sub measurable_const).norm
  have hint_norm : Integrable (fun S : Fin n → 𝒵 ↦ ‖uniqueERM f W S - wStar‖) μ :=
    Integrable.of_bound hmeas_norm.aestronglyMeasurable D (ae_of_all _ fun S ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hD _ (hmem_erm S) _ hwStar)
  have hint_sq : Integrable (fun S : Fin n → 𝒵 ↦ ‖uniqueERM f W S - wStar‖ ^ 2) μ :=
    Integrable.of_bound (hmeas_norm.pow_const 2).aestronglyMeasurable (D ^ 2)
      (ae_of_all _ fun S ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD _ (hmem_erm S) _ hwStar) 2)
  have hpop_int : Integrable (fun S : Fin n → 𝒵 ↦
      ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar) μ :=
    Integrable.of_bound ((measurable_populationRisk_uniqueERM hW_comp hn h).sub
      measurable_const).aestronglyMeasurable (L * D) (ae_of_all _ fun S ↦
        abs_populationRisk_sub_le_mul_diam hL.le hf_int hf_lip hD (hmem_erm S) hwStar)
  have hint_qg : (σ / 4) * ∫ S, ‖uniqueERM f W S - wStar‖ ^ 2 ∂μ ≤
      ∫ S, (ProbabilityTheory.populationRisk P f (uniqueERM f W S) -
        ProbabilityTheory.populationRisk P f wStar) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_sq.const_mul _) hpop_int fun S ↦ ?_
    have hqg := populationRisk_minimizer_add_seminorm_le hloc hmin (hmem_erm S)
    rw [hE_eq, psdSeminormSq_one] at hqg
    linarith
  have hint_sq_le : ∫ S, ‖uniqueERM f W S - wStar‖ ^ 2 ∂μ ≤ 16 * L ^ 2 / (σ ^ 2 * (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left
      (hint_qg.trans (integral_excessRisk_uniqueERM_le hW_comp hn h hwStar))
      (by positivity : (0 : ℝ) ≤ 4 / σ)
    have h4 : 4 / σ * (σ / 4 * ∫ S, ‖uniqueERM f W S - wStar‖ ^ 2 ∂μ) =
        ∫ S, ‖uniqueERM f W S - wStar‖ ^ 2 ∂μ := by field_simp [hσ.ne']
    have hrhs : 4 / σ * (4 * L ^ 2 / (σ * (n : ℝ))) = 16 * L ^ 2 / (σ ^ 2 * (n : ℝ)) := by ring
    rwa [h4, hrhs] at hmul
  let I : ℝ := ∫ S, ‖uniqueERM f W S - wStar‖ ^ 2 ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hcs : ∫ S, ‖uniqueERM f W S - wStar‖ ∂μ ≤ Real.sqrt I := by
    have hamgm : ∀ c : ℝ, 0 < c →
        ∫ S, ‖uniqueERM f W S - wStar‖ ∂μ ≤ c / 2 + I / (2 * c) := fun c hc ↦ by
      have hpt : ∀ S : Fin n → 𝒵,
          ‖uniqueERM f W S - wStar‖ ≤ c / 2 + ‖uniqueERM f W S - wStar‖ ^ 2 / (2 * c) := fun S ↦ by
        have h2c : 2 * c * ‖uniqueERM f W S - wStar‖ ≤ c ^ 2 + ‖uniqueERM f W S - wStar‖ ^ 2 := by
          nlinarith [sq_nonneg (‖uniqueERM f W S - wStar‖ - c)]
        calc ‖uniqueERM f W S - wStar‖ ≤ (c ^ 2 + ‖uniqueERM f W S - wStar‖ ^ 2) / (2 * c) :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mpr (by linarith)
          _ = c / 2 + ‖uniqueERM f W S - wStar‖ ^ 2 / (2 * c) := by
              have hc_ne : c ≠ 0 := hc.ne'; field_simp
      have hint_rhs : Integrable
          (fun S : Fin n → 𝒵 ↦ c / 2 + ‖uniqueERM f W S - wStar‖ ^ 2 / (2 * c)) μ :=
        (integrable_const _).add (hint_sq.div_const _)
      refine (integral_mono hint_norm hint_rhs hpt).trans_eq ?_
      rw [integral_add (integrable_const _) (hint_sq.div_const _), integral_const, probReal_univ,
        one_smul, integral_div]
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · rw [← hI0, Real.sqrt_zero]; by_contra! hpos
      have hbad := hamgm (∫ S, ‖uniqueERM f W S - wStar‖ ∂μ) hpos
      rw [← hI0, zero_div, add_zero] at hbad; linarith
    · refine (hamgm (Real.sqrt I) (Real.sqrt_pos.mpr hI_pos)).trans_eq ?_
      have hsqI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_nn
      have hne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
      field_simp; nlinarith [hsqI]
  refine hcs.trans ((Real.sqrt_le_sqrt hint_sq_le).trans_eq ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_rew : 16 * L ^ 2 / (σ ^ 2 * (n : ℝ)) = (4 * L / (σ * Real.sqrt (n : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  rw [hsq_rew, Real.sqrt_sq (by positivity)]

end StabilityAndExpectation

/-! ### 4. Klochkov--Zhivotovskiy High-Probability Excess Risk Bound (`eq:klzh`) -/

section KlochkovZhivotovskiy

variable {d n : ℕ} {𝒵 : Type*}

/-- Explicit positive universal constant in the Klochkov--Zhivotovskiy stability-based excess risk
bound (`eq:klzh`). -/
noncomputable def klzhCoeff : ℝ := 6528 * Real.exp 1 + 8

/-- Definitional expansion of `klzhCoeff`. -/
theorem klzhCoeff_def : klzhCoeff = 6528 * Real.exp 1 + 8 := by rfl

/-- Positivity of `klzhCoeff`. -/
theorem klzhCoeff_pos : 0 < klzhCoeff := by
  rw [klzhCoeff_def]; positivity

private lemma nat_clog_two_le_three_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  let c : ℕ := Nat.clog 2 n
  have hlt2 : 2 < Real.log 2 * 3 := by linarith [Real.log_two_gt_d9]
  rcases Nat.lt_trichotomy c 2 with hc1 | hc2 | hc3
  · have hc0 : c = 1 := by
      have h1 : 1 ≤ c := Nat.clog_pos (by norm_num) hn
      omega
    change (c : ℝ) ≤ 3 * Real.log (n : ℝ)
    rw [hc0, Nat.cast_one]
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  · change (c : ℝ) ≤ 3 * Real.log (n : ℝ)
    rw [hc2, Nat.cast_ofNat]
    have hpow_lt : 2 < n := by
      have hlt := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp (show 1 < c by omega)
      simpa using hlt
    have hlog3 : Real.log 3 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hpow_lt)
    linarith [Real.log_three_gt_d9]
  · have hpow_lt : (2 : ℝ) ^ (c - 1) < (n : ℝ) := by
      have hlt := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp (show c - 1 < c by omega)
      exact_mod_cast hlt
    have hlog_pow : ((c - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hpow_lt
      rwa [Real.log_pow] at h1
    have h2c : (2 : ℝ) * (c : ℝ) ≤ 3 * ((c - 1 : ℕ) : ℝ) := by
      have hc_ge3 : 3 ≤ c := hc3
      have : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ c)
      rw [this]
      have : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith
    have hlog_comb : (c : ℝ) ≤ 3 * (((c - 1 : ℕ) : ℝ) * Real.log 2) := by
      have hc_nn : (0 : ℝ) ≤ (c - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith [hlt2, h2c]
    linarith

private lemma nat_clog_two_max_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (max n 2) : ℝ) ≤ 3 * max 1 (Real.log (n : ℝ)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hclog : Nat.clog 2 (max 1 2) = 1 := by decide
    rw [hclog]
    norm_num [Real.log_one]
  · have hn_ge2 : 2 ≤ n := hn2
    rw [Nat.max_eq_left hn_ge2]
    exact (nat_clog_two_le_three_log hn_ge2).trans
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num))

private lemma klzhTerm_boundedDiff [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ W)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D)
    (i j : Fin n) (S : Fin n → 𝒵) (w : 𝒵) (hji : j ≠ i) :
    |klzhTerm P f W wStar i (Function.update S j w) - klzhTerm P f W wStar i S| ≤
      8 * L ^ 2 / (σ * (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  have hmem_erm : ∀ T, uniqueERM f W T ∈ W :=
    fun T ↦ uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip T
  let S' := Function.update S j w
  have hsub_t1 :
      (∫ z, (f (uniqueERM f W (Function.update S' i z)) z - f wStar z) ∂P) -
        (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P) =
      ∫ z, (f (uniqueERM f W (Function.update (Function.update S i z) j w)) z -
        f (uniqueERM f W (Function.update S i z)) z) ∂P := by
    rw [← integral_sub (integrable_loss_sub_update hW_comp hn h hwStar hD i S')
      (integrable_loss_sub_update hW_comp hn h hwStar hD i S)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [S', Function.update_comm hji]; ring
  have hterm1 :
      |(∫ z, (f (uniqueERM f W (Function.update S' i z)) z - f wStar z) ∂P) -
        (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P)| ≤
        4 * L ^ 2 / (σ * (n : ℝ)) := by
    rw [hsub_t1]
    have hint_diff : Integrable (fun z ↦
        f (uniqueERM f W (Function.update (Function.update S i z) j w)) z -
          f (uniqueERM f W (Function.update S i z)) z) P := by
      have heq : (fun z ↦ f (uniqueERM f W (Function.update (Function.update S i z) j w)) z -
          f (uniqueERM f W (Function.update S i z)) z) = fun z ↦
          (f (uniqueERM f W (Function.update S' i z)) z - f wStar z) -
            (f (uniqueERM f W (Function.update S i z)) z - f wStar z) := by
        ext z; simp only [S', Function.update_comm hji]; ring
      rw [heq]
      exact (integrable_loss_sub_update hW_comp hn h hwStar hD i S').sub
        (integrable_loss_sub_update hW_comp hn h hwStar hD i S)
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |f (uniqueERM f W (Function.update (Function.update S i z) j w)) z -
          f (uniqueERM f W (Function.update S i z)) z| ∂P
          ≤ ∫ _z : 𝒵, 4 * L ^ 2 / (σ * (n : ℝ)) ∂P :=
            integral_mono hint_diff.abs (integrable_const _) fun z ↦
              (hf_lip z _ (hmem_erm _) _ (hmem_erm _)).trans ((mul_le_mul_of_nonneg_left
                (norm_uniqueERM_update_sub_le hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip
                  (Function.update S i z) j w) hL.le).trans_eq (by ring))
      _ = 4 * L ^ 2 / (σ * (n : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
  have hterm2 :
      |(f (uniqueERM f W S') (S' i) - f wStar (S' i)) -
        (f (uniqueERM f W S) (S i) - f wStar (S i))| ≤ 4 * L ^ 2 / (σ * (n : ℝ)) := by
    have hSi : S' i = S i := Function.update_of_ne hji.symm w S
    rw [hSi, show (f (uniqueERM f W S') (S i) - f wStar (S i)) -
        (f (uniqueERM f W S) (S i) - f wStar (S i)) =
        f (uniqueERM f W S') (S i) - f (uniqueERM f W S) (S i) by ring]
    exact (hf_lip (S i) _ (hmem_erm _) _ (hmem_erm _)).trans ((mul_le_mul_of_nonneg_left
      (norm_uniqueERM_update_sub_le hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip S j w)
      hL.le).trans_eq (by ring))
  have heq_g : klzhTerm P f W wStar i S' - klzhTerm P f W wStar i S =
      ((∫ z, (f (uniqueERM f W (Function.update S' i z)) z - f wStar z) ∂P) -
        (∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P)) -
      ((f (uniqueERM f W S') (S' i) - f wStar (S' i)) -
        (f (uniqueERM f W S) (S i) - f wStar (S i))) := by
    dsimp only [klzhTerm]; ring
  rw [heq_g]
  exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma klzhTerm_topBound [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {D : ℝ} (hD : ∀ u ∈ W, ∀ v ∈ W, ‖u - v‖ ≤ D) (i : Fin n) (w : 𝒵) :
    |∫ S, klzhTerm P f W wStar i (Function.update S i w) ∂(Measure.pi fun _ : Fin n ↦ P)| ≤
      12 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, hf_meas, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  have hwStar : wStar ∈ W := (isPopMinimizer_iff.mp hmin).1
  have hprod_meas := measurable_loss_prod_uniqueERM hW_comp hn h
  have hmem_erm : ∀ T, uniqueERM f W T ∈ W :=
    fun T ↦ uniqueERM_mem hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip T
  let T1 : (Fin n → 𝒵) → ℝ := fun S ↦
    ∫ z, (f (uniqueERM f W (Function.update S i z)) z - f wStar z) ∂P
  let T2 : (Fin n → 𝒵) → ℝ := fun S ↦ f (uniqueERM f W (Function.update S i w)) w - f wStar w
  have hdiff_bdd : ∀ (T : Fin n → 𝒵) (z : 𝒵), |f (uniqueERM f W T) z - f wStar z| ≤ L * D :=
    fun T z ↦ (hf_lip z _ (hmem_erm T) _ hwStar).trans
      (mul_le_mul_of_nonneg_left (hD _ (hmem_erm T) _ hwStar) hL.le)
  have hT1_meas : Measurable T1 := by
    have hp : Measurable (fun p : (Fin n → 𝒵) × 𝒵 ↦
        f (uniqueERM f W (Function.update p.1 i p.2)) p.2 - f wStar p.2) :=
      (hprod_meas.comp ((measurable_update' (a := i)).prodMk measurable_snd)).sub
        ((hf_meas wStar hwStar).comp measurable_snd)
    exact (hp.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hT1_int : Integrable T1 μ := by
    refine Integrable.of_bound hT1_meas.aestronglyMeasurable (L * D) (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |f (uniqueERM f W (Function.update S i z)) z - f wStar z| ∂P
          ≤ ∫ _z : 𝒵, L * D ∂P := integral_mono
            (integrable_loss_sub_update hW_comp hn h hwStar hD i S).abs
            (integrable_const _) fun z ↦ hdiff_bdd _ z
      _ = L * D := by rw [integral_const, probReal_univ, one_smul]
  have hT2_int : Integrable T2 μ := by
    have hT2_meas : Measurable T2 := (hprod_meas.comp (((measurable_update' (a := i)).comp
      (measurable_id.prodMk measurable_const)).prodMk measurable_const)).sub measurable_const
    exact Integrable.of_bound hT2_meas.aestronglyMeasurable (L * D)
      (ae_of_all _ fun S ↦ hdiff_bdd _ w)
  have hrew_g : (fun S : Fin n → 𝒵 ↦ klzhTerm P f W wStar i (Function.update S i w)) =
      fun S ↦ T1 S - T2 S := by
    ext S; simp only [klzhTerm, T1, T2, Function.update_idem, Function.update_self]
  change |∫ S, klzhTerm P f W wStar i (Function.update S i w) ∂μ| ≤
    12 * L ^ 2 / (σ * Real.sqrt (n : ℝ))
  rw [hrew_g, integral_sub hT1_int hT2_int]
  have hnorm_meas : Measurable (fun S : Fin n → 𝒵 ↦ ‖uniqueERM f W S - wStar‖) :=
    ((measurable_uniqueERM hW_comp hn h).sub measurable_const).norm
  have hnorm_int : Integrable (fun S : Fin n → 𝒵 ↦ ‖uniqueERM f W S - wStar‖) μ :=
    Integrable.of_bound hnorm_meas.aestronglyMeasurable
      D (ae_of_all _ fun S ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hD _ (hmem_erm S) _ hwStar)
  have hprod_n : Measurable (fun p : (Fin n → 𝒵) × 𝒵 ↦
      L * ‖uniqueERM f W (Function.update p.1 i p.2) - wStar‖) := measurable_const.mul
    (((measurable_uniqueERM hW_comp hn h).comp (measurable_update' (a := i))).sub
      measurable_const).norm
  have hint_z_n : ∀ S : Fin n → 𝒵,
      Integrable (fun z : 𝒵 ↦ L * ‖uniqueERM f W (Function.update S i z) - wStar‖) P := fun S ↦
    Integrable.of_bound (hprod_n.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (L * D) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hD _ (hmem_erm _) _ hwStar) hL.le)
  have hint_norm_upd : Integrable
      (fun S : Fin n → 𝒵 ↦ ∫ z, L * ‖uniqueERM f W (Function.update S i z) - wStar‖ ∂P) μ := by
    have hm := (hprod_n.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    refine Integrable.of_bound hm.aestronglyMeasurable (L * D) (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    calc ∫ z, L * ‖uniqueERM f W (Function.update S i z) - wStar‖ ∂P ≤ ∫ _z : 𝒵, L * D ∂P :=
          integral_mono (hint_z_n S) (integrable_const _) fun z ↦
            mul_le_mul_of_nonneg_left (hD _ (hmem_erm _) _ hwStar) hL.le
      _ = L * D := by rw [integral_const, probReal_univ, one_smul]
  have hT1_bound : |∫ S, T1 S ∂μ| ≤ 4 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt : ∀ S : Fin n → 𝒵,
        |T1 S| ≤ ∫ z, L * ‖uniqueERM f W (Function.update S i z) - wStar‖ ∂P := fun S ↦
      (abs_integral_le_integral_abs).trans (integral_mono
        (integrable_loss_sub_update hW_comp hn h hwStar hD i S).abs (hint_z_n S)
        fun z ↦ hf_lip z _ (hmem_erm _) _ hwStar)
    calc ∫ S, |T1 S| ∂μ ≤ ∫ S, ∫ z, L * ‖uniqueERM f W (Function.update S i z) - wStar‖ ∂P ∂μ :=
          integral_mono hT1_int.abs hint_norm_upd hpt
      _ = L * ∫ S, ∫ z, ‖uniqueERM f W (Function.update S i z) - wStar‖ ∂P ∂μ := by
          simp_rw [integral_const_mul]
      _ = L * ∫ S, ‖uniqueERM f W S - wStar‖ ∂μ := by
          congr 1; exact TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ P) i hnorm_int
      _ ≤ L * (4 * L / (σ * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (integral_norm_uniqueERM_sub_le hW_comp hn h hmin) hL.le
      _ = 4 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by ring
  have hT2_bound : |∫ S, T2 S ∂μ| ≤ 8 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hpt : ∀ S : Fin n → 𝒵,
        |T2 S| ≤ 4 * L ^ 2 / (σ * (n : ℝ)) + L * ‖uniqueERM f W S - wStar‖ := fun S ↦ by
      have h1 : |f (uniqueERM f W (Function.update S i w)) w - f (uniqueERM f W S) w| ≤
          4 * L ^ 2 / (σ * (n : ℝ)) :=
        (hf_lip w _ (hmem_erm _) _ (hmem_erm S)).trans
          ((mul_le_mul_of_nonneg_left (norm_uniqueERM_update_sub_le hn hW_comp hW_ne hW_conv
            hσ hL.le hf_sc hf_lip S i w) hL.le).trans_eq (by ring))
      rw [show T2 S = (f (uniqueERM f W (Function.update S i w)) w - f (uniqueERM f W S) w) +
          (f (uniqueERM f W S) w - f wStar w) by dsimp only [T2]; ring]
      exact (abs_add_le _ _).trans (add_le_add h1 (hf_lip w _ (hmem_erm S) _ hwStar))
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    have hinv_le : 4 * L ^ 2 / (σ * (n : ℝ)) ≤ 4 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by
      have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqrt_le_n hσ.le)
    calc ∫ S, |T2 S| ∂μ ≤ ∫ S, (4 * L ^ 2 / (σ * (n : ℝ)) + L * ‖uniqueERM f W S - wStar‖) ∂μ :=
          integral_mono hT2_int.abs ((integrable_const _).add (hnorm_int.const_mul L)) hpt
      _ = 4 * L ^ 2 / (σ * (n : ℝ)) + L * ∫ S, ‖uniqueERM f W S - wStar‖ ∂μ := by
          rw [integral_add (integrable_const _) (hnorm_int.const_mul L),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 4 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) + L * (4 * L / (σ * Real.sqrt (n : ℝ))) :=
          add_le_add hinv_le (mul_le_mul_of_nonneg_left
            (integral_norm_uniqueERM_sub_le hW_comp hn h hmin) hL.le)
      _ = 8 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by ring
  calc |∫ S, T1 S ∂μ - ∫ S, T2 S ∂μ| ≤ |∫ S, T1 S ∂μ| + |∫ S, T2 S ∂μ| := abs_sub _ _
    _ ≤ 4 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) + 8 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) :=
        add_le_add hT1_bound hT2_bound
    _ = 12 * L ^ 2 / (σ * Real.sqrt (n : ℝ)) := by ring

private theorem klochkovZhivotovskiy_excessRisk_core [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat -
            ProbabilityTheory.populationRisk P f wStar ≤
          (3264 * Real.exp 1 + 4) * L ^ 2 *
            (max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ))) /
            (σ * (n : ℝ)) := by
  obtain ⟨hP, hW_ne, hW_conv, hσ, hL, _, _, hf_sc, hf_lip⟩ :=
    strongConvexLipCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  let μ : Measure (Fin n → 𝒵) := Measure.pi fun _ : Fin n ↦ P
  have hwStar : wStar ∈ W := (isPopMinimizer_iff.mp hmin).1
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_of_isCompact hW_comp
  let g : Fin n → (Fin n → 𝒵) → ℝ := klzhTerm P f W wStar
  let B : ℝ := 2 * (L * D)
  let β : ℝ := 8 * L ^ 2 / (σ * (n : ℝ))
  let Mtop : ℝ := 12 * L ^ 2 / (σ * Real.sqrt (n : ℝ))
  let q : ℝ := max 2 (Real.log (1 / δ))
  have hq : 2 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hmom := ProbabilityTheory.moment_sum_condMeanZero_boundedDiff_of_topBound
    (fun _ : Fin n ↦ P) (klzhTerm_measurable hW_comp hn h hwStar)
    (by positivity : 0 ≤ B) (by positivity : 0 ≤ Mtop) (by positivity : 0 ≤ β)
    (klzhTerm_abs_le hW_comp hn h hwStar hD)
    (klzhTerm_topBound hW_comp hn h hmin hD)
    (fun i j S w hji ↦ klzhTerm_boundedDiff hW_comp hn h hwStar hD i j S w hji)
    (klzhTerm_condMeanZero hW_comp hn h hwStar hD) hq
  let R : ℝ :=
    (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * ProbabilityTheory.bblmKappa * q * (n : ℝ)) * (2 * Mtop) +
      32 * ProbabilityTheory.bblmKappa * q * (n : ℝ) * β * (Nat.clog 2 (max n 2) : ℝ)
  have hκ_pos : 0 < ProbabilityTheory.bblmKappa := ProbabilityTheory.bblmKappa_pos
  have hκ_le : ProbabilityTheory.bblmKappa ≤ 2 := ProbabilityTheory.bblmKappa_le_two
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hclog_pos : (0 : ℝ) < (Nat.clog 2 (max n 2) : ℝ) := by
    exact_mod_cast Nat.clog_pos (by norm_num) (by omega : 1 < max n 2)
  have hR_pos : 0 < R := add_pos (by dsimp only [Mtop]; positivity) (by dsimp only [β]; positivity)
  have hsum_meas : Measurable (fun S : Fin n → 𝒵 ↦ ∑ i : Fin n, g i S) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ klzhTerm_measurable hW_comp hn h hwStar i
  have hsum_pow_int : Integrable (fun S : Fin n → 𝒵 ↦ |∑ i : Fin n, g i S| ^ q) μ := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp hsum_meas).pow_const q).aestronglyMeasurable
      (((n : ℝ) * B) ^ q) (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
    calc |∑ i : Fin n, g i S| ≤ ∑ i : Fin n, |g i S| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ klzhTerm_abs_le hW_comp hn h hwStar hD i S
      _ = (n : ℝ) * B := by simp
  have hint_pow_le : ∫ S, |∑ i : Fin n, g i S| ^ q ∂μ ≤ R ^ q := by
    have h0 : 0 ≤ ∫ S, |∑ i : Fin n, g i S| ^ q ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg h0 (1 / q)) hmom hq0.le
    rwa [← Real.rpow_mul h0, one_div_mul_cancel hq0.ne', Real.rpow_one] at hrp
  let thr : ℝ := Real.exp 1 * R
  have hthr_pos : 0 < thr := mul_pos (Real.exp_pos 1) hR_pos
  let E : Set (Fin n → 𝒵) := {S | |∑ i : Fin n, g i S| ≤ thr}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (continuous_abs.measurable.comp hsum_meas) measurable_const
  have hmarkov : μ Eᶜ ≤ ENNReal.ofReal δ := by
    have hsub : Eᶜ ⊆ {S | thr ^ q ≤ |∑ i : Fin n, g i S| ^ q} := fun S hS ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS
      exact Real.rpow_le_rpow hthr_pos.le hS.le hq0.le
    have hmul := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun S ↦ Real.rpow_nonneg (abs_nonneg _) q) hsum_pow_int (thr ^ q)
    have h1 : Real.exp q * μ.real Eᶜ * R ^ q ≤ 1 * R ^ q := by
      have hthr_q : thr ^ q = Real.exp q * R ^ q := by
        dsimp only [thr]; rw [Real.mul_rpow (Real.exp_pos 1).le hR_pos.le, Real.exp_one_rpow]
      calc Real.exp q * μ.real Eᶜ * R ^ q = thr ^ q * μ.real Eᶜ := by rw [hthr_q]; ring
        _ ≤ thr ^ q * μ.real {S | thr ^ q ≤ |∑ i : Fin n, g i S| ^ q} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg hthr_pos.le q)
        _ ≤ ∫ S, |∑ i : Fin n, g i S| ^ q ∂μ := hmul
        _ ≤ 1 * R ^ q := by linarith
    have h_expq : μ.real Eᶜ ≤ Real.exp (-q) := by
      have h1' : Real.exp q * μ.real Eᶜ ≤ 1 :=
        le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hR_pos q)
      rw [Real.exp_neg, ← one_div]
      exact (le_div_iff₀ (Real.exp_pos q)).mpr (by linarith)
    have hle_δ : μ.real Eᶜ ≤ δ := h_expq.trans (by
      have hlog_le : Real.log (1 / δ) ≤ q := le_max_right _ _
      calc Real.exp (-q) ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv])
    rw [← ofReal_measureReal (s := Eᶜ)]
    exact ENNReal.ofReal_le_ofReal hle_δ
  have hE_ge : 1 - ENNReal.ofReal δ ≤ μ E := by
    rw [show μ E = 1 - μ Eᶜ by simpa [compl_compl] using prob_compl_eq_one_sub hE_meas.compl]
    exact tsub_le_tsub_left hmarkov 1
  have hR_bound : thr / (n : ℝ) + 4 * L ^ 2 / (σ * (n : ℝ)) ≤
      (3264 * Real.exp 1 + 4) * L ^ 2 *
        (max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ))) / (σ * (n : ℝ)) := by
    let Ln : ℝ := max 1 (Real.log (n : ℝ))
    let Ld : ℝ := max 1 (Real.log (1 / δ))
    have hLn1 : 1 ≤ Ln := le_max_left _ _
    have hLd1 : 1 ≤ Ld := le_max_left _ _
    have hq_le : q ≤ 2 * Ld := by
      dsimp only [q, Ld]
      rcases le_total (Real.log (1 / δ)) 1 with hle1 | hgt1
      · have hle2 : Real.log (1 / δ) ≤ 2 := hle1.trans (by norm_num)
        rw [max_eq_left hle2, max_eq_left hle1]; norm_num
      · rw [max_eq_right hgt1]
        exact max_le (by linarith) (by linarith)
    have h2q_le : (2 : ℝ) ^ (1 / q) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hq0).mpr (by linarith))).trans_eq
        (Real.rpow_one 2)
    have hsqrt_kap : Real.sqrt (2 * ProbabilityTheory.bblmKappa * q * (n : ℝ)) ≤
        2 * Real.sqrt q * Real.sqrt (n : ℝ) := by
      have h1 : 2 * ProbabilityTheory.bblmKappa * q * (n : ℝ) ≤
          (2 * Real.sqrt q * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hn_pos.le]
        have : 0 ≤ q * (n : ℝ) := by positivity
        nlinarith [hκ_le]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt_q_le : Real.sqrt q ≤ q := Real.sqrt_le_iff.mpr ⟨hq0.le, by nlinarith⟩
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hterm1_le :
        (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * ProbabilityTheory.bblmKappa * q * (n : ℝ)) *
          (2 * Mtop) / (n : ℝ) ≤ 192 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
      calc (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * ProbabilityTheory.bblmKappa * q * (n : ℝ)) *
            (2 * Mtop) / (n : ℝ)
          ≤ 2 * (2 * Real.sqrt q * Real.sqrt (n : ℝ)) * (2 * Mtop) / (n : ℝ) := by gcongr
        _ = 96 * Real.sqrt q * L ^ 2 / (σ * (n : ℝ)) := by
            dsimp only [Mtop]; field_simp [hσ.ne', hn_pos.ne', hsqrt_n_pos.ne']; ring
        _ ≤ 96 * q * L ^ 2 / (σ * (n : ℝ)) := by gcongr
        _ ≤ 96 * (2 * Ld) * L ^ 2 / (σ * (n : ℝ)) := by gcongr
        _ = 192 * L ^ 2 * (1 * Ld) / (σ * (n : ℝ)) := by ring
        _ ≤ 192 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by gcongr
    have hterm2_le :
        32 * ProbabilityTheory.bblmKappa * q * (n : ℝ) * β *
            (Nat.clog 2 (max n 2) : ℝ) / (n : ℝ) ≤ 3072 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
      have hclog := nat_clog_two_max_le hn
      calc 32 * ProbabilityTheory.bblmKappa * q * (n : ℝ) * β *
            (Nat.clog 2 (max n 2) : ℝ) / (n : ℝ)
          ≤ 32 * 2 * (2 * Ld) * (n : ℝ) * β * (3 * Ln) / (n : ℝ) := by gcongr
        _ = 3072 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
            dsimp only [β]; field_simp [hσ.ne', hn_pos.ne']; ring
    have hR_div : R / (n : ℝ) ≤ 3264 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
      dsimp only [R]; rw [add_div]
      linarith [hterm1_le, hterm2_le, show 192 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) +
          3072 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) =
        3264 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) by ring]
    have h4_le : 4 * L ^ 2 / (σ * (n : ℝ)) ≤ 4 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
      have h1_le_LnLd : 1 ≤ Ln * Ld := by nlinarith
      calc 4 * L ^ 2 / (σ * (n : ℝ)) = 4 * L ^ 2 * 1 / (σ * (n : ℝ)) := by ring
        _ ≤ 4 * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by gcongr
    have hthr_div : thr / (n : ℝ) ≤ (3264 * Real.exp 1) * L ^ 2 * (Ln * Ld) / (σ * (n : ℝ)) := by
      dsimp only [thr]; rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hR_div (Real.exp_pos 1).le).trans_eq (by ring)
    exact (add_le_add hthr_div h4_le).trans_eq (by ring)
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
  rw [(uniqueERM_eq_of_isERM hn hW_comp hW_ne hW_conv hσ hL.le hf_sc hf_lip herm).symm]
  have hexcess := excessRisk_le_avg_klzhTerm_add hW_comp hn h hwStar hD S
  have hsum_le_thr : (n : ℝ)⁻¹ * (∑ i : Fin n, g i S) ≤ thr / (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm thr]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hSE).2 (inv_nonneg.mpr hn_pos.le)
  linarith [hexcess, hsum_le_thr, hR_bound]

/-- Klochkov--Zhivotovskiy (2021) high-probability excess risk bound for all `1 ≤ n` and
`δ ∈ (0, 1)` with logarithmic factor `max 1 (Real.log n) * max 1 (Real.log (1 / δ))`. -/
theorem klochkovZhivotovskiy_excessRisk_bounded_max_bound [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat -
            ProbabilityTheory.populationRisk P f wStar ≤
          klzhCoeff * L ^ 2 * (max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ))) /
            (σ * (n : ℝ)) := by
  obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
    klochkovZhivotovskiy_excessRisk_core hW_comp hn h hmin hδ0 hδ1
  have hσ : 0 < σ := (strongConvexLipCondition_iff.mp h).2.2.2.1
  have hL : 0 < L := (strongConvexLipCondition_iff.mp h).2.2.2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoeff_le : 3264 * Real.exp 1 + 4 ≤ klzhCoeff := by
    rw [klzhCoeff_def]; linarith [Real.exp_pos 1]
  have hlog_nn : 0 ≤ max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ)) :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ (hE_bound S hSE wHat herm).trans ?_⟩
  gcongr

/-- **Equation `eq:klzh` (Klochkov--Zhivotovskiy 2021)**: for `2 ≤ n` and `0 < δ ≤ exp(-1)`,
with probability at least `1 - δ` over `S ~ P^⊗n`, every empirical risk minimizer `wHat` satisfies
`F(wHat) - F(w*) ≤ klzhCoeff * L^2 * log n * log (1 / δ) / (σ * n)`. -/
theorem klochkovZhivotovskiy_excessRisk_high_prob_bound [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 2 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-1)) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat -
            ProbabilityTheory.populationRisk P f wStar ≤
          klzhCoeff * L ^ 2 * Real.log (n : ℝ) * Real.log (1 / δ) / (σ * (n : ℝ)) := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe (Real.exp_lt_one_iff.mpr (by norm_num))
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
    klochkovZhivotovskiy_excessRisk_core hW_comp hn1 h hmin hδ0 hδ1
  have hσ : 0 < σ := (strongConvexLipCondition_iff.mp h).2.2.2.1
  have hL : 0 < L := (strongConvexLipCondition_iff.mp h).2.2.2.2.1
  have hlogd_ge : 1 ≤ Real.log (1 / δ) := by
    have h1d : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_left hδe (Real.exp_pos 1).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h1d)
  have hlogn_gt : (1 : ℝ) < 2 * Real.log (n : ℝ) := by
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ))).le
  have hmax_n : max 1 (Real.log (n : ℝ)) ≤ 2 * Real.log (n : ℝ) :=
    max_le hlogn_gt.le (by linarith)
  refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ (hE_bound S hSE wHat herm).trans ?_⟩
  rw [max_eq_right hlogd_ge]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (3264 * Real.exp 1 + 4) * L ^ 2 * (max 1 (Real.log (n : ℝ)) * Real.log (1 / δ)) ≤
      (3264 * Real.exp 1 + 4) * L ^ 2 * (2 * Real.log (n : ℝ) * Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax_n (by linarith)) (by positivity)
  exact h1.trans_eq (by rw [klzhCoeff_def]; ring)

end KlochkovZhivotovskiy

/-! ### 5. Corollary `co:strongly_convex`: Minimum of Local-Norm and Stability Bounds -/

section StronglyConvexCorollary

variable {d n : ℕ} {𝒵 : Type*}

/-- **Corollary `co:strongly_convex` (all `1 ≤ n` and `δ ∈ (0, 1)`)**: under
`StrongConvexLipCondition`, with probability at least `1 - δ`, every empirical risk minimizer
`wHat` satisfies the minimum of the local-norm dimension bound and the Klochkov--Zhivotovskiy
stability bound. -/
theorem stronglyConvexLip_excessRisk_min_bound [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 1 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat -
            ProbabilityTheory.populationRisk P f wStar ≤
          max excessRiskCoeff klzhCoeff * L ^ 2 *
            min ((d : ℝ) + Real.log (1 / δ))
              (max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ))) / (σ * (n : ℝ)) := by
  have hσ : 0 < σ := (strongConvexLipCondition_iff.mp h).2.2.2.1
  have hL : 0 < L := (strongConvexLipCondition_iff.mp h).2.2.2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlogd : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  let A : ℝ := (d : ℝ) + Real.log (1 / δ)
  let B : ℝ := max 1 (Real.log (n : ℝ)) * max 1 (Real.log (1 / δ))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
  by_cases hAB : A ≤ B
  · obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ := excessRisk_high_prob_bound hW_comp
      (hasLocalNormCondition_of_strongConvexLipCondition hn h) hmin hδ0 hδ1
    refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
    rw [min_eq_left hAB]
    exact (hE_bound S hSE wHat herm).trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
      klochkovZhivotovskiy_excessRisk_bounded_max_bound hW_comp hn h hmin hδ0 hδ1
    refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
    rw [min_eq_right (le_of_not_ge hAB)]
    exact (hE_bound S hSE wHat herm).trans (by gcongr; exact le_max_right _ _)

/-- **Corollary `co:strongly_convex` (`2 ≤ n` and `0 < δ ≤ exp(-1)`)**: literal paper formula with
`min ((d : ℝ) + Real.log (1 / δ)) (Real.log n * Real.log (1 / δ))`. -/
theorem stronglyConvexLip_excessRisk_min_bound_of_two_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_comp : IsCompact W)
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {σ L : ℝ}
    (hn : 2 ≤ n) (h : StrongConvexLipCondition P W f σ L)
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsPopMinimizer P f W wStar)
    {δ : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-1)) :
    ∃ E : Set (Fin n → 𝒵), MeasurableSet E ∧
      1 - ENNReal.ofReal δ ≤ (Measure.pi fun _ : Fin n ↦ P) E ∧
      ∀ S ∈ E, ∀ wHat : EuclideanSpace ℝ (Fin d), IsERM f W S wHat →
        ProbabilityTheory.populationRisk P f wHat -
            ProbabilityTheory.populationRisk P f wStar ≤
          max excessRiskCoeff klzhCoeff * L ^ 2 *
            min ((d : ℝ) + Real.log (1 / δ)) (Real.log (n : ℝ) * Real.log (1 / δ)) /
              (σ * (n : ℝ)) := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe (Real.exp_lt_one_iff.mpr (by norm_num))
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hσ : 0 < σ := (strongConvexLipCondition_iff.mp h).2.2.2.1
  have hL : 0 < L := (strongConvexLipCondition_iff.mp h).2.2.2.2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlogd : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ))).le
  let A : ℝ := (d : ℝ) + Real.log (1 / δ)
  let B : ℝ := Real.log (n : ℝ) * Real.log (1 / δ)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg hlogn hlogd.le
  by_cases hAB : A ≤ B
  · obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ := excessRisk_high_prob_bound hW_comp
      (hasLocalNormCondition_of_strongConvexLipCondition hn1 h) hmin hδ0 hδ1
    refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
    rw [min_eq_left hAB]
    exact (hE_bound S hSE wHat herm).trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨E, hE_meas, hE_ge, hE_bound⟩ :=
      klochkovZhivotovskiy_excessRisk_high_prob_bound hW_comp hn h hmin hδ0 hδe
    refine ⟨E, hE_meas, hE_ge, fun S hSE wHat herm ↦ ?_⟩
    rw [min_eq_right (le_of_not_ge hAB)]
    refine (hE_bound S hSE wHat herm).trans ?_
    rw [mul_assoc _ (Real.log (n : ℝ)) (Real.log (1 / δ))]
    gcongr
    exact le_max_right _ _

end StronglyConvexCorollary

end Papers.arxiv_2302_10726

end
