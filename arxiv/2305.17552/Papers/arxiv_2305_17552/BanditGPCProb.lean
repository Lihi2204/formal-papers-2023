module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Measure
public import PaperLib.Optimization.FirstOrder.BanditSmoothing.Smoothing
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bandit GPC Probability Space, Hybrid Exploration Noise, and Filtration Conditioning

Canonical product probability space, hybrid ball/sphere action perturbation process, importance
selector weights, hybrid smoothing expectation and Taylor bounds, and past-window Fubini
conditioning for Bandit GPC from Ghai, Gupta, Xia, Singh, and Hazan (*Online Nonstochastic
Model-Free Reinforcement Learning*, arXiv:2305.17552v1), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_17552.StepSample`, `Papers.arxiv_2305_17552.pSel`,
  `Papers.arxiv_2305_17552.banditStepMeasure`, `Papers.arxiv_2305_17552.BanditSampleSpace`,
  `Papers.arxiv_2305_17552.banditMeasure`: single-step and `T`-step product probability spaces.
- `Papers.arxiv_2305_17552.ballClamp`, `Papers.arxiv_2305_17552.stepNoise`,
  `Papers.arxiv_2305_17552.banditNoise`, `Papers.arxiv_2305_17552.norm_stepNoise_le_one`,
  `Papers.arxiv_2305_17552.norm_banditNoise_le_one`,
  `Papers.arxiv_2305_17552.integral_stepNoise`: clamped zero-mean unit-norm hybrid exploration
  noise.
- `Papers.arxiv_2305_17552.windowBoolWeight`, `Papers.arxiv_2305_17552.banditSelWeight`,
  `Papers.arxiv_2305_17552.banditSelWeight_nonneg`,
  `Papers.arxiv_2305_17552.sum_banditSelWeight_le`: single-sphere window selector importance
  weights bounded in `ℓ¹` by `4 * h`.
- `Papers.arxiv_2305_17552.integral_hybrid_window_eq`,
  `Papers.arxiv_2305_17552.abs_integral_hybrid_taylor_sub_le`: exact hybrid-to-ball-smoothing
  gradient expectation identity and second-order `O(δ^2 h)` hybrid Taylor approximation bound.
- `Papers.arxiv_2305_17552.restrictPast`, `Papers.arxiv_2305_17552.banditFiltration`,
  `Papers.arxiv_2305_17552.windowSlice`, `Papers.arxiv_2305_17552.condExp_past_window_ae_eq`:
  past-window filtration `ℱ_t` and Fubini conditional expectation identity.

## Source correspondence

- `proofs.tex`: `\label{algo:banditgpc}`, `\label{lem:smooth2}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_17552

open Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators unitInterval

/-! ### 1. Product Probability Space for Bandit GPC -/

section ProbabilitySpace

/-- Single-step sample space `Bool × ℝ^{du} × S^{du-1}` for hybrid ball/sphere action exploration.
-/
abbrev StepSample (du : ℕ) :=
  Bool × EuclideanSpace ℝ (Fin du) × Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1

/-- Bernoulli sphere-selection parameter `1 / h` (set to `1` for `h ≤ 1`) in `unitInterval`. -/
noncomputable def pSel (h : ℕ) : unitInterval :=
  ⟨if h ≤ 1 then 1 else 1 / (h : ℝ), by
    split_ifs with hh
    · exact unitInterval.one_mem
    · refine Set.mem_Icc.mpr ⟨by positivity, ?_⟩
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
      exact div_le_one_of_le₀ hh1 (by positivity)⟩

/-- Definitional unfolding of `(pSel h : ℝ)`. -/
theorem pSel_def (h : ℕ) :
    (pSel h : ℝ) = if h ≤ 1 then 1 else 1 / (h : ℝ) := rfl

/-- When `h ≤ 1`, `(pSel h : ℝ) = 1`. -/
@[simp]
theorem pSel_of_le_one {h : ℕ} (hh : h ≤ 1) : (pSel h : ℝ) = 1 := by
  rw [pSel_def]; split_ifs; rfl

/-- When `1 < h`, `(pSel h : ℝ) = 1 / h`. -/
theorem pSel_of_one_lt {h : ℕ} (hh : 1 < h) : (pSel h : ℝ) = 1 / (h : ℝ) := by
  rw [pSel_def]; split_ifs with hle
  · exact absurd hle (by omega)
  · rfl

/-- Positivity of `(pSel h : ℝ)`. -/
theorem pSel_pos (h : ℕ) : 0 < (pSel h : ℝ) := by
  rw [pSel_def]; split_ifs with hh
  · exact zero_lt_one
  · have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    exact div_pos zero_lt_one hh_pos

/-- Positivity of `1 - (pSel h : ℝ)` when `1 < h`. -/
theorem one_sub_pSel_pos {h : ℕ} (hh : 1 < h) : 0 < 1 - (pSel h : ℝ) := by
  rw [pSel_of_one_lt hh, sub_pos, div_lt_one (by positivity)]
  exact_mod_cast hh

/-- Single-step product measure `Ber(pSel h) × unitBallMeasure du × unitSphereMeasure du`. -/
noncomputable def banditStepMeasure (h du : ℕ) : Measure (StepSample du) :=
  (ProbabilityTheory.bernoulliMeasure true false (pSel h)).prod
    ((Optimization.unitBallMeasure du).prod (Optimization.unitSphereMeasure du))

/-- Definitional unfolding of `banditStepMeasure`. -/
theorem banditStepMeasure_def (h du : ℕ) :
    banditStepMeasure h du =
      (ProbabilityTheory.bernoulliMeasure true false (pSel h)).prod
        ((Optimization.unitBallMeasure du).prod (Optimization.unitSphereMeasure du)) := rfl

instance isProbabilityMeasure_banditStepMeasure (h du : ℕ) [NeZero du] :
    IsProbabilityMeasure (banditStepMeasure h du) := by
  rw [banditStepMeasure_def]; infer_instance

/-- `T`-step trajectory sample space `Fin T → StepSample du`. -/
abbrev BanditSampleSpace (T du : ℕ) := Fin T → StepSample du

/-- `T`-fold product probability measure on `BanditSampleSpace T du`. -/
noncomputable def banditMeasure (T h du : ℕ) : Measure (BanditSampleSpace T du) :=
  Measure.pi fun _ : Fin T ↦ banditStepMeasure h du

/-- Definitional unfolding of `banditMeasure`. -/
theorem banditMeasure_def (T h du : ℕ) :
    banditMeasure T h du = Measure.pi fun _ : Fin T ↦ banditStepMeasure h du := rfl

instance isProbabilityMeasure_banditMeasure (T h du : ℕ) [NeZero du] :
    IsProbabilityMeasure (banditMeasure T h du) := by
  rw [banditMeasure_def]; infer_instance

end ProbabilitySpace

/-! ### 2. Clamped Hybrid Action Exploration Noise -/

section HybridNoise

/-- Pointwise unit-ball clamp `if ‖z‖ ≤ 1 then z else 0`. -/
noncomputable def ballClamp {du : ℕ} (z : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin du) :=
  if ‖z‖ ≤ 1 then z else 0

/-- Definitional unfolding of `ballClamp`. -/
theorem ballClamp_def {du : ℕ} (z : EuclideanSpace ℝ (Fin du)) :
    ballClamp z = if ‖z‖ ≤ 1 then z else 0 := rfl

/-- Pointwise unit norm bound on `ballClamp`. -/
theorem norm_ballClamp_le_one {du : ℕ} (z : EuclideanSpace ℝ (Fin du)) :
    ‖ballClamp z‖ ≤ 1 := by
  rw [ballClamp_def]; split_ifs with hz
  · exact hz
  · simp

/-- Measurability of `ballClamp`. -/
theorem measurable_ballClamp (du : ℕ) :
    Measurable (@ballClamp du) := by
  have heq : {z : EuclideanSpace ℝ (Fin du) | ‖z‖ ≤ 1} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin du)) 1 := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin du) | ‖z‖ ≤ 1} := by
    rw [heq]
    exact (Metric.isClosed_closedBall :
      IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin du)) 1)).measurableSet
  exact Measurable.ite hs measurable_id measurable_const

/-- `ballClamp` agrees almost everywhere with `id` under `unitBallMeasure du`. -/
theorem ballClamp_ae_eq_id (du : ℕ) :
    ballClamp =ᵐ[Optimization.unitBallMeasure du] id := by
  filter_upwards [Optimization.ae_norm_le_one_unitBallMeasure du] with z hz
  simp [ballClamp_def, hz]

/-- Mean-zero property of `ballClamp` under `unitBallMeasure du`. -/
theorem integral_ballClamp_unitBallMeasure (du : ℕ) :
    ∫ z, ballClamp z ∂Optimization.unitBallMeasure du = 0 := by
  rw [integral_congr_ae (ballClamp_ae_eq_id du)]
  exact Optimization.integral_id_unitBallMeasure du

/-- Single-step hybrid noise: `ξ.2.2` on the unit sphere when `ξ.1 = true`, and `ballClamp ξ.2.1`
otherwise. -/
noncomputable def stepNoise {du : ℕ} (ξ : StepSample du) : EuclideanSpace ℝ (Fin du) :=
  if ξ.1 then (ξ.2.2 : EuclideanSpace ℝ (Fin du)) else ballClamp ξ.2.1

/-- Definitional unfolding of `stepNoise`. -/
theorem stepNoise_def {du : ℕ} (ξ : StepSample du) :
    stepNoise ξ = if ξ.1 then (ξ.2.2 : EuclideanSpace ℝ (Fin du)) else ballClamp ξ.2.1 := rfl

/-- Pointwise unit norm bound on `stepNoise`. -/
theorem norm_stepNoise_le_one {du : ℕ} (ξ : StepSample du) :
    ‖stepNoise ξ‖ ≤ 1 := by
  rw [stepNoise_def]; split_ifs
  · exact (norm_eq_of_mem_sphere ξ.2.2).le
  · exact norm_ballClamp_le_one ξ.2.1

/-- Measurability of `stepNoise`. -/
theorem measurable_stepNoise (du : ℕ) :
    Measurable (@stepNoise du) := by
  have hs : MeasurableSet {ξ : StepSample du | ξ.1 = true} :=
    (measurableSet_singleton true).preimage measurable_fst
  have h1 : Measurable (fun ξ : StepSample du ↦ (ξ.2.2 : EuclideanSpace ℝ (Fin du))) :=
    measurable_subtype_coe.comp measurable_snd.snd
  have h2 : Measurable (fun ξ : StepSample du ↦ ballClamp ξ.2.1) :=
    (measurable_ballClamp du).comp measurable_snd.fst
  exact Measurable.ite hs h1 h2

/-- Zero mean of `stepNoise` under `banditStepMeasure h du`. -/
theorem integral_stepNoise (h du : ℕ) [NeZero du] :
    ∫ ξ, stepNoise ξ ∂banditStepMeasure h du = 0 := by
  let μBS := (Optimization.unitBallMeasure du).prod (Optimization.unitSphereMeasure du)
  have hint : Integrable (@stepNoise du) (banditStepMeasure h du) :=
    Integrable.of_bound (measurable_stepNoise du).aestronglyMeasurable 1
      (ae_of_all _ norm_stepNoise_le_one)
  rw [banditStepMeasure_def, integral_prod _ hint, integral_bernoulliMeasure]
  have hT : (∫ x, stepNoise (true, x) ∂μBS) = 0 := by
    change (∫ x : EuclideanSpace ℝ (Fin du) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1,
        (x.2 : EuclideanSpace ℝ (Fin du)) ∂μBS) = 0
    have hintS : Integrable (fun x : EuclideanSpace ℝ (Fin du) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦ (x.2 : EuclideanSpace ℝ (Fin du)))
        μBS :=
      Integrable.of_bound (measurable_subtype_coe.comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ (norm_eq_of_mem_sphere x.2).le)
    have hconst : (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦
        ∫ _ : EuclideanSpace ℝ (Fin du), (s : EuclideanSpace ℝ (Fin du))
          ∂Optimization.unitBallMeasure du) =
        fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦
          (s : EuclideanSpace ℝ (Fin du)) := funext fun s ↦ by
      rw [integral_const, probReal_univ, one_smul]
    rw [integral_prod_symm _ hintS, hconst, Optimization.integral_coe_unitSphereMeasure]
  have hF : (∫ x, stepNoise (false, x) ∂μBS) = 0 := by
    change (∫ x : EuclideanSpace ℝ (Fin du) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1, ballClamp x.1 ∂μBS) = 0
    have hintB : Integrable (fun x : EuclideanSpace ℝ (Fin du) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦ ballClamp x.1) μBS :=
      Integrable.of_bound ((measurable_ballClamp du).comp measurable_fst).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ norm_ballClamp_le_one x.1)
    rw [integral_prod _ hintB,
      show (fun z : EuclideanSpace ℝ (Fin du) ↦
          ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1, ballClamp z
            ∂Optimization.unitSphereMeasure du) =
        fun z ↦ ballClamp z from funext fun z ↦ by
          rw [integral_const, probReal_univ, one_smul],
      integral_ballClamp_unitBallMeasure du]
  rw [hT, hF, smul_zero, smul_zero, add_zero]

/-- Trajectory action perturbation process `banditNoise T du t ω`. -/
noncomputable def banditNoise (T du : ℕ) (t : ℕ)
    (ω : BanditSampleSpace T du) : EuclideanSpace ℝ (Fin du) :=
  if ht : t < T then stepNoise (ω ⟨t, ht⟩) else 0

/-- Definitional unfolding of `banditNoise`. -/
theorem banditNoise_def (T du t : ℕ) (ω : BanditSampleSpace T du) :
    banditNoise T du t ω = if ht : t < T then stepNoise (ω ⟨t, ht⟩) else 0 := rfl

/-- Pointwise unit norm bound on `banditNoise`. -/
theorem norm_banditNoise_le_one (T du t : ℕ) (ω : BanditSampleSpace T du) :
    ‖banditNoise T du t ω‖ ≤ 1 := by
  rw [banditNoise_def]; split_ifs
  · exact norm_stepNoise_le_one _
  · simp

/-- Measurability of `banditNoise T du t` on `BanditSampleSpace T du`. -/
theorem measurable_banditNoise (T du t : ℕ) :
    Measurable (banditNoise T du t) := by
  rw [show banditNoise T du t = fun ω ↦ if ht : t < T then stepNoise (ω ⟨t, ht⟩) else 0 from
    funext (banditNoise_def T du t)]
  split_ifs with ht
  · exact (measurable_stepNoise du).comp (measurable_pi_apply (⟨t, ht⟩ : Fin T))
  · exact measurable_const

end HybridNoise

/-! ### 3. Single-Sphere Window Selector Weights -/

section SelectorWeights

/-- Single-sphere indicator importance weight on `Fin h → Bool` for coordinate `k`: nonzero (and
equal to `(pSel h * (1 - pSel h) ^ (h - 1))⁻¹`) iff `k` is the unique `true` coordinate. -/
noncomputable def windowBoolWeight (h : ℕ) (b : Fin h → Bool) (k : Fin h) : ℝ :=
  if b k = true ∧ ∀ j ≠ k, b j = false then
    ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹
  else 0

/-- Definitional unfolding of `windowBoolWeight`. -/
theorem windowBoolWeight_def (h : ℕ) (b : Fin h → Bool) (k : Fin h) :
    windowBoolWeight h b k =
      if b k = true ∧ ∀ j ≠ k, b j = false then
        ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹
      else 0 := rfl

/-- Nonnegativity of `windowBoolWeight`. -/
theorem windowBoolWeight_nonneg (h : ℕ) (b : Fin h → Bool) (k : Fin h) :
    0 ≤ windowBoolWeight h b k := by
  rw [windowBoolWeight_def]; split_ifs
  · exact inv_nonneg.mpr (mul_nonneg (pSel h).2.1 (pow_nonneg (sub_nonneg.mpr (pSel h).2.2) _))
  · exact le_rfl

private lemma inv_pSel_mul_one_sub_pow_le {h : ℕ} (hh : 1 ≤ h) :
    ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ ≤ 4 * (h : ℝ) := by
  rcases le_or_gt h 1 with hh1 | hh1
  · have hh_eq : h = 1 := by omega
    subst hh_eq; rw [pSel_of_le_one (le_refl 1)]; norm_num
  · have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
    have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
    have hm_ne : ((h - 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
    have hsub1 : (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [pSel_of_one_lt hh1]
    have h1 : 1 - 1 / (h : ℝ) = ((h - 1 : ℕ) : ℝ) / (h : ℝ) := by
      rw [eq_div_iff hh_ne, sub_mul, one_mul, one_div_mul_cancel hh_ne, hsub1]
    have h2 : 1 + 1 / ((h - 1 : ℕ) : ℝ) = (h : ℝ) / ((h - 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hm_ne, add_mul, one_mul, one_div_mul_cancel hm_ne, ← hsub1, sub_add_cancel]
    have hinv_eq : ((1 / (h : ℝ)) * (1 - 1 / (h : ℝ)) ^ (h - 1))⁻¹ =
        (h : ℝ) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) ^ (h - 1) := by
      rw [h1, h2, mul_inv, one_div, inv_inv, div_pow, inv_div, div_pow]
    have hexp_pow : (1 + 1 / ((h - 1 : ℕ) : ℝ)) ^ (h - 1) ≤ Real.exp 1 := by
      have hle : 1 + 1 / ((h - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((h - 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / ((h - 1 : ℕ) : ℝ))]
      calc (1 + 1 / ((h - 1 : ℕ) : ℝ)) ^ (h - 1)
          ≤ (Real.exp (1 / ((h - 1 : ℕ) : ℝ))) ^ (h - 1) :=
            pow_le_pow_left₀ (by positivity) hle _
        _ = Real.exp (((h - 1 : ℕ) : ℝ) * (1 / ((h - 1 : ℕ) : ℝ))) :=
            (Real.exp_nat_mul _ (h - 1)).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hm_ne]
    rw [hinv_eq]
    calc (h : ℝ) * (1 + 1 / ((h - 1 : ℕ) : ℝ)) ^ (h - 1)
        ≤ (h : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_pow hh_pos.le
      _ ≤ (h : ℝ) * 4 := mul_le_mul_of_nonneg_left
          (le_trans Real.exp_one_lt_d9.le (by norm_num)) hh_pos.le
      _ = 4 * (h : ℝ) := by ring

/-- `ℓ¹` sum bound `∑ k, windowBoolWeight h b k ≤ 4 * h`. -/
theorem sum_windowBoolWeight_le (h : ℕ) (b : Fin h → Bool) :
    ∑ k : Fin h, windowBoolWeight h b k ≤ 4 * (h : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh_pos
  · simp
  · by_cases hex : ∃ k₀ : Fin h, b k₀ = true ∧ ∀ j ≠ k₀, b j = false
    · obtain ⟨k₀, hk₀⟩ := hex
      have hne_zero : ∀ k : Fin h, k ≠ k₀ → windowBoolWeight h b k = 0 := fun k hne ↦ by
        have hnot : ¬(b k = true ∧ ∀ j ≠ k, b j = false) := fun hc ↦
          absurd (hk₀.2 k hne) (by rw [hc.1]; decide)
        rw [windowBoolWeight_def]; split_ifs
        rfl
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ hne_zero k hne)
        (fun hk₀_mem ↦ (hk₀_mem (Finset.mem_univ k₀)).elim), windowBoolWeight_def]
      split_ifs
      exact inv_pSel_mul_one_sub_pow_le hh_pos
    · push Not at hex
      have hzero : ∀ k : Fin h, windowBoolWeight h b k = 0 := fun k ↦ by
        have hnot : ¬(b k = true ∧ ∀ j ≠ k, b j = false) := fun hc ↦ by
          obtain ⟨j, hjne, hjtrue⟩ := hex k hc.1
          exact absurd (hc.2 j hjne) hjtrue
        rw [windowBoolWeight_def]; split_ifs
        rfl
      simp only [hzero, Finset.sum_const_zero]
      positivity

/-- Trajectory window selector weight `banditSelWeight T h du t ω k`. -/
noncomputable def banditSelWeight (T h du : ℕ) (t : ℕ)
    (ω : BanditSampleSpace T du) (k : Fin h) : ℝ :=
  windowBoolWeight h
    (fun m : Fin h ↦ if hm : t - (h - 1 - m.1) < T then (ω ⟨t - (h - 1 - m.1), hm⟩).1 else false)
    k

/-- Definitional unfolding of `banditSelWeight`. -/
theorem banditSelWeight_def (T h du : ℕ) (t : ℕ) (ω : BanditSampleSpace T du) (k : Fin h) :
    banditSelWeight T h du t ω k =
      windowBoolWeight h
        (fun m : Fin h ↦
          if hm : t - (h - 1 - m.1) < T then (ω ⟨t - (h - 1 - m.1), hm⟩).1 else false)
        k := rfl

/-- Nonnegativity of `banditSelWeight`. -/
theorem banditSelWeight_nonneg (T h du : ℕ) (t : ℕ) (ω : BanditSampleSpace T du) (k : Fin h) :
    0 ≤ banditSelWeight T h du t ω k :=
  windowBoolWeight_nonneg h _ k

/-- `ℓ¹` sum bound `∑ k, banditSelWeight T h du t ω k ≤ 4 * h`. -/
theorem sum_banditSelWeight_le (T h du : ℕ) (t : ℕ) (ω : BanditSampleSpace T du) :
    ∑ k : Fin h, banditSelWeight T h du t ω k ≤ 4 * (h : ℝ) :=
  sum_windowBoolWeight_le h _

end SelectorWeights

/-! ### 4. Hybrid Window Expectation Identity and Quadratic Taylor Bound -/

section HybridWindowIntegrals

private def deltaBool {n : ℕ} (k : Fin n) : Fin n → Bool :=
  fun j ↦ decide (j = k)

private lemma pi_bernoulli_eq_single_false {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : unitInterval) :
    ∀ {m : ℕ} (φ : (Fin m → Bool) → E),
      (∀ b : Fin m → Bool, b ≠ (fun _ ↦ false) → φ b = 0) →
      ∫ b : Fin m → Bool, φ b ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p) =
        (1 - (p : ℝ)) ^ m • φ (fun _ ↦ false)
  | 0, φ, _ => by
      have hconst : φ = fun _ : Fin 0 → Bool ↦ φ (fun _ ↦ false) := by
        ext b; congr 1; exact Subsingleton.elim _ _
      rw [hconst, integral_const, probReal_univ, one_smul, pow_zero, one_smul]
  | m + 1, φ, hφ => by
      let ber := bernoulliMeasure true false p
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool) 0
      have he_symm := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ber) 0).symm
      rw [← he_symm.integral_comp' φ]
      have hint_prod : Integrable (fun q : Bool × (Fin m → Bool) ↦ φ (e.symm q))
          (ber.prod (Measure.pi fun _ : Fin m ↦ ber)) :=
        Integrable.of_finite
      rw [integral_prod _ hint_prod, integral_bernoulliMeasure]
      have htrue : (∫ b' : Fin m → Bool, φ (e.symm (true, b'))
          ∂(Measure.pi fun _ : Fin m ↦ ber)) = 0 := by
        have hzero : (fun b' : Fin m → Bool ↦ φ (e.symm (true, b'))) = fun _ ↦ 0 := funext fun b' ↦
          hφ _ (fun heq ↦ by
            have h0 := congrFun heq 0
            simp [e] at h0)
        rw [hzero, integral_zero]
      have hfalse : (∫ b' : Fin m → Bool, φ (e.symm (false, b'))
          ∂(Measure.pi fun _ : Fin m ↦ ber)) =
          (1 - (p : ℝ)) ^ m • φ (fun _ ↦ false) := by
        have hrec := pi_bernoulli_eq_single_false p (fun b' : Fin m → Bool ↦ φ (e.symm (false, b')))
          (fun b' hb' ↦ hφ _ (fun heq ↦ hb' (funext fun i ↦ by
            have hi := congrFun heq i.succ
            simpa [e] using hi)))
        have h0eq : e.symm (false, fun _ : Fin m ↦ false) = fun _ : Fin (m + 1) ↦ false := by
          ext j; refine Fin.cases (by simp [e]) (fun i ↦ by simp [e]) j
        rw [h0eq] at hrec; exact hrec
      rw [htrue, hfalse, smul_zero, zero_add, ← mul_smul, ← pow_succ']

private lemma pi_bernoulli_eq_deltaBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : unitInterval) {n : ℕ} (k : Fin n) (ψ : (Fin n → Bool) → E)
    (hψ : ∀ b : Fin n → Bool, ¬(b k = true ∧ ∀ j ≠ k, b j = false) → ψ b = 0) :
    ∫ b : Fin n → Bool, ψ b ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) =
      ((p : ℝ) * (1 - (p : ℝ)) ^ (n - 1)) • ψ (deltaBool k) := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · let ber := bernoulliMeasure true false p
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Bool) k
    have he_symm := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ber) k).symm
    rw [← he_symm.integral_comp' ψ]
    have hint_prod : Integrable (fun q : Bool × (Fin m → Bool) ↦ ψ (e.symm q))
        (ber.prod (Measure.pi fun _ : Fin m ↦ ber)) :=
      Integrable.of_finite
    rw [integral_prod _ hint_prod, integral_bernoulliMeasure]
    have hfalse : (∫ b' : Fin m → Bool, ψ (e.symm (false, b'))
        ∂(Measure.pi fun _ : Fin m ↦ ber)) = 0 := by
      have hzero : (fun b' : Fin m → Bool ↦ ψ (e.symm (false, b'))) = fun _ ↦ 0 := funext fun b' ↦
        hψ _ (fun hk ↦ by have hk0 := hk.1; simp [e] at hk0)
      rw [hzero, integral_zero]
    have htrue : (∫ b' : Fin m → Bool, ψ (e.symm (true, b'))
        ∂(Measure.pi fun _ : Fin m ↦ ber)) =
        (1 - (p : ℝ)) ^ m • ψ (deltaBool k) := by
      have hrec := pi_bernoulli_eq_single_false p (fun b' : Fin m → Bool ↦ ψ (e.symm (true, b')))
        (fun b' hb' ↦ hψ _ (fun ⟨_, hall⟩ ↦ hb' (funext fun i ↦ by
          simpa [e] using hall (k.succAbove i) (Fin.succAbove_ne k i))))
      have hdeq : e.symm (true, fun _ : Fin m ↦ false) = deltaBool k := by
        ext j
        by_cases hj : j = k
        · rcases hj with rfl; simp [e, deltaBool]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [e, deltaBool]
      rw [hdeq] at hrec; exact hrec
    rw [hfalse, htrue, smul_zero, add_zero, Nat.succ_sub_one, ← mul_smul]

private lemma integrable_sphere_slice {h du : ℕ}
    (F : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ)
    (hF_meas : Measurable F) {CF : ℝ}
    (hF_bdd : ∀ v : Fin h → EuclideanSpace ℝ (Fin du), (∀ m, ‖v m‖ ≤ 1) → |F v| ≤ CF)
    (k : Fin h) (z : Fin h → EuclideanSpace ℝ (Fin du))
    (hz : ∀ m, ‖z m‖ ≤ 1) :
    Integrable (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦
      F (Function.update z k (ν : EuclideanSpace ℝ (Fin du))) •
        (ν : EuclideanSpace ℝ (Fin du)))
      (Optimization.unitSphereMeasure du) := by
  have hmeas_upd : Measurable (fun ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1 ↦
      Function.update z k (ν : EuclideanSpace ℝ (Fin du))) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = k
      · rcases hj with rfl; simpa only [Function.update_self] using measurable_subtype_coe
      · simpa only [Function.update_of_ne hj] using measurable_const
  refine Integrable.of_bound
    ((hF_meas.comp hmeas_upd).smul measurable_subtype_coe).aestronglyMeasurable
    (max CF 0) (ae_of_all _ fun ν ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ν, mul_one]
  refine (hF_bdd _ fun m ↦ ?_).trans (le_max_left _ _)
  by_cases hm : m = k
  · rcases hm with rfl; rw [Function.update_self]; exact (norm_eq_of_mem_sphere ν).le
  · rw [Function.update_of_ne hm]; exact hz m

/-- Exact expectation identity equating the causal hybrid single-sphere window gradient estimator
to the multi-ball smoothed inner integral in `smoothedIdealCostGrad` (`lem:smooth` /
`proofs.tex:225`). -/
theorem integral_hybrid_window_eq {h du : ℕ} [NeZero du]
    (F : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ)
    (hF_meas : Measurable F)
    {CF : ℝ} (hF_bdd : ∀ v : Fin h → EuclideanSpace ℝ (Fin du),
      (∀ m, ‖v m‖ ≤ 1) → |F v| ≤ CF)
    (k : Fin h) :
    ∫ win : Fin h → StepSample du,
        (windowBoolWeight h (fun m ↦ (win m).1) k *
          F (fun m ↦ stepNoise (win m))) •
          stepNoise (win k)
      ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du) =
      ∫ z : Fin h → EuclideanSpace ℝ (Fin du),
        ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin du)) 1,
          F (Function.update z k (ν : EuclideanSpace ℝ (Fin du))) •
            (ν : EuclideanSpace ℝ (Fin du))
        ∂Optimization.unitSphereMeasure du
      ∂Optimization.unitBallPiMeasure h du := by
  let E := EuclideanSpace ℝ (Fin du)
  let S := Metric.sphere (0 : E) 1
  let ber := bernoulliMeasure true false (pSel h)
  let μB := Optimization.unitBallMeasure du
  let μS := Optimization.unitSphereMeasure du
  let μBoolPi := Measure.pi fun _ : Fin h ↦ ber
  let μBPi := Measure.pi fun _ : Fin h ↦ μB
  let μSPi := Measure.pi fun _ : Fin h ↦ μS
  change _ = ∫ z : Fin h → E, ∫ ν : S,
      F (Function.update z k (ν : E)) • (ν : E) ∂μS ∂μBPi
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow Bool (E × S) (Fin h)
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow E S (Fin h)
  have he1 : MeasurePreserving e1 (Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)
      (μBoolPi.prod (Measure.pi fun _ : Fin h ↦ μB.prod μS)) :=
    measurePreserving_arrowProdEquivProdArrow Bool (E × S) (Fin h)
      (fun _ ↦ ber) (fun _ ↦ μB.prod μS)
  have he2 : MeasurePreserving e2 (Measure.pi fun _ : Fin h ↦ μB.prod μS)
      (μBPi.prod μSPi) :=
    measurePreserving_arrowProdEquivProdArrow E S (Fin h) (fun _ ↦ μB) (fun _ ↦ μS)
  let mkNoise : (Fin h → Bool) → (Fin h → E) → (Fin h → S) → (Fin h → E) :=
    fun b z v m ↦ if b m then (v m : E) else ballClamp (z m)
  let G : (Fin h → Bool) × ((Fin h → E) × (Fin h → S)) → E := fun q ↦
    (windowBoolWeight h q.1 k * F (mkNoise q.1 q.2.1 q.2.2)) • mkNoise q.1 q.2.1 q.2.2 k
  have hmkNoise_meas : Measurable (fun q : (Fin h → Bool) × ((Fin h → E) × (Fin h → S)) ↦
      mkNoise q.1 q.2.1 q.2.2) :=
    measurable_pi_iff.mpr fun m ↦ Measurable.ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply m).comp measurable_fst))
      (measurable_subtype_coe.comp ((measurable_pi_apply m).comp measurable_snd.snd))
      ((measurable_ballClamp du).comp ((measurable_pi_apply m).comp measurable_snd.fst))
  have hwt_meas : Measurable (fun b : Fin h → Bool ↦ windowBoolWeight h b k) :=
    Measurable.of_discrete
  have hG_meas : Measurable G :=
    ((hwt_meas.comp measurable_fst).mul (hF_meas.comp hmkNoise_meas)).smul
      ((measurable_pi_apply k).comp hmkNoise_meas)
  let Mbound : ℝ :=
    ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ * max CF 0
  have hG_bdd : ∀ q, ‖G q‖ ≤ Mbound := fun q ↦ by
    have hnoise_le : ∀ m, ‖mkNoise q.1 q.2.1 q.2.2 m‖ ≤ 1 := fun m ↦ by
      dsimp only [mkNoise]; split_ifs
      · exact (norm_eq_of_mem_sphere (q.2.2 m)).le
      · exact norm_ballClamp_le_one (q.2.1 m)
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (windowBoolWeight_nonneg h q.1 k)]
    have hwt_le : windowBoolWeight h q.1 k ≤
        ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ := by
      rw [windowBoolWeight_def]; split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (mul_nonneg (pSel h).2.1 (pow_nonneg (sub_nonneg.mpr (pSel h).2.2) _))
    have hp_nn : 0 ≤ ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (pSel h).2.1 (pow_nonneg (sub_nonneg.mpr (pSel h).2.2) _))
    have hM_nn : 0 ≤ Mbound := mul_nonneg hp_nn (le_max_right _ _)
    have hprod_le : windowBoolWeight h q.1 k * |F (mkNoise q.1 q.2.1 q.2.2)| ≤ Mbound :=
      mul_le_mul hwt_le ((hF_bdd _ hnoise_le).trans (le_max_left _ _)) (abs_nonneg _) hp_nn
    exact (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (hnoise_le k) hM_nn).trans_eq (mul_one _))
  have hG_int : Integrable G (μBoolPi.prod (μBPi.prod μSPi)) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable Mbound (ae_of_all _ hG_bdd)
  have hlhs_prod :
      (∫ win : Fin h → StepSample du,
          (windowBoolWeight h (fun m ↦ (win m).1) k * F (fun m ↦ stepNoise (win m))) •
            stepNoise (win k)
        ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)) =
      ∫ b : Fin h → Bool,
        ∫ zv : (Fin h → E) × (Fin h → S), G (b, zv) ∂(μBPi.prod μSPi) ∂μBoolPi := by
    have h1 :
        (∫ win : Fin h → StepSample du,
            (windowBoolWeight h (fun m ↦ (win m).1) k * F (fun m ↦ stepNoise (win m))) •
              stepNoise (win k)
          ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)) =
        ∫ p : (Fin h → Bool) × (Fin h → E × S),
          G (p.1, e2 p.2) ∂(μBoolPi.prod (Measure.pi fun _ : Fin h ↦ μB.prod μS)) := by
      rw [← he1.integral_comp']; rfl
    have he12 : MeasurePreserving ((MeasurableEquiv.refl (Fin h → Bool)).prodCongr e2)
        (μBoolPi.prod (Measure.pi fun _ : Fin h ↦ μB.prod μS)) (μBoolPi.prod (μBPi.prod μSPi)) :=
      (MeasurePreserving.id μBoolPi).prod he2
    have h2 :
        (∫ p : (Fin h → Bool) × (Fin h → E × S),
            G (p.1, e2 p.2) ∂(μBoolPi.prod (Measure.pi fun _ : Fin h ↦ μB.prod μS))) =
        ∫ q : (Fin h → Bool) × ((Fin h → E) × (Fin h → S)),
          G q ∂(μBoolPi.prod (μBPi.prod μSPi)) :=
      he12.integral_comp' G
    rw [h1, h2, integral_prod G hG_int]
  rw [hlhs_prod]
  let ψ : (Fin h → Bool) → E := fun b ↦
    ∫ zv : (Fin h → E) × (Fin h → S), G (b, zv) ∂(μBPi.prod μSPi)
  have hψ_eq := pi_bernoulli_eq_deltaBool (pSel h) k ψ fun b hb ↦ by
    have hzero : (fun zv : (Fin h → E) × (Fin h → S) ↦ G (b, zv)) = fun _ ↦ 0 := funext fun zv ↦ by
      dsimp only [G]
      rw [windowBoolWeight_def]
      split_ifs
      simp
    dsimp only [ψ]; rw [hzero, integral_zero]
  change ∫ b : Fin h → Bool, ψ b ∂μBoolPi = _
  rw [hψ_eq]
  have hwt_delta : windowBoolWeight h (deltaBool k) k =
      ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ := by
    have hdelta_ok : deltaBool k k = true ∧ ∀ j ≠ k, deltaBool k j = false :=
      ⟨by simp [deltaBool], fun j hj ↦ by simp [deltaBool, hj]⟩
    rw [windowBoolWeight_def]
    split_ifs
    rfl
  have hp_ne : (pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1) ≠ 0 := by
    rcases le_or_gt h 1 with hh | hh
    · by_cases hh0 : h = 0
      · subst hh0; simp
      · have hh1 : h = 1 := by omega
        subst hh1; simp
    · exact mul_ne_zero (pSel_pos h).ne' (pow_ne_zero _ (one_sub_pSel_pos hh).ne')
  have hpsi_delta : ψ (deltaBool k) =
      ((pSel h : ℝ) * (1 - (pSel h : ℝ)) ^ (h - 1))⁻¹ •
        ∫ zv : (Fin h → E) × (Fin h → S),
          F (Function.update (fun m ↦ ballClamp (zv.1 m)) k (zv.2 k : E)) •
            (zv.2 k : E) ∂(μBPi.prod μSPi) := by
    dsimp only [ψ]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun zv ↦ ?_)
    have hupd : mkNoise (deltaBool k) zv.1 zv.2 =
        Function.update (fun m ↦ ballClamp (zv.1 m)) k (zv.2 k : E) := by
      ext m; by_cases hm : m = k
      · rcases hm with rfl; simp [mkNoise, deltaBool]
      · simp [mkNoise, deltaBool, hm]
    have hk_eq : mkNoise (deltaBool k) zv.1 zv.2 k = (zv.2 k : E) := by
      simp [mkNoise, deltaBool]
    simp only [G, hwt_delta, hupd, hk_eq, mul_smul]
  rw [hpsi_delta, smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
  let Φzv : (Fin h → E) × (Fin h → S) → E := fun zv ↦
    F (Function.update (fun m ↦ ballClamp (zv.1 m)) k (zv.2 k : E)) • (zv.2 k : E)
  have hint_zv : Integrable Φzv (μBPi.prod μSPi) := by
    have hmk_upd : Measurable (fun zv : (Fin h → E) × (Fin h → S) ↦
        Function.update (fun m ↦ ballClamp (zv.1 m)) k (zv.2 k : E)) :=
      measurable_pi_iff.mpr fun m ↦ by
        by_cases hm : m = k
        · rcases hm with rfl; simp only [Function.update_self]
          exact measurable_subtype_coe.comp ((measurable_pi_apply m).comp measurable_snd)
        · simp only [Function.update_of_ne hm]
          exact (measurable_ballClamp du).comp ((measurable_pi_apply m).comp measurable_fst)
    have hmk_meas : Measurable Φzv :=
      (hF_meas.comp hmk_upd).smul
        (measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd))
    refine Integrable.of_bound hmk_meas.aestronglyMeasurable
      (max CF 0) (ae_of_all _ fun zv ↦ ?_)
    dsimp only [Φzv]
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (zv.2 k), mul_one]
    refine (hF_bdd _ fun m ↦ ?_).trans (le_max_left _ _)
    by_cases hm : m = k
    · rcases hm with rfl; rw [Function.update_self]; exact (norm_eq_of_mem_sphere (zv.2 m)).le
    · rw [Function.update_of_ne hm]; exact norm_ballClamp_le_one (zv.1 m)
  change ∫ zv, Φzv zv ∂(μBPi.prod μSPi) = _
  rw [integral_prod Φzv hint_zv]
  refine integral_congr_ae ?_
  filter_upwards [Optimization.ae_norm_coord_le_one_unitBallPiMeasure h du] with z hz
  have hclamp_z : (fun m ↦ ballClamp (z m)) = z := funext fun m ↦ by
    rw [ballClamp_def, ite_eq_left (hz m)]
  simp only [Φzv, hclamp_z]
  let φ : S → E := fun ν ↦ F (Function.update z k (ν : E)) • (ν : E)
  have hφ_meas : Measurable φ :=
    ((hF_meas.comp (measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = k
      · rcases hj with rfl; simpa only [Function.update_self] using measurable_subtype_coe
      · simpa only [Function.update_of_ne hj] using measurable_const)).smul
      measurable_subtype_coe)
  change ∫ y : Fin h → S, φ (y k) ∂μSPi = ∫ ν : S, φ ν ∂μS
  rw [← (measurePreserving_eval (fun _ : Fin h ↦ μS) k).map_eq,
    integral_map (measurable_pi_apply k).aemeasurable hφ_meas.aestronglyMeasurable]

private lemma integrable_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι)
    {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_fun s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma nonneg_l2_grad_lipschitz {h du : ℕ} [NeZero du] (hh : 1 ≤ h)
    {F : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ} {L_F : ℝ}
    (_hF_diff : Differentiable ℝ F)
    (hF_lip : ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ F u - fderiv ℝ F v) ξ| ≤
        L_F * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2)) :
    0 ≤ L_F := by
  let i0 : Fin h := ⟨0, hh⟩
  let e : EuclideanSpace ℝ (Fin du) := EuclideanSpace.single ⟨0, NeZero.pos du⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let ξ : Fin h → EuclideanSpace ℝ (Fin du) := Pi.single i0 e
  have hsum : ∑ i : Fin h, ‖ξ i‖ ^ 2 = 1 := by
    have hterm : ∀ i : Fin h, ‖ξ i‖ ^ 2 = if i = i0 then 1 else 0 := fun i ↦ by
      by_cases hi : i = i0
      · subst hi; simp [ξ, he]
      · simp [ξ, hi]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1 := hF_lip ξ 0 ξ
  have hsub0 : (∑ i : Fin h, ‖ξ i - (0 : Fin h → EuclideanSpace ℝ (Fin du)) i‖ ^ 2) = 1 := by
    have hzeq : (∑ i : Fin h, ‖ξ i - (0 : Fin h → EuclideanSpace ℝ (Fin du)) i‖ ^ 2) =
        ∑ i : Fin h, ‖ξ i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [Pi.zero_apply, sub_zero]
    rw [hzeq, hsum]
  rw [hsub0, hsum, Real.sqrt_one, mul_one, mul_one] at h1
  exact (abs_nonneg _).trans h1

private lemma quad_taylor_at_zero {h du : ℕ}
    {F : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ} {L_F : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lip : ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ F u - fderiv ℝ F v) ξ| ≤
        L_F * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2))
    (v : Fin h → EuclideanSpace ℝ (Fin du)) :
    |F v - F 0 - fderiv ℝ F 0 v| ≤ (L_F / 2) * ∑ i : Fin h, ‖v i‖ ^ 2 := by
  have h1 := Optimization.abs_sub_fderiv_le_of_l2_grad_lipschitz hF_diff hF_lip 0 v
  have hv0 : v - (0 : Fin h → EuclideanSpace ℝ (Fin du)) = v := sub_zero v
  have hsum_v :
      (∑ i : Fin h, ‖v i - (0 : Fin h → EuclideanSpace ℝ (Fin du)) i‖ ^ 2) =
      ∑ i : Fin h, ‖v i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Pi.zero_apply, sub_zero]
  rw [hv0, hsum_v] at h1
  exact h1

/-- Second-order `O(δ^2 h)` hybrid Taylor smoothing bound (`lem:smooth2`). -/
theorem abs_integral_hybrid_taylor_sub_le {h du : ℕ} [NeZero du]
    {F : (Fin h → EuclideanSpace ℝ (Fin du)) → ℝ} {L_F : ℝ}
    (hF_diff : Differentiable ℝ F)
    (hF_lip : ∀ u v ξ : Fin h → EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ F u - fderiv ℝ F v) ξ| ≤
        L_F * √(∑ i : Fin h, ‖u i - v i‖ ^ 2) * √(∑ i : Fin h, ‖ξ i‖ ^ 2))
    (δ : ℝ) :
    |∫ win : Fin h → StepSample du,
        F (fun m ↦ δ • stepNoise (win m))
      ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du) - F 0| ≤
      (L_F / 2) * δ ^ 2 * (h : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hzero : (fun win : Fin 0 → StepSample du ↦ F (fun m ↦ δ • stepNoise (win m))) =
        fun _ ↦ F 0 := funext fun win ↦ congrArg F (funext fun m ↦ Fin.elim0 m)
    rw [hzero, integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    simp
  · have hL_nn : 0 ≤ L_F := nonneg_l2_grad_lipschitz hh hF_diff hF_lip
    let μStep := banditStepMeasure h du
    let μWin := Measure.pi fun _ : Fin h ↦ μStep
    let Λ := fderiv ℝ F 0
    let noisef : (Fin h → StepSample du) → (Fin h → EuclideanSpace ℝ (Fin du)) :=
      fun win m ↦ δ • stepNoise (win m)
    have hnoisef_meas : Measurable noisef :=
      measurable_pi_iff.mpr fun m ↦
        (measurable_stepNoise du).const_smul δ |>.comp (measurable_pi_apply m)
    have hnoisef_bdd : ∀ win : Fin h → StepSample du, ∀ m : Fin h,
        ‖noisef win m‖ ≤ |δ| := fun win m ↦ by
      dsimp only [noisef]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg δ) (norm_stepNoise_le_one (win m))
    let Kbox : Set (Fin h → EuclideanSpace ℝ (Fin du)) :=
      Set.pi Set.univ fun _ ↦ Metric.closedBall 0 |δ|
    have hKbox : IsCompact Kbox := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 |δ|
    obtain ⟨CF, hCF⟩ := hKbox.exists_bound_of_continuousOn hF_diff.continuous.continuousOn
    have hint_F : Integrable (fun win ↦ F (noisef win)) μWin := by
      refine Integrable.of_bound
        (hF_diff.continuous.measurable.comp hnoisef_meas).aestronglyMeasurable
        (max CF 0) (ae_of_all _ fun win ↦ ?_)
      have hmem : noisef win ∈ Kbox :=
        fun m _ ↦ mem_closedBall_zero_iff.mpr (hnoisef_bdd win m)
      exact (hCF (noisef win) hmem).trans (le_max_left _ _)
    have hint_Λ : Integrable (fun win ↦ Λ (noisef win)) μWin :=
      Integrable.of_bound
        (Λ.continuous.measurable.comp hnoisef_meas).aestronglyMeasurable
        (‖Λ‖ * |δ|) (ae_of_all _ fun win ↦ by
          rw [Real.norm_eq_abs]
          refine (Λ.le_opNorm (noisef win)).trans
            (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (abs_nonneg δ)).2
              (hnoisef_bdd win)) (norm_nonneg Λ)))
    have hint_Λ_zero : ∫ win, Λ (noisef win) ∂μWin = 0 := by
      have hdecomp : ∀ win : Fin h → StepSample du,
          Λ (noisef win) = ∑ k : Fin h,
            (δ • Λ.comp (ContinuousLinearMap.single ℝ
              (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin du)) k)) (stepNoise (win k)) := by
        intro win
        have hsum : noisef win = ∑ k : Fin h, Pi.single k (noisef win k) :=
          (Finset.univ_sum_single (noisef win)).symm
        conv_lhs => rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsing : Pi.single k (noisef win k) =
            δ • (ContinuousLinearMap.single ℝ
              (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin du)) k (stepNoise (win k))) := by
          ext m; by_cases hm : m = k
          · rcases hm with rfl; simp [noisef]
          · simp [hm]
        rw [hsing, map_smul, smul_eq_mul]
        rfl
      have hint_term : ∀ k : Fin h, Integrable (fun win : Fin h → StepSample du ↦
          (δ • Λ.comp (ContinuousLinearMap.single ℝ
            (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin du)) k)) (stepNoise (win k))) μWin :=
        fun k ↦ by
          let L_k := δ • Λ.comp (ContinuousLinearMap.single ℝ
            (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin du)) k)
          refine Integrable.of_bound
            ((L_k.continuous.measurable.comp
              ((measurable_stepNoise du).comp (measurable_pi_apply k))).aestronglyMeasurable)
            ‖L_k‖ (ae_of_all _ fun win ↦ ?_)
          rw [Real.norm_eq_abs]
          exact (L_k.le_opNorm _).trans
            (mul_le_of_le_one_right (norm_nonneg L_k) (norm_stepNoise_le_one (win k)))
      have hterm_zero : ∀ k : Fin h,
          ∫ win : Fin h → StepSample du,
            (δ • Λ.comp (ContinuousLinearMap.single ℝ
              (fun _ : Fin h ↦ EuclideanSpace ℝ (Fin du)) k)) (stepNoise (win k)) ∂μWin = 0 := by
        intro k
        rcases h with _ | m
        · exact Fin.elim0 k
        · let L_k := δ • Λ.comp (ContinuousLinearMap.single ℝ
            (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin du)) k)
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ StepSample du) k
          have he_symm := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μStep) k).symm
          change ∫ win : Fin (m + 1) → StepSample du, L_k (stepNoise (win k)) ∂μWin = 0
          rw [← he_symm.integral_comp' (fun win : Fin (m + 1) → StepSample du ↦
            L_k (stepNoise (win k)))]
          have heq : (fun q : StepSample du × (Fin m → StepSample du) ↦
              L_k (stepNoise (e.symm q k))) =
              fun q : StepSample du × (Fin m → StepSample du) ↦ L_k (stepNoise q.1) := by
            ext q; simp [e]
          rw [heq]
          let ψq : StepSample du × (Fin m → StepSample du) → ℝ := fun q ↦ L_k (stepNoise q.1)
          have hint_q : Integrable ψq (μStep.prod (Measure.pi fun _ : Fin m ↦ μStep)) :=
            Integrable.of_bound
              ((L_k.continuous.measurable.comp
                ((measurable_stepNoise du).comp measurable_fst)).aestronglyMeasurable)
              ‖L_k‖ (ae_of_all _ fun q ↦ by
                dsimp only [ψq]; rw [Real.norm_eq_abs]
                exact (L_k.le_opNorm _).trans
                  (mul_le_of_le_one_right (norm_nonneg L_k) (norm_stepNoise_le_one q.1)))
          change ∫ q, ψq q ∂(μStep.prod (Measure.pi fun _ : Fin m ↦ μStep)) = 0
          have hslice : (fun x : StepSample du ↦
              ∫ y : Fin m → StepSample du, ψq (x, y) ∂(Measure.pi fun _ : Fin m ↦ μStep)) =
              fun x : StepSample du ↦ L_k (stepNoise x) := funext fun x ↦ by
            simp only [ψq, integral_const, probReal_univ, one_smul]
          rw [integral_prod ψq hint_q, hslice]
          have hint_step : Integrable (@stepNoise du) μStep :=
            Integrable.of_bound (measurable_stepNoise du).aestronglyMeasurable 1
              (ae_of_all _ norm_stepNoise_le_one)
          rw [L_k.integral_comp_comm hint_step, integral_stepNoise (m + 1) du, map_zero]
      simp_rw [hdecomp]
      rw [integral_finset_sum_fun Finset.univ fun k _ ↦ hint_term k]
      exact Finset.sum_eq_zero fun k _ ↦ hterm_zero k
    let rem : (Fin h → StepSample du) → ℝ := fun win ↦ F (noisef win) - F 0 - Λ (noisef win)
    have hint_rem : Integrable rem μWin :=
      (hint_F.sub (integrable_const (F 0))).sub hint_Λ
    have hrem_eq : ∫ win, rem win ∂μWin = ∫ win, F (noisef win) ∂μWin - F 0 := by
      calc ∫ win, rem win ∂μWin
          = (∫ win, (F (noisef win) - F 0) ∂μWin) - ∫ win, Λ (noisef win) ∂μWin :=
            integral_sub (hint_F.sub (integrable_const (F 0))) hint_Λ
        _ = ((∫ win, F (noisef win) ∂μWin) - ∫ _ : Fin h → StepSample du, F 0 ∂μWin) - 0 := by
            rw [integral_sub hint_F (integrable_const (F 0)), hint_Λ_zero]
        _ = ∫ win, F (noisef win) ∂μWin - F 0 := by
            rw [integral_const, probReal_univ, one_smul, sub_zero]
    have hrem_le : ∀ win, ‖rem win‖ ≤ (L_F / 2) * δ ^ 2 * (h : ℝ) := fun win ↦ by
      dsimp only [rem]; rw [Real.norm_eq_abs]
      have htaylor := quad_taylor_at_zero hF_diff hF_lip (noisef win)
      have hsum_sq : ∑ m : Fin h, ‖noisef win m‖ ^ 2 ≤ δ ^ 2 * (h : ℝ) := by
        have hterm : ∀ m : Fin h, ‖noisef win m‖ ^ 2 ≤ δ ^ 2 := fun m ↦ by
          have hm2 : ‖noisef win m‖ ^ 2 ≤ |δ| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hnoisef_bdd win m) 2
          rwa [sq_abs] at hm2
        calc ∑ m : Fin h, ‖noisef win m‖ ^ 2
            ≤ ∑ _ : Fin h, δ ^ 2 := Finset.sum_le_sum fun m _ ↦ hterm m
          _ = δ ^ 2 * (h : ℝ) := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
      calc |F (noisef win) - F 0 - Λ (noisef win)|
          ≤ (L_F / 2) * ∑ m : Fin h, ‖noisef win m‖ ^ 2 := htaylor
        _ ≤ (L_F / 2) * (δ ^ 2 * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_sq (div_nonneg hL_nn zero_le_two)
        _ = (L_F / 2) * δ ^ 2 * (h : ℝ) := by ring
    have hint_norm_rem : Integrable (fun win ↦ ‖rem win‖) μWin := hint_rem.norm
    have hmono : (∫ win, ‖rem win‖ ∂μWin) ≤
        ∫ _ : Fin h → StepSample du, (L_F / 2) * δ ^ 2 * (h : ℝ) ∂μWin :=
      integral_mono hint_norm_rem (integrable_const ((L_F / 2) * δ ^ 2 * (h : ℝ))) hrem_le
    rw [integral_const, probReal_univ, one_smul] at hmono
    have habs_rem : |∫ win, rem win ∂μWin| ≤ (L_F / 2) * δ ^ 2 * (h : ℝ) :=
      (abs_integral_le_integral_abs).trans hmono
    have heq_target : (∫ win : Fin h → StepSample du,
        F (fun m ↦ δ • stepNoise (win m))
          ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du) - F 0) =
        ∫ win, rem win ∂μWin := hrem_eq.symm
    exact (congrArg abs heq_target).trans_le habs_rem

end HybridWindowIntegrals

/-! ### 5. Past-Window Filtration and Fubini Conditioning -/

section FiltrationConditioning

/-- Restriction of a `T`-step trajectory to coordinates `r` with `r + h ≤ t`, generating the
past-window filtration `ℱ_t` strictly preceding `[t - h + 1, t]`. -/
def restrictPast (T h du t : ℕ) (ω : BanditSampleSpace T du) :
    {r : Fin T // r.1 + h ≤ t} → StepSample du :=
  fun r ↦ ω r.1

/-- Definitional unfolding of `restrictPast`. -/
theorem restrictPast_def (T h du t : ℕ) (ω : BanditSampleSpace T du) :
    restrictPast T h du t ω = fun r : {r : Fin T // r.1 + h ≤ t} ↦ ω r.1 := rfl

/-- Past-window filtration `ℱ_t` on `BanditSampleSpace T du`. -/
@[instance_reducible]
def banditFiltration (T h du t : ℕ) : MeasurableSpace (BanditSampleSpace T du) :=
  MeasurableSpace.comap (restrictPast T h du t) inferInstance

/-- Definitional unfolding of `banditFiltration`. -/
theorem banditFiltration_def (T h du t : ℕ) :
    banditFiltration T h du t =
      MeasurableSpace.comap (restrictPast T h du t) inferInstance := rfl

/-- Inclusion of `banditFiltration T h du t` in the ambient product sigma-algebra. -/
theorem banditFiltration_le (T h du t : ℕ) :
    banditFiltration T h du t ≤
      (inferInstance : MeasurableSpace (BanditSampleSpace T du)) := by
  rw [banditFiltration_def]
  exact (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1).comap_le

/-- Monotonicity of `banditFiltration T h du` in the round index `t`. -/
theorem banditFiltration_mono {T h du s t : ℕ} (hst : s ≤ t) :
    banditFiltration T h du s ≤ banditFiltration T h du t := by
  rw [banditFiltration_def, banditFiltration_def]
  let proj : ({r : Fin T // r.1 + h ≤ t} → StepSample du) →
      ({r : Fin T // r.1 + h ≤ s} → StepSample du) :=
    fun p r ↦ p ⟨r.1, le_trans r.2 hst⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _
  have heq : restrictPast T h du s = proj ∘ restrictPast T h du t := rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- A map on `BanditSampleSpace T du` that factors measurably through `restrictPast T h du t` is
measurable with respect to `banditFiltration T h du t`. -/
theorem measurable_banditFiltration_of_factor {T h du t : ℕ} {α : Type*}
    [MeasurableSpace α] {f : BanditSampleSpace T du → α}
    {g : ({r : Fin T // r.1 + h ≤ t} → StepSample du) → α}
    (hg : Measurable g) (hf : ∀ ω, f ω = g (restrictPast T h du t ω)) :
    Measurable[banditFiltration T h du t] f := by
  rw [banditFiltration_def, show f = g ∘ restrictPast T h du t from funext hf]
  exact hg.comp (Measurable.of_comap_le le_rfl)

/-- `banditNoise T du s` is strongly measurable with respect to `banditFiltration T h du t`
whenever `s + h ≤ t`. -/
theorem stronglyMeasurable_banditNoise_filtration {T h du s t : ℕ} (hst : s + h ≤ t) :
    StronglyMeasurable[banditFiltration T h du t] (banditNoise T du s) := by
  refine Measurable.stronglyMeasurable ?_
  by_cases hs : s < T
  · refine measurable_banditFiltration_of_factor (g := fun p ↦ stepNoise (p ⟨⟨s, hs⟩, hst⟩))
      ((measurable_stepNoise du).comp (measurable_pi_apply _)) (fun ω ↦ ?_)
    rw [banditNoise_def, dite_eq_left hs]; rfl
  · refine measurable_banditFiltration_of_factor (g := fun _ ↦ 0) measurable_const (fun ω ↦ ?_)
    rw [banditNoise_def, dite_eq_right hs]

/-- Window slice of `h` consecutive trajectory coordinates ending at step `t`. -/
def windowSlice (T h du t : ℕ) (_hh : 1 ≤ h) (_ht1 : h - 1 ≤ t) (ht2 : t < T)
    (ω : BanditSampleSpace T du) : Fin h → StepSample du :=
  fun m ↦ ω ⟨t - (h - 1 - m.1), by omega⟩

/-- Definitional unfolding of `windowSlice`. -/
theorem windowSlice_def (T h du t : ℕ) (hh : 1 ≤ h) (ht1 : h - 1 ≤ t) (ht2 : t < T)
    (ω : BanditSampleSpace T du) :
    windowSlice T h du t hh ht1 ht2 ω =
      fun m : Fin h ↦ ω ⟨t - (h - 1 - m.1), by omega⟩ := rfl

/-- Fubini conditional expectation identity: for any bounded strongly measurable function `Φ` of
the past coordinates (`r + h ≤ t`) and the `h`-step window slice ending at `t`, the conditional
expectation `E[Φ(past, win) | ℱ_t]` agrees almost surely with integrating `win` over the fresh
product measure `Measure.pi (fun _ : Fin h ↦ banditStepMeasure h du)`. -/
theorem condExp_past_window_ae_eq {T h du : ℕ} [NeZero du]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t : ℕ) (hh : 1 ≤ h) (ht1 : h - 1 ≤ t) (ht2 : t < T)
    (Φ : ({r : Fin T // r.1 + h ≤ t} → StepSample du) → (Fin h → StepSample du) → E)
    (hΦ_sm : StronglyMeasurable (Function.uncurry Φ))
    {C : ℝ} (hΦ_bdd : ∀ ω_past win, ‖Φ ω_past win‖ ≤ C) :
    (fun ω : BanditSampleSpace T du ↦
        ∫ win : Fin h → StepSample du, Φ (restrictPast T h du t ω) win
          ∂(Measure.pi fun _ : Fin h ↦ banditStepMeasure h du)) =ᵐ[banditMeasure T h du]
      (banditMeasure T h du)[
        fun ω ↦ Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω) |
        banditFiltration T h du t] := by
  let P := banditMeasure T h du
  let μStep := banditStepMeasure h du
  let μWin := Measure.pi fun _ : Fin h ↦ μStep
  let PastIdx := {r : Fin T // r.1 + h ≤ t}
  let RestIdx := {r : Fin T // ¬(r.1 + h ≤ t)}
  let WinIdx := {r : RestIdx // r.1.1 ≤ t}
  let FutIdx := {r : RestIdx // ¬(r.1.1 ≤ t)}
  let μPast := Measure.pi fun _ : PastIdx ↦ μStep
  let μRest := Measure.pi fun _ : RestIdx ↦ μStep
  let μWinRaw := Measure.pi fun _ : WinIdx ↦ μStep
  let μFut := Measure.pi fun _ : FutIdx ↦ μStep
  let winEquiv : WinIdx ≃ Fin h :=
    { toFun := fun r ↦
        ⟨r.1.1.1 - (t - (h - 1)), by
          have h1 : ¬(r.1.1.1 + h ≤ t) := r.1.2
          have h2 : r.1.1.1 ≤ t := r.2
          omega⟩
      invFun := fun m ↦
        ⟨⟨⟨t - (h - 1 - m.1), lt_of_le_of_lt (Nat.sub_le _ _) ht2⟩,
          by have hm := m.isLt; simp only; omega⟩,
          Nat.sub_le _ _⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext (Fin.ext (by
        have h1 : ¬(r.1.1.1 + h ≤ t) := r.1.2
        have h2 : r.1.1.1 ≤ t := r.2
        simp only
        omega)))
      right_inv := fun m ↦ Fin.ext (by have hm := m.isLt; simp only; omega) }
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin T ↦ StepSample du) (fun r : Fin T ↦ r.1 + h ≤ t)
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : RestIdx ↦ StepSample du) (fun r : RestIdx ↦ r.1.1 ≤ t)
  let e3 := MeasurableEquiv.piCongrLeft (fun _ : WinIdx ↦ StepSample du) winEquiv.symm
  have he1 : MeasurePreserving e1 P (μPast.prod μRest) := by
    simpa only [P, μPast, μRest, banditMeasure_def] using
      measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin T ↦ μStep) (fun r : Fin T ↦ r.1 + h ≤ t)
  have he2 : MeasurePreserving e2 μRest (μWinRaw.prod μFut) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : RestIdx ↦ μStep) (fun r : RestIdx ↦ r.1.1 ≤ t)
  have he3 : MeasurePreserving e3 μWin μWinRaw :=
    measurePreserving_piCongrLeft (fun _ : WinIdx ↦ μStep) winEquiv.symm
  let e : BanditSampleSpace T du ≃ᵐ
      (PastIdx → StepSample du) × ((Fin h → StepSample du) × (FutIdx → StepSample du)) :=
    e1.trans ((MeasurableEquiv.refl _).prodCongr
      (e2.trans (e3.symm.prodCongr (MeasurableEquiv.refl _))))
  have he : MeasurePreserving e P (μPast.prod (μWin.prod μFut)) :=
    ((MeasurePreserving.id μPast).prod
      ((he3.symm.prod (MeasurePreserving.id μFut)).comp he2)).comp he1
  have he_fst : ∀ ω : BanditSampleSpace T du, (e ω).1 = restrictPast T h du t ω := by
    intro ω; refine funext fun r ↦ rfl
  have he_snd_fst : ∀ ω : BanditSampleSpace T du,
      (e ω).2.1 = windowSlice T h du t hh ht1 ht2 ω := fun ω ↦ by
    refine funext fun m ↦ rfl
  let g_past : (PastIdx → StepSample du) → E := fun ω_past ↦
    ∫ win : Fin h → StepSample du, Φ ω_past win ∂μWin
  let g : BanditSampleSpace T du → E := fun ω ↦ g_past (restrictPast T h du t ω)
  have hg_past_sm : StronglyMeasurable g_past :=
    hΦ_sm.integral_prod_right'
  have hg_sm_filt : StronglyMeasurable[banditFiltration T h du t] g := by
    rw [banditFiltration_def]
    exact hg_past_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg_aestr : AEStronglyMeasurable g P :=
    (hg_sm_filt.mono (banditFiltration_le T h du t)).aestronglyMeasurable
  have hf_sm : StronglyMeasurable (fun ω : BanditSampleSpace T du ↦
      Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) := by
    have hcomp : (fun ω : BanditSampleSpace T du ↦
        Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) =
        (Function.uncurry Φ) ∘ fun ω ↦ ((e ω).1, (e ω).2.1) := by
      refine funext fun ω ↦ ?_; simp [he_fst ω, he_snd_fst ω]
    rw [hcomp]
    exact hΦ_sm.comp_measurable ((measurable_fst.comp e.measurable).prodMk
      (measurable_fst.comp (measurable_snd.comp e.measurable)))
  have hf_int : Integrable (fun ω : BanditSampleSpace T du ↦
      Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) P :=
    Integrable.of_bound hf_sm.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun ω ↦ (hΦ_bdd _ _).trans (le_max_left _ _))
  have hg_past_norm_le : ∀ ω_past, ‖g_past ω_past‖ ≤ max C 0 := fun ω_past ↦ by
    change ‖∫ win, Φ ω_past win ∂μWin‖ ≤ max C 0
    have hint_win : Integrable (fun win : Fin h → StepSample du ↦ ‖Φ ω_past win‖) μWin :=
      (Integrable.of_bound
        ((hΦ_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (max C 0) (ae_of_all _ fun win ↦ (hΦ_bdd _ _).trans (le_max_left _ _))).norm
    calc ‖∫ win, Φ ω_past win ∂μWin‖
        ≤ ∫ win, ‖Φ ω_past win‖ ∂μWin := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Fin h → StepSample du, max C 0 ∂μWin :=
          integral_mono hint_win (integrable_const (max C 0))
            (fun win ↦ (hΦ_bdd _ _).trans (le_max_left _ _))
      _ = max C 0 := by rw [integral_const, probReal_univ, one_smul]
  refine ae_eq_condExp_of_forall_setIntegral_eq (banditFiltration_le T h du t) hf_int
    (fun s hs _ ↦ ?_) (fun s hs _ ↦ ?_) hg_sm_filt.aestronglyMeasurable
  · exact Integrable.integrableOn (Integrable.of_bound hg_aestr (max C 0)
      (ae_of_all _ fun ω ↦ hg_past_norm_le (restrictPast T h du t ω)))
  · rw [banditFiltration_def] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    have hpre : (restrictPast T h du t) ⁻¹' s₀ = e ⁻¹' (s₀ ×ˢ Set.univ) := by
      ext ω; simp [he_fst ω]
    have hg_eq : (fun ω ↦ g ω) = fun ω ↦ g_past (e ω).1 :=
      funext fun ω ↦ by simp [g, he_fst ω]
    have hf_eq : (fun ω ↦ Φ (restrictPast T h du t ω) (windowSlice T h du t hh ht1 ht2 ω)) =
        fun ω ↦ Φ (e ω).1 (e ω).2.1 :=
      funext fun ω ↦ by simp [he_fst ω, he_snd_fst ω]
    rw [hpre, hg_eq, hf_eq,
      he.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ g_past q.1) (s₀ ×ˢ Set.univ),
      he.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ Φ q.1 q.2.1) (s₀ ×ˢ Set.univ)]
    have hint_L : IntegrableOn
        (fun q : (PastIdx → StepSample du) × ((Fin h → StepSample du) × (FutIdx → StepSample du)) ↦
          g_past q.1)
        (s₀ ×ˢ Set.univ) (μPast.prod (μWin.prod μFut)) :=
      Integrable.integrableOn (Integrable.of_bound
        (hg_past_sm.comp_measurable measurable_fst).aestronglyMeasurable (max C 0)
        (ae_of_all _ fun q ↦ hg_past_norm_le q.1))
    have hint_R : IntegrableOn
        (fun q : (PastIdx → StepSample du) × ((Fin h → StepSample du) × (FutIdx → StepSample du)) ↦
          Φ q.1 q.2.1)
        (s₀ ×ˢ Set.univ) (μPast.prod (μWin.prod μFut)) :=
      Integrable.integrableOn (Integrable.of_bound
        (hΦ_sm.comp_measurable
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aestronglyMeasurable
        (max C 0) (ae_of_all _ fun q ↦ (hΦ_bdd _ _).trans (le_max_left _ _)))
    rw [setIntegral_prod _ hint_L, setIntegral_prod _ hint_R]
    refine setIntegral_congr_fun hs₀ fun p _ ↦ ?_
    simp only [Measure.restrict_univ]
    rw [integral_const, probReal_univ, one_smul]
    have hint_wf : Integrable (fun wf : (Fin h → StepSample du) × (FutIdx → StepSample du) ↦
        Φ p wf.1) (μWin.prod μFut) :=
      Integrable.of_bound
        ((hΦ_sm.comp_measurable (measurable_const.prodMk measurable_fst)).aestronglyMeasurable)
        (max C 0) (ae_of_all _ fun wf ↦ (hΦ_bdd _ _).trans (le_max_left _ _))
    rw [integral_prod _ hint_wf]
    refine integral_congr_ae (ae_of_all _ fun win ↦ ?_)
    dsimp only
    rw [integral_const, probReal_univ, one_smul]

end FiltrationConditioning

end Papers.arxiv_2305_17552

