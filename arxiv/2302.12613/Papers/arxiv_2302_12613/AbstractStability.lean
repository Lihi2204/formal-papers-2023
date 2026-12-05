module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.AbstractMild

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Abstract Autonomous Linear FDE Solution Semigroup and Positivity

This module constructs the solution `C₀`-semigroup `abstractFdeSemigroup` of the abstract
autonomous linear FDE $u'(t) = A u(t) + B(u_t)$ on $E = C([-\tau, 0], X)$, establishes linearity
and quantitative exponential norm bounds on mild solutions, and proves positivity under assumption
`(H)` (`isPositiveLinearMap_abstractFdeSemigroup`) for Section 3 of Xiao-Qiang Zhao,
*The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613`),
under standard Lean axioms.

## Main declarations

* `abstractFdeSolution_add`, `abstractFdeSolution_smul`, `abstractFdeSolution_shift`
* `abstractFdeOperator`, `abstractFdeSemigroup`, `abstractFdeSemigroup_apply`
* `isPositiveLinearMap_abstractFdeSemigroup`

## Source correspondence

* `main.tex`, Section 3 (lines 402–418):
  positive solution semigroup $\mathcal{T}(t)$ on $E = C([-\tau, 0], X)$ under `(H)`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open scoped Papers.arxiv_2302_12613

section AbstractFdeSemigroup

open TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Linearity in `φ`: `abstractFdeSolution` respects addition. -/
theorem abstractFdeSolution_add (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ ψ : C(Set.Icc (-τ) 0, X)) {t : ℝ}
    (ht : t ∈ Set.Ici (-τ)) :
    abstractFdeSolution T_A hτ B (φ + ψ) t =
      abstractFdeSolution T_A hτ B φ t + abstractFdeSolution T_A hτ B ψ t := by
  let uφ := abstractFdeSolution T_A hτ B φ
  let uψ := abstractFdeSolution T_A hτ B ψ
  have huφ_c : ContinuousOn uφ (Set.Ici (-τ)) :=
    (continuous_abstractFdeSolution T_A hτ B φ).continuousOn
  have huψ_c : ContinuousOn uψ (Set.Ici (-τ)) :=
    (continuous_abstractFdeSolution T_A hτ B ψ).continuousOn
  have hsum : IsAbstractFdeMildSolution T_A hτ B (φ + ψ) (uφ + uψ) := by
    refine ⟨huφ_c.add huψ_c, fun θ ↦ by
      simp [uφ, uψ, abstractFdeSolution_of_mem_Icc], fun s hs ↦ ?_⟩
    obtain ⟨huφ1, _, hduhφ⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B φ
    obtain ⟨huψ1, _, hduhψ⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B ψ
    have hfφ : ContinuousOn (fun r ↦ B (clampedHistorySegment τ uφ huφ1 r)) (Set.Ici 0) :=
      (B.continuous.comp (continuous_clampedHistorySegment hτ huφ1)).continuousOn
    have hfψ : ContinuousOn (fun r ↦ B (clampedHistorySegment τ uψ huψ1 r)) (Set.Ici 0) :=
      (B.continuous.comp (continuous_clampedHistorySegment hτ huψ1)).continuousOn
    dsimp only [Pi.add_apply, uφ, uψ]
    rw [hduhφ s hs, hduhψ s hs, ← T_A.duhamel_add hfφ hfψ, ContinuousMap.add_apply]
    simp only [T_A.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [Pi.add_apply]
    rw [← map_add]
    refine congrArg (fun φ' ↦ T_A.realOperator (s - r) (B φ')) (ContinuousMap.ext fun θ ↦ ?_)
    rw [ContinuousMap.add_apply, clampedHistorySegment_apply_of_nonneg _ hr.1.le,
      clampedHistorySegment_apply_of_nonneg _ hr.1.le,
      clampedHistorySegment_apply_of_nonneg _ hr.1.le, Pi.add_apply]
  exact (hsum.eqOn_abstractFdeSolution ht).symm

/-- Linearity in `φ`: `abstractFdeSolution` respects scalar multiplication. -/
theorem abstractFdeSolution_smul (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (c : ℝ) (φ : C(Set.Icc (-τ) 0, X)) {t : ℝ}
    (ht : t ∈ Set.Ici (-τ)) :
    abstractFdeSolution T_A hτ B (c • φ) t = c • abstractFdeSolution T_A hτ B φ t := by
  let uφ := abstractFdeSolution T_A hτ B φ
  have huφ_c : ContinuousOn uφ (Set.Ici (-τ)) :=
    (continuous_abstractFdeSolution T_A hτ B φ).continuousOn
  have hsmul : IsAbstractFdeMildSolution T_A hτ B (c • φ) (c • uφ) := by
    refine ⟨huφ_c.const_smul c, fun θ ↦ by
      simp [uφ, abstractFdeSolution_of_mem_Icc], fun s hs ↦ ?_⟩
    obtain ⟨huφ1, _, hduhφ⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B φ
    dsimp only [Pi.smul_apply, uφ]
    rw [hduhφ s hs, ← T_A.duhamel_smul, ContinuousMap.smul_apply]
    simp only [T_A.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [Pi.smul_apply]
    rw [← map_smul]
    refine congrArg (fun φ' ↦ T_A.realOperator (s - r) (B φ')) (ContinuousMap.ext fun θ ↦ ?_)
    rw [ContinuousMap.smul_apply, clampedHistorySegment_apply_of_nonneg _ hr.1.le,
      clampedHistorySegment_apply_of_nonneg _ hr.1.le, Pi.smul_apply]
  exact (hsmul.eqOn_abstractFdeSolution ht).symm

/-- Uniform norm bound on `[-τ, T]`: iterating `fdePicardMap` from `0` gives an explicit
exponential-factorial bound `‖u(t, φ)‖ ≤ M₀ * (1 + K * T * exp (K * T)) * ‖φ‖`. -/
theorem norm_abstractFdeSolution_le (T_A : StronglyContinuousSemigroup X) {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X)
    {ω M : ℝ} (hb : T_A.HasGrowthBound ω M) (φ : C(Set.Icc (-τ) 0, X))
    {t : ℝ} (ht : t ∈ Set.Icc (-τ) T) :
    let M₀ : ℝ := M * Real.exp (max ω 0 * T)
    let K : ℝ := M₀ * ‖B‖
    ‖abstractFdeSolution T_A hτ B φ t‖ ≤
      M₀ * (1 + K * T * Real.exp (K * T)) * ‖φ‖ := by
  intro M₀ K
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hM₀_ge : 1 ≤ M₀ := by
    dsimp only [M₀]
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ M * Real.exp (max ω 0 * T) := mul_le_mul hb.one_le
          (Real.one_le_exp (mul_nonneg (le_max_right ω 0) hT)) zero_le_one hM_pos.le
  have hM₀_nn : 0 ≤ M₀ := zero_le_one.trans hM₀_ge
  have hK_nn : 0 ≤ K := mul_nonneg hM₀_nn (norm_nonneg B)
  set u := (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose
  have hu : fdePicardMap T_A hτ hT B φ u = u :=
    (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose_spec.1
  let F := fdePicardMap T_A hτ hT B φ
  have hF0 : ‖F 0 - 0‖ ≤ M₀ * ‖φ‖ := by
    rw [sub_zero]
    refine (ContinuousMap.norm_le _ (mul_nonneg hM₀_nn (norm_nonneg φ))).mpr fun s ↦ ?_
    by_cases hs : (s : ℝ) ≤ 0
    · rw [show F 0 s = fdePicardMap T_A hτ hT B φ 0 s from rfl,
        fdePicardMap_apply_of_le T_A hτ hT B φ 0 hs]
      exact (φ.norm_coe_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg φ) hM₀_ge)
    · push Not at hs
      rw [show F 0 s = fdePicardMap T_A hτ hT B φ 0 s from rfl,
        fdePicardMap_apply_of_pos T_A hτ hT B φ 0 hs, T_A.duhamel_apply]
      have hzero_int : ∫ r in Set.Ioc 0 (s : ℝ),
          T_A.realOperator ((s : ℝ) - r)
            (B (clampedHistorySegment τ (extendFromHorizon hτ hT 0)
              (continuousOn_extendFromHorizon hτ hT 0) r)) = 0 := by
        have hcongr : ∫ r in Set.Ioc 0 (s : ℝ),
            T_A.realOperator ((s : ℝ) - r)
              (B (clampedHistorySegment τ (extendFromHorizon hτ hT 0)
                (continuousOn_extendFromHorizon hτ hT 0) r)) =
            ∫ _r in Set.Ioc 0 (s : ℝ), (0 : X) :=
          setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
            have hseg0 :
                clampedHistorySegment τ (extendFromHorizon hτ hT (0 : C(Set.Icc (-τ) T, X)))
                  (continuousOn_extendFromHorizon hτ hT 0) r = 0 := by
              ext θ
              rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le, ContinuousMap.zero_apply]
              have hθ1 : -τ ≤ (θ : ℝ) := θ.2.1
              have hθ2 : (θ : ℝ) ≤ 0 := θ.2.2
              have hs2 : (s : ℝ) ≤ T := s.2.2
              have hmr : r + (θ : ℝ) ∈ Set.Icc (-τ) T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
              rw [extendFromHorizon_apply_of_mem hτ hT (0 : C(Set.Icc (-τ) T, X)) hmr,
                ContinuousMap.zero_apply]
            rw [hseg0, map_zero, map_zero]
        rw [hcongr, MeasureTheory.integral_zero]
      rw [hzero_int, add_zero]
      have hTA_s : ‖T_A.realOperator (s : ℝ)‖ ≤ M₀ :=
        hb.norm_le_mul_exp_max_zero_mul_of_le hs.le s.2.2
      exact ((T_A.realOperator (s : ℝ)).le_opNorm _).trans
        (mul_le_mul hTA_s (φ.norm_coe_le_norm _) (norm_nonneg _) hM₀_nn)
  have hstep : ∀ j : ℕ, ∀ s : Set.Icc (-τ) T,
      ‖(F^[j + 1] 0) s - (F^[j] 0) s‖ ≤ (K * T) ^ j / j.factorial * (M₀ * ‖φ‖) := fun j s ↦ by
    have h1 := dist_iterate_fdePicardMap_le T_A hτ hT B φ hb j (F 0) 0 s
    rw [Function.iterate_succ_apply]
    refine h1.trans ?_
    have hms : max (s : ℝ) 0 ≤ T := max_le s.2.2 hT
    exact mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hK_nn (le_max_right _ _))
        (mul_le_mul_of_nonneg_left hms hK_nn) j) (Nat.cast_nonneg _))
      hF0 (norm_nonneg _) (by positivity)
  have hu_diff : ∀ m : ℕ, ‖u ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩‖ ≤
      (K * T) ^ m / m.factorial * ‖u‖ := fun m ↦ by
    have hu_it : (F^[m] u) = u := Function.IsFixedPt.iterate hu m
    calc ‖u ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩‖
        = ‖(F^[m] u) ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩‖ := by rw [hu_it]
      _ ≤ (K * max t 0) ^ m / m.factorial * ‖u - 0‖ :=
          dist_iterate_fdePicardMap_le T_A hτ hT B φ hb m u 0 ⟨t, ht⟩
      _ ≤ (K * T) ^ m / m.factorial * ‖u‖ := by
          rw [sub_zero]
          have hmt : max t 0 ≤ T := max_le ht.2 hT
          gcongr
  have htel : ∀ m : ℕ, ‖(F^[m] 0) ⟨t, ht⟩‖ ≤ Real.exp (K * T) * (M₀ * ‖φ‖) := fun m ↦ by
    have hsum_le : ‖(F^[m] 0) ⟨t, ht⟩‖ ≤
        ∑ j ∈ Finset.range m, (K * T) ^ j / j.factorial * (M₀ * ‖φ‖) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have htri : ‖(F^[m + 1] 0) ⟨t, ht⟩‖ ≤
            ‖(F^[m] 0) ⟨t, ht⟩‖ + ‖(F^[m + 1] 0) ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩‖ := by
          simpa only [add_sub_cancel] using norm_add_le ((F^[m] 0) ⟨t, ht⟩)
            ((F^[m + 1] 0) ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩)
        exact htri.trans (add_le_add ih (hstep m ⟨t, ht⟩))
    refine hsum_le.trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM₀_nn (norm_nonneg φ))
    exact Real.sum_le_exp_of_nonneg (mul_nonneg hK_nn hT) m
  have hlim_rhs : Tendsto (fun m : ℕ ↦ Real.exp (K * T) * (M₀ * ‖φ‖) +
      (K * T) ^ m / m.factorial * ‖u‖) atTop (𝓝 (Real.exp (K * T) * (M₀ * ‖φ‖))) := by
    have hlim_zero : Tendsto (fun m : ℕ ↦ (K * T) ^ m / m.factorial * ‖u‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).mul_const ‖u‖
    simpa only [add_zero] using tendsto_const_nhds.add hlim_zero
  have hbound_exp : ‖u ⟨t, ht⟩‖ ≤ Real.exp (K * T) * (M₀ * ‖φ‖) := by
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards with m
    calc ‖u ⟨t, ht⟩‖
        ≤ ‖(F^[m] 0) ⟨t, ht⟩‖ + ‖u ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩‖ := by
          simpa only [add_sub_cancel] using norm_add_le ((F^[m] 0) ⟨t, ht⟩)
            (u ⟨t, ht⟩ - (F^[m] 0) ⟨t, ht⟩)
      _ ≤ Real.exp (K * T) * (M₀ * ‖φ‖) + (K * T) ^ m / m.factorial * ‖u‖ :=
          add_le_add (htel m) (hu_diff m)
  rw [abstractFdeSolution_eq_fixedPt T_A hτ hT B φ hu ht]
  have hexp_le : Real.exp (K * T) ≤ 1 + K * T * Real.exp (K * T) := by
    have h1 := Real.add_one_le_exp (-(K * T))
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (K * T))
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  calc ‖u ⟨t, ht⟩‖ ≤ Real.exp (K * T) * (M₀ * ‖φ‖) := hbound_exp
    _ = M₀ * Real.exp (K * T) * ‖φ‖ := by ring
    _ ≤ M₀ * (1 + K * T * Real.exp (K * T)) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hM₀_nn) (norm_nonneg φ)

/-- Semiflow property of mild solutions: shifting `u(·, φ)` by `s ≥ 0` yields the mild solution
starting from the history segment `u_s(φ)`. -/
theorem abstractFdeSolution_shift (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (φ : C(Set.Icc (-τ) 0, X)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : -τ ≤ t) :
    abstractFdeSolution T_A hτ B φ (s + t) =
      abstractFdeSolution T_A hτ B
        (abstractHistorySegment (τ := τ)
          (continuous_abstractFdeSolution T_A hτ B φ).continuousOn hs) t := by
  let u := abstractFdeSolution T_A hτ B φ
  have hu_cont : Continuous u := continuous_abstractFdeSolution T_A hτ B φ
  let ψ : C(Set.Icc (-τ) 0, X) := abstractHistorySegment (τ := τ) hu_cont.continuousOn hs
  let v : ℝ → X := fun r ↦ u (s + r)
  have hv_mild : IsAbstractFdeMildSolution T_A hτ B ψ v := by
    have hv_cont : ContinuousOn v (Set.Ici (-τ)) :=
      (hu_cont.comp (continuous_const.add continuous_id)).continuousOn
    refine ⟨hv_cont, fun θ ↦ rfl, fun r hr ↦ ?_⟩
    obtain ⟨hu_c, _, hu_duh⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B φ
    have hf : ContinuousOn (fun w ↦ B (clampedHistorySegment τ u hu_c w)) (Set.Ici 0) :=
      (B.continuous.comp (continuous_clampedHistorySegment hτ hu_c)).continuousOn
    dsimp only [v, u]
    rw [hu_duh (s + r) (add_nonneg hs hr), T_A.duhamel_add_right hf _ hs hr,
      ← hu_duh s hs]
    have hψ0 : ψ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ = abstractFdeSolution T_A hτ B φ s := by
      simp [ψ, u]
    rw [hψ0, T_A.duhamel_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    congr 2
    ext θ
    rw [clampedHistorySegment_apply_of_nonneg _ (add_nonneg hs hw.1.le),
      clampedHistorySegment_apply_of_nonneg _ hw.1.le]
    dsimp only [v, u]
    rw [add_assoc]
  exact hv_mild.eqOn_abstractFdeSolution ht

/-- The time-`t` history-segment operator `Q(t) : C([-τ, 0], X) →L[ℝ] C([-τ, 0], X)` (`t : ℝ≥0`)
mapping `φ` to `u_t(·, φ)`. -/
def abstractFdeOperator (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (t : ℝ≥0) :
    C(Set.Icc (-τ) 0, X) →L[ℝ] C(Set.Icc (-τ) 0, X) :=
  let ω := T_A.existsGrowthBound.choose
  let M := T_A.existsGrowthBound.choose_spec.choose
  let M₀ : ℝ := M * Real.exp (max ω 0 * (t : ℝ))
  let K : ℝ := M₀ * ‖B‖
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        abstractHistorySegment (continuous_abstractFdeSolution T_A hτ B φ).continuousOn t.2
      map_add' := fun φ ψ ↦ by
        ext θ
        simp only [abstractHistorySegment_apply, ContinuousMap.add_apply]
        have hle : -τ ≤ (t : ℝ) + (θ : ℝ) :=
          le_add_of_nonneg_of_le t.coe_nonneg θ.2.1
        exact abstractFdeSolution_add T_A hτ B φ ψ hle
      map_smul' := fun c φ ↦ by
        ext θ
        simp only [abstractHistorySegment_apply, ContinuousMap.smul_apply, RingHom.id_apply]
        have hle : -τ ≤ (t : ℝ) + (θ : ℝ) :=
          le_add_of_nonneg_of_le t.coe_nonneg θ.2.1
        exact abstractFdeSolution_smul T_A hτ B c φ hle }
    (M₀ * (1 + K * (t : ℝ) * Real.exp (K * (t : ℝ))))
    (fun φ ↦ by
      have hb := T_A.existsGrowthBound.choose_spec.choose_spec
      have hM₀_nn : 0 ≤ M₀ := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
      have hK_nn : 0 ≤ K := mul_nonneg hM₀_nn (norm_nonneg B)
      have hC_nn : 0 ≤ M₀ * (1 + K * (t : ℝ) * Real.exp (K * (t : ℝ))) * ‖φ‖ := by
        have := t.2; positivity
      refine (ContinuousMap.norm_le _ hC_nn).mpr fun θ ↦ ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, abstractHistorySegment_apply]
      exact norm_abstractFdeSolution_le T_A hτ t.coe_nonneg B hb φ
        ⟨le_add_of_nonneg_of_le t.coe_nonneg θ.2.1, add_le_of_nonpos_right θ.2.2⟩)

@[simp, grind =]
theorem abstractFdeOperator_apply (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (t : ℝ≥0) (φ : C(Set.Icc (-τ) 0, X))
    (θ : Set.Icc (-τ) 0) :
    abstractFdeOperator T_A hτ B t φ θ = abstractFdeSolution T_A hτ B φ ((t : ℝ) + (θ : ℝ)) := by
  rw [abstractFdeOperator]; rfl

/-- **Solution `C₀`-semigroup of `u'(t) = A u(t) + B(u_t)`**: the family `Q(t) φ = u_t(·, φ)`
forms a strongly continuous semigroup on `E = C(Set.Icc (-τ) 0, X)`. -/
def abstractFdeSemigroup (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    StronglyContinuousSemigroup C(Set.Icc (-τ) 0, X) where
  toFun := abstractFdeOperator T_A hτ B
  map_zero' := by
    ext φ θ
    simp [abstractFdeOperator_apply]
  map_add' s t := by
    ext φ θ
    change abstractFdeOperator T_A hτ B (s + t) φ θ =
      abstractFdeOperator T_A hτ B s (abstractFdeOperator T_A hτ B t φ) θ
    rw [abstractFdeOperator_apply, abstractFdeOperator_apply, NNReal.coe_add, add_comm (s : ℝ),
      add_assoc]
    have hle : -τ ≤ (s : ℝ) + (θ : ℝ) := le_add_of_nonneg_of_le s.coe_nonneg θ.2.1
    have hsh := abstractFdeSolution_shift T_A hτ B φ t.coe_nonneg hle
    refine hsh.trans ?_
    refine congrArg (fun φ' ↦ abstractFdeSolution T_A hτ B φ' ((s : ℝ) + (θ : ℝ)))
      (ContinuousMap.ext fun θ' ↦ ?_)
    rw [abstractHistorySegment_apply, abstractFdeOperator_apply]
  continuousAt_zero' φ := by
    have hu_cont : Continuous (abstractFdeSolution T_A hτ B φ) :=
      continuous_abstractFdeSolution T_A hτ B φ
    have hcl := continuous_clampedHistorySegment hτ hu_cont.continuousOn
    have h0 : clampedHistorySegment τ _ hu_cont.continuousOn 0 = φ := by
      ext θ
      rw [clampedHistorySegment_apply_of_nonneg _ le_rfl, zero_add,
        abstractFdeSolution_of_mem_Icc]
    have hφ0 : abstractFdeOperator T_A hτ B 0 φ = φ := by
      ext θ; simp [abstractFdeOperator_apply]
    rw [ContinuousAt, hφ0]
    have hcoe : Continuous (fun t : ℝ≥0 ↦ (t : ℝ)) := NNReal.continuous_coe
    have htend := (hcl.comp hcoe).tendsto (0 : ℝ≥0)
    have hcomp0 : (clampedHistorySegment τ _ hu_cont.continuousOn ∘ fun t : ℝ≥0 ↦ (t : ℝ)) 0 =
        φ := h0
    rw [hcomp0] at htend
    refine htend.congr fun t ↦ ?_
    ext θ
    have h1 := clampedHistorySegment_apply_of_nonneg hu_cont.continuousOn (t := (t : ℝ)) t.2 θ
    exact h1.trans (abstractFdeOperator_apply T_A hτ B t φ θ).symm

theorem abstractFdeSemigroup_def (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (t : ℝ≥0) :
    abstractFdeSemigroup T_A hτ B t = abstractFdeOperator T_A hτ B t := rfl

@[simp, grind =]
theorem abstractFdeSemigroup_apply (T_A : StronglyContinuousSemigroup X) {τ : ℝ} (hτ : 0 ≤ τ)
    (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (t : ℝ≥0) (φ : C(Set.Icc (-τ) 0, X))
    (θ : Set.Icc (-τ) 0) :
    abstractFdeSemigroup T_A hτ B t φ θ =
      abstractFdeSolution T_A hτ B φ ((t : ℝ) + (θ : ℝ)) := by
  rw [abstractFdeSemigroup_def, abstractFdeOperator_apply]

/-- **Positivity of the solution semigroup `Q(t)`**: if `T_A` is a positive `C₀`-semigroup on an
ordered Banach space `X` with closed positive cone and `B : C([-τ, 0], X) →L[ℝ] X` is positive,
then every `Q(t) = abstractFdeSemigroup T_A hτ B t` is a positive bounded linear operator on
`C([-τ, 0], X)`. -/
theorem isPositiveLinearMap_abstractFdeSemigroup [PartialOrder X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [OrderClosedTopology X]
    (T_A : StronglyContinuousSemigroup X) (hTA : ∀ t : ℝ≥0, IsPositiveLinearMap (T_A t))
    {τ : ℝ} (hτ : 0 ≤ τ) {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X} (hB : IsPositiveLinearMap B)
    (t : ℝ≥0) :
    IsPositiveLinearMap (abstractFdeSemigroup T_A hτ B t) := by
  intro φ hφ θ
  change 0 ≤ abstractFdeSemigroup T_A hτ B t φ θ
  rw [abstractFdeSemigroup_apply]
  set T : ℝ := (t : ℝ)
  have hT : 0 ≤ T := t.2
  have hmem : (t : ℝ) + (θ : ℝ) ∈ Set.Icc (-τ) T := by
    have hθ1 : -τ ≤ (θ : ℝ) := θ.2.1
    have hθ2 : (θ : ℝ) ≤ 0 := θ.2.2
    exact ⟨by linarith, by linarith⟩
  let F := fdePicardMap T_A hτ hT B φ
  set u := (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose
  have hu : F u = u := (existsUnique_fixedPt_fdePicardMap T_A hτ hT B φ).choose_spec.1
  rw [abstractFdeSolution_eq_fixedPt T_A hτ hT B φ hu hmem]
  have hTA_real : ∀ r : ℝ, ∀ x : X, 0 ≤ x → 0 ≤ T_A.realOperator r x := fun r x hx ↦ by
    rw [T_A.realOperator_def]
    exact hTA r.toNNReal hx
  have hF_pos : ∀ w : C(Set.Icc (-τ) T, X), 0 ≤ w → 0 ≤ F w := fun w hw s ↦ by
    change 0 ≤ fdePicardMap T_A hτ hT B φ w s
    by_cases hs : (s : ℝ) ≤ 0
    · rw [fdePicardMap_apply_of_le T_A hτ hT B φ w hs]
      exact hφ _
    · push Not at hs
      rw [fdePicardMap_apply_of_pos T_A hτ hT B φ w hs, T_A.duhamel_apply]
      refine add_nonneg (hTA_real (s : ℝ) _ (hφ _)) ?_
      let g : ℝ → X := fun r ↦ T_A.realOperator ((s : ℝ) - r)
        (B (clampedHistorySegment τ (extendFromHorizon hτ hT w)
          (continuousOn_extendFromHorizon hτ hT w) r))
      have hg_cont : ContinuousOn g (Set.Icc 0 (s : ℝ)) :=
        T_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (B.continuous.comp (continuous_clampedHistorySegment hτ
            (continuousOn_extendFromHorizon hτ hT w))).continuousOn
      have hg_int : IntegrableOn g (Set.Ioc 0 (s : ℝ)) volume :=
        (hg_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hg_nn : ∀ r ∈ Set.Ioc 0 (s : ℝ), 0 ≤ g r := fun r hr ↦ by
        refine hTA_real ((s : ℝ) - r) _ (hB fun θ' ↦ ?_)
        change 0 ≤ clampedHistorySegment τ _ _ r θ'
        rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le]
        have hθ1 : -τ ≤ (θ' : ℝ) := θ'.2.1
        have hθ2 : (θ' : ℝ) ≤ 0 := θ'.2.2
        have hs2 : (s : ℝ) ≤ T := s.2.2
        have hmr : r + (θ' : ℝ) ∈ Set.Icc (-τ) T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [extendFromHorizon_apply_of_mem hτ hT w hmr]
        exact hw ⟨r + (θ' : ℝ), hmr⟩
      by_contra hneg
      obtain ⟨ℓ, hℓ_pos, hℓ_neg⟩ :=
        (isProperConvexCone_nonneg_of_orderClosed (W := X)).exists_dualCone_apply_neg hneg
      have hℓ_int : 0 ≤ ℓ (∫ r in Set.Ioc 0 (s : ℝ), g r) := by
        rw [← ℓ.integral_comp_comm hg_int]
        exact setIntegral_nonneg measurableSet_Ioc fun r hr ↦ hℓ_pos _ (hg_nn r hr)
      exact hℓ_neg.not_ge hℓ_int
  have hiter_nn : ∀ m : ℕ, 0 ≤ (F^[m] 0) := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact hF_pos _ ih
  obtain ⟨ω, M, hb⟩ := T_A.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T) * ‖B‖
  have htend_u : Tendsto (fun m : ℕ ↦ (F^[m] 0) ⟨(t : ℝ) + (θ : ℝ), hmem⟩)
      atTop (𝓝 (u ⟨(t : ℝ) + (θ : ℝ), hmem⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_)
      (by simpa only [zero_mul] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).mul_const ‖u‖)
    rw [norm_sub_rev]
    have hu_it : (F^[m] u) = u := Function.IsFixedPt.iterate hu m
    calc ‖u ⟨(t : ℝ) + (θ : ℝ), hmem⟩ - (F^[m] 0) ⟨(t : ℝ) + (θ : ℝ), hmem⟩‖
        = ‖(F^[m] u) ⟨(t : ℝ) + (θ : ℝ), hmem⟩ - (F^[m] 0) ⟨(t : ℝ) + (θ : ℝ), hmem⟩‖ := by
          rw [hu_it]
      _ ≤ (K * max ((t : ℝ) + (θ : ℝ)) 0) ^ m / m.factorial * ‖u - 0‖ :=
          dist_iterate_fdePicardMap_le T_A hτ hT B φ hb m u 0 ⟨(t : ℝ) + (θ : ℝ), hmem⟩
      _ ≤ (K * T) ^ m / m.factorial * ‖u‖ := by
          rw [sub_zero]
          have hmt : max ((t : ℝ) + (θ : ℝ)) 0 ≤ T := max_le hmem.2 hT
          have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (zero_le_one.trans hb.one_le)
            (Real.exp_nonneg _)) (norm_nonneg B)
          gcongr
  exact isClosed_Ici.mem_of_tendsto htend_u (Eventually.of_forall fun m ↦ hiter_nn m _)

end AbstractFdeSemigroup

end Papers.arxiv_2302_12613

end
