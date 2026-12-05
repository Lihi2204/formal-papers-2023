module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeatMain

/-!
# Errata Disproofs and Joint Satisfiability for the Continuous Heat Model

This module formalizes:
1. The `N = 1` failure (`heatInvariantDensity_fails_unrepaired_one`) and general-`N` refutation
   (`not_isUnrepairedHeatStationary_heatInvariantDensity`) of the unrepaired stationarity
   condition `IsUnrepairedHeatStationary` (`\eqref{stazcondN-levy}` in `arXiv:2307.02793v2`),
   which differs from the true generator adjoint `heatStationaryResidual` by `+` instead of `-`
   on the two reservoir tail terms `bdryGainOut`.
2. A non-vacuity witness (`continuousHeat_joint_satisfiability_witness`) at `N = 2`, `TA = 1`,
   `TB = 2` jointly inhabiting positivity of the simplex volume, repaired stationarity, probability
   normalization, positivity of the density, and failure of the unrepaired condition.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory Set Real

private lemma bdryGainOut_heatInvariantDensity_pos {N : ℕ} {TA TB T : ℝ} (hTA : 0 < TA)
    (hAB : TA < TB) (hT : 0 < T) (x : Fin N) {z : Fin N → ℝ} (hz : z ∈ posDomain N) :
    0 < bdryGainOut T x (heatInvariantDensity N TA TB) z := by
  rw [bdryGainOut_def]
  refine mul_pos (heatInvariantDensity_pos hTA hAB hz) ?_
  have hzx : 0 < z x := mem_posDomain.mp hz x
  have hint : IntegrableOn (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / T)) (Set.Ioi (z x)) volume := by
    simpa only [one_mul] using integrableOn_inv_mul_exp_neg_Ioi (C := (1 : ℝ)) hzx hT
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun α hα ↦
      mul_nonneg (inv_nonneg.mpr (hzx.trans hα).le) (Real.exp_pos _).le) hint]
  have hsub : Set.Ioi (z x) ⊆
      Function.support (fun α : ℝ ↦ α⁻¹ * Real.exp (-α / T)) ∩ Set.Ioi (z x) := by
    intro α hα
    refine ⟨?_, hα⟩
    rw [Function.mem_support]
    exact (mul_pos (inv_pos.mpr (hzx.trans hα)) (Real.exp_pos _)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioi]
  simp

/-- For `N = 1` and `0 < TA < TB`, the invariant density `heatInvariantDensity 1 TA TB` fails the
unrepaired stationarity equation `unrepairedHeatStationaryResidual = 0` strictly everywhere on
`(0, ∞)^1`. -/
theorem heatInvariantDensity_fails_unrepaired_one {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {z : Fin 1 → ℝ} (hz : ∀ x, 0 < z x) :
    0 < unrepairedHeatStationaryResidual 1 Nat.one_pos TA TB (heatInvariantDensity 1 TA TB) z := by
  have hstat :
      heatStationaryResidual 1 Nat.one_pos TA TB (heatInvariantDensity 1 TA TB) z = 0 :=
    (isHeatStationary_def 1 Nat.one_pos TA TB (heatInvariantDensity 1 TA TB)).mp
      (heatInvariantDensity_isHeatStationary_one hTA hAB) z hz
  have hz_mem : z ∈ posDomain 1 := mem_posDomain.mpr hz
  have hA : 0 < bdryGainOut TA (leftSite Nat.one_pos) (heatInvariantDensity 1 TA TB) z :=
    bdryGainOut_heatInvariantDensity_pos hTA hAB hTA (leftSite Nat.one_pos) hz_mem
  have hB : 0 < bdryGainOut TB (rightSite Nat.one_pos) (heatInvariantDensity 1 TA TB) z :=
    bdryGainOut_heatInvariantDensity_pos hTA hAB (hTA.trans hAB) (rightSite Nat.one_pos) hz_mem
  rw [unrepairedHeatStationaryResidual_eq_add, hstat, zero_add]
  linarith

/-- For all `N > 0` and `0 < TA < TB`, the invariant density `heatInvariantDensity N TA TB`
refutes the unrepaired stationarity condition `IsUnrepairedHeatStationary` (`\eqref{stazcondN-levy}`
in `arXiv:2307.02793v2`). -/
theorem not_isUnrepairedHeatStationary_heatInvariantDensity {N : ℕ} (hN : 0 < N)
    {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) :
    ¬ IsUnrepairedHeatStationary N hN TA TB (heatInvariantDensity N TA TB) := by
  intro h
  rw [isUnrepairedHeatStationary_def] at h
  let z : Fin N → ℝ := fun _ ↦ 1
  have hz : ∀ x : Fin N, 0 < z x := fun _ ↦ zero_lt_one
  have hz_mem : z ∈ posDomain N := mem_posDomain.mpr hz
  have h0 :
      unrepairedHeatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) z = 0 :=
    h z hz
  have hstat : heatStationaryResidual N hN TA TB (heatInvariantDensity N TA TB) z = 0 :=
    (isHeatStationary_def N hN TA TB (heatInvariantDensity N TA TB)).mp
      (heatInvariantDensity_isHeatStationary hN hTA hAB) z hz
  have hA : 0 < bdryGainOut TA (leftSite hN) (heatInvariantDensity N TA TB) z :=
    bdryGainOut_heatInvariantDensity_pos hTA hAB hTA (leftSite hN) hz_mem
  have hB : 0 < bdryGainOut TB (rightSite hN) (heatInvariantDensity N TA TB) z :=
    bdryGainOut_heatInvariantDensity_pos hTA hAB (hTA.trans hAB) (rightSite hN) hz_mem
  rw [unrepairedHeatStationaryResidual_eq_add, hstat, zero_add] at h0
  linarith

/-- Joint non-vacuity witness at `N = 2`, `TA = 1`, `TB = 2`: positive simplex volume, repaired
pointwise stationarity, probability measure property, strictly positive density at `(1, 1)`, and
negation of the unrepaired condition. -/
theorem continuousHeat_joint_satisfiability_witness :
    0 < (2 : ℕ) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      0 < MeasureTheory.volume.real (MeasureTheory.orderSimplex 2 1 2) ∧
      IsHeatStationary 2 (by omega) 1 2 (heatInvariantDensity 2 1 2) ∧
      MeasureTheory.IsProbabilityMeasure (heatInvariantMeasure 2 1 2) ∧
      0 < heatInvariantDensity 2 1 2 (fun _ : Fin 2 ↦ 1) ∧
      ¬ IsUnrepairedHeatStationary 2 (by omega) 1 2 (heatInvariantDensity 2 1 2) := by
  refine ⟨by omega, zero_lt_one, one_lt_two, ?_, ?_, ?_, ?_, ?_⟩
  · rw [volume_real_orderSimplex 2 (by norm_num)]
    positivity
  · exact heatInvariantDensity_isHeatStationary (by omega) zero_lt_one one_lt_two
  · exact isProbabilityMeasure_heatInvariantMeasure zero_lt_one one_lt_two
  · exact heatInvariantDensity_pos zero_lt_one one_lt_two (mem_posDomain.mpr fun _ ↦ zero_lt_one)
  · exact not_isUnrepairedHeatStationary_heatInvariantDensity (by omega) zero_lt_one one_lt_two

end Papers.arxiv_2307_02793
