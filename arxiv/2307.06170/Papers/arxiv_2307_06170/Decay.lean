module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v1), https://arxiv.org/abs/2307.06170v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.AuxBounds
public import Papers.arxiv_2307_06170.Energy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Exponential Energy Decay and Variable-Coefficient Stability for the Damped Beam

This module proves uniform exponential energy stability for regular weak solutions of the damped
variable-rigidity Euler--Bernoulli beam controlled by boundary springs and dampers
(`arXiv:2307.06170v1`), together with the free-cantilever and damped-mast specializations, the exact
exponential test trajectory energy and auxiliary functional evaluations, and a joint
variable-coefficient intended-domain non-vacuity witness satisfying all hypotheses of the main
exponential decay theorem simultaneously.

## Main declarations

* `beamDecayFactor_pos`, `beamDecayRate_pos`, `beamPenaltyUpper_pos`:
  positivity of the decay prefactor `M_d`, exponential decay rate `σ`, and admissible penalty
  threshold `min (1 / β_0) (μ_0 / (2 ρ_1))`.
* `continuous_beamLyapunovFunctional`, `continuousOn_beamLyapunovFunctional`,
  `beamLyapunovFunctional_bounds`, `beamLyapunovFunctional_bounds_cantilever`,
  `hasWeakLineDerivOn_beamLyapunovFunctional`,
  `absolutelyContinuousOnInterval_beamLyapunovFunctional`,
  `ae_hasDerivAt_beamLyapunovFunctional`: continuity, two-sided energy equivalence, and
  weak/classical time-derivative identities for `beamLyapunovFunctional`.
* `beamLyapunovFunctional_le_exp_mul_initial`,
  `beamTotalEnergy_le_exp_of_lyapunov_dissipation`,
  `beamLyapunovFunctional_le_exp_decay`: general weak-derivative Grönwall decay estimates on
  `[0, T]` and exponential Lyapunov decay along regular weak solutions.
* `beamTotalEnergy_le_exp_decay`, `beamTotalEnergy_le_exp_decay_stateEnergy`,
  `exists_penalty_beamTotalEnergy_le_exp_decay`: uniform exponential energy decay with
  explicit parameter-dependent constants `M_d` and `σ`.
* `beamStateEnergy_free_cantilever`, `beamTotalEnergy_le_exp_decay_free_cantilever`,
  `beamTotalEnergy_le_exp_decay_damped_mast`: free-cantilever state energy and sharpened
  exponential decay, and damped mast-control exponential decay.
* `beamBetaZero_test_eq`, `beamBetaOne_test_eq`,
  `exists_testTrajectory_energy_aux_eq`,
  `exists_variableCoeff_regularWeakSolution_pos_energy`: exact separable test trajectory
  evaluations (`E(t) = (87 / 5) e^{-4 t}`, `J(t) = (34 / 5) e^{-4 t}`) and joint non-vacuity witness
  with genuinely variable `ρ(x) = 1 + x^2`, `μ(x) = 2 (1 + x^2)`, `r(x) = 1 + x`, and positive
  boundary springs and dampers.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * `Theorem 1`, eqs. `(19)`–`(27)` (`ll. 308-352`):
    `beamDecayFactor_pos`, `beamDecayRate_pos`, `beamPenaltyUpper_pos`,
    `beamLyapunovFunctional_bounds`, `hasWeakLineDerivOn_beamLyapunovFunctional`,
    `absolutelyContinuousOnInterval_beamLyapunovFunctional`,
    `ae_hasDerivAt_beamLyapunovFunctional`,
    `beamLyapunovFunctional_le_exp_mul_initial`,
    `beamTotalEnergy_le_exp_of_lyapunov_dissipation`,
    `beamLyapunovFunctional_le_exp_decay`, `beamTotalEnergy_le_exp_decay`,
    `beamTotalEnergy_le_exp_decay_stateEnergy`,
    `exists_penalty_beamTotalEnergy_le_exp_decay`.
  * Section 4.1, eqs. `(1a)`, `(4a)`, `(20a)` (`ll. 375-400`):
    `beamLyapunovFunctional_bounds_cantilever`,
    `beamStateEnergy_free_cantilever`,
    `beamTotalEnergy_le_exp_decay_free_cantilever`.
  * Section 4.3, eq. `(1b)` (`ll. 424-449`): `beamTotalEnergy_le_exp_decay_damped_mast`.
  * Section 5.2, eq. `(NE1)` (`ll. 528-569`): `beamBetaZero_test_eq`,
    `beamBetaOne_test_eq`, `exists_testTrajectory_energy_aux_eq`,
    `exists_variableCoeff_regularWeakSolution_pos_energy`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

/-! ### Section 1: Positivity of decay constants, Lyapunov bounds, and derivative identities -/

section DecayConstants

/-- For `0 < β₀`, `0 ≤ β₁`, `0 < lam`, and `lam < 1 / β₀`, the energy decay prefactor
`beamDecayFactor β₀ β₁ lam = (1 + β₁ * lam) / (1 - β₀ * lam)` is strictly positive. -/
theorem beamDecayFactor_pos {β₀ β₁ lam : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 ≤ β₁)
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / β₀) :
    0 < beamDecayFactor β₀ β₁ lam := by
  rw [beamDecayFactor_def]
  have hlt : lam * β₀ < 1 := (lt_div_iff₀ hβ₀).mp hlam₁
  exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ hlam₀.le)) (by linarith)

/-- For `0 ≤ β₁` and `0 < lam`, the exponential decay rate
`beamDecayRate β₁ lam = 2 * lam / (1 + β₁ * lam)` is strictly positive. -/
theorem beamDecayRate_pos {β₁ lam : ℝ} (hβ₁ : 0 ≤ β₁) (hlam₀ : 0 < lam) :
    0 < beamDecayRate β₁ lam := by
  rw [beamDecayRate_def]
  exact div_pos (mul_pos zero_lt_two hlam₀)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ hlam₀.le))

/-- Under `0 < ℓ`, `0 < ρ₀`, `ρ₀ ≤ ρ(x) ≤ ρ₁` a.e. on `(0, ℓ)`, `0 < r₀`, and `0 < μ₀`, the upper
threshold `min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁))` for the penalty parameter is strictly
positive. -/
theorem beamPenaltyUpper_pos {ℓ ρ₀ ρ₁ r₀ μ₀ : ℝ} {ρ : ℝ → ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 < ρ₀)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁) (hr₀ : 0 < r₀) (hμ₀ : 0 < μ₀) :
    0 < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) := by
  have hρ₁ : 0 < ρ₁ := pos_of_ae_restrict_Ioo hℓ hρ₀ hρ
  exact lt_min (one_div_pos.2 (beamBetaZero_pos hℓ hρ₁ hr₀)) (div_pos hμ₀ (mul_pos zero_lt_two hρ₁))

end DecayConstants

section LyapunovProperties

private lemma intervalIntegrable_lp_top_mul_sq_val {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (g : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    IntervalIntegrable (fun x ↦ φ x * (g x) ^ 2) volume 0 ℓ :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 <|
    (Lp.memLp g).integrable_sq.bdd_mul (Lp.memLp φ).aestronglyMeasurable (Lp.ae_norm_le_norm_top φ)

section ContinuityAndBounds
variable {ℓ T : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ)))
  (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (k_r k_d k_a k_v lam : ℝ)
  (u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
  (u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
  (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))

/-- Global continuity of the perturbed Lyapunov functional `beamLyapunovFunctional` on `ℝ`. -/
theorem continuous_beamLyapunovFunctional :
    Continuous (beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt) := by
  rw [beamLyapunovFunctional_def]
  exact (continuous_beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt).add
    (continuous_const.mul (continuous_beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt))

/-- Continuity of `beamLyapunovFunctional` on `[0, T]`. -/
theorem continuousOn_beamLyapunovFunctional :
    ContinuousOn (beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt) (Icc 0 T) :=
  (continuous_beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt).continuousOn

end ContinuityAndBounds

section SolutionLyapunov
variable {ℓ T ρ₀ ρ₁ r₀ μ₁ k_r k_d k_a k_v : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T}
  {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
  {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
  {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}

/-- **Two-sided energy bounds for `beamLyapunovFunctional`.** For `0 ≤ lam` and any regular weak
solution under `0 < ρ₀ ≤ ρ(x) ≤ ρ₁`, `0 < r₀ ≤ r(x)`, `0 ≤ μ(x) ≤ μ₁` a.e. on `(0, ℓ)`, and
`k_r, k_d, k_a, k_v ≥ 0`, every `t ∈ [0, T]` satisfies
`(1 - lam * β₀) * E(t) ≤ L(t) ≤ (1 + lam * β₁) * E(t)`. -/
theorem beamLyapunovFunctional_bounds {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) (hlam : 0 ≤ lam)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 - lam * beamBetaZero ℓ ρ₁ r₀) * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt t ∧
      beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt t ≤
        (1 + lam * beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) *
          beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t := by
  obtain ⟨hlow, hhigh⟩ := beamAuxFunctional_bounds_of_isRegularWeakSolution hℓ hT hsol hρ₀ hρ hr₀ hr
    hμ hkr hkd hka hkv ht
  rw [beamLyapunovFunctional_apply]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlow hlam],
    by linarith [mul_le_mul_of_nonneg_left hhigh hlam]⟩

/-- **Sharpened cantilever energy bounds for `beamLyapunovFunctional` (`k_a = k_v = 0`).** For
`0 ≤ lam` and any regular weak solution with `k_a = k_v = 0`, every `t ∈ [0, T]` satisfies
`(1 - lam * β₀) * E(t) ≤ L(t) ≤ (1 + lam * beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) * E(t)`. -/
theorem beamLyapunovFunctional_bounds_cantilever {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d 0 0 u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hlam : 0 ≤ lam) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 - lam * beamBetaZero ℓ ρ₁ r₀) * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamLyapunovFunctional hℓ hT ρ μ r k_r k_d 0 0 lam u u_t u_tt t ∧
      beamLyapunovFunctional hℓ hT ρ μ r k_r k_d 0 0 lam u u_t u_tt t ≤
        (1 + lam * beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) *
          beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t := by
  obtain ⟨hlow, hhigh⟩ := beamAuxFunctional_bounds_cantilever_of_isRegularWeakSolution hℓ hT hsol
    hρ₀ hρ hr₀ hr hμ hkr hkd ht
  rw [beamLyapunovFunctional_apply]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hlow hlam],
    by linarith [mul_le_mul_of_nonneg_left hhigh hlam]⟩

/-- **Weak time-derivative identity for `beamLyapunovFunctional`.** Along any regular weak solution
on `(0, T)`, `beamLyapunovFunctional` has weak first derivative
`t ↦ -2 * lam * E(t) - ∫_0^ℓ (μ - 2 * lam * ρ) u_t^2 dx - k_a u_{xt}(ℓ, t)^2 - k_v u_t(ℓ, t)^2`. -/
theorem hasWeakLineDerivOn_beamLyapunovFunctional (lam : ℝ)
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt)
      (fun t ↦ -2 * lam * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t -
        (∫ x in (0 : ℝ)..ℓ, (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2) -
        k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 -
        k_v * (beamRightValueL hℓ (u_t t)) ^ 2) 1 := by
  have hE := hasWeakLineDerivOn_beamTotalEnergy hsol
  have hJ := (hasWeakLineDerivOn_beamAuxFunctional hsol).const_smul lam
  refine ((hE.add hJ).congr_ae (Eventually.of_forall fun t ↦ ?_)).congr_ae_deriv
    (Eventually.of_forall fun t ↦ ?_)
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [beamLyapunovFunctional_apply]
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hμ_int := intervalIntegrable_lp_top_mul_sq_val hℓ μ (Wkp.value 2 (u_t t))
    have hρ_int := intervalIntegrable_lp_top_mul_sq_val hℓ ρ (Wkp.value 2 (u_t t))
    have hcomb : ∫ x in (0 : ℝ)..ℓ, (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2 =
        (∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 (u_t t) x) ^ 2) -
          2 * lam * ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 (u_t t) x) ^ 2 := by
      have hcongr : (fun x ↦ (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2) =
          fun x ↦ μ x * (Wkp.value 2 (u_t t) x) ^ 2 -
            2 * lam * (ρ x * (Wkp.value 2 (u_t t) x) ^ 2) := by ext x; ring
      rw [hcongr, intervalIntegral.integral_sub hμ_int (hρ_int.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul]
    rw [hcomb]; ring

/-- For any regular weak solution, `beamLyapunovFunctional` is absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_beamLyapunovFunctional (lam : ℝ)
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    AbsolutelyContinuousOnInterval
      (beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt) 0 T := by
  rw [beamLyapunovFunctional_def]
  exact (absolutelyContinuousOnInterval_beamTotalEnergy hsol).add
    ((absolutelyContinuousOnInterval_beamAuxFunctional hsol).const_smul lam)

/-- **Almost-everywhere classical derivative of `beamLyapunovFunctional`.** Along any regular weak
solution, `beamLyapunovFunctional` is classically differentiable at almost every `t ∈ (0, T)` with
derivative
`-2 * lam * E(t) - ∫_0^ℓ (μ - 2 * lam * ρ) u_t^2 dx - k_a (u_t'(ℓ))^2 - k_v (u_t(ℓ))^2`. -/
theorem ae_hasDerivAt_beamLyapunovFunctional (lam : ℝ)
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt) :
    ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt)
        (-2 * lam * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t -
          (∫ x in (0 : ℝ)..ℓ, (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2) -
          k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 -
          k_v * (beamRightValueL hℓ (u_t t)) ^ 2) t := by
  filter_upwards [(hasWeakLineDerivOn_beamLyapunovFunctional lam hsol).ae_hasDerivAt
    (continuous_beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt).continuousOn
    EventuallyEq.rfl hT.le] with t ht hmem
  exact ht (uIoc_of_le hT.le ▸ ⟨hmem.1, hmem.2.le⟩)

end SolutionLyapunov
end LyapunovProperties

/-! ### Section 2: General Grönwall decay lemmas and main exponential stability theorem -/

section GronwallAndMainTheorem

/-- **General weak-derivative Grönwall decay bound for a Lyapunov curve on `[0, T]`.** If `L` is
continuous on `[0, T]` with weak derivative `L'` on `(0, T)` satisfying `L(s) ≤ (1 + β₁ * lam) E(s)`
on `[0, T]` and `L'(s) + 2 * lam * E(s) ≤ 0` almost everywhere on `(0, T)` (`0 ≤ β₁`, `0 < lam`),
then `L(t) ≤ exp(-beamDecayRate β₁ lam * t) * L(0)` for every `t ∈ [0, T]`. -/
theorem beamLyapunovFunctional_le_exp_mul_initial {T β₁ lam : ℝ} {E L L' : ℝ → ℝ}
    (hβ₁ : 0 ≤ β₁) (hlam₀ : 0 < lam) (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ L L' 1)
    (hupper : ∀ s ∈ Icc 0 T, L s ≤ (1 + β₁ * lam) * E s)
    (hdiss : ∀ᵐ s ∂volume.restrict (Ioo 0 T), L' s + 2 * lam * E s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    L t ≤ Real.exp (-beamDecayRate β₁ lam * t) * L 0 := by
  set σ := beamDecayRate β₁ lam
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, one_mul, le_rfl]
  have hT : 0 < T := ht_pos.trans_le ht.2
  have hden : 0 < 1 + β₁ * lam := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ₁ hlam₀.le)
  have hσ_pos : 0 < σ := beamDecayRate_pos hβ₁ hlam₀
  have hσ_mul : σ * (1 + β₁ * lam) = 2 * lam := by
    dsimp only [σ]; rw [beamDecayRate_def]; exact div_mul_cancel₀ _ hden.ne'
  set φ : ℝ → ℝ := fun s ↦ Real.exp (σ * s)
  have hφ_cd : ContDiff ℝ 1 φ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hφ_deriv : ∀ s, deriv φ s = σ * φ s := fun s ↦ by
    have hd : HasDerivAt φ (Real.exp (σ * s) * (σ * 1)) s :=
      ((hasDerivAt_id s).const_mul σ).exp
    rw [hd.deriv]; ring
  have hstep : ∀ {c d : ℝ}, 0 < c → c ≤ d → d < T → φ d * L d ≤ φ c * L c := by
    intro c d hc0 hcd hdT
    have hsub_Icc : Icc c d ⊆ Ioo 0 T := fun s hs ↦ ⟨hc0.trans_le hs.1, hs.2.trans_lt hdT⟩
    have hsub_Ioo : Ioo c d ⊆ Ioo 0 T := Ioo_subset_Icc_self.trans hsub_Icc
    have hw_cd := hL_deriv.mono (Ω' := ⟨Ioo c d, isOpen_Ioo⟩) hsub_Ioo
    have hint_cd : IntegrableOn L' (Ioo c d) :=
      (hL_deriv.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub_Icc
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hcont_cd : ContinuousOn L (Icc c d) := hL_cont.mono (hsub_Icc.trans Ioo_subset_Icc_self)
    have hibp := hw_cd.integral_deriv_smul_eq_sub hint_cd hcont_cd EventuallyEq.rfl hcd hφ_cd
    simp only [smul_eq_mul] at hibp
    have h1_int : IntervalIntegrable (fun s ↦ deriv φ s * L s) volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).2
        (((hφ_cd.continuous_deriv le_rfl).continuousOn.mul hcont_cd).integrableOn_compact
          isCompact_Icc)
    have h2_int : IntervalIntegrable (fun s ↦ φ s * L' s) volume c d := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).2 <|
        hint_cd.bdd_mul (c := φ d) hφ_cd.continuous.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le hσ_pos.le)
    have hdiff : φ d * L d - φ c * L c = ∫ s in c..d, (deriv φ s * L s + φ s * L' s) := by
      rw [intervalIntegral.integral_add h1_int h2_int]; linarith
    have hneg_nonneg : 0 ≤ ∫ s in Ioo c d, -(deriv φ s * L s + φ s * L' s) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo hdiss] with s hs hdiss_s
      have hLs : σ * L s ≤ 2 * lam * E s := by
        calc σ * L s ≤ σ * ((1 + β₁ * lam) * E s) :=
              mul_le_mul_of_nonneg_left (hupper s (Ioo_subset_Icc_self (hsub_Ioo hs))) hσ_pos.le
          _ = σ * (1 + β₁ * lam) * E s := (mul_assoc _ _ _).symm
          _ = 2 * lam * E s := by rw [hσ_mul]
      have hfactor : -(deriv φ s * L s + φ s * L' s) = φ s * (-(σ * L s + L' s)) := by
        rw [hφ_deriv s]; ring
      rw [hfactor]
      exact mul_nonneg (Real.exp_pos _).le (neg_nonneg.2 (by linarith))
    rw [MeasureTheory.integral_neg] at hneg_nonneg
    rw [integral_of_le hcd, integral_Ioc_eq_integral_Ioo] at hdiff
    linarith
  let c : ℕ → ℝ := fun n ↦ t / (n + 3)
  let d : ℕ → ℝ := fun n ↦ t - t / (n + 3)
  have hc_pos : ∀ n, 0 < c n := fun n ↦ div_pos ht_pos (by positivity)
  have hcd_le : ∀ n, c n ≤ d n := fun n ↦ by
    have hle : 2 * (t / (n + 3)) ≤ t := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < n + 3)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [c, d]; linarith
  have hd_lt : ∀ n, d n < T := fun n ↦ by
    have hp := hc_pos n; dsimp only [c, d] at hp ⊢; linarith [ht.2]
  have hc_mem : ∀ n, c n ∈ Icc 0 T := fun n ↦ ⟨(hc_pos n).le, (hcd_le n).trans (hd_lt n).le⟩
  have hd_mem : ∀ n, d n ∈ Icc 0 T := fun n ↦ ⟨(hc_pos n).le.trans (hcd_le n), (hd_lt n).le⟩
  have hinv : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    (mul_zero t ▸ (tendsto_const_nhds (x := t)).mul
      (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds).inv_tendsto_atTop)).congr
      fun n ↦ (div_eq_mul_inv t ((n : ℝ) + 3)).symm
  have hc_lim : Tendsto c atTop (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hinv (Eventually.of_forall hc_mem)
  have hd_lim : Tendsto d atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hinv) (Eventually.of_forall hd_mem)
  have hG_cont : ContinuousOn (fun s ↦ φ s * L s) (Icc 0 T) :=
    hφ_cd.continuous.continuousOn.mul hL_cont
  have hlim_le := le_of_tendsto_of_tendsto ((hG_cont t ht).tendsto.comp hd_lim)
    ((hG_cont 0 ⟨le_rfl, hT.le⟩).tendsto.comp hc_lim)
    (Eventually.of_forall fun n ↦ hstep (hc_pos n) (hcd_le n) (hd_lt n))
  dsimp only [Function.comp_def, φ] at hlim_le
  rw [mul_zero, Real.exp_zero, one_mul] at hlim_le
  have hexp := mul_le_mul_of_nonneg_left hlim_le (Real.exp_pos (-σ * t)).le
  have hsum : -σ * t + σ * t = 0 := by ring
  rwa [← mul_assoc, ← Real.exp_add, hsum, Real.exp_zero, one_mul] at hexp

/-- **General Grönwall energy decay estimate under two-sided Lyapunov equivalence.** Whenever
`(1 - β₀ * lam) * E(s) ≤ L(s) ≤ (1 + β₁ * lam) * E(s)` on `[0, T]` (`0 < β₀ ≤ β₁`,
`0 < lam < 1 / β₀`), `L` is continuous on `[0, T]` with weak derivative `L'` on `(0, T)`, and
`L'(s) + 2 * lam * E(s) ≤ 0` almost everywhere on `(0, T)`, every `t ∈ [0, T]` satisfies
`E(t) ≤ beamDecayFactor β₀ β₁ lam * exp(-beamDecayRate β₁ lam * t) * E(0)`. -/
theorem beamTotalEnergy_le_exp_of_lyapunov_dissipation {T β₀ β₁ lam : ℝ} {E L L' : ℝ → ℝ}
    (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁) (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / β₀)
    (hL_cont : ContinuousOn L (Icc 0 T))
    (hL_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ L L' 1)
    (hbounds : ∀ s ∈ Icc 0 T, (1 - β₀ * lam) * E s ≤ L s ∧ L s ≤ (1 + β₁ * lam) * E s)
    (hdiss : ∀ᵐ s ∂volume.restrict (Ioo 0 T), L' s + 2 * lam * E s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t ≤ beamDecayFactor β₀ β₁ lam * Real.exp (-beamDecayRate β₁ lam * t) * E 0 := by
  have hL_exp := beamLyapunovFunctional_le_exp_mul_initial (hβ₀.le.trans hβ) hlam₀ hL_cont hL_deriv
    (fun s hs ↦ (hbounds s hs).2) hdiss ht
  have hlt : lam * β₀ < 1 := (lt_div_iff₀ hβ₀).mp hlam₁
  have hden : 0 < 1 - β₀ * lam := by linarith
  have hchain : (1 - β₀ * lam) * E t ≤
      (1 + β₁ * lam) * Real.exp (-beamDecayRate β₁ lam * t) * E 0 := by
    calc (1 - β₀ * lam) * E t ≤ L t := (hbounds t ht).1
      _ ≤ Real.exp (-beamDecayRate β₁ lam * t) * L 0 := hL_exp
      _ ≤ Real.exp (-beamDecayRate β₁ lam * t) * ((1 + β₁ * lam) * E 0) :=
          mul_le_mul_of_nonneg_left (hbounds 0 ⟨le_rfl, ht.1.trans ht.2⟩).2 (Real.exp_pos _).le
      _ = (1 + β₁ * lam) * Real.exp (-beamDecayRate β₁ lam * t) * E 0 := by ring
  have hgoal : (1 + β₁ * lam) / (1 - β₀ * lam) * Real.exp (-beamDecayRate β₁ lam * t) * E 0 =
      ((1 + β₁ * lam) * Real.exp (-beamDecayRate β₁ lam * t) * E 0) / (1 - β₀ * lam) := by ring
  rw [beamDecayFactor_def, hgoal, le_div_iff₀' hden]
  exact hchain

section BeamMainDecay
variable {ℓ T ρ₀ ρ₁ r₀ μ₀ μ₁ k_r k_d k_a k_v : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T}
  {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
  {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
  {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}

private lemma extract_damping_bounds {lam : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 < ρ₀)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hlam₀ : 0 < lam) (hlam_μ : lam < μ₀ / (2 * ρ₁)) :
    0 < ρ₁ ∧ 0 ≤ μ₁ ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁ := by
  have hρ₁ : 0 < ρ₁ := pos_of_ae_restrict_Ioo hℓ hρ₀ hρ
  have hμ₀_pos : 0 < μ₀ :=
    (div_pos_iff_of_pos_right (mul_pos zero_lt_two hρ₁)).mp (hlam₀.trans hlam_μ)
  exact ⟨hρ₁, nonneg_of_ae_restrict_Ioo hℓ hμ₀_pos.le hμ,
    hμ.mono fun _ hx ↦ ⟨hμ₀_pos.le.trans hx.1, hx.2⟩⟩

private lemma lyapunov_dissipation_ae_nonpos {lam : ℝ}
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hρ₁ : 0 < ρ₁) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) (hlam₀ : 0 ≤ lam)
    (hlam_μ : lam ≤ μ₀ / (2 * ρ₁)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (-2 * lam * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t -
        (∫ x in (0 : ℝ)..ℓ, (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2) -
        k_a * (beamRightDerivL hℓ (u_t t)) ^ 2 -
        k_v * (beamRightValueL hℓ (u_t t)) ^ 2) +
        2 * lam * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤ 0 := by
  have hgap : 2 * lam * ρ₁ ≤ μ₀ := by
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hρ₁)).mp hlam_μ]
  refine Eventually.of_forall fun t ↦ ?_
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..ℓ,
      (μ x - 2 * lam * ρ x) * (Wkp.value 2 (u_t t) x) ^ 2 := by
    rw [integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hρ, hμ] with x ⟨_, hρ_up⟩ ⟨hμ_low, _⟩
    have hmul : 2 * lam * ρ x ≤ 2 * lam * ρ₁ :=
      mul_le_mul_of_nonneg_left hρ_up (mul_nonneg zero_le_two hlam₀)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith [mul_nonneg hka (sq_nonneg (beamRightDerivL hℓ (u_t t))),
    mul_nonneg hkv (sq_nonneg (beamRightValueL hℓ (u_t t)))]

/-- **Exponential decay of `beamLyapunovFunctional` along regular weak solutions.** Under positive
viscous damping `μ₀ ≤ μ(x) ≤ μ₁` and `0 < lam < μ₀ / (2 * ρ₁)`, `beamLyapunovFunctional` decays at
least as fast as `exp(-beamDecayRate β₁ lam * t) * L(0)` on `[0, T]`. -/
theorem beamLyapunovFunctional_le_exp_decay {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    (hlam₀ : 0 < lam) (hlam_μ : lam < μ₀ / (2 * ρ₁)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt t ≤
      Real.exp (-beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam * t) *
        beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt 0 := by
  obtain ⟨hρ₁, hμ₁, hμ'⟩ := extract_damping_bounds hℓ hρ₀ hρ hμ hlam₀ hlam_μ
  exact beamLyapunovFunctional_le_exp_mul_initial
    (beamBetaOne_pos hℓ hρ₁ hr₀ hμ₁ hka hkv).le hlam₀
    (continuousOn_beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt)
    (hasWeakLineDerivOn_beamLyapunovFunctional lam hsol)
    (fun s hs ↦ by
      have hb := (beamLyapunovFunctional_bounds hsol hρ₀ hρ hr₀ hr hμ' hkr hkd hka hkv
        hlam₀.le hs).2
      rwa [mul_comm lam] at hb)
    (lyapunov_dissipation_ae_nonpos hρ hμ hρ₁ hka hkv hlam₀.le hlam_μ.le) ht

/-- **Uniform exponential energy decay for the damped Euler--Bernoulli beam with boundary springs
and dampers.** For any regular weak solution on `(0, T)` with `0 < ρ₀ ≤ ρ(x) ≤ ρ₁`,
`0 < r₀ ≤ r(x)`, `μ₀ ≤ μ(x) ≤ μ₁` a.e. on `(0, ℓ)`, nonnegative boundary parameters
`k_r, k_d, k_a, k_v ≥ 0`, and penalty parameter `0 < lam < min (1 / β₀) (μ₀ / (2 * ρ₁))`, every
`t ∈ [0, T]` satisfies `E(t) ≤ M_d * exp(-σ * t) * E(0)`. -/
theorem beamTotalEnergy_le_exp_decay {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    (hlam₀ : 0 < lam) (hlam₁ : lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam *
        Real.exp (-beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam * t) *
        beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 := by
  obtain ⟨hlam_β, hlam_μ⟩ := lt_min_iff.1 hlam₁
  obtain ⟨hρ₁, hμ₁, hμ'⟩ := extract_damping_bounds hℓ hρ₀ hρ hμ hlam₀ hlam_μ
  exact beamTotalEnergy_le_exp_of_lyapunov_dissipation
    (beamBetaZero_pos hℓ hρ₁ hr₀) (beamBetaZero_le_beamBetaOne hℓ hρ₁ hr₀ hμ₁ hka hkv)
    hlam₀ hlam_β
    (continuousOn_beamLyapunovFunctional hℓ hT ρ μ r k_r k_d k_a k_v lam u u_t u_tt)
    (hasWeakLineDerivOn_beamLyapunovFunctional lam hsol)
    (fun s hs ↦ by
      obtain ⟨hl, hu⟩ := beamLyapunovFunctional_bounds hsol hρ₀ hρ hr₀ hr hμ'
        hkr hkd hka hkv hlam₀.le hs
      rw [mul_comm lam] at hl hu; exact ⟨hl, hu⟩)
    (lyapunov_dissipation_ae_nonpos hρ hμ hρ₁ hka hkv hlam₀.le hlam_μ.le) ht

/-- Companion form of `beamTotalEnergy_le_exp_decay` with the initial mechanical state energy
`beamStateEnergy hℓ ρ r k_r k_d u₀ u₁` on the right-hand side. -/
theorem beamTotalEnergy_le_exp_decay_stateEnergy {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    (hlam₀ : 0 < lam) (hlam₁ : lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam *
        Real.exp (-beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam * t) *
        beamStateEnergy hℓ ρ r k_r k_d u₀ u₁ := by
  rw [← beamTotalEnergy_zero_eq hsol]
  exact beamTotalEnergy_le_exp_decay hsol hρ₀ hρ hr₀ hr hμ hkr hkd hka hkv hlam₀ hlam₁ ht

/-- **Existential penalty formulation of uniform exponential energy decay.** Under strictly positive
bulk damping lower bound `0 < μ₀`, there exists an admissible penalty parameter
`0 < lam < min (1 / β₀) (μ₀ / (2 * ρ₁))` yielding uniform exponential decay on `[0, T]`. -/
theorem exists_penalty_beamTotalEnergy_le_exp_decay
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ₀ : 0 < μ₀) (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    ∃ lam, 0 < lam ∧ lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) ∧
      ∀ t ∈ Icc 0 T,
        beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
          beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam *
            Real.exp (-beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam * t) *
            beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt 0 := by
  have hM : 0 < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) :=
    beamPenaltyUpper_pos hℓ hρ₀ hρ hr₀ hμ₀
  exact ⟨min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)) / 2, half_pos hM, half_lt_self hM,
    fun _ ht ↦ beamTotalEnergy_le_exp_decay hsol hρ₀ hρ hr₀ hr hμ hkr hkd hka hkv
      (half_pos hM) (half_lt_self hM) ht⟩

end BeamMainDecay
end GronwallAndMainTheorem

/-! ### Section 3: Free cantilever and damped mast-control specializations -/

section CantileverAndMast

/-- For a free right endpoint (`k_r = 0`, `k_d = 0`), the instantaneous mechanical state energy
reduces to `1 / 2 * ∫_0^ℓ (ρ v^2 + r (w'')^2) dx`. -/
theorem beamStateEnergy_free_cantilever {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r 0 0 w v =
      1 / 2 * ∫ x in (0 : ℝ)..ℓ,
        (ρ x * (v x) ^ 2 + Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := by
  rw [beamStateEnergy_def]; ring

section Specializations
variable {ℓ T ρ₀ ρ₁ r₀ μ₀ μ₁ : ℝ} {hℓ : 0 < ℓ} {hT : 0 < T}
  {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
  {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}
  {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}

/-- **Sharpened exponential energy decay for a free cantilever beam (`k_r = k_d = k_a = k_v = 0`).**
When all right-endpoint boundary spring and damper constants vanish, uniform exponential decay holds
with the sharpened comparison constant `beamBetaOneCantilever ℓ ρ₁ r₀ μ₁`. -/
theorem beamTotalEnergy_le_exp_decay_free_cantilever {lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r 0 0 0 0 u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hlam₀ : 0 < lam) (hlam₁ : lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r 0 0 u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam *
        Real.exp (-beamDecayRate (beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) lam * t) *
        beamTotalEnergy hℓ hT ρ r 0 0 u u_t u_tt 0 := by
  obtain ⟨hlam_β, hlam_μ⟩ := lt_min_iff.1 hlam₁
  obtain ⟨hρ₁, hμ₁, hμ'⟩ := extract_damping_bounds hℓ hρ₀ hρ hμ hlam₀ hlam_μ
  exact beamTotalEnergy_le_exp_of_lyapunov_dissipation
    (beamBetaZero_pos hℓ hρ₁ hr₀) (beamBetaZero_le_beamBetaOneCantilever hℓ hρ₁ hr₀ hμ₁)
    hlam₀ hlam_β
    (continuousOn_beamLyapunovFunctional hℓ hT ρ μ r 0 0 0 0 lam u u_t u_tt)
    (hasWeakLineDerivOn_beamLyapunovFunctional lam hsol)
    (fun s hs ↦ by
      obtain ⟨hl, hu⟩ := beamLyapunovFunctional_bounds_cantilever hsol hρ₀ hρ hr₀ hr hμ'
        le_rfl le_rfl hlam₀.le hs
      rw [mul_comm lam] at hl hu; exact ⟨hl, hu⟩)
    (lyapunov_dissipation_ae_nonpos hρ hμ hρ₁ le_rfl le_rfl hlam₀.le hlam_μ.le) ht

/-- **Exponential energy decay for the viscously damped mast-control beam (`k_r = k_d = 0`).**
When both right-endpoint spring constants vanish and rotational/translational dampers `k_a, k_v ≥ 0`
act alongside positive viscous damping `μ₀ ≤ μ(x) ≤ μ₁`, uniform exponential decay holds for every
`0 < lam < min (1 / β₀) (μ₀ / (2 * ρ₁))`. -/
theorem beamTotalEnergy_le_exp_decay_damped_mast {k_a k_v lam : ℝ}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r 0 0 k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁)
    (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v)
    (hlam₀ : 0 < lam) (hlam₁ : lam < min (1 / beamBetaZero ℓ ρ₁ r₀) (μ₀ / (2 * ρ₁)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    beamTotalEnergy hℓ hT ρ r 0 0 u u_t u_tt t ≤
      beamDecayFactor (beamBetaZero ℓ ρ₁ r₀) (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam *
        Real.exp (-beamDecayRate (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v) lam * t) *
        beamTotalEnergy hℓ hT ρ r 0 0 u u_t u_tt 0 :=
  beamTotalEnergy_le_exp_decay hsol hρ₀ hρ hr₀ hr hμ le_rfl le_rfl hka hkv hlam₀ hlam₁ ht

end Specializations

/-! ### Section 4: Exact separable test trajectory formulas and variable-coefficient non-vacuity -/

section TestTrajectoryAndWitness

private lemma intervalIntegral_congr_ae_unit {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one]

private lemma memLp_top_Ioo_of_continuousOn {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc 0 ℓ)) :
    MemLp φ ∞ (volume.restrict (Ioo 0 ℓ)) := by
  let φMap : C(Icc 0 ℓ, ℝ) := ⟨fun x ↦ φ x, hφ.domRestrict⟩
  refine (memLp_top_of_bound (φMap.continuous.comp continuous_projIcc).aestronglyMeasurable
    ‖φMap‖ (Eventually.of_forall fun x ↦ φMap.norm_coe_le_norm (projIcc 0 ℓ hℓ x))).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Function.comp_apply, projIcc_of_mem hℓ (Ioo_subset_Icc_self hx)]; rfl

private lemma contDiff_exp_neg_two : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-2 * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_exp_neg_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp

private lemma derivWithin_exp_neg_two {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun s : ℝ ↦ Real.exp (-2 * s)) (Icc 0 T) t = -2 * Real.exp (-2 * t) :=
  (hasDerivAt_exp_neg_two t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma iteratedDerivWithin_two_exp_neg_two {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin 2 (fun s : ℝ ↦ Real.exp (-2 * s)) (Icc 0 T) t =
      4 * Real.exp (-2 * t) := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
    derivWithin_congr (fun _ hs ↦ derivWithin_exp_neg_two hT hs) (derivWithin_exp_neg_two hT ht)]
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-2 * s)) (4 * Real.exp (-2 * t)) t := by
    convert (hasDerivAt_exp_neg_two t).const_mul (-2 : ℝ) using 1; ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma iteratedDeriv_two_one_add : iteratedDeriv 2 (fun x : ℝ ↦ 1 + x) = fun _ ↦ 0 := by
  have hd1 : deriv (fun x : ℝ ↦ 1 + x) = fun _ ↦ 1 := by
    ext x; exact ((hasDerivAt_id x).const_add 1).deriv
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]

private lemma iteratedDeriv_two_sq_real : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp

private lemma iteratedDeriv_four_sq_real : iteratedDeriv 4 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 0 := by
  have hd3 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_two_sq_real, deriv_const]
  ext x; rw [iteratedDeriv_succ, hd3, deriv_const]

private lemma exists_linearRigidity_and_quadraticMode :
    ∃ (r : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (w₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4),
      let w₂ := Wkp.toW2pL 0 1 2 w₄
      (Wkp.value 2 r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ 1 + x) ∧
      (Wkp.value 2 w₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x ^ 2) ∧
      (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun _ ↦ (2 : ℝ)) ∧
      w₂ ∈ Wkp.clampedSubmodule zero_lt_one 2 ∧
      beamRightValueL zero_lt_one w₂ = 1 ∧
      beamRightDerivL zero_lt_one w₂ = 2 ∧
      beamRightValueL zero_lt_one (beamBendingMoment zero_lt_one r w₄) = 4 ∧
      beamRightDerivL zero_lt_one (beamBendingMoment zero_lt_one r w₄) = 2 ∧
      W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one r w₄)) = 0 := by
  have hf_r : ContDiffOn ℝ 4 (fun x : ℝ ↦ 1 + x) (Icc 0 1) := by fun_prop
  have hf_w : ContDiffOn ℝ 4 (fun x : ℝ ↦ x ^ 2) (Icc 0 1) := by fun_prop
  obtain ⟨r₄, hr0, _, hr2, _, _, hr_rep, hr_drep, _, _⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf_r
  obtain ⟨w₄, hw0, _, hw2, _, hw4, hw_rep, hw_drep, hw_d2rep, hw_d3rep⟩ :=
    Wkp.exists_four_of_contDiffOn_Icc (p := 2) zero_lt_one hf_w
  let r := Wkp.toW2pL 0 1 2 r₄
  let w₂ := Wkp.toW2pL 0 1 2 w₄
  let d₂ := Wkp.secondDerivW2pL 0 1 2 w₄
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hsq_dw : ∀ y ∈ Icc (0 : ℝ) 1, derivWithin (fun z : ℝ ↦ z ^ 2) (Icc 0 1) y = 2 * y :=
    fun y hy ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      exact hd.hasDerivWithinAt.derivWithin (hud y hy)
  have hr_d1 : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one r x = 1 :=
    fun x ↦ (hr_drep x).trans <|
      (((hasDerivAt_id x.1).const_add 1).hasDerivWithinAt).derivWithin (hud x.1 x.2)
  have hw_d1 : ∀ x : Icc (0 : ℝ) 1, Wkp.derivIntervalRepresentativeL zero_lt_one w₂ x = 2 * x.1 :=
    fun x ↦ (hw_drep x).trans (hsq_dw x.1 x.2)
  have hd2_rep : ∀ x : Icc (0 : ℝ) 1,
      W1p.intervalRepresentativeL zero_lt_one (Wkp.lowerOrder 1 d₂) x = 2 := fun x ↦ by
    rw [hw_d2rep x, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hsq_dw (hsq_dw x.1 x.2)]
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x.1 := by
      simpa using (hasDerivAt_id x.1).const_mul (2 : ℝ)
    exact hd.hasDerivWithinAt.derivWithin (hud x.1 x.2)
  have hd2_drep : ∀ x : Icc (0 : ℝ) 1,
      Wkp.derivIntervalRepresentativeL zero_lt_one d₂ x = 0 := fun x ↦ by
    rw [hw_d3rep x, iteratedDerivWithin_succ]
    have h2 : ∀ y ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 (fun z : ℝ ↦ z ^ 2) (Icc 0 1) y = 2 :=
      fun y hy ↦ (hw_d2rep ⟨y, hy⟩).symm.trans (hd2_rep ⟨y, hy⟩)
    rw [derivWithin_congr h2 (h2 x.1 x.2)]
    exact (hasDerivWithinAt_const x.1 (Icc 0 1) (2 : ℝ)).derivWithin (hud x.1 x.2)
  have hbm_fourth :
      W1p.gradient (Wkp.derivW1pL 0 1 2 (beamBendingMoment zero_lt_one r w₄)) = 0 := by
    apply Lp.ext
    have hr_sec : (W1p.gradient (Wkp.derivW1pL 0 1 2 r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ (0 : ℝ) := by
      rw [← Wkp.value_secondDerivW2pL]; rwa [iteratedDeriv_two_one_add] at hr2
    have hd2_sec : (W1p.gradient (Wkp.derivW1pL 0 1 2 d₂) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      rwa [iteratedDeriv_four_sq_real] at hw4
    rw [beamBendingMoment_apply]
    filter_upwards [Wkp.gradient_derivW1pL_intervalMulTwoBL_ae zero_lt_one r d₂,
      hr_sec, hd2_sec, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))]
      with x hleib hr_x hd2_x hz
    rw [hleib, hr_x, hd2_x, hd2_drep, hz, Pi.zero_apply]; ring
  exact ⟨r, w₄, by rwa [Wkp.value_toW2pL], by rwa [Wkp.value_toW2pL],
    by rw [← Wkp.value_secondDerivW2pL]; rwa [iteratedDeriv_two_sq_real] at hw2,
    Wkp.mem_clampedSubmodule_iff.2 ⟨by rw [hw_rep]; norm_num, by rw [hw_d1]; norm_num⟩,
    by rw [beamRightValueL_apply, hw_rep]; norm_num,
    by rw [beamRightDerivL_apply, hw_d1]; norm_num,
    by rw [beamRightValueL_beamBendingMoment, beamRightValueL_apply, hr_rep,
         beamRightValueL_apply, hd2_rep]; norm_num,
    by rw [beamRightDerivL_apply, beamBendingMoment_apply,
         Wkp.derivIntervalRepresentativeL_intervalMulTwoBL, ContinuousMap.add_apply,
         ContinuousMap.mul_apply, ContinuousMap.mul_apply, hr_d1, hd2_rep, hr_rep, hd2_drep]
       norm_num,
    hbm_fourth⟩

private lemma separable_dispTrace_value_sq_exp {T : ℝ} (hT : 0 < T)
    (w₄ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4)
    (hw_ae : (Wkp.value 2 (Wkp.toW2pL 0 1 2 w₄) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ x ^ 2)
    (hψ : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.exp (-2 * t)) (Icc 0 T)) (s : Icc 0 T) :
    (Wkp.value 2 (beamDispTrace hT (separableBeamU w₄ (fun t ↦ Real.exp (-2 * t)) hψ)
      (separableBeamUt hT w₄ (fun t ↦ Real.exp (-2 * t)) hψ) s) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x ^ 2 * Real.exp (-2 * s.1) := by
  rw [beamDispTrace_separableBeamU, Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul (Real.exp (-2 * s.1)) (Wkp.value 2 (Wkp.toW2pL 0 1 2 w₄)), hw_ae]
    with x hsm hx
  rw [hsm, Pi.smul_apply, smul_eq_mul, hx]; ring

/-- Exact comparison constant evaluation `beamBetaZero 1 1 1 = 1 / 2` for unit beam parameters. -/
theorem beamBetaZero_test_eq : beamBetaZero 1 1 1 = 1 / 2 := by
  rw [beamBetaZero_def]; norm_num

/-- Exact comparison constant evaluation `beamBetaOne 1 1 1 2 3 2 = 5` for the test parameters
`ℓ = 1`, `ρ₁ = 1`, `r₀ = 1`, `μ₁ = 2`, `k_a = 3`, and `k_v = 2`. -/
theorem beamBetaOne_test_eq : beamBetaOne 1 1 1 2 3 2 = 5 := by
  rw [beamBetaOne_def, beamBetaZero_test_eq]; norm_num

/-- **Exact energy and auxiliary functional evaluation on the exponential test trajectory.** For
`ℓ = 1`, `0 < T`, `ρ = 1`, `μ = 2`, `r(x) = 1 + x`, `k_r = 6`, `k_d = 4`, `k_a = 3`, `k_v = 2`,
and the separable trajectory `u(x, t) = x^2 * exp(-2 * t)` on `(0, 1) × (0, T)`, every
`t ∈ [0, T]` satisfies `E(t) = (87 / 5) * exp(-4 * t)` and `J(t) = (34 / 5) * exp(-4 * t)`. -/
theorem exists_testTrajectory_energy_aux_eq {T : ℝ} (hT : 0 < T) :
    ∃ (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)))
      (r : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (u : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T)))
      (u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T)))
      (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2 (volume.restrict (Ioo 0 T))),
      ((ρ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ)) ∧
      ((μ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (2 : ℝ)) ∧
      ((Wkp.value 2 r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 1 + x) ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.toW2pL 0 1 2).compLp u) u_t 1 ∧
      HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ((Wkp.valueL 2).compLp u_t) u_tt 1 ∧
      (∀ s : Icc 0 T,
        (Wkp.value 2 (beamDispTrace hT u u_t s) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ x ^ 2 * Real.exp (-2 * s.1)) ∧
      (∀ t ∈ Icc 0 T,
        beamTotalEnergy zero_lt_one hT ρ r 6 4 u u_t u_tt t = 87 / 5 * Real.exp (-4 * t) ∧
        beamAuxFunctional zero_lt_one hT ρ μ 3 2 u u_t u_tt t = 34 / 5 * Real.exp (-4 * t)) := by
  let hρ_mem := memLp_top_Ioo_of_continuousOn zero_le_one (φ := fun _ ↦ (1 : ℝ)) continuousOn_const
  let hμ_mem := memLp_top_Ioo_of_continuousOn zero_le_one (φ := fun _ ↦ (2 : ℝ)) continuousOn_const
  let ρ := hρ_mem.toLp (fun _ ↦ (1 : ℝ))
  let μ := hμ_mem.toLp (fun _ ↦ (2 : ℝ))
  obtain ⟨r, w₄, hr_ae, hw_ae, hw_sec, _, hw_rv, hw_rd, _, _, _⟩ :=
    exists_linearRigidity_and_quadraticMode
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  have hψ : ContDiffOn ℝ 2 ψ (Icc 0 T) := contDiff_exp_neg_two.contDiffOn
  set w₂ := Wkp.toW2pL 0 1 2 w₄ with ← hw₂_def
  refine ⟨ρ, μ, r, separableBeamU w₄ ψ hψ, separableBeamUt hT w₄ ψ hψ,
    separableBeamUtt hT w₄ ψ hψ, hρ_mem.coeFn_toLp, hμ_mem.coeFn_toLp, hr_ae,
    hasWeakLineDerivOn_separableBeamU hT w₄ ψ hψ,
    hasWeakLineDerivOn_separableBeamUt hT w₄ ψ hψ,
    separable_dispTrace_value_sq_exp hT w₄ hw_ae hψ, fun t ht ↦ ?_⟩
  have hexp_sq : (ψ t) ^ 2 = Real.exp (-4 * t) := by
    dsimp only [ψ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hdψ : derivWithin ψ (Icc 0 T) t = -2 * ψ t := derivWithin_exp_neg_two hT ht
  refine ⟨?_, ?_⟩
  · rw [beamTotalEnergy_def, projIcc_of_mem hT.le ht, beamDispTrace_separableBeamU,
      beamVelTrace_separableBeamUt, hw₂_def, beamStateEnergy_def]
    simp only [hdψ, map_smul, smul_eq_mul, hw_rd, hw_rv]
    rw [← W1p.gradientL_apply (ψ t • _), map_smul, W1p.gradientL_apply]
    have hint_ae : (fun x ↦ ρ x * (((-2 * ψ t) • Wkp.value 2 w₂) x) ^ 2 +
        Wkp.value 2 r x * ((ψ t • W1p.gradient (Wkp.derivW1pL 0 1 2 w₂)) x) ^ 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (ψ t) ^ 2 * (4 * x ^ 4 + 4 * x + 4) := by
      filter_upwards [hρ_mem.coeFn_toLp, hr_ae, hw_ae, hw_sec,
        Lp.coeFn_smul (-2 * ψ t) (Wkp.value 2 w₂),
        Lp.coeFn_smul (ψ t) (W1p.gradient (Wkp.derivW1pL 0 1 2 w₂))]
        with x hρx hrx hwx hw2x hsm1 hsm2
      rw [hρx, hrx, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hwx, hw2x]
      ring
    have hpoly : ∫ x in (0 : ℝ)..1, (4 * x ^ 4 + 4 * x + 4) = 34 / 5 := by
      have hF : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ 4 / 5 * y ^ 5 + 2 * y ^ 2 + 4 * y)
            (4 * x ^ 4 + 4 * x + 4) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ 4 / 5 * y ^ 5) (4 * x ^ 4) x :=
          ((hasDerivAt_pow 5 x).const_mul (4 / 5 : ℝ)).congr_deriv (by push_cast; ring)
        have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x :=
          ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by push_cast; ring)
        have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
          simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
        exact ((h1.add h2).add h3 :
          HasDerivAt (fun y : ℝ ↦ 4 / 5 * y ^ 5 + 2 * y ^ 2 + 4 * y) _ x)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun x : ℝ ↦ 4 * x ^ 4 + 4 * x + 4).intervalIntegrable 0 1)]
      norm_num
    rw [intervalIntegral_congr_ae_unit hint_ae, intervalIntegral.integral_const_mul, hpoly]
    linear_combination (34 / 10 + 12 + 2) * hexp_sq
  · rw [beamAuxFunctional_def, projIcc_of_mem hT.le ht, beamDispTrace_separableBeamU,
      beamVelTrace_separableBeamUt, hw₂_def, beamAuxState_def]
    simp only [hdψ, map_smul, smul_eq_mul, hw_rd, hw_rv]
    rw [Wkp.value_smul]
    have hx4 : ∫ x in (0 : ℝ)..1, x ^ 4 = 1 / 5 := by
      have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ 1 / 5 * y ^ 5) (x ^ 4) x :=
        fun x _ ↦ ((hasDerivAt_pow 5 x).const_mul (1 / 5 : ℝ)).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_id.pow 4).intervalIntegrable 0 1)]
      norm_num
    have hint1 : (fun x ↦ ρ x * ((ψ t • Wkp.value 2 w₂) x) * (((-2 * ψ t) • Wkp.value 2 w₂) x))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (-2 * (ψ t) ^ 2) * x ^ 4 := by
      filter_upwards [hρ_mem.coeFn_toLp, hw_ae, Lp.coeFn_smul (ψ t) (Wkp.value 2 w₂),
        Lp.coeFn_smul (-2 * ψ t) (Wkp.value 2 w₂)] with x hρx hwx hsm1 hsm2
      rw [hρx, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hwx]; ring
    have hint2 : (fun x ↦ μ x * ((ψ t • Wkp.value 2 w₂) x) ^ 2)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (2 * (ψ t) ^ 2) * x ^ 4 := by
      filter_upwards [hμ_mem.coeFn_toLp, hw_ae, Lp.coeFn_smul (ψ t) (Wkp.value 2 w₂)]
        with x hμx hwx hsm1
      rw [hμx, hsm1, Pi.smul_apply, smul_eq_mul, hwx]; ring
    rw [intervalIntegral_congr_ae_unit hint1, intervalIntegral_congr_ae_unit hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hx4]
    linear_combination (-2 / 5 + 1 / 5 + 6 + 1) * hexp_sq

/-- **Joint variable-coefficient intended-domain non-vacuity witness.** On `(0, 1) × (0, 3 / 2)`,
with genuinely spatially varying coefficients `ρ(x) = 1 + x^2` (`1 ≤ ρ(x) ≤ 2`),
`μ(x) = 2 * (1 + x^2)` (`2 ≤ μ(x) ≤ 4`), and `r(x) = 1 + x` (`1 ≤ r(x) ≤ 2`), strictly positive
spring and damper constants `k_r = 2`, `k_d = 4`, `k_a = 2`, `k_v = 1`, and exact trajectory
`u(x, t) = x^2 * exp(-2 * t)`, all hypotheses of `beamTotalEnergy_le_exp_decay` hold simultaneously
along a regular weak solution with strictly positive initial mechanical energy `0 < E(0)`. -/
theorem exists_variableCoeff_regularWeakSolution_pos_energy :
    ∃ (ρ μ : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)))
      (r u₀ : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2)
      (u₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (u : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 4) 2
        (volume.restrict (Ioo (0 : ℝ) (3 / 2))))
      (u_t : Lp (Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2) 2
        (volume.restrict (Ioo (0 : ℝ) (3 / 2))))
      (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) 2
        (volume.restrict (Ioo (0 : ℝ) (3 / 2)))),
      ((ρ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 1 + x ^ 2) ∧
      ((μ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 2 * (1 + x ^ 2)) ∧
      ((Wkp.value 2 r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ 1 + x) ∧
      (∀ s : Icc (0 : ℝ) (3 / 2),
        (Wkp.value 2 (beamDispTrace (div_pos zero_lt_three zero_lt_two) u u_t s) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x ^ 2 * Real.exp (-2 * s.1)) ∧
      IsRegularWeakSolution zero_lt_one (div_pos zero_lt_three zero_lt_two)
        ρ μ r 2 4 2 1 u₀ u₁ u u_t u_tt ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 1 ≤ ρ x ∧ ρ x ≤ 2) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 1 ≤ Wkp.value 2 r x ∧ Wkp.value 2 r x ≤ 2) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 2 ≤ μ x ∧ μ x ≤ 4) ∧
      0 < beamTotalEnergy zero_lt_one (div_pos zero_lt_three zero_lt_two) ρ r 2 4 u u_t u_tt 0 ∧
      ∃ lam, 0 < lam ∧ lam < min (1 / beamBetaZero 1 2 1) (2 / (2 * 2)) ∧
        ∀ t ∈ Icc (0 : ℝ) (3 / 2),
          beamTotalEnergy zero_lt_one (div_pos zero_lt_three zero_lt_two) ρ r 2 4 u u_t u_tt t ≤
            beamDecayFactor (beamBetaZero 1 2 1) (beamBetaOne 1 2 1 4 2 1) lam *
              Real.exp (-beamDecayRate (beamBetaOne 1 2 1 4 2 1) lam * t) *
              beamTotalEnergy zero_lt_one (div_pos zero_lt_three zero_lt_two)
                ρ r 2 4 u u_t u_tt 0 := by
  let hT : (0 : ℝ) < 3 / 2 := div_pos zero_lt_three zero_lt_two
  have hρ_cont : ContinuousOn (fun x : ℝ ↦ 1 + x ^ 2) (Icc 0 1) := by fun_prop
  have hμ_cont : ContinuousOn (fun x : ℝ ↦ 2 * (1 + x ^ 2)) (Icc 0 1) := by fun_prop
  let hρ_mem := memLp_top_Ioo_of_continuousOn zero_le_one hρ_cont
  let hμ_mem := memLp_top_Ioo_of_continuousOn zero_le_one hμ_cont
  let ρ := hρ_mem.toLp (fun x ↦ 1 + x ^ 2)
  let μ := hμ_mem.toLp (fun x ↦ 2 * (1 + x ^ 2))
  obtain ⟨r, w₄, hr_ae, hw_ae, _, hw_clamp, hw_rv, hw_rd, hbm_rv, hbm_rd, hbm_fourth⟩ :=
    exists_linearRigidity_and_quadraticMode
  let u₀ := Wkp.toW2pL 0 1 2 w₄
  let u₁ := (-2 : ℝ) • Wkp.value 2 u₀
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  have hψ : ContDiffOn ℝ 2 ψ (Icc 0 (3 / 2)) := contDiff_exp_neg_two.contDiffOn
  let u := separableBeamU w₄ ψ hψ
  let u_t := separableBeamUt hT w₄ ψ hψ
  let u_tt := separableBeamUtt hT w₄ ψ hψ
  have hρ_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 1 ≤ ρ x ∧ ρ x ≤ 2 := by
    filter_upwards [hρ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; exact ⟨by nlinarith [sq_nonneg x], by nlinarith [hxI.1, hxI.2]⟩
  have hr_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      1 ≤ Wkp.value 2 r x ∧ Wkp.value 2 r x ≤ 2 := by
    filter_upwards [hr_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  have hμ_bds : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 2 ≤ μ x ∧ μ x ≤ 4 := by
    filter_upwards [hμ_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; exact ⟨by nlinarith [sq_nonneg x], by nlinarith [hxI.1, hxI.2]⟩
  have hsol : IsRegularWeakSolution zero_lt_one hT ρ μ r 2 4 2 1 u₀ u₁ u u_t u_tt := by
    rw [isRegularWeakSolution_iff]
    refine ⟨hasWeakLineDerivOn_separableBeamU hT w₄ ψ hψ,
      hasWeakLineDerivOn_separableBeamUt hT w₄ ψ hψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [coeFn_separableBeamUt hT w₄ ψ hψ] with t ht
      rw [ht]; exact Submodule.smul_mem _ _ hw_clamp
    · intro s; rw [beamDispTrace_separableBeamU]; exact Submodule.smul_mem _ _ hw_clamp
    · rw [beamDispTrace_separableBeamU]; dsimp only [ψ, u₀]; rw [mul_zero, Real.exp_zero, one_smul]
    · rw [beamVelTrace_separableBeamUt]
      have hd0 := derivWithin_exp_neg_two hT (left_mem_Icc.2 hT.le)
      dsimp only [ψ, u₁, u₀] at hd0 ⊢; rw [hd0, mul_zero, Real.exp_zero, mul_one]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt hT w₄ ψ hψ, coeFn_separableBeamUtt hT w₄ ψ hψ]
        with t htI hu hut hutt
      have ht_Icc : t ∈ Icc (0 : ℝ) (3 / 2) := Ioo_subset_Icc_self htI
      have hfourth_t : W1p.gradient (Wkp.derivW1pL 0 1 2
          (beamBendingMoment zero_lt_one r (u t))) = 0 := by
        rw [hu, map_smul, map_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply,
          hbm_fourth, smul_zero]
      rw [hutt, hut, Wkp.value_smul, hfourth_t]
      simp only [ψ, derivWithin_exp_neg_two hT ht_Icc,
        iteratedDerivWithin_two_exp_neg_two hT ht_Icc]
      filter_upwards [hρ_mem.coeFn_toLp, hμ_mem.coeFn_toLp,
        Lp.coeFn_smul (4 * Real.exp (-2 * t)) (Wkp.value 2 u₀),
        Lp.coeFn_smul (-2 * Real.exp (-2 * t)) (Wkp.value 2 u₀),
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))]
        with x hρx hμx hsm2 hsm1 hz
      rw [hρx, hμx, hsm2, hsm1, hz, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, smul_eq_mul]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt hT w₄ ψ hψ] with t htI hu hut
      have ht_Icc : t ∈ Icc (0 : ℝ) (3 / 2) := Ioo_subset_Icc_self htI
      rw [hu, hut, projIcc_of_mem hT.le ht_Icc, beamDispTrace_separableBeamU]
      simp only [ψ, map_smul, smul_eq_mul, hbm_rv, hw_rd, derivWithin_exp_neg_two hT ht_Icc]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, coeFn_separableBeamU w₄ ψ hψ,
        coeFn_separableBeamUt hT w₄ ψ hψ] with t htI hu hut
      have ht_Icc : t ∈ Icc (0 : ℝ) (3 / 2) := Ioo_subset_Icc_self htI
      rw [hu, hut, projIcc_of_mem hT.le ht_Icc, beamDispTrace_separableBeamU]
      simp only [ψ, map_smul, smul_eq_mul, hbm_rd, hw_rv, derivWithin_exp_neg_two hT ht_Icc]; ring
  have hE0_pos : 0 < beamTotalEnergy zero_lt_one hT ρ r 2 4 u u_t u_tt 0 := by
    rw [beamTotalEnergy_zero_eq hsol, beamStateEnergy_def, hw_rd, hw_rv,
      integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hint0 : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
        (ρ x * (u₁ x) ^ 2 + Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 1 2 u₀) x) ^ 2) :=
      integral_nonneg_of_ae (by
        filter_upwards [hρ_bds, hr_bds] with x hρx hrx
        exact add_nonneg (mul_nonneg (zero_le_one.trans hρx.1) (sq_nonneg _))
          (mul_nonneg (zero_le_one.trans hrx.1) (sq_nonneg _)))
    linarith
  exact ⟨ρ, μ, r, u₀, u₁, u, u_t, u_tt, hρ_mem.coeFn_toLp, hμ_mem.coeFn_toLp, hr_ae,
    separable_dispTrace_value_sq_exp hT w₄ hw_ae hψ, hsol, hρ_bds, hr_bds, hμ_bds, hE0_pos,
    exists_penalty_beamTotalEnergy_le_exp_decay hsol zero_lt_one hρ_bds zero_lt_one
      (hr_bds.mono fun _ hx ↦ hx.1) zero_lt_two hμ_bds
      zero_le_two (by norm_num) zero_le_two zero_le_one⟩

end TestTrajectoryAndWitness
end CantileverAndMast
end Papers.arxiv_2307_06170
end
