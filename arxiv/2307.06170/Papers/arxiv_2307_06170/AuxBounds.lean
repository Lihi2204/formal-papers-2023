module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v2), https://arxiv.org/abs/2307.06170v2, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Auxiliary Multiplier Bounds for the Damped Variable-Rigidity Euler--Bernoulli Beam

This module establishes positivity and monotonicity of the comparison constants `beamBetaZero`,
`beamBetaOne`, and `beamBetaOneCantilever`, the weighted Young and cantilever trace/Poincaré
estimates for clamped Sobolev states, and the two-sided energy comparison inequalities bounding the
auxiliary damping multiplier functional `beamAuxFunctional` in terms of `beamTotalEnergy` for the
damped Euler--Bernoulli beam model of Baysal, Hasanov, and Kawano (`arXiv:2307.06170v2`).

## Main declarations

* `le_of_ae_restrict_Ioo`, `pos_of_ae_restrict_Ioo`,
  `nonneg_of_ae_restrict_Ioo`: parameter ordering and positivity extraction from
  almost-everywhere bounds on `(0, ℓ)`.
* `beamBetaZero_pos`, `beamBetaZero_le_beamBetaOne`, `beamBetaOne_pos`,
  `beamBetaZero_le_beamBetaOneCantilever`, `beamBetaOneCantilever_pos`,
  `beamBetaOneCantilever_le_beamBetaOne`: positivity and monotonicity of the auxiliary
  comparison constants.
* `abs_integral_rho_mul_value_mul_le`, `half_integral_mu_mul_sq_le`,
  `half_ka_mul_sq_beamRightDerivL_le`, `half_kv_mul_sq_beamRightValueL_le`:
  weighted cross-term and cantilever boundary/bulk quadratic bounds on `Wkp.clampedSubmodule`.
* `neg_beamBetaZero_mul_beamStateEnergy_le_beamAuxState`,
  `beamAuxState_le_beamBetaOne_mul_beamStateEnergy`,
  `beamAuxState_le_beamBetaOneCantilever_mul_beamStateEnergy`: instantaneous state-level
  lower and upper energy bounds on `beamAuxState`.
* `beamAuxFunctional_bounds`, `beamAuxFunctional_bounds_of_isRegularWeakSolution`,
  `beamAuxFunctional_bounds_cantilever`,
  `beamAuxFunctional_bounds_cantilever_of_isRegularWeakSolution`: trajectory-level
  two-sided energy comparison bounds along `[0, T]`.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * Eqs. `(14)`, `(20a)` (`ll. 238-244, 386-395`): `beamBetaZero_pos`,
    `beamBetaZero_le_beamBetaOne`, `beamBetaOne_pos`,
    `beamBetaZero_le_beamBetaOneCantilever`, `beamBetaOneCantilever_pos`,
    `beamBetaOneCantilever_le_beamBetaOne`.
  * Eq. `(15)` (`ll. 259-262`): `abs_integral_rho_mul_value_mul_le`.
  * Eq. `(16)` (`ll. 265-273`): `half_integral_mu_mul_sq_le`,
    `half_ka_mul_sq_beamRightDerivL_le`, `half_kv_mul_sq_beamRightValueL_le`.
  * `Proposition 3`, eqs. `(13)`–`(18)` (`ll. 232-300`):
    `neg_beamBetaZero_mul_beamStateEnergy_le_beamAuxState`,
    `beamAuxState_le_beamBetaOne_mul_beamStateEnergy`, `beamAuxFunctional_bounds`,
    `beamAuxFunctional_bounds_of_isRegularWeakSolution`.
  * Eqs. `(20a)`, `(1a1)` (`ll. 386-418`):
    `beamAuxState_le_beamBetaOneCantilever_mul_beamStateEnergy`,
    `beamAuxFunctional_bounds_cantilever`,
    `beamAuxFunctional_bounds_cantilever_of_isRegularWeakSolution`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2307_06170

/-! ### Section 1: Parameter extraction and comparison constant positivity/monotonicity -/

section BetaConstants

/-- Almost-everywhere two-sided bounds `c₀ ≤ f x ≤ c₁` on `(0, ℓ)` (`0 < ℓ`) imply `c₀ ≤ c₁`. -/
theorem le_of_ae_restrict_Ioo {ℓ c₀ c₁ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), c₀ ≤ f x ∧ f x ≤ c₁) : c₀ ≤ c₁ := by
  have hne : (ae (volume.restrict (Ioo 0 ℓ))).NeBot :=
    ae_neBot.2 <| mt Measure.restrict_eq_zero.mp <|
      isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.2 hℓ)
  obtain ⟨_, hc₀, hc₁⟩ := hne.nonempty_of_mem hf
  exact hc₀.trans hc₁

/-- Strict positivity of `ρ₁` from `0 < ℓ`, `0 < ρ₀`, and `ρ₀ ≤ ρ x ≤ ρ₁` a.e. on `(0, ℓ)`. -/
theorem pos_of_ae_restrict_Ioo {ℓ ρ₀ ρ₁ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 < ρ₀) {ρ : ℝ → ℝ}
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁) : 0 < ρ₁ :=
  hρ₀.trans_le (le_of_ae_restrict_Ioo hℓ hρ)

/-- Nonnegativity of `μ₁` from `0 < ℓ`, `0 ≤ μ₀`, and `μ₀ ≤ μ x ≤ μ₁` a.e. on `(0, ℓ)`. -/
theorem nonneg_of_ae_restrict_Ioo {ℓ μ₀ μ₁ : ℝ} (hℓ : 0 < ℓ) (hμ₀ : 0 ≤ μ₀) {μ : ℝ → ℝ}
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ₀ ≤ μ x ∧ μ x ≤ μ₁) : 0 ≤ μ₁ :=
  hμ₀.trans (le_of_ae_restrict_Ioo hℓ hμ)

/-- For `ℓ > 0`, `ρ₁ > 0`, and `r₀ > 0`, `beamBetaZero ℓ ρ₁ r₀` is strictly positive. -/
theorem beamBetaZero_pos {ℓ ρ₁ r₀ : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁) (hr₀ : 0 < r₀) :
    0 < beamBetaZero ℓ ρ₁ r₀ := by
  rw [beamBetaZero_def]
  exact mul_pos (div_pos (sq_pos_of_pos hℓ) zero_lt_two) (Real.sqrt_pos.2 (div_pos hρ₁ hr₀))

/-- For `ℓ > 0`, `ρ₁ > 0`, `r₀ > 0`, and `μ₁ ≥ 0`, `beamBetaZero ℓ ρ₁ r₀` does not exceed
`beamBetaOneCantilever ℓ ρ₁ r₀ μ₁`. -/
theorem beamBetaZero_le_beamBetaOneCantilever {ℓ ρ₁ r₀ μ₁ : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁)
    (hr₀ : 0 < r₀) (hμ₁ : 0 ≤ μ₁) :
    beamBetaZero ℓ ρ₁ r₀ ≤ beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ := by
  rw [beamBetaOneCantilever_def]
  exact le_mul_of_one_le_right (beamBetaZero_pos hℓ hρ₁ hr₀).le <| le_add_of_nonneg_right <|
    mul_nonneg (div_nonneg (sq_nonneg ℓ)
      (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hρ₁ hr₀))).le) hμ₁

/-- For `ℓ > 0`, `ρ₁ > 0`, `r₀ > 0`, and `μ₁ ≥ 0`, `beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ > 0`. -/
theorem beamBetaOneCantilever_pos {ℓ ρ₁ r₀ μ₁ : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁) (hr₀ : 0 < r₀)
    (hμ₁ : 0 ≤ μ₁) : 0 < beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ :=
  (beamBetaZero_pos hℓ hρ₁ hr₀).trans_le (beamBetaZero_le_beamBetaOneCantilever hℓ hρ₁ hr₀ hμ₁)

/-- For `ℓ > 0`, `ρ₁ > 0`, `r₀ > 0`, and `μ₁, k_a, k_v ≥ 0`, `beamBetaOneCantilever ℓ ρ₁ r₀ μ₁`
does not exceed `beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v`. -/
theorem beamBetaOneCantilever_le_beamBetaOne {ℓ ρ₁ r₀ μ₁ k_a k_v : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁)
    (hr₀ : 0 < r₀) (hμ₁ : 0 ≤ μ₁) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ ≤ beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v := by
  rw [beamBetaOneCantilever_def, beamBetaOne_def]
  set s := Real.sqrt (ρ₁ * r₀)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hρ₁ hr₀)
  have hEq : 1 / s * (ℓ ^ 2 / 2 * μ₁ + 2 / ℓ * k_a + ℓ * k_v) - ℓ ^ 2 / (4 * s) * μ₁ =
      ℓ ^ 2 / (4 * s) * μ₁ + 1 / s * (2 / ℓ * k_a + ℓ * k_v) := by field_simp [hs.ne', hℓ.ne']; ring
  have hdiff : 0 ≤ ℓ ^ 2 / (4 * s) * μ₁ + 1 / s * (2 / ℓ * k_a + ℓ * k_v) :=
    add_nonneg (mul_nonneg (div_nonneg (sq_nonneg ℓ) (mul_pos (by norm_num) hs).le) hμ₁)
      (mul_nonneg (one_div_nonneg.2 hs.le)
        (add_nonneg (mul_nonneg (div_nonneg zero_le_two hℓ.le) hka) (mul_nonneg hℓ.le hkv)))
  exact mul_le_mul_of_nonneg_left (by linarith) (beamBetaZero_pos hℓ hρ₁ hr₀).le

/-- For `ℓ > 0`, `ρ₁ > 0`, `r₀ > 0`, and `μ₁, k_a, k_v ≥ 0`, `beamBetaZero ℓ ρ₁ r₀` does not
exceed `beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v`. -/
theorem beamBetaZero_le_beamBetaOne {ℓ ρ₁ r₀ μ₁ k_a k_v : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁)
    (hr₀ : 0 < r₀) (hμ₁ : 0 ≤ μ₁) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    beamBetaZero ℓ ρ₁ r₀ ≤ beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v :=
  (beamBetaZero_le_beamBetaOneCantilever hℓ hρ₁ hr₀ hμ₁).trans
    (beamBetaOneCantilever_le_beamBetaOne hℓ hρ₁ hr₀ hμ₁ hka hkv)

/-- For `ℓ > 0`, `ρ₁ > 0`, `r₀ > 0`, and `μ₁, k_a, k_v ≥ 0`, `beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v > 0`.
-/
theorem beamBetaOne_pos {ℓ ρ₁ r₀ μ₁ k_a k_v : ℝ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁) (hr₀ : 0 < r₀)
    (hμ₁ : 0 ≤ μ₁) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    0 < beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v :=
  (beamBetaZero_pos hℓ hρ₁ hr₀).trans_le (beamBetaZero_le_beamBetaOne hℓ hρ₁ hr₀ hμ₁ hka hkv)

end BetaConstants

/-! ### Section 2: Weighted Cauchy--Schwarz and cantilever trace/Poincaré inequalities -/

section IntermediateBounds

private lemma intervalIntegrable_lp_top_mul_sq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (g : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    IntervalIntegrable (fun x ↦ φ x * (g x) ^ 2) volume 0 ℓ :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 <|
    (Lp.memLp g).integrable_sq.bdd_mul (Lp.memLp φ).aestronglyMeasurable (Lp.ae_norm_le_norm_top φ)

private lemma intervalIntegrable_lp_top_mul_mul {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    IntervalIntegrable (fun x ↦ φ x * g₁ x * g₂ x) volume 0 ℓ :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 <|
    (((Lp.memLp g₁).integrable_mul (Lp.memLp g₂)).bdd_mul (Lp.memLp φ).aestronglyMeasurable
      (Lp.ae_norm_le_norm_top φ)).congr (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

private lemma intervalIntegrable_wkp_value_mul_sq {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) (g : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    IntervalIntegrable (fun x ↦ Wkp.value 2 r x * (g x) ^ 2) volume 0 ℓ := by
  set R : ℝ → ℝ :=
    fun x ↦ W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 r) (projIcc 0 ℓ hℓ.le x)
  have hR_cont : Continuous R :=
    (W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 r)).continuous.comp continuous_projIcc
  have hintR : Integrable (fun x ↦ R x * (g x) ^ 2) (volume.restrict (Ioo 0 ℓ)) :=
    (Lp.memLp g).integrable_sq.bdd_mul hR_cont.aestronglyMeasurable <| Eventually.of_forall
      fun _ ↦ (W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 r)).norm_coe_le_norm _
  rw [← Wkp.value_lowerOrder_one r]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 <| hintR.congr <|
    (W1p.value_ae_eq_intervalRepresentativeL hℓ (Wkp.lowerOrder 1 r)).symm.mono fun x hx ↦
      congrArg (· * (g x) ^ 2) hx

private lemma integral_mono_ae_Ioo {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 ℓ) (hg : IntervalIntegrable g volume 0 ℓ)
    (hfg : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), f x ≤ g x) :
    ∫ x in (0 : ℝ)..ℓ, f x ≤ ∫ x in (0 : ℝ)..ℓ, g x := by
  rw [integral_of_le hℓ, integral_of_le hℓ, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ).1 hf)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ).1 hg) hfg

private lemma integral_nonneg_ae_Ioo {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : ℝ → ℝ}
    (hf : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ f x) : 0 ≤ ∫ x in (0 : ℝ)..ℓ, f x := by
  rw [integral_of_le hℓ, integral_Ioc_eq_integral_Ioo]; exact integral_nonneg_of_ae hf

private lemma integral_sq_secondDeriv_le_weighted {ℓ r₀ : ℝ} (hℓ : 0 < ℓ)
    {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    ∫ x in (0 : ℝ)..ℓ, (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 ≤
      1 / r₀ * ∫ x in (0 : ℝ)..ℓ,
        Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  set g := W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w)
  have hg2 : IntervalIntegrable (fun x ↦ (g x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 (Lp.memLp g).integrable_sq
  have hle : r₀ * ∫ x in (0 : ℝ)..ℓ, (g x) ^ 2 ≤
      ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (g x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_ae_Ioo hℓ.le (hg2.const_mul r₀) (intervalIntegrable_wkp_value_mul_sq hℓ r g)
      (hr.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg (g x)))
  simpa only [← mul_assoc, one_div_mul_cancel hr₀.ne', one_mul] using
    mul_le_mul_of_nonneg_left hle (one_div_pos.2 hr₀).le

private lemma integral_lp_top_mul_sq_value_le {ℓ c r₀ : ℝ} (hℓ : 0 < ℓ)
    {φ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (hc : 0 ≤ c)
    (hφ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), φ x ≤ c) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    ∫ x in (0 : ℝ)..ℓ, φ x * (Wkp.value 2 w x) ^ 2 ≤
      ℓ ^ 4 * c / (12 * r₀) * ∫ x in (0 : ℝ)..ℓ,
        Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  have hw2 : IntervalIntegrable (fun x ↦ (Wkp.value 2 w x) ^ 2) volume 0 ℓ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ.le).2 (Lp.memLp (Wkp.value 2 w)).integrable_sq
  have h1 : ∫ x in (0 : ℝ)..ℓ, φ x * (Wkp.value 2 w x) ^ 2 ≤
      c * ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 w x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_ae_Ioo hℓ.le (intervalIntegrable_lp_top_mul_sq hℓ φ (Wkp.value 2 w))
      (hw2.const_mul c) <| hφ.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hpoinc := Wkp.integral_sq_value_le_of_mem_clampedSubmodule hℓ hw; rw [sub_zero] at hpoinc
  have h2 : c * ∫ x in (0 : ℝ)..ℓ, (Wkp.value 2 w x) ^ 2 ≤
      (ℓ ^ 4 * c / 12) * ∫ x in (0 : ℝ)..ℓ, (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hpoinc hc; linarith
  have h3 := mul_le_mul_of_nonneg_left (integral_sq_secondDeriv_le_weighted hℓ w hr₀ hr)
    (div_nonneg (mul_nonneg (pow_nonneg hℓ.le 4) hc) (by norm_num : (0 : ℝ) ≤ 12))
  calc ∫ x in (0 : ℝ)..ℓ, φ x * (Wkp.value 2 w x) ^ 2
      ≤ (ℓ ^ 4 * c / 12) * (1 / r₀ * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := h1.trans (h2.trans h3)
    _ = ℓ ^ 4 * c / (12 * r₀) * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by ring

section ClampedEstimates
variable {ℓ : ℝ}

/-- **Weighted cross-term estimate:** for `w ∈ Wkp.clampedSubmodule hℓ 2` and `v ∈ L^2(0, ℓ)`, under
`0 ≤ ρ(x) ≤ ρ₁` (`ρ₁ > 0`) and `0 < r₀ ≤ r(x)` a.e. on `(0, ℓ)`,
`|∫_0^ℓ ρ w v dx| ≤ (ℓ^2 / 4) * √(ρ₁ / r₀) * (∫_0^ℓ ρ v^2 dx + ∫_0^ℓ r (w'')^2 dx)`. -/
theorem abs_integral_rho_mul_value_mul_le {ρ₁ r₀ : ℝ} (hℓ : 0 < ℓ)
    {ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (hρ₁ : 0 < ρ₁)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    |∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 w x * v x| ≤
      ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) *
        ((∫ x in (0 : ℝ)..ℓ, ρ x * (v x) ^ 2) +
          ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := by
  set ε := ℓ ^ 2 / 2 * Real.sqrt (ρ₁ / r₀)
  have hε : 0 < ε :=
    mul_pos (div_pos (sq_pos_of_pos hℓ) zero_lt_two) (Real.sqrt_pos.2 (div_pos hρ₁ hr₀))
  have hint_prod := intervalIntegrable_lp_top_mul_mul hℓ ρ (Wkp.value 2 w) v
  have hint_v := intervalIntegrable_lp_top_mul_sq hℓ ρ v
  have hint_w := intervalIntegrable_lp_top_mul_sq hℓ ρ (Wkp.value 2 w)
  have hyoung_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), |ρ x * Wkp.value 2 w x * v x| ≤
      ε / 2 * (ρ x * (v x) ^ 2) + 1 / (2 * ε) * (ρ x * (Wkp.value 2 w x) ^ 2) := by
    filter_upwards [hρ] with x ⟨hρ0, _⟩
    set a := Wkp.value 2 w x; set b := v x
    have hab : |a * b| ≤ ε / 2 * b ^ 2 + 1 / (2 * ε) * a ^ 2 := abs_le.2
      ⟨by have := div_nonneg (sq_nonneg (ε * b + a)) (by positivity : (0 : ℝ) ≤ 2 * ε)
          have : ε / 2 * b ^ 2 + 1 / (2 * ε) * a ^ 2 + a * b = (ε * b + a) ^ 2 / (2 * ε) := by
            field_simp [hε.ne']; ring
          linarith,
       by have := div_nonneg (sq_nonneg (ε * b - a)) (by positivity : (0 : ℝ) ≤ 2 * ε)
          have : ε / 2 * b ^ 2 + 1 / (2 * ε) * a ^ 2 - a * b = (ε * b - a) ^ 2 / (2 * ε) := by
            field_simp [hε.ne']; ring
          linarith⟩
    calc |ρ x * a * b| = ρ x * |a * b| := by rw [mul_assoc, abs_mul, abs_of_nonneg hρ0]
      _ ≤ ρ x * (ε / 2 * b ^ 2 + 1 / (2 * ε) * a ^ 2) := mul_le_mul_of_nonneg_left hab hρ0
      _ = ε / 2 * (ρ x * b ^ 2) + 1 / (2 * ε) * (ρ x * a ^ 2) := by ring
  have hyoung : |∫ x in (0 : ℝ)..ℓ, ρ x * Wkp.value 2 w x * v x| ≤
      ε / 2 * (∫ x in (0 : ℝ)..ℓ, ρ x * (v x) ^ 2) +
        1 / (2 * ε) * ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 w x) ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hℓ.le).trans ?_
    have hsum := integral_mono_ae_Ioo hℓ.le hint_prod.abs
      ((hint_v.const_mul (ε / 2)).add (hint_w.const_mul (1 / (2 * ε)))) hyoung_ae
    rwa [intervalIntegral.integral_add (hint_v.const_mul (ε / 2))
      (hint_w.const_mul (1 / (2 * ε))), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hsum
  set Iw := ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2
  have hIw : 0 ≤ Iw := integral_nonneg_ae_Ioo hℓ.le <|
    hr.mono fun _ hx ↦ mul_nonneg (hr₀.le.trans hx) (sq_nonneg _)
  have hw_bound : ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 w x) ^ 2 ≤ ℓ ^ 4 * ρ₁ / (4 * r₀) * Iw := by
    refine (integral_lp_top_mul_sq_value_le hℓ hw hρ₁.le (hρ.mono fun _ hx ↦ hx.2) hr₀ hr).trans
      (mul_le_mul_of_nonneg_right ?_ hIw)
    have : ℓ ^ 4 * ρ₁ / (4 * r₀) - ℓ ^ 4 * ρ₁ / (12 * r₀) = ℓ ^ 4 * ρ₁ / (6 * r₀) := by
      field_simp [hr₀.ne']; ring
    have : 0 ≤ ℓ ^ 4 * ρ₁ / (6 * r₀) :=
      div_nonneg (mul_nonneg (pow_nonneg hℓ.le 4) hρ₁.le) (by positivity)
    linarith
  have hcoeff : 1 / (2 * ε) * (ℓ ^ 4 * ρ₁ / (4 * r₀)) = ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) := by
    have hmul_eq : 2 * ε * (ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀)) = ℓ ^ 4 * ρ₁ / (4 * r₀) := by
      calc 2 * ε * (ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀))
          = ℓ ^ 4 / 4 * (Real.sqrt (ρ₁ / r₀) * Real.sqrt (ρ₁ / r₀)) := by dsimp [ε]; ring
        _ = ℓ ^ 4 * ρ₁ / (4 * r₀) := by rw [Real.mul_self_sqrt (div_pos hρ₁ hr₀).le]; ring
    rw [← hmul_eq]; field_simp [hε.ne']
  have hw_scaled : 1 / (2 * ε) * ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 w x) ^ 2 ≤
      ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) * Iw := by
    calc 1 / (2 * ε) * ∫ x in (0 : ℝ)..ℓ, ρ x * (Wkp.value 2 w x) ^ 2
        ≤ 1 / (2 * ε) * (ℓ ^ 4 * ρ₁ / (4 * r₀) * Iw) :=
          mul_le_mul_of_nonneg_left hw_bound (one_div_nonneg.2 (mul_nonneg zero_le_two hε.le))
      _ = 1 / (2 * ε) * (ℓ ^ 4 * ρ₁ / (4 * r₀)) * Iw := (mul_assoc _ _ _).symm
      _ = ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) * Iw := by rw [hcoeff]
  have hε_half : ε / 2 = ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) := by dsimp [ε]; ring
  rw [hε_half] at hyoung; linarith

/-- **Bulk viscous-damping cantilever bound:** for `w ∈ Wkp.clampedSubmodule hℓ 2`, `μ(x) ≤ μ₁`
(`μ₁ ≥ 0`), and `0 < r₀ ≤ r(x)` a.e. on `(0, ℓ)`,
`1 / 2 * ∫_0^ℓ μ w^2 dx ≤ (ℓ^4 * μ₁ / (16 * r₀)) * ∫_0^ℓ r (w'')^2 dx`. -/
theorem half_integral_mu_mul_sq_le {r₀ μ₁ : ℝ} (hℓ : 0 < ℓ)
    {μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (hμ₁ : 0 ≤ μ₁)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ x ≤ μ₁) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    1 / 2 * (∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2) ≤
      ℓ ^ 4 * μ₁ / (16 * r₀) *
        ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  set Iw := ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2
  have hIw : 0 ≤ Iw := integral_nonneg_ae_Ioo hℓ.le <|
    hr.mono fun _ hx ↦ mul_nonneg (hr₀.le.trans hx) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (integral_lp_top_mul_sq_value_le hℓ hw hμ₁ hμ hr₀ hr)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hIw
  have : ℓ ^ 4 * μ₁ / (16 * r₀) - 1 / 2 * (ℓ ^ 4 * μ₁ / (12 * r₀)) = ℓ ^ 4 * μ₁ / (48 * r₀) := by
    field_simp [hr₀.ne']; ring
  have : 0 ≤ ℓ ^ 4 * μ₁ / (48 * r₀) :=
    div_nonneg (mul_nonneg (pow_nonneg hℓ.le 4) hμ₁) (by positivity)
  linarith

/-- **Boundary rotational-damper cantilever trace bound:** for `w ∈ Wkp.clampedSubmodule hℓ 2`,
`k_a ≥ 0`, and `0 < r₀ ≤ r(x)` a.e. on `(0, ℓ)`,
`1 / 2 * k_a * (w'(ℓ))^2 ≤ (ℓ * k_a / (2 * r₀)) * ∫_0^ℓ r (w'')^2 dx`. -/
theorem half_ka_mul_sq_beamRightDerivL_le {r₀ k_a : ℝ} (hℓ : 0 < ℓ)
    {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} (hw : w ∈ Wkp.clampedSubmodule hℓ 2)
    (hka : 0 ≤ k_a) (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    1 / 2 * k_a * (beamRightDerivL hℓ w) ^ 2 ≤
      ℓ * k_a / (2 * r₀) *
        ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  rw [beamRightDerivL_apply]
  have htr := Wkp.sq_derivIntervalRepresentativeL_right_le_of_mem_clampedSubmodule hℓ hw
  rw [sub_zero] at htr
  have h1 := mul_le_mul_of_nonneg_left htr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hka)
  have h2 := mul_le_mul_of_nonneg_left (integral_sq_secondDeriv_le_weighted hℓ w hr₀ hr)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hka) hℓ.le)
  calc 1 / 2 * k_a * (Wkp.derivIntervalRepresentativeL hℓ w ⟨ℓ, right_mem_Icc.2 hℓ.le⟩) ^ 2
      ≤ 1 / 2 * k_a * ℓ * ∫ x in (0 : ℝ)..ℓ, (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
        linarith
    _ ≤ 1 / 2 * k_a * ℓ * (1 / r₀ * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := h2
    _ = ℓ * k_a / (2 * r₀) * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by ring

/-- **Boundary translational-damper cantilever trace bound:** for `w ∈ Wkp.clampedSubmodule hℓ 2`,
`k_v ≥ 0`, and `0 < r₀ ≤ r(x)` a.e. on `(0, ℓ)`,
`1 / 2 * k_v * (w(ℓ))^2 ≤ (ℓ^3 * k_v / (4 * r₀)) * ∫_0^ℓ r (w'')^2 dx`. -/
theorem half_kv_mul_sq_beamRightValueL_le {r₀ k_v : ℝ} (hℓ : 0 < ℓ)
    {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} (hw : w ∈ Wkp.clampedSubmodule hℓ 2)
    (hkv : 0 ≤ k_v) (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) :
    1 / 2 * k_v * (beamRightValueL hℓ w) ^ 2 ≤
      ℓ ^ 3 * k_v / (4 * r₀) *
        ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by
  rw [beamRightValueL_apply]
  have htr := Wkp.sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule hℓ hw
  rw [sub_zero] at htr
  set I₂ := ∫ s in (0 : ℝ)..ℓ, (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) s) ^ 2
  have hI₂ : 0 ≤ I₂ := integral_nonneg_ae_Ioo hℓ.le (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h1 : 1 / 2 * k_v *
      (W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w) ⟨ℓ, right_mem_Icc.2 hℓ.le⟩) ^ 2 ≤
      (ℓ ^ 3 * k_v / 4) * I₂ := by
    have hm := mul_le_mul_of_nonneg_left htr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hkv)
    have hgap : 0 ≤ (ℓ ^ 3 * k_v / 12) * I₂ :=
      mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hℓ.le 3) hkv) (by norm_num)) hI₂
    linarith
  have h2 := mul_le_mul_of_nonneg_left (integral_sq_secondDeriv_le_weighted hℓ w hr₀ hr)
    (div_nonneg (mul_nonneg (pow_nonneg hℓ.le 3) hkv) (by norm_num : (0 : ℝ) ≤ 4))
  calc 1 / 2 * k_v *
        (W1p.intervalRepresentativeL hℓ (Wkp.lowerOrder 1 w) ⟨ℓ, right_mem_Icc.2 hℓ.le⟩) ^ 2
      ≤ (ℓ ^ 3 * k_v / 4) * (1 / r₀ * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) := h1.trans h2
    _ = ℓ ^ 3 * k_v / (4 * r₀) * ∫ x in (0 : ℝ)..ℓ,
          Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2 := by ring

end ClampedEstimates
end IntermediateBounds

/-! ### Section 3: State-level and trajectory-level auxiliary functional bounds -/

section AuxEnergyBounds

private lemma beamBetaZero_div_sqrt_mul {ℓ ρ₁ r₀ : ℝ} (hρ₁ : 0 < ρ₁) (hr₀ : 0 < r₀) :
    beamBetaZero ℓ ρ₁ r₀ * (1 / Real.sqrt (ρ₁ * r₀)) = ℓ ^ 2 / (2 * r₀) := by
  rw [beamBetaZero_def, Real.sqrt_div hρ₁.le, Real.sqrt_mul hρ₁.le]
  have hsρ : Real.sqrt ρ₁ ≠ 0 := (Real.sqrt_pos.2 hρ₁).ne'
  have hsr : Real.sqrt r₀ ≠ 0 := (Real.sqrt_pos.2 hr₀).ne'
  calc ℓ ^ 2 / 2 * (Real.sqrt ρ₁ / Real.sqrt r₀) * (1 / (Real.sqrt ρ₁ * Real.sqrt r₀))
      = ℓ ^ 2 / (2 * (Real.sqrt r₀ * Real.sqrt r₀)) := by field_simp [hsρ, hsr]
    _ = ℓ ^ 2 / (2 * r₀) := by rw [Real.mul_self_sqrt hr₀.le]

private lemma beamStateEnergy_split {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ρ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))) (r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (k_r k_d : ℝ) (w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) :
    beamStateEnergy hℓ ρ r k_r k_d w v =
      1 / 2 * ((∫ x in (0 : ℝ)..ℓ, ρ x * (v x) ^ 2) +
          ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2) +
        1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 +
        1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2 := by
  rw [beamStateEnergy_def, intervalIntegral.integral_add (intervalIntegrable_lp_top_mul_sq hℓ ρ v)
    (intervalIntegrable_wkp_value_mul_sq hℓ r (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w)))]

section StateBounds
variable {ℓ ρ₁ r₀ : ℝ}

/-- **State-level lower bound on `beamAuxState`:** for `w ∈ Wkp.clampedSubmodule hℓ 2` and
`v ∈ L^2(0, ℓ)`, under `0 ≤ ρ(x) ≤ ρ₁` (`ρ₁ > 0`), `0 < r₀ ≤ r(x)`, `0 ≤ μ(x)` a.e. on `(0, ℓ)`,
and `k_r, k_d, k_a, k_v ≥ 0`, `-β₀ * beamStateEnergy ... ≤ beamAuxState ...`. -/
theorem neg_beamBetaZero_mul_beamStateEnergy_le_beamAuxState {k_r k_d k_a k_v : ℝ} (hℓ : 0 < ℓ)
    {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (hρ₁ : 0 < ρ₁)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    -beamBetaZero ℓ ρ₁ r₀ * beamStateEnergy hℓ ρ r k_r k_d w v ≤
      beamAuxState hℓ ρ μ k_a k_v w v := by
  rw [beamStateEnergy_split hℓ, beamAuxState_def]
  have hcross := neg_le_of_abs_le (abs_integral_rho_mul_value_mul_le hℓ hw v hρ₁ hρ hr₀ hr)
  have hhalf : ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) = 1 / 2 * beamBetaZero ℓ ρ₁ r₀ := by
    rw [beamBetaZero_def]; ring
  rw [hhalf] at hcross
  have hμ_int : 0 ≤ ∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2 :=
    integral_nonneg_ae_Ioo hℓ.le <| hμ.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _)
  have hspr : 0 ≤ beamBetaZero ℓ ρ₁ r₀ *
      (1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2) :=
    mul_nonneg (beamBetaZero_pos hℓ hρ₁ hr₀).le
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkr) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hkd) (sq_nonneg _)))
  have hdamp : 0 ≤ 1 / 2 * (∫ x in (0 : ℝ)..ℓ, μ x * (Wkp.value 2 w x) ^ 2) +
      1 / 2 * k_a * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_v * (beamRightValueL hℓ w) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hμ_int)
      (mul_nonneg (mul_nonneg (by norm_num) hka) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) hkv) (sq_nonneg _))
  linarith

/-- **Sharpened cantilever state-level upper bound (`k_a = k_v = 0`):** for
`w ∈ Wkp.clampedSubmodule hℓ 2` and `v ∈ L^2(0, ℓ)`, under `0 ≤ ρ(x) ≤ ρ₁` (`ρ₁ > 0`),
`0 < r₀ ≤ r(x)`, `μ(x) ≤ μ₁` (`μ₁ ≥ 0`) a.e. on `(0, ℓ)`, and `k_r, k_d ≥ 0`,
`beamAuxState hℓ ρ μ 0 0 w v ≤ beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * beamStateEnergy ...`. -/
theorem beamAuxState_le_beamBetaOneCantilever_mul_beamStateEnergy {μ₁ k_r k_d : ℝ} (hℓ : 0 < ℓ)
    {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (hρ₁ : 0 < ρ₁)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) (hμ₁ : 0 ≤ μ₁)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ x ≤ μ₁) (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) :
    beamAuxState hℓ ρ μ 0 0 w v ≤
      beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * beamStateEnergy hℓ ρ r k_r k_d w v := by
  rw [beamStateEnergy_split hℓ, beamAuxState_def]
  have hb1 := le_of_abs_le (abs_integral_rho_mul_value_mul_le hℓ hw v hρ₁ hρ hr₀ hr)
  have hb2 := half_integral_mu_mul_sq_le hℓ hw hμ₁ hμ hr₀ hr
  set Iv := ∫ x in (0 : ℝ)..ℓ, ρ x * (v x) ^ 2
  set Iw := ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2
  have hIv : 0 ≤ Iv := integral_nonneg_ae_Ioo hℓ.le <|
    hρ.mono fun _ hx ↦ mul_nonneg hx.1 (sq_nonneg _)
  have hhalf_β₀ : ℓ ^ 2 / 4 * Real.sqrt (ρ₁ / r₀) = 1 / 2 * beamBetaZero ℓ ρ₁ r₀ := by
    rw [beamBetaZero_def]; ring
  have hβ₁_Iw : 1 / 2 * beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * Iw =
      (1 / 2 * beamBetaZero ℓ ρ₁ r₀ + ℓ ^ 4 * μ₁ / (16 * r₀)) * Iw := by
    congr 1; rw [beamBetaOneCantilever_def]
    have hprod := beamBetaZero_div_sqrt_mul (ℓ := ℓ) hρ₁ hr₀
    calc 1 / 2 * (beamBetaZero ℓ ρ₁ r₀ * (1 + ℓ ^ 2 / (4 * Real.sqrt (ρ₁ * r₀)) * μ₁))
        = 1 / 2 * beamBetaZero ℓ ρ₁ r₀ + 1 / 2 * (beamBetaZero ℓ ρ₁ r₀ *
            (1 / Real.sqrt (ρ₁ * r₀))) * (ℓ ^ 2 / 4 * μ₁) := by ring
      _ = 1 / 2 * beamBetaZero ℓ ρ₁ r₀ + 1 / 2 * (ℓ ^ 2 / (2 * r₀)) * (ℓ ^ 2 / 4 * μ₁) := by
          rw [hprod]
      _ = 1 / 2 * beamBetaZero ℓ ρ₁ r₀ + ℓ ^ 4 * μ₁ / (16 * r₀) := by ring
  have hIv_le : 1 / 2 * beamBetaZero ℓ ρ₁ r₀ * Iv ≤
      1 / 2 * beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * Iv :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (beamBetaZero_le_beamBetaOneCantilever hℓ hρ₁ hr₀ hμ₁) (by norm_num)) hIv
  have hspr : 0 ≤ beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ *
      (1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2) :=
    mul_nonneg (beamBetaOneCantilever_pos hℓ hρ₁ hr₀ hμ₁).le
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkr) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hkd) (sq_nonneg _)))
  rw [hhalf_β₀] at hb1; linarith

/-- **State-level upper bound on `beamAuxState`:** for `w ∈ Wkp.clampedSubmodule hℓ 2` and
`v ∈ L^2(0, ℓ)`, under `0 ≤ ρ(x) ≤ ρ₁` (`ρ₁ > 0`), `0 < r₀ ≤ r(x)`, `μ(x) ≤ μ₁` (`μ₁ ≥ 0`) a.e.
on `(0, ℓ)`, and `k_r, k_d, k_a, k_v ≥ 0`, `beamAuxState ... ≤ β₁ * beamStateEnergy ...`. -/
theorem beamAuxState_le_beamBetaOne_mul_beamStateEnergy {μ₁ k_r k_d k_a k_v : ℝ} (hℓ : 0 < ℓ)
    {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r w : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ Wkp.clampedSubmodule hℓ 2) (v : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) (hρ₁ : 0 < ρ₁)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁) (hr₀ : 0 < r₀)
    (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x) (hμ₁ : 0 ≤ μ₁)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) :
    beamAuxState hℓ ρ μ k_a k_v w v ≤
      beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v * beamStateEnergy hℓ ρ r k_r k_d w v := by
  have hcant := beamAuxState_le_beamBetaOneCantilever_mul_beamStateEnergy hℓ hw v hρ₁ hρ hr₀ hr
    hμ₁ hμ hkr hkd
  have hb3 := half_ka_mul_sq_beamRightDerivL_le hℓ hw hka hr₀ hr
  have hb4 := half_kv_mul_sq_beamRightValueL_le hℓ hw hkv hr₀ hr
  have hsplit : beamAuxState hℓ ρ μ k_a k_v w v = beamAuxState hℓ ρ μ 0 0 w v +
      1 / 2 * k_a * (beamRightDerivL hℓ w) ^ 2 + 1 / 2 * k_v * (beamRightValueL hℓ w) ^ 2 := by
    rw [beamAuxState_def, beamAuxState_def]; ring
  set Iw := ∫ x in (0 : ℝ)..ℓ, Wkp.value 2 r x * (W1p.gradient (Wkp.derivW1pL 0 ℓ 2 w) x) ^ 2
  set E := beamStateEnergy hℓ ρ r k_r k_d w v
  have hIv : 0 ≤ ∫ x in (0 : ℝ)..ℓ, ρ x * (v x) ^ 2 := integral_nonneg_ae_Ioo hℓ.le <|
    hρ.mono fun _ hx ↦ mul_nonneg hx.1 (sq_nonneg _)
  have hIw_le_E : 1 / 2 * Iw ≤ E := by
    have hE := beamStateEnergy_split hℓ ρ r k_r k_d w v
    have hspr : 0 ≤ 1 / 2 * k_r * (beamRightDerivL hℓ w) ^ 2 +
        1 / 2 * k_d * (beamRightValueL hℓ w) ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkr) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) hkd) (sq_nonneg _))
    linarith
  have hIw : 0 ≤ Iw := integral_nonneg_ae_Ioo hℓ.le <|
    hr.mono fun _ hx ↦ mul_nonneg (hr₀.le.trans hx) (sq_nonneg _)
  have hE0 : 0 ≤ E := by linarith
  have hgap : (beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v - beamBetaOneCantilever ℓ ρ₁ r₀ μ₁) * E ≥
      (ℓ * k_a / r₀ + ℓ ^ 3 * k_v / (2 * r₀)) * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    rw [beamBetaOne_def, beamBetaOneCantilever_def]
    have hprod := beamBetaZero_div_sqrt_mul (ℓ := ℓ) hρ₁ hr₀
    have hEq : beamBetaZero ℓ ρ₁ r₀ *
          (1 + 1 / Real.sqrt (ρ₁ * r₀) * (ℓ ^ 2 / 2 * μ₁ + 2 / ℓ * k_a + ℓ * k_v)) -
        beamBetaZero ℓ ρ₁ r₀ * (1 + ℓ ^ 2 / (4 * Real.sqrt (ρ₁ * r₀)) * μ₁) =
        (beamBetaZero ℓ ρ₁ r₀ * (1 / Real.sqrt (ρ₁ * r₀))) *
          (ℓ ^ 2 / 4 * μ₁ + 2 / ℓ * k_a + ℓ * k_v) := by ring
    rw [hEq, hprod]
    have : (ℓ ^ 2 / (2 * r₀)) * (ℓ ^ 2 / 4 * μ₁ + 2 / ℓ * k_a + ℓ * k_v) -
        (ℓ * k_a / r₀ + ℓ ^ 3 * k_v / (2 * r₀)) = ℓ ^ 4 * μ₁ / (8 * r₀) := by
      field_simp [hr₀.ne', hℓ.ne']; ring
    have : 0 ≤ ℓ ^ 4 * μ₁ / (8 * r₀) :=
      div_nonneg (mul_nonneg (pow_nonneg hℓ.le 4) hμ₁) (by positivity)
    linarith
  have hdamp_E := mul_le_mul_of_nonneg_left hIw_le_E
    (add_nonneg (div_nonneg (mul_nonneg hℓ.le hka) hr₀.le)
      (div_nonneg (mul_nonneg (pow_nonneg hℓ.le 3) hkv) (mul_pos zero_lt_two hr₀).le))
  have hdamp_Iw : (ℓ * k_a / r₀ + ℓ ^ 3 * k_v / (2 * r₀)) * (1 / 2 * Iw) =
      ℓ * k_a / (2 * r₀) * Iw + ℓ ^ 3 * k_v / (4 * r₀) * Iw := by ring
  linarith

end StateBounds

section TrajectoryBounds
variable {ℓ T ρ₀ ρ₁ r₀ μ₁ k_r k_d : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T)
  {ρ μ : Lp ℝ ∞ (volume.restrict (Ioo 0 ℓ))} {r : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2}
  {u : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 4) 2 (volume.restrict (Ioo 0 T))}
  {u_t : Lp (Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2) 2 (volume.restrict (Ioo 0 T))}

/-- **Trajectory-level two-sided energy bounds for `beamAuxFunctional`:** along any trajectory whose
displacement trace takes values in `Wkp.clampedSubmodule hℓ 2` on `[0, T]`, under
`0 < ρ₀ ≤ ρ(x) ≤ ρ₁`, `0 < r₀ ≤ r(x)`, `0 ≤ μ(x) ≤ μ₁` a.e. on `(0, ℓ)`, and
`k_r, k_d, k_a, k_v ≥ 0`, every `t ∈ [0, T]` satisfies `-β₀ * E(t) ≤ J(t) ≤ β₁ * E(t)`. -/
theorem beamAuxFunctional_bounds {k_a k_v : ℝ}
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))
    (hclamped : ∀ s : Icc 0 T, beamDispTrace hT u u_t s ∈ Wkp.clampedSubmodule hℓ 2)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -beamBetaZero ℓ ρ₁ r₀ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t ∧
      beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t ≤
        beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t := by
  rw [beamTotalEnergy_def, beamAuxFunctional_def, projIcc_of_mem hT.le ht]
  have hρ₁ : 0 < ρ₁ := pos_of_ae_restrict_Ioo hℓ hρ₀ hρ
  have hρ' : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁ :=
    hρ.mono fun _ hx ↦ ⟨hρ₀.le.trans hx.1, hx.2⟩
  exact ⟨neg_beamBetaZero_mul_beamStateEnergy_le_beamAuxState hℓ (hclamped ⟨t, ht⟩)
      (beamVelTrace hT u_t u_tt ⟨t, ht⟩) hρ₁ hρ' hr₀ hr (hμ.mono fun _ hx ↦ hx.1)
      hkr hkd hka hkv,
    beamAuxState_le_beamBetaOne_mul_beamStateEnergy hℓ (hclamped ⟨t, ht⟩)
      (beamVelTrace hT u_t u_tt ⟨t, ht⟩) hρ₁ hρ' hr₀ hr (le_of_ae_restrict_Ioo hℓ hμ)
      (hμ.mono fun _ hx ↦ hx.2) hkr hkd hka hkv⟩

/-- **Regular weak solution specialization of `beamAuxFunctional_bounds`:** any regular weak
solution `(u, u_t, u_tt)` satisfies `-β₀ * E(t) ≤ J(t) ≤ β₁ * E(t)` for all `t ∈ [0, T]`. -/
theorem beamAuxFunctional_bounds_of_isRegularWeakSolution {k_a k_v : ℝ}
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) (hka : 0 ≤ k_a) (hkv : 0 ≤ k_v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -beamBetaZero ℓ ρ₁ r₀ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t ∧
      beamAuxFunctional hℓ hT ρ μ k_a k_v u u_t u_tt t ≤
        beamBetaOne ℓ ρ₁ r₀ μ₁ k_a k_v * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t :=
  beamAuxFunctional_bounds hℓ hT u_tt
    (((isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d k_a k_v u₀ u₁ u u_t u_tt).mp hsol).2.2.2.1)
    hρ₀ hρ hr₀ hr hμ hkr hkd hka hkv ht

/-- **Sharpened trajectory-level cantilever bounds (`k_a = k_v = 0`):** along any trajectory whose
displacement trace takes values in `Wkp.clampedSubmodule hℓ 2` on `[0, T]`, under
`0 < ρ₀ ≤ ρ(x) ≤ ρ₁`, `0 < r₀ ≤ r(x)`, `0 ≤ μ(x) ≤ μ₁` a.e. on `(0, ℓ)`, and `k_r, k_d ≥ 0`,
every `t ∈ [0, T]` satisfies `-β₀ * E(t) ≤ J(t) ≤ β₁_cantilever * E(t)` for `k_a = k_v = 0`. -/
theorem beamAuxFunctional_bounds_cantilever
    (u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T)))
    (hclamped : ∀ s : Icc 0 T, beamDispTrace hT u u_t s ∈ Wkp.clampedSubmodule hℓ 2)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -beamBetaZero ℓ ρ₁ r₀ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamAuxFunctional hℓ hT ρ μ 0 0 u u_t u_tt t ∧
      beamAuxFunctional hℓ hT ρ μ 0 0 u u_t u_tt t ≤
        beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t := by
  rw [beamTotalEnergy_def, beamAuxFunctional_def, projIcc_of_mem hT.le ht]
  have hρ₁ : 0 < ρ₁ := pos_of_ae_restrict_Ioo hℓ hρ₀ hρ
  have hρ' : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ ρ x ∧ ρ x ≤ ρ₁ :=
    hρ.mono fun _ hx ↦ ⟨hρ₀.le.trans hx.1, hx.2⟩
  exact ⟨neg_beamBetaZero_mul_beamStateEnergy_le_beamAuxState hℓ (hclamped ⟨t, ht⟩)
      (beamVelTrace hT u_t u_tt ⟨t, ht⟩) hρ₁ hρ' hr₀ hr (hμ.mono fun _ hx ↦ hx.1)
      hkr hkd le_rfl le_rfl,
    beamAuxState_le_beamBetaOneCantilever_mul_beamStateEnergy hℓ (hclamped ⟨t, ht⟩)
      (beamVelTrace hT u_t u_tt ⟨t, ht⟩) hρ₁ hρ' hr₀ hr (le_of_ae_restrict_Ioo hℓ hμ)
      (hμ.mono fun _ hx ↦ hx.2) hkr hkd⟩

/-- **Regular weak solution specialization of `beamAuxFunctional_bounds_cantilever`:** any regular
weak solution with `k_a = k_v = 0` satisfies `-β₀ * E(t) ≤ J(t) ≤ β₁_cantilever * E(t)` on
`[0, T]`. -/
theorem beamAuxFunctional_bounds_cantilever_of_isRegularWeakSolution
    {u₀ : Wkp volume ⟨Ioo 0 ℓ, isOpen_Ioo⟩ 2 2} {u₁ : Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))}
    {u_tt : Lp (Lp ℝ 2 (volume.restrict (Ioo 0 ℓ))) 2 (volume.restrict (Ioo 0 T))}
    (hsol : IsRegularWeakSolution hℓ hT ρ μ r k_r k_d 0 0 u₀ u₁ u u_t u_tt)
    (hρ₀ : 0 < ρ₀) (hρ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), ρ₀ ≤ ρ x ∧ ρ x ≤ ρ₁)
    (hr₀ : 0 < r₀) (hr : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), r₀ ≤ Wkp.value 2 r x)
    (hμ : ∀ᵐ x ∂volume.restrict (Ioo 0 ℓ), 0 ≤ μ x ∧ μ x ≤ μ₁)
    (hkr : 0 ≤ k_r) (hkd : 0 ≤ k_d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -beamBetaZero ℓ ρ₁ r₀ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t ≤
        beamAuxFunctional hℓ hT ρ μ 0 0 u u_t u_tt t ∧
      beamAuxFunctional hℓ hT ρ μ 0 0 u u_t u_tt t ≤
        beamBetaOneCantilever ℓ ρ₁ r₀ μ₁ * beamTotalEnergy hℓ hT ρ r k_r k_d u u_t u_tt t :=
  beamAuxFunctional_bounds_cantilever hℓ hT u_tt
    (((isRegularWeakSolution_iff hℓ hT ρ μ r k_r k_d 0 0 u₀ u₁ u u_t u_tt).mp hsol).2.2.2.1)
    hρ₀ hρ hr₀ hr hμ hkr hkd ht

end TrajectoryBounds
end AuxEnergyBounds
end Papers.arxiv_2307_06170
end
