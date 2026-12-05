module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.LazyKernel
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.Probability.MarkovChain.FosterDrift
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Essential Tail, Large-Deviation, and Steady-State Lyapunov Lemmas

This module formalizes the foundational probability, large-deviation, and discrete-time
Markov-chain Lyapunov results shared across the single-server queue, join-the-shortest-queue, and
multi-server
queue analyses of Jhunjhunwala, Hurtado-Lange, and Maguluri (`arXiv:2306.10187v1`).

Specifically, we formalize:
1. Exponential tail probability bounds from moment-generating-function upper bounds of geometric
   or exponential type `1 / (1 - θ / lam)` via Chernoff optimization at
   `θ* = lam * (1 - 1 / (lam * x))`.
2. The pre-limit heavy-traffic decay rate `heavyTrafficRate ε = (1 / ε) * log (1 / (1 - ε))`,
   its two-sided enclosure in `(1, 1 / (1 - ε))`, heavy-traffic limit as `ε → 0⁺`, and logarithmic
   large-deviation sandwich limits as `x → ∞`.
3. Finite-time drift expectations, exact geometric drift recursions, uniform moment bounds,
   lazy-kernel total-variation ergodic transfer to the stationary distribution, and the
   steady-state Lyapunov expectation identity `∫ x, f x θ ∂π = (1 / γ θ) * ∫ x, β x θ ∂π` for
   countable-state irreducible positive-recurrent discrete-time Markov chains, together with its
   countable-subset `Fin d → ℝ` realization and an explicit infinite-state witness on `ℕ`.

## Main declarations

* MGF-to-tail bounds:
  `mul_measureReal_ge_le_mgf_sub_one_of_nonneg`,
  `measureReal_ge_le_exp_one_mul_of_mgf_le`,
  `measureReal_gt_le_exp_one_mul_of_mgf_le`,
  `measureReal_Ici_le_exp_one_mul_of_mgf_id_le`,
  `measureReal_Ioi_le_exp_one_mul_of_mgf_id_le`.
* Pre-limit heavy-traffic decay rate and large-deviation squeeze helpers:
  `heavyTrafficRate`, `heavyTrafficRate_def`, `heavyTrafficRate_eq_neg_div_log`,
  `one_lt_heavyTrafficRate`, `heavyTrafficRate_lt_inv_one_sub`, `mem_Ioo_heavyTrafficRate`,
  `heavyTrafficRate_pos`, `heavyTrafficRate_le_two`, `exp_neg_heavyTrafficRate_mul`,
  `tendsto_heavyTrafficRate_nhdsWithin_zero`,
  `tendsto_neg_inv_mul_log_of_exp_sandwich`,
  `tendsto_neg_inv_mul_log_of_const_exp_sandwich`.
* Steady-state Lyapunov drift theory for discrete-time Markov chains:
  `integrable_kernel_of_forall_integrable_pow_comp`,
  `integrable_of_drift_and_integrable_pow_comp`,
  `integral_pow_succ_comp_eq_of_drift`,
  `integral_pow_succ_comp_eq_geom_sum_of_drift`,
  `exists_integral_pow_comp_le_of_drift_bddAbove`,
  `tendsto_stdLazyKernel_pow_comp_measureReal_singleton`,
  `integrable_and_integral_le_of_forall_integral_pow_comp_le`,
  `integrable_and_integral_eq_of_invariant_drift_of_bdd`,
  `integrable_and_integral_eq_of_steadyState_lyapunov_of_bdd`,
  `integrable_and_integral_eq_of_steadyState_lyapunov`,
  `integrable_and_integral_eq_of_steadyState_lyapunov_finPi`,
  `exists_steadyState_lyapunov_witness`.

## Source correspondence

In `arXiv:2306.10187v1`:
* `SSQ.tex` and `essential_appendix.tex`:
  `mul_measureReal_ge_le_mgf_sub_one_of_nonneg`,
  `measureReal_ge_le_exp_one_mul_of_mgf_le`,
  `measureReal_gt_le_exp_one_mul_of_mgf_le`,
  `measureReal_Ici_le_exp_one_mul_of_mgf_id_le`,
  `measureReal_Ioi_le_exp_one_mul_of_mgf_id_le`.
* `JSQ_cont.tex`:
  `heavyTrafficRate`, `heavyTrafficRate_def`, `heavyTrafficRate_eq_neg_div_log`,
  `one_lt_heavyTrafficRate`, `heavyTrafficRate_lt_inv_one_sub`, `mem_Ioo_heavyTrafficRate`,
  `heavyTrafficRate_pos`, `heavyTrafficRate_le_two`, `exp_neg_heavyTrafficRate_mul`,
  `tendsto_heavyTrafficRate_nhdsWithin_zero`,
  `tendsto_neg_inv_mul_log_of_exp_sandwich`,
  `tendsto_neg_inv_mul_log_of_const_exp_sandwich`.
* `essential_appendix.tex`:
  `integrable_kernel_of_forall_integrable_pow_comp`,
  `integrable_of_drift_and_integrable_pow_comp`,
  `integral_pow_succ_comp_eq_of_drift`,
  `integral_pow_succ_comp_eq_geom_sum_of_drift`,
  `exists_integral_pow_comp_le_of_drift_bddAbove`,
  `tendsto_stdLazyKernel_pow_comp_measureReal_singleton`,
  `integrable_and_integral_le_of_forall_integral_pow_comp_le`,
  `integrable_and_integral_eq_of_invariant_drift_of_bdd`,
  `integrable_and_integral_eq_of_steadyState_lyapunov_of_bdd`,
  `integrable_and_integral_eq_of_steadyState_lyapunov`,
  `integrable_and_integral_eq_of_steadyState_lyapunov_finPi`,
  `exists_steadyState_lyapunov_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

/-! ### 1. Exponential tail bounds from MGF upper bounds -/

section MgfTailBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sharpened exponential Markov bound for an almost-everywhere nonnegative random variable `X`
under a probability measure `P`: for `θ > 0`,
`(exp (θ * x) - 1) * P.real {ω | x ≤ X ω} ≤ mgf X P θ - 1`. -/
theorem mul_measureReal_ge_le_mgf_sub_one_of_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_nonneg : 0 ≤ᵐ[P] X) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * X ω)) P) (x : ℝ) :
    (Real.exp (θ * x) - 1) * P.real {ω | x ≤ X ω} ≤ mgf X P θ - 1 := by
  have hg_nn : 0 ≤ᵐ[P] fun ω ↦ Real.exp (θ * X ω) - 1 := by
    filter_upwards [hX_nonneg] with ω hω
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ.le hω))
  have hg_int : Integrable (fun ω ↦ Real.exp (θ * X ω) - 1) P :=
    hint.sub (integrable_const 1)
  have hset : {ω | Real.exp (θ * x) - 1 ≤ Real.exp (θ * X ω) - 1} = {ω | x ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_le_sub_iff_right, Real.exp_le_exp,
      mul_le_mul_iff_right₀ hθ]
  have hp1 : P.real Set.univ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (θ * x) - 1)
  rw [hset, integral_sub hint (integrable_const 1), integral_const, hp1,
    smul_eq_mul, one_mul] at hmarkov
  exact hmarkov

/-- **Non-strict exponential tail bound from an MGF bound of exponential type.** If `X` is almost
everywhere nonnegative under `P` and `mgf X P θ ≤ 1 / (1 - θ / lam)` with integrability for every
`θ ∈ (0, lam)` (`lam > 0`), then for every `x > 1 / lam`,
`P.real {ω | x ≤ X ω} ≤ exp 1 * lam * x * exp (-lam * x)`. -/
theorem measureReal_ge_le_exp_one_mul_of_mgf_le (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (hX_nonneg : 0 ≤ᵐ[P] X)
    (hmgf : ∀ θ ∈ Set.Ioo 0 lam,
      Integrable (fun ω ↦ Real.exp (θ * X ω)) P ∧ mgf X P θ ≤ 1 / (1 - θ / lam))
    {x : ℝ} (hx : 1 / lam < x) :
    P.real {ω | x ≤ X ω} ≤ Real.exp 1 * lam * x * Real.exp (-lam * x) := by
  have hx_pos : 0 < x := (one_div_pos.mpr hlam).trans hx
  have hlamx_gt_one : 1 < lam * x := by
    have h := (div_lt_iff₀ hlam).mp hx
    linarith
  have hlamx_pos : 0 < lam * x := zero_lt_one.trans hlamx_gt_one
  let θs : ℝ := lam * (1 - 1 / (lam * x))
  have hinv_lt_one : 1 / (lam * x) < 1 := (div_lt_one hlamx_pos).mpr hlamx_gt_one
  have hinv_pos : 0 < 1 / (lam * x) := one_div_pos.mpr hlamx_pos
  have hθs_mem : θs ∈ Set.Ioo 0 lam := by
    refine ⟨mul_pos hlam (sub_pos.mpr hinv_lt_one), ?_⟩
    calc θs = lam - lam * (1 / (lam * x)) := by ring
      _ < lam := sub_lt_self lam (mul_pos hlam hinv_pos)
  obtain ⟨hint, hbound⟩ := hmgf θs hθs_mem
  have hstep1 := mul_measureReal_ge_le_mgf_sub_one_of_nonneg P hX_nonneg hθs_mem.1 hint x
  have hp_le_one : P.real {ω | x ≤ X ω} ≤ 1 := measureReal_le_one
  have hchernoff : Real.exp (θs * x) * P.real {ω | x ≤ X ω} ≤ mgf X P θs := by
    linarith
  have hdenom : 1 / (1 - θs / lam) = lam * x := by
    have hne : lam ≠ 0 := hlam.ne'
    have hne_x : x ≠ 0 := hx_pos.ne'
    dsimp [θs]
    field_simp
    ring
  have hexp_arg : θs * x = lam * x - 1 := by
    have hne : lam ≠ 0 := hlam.ne'
    dsimp [θs]
    field_simp
  have hprod : Real.exp (lam * x - 1) * P.real {ω | x ≤ X ω} ≤ lam * x := by
    rw [← hexp_arg, ← hdenom]
    exact hchernoff.trans hbound
  have hmult := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (1 - lam * x)).le
  calc P.real {ω | x ≤ X ω}
      = Real.exp (1 - lam * x) * (Real.exp (lam * x - 1) * P.real {ω | x ≤ X ω}) := by
        rw [← mul_assoc, ← Real.exp_add, show (1 - lam * x) + (lam * x - 1) = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (1 - lam * x) * (lam * x) := hmult
    _ = Real.exp 1 * lam * x * Real.exp (-lam * x) := by
        rw [show (1 : ℝ) - lam * x = 1 + (-lam * x) by ring, Real.exp_add]
        ring

/-- **Strict exponential tail bound from an MGF bound of exponential type.** If `X` is almost
everywhere nonnegative under `P` and `mgf X P θ ≤ 1 / (1 - θ / lam)` with integrability for every
`θ ∈ (0, lam)` (`lam > 0`), then for every `x > 1 / lam`,
`P.real {ω | x < X ω} ≤ exp 1 * lam * x * exp (-lam * x)`. -/
theorem measureReal_gt_le_exp_one_mul_of_mgf_le (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (hX_nonneg : 0 ≤ᵐ[P] X)
    (hmgf : ∀ θ ∈ Set.Ioo 0 lam,
      Integrable (fun ω ↦ Real.exp (θ * X ω)) P ∧ mgf X P θ ≤ 1 / (1 - θ / lam))
    {x : ℝ} (hx : 1 / lam < x) :
    P.real {ω | x < X ω} ≤ Real.exp 1 * lam * x * Real.exp (-lam * x) :=
  (measureReal_mono (μ := P) (s₁ := {ω | x < X ω}) (s₂ := {ω | x ≤ X ω})
    (fun _ (hω : x < _) ↦ hω.le) (measure_ne_top P _)).trans
    (measureReal_ge_le_exp_one_mul_of_mgf_le P hlam hX_nonneg hmgf hx)

/-- Specialization of `measureReal_ge_le_exp_one_mul_of_mgf_le` to a probability measure `μ` on `ℝ`
supported almost everywhere on `[0, ∞)` for the closed upper ray `Set.Ici x`. -/
theorem measureReal_Ici_le_exp_one_mul_of_mgf_id_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (hnonneg : ∀ᵐ y ∂μ, 0 ≤ y)
    (hmgf : ∀ θ ∈ Set.Ioo 0 lam,
      Integrable (fun y ↦ Real.exp (θ * y)) μ ∧ mgf id μ θ ≤ 1 / (1 - θ / lam))
    {x : ℝ} (hx : 1 / lam < x) :
    μ.real (Set.Ici x) ≤ Real.exp 1 * lam * x * Real.exp (-lam * x) :=
  measureReal_ge_le_exp_one_mul_of_mgf_le μ hlam hnonneg hmgf hx

/-- Specialization of `measureReal_gt_le_exp_one_mul_of_mgf_le` to a probability measure `μ` on `ℝ`
supported almost everywhere on `[0, ∞)` for the open upper ray `Set.Ioi x`. -/
theorem measureReal_Ioi_le_exp_one_mul_of_mgf_id_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (hnonneg : ∀ᵐ y ∂μ, 0 ≤ y)
    (hmgf : ∀ θ ∈ Set.Ioo 0 lam,
      Integrable (fun y ↦ Real.exp (θ * y)) μ ∧ mgf id μ θ ≤ 1 / (1 - θ / lam))
    {x : ℝ} (hx : 1 / lam < x) :
    μ.real (Set.Ioi x) ≤ Real.exp 1 * lam * x * Real.exp (-lam * x) :=
  measureReal_gt_le_exp_one_mul_of_mgf_le μ hlam hnonneg hmgf hx

end MgfTailBound

/-! ### 2. Pre-limit heavy-traffic decay rate and large-deviation squeeze helpers -/

section HeavyTrafficRate

/-- The **pre-limit heavy-traffic exponential decay rate**
`θ(ε) = (1 / ε) * log (1 / (1 - ε))` for heavy-traffic slack parameter `ε ∈ (0, 1)`. -/
noncomputable def heavyTrafficRate (ε : ℝ) : ℝ :=
  (1 / ε) * Real.log (1 / (1 - ε))

/-- Definitional expansion of `heavyTrafficRate`. -/
theorem heavyTrafficRate_def (ε : ℝ) :
    heavyTrafficRate ε = (1 / ε) * Real.log (1 / (1 - ε)) := by rfl

/-- For `ε ∈ (0, 1)`, `heavyTrafficRate ε = -Real.log (1 - ε) / ε`. -/
theorem heavyTrafficRate_eq_neg_div_log {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    heavyTrafficRate ε = -Real.log (1 - ε) / ε := by
  rw [heavyTrafficRate_def, Real.log_div one_ne_zero (sub_pos.mpr hε.2).ne', Real.log_one]
  ring

/-- For `ε ∈ (0, 1)`, the pre-limit heavy-traffic decay rate strictly exceeds `1`. -/
theorem one_lt_heavyTrafficRate {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    1 < heavyTrafficRate ε := by
  rw [heavyTrafficRate_eq_neg_div_log hε, one_lt_div hε.1]
  have hexp : 1 - ε < Real.exp (-ε) := by
    have h := Real.add_one_lt_exp (neg_ne_zero.mpr hε.1.ne')
    linarith
  have hlog : Real.log (1 - ε) < -ε :=
    (Real.log_lt_iff_lt_exp (sub_pos.mpr hε.2)).mpr hexp
  linarith

/-- For `ε ∈ (0, 1)`, `heavyTrafficRate ε < 1 / (1 - ε)`. -/
theorem heavyTrafficRate_lt_inv_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    heavyTrafficRate ε < 1 / (1 - ε) := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have hz_pos : 0 < ε / (1 - ε) := div_pos hε.1 h1m
  have hexp : 1 / (1 - ε) < Real.exp (ε / (1 - ε)) := by
    have h := Real.add_one_lt_exp hz_pos.ne'
    have hid : ε / (1 - ε) + 1 = 1 / (1 - ε) := by
      have hne : 1 - ε ≠ 0 := h1m.ne'
      field_simp
      ring
    rwa [hid] at h
  have hlog : Real.log (1 / (1 - ε)) < ε / (1 - ε) :=
    (Real.log_lt_iff_lt_exp (one_div_pos.mpr h1m)).mpr hexp
  rw [heavyTrafficRate_def]
  calc (1 / ε) * Real.log (1 / (1 - ε))
      < (1 / ε) * (ε / (1 - ε)) := mul_lt_mul_of_pos_left hlog (one_div_pos.mpr hε.1)
    _ = 1 / (1 - ε) := by
        have hne : ε ≠ 0 := hε.1.ne'
        field_simp

/-- Two-sided sharp enclosure: for `ε ∈ (0, 1)`, `heavyTrafficRate ε ∈ Set.Ioo 1 (1 / (1 - ε))`. -/
theorem mem_Ioo_heavyTrafficRate {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    heavyTrafficRate ε ∈ Set.Ioo 1 (1 / (1 - ε)) :=
  ⟨one_lt_heavyTrafficRate hε, heavyTrafficRate_lt_inv_one_sub hε⟩

/-- For `ε ∈ (0, 1)`, `0 < heavyTrafficRate ε`. -/
theorem heavyTrafficRate_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    0 < heavyTrafficRate ε :=
  zero_lt_one.trans (one_lt_heavyTrafficRate hε)

/-- For `ε ∈ (0, 1 / 2]`, `heavyTrafficRate ε ≤ 2`. -/
theorem heavyTrafficRate_le_two {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    heavyTrafficRate ε ≤ 2 := by
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hlt := heavyTrafficRate_lt_inv_one_sub hε_oo
  have hle : 1 / (1 - ε) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [hε.2])]
    linarith [hε.2]
  exact (hlt.trans_le hle).le

/-- Exponential identity for `heavyTrafficRate`: for `ε ∈ (0, 1)` and `x : ℝ`,
`exp (-heavyTrafficRate ε * x) = (1 - ε) ^ (x / ε)`. -/
theorem exp_neg_heavyTrafficRate_mul {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (x : ℝ) :
    Real.exp (-heavyTrafficRate ε * x) = (1 - ε) ^ (x / ε) := by
  rw [heavyTrafficRate_eq_neg_div_log hε, Real.rpow_def_of_pos (sub_pos.mpr hε.2)]
  congr 1
  ring

/-- Heavy-traffic limit: as `ε → 0⁺`, `heavyTrafficRate ε → 1`. -/
theorem tendsto_heavyTrafficRate_nhdsWithin_zero :
    Tendsto heavyTrafficRate (𝓝[>] 0) (𝓝 1) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hlo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ heavyTrafficRate ε :=
    Filter.eventually_of_mem hmem fun ε hε ↦ (one_lt_heavyTrafficRate hε).le
  have hhi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), heavyTrafficRate ε ≤ 1 / (1 - ε) :=
    Filter.eventually_of_mem hmem fun ε hε ↦ (heavyTrafficRate_lt_inv_one_sub hε).le
  have hlim_hi : Tendsto (fun ε : ℝ ↦ 1 / (1 - ε)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / (1 - ε)) 0 := by
      fun_prop (disch := norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- **Large-deviation logarithmic limit from a polynomial-exponential sandwich.** If for all
`x > x₀`, `c₁ * exp (-θ * x) ≤ g x ≤ c₂ * x * exp (-θ * x)` with `c₁ > 0` and `c₂ > 0`, then
`-(1 / x) * log (g x) → θ` as `x → ∞`. -/
theorem tendsto_neg_inv_mul_log_of_exp_sandwich {g : ℝ → ℝ} {θ c₁ c₂ x₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x > x₀, c₁ * Real.exp (-θ * x) ≤ g x)
    (hhi : ∀ x > x₀, g x ≤ c₂ * x * Real.exp (-θ * x)) :
    Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log (g x)) atTop (𝓝 θ) := by
  have hev : ∀ᶠ x : ℝ in atTop, max x₀ 1 < x := Filter.eventually_gt_atTop (max x₀ 1)
  have hbound_lo : ∀ᶠ x : ℝ in atTop,
      θ - Real.log c₂ / x - Real.log x / x ≤ -(1 / x) * Real.log (g x) := by
    filter_upwards [hev] with x hx
    have hx₀ : x₀ < x := (le_max_left x₀ 1).trans_lt hx
    have hx₁ : 1 < x := (le_max_right x₀ 1).trans_lt hx
    have hx_pos : 0 < x := zero_lt_one.trans hx₁
    have hg_pos : 0 < g x :=
      (mul_pos hc₁ (Real.exp_pos (-θ * x))).trans_le (hlo x hx₀)
    have hlog_le : Real.log (g x) ≤ Real.log c₂ + Real.log x + (-θ * x) := by
      calc Real.log (g x)
          ≤ Real.log (c₂ * x * Real.exp (-θ * x)) := Real.log_le_log hg_pos (hhi x hx₀)
        _ = Real.log (c₂ * x) + Real.log (Real.exp (-θ * x)) :=
            Real.log_mul (mul_pos hc₂ hx_pos).ne' (Real.exp_pos _).ne'
        _ = Real.log c₂ + Real.log x + (-θ * x) := by
            rw [Real.log_mul hc₂.ne' hx_pos.ne', Real.log_exp]
    have hdiv := div_le_div_of_nonneg_right hlog_le hx_pos.le
    have hident : -((Real.log c₂ + Real.log x + -θ * x) / x) =
        θ - Real.log c₂ / x - Real.log x / x := by
      have hne : x ≠ 0 := hx_pos.ne'
      field_simp
      ring
    calc θ - Real.log c₂ / x - Real.log x / x
        = -((Real.log c₂ + Real.log x + -θ * x) / x) := hident.symm
      _ ≤ -(Real.log (g x) / x) := neg_le_neg hdiv
      _ = -(1 / x) * Real.log (g x) := by ring
  have hbound_hi : ∀ᶠ x : ℝ in atTop,
      -(1 / x) * Real.log (g x) ≤ θ - Real.log c₁ / x := by
    filter_upwards [hev] with x hx
    have hx₀ : x₀ < x := (le_max_left x₀ 1).trans_lt hx
    have hx_pos : 0 < x := zero_lt_one.trans ((le_max_right x₀ 1).trans_lt hx)
    have hlog_ge : Real.log c₁ + (-θ * x) ≤ Real.log (g x) := by
      calc Real.log c₁ + (-θ * x)
          = Real.log (c₁ * Real.exp (-θ * x)) := by
            rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Real.log (g x) :=
            Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) (hlo x hx₀)
    have hdiv := div_le_div_of_nonneg_right hlog_ge hx_pos.le
    have hident : -((Real.log c₁ + -θ * x) / x) = θ - Real.log c₁ / x := by
      have hne : x ≠ 0 := hx_pos.ne'
      field_simp
      ring
    calc -(1 / x) * Real.log (g x)
        = -(Real.log (g x) / x) := by ring
      _ ≤ -((Real.log c₁ + -θ * x) / x) := neg_le_neg hdiv
      _ = θ - Real.log c₁ / x := hident
  have hlogx : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim_lo : Tendsto (fun x : ℝ ↦ θ - Real.log c₂ / x - Real.log x / x) atTop (𝓝 θ) := by
    have hdiv2 : Tendsto (fun x : ℝ ↦ Real.log c₂ / x) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log c₂)).div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := θ)).sub hdiv2).sub hlogx
  have hlim_hi : Tendsto (fun x : ℝ ↦ θ - Real.log c₁ / x) atTop (𝓝 θ) := by
    have hdiv1 : Tendsto (fun x : ℝ ↦ Real.log c₁ / x) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := Real.log c₁)).div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := θ)).sub hdiv1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi hbound_lo hbound_hi

/-- **Large-deviation logarithmic limit from a constant-exponential sandwich.** If for all `x > x₀`,
`c₁ * exp (-θ * x) ≤ g x ≤ c₂ * exp (-θ * x)` with `c₁ > 0` and `c₂ > 0`, then
`-(1 / x) * log (g x) → θ` as `x → ∞`. -/
theorem tendsto_neg_inv_mul_log_of_const_exp_sandwich {g : ℝ → ℝ} {θ c₁ c₂ x₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlo : ∀ x > x₀, c₁ * Real.exp (-θ * x) ≤ g x)
    (hhi : ∀ x > x₀, g x ≤ c₂ * Real.exp (-θ * x)) :
    Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log (g x)) atTop (𝓝 θ) := by
  refine tendsto_neg_inv_mul_log_of_exp_sandwich (x₀ := max x₀ 1) hc₁ hc₂
    (fun x hx ↦ hlo x ((le_max_left x₀ 1).trans_lt hx)) (fun x hx ↦ ?_)
  have hx1 : 1 ≤ x := ((le_max_right x₀ 1).trans_lt hx).le
  refine (hhi x ((le_max_left x₀ 1).trans_lt hx)).trans ?_
  calc c₂ * Real.exp (-θ * x)
      = c₂ * 1 * Real.exp (-θ * x) := by ring
    _ ≤ c₂ * x * Real.exp (-θ * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 hc₂.le) (Real.exp_pos _).le

end HeavyTrafficRate

/-! ### 3. Steady-state Lyapunov drift lemma for discrete-time Markov chains -/

section DriftRecursion

variable {S : Type*} [MeasurableSpace S]

private lemma pow_succ_comp_eq (κ : Kernel S S) (ν : Measure S) (t : ℕ) :
    ((κ ^ (t + 1) : Kernel S S) ∘ₘ ν) = κ ∘ₘ ((κ ^ t : Kernel S S) ∘ₘ ν) := by
  rw [Nat.add_comm t 1, Kernel.pow_add, pow_one, Measure.comp_assoc]

/-- Under the one-step drift identity `(∫ y, g y ∂(κ x)) - g x = -γ * g x + b x` and finiteness of
`t`-step expectations of `g`, the auxiliary function `b` is automatically integrable under every
`((κ ^ t) ∘ₘ ν)`. -/
theorem integrable_of_drift_and_integrable_pow_comp (κ : Kernel S S)
    (ν : Measure S) {g b : S → ℝ} {γ : ℝ}
    (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hdrift : ∀ x : S, (∫ y, g y ∂(κ x)) - g x = -γ * g x + b x) (t : ℕ) :
    Integrable b ((κ ^ t : Kernel S S) ∘ₘ ν) := by
  let μt : Measure S := (κ ^ t : Kernel S S) ∘ₘ ν
  have hcomp : Integrable g ((κ ∘ₖ Kernel.const Unit μt) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, ← pow_succ_comp_eq]
    exact hg_int (t + 1)
  have hint_step : Integrable (fun x ↦ ∫ y, g y ∂(κ x)) μt := by
    simpa only [Kernel.const_apply] using hcomp.integral_comp
  have hb_eq : b = fun x ↦ (∫ y, g y ∂(κ x)) - (1 - γ) * g x := by
    ext x
    linarith [hdrift x]
  rw [hb_eq]
  exact hint_step.sub ((hg_int t).const_mul (1 - γ))

/-- **One-step finite-time drift expectation identity.** Under `(∫ y, g y ∂(κ x)) - g x =
-γ * g x + b x` and `t`-step integrability of `g`,
`∫ x, g x ∂((κ ^ (t + 1)) ∘ₘ ν) = (1 - γ) * ∫ x, g x ∂((κ ^ t) ∘ₘ ν) + ∫ x, b x ∂((κ ^ t) ∘ₘ ν)`. -/
theorem integral_pow_succ_comp_eq_of_drift (κ : Kernel S S)
    (ν : Measure S) {g b : S → ℝ} {γ : ℝ}
    (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hdrift : ∀ x : S, (∫ y, g y ∂(κ x)) - g x = -γ * g x + b x) (t : ℕ) :
    ∫ x, g x ∂((κ ^ (t + 1) : Kernel S S) ∘ₘ ν) =
      (1 - γ) * ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) +
        ∫ x, b x ∂((κ ^ t : Kernel S S) ∘ₘ ν) := by
  let μt : Measure S := (κ ^ t : Kernel S S) ∘ₘ ν
  have hcomp : Integrable g ((κ ∘ₖ Kernel.const Unit μt) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, ← pow_succ_comp_eq]
    exact hg_int (t + 1)
  have hstep_eq : ∫ x, g x ∂((κ ^ (t + 1) : Kernel S S) ∘ₘ ν) =
      ∫ x, (∫ y, g y ∂(κ x)) ∂μt := by
    rw [pow_succ_comp_eq, Measure.comp_eq_comp_const_apply]
    simpa only [Kernel.const_apply] using Kernel.integral_comp hcomp
  have hb_int : Integrable b μt :=
    integrable_of_drift_and_integrable_pow_comp κ ν hg_int hdrift t
  have hpt : (fun x : S ↦ ∫ y, g y ∂(κ x)) = fun x : S ↦ (1 - γ) * g x + b x := by
    ext x
    linarith [hdrift x]
  rw [hstep_eq, hpt, integral_add ((hg_int t).const_mul (1 - γ)) hb_int, integral_const_mul]

/-- **Exact finite-time geometric drift recursion.** Iterating `integral_pow_succ_comp_eq_of_drift`
yields `∫ x, g x ∂((κ ^ (t + 1)) ∘ₘ ν) = (1 - γ) ^ (t + 1) * ∫ x, g x ∂ν +
∑ i ∈ Finset.range (t + 1), (1 - γ) ^ i * ∫ x, b x ∂((κ ^ (t - i)) ∘ₘ ν)`. -/
theorem integral_pow_succ_comp_eq_geom_sum_of_drift (κ : Kernel S S)
    (ν : Measure S) {g b : S → ℝ} {γ : ℝ}
    (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hdrift : ∀ x : S, (∫ y, g y ∂(κ x)) - g x = -γ * g x + b x) (t : ℕ) :
    ∫ x, g x ∂((κ ^ (t + 1) : Kernel S S) ∘ₘ ν) =
      (1 - γ) ^ (t + 1) * ∫ x, g x ∂ν +
        ∑ i ∈ Finset.range (t + 1),
          (1 - γ) ^ i * ∫ x, b x ∂((κ ^ (t - i) : Kernel S S) ∘ₘ ν) := by
  induction t with
  | zero =>
    have h0 := integral_pow_succ_comp_eq_of_drift κ ν hg_int hdrift 0
    simp only [Nat.zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      Nat.sub_zero, Kernel.one_def, Measure.id_comp] at h0 ⊢
    exact h0
  | succ t ih =>
    rw [integral_pow_succ_comp_eq_of_drift κ ν hg_int hdrift (t + 1), ih,
      Finset.sum_range_succ' (f := fun i ↦
        (1 - γ) ^ i * ∫ x, b x ∂((κ ^ (t + 1 - i) : Kernel S S) ∘ₘ ν))]
    simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_add, Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range (t + 1),
        (1 - γ) * ((1 - γ) ^ x * ∫ y, b y ∂((κ ^ (t - x) : Kernel S S) ∘ₘ ν))) =
        ∑ x ∈ Finset.range (t + 1),
          (1 - γ) ^ (x + 1) * ∫ y, b y ∂((κ ^ (t - x) : Kernel S S) ∘ₘ ν) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hsum]
    ring

/-- **Uniform `t`-step Lyapunov expectation bound under positive drift `γ > 0` and uniformly
bounded `b`-expectations.** Splits into `1 ≤ γ` and `0 < γ < 1` without requiring convergence of
`t ↦ ∫ x, b x ∂((κ ^ t) ∘ₘ ν)`. -/
theorem exists_integral_pow_comp_le_of_drift_bddAbove (κ : Kernel S S)
    (ν : Measure S) {g b : S → ℝ} {γ : ℝ} (hγ : 0 < γ) (hg0 : ∀ x, 0 ≤ g x)
    (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hdrift : ∀ x : S, (∫ y, g y ∂(κ x)) - g x = -γ * g x + b x)
    {βBar : ℝ} (hβ : ∀ t : ℕ, ∫ x, b x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ βBar) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ B := by
  have ha0 : 0 ≤ ∫ x, g x ∂ν := integral_nonneg hg0
  let M : ℝ := max βBar 0
  have hM0 : 0 ≤ M := le_max_right βBar 0
  have hb_le (k : ℕ) : ∫ x, b x ∂((κ ^ k : Kernel S S) ∘ₘ ν) ≤ M :=
    (hβ k).trans (le_max_left βBar 0)
  by_cases hγ1 : 1 ≤ γ
  · refine ⟨max (∫ x, g x ∂ν) M, le_max_of_le_right hM0, fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp]
      exact le_max_left _ _
    | succ t =>
      rw [integral_pow_succ_comp_eq_of_drift κ ν hg_int hdrift t]
      have hat_nn : 0 ≤ ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) := integral_nonneg hg0
      have hneg : (1 - γ) * ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hat_nn
      exact (add_le_of_nonpos_left hneg).trans ((hb_le t).trans (le_max_right _ _))
  · push Not at hγ1
    have h1m_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    refine ⟨(∫ x, g x ∂ν) + M / γ, add_nonneg ha0 (div_nonneg hM0 hγ.le), fun t ↦ ?_⟩
    cases t with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp]
      exact le_add_of_nonneg_right (div_nonneg hM0 hγ.le)
    | succ t =>
      rw [integral_pow_succ_comp_eq_geom_sum_of_drift κ ν hg_int hdrift t]
      have hterm1 : (1 - γ) ^ (t + 1) * ∫ x, g x ∂ν ≤ ∫ x, g x ∂ν :=
        mul_le_of_le_one_left ha0 (pow_le_one₀ h1m_pos.le (by linarith))
      have hgeom : ∑ i ∈ Finset.range (t + 1), (1 - γ) ^ i ≤ 1 / γ := by
        rw [le_div_iff₀ hγ]
        have htel : (∑ i ∈ Finset.range (t + 1), (1 - γ) ^ i) * γ = 1 - (1 - γ) ^ (t + 1) := by
          have h := geom_sum_mul_neg (1 - γ) (t + 1)
          linarith
        rw [htel]
        linarith [pow_nonneg h1m_pos.le (t + 1)]
      have hterm2 : (∑ i ∈ Finset.range (t + 1),
          (1 - γ) ^ i * ∫ x, b x ∂((κ ^ (t - i) : Kernel S S) ∘ₘ ν)) ≤ M / γ := by
        calc ∑ i ∈ Finset.range (t + 1),
              (1 - γ) ^ i * ∫ x, b x ∂((κ ^ (t - i) : Kernel S S) ∘ₘ ν)
            ≤ ∑ i ∈ Finset.range (t + 1), (1 - γ) ^ i * M :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hb_le (t - i)) (pow_nonneg h1m_pos.le i)
          _ = (∑ i ∈ Finset.range (t + 1), (1 - γ) ^ i) * M := (Finset.sum_mul _ _ M).symm
          _ ≤ (1 / γ) * M := mul_le_mul_of_nonneg_right hgeom hM0
          _ = M / γ := by ring
      exact add_le_add hterm1 hterm2

end DriftRecursion

section LazySingletonConvergence

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Pointwise singleton convergence of the `n`-step distributions of the standard lazy kernel
`κ.stdLazyKernel` from any initial probability measure `ν` to the `κ`-invariant probability
measure `π`. -/
theorem tendsto_stdLazyKernel_pow_comp_measureReal_singleton (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (x : S) :
    Tendsto (fun n : ℕ ↦ (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)).real {x})
      atTop (𝓝 (π.real {x})) := by
  have htv : Tendsto (fun n : ℕ ↦ tvDist (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)) π)
      atTop (𝓝 0) :=
    hπ.stdLazyKernel.tendsto_tvDist_pow_comp (Kernel.isAperiodic_stdLazyKernel κ) ν
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htv
  rw [Real.norm_eq_abs]
  exact MeasureTheory.abs_measureReal_sub_le_tvDist (measurableSet_singleton x)

private lemma stdLazyKernel_pow_comp_real_singleton (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) (x : S) :
    (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)).real {x} =
      (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (((κ ^ k : Kernel S S) ∘ₘ ν)).real {x} := by
  have hset : (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)) {x} =
      (1 / 2 : ℝ≥0∞) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ≥0∞) * (((κ ^ k : Kernel S S) ∘ₘ ν)) {x} := by
    have hx := measurableSet_singleton x
    rw [Measure.bind_apply hx (κ.stdLazyKernel ^ n : Kernel S S).aemeasurable]
    simp_rw [Kernel.stdLazyKernel_pow_apply_set κ n _ {x}]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦
        ((κ ^ k : Kernel S S).measurable_coe hx).const_mul (n.choose k : ℝ≥0∞)),
      lintegral_finsetSum (Finset.range (n + 1))
        (fun k _ ↦ ((κ ^ k : Kernel S S).measurable_coe hx).const_mul (n.choose k : ℝ≥0∞))]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_const_mul _ ((κ ^ k : Kernel S S).measurable_coe hx),
      Measure.bind_apply hx (κ ^ k : Kernel S S).aemeasurable]
  rw [Measure.real_def, hset, ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf]
  congr 1
  rw [ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (measure_ne_top _ {x}))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def]

private lemma finset_sum_measureReal_singleton_mul_le_integral (μ : Measure S) [IsFiniteMeasure μ]
    {g : S → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) (F : Finset S) :
    ∑ x ∈ F, μ.real {x} * g x ≤ ∫ y, g y ∂μ := by
  have hind_int (x : S) : Integrable (({x} : Set S).indicator (fun _ ↦ g x)) μ :=
    (integrable_const (g x)).indicator (measurableSet_singleton x)
  have hsum_int : Integrable (fun y ↦ ∑ x ∈ F, ({x} : Set S).indicator (fun _ ↦ g x) y) μ :=
    integrable_finsetSum F fun x _ ↦ hind_int x
  have hpt (y : S) : ∑ x ∈ F, ({x} : Set S).indicator (fun _ ↦ g x) y ≤ g y := by
    by_cases hy : y ∈ F
    · rw [Finset.sum_eq_single y
        (fun x _ hxy ↦ Set.indicator_of_notMem (fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm) _)
        (fun hnot ↦ (hnot hy).elim),
        Set.indicator_of_mem (Set.mem_singleton y)]
    · rw [Finset.sum_eq_zero fun x hx ↦
        Set.indicator_of_notMem (fun h ↦ hy (by rwa [Set.mem_singleton_iff.mp h])) _]
      exact hg0 y
  calc ∑ x ∈ F, μ.real {x} * g x
      = ∑ x ∈ F, ∫ y, ({x} : Set S).indicator (fun _ ↦ g x) y ∂μ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [integral_indicator_const (g x) (measurableSet_singleton x), smul_eq_mul]
    _ = ∫ y, (∑ x ∈ F, ({x} : Set S).indicator (fun _ ↦ g x) y) ∂μ :=
        (integral_finsetSum F fun x _ ↦ hind_int x).symm
    _ ≤ ∫ y, g y ∂μ := integral_mono hsum_int hg hpt

end LazySingletonConvergence

section SteadyStateLyapunov

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Under counting-measure irreducibility and a probability initial law `ν`, finiteness of
`t`-step expectations `Integrable g ((κ ^ t) ∘ₘ ν)` for all `t : ℕ` forces `g` to be integrable
under every one-step transition measure `κ x` (`x : S`). -/
theorem integrable_kernel_of_forall_integrable_pow_comp (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (ν : Measure S) [IsProbabilityMeasure ν]
    {g : S → ℝ} (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν)) (x : S) :
    Integrable g (κ x) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, ν {x₀} ≠ 0 := by
    by_contra h
    have hzero : ν = 0 := Measure.ext_iff_singleton.mpr fun z ↦ by simpa using not_exists.mp h z
    have hone : ν Set.univ = 1 := measure_univ
    simp [hzero] at hone
  obtain ⟨t, ht⟩ := Kernel.exists_pos_pow_apply_singleton (κ := κ) x₀ x
  let μt : Measure S := (κ ^ t : Kernel S S) ∘ₘ ν
  have hμt_pos : 0 < μt {x} := by
    rw [show μt {x} = ∫⁻ z, (κ ^ t : Kernel S S) z {x} ∂ν from
      Measure.bind_apply (measurableSet_singleton x) (κ ^ t : Kernel S S).aemeasurable]
    rw [lintegral_countable']
    exact (ENNReal.mul_pos ht.ne' hx₀).trans_le
      (le_tsum (fun z ↦ (κ ^ t : Kernel S S) z {x} * ν {z}) x₀)
  have hle : μt {x} • κ x ≤ ((κ ^ (t + 1) : Kernel S S) ∘ₘ ν) :=
    Measure.le_iff.mpr fun A hA ↦ by
      rw [pow_succ_comp_eq, Measure.bind_apply hA κ.aemeasurable, lintegral_countable',
        smul_apply, smul_eq_mul, mul_comm]
      exact le_tsum (fun z ↦ κ z A * μt {z}) x
  have hsmul : Integrable g (μt {x} • κ x) := (hg_int (t + 1)).mono_measure hle
  have hinv_ne_top : (μt {x})⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hμt_pos.ne'
  have hcancel : (μt {x})⁻¹ • (μt {x} • κ x) = κ x := by
    rw [smul_smul, ENNReal.inv_mul_cancel hμt_pos.ne' (measure_ne_top μt {x}), one_smul]
  simpa only [hcancel] using hsmul.smul_measure hinv_ne_top

/-- **Lazy-kernel ergodic transfer of uniform `t`-step moment bounds.** If a nonnegative function
`g : S → ℝ` satisfies `∫ x, g x ∂((κ ^ t) ∘ₘ ν) ≤ B` for all `t : ℕ` on an irreducible Markov
chain with stationary probability measure `π`, then `Integrable g π` and `∫ x, g x ∂π ≤ B`. -/
theorem integrable_and_integral_le_of_forall_integral_pow_comp_le (κ : Kernel S S)
    [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] {g : S → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    {B : ℝ} (hB0 : 0 ≤ B) (hbdd : ∀ t : ℕ, ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ B) :
    Integrable g π ∧ ∫ x, g x ∂π ≤ B := by
  have hF_le (F : Finset S) : ∑ x ∈ F, π.real {x} * g x ≤ B := by
    have hlim : Tendsto (fun n : ℕ ↦ ∑ x ∈ F,
        (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)).real {x} * g x)
        atTop (𝓝 (∑ x ∈ F, π.real {x} * g x)) :=
      tendsto_finsetSum F fun x _ ↦
        (tendsto_stdLazyKernel_pow_comp_measureReal_singleton κ hπ ν x).mul_const (g x)
    refine le_of_tendsto' hlim fun n ↦ ?_
    have hexp : ∑ x ∈ F, (((κ.stdLazyKernel ^ n : Kernel S S) ∘ₘ ν)).real {x} * g x =
        (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (∑ x ∈ F, (((κ ^ k : Kernel S S) ∘ₘ ν)).real {x} * g x) := by
      simp_rw [stdLazyKernel_pow_comp_real_singleton κ ν n, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hexp]
    have hsum_le : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∑ x ∈ F, (((κ ^ k : Kernel S S) ∘ₘ ν)).real {x} * g x) ≤
        (2 : ℝ) ^ n * B := by
      calc ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (∑ x ∈ F, (((κ ^ k : Kernel S S) ∘ₘ ν)).real {x} * g x)
          ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * B :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              ((finset_sum_measureReal_singleton_mul_le_integral _ hg0 (hg_int k) F).trans (hbdd k))
              (Nat.cast_nonneg _)
        _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) * B := (Finset.sum_mul _ _ B).symm
        _ = (2 : ℝ) ^ n * B := by
            have hchoose : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
              exact_mod_cast Nat.sum_range_choose n
            rw [hchoose]
    calc (1 / 2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (∑ x ∈ F, (((κ ^ k : Kernel S S) ∘ₘ ν)).real {x} * g x)
        ≤ (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * B) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 / 2 : ℝ) * 2) ^ n * B := by rw [← mul_assoc, ← mul_pow]
      _ = B := by norm_num
  have hlint : ∫⁻ x, ENNReal.ofReal (g x) ∂π ≤ ENNReal.ofReal B := by
    rw [lintegral_countable', tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have hterm (x : S) : ENNReal.ofReal (g x) * π {x} = ENNReal.ofReal (π.real {x} * g x) := by
      rw [mul_comm, Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top π {x})]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun x ↦ π.real {x} * g x)
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x))]
    exact ENNReal.ofReal_le_ofReal (hF_le F)
  have hg_int_π : Integrable g π := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    have henorm : ∫⁻ x, ‖g x‖ₑ ∂π = ∫⁻ x, ENNReal.ofReal (g x) ∂π :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg0 x)]
    rw [hasFiniteIntegral_def, henorm]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_int_π, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
    Measurable.of_discrete.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal hB0)

/-- **Single-parameter steady-state Lyapunov identity.** Under an invariant probability measure `π`
on an irreducible countable Markov chain `κ`, if `g ≥ 0` has finite `t`-step expectations from `ν`,
satisfies `(∫ y, g y ∂(κ x)) - g x = -γ * g x + b x`, and either `0 < γ` with
`t ↦ ∫ x, b x ∂((κ^t)∘ₘν)` uniformly bounded above or `γ ≠ 0` with
`t ↦ ∫ x, g x ∂((κ^t)∘ₘν)` uniformly bounded above, then `Integrable g π`, `Integrable b π`, and
`∫ x, g x ∂π = (1 / γ) * ∫ x, b x ∂π`. -/
theorem integrable_and_integral_eq_of_invariant_drift_of_bdd (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] {g b : S → ℝ} {γ : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg_int : ∀ t : ℕ, Integrable g ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hdrift : ∀ x : S, (∫ y, g y ∂(κ x)) - g x = -γ * g x + b x)
    (hbdd : (0 < γ ∧ ∃ βBar : ℝ, ∀ t : ℕ, ∫ x, b x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ βBar) ∨
      (γ ≠ 0 ∧ ∃ B : ℝ, ∀ t : ℕ, ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ B)) :
    Integrable g π ∧ Integrable b π ∧ ∫ x, g x ∂π = (1 / γ) * ∫ x, b x ∂π := by
  have hne : γ ≠ 0 := hbdd.elim (fun h ↦ h.1.ne') And.left
  obtain ⟨B, hB0, hB_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, ∫ x, g x ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ B := by
    rcases hbdd with ⟨hγ, βBar, hβ⟩ | ⟨_, B, hB⟩
    · exact exists_integral_pow_comp_le_of_drift_bddAbove κ ν hγ hg0 hg_int hdrift hβ
    · exact ⟨max B 0, le_max_right B 0, fun t ↦ (hB t).trans (le_max_left B 0)⟩
  obtain ⟨hg_π, -⟩ :=
    integrable_and_integral_le_of_forall_integral_pow_comp_le κ hπ ν hg0 hg_int hB0 hB_le
  have hcomp_π : Integrable g ((κ ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hπ.def]
  have hstep_π : Integrable (fun x ↦ ∫ y, g y ∂(κ x)) π := by
    simpa only [Kernel.const_apply] using hcomp_π.integral_comp
  have hb_eq : b = fun x ↦ ((∫ y, g y ∂(κ x)) - g x) + γ * g x := by
    ext x
    linarith [hdrift x]
  have hdiff_π : Integrable (fun x ↦ (∫ y, g y ∂(κ x)) - g x) π := hstep_π.sub hg_π
  have hb_π : Integrable b π := by
    rw [hb_eq]
    exact hdiff_π.add (hg_π.const_mul γ)
  have hzero := Kernel.integral_sub_eq_zero_of_invariant κ hπ hg_π
  have hb_int_eq : ∫ x, b x ∂π = γ * ∫ x, g x ∂π := by
    rw [hb_eq, integral_add hdiff_π (hg_π.const_mul γ), hzero, zero_add, integral_const_mul]
  refine ⟨hg_π, hb_π, ?_⟩
  rw [hb_int_eq]
  field_simp

/-- **Steady-state Lyapunov expectation identity under bounded drift or bounded expectations.**
For an irreducible countable Markov chain `κ` with stationary probability measure `π`, initial
probability law `ν`, nonnegative `f : S → ℝ → ℝ`, `θ₀ > 0`, and `θ₁ > 0` satisfying finite `t`-step
expectations for `θ < θ₀` and drift `(∫ y, f y θ ∂(κ x)) - f x θ = -γ θ * f x θ + β x θ` for
`θ < θ₁` under either `0 < γ θ` with a uniform upper bound on `∫ x, β x θ ∂((κ^t)∘ₘν)` or
`γ θ ≠ 0` with a uniform upper bound on `∫ x, f x θ ∂((κ^t)∘ₘν)`, every state is positive recurrent
and for all `θ < min θ₀ θ₁`:
`Integrable (fun x ↦ f x θ) π`, `Integrable (fun x ↦ β x θ) π`, and
`∫ x, f x θ ∂π = (1 / γ θ) * ∫ x, β x θ ∂π`. -/
theorem integrable_and_integral_eq_of_steadyState_lyapunov_of_bdd (κ : Kernel S S)
    [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν]
    {f β : S → ℝ → ℝ} {γ : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (hf_nonneg : ∀ x θ, 0 ≤ f x θ)
    (hC1 : ∀ θ < θ₀, ∀ t : ℕ, Integrable (fun x ↦ f x θ) ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hC2 : ∀ θ < θ₁, (∀ x : S, (∫ y, f y θ ∂(κ x)) - f x θ = -γ θ * f x θ + β x θ) ∧
      ((0 < γ θ ∧ ∃ βBar : ℝ, ∀ t : ℕ, ∫ x, β x θ ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ βBar) ∨
        (γ θ ≠ 0 ∧ ∃ b : ℝ, ∀ t : ℕ, ∫ x, f x θ ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ b))) :
    (0 < min θ₀ θ₁) ∧ (∀ x : S, κ.IsPositiveRecurrent x) ∧
      ∀ θ < min θ₀ θ₁, Integrable (fun x ↦ f x θ) π ∧ Integrable (fun x ↦ β x θ) π ∧
        ∫ x, f x θ ∂π = (1 / γ θ) * ∫ x, β x θ ∂π := by
  refine ⟨lt_min hθ₀ hθ₁, fun x ↦ hπ.isPositiveRecurrent_of_isIrreducible x, fun θ hθ ↦ ?_⟩
  obtain ⟨hθ_lt0, hθ_lt1⟩ := lt_min_iff.mp hθ
  obtain ⟨hdrift, hbr⟩ := hC2 θ hθ_lt1
  exact integrable_and_integral_eq_of_invariant_drift_of_bdd κ hπ ν (fun x ↦ hf_nonneg x θ)
    (hC1 θ hθ_lt0) hdrift hbr

/-- **Steady-state Lyapunov expectation identity.** On an irreducible countable Markov chain `κ`
with stationary probability measure `π`, under `0 < θ₀`, `0 < θ₁`, nonnegativity of `f`, condition
C1, and condition C2 (either Branch 1: `0 < γ θ`, strict upper bound `< βBar`, and convergence of
`t ↦ ∫ x, β x θ ∂((κ^t)∘ₘν)`; or Branch 2: `γ θ ≠ 0` and uniform upper bound `≤ b` on
`t ↦ ∫ x, f x θ ∂((κ^t)∘ₘν)`), every state is positive recurrent and for all `θ < min θ₀ θ₁`, both
`x ↦ f x θ` and `x ↦ β x θ` are `π`-integrable and satisfy
`∫ x, f x θ ∂π = (1 / γ θ) * ∫ x, β x θ ∂π`. -/
theorem integrable_and_integral_eq_of_steadyState_lyapunov (κ : Kernel S S)
    [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν]
    {f β : S → ℝ → ℝ} {γ : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (hf_nonneg : ∀ x θ, 0 ≤ f x θ)
    (hC1 : ∀ θ < θ₀, ∀ t : ℕ, Integrable (fun x ↦ f x θ) ((κ ^ t : Kernel S S) ∘ₘ ν))
    (hC2 : ∀ θ < θ₁,
      (∀ x : S, (∫ y, f y θ ∂(κ x)) - f x θ = -γ θ * f x θ + β x θ) ∧
      ((0 < γ θ ∧ (∃ βBar : ℝ, ∀ t : ℕ, ∫ x, β x θ ∂((κ ^ t : Kernel S S) ∘ₘ ν) < βBar) ∧
          ∃ L : ℝ, Tendsto (fun t : ℕ ↦ ∫ x, β x θ ∂((κ ^ t : Kernel S S) ∘ₘ ν)) atTop (𝓝 L)) ∨
        (γ θ ≠ 0 ∧ ∃ b : ℝ, ∀ t : ℕ, ∫ x, f x θ ∂((κ ^ t : Kernel S S) ∘ₘ ν) ≤ b))) :
    (∀ x : S, κ.IsPositiveRecurrent x) ∧
      ∀ θ < min θ₀ θ₁, Integrable (fun x ↦ f x θ) π ∧ Integrable (fun x ↦ β x θ) π ∧
        ∫ x, f x θ ∂π = (1 / γ θ) * ∫ x, β x θ ∂π := by
  have hfull := integrable_and_integral_eq_of_steadyState_lyapunov_of_bdd κ hπ ν hθ₀ hθ₁
    hf_nonneg hC1 fun θ hθ1 ↦ by
      obtain ⟨hdrift, ⟨hγ, ⟨βBar, hβ⟩, -⟩ | ⟨hγ_ne, hb⟩⟩ := hC2 θ hθ1
      · exact ⟨hdrift, Or.inl ⟨hγ, βBar, fun t ↦ (hβ t).le⟩⟩
      · exact ⟨hdrift, Or.inr ⟨hγ_ne, hb⟩⟩
  exact hfull.2

end SteadyStateLyapunov

/-! ### 4. `Fin d → ℝ` Markov-chain realization and infinite-state non-vacuity witness -/

section EuclideanRealizationAndWitness

/-- **Steady-state Lyapunov expectation identity for a discrete-time Markov chain in `Fin d → ℝ`.**
Given a Markov chain `Y : ℕ → Ω → A` realized on `(Ω, P)` via an irreducible transition kernel
`κ : Kernel A A` on a countable state-space subset `A : Set (Fin d → ℝ)`, stationary probability
law `π : Measure A` (`κ.Invariant π`), steady-state random vector `X_inf : Ω → (Fin d → ℝ)` with
law `π.map Subtype.val`, and Lyapunov/auxiliary functions `f, β : (Fin d → ℝ) → ℝ → ℝ` satisfying
conditions C1 and C2, every state in `A` is positive recurrent and for all `θ < min θ₀ θ₁`,
`ω ↦ f (X_inf ω) θ` and `ω ↦ β (X_inf ω) θ` are `P`-integrable and satisfy
`∫ ω, f (X_inf ω) θ ∂P = (1 / γ θ) * ∫ ω, β (X_inf ω) θ ∂P`. -/
theorem integrable_and_integral_eq_of_steadyState_lyapunov_finPi
    {d : ℕ} {A : Set (Fin d → ℝ)} (hA : A.Countable)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (κ : Kernel A A) [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
    {π : Measure A} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (ν : Measure A) [IsProbabilityMeasure ν]
    {Y : ℕ → Ω → A} (hY : HasLaw (fun ω t ↦ Y t ω) (markovChainLaw ν κ) P)
    {X_inf : Ω → (Fin d → ℝ)} (hX_inf : HasLaw X_inf (π.map Subtype.val) P)
    {f β : (Fin d → ℝ) → ℝ → ℝ} (hf_meas : ∀ θ, Measurable (fun v ↦ f v θ))
    (hβ_meas : ∀ θ, Measurable (fun v ↦ β v θ))
    {γ : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (hf_nonneg : ∀ v θ, 0 ≤ f v θ)
    (hC1 : ∀ θ < θ₀, ∀ t : ℕ, Integrable (fun ω ↦ f ((Y t ω : A) : Fin d → ℝ) θ) P)
    (hC2 : ∀ θ < θ₁,
      (∀ a : A, (∫ b : A, f b.1 θ ∂(κ a)) - f a.1 θ = -γ θ * f a.1 θ + β a.1 θ) ∧
      ((0 < γ θ ∧ (∃ βBar : ℝ, ∀ t : ℕ, ∫ ω, β ((Y t ω : A) : Fin d → ℝ) θ ∂P < βBar) ∧
          ∃ L : ℝ, Tendsto (fun t : ℕ ↦ ∫ ω, β ((Y t ω : A) : Fin d → ℝ) θ ∂P) atTop (𝓝 L)) ∨
        (γ θ ≠ 0 ∧ ∃ b : ℝ, ∀ t : ℕ, ∫ ω, f ((Y t ω : A) : Fin d → ℝ) θ ∂P ≤ b))) :
    (∀ a : A, κ.IsPositiveRecurrent a) ∧
      ∀ θ < min θ₀ θ₁, Integrable (fun ω ↦ f (X_inf ω) θ) P ∧
        Integrable (fun ω ↦ β (X_inf ω) θ) P ∧
        ∫ ω, f (X_inf ω) θ ∂P = (1 / γ θ) * ∫ ω, β (X_inf ω) θ ∂P := by
  have : Countable A := hA.to_subtype
  have hYt_law (t : ℕ) : HasLaw (Y t) ((κ ^ t : Kernel A A) ∘ₘ ν) P :=
    hY.eval_markovChainLaw ν κ t
  have hint_transfer (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (t : ℕ) :
      Integrable (fun ω ↦ g (Y t ω).1) P ↔
        Integrable (fun a : A ↦ g a.1) ((κ ^ t : Kernel A A) ∘ₘ ν) := by
    rw [← (hYt_law t).map_eq]
    exact (integrable_map_measure (hg.comp measurable_subtype_coe).aestronglyMeasurable
      (hYt_law t).aemeasurable).symm
  have hval_transfer (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (t : ℕ) :
      ∫ ω, g (Y t ω).1 ∂P = ∫ a : A, g a.1 ∂((κ ^ t : Kernel A A) ∘ₘ ν) := by
    rw [← (hYt_law t).map_eq]
    exact (integral_map (hYt_law t).aemeasurable (f := fun a : A ↦ g a.1)
      (hg.comp measurable_subtype_coe).aestronglyMeasurable).symm
  have hmain := integrable_and_integral_eq_of_steadyState_lyapunov κ hπ ν hθ₀ hθ₁
    (f := fun a θ ↦ f a.1 θ) (β := fun a θ ↦ β a.1 θ)
    (fun a θ ↦ hf_nonneg a.1 θ)
    (fun θ hθ t ↦ (hint_transfer (fun v ↦ f v θ) (hf_meas θ) t).mp (hC1 θ hθ t))
    (fun θ hθ ↦ by
      obtain ⟨hdrift, hbr⟩ := hC2 θ hθ
      refine ⟨hdrift, ?_⟩
      simp_rw [← hval_transfer (fun v ↦ β v θ) (hβ_meas θ),
        ← hval_transfer (fun v ↦ f v θ) (hf_meas θ)]
      exact hbr)
  refine ⟨hmain.1, fun θ hθ ↦ ?_⟩
  obtain ⟨hf_π, hβ_π, heq_π⟩ := hmain.2 θ hθ
  have hmap_int (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
      (hg_π : Integrable (fun a : A ↦ g a.1) π) :
      Integrable (fun ω ↦ g (X_inf ω)) P ∧
        ∫ ω, g (X_inf ω) ∂P = ∫ a : A, g a.1 ∂π := by
    have hg_map : Integrable g (π.map Subtype.val) :=
      (integrable_map_measure hg.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr hg_π
    have hg_P : Integrable (fun ω ↦ g (X_inf ω)) P := by
      rw [← hX_inf.map_eq] at hg_map
      exact (integrable_map_measure hg.aestronglyMeasurable hX_inf.aemeasurable).mp hg_map
    have hint_eq : ∫ ω, g (X_inf ω) ∂P = ∫ a : A, g a.1 ∂π := by
      calc ∫ ω, g (X_inf ω) ∂P
          = ∫ v, g v ∂(P.map X_inf) :=
            (integral_map hX_inf.aemeasurable hg.aestronglyMeasurable).symm
        _ = ∫ v, g v ∂(π.map Subtype.val) := by rw [hX_inf.map_eq]
        _ = ∫ a : A, g a.1 ∂π :=
            integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable
    exact ⟨hg_P, hint_eq⟩
  obtain ⟨hf_P, hf_eq⟩ := hmap_int (fun v ↦ f v θ) (hf_meas θ) hf_π
  obtain ⟨hβ_P, hβ_eq⟩ := hmap_int (fun v ↦ β v θ) (hβ_meas θ) hβ_π
  exact ⟨hf_P, hβ_P, by rw [hf_eq, hβ_eq, heq_π]⟩

private noncomputable def geomResetKernel : Kernel ℕ ℕ where
  toFun n := (1 / 2 : ℝ≥0∞) • Measure.dirac (n + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 0
  measurable' := measurable_of_countable _

private instance : IsMarkovKernel geomResetKernel :=
  ⟨fun n ↦ ⟨by
    simp only [geomResetKernel, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two⟩⟩

private lemma geomResetKernel_apply_zero (x : ℕ) : geomResetKernel x {0} = 1 / 2 := by
  rw [geomResetKernel, Kernel.coe_mk, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton (0 : ℕ)),
    Measure.dirac_apply' (x + 1) (measurableSet_singleton 0),
    Set.indicator_of_notMem (show x + 1 ∉ ({0} : Set ℕ) by simp),
    mul_zero, zero_add, mul_one]

private lemma geomResetKernel_apply_succ (x m : ℕ) :
    geomResetKernel x {m + 1} = if x = m then 1 / 2 else 0 := by
  rw [geomResetKernel, Kernel.coe_mk, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' 0 (measurableSet_singleton (m + 1)),
    Set.indicator_of_notMem (show (0 : ℕ) ∉ ({m + 1} : Set ℕ) by simp), mul_zero, add_zero,
    Measure.dirac_apply' (x + 1) (measurableSet_singleton (m + 1))]
  split_ifs with hxm
  · subst hxm
    rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (by simpa using hxm), mul_zero]

private lemma isIrreducible_geomResetKernel : geomResetKernel.IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hto0 (a : ℕ) : geomResetKernel.Reaches a 0 := Kernel.reaches_of_pos <| by
    rw [geomResetKernel_apply_zero]
    norm_num
  have hstep (k : ℕ) : geomResetKernel.Reaches k (k + 1) := Kernel.reaches_of_pos <| by
    rw [geomResetKernel_apply_succ, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    norm_num
  have hfrom0 (b : ℕ) : geomResetKernel.Reaches 0 b := by
    induction b with
    | zero => exact Kernel.Reaches.refl 0
    | succ k ih => exact ih.trans (hstep k)
  exact fun a b ↦ (hto0 a).trans (hfrom0 b)

private noncomputable def geomStationaryMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n

private lemma geomStationaryMeasure_singleton (n : ℕ) :
    geomStationaryMeasure {n} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [geomStationaryMeasure, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hmn
    simp [Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hmn]

private lemma tsum_geomStationaryMeasure_singleton :
    ∑' n : ℕ, geomStationaryMeasure {n} = 1 := by
  simp_rw [geomStationaryMeasure_singleton, _root_.pow_succ, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private instance : IsProbabilityMeasure geomStationaryMeasure :=
  ⟨by
    have h := Measure.tsum_indicator_apply_singleton geomStationaryMeasure Set.univ
      MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [← h, tsum_geomStationaryMeasure_singleton]⟩

private lemma invariant_geomResetKernel : geomResetKernel.Invariant geomStationaryMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  cases y with
  | zero =>
    simp_rw [geomResetKernel_apply_zero, ENNReal.tsum_mul_right,
      tsum_geomStationaryMeasure_singleton, one_mul, geomStationaryMeasure_singleton,
      zero_add, pow_one]
  | succ m =>
    simp_rw [geomResetKernel_apply_succ]
    rw [tsum_eq_single m]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, geomStationaryMeasure_singleton,
        geomStationaryMeasure_singleton, _root_.pow_succ (1 / 2 : ℝ≥0∞) (m + 1)]
    · intro x hxm
      rw [ite_eq_right_iff.mpr fun h ↦ (hxm h).elim, mul_zero]

/-- **Intended-domain infinite-state non-vacuity witness on `ℕ`.** Exhibits an irreducible Markov
kernel `κ` on `ℕ`, distinct initial and stationary probability measures `ν ≠ π`, unbounded
exponential MGF Lyapunov function `f n θ = exp (θ * n)`, and `θ₀ = θ₁ = log 2 > 0` satisfying
every hypothesis of `integrable_and_integral_eq_of_steadyState_lyapunov` via Branch 1 and yielding
the exact steady-state MGF `∫ n, exp (θ * n) ∂π = 1 / (2 - exp θ)` for all `θ < log 2`. -/
theorem exists_steadyState_lyapunov_witness :
    ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (π ν : Measure ℕ) (_ : IsProbabilityMeasure π) (_ : IsProbabilityMeasure ν),
      ν ≠ π ∧ κ.Invariant π ∧ (∀ n : ℕ, κ.IsPositiveRecurrent n) ∧
      let f : ℕ → ℝ → ℝ := fun n θ ↦ Real.exp (θ * (n : ℝ))
      let β : ℕ → ℝ → ℝ := fun _ _ ↦ 1 / 2
      let γ : ℝ → ℝ := fun θ ↦ 1 - (1 / 2) * Real.exp θ
      (∀ θ < Real.log 2, ∀ t : ℕ, Integrable (fun n ↦ f n θ) ((κ ^ t : Kernel ℕ ℕ) ∘ₘ ν)) ∧
      (∀ θ < Real.log 2, 0 < γ θ ∧
        (∀ n : ℕ, (∫ m, f m θ ∂(κ n)) - f n θ = -γ θ * f n θ + β n θ) ∧
        (∃ βBar : ℝ, ∀ t : ℕ, ∫ n, β n θ ∂((κ ^ t : Kernel ℕ ℕ) ∘ₘ ν) < βBar) ∧
        (∃ L : ℝ, Tendsto (fun t : ℕ ↦ ∫ n, β n θ ∂((κ ^ t : Kernel ℕ ℕ) ∘ₘ ν)) atTop (𝓝 L)) ∧
        Integrable (fun n ↦ f n θ) π ∧
        ∫ n, f n θ ∂π = 1 / (2 - Real.exp θ)) := by
  have hirr : geomResetKernel.IsIrreducible Measure.count := isIrreducible_geomResetKernel
  let f : ℕ → ℝ → ℝ := fun n θ ↦ Real.exp (θ * (n : ℝ))
  let β : ℕ → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let γ : ℝ → ℝ := fun θ ↦ 1 - (1 / 2) * Real.exp θ
  let ν : Measure ℕ := Measure.dirac 0
  have hne : ν ≠ geomStationaryMeasure := by
    intro heq
    have h0 : (ν {0}).toReal = (geomStationaryMeasure {0}).toReal :=
      congrArg (fun μ : Measure ℕ ↦ (μ {0}).toReal) heq
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0), geomStationaryMeasure_singleton,
      zero_add, pow_one, ENNReal.toReal_one] at h0
    norm_num at h0
  have hstep_int (θ : ℝ) (n : ℕ) :
      ∫ m, f m θ ∂(geomResetKernel n) = (1 / 2) * Real.exp θ * f n θ + 1 / 2 := by
    have hd1 : Integrable (fun m ↦ f m θ) ((1 / 2 : ℝ≥0∞) • Measure.dirac (n + 1)) :=
      (integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp [f])).smul_measure
        (by norm_num)
    have hd2 : Integrable (fun m ↦ f m θ) ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp [f])).smul_measure
        (by norm_num)
    simp only [geomResetKernel, Kernel.coe_mk]
    rw [integral_add_measure hd1 hd2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [hhalf]
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, Real.exp_zero, mul_add,
      mul_one, Real.exp_add]
    ring
  have hC1_all (θ : ℝ) (t : ℕ) :
      Integrable (fun n ↦ f n θ) ((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν) := by
    induction t with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp]
      exact integrable_dirac' Measurable.of_discrete.stronglyMeasurable (by simp [f])
    | succ t ih =>
      rw [pow_succ_comp_eq]
      let μt := (geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν
      have hlint : ∫⁻ m, ‖f m θ‖ₑ ∂(geomResetKernel ∘ₘ μt) < ∞ := by
        rw [Measure.lintegral_bind geomResetKernel.measurable.aemeasurable
          Measurable.of_discrete.eNorm.aemeasurable]
        simp_rw [geomResetKernel, Kernel.coe_mk, lintegral_add_measure, lintegral_smul_measure,
          lintegral_dirac, smul_eq_mul]
        have hpt (n : ℕ) : (1 / 2 : ℝ≥0∞) * ‖f (n + 1) θ‖ₑ + (1 / 2 : ℝ≥0∞) * ‖f 0 θ‖ₑ =
            ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp θ)) * ‖f n θ‖ₑ + (1 / 2 : ℝ≥0∞) := by
          have hn1 : ‖f (n + 1) θ‖ₑ = ENNReal.ofReal (Real.exp θ) * ‖f n θ‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            simp only [Nat.cast_add, Nat.cast_one]
            rw [show θ * ((n : ℝ) + 1) = θ + θ * (n : ℝ) by ring, Real.exp_add,
              ENNReal.ofReal_mul (Real.exp_pos θ).le]
          have h0_enorm : ‖f 0 θ‖ₑ = 1 := by
            simp [f]
          rw [hn1, h0_enorm, mul_one, mul_assoc]
        simp_rw [hpt]
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ Measurable.of_discrete.eNorm,
          MeasureTheory.lintegral_const]
        exact ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
              ih.hasFiniteIntegral,
            ENNReal.mul_lt_top (by norm_num) (measure_lt_top μt Set.univ)⟩
      exact ⟨Measurable.of_discrete.aestronglyMeasurable, hlint⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_const (t : ℕ) :
      ∫ _ : ℕ, (1 / 2 : ℝ) ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν) = 1 / 2 := by
    simp
  have hβ_branch :
      (∃ βBar : ℝ, ∀ t : ℕ,
        ∫ _ : ℕ, (1 / 2 : ℝ) ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν) < βBar) ∧
      (∃ L : ℝ, Tendsto (fun t : ℕ ↦
        ∫ _ : ℕ, (1 / 2 : ℝ) ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν)) atTop (𝓝 L)) :=
    ⟨⟨1, fun t ↦ by rw [hβ_const t]; norm_num⟩,
      ⟨1 / 2, by simp_rw [hβ_const]; exact tendsto_const_nhds⟩⟩
  have hγ_pos_all (θ : ℝ) (hθ : θ < Real.log 2) : 0 < γ θ := by
    have hexp_lt : Real.exp θ < 2 :=
      (Real.exp_lt_exp.mpr hθ).trans_eq (Real.exp_log (by norm_num))
    dsimp [γ]; linarith
  have hC2_all (θ : ℝ) (hθ : θ < Real.log 2) :
      (∀ n : ℕ, (∫ m, f m θ ∂(geomResetKernel n)) - f n θ = -γ θ * f n θ + β n θ) ∧
      ((0 < γ θ ∧
          (∃ βBar : ℝ, ∀ t : ℕ, ∫ n, β n θ ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν) < βBar) ∧
          ∃ L : ℝ, Tendsto (fun t : ℕ ↦ ∫ n, β n θ ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν))
            atTop (𝓝 L)) ∨
        (γ θ ≠ 0 ∧
          ∃ b : ℝ, ∀ t : ℕ, ∫ n, f n θ ∂((geomResetKernel ^ t : Kernel ℕ ℕ) ∘ₘ ν) ≤ b)) := by
    have hdrift (n : ℕ) :
        (∫ m, f m θ ∂(geomResetKernel n)) - f n θ = -γ θ * f n θ + β n θ := by
      rw [hstep_int]
      dsimp [γ, β]
      ring
    exact ⟨hdrift, Or.inl ⟨hγ_pos_all θ hθ, hβ_branch⟩⟩
  have hlyap := integrable_and_integral_eq_of_steadyState_lyapunov geomResetKernel
    invariant_geomResetKernel ν hlog2 hlog2 (fun n θ ↦ (Real.exp_pos _).le)
    (fun θ _ t ↦ hC1_all θ t) hC2_all
  refine ⟨geomResetKernel, inferInstance, hirr, geomStationaryMeasure, ν, inferInstance,
    inferInstance, hne, invariant_geomResetKernel, hlyap.1, fun θ _ t ↦ hC1_all θ t,
    fun θ hθ ↦ ?_⟩
  have hγ_pos := hγ_pos_all θ hθ
  obtain ⟨hdrift, -⟩ := hC2_all θ hθ
  have hθ_min : θ < min (Real.log 2) (Real.log 2) := by simpa using hθ
  obtain ⟨hf_π, -, heq⟩ := hlyap.2 θ hθ_min
  have hβ_π : ∫ n, β n θ ∂geomStationaryMeasure = 1 / 2 := by simp [β]
  have hclosed : (1 / γ θ) * (1 / 2) = 1 / (2 - Real.exp θ) := by
    have hne_γ : γ θ ≠ 0 := hγ_pos.ne'
    have hne_2 : 2 - Real.exp θ ≠ 0 := by dsimp [γ] at hγ_pos; linarith
    dsimp [γ]
    field_simp
  refine ⟨hγ_pos, hdrift, hβ_branch.1, hβ_branch.2, hf_π, ?_⟩
  rw [heq, hβ_π, hclosed]

end EuclideanRealizationAndWitness

end Papers.arxiv_2306_10187
