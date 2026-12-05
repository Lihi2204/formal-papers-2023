/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00307.CoupledOscillators

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Moment

/-!
# Error Quantification, Long-Time Behaviour, and Random Initial Data for Coupled Oscillators

Continuation of `Papers.arxiv_2304_00307.CoupledOscillators` formalizing Theorem 4.1 `(i)`–`(iii)`
and the random-initial-data remark from Section 4.3 of Colangeli, Duong, and Muntean
(`error.tex`, `arXiv:2304.00307`): uniform-in-`k > 0` `O(k)` bound,
common exponential convergence at rate `a`, exponential closeness of the original and reduced
marginals, and extensions to finite-second-moment joint initial laws on `ℝ × ℝ`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2304_00307

/-! ### 3. Theorem 4.1 `(i)`–`(iii)` and Random Initial Data Extensions -/

section ErrorQuantificationAndLongTime

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma mul_exp_le_inv_abs_mul_e {a : ℝ} (ha : a < 0) (t : ℝ) :
    t * Real.exp (a * t) ≤ (|a| * Real.exp 1)⁻¹ := by
  have habs : |a| = -a := abs_of_neg ha
  have hle : |a| * t ≤ Real.exp (|a| * t - 1) := by linarith [Real.add_one_le_exp (|a| * t - 1)]
  have hexp_pos : 0 < Real.exp (a * t) := Real.exp_pos _
  have hprod : (|a| * t) * Real.exp (a * t) ≤ (Real.exp 1)⁻¹ := calc
    (|a| * t) * Real.exp (a * t) ≤ Real.exp (|a| * t - 1) * Real.exp (a * t) :=
      mul_le_mul_of_nonneg_right hle hexp_pos.le
    _ = Real.exp (-1) := by rw [← Real.exp_add, habs]; congr 1; ring
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have habs_pos : 0 < |a| := abs_pos.mpr ha.ne
  rw [show t * Real.exp (a * t) = (|a| * t * Real.exp (a * t)) / |a| by
    field_simp [habs_pos.ne'], div_le_iff₀ habs_pos]
  exact hprod.trans_eq (by field_simp [habs_pos.ne', (Real.exp_pos 1).ne'])

private lemma symCoupledMean_sub_eq (a k x₁ x₂ t : ℝ) :
    symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁ =
      (1 / 2) * Real.exp (a * t) * (1 - Real.exp (-2 * k * t)) * (x₂ - x₁) := by
  rw [symCoupledMean₁_def]
  have hexp : Real.exp ((a - 2 * k) * t) = Real.exp (a * t) * Real.exp (-2 * k * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma symCoupledMean_sub_sq_le {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2 ≤
      ((x₂ - x₁) ^ 2 / (2 * |a| * Real.exp 1)) * k := by
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * k * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1m_le1 : 1 - Real.exp (-2 * k * t) ≤ 1 := by linarith [Real.exp_pos (-2 * k * t)]
  have h1m_lin : 1 - Real.exp (-2 * k * t) ≤ 2 * k * t := by
    simpa only [neg_mul] using one_sub_exp_neg_le (2 * k * t)
  have heat_le1 : Real.exp (a * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have habs_eq : |symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁| =
      (1 / 2) * Real.exp (a * t) * (1 - Real.exp (-2 * k * t)) * |x₂ - x₁| := by
    rw [symCoupledMean_sub_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg h1m_nn]
  have hb1 : |symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁| ≤
      k * (|a| * Real.exp 1)⁻¹ * |x₂ - x₁| := by
    rw [habs_eq]
    calc (1 / 2 : ℝ) * Real.exp (a * t) * (1 - Real.exp (-2 * k * t)) * |x₂ - x₁|
        ≤ (1 / 2 : ℝ) * Real.exp (a * t) * (2 * k * t) * |x₂ - x₁| := by gcongr
      _ = k * (t * Real.exp (a * t)) * |x₂ - x₁| := by ring
      _ ≤ k * (|a| * Real.exp 1)⁻¹ * |x₂ - x₁| := by gcongr; exact mul_exp_le_inv_abs_mul_e ha t
  have hb2 : |symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁| ≤ (1 / 2 : ℝ) * |x₂ - x₁| := by
    rw [habs_eq]
    calc (1 / 2 : ℝ) * Real.exp (a * t) * (1 - Real.exp (-2 * k * t)) * |x₂ - x₁|
        ≤ (1 / 2 : ℝ) * 1 * 1 * |x₂ - x₁| := by gcongr
      _ = (1 / 2 : ℝ) * |x₂ - x₁| := by ring
  calc (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2
      = |symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁| *
          |symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁| := by rw [← sq_abs, sq]
    _ ≤ (k * (|a| * Real.exp 1)⁻¹ * |x₂ - x₁|) * ((1 / 2 : ℝ) * |x₂ - x₁|) :=
        mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    _ = ((x₂ - x₁) ^ 2 / (2 * |a| * Real.exp 1)) * k := by rw [← sq_abs (x₂ - x₁)]; ring

private lemma symCoupledVar_sub_eq {a k : ℝ} (ha : a < 0) (hk : 0 < k) (t : ℝ) :
    symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)) =
      (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) * (1 - Real.exp (-4 * k * t)) := by
  rw [symCoupledVar₁₁_def, symCoupledInfVar₁₁_def]
  have hexp : Real.exp (2 * (a - 2 * k) * t) = Real.exp (2 * a * t) * Real.exp (-4 * k * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; field_simp [ha.ne, (by linarith : a - 2 * k ≠ 0), (by linarith : 2 * k - a ≠ 0)]; ring

private lemma abs_symCoupledVar_sub_le {a k : ℝ} (ha : a < 0) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t))| ≤
      (1 / (a ^ 2 * Real.exp 1)) * k := by
  have h2ka : 0 < 2 * k - a := by linarith
  have h1m_nn : 0 ≤ 1 - Real.exp (-4 * k * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1m_le : 1 - Real.exp (-4 * k * t) ≤ 4 * k * t := by
    simpa only [neg_mul] using one_sub_exp_neg_le (4 * k * t)
  rw [symCoupledVar_sub_eq ha hk t, abs_of_nonneg (by positivity)]
  have hexp_bound : t * Real.exp (2 * a * t) ≤ (2 * |a| * Real.exp 1)⁻¹ := by
    have hb := mul_exp_le_inv_abs_mul_e (a := 2 * a) (by linarith) t
    rwa [abs_mul, abs_of_pos two_pos] at hb
  have hden_le : (2 * k - a)⁻¹ ≤ |a|⁻¹ := by
    rw [abs_of_neg ha]; exact inv_anti₀ (by linarith) (by linarith)
  calc (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) * (1 - Real.exp (-4 * k * t))
      ≤ (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) * (4 * k * t) := by gcongr
    _ = 2 * k * (2 * k - a)⁻¹ * (t * Real.exp (2 * a * t)) := by field_simp [h2ka.ne']; ring
    _ ≤ 2 * k * |a|⁻¹ * (2 * |a| * Real.exp 1)⁻¹ := by gcongr
    _ = (1 / (a ^ 2 * Real.exp 1)) * k := by
        rw [← sq_abs a]; field_simp [abs_pos.mpr ha.ne, (Real.exp_pos 1).ne']

private lemma wassersteinEDist_sq_symCoupled_le_uniform {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ^ 2 ≤
      ((x₂ - x₁) ^ 2 / (2 * |a| * Real.exp 1) + 1 / (a ^ 2 * Real.exp 1)) * k := by
  rw [symCoupledMarginalLaw_eq_gaussianReal ha hk x₁ x₂ ht,
    reducedCoupledOUKernel_eq_gaussianReal ha hk x₁ ht]
  refine (wassersteinEDist_two_gaussianReal_toReal_sq_le_abs _ _ _ _).trans ?_
  change (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2 +
      |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t))| ≤ _
  linarith [symCoupledMean_sub_sq_le ha hk x₁ x₂ ht, abs_symCoupledVar_sub_le ha hk ht]

/-- **Uniform-in-`k > 0` quadratic Wasserstein error bound**: for any `a < 0` and deterministic
initial state `(x₁, x₂)`, there exists a constant `C > 0` independent of both `k` and `t` such
that `W₂(ρ₁(t), ρ̂₁(t))² ≤ C * k` for all `k > 0` and `t ≥ 0`. -/
theorem theorem_4_1_i_uniform {a : ℝ} (ha : a < 0) (x₁ x₂ : ℝ) :
    ∃ C > 0, ∀ k : ℝ, 0 < k → ∀ t : ℝ, 0 ≤ t →
      (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ^ 2 ≤ C * k := by
  let C : ℝ := (x₂ - x₁) ^ 2 / (2 * |a| * Real.exp 1) + 1 / (a ^ 2 * Real.exp 1)
  have hC : 0 < C := by
    have h1 : 0 ≤ (x₂ - x₁) ^ 2 / (2 * |a| * Real.exp 1) := by positivity
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
    have h2 : 0 < 1 / (a ^ 2 * Real.exp 1) := by positivity
    linarith
  exact ⟨C, hC, fun k hk t ht ↦ wassersteinEDist_sq_symCoupled_le_uniform ha hk x₁ x₂ ht⟩

/-- **Linear-in-`k` quadratic Wasserstein error bound**: for `a < 0`, `0 < k`, and `(x₁, x₂)`,
there exists `C > 0` such that `W₂(ρ₁(t), ρ̂₁(t))² ≤ C * k` for all `t ≥ 0`. -/
theorem theorem_4_1_i {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ^ 2 ≤ C * k := by
  obtain ⟨C, hC, hbound⟩ := theorem_4_1_i_uniform ha x₁ x₂
  exact ⟨C, hC, fun t ht ↦ hbound k hk t ht⟩

/-- Small-coupling convergence `W₂(ρ₁(t), ρ̂₁(t)) → 0` as `k → 0+` for every `t ≥ 0`. -/
theorem tendsto_wassersteinEDist_symCoupled_nhdsWithin_zero {a : ℝ} (ha : a < 0) (x₁ x₂ : ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun k ↦ (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
      (reducedCoupledOUKernel a k t x₁)).toReal) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := theorem_4_1_i_uniform ha x₁ x₂
  have hid : Continuous (fun k : ℝ ↦ k) := continuous_id
  have hlim_sq0 : Tendsto (fun k : ℝ ↦ C * k) (𝓝 0) (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul hid.continuousAt.tendsto
  have hlim_sq : Tendsto (fun k : ℝ ↦ C * k) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hlim_sq0.mono_left nhdsWithin_le_nhds
  have hlim_rt : Tendsto (fun k : ℝ ↦ Real.sqrt (C * k)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      hlim_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rt
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  exact Real.le_sqrt_of_sq_le (hbound k hk t ht)

private lemma symCoupled_equilibrium_sq_le {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (symCoupledEquilibriumMeasure a k)).toReal ^ 2 ≤
      (2 * (x₁ ^ 2 + x₂ ^ 2) + symCoupledInfVar₁₁ a k) * Real.exp (2 * a * t) := by
  rw [symCoupledMarginalLaw_eq_gaussianReal ha hk x₁ x₂ ht,
    symCoupledEquilibriumMeasure_eq_gaussianReal ha hk]
  refine (wassersteinEDist_two_gaussianReal_toReal_sq_le_abs _ _ _ _).trans ?_
  change (symCoupledMean₁ a k x₁ x₂ t - 0) ^ 2 +
      |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k| ≤ _
  rw [sub_zero]
  have hexp_pos : 0 < Real.exp (-2 * k * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1p_nn : 0 ≤ 1 + Real.exp (-2 * k * t) := by linarith
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * k * t) := by linarith
  have hmean_eq : symCoupledMean₁ a k x₁ x₂ t =
      Real.exp (a * t) * ((1 / 2) * (1 + Real.exp (-2 * k * t)) * x₁ +
        (1 / 2) * (1 - Real.exp (-2 * k * t)) * x₂) := by
    rw [symCoupledMean₁_def]
    have hexp : Real.exp ((a - 2 * k) * t) = Real.exp (a * t) * Real.exp (-2 * k * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hmean_abs : |(1 / 2 : ℝ) * (1 + Real.exp (-2 * k * t)) * x₁ +
      (1 / 2) * (1 - Real.exp (-2 * k * t)) * x₂| ≤ |x₁| + |x₂| := by
    have ha1 : |(1 / 2 : ℝ) * (1 + Real.exp (-2 * k * t)) * x₁| ≤ |x₁| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    have ha2 : |(1 / 2 : ℝ) * (1 - Real.exp (-2 * k * t)) * x₂| ≤ |x₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    exact (abs_add_le _ _).trans (add_le_add ha1 ha2)
  have hmean_sq :
      symCoupledMean₁ a k x₁ x₂ t ^ 2 ≤ 2 * (x₁ ^ 2 + x₂ ^ 2) * Real.exp (2 * a * t) := by
    rw [hmean_eq, mul_pow, show Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    have hsq1 : ((1 / 2 : ℝ) * (1 + Real.exp (-2 * k * t)) * x₁ +
        (1 / 2) * (1 - Real.exp (-2 * k * t)) * x₂) ^ 2 ≤ (|x₁| + |x₂|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
    have hsq2 : (|x₁| + |x₂|) ^ 2 ≤ 2 * (x₁ ^ 2 + x₂ ^ 2) := by
      nlinarith [sq_nonneg (|x₁| - |x₂|), sq_abs x₁, sq_abs x₂]
    rw [mul_comm (Real.exp (2 * a * t))]
    exact mul_le_mul_of_nonneg_right (hsq1.trans hsq2) (Real.exp_pos _).le
  have hexp4_pos : 0 < Real.exp (-4 * k * t) := Real.exp_pos _
  have hexp4_le : Real.exp (-4 * k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hvar_eq : symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k =
      -(1 / 2) * Real.exp (2 * a * t) * (Real.exp (-4 * k * t) / (2 * k - a) + (-a)⁻¹) := by
    rw [symCoupledVar₁₁_def, symCoupledInfVar₁₁_def]
    have hexp : Real.exp (2 * (a - 2 * k) * t) = Real.exp (2 * a * t) * Real.exp (-4 * k * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    field_simp [ha.ne, (by linarith : a - 2 * k ≠ 0), (by linarith : 2 * k - a ≠ 0)]; ring
  have hvar_abs : |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k| ≤
      symCoupledInfVar₁₁ a k * Real.exp (2 * a * t) := by
    have h2ka_pos : 0 < 2 * k - a := by linarith
    have hneg_a : 0 < -a := neg_pos.mpr ha
    have hsum_nn : 0 ≤ Real.exp (-4 * k * t) / (2 * k - a) + (-a)⁻¹ := by positivity
    rw [hvar_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hsum_nn]
    have hinf_eq : symCoupledInfVar₁₁ a k = (1 / 2) * ((2 * k - a)⁻¹ + (-a)⁻¹) := by
      rw [symCoupledInfVar₁₁_def]
      field_simp [ha.ne, (by linarith : a - 2 * k ≠ 0), h2ka_pos.ne']; ring
    rw [hinf_eq]
    have hdiv_le : Real.exp (-4 * k * t) / (2 * k - a) ≤ (2 * k - a)⁻¹ := by
      rw [div_eq_mul_inv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp4_le (inv_nonneg.mpr h2ka_pos.le)
    calc (1 / 2 : ℝ) * Real.exp (2 * a * t) * (Real.exp (-4 * k * t) / (2 * k - a) + (-a)⁻¹)
        ≤ (1 / 2 : ℝ) * Real.exp (2 * a * t) * ((2 * k - a)⁻¹ + (-a)⁻¹) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((2 * k - a)⁻¹ + (-a)⁻¹) * Real.exp (2 * a * t) := by ring
  linarith

private lemma reducedCoupled_equilibrium_sq_le {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.wassersteinEDist 2 (reducedCoupledOUKernel a k t x₁)
        (symCoupledEquilibriumMeasure a k)).toReal ^ 2 ≤
      (x₁ ^ 2 + symCoupledInfVar₁₁ a k) * Real.exp (2 * a * t) := by
  rw [reducedCoupledOUKernel_eq_gaussianReal ha hk x₁ ht,
    symCoupledEquilibriumMeasure_eq_gaussianReal ha hk]
  refine (wassersteinEDist_two_gaussianReal_toReal_sq_le_abs _ _ _ _).trans_eq ?_
  change (Real.exp (a * t) * x₁ - 0) ^ 2 +
      |symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)) - symCoupledInfVar₁₁ a k| = _
  rw [sub_zero, show symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t)) -
      symCoupledInfVar₁₁ a k = -(symCoupledInfVar₁₁ a k * Real.exp (2 * a * t)) by ring,
    abs_neg, abs_of_pos (mul_pos (symCoupledInfVar₁₁_pos ha hk) (Real.exp_pos _)),
    mul_pow, show Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
  ring

private lemma toReal_le_sqrt_mul_exp {a t C₀ : ℝ} (hC₀ : 0 < C₀) {w : ℝ}
    (hw : w ^ 2 ≤ C₀ * Real.exp (2 * a * t)) :
    w ≤ Real.sqrt C₀ * Real.exp (a * t) := by
  have hexp_eq : Real.sqrt (C₀ * Real.exp (2 * a * t)) = Real.sqrt C₀ * Real.exp (a * t) := by
    rw [Real.sqrt_mul hC₀.le, show Real.exp (2 * a * t) = Real.exp (a * t) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
  rw [← hexp_eq]; exact Real.le_sqrt_of_sq_le hw

/-- **Common exponential convergence rate to equilibrium**: for `a < 0`, `0 < k`, and deterministic
initial state `(x₁, x₂)`,
`max (W₂(ρ₁(t), ρ_∞)) (W₂(ρ̂₁(t), ρ_∞)) ≤ C * Real.exp (a * t)` for all `t ≥ 0`. -/
theorem theorem_4_1_ii {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      max ((TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
          (symCoupledEquilibriumMeasure a k)).toReal)
        ((TauCeti.wassersteinEDist 2 (reducedCoupledOUKernel a k t x₁)
          (symCoupledEquilibriumMeasure a k)).toReal) ≤ C * Real.exp (a * t) := by
  let C₀ : ℝ := 2 * (x₁ ^ 2 + x₂ ^ 2) + symCoupledInfVar₁₁ a k
  have hC₀ : 0 < C₀ := by linarith [sq_nonneg x₁, sq_nonneg x₂, symCoupledInfVar₁₁_pos ha hk]
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun t ht ↦ max_le ?_ ?_⟩
  · exact toReal_le_sqrt_mul_exp hC₀ (symCoupled_equilibrium_sq_le ha hk x₁ x₂ ht)
  · exact toReal_le_sqrt_mul_exp hC₀ ((reducedCoupled_equilibrium_sq_le ha hk x₁ ht).trans (by
      have : x₁ ^ 2 + symCoupledInfVar₁₁ a k ≤ C₀ := by dsimp [C₀]; nlinarith [sq_nonneg x₂]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le))

private lemma wassersteinEDist_sq_symCoupled_exp_le {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ x₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ^ 2 ≤
      ((1 / 4) * (x₂ - x₁) ^ 2 + 1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) := by
  rw [symCoupledMarginalLaw_eq_gaussianReal ha hk x₁ x₂ ht,
    reducedCoupledOUKernel_eq_gaussianReal ha hk x₁ ht]
  refine (wassersteinEDist_two_gaussianReal_toReal_sq_le_abs _ _ _ _).trans ?_
  change (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2 +
      |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t))| ≤ _
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * k * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h1m_le : 1 - Real.exp (-2 * k * t) ≤ 1 := by linarith [Real.exp_pos (-2 * k * t)]
  have hmean_sq : (symCoupledMean₁ a k x₁ x₂ t - Real.exp (a * t) * x₁) ^ 2 ≤
      (1 / 4) * (x₂ - x₁) ^ 2 * Real.exp (2 * a * t) := by
    rw [symCoupledMean_sub_eq, mul_pow, mul_pow, mul_pow,
      show Real.exp (a * t) ^ 2 = Real.exp (2 * a * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring]
    have hsq1 : (1 - Real.exp (-2 * k * t)) ^ 2 ≤ 1 := by nlinarith
    calc ((1 / 2 : ℝ) ^ 2 * Real.exp (2 * a * t) * (1 - Real.exp (-2 * k * t)) ^ 2) *
          (x₂ - x₁) ^ 2
        ≤ ((1 / 2 : ℝ) ^ 2 * Real.exp (2 * a * t) * 1) * (x₂ - x₁) ^ 2 := by gcongr
      _ = (1 / 4) * (x₂ - x₁) ^ 2 * Real.exp (2 * a * t) := by ring
  have hvar_le : |symCoupledVar₁₁ a k t - symCoupledInfVar₁₁ a k * (1 - Real.exp (2 * a * t))| ≤
      (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) := by
    have h2ka : 0 < 2 * k - a := by linarith
    have h1m4_nn : 0 ≤ 1 - Real.exp (-4 * k * t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    have h1m4_le : 1 - Real.exp (-4 * k * t) ≤ 1 := by linarith [Real.exp_pos (-4 * k * t)]
    rw [symCoupledVar_sub_eq ha hk t, abs_of_nonneg (by positivity)]
    calc (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) * (1 - Real.exp (-4 * k * t))
        ≤ (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) * 1 := by gcongr
      _ = (1 / (2 * (2 * k - a))) * Real.exp (2 * a * t) := mul_one _
  linarith

/-- **Exponential quadratic Wasserstein closeness**: for `a < 0`, `0 < k`, and `(x₁, x₂)`,
there exists `C > 0` such that `W₂(ρ₁(t), ρ̂₁(t)) ≤ C * Real.exp (a * t)` for all `t ≥ 0`. -/
theorem theorem_4_1_iii {a k : ℝ} (ha : a < 0) (hk : 0 < k) (x₁ x₂ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
        (reducedCoupledOUKernel a k t x₁)).toReal ≤ C * Real.exp (a * t) := by
  have h2ka : 0 < 2 * k - a := by linarith
  let C₀ : ℝ := (1 / 4) * (x₂ - x₁) ^ 2 + 1 / (2 * (2 * k - a))
  have hC₀ : 0 < C₀ := by positivity
  exact ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun t ht ↦
    toReal_le_sqrt_mul_exp hC₀ (wassersteinEDist_sq_symCoupled_exp_le ha hk x₁ x₂ ht)⟩

private lemma tendsto_zero_of_le_const_mul_exp {a C : ℝ} (ha : a < 0) (f : ℝ → ℝ)
    (hnn : ∀ t, 0 ≤ f t) (hbound : ∀ t ≥ 0, f t ≤ C * Real.exp (a * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (a * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg ha)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp (.of_forall hnn) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

/-- Long-time convergence `W₂(ρ₁(t), ρ_∞) → 0` as `t → +∞`. -/
theorem tendsto_wassersteinEDist_symCoupled_atTop_zero {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ x₂ : ℝ) :
    Tendsto (fun t ↦ (TauCeti.wassersteinEDist 2 (symCoupledMarginalLaw a k x₁ x₂ t)
      (symCoupledEquilibriumMeasure a k)).toReal) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := theorem_4_1_ii ha hk x₁ x₂
  exact tendsto_zero_of_le_const_mul_exp ha _ (fun _ ↦ ENNReal.toReal_nonneg)
    fun t ht ↦ (le_max_left _ _).trans (hbound t ht)

/-- Long-time convergence `W₂(ρ̂₁(t), ρ_∞) → 0` as `t → +∞`. -/
theorem tendsto_wassersteinEDist_reducedCoupled_atTop_zero {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (x₁ : ℝ) :
    Tendsto (fun t ↦ (TauCeti.wassersteinEDist 2 (reducedCoupledOUKernel a k t x₁)
      (symCoupledEquilibriumMeasure a k)).toReal) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := theorem_4_1_ii ha hk x₁ x₁
  exact tendsto_zero_of_le_const_mul_exp ha _ (fun _ ↦ ENNReal.toReal_nonneg)
    fun t ht ↦ (le_max_right _ _).trans (hbound t ht)

/-- First-coordinate marginal transition kernel `(x₁, x₂) ↦ \rho_1(t)` on `ℝ × ℝ` for random
initial states. -/
def symCoupledMarginalKernel (a k t : ℝ) : Kernel (ℝ × ℝ) ℝ :=
  ⟨fun z : ℝ × ℝ ↦
      gaussianReal (symCoupledMean₁ a k z.1 z.2 t) (Real.toNNReal (symCoupledVar₁₁ a k t)),
    measurable_gaussianReal.comp
      ((by simp_rw [symCoupledMean₁_def]; exact measurable_const.mul ((measurable_const.mul
        measurable_fst).add (measurable_const.mul measurable_snd)) :
          Measurable fun z : ℝ × ℝ ↦ symCoupledMean₁ a k z.1 z.2 t).prodMk measurable_const)⟩

/-- Definitional expansion of `symCoupledMarginalKernel`. -/
theorem symCoupledMarginalKernel_def (a k t : ℝ) :
    symCoupledMarginalKernel a k t =
      ⟨fun z : ℝ × ℝ ↦
          gaussianReal (symCoupledMean₁ a k z.1 z.2 t) (Real.toNNReal (symCoupledVar₁₁ a k t)),
        measurable_gaussianReal.comp
          ((by simp_rw [symCoupledMean₁_def]; exact measurable_const.mul ((measurable_const.mul
            measurable_fst).add (measurable_const.mul measurable_snd)) :
              Measurable fun z : ℝ × ℝ ↦ symCoupledMean₁ a k z.1 z.2 t).prodMk
            measurable_const)⟩ := rfl

/-- Pointwise evaluation of `symCoupledMarginalKernel`. -/
@[simp, grind =]
theorem symCoupledMarginalKernel_apply (a k t : ℝ) (z : ℝ × ℝ) :
    symCoupledMarginalKernel a k t z =
      gaussianReal (symCoupledMean₁ a k z.1 z.2 t) (Real.toNNReal (symCoupledVar₁₁ a k t)) := rfl

/-- `symCoupledMarginalKernel a k t` is a Markov kernel. -/
instance instIsMarkovKernelSymCoupledMarginalKernel (a k t : ℝ) :
    IsMarkovKernel (symCoupledMarginalKernel a k t) :=
  ⟨fun z ↦ by rw [symCoupledMarginalKernel_apply]; infer_instance⟩

/-- For `a < 0`, `0 < k`, and `0 ≤ t`, `symCoupledMarginalKernel a k t z` equals
`symCoupledMarginalLaw a k z.1 z.2 t`. -/
theorem symCoupledMarginalKernel_eq_symCoupledMarginalLaw {a k : ℝ} (ha : a < 0) (hk : 0 < k)
    (z : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    symCoupledMarginalKernel a k t z = symCoupledMarginalLaw a k z.1 z.2 t := by
  rw [symCoupledMarginalKernel_apply, symCoupledMarginalLaw_eq_gaussianReal ha hk z.1 z.2 ht]
  congr 1; exact Real.toNNReal_of_nonneg (symCoupledVar₁₁_nonneg ha hk ht)

/-- Reduced Ornstein–Uhlenbeck kernel lifted to `ℝ × ℝ` via `(x₁, x₂) ↦ x₁`. -/
def reducedCoupledProdKernel (a k t : ℝ) : Kernel (ℝ × ℝ) ℝ :=
  (reducedCoupledOUKernel a k t).comap Prod.fst measurable_fst

/-- Definitional expansion of `reducedCoupledProdKernel`. -/
theorem reducedCoupledProdKernel_def (a k t : ℝ) :
    reducedCoupledProdKernel a k t =
      (reducedCoupledOUKernel a k t).comap Prod.fst measurable_fst := rfl

/-- Pointwise evaluation of `reducedCoupledProdKernel`. -/
@[simp, grind =]
theorem reducedCoupledProdKernel_apply (a k t : ℝ) (z : ℝ × ℝ) :
    reducedCoupledProdKernel a k t z = reducedCoupledOUKernel a k t z.1 := rfl

/-- `reducedCoupledProdKernel a k t` is a Markov kernel. -/
instance instIsMarkovKernelReducedCoupledProdKernel (a k t : ℝ) :
    IsMarkovKernel (reducedCoupledProdKernel a k t) := by
  rw [reducedCoupledProdKernel_def]; infer_instance

/-- Composing `reducedCoupledProdKernel a k t` with `π₀` equals composing
`reducedCoupledOUKernel a k t` with the first marginal `π₀.map Prod.fst`. -/
theorem reducedCoupledProdKernel_comp (a k t : ℝ) (π₀ : Measure (ℝ × ℝ)) :
    reducedCoupledProdKernel a k t ∘ₘ π₀ = reducedCoupledOUKernel a k t ∘ₘ (π₀.map Prod.fst) := by
  ext s hs
  rw [Measure.bind_apply hs (reducedCoupledProdKernel a k t).aemeasurable,
    Measure.bind_apply hs (reducedCoupledOUKernel a k t).aemeasurable,
    lintegral_map ((reducedCoupledOUKernel a k t).measurable_coe hs) measurable_fst]
  simp only [reducedCoupledProdKernel_apply]

/-- A finite measure on `ℝ × ℝ` whose coordinate projections belong to `L²` has finite second
moment. -/
theorem hasFiniteMoment_two_of_memLp_prod {π₀ : Measure (ℝ × ℝ)} [IsFiniteMeasure π₀]
    (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀) (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    TauCeti.HasFiniteMoment 2 π₀ := by
  rw [hasFiniteMoment_two_iff_integrable_sq]
  have hf := (memLp_two_iff_integrable_sq_norm hfst.aestronglyMeasurable).mp hfst
  have hs := (memLp_two_iff_integrable_sq_norm hsnd.aestronglyMeasurable).mp hsnd
  have hsum : Integrable (fun z : ℝ × ℝ ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) π₀ := hf.add hs
  refine hsum.mono' (continuous_norm.pow 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hn : ‖z‖ ^ 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; linarith [sq_nonneg ‖z.2‖]
    · rw [hm]; linarith [sq_nonneg ‖z.1‖]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hn

/-- Mixing a finite-second-moment joint law `π₀` on `ℝ × ℝ` through `symCoupledMarginalKernel`
preserves finite second moments. -/
theorem hasFiniteMoment_two_symCoupledMarginalKernel_comp (a k t : ℝ) {π₀ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure π₀] (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀)
    (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    TauCeti.HasFiniteMoment 2 (symCoupledMarginalKernel a k t ∘ₘ π₀) := by
  let c₁ : ℝ := (1 / 2) * (Real.exp ((a - 2 * k) * t) + Real.exp (a * t))
  let c₂ : ℝ := (1 / 2) * (Real.exp (a * t) - Real.exp ((a - 2 * k) * t))
  let L : ℝ≥0 := ‖|c₁| + |c₂|‖₊
  have hπ₀ : TauCeti.HasFiniteMoment 2 π₀ := hasFiniteMoment_two_of_memLp_prod hfst hsnd
  refine TauCeti.HasFiniteMoment.comp_kernel hπ₀ one_le_two (L := L) (x₀ := (0 : ℝ × ℝ))
    (.of_forall fun z ↦ ?_) ?_
  · rw [symCoupledMarginalKernel_apply, symCoupledMarginalKernel_apply,
      wassersteinEDist_two_gaussianReal_same_var, edist_dist]
    simp only [Prod.fst_zero, Prod.snd_zero]
    have hm0 : symCoupledMean₁ a k 0 0 t = 0 := by rw [symCoupledMean₁_def]; ring
    have hmz : symCoupledMean₁ a k z.1 z.2 t = c₁ * z.1 + c₂ * z.2 := by
      rw [symCoupledMean₁_def]; dsimp [c₁, c₂]; ring
    rw [hm0, hmz, zero_sub, abs_neg]
    have hbound : |c₁ * z.1 + c₂ * z.2| ≤ (|c₁| + |c₂|) * dist (0 : ℝ × ℝ) z := by
      rw [Prod.dist_eq]
      have hz1 : |z.1| ≤ max (dist 0 z.1) (dist 0 z.2) := by
        simp [Real.dist_eq, abs_neg]
      have hz2 : |z.2| ≤ max (dist 0 z.1) (dist 0 z.2) := by
        simp [Real.dist_eq, abs_neg]
      calc |c₁ * z.1 + c₂ * z.2|
          ≤ |c₁ * z.1| + |c₂ * z.2| := abs_add_le _ _
        _ = |c₁| * |z.1| + |c₂| * |z.2| := by rw [abs_mul c₁ z.1, abs_mul c₂ z.2]
        _ ≤ |c₁| * max (dist 0 z.1) (dist 0 z.2) + |c₂| * max (dist 0 z.1) (dist 0 z.2) := by
            gcongr
        _ = (|c₁| + |c₂|) * max (dist 0 z.1) (dist 0 z.2) := by ring
    refine (ENNReal.ofReal_le_ofReal hbound).trans_eq ?_
    rw [ENNReal.ofReal_mul (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    congr 1
    rw [show |c₁| + |c₂| = (L : ℝ) by
        simp [L, Real.nnNorm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))],
      ENNReal.ofReal_coe_nnreal]
  · rw [symCoupledMarginalKernel_apply]; exact hasFiniteMoment_two_gaussianReal _ _

/-- Mixing a joint law `π₀` on `ℝ × ℝ` with `MemLp Prod.fst 2 π₀` through
`reducedCoupledProdKernel` preserves finite second moments. -/
theorem hasFiniteMoment_two_reducedCoupledProdKernel_comp (a k t : ℝ) {π₀ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₀] (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀) :
    TauCeti.HasFiniteMoment 2 (reducedCoupledProdKernel a k t ∘ₘ π₀) := by
  rw [reducedCoupledProdKernel_comp]
  have hker : reducedCoupledOUKernel a k t =
      affineGaussianKernel (Real.exp (a * t)) 0
        (ornsteinUhlenbeckVar (-a) (Real.sqrt (2 * symCoupledReducedDiff a k)) t) := by
    ext x s _
    rw [reducedCoupledOUKernel_apply, affineGaussianKernel_apply, ornsteinUhlenbeckMean_apply]
    simp only [neg_neg, zero_add, sub_zero, add_zero]
  have hfst_map : TauCeti.HasFiniteMoment 2 (π₀.map Prod.fst) := by
    rw [hasFiniteMoment_two_iff_integrable_sq]
    have hf := (memLp_two_iff_integrable_sq_norm hfst.aestronglyMeasurable).mp hfst
    exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).aemeasurable).mpr hf
  rw [hker]
  exact hasFiniteMoment_two_comp_affineGaussian _ _ _ hfst_map

private lemma integrable_sub_sq_prod {π₀ : Measure (ℝ × ℝ)}
    (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀) (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    Integrable (fun z : ℝ × ℝ ↦ (z.2 - z.1) ^ 2) π₀ := by
  have hsub : MemLp (fun z : ℝ × ℝ ↦ z.2 - z.1) 2 π₀ := hsnd.sub hfst
  have hint := (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  simpa only [Real.norm_eq_abs, sq_abs] using hint

private lemma integrable_sum_sq_prod {π₀ : Measure (ℝ × ℝ)}
    (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀) (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) π₀ := by
  have hf := (memLp_two_iff_integrable_sq_norm hfst.aestronglyMeasurable).mp hfst
  have hs := (memLp_two_iff_integrable_sq_norm hsnd.aestronglyMeasurable).mp hsnd
  have hsum : Integrable (fun z : ℝ × ℝ ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) π₀ := hf.add hs
  simpa only [Real.norm_eq_abs, sq_abs] using hsum

/-- **Uniform-in-`k > 0` quadratic Wasserstein error bound for random initial data**: for `a < 0`
and any joint probability law `π₀` on `ℝ × ℝ` with `MemLp Prod.fst 2 π₀` and
`MemLp Prod.snd 2 π₀`, there exists `C > 0` independent of `k` and `t` such that
`W₂(κ_t ∘ₘ π₀, η_t ∘ₘ π₀)² ≤ C * k` for all `k > 0` and `t ≥ 0`. -/
theorem theorem_4_1_random_i_uniform {a : ℝ} (ha : a < 0) {π₀ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₀] (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀)
    (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    ∃ C > 0, ∀ k : ℝ, 0 < k → ∀ t : ℝ, 0 ≤ t →
      (TauCeti.wassersteinEDist 2
        (symCoupledMarginalKernel a k t ∘ₘ π₀)
        (reducedCoupledProdKernel a k t ∘ₘ π₀)).toReal ^ 2 ≤ C * k := by
  let E₂ : ℝ := ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 ∂π₀
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := E₂ / (2 * |a| * Real.exp 1) + 1 / (a ^ 2 * Real.exp 1)
  have hC : 0 < C := by
    have h1 : 0 ≤ E₂ / (2 * |a| * Real.exp 1) := by positivity
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne
    have h2 : 0 < 1 / (a ^ 2 * Real.exp 1) := by positivity
    linarith
  refine ⟨C, hC, fun k hk t ht ↦ ?_⟩
  let g : ℝ × ℝ → ℝ := fun z ↦ ((z.2 - z.1) ^ 2 / (2 * |a| * Real.exp 1) +
    1 / (a ^ 2 * Real.exp 1)) * k
  have hg_int : Integrable g π₀ :=
    (((integrable_sub_sq_prod hfst hsnd).div_const _).add (integrable_const _)).mul_const k
  refine (wassersteinEDist_two_comp_le_integral
    (hasFiniteMoment_two_symCoupledMarginalKernel_comp a k t hfst hsnd)
    (hasFiniteMoment_two_reducedCoupledProdKernel_comp a k t hfst) hg_int fun z ↦ by
      rw [symCoupledMarginalKernel_eq_symCoupledMarginalLaw ha hk z ht,
        reducedCoupledProdKernel_apply]
      exact wassersteinEDist_sq_symCoupled_le_uniform ha hk z.1 z.2 ht).trans_eq ?_
  rw [integral_mul_const, integral_add
    ((integrable_sub_sq_prod hfst hsnd).div_const _) (integrable_const _),
    integral_div, integral_const, probReal_univ, one_smul]

/-- **Common exponential convergence rate to equilibrium for random initial data**: for `a < 0`,
`0 < k`, and any joint probability law `π₀` on `ℝ × ℝ` with `MemLp Prod.fst 2 π₀` and
`MemLp Prod.snd 2 π₀`, both mixtures converge exponentially to `symCoupledEquilibriumMeasure a k`
at rate `a`. -/
theorem theorem_4_1_random_ii {a k : ℝ} (ha : a < 0) (hk : 0 < k) {π₀ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₀] (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀)
    (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      max ((TauCeti.wassersteinEDist 2
          (symCoupledMarginalKernel a k t ∘ₘ π₀) (symCoupledEquilibriumMeasure a k)).toReal)
        ((TauCeti.wassersteinEDist 2
          (reducedCoupledProdKernel a k t ∘ₘ π₀) (symCoupledEquilibriumMeasure a k)).toReal) ≤
        C * Real.exp (a * t) := by
  let E₂ : ℝ := ∫ z : ℝ × ℝ, (z.1 ^ 2 + z.2 ^ 2) ∂π₀
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun z ↦ add_nonneg (sq_nonneg z.1) (sq_nonneg z.2)
  let C₀ : ℝ := 2 * E₂ + symCoupledInfVar₁₁ a k
  have hC₀ : 0 < C₀ := by linarith [symCoupledInfVar₁₁_pos ha hk]
  have heq_mem : TauCeti.HasFiniteMoment 2 (symCoupledEquilibriumMeasure a k) := by
    rw [symCoupledEquilibriumMeasure_eq_gaussianReal ha hk]
    exact hasFiniteMoment_two_gaussianReal _ _
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun t ht ↦ ?_⟩
  let g : ℝ × ℝ → ℝ := fun z ↦
    (2 * (z.1 ^ 2 + z.2 ^ 2) + symCoupledInfVar₁₁ a k) * Real.exp (2 * a * t)
  have hg_int : Integrable g π₀ :=
    (((integrable_sum_sq_prod hfst hsnd).const_mul 2).add (integrable_const _)).mul_const _
  have hint_eq : ∫ z, g z ∂π₀ = C₀ * Real.exp (2 * a * t) := by
    rw [integral_mul_const, integral_add ((integrable_sum_sq_prod hfst hsnd).const_mul 2)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have h1 : (TauCeti.wassersteinEDist 2 (symCoupledMarginalKernel a k t ∘ₘ π₀)
      (symCoupledEquilibriumMeasure a k)).toReal ^ 2 ≤ C₀ * Real.exp (2 * a * t) := by
    refine (wassersteinEDist_two_comp_const_le_integral
      (hasFiniteMoment_two_symCoupledMarginalKernel_comp a k t hfst hsnd) heq_mem hg_int fun z ↦ by
        rw [symCoupledMarginalKernel_eq_symCoupledMarginalLaw ha hk z ht]
        exact symCoupled_equilibrium_sq_le ha hk z.1 z.2 ht).trans_eq hint_eq
  have h2 : (TauCeti.wassersteinEDist 2 (reducedCoupledProdKernel a k t ∘ₘ π₀)
      (symCoupledEquilibriumMeasure a k)).toReal ^ 2 ≤ C₀ * Real.exp (2 * a * t) := by
    refine (wassersteinEDist_two_comp_const_le_integral
      (hasFiniteMoment_two_reducedCoupledProdKernel_comp a k t hfst) heq_mem hg_int fun z ↦ by
        rw [reducedCoupledProdKernel_apply]
        refine (reducedCoupled_equilibrium_sq_le ha hk z.1 ht).trans ?_
        have hle : z.1 ^ 2 + symCoupledInfVar₁₁ a k ≤
            2 * (z.1 ^ 2 + z.2 ^ 2) + symCoupledInfVar₁₁ a k := by
          nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq hint_eq
  exact max_le (toReal_le_sqrt_mul_exp hC₀ h1) (toReal_le_sqrt_mul_exp hC₀ h2)

/-- **Exponential quadratic Wasserstein closeness for random initial data**: for `a < 0`, `0 < k`,
and any joint probability law `π₀` on `ℝ × ℝ` with `MemLp Prod.fst 2 π₀` and
`MemLp Prod.snd 2 π₀`, `W₂(κ_t ∘ₘ π₀, η_t ∘ₘ π₀) ≤ C * Real.exp (a * t)` for all `t ≥ 0`. -/
theorem theorem_4_1_random_iii {a k : ℝ} (ha : a < 0) (hk : 0 < k) {π₀ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₀] (hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π₀)
    (hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π₀) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      (TauCeti.wassersteinEDist 2
        (symCoupledMarginalKernel a k t ∘ₘ π₀)
        (reducedCoupledProdKernel a k t ∘ₘ π₀)).toReal ≤ C * Real.exp (a * t) := by
  let E₂ : ℝ := ∫ z : ℝ × ℝ, (z.2 - z.1) ^ 2 ∂π₀
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2ka : 0 < 2 * k - a := by linarith
  let C₀ : ℝ := (1 / 4) * E₂ + 1 / (2 * (2 * k - a))
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun t ht ↦ toReal_le_sqrt_mul_exp hC₀ ?_⟩
  let g : ℝ × ℝ → ℝ := fun z ↦
    ((1 / 4) * (z.2 - z.1) ^ 2 + 1 / (2 * (2 * k - a))) * Real.exp (2 * a * t)
  have hg_int : Integrable g π₀ :=
    (((integrable_sub_sq_prod hfst hsnd).const_mul (1 / 4)).add (integrable_const _)).mul_const _
  refine (wassersteinEDist_two_comp_le_integral
    (hasFiniteMoment_two_symCoupledMarginalKernel_comp a k t hfst hsnd)
    (hasFiniteMoment_two_reducedCoupledProdKernel_comp a k t hfst) hg_int fun z ↦ by
      rw [symCoupledMarginalKernel_eq_symCoupledMarginalLaw ha hk z ht,
        reducedCoupledProdKernel_apply]
      exact wassersteinEDist_sq_symCoupled_exp_le ha hk z.1 z.2 ht).trans_eq ?_
  rw [integral_mul_const, integral_add ((integrable_sub_sq_prod hfst hsnd).const_mul (1 / 4))
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]

end ErrorQuantificationAndLongTime

end Papers.arxiv_2304_00307

end
