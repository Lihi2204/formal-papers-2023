/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez, Arianna Estefanía
   López-Ramírez, Luis~Urquiza-Aguiar, Diana~Pamela~Moya~Osorio, "Novel Expressions for the
   Outage Probability and Diversity Gains in Fluid Antenna System", arXiv:2309.08441 (v1),
   https://arxiv.org/abs/2309.08441. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_08441/README.md.
-/

public import Papers.arxiv_2309_08441.Defs
public import PaperLib.Probability.Distributions.OriginConvolution
public import TauCeti.Probability.Distributions.Nakagami.Basic

/-!
# Stage 1 Sub-FAS Branch Asymptotics and Gamma CDF Matching (`arXiv:2309.08441v1`, Appendix A)

This module proves the first stage of Appendix A of
`Main.tex` (`arXiv:2309.08441v1`):

1. Exact closed-form evaluation of the Gaussian/Nakagami-`m` envelope integral `I_1(x)` in
   `\eqref{Apeq1}` in terms of `TauCeti.lowerIncompleteGamma`.
2. Exact single-port (`K = 1`) identity showing `branchFASCDF 1 m Ω μSq` coincides on `ℝ` with
   the cumulative distribution function of `R²` for `R ~ nakagamiMeasure m ((Ω 0)²)`.
3. Non-asymptotic two-sided integral envelope bounds and exact small-argument asymptotic
   equivalence `branchFASCDF K m Ω μSq ~[𝓝[>] 0] fun x ↦ a0Branch K m Ω μSq * x ^ (K * m)`
   (`\eqref{Apeq1}` and `\eqref{Apeq2}`).
4. Stage-1 asymptotic matching between `branchFASCDF K m Ω μSq` and the shape--scale Gamma CDF
   `cdf (gammaScaleMeasure (alphaBranch K m) (betaBranch K m Ω μSq))` at `0⁺`
   (`\eqref{eq10b}`, `\eqref{eq10c}`, `\eqref{Apeq3}`).
5. High-SNR asymptotic equivalence for `nonDiversityFASOP` (`\eqref{eq5}`).

## Main declarations

* `Papers.arxiv_2309_08441.apeq1Rate`, `Papers.arxiv_2309_08441.apeq1Integral`,
  `Papers.arxiv_2309_08441.apeq1Integral_eq_lowerIncompleteGamma`: closed-form incomplete-Gamma
  evaluation of the Stage-1 integral `I_1` (`\eqref{Apeq1}`).
* `Papers.arxiv_2309_08441.branchFASCDF_one_eq_cdf_map_sq`: exact `K = 1` identity showing
  `branchFASCDF 1 m Ω μSq` equals the CDF of `R²` for `R ~ nakagamiMeasure m ((Ω 0)²)`.
* `Papers.arxiv_2309_08441.apeq1Integral_isEquivalent_nhdsGT_zero`,
  `Papers.arxiv_2309_08441.exp_neg_mul_apeq1Integral_le_branchFASCDF`,
  `Papers.arxiv_2309_08441.branchFASCDF_le_exp_mul_apeq1Integral`,
  `Papers.arxiv_2309_08441.branchFASCDF_isEquivalent_nhdsGT_zero`: two-sided integral sandwich
  and exact small-argument asymptotic equivalence
  `F_{g_j^{FAS}}(x) ~ a_{0,j} * x^{K * m_j}` as `x → 0⁺` (`\eqref{Apeq2}`).
* `Papers.arxiv_2309_08441.cdf_gammaScaleMeasure_branch_isEquivalent`: asymptotic expansion of
  the matched branch Gamma CDF `\widetilde{F}_{g_j^{FAS}}(x)` (`\eqref{Apeq3}`).
* `Papers.arxiv_2309_08441.branchFASCDF_isEquivalent_gammaScaleMeasure`: Stage-1 Gamma matching
  `branchFASCDF K m Ω μSq ~[𝓝[>] 0]
  cdf (gammaScaleMeasure (alphaBranch K m) (betaBranch K m Ω μSq))`
  (`\eqref{eq10b}`, `\eqref{eq10c}`, `\eqref{Apeq3}`).
* `Papers.arxiv_2309_08441.nonDiversityFASOP_isEquivalent_atTop`: high-SNR asymptotic equivalence
  for the non-diversity FAS outage probability (`\eqref{eq5}`).

## Source correspondence

* `Main.tex` (`arXiv:2309.08441v1`):
  - `\eqref{eq5}`: `nonDiversityFASOP_isEquivalent_atTop`.
  - `\eqref{eq10b}`, `\eqref{eq10c}`, `\eqref{Apeq1}`–`\eqref{Apeq3}`:
    `apeq1Integral_eq_lowerIncompleteGamma`, `apeq1Integral_isEquivalent_nhdsGT_zero`,
    `branchFASCDF_isEquivalent_nhdsGT_zero`, `cdf_gammaScaleMeasure_branch_isEquivalent`,
    `branchFASCDF_isEquivalent_gammaScaleMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology Interval BigOperators Asymptotics

namespace Papers.arxiv_2309_08441

/-! ### Stage-1 integral `I_1` and quadratic exponent (`\eqref{Apeq1}`) -/

/-- Effective quadratic decay rate
`A = m / Ω_0^2 + ∑_{k ≠ 0} m * μ_k^2 / (Ω_0^2 * (1 - μ_k^2))`
appearing in the Gaussian/Nakagami-`m` envelope integral `I_1` of `\eqref{Apeq1}`. -/
def apeq1Rate {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) : ℝ :=
  let i₀ : Fin K := ⟨0, hK⟩
  m / (Ω i₀) ^ 2 +
    ∑ k ∈ Finset.univ.erase i₀, m * μSq k / ((Ω i₀) ^ 2 * (1 - μSq k))

/-- Definitional unfolding of `apeq1Rate`. -/
theorem apeq1Rate_def {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) :
    apeq1Rate hK m Ω μSq =
      let i₀ : Fin K := ⟨0, hK⟩
      m / (Ω i₀) ^ 2 +
        ∑ k ∈ Finset.univ.erase i₀, m * μSq k / ((Ω i₀) ^ 2 * (1 - μSq k)) := by
  rfl

/-- `apeq1Rate` is strictly positive for `0 < m`, `0 < Ω k`, and `0 ≤ μSq k < 1`. -/
theorem apeq1Rate_pos {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1) :
    0 < apeq1Rate hK m Ω μSq := by
  rw [apeq1Rate_def]
  dsimp only
  refine add_pos_of_pos_of_nonneg (div_pos hm (sq_pos_of_pos (hΩ _))) ?_
  refine Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg hm.le (hμ0 k)) ?_
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le)

/-- Stage-1 approximate integral `I_1(x)` from `\eqref{Apeq1}` (`Main.tex:374`). -/
def apeq1Integral {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else
    let i₀ : Fin K := ⟨0, hK⟩
    (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
      ∫ r in (0 : ℝ)..Real.sqrt x,
        r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
          ∏ k ∈ Finset.univ.erase i₀,
            ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
              Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
              Real.Gamma (m + 1))

/-- Definitional unfolding of `apeq1Integral`. -/
theorem apeq1Integral_def {K : ℕ} (hK : 0 < K) (m : ℝ) (Ω μSq : Fin K → ℝ) (x : ℝ) :
    apeq1Integral hK m Ω μSq x =
      if x ≤ 0 then 0
      else
        let i₀ : Fin K := ⟨0, hK⟩
        (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
          ∫ r in (0 : ℝ)..Real.sqrt x,
            r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
              ∏ k ∈ Finset.univ.erase i₀,
                ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                  Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                  Real.Gamma (m + 1)) := by
  rfl

private lemma prod_erase_card {K : ℕ} (hK : 0 < K) :
    (Finset.univ.erase (⟨0, hK⟩ : Fin K)).card = K - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma prod_rpow_mul_x {K : ℕ} (hK : 0 < K) {m x : ℝ} (hm : 0 < m) (hx : 0 < x)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ1 : ∀ k, μSq k < 1) :
    let i₀ : Fin K := ⟨0, hK⟩
    ∏ k ∈ Finset.univ.erase i₀,
        ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) =
      ((∏ k ∈ Finset.univ.erase i₀, (m / ((Ω k) ^ 2 * (1 - μSq k))) ^ m) /
        (Real.Gamma (m + 1)) ^ (K - 1)) * x ^ (((K - 1 : ℕ) : ℝ) * m) := by
  intro i₀
  have hfac : ∀ k ∈ Finset.univ.erase i₀,
      (m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1) =
        ((m / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) * x ^ m := by
    intro k _
    have hc_pos : 0 < m / ((Ω k) ^ 2 * (1 - μSq k)) :=
      div_pos hm (mul_pos (sq_pos_of_pos (hΩ k)) (sub_pos.mpr (hμ1 k)))
    rw [show m * x / ((Ω k) ^ 2 * (1 - μSq k)) =
        (m / ((Ω k) ^ 2 * (1 - μSq k))) * x by ring,
      Real.mul_rpow hc_pos.le hx.le]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const, Finset.prod_const, prod_erase_card hK]
  congr 1
  rw [← Real.rpow_natCast (x ^ m), ← Real.rpow_mul hx.le, mul_comm]

/-- Closed-form evaluation of `apeq1Integral` (`\eqref{Apeq1}`, Gradshteyn--Ryzhik 3.381.1):
for `x > 0`, `apeq1Integral` evaluates in closed form via `TauCeti.lowerIncompleteGamma`. -/
theorem apeq1Integral_eq_lowerIncompleteGamma {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {x : ℝ} (hx : 0 < x) :
    apeq1Integral hK m Ω μSq x =
      a0Branch K m Ω μSq * m * x ^ (((K - 1 : ℕ) : ℝ) * m) *
        (apeq1Rate hK m Ω μSq) ^ (-m) *
        TauCeti.lowerIncompleteGamma m (apeq1Rate hK m Ω μSq * x) := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hA : 0 < apeq1Rate hK m Ω μSq := apeq1Rate_pos hK hm hΩ hμ0 hμ1
  rw [apeq1Integral_def, ite_eq_right (not_le.mpr hx)]
  dsimp only
  let Cprod : ℝ :=
    ∏ k ∈ Finset.univ.erase i₀,
      ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1))
  have hint_eq : ∀ r : ℝ,
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        (∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1))) =
      Cprod * (r ^ (2 * m - 1) * Real.exp (-(apeq1Rate hK m Ω μSq * r ^ 2))) := by
    intro r
    have hsplit : ∏ k ∈ Finset.univ.erase i₀,
        ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
          Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
          Real.Gamma (m + 1)) =
        Cprod * ∏ k ∈ Finset.univ.erase i₀,
          Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) := by
      dsimp only [Cprod]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hsplit, ← Real.exp_sum]
    have hexp_combine : Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        Real.exp (∑ k ∈ Finset.univ.erase i₀,
          -(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) =
        Real.exp (-(apeq1Rate hK m Ω μSq * r ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      rw [apeq1Rate_def]
      change -(m * r ^ 2 / (Ω i₀) ^ 2) +
          ∑ k ∈ Finset.univ.erase i₀, -(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))) =
        -((m / (Ω i₀) ^ 2 +
          ∑ k ∈ Finset.univ.erase i₀, m * μSq k / ((Ω i₀) ^ 2 * (1 - μSq k))) * r ^ 2)
      rw [add_mul, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
          (Cprod * Real.exp (∑ k ∈ Finset.univ.erase i₀,
            -(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))))
        = Cprod * (r ^ (2 * m - 1) * (Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            Real.exp (∑ k ∈ Finset.univ.erase i₀,
              -(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))))) := by ring
      _ = Cprod * (r ^ (2 * m - 1) * Real.exp (-(apeq1Rate hK m Ω μSq * r ^ 2))) := by
            rw [hexp_combine]
  have hint_congr : (∫ r in (0 : ℝ)..Real.sqrt x,
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1))) =
      ∫ r in (0 : ℝ)..Real.sqrt x,
        Cprod * (r ^ (2 * m - 1) * Real.exp (-(apeq1Rate hK m Ω μSq * r ^ 2))) :=
    intervalIntegral.integral_congr fun r _ ↦ hint_eq r
  rw [hint_congr, intervalIntegral.integral_const_mul,
    Real.integral_rpow_mul_exp_neg_sq hm hA (Real.sqrt_nonneg x), Real.sq_sqrt hx.le]
  have hCprod : Cprod =
      ((∏ k ∈ Finset.univ.erase i₀, (m / ((Ω k) ^ 2 * (1 - μSq k))) ^ m) /
        (Real.Gamma (m + 1)) ^ (K - 1)) * x ^ (((K - 1 : ℕ) : ℝ) * m) :=
    prod_rpow_mul_x hK hm hx hΩ hμ1
  rw [hCprod, a0Branch_def, dite_eq_left hK]
  dsimp only
  have hm_pow : m ^ m = m ^ (m - 1) * m := by
    conv_rhs => rhs; rw [← Real.rpow_one m]
    rw [← Real.rpow_add hm, sub_add_cancel]
  rw [hm_pow]
  have hΩ2m_ne : (Ω i₀) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos (hΩ i₀) _).ne'
  have hGm_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGm1_ne : (Real.Gamma (m + 1)) ^ (K - 1) ≠ 0 :=
    (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _).ne'
  field_simp [hΩ2m_ne, hGm_ne, hGm1_ne]
  ring

/-- `apeq1Integral` is nonnegative for `0 < m`, `0 < Ω k`, and `μSq k < 1`. -/
theorem apeq1Integral_nonneg {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    (x : ℝ) :
    0 ≤ apeq1Integral hK m Ω μSq x := by
  by_cases hx : x ≤ 0
  · rw [apeq1Integral_def, ite_eq_left hx]
  · have hx_pos : 0 < x := not_le.mp hx
    rw [apeq1Integral_eq_lowerIncompleteGamma hK hm hΩ hμ0 hμ1 hx_pos]
    have ha0 := a0Branch_pos hK hm hΩ hμ1
    have hA := apeq1Rate_pos hK hm hΩ hμ0 hμ1
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hm.le)
      (Real.rpow_nonneg hx_pos.le _)) (Real.rpow_nonneg hA.le _))
      (TauCeti.lowerIncompleteGamma_nonneg m _)

/-! ### Exact `K = 1` single-port Nakagami-`m` squared-envelope identity -/

/-- At `K = 1` port, `branchFASCDF 1 m Ω μSq` coincides on `ℝ` with the exact CDF of `R²` where
`R ~ TauCeti.Probability.nakagamiMeasure m ((Ω 0)²)`, confirming the
`(2 * m^m) / (Γ(m) * Ω_0^{2m}) * r^{2m - 1}` normalization of `\eqref{Apeq1}`. -/
theorem branchFASCDF_one_eq_cdf_map_sq {m : ℝ} (hm : 0 < m)
    {Ω : Fin 1 → ℝ} (hΩ : 0 < Ω 0) (μSq : Fin 1 → ℝ) (x : ℝ) :
    let w : NNReal := Real.toNNReal ((Ω 0) ^ 2)
    branchFASCDF 1 m Ω μSq x =
      cdf ((TauCeti.Probability.nakagamiMeasure m w).map (fun r : ℝ ↦ r ^ 2)) x := by
  intro w
  have hw_val : (w : ℝ) = (Ω 0) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hw_pos_real : (0 : ℝ) < (w : ℝ) := by rw [hw_val]; exact sq_pos_of_pos hΩ
  have hw_pos : 0 < w := by exact_mod_cast hw_pos_real
  have := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hw_pos
  rw [TauCeti.Probability.nakagamiMeasure_map_sq hm hw_pos_real,
    TauCeti.Probability.cdf_gammaMeasure_eq hm (div_pos hm hw_pos_real)]
  by_cases hx : x ≤ 0
  · rw [branchFASCDF_of_nonpos m Ω μSq hx,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hm.le (by exact_mod_cast hw_pos.le)) hx
  · have hx_pos : 0 < x := not_le.mp hx
    rw [branchFASCDF_def, dite_eq_left one_pos, ite_eq_right hx]
    have h0 : (⟨0, one_pos⟩ : Fin 1) = 0 := rfl
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by
      ext k
      fin_cases k
      simp
    dsimp only
    simp only [h0, herase, Finset.prod_empty, mul_one]
    have hA : 0 < m / (Ω 0) ^ 2 := div_pos hm (sq_pos_of_pos hΩ)
    have hint_rw : (∫ r in (0 : ℝ)..Real.sqrt x,
        r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω 0) ^ 2))) =
        ∫ r in (0 : ℝ)..Real.sqrt x,
          r ^ (2 * m - 1) * Real.exp (-((m / (Ω 0) ^ 2) * r ^ 2)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 2
      ring
    rw [hint_rw, Real.integral_rpow_mul_exp_neg_sq hm hA (Real.sqrt_nonneg x),
      Real.sq_sqrt hx_pos.le, TauCeti.regularizedGamma_eq_div, hw_val]
    have hpow : (m / (Ω 0) ^ 2) ^ (-m) = (Ω 0) ^ (2 * m) / m ^ m := by
      rw [Real.div_rpow hm.le (sq_nonneg _), Real.rpow_neg hm.le,
        ← Real.rpow_natCast (Ω 0) 2, ← Real.rpow_mul hΩ.le,
        show ((2 : ℕ) : ℝ) * (-m) = -(2 * m) by push_cast; ring, Real.rpow_neg hΩ.le,
        inv_div_inv]
    rw [hpow]
    have hm_ne : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hΩ_ne : (Ω 0) ^ (2 * m) ≠ 0 := (Real.rpow_pos_of_pos hΩ _).ne'
    have hG_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    field_simp [hm_ne, hΩ_ne, hG_ne]

/-! ### Stage-1 sub-FAS branch small-argument asymptotic (`\eqref{Apeq2}`) -/

private lemma continuous_one_sub_marcumQ_sqrt_sq {m c b : ℝ} (hm : 0 < m) (hc : 0 ≤ c) :
    Continuous fun r : ℝ ↦ 1 - Real.marcumQReal m (Real.sqrt (c * r ^ 2)) b := by
  by_cases hb : b ≤ 0
  · have hconst : (fun r : ℝ ↦ 1 - Real.marcumQReal m (Real.sqrt (c * r ^ 2)) b) = fun _ ↦ 0 :=
      funext fun r ↦ by simp [Real.marcumQReal_of_nonpos_right hm _ hb]
    rw [hconst]
    exact continuous_const
  · have hb_pos : 0 < b := not_le.mp hb
    have hseries : ∀ r : ℝ,
        1 - Real.marcumQReal m (Real.sqrt (c * r ^ 2)) b =
          ∑' n : ℕ, (Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma (m + n) (b ^ 2 / 2) := fun r ↦ by
      rw [Real.one_sub_marcumQReal_eq_tsum hm _ hb_pos.le,
        Real.sq_sqrt (mul_nonneg hc (sq_nonneg r))]
    simp_rw [hseries]
    refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
    let R : ℝ := |r₀| + 1
    let M : ℝ := c * R ^ 2 / 2
    have hcont_term : ∀ n : ℕ, ContinuousOn (fun r : ℝ ↦
        (Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)) (Icc (-R) R) := fun n ↦ by
      have hquad : Continuous fun r : ℝ ↦ c * r ^ 2 / 2 :=
        ((continuous_const.mul (continuous_pow 2)).div_const 2)
      have hnum : Continuous fun r : ℝ ↦
          Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial :=
        (((Real.continuous_exp.comp hquad.neg).mul (hquad.pow n)).div_const _)
      exact (hnum.mul continuous_const).continuousOn
    have hbound : ∀ n : ℕ, ∀ r ∈ Icc (-R) R,
        ‖(Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)‖ ≤ M ^ n / n.factorial := by
      intro n r hr
      have hur : 0 ≤ c * r ^ 2 / 2 := by positivity
      have hr_sq : r ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs r]
        exact pow_le_pow_left₀ (abs_nonneg r) (abs_le.mpr hr) 2
      have hur_le : c * r ^ 2 / 2 ≤ M := by
        dsimp only [M]
        have : c * r ^ 2 ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hr_sq hc
        linarith
      have hreg0 : 0 ≤ TauCeti.regularizedGamma (m + n) (b ^ 2 / 2) :=
        TauCeti.regularizedGamma_nonneg _ _
      have hreg1 : TauCeti.regularizedGamma (m + n) (b ^ 2 / 2) ≤ 1 :=
        TauCeti.regularizedGamma_le_one _ _
      have hexp1 : Real.exp (-(c * r ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hterm0 : 0 ≤ (Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (m + n) (b ^ 2 / 2) :=
        mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hur n))
          (Nat.cast_nonneg _)) hreg0
      rw [Real.norm_of_nonneg hterm0]
      calc (Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
            TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)
          ≤ (1 * M ^ n / n.factorial) * 1 := by
            gcongr
        _ = M ^ n / n.factorial := by ring
    have hcont_on : ContinuousOn (fun r : ℝ ↦
        ∑' n : ℕ, (Real.exp (-(c * r ^ 2 / 2)) * (c * r ^ 2 / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)) (Icc (-R) R) :=
      continuousOn_tsum hcont_term (Real.summable_pow_div_factorial M) hbound
    have hnhds : Icc (-R) R ∈ 𝓝 r₀ := by
      refine Icc_mem_nhds ?_ ?_
      · dsimp only [R]; linarith [neg_abs_le r₀]
      · dsimp only [R]; linarith [le_abs_self r₀]
    exact hcont_on.continuousAt hnhds

private lemma continuous_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous fun r : ℝ ↦ ∏ k ∈ s, f k r := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma intervalIntegrable_branchFASCDF_integrand {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    (Ω : Fin K → ℝ) {μSq : Fin K → ℝ} (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    (x : ℝ) :
    let i₀ : Fin K := ⟨0, hK⟩
    IntervalIntegrable (fun r : ℝ ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          (1 - Real.marcumQReal m
            (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
            (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))) volume 0 (Real.sqrt x) := by
  intro i₀
  have hpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * m - 1)) volume 0 (Real.sqrt x) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * m - 1)
  have hcont : Continuous fun r : ℝ ↦
      Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          (1 - Real.marcumQReal m
            (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
            (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k))))) := by
    have hexp : Continuous fun r : ℝ ↦ Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) :=
      Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div_const _).neg)
    refine hexp.mul (continuous_prod_real _ fun k _ ↦ ?_)
    have hc : 0 ≤ 2 * m * μSq k / ((Ω i₀) ^ 2 * (1 - μSq k)) :=
      div_nonneg (mul_nonneg (by positivity) (hμ0 k))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
    have hrew : (fun r : ℝ ↦ 1 - Real.marcumQReal m
        (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
        (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k))))) =
        fun r : ℝ ↦ 1 - Real.marcumQReal m
          (Real.sqrt ((2 * m * μSq k / ((Ω i₀) ^ 2 * (1 - μSq k))) * r ^ 2))
          (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))) := by
      ext r; congr 3; ring
    rw [hrew]
    exact continuous_one_sub_marcumQ_sqrt_sq hm hc
  exact (hpow.mul_continuousOn hcont.continuousOn).congr_ae
    (ae_of_all _ fun r ↦ by ring)

private lemma intervalIntegrable_apeq1_integrand {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    (Ω μSq : Fin K → ℝ) (x : ℝ) :
    let i₀ : Fin K := ⟨0, hK⟩
    IntervalIntegrable (fun r : ℝ ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1))) volume 0 (Real.sqrt x) := by
  intro i₀
  have hpow : IntervalIntegrable (fun r : ℝ ↦ r ^ (2 * m - 1)) volume 0 (Real.sqrt x) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * m - 1)
  have hcont : Continuous fun r : ℝ ↦
      Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1)) := by
    have hexp : Continuous fun r : ℝ ↦ Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) :=
      Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div_const _).neg)
    refine hexp.mul (continuous_prod_real _ fun k _ ↦ ?_)
    have hexp_k : Continuous fun r : ℝ ↦
        Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) :=
      Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).div_const _).neg)
    exact (continuous_const.mul hexp_k).div_const _
  exact (hpow.mul_continuousOn hcont.continuousOn).congr_ae
    (ae_of_all _ fun r ↦ by ring)

/-- Small-argument asymptotic equivalence of `apeq1Integral` (`\eqref{Apeq1}` → `\eqref{Apeq2}`):
`apeq1Integral hK m Ω μSq ~[𝓝[>] 0] fun x ↦ a0Branch K m Ω μSq * x ^ (K * m)`. -/
theorem apeq1Integral_isEquivalent_nhdsGT_zero {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1) :
    apeq1Integral hK m Ω μSq ~[𝓝[>] 0]
      fun x : ℝ ↦ a0Branch K m Ω μSq * x ^ ((K : ℝ) * m) := by
  let A : ℝ := apeq1Rate hK m Ω μSq
  have hA : 0 < A := apeq1Rate_pos hK hm hΩ hμ0 hμ1
  have hcomp_tend : Tendsto (fun x : ℝ ↦ A * x) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun x hx ↦ mul_pos hA hx⟩
    have hc : ContinuousAt (fun x : ℝ ↦ A * x) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  have hlow := (Real.lowerIncompleteGamma_isEquivalent hm).comp_tendsto hcomp_tend
  let C : ℝ → ℝ := fun x ↦
    a0Branch K m Ω μSq * m * x ^ (((K - 1 : ℕ) : ℝ) * m) * A ^ (-m)
  have hmul := (Asymptotics.IsEquivalent.refl (u := C) (l := 𝓝[>] 0)).mul hlow
  refine (hmul.congr_left (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)).congr_right
    (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
  · exact (apeq1Integral_eq_lowerIncompleteGamma hK hm hΩ hμ0 hμ1 hx).symm
  · have hx_pos : 0 < x := hx
    change a0Branch K m Ω μSq * m * x ^ (((K - 1 : ℕ) : ℝ) * m) * A ^ (-m) *
        ((A * x) ^ m / m) =
      a0Branch K m Ω μSq * x ^ ((K : ℝ) * m)
    have hApow : (A * x) ^ m = A ^ m * x ^ m := Real.mul_rpow hA.le hx_pos.le
    have hAcancel : A ^ (-m) * A ^ m = 1 := by
      rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
    have hxpow : x ^ (((K - 1 : ℕ) : ℝ) * m) * x ^ m = x ^ ((K : ℝ) * m) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      have hK_cast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hK
      calc ((K - 1 : ℕ) : ℝ) * m + m = (((K - 1 : ℕ) : ℝ) + 1) * m := by ring
        _ = (K : ℝ) * m := by rw [hK_cast]
    rw [hApow]
    calc a0Branch K m Ω μSq * m * x ^ (((K - 1 : ℕ) : ℝ) * m) * A ^ (-m) * (A ^ m * x ^ m / m)
        = a0Branch K m Ω μSq * (A ^ (-m) * A ^ m) * (m / m) *
            (x ^ (((K - 1 : ℕ) : ℝ) * m) * x ^ m) := by ring
      _ = a0Branch K m Ω μSq * x ^ ((K : ℝ) * m) := by
          rw [hAcancel, div_self hm.ne', hxpow]
          ring

/-- Non-asymptotic lower envelope bound comparing `branchFASCDF` against `apeq1Integral`:
for `0 ≤ x`,
`exp (-(∑_{k ≠ 0} m / (Ω_k^2 * (1 - μ_k^2))) * x) * apeq1Integral hK m Ω μSq x ≤
branchFASCDF K m Ω μSq x`. -/
theorem exp_neg_mul_apeq1Integral_le_branchFASCDF {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    let i₀ : Fin K := ⟨0, hK⟩
    Real.exp (-((∑ k ∈ Finset.univ.erase i₀, m / ((Ω k) ^ 2 * (1 - μSq k))) * x)) *
        apeq1Integral hK m Ω μSq x ≤
      branchFASCDF K m Ω μSq x := by
  intro i₀
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [apeq1Integral_def]
  · rw [apeq1Integral_def, branchFASCDF_def, dite_eq_left hK,
      ite_eq_right (not_le.mpr hx_pos), ite_eq_right (not_le.mpr hx_pos)]
    dsimp only
    let B : ℝ := ∑ k ∈ Finset.univ.erase i₀, m / ((Ω k) ^ 2 * (1 - μSq k))
    have hpref : 0 ≤ 2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m)) :=
      div_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos hm _).le)
        (mul_nonneg (Real.Gamma_pos_of_pos hm).le (Real.rpow_pos_of_pos (hΩ i₀) _).le)
    let f1 : ℝ → ℝ := fun r ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1))
    let f2 : ℝ → ℝ := fun r ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          (1 - Real.marcumQReal m
            (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
            (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
    change Real.exp (-(B * x)) *
        ((2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f1 r) ≤
      (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f2 r
    rw [show Real.exp (-(B * x)) *
        ((2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f1 r) =
        (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
          (Real.exp (-(B * x)) * ∫ r in (0 : ℝ)..Real.sqrt x, f1 r) by ring,
      ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hpref
    have hint1 : IntervalIntegrable (fun r ↦ Real.exp (-(B * x)) * f1 r) volume 0 (Real.sqrt x) :=
      (intervalIntegrable_apeq1_integrand hK hm Ω μSq x).const_mul (Real.exp (-(B * x)))
    have hint2 : IntervalIntegrable f2 volume 0 (Real.sqrt x) :=
      intervalIntegrable_branchFASCDF_integrand hK hm Ω hμ0 hμ1 x
    refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg x) hint1 hint2 fun r hr ↦ ?_
    dsimp only [f1, f2]
    have hexp_prod : Real.exp (-(B * x)) =
        ∏ k ∈ Finset.univ.erase i₀, Real.exp (-(m * x / ((Ω k) ^ 2 * (1 - μSq k)))) := by
      rw [← Real.exp_sum]
      congr 1
      dsimp only [B]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc Real.exp (-(B * x)) *
          (r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                Real.Gamma (m + 1)))
        = r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            (Real.exp (-(B * x)) *
              ∏ k ∈ Finset.univ.erase i₀,
                ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                  Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                  Real.Gamma (m + 1))) := by ring
      _ = r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              (Real.exp (-(m * x / ((Ω k) ^ 2 * (1 - μSq k)))) *
                ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                  Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                  Real.Gamma (m + 1))) := by
            rw [hexp_prod, ← Finset.prod_mul_distrib]
      _ ≤ r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              (1 - Real.marcumQReal m
                (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
                (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k))))) := by
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_))
              (mul_nonneg (Real.rpow_nonneg hr.1 _) (Real.exp_pos _).le)
            · have hpos : 0 ≤ m * x / ((Ω k) ^ 2 * (1 - μSq k)) :=
                div_nonneg (mul_nonneg hm.le hx_pos.le)
                  (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
              exact mul_nonneg (Real.exp_pos _).le
                (div_nonneg (mul_nonneg (Real.rpow_nonneg hpos _) (Real.exp_pos _).le)
                  (Real.Gamma_pos_of_pos (by positivity)).le)
            · let ak : ℝ := Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))
              let bk : ℝ := Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))
              have hak_sq : ak ^ 2 / 2 = m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)) := by
                dsimp only [ak]
                have hnn : 0 ≤ 2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)) :=
                  div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hμ0 k)) (sq_nonneg r))
                    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
                rw [Real.sq_sqrt hnn]
                ring
              have hbk_sq : bk ^ 2 / 2 = m * x / ((Ω k) ^ 2 * (1 - μSq k)) := by
                dsimp only [bk]
                have hnn : 0 ≤ 2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)) :=
                  div_nonneg (mul_nonneg (by positivity) hx_pos.le)
                    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
                rw [Real.sq_sqrt hnn]
                ring
              have hbk_nonneg : 0 ≤ bk := Real.sqrt_nonneg _
              have hlow := Real.exp_mul_rpow_le_one_sub_marcumQReal hm ak hbk_nonneg
              rw [hak_sq, hbk_sq] at hlow
              exact (show Real.exp (-(m * x / ((Ω k) ^ 2 * (1 - μSq k)))) *
                  ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                    Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                    Real.Gamma (m + 1)) =
                Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) *
                  Real.exp (-(m * x / ((Ω k) ^ 2 * (1 - μSq k)))) *
                  ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) by ring).trans_le
                hlow

/-- Non-asymptotic upper envelope bound comparing `branchFASCDF` against `apeq1Integral`:
for `0 ≤ x`,
`branchFASCDF K m Ω μSq x ≤
exp ((∑_{k ≠ 0} m^2 * μ_k^2 / (Ω_0^2 * Ω_k^2 * (1 - μ_k^2)^2)) * x^2) *
apeq1Integral hK m Ω μSq x`. -/
theorem branchFASCDF_le_exp_mul_apeq1Integral {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    let i₀ : Fin K := ⟨0, hK⟩
    branchFASCDF K m Ω μSq x ≤
      Real.exp ((∑ k ∈ Finset.univ.erase i₀,
          m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) * x ^ 2) *
        apeq1Integral hK m Ω μSq x := by
  intro i₀
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [apeq1Integral_def]
  · rw [apeq1Integral_def, branchFASCDF_def, dite_eq_left hK,
      ite_eq_right (not_le.mpr hx_pos), ite_eq_right (not_le.mpr hx_pos)]
    dsimp only
    let D : ℝ := ∑ k ∈ Finset.univ.erase i₀,
      m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)
    have hpref : 0 ≤ 2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m)) :=
      div_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos hm _).le)
        (mul_nonneg (Real.Gamma_pos_of_pos hm).le (Real.rpow_pos_of_pos (hΩ i₀) _).le)
    let f1 : ℝ → ℝ := fun r ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          (1 - Real.marcumQReal m
            (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
            (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
    let f2 : ℝ → ℝ := fun r ↦
      r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
        ∏ k ∈ Finset.univ.erase i₀,
          ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
            Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
            Real.Gamma (m + 1))
    change (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f1 r ≤
      Real.exp (D * x ^ 2) *
        ((2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f2 r)
    have hrw : Real.exp (D * x ^ 2) *
        ((2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) * ∫ r in (0 : ℝ)..Real.sqrt x, f2 r) =
        (2 * m ^ m / (Real.Gamma m * (Ω i₀) ^ (2 * m))) *
          ∫ r in (0 : ℝ)..Real.sqrt x, Real.exp (D * x ^ 2) * f2 r := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hrw]
    refine mul_le_mul_of_nonneg_left ?_ hpref
    have hint1 : IntervalIntegrable f1 volume 0 (Real.sqrt x) :=
      intervalIntegrable_branchFASCDF_integrand hK hm Ω hμ0 hμ1 x
    have hint2 : IntervalIntegrable (fun r ↦ Real.exp (D * x ^ 2) * f2 r) volume 0 (Real.sqrt x) :=
      (intervalIntegrable_apeq1_integrand hK hm Ω μSq x).const_mul (Real.exp (D * x ^ 2))
    refine intervalIntegral.integral_mono_on (Real.sqrt_nonneg x) hint1 hint2 fun r hr ↦ ?_
    dsimp only [f1, f2]
    have hr_sq : r ^ 2 ≤ x := by
      have hsq : r ^ 2 ≤ (Real.sqrt x) ^ 2 :=
        pow_le_pow_left₀ hr.1 hr.2 2
      rwa [Real.sq_sqrt hx_pos.le] at hsq
    have hexp_prod : Real.exp (D * x ^ 2) =
        ∏ k ∈ Finset.univ.erase i₀,
          Real.exp (m ^ 2 * μSq k * x ^ 2 / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) := by
      rw [← Real.exp_sum]
      congr 1
      dsimp only [D]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    calc r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
          ∏ k ∈ Finset.univ.erase i₀,
            (1 - Real.marcumQReal m
              (Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))))
              (Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))))
        ≤ r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
            ∏ k ∈ Finset.univ.erase i₀,
              (((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                Real.Gamma (m + 1)) *
                Real.exp (m ^ 2 * μSq k * x ^ 2 /
                  ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_))
            (mul_nonneg (Real.rpow_nonneg hr.1 _) (Real.exp_pos _).le)
          · exact sub_nonneg.mpr (Real.marcumQReal_le_one m _ _)
          · let ak : ℝ := Real.sqrt (2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))
            let bk : ℝ := Real.sqrt (2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)))
            have hak_nn : 0 ≤ 2 * m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)) :=
              div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hμ0 k)) (sq_nonneg r))
                (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
            have hbk_nn : 0 ≤ 2 * m * x / ((Ω k) ^ 2 * (1 - μSq k)) :=
              div_nonneg (mul_nonneg (by positivity) hx_pos.le)
                (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
            have hak_sq : ak ^ 2 / 2 = m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)) := by
              dsimp only [ak]; rw [Real.sq_sqrt hak_nn]; ring
            have hbk_sq : bk ^ 2 / 2 = m * x / ((Ω k) ^ 2 * (1 - μSq k)) := by
              dsimp only [bk]; rw [Real.sq_sqrt hbk_nn]; ring
            have hab_le : ak ^ 2 * bk ^ 2 / 4 ≤
                m ^ 2 * μSq k * x ^ 2 / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2) := by
              have hprod_eq : ak ^ 2 * bk ^ 2 / 4 = (ak ^ 2 / 2) * (bk ^ 2 / 2) := by ring
              rw [hprod_eq, hak_sq, hbk_sq]
              have hcoef : 0 ≤ m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2) :=
                div_nonneg (mul_nonneg (sq_nonneg m) (hμ0 k))
                  (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
              calc (m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k))) *
                    (m * x / ((Ω k) ^ 2 * (1 - μSq k)))
                  = (m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) *
                      (r ^ 2 * x) := by
                    have hΩ0_ne : (Ω i₀) ^ 2 ≠ 0 := (sq_pos_of_pos (hΩ i₀)).ne'
                    have hΩk_ne : (Ω k) ^ 2 ≠ 0 := (sq_pos_of_pos (hΩ k)).ne'
                    have h1μ_ne : 1 - μSq k ≠ 0 := (sub_pos.mpr (hμ1 k)).ne'
                    field_simp [hΩ0_ne, hΩk_ne, h1μ_ne]
                _ ≤ (m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) *
                      (x * x) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hr_sq hx_pos.le) hcoef
                _ = m ^ 2 * μSq k * x ^ 2 /
                      ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2) := by ring
            have hbk_nonneg : 0 ≤ bk := Real.sqrt_nonneg _
            have hup := Real.one_sub_marcumQReal_le_exp_mul_rpow hm ak hbk_nonneg
            rw [hak_sq, hbk_sq] at hup
            have hexp_le : Real.exp (ak ^ 2 * bk ^ 2 / 4) ≤
                Real.exp (m ^ 2 * μSq k * x ^ 2 /
                  ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) :=
              Real.exp_le_exp.mpr hab_le
            have hmx_nn : 0 ≤ m * x / ((Ω k) ^ 2 * (1 - μSq k)) :=
              div_nonneg (mul_nonneg hm.le hx_pos.le)
                (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hμ1 k).le))
            have hbase_nn : 0 ≤ Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) *
                ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) :=
              mul_nonneg (Real.exp_pos _).le
                (div_nonneg (Real.rpow_nonneg hmx_nn _)
                  (Real.Gamma_pos_of_pos (by positivity)).le)
            calc 1 - Real.marcumQReal m ak bk
                ≤ Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) *
                    ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) *
                    Real.exp (ak ^ 2 * bk ^ 2 / 4) := hup
              _ ≤ Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) *
                    ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m / Real.Gamma (m + 1)) *
                    Real.exp (m ^ 2 * μSq k * x ^ 2 /
                      ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hexp_le hbase_nn
              _ = ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                    Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                    Real.Gamma (m + 1)) *
                    Real.exp (m ^ 2 * μSq k * x ^ 2 /
                      ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)) := by ring
      _ = Real.exp (D * x ^ 2) *
            (r ^ (2 * m - 1) * Real.exp (-(m * r ^ 2 / (Ω i₀) ^ 2)) *
              ∏ k ∈ Finset.univ.erase i₀,
                ((m * x / ((Ω k) ^ 2 * (1 - μSq k))) ^ m *
                  Real.exp (-(m * μSq k * r ^ 2 / ((Ω i₀) ^ 2 * (1 - μSq k)))) /
                  Real.Gamma (m + 1))) := by
            rw [Finset.prod_mul_distrib, ← hexp_prod]
            ring

/-- **Stage-1 branch CDF small-argument asymptotic (`\eqref{Apeq2}`)**:
for `0 < K`, `0 < m`, `0 < Ω k`, and `0 ≤ μSq k < 1`,
`branchFASCDF K m Ω μSq ~[𝓝[>] 0] fun x ↦ a0Branch K m Ω μSq * x ^ (K * m)`. -/
theorem branchFASCDF_isEquivalent_nhdsGT_zero {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1) :
    branchFASCDF K m Ω μSq ~[𝓝[>] 0]
      fun x : ℝ ↦ a0Branch K m Ω μSq * x ^ ((K : ℝ) * m) := by
  let i₀ : Fin K := ⟨0, hK⟩
  let B : ℝ := ∑ k ∈ Finset.univ.erase i₀, m / ((Ω k) ^ 2 * (1 - μSq k))
  let D : ℝ := ∑ k ∈ Finset.univ.erase i₀,
    m ^ 2 * μSq k / ((Ω i₀) ^ 2 * (Ω k) ^ 2 * (1 - μSq k) ^ 2)
  have heq_I1 : branchFASCDF K m Ω μSq ~[𝓝[>] 0] apeq1Integral hK m Ω μSq := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    change Tendsto (fun x : ℝ ↦ branchFASCDF K m Ω μSq x / apeq1Integral hK m Ω μSq x)
      (𝓝[>] 0) (𝓝 1)
    have hlow_lim : Tendsto (fun x : ℝ ↦ Real.exp (-(B * x))) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-(B * x))) 0 :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    have hup_lim : Tendsto (fun x : ℝ ↦ Real.exp (D * x ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (D * x ^ 2)) 0 :=
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt
      simpa using hc.continuousWithinAt.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      have hI1_pos : 0 < apeq1Integral hK m Ω μSq x := by
        rw [apeq1Integral_eq_lowerIncompleteGamma hK hm hΩ hμ0 hμ1 hx_pos]
        have ha0 := a0Branch_pos hK hm hΩ hμ1
        have hA := apeq1Rate_pos hK hm hΩ hμ0 hμ1
        have hlow_pos : 0 < TauCeti.lowerIncompleteGamma m (apeq1Rate hK m Ω μSq * x) :=
          (Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma hm (mul_pos hA hx_pos).le).trans_lt'
            (mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos (mul_pos hA hx_pos) _) hm))
        exact mul_pos (mul_pos (mul_pos (mul_pos ha0 hm)
          (Real.rpow_pos_of_pos hx_pos _)) (Real.rpow_pos_of_pos hA _)) hlow_pos
      rw [le_div_iff₀ hI1_pos]
      exact exp_neg_mul_apeq1Integral_le_branchFASCDF hK hm hΩ hμ0 hμ1 hx_pos.le
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_pos : 0 < x := hx
      have hI1_pos : 0 < apeq1Integral hK m Ω μSq x := by
        rw [apeq1Integral_eq_lowerIncompleteGamma hK hm hΩ hμ0 hμ1 hx_pos]
        have ha0 := a0Branch_pos hK hm hΩ hμ1
        have hA := apeq1Rate_pos hK hm hΩ hμ0 hμ1
        have hlow_pos : 0 < TauCeti.lowerIncompleteGamma m (apeq1Rate hK m Ω μSq * x) :=
          (Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma hm (mul_pos hA hx_pos).le).trans_lt'
            (mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos (mul_pos hA hx_pos) _) hm))
        exact mul_pos (mul_pos (mul_pos (mul_pos ha0 hm)
          (Real.rpow_pos_of_pos hx_pos _)) (Real.rpow_pos_of_pos hA _)) hlow_pos
      rw [div_le_iff₀ hI1_pos]
      exact branchFASCDF_le_exp_mul_apeq1Integral hK hm hΩ hμ0 hμ1 hx_pos.le
  exact heq_I1.trans (apeq1Integral_isEquivalent_nhdsGT_zero hK hm hΩ hμ0 hμ1)

/-! ### Stage-1 Gamma CDF matching (`\eqref{eq10b}`, `\eqref{eq10c}`, `\eqref{Apeq3}`) -/

/-- Algebraic calibration identity `a_{0,j} = 1 / (Γ(α_j + 1) * β_j^{α_j})` (`\eqref{eq10b}`,
`\eqref{Apeq3}`). -/
theorem inv_gamma_add_one_mul_betaBranch_rpow {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ1 : ∀ k, μSq k < 1) :
    (Real.Gamma (alphaBranch K m + 1) *
      (betaBranch K m Ω μSq) ^ (alphaBranch K m))⁻¹ = a0Branch K m Ω μSq := by
  let α := alphaBranch K m
  have hα : 0 < α := alphaBranch_pos hK hm
  have ha0 : 0 < a0Branch K m Ω μSq := a0Branch_pos hK hm hΩ hμ1
  have hbase_pos : 0 < 1 / (Real.Gamma α * a0Branch K m Ω μSq * α) :=
    div_pos one_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos hα) ha0) hα)
  have hpow : (betaBranch K m Ω μSq) ^ α =
      1 / (Real.Gamma α * a0Branch K m Ω μSq * α) := by
    rw [betaBranch_def, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hpow, Real.Gamma_add_one hα.ne']
  have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hG_ne, hα.ne', ha0.ne']

/-- Asymptotic expansion of the Stage-1 matched Gamma CDF `\widetilde{F}_{g_j^{FAS}}`
(`\eqref{Apeq3}`). -/
theorem cdf_gammaScaleMeasure_branch_isEquivalent {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ1 : ∀ k, μSq k < 1) :
    cdf (gammaScaleMeasure (alphaBranch K m) (betaBranch K m Ω μSq)) ~[𝓝[>] 0]
      fun x : ℝ ↦ a0Branch K m Ω μSq * x ^ (alphaBranch K m) := by
  have hα := alphaBranch_pos hK hm
  have hβ := betaBranch_pos hK hm hΩ hμ1
  refine (cdf_gammaScaleMeasure_isEquivalent_nhdsGT_zero hα hβ).congr_right
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [div_eq_inv_mul, inv_gamma_add_one_mul_betaBranch_rpow hK hm hΩ hμ1]

/-- **Stage-1 asymptotic Gamma matching (`\eqref{eq10b}`, `\eqref{eq10c}`, `\eqref{Apeq3}`)**:
`branchFASCDF K m Ω μSq` and the matched Gamma CDF
`cdf (gammaScaleMeasure (alphaBranch K m) (betaBranch K m Ω μSq))` are asymptotically equivalent
as `x → 0⁺`. -/
theorem branchFASCDF_isEquivalent_gammaScaleMeasure {K : ℕ} (hK : 0 < K) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1) :
    branchFASCDF K m Ω μSq ~[𝓝[>] 0]
      cdf (gammaScaleMeasure (alphaBranch K m) (betaBranch K m Ω μSq)) := by
  have h1 := (branchFASCDF_isEquivalent_nhdsGT_zero hK hm hΩ hμ0 hμ1).congr_right
    (Eventually.of_forall fun x ↦ by rw [← alphaBranch_def])
  exact h1.trans (cdf_gammaScaleMeasure_branch_isEquivalent hK hm hΩ hμ1).symm

/-- **High-SNR non-diversity FAS outage probability asymptotic (`\eqref{eq5}`)**:
as `γBar → ∞` for fixed `0 < γTh`, `nonDiversityFASOP L m Ω μSq γBar γTh` is asymptotically
equivalent to `a0Branch L m Ω μSq * (γTh / γBar) ^ (L * m)`. -/
theorem nonDiversityFASOP_isEquivalent_atTop {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {Ω μSq : Fin L → ℝ} (hΩ : ∀ k, 0 < Ω k) (hμ0 : ∀ k, 0 ≤ μSq k) (hμ1 : ∀ k, μSq k < 1)
    {γTh : ℝ} (hγTh : 0 < γTh) :
    (fun γBar : ℝ ↦ nonDiversityFASOP L m Ω μSq γBar γTh) ~[atTop]
      (fun γBar : ℝ ↦ a0Branch L m Ω μSq * (γTh / γBar) ^ ((L : ℝ) * m)) := by
  have hdiv_tend : Tendsto (fun γBar : ℝ ↦ γTh / γBar) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    exact div_pos hγTh hγ
  have hcomp := (branchFASCDF_isEquivalent_nhdsGT_zero hL hm hΩ hμ0 hμ1).comp_tendsto hdiv_tend
  refine hcomp.congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
  exact (nonDiversityFASOP_eq_branchFASCDF L m Ω μSq hγ γTh).symm

end Papers.arxiv_2309_08441

end
