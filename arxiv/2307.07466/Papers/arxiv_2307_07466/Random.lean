module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.GPMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Random Setting: Expected Scale-Estimator Rates for Fractional Brownian Priors

This module formalizes Theorems 11, 12, and 15 in Section 4.2,
Section 4.3, Section 7.3, and
Section 7.4 of `arXiv:2307.07466v3`:

1. **Expected LOO-CV rate**:
   $\mathbb{E}[\hat{\sigma}_{\mathrm{CV}}^2] = \Theta(N^{1 - \min\{2(l + H), 3\}})$ across
   $l \in \{0, 1\}$ and $0 < H < 1$ on quasi-uniform partitions.
2. **Expected ML rate**:
   $\mathbb{E}[\hat{\sigma}_{\mathrm{ML}}^2] = \Theta(N^{1 - \min\{2(l + H), 2\}})$ across
   $l \in \{0, 1\}$ and $0 < H < 1$ on quasi-uniform partitions.
3. **Expected ICV rate**:
   $\mathbb{E}[\hat{\sigma}_{\mathrm{ICV}}^2] = \Theta(N^{1 - \min\{2(l + H), 4\}})$ across
   $l \in \{0, 1\}$ and $0 < H < 1$ on quasi-uniform partitions.

## Main declarations

* `Papers.arxiv_2307_07466.cvExpRateExp`, `Papers.arxiv_2307_07466.mlExpRateExp`,
  `Papers.arxiv_2307_07466.icvExpRateExp`.
* `Papers.arxiv_2307_07466.expectedSigmaSqCV_isTheta_of_gpPrior`.
* `Papers.arxiv_2307_07466.expectedSigmaSqML_isTheta_of_gpPrior`.
* `Papers.arxiv_2307_07466.expectedSigmaSqICV_isTheta_of_gpPrior`.

## Source correspondence

* `main.tex`:
  * `\label{res:holder-spaces-exp}` (`main.tex:700-715`, proof `main.tex:1305-1411`):
    `expectedSigmaSqCV_isTheta_of_gpPrior`.
  * `\label{res:holder-spaces-exp-ml}` (`main.tex:720-734`, proof `main.tex:1418-1437`):
    `expectedSigmaSqML_isTheta_of_gpPrior`.
  * `\label{res:holder-spaces-icv-exp}` (`main.tex:812-826`, proof `main.tex:1458-1470`):
    `expectedSigmaSqICV_isTheta_of_gpPrior`.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 1. Expected rate exponents -/

section RateExponents

/-- Expected polynomial rate exponent $1 - \min\{2(l + H), 3\}$ for the leave-one-out
cross-validation scale estimator under `gpPriorKernel l H`. -/
noncomputable def cvExpRateExp (l : ℕ) (H : ℝ) : ℝ :=
  1 - min (2 * ((l : ℝ) + H)) 3

/-- Expected polynomial rate exponent $1 - \min\{2(l + H), 2\}$ for the maximum-likelihood scale
estimator under `gpPriorKernel l H`. -/
noncomputable def mlExpRateExp (l : ℕ) (H : ℝ) : ℝ :=
  1 - min (2 * ((l : ℝ) + H)) 2

/-- Expected polynomial rate exponent $1 - \min\{2(l + H), 4\}$ for the interior cross-validation
scale estimator under `gpPriorKernel l H`. -/
noncomputable def icvExpRateExp (l : ℕ) (H : ℝ) : ℝ :=
  1 - min (2 * ((l : ℝ) + H)) 4

lemma cvExpRateExp_zero {H : ℝ} (hH : H ≤ 3 / 2) :
    cvExpRateExp 0 H = 1 - 2 * H := by
  rw [cvExpRateExp, Nat.cast_zero, zero_add, min_eq_left (by linarith)]

lemma cvExpRateExp_one_le {H : ℝ} (hH : H ≤ 1 / 2) :
    cvExpRateExp 1 H = -1 - 2 * H := by
  rw [cvExpRateExp, Nat.cast_one, min_eq_left (by linarith)]; ring

lemma cvExpRateExp_one_ge {H : ℝ} (hH : 1 / 2 ≤ H) :
    cvExpRateExp 1 H = -2 := by
  rw [cvExpRateExp, Nat.cast_one, min_eq_right (by linarith)]; ring

lemma mlExpRateExp_zero {H : ℝ} (hH : H ≤ 1) :
    mlExpRateExp 0 H = 1 - 2 * H := by
  rw [mlExpRateExp, Nat.cast_zero, zero_add, min_eq_left (by linarith)]

lemma mlExpRateExp_one {H : ℝ} (hH : 0 ≤ H) :
    mlExpRateExp 1 H = -1 := by
  rw [mlExpRateExp, Nat.cast_one, min_eq_right (by linarith)]; ring

lemma icvExpRateExp_zero {H : ℝ} (hH : H ≤ 2) :
    icvExpRateExp 0 H = 1 - 2 * H := by
  rw [icvExpRateExp, Nat.cast_zero, zero_add, min_eq_left (by linarith)]

lemma icvExpRateExp_one {H : ℝ} (hH : H ≤ 1) :
    icvExpRateExp 1 H = -1 - 2 * H := by
  rw [icvExpRateExp, Nat.cast_one, min_eq_left (by linarith)]; ring

end RateExponents

/-! ### 2. Expected rates for ML, ICV, and LOO-CV estimators -/

section ExpectedRates

/-- Expected maximum-likelihood scale-estimator rate under `gpPriorKernel l H` on quasi-uniform
partitions: for $l \in \{0, 1\}$ and $0 < H < 1$,
$\mathbb{E}[\hat{\sigma}_{\mathrm{ML}}^2] = \Theta(N^{1 - \min\{2(l + H), 2\}})$. -/
theorem expectedSigmaSqML_isTheta_of_gpPrior {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ mlExpRateExp l H) := by
  obtain ⟨C, hC, _⟩ := hqu
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.1
  rcases hl with rfl | rfl
  · -- Case `l = 0`: `E[sigmaSqML] = (1 / N) * ∑_n Δx_n^{2H - 1} = Θ(N^{1 - 2H})`
    rw [mlExpRateExp_zero hH1.le]
    have hK0 : gpPriorKernel 0 H 0 0 = 0 := by
      simp [gpPriorKernel_zero le_rfl le_rfl, fbmKernel_def,
        Real.zero_rpow (by positivity : 2 * H ≠ 0)]
    let q : ℝ := 2 * H - 1
    let c_lo : ℝ := if q ≤ 0 then (C * T) ^ q else (T / C) ^ q
    let c_hi : ℝ := if q ≤ 0 then (T / C) ^ q else (C * T) ^ q
    have hc_lo : 0 < c_lo := by dsimp [c_lo]; split_ifs <;> positivity
    have hc_hi : 0 < c_hi := by dsimp [c_hi]; split_ifs <;> positivity
    have hformula (N : ℕ) (hN : 1 ≤ N) :
        ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P =
          (∑ n : Fin N, (stepSize (grid N) n) ^ q) / (N : ℝ) := by
      have hPN := hgrid N hN
      rw [(integral_sigmaSqML_eq (obsPts_pos hPN) (strictMono_obsPts hPN) hf hK0).2]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1]
      have ha : 0 ≤ grid N n.castSucc := (mem_Icc_of_isIntervalPartition hPN n.castSucc).1
      have hab : grid N n.castSucc ≤ grid N n.succ :=
        (hPN.1 Fin.castSucc_lt_succ).le
      have hs_pos : 0 < stepSize (grid N) n := stepSize_pos hPN n
      rw [integral_increment_sq_fbm hH0 hf ha hab, ← stepSize_apply]
      have hp : stepSize (grid N) n ^ (2 * H) = stepSize (grid N) n ^ q * stepSize (grid N) n := by
        rw [← Real.rpow_add_one hs_pos.ne']; congr 1; dsimp [q]; ring
      rw [hp, mul_div_cancel_right₀ _ hs_pos.ne']
    refine isTheta_of_eventually_bounds hc_lo hc_hi 1 le_rfl (fun N hN ↦ ?_) (fun N hN ↦ ?_)
    · rw [hformula N hN]
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum : ∑ _n : Fin N, c_lo * (N : ℝ) ^ (-q) ≤
          ∑ n : Fin N, (stepSize (grid N) n) ^ q :=
        Finset.sum_le_sum fun n _ ↦
          (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN hgrid hC q n).1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show -q = 1 - 2 * H by dsimp [q]; ring] at hsum
      exact (le_div_iff₀ hNR).mpr (by linarith)
    · rw [hformula N hN]
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum : ∑ n : Fin N, (stepSize (grid N) n) ^ q ≤
          ∑ _n : Fin N, c_hi * (N : ℝ) ^ (-q) :=
        Finset.sum_le_sum fun n _ ↦
          (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN hgrid hC q n).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show -q = 1 - 2 * H by dsimp [q]; ring] at hsum
      exact (div_le_iff₀ hNR).mpr (by linarith)
  · -- Case `l = 1`: telescoping gives `T^{2H+1}/(2(2H+1)N) ≤ E[sigmaSqML] ≤ T^{2H+1}/((2H+1)N)`
    rw [mlExpRateExp_one hH0.le]
    have hK0 : gpPriorKernel 1 H 0 0 = 0 := by
      rw [gpPriorKernel_one le_rfl le_rfl, ifbmKernel_zero]
    let c₁ : ℝ := T ^ (2 * H + 1) / (2 * (2 * H + 1))
    let c₂ : ℝ := T ^ (2 * H + 1) / (2 * H + 1)
    have hc₁ : 0 < c₁ := by positivity
    have hc₂ : 0 < c₂ := by positivity
    have hformula (N : ℕ) (hN : 1 ≤ N) :
        ∫ ω, sigmaSqML (obsPts (grid N)) (f · ω) ∂P =
          (T ^ (2 * H + 1) -
            (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1))) /
            ((2 * H + 1) * (N : ℝ)) := by
      have hPN := hgrid N hN
      rw [(integral_sigmaSqML_eq (obsPts_pos hPN) (strictMono_obsPts hPN) hf hK0).2]
      have hterm (n : Fin N) :
          (∫ ω, (f (extPt (obsPts (grid N)) n.succ) ω -
            f (extPt (obsPts (grid N)) n.castSucc) ω) ^ 2 ∂P) /
              extStep (obsPts (grid N)) n =
            ((grid N n.succ) ^ (2 * H + 1) - (grid N n.castSucc) ^ (2 * H + 1) -
              (stepSize (grid N) n) ^ (2 * H + 1) / (2 * (H + 1))) / (2 * H + 1) := by
        rw [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1]
        have ha : 0 ≤ grid N n.castSucc := (mem_Icc_of_isIntervalPartition hPN n.castSucc).1
        have hab : grid N n.castSucc ≤ grid N n.succ :=
          (hPN.1 Fin.castSucc_lt_succ).le
        have hs_pos : 0 < stepSize (grid N) n := stepSize_pos hPN n
        rw [integral_increment_sq_ifbm hH0 hf ha hab, ← stepSize_apply]
        field_simp [hs_pos.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]
      simp_rw [hterm, ← Finset.sum_div]
      have htel : ∑ n : Fin N,
          ((grid N n.succ) ^ (2 * H + 1) - (grid N n.castSucc) ^ (2 * H + 1)) =
          T ^ (2 * H + 1) := by
        let g (k : ℕ) : ℝ :=
          if hk : k < N + 1 then (grid N ⟨k, hk⟩) ^ (2 * H + 1) else 0
        have htg (n : Fin N) :
            (grid N n.succ) ^ (2 * H + 1) - (grid N n.castSucc) ^ (2 * H + 1) =
              g (n.1 + 1) - g n.1 := by
          dsimp [g]
          simp [Nat.succ_lt_succ n.2, Nat.lt_succ_of_lt n.2]
          rfl
        simp_rw [htg]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) N, Finset.sum_range_sub g N]
        have hlast_eq : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
        dsimp [g]
        simp [Nat.lt_succ_self N, hlast_eq, hPN.2.1, hPN.2.2,
          Real.zero_rpow (by positivity : 2 * H + 1 ≠ 0)]
      rw [Finset.sum_sub_distrib, htel, ← Finset.sum_div, div_div]
    refine isTheta_of_eventually_bounds hc₁ hc₂ 1 le_rfl (fun N hN ↦ ?_) (fun N hN ↦ ?_)
    · rw [hformula N hN, Real.rpow_neg_one]
      have hPN := hgrid N hN
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum_le : ∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1) ≤ T ^ (2 * H + 1) := by
        calc ∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)
            ≤ ∑ n : Fin N, stepSize (grid N) n * T ^ (2 * H) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hs_pos : 0 < stepSize (grid N) n := stepSize_pos hPN n
              have hs_le : stepSize (grid N) n ≤ T := by
                have := (mem_Icc_of_isIntervalPartition hPN n.castSucc).1
                have := (mem_Icc_of_isIntervalPartition hPN n.succ).2
                rw [stepSize_apply]; linarith
              rw [show (2 * H + 1 : ℝ) = 1 + 2 * H by ring,
                Real.rpow_one_add' hs_pos.le (by positivity)]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le (by positivity))
                hs_pos.le
          _ = T ^ (2 * H + 1) := by
              rw [← Finset.sum_mul, sum_stepSize hPN,
                ← Real.rpow_one_add' hT.le (by positivity)]
              congr 1; ring
      have h12 : (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1)) ≤
          T ^ (2 * H + 1) / 2 := by
        calc (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1))
            ≤ T ^ (2 * H + 1) / (2 * (H + 1)) :=
              div_le_div_of_nonneg_right hsum_le (by positivity)
          _ ≤ T ^ (2 * H + 1) / 2 :=
              div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
      have hnum : T ^ (2 * H + 1) / 2 ≤
          T ^ (2 * H + 1) -
            (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1)) := by linarith
      calc c₁ * (N : ℝ)⁻¹
          = (T ^ (2 * H + 1) / 2) / ((2 * H + 1) * (N : ℝ)) := by
            dsimp [c₁]; field_simp [hNR.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]
        _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
    · rw [hformula N hN, Real.rpow_neg_one]
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hnn : 0 ≤ (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1)) :=
        div_nonneg (Finset.sum_nonneg fun n _ ↦
          Real.rpow_nonneg (stepSize_pos (hgrid N hN) n).le _) (by positivity)
      calc (T ^ (2 * H + 1) -
            (∑ n : Fin N, (stepSize (grid N) n) ^ (2 * H + 1)) / (2 * (H + 1))) /
              ((2 * H + 1) * (N : ℝ))
          ≤ T ^ (2 * H + 1) / ((2 * H + 1) * (N : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = c₂ * (N : ℝ)⁻¹ := by
            dsimp [c₂]; field_simp [hNR.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]

/-- Exact expectation formula and sandwich bounds for `cvInteriorSum` under `gpPriorKernel l H` on
quasi-uniform partitions for $N \ge 3$. -/
private lemma integral_cvInteriorSum_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T C : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hC : IsQuasiUniformWith C grid)
    {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (N : ℕ), 3 ≤ N →
      c₁ * (N : ℝ) ^ icvExpRateExp l H ≤ ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P ∧
        ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P ≤ c₂ * (N : ℝ) ^ icvExpRateExp l H := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.1
  rcases hl with rfl | rfl
  · -- `l = 0`: each interior term expectation is `u^{2H-1} + v^{2H-1} - (u + v)^{2H-1}`
    let q : ℝ := 2 * H - 1
    have hq_lt : q < 1 := by dsimp [q]; linarith
    let k_lo : ℝ := if q ≤ 0 then (C * T) ^ q else (2 - 2 ^ q) * (T / C) ^ q
    let k_hi : ℝ := 2 * (if q ≤ 0 then (T / C) ^ q else (C * T) ^ q)
    have hk_lo : 0 < k_lo := by
      dsimp [k_lo]; split_ifs with hq0
      · positivity
      · have h2 : (2 : ℝ) ^ q < 2 := by
          simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq_lt
        exact mul_pos (by linarith) (by positivity)
    have hk_hi : 0 < k_hi := by dsimp [k_hi]; split_ifs <;> positivity
    refine ⟨k_lo / 3, by positivity, k_hi, hk_hi, fun N hN3 ↦ ?_⟩
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    have hPN := hgrid N hN1
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [icvExpRateExp_zero (by linarith)]
    have hIntTerm (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
        Integrable (fun ω ↦ cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1) P ∧
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P =
            (stepSize (grid N) n) ^ q + (stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ q -
              (stepSize (grid N) n + stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ q := by
      let a := grid N ⟨n.1, by omega⟩
      let u := stepSize (grid N) n
      let v := stepSize (grid N) ⟨n.1 + 1, hn1⟩
      have ha : 0 ≤ a := (mem_Icc_of_isIntervalPartition hPN ⟨n.1, by omega⟩).1
      have hu : 0 < u := stepSize_pos hPN n
      have hv : 0 < v := stepSize_pos hPN ⟨n.1 + 1, hn1⟩
      have hxPrev : obsPts (grid N) ⟨n.1 - 1, by omega⟩ = a := by
        rw [obsPts_apply]; dsimp [a]; congr 1; exact Fin.ext (by dsimp; omega)
      have hxCur : obsPts (grid N) n = a + u := by
        dsimp [a, u]; rw [stepSize_apply, obsPts_apply]
        have hc : n.castSucc = ⟨n.1, by omega⟩ := rfl
        rw [hc]; ring
      have hxNext : obsPts (grid N) ⟨n.1 + 1, hn1⟩ = a + u + v := by
        dsimp [a, u, v]; rw [stepSize_apply, stepSize_apply, obsPts_apply]
        have hc1 : n.castSucc = ⟨n.1, by omega⟩ := rfl
        have hc2 : (⟨n.1 + 1, hn1⟩ : Fin N).castSucc = n.succ := rfl
        rw [hc1, hc2]; ring
      have hterm_eq : (fun ω ↦ cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1) =
          fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 /
            ((v + u) * v * u) := by
        ext ω; rw [cvInteriorTerm_def, hxPrev, hxCur, hxNext]
        have hd1 : a + u - a = u := by ring
        have hd2 : a + u + v - (a + u) = v := by ring
        rw [hd1, hd2]
      have hint_num : Integrable
          (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2) P := by
        have heq3 : (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) -
              v * (f (a + u) ω - f a ω)) ^ 2) =
            fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) *
              f (![a, a + u, a + u + v] i) ω) ^ 2 := by
          ext ω; rw [Fin.sum_univ_three]; simp; ring
        rw [heq3]; exact integrable_linear_comb_sq hf _ _
      refine ⟨hterm_eq ▸ hint_num.div_const _, ?_⟩
      rw [hterm_eq, integral_div, integral_weighted_diff_sq_fbm hH0 hf ha hu hv]
      have hden : (v + u) * v * u ≠ 0 := by positivity
      dsimp [q]; field_simp [hden]; ring
    have hexp_sum : ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P =
        (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0) / (N : ℝ) := by
      have heq : (fun ω ↦ cvInteriorSum (obsPts (grid N)) (f · ω)) =
          fun ω ↦ (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 else 0) / (N : ℝ) :=
        funext fun _ ↦ rfl
      rw [heq, integral_div, integral_finsetSum _ fun n _ ↦ by
        split_ifs with hn
        · exact (hIntTerm n hn.1 hn.2).1
        · exact integrable_zero _ _ _]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hn <;> simp
    rw [hexp_sum]
    let s := T / (C * (N : ℝ))
    let M := C * T / (N : ℝ)
    have hs_pos : 0 < s := by positivity
    have hcell_bounds (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
        k_lo * (N : ℝ) ^ (1 - 2 * H) ≤
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P ∧
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P ≤
            k_hi * (N : ℝ) ^ (1 - 2 * H) := by
      rw [(hIntTerm n hn0 hn1).2]
      rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n with ⟨hsu, huM⟩
      rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC ⟨n.1 + 1, hn1⟩ with ⟨hsv, hvM⟩
      have hgap := rpow_subadd_gap_bounds hq_lt hs_pos hsu hsv huM hvM
      have hpow_s : s ^ q = (T / C) ^ q * (N : ℝ) ^ (1 - 2 * H) := by
        dsimp [s, q]
        rw [show T / (C * (N : ℝ)) = (T / C) * (N : ℝ)⁻¹ by field_simp,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hNR.le,
          ← Real.rpow_neg hNR.le]
        congr 2; ring
      have hpow_M : M ^ q = (C * T) ^ q * (N : ℝ) ^ (1 - 2 * H) := by
        dsimp [M, q]
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
        congr 2; ring
      dsimp [k_lo, k_hi]
      split_ifs with hq0 <;> split_ifs at hgap
      · rw [hpow_M, hpow_s] at hgap; exact ⟨hgap.1, by linarith [hgap.2]⟩
      · rw [hpow_M, hpow_s] at hgap; exact ⟨by linarith [hgap.1], by linarith [hgap.2]⟩
    have hcard_filt : (Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N)).card =
        N - 2 := by
      refine (Finset.card_bij (fun (n : Fin N) _ ↦ n.1 - 1) ?_ ?_ ?_).trans
        (Finset.card_range (N - 2))
      · intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_filter] at ha hb; ext; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨k + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp⟩
    refine ⟨?_, ?_⟩
    · have hsum_lo' : ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (1 - 2 * H)) ≤
          ∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0 := by
        calc ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (1 - 2 * H))
            = ∑ n : Fin N, if 0 < n.1 ∧ n.1 + 1 < N then
                k_lo * (N : ℝ) ^ (1 - 2 * H) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, hcard_filt, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun n _ ↦ by
              split_ifs with hn
              · exact (hcell_bounds n hn.1 hn.2).1
              · exact le_rfl
      have hN_third : (N : ℝ) / 3 ≤ ((N - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
        linarith
      rw [le_div_iff₀ hNR]
      calc (k_lo / 3) * (N : ℝ) ^ (1 - 2 * H) * (N : ℝ)
          = ((N : ℝ) / 3) * (k_lo * (N : ℝ) ^ (1 - 2 * H)) := by ring
        _ ≤ ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (1 - 2 * H)) :=
            mul_le_mul_of_nonneg_right hN_third (by positivity)
        _ ≤ _ := hsum_lo'
    · rw [div_le_iff₀ hNR]
      calc (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0)
          ≤ ∑ _n : Fin N, k_hi * (N : ℝ) ^ (1 - 2 * H) :=
            Finset.sum_le_sum fun n _ ↦ by
              split_ifs with hn
              · exact (hcell_bounds n hn.1 hn.2).2
              · positivity
        _ = k_hi * (N : ℝ) ^ (1 - 2 * H) * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · -- `l = 1`: each interior term expectation is `((u + v)^{2H+1} - u^{2H+1} - v^{2H+1}) / C_H`
    let p : ℝ := 2 * H + 1
    let cH : ℝ := 2 * (H + 1) * (2 * H + 1)
    have hp_gt : 1 < p := by dsimp [p]; linarith
    have hcH : 0 < cH := by positivity
    let k_lo : ℝ := (2 * (2 ^ (2 * H) - 1) * (T / C) ^ p) / cH
    let k_hi : ℝ := ((2 * C * T) ^ p) / cH
    have hk_lo : 0 < k_lo := by
      have h2 : (1 : ℝ) < 2 ^ (2 * H) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by positivity : 0 < 2 * H)
      dsimp [k_lo]; exact div_pos (mul_pos (mul_pos two_pos (by linarith)) (by positivity)) hcH
    have hk_hi : 0 < k_hi := by dsimp [k_hi]; positivity
    refine ⟨k_lo / 3, by positivity, k_hi, hk_hi, fun N hN3 ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hPN := hgrid N hN1
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [icvExpRateExp_one hH1.le]
    have hIntTerm (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
        Integrable (fun ω ↦ cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1) P ∧
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P =
            ((stepSize (grid N) n + stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p -
              (stepSize (grid N) n) ^ p - (stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p) / cH := by
      let a := grid N ⟨n.1, by omega⟩
      let u := stepSize (grid N) n
      let v := stepSize (grid N) ⟨n.1 + 1, hn1⟩
      have ha : 0 ≤ a := (mem_Icc_of_isIntervalPartition hPN ⟨n.1, by omega⟩).1
      have hu : 0 < u := stepSize_pos hPN n
      have hv : 0 < v := stepSize_pos hPN ⟨n.1 + 1, hn1⟩
      have hxPrev : obsPts (grid N) ⟨n.1 - 1, by omega⟩ = a := by
        rw [obsPts_apply]; dsimp [a]; congr 1; exact Fin.ext (by dsimp; omega)
      have hxCur : obsPts (grid N) n = a + u := by
        dsimp [a, u]; rw [stepSize_apply, obsPts_apply]
        have hc : n.castSucc = ⟨n.1, by omega⟩ := rfl
        rw [hc]; ring
      have hxNext : obsPts (grid N) ⟨n.1 + 1, hn1⟩ = a + u + v := by
        dsimp [a, u, v]; rw [stepSize_apply, stepSize_apply, obsPts_apply]
        have hc1 : n.castSucc = ⟨n.1, by omega⟩ := rfl
        have hc2 : (⟨n.1 + 1, hn1⟩ : Fin N).castSucc = n.succ := rfl
        rw [hc1, hc2]; ring
      have hterm_eq : (fun ω ↦ cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1) =
          fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 /
            ((v + u) * v * u) := by
        ext ω; rw [cvInteriorTerm_def, hxPrev, hxCur, hxNext]
        have hd1 : a + u - a = u := by ring
        have hd2 : a + u + v - (a + u) = v := by ring
        rw [hd1, hd2]
      have hint_num : Integrable
          (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2) P := by
        have heq3 : (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) -
              v * (f (a + u) ω - f a ω)) ^ 2) =
            fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) *
              f (![a, a + u, a + u + v] i) ω) ^ 2 := by
          ext ω; rw [Fin.sum_univ_three]; simp; ring
        rw [heq3]; exact integrable_linear_comb_sq hf _ _
      refine ⟨hterm_eq ▸ hint_num.div_const _, ?_⟩
      rw [hterm_eq, integral_div, integral_weighted_diff_sq_ifbm hH0 hf ha hu hv]
      have hden : (v + u) * v * u ≠ 0 := by positivity
      dsimp [p, cH]; field_simp [hden, hcH.ne']; ring
    have hexp_sum : ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P =
        (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0) / (N : ℝ) := by
      have heq : (fun ω ↦ cvInteriorSum (obsPts (grid N)) (f · ω)) =
          fun ω ↦ (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 else 0) / (N : ℝ) :=
        funext fun _ ↦ rfl
      rw [heq, integral_div, integral_finsetSum _ fun n _ ↦ by
        split_ifs with hn
        · exact (hIntTerm n hn.1 hn.2).1
        · exact integrable_zero _ _ _]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hn <;> simp
    rw [hexp_sum]
    let s := T / (C * (N : ℝ))
    let M := C * T / (N : ℝ)
    have hs_pos : 0 < s := by positivity
    have hcell_bounds (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
        k_lo * (N : ℝ) ^ (-1 - 2 * H) ≤
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P ∧
          ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn0 hn1 ∂P ≤
            k_hi * (N : ℝ) ^ (-1 - 2 * H) := by
      rw [(hIntTerm n hn0 hn1).2]
      rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC n with ⟨hsu, huM⟩
      rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC ⟨n.1 + 1, hn1⟩ with ⟨hsv, hvM⟩
      have hlo_num := rpow_add_sub_ge_of_gt_one hp_gt hs_pos hsu hsv
      rw [show p - 1 = 2 * H by dsimp [p]; ring] at hlo_num
      have hpow_s : s ^ p = (T / C) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
        dsimp [s, p]
        rw [show T / (C * (N : ℝ)) = (T / C) * (N : ℝ)⁻¹ by field_simp,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hNR.le,
          ← Real.rpow_neg hNR.le]
        congr 2; ring
      have hhi_num : (stepSize (grid N) n + stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p -
          (stepSize (grid N) n) ^ p - (stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p ≤
          (2 * M) ^ p := by
        have hu_p : 0 < stepSize (grid N) n := stepSize_pos hPN n
        have hv_p : 0 < stepSize (grid N) ⟨n.1 + 1, hn1⟩ := stepSize_pos hPN ⟨n.1 + 1, hn1⟩
        have h1 : (stepSize (grid N) n + stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p ≤ (2 * M) ^ p :=
          Real.rpow_le_rpow (add_pos hu_p hv_p).le (by linarith) (by dsimp [p]; positivity)
        have h2 : 0 ≤ (stepSize (grid N) n) ^ p := Real.rpow_nonneg hu_p.le _
        have h3 : 0 ≤ (stepSize (grid N) ⟨n.1 + 1, hn1⟩) ^ p := Real.rpow_nonneg hv_p.le _
        linarith
      have hpow_2M : (2 * M) ^ p = (2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
        dsimp [M, p]
        rw [show 2 * (C * T / (N : ℝ)) = (2 * C * T) * (N : ℝ)⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hNR.le,
          ← Real.rpow_neg hNR.le]
        congr 2; ring
      refine ⟨?_, ?_⟩
      · rw [hpow_s] at hlo_num
        calc k_lo * (N : ℝ) ^ (-1 - 2 * H)
            = (2 * (2 ^ (2 * H) - 1) * ((T / C) ^ p * (N : ℝ) ^ (-1 - 2 * H))) / cH := by
              dsimp [k_lo]; ring
          _ ≤ _ := div_le_div_of_nonneg_right hlo_num hcH.le
      · rw [hpow_2M] at hhi_num
        calc _ ≤ ((2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H)) / cH :=
              div_le_div_of_nonneg_right hhi_num hcH.le
          _ = k_hi * (N : ℝ) ^ (-1 - 2 * H) := by dsimp [k_hi]; ring
    have hcard_filt : (Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 + 1 < N)).card =
        N - 2 := by
      refine (Finset.card_bij (fun (n : Fin N) _ ↦ n.1 - 1) ?_ ?_ ?_).trans
        (Finset.card_range (N - 2))
      · intro n hn; rw [Finset.mem_filter] at hn; rw [Finset.mem_range]; omega
      · intro a ha b hb h; rw [Finset.mem_filter] at ha hb; ext; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨k + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp⟩
    refine ⟨?_, ?_⟩
    · have hsum_lo' : ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (-1 - 2 * H)) ≤
          ∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0 := by
        calc ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (-1 - 2 * H))
            = ∑ n : Fin N, if 0 < n.1 ∧ n.1 + 1 < N then
                k_lo * (N : ℝ) ^ (-1 - 2 * H) else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, hcard_filt, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun n _ ↦ by
              split_ifs with hn
              · exact (hcell_bounds n hn.1 hn.2).1
              · exact le_rfl
      have hN_third : (N : ℝ) / 3 ≤ ((N - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN3
        linarith
      rw [le_div_iff₀ hNR]
      calc (k_lo / 3) * (N : ℝ) ^ (-1 - 2 * H) * (N : ℝ)
          = ((N : ℝ) / 3) * (k_lo * (N : ℝ) ^ (-1 - 2 * H)) := by ring
        _ ≤ ((N - 2 : ℕ) : ℝ) * (k_lo * (N : ℝ) ^ (-1 - 2 * H)) :=
            mul_le_mul_of_nonneg_right hN_third (by positivity)
        _ ≤ _ := hsum_lo'
    · rw [div_le_iff₀ hNR]
      calc (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
            ∫ ω, cvInteriorTerm (obsPts (grid N)) (f · ω) n hn.1 hn.2 ∂P else 0)
          ≤ ∑ _n : Fin N, k_hi * (N : ℝ) ^ (-1 - 2 * H) :=
            Finset.sum_le_sum fun n _ ↦ by
              split_ifs with hn
              · exact (hcell_bounds n hn.1 hn.2).2
              · positivity
        _ = k_hi * (N : ℝ) ^ (-1 - 2 * H) * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Expected interior cross-validation scale-estimator rate under `gpPriorKernel l H` on
quasi-uniform partitions: for $l \in \{0, 1\}$ and $0 < H < 1$,
$\mathbb{E}[\hat{\sigma}_{\mathrm{ICV}}^2] = \Theta(N^{1 - \min\{2(l + H), 4\}})$. -/
theorem expectedSigmaSqICV_isTheta_of_gpPrior {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ ∫ ω, sigmaSqICV (obsPts (grid N)) (f · ω) ∂P) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ icvExpRateExp l H) := by
  obtain ⟨C, hC, _⟩ := hqu
  obtain ⟨c₁, hc₁, c₂, hc₂, hbds⟩ :=
    integral_cvInteriorSum_bounds hT hgrid hC hl hH0 hH1 hf
  refine isTheta_of_eventually_bounds hc₁ hc₂ 3 (by omega) (fun N hN3 ↦ ?_) (fun N hN3 ↦ ?_)
  · have hPN := hgrid N (by omega)
    have heq : (fun ω ↦ sigmaSqICV (obsPts (grid N)) (f · ω)) =
        fun ω ↦ cvInteriorSum (obsPts (grid N)) (f · ω) :=
      funext fun ω ↦ sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) (f · ω)
    rw [heq]
    exact (hbds N hN3).1
  · have hPN := hgrid N (by omega)
    have heq : (fun ω ↦ sigmaSqICV (obsPts (grid N)) (f · ω)) =
        fun ω ↦ cvInteriorSum (obsPts (grid N)) (f · ω) :=
      funext fun ω ↦ sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) (f · ω)
    rw [heq]
    exact (hbds N hN3).2

/-- Expected leave-one-out cross-validation scale-estimator rate under `gpPriorKernel l H` on
quasi-uniform partitions: for $l \in \{0, 1\}$ and $0 < H < 1$,
$\mathbb{E}[\hat{\sigma}_{\mathrm{CV}}^2] = \Theta(N^{1 - \min\{2(l + H), 3\}})$. -/
theorem expectedSigmaSqCV_isTheta_of_gpPrior {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ} (hT : 0 < T) {grid : (N : ℕ) → Fin (N + 1) → ℝ}
    (hgrid : ∀ N ≥ 1, IsIntervalPartition T N (grid N)) (hqu : IsQuasiUniform grid)
    {l : ℕ} (hl : l = 0 ∨ l = 1) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {f : ℝ → Ω → ℝ} (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel l H) P) :
    (fun N : ℕ ↦ ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P) =Θ[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ cvExpRateExp l H) := by
  obtain ⟨C, hC, _⟩ := hqu
  have hC_pos : 0 < C := zero_lt_one.trans_le hC.1
  obtain ⟨cI₁, hcI₁, cI₂, hcI₂, hIbds⟩ :=
    integral_cvInteriorSum_bounds hT hgrid hC hl hH0 hH1 hf
  have hdecomp (N : ℕ) (hN2 : 2 ≤ N) :
      ∫ ω, sigmaSqCV (obsPts (grid N)) (f · ω) ∂P =
        (∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P) +
          (∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P) +
          (∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P) := by
    have hPN := hgrid N (by omega)
    rcases integrable_cv_components hN2 (obsPts_pos hPN) (strictMono_obsPts hPN) hf with
      ⟨hB1, hIS, hB2, _, _⟩
    have heq : (fun ω ↦ sigmaSqCV (obsPts (grid N)) (f · ω)) =
        fun ω ↦ cvBoundaryLeft (obsPts (grid N)) (f · ω) +
          cvInteriorSum (obsPts (grid N)) (f · ω) +
          cvBoundaryRight (obsPts (grid N)) (f · ω) :=
      funext fun ω ↦ sigmaSqCV_eq_explicit hN2 (obsPts_pos hPN) (strictMono_obsPts hPN) (f · ω)
    rw [heq, integral_add (f := fun ω ↦ cvBoundaryLeft (obsPts (grid N)) (f · ω) +
      cvInteriorSum (obsPts (grid N)) (f · ω)) (hB1.add hIS) hB2, integral_add hB1 hIS]
  rcases hl with rfl | rfl
  · -- `l = 0`: `B_1 ≥ 0`, `B_2 ≥ 0`, `B_1 = O(N^{-2H})`, `B_2 = O(N^{-2H})`, `I_N = Θ(N^{1 - 2H})`
    rw [cvExpRateExp_zero (by linarith)]
    let q : ℝ := 2 * H - 1
    let b_hi : ℝ := if q ≤ 0 then (T / C) ^ q else (C * T) ^ q
    have hb_hi : 0 < b_hi := by dsimp [b_hi]; split_ifs <;> positivity
    refine isTheta_of_eventually_bounds (c₁ := cI₁) (c₂ := cI₂ + 3 * b_hi)
      hcI₁ (by positivity) 3 (by omega)
      (fun N hN3 ↦ ?_) (fun N hN3 ↦ ?_)
    · have hN2 : 2 ≤ N := by omega
      rw [hdecomp N hN2]
      have h1 : 0 ≤ ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P :=
        integral_nonneg fun ω ↦ by
          rw [cvBoundaryLeft_of_ge hN2]
          have hPN := hgrid N (by omega)
          have hx1 := obsPts_pos hPN ⟨0, by omega⟩
          have hx2 := obsPts_pos hPN ⟨1, by omega⟩
          have hd := sub_pos.mpr (strictMono_obsPts hPN
            (show (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ by simp))
          exact div_nonneg (sq_nonneg _) (by positivity)
      have h2 : 0 ≤ ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P :=
        integral_nonneg fun ω ↦ by
          rw [cvBoundaryRight_of_ge hN2]
          have hPN := hgrid N (by omega)
          have hd := sub_pos.mpr (strictMono_obsPts hPN
            (show (⟨N - 2, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩ by simp; omega))
          exact div_nonneg (sq_nonneg _) (by positivity)
      have hI := (hIbds N hN3).1
      rw [icvExpRateExp_zero (by linarith)] at hI
      linarith
    · have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      rw [hdecomp N hN2]
      have hI := (hIbds N hN3).2
      rw [icvExpRateExp_zero (by linarith)] at hI
      -- Upper bound on `E[cvBoundaryLeft]`
      have hB1_le : ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P ≤
          (2 * b_hi) * (N : ℝ) ^ (1 - 2 * H) := by
        let x₁ := obsPts (grid N) ⟨0, by omega⟩
        let x₂ := obsPts (grid N) ⟨1, by omega⟩
        have hx₁ : 0 < x₁ := obsPts_pos hPN ⟨0, by omega⟩
        have hx₁₂ : x₁ < x₂ := strictMono_obsPts hPN (Fin.mk_lt_mk.mpr zero_lt_one)
        have heq : (fun ω ↦ cvBoundaryLeft (obsPts (grid N)) (f · ω)) =
            fun ω ↦ (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2 /
              ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) := funext fun ω ↦ cvBoundaryLeft_of_ge hN2 _ _
        rw [heq, integral_div, integral_left_boundary_sq_fbm hH0 hf hx₁ hx₁₂]
        have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
        have hd : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
        have hx₁_step : x₁ = stepSize (grid N) ⟨0, by omega⟩ := by
          dsimp [x₁]; rw [stepSize_apply, obsPts_apply]
          have hc : (⟨0, by omega⟩ : Fin N).castSucc = 0 := rfl
          rw [hc, hPN.2.1, sub_zero]
        have hd_step : x₂ - x₁ = stepSize (grid N) ⟨1, by omega⟩ := by
          dsimp [x₁, x₂]; rw [stepSize_apply, obsPts_apply, obsPts_apply]; rfl
        have hsimp : (x₁ * x₂ * (x₂ - x₁) *
              (x₁ ^ q + (x₂ - x₁) ^ q - x₂ ^ q)) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) =
            (x₁ ^ q + (x₂ - x₁) ^ q - x₂ ^ q) / (N : ℝ) := by
          dsimp [q]; field_simp [hNR.ne', hx₁.ne', hx₂.ne', hd.ne']
        change (x₁ * x₂ * (x₂ - x₁) *
            (x₁ ^ q + (x₂ - x₁) ^ q - x₂ ^ q)) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) ≤ _
        rw [hsimp, hd_step, hx₁_step]
        have hb0 := (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN1 hgrid hC q ⟨0, by omega⟩).2
        have hb1 := (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN1 hgrid hC q ⟨1, by omega⟩).2
        have hx₂_nn : 0 ≤ x₂ ^ q := Real.rpow_nonneg hx₂.le q
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
        rw [show -q = 1 - 2 * H by dsimp [q]; ring] at hb0 hb1
        calc ((stepSize (grid N) ⟨0, by omega⟩) ^ q +
              (stepSize (grid N) ⟨1, by omega⟩) ^ q - x₂ ^ q) / (N : ℝ)
            ≤ (2 * b_hi * (N : ℝ) ^ (1 - 2 * H)) / 1 := by
              refine div_le_div₀ (by positivity) ?_ zero_lt_one hN_ge1
              dsimp [b_hi]; linarith
          _ = (2 * b_hi) * (N : ℝ) ^ (1 - 2 * H) := div_one _
      -- Upper bound on `E[cvBoundaryRight]`
      have hB2_le : ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P ≤
          b_hi * (N : ℝ) ^ (1 - 2 * H) := by
        let xPrev := obsPts (grid N) ⟨N - 2, by omega⟩
        let xLast := obsPts (grid N) ⟨N - 1, by omega⟩
        have hxPrev : 0 ≤ xPrev := (obsPts_pos hPN ⟨N - 2, by omega⟩).le
        have hlt : xPrev < xLast := strictMono_obsPts hPN (Fin.mk_lt_mk.mpr (by omega))
        have hd_step : xLast - xPrev = stepSize (grid N) ⟨N - 1, by omega⟩ := by
          dsimp [xPrev, xLast]; rw [stepSize_apply, obsPts_apply, obsPts_apply]
          have hc : (⟨N - 1, by omega⟩ : Fin N).castSucc = (⟨N - 2, by omega⟩ : Fin N).succ :=
            Fin.ext (by dsimp; omega)
          rw [hc]
        have hs_pos : 0 < stepSize (grid N) ⟨N - 1, by omega⟩ := stepSize_pos hPN _
        have heq : (fun ω ↦ cvBoundaryRight (obsPts (grid N)) (f · ω)) =
            fun ω ↦ (f xLast ω - f xPrev ω) ^ 2 / ((N : ℝ) * (xLast - xPrev)) :=
          funext fun ω ↦ cvBoundaryRight_of_ge hN2 _ _
        rw [heq, integral_div, integral_increment_sq_fbm hH0 hf hxPrev hlt.le, hd_step]
        have hp : (stepSize (grid N) ⟨N - 1, by omega⟩) ^ (2 * H) =
            (stepSize (grid N) ⟨N - 1, by omega⟩) ^ q *
              stepSize (grid N) ⟨N - 1, by omega⟩ := by
          rw [← Real.rpow_add_one hs_pos.ne']; congr 1; dsimp [q]; ring
        rw [hp, mul_div_mul_right _ _ hs_pos.ne']
        have hbN := (stepSize_rpow_bounds_of_isQuasiUniformWith hT hN1 hgrid hC q
          ⟨N - 1, by omega⟩).2
        rw [show -q = 1 - 2 * H by dsimp [q]; ring] at hbN
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
        calc (stepSize (grid N) ⟨N - 1, by omega⟩) ^ q / (N : ℝ)
            ≤ (b_hi * (N : ℝ) ^ (1 - 2 * H)) / 1 :=
              div_le_div₀ (by positivity) hbN zero_lt_one hN_ge1
          _ = b_hi * (N : ℝ) ^ (1 - 2 * H) := div_one _
      linarith
  · -- `l = 1`: `E[cvBoundaryLeft] = O(N^{-2 - 2H})`, `E[cvInteriorSum] = Θ(N^{-1 - 2H})`,
    -- `E[cvBoundaryRight] = Θ(N^{-2})`!
    let p : ℝ := 2 * H + 1
    let cH : ℝ := 2 * (H + 1) * (2 * H + 1)
    have hcH : 0 < cH := by positivity
    -- Right boundary `B_2` bounds for `N ≥ max 3 (⌈2 * C⌉₊ + 1)`:
    let N₀ : ℕ := max 3 (Nat.ceil (2 * C) + 1)
    have hN₀3 : 3 ≤ N₀ := le_max_left _ _
    have hB1_bounds (N : ℕ) (hN3 : 3 ≤ N) :
        0 ≤ ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P ∧
          ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P ≤
            ((2 * C * T) ^ p / cH) * (N : ℝ) ^ (-2 - 2 * H) := by
      have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      let x₁ := obsPts (grid N) ⟨0, by omega⟩
      let x₂ := obsPts (grid N) ⟨1, by omega⟩
      have hx₁ : 0 < x₁ := obsPts_pos hPN ⟨0, by omega⟩
      have hx₁₂ : x₁ < x₂ := strictMono_obsPts hPN (Fin.mk_lt_mk.mpr zero_lt_one)
      have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
      have hd : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
      refine ⟨integral_nonneg fun ω ↦ by
        rw [cvBoundaryLeft_of_ge hN2]; exact div_nonneg (sq_nonneg _) (by positivity), ?_⟩
      have heq : (fun ω ↦ cvBoundaryLeft (obsPts (grid N)) (f · ω)) =
          fun ω ↦ (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2 /
            ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) := funext fun ω ↦ cvBoundaryLeft_of_ge hN2 _ _
      rw [heq, integral_div, integral_left_boundary_sq_ifbm hH0 hf hx₁ hx₁₂]
      have hsimp : ((x₁ * x₂ * (x₂ - x₁) / cH) *
            (x₂ ^ p - x₁ ^ p - (x₂ - x₁) ^ p)) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) =
          (x₂ ^ p - x₁ ^ p - (x₂ - x₁) ^ p) / (cH * (N : ℝ)) := by
        dsimp [cH, p]; field_simp [hNR.ne', hx₁.ne', hx₂.ne', hd.ne', hcH.ne']
      change ((x₁ * x₂ * (x₂ - x₁) / cH) *
          (x₂ ^ p - x₁ ^ p - (x₂ - x₁) ^ p)) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) ≤ _
      rw [hsimp]
      have hx₂_le : x₂ ≤ 2 * C * T / (N : ℝ) := by
        have hs0 := (stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC ⟨0, by omega⟩).2
        have hs1 := (stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC ⟨1, by omega⟩).2
        rw [stepSize_apply] at hs0 hs1
        have hp0 : grid N (⟨0, by omega⟩ : Fin N).castSucc = 0 := hPN.2.1
        have hp1 : grid N (⟨1, by omega⟩ : Fin N).castSucc = x₁ := rfl
        have hp2 : grid N (⟨1, by omega⟩ : Fin N).succ = x₂ := rfl
        have hp0s : grid N (⟨0, by omega⟩ : Fin N).succ = x₁ := rfl
        rw [hp0, sub_zero, hp0s] at hs0
        rw [hp1, hp2] at hs1
        calc x₂ = x₁ + (x₂ - x₁) := by ring
          _ ≤ C * T / (N : ℝ) + C * T / (N : ℝ) := add_le_add hs0 hs1
          _ = 2 * C * T / (N : ℝ) := by ring
      have hx₂_pow : x₂ ^ p ≤ (2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
        calc x₂ ^ p ≤ (2 * C * T / (N : ℝ)) ^ p :=
              Real.rpow_le_rpow hx₂.le hx₂_le (by dsimp [p]; positivity)
          _ = (2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                Real.inv_rpow hNR.le, ← Real.rpow_neg hNR.le]
              congr 2; dsimp [p]; ring
      have hnum_le : x₂ ^ p - x₁ ^ p - (x₂ - x₁) ^ p ≤
          (2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H) := by
        have h1 : 0 ≤ x₁ ^ p := Real.rpow_nonneg hx₁.le p
        have h2 : 0 ≤ (x₂ - x₁) ^ p := Real.rpow_nonneg hd.le p
        linarith
      calc (x₂ ^ p - x₁ ^ p - (x₂ - x₁) ^ p) / (cH * (N : ℝ))
          ≤ ((2 * C * T) ^ p * (N : ℝ) ^ (-1 - 2 * H)) / (cH * (N : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = ((2 * C * T) ^ p / cH) * ((N : ℝ) ^ (-1 - 2 * H) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hcH.ne', hNR.ne']
        _ = ((2 * C * T) ^ p / cH) * (N : ℝ) ^ (-2 - 2 * H) := by
            rw [← Real.rpow_add hNR]; congr 2; ring
    have hB2_bounds (N : ℕ) (hNN₀ : N₀ ≤ N) :
        ((T / 2) ^ (2 * H) * T / (2 * C * (2 * H + 1))) * (N : ℝ) ^ (-2 : ℝ) ≤
          ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P ∧
          ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P ≤
            (C * T ^ (2 * H + 1)) * (N : ℝ) ^ (-2 : ℝ) := by
      have hN3 : 3 ≤ N := hN₀3.trans hNN₀
      have hN2 : 2 ≤ N := by omega
      have hN1 : 1 ≤ N := by omega
      have hPN := hgrid N hN1
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
      let xPrev := obsPts (grid N) ⟨N - 2, by omega⟩
      let xLast := obsPts (grid N) ⟨N - 1, by omega⟩
      have hxLast_eq : xLast = T := by
        dsimp [xLast]
        have hs : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := Fin.ext (by dsimp; omega)
        rw [obsPts_apply, hs, hPN.2.2]
      have hxPrev_nn : 0 ≤ xPrev := (obsPts_pos hPN ⟨N - 2, by omega⟩).le
      have hlt : xPrev < xLast := strictMono_obsPts hPN (Fin.mk_lt_mk.mpr (by omega))
      let d := stepSize (grid N) ⟨N - 1, by omega⟩
      have hd_eq : xLast - xPrev = d := by
        dsimp [xPrev, xLast, d]; rw [stepSize_apply, obsPts_apply, obsPts_apply]
        have hc : (⟨N - 1, by omega⟩ : Fin N).castSucc = (⟨N - 2, by omega⟩ : Fin N).succ :=
          Fin.ext (by dsimp; omega)
        rw [hc]
      have hd_pos : 0 < d := stepSize_pos hPN _
      rcases stepSize_sandwich_of_isQuasiUniformWith hN1 hgrid hC ⟨N - 1, by omega⟩ with
        ⟨hd_lo, hd_hi⟩
      change T / (C * (N : ℝ)) ≤ d at hd_lo
      change d ≤ C * T / (N : ℝ) at hd_hi
      have heq : (fun ω ↦ cvBoundaryRight (obsPts (grid N)) (f · ω)) =
          fun ω ↦ (f xLast ω - f xPrev ω) ^ 2 / ((N : ℝ) * (xLast - xPrev)) :=
        funext fun ω ↦ cvBoundaryRight_of_ge hN2 _ _
      rw [heq, integral_div, integral_increment_sq_ifbm hH0 hf hxPrev_nn hlt.le, hd_eq, hxLast_eq]
      have hxPrev_T : xPrev = T - d := by linarith [hxLast_eq, hd_eq]
      rw [hxPrev_T]
      have hsimp : ((d / (2 * H + 1)) *
            (T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) - d ^ (2 * H + 1) / (2 * (H + 1)))) /
            ((N : ℝ) * d) =
          (T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) - d ^ (2 * H + 1) / (2 * (H + 1))) /
            ((2 * H + 1) * (N : ℝ)) := by
        field_simp [hd_pos.ne', hNR.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]
      rw [hsimp]
      -- Mean value theorem on `[T - d, T]` for `t ↦ t ^ (2 * H + 1)`
      have hd_half : d ≤ T / 2 := by
        have hN_gt : 2 * C < (N : ℝ) := by
          have hceil : Nat.ceil (2 * C) + 1 ≤ N := (le_max_right _ _).trans hNN₀
          have hle := Nat.le_ceil (2 * C)
          have hcast : (Nat.ceil (2 * C) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceil
          linarith
        calc d ≤ C * T / (N : ℝ) := hd_hi
          _ ≤ C * T / (2 * C) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hN_gt.le
          _ = T / 2 := by field_simp [hC_pos.ne']
      have hTd_pos : T / 2 ≤ T - d := by linarith
      have hmv : (2 * H + 1) * (T / 2) ^ (2 * H) * d ≤ T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) ∧
          T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) ≤ (2 * H + 1) * T ^ (2 * H) * d := by
        have hhd (t : ℝ) (ht : 0 < t) :=
          (hasDerivAt_id t).rpow_const (p := 2 * H + 1) (Or.inl ht.ne')
        let g : ℝ → ℝ := fun y ↦ (id y) ^ (2 * H + 1)
        have ha_pos : 0 < T - d := by linarith
        have hcont : ContinuousOn g (Icc (T - d) T) := fun t ht ↦
          (hhd t (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Ioo (T - d) T) := fun t ht ↦
          (hhd t (ha_pos.trans ht.1)).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (by linarith : T - d < T) hcont hdiff
        have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
        rw [(hhd ξ hξ_pos).deriv, show T - (T - d) = d by ring] at hslope
        have heq_mv : T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) =
            (2 * H + 1) * ξ ^ (2 * H) * d := by
          dsimp only [id, g] at hslope
          have hsub_exp : (2 * H + 1 - 1 : ℝ) = 2 * H := by ring
          rw [hsub_exp, one_mul] at hslope
          exact ((eq_div_iff hd_pos.ne').mp hslope).symm
        rw [heq_mv]
        refine ⟨?_, ?_⟩
        · have h1 : (T / 2) ^ (2 * H) ≤ ξ ^ (2 * H) :=
            Real.rpow_le_rpow (by positivity) (hTd_pos.trans hξ.1.le) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hd_pos.le
        · have h2 : ξ ^ (2 * H) ≤ T ^ (2 * H) :=
            Real.rpow_le_rpow hξ_pos.le hξ.2.le (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity)) hd_pos.le
      have hN_neg2 : (N : ℝ) ^ (-2 : ℝ) = 1 / (N : ℝ) ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNR.le, Real.rpow_natCast,
          one_div]
      rw [hN_neg2]
      refine ⟨?_, ?_⟩
      · have hd_sub : d ^ (2 * H + 1) / (2 * (H + 1)) ≤ (1 / 2) * (T / 2) ^ (2 * H) * d := by
          have hd1 : d ^ (2 * H + 1) = d * d ^ (2 * H) := by
            rw [show (2 * H + 1 : ℝ) = 1 + 2 * H by ring,
              Real.rpow_one_add' hd_pos.le (by positivity)]
          have hd2 : d ^ (2 * H) ≤ (T / 2) ^ (2 * H) :=
            Real.rpow_le_rpow hd_pos.le hd_half (by positivity)
          rw [hd1]
          calc (d * d ^ (2 * H)) / (2 * (H + 1))
              ≤ (d * (T / 2) ^ (2 * H)) / (2 * (H + 1)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hd_pos.le) (by positivity)
            _ ≤ (d * (T / 2) ^ (2 * H)) / 2 :=
                div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
            _ = (1 / 2) * (T / 2) ^ (2 * H) * d := by ring
        have hnum_lo : (1 / 2) * (T / 2) ^ (2 * H) * d ≤
            T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) - d ^ (2 * H + 1) / (2 * (H + 1)) := by
          have hcoef : (1 : ℝ) ≤ 2 * H + 1 := by linarith
          have hge : 1 * (T / 2) ^ (2 * H) * d ≤ (2 * H + 1) * (T / 2) ^ (2 * H) * d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (by positivity)) hd_pos.le
          linarith [hmv.1]
        calc ((T / 2) ^ (2 * H) * T / (2 * C * (2 * H + 1))) * (1 / (N : ℝ) ^ 2)
            = ((1 / 2) * (T / 2) ^ (2 * H) * (T / (C * (N : ℝ)))) /
                ((2 * H + 1) * (N : ℝ)) := by
              field_simp [hC_pos.ne', hNR.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]
          _ ≤ ((1 / 2) * (T / 2) ^ (2 * H) * d) / ((2 * H + 1) * (N : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hd_lo (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_right hnum_lo (by positivity)
      · have hd_nn : 0 ≤ d ^ (2 * H + 1) / (2 * (H + 1)) := by positivity
        calc (T ^ (2 * H + 1) - (T - d) ^ (2 * H + 1) - d ^ (2 * H + 1) / (2 * (H + 1))) /
              ((2 * H + 1) * (N : ℝ))
            ≤ ((2 * H + 1) * T ^ (2 * H) * d) / ((2 * H + 1) * (N : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith [hmv.2]) (by positivity)
          _ ≤ ((2 * H + 1) * T ^ (2 * H) * (C * T / (N : ℝ))) / ((2 * H + 1) * (N : ℝ)) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hd_hi (by positivity)
          _ = (C * T ^ (2 * H + 1)) * (1 / (N : ℝ) ^ 2) := by
              have hTp : T ^ (2 * H + 1) = T * T ^ (2 * H) := by
                rw [show (2 * H + 1 : ℝ) = 1 + 2 * H by ring,
                  Real.rpow_one_add' hT.le (by positivity)]
              rw [hTp]
              field_simp [hNR.ne', (by positivity : (2 * H + 1 : ℝ) ≠ 0)]
    -- Combine `B_1`, `I_N`, `B_2` in the two sub-regimes `H ≤ 1 / 2` and `1 / 2 ≤ H`
    rcases le_total H (1 / 2) with hH_half | hH_half
    · rw [cvExpRateExp_one_le hH_half]
      let cB1 := (2 * C * T) ^ p / cH
      let cB2 := C * T ^ (2 * H + 1)
      have hcB1 : 0 < cB1 := by positivity
      have hcB2 : 0 < cB2 := by positivity
      refine isTheta_of_eventually_bounds (c₁ := cI₁) (c₂ := cB1 + cI₂ + cB2)
        hcI₁ (by positivity) N₀ (by omega)
        (fun N hNN₀ ↦ ?_) (fun N hNN₀ ↦ ?_)
      · have hN3 : 3 ≤ N := hN₀3.trans hNN₀
        rw [hdecomp N (by omega)]
        have hI := (hIbds N hN3).1
        rw [icvExpRateExp_one hH1.le] at hI
        have h1 := (hB1_bounds N hN3).1
        have h2 : 0 ≤ ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P :=
          le_trans (by positivity) (hB2_bounds N hNN₀).1
        linarith
      · have hN3 : 3 ≤ N := hN₀3.trans hNN₀
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
        rw [hdecomp N (by omega)]
        have hI := (hIbds N hN3).2
        rw [icvExpRateExp_one hH1.le] at hI
        have h1 := (hB1_bounds N hN3).2
        have h2 := (hB2_bounds N hNN₀).2
        have hr1 : (N : ℝ) ^ (-2 - 2 * H) ≤ (N : ℝ) ^ (-1 - 2 * H) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        have hr2 : (N : ℝ) ^ (-2 : ℝ) ≤ (N : ℝ) ^ (-1 - 2 * H) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        have h1' : ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P ≤
            cB1 * (N : ℝ) ^ (-1 - 2 * H) :=
          h1.trans (mul_le_mul_of_nonneg_left hr1 hcB1.le)
        have h2' : ∫ ω, cvBoundaryRight (obsPts (grid N)) (f · ω) ∂P ≤
            cB2 * (N : ℝ) ^ (-1 - 2 * H) :=
          h2.trans (mul_le_mul_of_nonneg_left hr2 hcB2.le)
        linarith
    · rw [cvExpRateExp_one_ge hH_half]
      let cB1 := (2 * C * T) ^ p / cH
      let cB2_lo := (T / 2) ^ (2 * H) * T / (2 * C * (2 * H + 1))
      let cB2_hi := C * T ^ (2 * H + 1)
      have hcB1 : 0 < cB1 := by positivity
      have hcB2_lo : 0 < cB2_lo := by positivity
      have hcB2_hi : 0 < cB2_hi := by positivity
      refine isTheta_of_eventually_bounds (c₁ := cB2_lo) (c₂ := cB1 + cI₂ + cB2_hi)
        hcB2_lo (by positivity) N₀ (by omega)
        (fun N hNN₀ ↦ ?_) (fun N hNN₀ ↦ ?_)
      · have hN3 : 3 ≤ N := hN₀3.trans hNN₀
        rw [hdecomp N (by omega)]
        have h1 := (hB1_bounds N hN3).1
        have hI : 0 ≤ ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P :=
          le_trans (by positivity) (hIbds N hN3).1
        have h2 := (hB2_bounds N hNN₀).1
        linarith
      · have hN3 : 3 ≤ N := hN₀3.trans hNN₀
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
        rw [hdecomp N (by omega)]
        have hI := (hIbds N hN3).2
        rw [icvExpRateExp_one hH1.le] at hI
        have h1 := (hB1_bounds N hN3).2
        have h2 := (hB2_bounds N hNN₀).2
        have hr1 : (N : ℝ) ^ (-2 - 2 * H) ≤ (N : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        have hrI : (N : ℝ) ^ (-1 - 2 * H) ≤ (N : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        have h1' : ∫ ω, cvBoundaryLeft (obsPts (grid N)) (f · ω) ∂P ≤
            cB1 * (N : ℝ) ^ (-2 : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left hr1 hcB1.le)
        have hI' : ∫ ω, cvInteriorSum (obsPts (grid N)) (f · ω) ∂P ≤
            cI₂ * (N : ℝ) ^ (-2 : ℝ) :=
          hI.trans (mul_le_mul_of_nonneg_left hrI hcI₂.le)
        linarith

end ExpectedRates

end Papers.arxiv_2307_07466
