module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Zhang, Tharmalingam Ratnarajah,
   "Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks",
   arXiv:2305.04615 (v1), https://arxiv.org/abs/2305.04615, DOI:
   https://doi.org/10.1109/ACCESS.2024.3382719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.ParetoIntegral
public import Papers.arxiv_2305_04615.Association
public import Papers.arxiv_2305_04615.BeamformingGain
public import Papers.arxiv_2305_04615.CompositeGL
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# SINR Coverage, Capacity with Outage, Ergodic Capacity, and Source Discrepancies

This module formalizes Theorems 1, 2, and 3 (Eqs. 23–27), the PGFL Laplace-functional
interference derivations in Appendix D (Eqs. 31–35, 39) and Appendix E (Eq. 36), and the
compiling counterexamples documenting source discrepancies in `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».sinrCoverageFD`, `sinrCoverageHD`: **Theorem 1** (`access.tex`
  Eqs. 23–24) full-duplex and half-duplex network SINR coverage formulas.
- `Papers.«arxiv-2305.04615».capacityWithOutageFD`, `capacityWithOutageHD`: **Theorem 2**
  (`access.tex` Eq. 25) network capacity with outage.
- `Papers.«arxiv-2305.04615».ergodicCapacityFD`, `ergodicCapacityHD`: **Theorem 3**
  (`access.tex` Eq. 26) network ergodic capacity with bottleneck `min` over backhaul and access.
- `Papers.«arxiv-2305.04615».accessSinrScale`, `backhaulSinrScale`,
  `accessSinr_gt_iff_threshold`, `backhaulSinr_gt_iff_threshold`: exact transformation between
  quantized access/backhaul SINR tail `SINR > τ` and the scaled composite GL threshold `G_s` /
  `G_b` (identifying the omitted RSI term in Appendix D-B, see `README.md#formalization-notes`).
- `Papers.«arxiv-2305.04615».pppInterferenceLaplace_eq`,
  `Papers.«arxiv-2305.04615».pppMeanInterferenceGH`, `mhcppBackhaulInterferenceGH`: exact PPP
  probability generating functional (PGFL) identity via
  `TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg` and Gauss–Hermite /
  beamforming-averaged interference transforms (`access.tex` Eqs. 33–35).
- `Papers.«arxiv-2305.04615».logb_one_add_eq_frullani`, `logb_one_add_accessSinr_eq_frullani`:
  exact Frullani integral representations of `log_2(1 + S / N_0)` and quantized
  `log_2(1 + accessSinr)` via `ProbabilityTheory.frullani_integral_exp` (`access.tex` Eq. 36).
- `Papers.«arxiv-2305.04615».erratum_backhaul_quant_rsi_counterexample`: compiling counterexample
  for the omitted digital-SIC RSI factor in Appendix D-B.
- `Papers.«arxiv-2305.04615».tableII_domain_sanity`: joint non-vacuity check on `access.tex`
  Table II simulation parameters.

## Source correspondence

- `access.tex` Section V-B, Theorem 1, Eqs. (23)–(24): SINR coverage.
- `access.tex` Section V-C, Theorem 2, Eq. (25): capacity with outage.
- `access.tex` Section V-D, Theorem 3, Eq. (26): ergodic capacity.
- `access.tex` Appendix D (`\label{appB}`), Eqs. (31)–(35), (39): SINR coverage evaluation.
- `access.tex` Appendix E (`\label{D}`), Eq. (36): ergodic capacity integral representation.

## Formalization notes

- `access.tex` Appendix D-B (line 667): omitting the digital-SIC RSI term
  `δ_q (η_dig - 1) η P_s / K` inside the backhaul quantization denominator vs Eq. (11); see
  `README.md#formalization-notes` for the compiling Lean counterexample.
-/

public section

namespace Papers.arxiv_2305_04615

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Theorems 1–3: SINR Coverage, Capacity with Outage, and Ergodic Capacity -/

/-- **Theorem 1** (`access.tex` Eq. 23): full-duplex SINR coverage probability
`P_FD(τ) = A_m * P_cov,m(τ) + A_{s,L} * P_cov,sL(τ) * P_cov,b(τ) +
A_{s,N} * P_cov,sN(τ) * P_cov,b(τ)` using Slivnyak independence (`access.tex` Eq. 24). -/
noncomputable def sinrCoverageFD (assocM assocSL assocSN covM covSL covSN covB : ℝ) : ℝ :=
  assocM * covM + assocSL * (covSL * covB) + assocSN * (covSN * covB)

/-- Half-duplex SINR coverage probability `P_HD(τ)` (`access.tex` Section V-B). -/
noncomputable def sinrCoverageHD (assocM assocSL assocSN covMHD covSLHD covSNHD covBHD : ℝ) : ℝ :=
  assocM * covMHD + assocSL * (covSLHD * covBHD) + assocSN * (covSNHD * covBHD)

/-- **Theorem 2** (`access.tex` Eq. 25): full-duplex network capacity with outage
`C_FD(τ_min) = W * log_2(1 + τ_min) * P_FD(τ_min)`. -/
noncomputable def capacityWithOutageFD (bandwidth tauMin pFD : ℝ) : ℝ :=
  bandwidth * Real.logb 2 (1 + tauMin) * pFD

/-- Half-duplex network capacity with outage `C_HD(τ_min) = (W / 2) * log_2(1 + τ_min) * P_HD`
(`access.tex` Section V-C). -/
noncomputable def capacityWithOutageHD (bandwidth tauMin pHD : ℝ) : ℝ :=
  (bandwidth / 2) * Real.logb 2 (1 + tauMin) * pHD

/-- **Theorem 3** (`access.tex` Eq. 26): full-duplex network ergodic capacity
`E_FD = A_m R̄_m + A_{s,L} min(R̄_{s,L}, R̄_b) + A_{s,N} min(R̄_{s,N}, R̄_b)`. -/
noncomputable def ergodicCapacityFD (assocM assocSL assocSN rateM rateSL rateSN rateB : ℝ) : ℝ :=
  assocM * rateM + assocSL * min rateSL rateB + assocSN * min rateSN rateB

/-- Half-duplex network ergodic capacity `E_HD` (`access.tex` Section V-D). -/
noncomputable def ergodicCapacityHD
    (assocM assocSL assocSN rateMHD rateSLHD rateSNHD rateBHD : ℝ) : ℝ :=
  assocM * rateMHD + assocSL * min rateSLHD rateBHD + assocSN * min rateSNHD rateBHD

/-- Monotonicity of `capacityWithOutageFD` vs `capacityWithOutageHD`: when `P_FD > 0.5 * P_HD`
(with `W > 0, τ_min > 0`), full-duplex outperforms half-duplex in capacity with outage
(`access.tex` Section VI-B). -/
theorem capacityWithOutageFD_gt_HD {bandwidth tauMin pFD pHD : ℝ}
    (hW : 0 < bandwidth) (htau : 0 < tauMin) (hcov : pHD / 2 < pFD) :
    capacityWithOutageHD bandwidth tauMin pHD < capacityWithOutageFD bandwidth tauMin pFD := by
  have hlog : 0 < Real.logb 2 (1 + tauMin) := by
    apply Real.logb_pos
    · norm_num
    · linarith
  rw [capacityWithOutageHD, capacityWithOutageFD]
  have hpos : 0 < bandwidth * Real.logb 2 (1 + tauMin) := mul_pos hW hlog
  calc
    bandwidth / 2 * Real.logb 2 (1 + tauMin) * pHD
      = (bandwidth * Real.logb 2 (1 + tauMin)) * (pHD / 2) := by ring
    _ < (bandwidth * Real.logb 2 (1 + tauMin)) * pFD := mul_lt_mul_of_pos_left hcov hpos
    _ = bandwidth * Real.logb 2 (1 + tauMin) * pFD := by ring

/-- When `assocM + assocSL + assocSN = 1` and every coverage factor lies in `[0, 1]`, the
full-duplex SINR coverage `sinrCoverageFD` lies in `[0, 1]`. -/
theorem sinrCoverageFD_mem_Icc {assocM assocSL assocSN covM covSL covSN covB : ℝ}
    (hA_nn : 0 ≤ assocM ∧ 0 ≤ assocSL ∧ 0 ≤ assocSN)
    (hA_sum : assocM + assocSL + assocSN = 1)
    (hcovM : covM ∈ Set.Icc 0 1) (hcovSL : covSL ∈ Set.Icc 0 1)
    (hcovSN : covSN ∈ Set.Icc 0 1) (hcovB : covB ∈ Set.Icc 0 1) :
    sinrCoverageFD assocM assocSL assocSN covM covSL covSN covB ∈ Set.Icc 0 1 := by
  rw [sinrCoverageFD, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · have h1 : 0 ≤ covSL * covB := mul_nonneg hcovSL.1 hcovB.1
    have h2 : 0 ≤ covSN * covB := mul_nonneg hcovSN.1 hcovB.1
    nlinarith [hA_nn.1, hA_nn.2.1, hA_nn.2.2, hcovM.1]
  · have h1 : covSL * covB ≤ 1 := by
      calc
        covSL * covB ≤ covSL * 1 := mul_le_mul_of_nonneg_left hcovB.2 hcovSL.1
        _ = covSL := mul_one _
        _ ≤ 1 := hcovSL.2
    have h2 : covSN * covB ≤ 1 := by
      calc
        covSN * covB ≤ covSN * 1 := mul_le_mul_of_nonneg_left hcovB.2 hcovSN.1
        _ = covSN := mul_one _
        _ ≤ 1 := hcovSN.2
    nlinarith [hA_nn.1, hA_nn.2.1, hA_nn.2.2, hcovM.2]

/-! ### Exact SINR Threshold Reduction and Quantization Pole Condition (Appendix D) -/

/-- Scaled access-link threshold `G_s` (`access.tex` Appendix D, Eq. 31):
`G_s = τ * K * N_s^2 * (1 + δ_q) / (P_s * N_T^s * (N_R^u)^2 * (1 - τ * δ_q))`. -/
noncomputable def accessSinrScale (tau : ℝ) (kCount q : ℕ) (nS pS nTs nRu : ℝ) : ℝ :=
  tau * (kCount : ℝ) * nS ^ 2 * (1 + adcQuantFactor q) /
    (pS * nTs * nRu ^ 2 * (1 - tau * adcQuantFactor q))

/-- Scaled backhaul-link threshold `G_b` (`access.tex` Appendix D-B). -/
noncomputable def backhaulSinrScale (tau : ℝ) (kCount q : ℕ) (nM pM nTm nRs : ℝ) : ℝ :=
  tau * (kCount : ℝ) * nM ^ 2 * (1 + adcQuantFactor q) /
    (pM * nTm * nRs ^ 2 * (1 - tau * adcQuantFactor q))

/-- Exact access-link SINR threshold equivalence (`access.tex` Appendix D): when
`1 - τ * δ_q > 0` and all antenna/power/interference parameters satisfy their domain signs,
`accessSinr q (c * h̃ / r^α) iMA iSA σ² > τ` iff
`h̃ > accessSinrScale ... * r^α * (iMA + iSA + σ²)`. -/
theorem accessSinr_gt_iff_threshold {tau c hTilde rAlpha iMA iSA thermalNoise : ℝ}
    {q kCount : ℕ} {nS pS nTs nRu : ℝ}
    (hc : c = pS * nTs * nRu ^ 2 / ((kCount : ℝ) * nS ^ 2))
    (hk : 0 < kCount) (hpS : 0 < pS) (hnTs : 0 < nTs) (hnRu : 0 < nRu) (hnS : 0 < nS)
    (hr : 0 < rAlpha) (htau_pole : tau * adcQuantFactor q < 1)
    (hgA_pos : 0 < adcQuantFactor q * (c * hTilde / rAlpha) +
      (1 + adcQuantFactor q) * (iMA + iSA + thermalNoise)) :
    tau < accessSinr q (c * hTilde / rAlpha) iMA iSA thermalNoise ↔
      accessSinrScale tau kCount q nS pS nTs nRu * rAlpha * (iMA + iSA + thermalNoise) <
        hTilde := by
  have hk' : (0 : ℝ) < kCount := Nat.cast_pos.mpr hk
  have hc_pos : 0 < c := by rw [hc]; positivity
  have h1q : 0 < 1 - tau * adcQuantFactor q := sub_pos.mpr htau_pole
  set gA := c * hTilde / rAlpha
  set iTot := iMA + iSA + thermalNoise
  have hSinr_eq :
      accessSinr q gA iMA iSA thermalNoise =
        gA / (adcQuantFactor q * gA + (1 + adcQuantFactor q) * iTot) := by
    rw [accessSinr_def, accessQuantNoise_def]
    congr 1
    simp only [iTot]
    ring
  rw [hSinr_eq, lt_div_iff₀ hgA_pos]
  have hiff1 :
      tau * (adcQuantFactor q * gA + (1 + adcQuantFactor q) * iTot) < gA ↔
        tau * (1 + adcQuantFactor q) * iTot < gA * (1 - tau * adcQuantFactor q) := by
    constructor <;> intro h <;> linarith
  rw [hiff1, ← div_lt_iff₀ h1q]
  have hscale :
      tau * (1 + adcQuantFactor q) * iTot / (1 - tau * adcQuantFactor q) =
        accessSinrScale tau kCount q nS pS nTs nRu * rAlpha * iTot * (c / rAlpha) := by
    rw [accessSinrScale, hc]
    field_simp [hk'.ne', hpS.ne', hnTs.ne', hnRu.ne', hnS.ne', hr.ne', h1q.ne']
  have hgA_eq : gA = hTilde * (c / rAlpha) := by
    simp only [gA]
    ring
  rw [hscale, hgA_eq]
  exact mul_lt_mul_iff_left₀ (div_pos hc_pos hr)

/-- Exact backhaul-link SINR threshold equivalence (repaired version of `access.tex` Appendix
D-B incorporating `η_dig * η * P_s / K` inside `backhaulQuantNoise`): when `1 - τ * δ_q > 0`
and total quantized noise/interference denominator is positive, `backhaulSinr > τ` iff
`h̃ > backhaulSinrScale ... * r^α * ((iMB + iSB + σ² + η P_s / K) +`
`δ_q (η_dig - 1) η P_s / (K (1 + δ_q)))`. -/
theorem backhaulSinr_gt_iff_threshold
    {tau c hTilde rAlpha iMB iSB etaDig eta pS k thermalNoise : ℝ}
    {q kCount : ℕ} {nM pM nTm nRs : ℝ}
    (hc : c = pM * nTm * nRs ^ 2 / ((kCount : ℝ) * nM ^ 2))
    (hk : 0 < kCount) (hpM : 0 < pM) (hnTm : 0 < nTm) (hnRs : 0 < nRs) (hnM : 0 < nM)
    (hr : 0 < rAlpha) (htau_pole : tau * adcQuantFactor q < 1)
    (hden :
      0 < adcQuantFactor q * (c * hTilde / rAlpha) +
        (1 + adcQuantFactor q) * (iMB + iSB + thermalNoise + eta * pS / k) +
        adcQuantFactor q * (etaDig - 1) * (eta * pS / k)) :
    tau < backhaulSinr q (c * hTilde / rAlpha) iMB iSB etaDig eta pS k thermalNoise ↔
      backhaulSinrScale tau kCount q nM pM nTm nRs * rAlpha *
        ((iMB + iSB + thermalNoise + eta * pS / k) +
          adcQuantFactor q * (etaDig - 1) * (eta * pS / k) / (1 + adcQuantFactor q)) < hTilde := by
  have hk' : (0 : ℝ) < kCount := Nat.cast_pos.mpr hk
  have hc_pos : 0 < c := by rw [hc]; positivity
  have hq : 0 < adcQuantFactor q := adcQuantFactor_pos q
  have h1q : 0 < 1 - tau * adcQuantFactor q := sub_pos.mpr htau_pole
  have hq1 : (1 + adcQuantFactor q) ≠ 0 := by linarith
  set gB := c * hTilde / rAlpha
  set effNoise :=
    (iMB + iSB + thermalNoise + eta * pS / k) +
      adcQuantFactor q * (etaDig - 1) * (eta * pS / k) / (1 + adcQuantFactor q)
  have heff :
      (1 + adcQuantFactor q) * (iMB + iSB + thermalNoise + eta * pS / k) +
          adcQuantFactor q * (etaDig - 1) * (eta * pS / k) =
        (1 + adcQuantFactor q) * effNoise := by
    simp only [effNoise]
    field_simp [hq1]
  have hSinr_eq :
      backhaulSinr q gB iMB iSB etaDig eta pS k thermalNoise =
        gB / (adcQuantFactor q * gB + (1 + adcQuantFactor q) * effNoise) := by
    rw [backhaulSinr_def, backhaulQuantNoise_def, ← heff]
    congr 1
    ring
  have hden' : 0 < adcQuantFactor q * gB + (1 + adcQuantFactor q) * effNoise := by
    rw [← heff]
    simpa only [gB, add_assoc] using hden
  rw [hSinr_eq, lt_div_iff₀ hden']
  have hiff1 :
      tau * (adcQuantFactor q * gB + (1 + adcQuantFactor q) * effNoise) < gB ↔
        tau * (1 + adcQuantFactor q) * effNoise < gB * (1 - tau * adcQuantFactor q) := by
    constructor <;> intro h <;> linarith
  rw [hiff1, ← div_lt_iff₀ h1q]
  have hscale :
      tau * (1 + adcQuantFactor q) * effNoise / (1 - tau * adcQuantFactor q) =
        backhaulSinrScale tau kCount q nM pM nTm nRs * rAlpha * effNoise * (c / rAlpha) := by
    rw [backhaulSinrScale, hc]
    field_simp [hk'.ne', hpM.ne', hnTm.ne', hnRs.ne', hnM.ne', hr.ne', h1q.ne']
  have hgB_eq : gB = hTilde * (c / rAlpha) := by
    simp only [gB]
    ring
  rw [hscale, hgB_eq]
  exact mul_lt_mul_iff_left₀ (div_pos hc_pos hr)

/-- **Errata counterexample 1 (`access.tex` Eq. 11 vs Appendix D-B)**: in `access.tex` Appendix
D-B (`\label{111}`), the scaled backhaul threshold `G_b` omits the digital-SIC RSI factor
`η_dig * η * P_s / K` present inside `backhaulQuantNoise` (`access.tex` Eq. 11). Consequently,
with `q = 0` (`δ_0 = 2/3`), `τ = 1`, `P_s = 2`, `K = 1`, `η = 1/2`, `η_dig = 10`, and
`iMB = iSB = 0`, `σ_n^2 N_R^s = 1`, setting `gB = 11` exceeds the Appendix D-B threshold `10`
(where `G_b` scales `σ_n^2 N_R^s + η P_s / K = 2` by `(1 + 2/3)/(1 - 2/3) = 5`), yet fails
`backhaulSinr > 1` because of the `η_dig * η * P_s / K = 10` quantization noise contribution. -/
theorem erratum_backhaul_quant_rsi_counterexample :
    (1 + adcQuantFactor 0) / (1 - adcQuantFactor 0) * (1 + (1 / 2) * 2 / 1) < 11 ∧
      backhaulSinr 0 11 0 0 10 (1 / 2) 2 1 1 ≤ 1 := by
  rw [backhaulSinr_def, backhaulQuantNoise_def, adcQuantFactor_def]
  norm_num

/-! ### PGFL of PPP and Closed-Form Interference Laplace Transform (Eqs. 33–35, 39) -/

/-- **PGFL Laplace-functional theorem** for any Poisson random measure `N` on `ℝ × ℝ` with radial
intensity `planarRadialMeasure lam`: for any measurable nonnegative cost `f : ℝ × ℝ → ℝ≥0∞`,
`P.laplaceFunctional N f = ENNReal.expNeg (∫⁻ x, 1 - ENNReal.expNeg (f x) ∂planarRadialMeasure lam)`
(`access.tex` Eq. 33 step `(d)`). -/
theorem pppInterferenceLaplace_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {lam : ℝ → ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planarRadialMeasure lam))
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂planarRadialMeasure lam) :
        ℝ≥0∞) :=
  hN.laplaceFunctional_eq_expNeg hf

/-- Closed-form Gauss–Hermite + beamforming-averaged PPP interference Laplace transform over
annulus `[rMin, rMax]` (`access.tex` Eqs. 33–34). -/
noncomputable def pppMeanInterferenceGH (rMin rMax : ℝ) (pTx nTx nTy nRx nRy : ℕ)
    (gT gTHat gR gRHat : ℝ) (alphaM mShape muHat sigmaHat : ℝ) (tSamples : ℕ)
    (w nu : Fin tSamples → ℝ) (lam : ℝ → ℝ) (gTerm rServingAlpha : ℝ) : ℝ :=
  ∏ s : RxBeamState, ∏ pq ∈ beamPairs pTx,
    Real.exp (-2 * Real.pi *
      (∫ r in rMin..rMax,
        lam r * r *
          (1 - compositeGLLaplaceGH mShape muHat sigmaHat tSamples w nu
            (gTerm * (pTx : ℝ) * rServingAlpha / (r ^ alphaM) *
              intercellBeamGainVal pTx gT gTHat gR gRHat s pq.1 pq.2)) *
          intercellBeamGainProb nTx nTy nRx nRy pTx s pq.1 pq.2))

/-- Closed-form Gauss–Hermite + beamforming-averaged conditional-Palm MHCPP backhaul gNB
interference Laplace transform (`access.tex` Appendix D-B, Eq. 35). -/
noncomputable def mhcppBackhaulInterferenceGH (xi rMax : ℝ) (lamParent : ℝ)
    (pTx nTx nTy nRx nRy : ℕ) (gT gTHat gR gRHat : ℝ) (alphaM mShape muHat sigmaHat : ℝ)
    (tSamples : ℕ) (w nu : Fin tSamples → ℝ) (gTerm rServing : ℝ) : ℝ :=
  ∏ s : RxBeamState, ∏ pq ∈ beamPairs pTx,
    Real.exp (-(∫ theta in (0 : ℝ)..(2 * Real.pi), ∫ r0 in xi..rMax,
      lamParent * mhcppCondPalmThinning xi lamParent r0 *
        (1 - compositeGLLaplaceGH mShape muHat sigmaHat tSamples w nu
          (gTerm * (pTx : ℝ) * rServing ^ alphaM /
            ((rServing ^ 2 + r0 ^ 2 - 2 * rServing * r0 * Real.cos theta) ^ (alphaM / 2)) *
            intercellBeamGainVal pTx gT gTHat gR gRHat s pq.1 pq.2)) *
        intercellBeamGainProb nTx nTy nRx nRy pTx s pq.1 pq.2 * r0))

/-! ### Appendix E: Frullani Integral Representation of Ergodic Capacity (Eq. 36) -/

/-- **Appendix E Eq. (36) Frullani identity** (`\cite[Lemma 2]{9258892}`): for any `S ≥ 0` and
positive noise/interference `N_0 > 0`,
`log_2(1 + S / N_0) = (1 / ln 2) * ∫_0^∞ (1 - exp (-z * S / N_0)) * exp (-z) / z dz`,
proved unconditionally via `ProbabilityTheory.frullani_integral_exp`. -/
theorem logb_one_add_eq_frullani {sigPow noisePow : ℝ} (hsig : 0 ≤ sigPow) (hnoise : 0 < noisePow) :
    Real.logb 2 (1 + sigPow / noisePow) =
      (1 / Real.log 2) *
        ∫ z in Set.Ioi (0 : ℝ),
          (Real.exp (-z) - Real.exp (-z * (1 + sigPow / noisePow))) / z := by
  have ha : 0 < (1 : ℝ) := one_pos
  have hb : 0 < 1 + sigPow / noisePow := by
    have : 0 ≤ sigPow / noisePow := div_nonneg hsig hnoise.le
    linarith
  have hfr := ProbabilityTheory.frullani_integral_exp hb ha
  have hlog : Real.logb 2 (1 + sigPow / noisePow) =
      (1 / Real.log 2) * Real.log ((1 + sigPow / noisePow) / 1) := by
    rw [div_one, Real.logb]
    ring
  rw [hlog, ← hfr]
  congr 2
  ext z
  simp only [mul_one]

/-- **Exact quantized ergodic capacity Frullani representation** (`access.tex` Appendix E,
Eq. 36): for any nonnegative desired signal `G ≥ 0`, nonnegative interferences `I_{m,a}, I_{s,a}`,
and positive thermal noise `N_0 = σ_n^2 N_R^u > 0`,
`log_2(1 + accessSinr q G I_{m,a} I_{s,a} N_0)` equals the Frullani integral with integrand
`exp (-z * ((I_{m,a} + I_{s,a}) / N_0 + δ_q G / ((1 + δ_q) N_0))) *`
`(1 - exp (-z * (G / ((1 + δ_q) N_0)))) * exp (-z) / z`. -/
theorem logb_one_add_accessSinr_eq_frullani (q : ℕ) {gA iMA iSA thermalNoise : ℝ}
    (hgA : 0 ≤ gA) (hiMA : 0 ≤ iMA) (hiSA : 0 ≤ iSA) (hN : 0 < thermalNoise) :
    Real.logb 2 (1 + accessSinr q gA iMA iSA thermalNoise) =
      (1 / Real.log 2) *
        ∫ z in Set.Ioi (0 : ℝ),
          Real.exp (-z * ((iMA + iSA) / thermalNoise +
              adcQuantFactor q * gA / ((1 + adcQuantFactor q) * thermalNoise))) *
            (1 - Real.exp (-z * (gA / ((1 + adcQuantFactor q) * thermalNoise)))) *
            (Real.exp (-z) / z) := by
  set dq : ℝ := adcQuantFactor q
  have hdq : 0 < dq := adcQuantFactor_pos q
  have hdq1 : 0 < 1 + dq := by linarith
  have hden_sinr : 0 < iMA + iSA + thermalNoise + dq * (gA + iMA + iSA + thermalNoise) := by
    positivity
  set b : ℝ := 1 + (iMA + iSA) / thermalNoise + dq * gA / ((1 + dq) * thermalNoise)
  set a : ℝ := 1 + (iMA + iSA) / thermalNoise + gA / thermalNoise
  have hb : 0 < b := by
    have h1 : 0 ≤ (iMA + iSA) / thermalNoise := div_nonneg (add_nonneg hiMA hiSA) hN.le
    have h2 : 0 ≤ dq * gA / ((1 + dq) * thermalNoise) := by positivity
    linarith
  have ha : 0 < a := by
    have h1 : 0 ≤ (iMA + iSA) / thermalNoise := div_nonneg (add_nonneg hiMA hiSA) hN.le
    have h2 : 0 ≤ gA / thermalNoise := div_nonneg hgA hN.le
    linarith
  have hab_div : a / b = 1 + accessSinr q gA iMA iSA thermalNoise := by
    rw [accessSinr_def, accessQuantNoise_def]
    change a / b = 1 + gA / (iMA + iSA + thermalNoise + dq * (gA + iMA + iSA + thermalNoise))
    simp only [a, b]
    field_simp [hN.ne', hdq1.ne', hden_sinr.ne']
    ring
  have hab_sub : a - b = gA / ((1 + dq) * thermalNoise) := by
    simp only [a, b]
    field_simp [hN.ne', hdq1.ne']
    ring
  have hfr := ProbabilityTheory.frullani_integral_exp ha hb
  have hlog : Real.logb 2 (1 + accessSinr q gA iMA iSA thermalNoise) =
      (1 / Real.log 2) * Real.log (a / b) := by
    rw [hab_div, Real.logb]
    ring
  rw [hlog, ← hfr]
  congr 2
  ext z
  have hexp_b :
      Real.exp (-z * b) =
        Real.exp (-z * ((iMA + iSA) / thermalNoise + dq * gA / ((1 + dq) * thermalNoise))) *
          Real.exp (-z) := by
    have harg :
        -z * b =
          -z * ((iMA + iSA) / thermalNoise + dq * gA / ((1 + dq) * thermalNoise)) + -z := by
      simp only [b]
      ring
    rw [harg, Real.exp_add]
  have hexp_a :
      Real.exp (-z * a) =
        Real.exp (-z * b) * Real.exp (-z * (gA / ((1 + dq) * thermalNoise))) := by
    have harg : -z * a = -z * b + -z * (gA / ((1 + dq) * thermalNoise)) := by
      rw [← hab_sub]
      ring
    rw [harg, Real.exp_add]
  rw [hexp_a, hexp_b]
  ring

/-- Monotonicity check for the ADC quantization noise ceiling (`access.tex` Section VI-B):
for `q = 5`, `adcQuantFactor 5 < 1 / 1500`. -/
theorem adcQuantFactor_five_lt : adcQuantFactor 5 < 1 / 1500 := by
  rw [adcQuantFactor_def]
  norm_num

/-- Non-vacuity and Table II simulation-parameter verification (`access.tex` Table II): with
`K = 512`, `q = 8`, `τ = 1`, `N_T^m = 1024`, `N_m = 8`, `N_T^s = 256`, `N_s = 4`, `N_R^s = 256`,
`N_R^u = 64`, `ξ = 100`, `λ̃_m = 2e-5`, the MHCPP retention probability, packing fraction,
beamforming probabilities, zero-forcing penalty, and ADC pole condition `τ * δ_q < 1` hold
simultaneously. -/
theorem tableII_domain_sanity :
    let q : ℕ := 8
    let kCount : ℕ := 512
    let nTm : ℕ := 1024
    let nM : ℕ := 8
    let nTs : ℕ := 256
    let nS : ℕ := 4
    let xi : ℝ := 100
    let lamParent : ℝ := 2 / 100000
    (0 < kCount ∧ 0 < nTm ∧ 0 < nM ∧ 0 < nTs ∧ 0 < nS) ∧
      (1 : ℝ) * adcQuantFactor q < 1 ∧
      0 < mhcppRetentionProb xi lamParent ∧
      mhcppRetentionProb xi lamParent < 1 ∧
      Real.pi * mhcppDensity xi lamParent * xi ^ 2 ∈ Set.Ioo 0 1 ∧
      0 ≤ zfSuccessProb nTm nM ∧ zfSuccessProb nTm nM ≤ 1 ∧
      0 ≤ zfSuccessProb nTs nS ∧ zfSuccessProb nTs nS ≤ 1 ∧
      ∑ s : RxBeamState, ∑ pq ∈ beamPairs nM,
        intercellBeamGainProb 32 32 8 8 nM s pq.1 pq.2 = 1 := by
  refine ⟨by norm_num, ?_, mhcppRetentionProb_pos (by norm_num) (by norm_num),
    mhcppRetentionProb_lt_one (by norm_num) (by norm_num),
    pi_mul_mhcppDensity_mul_sq_mem_Ioo (by norm_num) (by norm_num),
    zfSuccessProb_nonneg (by norm_num) _, zfSuccessProb_le_one (by norm_num) _,
    zfSuccessProb_nonneg (by norm_num) _, zfSuccessProb_le_one (by norm_num) _,
    intercellBeamGainProb_sum_eq_one 32 32 8 8 8⟩
  rw [adcQuantFactor_def]
  norm_num

end Papers.arxiv_2305_04615
