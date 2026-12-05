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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# System Model, Hybrid Beamforming, and SINR Characterization

This module formalizes the system model, spatial thinning parameters, two-state blockage model,
lognormal shadowing path loss, subarray hybrid zero-forcing beamforming, and subcarrier SINR
definitions from Sections II–IV of `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».mhcppRetentionProb`, `mhcppDensity`: Type II MHCPP retention
  probability and effective gNB density (Eq. 1).
- `Papers.«arxiv-2305.04615».losProb`, `nlosProb`, `losIntensity`, `nlosIntensity`: exponential
  LoS/NLoS blockage probabilities and thinned PPP intensities (Eq. 2).
- `Papers.«arxiv-2305.04615».pathLossDB`, `pathLossLinear`,
  `pathLossDB_eq_ten_mul_logb_pathLossLinear`, `shadowingGain`, `lognormalMu`, `lognormalSigma`,
  `lognormalVar`: path loss and lognormal shadowing distribution (Eq. 3).
- `Papers.«arxiv-2305.04615».shadowingGain_law_eq_logNormalMeasure`, `integral_shadowingGain`:
  exact lognormal law and mean of `10 ^ (-0.1 * (β + χ))`.
- `Papers.«arxiv-2305.04615».zfSuccessProb`, `subarrayRFPrecoder`, `zfBasebandPrecoder`,
  `zfBasebandPrecoder_mul_right_inv`, `zfBasebandFirstCol`, `subarray_zf_precoder_norm_sq`:
  subarray hybrid precoding and zero-forcing baseband precoder cancellation (Eqs. 5–7, Remark 1).
- `Papers.«arxiv-2305.04615».backhaulSinr`, `accessSinr`, `effectiveSinr`:
  backhaul/access SINR formulas with ADC quantization noise and OFDM effective SINR
  (Eqs. 8a–14, Assumption 1).

## Source correspondence

- `access.tex` Section II-B, Eq. (1): Type II MHCPP retention probability and density.
- `access.tex` Section II-C.1, Eq. (2): exponential blockage probabilities.
- `access.tex` Section II-C.2, Eq. (3): path loss and lognormal shadowing model.
- `access.tex` Section III-B, Eqs. (5)–(7) & Remark 1: subarray hybrid beamforming and ZF penalty.
- `access.tex` Section IV, Eqs. (8a)–(14) & Assumption 1: SINR expressions and effective SINR.
-/

public section

namespace Papers.arxiv_2305_04615

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix

/-! ### Spatial Arrangement: Type II MHCPP (Section II-B, Eq. 1) -/

/-- Type II Matérn hard-core point process (MHCPP) retention probability
`ρ = (1 - exp (-π * ξ ^ 2 * λ̃ₘ)) / (π * ξ ^ 2 * λ̃ₘ)` for hard-core distance `ξ` and parent
PPP density `λ̃ₘ` (`access.tex` Eq. 1). -/
noncomputable def mhcppRetentionProb (ξ lamParent : ℝ) : ℝ :=
  (1 - Real.exp (-Real.pi * ξ ^ 2 * lamParent)) / (Real.pi * ξ ^ 2 * lamParent)

/-- Retained gNB density `λₘ = ρ * λ̃ₘ` of the Type II MHCPP (`access.tex` Eq. 1). -/
noncomputable def mhcppDensity (ξ lamParent : ℝ) : ℝ :=
  mhcppRetentionProb ξ lamParent * lamParent

theorem mhcppRetentionProb_def (ξ lamParent : ℝ) :
    mhcppRetentionProb ξ lamParent =
      (1 - Real.exp (-Real.pi * ξ ^ 2 * lamParent)) / (Real.pi * ξ ^ 2 * lamParent) := by
  unfold mhcppRetentionProb; rfl

theorem mhcppDensity_def (ξ lamParent : ℝ) :
    mhcppDensity ξ lamParent = mhcppRetentionProb ξ lamParent * lamParent := by
  unfold mhcppDensity; rfl

/-- Simplified expression `λₘ = (1 - exp (-π * ξ ^ 2 * λ̃ₘ)) / (π * ξ ^ 2)` when `λ̃ₘ ≠ 0`. -/
theorem mhcppDensity_eq {ξ lamParent : ℝ} (hlam : lamParent ≠ 0) :
    mhcppDensity ξ lamParent =
      (1 - Real.exp (-Real.pi * ξ ^ 2 * lamParent)) / (Real.pi * ξ ^ 2) := by
  rw [mhcppDensity_def, mhcppRetentionProb_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hξ : ξ = 0
  · simp [hξ]
  · field_simp [hlam, hξ, hpi]

/-- Positivity of the MHCPP retention probability for `ξ > 0` and `λ̃ₘ > 0`. -/
theorem mhcppRetentionProb_pos {ξ lamParent : ℝ} (hξ : 0 < ξ) (hlam : 0 < lamParent) :
    0 < mhcppRetentionProb ξ lamParent := by
  rw [mhcppRetentionProb_def]
  have hden : 0 < Real.pi * ξ ^ 2 * lamParent := by positivity
  have hexp : Real.exp (-Real.pi * ξ ^ 2 * lamParent) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  exact div_pos (sub_pos.mpr hexp) hden

/-- Strict upper bound `ρ < 1` for `ξ > 0` and `λ̃ₘ > 0`. -/
theorem mhcppRetentionProb_lt_one {ξ lamParent : ℝ} (hξ : 0 < ξ) (hlam : 0 < lamParent) :
    mhcppRetentionProb ξ lamParent < 1 := by
  rw [mhcppRetentionProb_def]
  have hden : 0 < Real.pi * ξ ^ 2 * lamParent := by positivity
  rw [div_lt_one hden]
  have hne : -Real.pi * ξ ^ 2 * lamParent ≠ 0 := by linarith
  have h1 := Real.add_one_lt_exp hne
  have h2 : -Real.pi * ξ ^ 2 * lamParent + 1 = 1 - Real.pi * ξ ^ 2 * lamParent := by ring
  linarith

/-- The hard-core packing fraction `π * λₘ * ξ ^ 2` lies strictly in `(0, 1)` for `ξ > 0, λ̃ₘ > 0`,
ensuring `4 - π * λₘ * ξ ^ 2 > 3 > 0` in contact-distance and Palm thinning formulas. -/
theorem pi_mul_mhcppDensity_mul_sq_mem_Ioo {ξ lamParent : ℝ} (hξ : 0 < ξ) (hlam : 0 < lamParent) :
    Real.pi * mhcppDensity ξ lamParent * ξ ^ 2 ∈ Set.Ioo 0 1 := by
  have hlam_ne : lamParent ≠ 0 := hlam.ne'
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  rw [mhcppDensity_eq hlam_ne]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq :
      Real.pi * ((1 - Real.exp (-Real.pi * ξ ^ 2 * lamParent)) / (Real.pi * ξ ^ 2)) * ξ ^ 2 =
        1 - Real.exp (-Real.pi * ξ ^ 2 * lamParent) := by
    field_simp [hpi, hξ_ne]
  rw [heq, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-Real.pi * ξ ^ 2 * lamParent) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < Real.pi * ξ ^ 2 * lamParent := by positivity
      linarith
    linarith
  · have : 0 < Real.exp (-Real.pi * ξ ^ 2 * lamParent) := Real.exp_pos _
    linarith

/-! ### Propagation Model: Two-State Blockage (Section II-C.1, Eq. 2) -/

/-- Line-of-sight (LoS) probability `p_L(r) = exp (-ϵ * r)` (`access.tex` Eq. 2). -/
noncomputable def losProb (eps r : ℝ) : ℝ :=
  Real.exp (-eps * r)

/-- Non-line-of-sight (NLoS) probability `p_N(r) = 1 - exp (-ϵ * r)` (`access.tex` Eq. 2). -/
noncomputable def nlosProb (eps r : ℝ) : ℝ :=
  1 - Real.exp (-eps * r)

/-- Thinned radial LoS IAB-node PPP intensity `λ_{s,L}(r) = λ_s * p_L(r)`. -/
noncomputable def losIntensity (lamS eps r : ℝ) : ℝ :=
  lamS * losProb eps r

/-- Thinned radial NLoS IAB-node PPP intensity `λ_{s,N}(r) = λ_s * p_N(r)`. -/
noncomputable def nlosIntensity (lamS eps r : ℝ) : ℝ :=
  lamS * nlosProb eps r

@[simp]
theorem losProb_add_nlosProb (eps r : ℝ) : losProb eps r + nlosProb eps r = 1 := by
  simp [losProb, nlosProb]

@[simp]
theorem losIntensity_add_nlosIntensity (lamS eps r : ℝ) :
    losIntensity lamS eps r + nlosIntensity lamS eps r = lamS := by
  simp [losIntensity, nlosIntensity, losProb, nlosProb]
  ring

theorem losProb_nonneg (eps r : ℝ) : 0 ≤ losProb eps r :=
  Real.exp_nonneg _

theorem losProb_le_one {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r) : losProb eps r ≤ 1 := by
  rw [losProb, Real.exp_le_one_iff]
  nlinarith

theorem nlosProb_nonneg {eps r : ℝ} (heps : 0 ≤ eps) (hr : 0 ≤ r) : 0 ≤ nlosProb eps r := by
  rw [nlosProb, sub_nonneg]
  exact losProb_le_one heps hr

theorem nlosProb_le_one (eps r : ℝ) : nlosProb eps r ≤ 1 := by
  rw [nlosProb]
  linarith [Real.exp_pos (-eps * r)]

/-! ### Path Loss and Lognormal Shadowing Model (Section II-C.2, Eq. 3) -/

/-- Reference path loss constant `β = 20 * log_{10}(4 * π * f_c / c)` (`access.tex` Eq. 3). -/
noncomputable def referencePathLossDB (fc c : ℝ) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * fc / c)

/-- Path loss in dB `L(x, y)[dB] = β + 10 * α * log_{10}(R) + χ` (`access.tex` Eq. 3). -/
noncomputable def pathLossDB (beta alpha dist chi : ℝ) : ℝ :=
  beta + 10 * alpha * Real.logb 10 dist + chi

/-- Linear path loss `L(x, y) = R ^ α / 10 ^ (-0.1 * (β + χ))` (`access.tex` Section II-C.2). -/
noncomputable def pathLossLinear (beta alpha dist chi : ℝ) : ℝ :=
  dist ^ alpha / (10 : ℝ) ^ (-(1 / 10 : ℝ) * (beta + chi))

/-- Lognormal shadowing factor `10 ^ (-0.1 * (β + χ))` (`access.tex` Section II-C.2). -/
noncomputable def shadowingGain (beta chi : ℝ) : ℝ :=
  (10 : ℝ) ^ (-(1 / 10 : ℝ) * (beta + chi))

/-- Lognormal location parameter `μ̂ = -0.1 * β * ln 10` (`access.tex` Section II-C.2). -/
noncomputable def lognormalMu (beta : ℝ) : ℝ :=
  -(1 / 10 : ℝ) * beta * Real.log 10

/-- Lognormal scale parameter `σ̂ = 0.1 * ζ * ln 10` (`access.tex` Section II-C.2). -/
noncomputable def lognormalSigma (zeta : ℝ) : ℝ :=
  (1 / 10 : ℝ) * zeta * Real.log 10

/-- Lognormal variance parameter `σ̂ ^ 2 = (0.1 * ζ * ln 10) ^ 2` as `ℝ≥0`. -/
noncomputable def lognormalVar (zeta : ℝ) : ℝ≥0 :=
  ⟨(lognormalSigma zeta) ^ 2, sq_nonneg _⟩

theorem pathLossDB_eq_ten_mul_logb_pathLossLinear {beta alpha dist chi : ℝ} (hdist : 0 < dist) :
    pathLossDB beta alpha dist chi =
      10 * Real.logb 10 (pathLossLinear beta alpha dist chi) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hlog10 : Real.log 10 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h10 (by norm_num)
  have hr1 : 0 < dist ^ alpha := Real.rpow_pos_of_pos hdist alpha
  have hr2 : 0 < (10 : ℝ) ^ (-(1 / 10 : ℝ) * (beta + chi)) := Real.rpow_pos_of_pos h10 _
  rw [pathLossDB, pathLossLinear, Real.logb_div hr1.ne' hr2.ne', Real.logb, Real.logb, Real.logb,
    Real.log_rpow hdist, Real.log_rpow h10]
  field_simp [hlog10]
  ring

theorem shadowingGain_eq_exp (beta chi : ℝ) :
    shadowingGain beta chi = Real.exp (lognormalMu beta - (1 / 10 : ℝ) * Real.log 10 * chi) := by
  rw [shadowingGain, lognormalMu, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
  congr 1
  ring

/-- Exact distribution of `10 ^ (-0.1 * (β + χ))` under `χ ~ N(0, ζ ^ 2)`: pushforward equals
`TauCeti.Probability.logNormalMeasure (lognormalMu beta) (lognormalVar zeta)`. -/
theorem shadowingGain_law_eq_logNormalMeasure (beta zeta : ℝ) :
    (gaussianReal 0 (⟨zeta ^ 2, sq_nonneg zeta⟩ : ℝ≥0)).map (shadowingGain beta) =
      TauCeti.Probability.logNormalMeasure (lognormalMu beta) (lognormalVar zeta) := by
  let v : ℝ≥0 := ⟨zeta ^ 2, sq_nonneg zeta⟩
  change (gaussianReal 0 v).map (shadowingGain beta) = _
  have hlin : shadowingGain beta =
      Real.exp ∘ ((fun y : ℝ ↦ lognormalMu beta + y) ∘
        fun chi : ℝ ↦ (-(1 / 10 : ℝ) * Real.log 10) * chi) := by
    ext chi
    simp [shadowingGain_eq_exp, sub_eq_add_neg]
  have hm1 : Measurable (fun y : ℝ ↦ lognormalMu beta + y) := by fun_prop
  have hm2 : Measurable (fun chi : ℝ ↦ (-(1 / 10 : ℝ) * Real.log 10) * chi) := by fun_prop
  rw [hlin, ← Measure.map_map Real.measurable_exp (hm1.comp hm2),
    ← Measure.map_map hm1 hm2,
    gaussianReal_map_const_mul, gaussianReal_map_const_add,
    TauCeti.Probability.logNormalMeasure_map_exp]
  simp only [mul_zero, zero_add]
  congr 2
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  change ((-(1 / 10 : ℝ) * Real.log 10) ^ 2) * (zeta ^ 2) = (lognormalSigma zeta) ^ 2
  simp [lognormalSigma]
  ring

/-- Mean of the lognormal shadowing gain `E[10 ^ (-0.1 * (β + χ))] = exp (μ̂ + 0.5 * σ̂ ^ 2)`
(`access.tex` Footnote 2 & Appendix B step `(a)`). -/
theorem integral_shadowingGain (beta zeta : ℝ) :
    ∫ chi, shadowingGain beta chi ∂gaussianReal 0 (⟨zeta ^ 2, sq_nonneg zeta⟩ : ℝ≥0) =
      Real.exp (lognormalMu beta + (lognormalVar zeta : ℝ) / 2) := by
  have hmeas : AEStronglyMeasurable (shadowingGain beta)
      (gaussianReal 0 (⟨zeta ^ 2, sq_nonneg zeta⟩ : ℝ≥0)) :=
    (Real.continuous_const_rpow (by norm_num : (10 : ℝ) ≠ 0)).comp
      (by fun_prop) |>.aestronglyMeasurable
  have h1 :
      ∫ x, x ∂((gaussianReal 0 (⟨zeta ^ 2, sq_nonneg zeta⟩ : ℝ≥0)).map (shadowingGain beta)) =
        ∫ chi, shadowingGain beta chi ∂gaussianReal 0 (⟨zeta ^ 2, sq_nonneg zeta⟩ : ℝ≥0) :=
    integral_map hmeas.aemeasurable aestronglyMeasurable_id
  rw [← h1, shadowingGain_law_eq_logNormalMeasure, TauCeti.Probability.integral_id_logNormalMeasure]

/-! ### Hybrid Beamforming and Zero-Forcing Penalty (Section III-B, Remark 1) -/

/-- Zero-forcing success probability `(1 - 1 / N_T) ^ (N - 1)` (`access.tex` Remark 1). -/
noncomputable def zfSuccessProb (nT nStreams : ℕ) : ℝ :=
  (1 - (1 : ℝ) / nT) ^ (nStreams - 1)

theorem zfSuccessProb_nonneg {nT : ℕ} (hnT : 1 ≤ nT) (nStreams : ℕ) :
    0 ≤ zfSuccessProb nT nStreams := by
  rw [zfSuccessProb]
  apply pow_nonneg
  have h1 : (1 : ℝ) ≤ (nT : ℝ) := by exact_mod_cast hnT
  have hpos : (0 : ℝ) < (nT : ℝ) := by linarith
  rw [sub_nonneg, div_le_one hpos]
  exact h1

theorem zfSuccessProb_le_one {nT : ℕ} (hnT : 1 ≤ nT) (nStreams : ℕ) :
    zfSuccessProb nT nStreams ≤ 1 := by
  rw [zfSuccessProb]
  apply pow_le_one₀
  · have h1 : (1 : ℝ) ≤ (nT : ℝ) := by exact_mod_cast hnT
    have hpos : (0 : ℝ) < (nT : ℝ) := by linarith
    rw [sub_nonneg, div_le_one hpos]
    exact h1
  · have : (0 : ℝ) ≤ (1 : ℝ) / nT := by positivity
    linarith

/-- Subarray block-diagonal RF precoder `F_RF ∈ ℂ^{(N_i * M_sub) × N_i}` whose `v`-th column has
norm-squared `1 / N_i` on block `v` (`access.tex` Eq. 5 & Remark 1). -/
noncomputable def subarrayRFPrecoder (nStreams subSize : ℕ)
    (a : Fin nStreams → Fin subSize → ℂ) : Matrix (Fin nStreams × Fin subSize) (Fin nStreams) ℂ :=
  fun ⟨u, s⟩ v ↦ if u = v then Real.sqrt (nStreams * subSize) * a v s else 0

/-- Zero-forcing baseband precoder `F_BB = H̃^H (H̃ H̃^H)^{-1}` (`access.tex` Eq. 7) for an
effective channel matrix `H̃ : Matrix (Fin nStreams) (Fin nStreams) ℂ`. -/
noncomputable def zfBasebandPrecoder {nStreams : ℕ}
    (hTilde : Matrix (Fin nStreams) (Fin nStreams) ℂ) :
    Matrix (Fin nStreams) (Fin nStreams) ℂ :=
  hTildeᴴ * (hTilde * hTildeᴴ)⁻¹

/-- Intra-cell interference cancellation identity (`access.tex` Eq. 7 & Section IV): whenever
`H̃ * H̃ᴴ` is nonsingular, applying the zero-forcing baseband precoder yields `H̃ * F_BB = I`,
eliminating all off-diagonal intra-cell interference. -/
theorem zfBasebandPrecoder_mul_right_inv {nStreams : ℕ}
    (hTilde : Matrix (Fin nStreams) (Fin nStreams) ℂ)
    (hdet : IsUnit (hTilde * hTildeᴴ).det) :
    hTilde * zfBasebandPrecoder hTilde = 1 := by
  rw [zfBasebandPrecoder, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (hTilde * hTildeᴴ) hdet

/-- First-stream baseband zero-forcing precoding vector `f_{BB,1} = [√(N_i / N_T), 0, ..., 0]^T`
(`access.tex` Remark 1). -/
noncomputable def zfBasebandFirstCol (nStreams subSize : ℕ) (h0 : 0 < nStreams) :
    Fin nStreams → ℂ :=
  fun v ↦ if v = ⟨0, h0⟩ then Real.sqrt ((nStreams : ℝ) / (nStreams * subSize)) else 0

/-- Norm-squared normalization check `‖F_RF f_{BB,1}‖_2^2 = 1` from `access.tex` Remark 1 whenever
each subarray steering block satisfies `∑ s, ‖a 0 s‖^2 = 1 / N_i`. -/
theorem subarray_zf_precoder_norm_sq {nStreams subSize : ℕ} (h0 : 0 < nStreams)
    (hsub : 0 < subSize) (a : Fin nStreams → Fin subSize → ℂ)
    (ha : ∑ s : Fin subSize, ‖a ⟨0, h0⟩ s‖ ^ 2 = (1 : ℝ) / nStreams) :
    ∑ idx : Fin nStreams × Fin subSize,
      ‖(subarrayRFPrecoder nStreams subSize a).mulVec
        (zfBasebandFirstCol nStreams subSize h0) idx‖ ^ 2 = 1 := by
  have hn_pos : (0 : ℝ) < nStreams := by exact_mod_cast h0
  have hsub_pos : (0 : ℝ) < subSize := by exact_mod_cast hsub
  have hprod_pos : (0 : ℝ) < (nStreams : ℝ) * subSize := mul_pos hn_pos hsub_pos
  have hEntry : ∀ u : Fin nStreams, ∀ s : Fin subSize,
      ‖(subarrayRFPrecoder nStreams subSize a).mulVec
        (zfBasebandFirstCol nStreams subSize h0) (u, s)‖ ^ 2 =
        if u = ⟨0, h0⟩ then (nStreams : ℝ) * ‖a ⟨0, h0⟩ s‖ ^ 2 else 0 := by
    intro u s
    rw [Matrix.mulVec, dotProduct]
    have hsum :
        (∑ v : Fin nStreams, subarrayRFPrecoder nStreams subSize a (u, s) v *
          zfBasebandFirstCol nStreams subSize h0 v) =
          if u = ⟨0, h0⟩ then
            (Real.sqrt ((nStreams : ℝ) * subSize) : ℂ) * a ⟨0, h0⟩ s *
              (Real.sqrt ((nStreams : ℝ) / ((nStreams : ℝ) * subSize)) : ℂ)
          else 0 := by
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp [subarrayRFPrecoder, zfBasebandFirstCol]
      · intro v _ hv
        simp [zfBasebandFirstCol, hv]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum]
    split_ifs with hu
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq1 : Real.sqrt ((nStreams : ℝ) * subSize) ^ 2 = (nStreams : ℝ) * subSize :=
        Real.sq_sqrt hprod_pos.le
      have hsq2 : Real.sqrt ((nStreams : ℝ) / ((nStreams : ℝ) * subSize)) ^ 2 =
          (nStreams : ℝ) / ((nStreams : ℝ) * subSize) :=
        Real.sq_sqrt (div_nonneg hn_pos.le hprod_pos.le)
      calc
        (Real.sqrt ((nStreams : ℝ) * subSize) * ‖a ⟨0, h0⟩ s‖ *
            Real.sqrt ((nStreams : ℝ) / ((nStreams : ℝ) * subSize))) ^ 2
          = Real.sqrt ((nStreams : ℝ) * subSize) ^ 2 *
              Real.sqrt ((nStreams : ℝ) / ((nStreams : ℝ) * subSize)) ^ 2 *
              ‖a ⟨0, h0⟩ s‖ ^ 2 := by ring
        _ = ((nStreams : ℝ) * subSize) * ((nStreams : ℝ) / ((nStreams : ℝ) * subSize)) *
              ‖a ⟨0, h0⟩ s‖ ^ 2 := by rw [hsq1, hsq2]
        _ = (nStreams : ℝ) * ‖a ⟨0, h0⟩ s‖ ^ 2 := by
            field_simp [hn_pos.ne', hsub_pos.ne']
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [hEntry]
  rw [Finset.sum_eq_single ⟨0, h0⟩]
  · simp [← Finset.mul_sum, ha, hn_pos.ne']
  · intro u _ hu
    simp [hu]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### SINR Characterization and OFDM Effective SINR (Section IV, Eqs. 8a–14) -/

/-- ADC uniform quantization noise factor `δ_q = 1 / (1.5 * 2 ^ (2 * q))` (`access.tex` Eq. 10). -/
noncomputable def adcQuantFactor (q : ℕ) : ℝ :=
  1 / ((3 / 2 : ℝ) * (2 : ℝ) ^ (2 * q))

theorem adcQuantFactor_def (q : ℕ) :
    adcQuantFactor q = 1 / ((3 / 2 : ℝ) * (2 : ℝ) ^ (2 * q)) := by
  unfold adcQuantFactor; rfl

theorem adcQuantFactor_pos (q : ℕ) : 0 < adcQuantFactor q := by
  rw [adcQuantFactor_def]
  positivity

/-- Backhaul ADC quantization noise power `E[|e_b[k]|^2]` (`access.tex` Eq. 11). -/
noncomputable def backhaulQuantNoise (q : ℕ) (gB iMB iSB etaDig eta pS k thermalNoise : ℝ) : ℝ :=
  adcQuantFactor q * (gB + etaDig * (eta * pS / k) + iMB + iSB + thermalNoise)

theorem backhaulQuantNoise_def (q : ℕ) (gB iMB iSB etaDig eta pS k thermalNoise : ℝ) :
    backhaulQuantNoise q gB iMB iSB etaDig eta pS k thermalNoise =
      adcQuantFactor q * (gB + etaDig * (eta * pS / k) + iMB + iSB + thermalNoise) := by
  unfold backhaulQuantNoise; rfl

/-- Access link ADC quantization noise power `E[|e_a[k]|^2]` (`access.tex` Section IV-B). -/
noncomputable def accessQuantNoise (q : ℕ) (gA iMA iSA thermalNoise : ℝ) : ℝ :=
  adcQuantFactor q * (gA + iMA + iSA + thermalNoise)

theorem accessQuantNoise_def (q : ℕ) (gA iMA iSA thermalNoise : ℝ) :
    accessQuantNoise q gA iMA iSA thermalNoise =
      adcQuantFactor q * (gA + iMA + iSA + thermalNoise) := by
  unfold accessQuantNoise; rfl

/-- Typical backhaul link SINR (`access.tex` Eq. 8a) incorporating ADC quantization noise. -/
noncomputable def backhaulSinr (q : ℕ) (gB iMB iSB etaDig eta pS k thermalNoise : ℝ) : ℝ :=
  gB / (iMB + iSB + eta * pS / k + thermalNoise +
    backhaulQuantNoise q gB iMB iSB etaDig eta pS k thermalNoise)

theorem backhaulSinr_def (q : ℕ) (gB iMB iSB etaDig eta pS k thermalNoise : ℝ) :
    backhaulSinr q gB iMB iSB etaDig eta pS k thermalNoise =
      gB / (iMB + iSB + eta * pS / k + thermalNoise +
        backhaulQuantNoise q gB iMB iSB etaDig eta pS k thermalNoise) := by
  unfold backhaulSinr; rfl

/-- Typical access link SINR (`access.tex` Eqs. 12a & 13a) incorporating ADC quantization noise. -/
noncomputable def accessSinr (q : ℕ) (gA iMA iSA thermalNoise : ℝ) : ℝ :=
  gA / (iMA + iSA + thermalNoise + accessQuantNoise q gA iMA iSA thermalNoise)

theorem accessSinr_def (q : ℕ) (gA iMA iSA thermalNoise : ℝ) :
    accessSinr q gA iMA iSA thermalNoise =
      gA / (iMA + iSA + thermalNoise + accessQuantNoise q gA iMA iSA thermalNoise) := by
  unfold accessSinr; rfl

/-- Effective OFDM SINR across `K` subcarriers (`access.tex` Eq. 14). -/
noncomputable def effectiveSinr (thetaTilde : ℝ) (kCount : ℕ) (sinrSubcarrier : Fin kCount → ℝ) :
    ℝ :=
  thetaTilde *
    Real.log ((1 / (kCount : ℝ)) * ∑ k : Fin kCount, Real.exp (sinrSubcarrier k / thetaTilde))

/-- Under Assumption 1 (`sinrSubcarrier k = s` for all `k` and `θ̃ > 0`, `K ≥ 1`), the effective
OFDM SINR equals the per-subcarrier SINR `s` (`access.tex` Section V, Eq. 14). -/
theorem effectiveSinr_const {thetaTilde s : ℝ} {kCount : ℕ} (hk : 0 < kCount)
    (ht : 0 < thetaTilde) :
    effectiveSinr thetaTilde kCount (fun _ ↦ s) = s := by
  have hk_pos : (0 : ℝ) < (kCount : ℝ) := by exact_mod_cast hk
  rw [effectiveSinr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (1 / (kCount : ℝ)) * ((kCount : ℝ) * Real.exp (s / thetaTilde)) =
      Real.exp (s / thetaTilde) := by
    field_simp [hk_pos.ne']
  rw [h1, Real.log_exp]
  field_simp [ht.ne']

end Papers.arxiv_2305_04615
