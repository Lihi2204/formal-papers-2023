module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Papers.arxiv_2305_09954.PudmpAlgorithm
public import Papers.arxiv_2305_09954.SinrAnalysis

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Baseband Rotation Invariance, Message Reliability, and Algorithm 1 Bridge (`arXiv:2305.09954`)

Formalizes the carrier-phase rotation invariance of baseband channel gains (`WCL.tex`, Section II-B
line 143 and Section III-A line 176), the equality between the forward-message precision
`(fwdDeltaToHVar ...)⁻¹` and `sinrAsy` (`\eqref{VN_delta_F_muv}`, `\eqref{aSINR}`), the strict
monotonicity of the posterior channel belief variance `beliefHVar` with respect to pilot-symbol
SINRs (`WCL.tex`, Section III-E, line 528), and an end-to-end `pudmpRun` instantiation of
Proposition 1 from Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song,
and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially
Uni-Directional Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.map_basebandChannelGain_properComplexGaussian`: carrier-phase rotation
  invariance of $\bar{\bm{g}} \sim \mathcal{CN}(\bm{0}, \bm{I}_K)$.
* `Papers.arxiv_2305_09954.fwdDeltaToHVar_inv_eq_sinrAsy`: forward-message precision identity
  `(fwdDeltaToHVar ...)⁻¹ = sinrAsy`.
* `Papers.arxiv_2305_09954.beliefHVar_lt_beliefHVar_of_sinr_lt`: posterior belief variance
  reliability comparison at variable node $h^m_k$.
* `Papers.arxiv_2305_09954.pudmpRun_rectWaveform_expected_sinr_lt`: end-to-end `pudmpRun`
  instantiation connecting `rectWaveform`, `effPilot`, `pudmpRun_pos`, and Proposition 1.

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section II-B (line 143) & Section III-A (line 176):
    `map_basebandChannelGain_properComplexGaussian`.
  * Section III-C.1 (`\eqref{VN_delta_F_muv}`, line 270) & Section III-E (`\eqref{aSINR}`,
    line 494): `fwdDeltaToHVar_inv_eq_sinrAsy`.
  * Section III-E (`\label{SINRana}`, line 528): `beliefHVar_lt_beliefHVar_of_sinr_lt`,
    `pudmpRun_rectWaveform_expected_sinr_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_09954

open MeasureTheory
open scoped ComplexOrder Matrix

/-- Carrier-phase rotation preserves the standard circularly symmetric complex Gaussian channel
distribution: if $\bar{\bm{g}} \sim \mathcal{CN}(\bm{0}, \bm{I}_K)$, then
$g_k = \bar{g}_k \exp(-j 2 \pi f_c \tau_k)$ also follows $\mathcal{CN}(\bm{0}, \bm{I}_K)$
(`WCL.tex`, Section II-B line 143 and Section III-A line 176). -/
theorem map_basebandChannelGain_properComplexGaussian {K : ℕ} (f_c : ℝ) (τ : Fin K → ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1).map
        (fun gBar k ↦ basebandChannelGain (gBar k) f_c (τ k)) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1 := by
  let U : Matrix (Fin K) (Fin K) ℂ :=
    Matrix.diagonal fun k ↦ Complex.exp (-Complex.I * (2 * Real.pi * f_c * τ k))
  have hfun : (fun gBar : Fin K → ℂ ↦ fun k ↦ basebandChannelGain (gBar k) f_c (τ k)) =
      fun gBar ↦ U *ᵥ gBar + 0 := by
    ext gBar k
    simp [U, Matrix.mulVec_diagonal, basebandChannelGain_def, mul_comm]
  have hunit : U * (1 : Matrix (Fin K) (Fin K) ℂ) * Uᴴ = 1 := by
    rw [Matrix.mul_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hphase : -Complex.I * (2 * ↑Real.pi * ↑f_c * ↑(τ a)) =
          ((-2 * Real.pi * f_c * τ a : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hphase, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  rw [hfun, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0
    Matrix.PosSemidef.one U 0, hunit]
  simp

/-- The precision `(fwdDeltaToHVar ... )⁻¹` of the forward message from $f^{m,k}_{\delta(l)}$ to
$h^m_k$ (`\eqref{VN_delta_F_muv}`) equals `sinrAsy` (`\eqref{aSINR}`). -/
theorem fwdDeltaToHVar_inv_eq_sinrAsy {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (lamHat : ℝ) (vBwd : Fin K → ℝ)
    (k : Fin K) (l : Fin L_p) :
    (fwdDeltaToHVar lamHat (fun k' ↦ effPilot w p τ k k' l) vBwd k)⁻¹ =
      sinrAsy w p τ lamHat vBwd k l := by
  rw [fwdDeltaToHVar_def, sinrAsy_def, inv_div]
  congr 2
  exact Finset.sum_congr rfl fun k' _ ↦ mul_comm _ _

/-- Posterior belief variance reliability comparison at variable node $h^m_k$ (`WCL.tex`, Section
III-E, line 528): higher forward-message precisions `(vFwd l)⁻¹` (i.e., higher SINRs across pilot
symbols, strictly higher at some `l₀`) yield a strictly smaller posterior belief variance
`beliefHVar`. -/
theorem beliefHVar_lt_beliefHVar_of_sinr_lt {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    {vFwdSyn vFwdAsy : Fin L_p → ℝ}
    (hvSyn : ∀ l, 0 < vFwdSyn l)
    (hle : ∀ l, (vFwdSyn l)⁻¹ ≤ (vFwdAsy l)⁻¹)
    (hlt : ∃ l₀, (vFwdSyn l₀)⁻¹ < (vFwdAsy l₀)⁻¹) :
    beliefHVar vFwdAsy gammaHat < beliefHVar vFwdSyn gammaHat := by
  rw [beliefHVar_def, beliefHVar_def]
  have hsumSyn_pos : 0 < ∑ l : Fin L_p, (vFwdSyn l)⁻¹ + gammaHat :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr (hvSyn l).le) hgamma
  obtain ⟨l₀, hl₀⟩ := hlt
  have hsum_lt : ∑ l : Fin L_p, (vFwdSyn l)⁻¹ + gammaHat <
      ∑ l : Fin L_p, (vFwdAsy l)⁻¹ + gammaHat :=
    add_lt_add_of_lt_of_le
      (Finset.sum_lt_sum (fun l _ ↦ hle l) ⟨l₀, Finset.mem_univ l₀, hl₀⟩) le_rfl
  exact inv_strictAnti₀ hsumSyn_pos hsum_lt

/-- End-to-end intended-domain instantiation connecting `rectWaveform 1 one_pos`, `effPilot`,
multi-iteration `pudmpRun` (`K = 3` users, `M = 2` antennas, `L_p = 4` pilot symbols, strictly
ordered delays `τ = ![0, 1 / 3, 2 / 3]`), and Proposition 1
(`expected_sinrSyn_lt_expected_sinrAsy_of_strictMono`). -/
theorem pudmpRun_rectWaveform_expected_sinr_lt (N_it : ℕ)
    (Y : Fin 2 → Fin 3 → Fin 4 → ℂ)
    {p₀ : Fin 3 → Fin 4 → ℂ} (hp₀ : ∀ k l, p₀ k l ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta)
    (m : Fin 2) (k : Fin 3) (l : Fin 4) :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    let st := pudmpRun N_it Y (fun k₁ l₁ k₂ ↦ effPilot w p₀ τ k₁ k₂ l₁) eta
    0 < st.lambdaHat k ∧
      (∀ k' : Fin 3, 0 < st.vBwd m k' k l) ∧
      (∫ p : Fin 3 × Fin 4 → ℂ,
          sinrSyn (fun a b ↦ p (a, b)) (st.lambdaHat k) (fun k' ↦ st.vBwd m k' k l) k l
          ∂gaussianPilotMeasure 3 4) <
        ∫ p : Fin 3 × Fin 4 → ℂ,
          sinrAsy w (fun a b ↦ p (a, b)) τ (st.lambdaHat k) (fun k' ↦ st.vBwd m k' k l) k l
          ∂gaussianPilotMeasure 3 4 := by
  intro w τ st
  have hmono : StrictMono τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [τ] at hab ⊢; norm_num
  have hspread : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := by
    intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hdiag : ∀ k₁ : Fin 3, ∀ l₁ : Fin 4, effPilot w p₀ τ k₁ k₁ l₁ ≠ 0 := by
    intro k₁ l₁
    rw [effPilot_self]
    exact hp₀ k₁ l₁
  obtain ⟨hlam, _, _, _, hvBwd⟩ :=
    pudmpRun_pos N_it (K := 3) (M := 2) (L_p := 4) (by decide) (by decide) Y
      (Pbar := fun k₁ l₁ k₂ ↦ effPilot w p₀ τ k₁ k₂ l₁) hdiag heta
  refine ⟨hlam k, fun k' ↦ hvBwd m k' k l, ?_⟩
  exact expected_sinrSyn_lt_expected_sinrAsy_of_strictMono (by decide) w τ hmono hspread
    (hlam k) (fun k' ↦ hvBwd m k' k l) k l

end Papers.arxiv_2305_09954
