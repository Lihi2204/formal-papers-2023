module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie
   Mao, Chunxiao Jiang, Meixia Tao, "Vertical Federated Learning over Cloud-RAN: Convergence
   Analysis and System Optimization", arXiv:2305.06279 (v1), https://arxiv.org/abs/2305.06279.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06279.CloudRAN

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Zero-Forcing Precoding and Linearized Estimation

Formalizes Section III.A of Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao, Chunxiao Jiang, and
Meixia Tao, *Vertical Federated Learning over Cloud-RAN: Convergence Analysis and System
Optimization*, `arXiv:2305.06279v1` (`cran4vfl.tex:545–596`),
under standard Lean axioms.

## Main declarations

- **Uplink zero-forcing precoding**: `zfUplinkScalar`, `zfUplinkScalar_mul_dotProduct`,
  `norm_sq_zfUplinkScalar`, `zfPowerControlFactor`, `zfPowerControlFactor_nonneg`,
  `zfPowerControlFactor_pos`, `zfPowerControlFactor_le`, `norm_sq_zfUplinkScalar_le`,
  `uplinkTransmitPower_zfUplinkScalar_le`, `uplinkEstimate_zfUplinkScalar_eq`,
  `integral_uplinkEstimate_zfUplinkScalar_eq`, `integral_uplinkEstimate_zfUplinkScalar_of_hasLaw`.
- **Downlink zero-forcing combining**: `zfDownlinkScalar`, `zfDownlinkScalar_mul_dotProduct`,
  `norm_sq_zfDownlinkScalar`, `downlinkEstimate_zfDownlinkScalar_eq`,
  `downlinkNoiseVar_zfDownlinkScalar`, `integral_downlinkEstimate_zfDownlinkScalar_eq`,
  `integral_downlinkEstimate_zfDownlinkScalar_of_hasLaw`, `downlinkEstimate_zf_uplink_eq`.
- **Lemma 1, Taylor remainder bound, and counterexample**: `auxEstimate`, `linearizedAuxEstimate`,
  `integral_linearizedAuxEstimate_eq`, `integral_linearizedAuxEstimate_effectiveNoise_eq`,
  `abs_sub_linearized_le_of_hasDerivAt_on`, `abs_sub_linearized_le_of_hasDerivAt`,
  `integrable_comp_add_of_hasDerivAt`, `abs_integral_auxEstimate_sub_le`,
  `abs_integral_auxEstimate_sub_le_of_ae_abs_le`,
  `abs_integral_auxEstimate_sub_le_effectiveNoise`, `integral_auxEstimate_of_affine`,
  `integral_quadratic_auxEstimate_of_hasLaw_gaussianReal`,
  `not_unbiased_auxEstimate_of_quadratic`, `not_unbiased_auxEstimate_of_quadratic_gaussian`,
  `not_unbiased_downlinkEstimate_zf_quadratic_of_hasLaw`.

## Source correspondence

- `\eqref{eq: transmit scalar}` (`cran4vfl.tex:549–551`): `zfUplinkScalar`.
- `\eqref{eq: estimate s}` and uplink power control (`cran4vfl.tex:556–561`):
  `zfPowerControlFactor`, `norm_sq_zfUplinkScalar_le`, `uplinkEstimate_zfUplinkScalar_eq`,
  `integral_uplinkEstimate_zfUplinkScalar_eq`.
- `\eqref{eq: receiver design}` (`cran4vfl.tex:564–566`): `zfDownlinkScalar`.
- `\eqref{eq: estimate G1}` (`cran4vfl.tex:568–570`): `downlinkEstimate_zfDownlinkScalar_eq`,
  `downlinkEstimate_zf_uplink_eq`, `auxEstimate`.
- Lemma 1 (`\label{lemma}`, `\eqref{eq: taylor}`, `cran4vfl.tex:573–583`):
  `linearizedAuxEstimate`, `integral_linearizedAuxEstimate_eq`,
  `abs_integral_auxEstimate_sub_le`, `integral_auxEstimate_of_affine`, and
  `not_unbiased_auxEstimate_of_quadratic`.

## Formalization Notes

- Lemma 1 (`\label{lemma}`, `cran4vfl.tex:573–575`) states that `G_hat_i(s_hat)` becomes an
  unbiased estimate of `G_i(s)` when the uplink noise amplitude is small enough. For nonlinear
  `G`, this fails literally for arbitrarily small positive noise amplitude or variance
  (`not_unbiased_auxEstimate_of_quadratic`, `not_unbiased_auxEstimate_of_quadratic_gaussian`,
  `not_unbiased_downlinkEstimate_zf_quadratic_of_hasLaw`); unbiasedness holds exactly for the
  first-order Taylor linearization `\eqref{eq: taylor}` (`linearizedAuxEstimate`) and for affine
  `G`, while the true bias satisfies the quadratic `O(E[n_UL^2])` bound
  `abs_integral_auxEstimate_sub_le`.
-/

public section

namespace Papers.arxiv_2305_06279

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder NNReal ENNReal

/-! ### Private Helpers -/

private theorem star_mul_self_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem norm_sq_div_norm_sq_self (z : ℂ) (hz : z ≠ 0) :
    ‖star z / ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h2_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  have hne : ‖z‖ ^ 2 ≠ 0 := h2_pos.ne'
  rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg h2_pos.le, div_pow,
    sq (‖z‖ ^ 2), div_mul_cancel_left₀ hne]

private theorem integral_zero_and_sq_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (gaussianReal 0 v.toNNReal) P) :
    Integrable X P ∧ (∫ ω, X ω ∂P = 0) ∧
      Integrable (fun ω ↦ (X ω) ^ 2) P ∧ (∫ ω, (X ω) ^ 2 ∂P = v) := by
  have hmem2 := hX.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hInt1 : Integrable X P := hmem2.integrable one_le_two
  have hInt2 : Integrable (fun ω ↦ (X ω) ^ 2) P := hmem2.integrable_sq
  have hm : ∫ ω, X ω ∂P = 0 := by
    simpa only [id_eq, hX.map_eq, integral_id_gaussianReal] using
      (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hvar : Var[X; P] = v := by
    rw [← variance_id_map hX.aemeasurable, hX.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ hv]
  have hsq : ∫ ω, (X ω) ^ 2 ∂P = v := by
    have hve := variance_eq_integral hX.aemeasurable
    rw [hm] at hve
    simp only [sub_zero] at hve
    exact hve.symm.trans hvar
  exact ⟨hInt1, hm, hInt2, hsq⟩

private theorem uplinkNoiseVar_pos_of_ne_zero {M N : ℕ} {sigmaZSq eta : ℝ}
    (hσ : 0 < sigmaZSq) (heta : 0 < eta)
    {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_UL.PosSemidef)
    {m : Fin M × Fin N → ℂ} (hm : m ≠ 0) :
    0 < uplinkNoiseVar sigmaZSq Q_UL m eta := by
  rw [uplinkNoiseVar_def]
  refine mul_pos (inv_pos.mpr (mul_pos zero_lt_two heta)) ?_
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hq : 0 ≤ (star m ⬝ᵥ Q_UL *ᵥ m).re := by
    simpa only [Complex.zero_re] using Complex.re_le_re (hQ.dotProduct_mulVec_nonneg m)
  have hsm : (star m ⬝ᵥ ((sigmaZSq : ℂ) • (1 : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)) *ᵥ
      m).re = sigmaZSq * vecNormSq m := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, vecNormSq_eq_re_dotProduct]
  have hnorm_pos : 0 < vecNormSq m := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    rw [vecNormSq_def]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  linarith [mul_pos hσ hnorm_pos]

private theorem integrable_bool_of_prob {P : Measure Bool} [IsProbabilityMeasure P]
    (f : Bool → ℝ) : Integrable f P :=
  Integrable.of_finite

private theorem integral_bool_eq_sum {P : Measure Bool} [IsProbabilityMeasure P]
    (f : Bool → ℝ) : ∫ ω, f ω ∂P = P.real {true} * f true + P.real {false} * f false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul]

/-! ### Uplink Zero-Forcing Precoding (Section III.A) -/

section UplinkZF

variable {K M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uplink zero-forcing transmit scalar `\eqref{eq: transmit scalar}`:
`b_{UL,k} = √η * (mᴴ h_{UL,k})ᴴ / ‖mᴴ h_{UL,k}‖²`. -/
noncomputable def zfUplinkScalar (m : Fin M × Fin N → ℂ) (eta : ℝ)
    (h_UL_k : Fin M × Fin N → ℂ) : ℂ :=
  ((Real.sqrt eta : ℝ) : ℂ) * star (star m ⬝ᵥ h_UL_k) / ((‖star m ⬝ᵥ h_UL_k‖ ^ 2 : ℝ) : ℂ)

theorem zfUplinkScalar_def (m : Fin M × Fin N → ℂ) (eta : ℝ) :
    zfUplinkScalar m eta = fun h_UL_k ↦
      ((Real.sqrt eta : ℝ) : ℂ) * star (star m ⬝ᵥ h_UL_k) / ((‖star m ⬝ᵥ h_UL_k‖ ^ 2 : ℝ) : ℂ) :=
  by rfl

@[simp, grind =]
theorem zfUplinkScalar_apply (m : Fin M × Fin N → ℂ) (eta : ℝ) (h_UL_k : Fin M × Fin N → ℂ) :
    zfUplinkScalar m eta h_UL_k =
      ((Real.sqrt eta : ℝ) : ℂ) * star (star m ⬝ᵥ h_UL_k) / ((‖star m ⬝ᵥ h_UL_k‖ ^ 2 : ℝ) : ℂ) :=
  by rfl

/-- Channel-inversion cancellation for the uplink zero-forcing transmit scalar:
`b_{UL,k} * (mᴴ h_{UL,k}) = √η`. -/
theorem zfUplinkScalar_mul_dotProduct (m : Fin M × Fin N → ℂ) (eta : ℝ)
    {h_UL_k : Fin M × Fin N → ℂ} (h_ne : star m ⬝ᵥ h_UL_k ≠ 0) :
    zfUplinkScalar m eta h_UL_k * (star m ⬝ᵥ h_UL_k) = (Real.sqrt eta : ℂ) := by
  rw [zfUplinkScalar_apply, div_mul_eq_mul_div, mul_assoc, star_mul_self_ofReal_norm_sq]
  have hden : ((‖star m ⬝ᵥ h_UL_k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h_ne))
  exact mul_div_cancel_right₀ _ hden

/-- Exact squared modulus `‖b_{UL,k}‖² = η / ‖mᴴ h_{UL,k}‖²` of the uplink zero-forcing scalar
for `η ≥ 0`. -/
theorem norm_sq_zfUplinkScalar (m : Fin M × Fin N → ℂ) {eta : ℝ} (heta : 0 ≤ eta)
    {h_UL_k : Fin M × Fin N → ℂ} (h_ne : star m ⬝ᵥ h_UL_k ≠ 0) :
    ‖zfUplinkScalar m eta h_UL_k‖ ^ 2 = eta / ‖star m ⬝ᵥ h_UL_k‖ ^ 2 := by
  rw [zfUplinkScalar_apply, mul_div_assoc, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg eta), Real.sq_sqrt heta,
    norm_sq_div_norm_sq_self _ h_ne, div_eq_mul_inv]

/-- Uplink power control factor `η = P_UL * min_k ‖mᴴ h_{UL,k}‖²` (`cran4vfl.tex:561`). -/
noncomputable def zfPowerControlFactor [NeZero K] (P_UL : ℝ) (m : Fin M × Fin N → ℂ)
    (h_UL : Fin K → Fin M × Fin N → ℂ) : ℝ :=
  P_UL * Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖star m ⬝ᵥ h_UL k‖ ^ 2

theorem zfPowerControlFactor_def [NeZero K] (P_UL : ℝ) (m : Fin M × Fin N → ℂ) :
    zfPowerControlFactor (K := K) P_UL m = fun h_UL ↦
      P_UL * Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖star m ⬝ᵥ h_UL k‖ ^ 2 :=
  by rfl

@[simp, grind =]
theorem zfPowerControlFactor_apply [NeZero K] (P_UL : ℝ) (m : Fin M × Fin N → ℂ)
    (h_UL : Fin K → Fin M × Fin N → ℂ) :
    zfPowerControlFactor P_UL m h_UL =
      P_UL * Finset.univ.inf' Finset.univ_nonempty fun k ↦ ‖star m ⬝ᵥ h_UL k‖ ^ 2 :=
  by rfl

/-- Nonnegativity of `zfPowerControlFactor` when `P_UL ≥ 0`. -/
theorem zfPowerControlFactor_nonneg [NeZero K] {P_UL : ℝ} (hP : 0 ≤ P_UL)
    (m : Fin M × Fin N → ℂ) (h_UL : Fin K → Fin M × Fin N → ℂ) :
    0 ≤ zfPowerControlFactor P_UL m h_UL := by
  rw [zfPowerControlFactor_apply]
  refine mul_nonneg hP ?_
  rw [Finset.le_inf'_iff]
  intro k _
  exact sq_nonneg _

/-- Positivity of `zfPowerControlFactor` when `P_UL > 0` and all effective channel gains
`mᴴ h_{UL,k}` are nonzero. -/
theorem zfPowerControlFactor_pos [NeZero K] {P_UL : ℝ} (hP : 0 < P_UL)
    (m : Fin M × Fin N → ℂ) {h_UL : Fin K → Fin M × Fin N → ℂ}
    (h_ne : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) :
    0 < zfPowerControlFactor P_UL m h_UL := by
  rw [zfPowerControlFactor_apply]
  refine mul_pos hP ?_
  rw [Finset.lt_inf'_iff]
  intro k _
  exact sq_pos_of_pos (norm_pos_iff.mpr (h_ne k))

/-- Upper bound `η ≤ P_UL * ‖mᴴ h_{UL,k}‖²` for every device `k`. -/
theorem zfPowerControlFactor_le [NeZero K] {P_UL : ℝ} (hP : 0 ≤ P_UL)
    (m : Fin M × Fin N → ℂ) (h_UL : Fin K → Fin M × Fin N → ℂ) (k : Fin K) :
    zfPowerControlFactor P_UL m h_UL ≤ P_UL * ‖star m ⬝ᵥ h_UL k‖ ^ 2 := by
  rw [zfPowerControlFactor_apply]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) hP

/-- Each device's zero-forcing transmit scalar satisfies the power bound `‖b_{UL,k}‖² ≤ P_UL`. -/
theorem norm_sq_zfUplinkScalar_le [NeZero K] {P_UL : ℝ} (hP : 0 ≤ P_UL)
    (m : Fin M × Fin N → ℂ) {h_UL : Fin K → Fin M × Fin N → ℂ}
    (h_ne : ∀ k, star m ⬝ᵥ h_UL k ≠ 0) (k : Fin K) :
    ‖zfUplinkScalar m (zfPowerControlFactor P_UL m h_UL) (h_UL k)‖ ^ 2 ≤ P_UL := by
  rw [norm_sq_zfUplinkScalar m (zfPowerControlFactor_nonneg hP m h_UL) (h_ne k)]
  have hpos : 0 < ‖star m ⬝ᵥ h_UL k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (h_ne k))
  rw [div_le_iff₀ hpos]
  exact zfPowerControlFactor_le hP m h_UL k

/-- Compatibility of zero-forcing power control with the expected uplink transmit power
constraint `uplinkTransmitPower_le` (`\eqref{eq: uplink power constraint}`). -/
theorem uplinkTransmitPower_zfUplinkScalar_le [NeZero K] (P : Measure Ω) {P_UL : ℝ}
    (hP : 0 ≤ P_UL) (m : Fin M × Fin N → ℂ) {h_UL : Fin K → Fin N → Fin M → ℂ}
    (h_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0) {s : Fin K → Ω → ℝ}
    (hs_le : ∀ k, ∫ ω, (s k ω) ^ 2 ∂P ≤ 1) (k : Fin K) :
    let eta := zfPowerControlFactor P_UL m (fun j ↦ stackVec (h_UL j))
    let b_k := zfUplinkScalar m eta (stackVec (h_UL k))
    uplinkTransmitPower P b_k (s k) ≤ ‖b_k‖ ^ 2 ∧ uplinkTransmitPower P b_k (s k) ≤ P_UL :=
  uplinkTransmitPower_le P (hs_le k) (norm_sq_zfUplinkScalar_le hP m h_ne k)

/-- **Eq. (18) (`\eqref{eq: estimate s}`)**: under zero-forcing transmit scalars `b_{UL,k}`, the
central-server estimate equals `∑ k, s k` plus the effective uplink noise. -/
theorem uplinkEstimate_zfUplinkScalar_eq (m : Fin M × Fin N → ℂ) {eta : ℝ} (heta : 0 < eta)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (h_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0)
    (s : Fin K → ℝ) (z_UL q_UL : Fin N → Fin M → ℂ) :
    uplinkEstimate m eta (stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL
        (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s z_UL) q_UL)) =
      (∑ k : Fin K, s k) + effectiveUplinkNoise m eta (stackVec z_UL) (stackVec q_UL) := by
  rw [uplinkEstimate_eq_signal_add_noise]
  congr 1
  have hdot : star m ⬝ᵥ ∑ k : Fin K,
      (zfUplinkScalar m eta (stackVec (h_UL k)) * (s k : ℂ)) • stackVec (h_UL k) =
      (Real.sqrt eta : ℂ) * ((∑ k : Fin K, s k : ℝ) : ℂ) := by
    rw [dotProduct_sum]
    simp_rw [dotProduct_smul, smul_eq_mul, mul_right_comm _ (s _ : ℂ),
      fun k ↦ zfUplinkScalar_mul_dotProduct m eta (h_ne k), ← Finset.mul_sum,
      Complex.ofReal_sum]
  rw [hdot, Complex.re_ofReal_mul, Complex.ofReal_re,
    inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr heta)]

/-- Unbiasedness of `uplinkEstimate` under zero-forcing precoding for any integrable zero-mean
effective uplink noise. -/
theorem integral_uplinkEstimate_zfUplinkScalar_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (m : Fin M × Fin N → ℂ) {eta : ℝ} (heta : 0 < eta) (h_UL : Fin K → Fin N → Fin M → ℂ)
    (h_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0) (s : Fin K → ℝ)
    {z_UL q_UL : Ω → Fin N → Fin M → ℂ}
    (hInt : Integrable (fun ω ↦ effectiveUplinkNoise m eta (stackVec (z_UL ω))
      (stackVec (q_UL ω))) P)
    (hMean : ∫ ω, effectiveUplinkNoise m eta (stackVec (z_UL ω)) (stackVec (q_UL ω)) ∂P = 0) :
    ∫ ω, uplinkEstimate m eta (stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL
        (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s (z_UL ω)) (q_UL ω))) ∂P =
      ∑ k : Fin K, s k := by
  simp_rw [uplinkEstimate_zfUplinkScalar_eq m heta h_UL h_ne s]
  rw [integral_add (integrable_const _) hInt, integral_const, probReal_univ, one_smul, hMean,
    add_zero]

/-- Unbiasedness of `uplinkEstimate` under zero-forcing precoding for independent proper complex
Gaussian AWGN and quantization noise (`hasLaw_effectiveUplinkNoise`). -/
theorem integral_uplinkEstimate_zfUplinkScalar_of_hasLaw {P : Measure Ω} [IsProbabilityMeasure P]
    (m : Fin M × Fin N → ℂ) {sigmaZSq eta : ℝ} (hσ : 0 ≤ sigmaZSq) (heta : 0 < eta)
    {Q_UL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_UL.PosSemidef)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (h_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0)
    (s : Fin K → ℝ) {z_UL q_UL : Ω → Fin N → Fin M → ℂ}
    (hz : HasLaw (fun ω ↦ stackVec (z_UL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq : HasLaw (fun ω ↦ stackVec (q_UL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq : IndepFun (fun ω ↦ stackVec (z_UL ω)) (fun ω ↦ stackVec (q_UL ω)) P) :
    ∫ ω, uplinkEstimate m eta (stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL
        (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s (z_UL ω)) (q_UL ω))) ∂P =
      ∑ k : Fin K, s k := by
  have hLaw := hasLaw_effectiveUplinkNoise hσ heta.le hQ hz hq hzq m
  obtain ⟨hInt, hMean, -, -⟩ :=
    integral_zero_and_sq_of_gaussianReal (uplinkNoiseVar_nonneg hσ heta.le hQ m) hLaw
  exact integral_uplinkEstimate_zfUplinkScalar_eq m heta h_UL h_ne s hInt hMean

end UplinkZF

/-! ### Downlink Zero-Forcing Combining (Section III.A) -/

section DownlinkZF

variable {K M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Downlink zero-forcing receive scalar `\eqref{eq: receiver design}`:
`b_{DL,k} = (h_{DL,k}ᴴ u)ᴴ / ‖h_{DL,k}ᴴ u‖²`. -/
noncomputable def zfDownlinkScalar (u h_DL_k : Fin M × Fin N → ℂ) : ℂ :=
  star (star h_DL_k ⬝ᵥ u) / ((‖star h_DL_k ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ)

theorem zfDownlinkScalar_def (u : Fin M × Fin N → ℂ) :
    zfDownlinkScalar u = fun h_DL_k ↦
      star (star h_DL_k ⬝ᵥ u) / ((‖star h_DL_k ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) :=
  by rfl

@[simp, grind =]
theorem zfDownlinkScalar_apply (u h_DL_k : Fin M × Fin N → ℂ) :
    zfDownlinkScalar u h_DL_k =
      star (star h_DL_k ⬝ᵥ u) / ((‖star h_DL_k ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) :=
  by rfl

/-- Channel-inversion cancellation for the downlink zero-forcing receive scalar:
`b_{DL,k} * (h_{DL,k}ᴴ u) = 1`. -/
theorem zfDownlinkScalar_mul_dotProduct {u h_DL_k : Fin M × Fin N → ℂ}
    (h_ne : star h_DL_k ⬝ᵥ u ≠ 0) :
    zfDownlinkScalar u h_DL_k * (star h_DL_k ⬝ᵥ u) = 1 := by
  rw [zfDownlinkScalar_apply, div_mul_eq_mul_div, star_mul_self_ofReal_norm_sq]
  have hden : ((‖star h_DL_k ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr h_ne))
  exact div_self hden

/-- Exact squared modulus `‖b_{DL,k}‖² = (‖h_{DL,k}ᴴ u‖²)⁻¹` of the downlink zero-forcing
receive scalar. -/
theorem norm_sq_zfDownlinkScalar {u h_DL_k : Fin M × Fin N → ℂ}
    (h_ne : star h_DL_k ⬝ᵥ u ≠ 0) :
    ‖zfDownlinkScalar u h_DL_k‖ ^ 2 = (‖star h_DL_k ⬝ᵥ u‖ ^ 2)⁻¹ := by
  rw [zfDownlinkScalar_apply]
  exact norm_sq_div_norm_sq_self _ h_ne

/-- **Eq. (20) (`\eqref{eq: estimate G1}`)**: under zero-forcing receive scaling `b_{DL,k}`,
`downlinkEstimate` equals `G_val + effectiveDownlinkNoise`. -/
theorem downlinkEstimate_zfDownlinkScalar_eq (u h_DL_k : Fin N → Fin M → ℂ)
    (h_ne : star (stackVec h_DL_k) ⬝ᵥ stackVec u ≠ 0)
    (G_val : ℝ) (q_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) :
    downlinkEstimate (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
        (downlinkReceivedSignal h_DL_k (downlinkReconstructed u G_val q_DL) z_DL) =
      G_val + effectiveDownlinkNoise (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
        (stackVec h_DL_k) (stackVec q_DL) z_DL := by
  rw [downlinkEstimate_eq_signal_add_noise]
  congr 1
  rw [mul_right_comm, zfDownlinkScalar_mul_dotProduct h_ne, one_mul, Complex.ofReal_re]

/-- Effective downlink noise variance `\eqref{eq: downlink noise}` under the zero-forcing
receive scalar `zfDownlinkScalar`. -/
theorem downlinkNoiseVar_zfDownlinkScalar (u : Fin N → Fin M → ℂ) (sigmaZSq : ℝ)
    {h_DL_stk : Fin M × Fin N → ℂ} (h_ne : star h_DL_stk ⬝ᵥ stackVec u ≠ 0)
    (Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    downlinkNoiseVar (zfDownlinkScalar (stackVec u) h_DL_stk) sigmaZSq h_DL_stk Q_DL =
      (2 * ‖star h_DL_stk ⬝ᵥ stackVec u‖ ^ 2)⁻¹ *
        (sigmaZSq + (star h_DL_stk ⬝ᵥ Q_DL *ᵥ h_DL_stk).re) := by
  rw [downlinkNoiseVar_def, norm_sq_zfDownlinkScalar h_ne, div_eq_mul_inv, mul_inv,
    mul_comm _ (2⁻¹)]

/-- Unbiasedness of `downlinkEstimate` under zero-forcing combining for a deterministic `G_val`
and any integrable zero-mean effective downlink noise. -/
theorem integral_downlinkEstimate_zfDownlinkScalar_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (u h_DL_k : Fin N → Fin M → ℂ) (h_ne : star (stackVec h_DL_k) ⬝ᵥ stackVec u ≠ 0)
    (G_val : ℝ) {q_DL : Ω → Fin N → Fin M → ℂ} {z_DL : Ω → ℂ}
    (hInt : Integrable (fun ω ↦ effectiveDownlinkNoise
      (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
      (stackVec h_DL_k) (stackVec (q_DL ω)) (z_DL ω)) P)
    (hMean : ∫ ω, effectiveDownlinkNoise
      (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
      (stackVec h_DL_k) (stackVec (q_DL ω)) (z_DL ω) ∂P = 0) :
    ∫ ω, downlinkEstimate (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
        (downlinkReceivedSignal h_DL_k (downlinkReconstructed u G_val (q_DL ω)) (z_DL ω)) ∂P =
      G_val := by
  simp_rw [downlinkEstimate_zfDownlinkScalar_eq u h_DL_k h_ne G_val]
  rw [integral_add (integrable_const _) hInt, integral_const, probReal_univ, one_smul, hMean,
    add_zero]

/-- Unbiasedness of `downlinkEstimate` under zero-forcing combining for independent proper complex
Gaussian downlink noise (`hasLaw_effectiveDownlinkNoise`). -/
theorem integral_downlinkEstimate_zfDownlinkScalar_of_hasLaw {P : Measure Ω}
    [IsProbabilityMeasure P] (u h_DL_k : Fin N → Fin M → ℂ)
    (h_ne : star (stackVec h_DL_k) ⬝ᵥ stackVec u ≠ 0) (G_val : ℝ) {sigmaZSq : ℝ}
    (hσ : 0 ≤ sigmaZSq) {Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hQ : Q_DL.PosSemidef)
    {q_DL : Ω → Fin N → Fin M → ℂ} {z_DL : Ω → ℂ}
    (hq : HasLaw (fun ω ↦ stackVec (q_DL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz : IndepFun (fun ω ↦ stackVec (q_DL ω)) z_DL P) :
    ∫ ω, downlinkEstimate (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
        (downlinkReceivedSignal h_DL_k (downlinkReconstructed u G_val (q_DL ω)) (z_DL ω)) ∂P =
      G_val := by
  let b_DL := zfDownlinkScalar (stackVec u) (stackVec h_DL_k)
  have hLaw := hasLaw_effectiveDownlinkNoise b_DL hσ (stackVec h_DL_k) hQ hq hz hqz
  obtain ⟨hInt, hMean, -, -⟩ := integral_zero_and_sq_of_gaussianReal
    (downlinkNoiseVar_nonneg b_DL hσ (stackVec h_DL_k) hQ) hLaw
  exact integral_downlinkEstimate_zfDownlinkScalar_eq u h_DL_k h_ne G_val hInt hMean

/-- End-to-end Eq. (18) + Eq. (20) identity `\eqref{eq: estimate G1}`: composing uplink and
downlink zero-forcing yields `G (∑ k, s k + n_UL) + n_DL`. -/
theorem downlinkEstimate_zf_uplink_eq (m : Fin M × Fin N → ℂ) {eta : ℝ} (heta : 0 < eta)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (h_UL_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0)
    (u h_DL_k : Fin N → Fin M → ℂ) (h_DL_ne : star (stackVec h_DL_k) ⬝ᵥ stackVec u ≠ 0)
    (G : ℝ → ℝ) (s : Fin K → ℝ) (z_UL q_UL q_DL : Fin N → Fin M → ℂ) (z_DL : ℂ) :
    downlinkEstimate (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
        (downlinkReceivedSignal h_DL_k (downlinkReconstructed u (G (uplinkEstimate m eta
          (stackVec (uplinkQuantizedSignal (uplinkReceivedSignal h_UL
            (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s z_UL) q_UL)))) q_DL) z_DL) =
      G ((∑ k : Fin K, s k) + effectiveUplinkNoise m eta (stackVec z_UL) (stackVec q_UL)) +
        effectiveDownlinkNoise (zfDownlinkScalar (stackVec u) (stackVec h_DL_k))
          (stackVec h_DL_k) (stackVec q_DL) z_DL := by
  rw [downlinkEstimate_zfDownlinkScalar_eq u h_DL_k h_DL_ne,
    uplinkEstimate_zfUplinkScalar_eq m heta h_UL h_UL_ne s z_UL q_UL]

end DownlinkZF

/-! ### Lemma 1, First-Order Taylor Bound, and Quadratic Counterexample -/

section Lemma1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Device-`k` auxiliary estimate `\eqref{eq: estimate G1}`: `G (s + n_UL) + n_DL`. -/
def auxEstimate (G : ℝ → ℝ) (s n_UL n_DL : ℝ) : ℝ := G (s + n_UL) + n_DL

theorem auxEstimate_def (G : ℝ → ℝ) (s : ℝ) :
    auxEstimate G s = fun n_UL n_DL ↦ G (s + n_UL) + n_DL :=
  by rfl

@[simp, grind =]
theorem auxEstimate_apply (G : ℝ → ℝ) (s n_UL n_DL : ℝ) :
    auxEstimate G s n_UL n_DL = G (s + n_UL) + n_DL :=
  by rfl

/-- First-order Taylor linearized auxiliary estimate `\eqref{eq: taylor}`:
`G s + G' s * n_UL + n_DL`. -/
def linearizedAuxEstimate (G G' : ℝ → ℝ) (s n_UL n_DL : ℝ) : ℝ :=
  G s + G' s * n_UL + n_DL

theorem linearizedAuxEstimate_def (G G' : ℝ → ℝ) (s : ℝ) :
    linearizedAuxEstimate G G' s = fun n_UL n_DL ↦ G s + G' s * n_UL + n_DL :=
  by rfl

@[simp, grind =]
theorem linearizedAuxEstimate_apply (G G' : ℝ → ℝ) (s n_UL n_DL : ℝ) :
    linearizedAuxEstimate G G' s n_UL n_DL = G s + G' s * n_UL + n_DL :=
  by rfl

/-- **Linearized Lemma 1 (`\label{lemma}`, `\eqref{eq: taylor}`)**: for any zero-mean integrable
uplink and downlink noise, the first-order Taylor linearized estimate is unbiased. -/
theorem integral_linearizedAuxEstimate_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (G G' : ℝ → ℝ) (s : ℝ) {n_UL n_DL : Ω → ℝ} (hUL : Integrable n_UL P)
    (hDL : Integrable n_DL P) (hnUL : ∫ ω, n_UL ω ∂P = 0) (hnDL : ∫ ω, n_DL ω ∂P = 0) :
    ∫ ω, linearizedAuxEstimate G G' s (n_UL ω) (n_DL ω) ∂P = G s := by
  simp_rw [linearizedAuxEstimate_apply]
  have h1 : Integrable (fun ω ↦ G s + G' s * n_UL ω) P :=
    (integrable_const (G s)).add (hUL.const_mul (G' s))
  rw [integral_add h1 hDL, integral_add (integrable_const (G s)) (hUL.const_mul (G' s)),
    integral_const, probReal_univ, one_smul, integral_const_mul, hnUL, hnDL, mul_zero,
    add_zero, add_zero]

/-- Specialization of `integral_linearizedAuxEstimate_eq` to `effectiveUplinkNoise` and
`effectiveDownlinkNoise` under proper complex Gaussian noise laws. -/
theorem integral_linearizedAuxEstimate_effectiveNoise_eq {M N : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (G G' : ℝ → ℝ) (s : ℝ)
    {sigmaZSq eta : ℝ} (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta)
    {Q_UL Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ_UL : Q_UL.PosSemidef) (hQ_DL : Q_DL.PosSemidef)
    (m : Fin M × Fin N → ℂ) (b_DL : ℂ) (h_DL_stk : Fin M × Fin N → ℂ)
    {z_UL q_UL q_DL_stk : Ω → Fin M × Fin N → ℂ} {z_DL : Ω → ℂ}
    (hz_UL : HasLaw z_UL
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq_UL : HasLaw q_UL (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq_UL : IndepFun z_UL q_UL P)
    (hq_DL : HasLaw q_DL_stk (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz_DL : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz_DL : IndepFun q_DL_stk z_DL P) :
    ∫ ω, linearizedAuxEstimate G G' s
        (effectiveUplinkNoise m eta (z_UL ω) (q_UL ω))
        (effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω) (z_DL ω)) ∂P = G s := by
  obtain ⟨hIntUL, hMeanUL, -, -⟩ := integral_zero_and_sq_of_gaussianReal
    (uplinkNoiseVar_nonneg hσ heta hQ_UL m)
    (hasLaw_effectiveUplinkNoise hσ heta hQ_UL hz_UL hq_UL hzq_UL m)
  obtain ⟨hIntDL, hMeanDL, -, -⟩ := integral_zero_and_sq_of_gaussianReal
    (downlinkNoiseVar_nonneg b_DL hσ h_DL_stk hQ_DL)
    (hasLaw_effectiveDownlinkNoise b_DL hσ h_DL_stk hQ_DL hq_DL hz_DL hqz_DL)
  exact integral_linearizedAuxEstimate_eq G G' s hIntUL hIntDL hMeanUL hMeanDL

/-- Pointwise quadratic Taylor remainder bound on `[s - R, s + R]` assuming twice
differentiability and `|G'' x| ≤ M₂` on `[s - R, s + R]`. -/
theorem abs_sub_linearized_le_of_hasDerivAt_on {G G' G'' : ℝ → ℝ} {s R M₂ n : ℝ}
    (hn : |n| ≤ R) (hG : ∀ x ∈ Set.Icc (s - R) (s + R), HasDerivAt G (G' x) x)
    (hG' : ∀ x ∈ Set.Icc (s - R) (s + R), HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x ∈ Set.Icc (s - R) (s + R), |G'' x| ≤ M₂) :
    |G (s + n) - (G s + G' s * n)| ≤ (M₂ / 2) * n ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hab : min s (s + n) < max s (s + n) :=
    min_lt_max.mpr (by intro h; apply hn0; linarith)
  have hsub : Set.Icc (min s (s + n)) (max s (s + n)) ⊆ Set.Icc (s - R) (s + R) := by
    obtain ⟨hnL, hnR⟩ := abs_le.mp hn
    have hR : 0 ≤ R := (abs_nonneg n).trans hn
    intro x hx
    exact ⟨(le_min (by linarith) (by linarith)).trans hx.1,
      hx.2.trans (max_le (by linarith) (by linarith))⟩
  let φ : ℝ → ℝ := fun t ↦ G t - (G s + G' s * (t - s))
  let ψ : ℝ → ℝ := fun t ↦ (t - s) ^ 2 / 2
  have hφ_cont : ContinuousOn φ (Set.Icc (min s (s + n)) (max s (s + n))) := fun x hx ↦
    ((hG x (hsub hx)).continuousAt.sub
      (continuousAt_const.add (continuousAt_const.mul ((continuousAt_id).sub continuousAt_const)))
    ).continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.Icc (min s (s + n)) (max s (s + n))) := by
    fun_prop
  have hφ_diff : ∀ x ∈ Set.Ioo (min s (s + n)) (max s (s + n)),
      HasDerivAt φ (G' x - G' s) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun t ↦ G s + G' s * (t - s)) (G' s) x := by
      simpa using ((hasDerivAt_id x).sub_const s).const_mul (G' s) |>.const_add (G s)
    exact (hG x (hsub (Set.Ioo_subset_Icc_self hx))).sub hlin
  have hψ_diff : ∀ x ∈ Set.Ioo (min s (s + n)) (max s (s + n)),
      HasDerivAt ψ (x - s) x := fun x _ ↦ by
    have h : HasDerivAt (fun t ↦ (t - s) ^ 2 / 2) ((2 * (x - s) ^ (2 - 1) * 1) / 2) x :=
      (((hasDerivAt_id x).sub_const s).pow 2).div_const 2
    exact h.congr_deriv (by ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun x ↦ G' x - G' s)
    hab hφ_cont hφ_diff ψ (fun x ↦ x - s) hψ_cont hψ_diff
  have hc_sub : c - s ≠ 0 := by
    intro hcs
    have hce : c = s := sub_eq_zero.mp hcs
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · have : max s (s + n) = s := max_eq_left (by linarith)
      linarith [hc.2, hce]
    · have : min s (s + n) = s := min_eq_left (by linarith)
      linarith [hc.1, hce]
  have hs_mem : s ∈ Set.Icc (min s (s + n)) (max s (s + n)) :=
    ⟨min_le_left _ _, le_max_left _ _⟩
  have hG'_lip : |G' c - G' s| ≤ M₂ * |c - s| := by
    have hIcc : Convex ℝ (Set.Icc (min s (s + n)) (max s (s + n))) := convex_Icc _ _
    have h := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hG' x (hsub hx)).hasDerivWithinAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM₂ x (hsub hx))
      hs_mem (Set.Ioo_subset_Icc_self hc)
    simpa only [Real.norm_eq_abs] using h
  have hψ_abs : |ψ (max s (s + n)) - ψ (min s (s + n))| = n ^ 2 / 2 := by
    rcases le_total s (s + n) with hle | hle
    · simp only [ψ, min_eq_left hle, max_eq_right hle, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero, add_sub_cancel_left]
      exact abs_of_nonneg (by positivity)
    · simp only [ψ, min_eq_right hle, max_eq_left hle, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, zero_sub, add_sub_cancel_left, abs_neg]
      exact abs_of_nonneg (by positivity)
  have hφ_abs : |φ (max s (s + n)) - φ (min s (s + n))| = |G (s + n) - (G s + G' s * n)| := by
    rcases le_total s (s + n) with hle | hle
    · simp only [φ, min_eq_left hle, max_eq_right hle, sub_self, mul_zero, add_zero,
        add_sub_cancel_left, sub_zero]
    · simp only [φ, min_eq_right hle, max_eq_left hle, sub_self, mul_zero, add_zero,
        add_sub_cancel_left, zero_sub, abs_neg]
  have hEq := congrArg abs hratio
  simp only [abs_mul] at hEq
  rw [hψ_abs, hφ_abs] at hEq
  have hmul : |G (s + n) - (G s + G' s * n)| * |c - s| ≤ ((M₂ / 2) * n ^ 2) * |c - s| := by
    calc |G (s + n) - (G s + G' s * n)| * |c - s|
        = (n ^ 2 / 2) * |G' c - G' s| := hEq.symm
      _ ≤ (n ^ 2 / 2) * (M₂ * |c - s|) :=
          mul_le_mul_of_nonneg_left hG'_lip (by positivity)
      _ = ((M₂ / 2) * n ^ 2) * |c - s| := by ring
  exact le_of_mul_le_mul_right hmul (abs_pos.mpr hc_sub)

/-- Global quadratic Taylor remainder bound assuming `|G'' x| ≤ M₂` everywhere. -/
theorem abs_sub_linearized_le_of_hasDerivAt {G G' G'' : ℝ → ℝ} {M₂ : ℝ} (s n : ℝ)
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x, |G'' x| ≤ M₂) :
    |G (s + n) - (G s + G' s * n)| ≤ (M₂ / 2) * n ^ 2 :=
  abs_sub_linearized_le_of_hasDerivAt_on le_rfl (fun x _ ↦ hG x) (fun x _ ↦ hG' x)
    (fun x _ ↦ hM₂ x)

/-- Integrability of `ω ↦ G (s + n_UL ω)` under second-derivative boundedness and `L²` noise. -/
theorem integrable_comp_add_of_hasDerivAt {P : Measure Ω} [IsProbabilityMeasure P]
    {G G' G'' : ℝ → ℝ} {M₂ : ℝ} (s : ℝ) {n_UL : Ω → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x, |G'' x| ≤ M₂) (hInt1 : Integrable n_UL P)
    (hInt2 : Integrable (fun ω ↦ (n_UL ω) ^ 2) P) :
    Integrable (fun ω ↦ G (s + n_UL ω)) P := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hmeas : AEStronglyMeasurable (fun ω ↦ G (s + n_UL ω)) P :=
    hG_cont.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hInt1.aestronglyMeasurable)
  have hbound : Integrable (fun ω ↦ |G s| + |G' s| * |n_UL ω| + (M₂ / 2) * (n_UL ω) ^ 2) P :=
    ((integrable_const _).add (hInt1.abs.const_mul _)).add (hInt2.const_mul _)
  refine hbound.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hrem := abs_sub_linearized_le_of_hasDerivAt s (n_UL ω) hG hG' hM₂
  have htri : |G (s + n_UL ω)| ≤ |G (s + n_UL ω) - (G s + G' s * n_UL ω)| +
      |G s + G' s * n_UL ω| := by
    simpa only [sub_add_cancel] using abs_add_le (G (s + n_UL ω) - (G s + G' s * n_UL ω))
      (G s + G' s * n_UL ω)
  have hlin : |G s + G' s * n_UL ω| ≤ |G s| + |G' s| * |n_UL ω| := by
    simpa only [abs_mul] using abs_add_le (G s) (G' s * n_UL ω)
  rw [Real.norm_eq_abs]
  linarith

/-- **$C^2$ expectation bias bound for Lemma 1**: for zero-mean `L²` uplink noise and zero-mean
downlink noise, `|E[G(s + n_UL) + n_DL] - G(s)| ≤ (M₂ / 2) * E[n_UL²]`. -/
theorem abs_integral_auxEstimate_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {G G' G'' : ℝ → ℝ} {M₂ : ℝ} (s : ℝ) {n_UL n_DL : Ω → ℝ}
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x, |G'' x| ≤ M₂) (hIntUL1 : Integrable n_UL P)
    (hnUL : ∫ ω, n_UL ω ∂P = 0) (hIntUL2 : Integrable (fun ω ↦ (n_UL ω) ^ 2) P)
    (hIntDL : Integrable n_DL P) (hnDL : ∫ ω, n_DL ω ∂P = 0) :
    |∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P - G s| ≤ (M₂ / 2) * ∫ ω, (n_UL ω) ^ 2 ∂P := by
  have hIntG := integrable_comp_add_of_hasDerivAt s hG hG' hM₂ hIntUL1 hIntUL2
  have hIntLin : Integrable (fun ω ↦ G s + G' s * n_UL ω) P :=
    (integrable_const (G s)).add (hIntUL1.const_mul (G' s))
  have hlin_int : ∫ ω, (G s + G' s * n_UL ω) ∂P = G s := by
    rw [integral_add (integrable_const (G s)) (hIntUL1.const_mul (G' s)), integral_const,
      probReal_univ, one_smul, integral_const_mul, hnUL, mul_zero, add_zero]
  have hdiff_eq : (∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P) - G s =
      ∫ ω, (G (s + n_UL ω) - (G s + G' s * n_UL ω)) ∂P := by
    calc (∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P) - G s
        = (∫ ω, G (s + n_UL ω) ∂P) - ∫ ω, (G s + G' s * n_UL ω) ∂P := by
            rw [integral_add hIntG hIntDL, hnDL, add_zero, hlin_int]
      _ = ∫ ω, (G (s + n_UL ω) - (G s + G' s * n_UL ω)) ∂P :=
            (integral_sub hIntG hIntLin).symm
  rw [hdiff_eq]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |G (s + n_UL ω) - (G s + G' s * n_UL ω)| ∂P
      ≤ ∫ ω, (M₂ / 2) * (n_UL ω) ^ 2 ∂P :=
        integral_mono (hIntG.sub hIntLin).abs (hIntUL2.const_mul _)
          (fun ω ↦ abs_sub_linearized_le_of_hasDerivAt s (n_UL ω) hG hG' hM₂)
    _ = (M₂ / 2) * ∫ ω, (n_UL ω) ^ 2 ∂P := integral_const_mul _ _

/-- Local bounded-amplitude expectation bias bound when `|n_UL ω| ≤ R` a.e. and `|G''| ≤ M₂`
on `[s - R, s + R]`. -/
theorem abs_integral_auxEstimate_sub_le_of_ae_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {G G' G'' : ℝ → ℝ} {s R M₂ : ℝ} {n_UL n_DL : Ω → ℝ}
    (hn_ae : ∀ᵐ ω ∂P, |n_UL ω| ≤ R)
    (hG : ∀ x ∈ Set.Icc (s - R) (s + R), HasDerivAt G (G' x) x)
    (hG' : ∀ x ∈ Set.Icc (s - R) (s + R), HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x ∈ Set.Icc (s - R) (s + R), |G'' x| ≤ M₂)
    (hIntG : Integrable (fun ω ↦ G (s + n_UL ω)) P) (hIntUL1 : Integrable n_UL P)
    (hnUL : ∫ ω, n_UL ω ∂P = 0) (hIntUL2 : Integrable (fun ω ↦ (n_UL ω) ^ 2) P)
    (hIntDL : Integrable n_DL P) (hnDL : ∫ ω, n_DL ω ∂P = 0) :
    |∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P - G s| ≤ (M₂ / 2) * ∫ ω, (n_UL ω) ^ 2 ∂P := by
  have hIntLin : Integrable (fun ω ↦ G s + G' s * n_UL ω) P :=
    (integrable_const (G s)).add (hIntUL1.const_mul (G' s))
  have hlin_int : ∫ ω, (G s + G' s * n_UL ω) ∂P = G s := by
    rw [integral_add (integrable_const (G s)) (hIntUL1.const_mul (G' s)), integral_const,
      probReal_univ, one_smul, integral_const_mul, hnUL, mul_zero, add_zero]
  have hdiff_eq : (∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P) - G s =
      ∫ ω, (G (s + n_UL ω) - (G s + G' s * n_UL ω)) ∂P := by
    calc (∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P) - G s
        = (∫ ω, G (s + n_UL ω) ∂P) - ∫ ω, (G s + G' s * n_UL ω) ∂P := by
            rw [integral_add hIntG hIntDL, hnDL, add_zero, hlin_int]
      _ = ∫ ω, (G (s + n_UL ω) - (G s + G' s * n_UL ω)) ∂P :=
            (integral_sub hIntG hIntLin).symm
  rw [hdiff_eq]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |G (s + n_UL ω) - (G s + G' s * n_UL ω)| ∂P
      ≤ ∫ ω, (M₂ / 2) * (n_UL ω) ^ 2 ∂P :=
        integral_mono_ae (hIntG.sub hIntLin).abs (hIntUL2.const_mul _)
          (hn_ae.mono fun ω hω ↦ abs_sub_linearized_le_of_hasDerivAt_on hω hG hG' hM₂)
    _ = (M₂ / 2) * ∫ ω, (n_UL ω) ^ 2 ∂P := integral_const_mul _ _

/-- Expectation bias bound for `effectiveUplinkNoise` and `effectiveDownlinkNoise`:
`|E[G(s + n_UL) + n_DL] - G(s)| ≤ (M₂ / 2) * σ²_UL`. -/
theorem abs_integral_auxEstimate_sub_le_effectiveNoise {M N : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {G G' G'' : ℝ → ℝ} {M₂ : ℝ} (s : ℝ)
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, HasDerivAt G' (G'' x) x)
    (hM₂ : ∀ x, |G'' x| ≤ M₂)
    {sigmaZSq eta : ℝ} (hσ : 0 ≤ sigmaZSq) (heta : 0 ≤ eta)
    {Q_UL Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ_UL : Q_UL.PosSemidef) (hQ_DL : Q_DL.PosSemidef)
    (m : Fin M × Fin N → ℂ) (b_DL : ℂ) (h_DL_stk : Fin M × Fin N → ℂ)
    {z_UL q_UL q_DL_stk : Ω → Fin M × Fin N → ℂ} {z_DL : Ω → ℂ}
    (hz_UL : HasLaw z_UL
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq_UL : HasLaw q_UL (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq_UL : IndepFun z_UL q_UL P)
    (hq_DL : HasLaw q_DL_stk (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz_DL : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz_DL : IndepFun q_DL_stk z_DL P) :
    |∫ ω, (G (s + effectiveUplinkNoise m eta (z_UL ω) (q_UL ω)) +
        effectiveDownlinkNoise b_DL h_DL_stk (q_DL_stk ω) (z_DL ω)) ∂P - G s| ≤
      (M₂ / 2) * uplinkNoiseVar sigmaZSq Q_UL m eta := by
  obtain ⟨hIntUL1, hMeanUL, hIntUL2, hSqUL⟩ := integral_zero_and_sq_of_gaussianReal
    (uplinkNoiseVar_nonneg hσ heta hQ_UL m)
    (hasLaw_effectiveUplinkNoise hσ heta hQ_UL hz_UL hq_UL hzq_UL m)
  obtain ⟨hIntDL, hMeanDL, -, -⟩ := integral_zero_and_sq_of_gaussianReal
    (downlinkNoiseVar_nonneg b_DL hσ h_DL_stk hQ_DL)
    (hasLaw_effectiveDownlinkNoise b_DL hσ h_DL_stk hQ_DL hq_DL hz_DL hqz_DL)
  simpa only [hSqUL] using
    abs_integral_auxEstimate_sub_le s hG hG' hM₂ hIntUL1 hMeanUL hIntUL2 hIntDL hMeanDL

/-- Exact unbiasedness of the nonlinearized estimate `G (s + n_UL) + n_DL` when `G` is affine. -/
theorem integral_auxEstimate_of_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ → ℝ} (a b s : ℝ) (hG : ∀ x, G x = a * x + b) {n_UL n_DL : Ω → ℝ}
    (hIntUL : Integrable n_UL P) (hnUL : ∫ ω, n_UL ω ∂P = 0)
    (hIntDL : Integrable n_DL P) (hnDL : ∫ ω, n_DL ω ∂P = 0) :
    ∫ ω, (G (s + n_UL ω) + n_DL ω) ∂P = G s := by
  simp_rw [hG]
  have h1 : Integrable (fun ω ↦ a * (s + n_UL ω) + b) P :=
    ((integrable_const s).add hIntUL |>.const_mul a).add (integrable_const b)
  have h2 : Integrable (fun ω ↦ a * n_UL ω) P := hIntUL.const_mul a
  have hlin : (fun ω ↦ a * (s + n_UL ω) + b) = fun ω ↦ (a * s + b) + a * n_UL ω := by
    funext ω; ring
  rw [integral_add h1 hIntDL, hnDL, add_zero, hlin,
    integral_add (integrable_const (a * s + b)) h2, integral_const, probReal_univ, one_smul,
    integral_const_mul, hnUL, mul_zero, add_zero]

/-- Exact bias formula `E[(s + n_UL)² + n_DL] = s² + σ²` for Gaussian `n_UL ~ N(0, σ²)`. -/
theorem integral_quadratic_auxEstimate_of_hasLaw_gaussianReal {P : Measure Ω}
    [IsProbabilityMeasure P] (s : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) {n_UL n_DL : Ω → ℝ}
    (hnUL : HasLaw n_UL (gaussianReal 0 σSq.toNNReal) P)
    (hIntDL : Integrable n_DL P) (hnDL : ∫ ω, n_DL ω ∂P = 0) :
    ∫ ω, ((s + n_UL ω) ^ 2 + n_DL ω) ∂P = s ^ 2 + σSq := by
  obtain ⟨hInt1, hMean, hInt2, hSq⟩ := integral_zero_and_sq_of_gaussianReal hσ hnUL
  have hpoly : (fun ω ↦ (s + n_UL ω) ^ 2) = fun ω ↦ (s ^ 2 + 2 * s * n_UL ω) + (n_UL ω) ^ 2 := by
    funext ω; ring
  have hIntLin : Integrable (fun ω ↦ s ^ 2 + 2 * s * n_UL ω) P :=
    (integrable_const (s ^ 2)).add (hInt1.const_mul (2 * s))
  have hIntQuad : Integrable (fun ω ↦ (s + n_UL ω) ^ 2) P := by
    rw [hpoly]; exact hIntLin.add hInt2
  rw [integral_add hIntQuad hIntDL, hnDL, add_zero, hpoly, integral_add hIntLin hInt2,
    integral_add (integrable_const (s ^ 2)) (hInt1.const_mul (2 * s)), integral_const,
    probReal_univ, one_smul, integral_const_mul, hMean, mul_zero, add_zero, hSq]

/-- **Counterexample to literal Lemma 1 (`cran4vfl.tex:573–575`) under bounded noise**:
for `G x = x ^ 2`, every `s : ℝ`, and every `ε > 0`, a symmetric Bernoulli uplink noise
`n_UL ∈ {±ε}` has `|n_UL ω| ≤ ε` everywhere and zero mean, yet
`E[G(s + n_UL) + n_DL] = s ^ 2 + ε ^ 2 ≠ s ^ 2`. -/
theorem not_unbiased_auxEstimate_of_quadratic (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (n_UL n_DL : Bool → ℝ),
      (∀ ω, |n_UL ω| ≤ ε) ∧ Integrable n_UL P ∧ (∫ ω, n_UL ω ∂P = 0) ∧
      Integrable n_DL P ∧ (∫ ω, n_DL ω ∂P = 0) ∧
      ∫ ω, ((s + n_UL ω) ^ 2 + n_DL ω) ∂P = s ^ 2 + ε ^ 2 ∧
      ∫ ω, ((s + n_UL ω) ^ 2 + n_DL ω) ∂P ≠ s ^ 2 := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hpT : P.real {true} = 2⁻¹ := by
    simp [P, Measure.real, add_apply, smul_apply]
  have hpF : P.real {false} = 2⁻¹ := by
    simp [P, Measure.real, add_apply, smul_apply]
  let n_UL : Bool → ℝ := fun b ↦ if b then ε else -ε
  let n_DL : Bool → ℝ := fun _ ↦ 0
  have hint_P (f : Bool → ℝ) : ∫ ω, f ω ∂P = (2⁻¹ : ℝ) * f true + (2⁻¹ : ℝ) * f false := by
    rw [@integral_bool_eq_sum P hP f, hpT, hpF]
  refine ⟨P, hP, n_UL, n_DL, fun b ↦ by cases b <;> simp [n_UL, abs_of_pos hε],
    @integrable_bool_of_prob P hP n_UL,
    by rw [hint_P]; simp [n_UL],
    @integrable_bool_of_prob P hP n_DL,
    by rw [hint_P]; simp [n_DL], ?_, ?_⟩
  · rw [hint_P]; simp [n_UL, n_DL]; ring
  · rw [hint_P]; simp only [n_UL, n_DL, ↓reduceIte, Bool.false_eq_true, add_zero]
    have hsq : (2⁻¹ : ℝ) * (s + ε) ^ 2 + (2⁻¹ : ℝ) * (s + -ε) ^ 2 = s ^ 2 + ε ^ 2 := by ring
    rw [hsq]
    linarith [sq_pos_of_pos hε]

/-- **Gaussian counterexample to literal Lemma 1 (`cran4vfl.tex:573–575`)**:
for `G x = x ^ 2`, every `s : ℝ`, and every `δ > 0`, there exists Gaussian uplink noise
`n_UL ~ N(0, σ²)` with arbitrarily small variance `0 < σ² < δ` such that
`E[G(s + n_UL) + n_DL] = s ^ 2 + σ² ≠ s ^ 2`. -/
theorem not_unbiased_auxEstimate_of_quadratic_gaussian (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (σSq : ℝ) (P : Measure ℝ) (_ : IsProbabilityMeasure P) (n_UL n_DL : ℝ → ℝ),
      0 < σSq ∧ σSq < δ ∧ HasLaw n_UL (gaussianReal 0 σSq.toNNReal) P ∧
      Integrable n_DL P ∧ (∫ ω, n_DL ω ∂P = 0) ∧
      ∫ ω, ((s + n_UL ω) ^ 2 + n_DL ω) ∂P = s ^ 2 + σSq ∧
      ∫ ω, ((s + n_UL ω) ^ 2 + n_DL ω) ∂P ≠ s ^ 2 := by
  let σSq := δ / 2
  have hσ_pos : 0 < σSq := half_pos hδ
  have hσ_lt : σSq < δ := half_lt_self hδ
  let P : Measure ℝ := gaussianReal 0 σSq.toNNReal
  let n_DL : ℝ → ℝ := fun _ ↦ 0
  have hLaw : HasLaw id (gaussianReal 0 σSq.toNNReal) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hIntDL : Integrable n_DL P := integrable_zero ℝ ℝ P
  have hMeanDL : ∫ ω, n_DL ω ∂P = 0 := by simp [n_DL]
  have hEq : ∫ ω, ((s + id ω) ^ 2 + n_DL ω) ∂P = s ^ 2 + σSq :=
    integral_quadratic_auxEstimate_of_hasLaw_gaussianReal s hσ_pos.le hLaw hIntDL hMeanDL
  exact ⟨σSq, P, inferInstance, id, n_DL, hσ_pos, hσ_lt, hLaw,
    hIntDL, hMeanDL, hEq, by rw [hEq]; linarith⟩

/-- End-to-end Cloud-RAN zero-forcing counterexample to literal Lemma 1 for `G x = x ^ 2`:
whenever `σ_z² > 0`, `η > 0`, and `m ≠ 0`, the zero-forcing downlink estimate has expectation
`(∑ k, s k)² + σ²_UL ≠ (∑ k, s k)²`. -/
theorem not_unbiased_downlinkEstimate_zf_quadratic_of_hasLaw {K M N : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (m : Fin M × Fin N → ℂ) (hm : m ≠ 0)
    {sigmaZSq eta : ℝ} (hσ : 0 < sigmaZSq) (heta : 0 < eta)
    {Q_UL Q_DL : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hQ_UL : Q_UL.PosSemidef) (hQ_DL : Q_DL.PosSemidef)
    (h_UL : Fin K → Fin N → Fin M → ℂ) (h_UL_ne : ∀ k, star m ⬝ᵥ stackVec (h_UL k) ≠ 0)
    (u h_DL_k : Fin N → Fin M → ℂ) (h_DL_ne : star (stackVec h_DL_k) ⬝ᵥ stackVec u ≠ 0)
    (s : Fin K → ℝ) {z_UL q_UL q_DL : Ω → Fin N → Fin M → ℂ} {z_DL : Ω → ℂ}
    (hz_UL : HasLaw (fun ω ↦ stackVec (z_UL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hq_UL : HasLaw (fun ω ↦ stackVec (q_UL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Q_UL) P)
    (hzq_UL : IndepFun (fun ω ↦ stackVec (z_UL ω)) (fun ω ↦ stackVec (q_UL ω)) P)
    (hq_DL : HasLaw (fun ω ↦ stackVec (q_DL ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Q_DL) P)
    (hz_DL : HasLaw (fun ω (_ : Fin 1) ↦ z_DL ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((sigmaZSq : ℂ) • 1)) P)
    (hqz_DL : IndepFun (fun ω ↦ stackVec (q_DL ω)) z_DL P) :
    let b_DL := zfDownlinkScalar (stackVec u) (stackVec h_DL_k)
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    let est := fun ω ↦ downlinkEstimate b_DL (downlinkReceivedSignal h_DL_k
      (downlinkReconstructed u (G (uplinkEstimate m eta (stackVec (uplinkQuantizedSignal
        (uplinkReceivedSignal h_UL (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s
          (z_UL ω)) (q_UL ω))))) (q_DL ω)) (z_DL ω))
    (∫ ω, est ω ∂P = (∑ k : Fin K, s k) ^ 2 + uplinkNoiseVar sigmaZSq Q_UL m eta) ∧
      (∫ ω, est ω ∂P ≠ (∑ k : Fin K, s k) ^ 2) := by
  dsimp only
  let b_DL := zfDownlinkScalar (stackVec u) (stackVec h_DL_k)
  have heq (ω : Ω) : downlinkEstimate b_DL (downlinkReceivedSignal h_DL_k
      (downlinkReconstructed u ((uplinkEstimate m eta (stackVec (uplinkQuantizedSignal
        (uplinkReceivedSignal h_UL (fun k ↦ zfUplinkScalar m eta (stackVec (h_UL k))) s
          (z_UL ω)) (q_UL ω)))) ^ 2) (q_DL ω)) (z_DL ω)) =
      (∑ k : Fin K, s k +
        effectiveUplinkNoise m eta (stackVec (z_UL ω)) (stackVec (q_UL ω))) ^ 2 +
        effectiveDownlinkNoise b_DL (stackVec h_DL_k) (stackVec (q_DL ω)) (z_DL ω) :=
    downlinkEstimate_zf_uplink_eq m heta h_UL h_UL_ne u h_DL_k h_DL_ne (fun x ↦ x ^ 2) s
      (z_UL ω) (q_UL ω) (q_DL ω) (z_DL ω)
  have hLawUL := hasLaw_effectiveUplinkNoise hσ.le heta.le hQ_UL hz_UL hq_UL hzq_UL m
  have hLawDL :=
    hasLaw_effectiveDownlinkNoise b_DL hσ.le (stackVec h_DL_k) hQ_DL hq_DL hz_DL hqz_DL
  obtain ⟨hIntDL, hMeanDL, -, -⟩ := integral_zero_and_sq_of_gaussianReal
    (downlinkNoiseVar_nonneg b_DL hσ.le (stackVec h_DL_k) hQ_DL) hLawDL
  have hIntEq := integral_quadratic_auxEstimate_of_hasLaw_gaussianReal (∑ k : Fin K, s k)
    (uplinkNoiseVar_nonneg hσ.le heta.le hQ_UL m) hLawUL hIntDL hMeanDL
  dsimp only [b_DL] at heq
  simp_rw [heq]
  exact ⟨hIntEq, by rw [hIntEq]; linarith [uplinkNoiseVar_pos_of_ne_zero hσ heta hQ_UL hm]⟩

end Lemma1

end Papers.arxiv_2305_06279
