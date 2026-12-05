module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08906.Defs
public import Papers.arxiv_2311_08906.EssentialSpectrum
public import Papers.arxiv_2311_08906.HeavyTail

import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dual Fourier-Decay Discrete Spectrum Theorem

Formalization of Theorem 5 (`\label{T3}`, `main.tex:831-866`) of `arXiv:2311.08906`, dual to the
small-frequency / large-`x` theorem (Theorem 2, `\label{T2}`), when `μ₁ = V_max = V(0) > 0` and
the Fourier transform `Re â(ξ)` has power-law lower decay `≥ C ‖ξ‖^{-α}` at infinity while `V`
approaches `V_max` near the origin faster (`V(x) ≥ V_max - c ‖x‖^{γ}` with `γ > α`).

## Main declarations

* `Papers.«arxiv-2311.08906».theorem_T3`: existence and accumulation at `μ₁ = V_max` of
  infinitely many discrete eigenvalues in `(μ₁, μ₁ + a_max]` (Theorem 5, `\label{T3}`).

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`\label{T3}`, `main.tex:831-866`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap

namespace Papers.arxiv_2311_08906

section DualFourierDecay

variable {d : ℕ}

private theorem alpha_pos_of_kernelFourierRe_ge (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    {C α q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), q ≤ ‖ξ‖ → C * ‖ξ‖ ^ (-α) ≤ kernelFourierRe a ξ) :
    0 < α := by
  by_contra hle
  push Not at hle
  have hneg_nn : 0 ≤ -α := neg_nonneg.mpr hle
  have hmem := (tendsto_kernelFourierRe_cocompact a).eventually
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hC))
  obtain ⟨K, hK_cpct, hK_sub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨M, hM⟩ := hK_cpct.isBounded.exists_norm_le
  let R : ℝ := max (max q M) 1 + 1
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let ξ : EuclideanSpace ℝ (Fin d) := R • e
  have hR_pos : 0 < R := by positivity
  have hξ_norm : ‖ξ‖ = R := by
    dsimp [ξ, e]
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, PiLp.norm_single, norm_one, mul_one]
  have hξ_not_mem : ξ ∉ K := fun hξK ↦ by
    have := hM ξ hξK
    have : M < R := by dsimp [R]; linarith [le_max_right q M, le_max_left (max q M) 1]
    linarith
  have hξ_small : |kernelFourierRe a ξ| < C / 2 := by
    simpa [Real.dist_eq] using hK_sub hξ_not_mem
  have hξ_q : q ≤ ‖ξ‖ := by
    rw [hξ_norm]; dsimp [R]; linarith [le_max_left q M, le_max_left (max q M) 1]
  have hξ_1 : 1 ≤ ‖ξ‖ := by
    rw [hξ_norm]; dsimp [R]; linarith [le_max_right (max q M) 1]
  have hpow : 1 ≤ ‖ξ‖ ^ (-α) := Real.one_le_rpow hξ_1 hneg_nn
  have hlb : C ≤ kernelFourierRe a ξ := by
    calc C = C * 1 := (mul_one C).symm
      _ ≤ C * ‖ξ‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow hC.le
      _ ≤ kernelFourierRe a ξ := h2 ξ hξ_q
  linarith [(abs_lt.mp hξ_small).2]

private def dualCenter (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1

private theorem dualCenter_norm (hd : 0 < d) : ‖dualCenter hd‖ = 3 / 2 := by
  dsimp [dualCenter]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]

private def dualBump (hd : 0 < d) : ContDiffBump (dualCenter hd) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def dualRawSchwartz (hd : 0 < d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((dualBump hd).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (dualBump hd).contDiff)

private theorem dualRawSchwartz_apply (hd : 0 < d) (η : EuclideanSpace ℝ (Fin d)) :
    dualRawSchwartz hd η = ((dualBump hd η : ℝ) : ℂ) := rfl

private theorem dualRawSchwartz_l2_pos (hd : 0 < d) :
    0 < ‖(dualRawSchwartz hd).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hae : (dualRawSchwartz hd : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 :=
    ((dualRawSchwartz hd).coeFn_toLp 2 volume).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have hzero : dualRawSchwartz hd (dualCenter hd) = 0 :=
    congrFun (((dualRawSchwartz hd).continuous.ae_eq_iff_eq volume continuous_zero).mp hae)
      (dualCenter hd)
  have hone : dualRawSchwartz hd (dualCenter hd) = 1 := by
    rw [dualRawSchwartz_apply,
      (dualBump hd).one_of_mem_closedBall (Metric.mem_closedBall_self (dualBump hd).rIn_pos.le)]
    simp
  exact one_ne_zero (hone.symm.trans hzero)

private def dualBaseSchwartz (hd : 0 < d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((‖(dualRawSchwartz hd).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ) •
    dualRawSchwartz hd

private theorem dualBaseSchwartz_norm (hd : 0 < d) :
    ‖(dualBaseSchwartz hd).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ := ‖(dualRawSchwartz hd).toLp 2 (volume : Measure E)‖⁻¹
  have hsm : (dualBaseSchwartz hd).toLp 2 (volume : Measure E) =
      (c : ℂ) • (dualRawSchwartz hd).toLp 2 (volume : Measure E) := by
    apply Lp.ext
    filter_upwards [(dualBaseSchwartz hd).coeFn_toLp 2 volume,
      Lp.coeFn_smul (c : ℂ) ((dualRawSchwartz hd).toLp 2 volume),
      (dualRawSchwartz hd).coeFn_toLp 2 volume] with η h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl
  rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (dualRawSchwartz_l2_pos hd).ne']

private theorem dualBaseSchwartz_eq_zero_of_notMem (hd : 0 < d)
    {η : EuclideanSpace ℝ (Fin d)} (hη : ¬ (1 < ‖η‖ ∧ ‖η‖ < 2)) :
    dualBaseSchwartz hd η = 0 := by
  have hb : dualBump hd η = 0 := by
    by_contra hne
    have hmem : η ∈ Metric.ball (dualCenter hd) (1 / 2) := by
      have hsupp : η ∈ Function.support (dualBump hd) := hne
      rwa [(dualBump hd).support_eq] at hsupp
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hup : ‖η‖ < 2 := by
      calc ‖η‖ = ‖(η - dualCenter hd) + dualCenter hd‖ := by congr 1; abel
        _ ≤ ‖η - dualCenter hd‖ + ‖dualCenter hd‖ := norm_add_le _ _
        _ < 1 / 2 + 3 / 2 := by rw [dualCenter_norm hd]; linarith
        _ = 2 := by norm_num
    have hlo : 1 < ‖η‖ := by
      have htri : ‖dualCenter hd‖ ≤ ‖dualCenter hd - η‖ + ‖η‖ := by
        calc ‖dualCenter hd‖ = ‖(dualCenter hd - η) + η‖ := by congr 1; abel
          _ ≤ ‖dualCenter hd - η‖ + ‖η‖ := norm_add_le _ _
      rw [dualCenter_norm hd, norm_sub_rev] at htri
      linarith
    exact hη ⟨hlo, hup⟩
  change (((‖(dualRawSchwartz hd).toLp 2 volume‖⁻¹ : ℝ) : ℂ) * ((dualBump hd η : ℝ) : ℂ)) = 0
  rw [hb, Complex.ofReal_zero, mul_zero]

private def dualScaledSchwartz (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))
  ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (dualBaseSchwartz hd)

private theorem dualScaledSchwartz_apply (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    (η : EuclideanSpace ℝ (Fin d)) :
    dualScaledSchwartz hd hR η =
      ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * dualBaseSchwartz hd (R⁻¹ • η) := rfl

private theorem dualScaledSchwartz_eq_zero_of_notMem (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {η : EuclideanSpace ℝ (Fin d)} (hη : ¬ (R < ‖η‖ ∧ ‖η‖ < 2 * R)) :
    dualScaledSchwartz hd hR η = 0 := by
  have h1 : ¬ (1 < ‖R⁻¹ • η‖ ∧ ‖R⁻¹ • η‖ < 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    rintro ⟨hlo, hup⟩
    apply hη
    constructor
    · rw [lt_inv_mul_iff₀ hR] at hlo; linarith
    · rw [inv_mul_lt_iff₀ hR] at hup; linarith
  rw [dualScaledSchwartz_apply, dualBaseSchwartz_eq_zero_of_notMem hd h1, mul_zero]

private theorem dualScaledSchwartz_norm (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    ‖(dualScaledSchwartz hd hR).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Lp.integral_norm_sq_eq_norm_sq]
  have hsq : ∫ η : E, ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 =
      R ^ (-(d : ℝ)) * ∫ η : E, ‖dualBaseSchwartz hd (R⁻¹ • η)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(dualScaledSchwartz hd hR).coeFn_toLp 2 volume] with η hη
    rw [hη, dualScaledSchwartz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hR.le, show (-(d : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(d : ℝ) by push_cast; ring]
  have hcov : ∫ η : E, ‖dualBaseSchwartz hd (R⁻¹ • η)‖ ^ 2 =
      R ^ d * ∫ ζ : E, ‖dualBaseSchwartz hd ζ‖ ^ 2 := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun ζ : E ↦ ‖dualBaseSchwartz hd ζ‖ ^ 2)
      R⁻¹ (hR := (inv_pos.mpr hR).le), finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  have hbase : ∫ ζ : E, ‖dualBaseSchwartz hd ζ‖ ^ 2 = 1 := by
    have hnorm : ‖(dualBaseSchwartz hd).toLp 2 (volume : Measure E)‖ ^ 2 = 1 := by
      rw [dualBaseSchwartz_norm hd, one_pow]
    rw [← Lp.integral_norm_sq_eq_norm_sq] at hnorm
    have heq : ∫ ζ : E, ‖((dualBaseSchwartz hd).toLp 2 volume : E → ℂ) ζ‖ ^ 2 =
        ∫ ζ : E, ‖dualBaseSchwartz hd ζ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(dualBaseSchwartz hd).coeFn_toLp 2 volume] with ζ hζ
      rw [hζ]
    rw [← heq, hnorm]
  rw [hsq, hcov, hbase, mul_one, Real.rpow_neg hR.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero d hR.ne')]

private def dualPsi (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  𝓕⁻ ((dualScaledSchwartz hd hR).toLp 2 volume)

private theorem fourier_dualPsi (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    𝓕 (dualPsi hd hR) = (dualScaledSchwartz hd hR).toLp 2 volume :=
  FourierTransform.fourier_fourierInv_eq _

private theorem dualPsi_norm (hd : 0 < d) {R : ℝ} (hR : 0 < R) : ‖dualPsi hd hR‖ = 1 := by
  rw [← Lp.norm_fourier_eq, fourier_dualPsi, dualScaledSchwartz_norm hd hR]

private theorem dualPsi_ae_eq (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    (dualPsi hd hR : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦
      ((R ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((𝓕⁻ (dualBaseSchwartz hd) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) (R • x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : dualPsi hd hR = (𝓕⁻ (dualScaledSchwartz hd hR)).toLp 2 volume := by
    dsimp [dualPsi]; exact SchwartzMap.toLp_fourierInv_eq _
  have h2 : (dualPsi hd hR : E → ℂ) =ᵐ[volume]
      ⇑(𝓕⁻ (dualScaledSchwartz hd hR) : 𝓢(E, ℂ)) := by
    rw [h1]; exact (𝓕⁻ (dualScaledSchwartz hd hR) : 𝓢(E, ℂ)).coeFn_toLp 2 volume
  filter_upwards [h2] with x hx
  rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  have hsm : (dualScaledSchwartz hd hR : E → ℂ) =
      fun η ↦ (fun η ↦ dualBaseSchwartz hd (R⁻¹ • η)) η • ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    funext η; rw [dualScaledSchwartz_apply, smul_eq_mul, mul_comm]
  rw [hsm, TauCeti.fourier_smul_const, smul_eq_mul, mul_comm,
    ← Real.fourierInv_eq_fourier_neg,
    TauCeti.fourierInv_comp_smul (dualBaseSchwartz hd : E → ℂ) R⁻¹ x,
    finrank_euclideanSpace_fin, inv_pow, abs_inv,
    abs_of_pos (pow_pos hR d), inv_inv, Complex.real_smul, inv_inv,
    ← SchwartzMap.fourierInv_coe (dualBaseSchwartz hd)]
  rw [← mul_assoc]
  congr 1
  have hpow : R ^ (-(d : ℝ) / 2) * R ^ d = R ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]
    congr 1; ring
  rw [← Complex.ofReal_mul, hpow]

private theorem dualPsi_inner_eq_zero (hd : 0 < d) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hdisj : 2 * R₁ ≤ R₂ ∨ 2 * R₂ ≤ R₁) :
    ⟪dualPsi hd hR₁, dualPsi hd hR₂⟫_ℂ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← Lp.inner_fourier_eq, fourier_dualPsi, fourier_dualPsi, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(dualScaledSchwartz hd hR₁).coeFn_toLp 2 volume,
    (dualScaledSchwartz hd hR₂).coeFn_toLp 2 volume] with η h1 h2
  rw [h1, h2]
  by_cases hm1 : R₁ < ‖η‖ ∧ ‖η‖ < 2 * R₁
  · have hm2 : ¬ (R₂ < ‖η‖ ∧ ‖η‖ < 2 * R₂) := by
      rintro ⟨hlo, hup⟩
      rcases hdisj with h | h <;> linarith
    rw [dualScaledSchwartz_eq_zero_of_notMem hd hR₂ hm2, inner_zero_right, Pi.zero_apply]
  · rw [dualScaledSchwartz_eq_zero_of_notMem hd hR₁ hm1, inner_zero_left, Pi.zero_apply]

private theorem dualPsi_conv_inner_eq_zero (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hdisj : 2 * R₁ ≤ R₂ ∨ 2 * R₂ ≤ R₁) :
    ⟪convolutionOp a (dualPsi hd hR₁), dualPsi hd hR₂⟫_ℂ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [← inner_conj_symm, inner_convolutionOp_right, fourier_dualPsi, fourier_dualPsi]
  have hz : ∫ η : E, (kernelSymbol a : E → ℂ) η *
      ⟪((dualScaledSchwartz hd hR₂).toLp 2 volume : E → ℂ) η,
        ((dualScaledSchwartz hd hR₁).toLp 2 volume : E → ℂ) η⟫_ℂ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(dualScaledSchwartz hd hR₁).coeFn_toLp 2 volume,
      (dualScaledSchwartz hd hR₂).coeFn_toLp 2 volume] with η h1 h2
    rw [h1, h2]
    by_cases hm1 : R₁ < ‖η‖ ∧ ‖η‖ < 2 * R₁
    · have hm2 : ¬ (R₂ < ‖η‖ ∧ ‖η‖ < 2 * R₂) := by
        rintro ⟨hlo, hup⟩
        rcases hdisj with h | h <;> linarith
      rw [dualScaledSchwartz_eq_zero_of_notMem hd hR₂ hm2, inner_zero_left, mul_zero, Pi.zero_apply]
    · rw [dualScaledSchwartz_eq_zero_of_notMem hd hR₁ hm1, inner_zero_right, mul_zero,
        Pi.zero_apply]
  rw [hz, map_zero]

private theorem dualPsi_conv_re_inner_ge (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {C α q R : ℝ} (hC : 0 < C) (hα : 0 < α) (hR : 0 < R) (hqR : q ≤ 2 * Real.pi * R)
    (h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), q ≤ ‖ξ‖ → C * ‖ξ‖ ^ (-α) ≤ kernelFourierRe a ξ) :
    C * (4 * Real.pi) ^ (-α) * R ^ (-α) ≤
      (⟪convolutionOp a (dualPsi hd hR), dualPsi hd hR⟫_ℂ).re := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [re_inner_convolutionOp_self ha hsym (dualPsi hd hR), fourier_dualPsi]
  let lb : ℝ := C * (4 * Real.pi) ^ (-α) * R ^ (-α)
  have hlb_eq : lb = C * (4 * Real.pi * R) ^ (-α) := by
    rw [Real.mul_rpow (by positivity) hR.le]; ring
  have hnorm_sq : ∫ η : E,
      ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 = 1 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, dualScaledSchwartz_norm hd hR, one_pow]
  have hint1 : Integrable (fun η : E ↦
      lb * ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2) volume :=
    ((Lp.memLp ((dualScaledSchwartz hd hR).toLp 2 volume)).integrable_norm_rpow
      (by norm_num) (by norm_num) |>.congr (.of_forall fun _ ↦ by simp)).const_mul lb
  have hint2 : Integrable (fun η : E ↦ kernelFourierRe a ((2 * Real.pi) • η) *
      ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2) volume := by
    have hsq : Integrable (fun η : E ↦
        ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp ((dualScaledSchwartz hd hR).toLp 2 volume)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    refine hsq.bdd_mul (c := ∫ z : E, ‖a z‖) ((continuous_kernelFourierRe ha).comp
      (continuous_const_smul _)).aestronglyMeasurable (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, kernelFourierRe_def]
    exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a _)
  have hae_le : ∀ᵐ η ∂(volume : Measure E),
      lb * ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 ≤
        kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 := by
    filter_upwards [(dualScaledSchwartz hd hR).coeFn_toLp 2 volume] with η hη
    rw [hη]
    by_cases hm : R < ‖η‖ ∧ ‖η‖ < 2 * R
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hξ_norm : ‖(2 * Real.pi) • η‖ = 2 * Real.pi * ‖η‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hξ_lo : q ≤ ‖(2 * Real.pi) • η‖ := by
        rw [hξ_norm]
        exact hqR.trans (mul_le_mul_of_nonneg_left hm.1.le (by positivity))
      have hξ_hi : ‖(2 * Real.pi) • η‖ ≤ 4 * Real.pi * R := by
        rw [hξ_norm]; nlinarith [hm.2, Real.pi_pos]
      have hpow_le : (4 * Real.pi * R) ^ (-α) ≤ ‖(2 * Real.pi) • η‖ ^ (-α) := by
        refine Real.rpow_le_rpow_of_nonpos
          (by rw [hξ_norm]; exact mul_pos (by positivity) (hR.trans hm.1)) hξ_hi (by linarith)
      calc lb = C * (4 * Real.pi * R) ^ (-α) := hlb_eq
        _ ≤ C * ‖(2 * Real.pi) • η‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow_le hC.le
        _ ≤ kernelFourierRe a ((2 * Real.pi) • η) := h2 _ hξ_lo
    · rw [dualScaledSchwartz_eq_zero_of_notMem hd hR hm, norm_zero, sq,
        mul_zero, mul_zero, mul_zero]
  calc lb = lb * 1 := (mul_one lb).symm
    _ = ∫ η : E, lb * ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 := by
        rw [integral_const_mul, hnorm_sq]
    _ ≤ ∫ η : E, kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((dualScaledSchwartz hd hR).toLp 2 volume : E → ℂ) η‖ ^ 2 :=
        integral_mono_ae hint1 hint2 hae_le

private theorem integrable_rpow_mul_schwartz_norm_sq {γ : ℝ} (hγ : 0 < γ)
    (ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ γ * ‖(ψ₀ : _ → ℂ) y‖ ^ 2) volume := by
  let k : ℕ := ⌈γ⌉₊
  have hγ_le : γ ≤ k := Nat.le_ceil γ
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y‖ ^ 0 * ‖ψ₀ y‖ ^ 2 + ‖y‖ ^ k * ‖ψ₀ y‖ ^ 2) volume :=
    (ψ₀.integrable_norm_pow_mul_norm_sq 0).add (ψ₀.integrable_norm_pow_mul_norm_sq k)
  refine hdom.mono' (((continuous_norm.aemeasurable.pow_const γ).mul
    (ψ₀.continuous.aemeasurable.norm.pow_const 2)).aestronglyMeasurable.congr
      (.of_forall fun y ↦ by simp)) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
  by_cases hy : ‖y‖ ≤ 1
  · have hr : ‖y‖ ^ γ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hy hγ.le
    have h1 : ‖y‖ ^ γ * ‖ψ₀ y‖ ^ 2 ≤ 1 * ‖ψ₀ y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    have hnn : 0 ≤ ‖y‖ ^ k * ‖ψ₀ y‖ ^ 2 := by positivity
    simpa only [pow_zero] using le_add_of_le_of_nonneg h1 hnn
  · push Not at hy
    have hr : ‖y‖ ^ γ ≤ ‖y‖ ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hy.le hγ_le
    rw [Real.rpow_natCast] at hr
    have h2 : ‖y‖ ^ γ * ‖ψ₀ y‖ ^ 2 ≤ ‖y‖ ^ k * ‖ψ₀ y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    have hnn : 0 ≤ ‖y‖ ^ 0 * ‖ψ₀ y‖ ^ 2 := by positivity
    linarith

private theorem dualPsi_rpow_norm_sq_eq (hd : 0 < d) {γ R : ℝ} (hR : 0 < R) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ γ * ‖(dualPsi hd hR : _ → ℂ) x‖ ^ 2 =
      R ^ (-γ) * ∫ y : EuclideanSpace ℝ (Fin d),
        ‖y‖ ^ γ * ‖((𝓕⁻ (dualBaseSchwartz hd) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) y‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let ψ₀ : 𝓢(E, ℂ) := 𝓕⁻ (dualBaseSchwartz hd)
  have h1 : ∫ x : E, ‖x‖ ^ γ * ‖(dualPsi hd hR : E → ℂ) x‖ ^ 2 =
      (R ^ d * R ^ (-γ)) * ∫ x : E, ‖R • x‖ ^ γ * ‖(ψ₀ : E → ℂ) (R • x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [dualPsi_ae_eq hd hR] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hR.le,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hnorm : ‖x‖ ^ γ = R ^ (-γ) * ‖R • x‖ ^ γ := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _), ← mul_assoc,
        ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hnorm]; ring
  have hcov : ∫ x : E, ‖R • x‖ ^ γ * ‖(ψ₀ : E → ℂ) (R • x)‖ ^ 2 =
      (R ^ d)⁻¹ * ∫ y : E, ‖y‖ ^ γ * ‖(ψ₀ : E → ℂ) y‖ ^ 2 := by
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun y : E ↦ ‖y‖ ^ γ * ‖(ψ₀ : E → ℂ) y‖ ^ 2) R (hR := hR.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  rw [h1, hcov, ← mul_assoc]
  congr 1
  rw [mul_comm (R ^ d), mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR.ne'), mul_one]

private theorem integrable_rpow_mul_dualPsi_norm_sq (hd : 0 < d) {γ R : ℝ} (hγ : 0 < γ)
    (hR : 0 < R) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ γ * ‖(dualPsi hd hR : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let ψ₀ : 𝓢(E, ℂ) := 𝓕⁻ (dualBaseSchwartz hd)
  have h0 := integrable_rpow_mul_schwartz_norm_sq hγ ψ₀
  have hcomp := (integrable_comp_smul_iff volume
    (fun y : E ↦ ‖y‖ ^ γ * ‖(ψ₀ : E → ℂ) y‖ ^ 2) hR.ne').mpr h0
  have hscaled : Integrable (fun x : E ↦
      R ^ d * R ^ (-γ) * (‖R • x‖ ^ γ * ‖(ψ₀ : E → ℂ) (R • x)‖ ^ 2)) volume :=
    hcomp.const_mul _
  refine hscaled.congr ?_
  filter_upwards [dualPsi_ae_eq hd hR] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow,
    ← Real.rpow_natCast (R ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le,
    show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hnorm : ‖x‖ ^ γ = R ^ (-γ) * ‖R • x‖ ^ γ := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _), ← mul_assoc,
      ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hnorm]; ring

private theorem exists_pot_sub_vMax_bound
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {c γ ϑ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hϑ : 0 < ϑ)
    (h1 : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < ϑ → vMax V - c * ‖x‖ ^ γ ≤ V x) :
    ∃ C_pot : ℝ, 0 < C_pot ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        0 ≤ vMax V - V x ∧ vMax V - V x ≤ C_pot * ‖x‖ ^ γ := by
  let C_pot : ℝ := max c ((vMax V - vMin V) / ϑ ^ γ)
  have hC_pot : 0 < C_pot := lt_of_lt_of_le hc (le_max_left _ _)
  refine ⟨C_pot, hC_pot, ?_⟩
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  filter_upwards [hlo, hhi] with x hx_lo hx_hi
  refine ⟨sub_nonneg.mpr hx_hi, ?_⟩
  by_cases hx : ‖x‖ < ϑ
  · have hsub : vMax V - V x ≤ c * ‖x‖ ^ γ := by linarith [h1 x hx]
    exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · push Not at hx
    have hpow : ϑ ^ γ ≤ ‖x‖ ^ γ := Real.rpow_le_rpow hϑ.le hx hγ.le
    have hdiv : 1 ≤ ‖x‖ ^ γ / ϑ ^ γ := (one_le_div (Real.rpow_pos_of_pos hϑ γ)).mpr hpow
    have hv : 0 ≤ vMax V - vMin V := by linarith [hx_lo, hx_hi]
    calc vMax V - V x ≤ vMax V - vMin V := by linarith
      _ = (vMax V - vMin V) * 1 := (mul_one _).symm
      _ ≤ (vMax V - vMin V) * (‖x‖ ^ γ / ϑ ^ γ) := mul_le_mul_of_nonneg_left hdiv hv
      _ = ((vMax V - vMin V) / ϑ ^ γ) * ‖x‖ ^ γ := by ring
      _ ≤ C_pot * ‖x‖ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Theorem 3 (`\label{T3}`, `main.tex:835-849`)**:
If `0 < d`, `a ∈ L¹(ℝᵈ)` satisfies `a(-x) = conj(a(x))`, `V ∈ L^∞(ℝᵈ)` vanishes at infinity,
`μ₁ = V_max`, `V(x) ≥ V_max - c ‖x‖^γ` for `‖x‖ < ϑ`, `Re â(ξ) ≥ C ‖ξ‖^{-α}` for `‖ξ‖ ≥ q`, and
`γ > α`, then `nonlocalOp a V` has infinitely many discrete eigenvalues in `(μ₁, μ₁ + a_max]`
accumulating at `μ₁` (generalizing `\label{T3}` by omitting the automatic positivity/bounds on
`V_max`, `a_max` and the pointwise value `V(0)`). -/
theorem theorem_T3 {d : ℕ} (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V)
    (hmu1 : muOne a V = vMax V)
    {c C α γ : ℝ} (hc : 0 < c) (hC : 0 < C) (hγα : α < γ)
    (h1 : ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ < ϑ →
      vMax V - c * ‖x‖ ^ γ ≤ V x)
    (h2 : ∃ q : ℝ, 0 < q ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), q ≤ ‖ξ‖ →
      C * ‖ξ‖ ^ (-α) ≤ kernelFourierRe a ξ) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (muOne a V + aMax a)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (muOne a V + aMax a))) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨ϑ, hϑ, h1'⟩ := h1
  obtain ⟨q, hq, h2'⟩ := h2
  have hα : 0 < α := alpha_pos_of_kernelFourierRe_ge hd hC hq h2'
  have hγ : 0 < γ := hα.trans hγα
  have hbridge := infinite_inter_Ioc_and_accPt_of_neg_discreteEigenvaluesBelow hd ha hsym hV hV0
  rw [hmu1] at hbridge ⊢
  rw [add_comm (vMax V) (aMax a)]
  refine hbridge ?_
  obtain ⟨C_pot, hC_pot, hae_pot⟩ := exists_pot_sub_vMax_bound hV hc hγ hϑ h1'
  let ψ₀ : 𝓢(E, ℂ) := 𝓕⁻ (dualBaseSchwartz hd)
  let I₀ : ℝ := ∫ y : E, ‖y‖ ^ γ * ‖(ψ₀ : E → ℂ) y‖ ^ 2
  have hI₀_nn : 0 ≤ I₀ :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  let c_a : ℝ := C * (4 * Real.pi) ^ (-α)
  have hc_a : 0 < c_a := by dsimp [c_a]; positivity
  let c_v : ℝ := C_pot * I₀
  have hc_v : 0 ≤ c_v := mul_nonneg hC_pot.le hI₀_nn
  have htend_gap : Tendsto (fun R : ℝ ↦ c_v * R ^ (-(γ - α))) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_const_nhds (x := c_v)).mul
      (tendsto_rpow_neg_atTop (sub_pos.mpr hγα))
  obtain ⟨R_gap, hR_gap⟩ := Metric.tendsto_atTop.mp htend_gap (c_a / 2) (half_pos hc_a)
  let R₀ : ℝ := max (max (q / (2 * Real.pi)) R_gap) 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  let R : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ k * R₀
  have hR_pos (k : ℕ) : 0 < R k := mul_pos (pow_pos (by norm_num) k) hR₀_pos
  have hR_ge_R0 (k : ℕ) : R₀ ≤ R k := by
    simpa using le_mul_of_one_le_left hR₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  have hR_disj {m n : ℕ} (hmn : m ≠ n) : 2 * R m ≤ R n ∨ 2 * R n ≤ R m := by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · left; dsimp [R]
      have hpow : (2 : ℝ) * 3 ^ m ≤ 3 ^ n := by
        calc (2 : ℝ) * 3 ^ m ≤ 3 * 3 ^ m := by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]
          _ = 3 ^ (m + 1) := by rw [pow_succ']
          _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith [hR₀_pos]
    · right; dsimp [R]
      have hpow : (2 : ℝ) * 3 ^ n ≤ 3 ^ m := by
        calc (2 : ℝ) * 3 ^ n ≤ 3 * 3 ^ n := by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) n]
          _ = 3 ^ (n + 1) := by rw [pow_succ']
          _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hlt
      nlinarith [hR₀_pos]
  let f : ℕ → Lp ℂ 2 (volume : Measure E) := fun k ↦ dualPsi hd (hR_pos k)
  have hf_orth : Orthonormal ℂ f := ⟨fun k ↦ dualPsi_norm hd (hR_pos k),
    fun {m n} hmn ↦ dualPsi_inner_eq_zero hd (hR_pos m) (hR_pos n) (hR_disj hmn)⟩
  let T := -nonlocalOp a V
  have hH : ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := not_finiteDimensional_L2 hd
  have hT : IsSelfAdjoint (-nonlocalOp a V) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
    have hsym_op : ∀ u v, ⟪nonlocalOp a V u, v⟫_ℂ = ⟪u, nonlocalOp a V v⟫_ℂ :=
      (isSelfAdjoint_nonlocalOp hsym V).isSymmetric
    change ⟪(-nonlocalOp a V) x, y⟫_ℂ = ⟪x, (-nonlocalOp a V) y⟫_ℂ
    rw [neg_apply, inner_neg_left, hsym_op x y, neg_apply, inner_neg_right]
  have hess : essentialInf T = -vMax V := by
    rw [essentialInf_neg_nonlocalOp hd ha hsym hV hV0, hmu1]
  have hpot_diag (k : ℕ) : -c_v * (R k) ^ (-γ) ≤
      (⟪potentialOp V (f k) - (vMax V : ℂ) • f k, f k⟫_ℂ).re := by
    have hsub : (⟪potentialOp V (f k) - (vMax V : ℂ) • f k, f k⟫_ℂ).re =
        -(∫ x : E, (vMax V - V x) * ‖(f k : E → ℂ) x‖ ^ 2) := by
      have hself : (⟪f k, f k⟫_ℂ).re = ‖f k‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
        Complex.re_ofReal_mul, hself, re_inner_potentialOp_self hV,
        ← Lp.integral_norm_sq_eq_norm_sq (f k), ← integral_const_mul]
      have hint_sq : Integrable (fun x : E ↦ ‖(f k : E → ℂ) x‖ ^ 2) volume := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp (f k)).integrable_norm_rpow (by norm_num) (by norm_num)
      have hint_V : Integrable (fun x : E ↦ V x * ‖(f k : E → ℂ) x‖ ^ 2) volume := by
        obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
        refine hint_sq.bdd_mul (c := max |vMin V| |vMax V|) hV.aestronglyMeasurable ?_
        filter_upwards [hlo, hhi] with x hxlo hxhi
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left |vMin V| |vMax V|))
            (le_trans (neg_abs_le (vMin V)) hxlo),
          le_trans hxhi (le_trans (le_abs_self (vMax V)) (le_max_right |vMin V| |vMax V|))⟩
      rw [← integral_neg, ← integral_sub hint_V (hint_sq.const_mul (vMax V))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    have hint_pot : Integrable (fun x : E ↦ (vMax V - V x) * ‖(f k : E → ℂ) x‖ ^ 2) volume := by
      have hint_sq : Integrable (fun x : E ↦ ‖(f k : E → ℂ) x‖ ^ 2) volume := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (Lp.memLp (f k)).integrable_norm_rpow (by norm_num) (by norm_num)
      have hbd : ∃ M : ℝ, ∀ᵐ x : E, |vMax V - V x| ≤ M := by
        obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
        refine ⟨|vMax V - vMin V|, ?_⟩
        filter_upwards [hlo, hhi] with x hx1 hx2
        rw [abs_of_nonneg (sub_nonneg.mpr hx2)]
        exact le_trans (sub_le_sub_left hx1 (vMax V)) (le_abs_self _)
      obtain ⟨Mb, hMb⟩ := hbd
      exact hint_sq.bdd_mul (c := Mb) (continuous_const.aestronglyMeasurable.sub
        hV.aestronglyMeasurable)
        (by filter_upwards [hMb] with x hx; simpa [Real.norm_eq_abs] using hx)
    have hmono : ∫ x : E, (vMax V - V x) * ‖(f k : E → ℂ) x‖ ^ 2 ≤ c_v * (R k) ^ (-γ) := by
      calc ∫ x : E, (vMax V - V x) * ‖(f k : E → ℂ) x‖ ^ 2
          ≤ ∫ x : E, C_pot * (‖x‖ ^ γ * ‖(f k : E → ℂ) x‖ ^ 2) := by
            refine integral_mono_ae hint_pot
              ((integrable_rpow_mul_dualPsi_norm_sq hd hγ (hR_pos k)).const_mul C_pot) ?_
            filter_upwards [hae_pot] with x hx
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
        _ = c_v * (R k) ^ (-γ) := by
            rw [integral_const_mul, dualPsi_rpow_norm_sq_eq hd (hR_pos k)]
            dsimp [c_v, I₀, ψ₀]; ring
    rw [hsub]; linarith
  have hdiag_gap (k : ℕ) : (c_a / 2) * (R k) ^ (-α) ≤ essentialInf T - (⟪T (f k), f k⟫_ℂ).re := by
    have hqRk : q ≤ 2 * Real.pi * R k := by
      have h1 : q / (2 * Real.pi) ≤ R k :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans (hR_ge_R0 k)
      exact ((div_le_iff₀ (by positivity)).mp h1).trans_eq (mul_comm _ _)
    have hconv := dualPsi_conv_re_inner_ge hd ha hsym hC hα (hR_pos k) hqRk h2'
    have hpot := hpot_diag k
    have hsplit : essentialInf T - (⟪T (f k), f k⟫_ℂ).re =
        (⟪convolutionOp a (f k), f k⟫_ℂ).re +
          (⟪potentialOp V (f k) - (vMax V : ℂ) • f k, f k⟫_ℂ).re := by
      have hn1 : ‖f k‖ = 1 := hf_orth.1 k
      have hself : (⟪f k, f k⟫_ℂ).re = ‖f k‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hess, show T = -nonlocalOp a V from rfl, neg_apply, inner_neg_left, Complex.neg_re,
        sub_neg_eq_add, add_comm, nonlocalOp_apply, inner_add_left, inner_sub_left,
        inner_smul_left, Complex.add_re, Complex.sub_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, hself, hn1, one_pow, mul_one]
      ring
    have hgap_r : c_v * (R k) ^ (-(γ - α)) < c_a / 2 := by
      have hRk_gap : R_gap ≤ R k :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (hR_ge_R0 k)
      have hlt := hR_gap (R k) hRk_gap
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hc_v (Real.rpow_nonneg
        (hR_pos k).le _))] at hlt
      exact hlt
    have hpow_le : c_v * (R k) ^ (-γ) ≤ (c_a / 2) * (R k) ^ (-α) := by
      have hr : (R k) ^ (-γ) = (R k) ^ (-(γ - α)) * (R k) ^ (-α) := by
        rw [← Real.rpow_add (hR_pos k)]; congr 1; ring
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hgap_r.le (Real.rpow_nonneg (hR_pos k).le _)
    rw [hsplit]; linarith
  have hf_lt (k : ℕ) : (⟪T (f k), f k⟫_ℂ).re < essentialInf T := by
    have hpos : 0 < (c_a / 2) * (R k) ^ (-α) := mul_pos (half_pos hc_a)
      (Real.rpow_pos_of_pos (hR_pos k) _)
    linarith [hdiag_gap k]
  have hoff_bound (i k : ℕ) (hik : i ≠ k) :
      ‖⟪T (f i), f k⟫_ℂ‖ ≤ c_v * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2) := by
    have hT_eq : ⟪T (f i), f k⟫_ℂ =
        -⟪potentialOp V (f i) - (vMax V : ℂ) • f i, f k⟫_ℂ := by
      rw [show T = -nonlocalOp a V from rfl, neg_apply, inner_neg_left, nonlocalOp_apply,
        inner_add_left, dualPsi_conv_inner_eq_zero hd (hR_pos i) (hR_pos k) (hR_disj hik),
        zero_add, inner_sub_left, inner_smul_left, hf_orth.2 hik, mul_zero, sub_zero]
    rw [hT_eq, norm_neg, L2.inner_def]
    have hmem (m : ℕ) : MemLp (fun x : E ↦ ‖x‖ ^ (γ / 2) * ‖(f m : E → ℂ) x‖) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        (((continuous_norm.aemeasurable.pow_const (γ / 2)).mul
          (Lp.memLp (f m)).aestronglyMeasurable.aemeasurable.norm).aestronglyMeasurable)).mpr ?_
      refine (integrable_rpow_mul_dualPsi_norm_sq hd hγ (hR_pos m)).congr (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [Pi.mul_apply, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast (‖x‖ ^ (γ / 2)) 2, ← Real.rpow_mul (norm_nonneg _),
        show (γ / 2) * ((2 : ℕ) : ℝ) = γ by push_cast; ring]
    have hint_diff : Integrable (fun x : E ↦
        C_pot * ((‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
          (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖))) volume :=
      ((hmem i).integrable_mul (hmem k)).const_mul C_pot
    have hnorm_le : ‖∫ x : E, ⟪(((potentialOp V (f i) -
          (vMax V : ℂ) • f i) : Lp ℂ 2 volume) : E → ℂ) x, (f k : E → ℂ) x⟫_ℂ‖ ≤
        C_pot * ∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
          (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖) := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le hint_diff ?_
      filter_upwards [Lp.coeFn_sub (potentialOp V (f i)) ((vMax V : ℂ) • f i),
        potentialOp_ae hV (f i), Lp.coeFn_smul (vMax V : ℂ) (f i), hae_pot] with x hsub hpot hsm hx
      rw [hsub, Pi.sub_apply, hpot, hsm, Pi.smul_apply, smul_eq_mul, ← sub_mul,
        RCLike.inner_apply, map_mul,
        show starRingEnd ℂ ((V x : ℂ) - (vMax V : ℂ)) = ((V x - vMax V : ℝ) : ℂ) by
          simp [← Complex.ofReal_sub],
        norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        abs_sub_comm, abs_of_nonneg hx.1]
      have hrpow : ‖x‖ ^ γ = ‖x‖ ^ (γ / 2) * ‖x‖ ^ (γ / 2) := by
        rw [← Real.rpow_add' (norm_nonneg _) (by positivity)]; congr 1; ring
      calc ‖(f k : E → ℂ) x‖ * ((vMax V - V x) * ‖(f i : E → ℂ) x‖)
          = (vMax V - V x) * ‖(f i : E → ℂ) x‖ * ‖(f k : E → ℂ) x‖ := by ring
        _ ≤ (C_pot * ‖x‖ ^ γ) * (‖(f i : E → ℂ) x‖ * ‖(f k : E → ℂ) x‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hx.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C_pot * ((‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
              (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖)) := by
            rw [hrpow]; ring
    have hholder : ∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
          (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖) ≤
        I₀ * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2) := by
      have hconj : Real.HolderConjugate 2 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hmem2 (m : ℕ) :
          MemLp (fun x : E ↦ ‖x‖ ^ (γ / 2) * ‖(f m : E → ℂ) x‖) (ENNReal.ofReal 2) volume := by
        simpa only [ENNReal.ofReal_ofNat] using hmem m
      have hl2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (.of_forall fun _ ↦ by positivity) (.of_forall fun _ ↦ by positivity)
        (hmem2 i) (hmem2 k)
      have hsq_eq (m : ℕ) :
          (∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f m : E → ℂ) x‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            Real.sqrt I₀ * (R m) ^ (-γ / 2) := by
        have hint_eq : ∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f m : E → ℂ) x‖) ^ (2 : ℝ) =
            I₀ * (R m) ^ (-γ) := by
          rw [mul_comm I₀, ← dualPsi_rpow_norm_sq_eq hd (hR_pos m)]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          dsimp only [f]
          rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (γ / 2)) 2,
            ← Real.rpow_mul (norm_nonneg _), show (γ / 2) * ((2 : ℕ) : ℝ) = γ by push_cast; ring]
        rw [hint_eq, ← Real.sqrt_eq_rpow, Real.sqrt_mul hI₀_nn,
          Real.sqrt_eq_rpow (R m ^ (-γ)), ← Real.rpow_mul (hR_pos m).le]
        congr 2; ring
      rw [hsq_eq i, hsq_eq k] at hl2
      calc ∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
            (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖)
          ≤ (Real.sqrt I₀ * (R i) ^ (-γ / 2)) * (Real.sqrt I₀ * (R k) ^ (-γ / 2)) := hl2
        _ = (Real.sqrt I₀ * Real.sqrt I₀) * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2) := by ring
        _ = I₀ * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2) := by rw [Real.mul_self_sqrt hI₀_nn]
    calc ‖∫ x : E, ⟪(((potentialOp V (f i) -
            (vMax V : ℂ) • f i) : Lp ℂ 2 volume) : E → ℂ) x, (f k : E → ℂ) x⟫_ℂ‖
        ≤ C_pot * ∫ x : E, (‖x‖ ^ (γ / 2) * ‖(f i : E → ℂ) x‖) *
            (‖x‖ ^ (γ / 2) * ‖(f k : E → ℂ) x‖) := hnorm_le
      _ ≤ C_pot * (I₀ * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2)) :=
          mul_le_mul_of_nonneg_left hholder hC_pot.le
      _ = c_v * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2) := by dsimp [c_v]; ring
  have hf_off (i : ℕ) : Tendsto (fun k : ℕ ↦
      ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (essentialInf T - (⟪T (f k), f k⟫_ℂ).re)) atTop (𝓝 0) := by
    let Ci : ℝ := (c_v * (R i) ^ (-γ / 2)) ^ 2 / (c_a / 2)
    have hCi_nn : 0 ≤ Ci := by dsimp [Ci]; positivity
    have hR_tend : Tendsto R atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const
        hR₀_pos)
    have htend_rhs : Tendsto (fun k : ℕ ↦ Ci * (R k) ^ (-(γ - α))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (R k) ^ (-(γ - α))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (sub_pos.mpr hγα)).comp hR_tend
      simpa using (tendsto_const_nhds (x := Ci)).mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (.of_forall fun k ↦ div_nonneg (sq_nonneg _) (by linarith [hf_lt k])) ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    have hnum := pow_le_pow_left₀ (norm_nonneg _) (hoff_bound i k hk.ne) 2
    have hden := hdiag_gap k
    have hden_pos : 0 < (c_a / 2) * (R k) ^ (-α) :=
      mul_pos (half_pos hc_a) (Real.rpow_pos_of_pos (hR_pos k) _)
    calc ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (essentialInf T - (⟪T (f k), f k⟫_ℂ).re)
        ≤ (c_v * (R i) ^ (-γ / 2) * (R k) ^ (-γ / 2)) ^ 2 / ((c_a / 2) * (R k) ^ (-α)) :=
          div_le_div₀ (sq_nonneg _) hnum hden_pos hden
      _ = Ci * ((R k) ^ (-γ / 2) * (R k) ^ (-γ / 2) / (R k) ^ (-α)) := by dsimp [Ci]; ring
      _ = Ci * (R k) ^ (-(γ - α)) := by
          have hr : (R k) ^ (-γ / 2) * (R k) ^ (-γ / 2) / (R k) ^ (-α) =
              (R k) ^ (-(γ - α)) := by
            rw [← Real.rpow_add (hR_pos k), ← Real.rpow_sub (hR_pos k)]
            congr 1; ring
          rw [hr]
  exact infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto hH hT hf_orth hf_lt hf_off

end DualFourierDecay

end Papers.arxiv_2311_08906
