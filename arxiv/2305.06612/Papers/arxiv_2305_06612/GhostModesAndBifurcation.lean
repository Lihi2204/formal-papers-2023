module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06612.CriticalWaveNumber
public import Papers.arxiv_2305_06612.DesingularizedSpectral
public import Papers.arxiv_2305_06612.PhaseSpaceOp

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ghost Modes for $\mathrm{Pr} > 1$ and Second-Sound Bifurcation for Small $\mathrm{Pr}$

This module formalizes ghost eigenvalues for $\mathrm{Pr} > 1$ ($r < 0$) and the
small-$\mathrm{Pr}$ second-sound ($\mathrm{Modes}_2$) and $\mathrm{Modes}_1 \to \mathrm{Modes}_2$
regime transition of the linearized Shakhov operator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.tauSlow_lt_tauFast_of_r_neg`,
  `Papers.arxiv_2305_06612.slow_eigenvalue_mem_pointSpectrum_zero_below_essential`:
  time-scale ordering and location of $(r - 1)/\tau$ below $\mathrm{Re}\,\lambda = -1/\tau$.
- `Papers.arxiv_2305_06612.ghostDiffBranchW`, `Papers.arxiv_2305_06612.ghostShearBranchW`,
  `Papers.arxiv_2305_06612.ghostDiffBranchW_taylor2`,
  `Papers.arxiv_2305_06612.ghostShearBranchW_taylor2`,
  `Papers.arxiv_2305_06612.exists_ghost_eigenvalues_moving_right`,
  `Papers.arxiv_2305_06612.ghost_eigenvalues_empty_of_gt_kCrit`:
  $C^\infty$ real even ghost branches, exact $O(t^2)$ rightward expansions, point-spectrum
  membership below $-1/\tau$, and total absorption above $k_{\mathrm{crit}}$.
- `Papers.arxiv_2305_06612.secondSoundBlowup`,
  `Papers.arxiv_2305_06612.secondSoundShearBlowup`,
  `Papers.arxiv_2305_06612.secondSoundLimitPoly_s_one_pos_on_real`,
  `Papers.arxiv_2305_06612.exists_roots_secondSoundLimitPoly_s_one`,
  `Papers.arxiv_2305_06612.exists_roots_secondSoundLimitPoly_s_one_fifth`,
  `Papers.arxiv_2305_06612.exists_second_sound_modes2_for_small_prandtl`,
  `Papers.arxiv_2305_06612.exists_modes1_to_modes2_transition_for_small_prandtl`:
  exact $\varepsilon$-blowup, quartic root structure at $s = 1$ and $s = 1/5$, existence of six
  $\mathrm{Modes}_2$ second-sound eigenvalues, and the $\mathrm{Modes}_1 \to \mathrm{Modes}_2$
  transition.

## Source correspondence

Formalizes Subsection 4.6 and the second-sound / $\mathrm{Modes}_2$ regime
transition in Section 1 and Section 4 of Florian Kogelbauer and Ilya Karlin, *Spectral Analysis
and Hydrodynamic
Manifolds for the Linearized Shakhov Model*, `arXiv:2305.06612v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Polynomial Real Set
open scoped ContDiff Topology

/-! ### 1. Symmetry, Point-Spectrum Bridge, and IFT Helpers -/

private lemma isInvertible_smul_id_complex {c : ℂ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ ℂ).IsInvertible :=
  ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap (c • LinearMap.id) (c⁻¹ • LinearMap.id)
      (by
        ext z
        rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_smul, Pi.smul_apply,
          LinearMap.coe_smul, Pi.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hc, one_mul])
      (by
        ext z
        rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_smul, Pi.smul_apply,
          LinearMap.coe_smul, Pi.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
     continuous_toFun := continuous_const.mul continuous_id
     continuous_invFun := continuous_const.mul continuous_id },
   by ext z; rfl⟩

private lemma isInvertible_inr_of_hasFDerivAt {f : ℝ × ℂ → ℂ} {u : ℝ × ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : HasFDerivAt f (c • ContinuousLinearMap.snd ℝ ℝ ℂ) u) :
    (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have heq : fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℂ = c • ContinuousLinearMap.id ℝ ℂ := by
    rw [hf.fderiv]; apply ContinuousLinearMap.ext; intro z; simp
  rw [heq]; exact isInvertible_smul_id_complex hc

private lemma isInvertible_inr_of_slice_hasDerivAt {f : ℝ × ℂ → ℂ} {t₀ : ℝ} {u₀ c : ℂ}
    (hdiff : DifferentiableAt ℝ f (t₀, u₀)) (hc : c ≠ 0)
    (hslice : HasDerivAt (fun u : ℂ ↦ f (t₀, u)) c u₀) :
    (fderiv ℝ f (t₀, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hinr : HasFDerivAt (fun u : ℂ ↦ (t₀, u)) (ContinuousLinearMap.inr ℝ ℝ ℂ) u₀ :=
    ((hasFDerivAt_const t₀ u₀).prodMk (hasFDerivAt_id u₀)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro z; simp)
  have hcomp := hdiff.hasFDerivAt.comp u₀ hinr
  have hslice_f : HasFDerivAt (fun u : ℂ ↦ f (t₀, u)) (c • ContinuousLinearMap.id ℝ ℂ) u₀ := by
    refine (hslice.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro z
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  rw [hcomp.unique hslice_f]; exact isInvertible_smul_id_complex hc

private lemma isOpen_re_neg : IsOpen {p : ℝ × ℂ | p.2.re < 0} :=
  isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const

private lemma isOpen_re_one_add_mul_pos : IsOpen {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)))

private lemma smoothLaplaceMoment_neg_t (n : ℕ) (t : ℝ) (w : ℂ) :
    smoothLaplaceMoment n (-t) w = smoothLaplaceMoment n t w := by
  simp only [smoothLaplaceMoment_def, Complex.ofReal_neg, neg_sq]

private lemma conj_smoothLaplaceMoment (n : ℕ) (t : ℝ) (w : ℂ) :
    conj (smoothLaplaceMoment n t w) = -smoothLaplaceMoment n t (conj w) := by
  rw [smoothLaplaceMoment_def, smoothLaplaceMoment_def, map_mul, Complex.conj_I, ← integral_conj]
  have heq : (fun u : ℝ ↦ conj ((u : ℂ) ^ n *
      Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)))) =
      fun u : ℝ ↦ (u : ℂ) ^ n *
        Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - conj w * (u : ℂ)) := by
    ext u
    rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_sub, map_div₀, map_mul, map_neg, map_pow, map_ofNat, Complex.conj_ofReal]
  rw [heq]; ring

private lemma conj_smoothLaplaceRem4 (t : ℝ) (w : ℂ) :
    conj (smoothLaplaceRem4 t w) = -smoothLaplaceRem4 t (conj w) := by
  simp only [smoothLaplaceRem4_def, map_add, map_div₀, map_mul, map_pow, map_ofNat,
    conj_smoothLaplaceMoment]; ring

private lemma conj_smoothLaplaceRem6 (t : ℝ) (w : ℂ) :
    conj (smoothLaplaceRem6 t w) = -smoothLaplaceRem6 t (conj w) := by
  simp only [smoothLaplaceRem6_def, map_add, map_div₀, map_mul, map_pow, map_ofNat,
    conj_smoothLaplaceMoment]; ring

private lemma conj_smoothSigmaShearWithRem (r t : ℝ) (w R4 : ℂ) :
    conj (smoothSigmaShearWithRem r t w R4) =
      smoothSigmaShearWithRem r t (conj w) (-conj R4) := by
  simp only [smoothSigmaShearWithRem_def, shearAsympPoly_def, scaledSigmaPoly1_def,
    scaledSigmaPoly1Real_def, asympPoly4_def, asympPoly4Real_def, map_add, map_sub, map_neg,
    map_mul, map_div₀, map_pow, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma conj_smoothSigmaDiffAcWithRem (r t : ℝ) (w R6 : ℂ) :
    conj (smoothSigmaDiffAcWithRem r t w R6) =
      smoothSigmaDiffAcWithRem r t (conj w) (-conj R6) := by
  simp only [smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def, diffAcAsympTailDivT3_def,
    scaledSigmaPoly4_def, scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6_def,
    asympPoly6Real_def, asympPoly4Real_def, map_add, map_sub, map_neg, map_mul, map_div₀, map_pow,
    map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma conj_smoothSigmaShearNeg (r t : ℝ) (w : ℂ) :
    conj (smoothSigmaShearNeg r t w) = smoothSigmaShearNeg r t (conj w) := by
  rw [smoothSigmaShearNeg_def, smoothSigmaShearNeg_def, conj_smoothSigmaShearWithRem, map_neg,
    conj_smoothLaplaceRem4, neg_neg, map_neg]

private lemma conj_smoothSigmaDiffAcNeg (r t : ℝ) (w : ℂ) :
    conj (smoothSigmaDiffAcNeg r t w) = smoothSigmaDiffAcNeg r t (conj w) := by
  rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcNeg_def, conj_smoothSigmaDiffAcWithRem, map_neg,
    conj_smoothLaplaceRem6, neg_neg, map_neg]

private lemma conj_smoothSigmaShearPos (r t : ℝ) (w : ℂ) :
    conj (smoothSigmaShearPos r t w) = smoothSigmaShearPos r t (conj w) := by
  rw [smoothSigmaShearPos_def, smoothSigmaShearPos_def, conj_smoothSigmaShearWithRem,
    conj_smoothLaplaceRem4, neg_neg]

private lemma conj_smoothSigmaDiffAcPos (r t : ℝ) (w : ℂ) :
    conj (smoothSigmaDiffAcPos r t w) = smoothSigmaDiffAcPos r t (conj w) := by
  rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcPos_def, conj_smoothSigmaDiffAcWithRem,
    conj_smoothLaplaceRem6, neg_neg]

/-- Quotient `diffAcAsympTailDivT3 r t w / t`, smooth at $t = 0$ on $w \neq 0$. -/
def diffAcAsympTailDivT4 (r t : ℝ) (w : ℂ) : ℂ :=
  -(765 * (r : ℂ) * w ^ 3 - 2919 * (r : ℂ) * w ^ 2 + 3333 * (r : ℂ) * w -
      1179 * (r : ℂ) + 495 * w ^ 3 - 955 * w ^ 2 + 435 * w) / (15 * w ^ 8) -
    (t : ℂ) ^ 2 * (861 * (r : ℂ) * w ^ 3 - 1787 * (r : ℂ) * w ^ 2 + 1253 * (r : ℂ) * w -
      327 * (r : ℂ) - 510 * w ^ 3 + 1010 * w ^ 2 - 472 * w) / (2 * w ^ 10) -
    (t : ℂ) ^ 4 * (2457 * (r : ℂ) * w ^ 3 - 6565 * (r : ℂ) * w ^ 2 + 6304 * (r : ℂ) * w -
      2196 * (r : ℂ) + 1645 * w ^ 3 - 3252 * w ^ 2 + 1345 * w) / (2 * w ^ 12) -
    (t : ℂ) ^ 6 * (10716 * (r : ℂ) * w ^ 2 - 17772 * (r : ℂ) * w + 7056 * (r : ℂ) -
      3465 * w ^ 3 + 6580 * w ^ 2 - 3660 * w) / (2 * w ^ 14) +
    (t : ℂ) ^ 8 * 30 * (721 * (r : ℂ) * w ^ 2 - 1246 * (r : ℂ) * w + 525 * (r : ℂ) +
      257 * w ^ 2 - 196 * w) / w ^ 16 -
    (t : ℂ) ^ 10 * 210 * (503 * (r : ℂ) * w ^ 2 - 881 * (r : ℂ) * w + 378 * (r : ℂ) +
      153 * w ^ 2 - 125 * w) / w ^ 18 +
    (t : ℂ) ^ 12 * 210 * (2331 * (r : ℂ) * w ^ 2 - 4032 * (r : ℂ) * w + 1701 * (r : ℂ) +
      755 * w ^ 2 - 630 * w) / w ^ 20 -
    (t : ℂ) ^ 14 * 66150 * (9 * (r : ℂ) * w - 9 * (r : ℂ) + 11 * w - 9) / w ^ 21 +
    (t : ℂ) ^ 16 * 595350 / w ^ 22

/-- Defining formula for `diffAcAsympTailDivT4`. -/
theorem diffAcAsympTailDivT4_def (r t : ℝ) (w : ℂ) :
    diffAcAsympTailDivT4 r t w =
      -(765 * (r : ℂ) * w ^ 3 - 2919 * (r : ℂ) * w ^ 2 + 3333 * (r : ℂ) * w -
          1179 * (r : ℂ) + 495 * w ^ 3 - 955 * w ^ 2 + 435 * w) / (15 * w ^ 8) -
        (t : ℂ) ^ 2 * (861 * (r : ℂ) * w ^ 3 - 1787 * (r : ℂ) * w ^ 2 + 1253 * (r : ℂ) * w -
          327 * (r : ℂ) - 510 * w ^ 3 + 1010 * w ^ 2 - 472 * w) / (2 * w ^ 10) -
        (t : ℂ) ^ 4 * (2457 * (r : ℂ) * w ^ 3 - 6565 * (r : ℂ) * w ^ 2 + 6304 * (r : ℂ) * w -
          2196 * (r : ℂ) + 1645 * w ^ 3 - 3252 * w ^ 2 + 1345 * w) / (2 * w ^ 12) -
        (t : ℂ) ^ 6 * (10716 * (r : ℂ) * w ^ 2 - 17772 * (r : ℂ) * w + 7056 * (r : ℂ) -
          3465 * w ^ 3 + 6580 * w ^ 2 - 3660 * w) / (2 * w ^ 14) +
        (t : ℂ) ^ 8 * 30 * (721 * (r : ℂ) * w ^ 2 - 1246 * (r : ℂ) * w + 525 * (r : ℂ) +
          257 * w ^ 2 - 196 * w) / w ^ 16 -
        (t : ℂ) ^ 10 * 210 * (503 * (r : ℂ) * w ^ 2 - 881 * (r : ℂ) * w + 378 * (r : ℂ) +
          153 * w ^ 2 - 125 * w) / w ^ 18 +
        (t : ℂ) ^ 12 * 210 * (2331 * (r : ℂ) * w ^ 2 - 4032 * (r : ℂ) * w + 1701 * (r : ℂ) +
          755 * w ^ 2 - 630 * w) / w ^ 20 -
        (t : ℂ) ^ 14 * 66150 * (9 * (r : ℂ) * w - 9 * (r : ℂ) + 11 * w - 9) / w ^ 21 +
        (t : ℂ) ^ 16 * 595350 / w ^ 22 := by
  unfold diffAcAsympTailDivT4; rfl

private lemma diffAcAsympTailDivT3_eq_mul_divT4 (r t : ℝ) (w : ℂ) :
    diffAcAsympTailDivT3 r t w = (t : ℂ) * diffAcAsympTailDivT4 r t w := by
  rw [diffAcAsympTailDivT3_def, diffAcAsympTailDivT4_def]; ring

private lemma smoothSigmaShearNeg_neg_t (r t : ℝ) (w : ℂ) :
    smoothSigmaShearNeg r (-t) w = smoothSigmaShearNeg r t w := by
  simp only [smoothSigmaShearNeg_def, smoothSigmaShearWithRem_def, shearAsympPoly_def,
    scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, asympPoly4_def, asympPoly4Real_def,
    smoothLaplaceRem4_def, smoothLaplaceMoment_neg_t, Complex.ofReal_neg]; ring

private lemma smoothSigmaDiffAcNeg_neg_t (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcNeg r (-t) w = smoothSigmaDiffAcNeg r t w := by
  simp only [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
    diffAcAsympTailDivT3_def, scaledSigmaPoly4_def, scaledSigmaPoly4Real_def,
    scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def,
    smoothLaplaceRem6_def, smoothLaplaceMoment_neg_t, Complex.ofReal_neg]; ring

private lemma spectralZeta_of_w {k : WaveVec} {τ : ℝ} (hτ : 0 < τ) (w : ℂ) :
    spectralZeta k τ ((w - 1) / (τ : ℂ)) = Complex.I * w / ((τ * waveNumber k : ℝ) : ℂ) := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  rw [spectralZeta_def]; congr 1; field_simp [hτC]; ring

private lemma re_lam_of_w (τ : ℝ) (w : ℂ) : ((w - 1) / (τ : ℂ)).re = (w.re - 1) / τ := by
  simp [Complex.div_ofReal_re]

private lemma mem_pointSpectrum_of_smoothSigmaNeg_eq_zero {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {k : WaveVec} (hk : k ≠ 0) {w : ℂ} (hw : w.re < 0)
    (h0 : smoothSigmaShearNeg r (τ * waveNumber k) w = 0 ∨
      smoothSigmaDiffAcNeg r (τ * waveNumber k) w = 0) :
    (w - 1) / (τ : ℂ) ∈ (shakhovModeOp τ r k).pointSpectrum := by
  have ht : 0 < τ * waveNumber k := mul_pos hτ ((waveNumber_pos_iff k).mpr hk)
  have hlam_re : ((w - 1) / (τ : ℂ)).re < -(1 / τ) := by
    rw [re_lam_of_w, show -(1 / τ) = (-1) / τ by ring]
    exact div_lt_div_of_pos_right (by linarith) hτ
  have hprod : τ * ((w - 1) / (τ : ℂ)).re + 1 < 0 := by
    rw [re_lam_of_w, mul_div_cancel₀ _ hτ.ne']; linarith
  rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hlam_re.ne,
    spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_neg hk hτ r hprod,
    spectralFunctionNeg_def, sigmaShearLamNeg_def, sigmaDiffAcLamNeg_def, spectralZeta_of_w hτ,
    ← smoothSigmaShearNeg_eq_sigmaShearNeg r ht hw,
    ← smoothSigmaDiffAcNeg_eq_sigmaDiffAcNeg r ht hw]
  rcases h0 with h | h <;> simp [h]

private lemma mem_pointSpectrum_of_smoothSigmaPos_eq_zero {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {k : WaveVec} (hk : k ≠ 0) {w : ℂ} (hw : 0 < w.re)
    (h0 : smoothSigmaShearPos r (τ * waveNumber k) w = 0 ∨
      smoothSigmaDiffAcPos r (τ * waveNumber k) w = 0) :
    (w - 1) / (τ : ℂ) ∈ (shakhovModeOp τ r k).pointSpectrum := by
  have ht : 0 < τ * waveNumber k := mul_pos hτ ((waveNumber_pos_iff k).mpr hk)
  have hlam_re : -(1 / τ) < ((w - 1) / (τ : ℂ)).re := by
    rw [re_lam_of_w, show -(1 / τ) = (-1) / τ by ring]
    exact div_lt_div_of_pos_right (by linarith) hτ
  have hprod : 0 < τ * ((w - 1) / (τ : ℂ)).re + 1 := by
    rw [re_lam_of_w, mul_div_cancel₀ _ hτ.ne']; linarith
  rw [mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ.ne' r k hlam_re.ne',
    spectralFunction_def, det_diagDr_mul_greenIntegralMatrix_sub_one_eq_pos hk hτ r hprod,
    spectralFunctionPos_def, sigmaShearLamPos_def, sigmaDiffAcLamPos_def, spectralZeta_of_w hτ,
    ← smoothSigmaShearPos_eq_sigmaShearPos r ht hw,
    ← smoothSigmaDiffAcPos_eq_sigmaDiffAcPos r ht hw]
  rcases h0 with h | h <;> simp [h]

private lemma eventually_im_zero_of_conj_symm {F : ℝ × ℂ → ℂ} {t₀ x₀ : ℝ} {ψ : ℝ → ℂ}
    (hψ_cont : ContinuousAt ψ t₀) (hψ0 : ψ t₀ = (x₀ : ℂ)) (hF0 : F (t₀, (x₀ : ℂ)) = 0)
    (hconj : ∀ t w, conj (F (t, w)) = F (t, conj w))
    (hsol : ∀ᶠ t in 𝓝 t₀, F (t, ψ t) = 0)
    (huniq : ∀ᶠ p in 𝓝 (t₀, (x₀ : ℂ)), F p = F (t₀, (x₀ : ℂ)) ↔ ψ p.1 = p.2) :
    ∀ᶠ t in 𝓝 t₀, (ψ t).im = 0 := by
  have h1 : Tendsto (fun t : ℝ ↦ conj (ψ t)) (𝓝 t₀) (𝓝 (x₀ : ℂ)) := by
    simpa only [Function.comp_def, hψ0, Complex.conj_ofReal] using
      Complex.continuous_conj.continuousAt.tendsto.comp hψ_cont
  filter_upwards [hsol, (tendsto_id.prodMk_nhds h1).eventually huniq] with t ht hu
  dsimp only [id] at hu
  have heq : ψ t = conj (ψ t) := hu.mp (by rw [← hconj, ht, map_zero, hF0])
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him; linarith

private lemma eventually_even_of_neg_symm {F : ℝ × ℂ → ℂ} {w₀ : ℂ} {ψ : ℝ → ℂ}
    (hψ_cont : ContinuousAt ψ 0) (hψ0 : ψ 0 = w₀) (hF0 : F (0, w₀) = 0)
    (heven : ∀ t w, F (-t, w) = F (t, w))
    (hsol : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, ψ t) = 0)
    (huniq : ∀ᶠ p in 𝓝 ((0 : ℝ), w₀), F p = F (0, w₀) ↔ ψ p.1 = p.2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ψ (-t) = ψ t := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ)).tendsto
  have h1 : Tendsto (fun t : ℝ ↦ ψ (-t)) (𝓝 (0 : ℝ)) (𝓝 w₀) :=
    (by simpa only [hψ0] using hψ_cont.tendsto : Tendsto ψ (𝓝 0) (𝓝 w₀)).comp hneg
  filter_upwards [hneg.eventually hsol, (tendsto_id.prodMk_nhds h1).eventually huniq] with t ht hu
  dsimp only [id] at hu
  exact (hu.mp (by rw [← heven, ht, hF0])).symm

/-! ### 2. Ghost Modes for $\mathrm{Pr} > 1$ ($r < 0$) -/

/-- For $\tau > 0$ and $r < 0$, $\tau_{\mathrm{slow}} = \tau / (1 - r) < \tau$,
$\mathrm{Pr} = \tau / \tau_{\mathrm{slow}} > 1$, and $(r - 1)/\tau < -1/\tau$. -/
theorem tauSlow_lt_tauFast_of_r_neg {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    τ / (1 - r) < τ ∧ 1 < τ / (τ / (1 - r)) ∧ (r - 1) / τ < -(1 / τ) := by
  have hpr : τ / (τ / (1 - r)) = 1 - r := by field_simp [hτ.ne', (by linarith : 1 - r ≠ 0)]
  refine ⟨(div_lt_iff₀ (by linarith)).mpr (by nlinarith), by rw [hpr]; linarith, ?_⟩
  rw [show -(1 / τ) = (-1) / τ by ring]; exact div_lt_div_of_pos_right (by linarith) hτ

/-- At $\mathbf{k} = 0$, for $\tau > 0$ and $r < 0$, $(r - 1)/\tau$ is an eigenvalue of
`shakhovModeOp τ r 0` strictly below $\mathrm{Re}\,\lambda = -1/\tau$. -/
theorem slow_eigenvalue_mem_pointSpectrum_zero_below_essential {τ r : ℝ} (hτ : 0 < τ)
    (hr : r < 0) :
    (((r - 1) / τ : ℝ) : ℂ) ∈ (shakhovModeOp τ r 0).pointSpectrum ∧
      (((r - 1) / τ : ℝ) : ℂ).re < -(1 / τ) := by
  refine ⟨?_, by rw [Complex.ofReal_re]; exact (tauSlow_lt_tauFast_of_r_neg hτ hr).2.2⟩
  have hb0 : shakhovBasis 5 ≠ 0 := fun h ↦ by
    have := norm_shakhovBasis 5; rw [h, norm_zero] at this; norm_num at this
  refine (LinearPMap.mem_pointSpectrum_iff _).mpr ⟨⟨shakhovBasis 5, by simp⟩, hb0, ?_⟩
  convert shakhovModeOp_zero_shakhovBasis_of_five_le τ r (j := 5) (by decide) using 2
  push_cast; ring

private lemma contDiffAt_smoothSigmaDiffAcNeg_r {r : ℝ} (hr : r < 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcNeg r p.1 p.2) (0, (r : ℂ)) :=
  (contDiffOn_smoothSigmaDiffAcNeg r).contDiffAt (isOpen_re_neg.mem_nhds (by simpa using hr))

private lemma isInvertible_smoothSigmaDiffAcNeg_r {r : ℝ} (hr : r < 0) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcNeg r p.1 p.2) (0, (r : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hr1C : (r : ℂ) - 1 ≠ 0 := fun h ↦ by linarith [show r - 1 = 0 by exact_mod_cast h]
  refine isInvertible_inr_of_hasFDerivAt ?_
    (hasFDerivAt_smoothSigmaDiffAcNeg_zero r (by simpa using hr))
  rw [show ((r : ℂ) - 1) ^ 2 * ((r : ℂ) * (r : ℂ) - 4 * (r : ℂ) + 3 * (r : ℂ)) =
      ((r : ℂ) - 1) ^ 3 * (r : ℂ) by ring]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hr1C) hrC) (pow_ne_zero 5 hrC)

private lemma contDiffAt_smoothSigmaShearNeg_r {r : ℝ} (hr : r < 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearNeg r p.1 p.2) (0, (r : ℂ)) :=
  (contDiffOn_smoothSigmaShearNeg r).contDiffAt (isOpen_re_neg.mem_nhds (by simpa using hr))

private lemma isInvertible_smoothSigmaShearNeg_r {r : ℝ} (hr : r < 0) :
    (fderiv ℝ (fun p : ℝ × ℂ ↦ smoothSigmaShearNeg r p.1 p.2) (0, (r : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hr1C : (r : ℂ) - 1 ≠ 0 := fun h ↦ by linarith [show r - 1 = 0 by exact_mod_cast h]
  refine isInvertible_inr_of_hasFDerivAt ?_
    (hasFDerivAt_smoothSigmaShearNeg_zero r (by simpa using hr))
  rw [show (r : ℂ) * (r : ℂ) - 2 * (r : ℂ) + (r : ℂ) = ((r : ℂ) - 1) * (r : ℂ) by ring]
  exact div_ne_zero (mul_ne_zero hr1C hrC) (pow_ne_zero 3 hrC)

/-- Smooth ghost secondary diffusion branch $w_{\mathrm{ghost,diff}}(r, t)$ for $r < 0$. -/
def ghostDiffBranchW (r : ℝ) (hr : r < 0) : ℝ → ℂ :=
  (contDiffAt_smoothSigmaDiffAcNeg_r hr).implicitFunction (by simp)
    (isInvertible_smoothSigmaDiffAcNeg_r hr)

/-- Smooth ghost secondary shear branch $w_{\mathrm{ghost,shear}}(r, t)$ for $r < 0$. -/
def ghostShearBranchW (r : ℝ) (hr : r < 0) : ℝ → ℂ :=
  (contDiffAt_smoothSigmaShearNeg_r hr).implicitFunction (by simp)
    (isInvertible_smoothSigmaShearNeg_r hr)

/-- Value of `ghostDiffBranchW` at $t = 0$. -/
@[simp] theorem ghostDiffBranchW_zero {r : ℝ} (hr : r < 0) : ghostDiffBranchW r hr 0 = (r : ℂ) :=
  (contDiffAt_smoothSigmaDiffAcNeg_r hr).implicitFunction_apply_self (by simp)
    (isInvertible_smoothSigmaDiffAcNeg_r hr)

/-- Value of `ghostShearBranchW` at $t = 0$. -/
@[simp] theorem ghostShearBranchW_zero {r : ℝ} (hr : r < 0) : ghostShearBranchW r hr 0 = (r : ℂ) :=
  (contDiffAt_smoothSigmaShearNeg_r hr).implicitFunction_apply_self (by simp)
    (isInvertible_smoothSigmaShearNeg_r hr)

/-- `ghostDiffBranchW` is $C^\infty$ at $t = 0$. -/
theorem contDiffAt_ghostDiffBranchW {r : ℝ} (hr : r < 0) :
    ContDiffAt ℝ ∞ (ghostDiffBranchW r hr) 0 :=
  (contDiffAt_smoothSigmaDiffAcNeg_r hr).contDiffAt_implicitFunction (by simp)
    (isInvertible_smoothSigmaDiffAcNeg_r hr)

/-- `ghostShearBranchW` is $C^\infty$ at $t = 0$. -/
theorem contDiffAt_ghostShearBranchW {r : ℝ} (hr : r < 0) :
    ContDiffAt ℝ ∞ (ghostShearBranchW r hr) 0 :=
  (contDiffAt_smoothSigmaShearNeg_r hr).contDiffAt_implicitFunction (by simp)
    (isInvertible_smoothSigmaShearNeg_r hr)

/-- `ghostDiffBranchW` solves `smoothSigmaDiffAcNeg r t (w t) = 0` near $t = 0$. -/
theorem eventually_smoothSigmaDiffAcNeg_ghostDiffBranchW {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSigmaDiffAcNeg r t (ghostDiffBranchW r hr t) = 0 := by
  have h0 : smoothSigmaDiffAcNeg r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcWithRem_at_zero]; simp
  simpa only [ghostDiffBranchW, h0] using
    (contDiffAt_smoothSigmaDiffAcNeg_r hr).eventually_apply_implicitFunction (by simp)
      (isInvertible_smoothSigmaDiffAcNeg_r hr)

/-- `ghostShearBranchW` solves `smoothSigmaShearNeg r t (w t) = 0` near $t = 0$. -/
theorem eventually_smoothSigmaShearNeg_ghostShearBranchW {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), smoothSigmaShearNeg r t (ghostShearBranchW r hr t) = 0 := by
  have h0 : smoothSigmaShearNeg r 0 (r : ℂ) = 0 := by
    rw [smoothSigmaShearNeg_def, smoothSigmaShearWithRem_at_zero]; simp
  simpa only [ghostShearBranchW, h0] using
    (contDiffAt_smoothSigmaShearNeg_r hr).eventually_apply_implicitFunction (by simp)
      (isInvertible_smoothSigmaShearNeg_r hr)

/-- `ghostDiffBranchW` is real-valued near $t = 0$. -/
theorem eventually_ghostDiffBranchW_im_zero {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (ghostDiffBranchW r hr t).im = 0 :=
  eventually_im_zero_of_conj_symm (contDiffAt_ghostDiffBranchW hr).continuousAt
    (ghostDiffBranchW_zero hr)
    (by rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcWithRem_at_zero]; simp)
    (conj_smoothSigmaDiffAcNeg r) (eventually_smoothSigmaDiffAcNeg_ghostDiffBranchW hr)
    ((contDiffAt_smoothSigmaDiffAcNeg_r hr).eventually_apply_eq_iff_implicitFunction (by simp)
      (isInvertible_smoothSigmaDiffAcNeg_r hr))

/-- `ghostDiffBranchW` is even in $t$ near $t = 0$. -/
theorem eventually_ghostDiffBranchW_even {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ghostDiffBranchW r hr (-t) = ghostDiffBranchW r hr t :=
  eventually_even_of_neg_symm (contDiffAt_ghostDiffBranchW hr).continuousAt
    (ghostDiffBranchW_zero hr)
    (by rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcWithRem_at_zero]; simp)
    (smoothSigmaDiffAcNeg_neg_t r) (eventually_smoothSigmaDiffAcNeg_ghostDiffBranchW hr)
    ((contDiffAt_smoothSigmaDiffAcNeg_r hr).eventually_apply_eq_iff_implicitFunction (by simp)
      (isInvertible_smoothSigmaDiffAcNeg_r hr))

/-- `ghostDiffBranchW` stays in $\mathrm{Re}\,w < 0$ near $t = 0$. -/
theorem eventually_ghostDiffBranchW_re_neg {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (ghostDiffBranchW r hr t).re < 0 :=
  (Complex.continuous_re.continuousAt.comp (contDiffAt_ghostDiffBranchW hr).continuousAt).eventually
    (gt_mem_nhds (by simpa using hr))

/-- `ghostShearBranchW` is real-valued near $t = 0$. -/
theorem eventually_ghostShearBranchW_im_zero {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (ghostShearBranchW r hr t).im = 0 :=
  eventually_im_zero_of_conj_symm (contDiffAt_ghostShearBranchW hr).continuousAt
    (ghostShearBranchW_zero hr)
    (by rw [smoothSigmaShearNeg_def, smoothSigmaShearWithRem_at_zero]; simp)
    (conj_smoothSigmaShearNeg r) (eventually_smoothSigmaShearNeg_ghostShearBranchW hr)
    ((contDiffAt_smoothSigmaShearNeg_r hr).eventually_apply_eq_iff_implicitFunction (by simp)
      (isInvertible_smoothSigmaShearNeg_r hr))

/-- `ghostShearBranchW` is even in $t$ near $t = 0$. -/
theorem eventually_ghostShearBranchW_even {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ghostShearBranchW r hr (-t) = ghostShearBranchW r hr t :=
  eventually_even_of_neg_symm (contDiffAt_ghostShearBranchW hr).continuousAt
    (ghostShearBranchW_zero hr)
    (by rw [smoothSigmaShearNeg_def, smoothSigmaShearWithRem_at_zero]; simp)
    (smoothSigmaShearNeg_neg_t r) (eventually_smoothSigmaShearNeg_ghostShearBranchW hr)
    ((contDiffAt_smoothSigmaShearNeg_r hr).eventually_apply_eq_iff_implicitFunction (by simp)
      (isInvertible_smoothSigmaShearNeg_r hr))

/-- `ghostShearBranchW` stays in $\mathrm{Re}\,w < 0$ near $t = 0$. -/
theorem eventually_ghostShearBranchW_re_neg {r : ℝ} (hr : r < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (ghostShearBranchW r hr t).re < 0 :=
  (Complex.continuous_re.continuousAt.comp
    (contDiffAt_ghostShearBranchW hr).continuousAt).eventually (gt_mem_nhds (by simpa using hr))

/-- Second-order $t^2$-coefficient $(81 r - 56) / (15 (1 - r) r)$ of the ghost diffusion branch. -/
def ghostDiffCoeff (r : ℝ) : ℝ := (81 * r - 56) / (15 * (1 - r) * r)

/-- Defining formula for `ghostDiffCoeff`. -/
theorem ghostDiffCoeff_def (r : ℝ) : ghostDiffCoeff r = (81 * r - 56) / (15 * (1 - r) * r) := by
  unfold ghostDiffCoeff; rfl

/-- For $r < 0$, `ghostDiffCoeff r > 0`. -/
theorem ghostDiffCoeff_pos {r : ℝ} (hr : r < 0) : 0 < ghostDiffCoeff r := by
  rw [ghostDiffCoeff_def]; exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)

/-- For $\tau > 0$ and $r < 0$, $(81 r - 56)\tau / (15 (1 - r) r) > 0$. -/
theorem ghostDiffCoeff_mul_tau_pos {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    0 < (81 * r - 56) * τ / (15 * (1 - r) * r) := by
  rw [show (81 * r - 56) * τ / (15 * (1 - r) * r) = ghostDiffCoeff r * τ by
    rw [ghostDiffCoeff_def]; ring]
  exact mul_pos (ghostDiffCoeff_pos hr) hτ

/-- Second-order $t^2$-coefficient $-9 / (5 r)$ of the ghost shear branch. -/
def ghostShearCoeff (r : ℝ) : ℝ := -(9 / (5 * r))

/-- Defining formula for `ghostShearCoeff`. -/
theorem ghostShearCoeff_def (r : ℝ) : ghostShearCoeff r = -(9 / (5 * r)) := by
  unfold ghostShearCoeff; rfl

/-- For $r < 0$, `ghostShearCoeff r > 0`. -/
theorem ghostShearCoeff_pos {r : ℝ} (hr : r < 0) : 0 < ghostShearCoeff r := by
  rw [ghostShearCoeff_def, neg_pos]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)

/-- For $\tau > 0$ and $r < 0$, $-9\tau / (5 r) > 0$. -/
theorem ghostShearCoeff_mul_tau_pos {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    0 < -(9 * τ / (5 * r)) := by
  rw [show -(9 * τ / (5 * r)) = ghostShearCoeff r * τ by rw [ghostShearCoeff_def]; ring]
  exact mul_pos (ghostShearCoeff_pos hr) hτ

private lemma isLittleO_sq_of_tendsto_div_sq {w : ℝ → ℂ} {w₀ c : ℂ} (hw0 : w 0 = w₀)
    (hlim : Tendsto (fun t : ℝ ↦ (w t - w₀) / (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 c)) :
    (fun t : ℝ ↦ w t - (w₀ + c * (t : ℂ) ^ 2)) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hsub : Tendsto (fun t : ℝ ↦ (w t - w₀) / (t : ℂ) ^ 2 - c) (𝓝[≠] 0) (𝓝 0) := by
    simpa [sub_self] using hlim.sub (tendsto_const_nhds (x := c))
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖(w t - w₀) / (t : ℂ) ^ 2 - c‖ < ε := by
    simpa [Metric.mem_ball, dist_zero_right] using hsub.eventually (Metric.ball_mem_nhds (0 : ℂ) hε)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with t ht
  by_cases ht0 : t = 0
  · subst ht0; simp [hw0]
  · have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    rw [show w t - (w₀ + c * (t : ℂ) ^ 2) = ((w t - w₀) / (t : ℂ) ^ 2 - c) * (t : ℂ) ^ 2 by
      field_simp [htC]; ring, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.norm_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right (ht ht0).le (sq_nonneg t)

private lemma tendsto_ghostDiffBranchW_div_sq {r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ (ghostDiffBranchW r hr t - (r : ℂ)) / (t : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (ghostDiffCoeff r : ℂ)) := by
  set w : ℝ → ℂ := ghostDiffBranchW r hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hr1C : (r : ℂ) - 1 ≠ 0 := fun h ↦ by linarith [show r - 1 = 0 by exact_mod_cast h]
  let rem4 : ℝ × ℂ → ℂ := fun p ↦ diffAcAsympTailDivT4 r p.1 p.2 +
    (p.1 : ℂ) ^ 2 * (-smoothLaplaceRem6 p.1 (-p.2)) * (scaledSigmaPoly4 r p.1 p.2 +
      scaledSigmaPoly5 r p.1 p.2 * (2 * asympPoly6 p.1 p.2 * (p.1 : ℂ) ^ 2 +
        (p.1 : ℂ) ^ 14 * (-smoothLaplaceRem6 p.1 (-p.2)))) / 30
  have hrem_cont : ContinuousAt rem4 (0, (r : ℂ)) := by
    have hR6 : ContinuousAt (fun p : ℝ × ℂ ↦ -smoothLaplaceRem6 p.1 (-p.2)) (0, (r : ℂ)) :=
      ((contDiffOn_smoothLaplaceRem6.contDiffAt
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds
          (by simpa using hr))).comp (0, (r : ℂ))
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)).neg.continuousAt
    dsimp only [rem4]
    simp only [diffAcAsympTailDivT4_def, scaledSigmaPoly4_def, scaledSigmaPoly4Real_def,
      scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def]
    fun_prop (disch := simp [hrC])
  let rhs : ℝ → ℂ := fun t ↦ -(81 * (r : ℂ) * w t ^ 2 - 232 * (r : ℂ) * w t + 126 * (r : ℂ) +
      95 * w t ^ 2 - 70 * w t) / (15 * w t ^ 2 * (w t - 1) ^ 2) -
    (t : ℂ) ^ 2 * w t ^ 4 / (w t - 1) ^ 3 * rem4 (t, w t)
  have hw_cont : ContinuousAt w 0 := (contDiffAt_ghostDiffBranchW hr).continuousAt
  have hrhs_lim : Tendsto rhs (𝓝 0) (𝓝 (ghostDiffCoeff r : ℂ)) := by
    have hrem' : ContinuousAt rem4 ((0 : ℝ), w 0) := by
      rw [show w 0 = (r : ℂ) from ghostDiffBranchW_zero hr]; exact hrem_cont
    have hpair : ContinuousAt (fun t : ℝ ↦ (t, w t)) 0 := continuousAt_id.prodMk hw_cont
    have hcomp : ContinuousAt (fun t : ℝ ↦ rem4 (t, w t)) 0 :=
      ContinuousAt.comp (g := rem4) hrem' hpair
    have hcont : ContinuousAt rhs 0 := by
      dsimp only [rhs]; fun_prop (disch := simp [w, hrC, hr1C])
    have hval : rhs 0 = (ghostDiffCoeff r : ℂ) := by
      dsimp only [rhs]
      rw [show w 0 = (r : ℂ) from ghostDiffBranchW_zero hr, ghostDiffCoeff_def]; push_cast
      have h1r : (1 : ℂ) - (r : ℂ) ≠ 0 := fun h ↦ hr1C (by linear_combination -h)
      field_simp [hrC, hr1C, h1r]; ring
    rw [← hval]; exact hcont.tendsto
  refine (hrhs_lim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hwne0 : ∀ᶠ t in 𝓝 (0 : ℝ), w t ≠ 0 :=
    hw_cont.eventually (isOpen_ne.mem_nhds (by simpa [w] using hrC))
  have hwne1 : ∀ᶠ t in 𝓝 (0 : ℝ), w t - 1 ≠ 0 :=
    (hw_cont.sub continuousAt_const).eventually (isOpen_ne.mem_nhds (by simpa [w] using hr1C))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_smoothSigmaDiffAcNeg_ghostDiffBranchW hr),
    nhdsWithin_le_nhds hwne0, nhdsWithin_le_nhds hwne1] with t ht0 hsol hw0 hw1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hsol' : -((r : ℂ) - w t) * (w t - 1) ^ 3 / w t ^ 4 + (t : ℂ) ^ 2 * (w t - 1) *
      (81 * (r : ℂ) * w t ^ 2 - 232 * (r : ℂ) * w t + 126 * (r : ℂ) + 95 * w t ^ 2 - 70 * w t) /
      (15 * w t ^ 6) + (t : ℂ) ^ 4 * rem4 (t, w t) = 0 := by
    rw [smoothSigmaDiffAcNeg_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
      diffAcAsympTailDivT3_eq_mul_divT4] at hsol
    dsimp only [rem4]; linear_combination hsol
  have hmul : (w t - 1) ^ 3 * (t : ℂ) ^ 2 * (rhs t - (w t - (r : ℂ)) / (t : ℂ) ^ 2) = 0 := by
    dsimp only [rhs]; field_simp [htC, hw0, hw1] at hsol' ⊢; linear_combination -hsol'
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (pow_ne_zero 3 hw1) (pow_ne_zero 2 htC)))

/-- Exact second-order Taylor expansion of the ghost diffusion branch:
$w_{\mathrm{ghost,diff}}(r, t) = r + \frac{81 r - 56}{15 (1 - r) r} t^2 + o(t^2)$. -/
theorem ghostDiffBranchW_taylor2 {r : ℝ} (hr : r < 0) :
    (fun t : ℝ ↦ ghostDiffBranchW r hr t - ((r : ℂ) + (ghostDiffCoeff r : ℂ) * (t : ℂ) ^ 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
  isLittleO_sq_of_tendsto_div_sq (ghostDiffBranchW_zero hr) (tendsto_ghostDiffBranchW_div_sq hr)

private lemma tendsto_ghostShearBranchW_div_sq {r : ℝ} (hr : r < 0) :
    Tendsto (fun t : ℝ ↦ (ghostShearBranchW r hr t - (r : ℂ)) / (t : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (ghostShearCoeff r : ℂ)) := by
  set w : ℝ → ℂ := ghostShearBranchW r hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne
  have hr1C : (r : ℂ) - 1 ≠ 0 := fun h ↦ by linarith [show r - 1 = 0 by exact_mod_cast h]
  let rem4 : ℝ × ℂ → ℂ := fun p ↦ (3 * (r : ℂ) * p.2 + 41 * (r : ℂ) - 30 * p.2) / (10 * p.2 ^ 6) +
    (p.1 : ℂ) ^ 2 * 3 * (45 * (r : ℂ) * p.2 - 96 * (r : ℂ) + 50 * p.2) / (10 * p.2 ^ 8) +
    (p.1 : ℂ) ^ 4 * 156 * (r : ℂ) / (5 * p.2 ^ 10) - (p.1 : ℂ) ^ 6 * 72 * (r : ℂ) / p.2 ^ 12 +
    (p.1 : ℂ) ^ 8 * 180 * (r : ℂ) / p.2 ^ 14 + (-smoothLaplaceRem4 p.1 (-p.2)) *
      (scaledSigmaPoly1 r p.1 p.2 + (-8 * (r : ℂ)) * (2 * asympPoly4 p.1 p.2 * (p.1 : ℂ) ^ 4 +
        (p.1 : ℂ) ^ 12 * (-smoothLaplaceRem4 p.1 (-p.2)))) / 10
  have hrem_cont : ContinuousAt rem4 (0, (r : ℂ)) := by
    have hR4 : ContinuousAt (fun p : ℝ × ℂ ↦ -smoothLaplaceRem4 p.1 (-p.2)) (0, (r : ℂ)) :=
      ((contDiffOn_smoothLaplaceRem4.contDiffAt
        ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds
          (by simpa using hr))).comp (0, (r : ℂ))
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)).neg.continuousAt
    dsimp only [rem4]
    simp only [scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, asympPoly4_def, asympPoly4Real_def]
    fun_prop (disch := simp [hrC])
  let rhs : ℝ → ℂ := fun t ↦ -(9 * (r : ℂ) * w t - 14 * (r : ℂ) + 5 * w t) /
    (5 * w t ^ 2 * (w t - 1)) - (t : ℂ) ^ 2 * w t ^ 2 / (w t - 1) * rem4 (t, w t)
  have hw_cont : ContinuousAt w 0 := (contDiffAt_ghostShearBranchW hr).continuousAt
  have hrhs_lim : Tendsto rhs (𝓝 0) (𝓝 (ghostShearCoeff r : ℂ)) := by
    have hrem' : ContinuousAt rem4 ((0 : ℝ), w 0) := by
      rw [show w 0 = (r : ℂ) from ghostShearBranchW_zero hr]; exact hrem_cont
    have hpair : ContinuousAt (fun t : ℝ ↦ (t, w t)) 0 := continuousAt_id.prodMk hw_cont
    have hcomp : ContinuousAt (fun t : ℝ ↦ rem4 (t, w t)) 0 :=
      ContinuousAt.comp (g := rem4) hrem' hpair
    have hcont : ContinuousAt rhs 0 := by
      dsimp only [rhs]; fun_prop (disch := simp [w, hrC, hr1C])
    have hval : rhs 0 = (ghostShearCoeff r : ℂ) := by
      dsimp only [rhs]
      rw [show w 0 = (r : ℂ) from ghostShearBranchW_zero hr, ghostShearCoeff_def]; push_cast
      field_simp [hrC, hr1C]; ring
    rw [← hval]; exact hcont.tendsto
  refine (hrhs_lim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hwne0 : ∀ᶠ t in 𝓝 (0 : ℝ), w t ≠ 0 :=
    hw_cont.eventually (isOpen_ne.mem_nhds (by simpa [w] using hrC))
  have hwne1 : ∀ᶠ t in 𝓝 (0 : ℝ), w t - 1 ≠ 0 :=
    (hw_cont.sub continuousAt_const).eventually (isOpen_ne.mem_nhds (by simpa [w] using hr1C))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_smoothSigmaShearNeg_ghostShearBranchW hr),
    nhdsWithin_le_nhds hwne0, nhdsWithin_le_nhds hwne1] with t ht0 hsol hw0 hw1
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hsol' : -((r : ℂ) - w t) * (w t - 1) / w t ^ 2 + (t : ℂ) ^ 2 *
      (9 * (r : ℂ) * w t - 14 * (r : ℂ) + 5 * w t) / (5 * w t ^ 4) +
      (t : ℂ) ^ 4 * rem4 (t, w t) = 0 := by
    rw [smoothSigmaShearNeg_def, smoothSigmaShearWithRem_def, shearAsympPoly_def] at hsol
    dsimp only [rem4]; linear_combination hsol
  have hmul : (w t - 1) * (t : ℂ) ^ 2 * (rhs t - (w t - (r : ℂ)) / (t : ℂ) ^ 2) = 0 := by
    dsimp only [rhs]; field_simp [htC, hw0, hw1] at hsol' ⊢; linear_combination -hsol'
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero hw1 (pow_ne_zero 2 htC)))

/-- Exact second-order Taylor expansion of the ghost shear branch:
$w_{\mathrm{ghost,shear}}(r, t) = r - \frac{9}{5 r} t^2 + o(t^2)$. -/
theorem ghostShearBranchW_taylor2 {r : ℝ} (hr : r < 0) :
    (fun t : ℝ ↦ ghostShearBranchW r hr t - ((r : ℂ) + (ghostShearCoeff r : ℂ) * (t : ℂ) ^ 2))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
  isLittleO_sq_of_tendsto_div_sq (ghostShearBranchW_zero hr) (tendsto_ghostShearBranchW_div_sq hr)

private lemma eventually_re_gt_of_tendsto_div_sq {w : ℝ → ℂ} {r c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun t : ℝ ↦ (w t - (r : ℂ)) / (t : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (c : ℂ))) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), r < (w t).re := by
  have hre : Tendsto (fun t : ℝ ↦ ((w t - (r : ℂ)) / (t : ℂ) ^ 2).re) (𝓝[≠] 0) (𝓝 c) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hlim
  filter_upwards [self_mem_nhdsWithin, hre.eventually (lt_mem_nhds hc)] with t ht0 hpos
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re] at hpos
  linarith [(div_pos_iff_of_pos_right (sq_pos_of_ne_zero ht0)).mp hpos]

/-- For $\tau > 0$ and $r < 0$, both ghost diffusion and ghost shear modes exist as real
eigenvalues of `shakhovModeOp τ r k` strictly in $((r - 1)/\tau, -1/\tau)$ for all sufficiently
small nonzero wave numbers, moving strictly rightward toward the essential spectrum. -/
theorem exists_ghost_eigenvalues_moving_right {τ r : ℝ} (hτ : 0 < τ) (hr : r < 0) :
    ∃ δ > 0, ∀ k : WaveVec, k ≠ 0 → τ * waveNumber k < δ →
      let t := τ * waveNumber k
      let lamDiff := (ghostDiffBranchW r hr t - 1) / (τ : ℂ)
      let lamShear := (ghostShearBranchW r hr t - 1) / (τ : ℂ)
      lamDiff ∈ (shakhovModeOp τ r k).pointSpectrum ∧
        lamDiff.im = 0 ∧ (r - 1) / τ < lamDiff.re ∧ lamDiff.re < -(1 / τ) ∧
      lamShear ∈ (shakhovModeOp τ r k).pointSpectrum ∧
        lamShear.im = 0 ∧ (r - 1) / τ < lamShear.re ∧ lamShear.re < -(1 / τ) := by
  have hall : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      smoothSigmaDiffAcNeg r t (ghostDiffBranchW r hr t) = 0 ∧
      (ghostDiffBranchW r hr t).im = 0 ∧
      r < (ghostDiffBranchW r hr t).re ∧ (ghostDiffBranchW r hr t).re < 0 ∧
      smoothSigmaShearNeg r t (ghostShearBranchW r hr t) = 0 ∧
      (ghostShearBranchW r hr t).im = 0 ∧
      r < (ghostShearBranchW r hr t).re ∧ (ghostShearBranchW r hr t).re < 0 := by
    filter_upwards [
      nhdsWithin_le_nhds (eventually_smoothSigmaDiffAcNeg_ghostDiffBranchW hr),
      nhdsWithin_le_nhds (eventually_ghostDiffBranchW_im_zero hr),
      eventually_re_gt_of_tendsto_div_sq (ghostDiffCoeff_pos hr)
        (tendsto_ghostDiffBranchW_div_sq hr),
      nhdsWithin_le_nhds (eventually_ghostDiffBranchW_re_neg hr),
      nhdsWithin_le_nhds (eventually_smoothSigmaShearNeg_ghostShearBranchW hr),
      nhdsWithin_le_nhds (eventually_ghostShearBranchW_im_zero hr),
      eventually_re_gt_of_tendsto_div_sq (ghostShearCoeff_pos hr)
        (tendsto_ghostShearBranchW_div_sq hr),
      nhdsWithin_le_nhds (eventually_ghostShearBranchW_re_neg hr)]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun k hk hlt ↦ ?_⟩
  have ht_pos : 0 < τ * waveNumber k := mul_pos hτ ((waveNumber_pos_iff k).mpr hk)
  obtain ⟨hd_sol, hd_im, hd_gt, hd_lt, hs_sol, hs_im, hs_gt, hs_lt⟩ :=
    hprop (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact hlt) ht_pos.ne'
  refine ⟨mem_pointSpectrum_of_smoothSigmaNeg_eq_zero hτ r hk hd_lt (Or.inr hd_sol),
    by simp [Complex.div_ofReal_im, hd_im],
    by rw [re_lam_of_w]; exact div_lt_div_of_pos_right (by linarith) hτ,
    by rw [re_lam_of_w, show -(1 / τ) = (-1) / τ by ring]
       exact div_lt_div_of_pos_right (by linarith) hτ,
    mem_pointSpectrum_of_smoothSigmaNeg_eq_zero hτ r hk hs_lt (Or.inl hs_sol),
    by simp [Complex.div_ofReal_im, hs_im],
    by rw [re_lam_of_w]; exact div_lt_div_of_pos_right (by linarith) hτ,
    by rw [re_lam_of_w, show -(1 / τ) = (-1) / τ by ring]
       exact div_lt_div_of_pos_right (by linarith) hτ⟩

/-- Above $k_{\mathrm{crit}}(\tau, r)$ ($\tau > 0$), the point spectrum is empty and no
ghost eigenvalues below $\mathrm{Re}\,\lambda = -1/\tau$ remain (in particular for $r < 0$). -/
theorem ghost_eigenvalues_empty_of_gt_kCrit {τ : ℝ} (hτ : 0 < τ) (r : ℝ)
    {k : WaveVec} (hk : k ≠ 0) (hkcrit : kCrit τ r < waveNumber k) :
    (shakhovModeOp τ r k).pointSpectrum = ∅ ∧
      {lam ∈ (shakhovModeOp τ r k).spectrum | lam.re < -(1 / τ)} = ∅ := by
  refine ⟨shakhovModeOp_pointSpectrum_eq_empty_of_gt_kCrit hτ r hk hkcrit, ?_⟩
  ext lam; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hspec
  rw [shakhovModeOp_spectrum_eq_essential_of_gt_kCrit hτ r hk hkcrit] at hspec
  exact hspec.not_lt

/-! ### 3. Exact Small-$\mathrm{Pr}$ Blowup and Second Sound ($\mathrm{Modes}_2$) -/

/-- Exact $\varepsilon^4$-desingularized diffusive-acoustic blowup along $r = 1 - \varepsilon$,
$t = \varepsilon s$, $w = 1 + \varepsilon u$. -/
def secondSoundBlowup (s ε : ℝ) (u : ℂ) : ℂ :=
  let w : ℂ := 1 + (ε : ℂ) * u
  (1 + u) * u ^ 3 / w ^ 4 + (s : ℂ) ^ 2 * u *
      (50 * u + 25 + (ε : ℂ) * (176 * u ^ 2 + 70 * u) - 81 * (ε : ℂ) ^ 2 * u ^ 2) / (15 * w ^ 6) +
    (s : ℂ) ^ 4 * diffAcAsympTailDivT4 (1 - ε) (ε * s) w +
    (ε : ℂ) ^ 2 * (s : ℂ) ^ 6 * smoothLaplaceRem6 (ε * s) w *
      (scaledSigmaPoly4 (1 - ε) (ε * s) w + scaledSigmaPoly5 (1 - ε) (ε * s) w *
        (2 * asympPoly6 (ε * s) w * ((ε * s : ℝ) : ℂ) ^ 2 +
          ((ε * s : ℝ) : ℂ) ^ 14 * smoothLaplaceRem6 (ε * s) w)) / 30

/-- Defining formula for `secondSoundBlowup`. -/
theorem secondSoundBlowup_def (s ε : ℝ) (u : ℂ) :
    secondSoundBlowup s ε u =
      (1 + u) * u ^ 3 / (1 + (ε : ℂ) * u) ^ 4 + (s : ℂ) ^ 2 * u *
          (50 * u + 25 + (ε : ℂ) * (176 * u ^ 2 + 70 * u) - 81 * (ε : ℂ) ^ 2 * u ^ 2) /
          (15 * (1 + (ε : ℂ) * u) ^ 6) +
        (s : ℂ) ^ 4 * diffAcAsympTailDivT4 (1 - ε) (ε * s) (1 + (ε : ℂ) * u) +
        (ε : ℂ) ^ 2 * (s : ℂ) ^ 6 * smoothLaplaceRem6 (ε * s) (1 + (ε : ℂ) * u) *
          (scaledSigmaPoly4 (1 - ε) (ε * s) (1 + (ε : ℂ) * u) +
            scaledSigmaPoly5 (1 - ε) (ε * s) (1 + (ε : ℂ) * u) *
              (2 * asympPoly6 (ε * s) (1 + (ε : ℂ) * u) * ((ε * s : ℝ) : ℂ) ^ 2 +
                ((ε * s : ℝ) : ℂ) ^ 14 * smoothLaplaceRem6 (ε * s) (1 + (ε : ℂ) * u))) / 30 := by
  unfold secondSoundBlowup; rfl

/-- Exact algebraic factorization of `smoothSigmaDiffAcPos` along the second-sound blowup. -/
theorem smoothSigmaDiffAcPos_eq_pow_four_mul_secondSoundBlowup (s ε : ℝ) (u : ℂ) :
    smoothSigmaDiffAcPos (1 - ε) (ε * s) (1 + (ε : ℂ) * u) =
      (ε : ℂ) ^ 4 * secondSoundBlowup s ε u := by
  rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
    diffAcAsympTailDivT3_eq_mul_divT4, secondSoundBlowup_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring

/-- Relation between `secondSoundBlowup` and `smoothSlowDiffAcPos` for $s \neq 0$. -/
theorem mul_secondSoundBlowup_eq_pow_three_mul_smoothSlowDiffAcPos {s : ℝ} (hs : s ≠ 0)
    (ε : ℝ) (u : ℂ) :
    (ε : ℂ) * secondSoundBlowup s ε u =
      (s : ℂ) ^ 3 * smoothSlowDiffAcPos (1 - ε) (ε * s) (u / (s : ℂ)) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hw : 1 + ((ε * s : ℝ) : ℂ) * (u / (s : ℂ)) = 1 + (ε : ℂ) * u := by
    push_cast; field_simp [hsC]
  rw [smoothSlowDiffAcPos_def, slowDiffAcPoly_def, diffAcAsympTailDivT3_eq_mul_divT4,
    secondSoundBlowup_def, hw]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  field_simp [hsC]; ring

/-- `secondSoundBlowup s` is $C^\infty$ on $\{(\varepsilon, u) \mid \mathrm{Re}(1 + \varepsilon u)
> 0\}$. -/
theorem contDiffOn_secondSoundBlowup (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundBlowup s p.1 p.2)
      {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} := by
  let S : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re}
  let fmap : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1 * s, 1 + (p.1 : ℂ) * p.2)
  have hfmap : ContDiff ℝ ∞ fmap := by
    dsimp only [fmap]; simp only [← Complex.ofRealCLM_apply]; fun_prop
  have hwne : ∀ p ∈ S, 1 + (p.1 : ℂ) * p.2 ≠ 0 := fun p (hp : 0 < (1 + (p.1 : ℂ) * p.2).re) h ↦ by
    rw [h, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hrem6 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceRem6 (p.1 * s) (1 + (p.1 : ℂ) * p.2))
      S := contDiffOn_smoothLaplaceRem6.comp hfmap.contDiffOn (fun _ hp ↦ hp)
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundBlowup s p.1 p.2) S
  simp only [secondSoundBlowup_def, diffAcAsympTailDivT4_def, scaledSigmaPoly4_def,
    scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6_def, asympPoly6Real_def,
    asympPoly4Real_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hwne p hp])

/-- Evaluation of `secondSoundBlowup s` at $\varepsilon = 0$. -/
theorem secondSoundBlowup_at_zero (s : ℝ) (u : ℂ) :
    secondSoundBlowup s 0 u =
      (3 * u ^ 4 + 3 * u ^ 3 + 10 * (s : ℂ) ^ 2 * u ^ 2 +
        5 * (s : ℂ) ^ 2 * u + 5 * (s : ℂ) ^ 4) / 3 := by
  rw [secondSoundBlowup_def, diffAcAsympTailDivT4_def]; simp; ring

private lemma conj_secondSoundBlowup (s ε : ℝ) (u : ℂ) :
    conj (secondSoundBlowup s ε u) = secondSoundBlowup s ε (conj u) := by
  by_cases hε : ε = 0
  · subst hε
    simp only [secondSoundBlowup_at_zero, map_div₀, map_add, map_mul, map_pow, map_ofNat,
      Complex.conj_ofReal]
  · apply mul_left_cancel₀ (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hε))
    have h1 := conj_smoothSigmaDiffAcPos (1 - ε) (ε * s) (1 + (ε : ℂ) * u)
    rw [smoothSigmaDiffAcPos_eq_pow_four_mul_secondSoundBlowup] at h1
    rw [show conj (1 + (ε : ℂ) * u) = 1 + (ε : ℂ) * conj u by simp,
      smoothSigmaDiffAcPos_eq_pow_four_mul_secondSoundBlowup] at h1
    simpa only [map_mul, map_pow, Complex.conj_ofReal] using h1

/-- Exact $\varepsilon^2$-desingularized shear blowup along $r = 1 - \varepsilon$,
$t = \varepsilon s$, $w = 1 + \varepsilon u$. -/
def secondSoundShearBlowup (s ε : ℝ) (u : ℂ) : ℂ :=
  let w : ℂ := 1 + (ε : ℂ) * u
  let t : ℂ := ((ε * s : ℝ) : ℂ)
  let r : ℂ := ((1 - ε : ℝ) : ℂ)
  (1 + u) * u / w ^ 2 + (ε : ℂ) * (s : ℂ) ^ 2 * (14 * u + 5 - 9 * (ε : ℂ) * u) / (5 * w ^ 4) +
    (ε : ℂ) ^ 2 * (s : ℂ) ^ 4 * (3 * r * w + 41 * r - 30 * w) / (10 * w ^ 6) +
    (ε : ℂ) ^ 4 * (s : ℂ) ^ 6 * 3 * (45 * r * w - 96 * r + 50 * w) / (10 * w ^ 8) +
    (ε : ℂ) ^ 6 * (s : ℂ) ^ 8 * 156 * r / (5 * w ^ 10) -
    (ε : ℂ) ^ 8 * (s : ℂ) ^ 10 * 72 * r / w ^ 12 +
    (ε : ℂ) ^ 10 * (s : ℂ) ^ 12 * 180 * r / w ^ 14 +
    (ε : ℂ) ^ 2 * (s : ℂ) ^ 4 * smoothLaplaceRem4 (ε * s) w * (scaledSigmaPoly1 (1 - ε) (ε * s) w +
      (-8 * r) * (2 * asympPoly4 (ε * s) w * t ^ 4 + t ^ 12 * smoothLaplaceRem4 (ε * s) w)) / 10

/-- Defining formula for `secondSoundShearBlowup`. -/
theorem secondSoundShearBlowup_def (s ε : ℝ) (u : ℂ) :
    secondSoundShearBlowup s ε u =
      (1 + u) * u / (1 + (ε : ℂ) * u) ^ 2 +
        (ε : ℂ) * (s : ℂ) ^ 2 * (14 * u + 5 - 9 * (ε : ℂ) * u) / (5 * (1 + (ε : ℂ) * u) ^ 4) +
        (ε : ℂ) ^ 2 * (s : ℂ) ^ 4 * (3 * ((1 - ε : ℝ) : ℂ) * (1 + (ε : ℂ) * u) +
          41 * ((1 - ε : ℝ) : ℂ) - 30 * (1 + (ε : ℂ) * u)) / (10 * (1 + (ε : ℂ) * u) ^ 6) +
        (ε : ℂ) ^ 4 * (s : ℂ) ^ 6 * 3 * (45 * ((1 - ε : ℝ) : ℂ) * (1 + (ε : ℂ) * u) -
          96 * ((1 - ε : ℝ) : ℂ) + 50 * (1 + (ε : ℂ) * u)) / (10 * (1 + (ε : ℂ) * u) ^ 8) +
        (ε : ℂ) ^ 6 * (s : ℂ) ^ 8 * 156 * ((1 - ε : ℝ) : ℂ) / (5 * (1 + (ε : ℂ) * u) ^ 10) -
        (ε : ℂ) ^ 8 * (s : ℂ) ^ 10 * 72 * ((1 - ε : ℝ) : ℂ) / (1 + (ε : ℂ) * u) ^ 12 +
        (ε : ℂ) ^ 10 * (s : ℂ) ^ 12 * 180 * ((1 - ε : ℝ) : ℂ) / (1 + (ε : ℂ) * u) ^ 14 +
        (ε : ℂ) ^ 2 * (s : ℂ) ^ 4 * smoothLaplaceRem4 (ε * s) (1 + (ε : ℂ) * u) *
          (scaledSigmaPoly1 (1 - ε) (ε * s) (1 + (ε : ℂ) * u) + (-8 * ((1 - ε : ℝ) : ℂ)) *
            (2 * asympPoly4 (ε * s) (1 + (ε : ℂ) * u) * ((ε * s : ℝ) : ℂ) ^ 4 +
              ((ε * s : ℝ) : ℂ) ^ 12 * smoothLaplaceRem4 (ε * s) (1 + (ε : ℂ) * u))) / 10 := by
  unfold secondSoundShearBlowup; rfl

/-- Exact algebraic factorization of `smoothSigmaShearPos` along the shear blowup. -/
theorem smoothSigmaShearPos_eq_pow_two_mul_secondSoundShearBlowup (s ε : ℝ) (u : ℂ) :
    smoothSigmaShearPos (1 - ε) (ε * s) (1 + (ε : ℂ) * u) =
      (ε : ℂ) ^ 2 * secondSoundShearBlowup s ε u := by
  rw [smoothSigmaShearPos_def, smoothSigmaShearWithRem_def, shearAsympPoly_def,
    secondSoundShearBlowup_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]; ring

/-- `secondSoundShearBlowup s` is $C^\infty$ on $\{(\varepsilon, u) \mid \mathrm{Re}(1 +
\varepsilon u) > 0\}$. -/
theorem contDiffOn_secondSoundShearBlowup (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundShearBlowup s p.1 p.2)
      {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} := by
  let S : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re}
  let fmap : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1 * s, 1 + (p.1 : ℂ) * p.2)
  have hfmap : ContDiff ℝ ∞ fmap := by
    dsimp only [fmap]; simp only [← Complex.ofRealCLM_apply]; fun_prop
  have hwne : ∀ p ∈ S, 1 + (p.1 : ℂ) * p.2 ≠ 0 := fun p (hp : 0 < (1 + (p.1 : ℂ) * p.2).re) h ↦ by
    rw [h, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hrem4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceRem4 (p.1 * s) (1 + (p.1 : ℂ) * p.2))
      S := contDiffOn_smoothLaplaceRem4.comp hfmap.contDiffOn (fun _ hp ↦ hp)
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundShearBlowup s p.1 p.2) S
  simp only [secondSoundShearBlowup_def, scaledSigmaPoly1_def, scaledSigmaPoly1Real_def,
    asympPoly4_def, asympPoly4Real_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hwne p hp])

/-- Evaluation of `secondSoundShearBlowup s` at $\varepsilon = 0$: $u(u + 1)$. -/
theorem secondSoundShearBlowup_at_zero (s : ℝ) (u : ℂ) :
    secondSoundShearBlowup s 0 u = u * (u + 1) := by
  rw [secondSoundShearBlowup_def]; simp; ring

private lemma conj_secondSoundShearBlowup (s ε : ℝ) (u : ℂ) :
    conj (secondSoundShearBlowup s ε u) = secondSoundShearBlowup s ε (conj u) := by
  by_cases hε : ε = 0
  · subst hε; simp only [secondSoundShearBlowup_at_zero, map_mul, map_add, map_one]
  · apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε))
    have h1 := conj_smoothSigmaShearPos (1 - ε) (ε * s) (1 + (ε : ℂ) * u)
    rw [smoothSigmaShearPos_eq_pow_two_mul_secondSoundShearBlowup] at h1
    rw [show conj (1 + (ε : ℂ) * u) = 1 + (ε : ℂ) * conj u by simp,
      smoothSigmaShearPos_eq_pow_two_mul_secondSoundShearBlowup] at h1
    simpa only [map_mul, map_pow, Complex.conj_ofReal] using h1

private lemma exists_secondSoundBlowup_branch {s : ℝ} {u₀ : ℂ}
    (hroot : secondSoundBlowup s 0 u₀ = 0)
    (hsimple : 12 * u₀ ^ 3 + 9 * u₀ ^ 2 + 20 * (s : ℂ) ^ 2 * u₀ + 5 * (s : ℂ) ^ 2 ≠ 0) :
    ∃ ψ : ℝ → ℂ, ContinuousAt ψ 0 ∧ ψ 0 = u₀ ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundBlowup s ε (ψ ε) = 0) ∧
      (u₀.im = 0 → ∀ᶠ ε in 𝓝 (0 : ℝ), (ψ ε).im = 0) := by
  have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundBlowup s p.1 p.2) (0, u₀) :=
    (contDiffOn_secondSoundBlowup s).contDiffAt (isOpen_re_one_add_mul_pos.mem_nhds (by simp))
  have hslice : HasDerivAt (fun u : ℂ ↦ secondSoundBlowup s 0 u)
      ((12 * u₀ ^ 3 + 9 * u₀ ^ 2 + 20 * (s : ℂ) ^ 2 * u₀ + 5 * (s : ℂ) ^ 2) / 3) u₀ := by
    rw [show (fun u : ℂ ↦ secondSoundBlowup s 0 u) = fun u : ℂ ↦ (3 * u ^ 4 + 3 * u ^ 3 +
        10 * (s : ℂ) ^ 2 * u ^ 2 + 5 * (s : ℂ) ^ 2 * u + 5 * (s : ℂ) ^ 4) / 3 from
      funext (secondSoundBlowup_at_zero s)]
    refine (((((((hasDerivAt_id' u₀).fun_pow 4).const_mul 3).fun_add
      (((hasDerivAt_id' u₀).fun_pow 3).const_mul 3)).fun_add
      (((hasDerivAt_id' u₀).fun_pow 2).const_mul (10 * (s : ℂ) ^ 2))).fun_add
      ((hasDerivAt_id' u₀).const_mul (5 * (s : ℂ) ^ 2))).fun_add
      (hasDerivAt_const u₀ (5 * (s : ℂ) ^ 4))).div_const 3 |>.congr_deriv (by simp; ring)
  have hinv := isInvertible_inr_of_slice_hasDerivAt (hcd.differentiableAt (by simp))
    (div_ne_zero hsimple (by norm_num)) hslice
  let ψ : ℝ → ℂ := hcd.implicitFunction (by simp) hinv
  have hψ0 : ψ 0 = u₀ := hcd.implicitFunction_apply_self (by simp) hinv
  have hψ_cont : ContinuousAt ψ 0 := (hcd.contDiffAt_implicitFunction (by simp) hinv).continuousAt
  have hsol : ∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundBlowup s ε (ψ ε) = 0 := by
    simpa only [ψ, hroot] using hcd.eventually_apply_implicitFunction (by simp) hinv
  refine ⟨ψ, hψ_cont, hψ0, hsol, fun him ↦ ?_⟩
  have hu0 : u₀ = (u₀.re : ℂ) := by apply Complex.ext <;> simp [him]
  exact eventually_im_zero_of_conj_symm (F := fun p : ℝ × ℂ ↦ secondSoundBlowup s p.1 p.2)
    hψ_cont (hψ0.trans hu0) (by rwa [← hu0]) (conj_secondSoundBlowup s) hsol
    (by rw [← hu0]; exact hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv)

private lemma exists_secondSoundShearBlowup_branches (s : ℝ) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ, ContinuousAt ψ₁ 0 ∧ ψ₁ 0 = 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundShearBlowup s ε (ψ₁ ε) = 0 ∧ (ψ₁ ε).im = 0) ∧
      ContinuousAt ψ₂ 0 ∧ ψ₂ 0 = -1 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundShearBlowup s ε (ψ₂ ε) = 0 ∧ (ψ₂ ε).im = 0) := by
  have mkBranch : ∀ x₀ : ℝ, x₀ * (x₀ + 1) = 0 → 2 * (x₀ : ℂ) + 1 ≠ 0 →
      ∃ ψ : ℝ → ℂ, ContinuousAt ψ 0 ∧ ψ 0 = (x₀ : ℂ) ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundShearBlowup s ε (ψ ε) = 0 ∧ (ψ ε).im = 0) := by
    intro x₀ hx₀ hderiv
    have hcd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ secondSoundShearBlowup s p.1 p.2) (0, (x₀ : ℂ)) :=
      (contDiffOn_secondSoundShearBlowup s).contDiffAt
        (isOpen_re_one_add_mul_pos.mem_nhds (by simp))
    have hslice : HasDerivAt (fun u : ℂ ↦ secondSoundShearBlowup s 0 u) (2 * (x₀ : ℂ) + 1)
        (x₀ : ℂ) := by
      rw [show (fun u : ℂ ↦ secondSoundShearBlowup s 0 u) = fun u : ℂ ↦ u * (u + 1) from
        funext (secondSoundShearBlowup_at_zero s)]
      exact ((hasDerivAt_id' (x₀ : ℂ)).fun_mul
        ((hasDerivAt_id' (x₀ : ℂ)).add_const 1)).congr_deriv (by ring)
    have hinv := isInvertible_inr_of_slice_hasDerivAt
      (hcd.differentiableAt (by simp)) hderiv hslice
    let ψ : ℝ → ℂ := hcd.implicitFunction (by simp) hinv
    have hF0 : secondSoundShearBlowup s 0 (x₀ : ℂ) = 0 := by
      rw [secondSoundShearBlowup_at_zero]; exact_mod_cast hx₀
    have hψ0 : ψ 0 = (x₀ : ℂ) := hcd.implicitFunction_apply_self (by simp) hinv
    have hψ_cont : ContinuousAt ψ 0 :=
      (hcd.contDiffAt_implicitFunction (by simp) hinv).continuousAt
    have hsol : ∀ᶠ ε in 𝓝 (0 : ℝ), secondSoundShearBlowup s ε (ψ ε) = 0 := by
      simpa only [ψ, hF0] using hcd.eventually_apply_implicitFunction (by simp) hinv
    exact ⟨ψ, hψ_cont, hψ0, hsol.and (eventually_im_zero_of_conj_symm hψ_cont hψ0 hF0
      (conj_secondSoundShearBlowup s) hsol
      (hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv))⟩
  obtain ⟨ψ₁, hc1, h01, hev1⟩ := mkBranch 0 (by norm_num) (by norm_num)
  obtain ⟨ψ₂, hc2, h02, hev2⟩ := mkBranch (-1) (by norm_num) (by norm_num)
  exact ⟨ψ₁, ψ₂, hc1, by simpa using h01, hev1, hc2, by simpa using h02, hev2⟩

/-! ### 4. Quartic Root Analysis at $s = 1$ and $s = 1/5$ -/

/-- For all $x \in \mathbb{R}$, the $s = 1$ blowup quartic $3 x^4 + 3 x^3 + 10 x^2 + 5 x + 5$ is
strictly positive. -/
theorem secondSoundLimitPoly_s_one_pos_on_real (x : ℝ) :
    0 < 3 * x ^ 4 + 3 * x ^ 3 + 10 * x ^ 2 + 5 * x + 5 := by
  rw [show 3 * x ^ 4 + 3 * x ^ 3 + 10 * x ^ 2 + 5 * x + 5 =
      3 * (x ^ 2 + x / 2 + 1) ^ 2 + (13 / 4) * (x + 4 / 13) ^ 2 + 22 / 13 by ring]
  positivity

private lemma p1_deriv_ne_zero_of_root {u : ℂ}
    (hu : 3 * u ^ 4 + 3 * u ^ 3 + 10 * u ^ 2 + 5 * u + 5 = 0) :
    12 * u ^ 3 + 9 * u ^ 2 + 20 * u + 5 ≠ 0 := fun hd ↦ by
  have hbez : (573 * u ^ 2 / 1285 + 723 * u / 5140 + 1213 / 5140) *
      (3 * u ^ 4 + 3 * u ^ 3 + 10 * u ^ 2 + 5 * u + 5) +
    (-573 * u ^ 3 / 5140 - 81 * u ^ 2 / 1285 - 299 * u / 1285 - 37 / 1028) *
      (12 * u ^ 3 + 9 * u ^ 2 + 20 * u + 5) = 1 := by ring
  rw [hu, hd] at hbez; norm_num at hbez

private lemma p1_im_ne_zero_of_root {u : ℂ}
    (hu : 3 * u ^ 4 + 3 * u ^ 3 + 10 * u ^ 2 + 5 * u + 5 = 0) : u.im ≠ 0 := fun him ↦ by
  have huR : u = (u.re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [huR] at hu
  linarith [secondSoundLimitPoly_s_one_pos_on_real u.re,
    show 3 * u.re ^ 4 + 3 * u.re ^ 3 + 10 * u.re ^ 2 + 5 * u.re + 5 = 0 by exact_mod_cast hu]

private lemma quartic_natDegree (a b c : ℂ) :
    (C 3 * X ^ 4 + C 3 * X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℂ).natDegree = 4 := by
  have hdeg : (C 3 * X ^ 4 : Polynomial ℂ).degree = 4 := degree_C_mul_X_pow 4 (by norm_num)
  have hlt : (C 3 * X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℂ).degree < 4 := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by decide)))
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 3 3).trans_lt (by decide)
      · exact (degree_C_mul_X_pow_le 2 a).trans_lt (by decide)
    · simpa only [pow_one] using (degree_C_mul_X_pow_le 1 b).trans_lt (by decide)
  rw [show (C 3 * X ^ 4 + C 3 * X ^ 3 + C a * X ^ 2 + C b * X + C c : Polynomial ℂ) =
      C 3 * X ^ 4 + (C 3 * X ^ 3 + C a * X ^ 2 + C b * X + C c) by ring]
  exact natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt (by rw [hdeg]; exact hlt)).trans hdeg)

private lemma exists_third_root_of_two_simple_roots {P : Polynomial ℂ} {r₁ r₂ : ℂ}
    (hPdeg : P.natDegree = 4) (hr₁ : P.IsRoot r₁) (hr₂ : P.IsRoot r₂) (hne : r₁ ≠ r₂)
    (hd₁ : (derivative P).eval r₁ ≠ 0) (hd₂ : (derivative P).eval r₂ ≠ 0) :
    ∃ z : ℂ, P.IsRoot z ∧ z ≠ r₁ ∧ z ≠ r₂ := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hPdeg; norm_num at hPdeg
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hq₁_root : q₁.IsRoot r₂ := by
    have h0 : eval r₂ ((X - C r₁) * q₁) = 0 := by rw [← hq₁]; exact hr₂
    rw [eval_mul, eval_sub, eval_X, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_root
  have hfac : P = (X - C r₁) * (X - C r₂) * Q := by rw [hq₁, hQ, mul_assoc]
  have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [hfac, h, mul_zero])
  have hdeg := congrArg Polynomial.natDegree hfac
  rw [hPdeg, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)) hQ0,
    natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂), natDegree_X_sub_C,
    natDegree_X_sub_C] at hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q (by
    rw [Polynomial.degree_eq_natDegree hQ0, show Q.natDegree = 2 by omega]; decide)
  refine ⟨z, by rw [IsRoot, hfac, eval_mul, hz.eq_zero, mul_zero], ?_, ?_⟩
  · intro heq; apply hd₁
    have hQ0' : Q.eval r₁ = 0 := by rw [← heq]; exact hz
    rw [hfac]; simp [derivative_mul, derivative_sub, derivative_X, derivative_C, hQ0']
  · intro heq; apply hd₂
    have hQ0' : Q.eval r₂ = 0 := by rw [← heq]; exact hz
    rw [hfac]; simp [derivative_mul, derivative_sub, derivative_X, derivative_C, hQ0']

/-- At $s = 1$, `secondSoundBlowup 1 0` has two distinct simple roots $u_1, u_2$ with
$\mathrm{Im}\,u_j > 0$ (forming two distinct complex-conjugate pairs). -/
theorem exists_roots_secondSoundLimitPoly_s_one :
    ∃ u₁ u₂ : ℂ, 0 < u₁.im ∧ 0 < u₂.im ∧ u₁ ≠ u₂ ∧
      secondSoundBlowup 1 0 u₁ = 0 ∧ 12 * u₁ ^ 3 + 9 * u₁ ^ 2 + 20 * u₁ + 5 ≠ 0 ∧
      secondSoundBlowup 1 0 u₂ = 0 ∧ 12 * u₂ ^ 3 + 9 * u₂ ^ 2 + 20 * u₂ + 5 ≠ 0 := by
  let P : Polynomial ℂ := C 3 * X ^ 4 + C 3 * X ^ 3 + C 10 * X ^ 2 + C 5 * X + C 5
  have hPe : ∀ u : ℂ, P.eval u = 3 * u ^ 4 + 3 * u ^ 3 + 10 * u ^ 2 + 5 * u + 5 := fun u ↦ by
    simp [P]
  have hPd : ∀ u : ℂ, (derivative P).eval u = 12 * u ^ 3 + 9 * u ^ 2 + 20 * u + 5 := fun u ↦ by
    simp [P, derivative_add, derivative_mul, derivative_C]; ring
  have hPdeg : P.natDegree = 4 := quartic_natDegree 10 5 5
  have hconj : ∀ {u : ℂ}, 3 * u ^ 4 + 3 * u ^ 3 + 10 * u ^ 2 + 5 * u + 5 = 0 →
      3 * (conj u) ^ 4 + 3 * (conj u) ^ 3 + 10 * (conj u) ^ 2 + 5 * conj u + 5 = 0 := fun hu ↦ by
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg conj hu
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hPdeg; norm_num at hPdeg
  obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree hP0, hPdeg]; decide)
  have hz₁_eq : 3 * z₁ ^ 4 + 3 * z₁ ^ 3 + 10 * z₁ ^ 2 + 5 * z₁ + 5 = 0 := by simpa [hPe] using hz₁
  let u₁ : ℂ := if 0 < z₁.im then z₁ else conj z₁
  have hu₁_im : 0 < u₁.im := by
    dsimp only [u₁]; split_ifs with h
    · exact h
    · rw [Complex.conj_im, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp h) (p1_im_ne_zero_of_root hz₁_eq)
  have hu₁_eq : 3 * u₁ ^ 4 + 3 * u₁ ^ 3 + 10 * u₁ ^ 2 + 5 * u₁ + 5 = 0 := by
    dsimp only [u₁]; split_ifs; exacts [hz₁_eq, hconj hz₁_eq]
  have hcu₁_eq := hconj hu₁_eq
  have hne_c : u₁ ≠ conj u₁ := fun h ↦ by
    have := congrArg Complex.im h; simp only [Complex.conj_im] at this; linarith
  obtain ⟨z₂, hz₂, hne1, hne2⟩ := exists_third_root_of_two_simple_roots hPdeg
    (by rwa [IsRoot, hPe]) (by rwa [IsRoot, hPe]) hne_c
    (by rw [hPd]; exact p1_deriv_ne_zero_of_root hu₁_eq)
    (by rw [hPd]; exact p1_deriv_ne_zero_of_root hcu₁_eq)
  have hz₂_eq : 3 * z₂ ^ 4 + 3 * z₂ ^ 3 + 10 * z₂ ^ 2 + 5 * z₂ + 5 = 0 := by simpa [hPe] using hz₂
  let u₂ : ℂ := if 0 < z₂.im then z₂ else conj z₂
  have hu₂_im : 0 < u₂.im := by
    dsimp only [u₂]; split_ifs with h
    · exact h
    · rw [Complex.conj_im, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp h) (p1_im_ne_zero_of_root hz₂_eq)
  have hu₂_eq : 3 * u₂ ^ 4 + 3 * u₂ ^ 3 + 10 * u₂ ^ 2 + 5 * u₂ + 5 = 0 := by
    dsimp only [u₂]; split_ifs; exacts [hz₂_eq, hconj hz₂_eq]
  have hu₁₂ : u₁ ≠ u₂ := by
    dsimp only [u₂]; split_ifs
    · exact hne1.symm
    · intro heq; exact hne2 (by simpa using (congrArg conj heq).symm)
  exact ⟨u₁, u₂, hu₁_im, hu₂_im, hu₁₂,
    by rw [secondSoundBlowup_at_zero]; simp [hu₁_eq], p1_deriv_ne_zero_of_root hu₁_eq,
    by rw [secondSoundBlowup_at_zero]; simp [hu₂_eq], p1_deriv_ne_zero_of_root hu₂_eq⟩

private lemma p15_deriv_ne_zero_of_root {u : ℂ}
    (hu : 3 * u ^ 4 + 3 * u ^ 3 + 2 / 5 * u ^ 2 + 1 / 5 * u + 1 / 125 = 0) :
    12 * u ^ 3 + 9 * u ^ 2 + 4 / 5 * u + 1 / 5 ≠ 0 := fun hd ↦ by
  have hbez : (-24928125 * u ^ 2 / 48047 - 73621875 * u / 192188 - 4217125 / 192188) *
      (3 * u ^ 4 + 3 * u ^ 3 + 2 / 5 * u ^ 2 + 1 / 5 * u + 1 / 125) +
    (24928125 * u ^ 3 / 192188 + 6159375 * u ^ 2 / 48047 +
      660875 * u / 48047 + 1129625 / 192188) *
      (12 * u ^ 3 + 9 * u ^ 2 + 4 / 5 * u + 1 / 5) = 1 := by ring
  rw [hu, hd] at hbez; norm_num at hbez

/-- At $s = 1/5$, `secondSoundBlowup (1/5) 0` has exactly two real simple roots
$x_1 \in (-1, -1/2)$ and $x_2 \in (-1/2, 0)$ together with one simple complex-conjugate pair
$\{u_{\mathrm{ac}}, \bar u_{\mathrm{ac}}\}$ ($\mathrm{Im}\,u_{\mathrm{ac}} > 0$). -/
theorem exists_roots_secondSoundLimitPoly_s_one_fifth :
    ∃ (x₁ x₂ : ℝ) (uAc : ℂ),
      -1 < x₁ ∧ x₁ < -(1 / 2) ∧ -(1 / 2) < x₂ ∧ x₂ < 0 ∧ 0 < uAc.im ∧
      secondSoundBlowup (1 / 5) 0 (x₁ : ℂ) = 0 ∧
      12 * (x₁ : ℂ) ^ 3 + 9 * (x₁ : ℂ) ^ 2 + 20 * ((1 / 5 : ℝ) : ℂ) ^ 2 * (x₁ : ℂ) +
        5 * ((1 / 5 : ℝ) : ℂ) ^ 2 ≠ 0 ∧
      secondSoundBlowup (1 / 5) 0 (x₂ : ℂ) = 0 ∧
      12 * (x₂ : ℂ) ^ 3 + 9 * (x₂ : ℂ) ^ 2 + 20 * ((1 / 5 : ℝ) : ℂ) ^ 2 * (x₂ : ℂ) +
        5 * ((1 / 5 : ℝ) : ℂ) ^ 2 ≠ 0 ∧
      secondSoundBlowup (1 / 5) 0 uAc = 0 ∧
      12 * uAc ^ 3 + 9 * uAc ^ 2 + 20 * ((1 / 5 : ℝ) : ℂ) ^ 2 * uAc +
        5 * ((1 / 5 : ℝ) : ℂ) ^ 2 ≠ 0 ∧
      (∀ x : ℝ, secondSoundBlowup (1 / 5) 0 (x : ℂ) = 0 → x = x₁ ∨ x = x₂) := by
  let f : ℝ → ℝ := fun x ↦ 3 * x ^ 4 + 3 * x ^ 3 + 2 / 5 * x ^ 2 + 1 / 5 * x + 1 / 125
  let df : ℝ → ℝ := fun x ↦ 12 * x ^ 3 + 9 * x ^ 2 + 4 / 5 * x + 1 / 5
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (df x) x := fun x ↦ by
    dsimp only [f, df]
    refine ((((((hasDerivAt_id' x).fun_pow 4).const_mul 3).fun_add
      (((hasDerivAt_id' x).fun_pow 3).const_mul 3)).fun_add
      (((hasDerivAt_id' x).fun_pow 2).const_mul (2 / 5))).fun_add
      ((hasDerivAt_id' x).const_mul (1 / 5))).fun_add
      (hasDerivAt_const x (1 / 125)) |>.congr_deriv (by simp; ring)
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ -(1 / 2))
    hf_cont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-(1 / 2))) (f (-1)) from by
      dsimp only [f]; constructor <;> norm_num)
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Ioo (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    hf_cont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-(1 / 2))) (f 0) from by
      dsimp only [f]; constructor <;> norm_num)
  have hdf_pos : ∀ x : ℝ, -(1 / 2) ≤ x → 0 < df x := fun x hx ↦ by
    dsimp only [df]
    have h1 : 0 ≤ 3 * x ^ 2 * (4 * x + 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg (x + 2 / 15)]
  have hdf_mono : StrictMonoOn df (Set.Iic (-(1 / 2))) := by
    have hdf_cont : Continuous df := by dsimp only [df]; fun_prop
    refine strictMonoOn_of_deriv_pos (convex_Iic _) hdf_cont.continuousOn ?_
    intro x hx; rw [interior_Iic] at hx
    have hdd : HasDerivAt df (36 * x ^ 2 + 18 * x + 4 / 5) x := by
      dsimp only [df]
      refine (((((hasDerivAt_id' x).fun_pow 3).const_mul 12).fun_add
        (((hasDerivAt_id' x).fun_pow 2).const_mul 9)).fun_add
        ((hasDerivAt_id' x).const_mul (4 / 5))).fun_add
        (hasDerivAt_const x (1 / 5)) |>.congr_deriv (by simp; ring)
    rw [hdd.deriv]; have hx' : x ≤ -(1 / 2) := hx.le; nlinarith [sq_nonneg (x + 1 / 2)]
  have no_three : ∀ a b c : ℝ, a < b → b < c → f a = 0 → f b = 0 → f c = 0 → False := by
    intro a b c hab hbc hfa hfb hfc
    obtain ⟨c₁, hc₁m, hc₁⟩ := exists_deriv_eq_zero hab hf_cont.continuousOn (hfa.trans hfb.symm)
    obtain ⟨c₂, hc₂m, hc₂⟩ := exists_deriv_eq_zero hbc hf_cont.continuousOn (hfb.trans hfc.symm)
    rw [(hf_deriv c₁).deriv] at hc₁; rw [(hf_deriv c₂).deriv] at hc₂
    have hc₁_lt : c₁ < -(1 / 2) := by by_contra h; linarith [hdf_pos c₁ (not_lt.mp h)]
    have hc₂_lt : c₂ < -(1 / 2) := by by_contra h; linarith [hdf_pos c₂ (not_lt.mp h)]
    linarith [hdf_mono hc₁_lt.le hc₂_lt.le (hc₁m.2.trans hc₂m.1)]
  have honly : ∀ x : ℝ, f x = 0 → x = x₁ ∨ x = x₂ := fun x hx ↦ by
    by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h1 | h1
    · exact no_three x x₁ x₂ h1 (hx₁_mem.2.trans hx₂_mem.1) hx hx₁_eq hx₂_eq
    · rcases lt_or_gt_of_ne hne.2 with h2 | h2
      · exact no_three x₁ x x₂ h1 h2 hx₁_eq hx hx₂_eq
      · exact no_three x₁ x₂ x (hx₁_mem.2.trans hx₂_mem.1) h2 hx₁_eq hx₂_eq hx
  let P : Polynomial ℂ :=
    C 3 * X ^ 4 + C 3 * X ^ 3 + C (2 / 5) * X ^ 2 + C (1 / 5) * X + C (1 / 125)
  have hPe : ∀ u : ℂ, P.eval u = 3 * u ^ 4 + 3 * u ^ 3 + 2 / 5 * u ^ 2 + 1 / 5 * u + 1 / 125 :=
    fun u ↦ by simp [P]
  have hPd : ∀ u : ℂ, (derivative P).eval u = 12 * u ^ 3 + 9 * u ^ 2 + 4 / 5 * u + 1 / 5 :=
    fun u ↦ by simp [P, derivative_add, derivative_mul, derivative_C]; ring
  have hcast : ∀ x : ℝ, (f x : ℂ) = 3 * (x : ℂ) ^ 4 + 3 * (x : ℂ) ^ 3 +
      2 / 5 * (x : ℂ) ^ 2 + 1 / 5 * (x : ℂ) + 1 / 125 := fun x ↦ by
    dsimp only [f]; push_cast; ring
  have hx₁_C : 3 * (x₁ : ℂ) ^ 4 + 3 * (x₁ : ℂ) ^ 3 + 2 / 5 * (x₁ : ℂ) ^ 2 +
      1 / 5 * (x₁ : ℂ) + 1 / 125 = 0 := by rw [← hcast, hx₁_eq, Complex.ofReal_zero]
  have hx₂_C : 3 * (x₂ : ℂ) ^ 4 + 3 * (x₂ : ℂ) ^ 3 + 2 / 5 * (x₂ : ℂ) ^ 2 +
      1 / 5 * (x₂ : ℂ) + 1 / 125 = 0 := by rw [← hcast, hx₂_eq, Complex.ofReal_zero]
  obtain ⟨z, hz, hne1, hne2⟩ := exists_third_root_of_two_simple_roots
    (quartic_natDegree (2 / 5) (1 / 5) (1 / 125))
    (by rw [IsRoot, hPe]; exact hx₁_C) (by rw [IsRoot, hPe]; exact hx₂_C)
    (Complex.ofReal_injective.ne (hx₁_mem.2.trans hx₂_mem.1).ne)
    (by rw [hPd]; exact p15_deriv_ne_zero_of_root hx₁_C)
    (by rw [hPd]; exact p15_deriv_ne_zero_of_root hx₂_C)
  have hz_eq : 3 * z ^ 4 + 3 * z ^ 3 + 2 / 5 * z ^ 2 + 1 / 5 * z + 1 / 125 = 0 := by
    simpa [hPe] using hz
  have hz_im : z.im ≠ 0 := fun him ↦ by
    have hzR : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hzR, ← hcast] at hz_eq
    rcases honly z.re (Complex.ofReal_eq_zero.mp hz_eq) with rfl | rfl
    · exact hne1 hzR
    · exact hne2 hzR
  let uAc : ℂ := if 0 < z.im then z else conj z
  have huAc_im : 0 < uAc.im := by
    dsimp only [uAc]; split_ifs with h
    · exact h
    · simp only [conj_im, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.mp h) hz_im
  have huAc_eq : 3 * uAc ^ 4 + 3 * uAc ^ 3 + 2 / 5 * uAc ^ 2 + 1 / 5 * uAc + 1 / 125 = 0 := by
    dsimp only [uAc]; split_ifs
    · exact hz_eq
    · simpa only [map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat, map_zero] using
        congrArg conj hz_eq
  have hsb : ∀ u : ℂ, secondSoundBlowup (1 / 5) 0 u =
      (3 * u ^ 4 + 3 * u ^ 3 + 2 / 5 * u ^ 2 + 1 / 5 * u + 1 / 125) / 3 := fun u ↦ by
    rw [secondSoundBlowup_at_zero]; push_cast; ring
  have hder : ∀ u : ℂ, 12 * u ^ 3 + 9 * u ^ 2 + 20 * ((1 / 5 : ℝ) : ℂ) ^ 2 * u +
      5 * ((1 / 5 : ℝ) : ℂ) ^ 2 = 12 * u ^ 3 + 9 * u ^ 2 + 4 / 5 * u + 1 / 5 := fun u ↦ by
    push_cast; ring
  refine ⟨x₁, x₂, uAc, hx₁_mem.1, hx₁_mem.2, hx₂_mem.1, hx₂_mem.2, huAc_im,
    by rw [hsb, hx₁_C, zero_div], by rw [hder]; exact p15_deriv_ne_zero_of_root hx₁_C,
    by rw [hsb, hx₂_C, zero_div], by rw [hder]; exact p15_deriv_ne_zero_of_root hx₂_C,
    by rw [hsb, huAc_eq, zero_div], by rw [hder]; exact p15_deriv_ne_zero_of_root huAc_eq, ?_⟩
  intro x hx; rw [hsb, div_eq_zero_iff] at hx
  exact honly x (Complex.ofReal_eq_zero.mp (by rw [hcast]; exact hx.resolve_right (by norm_num)))

/-! ### 5. Headline Second-Sound ($\mathrm{Modes}_2$) and Regime-Transition Theorems -/

private lemma mem_pointSpectrum_of_blowup {s ε : ℝ} (hε : 0 < ε) {k : WaveVec} (hk : k ≠ 0)
    (hs : 0 < s) {u : ℂ} (hre : 0 < (1 + (ε : ℂ) * u).re)
    (hsol : secondSoundShearBlowup s ε u = 0 ∨ secondSoundBlowup s ε u = 0) :
    ((waveNumber k / s : ℝ) : ℂ) * u ∈
        (shakhovModeOp ((ε * s) / waveNumber k) (1 - ε) k).pointSpectrum ∧
      -(1 / ((ε * s) / waveNumber k)) < (((waveNumber k / s : ℝ) : ℂ) * u).re := by
  have hkpos : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  have hτ : 0 < (ε * s) / waveNumber k := div_pos (mul_pos hε hs) hkpos
  have hτk : ((ε * s) / waveNumber k) * waveNumber k = ε * s := div_mul_cancel₀ _ hkpos.ne'
  have hlam : ((waveNumber k / s : ℝ) : ℂ) * u =
      ((1 + (ε : ℂ) * u) - 1) / (((ε * s) / waveNumber k : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne', Complex.ofReal_ne_zero.mpr hs.ne',
      Complex.ofReal_ne_zero.mpr hkpos.ne']
    ring
  rw [hlam]
  refine ⟨mem_pointSpectrum_of_smoothSigmaPos_eq_zero hτ (1 - ε) hk hre ?_, ?_⟩
  · rcases hsol with h | h
    · exact Or.inl (by
        rw [hτk, smoothSigmaShearPos_eq_pow_two_mul_secondSoundShearBlowup, h, mul_zero])
    · exact Or.inr (by
        rw [hτk, smoothSigmaDiffAcPos_eq_pow_four_mul_secondSoundBlowup, h, mul_zero])
  · rw [re_lam_of_w,
      show -(1 / ((ε * s) / waveNumber k)) = (-1) / ((ε * s) / waveNumber k) by ring]
    exact div_lt_div_of_pos_right (by linarith) hτ

private lemma eventually_one_add_mul_re_pos (ψ : ℝ → ℂ) (hψ : ContinuousAt ψ 0) :
    ∀ᶠ (ε : ℝ) in 𝓝 (0 : ℝ), 0 < (1 + (ε : ℂ) * ψ ε).re := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (1 + (ε : ℂ) * ψ ε).re) 0 := by
    fun_prop
  exact hc.eventually (lt_mem_nhds (show (0 : ℝ) < (1 + ((0 : ℝ) : ℂ) * ψ 0).re by simp))

private lemma eventually_ne_at_zero {ψ₁ ψ₂ : ℝ → ℂ} {a b : ℂ} (h1 : ContinuousAt ψ₁ 0)
    (h2 : ContinuousAt ψ₂ 0) (ha : ψ₁ 0 = a) (hb : ψ₂ 0 = b) (hab : a ≠ b) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ψ₁ ε ≠ ψ₂ ε := by
  have hsub : ContinuousAt (fun ε : ℝ ↦ ψ₁ ε - ψ₂ ε) 0 := h1.sub h2
  filter_upwards [hsub.eventually (isOpen_ne.mem_nhds (by
    change ψ₁ 0 - ψ₂ 0 ≠ 0; rw [ha, hb]; exact sub_ne_zero.mpr hab))] with ε hε
  exact sub_ne_zero.mp hε

private lemma eventually_im_pos_at_zero {ψ : ℝ → ℂ} {u₀ : ℂ} (hψ : ContinuousAt ψ 0)
    (h0 : ψ 0 = u₀) (him : 0 < u₀.im) : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (ψ ε).im :=
  (Complex.continuous_im.continuousAt.comp hψ).eventually (lt_mem_nhds (by
    change 0 < (ψ 0).im; rw [h0]; exact him))

private lemma nodup_modes2 {a b c d : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hab : a ≠ b)
    (hc : 0 < c.im) (hd : 0 < d.im) (hcd : c ≠ d) :
    ([a, b, c, conj c, d, conj d] : List ℂ).Nodup := by
  have hne : ∀ {z w : ℂ}, z.im ≠ w.im → z ≠ w := fun h heq ↦ h (congrArg Complex.im heq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨hab, hne (by linarith), hne (by simp [ha]; linarith), hne (by linarith),
      hne (by simp [ha]; linarith)⟩,
    ⟨hne (by linarith), hne (by simp [hb]; linarith), hne (by linarith),
      hne (by simp [hb]; linarith)⟩,
    ⟨hne (by simp; linarith), hcd, hne (by simp; linarith)⟩,
    ⟨hne (by simp; linarith), fun h ↦ hcd (star_injective h)⟩,
    hne (by simp; linarith)⟩

private lemma nodup_modes1 {a b c d e : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hc : c.im = 0)
    (hd : d.im = 0) (he : 0 < e.im)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ([a, b, c, d, e, conj e] : List ℂ).Nodup := by
  have hne : ∀ {z w : ℂ}, z.im ≠ w.im → z ≠ w := fun h heq ↦ h (congrArg Complex.im heq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨hab, hac, had, hne (by linarith), hne (by simp [ha]; linarith)⟩,
    ⟨hbc, hbd, hne (by linarith), hne (by simp [hb]; linarith)⟩,
    ⟨hcd, hne (by linarith), hne (by simp [hc]; linarith)⟩,
    ⟨hne (by linarith), hne (by simp [hd]; linarith)⟩,
    hne (by simp; linarith)⟩

/-- **Second-Sound ($\mathrm{Modes}_2$) Theorem**: for sufficiently small $\mathrm{Pr} = \varepsilon
= 1 - r > 0$, every nonzero $\mathbf{k}$ with $\tau = \varepsilon / |\mathbf{k}|$ admits six
pairwise distinct eigenvalues of `shakhovModeOp τ (1 - ε) k` strictly above $-1/\tau$: two real
shear modes and two distinct complex-conjugate pairs of acoustic modes. -/
theorem exists_second_sound_modes2_for_small_prandtl :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ k : WaveVec, k ≠ 0 →
      let r := 1 - ε
      let τ := ε / waveNumber k
      ∃ lamSh1 lamSh2 lamAc1 lamAc2 : ℂ,
        lamSh1.im = 0 ∧ lamSh2.im = 0 ∧ lamSh1 ≠ lamSh2 ∧
        0 < lamAc1.im ∧ 0 < lamAc2.im ∧ lamAc1 ≠ lamAc2 ∧
        ([lamSh1, lamSh2, lamAc1, conj lamAc1, lamAc2, conj lamAc2] : List ℂ).Nodup ∧
        ∀ lam ∈ ([lamSh1, lamSh2, lamAc1, conj lamAc1, lamAc2, conj lamAc2] : List ℂ),
          lam ∈ (shakhovModeOp τ r k).pointSpectrum ∧ -(1 / τ) < lam.re := by
  obtain ⟨u₁, u₂, hu₁_im, hu₂_im, hu₁₂, hu₁_rt, hu₁_dr, hu₂_rt, hu₂_dr⟩ :=
    exists_roots_secondSoundLimitPoly_s_one
  obtain ⟨ψA1, hcA1, h0A1, hsA1, _⟩ :=
    exists_secondSoundBlowup_branch hu₁_rt (by simpa using hu₁_dr)
  obtain ⟨ψA2, hcA2, h0A2, hsA2, _⟩ :=
    exists_secondSoundBlowup_branch hu₂_rt (by simpa using hu₂_dr)
  obtain ⟨ψS1, ψS2, hcS1, h0S1, hsS1, hcS2, h0S2, hsS2⟩ :=
    exists_secondSoundShearBlowup_branches 1
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      secondSoundShearBlowup 1 ε (ψS1 ε) = 0 ∧ (ψS1 ε).im = 0 ∧
      secondSoundShearBlowup 1 ε (ψS2 ε) = 0 ∧ (ψS2 ε).im = 0 ∧ ψS1 ε ≠ ψS2 ε ∧
      secondSoundBlowup 1 ε (ψA1 ε) = 0 ∧ 0 < (ψA1 ε).im ∧
      secondSoundBlowup 1 ε (ψA2 ε) = 0 ∧ 0 < (ψA2 ε).im ∧ ψA1 ε ≠ ψA2 ε ∧
      0 < (1 + (ε : ℂ) * ψS1 ε).re ∧ 0 < (1 + (ε : ℂ) * ψS2 ε).re ∧
      0 < (1 + (ε : ℂ) * ψA1 ε).re ∧ 0 < (1 + (ε : ℂ) * ψA2 ε).re := by
    filter_upwards [hsS1, hsS2, eventually_ne_at_zero hcS1 hcS2 h0S1 h0S2 (by norm_num), hsA1,
      eventually_im_pos_at_zero hcA1 h0A1 hu₁_im, hsA2, eventually_im_pos_at_zero hcA2 h0A2 hu₂_im,
      eventually_ne_at_zero hcA1 hcA2 h0A1 h0A2 hu₁₂,
      eventually_one_add_mul_re_pos ψS1 hcS1, eventually_one_add_mul_re_pos ψS2 hcS2,
      eventually_one_add_mul_re_pos ψA1 hcA1, eventually_one_add_mul_re_pos ψA2 hcA2]
      with ε a1 a2 a3 a4 a5 a6 a7 a8 r1 r2 r3 r4
    exact ⟨a1.1, a1.2, a2.1, a2.2, a3, a4, a5, a6, a7, a8, r1, r2, r3, r4⟩
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨ε₀, hε₀, hprop⟩
  refine ⟨ε₀, hε₀, fun ε hε k hk ↦ ?_⟩
  obtain ⟨hS1, hS1i, hS2, hS2i, hS12, hA1, hA1i, hA2, hA2i, hA12, hR1, hR2, hR3, hR4⟩ :=
    hprop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)
  have hkpos : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  have hkC : (waveNumber k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  let sc : ℂ := (waveNumber k : ℝ)
  have h1i : (sc * ψS1 ε).im = 0 := by simp [sc, hS1i]
  have h2i : (sc * ψS2 ε).im = 0 := by simp [sc, hS2i]
  have h12 : sc * ψS1 ε ≠ sc * ψS2 ε := fun h ↦ hS12 (mul_left_cancel₀ hkC h)
  have h3i : 0 < (sc * ψA1 ε).im := by simpa [sc] using mul_pos hkpos hA1i
  have h4i : 0 < (sc * ψA2 ε).im := by simpa [sc] using mul_pos hkpos hA2i
  have h34 : sc * ψA1 ε ≠ sc * ψA2 ε := fun h ↦ hA12 (mul_left_cancel₀ hkC h)
  refine ⟨sc * ψS1 ε, sc * ψS2 ε, sc * ψA1 ε, sc * ψA2 ε, h1i, h2i, h12, h3i, h4i, h34,
    nodup_modes2 h1i h2i h12 h3i h4i h34, fun lam hmem ↦ ?_⟩
  have hspec : ∀ {u : ℂ}, 0 < (1 + (ε : ℂ) * u).re →
      (secondSoundShearBlowup 1 ε u = 0 ∨ secondSoundBlowup 1 ε u = 0) →
      sc * u ∈ (shakhovModeOp (ε / waveNumber k) (1 - ε) k).pointSpectrum ∧
        -(1 / (ε / waveNumber k)) < (sc * u).re := fun hre hsol ↦ by
    simpa [sc, mul_one, div_one] using mem_pointSpectrum_of_blowup hε.1 hk zero_lt_one hre hsol
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hspec hR1 (Or.inl hS1)
  · exact hspec hR2 (Or.inl hS2)
  · exact hspec hR3 (Or.inr hA1)
  · rw [show conj (sc * ψA1 ε) = sc * conj (ψA1 ε) by simp [sc]]
    exact hspec (by simpa using hR3) (Or.inr (by rw [← conj_secondSoundBlowup, hA1, map_zero]))
  · exact hspec hR4 (Or.inr hA2)
  · rw [show conj (sc * ψA2 ε) = sc * conj (ψA2 ε) by simp [sc]]
    exact hspec (by simpa using hR4) (Or.inr (by rw [← conj_secondSoundBlowup, hA2, map_zero]))

private lemma waveNumber_five_smul (k : WaveVec) :
    waveNumber (fun i : Fin 3 ↦ (5 : ℤ) * k i) = 5 * waveNumber k := by
  rw [waveNumber_def, waveNumber_def,
    show ∑ i : Fin 3, (((5 : ℤ) * k i : ℤ) : ℝ) ^ 2 = 5 ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **$\mathrm{Modes}_1 \to \mathrm{Modes}_2$ Regime Transition Theorem**: for sufficiently small
$\mathrm{Pr} = \varepsilon = 1 - r > 0$, fixed $\mathbf{k} \neq 0$, and
$\tau = (\varepsilon / 5) / |\mathbf{k}|$, `shakhovModeOp τ r k` exhibits six $\mathrm{Modes}_1$
eigenvalues (two real shear, two real diffusion, one acoustic conjugate pair), while at the higher
wave vector $5\mathbf{k}$, `shakhovModeOp τ r (5 • k)` exhibits six $\mathrm{Modes}_2$ second-sound
eigenvalues (two real shear, two distinct acoustic conjugate pairs), all above $-1/\tau$. -/
theorem exists_modes1_to_modes2_transition_for_small_prandtl :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ k : WaveVec, k ≠ 0 →
      let r := 1 - ε
      let τ := (ε / 5) / waveNumber k
      let kHigh : WaveVec := fun i ↦ 5 * k i
      (∃ sh1 sh2 diff1 diff2 ac : ℂ,
        sh1.im = 0 ∧ sh2.im = 0 ∧ diff1.im = 0 ∧ diff2.im = 0 ∧ 0 < ac.im ∧
        ([sh1, sh2, diff1, diff2, ac, conj ac] : List ℂ).Nodup ∧
        ∀ lam ∈ ([sh1, sh2, diff1, diff2, ac, conj ac] : List ℂ),
          lam ∈ (shakhovModeOp τ r k).pointSpectrum ∧ -(1 / τ) < lam.re) ∧
      (∃ sh1 sh2 ac1 ac2 : ℂ,
        sh1.im = 0 ∧ sh2.im = 0 ∧ 0 < ac1.im ∧ 0 < ac2.im ∧ ac1 ≠ ac2 ∧
        ([sh1, sh2, ac1, conj ac1, ac2, conj ac2] : List ℂ).Nodup ∧
        ∀ lam ∈ ([sh1, sh2, ac1, conj ac1, ac2, conj ac2] : List ℂ),
          lam ∈ (shakhovModeOp τ r kHigh).pointSpectrum ∧ -(1 / τ) < lam.re) := by
  obtain ⟨ε₂, hε₂, hmodes2⟩ := exists_second_sound_modes2_for_small_prandtl
  obtain ⟨x₁, x₂, uAc, hx₁_gt, hx₁_lt, hx₂_gt, hx₂_lt, huAc_im,
    hx₁_rt, hx₁_dr, hx₂_rt, hx₂_dr, huAc_rt, huAc_dr, _⟩ :=
    exists_roots_secondSoundLimitPoly_s_one_fifth
  obtain ⟨ψD1, hcD1, h0D1, hsD1, himD1⟩ := exists_secondSoundBlowup_branch hx₁_rt hx₁_dr
  obtain ⟨ψD2, hcD2, h0D2, hsD2, himD2⟩ := exists_secondSoundBlowup_branch hx₂_rt hx₂_dr
  obtain ⟨ψAc, hcAc, h0Ac, hsAc, _⟩ := exists_secondSoundBlowup_branch huAc_rt huAc_dr
  obtain ⟨ψS1, ψS2, hcS1, h0S1, hsS1, hcS2, h0S2, hsS2⟩ :=
    exists_secondSoundShearBlowup_branches (1 / 5)
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      secondSoundShearBlowup (1 / 5) ε (ψS1 ε) = 0 ∧ (ψS1 ε).im = 0 ∧
      secondSoundShearBlowup (1 / 5) ε (ψS2 ε) = 0 ∧ (ψS2 ε).im = 0 ∧
      secondSoundBlowup (1 / 5) ε (ψD1 ε) = 0 ∧ (ψD1 ε).im = 0 ∧
      secondSoundBlowup (1 / 5) ε (ψD2 ε) = 0 ∧ (ψD2 ε).im = 0 ∧
      secondSoundBlowup (1 / 5) ε (ψAc ε) = 0 ∧ 0 < (ψAc ε).im ∧
      ψS1 ε ≠ ψS2 ε ∧ ψS1 ε ≠ ψD1 ε ∧ ψS1 ε ≠ ψD2 ε ∧
      ψS2 ε ≠ ψD1 ε ∧ ψS2 ε ≠ ψD2 ε ∧ ψD1 ε ≠ ψD2 ε ∧
      0 < (1 + (ε : ℂ) * ψS1 ε).re ∧ 0 < (1 + (ε : ℂ) * ψS2 ε).re ∧
      0 < (1 + (ε : ℂ) * ψD1 ε).re ∧ 0 < (1 + (ε : ℂ) * ψD2 ε).re ∧
      0 < (1 + (ε : ℂ) * ψAc ε).re := by
    filter_upwards [hsS1, hsS2, hsD1, himD1 (by simp), hsD2, himD2 (by simp), hsAc,
      eventually_im_pos_at_zero hcAc h0Ac huAc_im,
      eventually_ne_at_zero hcS1 hcS2 h0S1 h0S2 (by norm_num),
      eventually_ne_at_zero hcS1 hcD1 h0S1 h0D1 (by exact_mod_cast (by linarith : (0 : ℝ) ≠ x₁)),
      eventually_ne_at_zero hcS1 hcD2 h0S1 h0D2 (by exact_mod_cast (by linarith : (0 : ℝ) ≠ x₂)),
      eventually_ne_at_zero hcS2 hcD1 h0S2 h0D1 (by exact_mod_cast (by linarith : (-1 : ℝ) ≠ x₁)),
      eventually_ne_at_zero hcS2 hcD2 h0S2 h0D2 (by exact_mod_cast (by linarith : (-1 : ℝ) ≠ x₂)),
      eventually_ne_at_zero hcD1 hcD2 h0D1 h0D2 (by exact_mod_cast (by linarith : x₁ ≠ x₂)),
      eventually_one_add_mul_re_pos ψS1 hcS1, eventually_one_add_mul_re_pos ψS2 hcS2,
      eventually_one_add_mul_re_pos ψD1 hcD1, eventually_one_add_mul_re_pos ψD2 hcD2,
      eventually_one_add_mul_re_pos ψAc hcAc]
      with ε a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5
    exact ⟨a1.1, a1.2, a2.1, a2.2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6,
      c1, c2, c3, c4, c5⟩
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨ε₁, hε₁, hprop⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε k hk ↦ ?_⟩
  have hε1 : ε < ε₁ := hε.2.trans_le (min_le_left _ _)
  have hε2 : ε < ε₂ := hε.2.trans_le (min_le_right _ _)
  obtain ⟨hS1, hS1i, hS2, hS2i, hD1, hD1i, hD2, hD2i, hAc, hAci,
    n12, n13, n14, n23, n24, n34, r1, r2, r3, r4, r5⟩ :=
    hprop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε1)
  have hkpos : 0 < waveNumber k := (waveNumber_pos_iff k).mpr hk
  have hspos : (0 : ℝ) < 1 / 5 := by norm_num
  let sc : ℝ := waveNumber k / (1 / 5)
  have hscC : (sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hkpos hspos).ne'
  refine ⟨?_, ?_⟩
  · have h1i : ((sc : ℂ) * ψS1 ε).im = 0 := by simp [hS1i]
    have h2i : ((sc : ℂ) * ψS2 ε).im = 0 := by simp [hS2i]
    have h3i : ((sc : ℂ) * ψD1 ε).im = 0 := by simp [hD1i]
    have h4i : ((sc : ℂ) * ψD2 ε).im = 0 := by simp [hD2i]
    have h5i : 0 < ((sc : ℂ) * ψAc ε).im := by simpa [sc] using mul_pos (div_pos hkpos hspos) hAci
    have mne : ∀ {u v : ℂ}, u ≠ v → (sc : ℂ) * u ≠ (sc : ℂ) * v := fun huv h ↦
      huv (mul_left_cancel₀ hscC h)
    have hspec : ∀ {u : ℂ}, 0 < (1 + (ε : ℂ) * u).re →
        (secondSoundShearBlowup (1 / 5) ε u = 0 ∨ secondSoundBlowup (1 / 5) ε u = 0) →
        (sc : ℂ) * u ∈ (shakhovModeOp ((ε / 5) / waveNumber k) (1 - ε) k).pointSpectrum ∧
          -(1 / ((ε / 5) / waveNumber k)) < ((sc : ℂ) * u).re := fun hre hsol ↦ by
      have htau : (ε * (1 / 5)) / waveNumber k = (ε / 5) / waveNumber k := by ring
      rw [← htau]
      exact mem_pointSpectrum_of_blowup hε.1 hk hspos hre hsol
    refine ⟨(sc : ℂ) * ψS1 ε, (sc : ℂ) * ψS2 ε, (sc : ℂ) * ψD1 ε, (sc : ℂ) * ψD2 ε,
      (sc : ℂ) * ψAc ε, h1i, h2i, h3i, h4i, h5i,
      nodup_modes1 h1i h2i h3i h4i h5i (mne n12) (mne n13) (mne n14) (mne n23) (mne n24) (mne n34),
      fun lam hmem ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hspec r1 (Or.inl hS1)
    · exact hspec r2 (Or.inl hS2)
    · exact hspec r3 (Or.inr hD1)
    · exact hspec r4 (Or.inr hD2)
    · exact hspec r5 (Or.inr hAc)
    · rw [show conj ((sc : ℂ) * ψAc ε) = (sc : ℂ) * conj (ψAc ε) by simp]
      exact hspec (by simpa using r5) (Or.inr (by rw [← conj_secondSoundBlowup, hAc, map_zero]))
  · let kHigh : WaveVec := fun i ↦ 5 * k i
    have hkHigh_ne : kHigh ≠ 0 := fun h ↦ hk (funext fun i ↦ by
      have hi : (5 : ℤ) * k i = 0 := congr_fun h i
      exact (mul_eq_zero.mp hi).resolve_left (by norm_num))
    have htau2 : ε / waveNumber kHigh = (ε / 5) / waveNumber k := by
      dsimp only [kHigh]; rw [waveNumber_five_smul]; ring
    obtain ⟨sh1, sh2, ac1, ac2, h1, h2, _, h4, h5, h6, hnd, hmem⟩ :=
      hmodes2 ε ⟨hε.1, hε2⟩ kHigh hkHigh_ne
    rw [htau2] at hmem
    exact ⟨sh1, sh2, ac1, ac2, h1, h2, h4, h5, h6, hnd, hmem⟩

end Papers.arxiv_2305_06612

end
