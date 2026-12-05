module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, "Non-Separable
   Covariance Kernels for Spatiotemporal Gaussian Processes Based on a Hybrid Spectral Method
   and the Harmonic Oscillator", arXiv:2302.09580, https://arxiv.org/abs/2302.09580, DOI:
   https://doi.org/10.1109/tit.2023.3321215. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09580.LinearDefs
public import Papers.arxiv_2302_09580.TemporalLDHOInversion
public import PaperLib.Analysis.Fourier.BesselHankel.ComplexIntegrals

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Linear-Dispersion LDHO and Ornstein–Uhlenbeck Spatiotemporal Covariance Kernels

Formalization of Section VII and Supplements S3–S4 of Hristopulos (`arXiv:2302.09580`),
proved under standard Lean axioms:

1. **Linear-dispersion LDHO spectral admissibility and temporal Fourier modes**:
   non-negativity, strict positivity, continuity, `L¹(ℝ^d × ℝ)` Bochner admissibility, Hankel
   exponential integral (`lemma:Jnu-integral-ok`), and exact temporal Fourier mode formulas across
   underdamped, overdamped, and critically damped regimes.
2. **Closed-form linear-dispersion LDHO kernels and marginals**:
   exact space-time Fourier inversion onto `ldhoLinUnder` (together with its `(ldhoLinGre,
   ldhoLinGim)` decomposition and `O(r^{-(d+1)})` spatial decay), `ldhoLinOver`, and
   `ldhoLinCrit` (including `-∂ C₁ / ∂ a_Re = C₂` and the critical-damping limit `ω̃_d → 0⁺`),
   together with admissibility (`IsCovarianceKernel`) and strict positive definiteness
   (`IsPosDefinite`).
3. **Ornstein–Uhlenbeck temporal and spatiotemporal kernels**:
   exact Fourier transform/inversion for `ouTemporalKernel`, its Matérn `ν = 1 / 2` identity,
   space-time Fourier inversions, marginal kernels, admissibility, and strict positive
   definiteness for `ouQuadKernel` and `ouLinKernel`.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  - Section VII.A and
    Supplement S3.
  - Section VII.B
    and Supplement S4.

## Formalization Notes

All inversions and closed-form identities in this module establish the Fourier-exact kernels
`ldhoLinUnder`, `ldhoLinOver`, and `ldhoLinCrit`; see `Papers/arxiv_2302_09580/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform InnerProductSpace Real

/-! ### 1. Linear-Dispersion Spectral Admissibility and Temporal Fourier Modes -/

/-- Identification of the radial linear-dispersion spectral density `ldhoLinSpectralRadial` with
`ldhoDispersedSpectral` evaluated on `linDispersionA` and `linDispersionB`. -/
theorem ldhoLinSpectralRadial_eq_dispersed (d : ℕ) (σ₀ ω₀ τc ξ ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω =
      ldhoDispersedSpectral d σ₀ ω₀ τc (fun x ↦ linDispersionA ξ ε ‖x‖)
        (fun x ↦ linDispersionB ξ ‖x‖) k ω := by
  rw [ldhoLinSpectralRadial_apply, ldhoDispersedSpectral_apply, linDispersionA_apply,
    linDispersionB_apply]; ring

/-- Reparameterization of `ldhoLinSpectralRadial` as `ldhoSpectral` with dispersed parameters
`σ(k) = σ₀ √(A(k))`, `ω₀(k) = ω₀ B(k)`, and `τ_c(k) = τ_c / B(k)`. -/
theorem ldhoLinSpectralRadial_eq_ldhoSpectral {ξ k : ℝ} (hξ : 0 ≤ ξ) (hk : 0 ≤ k)
    (σ₀ ω₀ τc ε ω : ℝ) :
    ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω =
      ldhoSpectral (σ₀ * √(linDispersionA ξ ε k)) (ω₀ * linDispersionB ξ k)
        (τc / linDispersionB ξ k) ω := by
  have hA : 0 ≤ linDispersionA ξ ε k := by
    rw [linDispersionA_apply]; exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
  rw [ldhoLinSpectralRadial_apply, ldhoSpectral_apply, mul_pow, Real.sq_sqrt hA,
    linDispersionA_apply, linDispersionB_apply, div_pow, mul_pow]; ring

/-- Non-negativity of `ldhoLinSpectralRadial` for `0 ≤ ξ` and `0 ≤ k`. -/
theorem ldhoLinSpectralRadial_nonneg {ξ k : ℝ} (hξ : 0 ≤ ξ) (hk : 0 ≤ k)
    (σ₀ ω₀ τc ε ω : ℝ) :
    0 ≤ ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω := by
  rw [ldhoLinSpectralRadial_apply]; have hB : 0 ≤ 1 + ξ * k := by nlinarith
  positivity

/-- Strict positivity of `ldhoLinSpectralRadial` for `σ₀ ≠ 0`, `0 < ω₀`, `0 < τ_c`, `0 ≤ ξ`,
and `0 ≤ k`. -/
theorem ldhoLinSpectralRadial_pos {σ₀ ω₀ τc ξ k : ℝ} (hσ₀ : σ₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hk : 0 ≤ k) (ε ω : ℝ) :
    0 < ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω := by
  rw [ldhoLinSpectralRadial_eq_ldhoSpectral hξ hk]
  have hB : 0 < linDispersionB ξ k := by rw [linDispersionB_apply]; nlinarith
  have hA : 0 < linDispersionA ξ ε k := by rw [linDispersionA_apply]; positivity
  exact ldhoSpectral_pos (mul_ne_zero hσ₀ (Real.sqrt_pos.mpr hA).ne')
    (mul_pos hω₀ hB) (div_pos hτc hB) ω

/-- Even symmetry of `ldhoLinSpectralRadial` in frequency `ω`. -/
theorem ldhoLinSpectralRadial_even (σ₀ ω₀ τc ξ ε k ω : ℝ) :
    ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k (-ω) = ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω := by
  simp [ldhoLinSpectralRadial_apply]

/-- Continuity of `(k, ω) ↦ ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω` on `ℝ^d × ℝ` for
`0 < ω₀`, `0 < τ_c`, and `0 ≤ ξ`. -/
theorem continuous_ldhoLinSpectralRadial (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hξ : 0 ≤ ξ) (ε : ℝ) :
    Continuous (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) ↦
      ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω) := by
  let B : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ 1 + ξ * ‖p.1‖
  have hB_cont : Continuous B := by fun_prop
  have hB_pos (p : EuclideanSpace ℝ (Fin d) × ℝ) : 0 < B p := by
    dsimp [B]; nlinarith [norm_nonneg p.1]
  have heq : (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) ↦
      ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω) = fun p ↦
        σ₀ ^ 2 * B p * Real.exp (-ε * ‖p.1‖) /
          (p.2 ^ 2 + (p.2 ^ 2 - ω₀ ^ 2 * B p ^ 2) ^ 2 * (τc ^ 2 / B p ^ 2)) :=
    funext fun p ↦ ldhoLinSpectralRadial_apply σ₀ ω₀ τc ξ ε ‖p.1‖ p.2
  have hden_pos (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      0 < p.2 ^ 2 + (p.2 ^ 2 - ω₀ ^ 2 * B p ^ 2) ^ 2 * (τc ^ 2 / B p ^ 2) := by
    have := hB_pos p
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, zero_pow two_ne_zero, zero_add, zero_sub, neg_sq]; positivity
    · have : 0 < p.2 ^ 2 := sq_pos_of_ne_zero hp2
      have : 0 ≤ (p.2 ^ 2 - ω₀ ^ 2 * B p ^ 2) ^ 2 * (τc ^ 2 / B p ^ 2) := by positivity
      linarith
  rw [heq]
  refine Continuous.div (by fun_prop)
    ((continuous_snd.pow 2).add ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (p.2 ^ 2 - ω₀ ^ 2 * B p ^ 2) ^ 2).mul
      (continuous_const.div (hB_cont.pow 2) fun p ↦ (pow_pos (hB_pos p) 2).ne')))
    fun p ↦ (hden_pos p).ne'

/-- Complex exponential Hankel integral (`lemma:Jnu-integral-ok` in Supplement S3):
for `-1 < ν.re`, `0 < a.re`, and `0 < r`,
`∫ k in Ioi 0, k^{ν+1} J_ν(r k) exp(-a k) = 2 a (2 r)^ν / (a² + r²)^{ν+3/2} * (Γ(ν+3/2) / √π)`. -/
theorem hankel_integral_exp_neg_mul {ν a : ℂ} {r : ℝ} (hν : -1 < ν.re) (ha : 0 < a.re)
    (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * Complex.besselJ ν (r * k) *
        Complex.exp (-a * (k : ℂ)) =
      2 * a * (2 * (r : ℂ)) ^ ν / (a ^ 2 + (r : ℂ) ^ 2) ^ (ν + 3 / 2) *
        (Complex.Gamma (ν + 3 / 2) / Real.sqrt Real.pi) :=
  Complex.integral_cpow_mul_besselJ_mul_cexp_neg_mul hν ha hr

private lemma ldhoLin_hspec {ξ : ℝ} (hξ : 0 ≤ ξ) {k : ℝ} (hk : 0 ≤ k) (σ₀ ω₀ τc ε : ℝ) :
    (fun ω : ℝ ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω : ℂ)) =
      fun ω : ℝ ↦ (ldhoSpectral (σ₀ * √(linDispersionA ξ ε k))
        (ω₀ * linDispersionB ξ k) (τc / linDispersionB ξ k) ω : ℂ) :=
  funext fun _ ↦ congrArg Complex.ofReal (ldhoLinSpectralRadial_eq_ldhoSpectral hξ hk _ _ _ _ _)

private lemma ldhoLin_hamp {σ₀ ω₀ τc ξ ε k : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hξ : 0 ≤ ξ)
    (hk : 0 ≤ k) :
    (σ₀ * √(linDispersionA ξ ε k)) ^ 2 /
        (2 * (ω₀ * linDispersionB ξ k) ^ 2 * (τc / linDispersionB ξ k)) =
      ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * k) := by
  have hB : 0 < 1 + ξ * k := by nlinarith
  have hA : 0 ≤ linDispersionA ξ ε k := by
    rw [linDispersionA_apply]; exact mul_nonneg (Real.exp_pos _).le hB.le
  rw [mul_pow, Real.sq_sqrt hA, ldhoC0_apply, linDispersionA_apply, linDispersionB_apply]
  field_simp [hω₀.ne', hτc.ne', hB.ne']

/-- Temporal Fourier mode of `ldhoLinSpectralRadial` in the underdamped regime
(`1 / 2 < ω₀ * τ_c`). -/
theorem temporalFourierMode_ldhoLinSpectral_under (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ : ℝ}
    (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) (hξ : 0 ≤ ξ) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode
        (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ =
      ((ldhoC0 σ₀ ω₀ τc * Real.exp (-ldhoLinARe τc ξ ε τ * ‖k‖ - |τ| / (2 * τc)) *
          (Real.cos (ldhoOmegaD ω₀ τc * |τ| + ldhoLinAIm (ldhoOmegaD ω₀ τc) ξ τ * ‖k‖) +
            Real.sin (ldhoOmegaD ω₀ τc * |τ| + ldhoLinAIm (ldhoOmegaD ω₀ τc) ξ τ * ‖k‖) /
              (2 * ldhoOmegaD ω₀ τc * τc)) : ℝ) : ℂ) := by
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  let B_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ linDispersionB ξ ‖x‖
  set B : ℝ := B_fn k
  have hB : 0 < B := by dsimp [B, B_fn]; rw [linDispersionB_apply]; nlinarith
  rw [temporalFourierMode_apply, ldhoLin_hspec hξ hk, fourierPhysInv_ldhoSpectral_under _
    (div_pos hτc hB) (by rw [ldho_dispersion_regime_product (B := B_fn) ω₀ τc hB]; exact h) τ]
  congr 1
  rw [ldhoTemporalUnder_apply, ldhoOmegaD_dispersed (B := B_fn) ω₀ hτc hB,
    ldhoLin_hamp hω₀ hτc hξ hk]
  set ωd := ldhoOmegaD ω₀ τc
  rw [show Real.cos (ωd * B * τ) = Real.cos (ωd * |τ| + ldhoLinAIm ωd ξ τ * ‖k‖) from by
      rw [← Real.cos_abs (ωd * B * τ), abs_mul, abs_mul,
        abs_of_nonneg (ldhoOmegaD_pos_of_underdamped hτc h).le, abs_of_pos hB, ldhoLinAIm_def]
      dsimp [B, B_fn]; rw [linDispersionB_apply]; congr 1; ring,
    show Real.sin (ωd * B * |τ|) = Real.sin (ωd * |τ| + ldhoLinAIm ωd ξ τ * ‖k‖) from by
      rw [ldhoLinAIm_def]; dsimp [B, B_fn]; rw [linDispersionB_apply]; congr 1; ring,
    show 2 * (ωd * B) * (τc / B) = 2 * ωd * τc by field_simp [hB.ne'],
    mul_assoc (ldhoC0 _ _ _), mul_comm (Real.exp (-ε * ‖k‖)),
    show Real.exp (-|τ| / (2 * (τc / B))) * Real.exp (-ε * ‖k‖) =
        Real.exp (-ldhoLinARe τc ξ ε τ * ‖k‖ - |τ| / (2 * τc)) from by
      rw [← Real.exp_add]; congr 1
      dsimp [B, B_fn]; rw [linDispersionB_apply, ldhoLinARe_def]; field_simp [hτc.ne']; ring]

/-- Temporal Fourier mode of `ldhoLinSpectralRadial` in the overdamped regime
(`0 < ω₀`, `0 < τ_c`, `ω₀ * τ_c < 1 / 2`). -/
theorem temporalFourierMode_ldhoLinSpectral_over (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (hξ : 0 ≤ ξ) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode
        (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ =
      (((ldhoC0 σ₀ ω₀ τc / (4 * ldhoOmegaD ω₀ τc * τc)) *
          (ldhoBetaFast τc (ldhoOmegaD ω₀ τc) *
              Real.exp (-ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
              Real.exp (-(ξ * ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc) + ε) * ‖k‖) -
            ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) *
              Real.exp (-ldhoBetaFast τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
              Real.exp (-(ξ * ldhoBetaFast τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc) + ε) * ‖k‖)) :
          ℝ) : ℂ) := by
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  let B_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ linDispersionB ξ ‖x‖
  set B : ℝ := B_fn k
  have hB : 0 < B := by dsimp [B, B_fn]; rw [linDispersionB_apply]; nlinarith
  rw [temporalFourierMode_apply, ldhoLin_hspec hξ hk, fourierPhysInv_ldhoSpectral_over _
    (mul_pos hω₀ hB) (div_pos hτc hB)
    (by rw [ldho_dispersion_regime_product (B := B_fn) ω₀ τc hB]; exact h) τ]
  congr 1
  set ωd := ldhoOmegaD ω₀ τc
  set βs := ldhoBetaSlow τc ωd
  set βf := ldhoBetaFast τc ωd
  have hωd_disp := ldhoOmegaD_dispersed (B := B_fn) ω₀ hτc hB
  have hωd_pos : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hβs_eq : βs = 1 - 2 * τc * ωd := ldhoBetaSlow_apply τc ωd
  have hβf_eq : βf = 1 + 2 * τc * ωd := ldhoBetaFast_apply τc ωd
  have hβs_ne : βs ≠ 0 := by rw [hβs_eq]; linarith
  have hβf_ne : βf ≠ 0 := by rw [hβf_eq]; linarith [mul_pos hτc hωd_pos]
  have hτs_k : ldhoTauSlow (ω₀ * B) (τc / B) = 2 * τc / (B * βs) := by
    rw [ldhoTauSlow_apply, hωd_disp, show 2 * (τc / B) * (ωd * B) = 2 * τc * ωd by
      field_simp [hB.ne'], ← hβs_eq]; field_simp [hB.ne', hβs_ne]
  have hτf_k : ldhoTauFast (ω₀ * B) (τc / B) = 2 * τc / (B * βf) := by
    rw [ldhoTauFast_apply, hωd_disp, show 2 * (τc / B) * (ωd * B) = 2 * τc * ωd by
      field_simp [hB.ne'], ← hβf_eq]; field_simp [hB.ne', hβf_ne]
  have hamp : (σ₀ * √(linDispersionA ξ ε ‖k‖)) ^ 2 / (4 * (ω₀ * B) ^ 2 * (τc / B)) =
      (ldhoC0 σ₀ ω₀ τc / 2) * Real.exp (-ε * ‖k‖) := by
    rw [show 4 * (ω₀ * B) ^ 2 * (τc / B) = (2 * (ω₀ * B) ^ 2 * (τc / B)) * 2 by ring, ← div_div]
    dsimp only [B, B_fn]; rw [ldhoLin_hamp (σ₀ := σ₀) (ε := ε) hω₀ hτc hξ hk]; ring
  have hexp (β : ℝ) : Real.exp (-|τ| / (2 * τc / (B * β))) * Real.exp (-ε * ‖k‖) =
      Real.exp (-β * |τ| / (2 * τc)) * Real.exp (-(ξ * β * |τ| / (2 * τc) + ε) * ‖k‖) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    dsimp [B, B_fn]; rw [linDispersionB_apply]; field_simp [hτc.ne']; ring
  rw [ldhoTemporalOver_def]; dsimp only
  rw [hamp, hωd_disp, hτf_k, hτs_k,
    show ldhoC0 σ₀ ω₀ τc / 2 * Real.exp (-ε * ‖k‖) *
        (Real.exp (-|τ| / (2 * τc / (B * βs))) / (ωd * B * (2 * τc / (B * βf))) -
          Real.exp (-|τ| / (2 * τc / (B * βf))) / (ωd * B * (2 * τc / (B * βs)))) =
      ldhoC0 σ₀ ω₀ τc / (4 * ωd * τc) *
        (βf * (Real.exp (-|τ| / (2 * τc / (B * βs))) * Real.exp (-ε * ‖k‖)) -
          βs * (Real.exp (-|τ| / (2 * τc / (B * βf))) * Real.exp (-ε * ‖k‖))) by
      field_simp [hB.ne', hωd_pos.ne', hτc.ne', hβs_ne, hβf_ne]; ring,
    hexp βs, hexp βf]
  ring

/-- Temporal Fourier mode of `ldhoLinSpectralRadial` at critical damping (`ω₀ * τ_c = 1 / 2`). -/
theorem temporalFourierMode_ldhoLinSpectral_crit (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ : ℝ}
    (hτc : 0 < τc) (h : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode
        (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ =
      ((ldhoC0 σ₀ ω₀ τc * Real.exp (-|τ| / (2 * τc)) *
          ((1 + |τ| / (2 * τc)) * Real.exp (-ldhoLinARe τc ξ ε τ * ‖k‖) +
            (ξ * |τ| / (2 * τc)) * (‖k‖ * Real.exp (-ldhoLinARe τc ξ ε τ * ‖k‖))) : ℝ) : ℂ) := by
  have hk : 0 ≤ ‖k‖ := norm_nonneg k
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  let B_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ linDispersionB ξ ‖x‖
  set B : ℝ := B_fn k
  have hB : 0 < B := by dsimp [B, B_fn]; rw [linDispersionB_apply]; nlinarith
  rw [temporalFourierMode_apply, ldhoLin_hspec hξ hk, fourierPhysInv_ldhoSpectral_crit _
    (div_pos hτc hB) (by rw [ldho_dispersion_regime_product (B := B_fn) ω₀ τc hB]; exact h) τ]
  congr 1
  rw [ldhoTemporalCrit_apply, ldhoLin_hamp (σ₀ := σ₀) (ε := ε) hω₀ hτc hξ hk,
    show 1 + |τ| / (2 * (τc / B)) = (1 + |τ| / (2 * τc)) + (ξ * |τ| / (2 * τc)) * ‖k‖ from by
      dsimp [B, B_fn]; rw [linDispersionB_apply]; field_simp [hτc.ne']; ring,
    mul_assoc (ldhoC0 _ _ _), show Real.exp (-ε * ‖k‖) * Real.exp (-|τ| / (2 * (τc / B))) =
        Real.exp (-|τ| / (2 * τc)) * Real.exp (-ldhoLinARe τc ξ ε τ * ‖k‖) from by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp [B, B_fn]; rw [linDispersionB_apply, ldhoLinARe_def]; field_simp [hτc.ne']; ring]
  ring

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β * ‖k‖ ^ 2)) := by
  refine (MeasureTheory.integrable_cexp_neg_mul_norm_sq (E := EuclideanSpace ℝ (Fin d))
    (a := (β : ℂ)) hβ).re.congr (.of_forall fun k ↦ ?_)
  dsimp only [RCLike.re_to_complex]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.ofReal_re]

private lemma integrable_exp_neg_mul_norm {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-β * ‖k‖)) := by
  refine (MeasureTheory.integrable_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d))
    (a := (β : ℂ)) hβ).re.congr (.of_forall fun k ↦ ?_)
  dsimp only [RCLike.re_to_complex]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Space-time `L¹(ℝ^d × ℝ)` integrability of the linear-dispersion LDHO spectral density for
`0 < ω₀`, `0 < τ_c`, `0 ≤ ξ`, and `0 < ε`. -/
theorem integrable_ldhoLinSpectralRadial (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    Integrable (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) ↦
      ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω) := by
  have hcont := continuous_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ ε
  have hω_int (k : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω : ℝ ↦ ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω) := by
    have hB : 0 < linDispersionB ξ ‖k‖ := by
      rw [linDispersionB_apply]; nlinarith [norm_nonneg k]
    have heq : (fun ω : ℝ ↦ ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω) =
        ldhoSpectral (σ₀ * √(linDispersionA ξ ε ‖k‖))
          (ω₀ * linDispersionB ξ ‖k‖) (τc / linDispersionB ξ ‖k‖) :=
      funext (ldhoLinSpectralRadial_eq_ldhoSpectral hξ (norm_nonneg k) σ₀ ω₀ τc ε)
    exact heq ▸ integrable_ldhoSpectral _ (mul_pos hω₀ hB) (div_pos hτc hB)
  rw [integrable_uncurry_iff_integrable_temporalFourierMode_zero d hcont.measurable
    (fun k ω ↦ ldhoLinSpectralRadial_nonneg hξ (norm_nonneg k) σ₀ ω₀ τc ε ω) hω_int]
  have hmode0 : (fun k : EuclideanSpace ℝ (Fin d) ↦
      (temporalFourierMode (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ))
        k 0).re) =
      fun k : EuclideanSpace ℝ (Fin d) ↦ ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖) := by
    ext k
    rcases lt_trichotomy (ω₀ * τc) (1 / 2) with hlt | heq | hgt
    · rw [temporalFourierMode_ldhoLinSpectral_over d σ₀ hω₀ hτc hlt hξ ε k 0, Complex.ofReal_re]
      have hωd_pos : 0 < ldhoOmegaD ω₀ τc :=
        pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc hlt) (by positivity)
      simp only [abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one, zero_add,
        ldhoBetaFast_apply, ldhoBetaSlow_apply]
      field_simp [hωd_pos.ne', hτc.ne']; ring
    · rw [temporalFourierMode_ldhoLinSpectral_crit d σ₀ hτc heq hξ ε k 0, Complex.ofReal_re]
      simp [ldhoLinARe_def]
    · rw [temporalFourierMode_ldhoLinSpectral_under d σ₀ hτc hgt hξ ε k 0, Complex.ofReal_re]
      simp [ldhoLinARe_def, ldhoLinAIm_def]
  exact hmode0 ▸ (integrable_exp_neg_mul_norm hε).const_mul (ldhoC0 σ₀ ω₀ τc)

/-- Admissibility (`IsCovarianceKernel`) of the space-time inverse Fourier transform of
`ldhoLinSpectralRadial` across all three damping regimes. -/
theorem isCovarianceKernel_spacetimeIFT_ldhoLin (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ (spacetimeIFT d
        (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ).re)) :=
  isCovarianceKernel_spacetimeIFT_of_nonneg d
    (fun k ω ↦ ldhoLinSpectralRadial_nonneg hξ (norm_nonneg k) σ₀ ω₀ τc ε ω)
    (integrable_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ hε)

/-- Strict positive definiteness (`IsPosDefinite`) of the space-time inverse Fourier transform of
`ldhoLinSpectralRadial` whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_spacetimeIFT_ldhoLin (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d
      (fun r τ ↦ (spacetimeIFT d
        (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ).re)) :=
  isPosDefinite_spacetimeIFT_of_pos d
    (fun k ω ↦ ldhoLinSpectralRadial_nonneg hξ (norm_nonneg k) σ₀ ω₀ τc ε ω)
    (integrable_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ hε)
    (continuous_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ ε)
    ⟨(0 : EuclideanSpace ℝ (Fin d)), 0,
      ldhoLinSpectralRadial_pos hσ₀ hω₀ hτc hξ (norm_nonneg _) ε 0⟩

private lemma isCovarianceKernel_ldhoLin_of {d : ℕ} {σ₀ ω₀ τc ξ ε : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hIFT : ∀ r τ, spacetimeIFT d
      (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ = (C r τ : ℂ)) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d C) :=
  (funext₂ fun r τ ↦ by rw [hIFT r τ, Complex.ofReal_re] :
      (fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦ (spacetimeIFT d
        (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ).re) = C)
    ▸ isCovarianceKernel_spacetimeIFT_ldhoLin d σ₀ hω₀ hτc hξ hε

private lemma isPosDefinite_ldhoLin_of {d : ℕ} {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    {C : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hIFT : ∀ r τ, spacetimeIFT d
      (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ = (C r τ : ℂ)) :
    IsPosDefinite (spatiotemporalLagKernel d C) :=
  (funext₂ fun r τ ↦ by rw [hIFT r τ, Complex.ofReal_re] :
      (fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦ (spacetimeIFT d
        (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ).re) = C)
    ▸ isPosDefinite_spacetimeIFT_ldhoLin d hσ₀ hω₀ hτc hξ hε

/-! ### 2. Closed-Form Linear-Dispersion LDHO Kernels, Marginals, and Admissibility -/

/-- Exact equivalence between `ldhoLinUnder` and the `(ldhoLinGre, ldhoLinGim)` decomposition
in Supplement S3. -/
theorem ldhoLinUnder_eq_gre_gim (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) :
    ldhoLinUnder d c₀ τc ωd ξ ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        ((Real.cos (ωd * τ) * ldhoLinGre d τc ωd ξ ε r τ -
            Real.sin (ωd * |τ|) * ldhoLinGim d τc ωd ξ ε r τ) +
          (Real.sin (ωd * |τ|) * ldhoLinGre d τc ωd ξ ε r τ +
            Real.cos (ωd * |τ|) * ldhoLinGim d τc ωd ξ ε r τ) / (2 * ωd * τc)) := by
  rw [ldhoLinUnder_def, ldhoLinGre_def, ldhoLinGim_def]
  set β : ℝ := ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ
  rw [show Real.cos (ωd * τ) = Real.cos (ωd * |τ|) from by
      rw [← Real.cos_abs (ωd * τ), abs_mul, ← Real.cos_abs (ωd * |τ|), abs_mul, abs_abs],
    show ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 -
        ldhoLinPhi τc ωd ξ ε τ = ωd * |τ| + β from by dsimp [β]; ring,
    Real.cos_add, Real.sin_add]; ring

private lemma complex_arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg z, Real.arctan_tan hlt.1 hlt.2]

private lemma complex_pow_neg_half_polar {z : ℂ} (hz : z ≠ 0) (α : ℝ) :
    z ^ ((-α : ℝ) : ℂ) =
      ((‖z‖ ^ (-α) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((α * z.arg : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hz,
    show Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I from
      Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im]),
    show ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I) * ((-α : ℝ) : ℂ) =
      ((-α * Real.log ‖z‖ : ℝ) : ℂ) + (-((α * z.arg : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos (norm_pos_iff.mpr hz),
    mul_comm (-α) (Real.log ‖z‖)]
  congr 2; ring

private lemma sq_rpow_add_div_two (d m : ℕ) {k x : ℝ} (hk : k = m) (hx : 0 ≤ x) :
    (x ^ 2) ^ (((d : ℝ) + k) / 2) = x ^ (d + m) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx, hk,
    show ((2 : ℕ) : ℝ) * (((d : ℝ) + (m : ℕ)) / 2) = ((d + m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

private lemma complex_sq_add_rpow_neg_half (d : ℕ) {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ((x : ℂ) ^ 2 + (r ^ 2 : ℂ)) ^ (-(((d : ℂ) + 1) / 2)) =
      ((((x ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2))⁻¹ : ℝ) : ℂ) := by
  rw [show (x : ℂ) ^ 2 + (r ^ 2 : ℂ) = ((x ^ 2 + r ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show -(((d : ℂ) + 1) / 2) = ((-(((d : ℝ) + 1) / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity)]

private lemma fourierPhysInv_re_im {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f) (hre : ∀ k, (f (-k)).re = (f k).re)
    (him : ∀ k, (f (-k)).im = (f k).im) (r : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierPhysInv (fun k ↦ ((f k).re : ℂ)) r =
        ((MeasureTheory.fourierPhysInv f r).re : ℂ) ∧
      MeasureTheory.fourierPhysInv (fun k ↦ ((f k).im : ℂ)) r =
        ((MeasureTheory.fourierPhysInv f r).im : ℂ) := by
  have hre_int : Integrable (fun k ↦ ((f k).re : ℂ)) := (Complex.reCLM.integrable_comp hf).ofReal
  have him_int : Integrable (fun k ↦ ((f k).im : ℂ)) := (Complex.imCLM.integrable_comp hf).ofReal
  have hsplit : MeasureTheory.fourierPhysInv f r =
      MeasureTheory.fourierPhysInv (fun k ↦ ((f k).re : ℂ)) r +
        Complex.I * MeasureTheory.fourierPhysInv (fun k ↦ ((f k).im : ℂ)) r := by
    conv_lhs => rw [show f = (fun k ↦ ((f k).re : ℂ)) + Complex.I • (fun k ↦ ((f k).im : ℂ))
      from funext fun k ↦ by simp [Complex.re_add_im, mul_comm Complex.I]]
    rw [MeasureTheory.fourierPhysInv_add hre_int (him_int.smul Complex.I),
      MeasureTheory.fourierPhysInv_smul]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.fourierPhysInv_ofReal_eq_re hre r]; congr 1
    rw [hsplit, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      MeasureTheory.fourierPhysInv_ofReal_im_eq_zero him r]; ring
  · rw [MeasureTheory.fourierPhysInv_ofReal_eq_re him r]; congr 1
    rw [hsplit, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      MeasureTheory.fourierPhysInv_ofReal_im_eq_zero hre r]; ring

private lemma fourierPhysInv_cexp_neg_conj_mul_norm {d : ℕ} (a : ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(star a) * (‖k‖ : ℂ))) r =
      star (MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-a * (‖k‖ : ℂ))) r) := by
  simp only [Complex.star_def, MeasureTheory.fourierPhysInv_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1; conv_lhs => rw [← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun k ↦ ?_); dsimp only
  rw [inner_neg_left, norm_neg, Complex.ofReal_neg, ← Complex.exp_conj, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_mul, map_neg, Complex.conj_ofReal]
  congr 2; ring

private lemma fourierPhysInv_cexp_neg_mul_norm_polar (d : ℕ) {aRe aIm : ℝ}
    (haRe : 0 < aRe) (r : ℝ) :
    let a : ℂ := (aRe : ℂ) + Complex.I * (aIm : ℂ)
    let C_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
    let g0 : ℝ := C_d * √(aRe ^ 2 + aIm ^ 2) /
      ((aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4)
    let φ : ℝ := Real.arctan (aIm / aRe)
    let γ : ℝ := Complex.arg (a ^ 2 + (r : ℂ) ^ 2)
    ((C_d : ℂ) * a * (a ^ 2 + (r : ℂ) ^ 2) ^ (-(((d : ℂ) + 1) / 2))) =
      (g0 : ℂ) * Complex.exp (Complex.I * ((φ - ((d : ℝ) + 1) * γ / 2 : ℝ) : ℂ)) := by
  dsimp only
  set a : ℂ := (aRe : ℂ) + Complex.I * (aIm : ℂ)
  set C_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  set φ : ℝ := Real.arctan (aIm / aRe)
  set z : ℂ := a ^ 2 + (r : ℂ) ^ 2
  set γ : ℝ := Complex.arg z
  have ha_re : a.re = aRe := by simp [a]
  have ha_im : a.im = aIm := by simp [a]
  have ha_polar : a = (√(aRe ^ 2 + aIm ^ 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h := (Complex.norm_mul_exp_arg_mul_I a).symm
    rwa [Complex.norm_def, Complex.normSq_apply, ha_re, ha_im, ← sq, ← sq,
      complex_arg_of_re_pos (by rwa [ha_re]), ha_re, ha_im, mul_comm _ Complex.I] at h
  have hz_re : z.re = aRe ^ 2 - aIm ^ 2 + r ^ 2 := by dsimp [z, a]; simp [sq, Complex.mul_re]
  have hz_im : z.im = 2 * aRe * aIm := by dsimp [z, a]; simp [sq, Complex.mul_im]; ring
  have hz_ne : z ≠ 0 := by
    intro hz; by_cases him : aIm = 0
    · have hre := congrArg Complex.re hz
      rw [hz_re, him] at hre; norm_num at hre; nlinarith [sq_pos_of_pos haRe, sq_nonneg r]
    · have him_z := congrArg Complex.im hz
      rw [hz_im, Complex.zero_im] at him_z; exact mul_ne_zero (by positivity) him him_z
  have hz_norm_sq : ‖z‖ ^ 2 = (aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im, sq, sq]; ring
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hden_pos : 0 < (aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2 := by
    rw [← hz_norm_sq]; exact sq_pos_of_pos hz_pos
  have hz_pow_eq : ‖z‖ ^ (-(((d : ℝ) + 1) / 2)) =
      (((aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4))⁻¹ := by
    rw [Real.rpow_neg hz_pos.le, ← Real.sqrt_sq hz_pos.le, hz_norm_sq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hden_pos.le]; congr 1; congr 1; ring
  rw [ha_polar, show -(((d : ℂ) + 1) / 2) = ((-(((d : ℝ) + 1) / 2) : ℝ) : ℂ) by push_cast; ring,
    complex_pow_neg_half_polar hz_ne (((d : ℝ) + 1) / 2), hz_pow_eq,
    show (C_d : ℂ) * ((√(aRe ^ 2 + aIm ^ 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        ((((((aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2) ^
          (((d : ℝ) + 1) / 4))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((((d : ℝ) + 1) / 2 * γ : ℝ) : ℂ))) =
      ((C_d * √(aRe ^ 2 + aIm ^ 2) / ((aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 -
        4 * aIm ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (φ : ℂ)) *
        Complex.exp (-Complex.I * ((((d : ℝ) + 1) / 2 * γ : ℝ) : ℂ))) by push_cast; ring,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Space-time inverse Fourier transform of `ldhoLinSpectralRadial` in the underdamped regime
(`1 / 2 < ω₀ * τ_c`, `0 ≤ ξ`, `0 < ε`), recovering `ldhoLinUnder`. -/
theorem spacetimeIFT_ldhoLinSpectral_under (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ}
    (hτc : 0 < τc) (h : 1 / 2 < ω₀ * τc) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ =
      (ldhoLinUnder d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  set ωd := ldhoOmegaD ω₀ τc
  set aRe := ldhoLinARe τc ξ ε τ
  set aIm := ldhoLinAIm ωd ξ τ
  have haRe : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  set a : ℂ := (aRe : ℂ) + Complex.I * (aIm : ℂ)
  have ha'_re : 0 < (star a).re := by simpa [a] using haRe
  let hfn : EuclideanSpace ℝ (Fin d) → ℂ := fun k ↦
    Complex.exp (Complex.I * (ωd * |τ| : ℂ)) * Complex.exp (-(star a) * (‖k‖ : ℂ))
  have hh_int : Integrable hfn :=
    (MeasureTheory.integrable_cexp_neg_mul_norm
      (E := EuclideanSpace ℝ (Fin d)) (a := star a) ha'_re).const_mul _
  have hh_eq (k : EuclideanSpace ℝ (Fin d)) :
      hfn k = ((Real.exp (-aRe * ‖k‖) * Real.cos (ωd * |τ| + aIm * ‖k‖) : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-aRe * ‖k‖) * Real.sin (ωd * |τ| + aIm * ‖k‖) : ℝ) : ℂ) := by
    have h1 : Complex.I * (ωd * |τ| : ℂ) + -(star a) * (‖k‖ : ℂ) =
        ((-aRe * ‖k‖ : ℝ) : ℂ) + (((ωd * |τ| + aIm * ‖k‖ : ℝ) : ℂ) * Complex.I) := by
      simp [a]; ring
    rw [show hfn k = Complex.exp (Complex.I * (ωd * |τ| : ℂ) + -(star a) * (‖k‖ : ℂ)) from by
      simp [hfn, ← Complex.exp_add], h1, Complex.exp_add, Complex.exp_mul_I,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hh_re (k) : (hfn k).re = Real.exp (-aRe * ‖k‖) * Real.cos (ωd * |τ| + aIm * ‖k‖) := by
    simp only [hh_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hh_im (k) : (hfn k).im = Real.exp (-aRe * ‖k‖) * Real.sin (ωd * |τ| + aIm * ‖k‖) := by
    simp only [hh_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  obtain ⟨hIFT_re, hIFT_im⟩ := fourierPhysInv_re_im hh_int
    (fun k ↦ by simp [hh_re]) (fun k ↦ by simp [hh_im]) r
  have hmode_split :
      (fun k : EuclideanSpace ℝ (Fin d) ↦
          temporalFourierMode
            (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ) =
        ((ldhoC0 σ₀ ω₀ τc * Real.exp (-|τ| / (2 * τc)) : ℝ) : ℂ) •
          ((fun k : EuclideanSpace ℝ (Fin d) ↦ ((hfn k).re : ℂ)) +
            (((2 * ωd * τc : ℝ)⁻¹ : ℝ) : ℂ) •
              fun k : EuclideanSpace ℝ (Fin d) ↦ ((hfn k).im : ℂ)) := by
    ext k; rw [temporalFourierMode_ldhoLinSpectral_under d σ₀ hτc h hξ ε k τ]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hh_re k, hh_im k]
    rw [show -aRe * ‖k‖ - |τ| / (2 * τc) = (-|τ| / (2 * τc)) + (-aRe * ‖k‖) by ring,
      Real.exp_add]; push_cast; ring
  have hI_h_eq : MeasureTheory.fourierPhysInv hfn r =
      (ldhoLinG0 d τc ωd ξ ε ‖r‖ τ : ℂ) * Complex.exp (Complex.I *
        ((ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε ‖r‖ τ / 2 -
          ldhoLinPhi τc ωd ξ ε τ : ℝ) : ℂ)) := by
    have hI_plus : MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-a * (‖k‖ : ℂ))) r =
        (ldhoLinG0 d τc ωd ξ ε ‖r‖ τ : ℂ) * Complex.exp (Complex.I *
          ((ldhoLinPhi τc ωd ξ ε τ -
            ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε ‖r‖ τ / 2 : ℝ) : ℂ)) := by
      rw [MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d))
          (by simpa [a] using haRe) r,
        finrank_euclideanSpace_fin, Real.rpow_neg Real.pi_pos.le, ← div_eq_mul_inv,
        ldhoLinG0_def, ldhoLinPhi_def, ldhoLinGamma_def]
      exact fourierPhysInv_cexp_neg_mul_norm_polar d haRe ‖r‖
    rw [show hfn = Complex.exp (Complex.I * (ωd * |τ| : ℂ)) •
        fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(star a) * (‖k‖ : ℂ)) from rfl,
      MeasureTheory.fourierPhysInv_smul, fourierPhysInv_cexp_neg_conj_mul_norm a r, hI_plus,
      Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hre_int : Integrable (fun k ↦ ((hfn k).re : ℂ)) :=
    (Complex.reCLM.integrable_comp hh_int).ofReal
  have him_int : Integrable (fun k ↦ ((hfn k).im : ℂ)) :=
    (Complex.imCLM.integrable_comp hh_int).ofReal
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
      (integrable_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ hε).ofReal r τ,
    hmode_split, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_add hre_int (him_int.smul _),
    MeasureTheory.fourierPhysInv_smul, hIFT_re, hIFT_im, hI_h_eq, ldhoLinUnder_def]
  set ψ : ℝ := ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε ‖r‖ τ / 2 -
    ldhoLinPhi τc ωd ξ ε τ
  rw [show Complex.exp (Complex.I * (ψ : ℂ)) = (Real.cos ψ : ℂ) + Complex.I * (Real.sin ψ : ℂ)
    from by rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero,
    add_zero]
  push_cast; ring

/-- Tangent identity `tan φ(τ) = a_Im / a_Re`. -/
theorem tan_ldhoLinPhi (τc ωd ξ ε τ : ℝ) :
    Real.tan (ldhoLinPhi τc ωd ξ ε τ) = ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ := by
  rw [ldhoLinPhi_def, Real.tan_arctan]

/-- Tangent identity `tan γ(r, τ) = 2 a_Im a_Re / (a_Re² - a_Im² + r²)`. -/
theorem tan_ldhoLinGamma (τc ωd ξ ε r τ : ℝ) :
    Real.tan (ldhoLinGamma τc ωd ξ ε r τ) =
      2 * ldhoLinAIm ωd ξ τ * ldhoLinARe τc ξ ε τ /
        (ldhoLinARe τc ξ ε τ ^ 2 - ldhoLinAIm ωd ξ τ ^ 2 + r ^ 2) := by
  rw [ldhoLinGamma_def, Complex.tan_arg]; simp [sq, Complex.mul_im, Complex.mul_re]; ring

/-- Underdamped linear-dispersion spatial marginal covariance: at `τ = 0`,
`C_S(r) = c₀ Γ((d+1)/2) / π^{(d+1)/2} * ε / (ε² + r²)^{(d+1)/2}` for `0 < ε`. -/
theorem ldhoLinUnder_spatialMarginal (d : ℕ) (c₀ τc ωd ξ : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    spatialMarginal (ldhoLinUnder d c₀ τc ωd ξ ε) r =
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ε / (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  rw [spatialMarginal_apply, ldhoLinUnder_def, ldhoLinG0_def, ldhoLinGamma_def, ldhoLinPhi_def]
  have harg : Complex.arg (((ε : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) ^ 2 + (r : ℂ) ^ 2) = 0 := by
    rw [Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  have hden : ((ε ^ 2 + 0 ^ 2 + r ^ 2) ^ 2 - 4 * 0 ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4) =
      (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
    rw [zero_pow two_ne_zero, add_zero, mul_zero, zero_mul, sub_zero,
      ← Real.rpow_natCast (ε ^ 2 + r ^ 2) 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [show ldhoLinARe τc ξ ε 0 = ε by simp [ldhoLinARe_def],
    show ldhoLinAIm ωd ξ 0 = 0 by simp [ldhoLinAIm_def], harg, hden,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq hε.le]
  simp [Real.arctan_zero]; ring

/-- Underdamped linear-dispersion temporal marginal covariance. -/
theorem ldhoLinUnder_temporalMarginal (d : ℕ) (c₀ τc ωd ξ : ℝ) {ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) (τ : ℝ) :
    temporalMarginal (ldhoLinUnder d c₀ τc ωd ξ ε) τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (ldhoLinARe τc ξ ε τ ^ 2 + ldhoLinAIm ωd ξ τ ^ 2) ^ (-((d : ℝ) / 2)) *
        (Real.cos (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε 0 τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) +
          Real.sin (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε 0 τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) / (2 * ωd * τc)) := by
  rw [temporalMarginal_apply, ldhoLinUnder_def, ldhoLinG0_def]
  set aRe := ldhoLinARe τc ξ ε τ
  set aIm := ldhoLinAIm ωd ξ τ
  have haRe : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  have hsum_pos : 0 < aRe ^ 2 + aIm ^ 2 := by positivity
  have hden : ((aRe ^ 2 + aIm ^ 2 + 0 ^ 2) ^ 2 - 4 * aIm ^ 2 * 0 ^ 2) ^ (((d : ℝ) + 1) / 4) =
      (aRe ^ 2 + aIm ^ 2) ^ (((d : ℝ) + 1) / 2) := by
    rw [zero_pow two_ne_zero, add_zero, mul_zero, sub_zero,
      ← Real.rpow_natCast (aRe ^ 2 + aIm ^ 2) 2, ← Real.rpow_mul hsum_pos.le]
    congr 1; push_cast; ring
  have hpow : (aRe ^ 2 + aIm ^ 2) ^ (1 / 2 : ℝ) / (aRe ^ 2 + aIm ^ 2) ^ (((d : ℝ) + 1) / 2) =
      (aRe ^ 2 + aIm ^ 2) ^ (-((d : ℝ) / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le, ← Real.rpow_add hsum_pos]; congr 1; ring
  rw [Real.sqrt_eq_rpow, hden, mul_div_assoc, hpow]; ring

/-- Algebraic `O(r^{-(d+1)})` asymptotic decay of the underdamped linear-dispersion spatial
marginal covariance as `r → ∞`. -/
theorem isBigO_spatialMarginal_ldhoLinUnder (d : ℕ) (c₀ τc ωd ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun r : ℝ ↦ r ^ (d + 1) * spatialMarginal (ldhoLinUnder d c₀ τc ωd ξ ε) r) =O[atTop]
      (1 : ℝ → ℝ) := by
  let L : ℝ := c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) * ε
  have htend : Tendsto (fun r : ℝ ↦ r ^ (d + 1) *
      spatialMarginal (ldhoLinUnder d c₀ τc ωd ξ ε) r) atTop (𝓝 L) := by
    have h0 : Tendsto (fun r : ℝ ↦ ε ^ 2 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hexp : Tendsto (fun _ : ℝ ↦ ((d : ℝ) + 1) / 2) atTop (𝓝 (((d : ℝ) + 1) / 2)) :=
      tendsto_const_nhds
    have hbase : Tendsto (fun r : ℝ ↦ L * (1 / (ε ^ 2 / r ^ 2 + 1)) ^ (((d : ℝ) + 1) / 2))
        atTop (𝓝 L) := by
      simpa using
        ((h1.div (h0.add h1) (by norm_num)).rpow hexp (Or.inl (by norm_num))).const_mul L
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [ldhoLinUnder_spatialMarginal d c₀ τc ωd ξ hε r]
    have hden_pos : 0 < ε ^ 2 + r ^ 2 := by positivity
    rw [← sq_rpow_add_div_two d 1 (k := (1 : ℝ)) Nat.cast_one.symm hr.le,
      show (1 / (ε ^ 2 / r ^ 2 + 1)) ^ (((d : ℝ) + 1) / 2) =
          (r ^ 2) ^ (((d : ℝ) + 1) / 2) / (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) from by
        rw [← Real.div_rpow (sq_nonneg r) hden_pos.le]; congr 1; field_simp [hr.ne']]
    dsimp only [L]; ring
  exact htend.isBigO_one ℝ

/-- Admissibility (`IsCovarianceKernel`) of the underdamped linear-dispersion LDHO kernel. -/
theorem isCovarianceKernel_ldhoLinUnder (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinUnder d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ)) :=
  isCovarianceKernel_ldhoLin_of (pos_of_mul_pos_left (by linarith) hτc.le) hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_under d σ₀ hτc h hξ hε)

/-- Strict positive definiteness (`IsPosDefinite`) of the underdamped linear-dispersion LDHO
kernel whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_ldhoLinUnder (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (h : 1 / 2 < ω₀ * τc) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinUnder d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ)) :=
  isPosDefinite_ldhoLin_of hσ₀ (pos_of_mul_pos_left (by linarith) hτc.le) hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_under d σ₀ hτc h hξ hε)

/-- Space-time inverse Fourier transform of `ldhoLinSpectralRadial` in the overdamped regime
(`0 < ω₀`, `0 < τ_c`, `ω₀ * τ_c < 1 / 2`, `0 ≤ ξ`, `0 < ε`), recovering `ldhoLinOver`. -/
theorem spacetimeIFT_ldhoLinSpectral_over (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ =
      (ldhoLinOver d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ : ℂ) := by
  set ωd := ldhoOmegaD ω₀ τc
  set βs := ldhoBetaSlow τc ωd
  set βf := ldhoBetaFast τc ωd
  have hωd : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hβs_pos : 0 < βs := by dsimp [βs]; rw [ldhoBetaSlow_apply]; linarith
  have hβf_pos : 0 < βf := by dsimp [βf]; rw [ldhoBetaFast_apply]; linarith [mul_pos hτc hωd]
  set as : ℝ := ξ * βs * |τ| / (2 * τc) + ε
  set af : ℝ := ξ * βf * |τ| / (2 * τc) + ε
  have has_pos : 0 < as := by dsimp [as]; positivity
  have haf_pos : 0 < af := by dsimp [af]; positivity
  set csR : ℝ := ldhoC0 σ₀ ω₀ τc / (4 * ωd * τc) * βf * Real.exp (-βs * |τ| / (2 * τc))
  set cfR : ℝ := ldhoC0 σ₀ ω₀ τc / (4 * ωd * τc) * βs * Real.exp (-βf * |τ| / (2 * τc))
  have hmode :
      (fun k : EuclideanSpace ℝ (Fin d) ↦
          temporalFourierMode
            (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ) =
        (csR : ℂ) • (fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(as : ℂ) * (‖k‖ : ℂ))) +
          ((-cfR : ℝ) : ℂ) •
            (fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(af : ℂ) * (‖k‖ : ℂ))) := by
    ext k; rw [temporalFourierMode_ldhoLinSpectral_over d σ₀ hω₀ hτc h hξ ε k τ]
    have hcexp (x : ℝ) : Complex.exp (-(x : ℂ) * (‖k‖ : ℂ)) = (Real.exp (-x * ‖k‖) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcexp, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1; dsimp only [csR, cfR, as, af, ωd, βs, βf]; ring
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
      (integrable_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ hε).ofReal r τ,
    hmode, MeasureTheory.fourierPhysInv_add
      ((MeasureTheory.integrable_cexp_neg_mul_norm (a := (as : ℂ)) has_pos).smul (csR : ℂ))
      ((MeasureTheory.integrable_cexp_neg_mul_norm (a := (af : ℂ)) haf_pos).smul
        ((-cfR : ℝ) : ℂ)),
    MeasureTheory.fourierPhysInv_smul, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) has_pos r,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) haf_pos r,
    finrank_euclideanSpace_fin, Real.rpow_neg Real.pi_pos.le, ← div_eq_mul_inv,
    complex_sq_add_rpow_neg_half d has_pos ‖r‖, complex_sq_add_rpow_neg_half d haf_pos ‖r‖]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1; rw [ldhoLinOver_def, ldhoLinC0Star_apply]; dsimp only [csR, cfR, as, af]; ring

/-- Overdamped linear-dispersion spatial marginal covariance: at `τ = 0`, `C_S(r)` equals
`c₀ Γ((d+1)/2) / π^{(d+1)/2} * ε / (ε² + r²)^{(d+1)/2}`, matching the underdamped marginal. -/
theorem ldhoLinOver_spatialMarginal (d : ℕ) (c₀ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (ξ ε r : ℝ) :
    spatialMarginal (ldhoLinOver d c₀ τc (ldhoOmegaD ω₀ τc) ξ ε) r =
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ε / (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  have hωd : 0 < ldhoOmegaD ω₀ τc :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  rw [spatialMarginal_apply, ldhoLinOver_def, ldhoLinC0Star_apply, ldhoBetaFast_apply,
    ldhoBetaSlow_apply]
  simp only [abs_zero, mul_zero, zero_div, zero_add, Real.exp_zero]
  field_simp [hωd.ne', hτc.ne']; ring

/-- Overdamped linear-dispersion temporal marginal covariance (`r = 0`). -/
theorem ldhoLinOver_temporalMarginal (d : ℕ) (c₀ τc ωd ξ : ℝ) {ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) (hβs : 0 < ldhoBetaSlow τc ωd)
    (hβf : 0 < ldhoBetaFast τc ωd) (τ : ℝ) :
    temporalMarginal (ldhoLinOver d c₀ τc ωd ξ ε) τ =
      ldhoLinC0Star d c₀ τc ωd * ldhoBetaFast τc ωd *
          Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
          (ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε) ^ d -
        ldhoLinC0Star d c₀ τc ωd * ldhoBetaSlow τc ωd *
          Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) /
          (ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε) ^ d := by
  rw [temporalMarginal_apply, ldhoLinOver_def]
  set as : ℝ := ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε
  set af : ℝ := ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε
  have has_pos : 0 < as := by dsimp [as]; positivity
  have haf_pos : 0 < af := by dsimp [af]; positivity
  rw [zero_pow two_ne_zero, add_zero, add_zero, sq_rpow_add_div_two d 1 Nat.cast_one.symm
      has_pos.le,
    sq_rpow_add_div_two d 1 Nat.cast_one.symm haf_pos.le, pow_succ, pow_succ]
  field_simp [has_pos.ne', haf_pos.ne']

/-- Separability of `ldhoLinOver` at `ξ = 0` (`rem:over-lin` in Supplement S3): the kernel factors
as the spatial marginal profile times `ldhoTemporalOver`. -/
theorem ldhoLinOver_xi_zero (d : ℕ) (σ₀ : ℝ) {ω₀ τc : ℝ} (hω₀ : 0 < ω₀) (hτc : 0 < τc)
    (h : ω₀ * τc < 1 / 2) (ε r τ : ℝ) :
    ldhoLinOver d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) 0 ε r τ =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          ε / (ε ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2)) *
        ldhoTemporalOver σ₀ ω₀ τc τ := by
  have hωd : 0 < ldhoOmegaD ω₀ τc :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc h) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc h
  have hb1 : 1 - 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith
  have hb2 : 1 + 2 * τc * ldhoOmegaD ω₀ τc ≠ 0 := by linarith [mul_pos hτc hωd]
  rw [ldhoLinOver_def, ldhoLinC0Star_apply, ldhoC0_apply, ldhoBetaFast_apply, ldhoBetaSlow_apply,
    ldhoTemporalOver_apply]
  simp only [zero_mul, zero_div, zero_add]
  rw [show -(1 - 2 * τc * ldhoOmegaD ω₀ τc) * |τ| / (2 * τc) =
        -|τ| / (2 * τc / (1 - 2 * τc * ldhoOmegaD ω₀ τc)) by field_simp [hτc.ne', hb1],
    show -(1 + 2 * τc * ldhoOmegaD ω₀ τc) * |τ| / (2 * τc) =
        -|τ| / (2 * τc / (1 + 2 * τc * ldhoOmegaD ω₀ τc)) by field_simp [hτc.ne', hb2]]
  field_simp [hω₀.ne', hτc.ne', hωd.ne', hb1, hb2]

/-- Admissibility (`IsCovarianceKernel`) of the overdamped linear-dispersion LDHO kernel. -/
theorem isCovarianceKernel_ldhoLinOver (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinOver d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ)) :=
  isCovarianceKernel_ldhoLin_of hω₀ hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_over d σ₀ hω₀ hτc h hξ hε)

/-- Strict positive definiteness (`IsPosDefinite`) of the overdamped linear-dispersion LDHO kernel
whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_ldhoLinOver (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (h : ω₀ * τc < 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinOver d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) ξ ε ‖r‖ τ)) :=
  isPosDefinite_ldhoLin_of hσ₀ hω₀ hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_over d σ₀ hω₀ hτc h hξ hε)

private lemma hasDerivAt_poisson_kernel_param (d : ℕ) (r : ℝ) {a : ℝ}
    (ha : 0 < r ^ 2 + a ^ 2) :
    HasDerivAt (fun x : ℝ ↦
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
          x / (r ^ 2 + x ^ 2) ^ (((d : ℝ) + 1) / 2))
      (-((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
          ((d : ℝ) * a ^ 2 - r ^ 2) / (r ^ 2 + a ^ 2) ^ (((d : ℝ) + 3) / 2))) a := by
  set C_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  have hpow := ((by simpa using (hasDerivAt_pow 2 a).const_add (r ^ 2) :
    HasDerivAt (fun x : ℝ ↦ r ^ 2 + x ^ 2) (2 * a) a)).rpow_const
    (p := -(((d : ℝ) + 1) / 2)) (Or.inl ha.ne')
  refine (((hasDerivAt_id a).const_mul C_d).mul hpow).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.mul_apply, id_eq]; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  · have hsplit : (r ^ 2 + a ^ 2) ^ (-(((d : ℝ) + 1) / 2)) =
        (r ^ 2 + a ^ 2) * (r ^ 2 + a ^ 2) ^ (-(((d : ℝ) + 3) / 2)) := by
      conv_rhs => lhs; rw [← Real.rpow_one (r ^ 2 + a ^ 2)]
      rw [← Real.rpow_add ha]; congr 1; ring
    rw [show -(((d : ℝ) + 1) / 2) - 1 = -(((d : ℝ) + 3) / 2) by ring, hsplit,
      Real.rpow_neg ha.le, div_eq_mul_inv]
    dsimp only [id_eq]; ring

/-- Derivative identity `-∂ C₁ / ∂ ε = C₂` (equivalently `-∂ C₁ / ∂ a_Re = C₂` in Supplement
S3). -/
theorem hasDerivAt_ldhoLinCritC1 (d : ℕ) (τc ξ ε r τ : ℝ)
    (ha : 0 < r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) :
    HasDerivAt (fun ε' : ℝ ↦ ldhoLinCritC1 d τc ξ ε' r τ) (-ldhoLinCritC2 d τc ξ ε r τ) ε := by
  have heq : (fun ε' : ℝ ↦ ldhoLinCritC1 d τc ξ ε' r τ) =
      (fun x : ℝ ↦ (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        x / (r ^ 2 + x ^ 2) ^ (((d : ℝ) + 1) / 2)) ∘ (fun ε' : ℝ ↦ ξ * |τ| / (2 * τc) + ε') :=
    funext fun ε' ↦ by rw [Function.comp_apply, ldhoLinCritC1_def, ldhoLinARe_def]
  rw [heq, ldhoLinCritC2_def, ldhoLinARe_def]; rw [ldhoLinARe_def] at ha
  have hlin : HasDerivAt (fun ε' : ℝ ↦ ξ * |τ| / (2 * τc) + ε') 1 ε := by
    simpa using (hasDerivAt_id ε).const_add (ξ * |τ| / (2 * τc))
  simpa using (hasDerivAt_poisson_kernel_param d r ha).comp ε hlin

/-- Space-time inverse Fourier transform of `ldhoLinSpectralRadial` at critical damping
(`ω₀ * τ_c = 1 / 2`, `0 ≤ ξ`, `0 < ε`), recovering `ldhoLinCrit`. -/
theorem spacetimeIFT_ldhoLinSpectral_crit (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k‖ ω : ℂ)) r τ =
      (ldhoLinCrit d (ldhoC0 σ₀ ω₀ τc) τc ξ ε ‖r‖ τ : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  set aRe := ldhoLinARe τc ξ ε τ
  have haRe : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  set c0e : ℂ := ((ldhoC0 σ₀ ω₀ τc * Real.exp (-|τ| / (2 * τc)) : ℝ) : ℂ)
  set c1 : ℂ := ((1 + |τ| / (2 * τc) : ℝ) : ℂ)
  set c2 : ℂ := ((ξ * |τ| / (2 * τc) : ℝ) : ℂ)
  have hmode :
      (fun k : EuclideanSpace ℝ (Fin d) ↦
          temporalFourierMode
            (fun k' ω ↦ (ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε ‖k'‖ ω : ℂ)) k τ) =
        c0e • (c1 • (fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(aRe : ℂ) * (‖k‖ : ℂ))) +
          c2 • (fun k : EuclideanSpace ℝ (Fin d) ↦
            ((‖k‖ * Real.exp (-aRe * ‖k‖) : ℝ) : ℂ))) := by
    ext k; rw [temporalFourierMode_ldhoLinSpectral_crit d σ₀ hτc h hξ ε k τ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c0e, c1, c2]; push_cast; ring
  have hexp_int : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(aRe : ℂ) * (‖k‖ : ℂ))) :=
    MeasureTheory.integrable_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) haRe
  have hnorm_int : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      ((‖k‖ * Real.exp (-aRe * ‖k‖) : ℝ) : ℂ)) :=
    (MeasureTheory.integrable_norm_mul_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d))
      haRe).ofReal
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
      (integrable_ldhoLinSpectralRadial d σ₀ hω₀ hτc hξ hε).ofReal r τ,
    hmode, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_add (hexp_int.smul c1) (hnorm_int.smul c2),
    MeasureTheory.fourierPhysInv_smul, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) haRe r,
    MeasureTheory.fourierPhysInv_norm_mul_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d)) haRe r,
    finrank_euclideanSpace_fin, Real.rpow_neg Real.pi_pos.le, ← div_eq_mul_inv,
    complex_sq_add_rpow_neg_half d haRe ‖r‖, add_comm (aRe ^ 2), Real.rpow_neg (by positivity)]
  dsimp only [c0e, c1, c2]; simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1; rw [ldhoLinCrit_def, ldhoLinCritC1_def, ldhoLinCritC2_def]; dsimp only [aRe]; ring

/-- Critically damped linear-dispersion spatial marginal covariance (`τ = 0`). -/
theorem ldhoLinCrit_spatialMarginal (d : ℕ) (c₀ τc ξ ε r : ℝ) :
    spatialMarginal (ldhoLinCrit d c₀ τc ξ ε) r =
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ε / (r ^ 2 + ε ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  rw [spatialMarginal_apply, ldhoLinCrit_def, ldhoLinCritC1_def, ldhoLinARe_def,
    abs_zero, mul_zero, neg_zero, zero_div, zero_add, Real.exp_zero]; ring

/-- Critically damped linear-dispersion temporal marginal covariance (`r = 0`). -/
theorem ldhoLinCrit_temporalMarginal (d : ℕ) (c₀ τc ξ : ℝ) {ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) (τ : ℝ) :
    temporalMarginal (ldhoLinCrit d c₀ τc ξ ε) τ =
      c₀ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
          ldhoLinARe τc ξ ε τ ^ d * Real.exp (-|τ| / (2 * τc)) *
        ((1 + |τ| / (2 * τc)) + (ξ * |τ| / (2 * τc)) * ((d : ℝ) / ldhoLinARe τc ξ ε τ)) := by
  rw [temporalMarginal_apply, ldhoLinCrit_def, ldhoLinCritC1_def, ldhoLinCritC2_def]
  set aRe := ldhoLinARe τc ξ ε τ
  have haRe : 0 < aRe := by dsimp [aRe]; rw [ldhoLinARe_def]; positivity
  rw [zero_pow two_ne_zero, zero_add, sub_zero, sq_rpow_add_div_two d 1 Nat.cast_one.symm haRe.le,
    sq_rpow_add_div_two d 3 (by norm_num) haRe.le]
  field_simp [haRe.ne']; ring

/-- Critical-damping limit `ω̃_d → 0⁺` of the overdamped linear-dispersion kernel
(Supplement S3 Remark `Hyperparameters at critical damping`), recovering `ldhoLinCrit`. -/
theorem tendsto_ldhoLinOver_nhdsGT_zero (d : ℕ) (c₀ : ℝ) {τc ξ ε : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hε : 0 < ε) (r τ : ℝ) :
    Tendsto (fun ωd : ℝ ↦ ldhoLinOver d c₀ τc ωd ξ ε r τ) (𝓝[>] 0)
      (𝓝 (ldhoLinCrit d c₀ τc ξ ε r τ)) := by
  let C_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  let a : ℝ → ℝ := fun β ↦ ξ * β * |τ| / (2 * τc) + ε
  let g : ℝ → ℝ := fun x ↦ C_d * x / (r ^ 2 + x ^ 2) ^ (((d : ℝ) + 1) / 2)
  let h : ℝ → ℝ := fun β ↦ Real.exp (-β * |τ| / (2 * τc)) * g (a β)
  have ha1 : a 1 = ldhoLinARe τc ξ ε τ := by dsimp [a]; rw [ldhoLinARe_def]; ring
  have ha1_pos : 0 < a 1 := by rw [ha1, ldhoLinARe_def]; positivity
  have ha_deriv : HasDerivAt a (ξ * |τ| / (2 * τc)) 1 := by
    dsimp only [a]
    exact (((((hasDerivAt_id 1).const_mul ξ).mul_const |τ|).div_const (2 * τc)).add_const
      ε).congr_deriv (by ring)
  have hg_deriv : HasDerivAt g (-ldhoLinCritC2 d τc ξ ε r τ) (a 1) := by
    rw [ldhoLinCritC2_def, ← ha1]; exact hasDerivAt_poisson_kernel_param d r (by positivity)
  have hexp_deriv : HasDerivAt (fun β : ℝ ↦ Real.exp (-β * |τ| / (2 * τc)))
      (-(|τ| / (2 * τc)) * Real.exp (-|τ| / (2 * τc))) 1 := by
    have hlin : HasDerivAt (fun β : ℝ ↦ -(|τ| / (2 * τc)) * β) (-(|τ| / (2 * τc))) 1 := by
      simpa using (hasDerivAt_id 1).const_mul (-(|τ| / (2 * τc)))
    refine (hlin.exp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun β ↦ by congr 1; ring)).congr_deriv ?_
    rw [mul_one, neg_div]; ring
  let dh : ℝ := -(|τ| / (2 * τc)) * Real.exp (-|τ| / (2 * τc)) * ldhoLinCritC1 d τc ξ ε r τ -
    Real.exp (-|τ| / (2 * τc)) * (ξ * |τ| / (2 * τc)) * ldhoLinCritC2 d τc ξ ε r τ
  have hh_deriv : HasDerivAt h dh 1 := by
    refine (hexp_deriv.mul (hg_deriv.comp 1 ha_deriv)).congr_deriv ?_
    have hg1 : g (a 1) = ldhoLinCritC1 d τc ξ ε r τ := by dsimp [g]; rw [ha1, ldhoLinCritC1_def]
    dsimp only [Function.comp_apply, dh]; rw [hg1, neg_one_mul]; ring
  have h1pm (s : ℝ) (hs : s ≠ 0) : Tendsto (fun ωd : ℝ ↦ 1 + s * ωd) (𝓝[>] 0) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((by fun_prop : Continuous (fun ωd : ℝ ↦ 1 + s * ωd)).tendsto
        0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ωd (hωd : 0 < ωd) h1 ↦ by
        rw [Set.mem_singleton_iff] at h1; exact hs (mul_right_cancel₀ hωd.ne' (by linarith)))
  have h1p := h1pm (2 * τc) (by positivity)
  have h1m : Tendsto (fun ωd : ℝ ↦ 1 - 2 * τc * ωd) (𝓝[>] 0) (𝓝[≠] 1) := by
    simpa [sub_eq_add_neg, neg_mul] using h1pm (-(2 * τc)) (neg_ne_zero.mpr (by positivity))
  have hd_lim : Tendsto (fun ωd : ℝ ↦
      (h (1 + 2 * τc * ωd) - h (1 - 2 * τc * ωd)) / (4 * τc * ωd)) (𝓝[>] 0) (𝓝 dh) := by
    have havg := (((hasDerivAt_iff_tendsto_slope.mp hh_deriv).comp h1p).add
      ((hasDerivAt_iff_tendsto_slope.mp hh_deriv).comp h1m)).div_const 2
    rw [add_self_div_two] at havg
    refine havg.congr' (eventually_nhdsWithin_of_forall fun ωd (hωd : 0 < ωd) ↦ ?_)
    dsimp only [Function.comp_apply]; rw [slope_def_field, slope_def_field]
    field_simp [hωd.ne', hτc.ne']; ring
  have hsum_lim : Tendsto (fun ωd : ℝ ↦
      (h (1 + 2 * τc * ωd) + h (1 - 2 * τc * ωd)) / 2) (𝓝[>] 0) (𝓝 (h 1)) := by
    simpa [add_self_div_two] using ((hh_deriv.continuousAt.tendsto.comp
      (h1p.mono_right nhdsWithin_le_nhds)).add
      (hh_deriv.continuousAt.tendsto.comp (h1m.mono_right nhdsWithin_le_nhds))).div_const 2
  have hdiff_lim := (hsum_lim.sub hd_lim).const_mul c₀
  rw [show c₀ * (h 1 - dh) = ldhoLinCrit d c₀ τc ξ ε r τ from by
    dsimp [h, g, dh]; rw [ha1, ← ldhoLinCritC1_def, ldhoLinCrit_def, neg_one_mul]; ring]
    at hdiff_lim
  refine hdiff_lim.congr' (eventually_nhdsWithin_of_forall fun ωd (hωd : 0 < ωd) ↦ ?_)
  dsimp only; rw [ldhoLinOver_def, ldhoLinC0Star_apply, ldhoBetaFast_apply, ldhoBetaSlow_apply]
  dsimp only [h, g, a, C_d]
  rw [show -(1 - 2 * τc * ωd) * |τ| / (2 * τc) = -((1 - 2 * τc * ωd) * |τ|) / (2 * τc) by ring,
    show -(1 + 2 * τc * ωd) * |τ| / (2 * τc) = -((1 + 2 * τc * ωd) * |τ|) / (2 * τc) by ring,
    add_comm (r ^ 2), add_comm (r ^ 2)]
  field_simp [hωd.ne', hτc.ne']; ring

/-- Admissibility (`IsCovarianceKernel`) of the critically damped linear-dispersion LDHO kernel.
-/
theorem isCovarianceKernel_ldhoLinCrit (d : ℕ) (σ₀ : ℝ) {ω₀ τc ξ ε : ℝ} (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinCrit d (ldhoC0 σ₀ ω₀ τc) τc ξ ε ‖r‖ τ)) :=
  isCovarianceKernel_ldhoLin_of (pos_of_mul_pos_left (by linarith) hτc.le) hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_crit d σ₀ hτc h hξ hε)

/-- Strict positive definiteness (`IsPosDefinite`) of the critically damped linear-dispersion
LDHO kernel whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_ldhoLinCrit (d : ℕ) {σ₀ ω₀ τc ξ ε : ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (h : ω₀ * τc = 1 / 2) (hξ : 0 ≤ ξ) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d
      (fun r τ ↦ ldhoLinCrit d (ldhoC0 σ₀ ω₀ τc) τc ξ ε ‖r‖ τ)) :=
  isPosDefinite_ldhoLin_of hσ₀ (pos_of_mul_pos_left (by linarith) hτc.le) hτc hξ hε
    (spacetimeIFT_ldhoLinSpectral_crit d σ₀ hτc h hξ hε)

/-! ### 3. Ornstein–Uhlenbeck Temporal and Spatiotemporal Covariance Kernels -/

/-- Spectral density of the temporal Ornstein–Uhlenbeck process with variance `σ²` and
correlation time `τ_c`: `C̃(ω) = (2 σ² / τ_c) / (τ_c⁻² + ω²)`. -/
def ouSpectral (σ τc ω : ℝ) : ℝ := 2 * σ ^ 2 / τc / (τc⁻¹ ^ 2 + ω ^ 2)

theorem ouSpectral_def (σ τc : ℝ) :
    ouSpectral σ τc = fun ω ↦ 2 * σ ^ 2 / τc / (τc⁻¹ ^ 2 + ω ^ 2) := by rfl

@[simp] theorem ouSpectral_apply (σ τc ω : ℝ) :
    ouSpectral σ τc ω = 2 * σ ^ 2 / τc / (τc⁻¹ ^ 2 + ω ^ 2) := by rfl

/-- White-noise amplitude form of the Ornstein–Uhlenbeck spectral density when
`σ² = σ_η² τ_c / 2` (Section VII.B & Supplement S4): `C̃(ω) = σ_η² / (τ_c⁻² + ω²)`. -/
theorem ouSpectral_eq_eta {σ ση τc : ℝ} (hτc : 0 < τc) (hσ : σ ^ 2 = ση ^ 2 * τc / 2) (ω : ℝ) :
    ouSpectral σ τc ω = ση ^ 2 / (τc⁻¹ ^ 2 + ω ^ 2) := by
  rw [ouSpectral_apply, hσ]; field_simp [hτc.ne']

/-- Equivalence of `ouTemporalKernel` with the `ν = 1 / 2` Matérn correlation function
(`C(τ) = σ² M_{1/2, 1/τ_c}(τ)`) for `0 < τ_c`. -/
theorem ouTemporalKernel_eq_matern_one_half (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) (τ : ℝ) :
    ouTemporalKernel σ τc τ = σ ^ 2 * Real.maternCorrelation (1 / 2) τc⁻¹ τ := by
  rw [ouTemporalKernel_apply, Real.maternCorrelation_one_half (inv_pos.mpr hτc) τ,
    Real.norm_eq_abs]; congr 2; ring

/-- Equivalence of `ouSpectral` with the one-dimensional `ν = 1 / 2` Matérn spectral density
(`C̃(ω) = 2 π σ² f_{1, 1/2, 1/τ_c}(ω)`) for `0 < τ_c`. -/
theorem ouSpectral_eq_maternSpectralDensity (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) (ω : ℝ) :
    ouSpectral σ τc ω = 2 * Real.pi * σ ^ 2 * Real.maternSpectralDensity 1 (1 / 2) τc⁻¹ ω := by
  rw [ouSpectral_apply, Real.maternSpectralDensity_def, Real.norm_eq_abs, sq_abs, Nat.cast_one,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, show 2 * (1 / 2 : ℝ) = 1 by ring,
    Real.Gamma_one, Real.Gamma_one_half_eq, Real.rpow_one, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.mul_self_sqrt Real.pi_pos.le]
  field_simp [Real.pi_ne_zero, hτc.ne']

/-- Non-negativity of `ouSpectral` for `0 < τ_c`. -/
theorem ouSpectral_nonneg (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) (ω : ℝ) : 0 ≤ ouSpectral σ τc ω := by
  rw [ouSpectral_apply]; positivity

/-- Strict positivity of `ouSpectral` for `σ ≠ 0` and `0 < τ_c`. -/
theorem ouSpectral_pos {σ τc : ℝ} (hσ : σ ≠ 0) (hτc : 0 < τc) (ω : ℝ) :
    0 < ouSpectral σ τc ω := by rw [ouSpectral_apply]; positivity

/-- Even symmetry of `ouSpectral`. -/
theorem ouSpectral_neg (σ τc ω : ℝ) : ouSpectral σ τc (-ω) = ouSpectral σ τc ω := by
  simp [ouSpectral_apply]

/-- Continuity of `ouSpectral σ τ_c` for `0 < τ_c`. -/
theorem continuous_ouSpectral (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) : Continuous (ouSpectral σ τc) :=
  (funext (ouSpectral_eq_maternSpectralDensity σ hτc) :
      ouSpectral σ τc = fun ω ↦ 2 * Real.pi * σ ^ 2 * Real.maternSpectralDensity 1 (1 / 2) τc⁻¹ ω)
    ▸ continuous_const.mul (Real.continuous_maternSpectralDensity 1 (1 / 2) (inv_pos.mpr hτc))

/-- `L¹(ℝ)` integrability of `ouSpectral σ τ_c` for `0 < τ_c`. -/
theorem integrable_ouSpectral (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) : Integrable (ouSpectral σ τc) := by
  have hint := Real.integrable_maternSpectralDensity (E := ℝ) (ν := 1 / 2) (a := τc⁻¹)
    (by norm_num) (inv_pos.mpr hτc)
  rw [Module.finrank_self] at hint
  exact (funext (ouSpectral_eq_maternSpectralDensity σ hτc) :
      ouSpectral σ τc = fun ω ↦ 2 * Real.pi * σ ^ 2 * Real.maternSpectralDensity 1 (1 / 2) τc⁻¹ ω)
    ▸ hint.const_mul (2 * Real.pi * σ ^ 2)

/-- Physics-normalized Fourier transform of `ouTemporalKernel` for `0 < τ_c`. -/
theorem fourierPhys_ouTemporalKernel (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) (ω : ℝ) :
    MeasureTheory.fourierPhys (fun τ : ℝ ↦ (ouTemporalKernel σ τc τ : ℂ)) ω =
      (ouSpectral σ τc ω : ℂ) := by
  have hm := Real.integral_cexp_neg_inner_mul_maternCorrelation (E := ℝ) (ν := 1 / 2)
    (a := τc⁻¹) (by norm_num) (inv_pos.mpr hτc) ω
  rw [Module.finrank_self, Nat.cast_one, Real.rpow_neg_one, Complex.real_smul,
    Complex.ofReal_inv] at hm
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpt : (fun τ : ℝ ↦ Complex.exp (-Complex.I * (⟪τ, ω⟫_ℝ : ℂ)) *
        (ouTemporalKernel σ τc τ : ℂ)) = fun τ ↦ (σ ^ 2 : ℂ) *
          (Complex.exp (-(⟪ω, τ⟫_ℝ : ℂ) * Complex.I) *
            (Real.maternCorrelation (1 / 2) τc⁻¹ τ : ℂ)) := by
    ext τ
    rw [ouTemporalKernel_eq_matern_one_half σ hτc τ, Complex.ofReal_mul, Complex.ofReal_pow,
      show -Complex.I * (⟪τ, ω⟫_ℝ : ℂ) = -(⟪ω, τ⟫_ℝ : ℂ) * Complex.I by
        rw [real_inner_comm]; ring]; ring
  rw [MeasureTheory.fourierPhys_apply, hpt, integral_const_mul,
    show (∫ τ : ℝ, Complex.exp (-(⟪ω, τ⟫_ℝ : ℂ) * Complex.I) *
        (Real.maternCorrelation (1 / 2) τc⁻¹ τ : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * (Real.maternSpectralDensity 1 (1 / 2) τc⁻¹ ω : ℂ) from by
      rw [← hm, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul],
    ouSpectral_eq_maternSpectralDensity σ hτc ω]; push_cast; ring

/-- Physics-normalized inverse Fourier transform of `ouSpectral`, recovering `ouTemporalKernel`.
-/
theorem fourierPhysInv_ouSpectral (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun ω : ℝ ↦ (ouSpectral σ τc ω : ℂ)) τ =
      (ouTemporalKernel σ τc τ : ℂ) := by
  have hm := Real.integral_cexp_inner_mul_maternSpectralDensity (E := ℝ) (ν := 1 / 2)
    (a := τc⁻¹) (by norm_num) (inv_pos.mpr hτc) τ
  rw [Module.finrank_self] at hm
  have hpt : (fun ω : ℝ ↦ Complex.exp (Complex.I * (⟪ω, τ⟫_ℝ : ℂ)) * (ouSpectral σ τc ω : ℂ)) =
      fun ω : ℝ ↦ ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) *
        (Complex.exp ((⟪ω, τ⟫_ℝ : ℂ) * Complex.I) *
          (Real.maternSpectralDensity 1 (1 / 2) τc⁻¹ ω : ℂ)) := by
    ext ω; rw [ouSpectral_eq_maternSpectralDensity σ hτc ω, Complex.ofReal_mul,
      show Complex.I * (⟪ω, τ⟫_ℝ : ℂ) = (⟪ω, τ⟫_ℝ : ℂ) * Complex.I by ring]; push_cast; ring
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne'
  rw [MeasureTheory.fourierPhysInv_apply, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
    Complex.real_smul, Complex.ofReal_inv, hpt, integral_const_mul, hm,
    ouTemporalKernel_eq_matern_one_half σ hτc τ]; push_cast; field_simp [h2pi]

/-- Admissibility (`IsCovarianceKernel`) of the temporal Ornstein–Uhlenbeck kernel
`ouTemporalKernel` for `0 < τ_c`. -/
theorem isCovarianceKernel_ouTemporalKernel (σ : ℝ) {τc : ℝ} (hτc : 0 < τc) :
    ProbabilityTheory.IsCovarianceKernel (stationaryLagKernel (ouTemporalKernel σ τc)) :=
  (isNonnegDefinite_iff_isCovarianceKernel fun t₁ t₂ ↦ by
    simp [stationaryLagKernel_apply, ouTemporalKernel_apply, abs_sub_comm]).mp
    ((isNonnegDefinite_stationaryLagKernel_iff fun τ ↦ by simp [ouTemporalKernel_apply]).mpr
      ((funext fun τ ↦ by rw [fourierPhysInv_ouSpectral σ hτc τ, Complex.ofReal_re] :
          (fun τ : ℝ ↦ ((MeasureTheory.fourierPhysInv
            (fun ω : ℝ ↦ (ouSpectral σ τc ω : ℂ)) τ).re : ℂ)) =
            fun τ ↦ (ouTemporalKernel σ τc τ : ℂ)) ▸
        (MeasureTheory.isPositiveDefiniteSub_fourierPhysInv_of_nonneg
          (ouSpectral_nonneg σ hτc) (integrable_ouSpectral σ hτc)).re))

/-- Strict positive definiteness (`IsPosDefinite`) of the temporal Ornstein–Uhlenbeck kernel for
`σ ≠ 0` and `0 < τ_c`. -/
theorem isPosDefinite_ouTemporalKernel {σ τc : ℝ} (hσ : σ ≠ 0) (hτc : 0 < τc) :
    IsPosDefinite (stationaryLagKernel (ouTemporalKernel σ τc)) :=
  (isPosDefinite_stationaryLagKernel_iff fun τ ↦ by simp [ouTemporalKernel_apply]).mpr
    ((funext fun τ ↦ by rw [fourierPhysInv_ouSpectral σ hτc τ, Complex.ofReal_re] :
        (fun τ : ℝ ↦ ((MeasureTheory.fourierPhysInv
          (fun ω : ℝ ↦ (ouSpectral σ τc ω : ℂ)) τ).re : ℂ)) =
          fun τ ↦ (ouTemporalKernel σ τc τ : ℂ)) ▸
      (MeasureTheory.isStrictlyPositiveDefiniteSub_fourierPhysInv_of_nonneg
        (ouSpectral_nonneg σ hτc) (integrable_ouSpectral σ hτc) (continuous_ouSpectral σ hτc)
        ⟨0, ouSpectral_pos hσ hτc 0⟩).re)

/-- General dispersed Ornstein–Uhlenbeck space-time spectral density
`C̃(k, ω) = 2 σ₀² A(k) (B(k) / τ̃_c) / ((B(k) / τ̃_c)² + ω²)`. -/
def ouDispersedSpectral (d : ℕ) (σ₀ τc : ℝ) (A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) : ℝ :=
  2 * σ₀ ^ 2 * A k * (B k / τc) / ((B k / τc) ^ 2 + ω ^ 2)

theorem ouDispersedSpectral_def (d : ℕ) (σ₀ τc : ℝ) (A B : EuclideanSpace ℝ (Fin d) → ℝ) :
    ouDispersedSpectral d σ₀ τc A B =
      fun k ω ↦ 2 * σ₀ ^ 2 * A k * (B k / τc) / ((B k / τc) ^ 2 + ω ^ 2) := by rfl

@[simp] theorem ouDispersedSpectral_apply (d : ℕ) (σ₀ τc : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → ℝ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ouDispersedSpectral d σ₀ τc A B k ω =
      2 * σ₀ ^ 2 * A k * (B k / τc) / ((B k / τc) ^ 2 + ω ^ 2) := by rfl

/-- Reparameterization of `ouDispersedSpectral` as `ouSpectral` with dispersed variance
`σ(k)² = σ₀² A(k)` and correlation time `τ_c(k) = τ̃_c / B(k)`. -/
theorem ouDispersedSpectral_eq_ouSpectral (d : ℕ) (σ₀ τc : ℝ)
    (A B : EuclideanSpace ℝ (Fin d) → ℝ) {k : EuclideanSpace ℝ (Fin d)} (hA : 0 ≤ A k) (ω : ℝ) :
    ouDispersedSpectral d σ₀ τc A B k ω = ouSpectral (σ₀ * √(A k)) (τc / B k) ω := by
  simp only [ouDispersedSpectral_apply, ouSpectral_apply, mul_pow, Real.sq_sqrt hA,
    div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- Non-negativity of `ouDispersedSpectral` for `0 < τ_c`, `0 ≤ A(k)`, and `0 ≤ B(k)`. -/
theorem ouDispersedSpectral_nonneg (d : ℕ) (σ₀ : ℝ) {τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} (hτc : 0 < τc) (hA : ∀ k, 0 ≤ A k)
    (hB : ∀ k, 0 ≤ B k) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    0 ≤ ouDispersedSpectral d σ₀ τc A B k ω := by
  rw [ouDispersedSpectral_apply]; have := hA k; have := hB k; positivity

/-- Continuity of `ouDispersedSpectral` on `ℝ^d × ℝ` when `A`, `B` are continuous, `0 < τ_c`,
and `0 < B(k)`. -/
theorem continuous_ouDispersedSpectral (d : ℕ) (σ₀ : ℝ) {τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} (hτc : 0 < τc) (hA : Continuous A) (hB : Continuous B)
    (hBpos : ∀ k, 0 < B k) :
    Continuous (Function.uncurry (ouDispersedSpectral d σ₀ τc A B)) :=
  Continuous.div
    ((continuous_const.mul (hA.comp continuous_fst)).mul ((hB.comp continuous_fst).div_const τc))
    ((((hB.comp continuous_fst).div_const τc).pow 2).add (continuous_snd.pow 2))
    fun p ↦ (by have := div_pos (hBpos p.1) hτc; positivity :
      0 < (B p.1 / τc) ^ 2 + p.2 ^ 2).ne'

/-- Temporal Fourier mode of `ouDispersedSpectral`
(`IFT_ω[ouDispersedSpectral](k, τ) = σ₀² A(k) exp(-|τ| B(k) / τ̃_c)`). -/
theorem temporalFourierMode_ouDispersedSpectral (d : ℕ) (σ₀ : ℝ) {τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} (hτc : 0 < τc) {k : EuclideanSpace ℝ (Fin d)}
    (hA : 0 ≤ A k) (hB : 0 < B k) (τ : ℝ) :
    temporalFourierMode (fun k' ω ↦ (ouDispersedSpectral d σ₀ τc A B k' ω : ℂ)) k τ =
      ((σ₀ ^ 2 * A k * Real.exp (-|τ| * B k / τc) : ℝ) : ℂ) := by
  have hspec : (fun ω : ℝ ↦ (ouDispersedSpectral d σ₀ τc A B k ω : ℂ)) =
      fun ω ↦ (ouSpectral (σ₀ * √(A k)) (τc / B k) ω : ℂ) :=
    funext fun ω ↦ congrArg Complex.ofReal (ouDispersedSpectral_eq_ouSpectral d σ₀ τc A B hA ω)
  rw [temporalFourierMode_apply, hspec, fourierPhysInv_ouSpectral _ (div_pos hτc hB) τ,
    ouTemporalKernel_apply, mul_pow, Real.sq_sqrt hA]
  congr 2; field_simp [hB.ne', hτc.ne']

/-- Space-time `L¹(ℝ^d × ℝ)` integrability of `ouDispersedSpectral` whenever `A` is integrable on
`ℝ^d`, `A`, `B` are continuous, `0 ≤ A`, `0 < B`, and `0 < τ_c`. -/
theorem integrable_ouDispersedSpectral (d : ℕ) (σ₀ : ℝ) {τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} (hτc : 0 < τc) (hA_cont : Continuous A)
    (hB_cont : Continuous B) (hA_nn : ∀ k, 0 ≤ A k) (hB_pos : ∀ k, 0 < B k)
    (hA_int : Integrable A) :
    Integrable (Function.uncurry (ouDispersedSpectral d σ₀ τc A B)) := by
  have hcont := continuous_ouDispersedSpectral d σ₀ hτc hA_cont hB_cont hB_pos
  have hω : ∀ k, Integrable (ouDispersedSpectral d σ₀ τc A B k) := fun k ↦
    (funext (ouDispersedSpectral_eq_ouSpectral d σ₀ τc A B (hA_nn k))) ▸
      integrable_ouSpectral _ (div_pos hτc (hB_pos k))
  rw [integrable_uncurry_iff_integrable_temporalFourierMode_zero d hcont.measurable
    (ouDispersedSpectral_nonneg d σ₀ hτc hA_nn fun k ↦ (hB_pos k).le) hω]
  have hmode0 : (fun k : EuclideanSpace ℝ (Fin d) ↦
      (temporalFourierMode (fun k' ω ↦ (ouDispersedSpectral d σ₀ τc A B k' ω : ℂ)) k 0).re) =
      fun k ↦ σ₀ ^ 2 * A k := funext fun k ↦ by
    rw [temporalFourierMode_ouDispersedSpectral d σ₀ hτc (hA_nn k) (hB_pos k) 0,
      Complex.ofReal_re]; simp
  exact hmode0 ▸ hA_int.const_mul (σ₀ ^ 2)

private lemma spacetimeIFT_ouDispersed_radial {d : ℕ} {σ₀ τc : ℝ} {A B : ℝ → ℝ}
    {C : ℝ → ℝ → ℝ} (hτc : 0 < τc)
    (hA_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ A ‖x‖)
    (hB_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ B ‖x‖)
    (hA_nn : ∀ x, 0 ≤ x → 0 ≤ A x) (hB_pos : ∀ x, 0 ≤ x → 0 < B x)
    (hA_int : Integrable fun x : EuclideanSpace ℝ (Fin d) ↦ A ‖x‖)
    (hIFT : ∀ r τ, MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        (ouTemporalMode σ₀ τc A B ‖k‖ τ : ℂ)) r = (C ‖r‖ τ : ℂ))
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ouDispersedSpectral d σ₀ τc
      (fun x ↦ A ‖x‖) (fun x ↦ B ‖x‖) k ω : ℂ)) r τ = (C ‖r‖ τ : ℂ) := by
  have hint := integrable_ouDispersedSpectral d σ₀ hτc hA_cont hB_cont
    (fun k ↦ hA_nn ‖k‖ (norm_nonneg k)) (fun k ↦ hB_pos ‖k‖ (norm_nonneg k)) hA_int
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦
      temporalFourierMode (fun k' ω ↦ (ouDispersedSpectral d σ₀ τc
        (fun x ↦ A ‖x‖) (fun x ↦ B ‖x‖) k' ω : ℂ)) k τ) =
      fun k ↦ (ouTemporalMode σ₀ τc A B ‖k‖ τ : ℂ) := funext fun k ↦ by
    rw [temporalFourierMode_ouDispersedSpectral d σ₀ hτc
      (hA_nn ‖k‖ (norm_nonneg k)) (hB_pos ‖k‖ (norm_nonneg k)) τ, ouTemporalMode_apply]
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d hint.ofReal r τ, hmode, hIFT r τ]

private lemma isCovarianceKernel_ouDispersed {d : ℕ} {σ₀ τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → ℝ → ℝ} (hτc : 0 < τc)
    (hA_cont : Continuous A) (hB_cont : Continuous B) (hA_nn : ∀ k, 0 ≤ A k)
    (hB_pos : ∀ k, 0 < B k) (hA_int : Integrable A)
    (hIFT : ∀ r τ, spacetimeIFT d
      (fun k ω ↦ (ouDispersedSpectral d σ₀ τc A B k ω : ℂ)) r τ = (C ‖r‖ τ : ℂ)) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦ C ‖r‖ τ) :=
  (funext₂ fun r τ ↦ by rw [hIFT r τ, Complex.ofReal_re] :
      (fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦ (spacetimeIFT d
        (fun k ω ↦ (ouDispersedSpectral d σ₀ τc A B k ω : ℂ)) r τ).re) = fun r τ ↦ C ‖r‖ τ)
    ▸ isCovarianceKernel_spacetimeIFT_of_nonneg d
        (ouDispersedSpectral_nonneg d σ₀ hτc hA_nn fun k ↦ (hB_pos k).le)
        (integrable_ouDispersedSpectral d σ₀ hτc hA_cont hB_cont hA_nn hB_pos hA_int)

private lemma isPosDefinite_ouDispersed {d : ℕ} {σ₀ τc : ℝ}
    {A B : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → ℝ → ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (hA_cont : Continuous A) (hB_cont : Continuous B) (hA_nn : ∀ k, 0 ≤ A k)
    (hB_pos : ∀ k, 0 < B k) (hA_int : Integrable A) (hA0 : 0 < A 0)
    (hIFT : ∀ r τ, spacetimeIFT d
      (fun k ω ↦ (ouDispersedSpectral d σ₀ τc A B k ω : ℂ)) r τ = (C ‖r‖ τ : ℂ)) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦ C ‖r‖ τ) :=
  (funext₂ fun r τ ↦ by rw [hIFT r τ, Complex.ofReal_re] :
      (fun (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) ↦ (spacetimeIFT d
        (fun k ω ↦ (ouDispersedSpectral d σ₀ τc A B k ω : ℂ)) r τ).re) = fun r τ ↦ C ‖r‖ τ)
    ▸ isPosDefinite_spacetimeIFT_of_pos d
        (ouDispersedSpectral_nonneg d σ₀ hτc hA_nn fun k ↦ (hB_pos k).le)
        (integrable_ouDispersedSpectral d σ₀ hτc hA_cont hB_cont hA_nn hB_pos hA_int)
        (continuous_ouDispersedSpectral d σ₀ hτc hA_cont hB_cont hB_pos)
        ⟨0, 0, by rw [ouDispersedSpectral_apply]; have := hB_pos 0; positivity⟩

/-- Gaussian Hankel integral (`Gradshteyn–Ryzhik 6.631.4` used in `\label{eq:o-u-k-square}`). -/
theorem hankel_integral_exp_neg_mul_sq {ν α r : ℝ} (hν : -1 < ν) (hα : 0 < α) (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), k ^ (ν + 1) * Real.besselJ ν (r * k) * Real.exp (-α * k ^ 2) =
      r ^ ν / (2 * α) ^ (ν + 1) * Real.exp (-r ^ 2 / (4 * α)) :=
  PaperLib.Real.integral_rpow_mul_besselJ_mul_exp_neg_mul_sq hr hα hν

/-- Spatial inverse Fourier transform of the quadratic-dispersion Ornstein–Uhlenbeck mode
`ouTemporalMode`, yielding `ouQuadKernel`. -/
theorem fourierPhysInv_ouTemporalMode_quad (d : ℕ) (σ₀ : ℝ) {τc a b β : ℝ} (hτc : 0 < τc)
    (hb : 0 ≤ b) (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        (ouTemporalMode σ₀ τc (fun x ↦ Real.exp (-β * x ^ 2))
          (fun x ↦ a + b * x ^ 2) ‖k‖ τ : ℂ)) r =
      (ouQuadKernel d σ₀ τc a b β ‖r‖ τ : ℂ) := by
  set α : ℝ := β + b * |τ| / τc
  have hα : 0 < α := by dsimp [α]; positivity
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦
      (ouTemporalMode σ₀ τc (fun x ↦ Real.exp (-β * x ^ 2))
        (fun x ↦ a + b * x ^ 2) ‖k‖ τ : ℂ)) =
      ((σ₀ ^ 2 * Real.exp (-a * |τ| / τc) : ℝ) : ℂ) •
        fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(α : ℂ) * (‖k‖ ^ 2 : ℂ)) := by
    ext k; rw [ouTemporalMode_apply, Pi.smul_apply, smul_eq_mul,
      show Complex.exp (-(α : ℂ) * (‖k‖ ^ 2 : ℂ)) = (Real.exp (-α * ‖k‖ ^ 2) : ℂ) from by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          ← Complex.ofReal_exp],
      ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 3; dsimp [α]; ring
  rw [hmode, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq (E := EuclideanSpace ℝ (Fin d))
      (a := (α : ℂ)) (by simpa using hα) r, finrank_euclideanSpace_fin,
    show ((4 * Real.pi : ℂ) * (α : ℂ)) ^ (-(d : ℂ) / 2) =
        (((4 * Real.pi * α) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) from by
      rw [show (4 * Real.pi : ℂ) * (α : ℂ) = ((4 * Real.pi * α : ℝ) : ℂ) by push_cast; ring,
        show -(d : ℂ) / 2 = ((-((d : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity)],
    show Complex.exp (-((‖r‖ ^ 2 : ℂ) / (4 * (α : ℂ)))) =
        (Real.exp (-‖r‖ ^ 2 / (4 * α)) : ℂ) from by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp, neg_div],
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [ouQuadKernel_def, Real.rpow_neg (by positivity),
    show (4 * Real.pi * α) ^ ((d : ℝ) / 2) =
        (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * b * |τ| / τc + 2 * β) ^ ((d : ℝ) / 2) from by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; dsimp [α]; ring]
  dsimp [α]; ring

/-- Space-time inverse Fourier transform of the quadratic-dispersion Ornstein–Uhlenbeck spectral
density, recovering `ouQuadKernel`. -/
theorem ouQuadKernel_eq_spacetimeIFT (d : ℕ) (σ₀ : ℝ) {τc a b β : ℝ} (hτc : 0 < τc)
    (ha : 0 < a) (hb : 0 ≤ b) (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ouDispersedSpectral d σ₀ τc
        (fun x ↦ Real.exp (-β * ‖x‖ ^ 2)) (fun x ↦ a + b * ‖x‖ ^ 2) k ω : ℂ)) r τ =
      (ouQuadKernel d σ₀ τc a b β ‖r‖ τ : ℂ) :=
  spacetimeIFT_ouDispersed_radial hτc (by fun_prop) (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ by positivity) (integrable_exp_neg_mul_norm_sq hβ)
    (fourierPhysInv_ouTemporalMode_quad d σ₀ hτc hb hβ) r τ

/-- Hankel integral representation (`\label{eq:invcovft-O-U}` → `\label{eq:o-u-k-square}`) of
`ouQuadKernel` for `1 ≤ d` and `0 < r`. -/
theorem ouQuadKernel_eq_hankel {d : ℕ} (hd : 1 ≤ d) (σ₀ : ℝ) {τc : ℝ} (a : ℝ) {b β r : ℝ}
    (hτc : 0 < τc) (hb : 0 ≤ b) (hβ : 0 < β) (hr : 0 < r) (τ : ℝ) :
    ouQuadKernel d σ₀ τc a b β r τ =
      (σ₀ ^ 2 * Real.exp (-a * |τ| / τc) / ((2 * Real.pi) ^ ((d : ℝ) / 2) *
          r ^ ((d : ℝ) / 2 - 1))) *
        ∫ k in Ioi (0 : ℝ), k ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) (r * k) *
          Real.exp (-(β + b * |τ| / τc) * k ^ 2) := by
  have hν : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hI := hankel_integral_exp_neg_mul_sq hν (by positivity : 0 < β + b * |τ| / τc) hr
  rw [show ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 by ring] at hI
  rw [hI, ouQuadKernel_def, show 2 * (β + b * |τ| / τc) = 2 * b * |τ| / τc + 2 * β by ring,
    show -(r ^ 2) / (4 * (β + b * |τ| / τc)) = -r ^ 2 / (4 * (β + b * |τ| / τc)) by ring]
  field_simp [(Real.rpow_pos_of_pos hr _).ne']

/-- Spatial marginal covariance of `ouQuadKernel`. -/
theorem ouQuadKernel_spatialMarginal (d : ℕ) (σ₀ τc a b : ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    spatialMarginal (ouQuadKernel d σ₀ τc a b β) r =
      σ₀ ^ 2 / (4 * Real.pi * β) ^ ((d : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * β)) := by
  rw [spatialMarginal_apply, ouQuadKernel_def]
  simp only [abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one, add_zero, zero_add]
  rw [div_mul_div_comm, ← Real.mul_rpow (by positivity) (by positivity),
    show 2 * Real.pi * (2 * β) = 4 * Real.pi * β by ring]; ring

/-- Temporal marginal covariance of `ouQuadKernel`. -/
theorem ouQuadKernel_temporalMarginal (d : ℕ) (σ₀ : ℝ) {τc : ℝ} (a : ℝ) {b β : ℝ}
    (hτc : 0 < τc) (hb : 0 ≤ b) (hβ : 0 < β) (τ : ℝ) :
    temporalMarginal (ouQuadKernel d σ₀ τc a b β) τ =
      σ₀ ^ 2 * (1 + b * |τ| / (β * τc)) ^ (-((d : ℝ) / 2)) /
        (4 * Real.pi * β) ^ ((d : ℝ) / 2) * Real.exp (-a * |τ| / τc) := by
  rw [temporalMarginal_apply, ouQuadKernel_def]
  have hfac : 0 < 1 + b * |τ| / (β * τc) := by positivity
  rw [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero,
    show 2 * b * |τ| / τc + 2 * β = (2 * β) * (1 + b * |τ| / (β * τc)) by
      field_simp [hβ.ne', hτc.ne']; ring,
    Real.mul_rpow (by positivity) hfac.le, div_mul_div_comm, ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity),
    show 2 * Real.pi * (2 * β) = 4 * Real.pi * β by ring, Real.rpow_neg hfac.le]
  field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * β) _).ne',
    (Real.rpow_pos_of_pos hfac _).ne']

/-- Admissibility (`IsCovarianceKernel`) of the quadratic-dispersion Ornstein–Uhlenbeck kernel. -/
theorem isCovarianceKernel_ouQuadKernel (d : ℕ) (σ₀ : ℝ) {τc a b β : ℝ} (hτc : 0 < τc)
    (ha : 0 < a) (hb : 0 ≤ b) (hβ : 0 < β) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ ouQuadKernel d σ₀ τc a b β ‖r‖ τ)) :=
  isCovarianceKernel_ouDispersed hτc (by fun_prop) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ by positivity) (integrable_exp_neg_mul_norm_sq hβ)
    (ouQuadKernel_eq_spacetimeIFT d σ₀ hτc ha hb hβ)

/-- Strict positive definiteness (`IsPosDefinite`) of the quadratic-dispersion Ornstein–Uhlenbeck
kernel whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_ouQuadKernel (d : ℕ) {σ₀ τc a b β : ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (ha : 0 < a) (hb : 0 ≤ b) (hβ : 0 < β) :
    IsPosDefinite (spatiotemporalLagKernel d (fun r τ ↦ ouQuadKernel d σ₀ τc a b β ‖r‖ τ)) :=
  isPosDefinite_ouDispersed hσ₀ hτc (by fun_prop) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ by positivity) (integrable_exp_neg_mul_norm_sq hβ) (Real.exp_pos _)
    (ouQuadKernel_eq_spacetimeIFT d σ₀ hτc ha hb hβ)

/-- Spatial inverse Fourier transform of the linear-dispersion Ornstein–Uhlenbeck mode
`ouTemporalMode`, yielding `ouLinKernel`. -/
theorem fourierPhysInv_ouTemporalMode_lin (d : ℕ) (σ₀ : ℝ) {τc a ξ β : ℝ} (hτc : 0 < τc)
    (hξ : 0 ≤ ξ) (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        (ouTemporalMode σ₀ τc (fun x ↦ Real.exp (-β * x))
          (fun x ↦ a + ξ * x) ‖k‖ τ : ℂ)) r =
      (ouLinKernel d σ₀ τc a ξ β ‖r‖ τ : ℂ) := by
  set α : ℝ := β + ξ * |τ| / τc
  have hα : 0 < α := by dsimp [α]; positivity
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦
      (ouTemporalMode σ₀ τc (fun x ↦ Real.exp (-β * x))
        (fun x ↦ a + ξ * x) ‖k‖ τ : ℂ)) =
      ((σ₀ ^ 2 * Real.exp (-a * |τ| / τc) : ℝ) : ℂ) •
        fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-(α : ℂ) * (‖k‖ : ℂ)) := by
    ext k; rw [ouTemporalMode_apply, Pi.smul_apply, smul_eq_mul,
      show Complex.exp (-(α : ℂ) * (‖k‖ : ℂ)) = (Real.exp (-α * ‖k‖) : ℂ) from by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp],
      ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 3; dsimp [α]; ring
  rw [hmode, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm (E := EuclideanSpace ℝ (Fin d))
      (a := (α : ℂ)) (by simpa using hα) r, finrank_euclideanSpace_fin,
    Real.rpow_neg Real.pi_pos.le, complex_sq_add_rpow_neg_half d hα ‖r‖, add_comm (α ^ 2)]
  simp only [← Complex.ofReal_mul]; congr 1; rw [ouLinKernel_def]; dsimp only [α]
  field_simp [hτc.ne', (Real.rpow_pos_of_pos Real.pi_pos _).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < ‖r‖ ^ 2 + (β + ξ * |τ| / τc) ^ 2) _).ne']

/-- Space-time inverse Fourier transform of the linear-dispersion Ornstein–Uhlenbeck spectral
density, recovering `ouLinKernel`. -/
theorem ouLinKernel_eq_spacetimeIFT (d : ℕ) (σ₀ : ℝ) {τc a ξ β : ℝ} (hτc : 0 < τc)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ouDispersedSpectral d σ₀ τc
        (fun x ↦ Real.exp (-β * ‖x‖)) (fun x ↦ a + ξ * ‖x‖) k ω : ℂ)) r τ =
      (ouLinKernel d σ₀ τc a ξ β ‖r‖ τ : ℂ) :=
  spacetimeIFT_ouDispersed_radial hτc (by fun_prop) (by fun_prop)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ hx ↦ by positivity) (integrable_exp_neg_mul_norm hβ)
    (fourierPhysInv_ouTemporalMode_lin d σ₀ hτc hξ hβ) r τ

/-- Spatial marginal covariance of `ouLinKernel`. -/
theorem ouLinKernel_spatialMarginal (d : ℕ) (σ₀ : ℝ) {τc : ℝ} (a ξ β r : ℝ) (hτc : 0 < τc) :
    spatialMarginal (ouLinKernel d σ₀ τc a ξ β) r =
      (σ₀ ^ 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (β / (r ^ 2 + β ^ 2) ^ (((d : ℝ) + 1) / 2)) := by
  rw [spatialMarginal_apply, ouLinKernel_def]
  simp only [abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one, add_zero]; field_simp [hτc.ne']

/-- Temporal marginal covariance of `ouLinKernel`. -/
theorem ouLinKernel_temporalMarginal (d : ℕ) (σ₀ : ℝ) {τc : ℝ} (a : ℝ) {ξ β : ℝ}
    (hτc : 0 < τc) (hξ : 0 ≤ ξ) (hβ : 0 < β) (τ : ℝ) :
    temporalMarginal (ouLinKernel d σ₀ τc a ξ β) τ =
      (σ₀ ^ 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        (Real.exp (-a * |τ| / τc) / (β + ξ * |τ| / τc) ^ d) := by
  rw [temporalMarginal_apply, ouLinKernel_def]
  set α : ℝ := β + ξ * |τ| / τc
  have hα : 0 < α := by dsimp [α]; positivity
  rw [zero_pow two_ne_zero, zero_add, sq_rpow_add_div_two d 1 Nat.cast_one.symm hα.le, pow_succ,
    show β * τc + ξ * |τ| = τc * α by dsimp [α]; field_simp [hτc.ne']]
  field_simp [hτc.ne', hα.ne']; rw [pow_succ' α d]; ring

/-- Admissibility (`IsCovarianceKernel`) of the linear-dispersion Ornstein–Uhlenbeck kernel. -/
theorem isCovarianceKernel_ouLinKernel (d : ℕ) (σ₀ : ℝ) {τc a ξ β : ℝ} (hτc : 0 < τc)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hβ : 0 < β) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d
      (fun r τ ↦ ouLinKernel d σ₀ τc a ξ β ‖r‖ τ)) :=
  isCovarianceKernel_ouDispersed hτc (by fun_prop) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ by have := norm_nonneg k; positivity) (integrable_exp_neg_mul_norm hβ)
    (ouLinKernel_eq_spacetimeIFT d σ₀ hτc ha hξ hβ)

/-- Strict positive definiteness (`IsPosDefinite`) of the linear-dispersion Ornstein–Uhlenbeck
kernel whenever `σ₀ ≠ 0`. -/
theorem isPosDefinite_ouLinKernel (d : ℕ) {σ₀ τc a ξ β : ℝ} (hσ₀ : σ₀ ≠ 0) (hτc : 0 < τc)
    (ha : 0 < a) (hξ : 0 ≤ ξ) (hβ : 0 < β) :
    IsPosDefinite (spatiotemporalLagKernel d (fun r τ ↦ ouLinKernel d σ₀ τc a ξ β ‖r‖ τ)) :=
  isPosDefinite_ouDispersed hσ₀ hτc (by fun_prop) (by fun_prop) (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ by have := norm_nonneg k; positivity) (integrable_exp_neg_mul_norm hβ)
    (Real.exp_pos _) (ouLinKernel_eq_spacetimeIFT d σ₀ hτc ha hξ hβ)

end Papers.arxiv_2302_09580

end
