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

public import Papers.arxiv_2302_09580.TemporalLDHOInversion
public import PaperLib.Analysis.Fourier.BesselHankel.ComplexIntegrals

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure

/-!
# Quadratic-Dispersion Spatiotemporal LDHO Covariance Kernels

Dispersion-matched spectral admissibility, radial Hankel–Bessel and Gaussian inverse Fourier
identities, exact space-time Fourier inversions across the underdamped, overdamped, and critically
damped regimes, strict positive definiteness, zero-lag marginal kernels, separable `b = 0`
reductions, the very-large-relaxation-time (`τ̃_c → ∞`) limit and its covariance admissibility,
and the `ω̃_d → 0⁺` critical-damping limit for the quadratic-dispersion linear damped harmonic
oscillator (LDHO) covariance kernels, proved under standard Lean axioms.

## Main declarations

* **Spectral admissibility and radial identities**:
  `quadDispersionB_pos`, `quadDispersionA_pos`, `ldhoQuadSpectralRadial_eq_dispersed`,
  `ldhoQuadSpectralRadial_nonneg`, `ldhoQuadSpectralRadial_pos`, `ldhoQuadSpectralRadial_even`,
  `continuous_ldhoQuadSpectralRadial`, `continuous_ldhoQuadSpectralRadial_norm`,
  `temporalFourierMode_ldhoQuadSpectral_under`, `temporalFourierMode_ldhoQuadSpectral_over`,
  `temporalFourierMode_ldhoQuadSpectral_crit`, `integrable_ldhoQuadSpectralRadial`,
  `isCovarianceKernel_spacetimeIFT_ldhoQuad`, `isPosDefinite_spacetimeIFT_ldhoQuad`,
  `fourierPhys_radial_bessel`, `fourierPhysInv_radial_bessel`, `ldho_hankel_gaussian_integral`,
  `fourierPhysInv_gaussian_radial`, `laplacian_gaussian_radial`.
* **Underdamped kernel and VLRT limit**:
  `spacetimeIFT_ldhoQuadSpectral_under`, `isCovarianceKernel_ldhoQuadUnder`,
  `isPosDefinite_ldhoQuadUnder`, `ldhoQuadUnder_even`, `ldhoQuadUnder_tau_zero_interaction`,
  `ldhoQuadUnder_spatialMarginal`, `ldhoQuadUnder_temporalMarginal`,
  `ldhoQuadUnderPaper_temporalMarginal`, `ldhoQuadUnder_b_zero`, `tendsto_ldhoQuadUnder_atTop`,
  `ldhoQuadVLRT_even`, `ldhoQuadVLRT_b_zero`, `isCovarianceKernel_ldhoQuadVLRT`.
* **Overdamped and critically damped kernels**:
  `spacetimeIFT_ldhoQuadSpectral_over`, `isCovarianceKernel_ldhoQuadOver`,
  `isPosDefinite_ldhoQuadOver`, `ldhoQuadOver_even`, `ldhoQuadOver_spatialMarginal`,
  `ldhoQuadOver_temporalMarginal`, `ldhoQuadOver_b_zero`, `neg_laplacian_critGaussian_eq`,
  `spacetimeIFT_ldhoQuadSpectral_crit`, `isCovarianceKernel_ldhoQuadCrit`,
  `isPosDefinite_ldhoQuadCrit`, `ldhoQuadCrit_even`, `ldhoQuadCrit_spatialMarginal`,
  `ldhoQuadCrit_temporalMarginal`, `ldhoQuadCrit_b_zero`, `tendsto_ldhoQuadOver_nhdsGT_zero`.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  Section V.B–C,
  Theorems `theo:ldho-kernel-st-under`, `theo:ldho-kernel-st-over`, `theo:ldho-kernel-st-crit`,
  marginals, VLRT proposition, `ω̃_d → 0⁺` limit,
  and Appendix B.1–B.3.

## Formalization Notes

The Fourier-exact underdamped kernel `ldhoQuadUnder` and its temporal marginal have phase sign
`- d φ / 2` (matching `ldhoQuadVLRT` at `τ̃_c → ∞`), whereas the literal printed equations in
`IEEE-IT-22-0886-Final_Eprint.tex` swap the sign
of `g_im` (and use signed `ω̃₀ τ` in the VLRT limit); see `Papers/arxiv_2302_09580/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform InnerProductSpace Laplacian Real

/-! ### 1. Dispersion Matching, Spectral Admissibility, and Radial Identities -/

/-- Strict positivity `0 < 1 + b k²` of the quadratic dispersion function `B(k)` for `b ≥ 0`. -/
theorem quadDispersionB_pos {b : ℝ} (hb : 0 ≤ b) (k : ℝ) : 0 < quadDispersionB b k := by
  rw [quadDispersionB_apply]; positivity

/-- Strict positivity `0 < exp(-ε k²) (1 + b k²)` of `A(k)` for `b ≥ 0`. -/
theorem quadDispersionA_pos {b : ℝ} (hb : 0 ≤ b) (ε k : ℝ) :
    0 < quadDispersionA b ε k := by
  rw [quadDispersionA_apply]; exact mul_pos (Real.exp_pos _) (by positivity)

/-- Matching `ldhoQuadSpectralRadial` with `ldhoDispersedSpectral` for quadratic radial
dispersion functions `A(k) = exp(-ε k²)(1 + b k²)` and `B(k) = 1 + b k²`. -/
theorem ldhoQuadSpectralRadial_eq_dispersed (d : ℕ) (σ₀ ω₀ τc b ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω =
      ldhoDispersedSpectral d σ₀ ω₀ τc
        (fun k' ↦ quadDispersionA b ε ‖k'‖) (fun k' ↦ quadDispersionB b ‖k'‖) k ω := by
  rw [ldhoQuadSpectralRadial_apply, ldhoDispersedSpectral_apply, quadDispersionA_apply,
    quadDispersionB_apply]
  ring

/-- Non-negativity of the quadratic-dispersion LDHO spectral density for `b ≥ 0`. -/
theorem ldhoQuadSpectralRadial_nonneg (σ₀ ω₀ τc : ℝ) {b : ℝ} (hb : 0 ≤ b) (ε k ω : ℝ) :
    0 ≤ ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω := by
  rw [ldhoQuadSpectralRadial_apply]; positivity

private lemma ldhoQuadSpectralRadial_denom_pos {ω₀ τc b : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (k ω : ℝ) :
    0 < ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * (1 + b * k ^ 2) ^ 2) ^ 2 * (τc ^ 2 / (1 + b * k ^ 2) ^ 2) := by
  have hB : 0 < 1 + b * k ^ 2 := by positivity
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [zero_pow two_ne_zero, zero_add, zero_sub, neg_sq]
    exact mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos hω₀) (sq_pos_of_pos hB)))
      (div_pos (sq_pos_of_pos hτc) (sq_pos_of_pos hB))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hω) (by positivity)

/-- Strict positivity of `ldhoQuadSpectralRadial` when `σ₀ ≠ 0`, `0 < ω₀`, `0 < τ_c`, `0 ≤ b`. -/
theorem ldhoQuadSpectralRadial_pos {σ₀ ω₀ τc b : ℝ} (hσ₀ : σ₀ ≠ 0) (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (ε k ω : ℝ) :
    0 < ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω := by
  rw [ldhoQuadSpectralRadial_apply]
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hσ₀) (by positivity)) (Real.exp_pos _))
    (ldhoQuadSpectralRadial_denom_pos hω₀ hτc hb k ω)

/-- Joint continuity of `(k, ω) ↦ ldhoQuadSpectralRadial σ₀ ω₀ τ_c b ε k ω` on `ℝ × ℝ`. -/
theorem continuous_ldhoQuadSpectralRadial (σ₀ : ℝ) {ω₀ τc b : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (ε : ℝ) :
    Continuous (Function.uncurry fun k ω ↦ ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω) := by
  have hB_ne : ∀ p : ℝ × ℝ, (1 + b * p.1 ^ 2) ^ 2 ≠ 0 := fun p ↦
    pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + b * p.1 ^ 2).ne'
  have hden : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 2 +
      (p.2 ^ 2 - ω₀ ^ 2 * (1 + b * p.1 ^ 2) ^ 2) ^ 2 * (τc ^ 2 / (1 + b * p.1 ^ 2) ^ 2) :=
    (continuous_snd.pow 2).add ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.2 ^ 2 - ω₀ ^ 2 * (1 + b * p.1 ^ 2) ^ 2) ^ 2).mul
        (continuous_const.div (by fun_prop) hB_ne))
  have hnum : Continuous fun p : ℝ × ℝ ↦
      σ₀ ^ 2 * (1 + b * p.1 ^ 2) * Real.exp (-ε * p.1 ^ 2) := by fun_prop
  rw [show (Function.uncurry fun k ω ↦ ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω) =
      fun p : ℝ × ℝ ↦ (σ₀ ^ 2 * (1 + b * p.1 ^ 2) * Real.exp (-ε * p.1 ^ 2)) /
        (p.2 ^ 2 + (p.2 ^ 2 - ω₀ ^ 2 * (1 + b * p.1 ^ 2) ^ 2) ^ 2 *
          (τc ^ 2 / (1 + b * p.1 ^ 2) ^ 2)) by
    ext ⟨k, ω⟩; simp [ldhoQuadSpectralRadial_apply]]
  exact hnum.div hden fun p ↦ (ldhoQuadSpectralRadial_denom_pos hω₀ hτc hb p.1 p.2).ne'

/-- Joint continuity of `(k, ω) ↦ ldhoQuadSpectralRadial σ₀ ω₀ τ_c b ε ‖k‖ ω` on `ℝ^d × ℝ`. -/
theorem continuous_ldhoQuadSpectralRadial_norm (d : ℕ) (σ₀ : ℝ) {ω₀ τc b : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (ε : ℝ) :
    Continuous (Function.uncurry fun (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) ↦
      ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω) :=
  (continuous_ldhoQuadSpectralRadial σ₀ hω₀ hτc hb ε).comp (continuous_norm.prodMap continuous_id)

/-- Even symmetry of `ldhoQuadSpectralRadial` in `(k, ω)`. -/
theorem ldhoQuadSpectralRadial_even (σ₀ ω₀ τc b ε k ω : ℝ) :
    ldhoQuadSpectralRadial σ₀ ω₀ τc b ε (-k) (-ω) =
      ldhoQuadSpectralRadial σ₀ ω₀ τc b ε k ω := by
  simp [ldhoQuadSpectralRadial_apply]

private lemma ldhoQuadSpectral_eq_ldhoSpectral {d : ℕ} (σ₀ ω₀ τc : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ε : ℝ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω =
      ldhoSpectral (σ₀ * √(quadDispersionA b ε ‖k‖))
        (ω₀ * quadDispersionB b ‖k‖) (τc / quadDispersionB b ‖k‖) ω := by
  rw [ldhoQuadSpectralRadial_eq_dispersed d σ₀ ω₀ τc b ε k ω,
    ldhoDispersedSpectral_eq_ldhoSpectral d σ₀ ω₀ τc _ _
      (quadDispersionA_pos hb ε ‖k‖).le ω]

private lemma ldhoQuad_mode_prefactor {d : ℕ} (σ₀ : ℝ) {ω₀ τc b : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (ε : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    (σ₀ * √(quadDispersionA b ε ‖k‖)) ^ 2 /
        (2 * (ω₀ * quadDispersionB b ‖k‖) ^ 2 * (τc / quadDispersionB b ‖k‖)) =
      ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖ ^ 2) := by
  rw [show (σ₀ * √(quadDispersionA b ε ‖k‖)) ^ 2 /
        (2 * (ω₀ * quadDispersionB b ‖k‖) ^ 2 * (τc / quadDispersionB b ‖k‖)) =
      ((σ₀ ^ 2 * quadDispersionA b ε ‖k‖) /
        ((ω₀ * quadDispersionB b ‖k‖) ^ 2 * (τc / quadDispersionB b ‖k‖))) / 2 by
      rw [mul_pow, Real.sq_sqrt (quadDispersionA_pos hb ε ‖k‖).le]; ring,
    ldho_dispersion_sigma_sq_div σ₀ hω₀ hτc (fun k' ↦ quadDispersionA b ε ‖k'‖)
      (B := fun k' ↦ quadDispersionB b ‖k'‖) (quadDispersionB_pos hb ‖k‖),
    quadDispersionA_apply, quadDispersionB_apply,
    mul_div_cancel_right₀ _ (by positivity : 1 + b * ‖k‖ ^ 2 ≠ 0), ldhoC0_apply]
  ring

private lemma exp_quad_dispersion_factor (ε τ : ℝ) {τc : ℝ} (hτc : τc ≠ 0) (b n : ℝ) :
    Real.exp (-ε * n ^ 2) * Real.exp (-|τ| / (2 * (τc / (1 + b * n ^ 2)))) =
      Real.exp (-|τ| / (2 * τc)) * Real.exp (-(ε + |τ| * b / (2 * τc)) * n ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hτc]; ring

private lemma temporalFourierMode_ldhoQuad_eq {d : ℕ} (σ₀ ω₀ τc : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ε : ℝ) (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ =
      MeasureTheory.fourierPhysInv (fun ω : ℝ ↦
        (ldhoSpectral (σ₀ * √(quadDispersionA b ε ‖k‖))
          (ω₀ * quadDispersionB b ‖k‖) (τc / quadDispersionB b ‖k‖) ω : ℂ)) τ := by
  rw [temporalFourierMode_apply]
  congr 1; ext ω; exact congrArg _ (ldhoQuadSpectral_eq_ldhoSpectral σ₀ ω₀ τc hb ε k ω)

/-- Temporal Fourier mode of `ldhoQuadSpectralRadial` in the underdamped regime
(`1 / 2 < ω₀ τ_c`). -/
theorem temporalFourierMode_ldhoQuadSpectral_under (d : ℕ) (σ₀ : ℝ) {ω₀ τc b : ℝ}
    (hτc : 0 < τc) (hreg : 1 / 2 < ω₀ * τc) (hb : 0 ≤ b) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ =
      ((ldhoC0 σ₀ ω₀ τc * Real.exp (-|τ| / (2 * τc)) *
          Real.exp (-(ε + |τ| * b / (2 * τc)) * ‖k‖ ^ 2) *
          (Real.cos (ldhoOmegaD ω₀ τc * (1 + b * ‖k‖ ^ 2) * τ) +
            Real.sin (ldhoOmegaD ω₀ τc * (1 + b * ‖k‖ ^ 2) * |τ|) /
              (2 * ldhoOmegaD ω₀ τc * τc)) : ℝ) : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hB : 0 < quadDispersionB b ‖k‖ := quadDispersionB_pos hb ‖k‖
  rw [temporalFourierMode_ldhoQuad_eq σ₀ ω₀ τc hb ε k τ,
    fourierPhysInv_ldhoSpectral_under _ (div_pos hτc hB)
      ((ldho_dispersion_regime_product (B := fun k' ↦ quadDispersionB b ‖k'‖) ω₀ τc hB).symm ▸
        hreg) τ,
    ldhoTemporalUnder_apply, ldhoQuad_mode_prefactor σ₀ hω₀ hτc hb ε k,
    ldhoOmegaD_dispersed (B := fun k' ↦ quadDispersionB b ‖k'‖) ω₀ hτc hB, quadDispersionB_apply]
  congr 1
  rw [show 2 * (ldhoOmegaD ω₀ τc * (1 + b * ‖k‖ ^ 2)) * (τc / (1 + b * ‖k‖ ^ 2)) =
      2 * ldhoOmegaD ω₀ τc * τc by field_simp [hB.ne'],
    mul_assoc (ldhoC0 σ₀ ω₀ τc), exp_quad_dispersion_factor ε τ hτc.ne' b ‖k‖,
    ← mul_assoc (ldhoC0 σ₀ ω₀ τc)]

/-- Temporal Fourier mode of `ldhoQuadSpectralRadial` in the overdamped regime
(`ω₀ τ_c < 1 / 2`). -/
theorem temporalFourierMode_ldhoQuadSpectral_over (d : ℕ) (σ₀ : ℝ) {ω₀ τc b : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hreg : ω₀ * τc < 1 / 2) (hb : 0 ≤ b) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ =
      ((ldhoC0 σ₀ ω₀ τc / (4 * ldhoOmegaD ω₀ τc * τc) *
          (ldhoBetaFast τc (ldhoOmegaD ω₀ τc) *
              Real.exp (-ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
              Real.exp (-(ε + b * ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
                ‖k‖ ^ 2) -
            ldhoBetaSlow τc (ldhoOmegaD ω₀ τc) *
              Real.exp (-ldhoBetaFast τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
              Real.exp (-(ε + b * ldhoBetaFast τc (ldhoOmegaD ω₀ τc) * |τ| / (2 * τc)) *
                ‖k‖ ^ 2)) : ℝ) : ℂ) := by
  have hB : 0 < quadDispersionB b ‖k‖ := quadDispersionB_pos hb ‖k‖
  rw [temporalFourierMode_ldhoQuad_eq σ₀ ω₀ τc hb ε k τ,
    fourierPhysInv_ldhoSpectral_over _ (mul_pos hω₀ hB) (div_pos hτc hB)
      ((ldho_dispersion_regime_product (B := fun k' ↦ quadDispersionB b ‖k'‖) ω₀ τc hB).symm ▸
        hreg) τ,
    ldhoTemporalOver_def,
    show (σ₀ * √(quadDispersionA b ε ‖k‖)) ^ 2 /
        (4 * (ω₀ * quadDispersionB b ‖k‖) ^ 2 * (τc / quadDispersionB b ‖k‖)) =
      (ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖ ^ 2)) / 2 by
      rw [← ldhoQuad_mode_prefactor σ₀ hω₀ hτc hb ε k]; ring,
    ldhoTauSlow_apply, ldhoTauFast_apply,
    ldhoOmegaD_dispersed (B := fun k' ↦ quadDispersionB b ‖k'‖) ω₀ hτc hB]
  set ωd := ldhoOmegaD ω₀ τc
  set B := quadDispersionB b ‖k‖
  have hωd_pos : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc hreg) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc hreg
  have hβs_ne : 1 - 2 * τc * ωd ≠ 0 := by linarith
  have hβf_ne : 1 + 2 * τc * ωd ≠ 0 := by linarith [mul_pos hτc hωd_pos]
  have hexp_β : ∀ β : ℝ, β ≠ 0 →
      Real.exp (-ε * ‖k‖ ^ 2) * Real.exp (-|τ| / (2 * (τc / B) / β)) =
        Real.exp (-β * |τ| / (2 * τc)) *
          Real.exp (-(ε + b * β * |τ| / (2 * τc)) * ‖k‖ ^ 2) := by
    intro β hβ; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    simp only [B, quadDispersionB_apply]; field_simp [hτc.ne', hβ]; ring
  congr 1; dsimp only; rw [show 2 * (τc / B) * (ωd * B) = 2 * τc * ωd by field_simp [hB.ne']]
  rw [show ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖ ^ 2) / 2 *
        (Real.exp (-|τ| / (2 * (τc / B) / (1 - 2 * τc * ωd))) /
            (ωd * B * (2 * (τc / B) / (1 + 2 * τc * ωd))) -
          Real.exp (-|τ| / (2 * (τc / B) / (1 + 2 * τc * ωd))) /
            (ωd * B * (2 * (τc / B) / (1 - 2 * τc * ωd)))) =
      ldhoC0 σ₀ ω₀ τc / (4 * ωd * τc) *
        (ldhoBetaFast τc ωd * (Real.exp (-ε * ‖k‖ ^ 2) *
            Real.exp (-|τ| / (2 * (τc / B) / (1 - 2 * τc * ωd)))) -
          ldhoBetaSlow τc ωd * (Real.exp (-ε * ‖k‖ ^ 2) *
            Real.exp (-|τ| / (2 * (τc / B) / (1 + 2 * τc * ωd))))) by
      rw [ldhoBetaFast_apply, ldhoBetaSlow_apply]
      field_simp [hB.ne', hωd_pos.ne', hτc.ne']; ring,
    hexp_β _ hβs_ne, hexp_β _ hβf_ne, ← ldhoBetaSlow_apply, ← ldhoBetaFast_apply]
  ring

/-- Temporal Fourier mode of `ldhoQuadSpectralRadial` at critical damping (`ω₀ τ_c = 1 / 2`). -/
theorem temporalFourierMode_ldhoQuadSpectral_crit (d : ℕ) (σ₀ : ℝ) {ω₀ τc b : ℝ}
    (hτc : 0 < τc) (hreg : ω₀ * τc = 1 / 2) (hb : 0 ≤ b) (ε : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    temporalFourierMode (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ =
      ((ldhoC0 σ₀ ω₀ τc * Real.exp (-|τ| / (2 * τc)) *
          ((1 + |τ| / (2 * τc)) * Real.exp (-(ε + b * |τ| / (2 * τc)) * ‖k‖ ^ 2) +
            (b * |τ| / (2 * τc)) *
              (‖k‖ ^ 2 * Real.exp (-(ε + b * |τ| / (2 * τc)) * ‖k‖ ^ 2))) : ℝ) : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hB : 0 < quadDispersionB b ‖k‖ := quadDispersionB_pos hb ‖k‖
  rw [temporalFourierMode_ldhoQuad_eq σ₀ ω₀ τc hb ε k τ,
    fourierPhysInv_ldhoSpectral_crit _ (div_pos hτc hB)
      ((ldho_dispersion_regime_product (B := fun k' ↦ quadDispersionB b ‖k'‖) ω₀ τc hB).symm ▸
        hreg) τ,
    ldhoTemporalCrit_apply, ldhoQuad_mode_prefactor σ₀ hω₀ hτc hb ε k, quadDispersionB_apply]
  congr 1
  rw [show ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖ ^ 2) *
        Real.exp (-|τ| / (2 * (τc / (1 + b * ‖k‖ ^ 2)))) *
        (1 + |τ| / (2 * (τc / (1 + b * ‖k‖ ^ 2)))) =
      ldhoC0 σ₀ ω₀ τc *
        (Real.exp (-ε * ‖k‖ ^ 2) * Real.exp (-|τ| / (2 * (τc / (1 + b * ‖k‖ ^ 2))))) *
        ((1 + |τ| / (2 * τc)) + (b * |τ| / (2 * τc)) * ‖k‖ ^ 2) by
      field_simp [hτc.ne']; ring,
    exp_quad_dispersion_factor ε τ hτc.ne' b ‖k‖, show |τ| * b = b * |τ| from mul_comm _ _]
  ring

private lemma temporalFourierMode_ldhoQuadSpectral_zero {d : ℕ} (σ₀ : ℝ) {ω₀ τc b : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (ε : ℝ) (k : EuclideanSpace ℝ (Fin d)) :
    (temporalFourierMode
        (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k 0).re =
      ldhoC0 σ₀ ω₀ τc * Real.exp (-ε * ‖k‖ ^ 2) := by
  rcases lt_trichotomy (ω₀ * τc) (1 / 2) with hlt | heq | hgt
  · rw [temporalFourierMode_ldhoQuadSpectral_over d σ₀ hω₀ hτc hlt hb ε k 0, Complex.ofReal_re]
    have hωd : 0 < ldhoOmegaD ω₀ τc :=
      pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc hlt) (by positivity)
    simp only [abs_zero, mul_zero, zero_div, Real.exp_zero, add_zero, mul_one,
      ldhoBetaFast_apply, ldhoBetaSlow_apply]
    field_simp [hωd.ne', hτc.ne']; ring
  · rw [temporalFourierMode_ldhoQuadSpectral_crit d σ₀ hτc heq hb ε k 0, Complex.ofReal_re]; simp
  · rw [temporalFourierMode_ldhoQuadSpectral_under d σ₀ hτc hgt hb ε k 0, Complex.ofReal_re]; simp

/-- Space-time `L¹(ℝ^d × ℝ)` integrability of the quadratic-dispersion LDHO spectral density
across all damping regimes when `0 < ω₀`, `0 < τ_c`, `0 ≤ b`, `0 < ε`. -/
theorem integrable_ldhoQuadSpectralRadial (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ} (hω₀ : 0 < ω₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    Integrable (Function.uncurry fun k : EuclideanSpace ℝ (Fin d) ↦
      fun ω : ℝ ↦ ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω) := by
  let Ctilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun k ω ↦ ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω
  have hω : ∀ k, Integrable (Ctilde k) := fun k ↦ by
    have hB : 0 < quadDispersionB b ‖k‖ := quadDispersionB_pos hb ‖k‖
    rw [show Ctilde k = ldhoSpectral (σ₀ * √(quadDispersionA b ε ‖k‖))
        (ω₀ * quadDispersionB b ‖k‖) (τc / quadDispersionB b ‖k‖) from
      funext fun ω ↦ ldhoQuadSpectral_eq_ldhoSpectral σ₀ ω₀ τc hb ε k ω]
    exact integrable_ldhoSpectral _ (mul_pos hω₀ hB) (div_pos hτc hB)
  rw [integrable_uncurry_iff_integrable_temporalFourierMode_zero d
    (continuous_ldhoQuadSpectralRadial_norm d σ₀ hω₀ hτc hb ε).measurable
    (fun k ω ↦ ldhoQuadSpectralRadial_nonneg σ₀ ω₀ τc hb ε ‖k‖ ω) hω,
    show (fun k : EuclideanSpace ℝ (Fin d) ↦
        (temporalFourierMode (fun k' ω ↦ (Ctilde k' ω : ℂ)) k 0).re) =
        fun k ↦ ldhoC0 σ₀ ω₀ τc * (Complex.exp (-(ε : ℂ) * (‖k‖ ^ 2 : ℂ))).re by
      ext k
      rw [temporalFourierMode_ldhoQuadSpectral_zero σ₀ hω₀ hτc hb ε k,
        show (-(ε : ℂ) * (‖k‖ ^ 2 : ℂ)) = ((-ε * ‖k‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]]
  exact ((MeasureTheory.integrable_cexp_neg_mul_norm_sq
    (E := EuclideanSpace ℝ (Fin d)) (a := (ε : ℂ)) hε).re).const_mul _

private lemma integrable_ldhoQuadSpectralRadial_complex (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    Integrable (Function.uncurry fun k : EuclideanSpace ℝ (Fin d) ↦
      fun ω : ℝ ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) :=
  (integrable_ldhoQuadSpectralRadial d σ₀ hω₀ hτc hb hε).ofReal (𝕜 := ℂ)

/-- Bochner admissibility: the real part of `spacetimeIFT` of `ldhoQuadSpectralRadial` is an
admissible stationary spatiotemporal covariance kernel. -/
theorem isCovarianceKernel_spacetimeIFT_ldhoQuad (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦
      (spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ).re) :=
  isCovarianceKernel_spacetimeIFT_of_nonneg d
    (fun k ω ↦ ldhoQuadSpectralRadial_nonneg σ₀ ω₀ τc hb ε ‖k‖ ω)
    (integrable_ldhoQuadSpectralRadial d σ₀ hω₀ hτc hb hε)

/-- Strict positive definiteness of the quadratic-dispersion LDHO spectral IFT for `σ₀ ≠ 0`. -/
theorem isPosDefinite_spacetimeIFT_ldhoQuad (d : ℕ) {σ₀ ω₀ τc b ε : ℝ} (hσ₀ : σ₀ ≠ 0)
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦
      (spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ).re) :=
  isPosDefinite_spacetimeIFT_of_pos d
    (fun k ω ↦ ldhoQuadSpectralRadial_nonneg σ₀ ω₀ τc hb ε ‖k‖ ω)
    (integrable_ldhoQuadSpectralRadial d σ₀ hω₀ hτc hb hε)
    (continuous_ldhoQuadSpectralRadial_norm d σ₀ hω₀ hτc hb ε)
    ⟨0, 0, ldhoQuadSpectralRadial_pos hσ₀ hω₀ hτc hb ε ‖(0 : EuclideanSpace ℝ (Fin d))‖ 0⟩

/-- Radial isotropic spatial Fourier transform formula in dimension
`d ≥ 2` for `k ≠ 0`. -/
theorem fourierPhys_radial_bessel {d : ℕ} (hd : 2 ≤ d) {C : ℝ → ℂ}
    (hC : Integrable (fun r : EuclideanSpace ℝ (Fin d) ↦ C ‖r‖) volume)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    MeasureTheory.fourierPhys (fun r : EuclideanSpace ℝ (Fin d) ↦ C ‖r‖) k =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * ‖k‖ ^ (-(((d : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ),
          C r * (Real.besselJ (((d : ℝ) - 2) / 2) (r * ‖k‖) : ℂ) *
            ((r ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  rw [MeasureTheory.fourierPhys_apply]; exact MeasureTheory.fourierPhys_radial hd hC hk

/-- Radial isotropic spatial inverse Fourier transform formula in
dimension `d ≥ 2` for `r ≠ 0`. -/
theorem fourierPhysInv_radial_bessel {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℂ}
    (hg : Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦ g ‖k‖) volume)
    {r : EuclideanSpace ℝ (Fin d)} (hr : r ≠ 0) :
    MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦ g ‖k‖) r =
      (((2 * Real.pi) ^ (-((d : ℝ) / 2)) * ‖r‖ ^ (-(((d : ℝ) - 2) / 2)) : ℝ) : ℂ) *
        ∫ k in Ioi (0 : ℝ),
          g k * (Real.besselJ (((d : ℝ) - 2) / 2) (k * ‖r‖) : ℂ) *
            ((k ^ ((d : ℝ) / 2) : ℝ) : ℂ) :=
  MeasureTheory.fourierPhysInv_radial hd hg hr

/-- Complex-parameter Hankel Gaussian integral (`\label{lemma:Jnu-integral}`, Gradshteyn–Ryzhik
`6.631.4`) for `-1 < ν.re`, `0 < a.re`, and `0 < r`. -/
theorem ldho_hankel_gaussian_integral {ν a : ℂ} {r : ℝ} (hν : -1 < ν.re) (ha : 0 < a.re)
    (hr : 0 < r) :
    ∫ k in Ioi (0 : ℝ), (k : ℂ) ^ (ν + 1) * Complex.besselJ ν (r * k) *
        Complex.exp (-a * (k ^ 2 : ℂ)) =
      (r : ℂ) ^ ν / (2 * a) ^ (ν + 1) * Complex.exp (-((r ^ 2 : ℂ) / (4 * a))) :=
  Complex.integral_cpow_mul_besselJ_mul_cexp_neg_mul_sq hν ha hr

/-- Inverse Fourier transform of a radial Gaussian for `a > 0` on `EuclideanSpace ℝ (Fin d)`. -/
theorem fourierPhysInv_gaussian_radial {d : ℕ} {a : ℝ} (ha : 0 < a)
    (r : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.fourierPhysInv
        (fun k : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-a ^ 2 * ‖k‖ ^ 2 / 4) : ℂ)) r =
      ((Real.exp (-(‖r‖ / a) ^ 2) / (a * √Real.pi) ^ d : ℝ) : ℂ) := by
  let c : ℝ := a ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  rw [show (fun k : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-a ^ 2 * ‖k‖ ^ 2 / 4) : ℂ)) =
        fun k ↦ Complex.exp (-(c : ℂ) * (‖k‖ ^ 2 : ℂ)) by
      ext k; rw [Complex.ofReal_exp]; congr 1; dsimp [c]; push_cast; ring,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq (a := (c : ℂ)) hc r,
    finrank_euclideanSpace_fin]
  have hap : 0 < a * √Real.pi := mul_pos ha (Real.sqrt_pos.mpr Real.pi_pos)
  have hpow : ((4 * Real.pi : ℂ) * (c : ℂ)) ^ (-(d : ℂ) / 2) =
      (((a * √Real.pi) ^ d : ℝ)⁻¹ : ℝ) := by
    rw [show (4 * Real.pi : ℂ) * (c : ℂ) = ((4 * Real.pi * c : ℝ) : ℂ) by push_cast; rfl,
      show (-(d : ℂ) / 2 : ℂ) = ((-(d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * c)]
    congr 1
    rw [show 4 * Real.pi * c = (a * √Real.pi) ^ 2 by
        dsimp [c]; rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
      ← Real.rpow_two, ← Real.rpow_mul hap.le,
      show (2 : ℝ) * (-(d : ℝ) / 2) = -((d : ℕ) : ℝ) by ring,
      Real.rpow_neg hap.le, Real.rpow_natCast]
  rw [hpow, show Complex.exp (-((‖r‖ ^ 2 : ℂ) / (4 * (c : ℂ)))) =
      (Real.exp (-(‖r‖ / a) ^ 2) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; dsimp [c]; push_cast; field_simp [ha.ne'],
    ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv]

/-- Laplacian of a radial Gaussian on
`EuclideanSpace ℝ (Fin d)`. -/
theorem laplacian_gaussian_radial {d : ℕ} (c : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ 2)) r =
      (4 * c ^ 2 * ‖r‖ ^ 2 - 2 * (d : ℝ) * c) * Real.exp (-c * ‖r‖ ^ 2) := by
  simpa only [finrank_euclideanSpace_fin] using
    MeasureTheory.laplacian_exp_neg_mul_norm_sq c r

/-! ### 2. Underdamped Quadratic-Dispersion Kernel and VLRT Limit -/

private lemma complex_arg_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

private lemma fourierPhysInv_even_re_im {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E → ℂ}
    (heven : ∀ k : E, H (-k) = H k) (hInt : Integrable H) (r : E) :
    MeasureTheory.fourierPhysInv (fun k ↦ ((H k).re : ℂ)) r =
        ((MeasureTheory.fourierPhysInv H r).re : ℂ) ∧
      MeasureTheory.fourierPhysInv (fun k ↦ ((H k).im : ℂ)) r =
        ((MeasureTheory.fourierPhysInv H r).im : ℂ) := by
  have heven_re : ∀ k : E, (H (-k)).re = (H k).re := fun k ↦ by rw [heven k]
  have heven_im : ∀ k : E, (H (-k)).im = (H k).im := fun k ↦ by rw [heven k]
  have hint_re : Integrable (fun k ↦ ((H k).re : ℂ)) :=
    ((Complex.reCLM.integrable_comp hInt).congr (.of_forall fun _ ↦ rfl)).ofReal (𝕜 := ℂ)
  have hint_im : Integrable (Complex.I • fun k ↦ ((H k).im : ℂ)) :=
    (((Complex.imCLM.integrable_comp hInt).congr (.of_forall fun _ ↦ rfl)).ofReal
      (𝕜 := ℂ)).smul _
  have hF : MeasureTheory.fourierPhysInv H r =
      MeasureTheory.fourierPhysInv (fun k ↦ ((H k).re : ℂ)) r +
        Complex.I * MeasureTheory.fourierPhysInv (fun k ↦ ((H k).im : ℂ)) r := by
    conv_lhs =>
      rw [show H = (fun k ↦ ((H k).re : ℂ)) + Complex.I • fun k ↦ ((H k).im : ℂ) by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact (Complex.re_add_im (H k)).symm.trans (by ring)]
    rw [MeasureTheory.fourierPhysInv_add hint_re hint_im, MeasureTheory.fourierPhysInv_smul]
  have him_re := MeasureTheory.fourierPhysInv_ofReal_im_eq_zero (g := fun k ↦ (H k).re) heven_re r
  have him_im := MeasureTheory.fourierPhysInv_ofReal_im_eq_zero (g := fun k ↦ (H k).im) heven_im r
  exact ⟨(MeasureTheory.fourierPhysInv_ofReal_eq_re (g := fun k ↦ (H k).re) heven_re r).trans <|
      congrArg _ <| by simpa [Complex.add_re, Complex.mul_re, him_im] using
        (congrArg Complex.re hF).symm,
    (MeasureTheory.fourierPhysInv_ofReal_eq_re (g := fun k ↦ (H k).im) heven_im r).trans <|
      congrArg _ <| by simpa [Complex.add_im, Complex.mul_im, him_re] using
        (congrArg Complex.im hF).symm⟩

private lemma quadUnder_polar_Iplus (d : ℕ) {τc ωd b ε : ℝ} (hτc : 0 < τc) (hb : 0 ≤ b)
    (hε : 0 < ε) (r τ : ℝ) :
    let a : ℂ := ((ε + |τ| * b / (2 * τc) : ℝ) : ℂ) + Complex.I * ((b * ωd * |τ| : ℝ) : ℂ)
    ((4 * Real.pi : ℂ) * a) ^ (-(d : ℂ) / 2) * Complex.exp (-((r ^ 2 : ℂ) / (4 * a))) =
      (ldhoQuadGre d τc ωd b ε r τ : ℂ) + Complex.I * (ldhoQuadGim d τc ωd b ε r τ : ℂ) := by
  dsimp only
  set ar : ℝ := ε + |τ| * b / (2 * τc)
  set ai : ℝ := b * ωd * |τ|
  set a : ℂ := (ar : ℂ) + Complex.I * (ai : ℂ)
  have har_pos : 0 < ar := by dsimp [ar]; linarith [show 0 ≤ |τ| * b / (2 * τc) by positivity]
  have ha_re : a.re = ar := by simp [a]
  have ha_im : a.im = ai := by simp [a]
  have ha_re_pos : 0 < a.re := ha_re ▸ har_pos
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha_re_pos
  set M : ℝ := ar ^ 2 + ai ^ 2
  have hM_pos : 0 < M := by positivity
  have h4π : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hz_re : 0 < ((4 * Real.pi : ℂ) * a).re := by
    rw [h4π, Complex.re_ofReal_mul]; exact mul_pos (by positivity) ha_re_pos
  have hz_ne : (4 * Real.pi : ℂ) * a ≠ 0 := fun h ↦ by simp [h] at hz_re
  have harg_z : ((4 * Real.pi : ℂ) * a).arg = -ldhoQuadPhi τc ωd b ε τ := by
    rw [complex_arg_of_re_pos hz_re, h4π, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
      ha_im, ha_re, ldhoQuadPhi_def, ← Real.arctan_neg]
    congr 1; dsimp [ar, ai]; field_simp [hτc.ne']; ring
  have hnorm_z : ‖(4 * Real.pi : ℂ) * a‖ = 4 * Real.pi * √M := by
    rw [norm_mul, h4π, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_def,
      Complex.normSq_apply, ha_re, ha_im, ← sq, ← sq]
  have hpow : ((4 * Real.pi : ℂ) * a) ^ (-(d : ℂ) / 2) =
      ((((4 * Real.pi) ^ ((d : ℝ) / 2) * M ^ ((d : ℝ) / 4))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne,
      show Complex.log ((4 * Real.pi : ℂ) * a) * (-(d : ℂ) / 2) =
          ((Real.log (4 * Real.pi * √M) * (-(d : ℝ) / 2) : ℝ) : ℂ) +
            Complex.I * (((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 : ℝ) : ℂ) by
        rw [← Complex.re_add_im (Complex.log ((4 * Real.pi : ℂ) * a)), Complex.log_re,
          Complex.log_im, hnorm_z, harg_z]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_mul,
      Real.exp_log (mul_pos (by positivity) (Real.sqrt_pos.mpr hM_pos))]
    congr 2
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg M), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hM_pos.le,
      show (1 / 2 : ℝ) * (-(d : ℝ) / 2) = -((d : ℝ) / 4) by ring,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), Real.rpow_neg hM_pos.le, mul_inv]
  have hexp : Complex.exp (-((r ^ 2 : ℂ) / (4 * a))) =
      (Real.exp (-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 : ℝ) : ℂ)) := by
    rw [show -((r ^ 2 : ℂ) / (4 * a)) = ((-ldhoQuadLambdaSq τc ωd b ε τ * r ^ 2 : ℝ) : ℂ) +
          Complex.I * ((ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 : ℝ) : ℂ) by
        rw [← neg_div, div_eq_iff (mul_ne_zero (by norm_num) ha_ne),
          show (4 : ℂ) * a = ((4 * ar : ℝ) : ℂ) + Complex.I * ((4 * ai : ℝ) : ℂ) by
            dsimp [a]; push_cast; ring, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            zero_mul, mul_zero, one_mul, sub_zero, add_zero] <;>
          · rw [ldhoQuadLambdaSq_def, ldhoQuadKappaSq_def,
              show (b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ωd * |τ|) ^ 2 = 4 * M by
                dsimp [M, ar, ai]; field_simp [hτc.ne']; ring]
            dsimp [M, ar, ai]; field_simp [hτc.ne', hM_pos.ne']; ring,
      Complex.exp_add, Complex.ofReal_exp]
  rw [hpow, hexp, ldhoQuadGre_def, ldhoQuadGim_def, mul_mul_mul_comm,
    show Complex.exp (Complex.I * (((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 : ℝ) : ℂ)) =
        (Real.cos (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 +
            (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) : ℂ) +
          Complex.I * (Real.sin (ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 +
            (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) : ℂ) by
      rw [← Complex.exp_add,
        show Complex.I * (((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 : ℝ) : ℂ) +
            Complex.I * ((ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 : ℝ) : ℂ) =
            ((ldhoQuadKappaSq τc ωd b ε τ * r ^ 2 +
              (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring,
    show M = (ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2 by
      dsimp [M, ar, ai]; ring]
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]; ring

private lemma real_cos_mul_abs (ω τ : ℝ) : Real.cos (ω * |τ|) = Real.cos (ω * τ) := by
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
  · rw [abs_of_nonpos hτ, mul_neg, Real.cos_neg]

/-- Exact space-time Fourier inversion of the
quadratic-dispersion LDHO spectral density in the underdamped regime (`1 / 2 < ω₀ τ_c`). -/
theorem spacetimeIFT_ldhoQuadSpectral_under (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ}
    (hτc : 0 < τc) (hreg : 1 / 2 < ω₀ * τc) (hb : 0 ≤ b) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ =
      (ldhoQuadUnder d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) b ε ‖r‖ τ : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  have hωd_pos : 0 < ldhoOmegaD ω₀ τc := ldhoOmegaD_pos_of_underdamped hτc hreg
  have hωd_ne : 2 * ldhoOmegaD ω₀ τc * τc ≠ 0 :=
    (by positivity : 0 < 2 * ldhoOmegaD ω₀ τc * τc).ne'
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
    (integrable_ldhoQuadSpectralRadial_complex d σ₀ hω₀ hτc hb hε) r τ]
  set c₀ := ldhoC0 σ₀ ω₀ τc
  set ωd := ldhoOmegaD ω₀ τc
  set ar : ℝ := ε + |τ| * b / (2 * τc)
  set ai : ℝ := b * ωd * |τ|
  set a : ℂ := (ar : ℂ) + Complex.I * (ai : ℂ)
  have har_pos : 0 < ar := by dsimp [ar]; linarith [show 0 ≤ |τ| * b / (2 * τc) by positivity]
  have ha_re : 0 < a.re := by simpa [a] using har_pos
  let H : EuclideanSpace ℝ (Fin d) → ℂ := fun k ↦
    Complex.exp (-Complex.I * ((ωd * |τ| : ℝ) : ℂ)) * Complex.exp (-a * (‖k‖ ^ 2 : ℂ))
  have hH_int : Integrable H :=
    (MeasureTheory.integrable_cexp_neg_mul_norm_sq
      (E := EuclideanSpace ℝ (Fin d)) ha_re).const_mul _
  have hH_val : ∀ k : EuclideanSpace ℝ (Fin d),
      H k = ((Real.exp (-ar * ‖k‖ ^ 2) * Real.cos (ωd * (1 + b * ‖k‖ ^ 2) * τ) : ℝ) : ℂ) -
        Complex.I *
          ((Real.exp (-ar * ‖k‖ ^ 2) * Real.sin (ωd * (1 + b * ‖k‖ ^ 2) * |τ|) : ℝ) : ℂ) := by
    intro k
    dsimp only [H]
    rw [← Complex.exp_add, show -Complex.I * ((ωd * |τ| : ℝ) : ℂ) + -a * (‖k‖ ^ 2 : ℂ) =
        ((-ar * ‖k‖ ^ 2 : ℝ) : ℂ) +
          ((-(ωd * (1 + b * ‖k‖ ^ 2) * |τ|) : ℝ) : ℂ) * Complex.I by
        dsimp [a, ai]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show ωd * (1 + b * ‖k‖ ^ 2) * |τ| = (ωd * (1 + b * ‖k‖ ^ 2)) * |τ| by ring,
      real_cos_mul_abs]
    push_cast; ring
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦ temporalFourierMode
      (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ) =
      ((c₀ * Real.exp (-|τ| / (2 * τc)) : ℝ) : ℂ) • (fun k ↦ ((H k).re : ℂ)) +
      ((-c₀ * Real.exp (-|τ| / (2 * τc)) / (2 * ωd * τc) : ℝ) : ℂ) •
        (fun k ↦ ((H k).im : ℂ)) := by
    ext k; rw [temporalFourierMode_ldhoQuadSpectral_under d σ₀ hτc hreg hb ε k τ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1; rw [hH_val k]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
      sub_self, sub_zero, zero_sub]
    dsimp [c₀, ωd, ar]; field_simp [hωd_ne]; ring
  have hint_re : Integrable (((c₀ * Real.exp (-|τ| / (2 * τc)) : ℝ) : ℂ) •
      fun k ↦ ((H k).re : ℂ)) :=
    (((Complex.reCLM.integrable_comp hH_int).congr (.of_forall fun _ ↦ rfl)).ofReal
      (𝕜 := ℂ)).smul _
  have hint_im : Integrable (((-c₀ * Real.exp (-|τ| / (2 * τc)) / (2 * ωd * τc) : ℝ) : ℂ) •
      fun k ↦ ((H k).im : ℂ)) :=
    (((Complex.imCLM.integrable_comp hH_int).congr (.of_forall fun _ ↦ rfl)).ofReal
      (𝕜 := ℂ)).smul _
  rw [hmode, MeasureTheory.fourierPhysInv_add hint_re hint_im,
    MeasureTheory.fourierPhysInv_smul, MeasureTheory.fourierPhysInv_smul]
  obtain ⟨hFre, hFim⟩ := fourierPhysInv_even_re_im (fun k ↦ by simp [H]) hH_int r
  have hFH : MeasureTheory.fourierPhysInv H r =
      ((Real.cos (ωd * τ) * ldhoQuadGre d τc ωd b ε ‖r‖ τ +
          Real.sin (ωd * |τ|) * ldhoQuadGim d τc ωd b ε ‖r‖ τ : ℝ) : ℂ) +
        Complex.I * ((Real.cos (ωd * |τ|) * ldhoQuadGim d τc ωd b ε ‖r‖ τ -
          Real.sin (ωd * |τ|) * ldhoQuadGre d τc ωd b ε ‖r‖ τ : ℝ) : ℂ) := by
    rw [show H = Complex.exp (-Complex.I * ((ωd * |τ| : ℝ) : ℂ)) •
          fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-a * (‖k‖ ^ 2 : ℂ)) from rfl,
      MeasureTheory.fourierPhysInv_smul,
      MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq ha_re r, finrank_euclideanSpace_fin,
      quadUnder_polar_Iplus d hτc hb hε ‖r‖ τ,
      show -Complex.I * ((ωd * |τ| : ℝ) : ℂ) = ((-(ωd * |τ|) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, real_cos_mul_abs]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, add_zero] <;>
      ring
  rw [hFre, hFim, hFH]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    sub_zero, add_zero, ldhoQuadUnder_def]
  push_cast; field_simp [hωd_ne]; ring

private lemma isCovarianceKernel_of_quadIFT {d : ℕ} {K : ℝ → ℝ → ℝ} {σ₀ ω₀ τc b ε : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε)
    (hIFT : ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ =
        (K ‖r‖ τ : ℂ)) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦ K ‖r‖ τ) :=
  (show (fun r τ ↦ (spacetimeIFT d
      (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ).re) =
      fun r τ ↦ K ‖r‖ τ by ext r τ; rw [hIFT r τ, Complex.ofReal_re]) ▸
    isCovarianceKernel_spacetimeIFT_ldhoQuad d σ₀ hω₀ hτc hb hε

private lemma isPosDefinite_of_quadIFT {d : ℕ} {K : ℝ → ℝ → ℝ} {σ₀ ω₀ τc b ε : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε)
    (hIFT : ∀ (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ),
      spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ =
        (K ‖r‖ τ : ℂ)) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦ K ‖r‖ τ) :=
  (show (fun r τ ↦ (spacetimeIFT d
      (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ).re) =
      fun r τ ↦ K ‖r‖ τ by ext r τ; rw [hIFT r τ, Complex.ofReal_re]) ▸
    isPosDefinite_spacetimeIFT_ldhoQuad d hσ₀ hω₀ hτc hb hε

private lemma exists_underdamped_params {c₀ τc ωd : ℝ} (hc₀ : 0 ≤ c₀) (hτc : 0 < τc)
    (hωd : 0 < ωd) :
    ∃ σ₀ ω₀ : ℝ, 0 < ω₀ ∧ 1 / 2 < ω₀ * τc ∧
      ldhoOmegaD ω₀ τc = ωd ∧ ldhoC0 σ₀ ω₀ τc = c₀ ∧ (0 < c₀ → σ₀ ≠ 0) := by
  let ω₀ : ℝ := √(ωd ^ 2 + 1 / (4 * τc ^ 2))
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr (by positivity)
  have hω₀_sq : ω₀ ^ 2 = ωd ^ 2 + 1 / (4 * τc ^ 2) := Real.sq_sqrt (by positivity)
  refine ⟨√(2 * c₀ * τc * ω₀ ^ 2), ω₀, hω₀_pos,
    lt_of_pow_lt_pow_left₀ 2 (mul_pos hω₀_pos hτc).le (by
      rw [mul_pow, hω₀_sq]; field_simp [hτc.ne']
      nlinarith [sq_pos_of_pos hωd, sq_pos_of_pos hτc]),
    ?_, ?_, fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  · rw [ldhoOmegaD_def, hω₀_sq, add_sub_cancel_right, abs_of_nonneg (sq_nonneg ωd),
      Real.sqrt_sq hωd.le]
  · rw [ldhoC0_apply, Real.sq_sqrt (by positivity)]; field_simp [hτc.ne', hω₀_pos.ne']

/-- The quadratic-dispersion underdamped LDHO kernel is an admissible stationary spatiotemporal
covariance kernel for `0 ≤ c₀`, `0 < τ_c`, `0 < ω̃_d`, `0 ≤ b`, `0 < ε`. -/
theorem isCovarianceKernel_ldhoQuadUnder {d : ℕ} {c₀ τc ωd b ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadUnder d c₀ τc ωd b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg, rfl, rfl, _⟩ := exists_underdamped_params hc₀ hτc hωd
  exact isCovarianceKernel_of_quadIFT hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_under d σ₀ hτc hreg hb hε)

/-- Strict positive definiteness of the quadratic-dispersion underdamped LDHO kernel when
`0 < c₀`, `0 < τ_c`, `0 < ω̃_d`, `0 ≤ b`, `0 < ε`. -/
theorem isPosDefinite_ldhoQuadUnder {d : ℕ} {c₀ τc ωd b ε : ℝ} (hc₀ : 0 < c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hb : 0 ≤ b) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadUnder d c₀ τc ωd b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg, rfl, rfl, hσ₀⟩ := exists_underdamped_params hc₀.le hτc hωd
  exact isPosDefinite_of_quadIFT (hσ₀ hc₀) hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_under d σ₀ hτc hreg hb hε)

/-- Full space-time even symmetry of `ldhoQuadUnder`. -/
theorem ldhoQuadUnder_even (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadUnder d c₀ τc ωd b ε (-r) (-τ) = ldhoQuadUnder d c₀ τc ωd b ε r τ := by
  simp [ldhoQuadUnder_def, ldhoQuadGre_def, ldhoQuadGim_def, ldhoQuadLambdaSq_def,
    ldhoQuadKappaSq_def, ldhoQuadPhi_def]

/-- Zero-lag values of the space-time interaction functions at
`τ = 0` for `ε ≠ 0`. -/
theorem ldhoQuadUnder_tau_zero_interaction (τc ωd b : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    ldhoQuadKappaSq τc ωd b ε 0 = 0 ∧
      ldhoQuadLambdaSq τc ωd b ε 0 = 1 / (4 * ε) ∧
      ldhoQuadPhi τc ωd b ε 0 = 0 := by
  refine ⟨by simp [ldhoQuadKappaSq_def], ?_, by simp [ldhoQuadPhi_def]⟩
  rw [ldhoQuadLambdaSq_def]; simp; field_simp [hε]; ring

private lemma sq_rpow_quarter (d : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (ε ^ 2) ^ ((d : ℝ) / 4) = ε ^ ((d : ℝ) / 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hε]; congr 1; ring

/-- Spatial marginal covariance of `ldhoQuadUnder`. -/
theorem ldhoQuadUnder_spatialMarginal (d : ℕ) (c₀ τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    spatialMarginal (ldhoQuadUnder d c₀ τc ωd b ε) r =
      c₀ * Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
  obtain ⟨hκ, hlam, hφ⟩ := ldhoQuadUnder_tau_zero_interaction τc ωd b hε.ne'
  rw [spatialMarginal_apply, ldhoQuadUnder_def]
  simp only [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, Real.cos_zero,
    Real.sin_zero, one_mul, zero_mul, add_zero, zero_sub]
  rw [ldhoQuadGre_def, ldhoQuadGim_def, hκ, hlam, hφ]
  simp only [abs_zero, zero_mul, mul_zero, add_zero, zero_div, Real.cos_zero, Real.sin_zero,
    mul_one, zero_pow two_ne_zero]
  rw [sq_rpow_quarter d hε.le, ← Real.mul_rpow (by positivity) hε.le]; ring_nf

private lemma ldhoQuadG_zero_eq (d : ℕ) (τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    ldhoQuadGre d τc ωd b ε 0 τ = Real.cos ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) ∧
      ldhoQuadGim d τc ωd b ε 0 τ = Real.sin ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) := by
  set X : ℝ := (b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2
  constructor <;>
  · first | rw [ldhoQuadGre_def] | rw [ldhoQuadGim_def]
    rw [show (ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ωd ^ 2 * |τ| ^ 2 = ε ^ 2 * X by
        dsimp [X]; field_simp [hε.ne']; ring,
      Real.mul_rpow (sq_nonneg ε) (by positivity), sq_rpow_quarter d hε.le,
      ← mul_assoc, ← Real.mul_rpow (by positivity) hε.le]
    simp

/-- Temporal marginal covariance of the Fourier-exact underdamped kernel `ldhoQuadUnder`
(with phase sign `- d φ / 2`, matching `ldhoQuadVLRT`). -/
theorem ldhoQuadUnder_temporalMarginal (d : ℕ) (c₀ τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    temporalMarginal (ldhoQuadUnder d c₀ τc ωd b ε) τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) *
        (Real.cos (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * |τ| - (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) := by
  obtain ⟨hgre, hgim⟩ := ldhoQuadG_zero_eq d τc ωd b hε τ
  rw [temporalMarginal_apply, ldhoQuadUnder_def, hgre, hgim, ← real_cos_mul_abs ωd τ,
    Real.cos_sub (ωd * |τ|) ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2),
    Real.sin_sub (ωd * |τ|) ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2)]
  ring

/-- Temporal marginal covariance of the literal printed
underdamped formula `ldhoQuadUnderPaper` (with `+ d φ / 2` phase sign). -/
theorem ldhoQuadUnderPaper_temporalMarginal (d : ℕ) (c₀ τc ωd b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (τ : ℝ) :
    temporalMarginal (ldhoQuadUnderPaper d c₀ τc ωd b ε) τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) /
        ((4 * Real.pi * ε) ^ ((d : ℝ) / 2) *
          ((b * |τ| / (2 * τc * ε) + 1) ^ 2 + (b * ωd * |τ| / ε) ^ 2) ^ ((d : ℝ) / 4)) *
        (Real.cos (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) +
          Real.sin (ωd * |τ| + (d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2) / (2 * ωd * τc)) := by
  obtain ⟨hgre, hgim⟩ := ldhoQuadG_zero_eq d τc ωd b hε τ
  rw [temporalMarginal_apply, ldhoQuadUnderPaper_def, hgre, hgim, ← real_cos_mul_abs ωd τ,
    Real.cos_add (ωd * |τ|) ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2),
    Real.sin_add (ωd * |τ|) ((d : ℝ) * ldhoQuadPhi τc ωd b ε τ / 2)]
  ring

/-- Separable decoupling of `ldhoQuadUnder` when the interaction hyperparameter `b = 0`. -/
theorem ldhoQuadUnder_b_zero (d : ℕ) (c₀ τc ωd : ℝ) {ε : ℝ} (hε : 0 < ε) (r τ : ℝ) :
    ldhoQuadUnder d c₀ τc ωd 0 ε r τ =
      (c₀ * Real.exp (-|τ| / (2 * τc)) *
          (Real.cos (ωd * τ) + Real.sin (ωd * |τ|) / (2 * ωd * τc))) *
        (Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) := by
  rw [ldhoQuadUnder_def, ldhoQuadGre_def, ldhoQuadGim_def, ldhoQuadLambdaSq_def,
    ldhoQuadKappaSq_def, ldhoQuadPhi_def]
  simp only [zero_mul, mul_zero, zero_div, add_zero, zero_add, Real.arctan_zero, zero_pow
    two_ne_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
  rw [show -(ε / (2 * ε) ^ 2) * r ^ 2 = -r ^ 2 / (4 * ε) by field_simp [hε.ne']; ring,
    sq_rpow_quarter d hε.le, ← Real.mul_rpow (by positivity) hε.le]
  ring

private lemma tendsto_ldhoOmegaD_atTop {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    Tendsto (fun τc : ℝ ↦ ldhoOmegaD ω₀ τc) atTop (𝓝 ω₀) := by
  have hinv : Tendsto (fun τc : ℝ ↦ 1 / (4 * τc ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_id).const_mul_atTop (by positivity))
  have hsub : Tendsto (fun τc : ℝ ↦ |ω₀ ^ 2 - 1 / (4 * τc ^ 2)|) atTop (𝓝 |ω₀ ^ 2|) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := ω₀ ^ 2)).sub hinv).abs
  have hsqrt := hsub.sqrt
  rw [abs_of_pos (sq_pos_of_pos hω₀), Real.sqrt_sq hω₀.le] at hsqrt
  exact hsqrt.congr fun τc ↦ (ldhoOmegaD_def ω₀ τc).symm

/-- Very-large-relaxation-time (VLRT) limit:
holding `c₀, ω₀, b, ε, r, τ` fixed with `0 < ω₀`, `0 ≤ b`, `0 < ε`,
`ldhoQuadUnder d c₀ τc (ldhoOmegaD ω₀ τc) b ε r τ → ldhoQuadVLRT d c₀ ω₀ b ε r τ` as
`τ_c → ∞`. -/
theorem tendsto_ldhoQuadUnder_atTop (d : ℕ) (c₀ : ℝ) {ω₀ b ε : ℝ} (hω₀ : 0 < ω₀)
    (hb : 0 ≤ b) (hε : 0 < ε) (r τ : ℝ) :
    Tendsto (fun τc : ℝ ↦ ldhoQuadUnder d c₀ τc (ldhoOmegaD ω₀ τc) b ε r τ) atTop
      (𝓝 (ldhoQuadVLRT d c₀ ω₀ b ε r τ)) := by
  have hωd := tendsto_ldhoOmegaD_atTop hω₀
  have h_inv : Tendsto (fun τc : ℝ ↦ 1 / τc) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_bτ_2τc : Tendsto (fun τc : ℝ ↦ |τ| * b / (2 * τc)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (h_inv.const_mul (|τ| * b / 2)).congr fun τc ↦ by ring
  have h2ε : Tendsto (fun τc : ℝ ↦ b * |τ| / τc + 2 * ε) atTop (𝓝 (2 * ε)) := by
    simpa only [mul_zero, zero_add] using
      ((h_inv.const_mul (b * |τ|)).congr fun τc ↦ by ring).add (tendsto_const_nhds (x := 2 * ε))
  have hden1 : Tendsto (fun τc : ℝ ↦
      (b * |τ| / τc + 2 * ε) ^ 2 + (2 * b * ldhoOmegaD ω₀ τc * |τ|) ^ 2) atTop
      (𝓝 (4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2))) := by
    rw [show 4 * (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) =
      (2 * ε) ^ 2 + (2 * b * ω₀ * |τ|) ^ 2 by ring]
    exact (h2ε.pow 2).add
      ((((hωd.const_mul (2 * b)).mul_const |τ|).congr fun τc ↦ by ring).pow 2)
  have hκ : Tendsto (fun τc : ℝ ↦ ldhoQuadKappaSq τc (ldhoOmegaD ω₀ τc) b ε τ) atTop
      (𝓝 (ldhoQuadKappa0Sq ω₀ b ε τ)) := by
    rw [ldhoQuadKappa0Sq_def]
    exact (((hωd.const_mul b).mul_const |τ|).div hden1 (by positivity)).congr
      fun τc ↦ (ldhoQuadKappaSq_def _ _ _ _ _).symm
  have hlam : Tendsto (fun τc : ℝ ↦ ldhoQuadLambdaSq τc (ldhoOmegaD ω₀ τc) b ε τ) atTop
      (𝓝 (ldhoQuadLambda0Sq ω₀ b ε τ)) := by
    have hnum : Tendsto (fun τc : ℝ ↦ b * |τ| / (2 * τc) + ε) atTop (𝓝 ε) := by
      simpa only [zero_add] using ((h_bτ_2τc.congr fun τc ↦ by ring).add tendsto_const_nhds)
    rw [ldhoQuadLambda0Sq_def]
    exact (hnum.div hden1 (by positivity)).congr fun τc ↦ (ldhoQuadLambdaSq_def _ _ _ _ _).symm
  have hφ : Tendsto (fun τc : ℝ ↦ ldhoQuadPhi τc (ldhoOmegaD ω₀ τc) b ε τ) atTop
      (𝓝 (ldhoQuadPhi0 ω₀ b ε τ)) := by
    have hdiv : Tendsto (fun τc ↦ (-2 * b * ldhoOmegaD ω₀ τc * |τ|) / (b * |τ| / τc + 2 * ε))
        atTop (𝓝 (-b * ω₀ * |τ| / ε)) := by
      rw [show -b * ω₀ * |τ| / ε = (-2 * b * ω₀ * |τ|) / (2 * ε) by field_simp [hε.ne']]
      exact (((hωd.const_mul (-2 * b)).mul_const |τ|).div h2ε (by positivity)).congr
        fun _ ↦ by simp only [Pi.div_apply]
    have harg : Tendsto (fun τc : ℝ ↦
        -2 * b * ldhoOmegaD ω₀ τc * |τ| * τc / (b * |τ| + 2 * ε * τc)) atTop
        (𝓝 (-b * ω₀ * |τ| / ε)) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τc (hτc : 0 < τc); field_simp [hτc.ne']
    rw [ldhoQuadPhi0_def]
    exact ((Real.continuous_arctan.tendsto _).comp harg).congr
      fun τc ↦ (ldhoQuadPhi_def _ _ _ _ _).symm
  have hbase : Tendsto (fun τc : ℝ ↦
      (ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ldhoOmegaD ω₀ τc ^ 2 * |τ| ^ 2) atTop
      (𝓝 (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add h_bτ_2τc).pow 2).add
      (((hωd.pow 2).const_mul (b ^ 2)).mul_const (|τ| ^ 2))
  have hM : Tendsto (fun τc : ℝ ↦ (4 * Real.pi) ^ ((d : ℝ) / 2) *
      ((ε + |τ| * b / (2 * τc)) ^ 2 + b ^ 2 * ldhoOmegaD ω₀ τc ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))
      atTop (𝓝 ((4 * Real.pi) ^ ((d : ℝ) / 2) *
        (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4))) :=
    (hbase.rpow_const (Or.inl (by positivity))).const_mul _
  have hM_ne : (4 * Real.pi) ^ ((d : ℝ) / 2) *
      (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4) ≠ 0 := by positivity
  have htrig := (hκ.mul_const (r ^ 2)).add ((hφ.const_mul (d : ℝ)).div_const 2)
  have hexp_l := (Real.continuous_exp.tendsto _).comp (hlam.neg.mul_const (r ^ 2))
  have hgre : Tendsto (fun τc : ℝ ↦ ldhoQuadGre d τc (ldhoOmegaD ω₀ τc) b ε r τ) atTop
      (𝓝 (Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
          Real.cos (ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
          ((4 * Real.pi) ^ ((d : ℝ) / 2) *
            (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)))) :=
    ((hexp_l.mul ((Real.continuous_cos.tendsto _).comp htrig)).div hM hM_ne).congr fun τc ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]; rw [ldhoQuadGre_def]
  have hgim : Tendsto (fun τc : ℝ ↦ ldhoQuadGim d τc (ldhoOmegaD ω₀ τc) b ε r τ) atTop
      (𝓝 (Real.exp (-ldhoQuadLambda0Sq ω₀ b ε τ * r ^ 2) *
          Real.sin (ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2) /
          ((4 * Real.pi) ^ ((d : ℝ) / 2) *
            (ε ^ 2 + b ^ 2 * ω₀ ^ 2 * |τ| ^ 2) ^ ((d : ℝ) / 4)))) :=
    ((hexp_l.mul ((Real.continuous_sin.tendsto _).comp htrig)).div hM hM_ne).congr fun τc ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply]; rw [ldhoQuadGim_def]
  have hexp_τ : Tendsto (fun τc : ℝ ↦ Real.exp (-|τ| / (2 * τc))) atTop (𝓝 1) := by
    have ht : Tendsto (fun τc : ℝ ↦ -|τ| / (2 * τc)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h_inv.const_mul (-|τ| / 2)).congr fun τc ↦ by ring
    exact Real.exp_zero ▸ ((Real.continuous_exp.tendsto 0).comp ht :
      Tendsto (fun τc ↦ Real.exp (-|τ| / (2 * τc))) _ _)
  have hcos_τ : Tendsto (fun τc : ℝ ↦ Real.cos (ldhoOmegaD ω₀ τc * τ)) atTop
      (𝓝 (Real.cos (ω₀ * |τ|))) :=
    (real_cos_mul_abs ω₀ τ).symm ▸ (Real.continuous_cos.tendsto _).comp (hωd.mul_const τ)
  have hsin_τ : Tendsto (fun τc : ℝ ↦ Real.sin (ldhoOmegaD ω₀ τc * |τ|)) atTop
      (𝓝 (Real.sin (ω₀ * |τ|))) := (Real.continuous_sin.tendsto _).comp (hωd.mul_const |τ|)
  have hcos_abs : Tendsto (fun τc : ℝ ↦ Real.cos (ldhoOmegaD ω₀ τc * |τ|)) atTop
      (𝓝 (Real.cos (ω₀ * |τ|))) := (Real.continuous_cos.tendsto _).comp (hωd.mul_const |τ|)
  have h2ωdτc : Tendsto (fun τc : ℝ ↦ (2 * ldhoOmegaD ω₀ τc * τc)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_inv_atTop_zero.mul ((hωd.const_mul 2).inv₀ (by positivity))).congr
        fun τc ↦ (mul_inv_rev (2 * ldhoOmegaD ω₀ τc) τc).symm
  have hF2 : Tendsto (fun τc : ℝ ↦
      (Real.sin (ldhoOmegaD ω₀ τc * |τ|) * ldhoQuadGre d τc (ldhoOmegaD ω₀ τc) b ε r τ -
        Real.cos (ldhoOmegaD ω₀ τc * |τ|) * ldhoQuadGim d τc (ldhoOmegaD ω₀ τc) b ε r τ) /
        (2 * ldhoOmegaD ω₀ τc * τc)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((hsin_τ.mul hgre).sub (hcos_abs.mul hgim)).mul h2ωdτc
  have hlim_all := (hexp_τ.const_mul c₀).mul (((hcos_τ.mul hgre).add (hsin_τ.mul hgim)).add hF2)
  refine (hlim_all.congr fun τc ↦ (ldhoQuadUnder_def _ _ _ _ _ _ _ _).symm).mono_right
    (le_of_eq (congrArg 𝓝 ?_))
  rw [ldhoQuadVLRT_def, sub_sub, Real.cos_sub (ω₀ * |τ|)
    (ldhoQuadKappa0Sq ω₀ b ε τ * r ^ 2 + (d : ℝ) * ldhoQuadPhi0 ω₀ b ε τ / 2)]
  ring

/-- Full space-time even symmetry of `ldhoQuadVLRT`. -/
theorem ldhoQuadVLRT_even (d : ℕ) (c₀ ω₀ b ε r τ : ℝ) :
    ldhoQuadVLRT d c₀ ω₀ b ε (-r) (-τ) = ldhoQuadVLRT d c₀ ω₀ b ε r τ := by
  simp [ldhoQuadVLRT_def, ldhoQuadLambda0Sq_def, ldhoQuadKappa0Sq_def, ldhoQuadPhi0_def]

/-- Periodic temporal decoupling of `ldhoQuadVLRT` at `b = 0`. -/
theorem ldhoQuadVLRT_b_zero (d : ℕ) (c₀ ω₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (r τ : ℝ) :
    ldhoQuadVLRT d c₀ ω₀ 0 ε r τ =
      (c₀ * Real.cos (ω₀ * |τ|)) *
        (Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) := by
  rw [ldhoQuadVLRT_def, ldhoQuadLambda0Sq_def, ldhoQuadKappa0Sq_def, ldhoQuadPhi0_def]
  simp only [zero_mul, neg_zero, zero_div, Real.arctan_zero, mul_zero, add_zero, sub_zero,
    zero_pow two_ne_zero]
  rw [show -(ε / (4 * ε ^ 2)) * r ^ 2 = -r ^ 2 / (4 * ε) by field_simp [hε.ne'],
    sq_rpow_quarter d hε.le, ← Real.mul_rpow (by positivity) hε.le]
  ring

/-- Covariance admissibility of the VLRT limit kernel `ldhoQuadVLRT`, proved via pointwise closure
`Matrix.PosSemidef.of_tendsto` from `isCovarianceKernel_ldhoQuadUnder`. -/
theorem isCovarianceKernel_ldhoQuadVLRT {d : ℕ} {c₀ ω₀ b ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hω₀ : 0 < ω₀) (hb : 0 ≤ b) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadVLRT d c₀ ω₀ b ε ‖r‖ τ) := by
  rw [ProbabilityTheory.isCovarianceKernel_iff]
  intro I
  refine Matrix.PosSemidef.of_tendsto (l := atTop)
    (K := fun τc (i j : I) ↦ spatiotemporalLagKernel d
      (fun r τ ↦ ldhoQuadUnder d c₀ τc (ldhoOmegaD ω₀ τc) b ε ‖r‖ τ) i.1 j.1) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 / (2 * ω₀))] with τc (hτc_gt : 1 / (2 * ω₀) < τc)
    have hτc : 0 < τc := lt_trans (by positivity) hτc_gt
    exact (ProbabilityTheory.isCovarianceKernel_iff.mp (isCovarianceKernel_ldhoQuadUnder hc₀ hτc
      (ldhoOmegaD_pos_of_underdamped hτc
        (by linarith [(div_lt_iff₀ (by positivity : 0 < 2 * ω₀)).mp hτc_gt])) hb hε)) I
  · intro i j
    simp only [spatiotemporalLagKernel_apply, Matrix.of_apply]
    exact tendsto_ldhoQuadUnder_atTop d c₀ hω₀ hb hε ‖i.1.1 - j.1.1‖ (i.1.2 - j.1.2)

/-! ### 3. Overdamped Quadratic-Dispersion Kernel -/

/-- Exact space-time Fourier inversion of the
quadratic-dispersion LDHO spectral density in the overdamped regime (`ω₀ τ_c < 1 / 2`). -/
theorem spacetimeIFT_ldhoQuadSpectral_over (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ}
    (hω₀ : 0 < ω₀) (hτc : 0 < τc) (hreg : ω₀ * τc < 1 / 2) (hb : 0 ≤ b) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ =
      (ldhoQuadOver d (ldhoC0 σ₀ ω₀ τc) τc (ldhoOmegaD ω₀ τc) b ε ‖r‖ τ : ℂ) := by
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
    (integrable_ldhoQuadSpectralRadial_complex d σ₀ hω₀ hτc hb hε) r τ]
  set c₀ := ldhoC0 σ₀ ω₀ τc
  set ωd := ldhoOmegaD ω₀ τc
  set βs := ldhoBetaSlow τc ωd
  set βf := ldhoBetaFast τc ωd
  have hωd_pos : 0 < ωd :=
    pos_of_mul_pos_right (two_mul_tauC_mul_ldhoOmegaD_pos hω₀ hτc hreg) (by positivity)
  have hlt := two_mul_tauC_mul_ldhoOmegaD_lt_one hω₀ hτc hreg
  have hβs_pos : 0 < βs := by simp only [βs, ldhoBetaSlow_apply]; linarith
  have hβf_pos : 0 < βf := by
    simp only [βf, ldhoBetaFast_apply]; linarith [mul_pos hτc hωd_pos]
  set as : ℝ := ε + b * βs * |τ| / (2 * τc)
  set af : ℝ := ε + b * βf * |τ| / (2 * τc)
  have has_pos : 0 < as := by dsimp [as]; positivity
  have haf_pos : 0 < af := by dsimp [af]; positivity
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦ temporalFourierMode
      (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ) =
      ((c₀ / (4 * ωd * τc) * βf * Real.exp (-βs * |τ| / (2 * τc)) : ℝ) : ℂ) •
          (fun k ↦ Complex.exp (-(as : ℂ) * (‖k‖ ^ 2 : ℂ))) +
        ((-c₀ / (4 * ωd * τc) * βs * Real.exp (-βf * |τ| / (2 * τc)) : ℝ) : ℂ) •
          (fun k ↦ Complex.exp (-(af : ℂ) * (‖k‖ ^ 2 : ℂ))) := by
    ext k; rw [temporalFourierMode_ldhoQuadSpectral_over d σ₀ hω₀ hτc hreg hb ε k τ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; dsimp [c₀, ωd, βs, βf, as, af]; ring
  rw [hmode, MeasureTheory.fourierPhysInv_add
      ((MeasureTheory.integrable_cexp_neg_mul_norm_sq (a := (as : ℂ)) has_pos).smul _)
      ((MeasureTheory.integrable_cexp_neg_mul_norm_sq (a := (af : ℂ)) haf_pos).smul _),
    MeasureTheory.fourierPhysInv_smul, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq (a := (as : ℂ)) has_pos r,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq (a := (af : ℂ)) haf_pos r,
    finrank_euclideanSpace_fin]
  have hgauss_term : ∀ (β a : ℝ), 0 < a → a = ε + b * β * |τ| / (2 * τc) →
      0 < 2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc →
      ((4 * Real.pi : ℂ) * (a : ℂ)) ^ (-(d : ℂ) / 2) *
          Complex.exp (-((‖r‖ ^ 2 : ℂ) / (4 * (a : ℂ)))) =
        (((τc ^ ((d : ℝ) / 2) *
            Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| * β + 4 * ε * τc)) /
            (2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) := by
    intro β a ha ha_eq hden_pos
    have hpow : ((4 * Real.pi : ℂ) * (a : ℂ)) ^ (-(d : ℂ) / 2) =
        ((τc ^ ((d : ℝ) / 2) /
          (2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (4 * Real.pi : ℂ) * (a : ℂ) = ((4 * Real.pi * a : ℝ) : ℂ) by push_cast; rfl,
        show -(d : ℂ) / 2 = ((-(d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * a)]
      congr 1
      rw [show 4 * Real.pi * a = (2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc) / τc by
          rw [ha_eq]; field_simp [hτc.ne']; ring,
        Real.div_rpow hden_pos.le hτc.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg hden_pos.le, Real.rpow_neg hτc.le, inv_div_inv]
    have hexp_r : -‖r‖ ^ 2 / (4 * a) = -‖r‖ ^ 2 * τc / (2 * b * |τ| * β + 4 * ε * τc) := by
      rw [show 2 * b * |τ| * β + 4 * ε * τc = 4 * τc * a by
        rw [ha_eq]; field_simp [hτc.ne']; ring]
      field_simp [hτc.ne', ha.ne']
    have hexp : Complex.exp (-((‖r‖ ^ 2 : ℂ) / (4 * (a : ℂ)))) =
        (Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| * β + 4 * ε * τc)) : ℂ) := by
      rw [Complex.ofReal_exp, ← hexp_r]; congr 1; push_cast; ring
    rw [hpow, hexp, ← Complex.ofReal_mul]; congr 1; ring
  rw [hgauss_term βs as has_pos rfl (by positivity),
    hgauss_term βf af haf_pos rfl (by positivity), ldhoQuadOver_def]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
  set Es := Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| * βs + 4 * ε * τc))
  set Ef := Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| * βf + 4 * ε * τc))
  set Ds := (2 * Real.pi * b * βs * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2)
  set Df := (2 * Real.pi * b * βf * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2)
  rw [show c₀ / (4 * ωd * τc) * βf * Real.exp (-βs * |τ| / (2 * τc)) *
        (τc ^ ((d : ℝ) / 2) * Es / Ds) +
      -c₀ / (4 * ωd * τc) * βs * Real.exp (-βf * |τ| / (2 * τc)) *
        (τc ^ ((d : ℝ) / 2) * Ef / Df) =
      c₀ * (τc⁻¹ * τc ^ ((d : ℝ) / 2)) / (4 * ωd) *
        (βf * (Real.exp (-βs * |τ| / (2 * τc)) * Es) / Ds -
          βs * (Real.exp (-βf * |τ| / (2 * τc)) * Ef) / Df) by ring,
    show τc⁻¹ * τc ^ ((d : ℝ) / 2) = τc ^ ((d : ℝ) / 2 - 1) by
      rw [Real.rpow_sub hτc, Real.rpow_one]; ring,
    show Real.exp (-βs * |τ| / (2 * τc)) * Es =
      Real.exp (-βs * |τ| / (2 * τc) - ‖r‖ ^ 2 * τc / (2 * b * |τ| * βs + 4 * ε * τc)) by
      dsimp [Es]; rw [← Real.exp_add]; congr 1; ring,
    show Real.exp (-βf * |τ| / (2 * τc)) * Ef =
      Real.exp (-βf * |τ| / (2 * τc) - ‖r‖ ^ 2 * τc / (2 * b * |τ| * βf + 4 * ε * τc)) by
      dsimp [Ef]; rw [← Real.exp_add]; congr 1; ring]

private lemma exists_overdamped_params {c₀ τc ωd : ℝ} (hc₀ : 0 ≤ c₀) (hτc : 0 < τc)
    (hωd : 0 < ωd) (hreg : 2 * τc * ωd < 1) :
    ∃ σ₀ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ * τc < 1 / 2 ∧
      ldhoOmegaD ω₀ τc = ωd ∧ ldhoC0 σ₀ ω₀ τc = c₀ ∧ (0 < c₀ → σ₀ ≠ 0) := by
  have hωd_lt : ωd ^ 2 < 1 / (4 * τc ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * τc ^ 2)]; nlinarith [mul_pos hτc hωd]
  let ω₀ : ℝ := √(1 / (4 * τc ^ 2) - ωd ^ 2)
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr (sub_pos.mpr hωd_lt)
  have hω₀_sq : ω₀ ^ 2 = 1 / (4 * τc ^ 2) - ωd ^ 2 := Real.sq_sqrt (sub_pos.mpr hωd_lt).le
  refine ⟨√(2 * c₀ * τc * ω₀ ^ 2), ω₀, hω₀_pos,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by
      rw [mul_pow, hω₀_sq]; field_simp [hτc.ne']
      nlinarith [sq_pos_of_pos hωd, sq_pos_of_pos hτc]),
    ?_, ?_, fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  · rw [ldhoOmegaD_def, hω₀_sq, show 1 / (4 * τc ^ 2) - ωd ^ 2 - 1 / (4 * τc ^ 2) = -(ωd ^ 2) by
      ring, abs_neg, abs_of_nonneg (sq_nonneg ωd), Real.sqrt_sq hωd.le]
  · rw [ldhoC0_apply, Real.sq_sqrt (by positivity)]; field_simp [hτc.ne', hω₀_pos.ne']

/-- The quadratic-dispersion overdamped LDHO kernel is an admissible stationary spatiotemporal
covariance kernel for `0 ≤ c₀`, `0 < τ_c`, `0 < ω̃_d`, `2 τ_c ω̃_d < 1`, `0 ≤ b`, `0 < ε`. -/
theorem isCovarianceKernel_ldhoQuadOver {d : ℕ} {c₀ τc ωd b ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hreg : 2 * τc * ωd < 1) (hb : 0 ≤ b) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadOver d c₀ τc ωd b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg', rfl, rfl, _⟩ := exists_overdamped_params hc₀ hτc hωd hreg
  exact isCovarianceKernel_of_quadIFT hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_over d σ₀ hω₀ hτc hreg' hb hε)

/-- Strict positive definiteness of the quadratic-dispersion overdamped LDHO kernel when
`0 < c₀`, `0 < τ_c`, `0 < ω̃_d`, `2 τ_c ω̃_d < 1`, `0 ≤ b`, `0 < ε`. -/
theorem isPosDefinite_ldhoQuadOver {d : ℕ} {c₀ τc ωd b ε : ℝ} (hc₀ : 0 < c₀)
    (hτc : 0 < τc) (hωd : 0 < ωd) (hreg : 2 * τc * ωd < 1) (hb : 0 ≤ b) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadOver d c₀ τc ωd b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg', rfl, rfl, hσ₀⟩ := exists_overdamped_params hc₀.le hτc hωd hreg
  exact isPosDefinite_of_quadIFT (hσ₀ hc₀) hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_over d σ₀ hω₀ hτc hreg' hb hε)

/-- Full space-time even symmetry of `ldhoQuadOver`. -/
theorem ldhoQuadOver_even (d : ℕ) (c₀ τc ωd b ε r τ : ℝ) :
    ldhoQuadOver d c₀ τc ωd b ε (-r) (-τ) = ldhoQuadOver d c₀ τc ωd b ε r τ := by
  simp [ldhoQuadOver_def]

/-- Spatial marginal covariance of `ldhoQuadOver`. -/
theorem ldhoQuadOver_spatialMarginal (d : ℕ) (c₀ : ℝ) {τc ωd : ℝ} (hτc : 0 < τc)
    (hωd : ωd ≠ 0) (b : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    spatialMarginal (ldhoQuadOver d c₀ τc ωd b ε) r =
      c₀ * Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
  rw [spatialMarginal_apply, ldhoQuadOver_def]
  simp only [abs_zero, mul_zero, zero_mul, zero_div, zero_sub, zero_add]
  rw [Real.mul_rpow (by positivity) hτc.le,
    show -(r ^ 2 * τc / (4 * ε * τc)) = -r ^ 2 / (4 * ε) by field_simp [hτc.ne', hε.ne'],
    ← sub_div, ← sub_mul, show ldhoBetaFast τc ωd - ldhoBetaSlow τc ωd = 4 * τc * ωd by
      rw [ldhoBetaFast_apply, ldhoBetaSlow_apply]; ring,
    show τc ^ ((d : ℝ) / 2 - 1) = τc ^ ((d : ℝ) / 2) * τc⁻¹ by
      rw [Real.rpow_sub hτc, Real.rpow_one, div_eq_mul_inv]]
  field_simp [hωd, hτc.ne', (Real.rpow_pos_of_pos hτc ((d : ℝ) / 2)).ne']

/-- Temporal marginal covariance of `ldhoQuadOver`. -/
theorem ldhoQuadOver_temporalMarginal (d : ℕ) (c₀ τc ωd b ε τ : ℝ) :
    temporalMarginal (ldhoQuadOver d c₀ τc ωd b ε) τ =
      (c₀ * τc ^ ((d : ℝ) / 2 - 1) / (4 * ωd)) *
        (ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
            (2 * Real.pi * b * ldhoBetaSlow τc ωd * |τ| + 4 * Real.pi * ε * τc) ^ ((d : ℝ) / 2) -
          ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) /
            (2 * Real.pi * b * ldhoBetaFast τc ωd * |τ| + 4 * Real.pi * ε * τc) ^
              ((d : ℝ) / 2)) := by
  rw [temporalMarginal_apply, ldhoQuadOver_def]; simp

/-- Separable decoupling of `ldhoQuadOver` when `b = 0`. -/
theorem ldhoQuadOver_b_zero (d : ℕ) (c₀ : ℝ) {τc ωd : ℝ} (hτc : 0 < τc) (hωd : ωd ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (r τ : ℝ) :
    ldhoQuadOver d c₀ τc ωd 0 ε r τ =
      (c₀ / (4 * ωd * τc) *
          (ldhoBetaFast τc ωd * Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) -
            ldhoBetaSlow τc ωd * Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)))) *
        (Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) := by
  rw [ldhoQuadOver_def]; simp only [mul_zero, zero_mul, zero_add]
  rw [Real.mul_rpow (by positivity) hτc.le,
    show r ^ 2 * τc / (4 * ε * τc) = r ^ 2 / (4 * ε) by field_simp [hτc.ne', hε.ne'],
    show τc ^ ((d : ℝ) / 2 - 1) = τc ^ ((d : ℝ) / 2) * τc⁻¹ by
      rw [Real.rpow_sub hτc, Real.rpow_one, div_eq_mul_inv],
    sub_eq_add_neg (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)),
    sub_eq_add_neg (-ldhoBetaFast τc ωd * |τ| / (2 * τc)), Real.exp_add, Real.exp_add]
  field_simp [hωd, hτc.ne', (Real.rpow_pos_of_pos hτc ((d : ℝ) / 2)).ne']

/-! ### 4. Critically Damped Kernel, Laplacian Identity, and `ω̃_d → 0⁺` Limit -/

/-- Exact `-Δ C₁ = C₂` Gaussian Laplacian identity (`\label{theo:ldho-kernel-st-crit}`, `L1502`)
linking the spatial Laplacian of the critical-damping kernel `C₁` to the `k²`-weighted inverse
Fourier transform `C₂`. -/
theorem neg_laplacian_critGaussian_eq (d : ℕ) {a : ℝ} (ha : 0 < a)
    (r : EuclideanSpace ℝ (Fin d)) :
    -(Δ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (4 * Real.pi * a) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * a))) r) =
      (MeasureTheory.fourierPhysInv (fun k : EuclideanSpace ℝ (Fin d) ↦
        ((‖k‖ ^ 2 * Real.exp (-a * ‖k‖ ^ 2) : ℝ) : ℂ)) r).re := by
  have hcd : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / (4 * a)) * ‖x‖ ^ 2)) r :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
        (4 * Real.pi * a) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * a))) =
        ((4 * Real.pi * a) ^ (-(d : ℝ) / 2) : ℝ) •
          fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / (4 * a)) * ‖x‖ ^ 2) by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; congr 2; ring,
    InnerProductSpace.laplacian_smul _ hcd, smul_eq_mul,
    laplacian_gaussian_radial (d := d) (1 / (4 * a)) r,
    MeasureTheory.fourierPhysInv_norm_sq_mul_exp_neg_mul_norm_sq ha r,
    finrank_euclideanSpace_fin, Complex.ofReal_re]
  field_simp [ha.ne']; ring

/-- Exact space-time Fourier inversion of the
quadratic-dispersion LDHO spectral density at critical damping (`ω₀ τ_c = 1 / 2`). -/
theorem spacetimeIFT_ldhoQuadSpectral_crit (d : ℕ) (σ₀ : ℝ) {ω₀ τc b ε : ℝ}
    (hτc : 0 < τc) (hreg : ω₀ * τc = 1 / 2) (hb : 0 ≤ b) (hε : 0 < ε)
    (r : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    spacetimeIFT d (fun k ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k‖ ω : ℂ)) r τ =
      (ldhoQuadCrit d (ldhoC0 σ₀ ω₀ τc) τc b ε ‖r‖ τ : ℂ) := by
  have hω₀ : 0 < ω₀ := pos_of_mul_pos_left (by linarith) hτc.le
  rw [spacetimeIFT_eq_fourierPhysInv_temporalFourierMode d
    (integrable_ldhoQuadSpectralRadial_complex d σ₀ hω₀ hτc hb hε) r τ]
  set c₀ := ldhoC0 σ₀ ω₀ τc
  set a : ℝ := ε + b * |τ| / (2 * τc)
  have ha_pos : 0 < a := by dsimp [a]; linarith [show 0 ≤ b * |τ| / (2 * τc) by positivity]
  have hmode : (fun k : EuclideanSpace ℝ (Fin d) ↦ temporalFourierMode
      (fun k' ω ↦ (ldhoQuadSpectralRadial σ₀ ω₀ τc b ε ‖k'‖ ω : ℂ)) k τ) =
      ((c₀ * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc)) : ℝ) : ℂ) •
          (fun k ↦ Complex.exp (-(a : ℂ) * (‖k‖ ^ 2 : ℂ))) +
        ((c₀ * Real.exp (-|τ| / (2 * τc)) * (b * |τ| / (2 * τc)) : ℝ) : ℂ) •
          (fun k ↦ ((‖k‖ ^ 2 * Real.exp (-a * ‖k‖ ^ 2) : ℝ) : ℂ)) := by
    ext k; rw [temporalFourierMode_ldhoQuadSpectral_crit d σ₀ hτc hreg hb ε k τ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1; dsimp [c₀, a]; ring
  have hint2 : Integrable (((c₀ * Real.exp (-|τ| / (2 * τc)) * (b * |τ| / (2 * τc)) : ℝ) : ℂ) •
      fun k : EuclideanSpace ℝ (Fin d) ↦ ((‖k‖ ^ 2 * Real.exp (-a * ‖k‖ ^ 2) : ℝ) : ℂ)) :=
    (((MeasureTheory.integrable_norm_sq_mul_exp_neg_mul_norm_sq
      (E := EuclideanSpace ℝ (Fin d)) ha_pos).ofReal (𝕜 := ℂ)).congr
      (.of_forall fun _ ↦ rfl)).smul _
  rw [hmode, MeasureTheory.fourierPhysInv_add ((MeasureTheory.integrable_cexp_neg_mul_norm_sq
        (E := EuclideanSpace ℝ (Fin d)) (a := (a : ℂ)) ha_pos).smul _) hint2,
    MeasureTheory.fourierPhysInv_smul, MeasureTheory.fourierPhysInv_smul,
    MeasureTheory.fourierPhysInv_cexp_neg_mul_norm_sq (a := (a : ℂ)) ha_pos r,
    MeasureTheory.fourierPhysInv_norm_sq_mul_exp_neg_mul_norm_sq ha_pos r,
    finrank_euclideanSpace_fin]
  have hpow_r : (4 * Real.pi * a) ^ (-(d : ℝ) / 2) =
      (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) := by
    rw [show 4 * Real.pi * a = 2 * Real.pi * (b * |τ| + 2 * ε * τc) / τc by
        dsimp [a]; field_simp [hτc.ne']; ring,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  have hpow_c : ((4 * Real.pi : ℂ) * (a : ℂ)) ^ (-(d : ℂ) / 2) =
      (((τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (4 * Real.pi : ℂ) * (a : ℂ) = ((4 * Real.pi * a : ℝ) : ℂ) by push_cast; rfl,
      show -(d : ℂ) / 2 = ((-(d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * a), hpow_r]
  have hexp_arg : -‖r‖ ^ 2 / (4 * a) = -‖r‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc) := by
    dsimp [a]; field_simp [hτc.ne']; ring
  have hexp_c : Complex.exp (-((‖r‖ ^ 2 : ℂ) / (4 * (a : ℂ)))) =
      (Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) : ℂ) := by
    rw [Complex.ofReal_exp, ← hexp_arg]; congr 1; push_cast; ring
  rw [hpow_c, hpow_r, hexp_c, congrArg Real.exp hexp_arg, ldhoQuadCrit_def]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  set P := (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2)
  set Er := Real.exp (-‖r‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc))
  have hcomb_exp : Real.exp (-|τ| / (2 * τc)) * Er =
      Real.exp (-|τ| / (2 * τc) - ‖r‖ ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) := by
    dsimp [Er]; rw [← Real.exp_add]; congr 1; ring
  have halg : (b * |τ| / (2 * τc)) * ((d : ℝ) / (2 * a) - ‖r‖ ^ 2 / (4 * a ^ 2)) =
      -(‖r‖ ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2) -
        (d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc)) := by
    dsimp [a]; field_simp [hτc.ne']; ring
  rw [show c₀ * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc)) * (P * Er) +
        c₀ * Real.exp (-|τ| / (2 * τc)) * (b * |τ| / (2 * τc)) *
          (P * Er * ((d : ℝ) / (2 * a) - ‖r‖ ^ 2 / (4 * a ^ 2))) =
      c₀ * P * (Real.exp (-|τ| / (2 * τc)) * Er) *
        (1 + |τ| / (2 * τc) +
          (b * |τ| / (2 * τc)) * ((d : ℝ) / (2 * a) - ‖r‖ ^ 2 / (4 * a ^ 2))) by ring,
    hcomb_exp, halg]
  ring

private lemma exists_crit_params {c₀ τc : ℝ} (hc₀ : 0 ≤ c₀) (hτc : 0 < τc) :
    ∃ σ₀ ω₀ : ℝ, 0 < ω₀ ∧ ω₀ * τc = 1 / 2 ∧
      ldhoC0 σ₀ ω₀ τc = c₀ ∧ (0 < c₀ → σ₀ ≠ 0) := by
  let ω₀ : ℝ := 1 / (2 * τc)
  have hω₀_pos : 0 < ω₀ := by positivity
  let σ₀ : ℝ := √(2 * c₀ * τc * ω₀ ^ 2)
  refine ⟨σ₀, ω₀, hω₀_pos, by dsimp [ω₀]; field_simp [hτc.ne'], ?_,
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  rw [ldhoC0_apply, Real.sq_sqrt (by positivity)]; field_simp [hτc.ne', hω₀_pos.ne']

/-- The quadratic-dispersion critically damped LDHO kernel is an admissible stationary
spatiotemporal covariance kernel for `0 ≤ c₀`, `0 < τ_c`, `0 ≤ b`, `0 < ε`. -/
theorem isCovarianceKernel_ldhoQuadCrit {d : ℕ} {c₀ τc b ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    ProbabilityTheory.IsCovarianceKernel (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadCrit d c₀ τc b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg, rfl, _⟩ := exists_crit_params hc₀ hτc
  exact isCovarianceKernel_of_quadIFT hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_crit d σ₀ hτc hreg hb hε)

/-- Strict positive definiteness of the quadratic-dispersion critically damped LDHO kernel when
`0 < c₀`, `0 < τ_c`, `0 ≤ b`, `0 < ε`. -/
theorem isPosDefinite_ldhoQuadCrit {d : ℕ} {c₀ τc b ε : ℝ} (hc₀ : 0 < c₀)
    (hτc : 0 < τc) (hb : 0 ≤ b) (hε : 0 < ε) :
    IsPosDefinite (spatiotemporalLagKernel d fun r τ ↦
      ldhoQuadCrit d c₀ τc b ε ‖r‖ τ) := by
  obtain ⟨σ₀, ω₀, hω₀, hreg, rfl, hσ₀⟩ := exists_crit_params hc₀.le hτc
  exact isPosDefinite_of_quadIFT (hσ₀ hc₀) hω₀ hτc hb hε
    (spacetimeIFT_ldhoQuadSpectral_crit d σ₀ hτc hreg hb hε)

/-- Full space-time even symmetry of `ldhoQuadCrit`. -/
theorem ldhoQuadCrit_even (d : ℕ) (c₀ τc b ε r τ : ℝ) :
    ldhoQuadCrit d c₀ τc b ε (-r) (-τ) = ldhoQuadCrit d c₀ τc b ε r τ := by
  simp [ldhoQuadCrit_def]

/-- Spatial marginal covariance of `ldhoQuadCrit`. -/
theorem ldhoQuadCrit_spatialMarginal (d : ℕ) (c₀ : ℝ) {τc : ℝ} (hτc : 0 < τc) (b : ℝ)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    spatialMarginal (ldhoQuadCrit d c₀ τc b ε) r =
      c₀ * Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2) := by
  rw [spatialMarginal_apply, ldhoQuadCrit_def]
  simp only [abs_zero, mul_zero, zero_mul, add_zero, zero_add, neg_zero, zero_div, sub_zero]
  rw [show τc / (2 * Real.pi * (2 * ε * τc)) = (4 * Real.pi * ε)⁻¹ by
      field_simp [hτc.ne', hε.ne']; ring,
    show r ^ 2 * τc / (4 * ε * τc) = r ^ 2 / (4 * ε) by field_simp [hτc.ne', hε.ne'],
    Real.inv_rpow (by positivity), zero_sub, ← neg_div]
  ring

/-- Temporal marginal covariance of `ldhoQuadCrit`. -/
theorem ldhoQuadCrit_temporalMarginal (d : ℕ) (c₀ τc b ε τ : ℝ) :
    temporalMarginal (ldhoQuadCrit d c₀ τc b ε) τ =
      c₀ * (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) *
        Real.exp (-|τ| / (2 * τc)) *
        (1 + |τ| / (2 * τc) + (d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc)) := by
  rw [temporalMarginal_apply, ldhoQuadCrit_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    sub_zero]
  ring_nf

/-- Separable decoupling of `ldhoQuadCrit` when `b = 0`. -/
theorem ldhoQuadCrit_b_zero (d : ℕ) (c₀ : ℝ) {τc : ℝ} (hτc : 0 < τc) {ε : ℝ} (hε : 0 < ε)
    (r τ : ℝ) :
    ldhoQuadCrit d c₀ τc 0 ε r τ =
      (c₀ * Real.exp (-|τ| / (2 * τc)) * (1 + |τ| / (2 * τc))) *
        (Real.exp (-r ^ 2 / (4 * ε)) / (4 * Real.pi * ε) ^ ((d : ℝ) / 2)) := by
  rw [ldhoQuadCrit_def]; simp only [zero_mul, mul_zero, zero_div, sub_zero, zero_add]
  rw [show τc / (2 * Real.pi * (2 * ε * τc)) = (4 * Real.pi * ε)⁻¹ by
      field_simp [hτc.ne', hε.ne']; ring,
    show r ^ 2 * τc / (4 * ε * τc) = r ^ 2 / (4 * ε) by field_simp [hτc.ne', hε.ne'],
    Real.inv_rpow (by positivity), sub_eq_add_neg, Real.exp_add, ← neg_div]
  ring

/-- Critical-damping limit of the overdamped kernel (`\label{theo:ldho-kernel-st-crit}` Remark):
holding `c₀, τ_c, b, ε, r, τ` fixed with `0 < τ_c`, `0 ≤ b`, `0 < ε`,
`ldhoQuadOver d c₀ τc ωd b ε r τ → ldhoQuadCrit d c₀ τc b ε r τ` as `ω̃_d → 0⁺`. -/
theorem tendsto_ldhoQuadOver_nhdsGT_zero (d : ℕ) (c₀ : ℝ) {τc b ε : ℝ} (hτc : 0 < τc)
    (hb : 0 ≤ b) (hε : 0 < ε) (r τ : ℝ) :
    Tendsto (fun ωd : ℝ ↦ ldhoQuadOver d c₀ τc ωd b ε r τ) (𝓝[>] 0)
      (𝓝 (ldhoQuadCrit d c₀ τc b ε r τ)) := by
  let N : ℝ → ℝ := fun β ↦ 2 - β
  let E : ℝ → ℝ := fun β ↦
    Real.exp (-β * |τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| * β + 4 * ε * τc))
  let D : ℝ → ℝ := fun β ↦ (2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc) ^ (-((d : ℝ) / 2))
  let G : ℝ → ℝ := fun β ↦ N β * E β * D β
  have hden1_pos : 0 < 2 * b * |τ| + 4 * ε * τc := by positivity
  have hden2_pos : 0 < 2 * Real.pi * (b * |τ| + 2 * ε * τc) := by positivity
  have hden2_eq : 2 * Real.pi * b * 1 * |τ| + 4 * Real.pi * ε * τc =
      2 * Real.pi * (b * |τ| + 2 * ε * τc) := by ring
  have hN : HasDerivAt N (-1) 1 :=
    (((hasDerivAt_id (1 : ℝ)).neg.add_const (2 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun β ↦ by dsimp [N]; ring)).congr_deriv (by ring)
  have hE : HasDerivAt E
      (E 1 * (-|τ| / (2 * τc) + r ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2))) 1 := by
    have h1 : HasDerivAt (fun β : ℝ ↦ -β * |τ| / (2 * τc)) (-|τ| / (2 * τc)) 1 :=
      (((hasDerivAt_id 1).neg.mul_const |τ|).div_const (2 * τc)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun β : ℝ ↦ r ^ 2 * τc / (2 * b * |τ| * β + 4 * ε * τc))
        (-(r ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2))) 1 := by
      have hlin : HasDerivAt (fun β : ℝ ↦ 2 * b * |τ| * β + 4 * ε * τc) (2 * b * |τ|) 1 := by
        simpa using ((hasDerivAt_id 1).const_mul (2 * b * |τ|)).add_const (4 * ε * τc)
      refine ((hlin.inv (by simpa only [mul_one] using hden1_pos.ne') |>.const_mul
        (r ^ 2 * τc)).congr_of_eventuallyEq (.of_forall fun β ↦ by
          dsimp; rw [div_eq_mul_inv])).congr_deriv ?_
      rw [mul_one]; field_simp [hden1_pos.ne']; ring
    refine (h1.sub h2).exp.congr_deriv ?_; dsimp only [E, Pi.sub_apply]; ring
  have hD : HasDerivAt D (D 1 * (-(d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc))) 1 := by
    have hlin : HasDerivAt (fun β : ℝ ↦ 2 * Real.pi * b * β * |τ| + 4 * Real.pi * ε * τc)
        (2 * Real.pi * b * |τ|) 1 :=
      ((((hasDerivAt_id 1).const_mul (2 * Real.pi * b)).mul_const |τ|).add_const
        (4 * Real.pi * ε * τc)).congr_deriv (by ring)
    refine (hlin.rpow_const (Or.inl (hden2_eq ▸ hden2_pos.ne'))).congr_deriv ?_
    have hsplit : (2 * Real.pi * b * 1 * |τ| + 4 * Real.pi * ε * τc) ^ (-((d : ℝ) / 2) - 1) =
        D 1 * (2 * Real.pi * (b * |τ| + 2 * ε * τc))⁻¹ := by
      dsimp only [D]; rw [hden2_eq, sub_eq_add_neg, Real.rpow_add hden2_pos, Real.rpow_neg_one]
    rw [hsplit]; field_simp [Real.pi_ne_zero, hden2_pos.ne']; ring
  let dG1 : ℝ := E 1 * D 1 * (-1 - |τ| / (2 * τc) +
    (r ^ 2 * b * |τ| * τc / (2 * (b * |τ| + 2 * ε * τc) ^ 2) -
      (d : ℝ) * b * |τ| / (2 * b * |τ| + 4 * ε * τc)))
  have hG : HasDerivAt G dG1 1 := by
    refine ((hN.mul hE).mul hD).congr_deriv ?_; dsimp only [Pi.mul_apply, N, dG1]; ring
  have hslopeR : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (1 + t) - G 1)) (𝓝[>] 0) (𝓝 dG1) := by
    simpa only [smul_eq_mul] using hG.tendsto_slope_zero_right
  have hneg_tend : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt_zero.mpr ht)
  have hslopeL : Tendsto (fun t : ℝ ↦ (-t)⁻¹ * (G (1 - t) - G 1)) (𝓝[>] 0) (𝓝 dG1) :=
    ((hG.tendsto_slope_zero_left).comp hneg_tend).congr fun t ↦ by
      dsimp only [Function.comp_apply, smul_eq_mul]; rw [sub_eq_add_neg 1 t]
  have hsymm : Tendsto (fun t : ℝ ↦ (G (1 + t) - G (1 - t)) / (2 * t)) (𝓝[>] 0) (𝓝 dG1) := by
    have havg := (hslopeR.add hslopeL).div_const 2
    rw [add_self_div_two] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']; ring
  have h2τc_0 : Tendsto (fun ωd : ℝ ↦ 2 * τc * ωd) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (2 * τc)).mono_left
        nhdsWithin_le_nhds
  have h2τc : Tendsto (fun ωd : ℝ ↦ 2 * τc * ωd) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2τc_0
      (eventually_nhdsWithin_of_forall fun _ hωd ↦ mul_pos (by positivity) hωd)
  have hcomb := (hsymm.comp h2τc).const_mul (-(c₀ * τc ^ ((d : ℝ) / 2)))
  have hlim_eq : -(c₀ * τc ^ ((d : ℝ) / 2)) * dG1 = ldhoQuadCrit d c₀ τc b ε r τ := by
    have hE1 : E 1 = Real.exp (-|τ| / (2 * τc) - r ^ 2 * τc / (2 * b * |τ| + 4 * ε * τc)) := by
      dsimp [E]; ring_nf
    have hD1 : τc ^ ((d : ℝ) / 2) * D 1 =
        (τc / (2 * Real.pi * (b * |τ| + 2 * ε * τc))) ^ ((d : ℝ) / 2) := by
      dsimp [D]
      rw [hden2_eq, Real.rpow_neg hden2_pos.le, ← div_eq_mul_inv,
        Real.div_rpow hτc.le hden2_pos.le]
    dsimp only [dG1]; rw [ldhoQuadCrit_def, ← hD1, hE1]; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * τc))] with ωd hωd_mem
  have hωd : 0 < ωd := hωd_mem.1
  have hs_pos : 0 < 1 - 2 * τc * ωd := by
    have hlt := (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * τc)).mp hωd_mem.2; linarith
  dsimp only [Function.comp_apply, G, N, E, D]
  rw [ldhoQuadOver_def, ldhoBetaSlow_apply, ldhoBetaFast_apply,
    Real.rpow_neg (by positivity) ((d : ℝ) / 2), Real.rpow_neg (by positivity) ((d : ℝ) / 2),
    show τc ^ ((d : ℝ) / 2) = τc ^ ((d : ℝ) / 2 - 1) * τc by
      rw [Real.rpow_sub hτc, Real.rpow_one, div_mul_cancel₀ _ hτc.ne']]
  field_simp [hτc.ne', hωd.ne']; ring

end Papers.arxiv_2302_09580

end
