module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_09030.InverseScatteringRH

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Nonlinear Steepest Descent and Derivation of the Whitham Equations

This module formalizes Section 5 and Subsection 5.1 (*The Steepest Descent Method* and *Reduction
of the Problem*) of Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation Problems in
Statistical Mechanics* (`arXiv:2307.09030v1`):

1. **$t = 1$ Saddle-Point Legendre Transform (Eqs. 5.5–5.6)**: Under sign-corrected
   $x = i (\log a)'(k^*(x))$ (`\label{teq1GeneralEq}`, Eq. 5.5) and
   $\Phi(x) = k^*(x) x - i \log a(k^*(x))$ (Eq. 5.6), $\Phi'(x) = k^*(x)$ and
   $\partial_x q = -\frac{1}{2} v q$ for $k^*(x) = i v(x) / 2$.
2. **$g$-Function Conjugation and Steepest Descent (Eqs. 5.7–5.16, Figs. `RHdoubling`,
   `RGdeformed`)**: Conjugation $\tilde{G} = e^{g_+ \sigma_z} G e^{-g_- \sigma_z}$ preserves RH
   jumps, decomposes `mftJumpG` across Regions I–III, and yields $x < 0$ symmetry (Eq. 5.16).
3. **Singular Differential $dw_{\mathrm{sing}}$ and Hodograph Equations (Eqs. 5.17–5.31)**: We
   evaluate $dw_{\mathrm{sing}}/dk$ (Eq. 5.23) at $\lambda_{1,2} = \frac{i v}{2} \mp s$
   ($s^2 = \rho$, Eqs. 5.24–5.25), prove equivalence with Eqs. (5.26)–(5.27), prove finite
   $\partial_x v$ forces $\rho = 0$ at $t = 1$ (Eqs. 5.28–5.30), and prove
   `Eq. (5.26) → Eq. (5.31)` as $\rho \to 0$ (`hodograph_rho_zero_limit`).
4. **Meromorphic Differentials and Whitham PDEs (Eqs. 5.33–5.36)**: For $d\Omega_x, d\Omega_t$ on
   $R_2(k)$ (Eq. 5.34), we prove `HasDerivAt`/`deriv` identities on `Complex.slitPlane` and
   equivalence of $\partial_t d\Omega_x = 2 i \partial_x d\Omega_t$ (Eq. 5.33) with
   `IsWhithamTwoWaveOn` (Eq. 5.36).
5. **Section 5 Errata Counterexamples**: Witnesses for printed discrepancies in Eqs. `(5.1)`,
   `(5.5)`, `(5.11)`, `(5.27)`, `(5.30)`, `(5.31)`, and `(5.33)`–`(5.34)`.

## Main declarations

* Eqs. `5.5`–`5.6`: `saddleLegendrePhase`, `t1_legendre_deriv`, `t1_saddle_coleHopf_ode`.
* Eqs. `5.7`–`5.16`: `conjugateRHJump`, `conjugateRHFactor`, `conjugated_rh_jump_preserved`,
  `sdFactorG1`, `sdFactorG2`, `sd_region1_factorization`, `sd_region2_factorization`, `sdCutJump`,
  `det_sdCutJump`, `sdMidMatrix`, `sd_rh_doubling_bridge`, `conjugateRHJump_mftJumpG_region1`,
  `conjugateRHJump_region1_asymptotic`, `conjugateRHJump_region2_asymptotic`,
  `conjugateRHJump_region3_cut`, `sd_contour_offdiag_norm`, `sd_neg_x_symmetry_conjugation`.
* Eqs. `5.17`–`5.31`: `spectralR2`, `dwSingCoeff`, `cauchyIntervalTerm`, `cauchyContourTerm`,
  `dwSing_branch_eval`, `dwSing_vanish_iff_hodograph`,
  `dwSing_vanish_iff_hodograph_intervalIntegral`, `dwSing_intervalIntegral_witness`,
  `t1HodographIntegral`, `t1RhoIntegral`, `hasDerivAt_t1HodographIntegral`,
  `t1_hodograph_deriv_nonzero_forces_rho_zero`, `tendsto_hodograph_integral_rho_zero`,
  `tendsto_cauchyContourTerm_div_diff_rho_zero`, `hodograph_rho_zero_limit`,
  `hodograph_rho_zero_limit_witness`.
* Eqs. `5.33`–`5.36`: `dOmegaXCoeff`, `dOmegaTCoeff`, `dOmega_compatibility_residual_identity`,
  `dOmega_compatibility_iff_whithamTwoWave`, `hasDerivAt_dOmegaXCoeff_time`,
  `hasDerivAt_dOmegaTCoeff_space`, `dOmega_deriv_compatibility_iff_whithamTwoWave`.
* Errata: `printed_eq5_*`, `printed_eq5_30_missing_sigma_counterexample` (`WhithamArxiv2.tex` lines
  312, 332, 376, 480, 490, 496, 509, 513).
-/

public section

namespace Papers.arxiv_2307_09030

open scoped Topology

private lemma hasDerivAt_ofReal_ℂ (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)

private lemma norm_two_pi_I : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
  simp [abs_of_pos Real.pi_pos]

/-! ### `t = 1` Saddle-Point Legendre Transform and Cole–Hopf Recovery -/

section SaddlePointLegendre

/-- Legendre phase `Φ(x) = k^*(x) * x - i log a(k^*(x))` at `t = 1` from Eq. `(5.6)`. -/
noncomputable def saddleLegendrePhase (logA : ℂ → ℂ) (kStar : ℝ → ℂ) (x : ℝ) : ℂ :=
  kStar x * (x : ℂ) - Complex.I * logA (kStar x)

/-- Unfolding identity for `saddleLegendrePhase`. -/
theorem saddleLegendrePhase_def (logA : ℂ → ℂ) (kStar : ℝ → ℂ) (x : ℝ) :
    saddleLegendrePhase logA kStar x = kStar x * (x : ℂ) - Complex.I * logA (kStar x) := (rfl)

/-- Derivative of the Legendre phase `Φ'(x) = k^*(x)` when `k^*(x)` solves the saddle-point
equation `x = i (log a)'(k^*(x))` (Eqs. `5.5`–`5.6`, sign-corrected from `-i (log a)'(k^*(x))`). -/
theorem t1_legendre_deriv {logA : ℂ → ℂ} {kStar : ℝ → ℂ} {x : ℝ}
    (hk : DifferentiableAt ℝ kStar x)
    (hlog : DifferentiableAt ℂ logA (kStar x))
    (hsaddle : (x : ℂ) = Complex.I * deriv logA (kStar x)) :
    HasDerivAt (saddleLegendrePhase logA kStar) (kStar x) x :=
  ((hk.hasDerivAt.mul (hasDerivAt_ofReal_ℂ x)).sub
    ((hlog.hasDerivAt.comp x hk.hasDerivAt).const_mul Complex.I)).congr_deriv
    (by rw [hsaddle]; ring)

/-- Identification `k^*(x) = i v(x) / 2` implies that `q(x) = exp(i Φ(x))` solves the spatial
Cole–Hopf differential equation `∂_x q(x) = -(v(x) / 2) q(x)` (Eq. `5.6`). -/
theorem t1_saddle_coleHopf_ode {Φ : ℝ → ℂ} {v : ℝ → ℝ} {x : ℝ}
    (hΦ : HasDerivAt Φ (Complex.I * (v x : ℂ) / 2) x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * Φ y))
      (-((v x : ℂ) / 2) * Complex.exp (Complex.I * Φ x)) x :=
  ((Complex.hasDerivAt_exp (Complex.I * Φ x)).comp x (hΦ.const_mul Complex.I)).congr_deriv
    (by linear_combination ((v x : ℂ) / 2 * Complex.exp (Complex.I * Φ x)) * Complex.I_sq)

end SaddlePointLegendre

/-! ### `g`-Function Conjugation and Steepest-Descent Matrix Decompositions -/

section SteepestDescentReduction

/-- `g`-function conjugation of the jump matrix `G̃ = exp(g_+ σ_z) G exp(-g_- σ_z)`
from Eqs. `(5.8)`–`(5.9)`. -/
noncomputable def conjugateRHJump (gPlus gMinus : ℂ)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagExpSigmaZ gPlus * G * diagExpSigmaZ (-gMinus)

/-- `g`-function conjugation of the sectionally analytic factors `G̃_± = G_± exp(-g_± σ_z)`
from Eq. `(5.10)`. -/
noncomputable def conjugateRHFactor (gVal : ℂ)
    (Gpm : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Gpm * diagExpSigmaZ (-gVal)

/-- Preservation of the Riemann–Hilbert jump condition under `g`-function conjugation (Eqs.
`5.8`–`5.10`): if `G_- = G_+ G`, then `G̃_- = G̃_+ G̃`. -/
theorem conjugated_rh_jump_preserved {G_plus G_minus G : Matrix (Fin 2) (Fin 2) ℂ}
    (gPlus gMinus : ℂ) (hjump : G_minus = G_plus * G) :
    conjugateRHFactor gMinus G_minus =
      conjugateRHFactor gPlus G_plus * conjugateRHJump gPlus gMinus G := by
  simp only [conjugateRHFactor, conjugateRHJump, hjump, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagExpSigmaZ (-gPlus)), ← diagExpSigmaZ_add, neg_add_cancel,
    diagExpSigmaZ_zero, Matrix.one_mul]

/-- Entrywise formula for `conjugateRHJump gPlus gMinus (Matrix.matrixTwo g11 g12 g21 g22)`
(Eq. `5.9`). -/
theorem conjugateRHJump_entries (gPlus gMinus g11 g12 g21 g22 : ℂ) :
    conjugateRHJump gPlus gMinus (Matrix.matrixTwo g11 g12 g21 g22) =
      Matrix.matrixTwo (Complex.exp (gPlus - gMinus) * g11)
        (Complex.exp (gPlus + gMinus) * g12)
        (Complex.exp (-(gPlus + gMinus)) * g21)
        (Complex.exp (gMinus - gPlus) * g22) := by
  rw [conjugateRHJump, diagExpSigmaZ_def, diagExpSigmaZ_def, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mul_right_comm, ← Complex.exp_add] <;> congr 2 <;> ring

/-- Region I lower-triangular factor `G̃₁` from Eq. `(5.13)` and Fig. `RHdoubling`. -/
noncomputable def sdFactorG1 (h : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 1 0 (-Complex.exp (Complex.I * h)) 1

/-- Region I upper-triangular factor `G̃₂` from Eq. `(5.13)` and Fig. `RHdoubling`. -/
noncomputable def sdFactorG2 (h : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 1 (Complex.exp (-Complex.I * h)) 0 1

/-- Region I steepest-descent decomposition `[[1, e^{-i h}], [-e^{i h}, 0]] = G̃₁ G̃₂`
(Eqs. `5.12`–`5.13`, Fig. `RHdoubling`). -/
theorem sd_region1_factorization (h : ℂ) :
    Matrix.matrixTwo 1 (Complex.exp (-Complex.I * h)) (-Complex.exp (Complex.I * h)) 0 =
      sdFactorG1 h * sdFactorG2 h := by
  rw [sdFactorG1, sdFactorG2, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
  exact ⟨by ring, by ring, by ring, by simp [neg_mul, ← Complex.exp_add]⟩

/-- Region II steepest-descent decomposition `[[0, e^{-i h}], [-e^{i h}, 1]] = G̃₂ G̃₁`
(Eq. `5.14`). -/
theorem sd_region2_factorization (h : ℂ) :
    Matrix.matrixTwo 0 (Complex.exp (-Complex.I * h)) (-Complex.exp (Complex.I * h)) 1 =
      sdFactorG2 h * sdFactorG1 h := by
  rw [sdFactorG2, sdFactorG1, Matrix.matrixTwo_mul, Matrix.matrixTwo_inj]
  exact ⟨by simp [mul_neg, neg_mul, ← Complex.exp_add], by ring, by ring, by ring⟩

/-- Region III non-trivial cut jump matrix `[[0, e^{-i h₀}], [-e^{i h₀}, 0]]` on `[λ₁, λ₂]`
(Eq. `5.15`, Fig. `RGdeformed`), with determinant `1`. -/
noncomputable def sdCutJump (h₀ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.matrixTwo 0 (Complex.exp (-Complex.I * h₀)) (-Complex.exp (Complex.I * h₀)) 0

theorem det_sdCutJump (h₀ : ℂ) : (sdCutJump h₀).det = 1 := by
  rw [sdCutJump, Matrix.det_matrixTwo]; simp [mul_neg, neg_mul, ← Complex.exp_add]

/-- Symmetry conjugation for `x < 0` (Eq. `5.16`): conjugating `G` on the left by
`exp(-σ_z log a_+)` and on the right by `exp(-σ_z log a_-)` exchanges the roles of `a_+` and
`a_-` and maps the `(1,1)` and `(2,2)` entries symmetrically. -/
theorem sd_neg_x_symmetry_conjugation {Λ k x a_plus a_minus : ℂ}
    (ha_plus : a_plus ≠ 0) (ha_minus : a_minus ≠ 0) :
    diagExpSigmaZ (-Complex.log a_plus) *
        Matrix.matrixTwo 1 (Λ * Complex.exp (-Complex.I * k * x) / a_minus)
          (-(Complex.exp (Complex.I * k * x) * a_minus / Λ) *
            (1 - 1 / (a_plus * a_minus)))
          (1 / (a_plus * a_minus)) *
        diagExpSigmaZ (-Complex.log a_minus) =
      Matrix.matrixTwo (1 / (a_plus * a_minus))
        (Λ * Complex.exp (-Complex.I * k * x) / a_plus)
        (-(Complex.exp (Complex.I * k * x) * a_plus / Λ) *
          (1 - 1 / (a_plus * a_minus)))
        1 := by
  rw [diagExpSigmaZ_def, diagExpSigmaZ_def, neg_neg, neg_neg, Complex.exp_neg, Complex.exp_neg,
    Complex.exp_log ha_plus, Complex.exp_log ha_minus, Matrix.matrixTwo_mul, Matrix.matrixTwo_mul,
    Matrix.matrixTwo_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp [ha_plus, ha_minus]; ring

private lemma conjugateRHJump_mftJumpG_entries {Λ k x t gPlus gMinus h : ℂ}
    {I : MFTIntervalIntegrals} (hΛ : Λ ≠ 0)
    (hh : Complex.I * h = Complex.I * k * x - (t - 1) * k ^ 2 +
      Complex.log (mftAMinus Λ I) - (gPlus + gMinus) - Complex.log Λ) :
    conjugateRHJump gPlus gMinus (mftJumpG Λ k x t I) =
      Matrix.matrixTwo (Complex.exp (gPlus - gMinus))
        (Complex.exp (-Complex.I * h))
        (-(1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)) * Complex.exp (Complex.I * h))
        (Complex.exp (gMinus - gPlus) / (mftAPlus Λ I * mftAMinus Λ I)) := by
  have h1 : Complex.exp (-Complex.I * h) = Complex.exp (gPlus + gMinus) *
      (Λ * Complex.exp (-Complex.I * k * x + (t - 1) * k ^ 2 - Complex.log (mftAMinus Λ I))) := by
    rw [show -Complex.I * h = (gPlus + gMinus) + Complex.log Λ + (-Complex.I * k * x +
      (t - 1) * k ^ 2 - Complex.log (mftAMinus Λ I)) by linear_combination -hh,
      Complex.exp_add, Complex.exp_add, Complex.exp_log hΛ]; ring
  have h2 : Complex.exp (Complex.I * h) = Complex.exp (-(gPlus + gMinus)) *
      (Complex.exp (Complex.I * k * x - (t - 1) * k ^ 2 + Complex.log (mftAMinus Λ I)) / Λ) := by
    rw [show Complex.I * h = -(gPlus + gMinus) + (-Complex.log Λ) + (Complex.I * k * x -
      (t - 1) * k ^ 2 + Complex.log (mftAMinus Λ I)) by linear_combination hh]
    simp only [Complex.exp_add, Complex.exp_neg, Complex.exp_log hΛ]; ring
  rw [mftJumpG_def, conjugateRHJump_entries, Matrix.matrixTwo_inj]
  exact ⟨by ring, h1.symm, by rw [h2]; ring, by ring⟩

/-- Conjugating `mftJumpG` in Region I (`g_+ = g_-`) with the phase relation
`i h = i k x - (t - 1) k^2 + log a_- - 2 g_+ - log Λ` (Eqs. `5.7`–`5.9` & `5.11` with corrected
`+log a_-` sign). -/
theorem conjugateRHJump_mftJumpG_region1 {Λ k x t gPlus h : ℂ}
    (I : MFTIntervalIntegrals) (hΛ : Λ ≠ 0)
    (hh : Complex.I * h = Complex.I * k * x - (t - 1) * k ^ 2 +
      Complex.log (mftAMinus Λ I) - (gPlus + gPlus) - Complex.log Λ) :
    conjugateRHJump gPlus gPlus (mftJumpG Λ k x t I) =
      Matrix.matrixTwo 1 (Complex.exp (-Complex.I * h))
        (-(1 - 1 / (mftAPlus Λ I * mftAMinus Λ I)) * Complex.exp (Complex.I * h))
        (1 / (mftAPlus Λ I * mftAMinus Λ I)) := by
  rw [conjugateRHJump_mftJumpG_entries hΛ hh, sub_self, Complex.exp_zero, one_div]

/-- Region I steepest-descent decomposition bridge for `mftJumpG` (Eqs. `5.12`–`5.13`):
`conjugateRHJump g_+ g_+ (mftJumpG Λ k x t I)` equals `sdFactorG1 h * sdFactorG2 h` up to explicit
`O((a_+ a_-)⁻¹)` residual terms in the lower row. -/
theorem conjugateRHJump_region1_asymptotic {Λ k x t gPlus h : ℂ}
    (I : MFTIntervalIntegrals) (hΛ : Λ ≠ 0)
    (hh : Complex.I * h = Complex.I * k * x - (t - 1) * k ^ 2 +
      Complex.log (mftAMinus Λ I) - (gPlus + gPlus) - Complex.log Λ) :
    conjugateRHJump gPlus gPlus (mftJumpG Λ k x t I) =
      sdFactorG1 h * sdFactorG2 h +
        Matrix.matrixTwo 0 0 (Complex.exp (Complex.I * h) / (mftAPlus Λ I * mftAMinus Λ I))
          (1 / (mftAPlus Λ I * mftAMinus Λ I)) := by
  rw [conjugateRHJump_mftJumpG_region1 I hΛ hh, ← sd_region1_factorization,
    Matrix.matrixTwo_add, Matrix.matrixTwo_inj]; exact ⟨by ring, by ring, by ring, by ring⟩

/-- Region II steepest-descent decomposition bridge for `mftJumpG` (Eq. `5.14`):
when `g_- - g_+ = log (a_+ a_-)`, `conjugateRHJump g_+ g_- (mftJumpG Λ k x t I)` equals
`sdFactorG2 h * sdFactorG1 h` up to explicit `O((a_+ a_-)⁻¹)` residual terms in column 1. -/
theorem conjugateRHJump_region2_asymptotic {Λ k x t gPlus gMinus h : ℂ}
    (I : MFTIntervalIntegrals) (hΛ : Λ ≠ 0)
    (ha_prod : mftAPlus Λ I * mftAMinus Λ I ≠ 0)
    (hg : gMinus - gPlus = Complex.log (mftAPlus Λ I * mftAMinus Λ I))
    (hh : Complex.I * h = Complex.I * k * x - (t - 1) * k ^ 2 +
      Complex.log (mftAMinus Λ I) - (gPlus + gMinus) - Complex.log Λ) :
    conjugateRHJump gPlus gMinus (mftJumpG Λ k x t I) =
      sdFactorG2 h * sdFactorG1 h +
        Matrix.matrixTwo (1 / (mftAPlus Λ I * mftAMinus Λ I)) 0
          (Complex.exp (Complex.I * h) / (mftAPlus Λ I * mftAMinus Λ I)) 0 := by
  rw [conjugateRHJump_mftJumpG_entries hΛ hh, ← sd_region2_factorization, Matrix.matrixTwo_add,
    Matrix.matrixTwo_inj, show Complex.exp (gPlus - gMinus) = (mftAPlus Λ I * mftAMinus Λ I)⁻¹ by
      rw [show gPlus - gMinus = -(gMinus - gPlus) by ring, Complex.exp_neg, hg,
        Complex.exp_log ha_prod], hg, Complex.exp_log ha_prod]
  exact ⟨by ring, by ring, by ring, by rw [div_self ha_prod, add_zero]⟩

/-- Region III branch-cut bridge for `mftJumpG` (Eq. `5.15`, Fig. `RGdeformed`):
on the nontrivial cut where `h = h₀` is constant and `-log ‖a_+ a_-‖ < Re(g_+ - g_-) < 0`,
`conjugateRHJump g_+ g_- (mftJumpG Λ k x t I)` equals `sdCutJump h₀` plus explicit residual terms
whose diagonal norms are strictly `< 1`. -/
theorem conjugateRHJump_region3_cut {Λ k x t gPlus gMinus h₀ : ℂ}
    (I : MFTIntervalIntegrals) (hΛ : Λ ≠ 0)
    (ha_prod : mftAPlus Λ I * mftAMinus Λ I ≠ 0)
    (hh : Complex.I * h₀ = Complex.I * k * x - (t - 1) * k ^ 2 +
      Complex.log (mftAMinus Λ I) - (gPlus + gMinus) - Complex.log Λ)
    (hg_neg : (gPlus - gMinus).re < 0)
    (hg_lower : -Real.log ‖mftAPlus Λ I * mftAMinus Λ I‖ < (gPlus - gMinus).re) :
    conjugateRHJump gPlus gMinus (mftJumpG Λ k x t I) =
      sdCutJump h₀ +
        Matrix.matrixTwo (Complex.exp (gPlus - gMinus)) 0
          (Complex.exp (Complex.I * h₀) / (mftAPlus Λ I * mftAMinus Λ I))
          (Complex.exp (gMinus - gPlus) / (mftAPlus Λ I * mftAMinus Λ I)) ∧
      ‖conjugateRHJump gPlus gMinus (mftJumpG Λ k x t I) 0 0‖ < 1 ∧
      ‖conjugateRHJump gPlus gMinus (mftJumpG Λ k x t I) 1 1‖ < 1 := by
  have hent := conjugateRHJump_mftJumpG_entries (I := I) hΛ hh
  have hnorm_pos : 0 < ‖mftAPlus Λ I * mftAMinus Λ I‖ := norm_pos_iff.mpr ha_prod
  refine ⟨?_, ?_, ?_⟩
  · rw [hent, sdCutJump, Matrix.matrixTwo_add, Matrix.matrixTwo_inj]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · rw [hent, Matrix.matrixTwo_zero_zero, Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hg_neg
  · rw [hent, Matrix.matrixTwo_one_one, norm_div, Complex.norm_exp]
    exact (div_lt_one hnorm_pos).mpr ((Real.exp_strictMono (by
      rw [show gMinus - gPlus = -(gPlus - gMinus) by ring, Complex.neg_re]; linarith)).trans_eq
      (Real.exp_log hnorm_pos))

/-- Exact norms and exponential decay bounds for the off-diagonal entries of the steepest-descent
triangular factors `sdFactorG1 h` and `sdFactorG2 h` under contour deformation (Fig.
`RHdoubling`). -/
theorem sd_contour_offdiag_norm (h : ℂ) :
    ‖sdFactorG1 h 1 0‖ = Real.exp (-h.im) ∧
      ‖sdFactorG2 h 0 1‖ = Real.exp h.im ∧
      (∀ δ : ℝ, δ ≤ h.im → ‖sdFactorG1 h 1 0‖ ≤ Real.exp (-δ)) ∧
      (∀ δ : ℝ, h.im ≤ -δ → ‖sdFactorG2 h 0 1‖ ≤ Real.exp (-δ)) := by
  have h1 : ‖sdFactorG1 h 1 0‖ = Real.exp (-h.im) := by
    simp only [sdFactorG1, Matrix.matrixTwo_one_zero, norm_neg, Complex.norm_exp]; simp
  have h2 : ‖sdFactorG2 h 0 1‖ = Real.exp h.im := by
    simp only [sdFactorG2, Matrix.matrixTwo_zero_one, Complex.norm_exp]; simp
  exact ⟨h1, h2, fun δ hδ ↦ h1 ▸ Real.exp_le_exp.mpr (by linarith),
    fun δ hδ ↦ h2 ▸ Real.exp_le_exp.mpr hδ⟩

/-- Intermediate matrix `G_m = G_+ G̃₁` between the upper and lower deformed contours in
Fig. `RHdoubling` (Eqs. `5.12`–`5.13`). -/
noncomputable def sdMidMatrix (G_plus : Matrix (Fin 2) (Fin 2) ℂ) (h : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  G_plus * sdFactorG1 h

/-- Unfolding identity for `sdMidMatrix`. -/
theorem sdMidMatrix_def (G_plus : Matrix (Fin 2) (Fin 2) ℂ) (h : ℂ) :
    sdMidMatrix G_plus h = G_plus * sdFactorG1 h := (rfl)

/-- Contour-doubling bridge for Region I (`Fig. RHdoubling`, Eqs. `5.12`–`5.13`): the single jump
`G_- = G_+ G` with `G = [[1, e^{-i h}], [-e^{i h}, 0]]` is equivalent to the two-step jump where
`G_+` jumps by `G̃₁` to `G_m = sdMidMatrix G_+ h` on the upper contour and `G_m` jumps by `G̃₂` to
`G_-` on the lower contour. -/
theorem sd_rh_doubling_bridge (G_plus G_minus : Matrix (Fin 2) (Fin 2) ℂ) (h : ℂ) :
    G_minus =
        G_plus * Matrix.matrixTwo 1 (Complex.exp (-Complex.I * h))
          (-Complex.exp (Complex.I * h)) 0 ↔
      G_minus = sdMidMatrix G_plus h * sdFactorG2 h := by
  rw [sd_region1_factorization, sdMidMatrix_def, Matrix.mul_assoc]

end SteepestDescentReduction

/-! ### Singular Differential `dw_sing` and Coupled Whitham Hodograph Equations -/

section HodographEquations

/-- Two-sheeted genus-0 spectral curve factor `R₂(k) = √(k - λ₁) √(k - λ₂)` from Eq. `(5.17)`. -/
noncomputable def spectralR2 (lam₁ lam₂ k : ℂ) : ℂ :=
  Complex.sqrt (k - lam₁) * Complex.sqrt (k - lam₂)

/-- Unfolding identity for `spectralR2`. -/
theorem spectralR2_def : spectralR2 = fun lam₁ lam₂ k : ℂ ↦
    Complex.sqrt (k - lam₁) * Complex.sqrt (k - lam₂) := (rfl)

/-- Pointwise evaluation identity for `spectralR2`. -/
theorem spectralR2_apply (lam₁ lam₂ k : ℂ) :
    spectralR2 lam₁ lam₂ k = Complex.sqrt (k - lam₁) * Complex.sqrt (k - lam₂) := (rfl)

private lemma complex_sqrt_sq_of_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul, Nat.cast_ofNat,
    show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

private lemma complex_sqrt_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  rw [sqrt_eq_exp hz]; exact Complex.exp_ne_zero _

private lemma hasDerivAt_complex_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt z)) z := by
  have hd := Complex.hasDerivAt_sqrt hz
  rwa [show z ^ (-1 / 2 : ℂ) / 2 = 1 / (2 * Complex.sqrt z) by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, Complex.cpow_neg]
    change (Complex.sqrt z)⁻¹ / 2 = 1 / (2 * Complex.sqrt z); ring] at hd

private lemma spectralR2_ne_zero_of_slitPlane {lam₁ lam₂ k : ℂ}
    (hk₁ : k - lam₁ ∈ Complex.slitPlane) (hk₂ : k - lam₂ ∈ Complex.slitPlane) :
    spectralR2 lam₁ lam₂ k ≠ 0 :=
  mul_ne_zero (complex_sqrt_ne_zero_of_ne_zero (Complex.slitPlane_ne_zero hk₁))
    (complex_sqrt_ne_zero_of_ne_zero (Complex.slitPlane_ne_zero hk₂))

private lemma spectralR2_sq_of_slitPlane {lam₁ lam₂ k : ℂ}
    (hk₁ : k - lam₁ ∈ Complex.slitPlane) (hk₂ : k - lam₂ ∈ Complex.slitPlane) :
    spectralR2 lam₁ lam₂ k ^ 2 = (k - lam₁) * (k - lam₂) := by
  rw [spectralR2, mul_pow,
    complex_sqrt_sq_of_ne_zero (Complex.slitPlane_ne_zero hk₁),
    complex_sqrt_sq_of_ne_zero (Complex.slitPlane_ne_zero hk₂)]

/-- Coefficient `dw_sing(k) / dk` of the singular differential from Eq. `(5.23)`, parameterized by
the Cauchy-integral value `cauchyTerm k = ∫_S (m'(μ) R₂(μ) / (k - μ)) dμ / (2π i)`. -/
noncomputable def dwSingCoeff (x t v ρ σ : ℂ) (cauchyTerm : ℂ → ℂ) (k : ℂ) : ℂ :=
  x * (k - Complex.I * v / 2) +
    2 * Complex.I * (t - 1) * (k * (k - Complex.I * v / 2) - ρ / 2) +
    σ * cauchyTerm k

/-- Explicit evaluation of `dw_sing(k) / dk` at the two branch points `λ₂ = i v / 2 + s` and
`λ₁ = i v / 2 - s` where `ρ = s^2` (Eqs. `5.24`–`5.25`). -/
theorem dwSing_branch_eval (x t v s σ : ℂ) (cauchyTerm : ℂ → ℂ) :
    dwSingCoeff x t v (s ^ 2) σ cauchyTerm (Complex.I * v / 2 + s) =
      s * (x - v * (t - 1)) + Complex.I * s ^ 2 * (t - 1) +
        σ * cauchyTerm (Complex.I * v / 2 + s) ∧
    dwSingCoeff x t v (s ^ 2) σ cauchyTerm (Complex.I * v / 2 - s) =
      -s * (x - v * (t - 1)) + Complex.I * s ^ 2 * (t - 1) +
        σ * cauchyTerm (Complex.I * v / 2 - s) :=
  ⟨by simp only [dwSingCoeff]; linear_combination v * s * (t - 1) * Complex.I_sq,
   by simp only [dwSingCoeff]; linear_combination -v * s * (t - 1) * Complex.I_sq⟩

/-- Equivalence between branch-point regularity `dw_sing(λ₁) = 0 ∧ dw_sing(λ₂) = 0`
(Eqs. `5.24`–`5.25`) and the coupled Whitham hodograph integral equations (Eqs. `5.26`–`5.27`, with
the corrected `-i σ` sign on the second equation) for `ρ = s^2 ≠ 0`, given the sum and difference
identities for the Cauchy integrals at `λ₁, λ₂`. -/
theorem dwSing_vanish_iff_hodograph {x t v s σ : ℂ} (hs : s ≠ 0)
    {cauchyTerm : ℂ → ℂ} {int₁ int₂ : ℂ}
    (hsub_int : cauchyTerm (Complex.I * v / 2 + s) - cauchyTerm (Complex.I * v / 2 - s) =
      -2 * s * int₁)
    (hsum_int : cauchyTerm (Complex.I * v / 2 + s) + cauchyTerm (Complex.I * v / 2 - s) =
      -2 * int₂) :
    (dwSingCoeff x t v (s ^ 2) σ cauchyTerm (Complex.I * v / 2 + s) = 0 ∧
      dwSingCoeff x t v (s ^ 2) σ cauchyTerm (Complex.I * v / 2 - s) = 0) ↔
      (x - v * (t - 1) = σ * int₁ ∧
        s ^ 2 * (t - 1) = -Complex.I * σ * int₂) := by
  rcases dwSing_branch_eval x t v s σ cauchyTerm with ⟨heval₂, heval₁⟩
  rw [heval₂, heval₁]
  refine ⟨fun ⟨h₂, h₁⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx_eq, hρ_eq⟩ ↦ ⟨?_, ?_⟩⟩
  · linear_combination (mul_eq_zero.mp (by linear_combination h₂ - h₁ - σ * hsub_int :
      2 * s * (x - v * (t - 1) - σ * int₁) = 0)).resolve_left (mul_ne_zero two_ne_zero hs)
  · linear_combination (mul_eq_zero.mp (by
      linear_combination h₂ + h₁ - σ * hsum_int + 2 * σ * int₂ * Complex.I_sq :
        2 * Complex.I * (s ^ 2 * (t - 1) + Complex.I * σ * int₂) = 0)).resolve_left
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · linear_combination s * hx_eq + Complex.I * hρ_eq + (σ / 2) * hsub_int +
      (σ / 2) * hsum_int - σ * int₂ * Complex.I_sq
  · linear_combination -s * hx_eq + Complex.I * hρ_eq - (σ / 2) * hsub_int +
      (σ / 2) * hsum_int - σ * int₂ * Complex.I_sq

/-- Cauchy contour integral on a single real interval `[a, b]` appearing in `dw_sing(k)`
(Eq. `5.23`): `∫_a^b (m'(μ) R₂(μ) / (k - μ)) dμ / (2π i)`. -/
noncomputable def cauchyIntervalTerm (m' R₂ : ℝ → ℂ) (a b : ℝ) (k : ℂ) : ℂ :=
  ∫ μ in a..b, (m' μ * R₂ μ / (k - (μ : ℂ))) / (2 * (Real.pi : ℂ) * Complex.I)

/-- Unfolding identity for `cauchyIntervalTerm`. -/
theorem cauchyIntervalTerm_def (m' R₂ : ℝ → ℂ) (a b : ℝ) (k : ℂ) :
    cauchyIntervalTerm m' R₂ a b k =
      ∫ μ in a..b, (m' μ * R₂ μ / (k - (μ : ℂ))) / (2 * (Real.pi : ℂ) * Complex.I) := (rfl)

/-- Cauchy contour integral over a finite union `S = ⋃_j [a_j, b_j]` of real intervals (line 319
& Eq. `5.23`). -/
noncomputable def cauchyContourTerm (m' R₂ : ℝ → ℂ) (S : List (ℝ × ℝ)) (k : ℂ) : ℂ :=
  (S.map fun p ↦ cauchyIntervalTerm m' R₂ p.1 p.2 k).sum

/-- Unfolding identity for `cauchyContourTerm`. -/
theorem cauchyContourTerm_def (m' R₂ : ℝ → ℂ) (S : List (ℝ × ℝ)) (k : ℂ) :
    cauchyContourTerm m' R₂ S k =
      (S.map fun p ↦ cauchyIntervalTerm m' R₂ p.1 p.2 k).sum := (rfl)

private lemma cauchyContourTerm_comb_eq (m' R₂ : ℝ → ℂ) (S : List (ℝ × ℝ)) (v s b c : ℂ)
    (G : ℝ → ℂ)
    (hint₁ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 + s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2)
    (hint₂ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 - s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2)
    (hpt : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2,
      ((Complex.I * v / 2 + s - (μ : ℂ))⁻¹ + b * (Complex.I * v / 2 - s - (μ : ℂ))⁻¹) *
        (m' μ * R₂ μ) = c * G μ) :
    cauchyContourTerm m' R₂ S (Complex.I * v / 2 + s) +
      b * cauchyContourTerm m' R₂ S (Complex.I * v / 2 - s) =
      c * (S.map fun p ↦ ∫ μ in p.1..p.2, G μ / (2 * (Real.pi : ℂ) * Complex.I)).sum := by
  rw [cauchyContourTerm_def, cauchyContourTerm_def, ← List.sum_map_mul_left, ← List.sum_map_add,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  rw [cauchyIntervalTerm_def, cauchyIntervalTerm_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint₁ p hp) ((hint₂ p hp).const_mul b),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  have h0 := congrArg (· * (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (hpt p hp μ hμ)
  simp only [div_eq_mul_inv] at *; linear_combination h0

private lemma cauchyContourTerm_sub_eq (m' R₂ : ℝ → ℂ) (S : List (ℝ × ℝ)) (v s : ℂ)
    (hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2,
      Complex.I * v / 2 + s - (μ : ℂ) ≠ 0 ∧ Complex.I * v / 2 - s - (μ : ℂ) ≠ 0)
    (hint₁ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 + s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2)
    (hint₂ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 - s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2) :
    cauchyContourTerm m' R₂ S (Complex.I * v / 2 + s) -
      cauchyContourTerm m' R₂ S (Complex.I * v / 2 - s) =
      -2 * s * (S.map fun p ↦ ∫ μ in p.1..p.2,
        (m' μ * R₂ μ / (((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I)).sum := by
  rw [sub_eq_add_neg, ← neg_one_mul]
  refine cauchyContourTerm_comb_eq m' R₂ S v s (-1) (-2 * s) _ hint₁ hint₂ fun p hp μ hμ ↦ ?_
  rw [neg_one_mul, ← sub_eq_add_neg, inv_sub_inv (hne p hp μ hμ).1 (hne p hp μ hμ).2,
    show (Complex.I * v / 2 + s - (μ : ℂ)) * (Complex.I * v / 2 - s - (μ : ℂ)) =
      ((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2 by ring]
  simp only [div_eq_mul_inv]; ring

/-- Branch-point regularity `dw_sing(λ₁,₂) = 0` (`λ₁,₂ = i v / 2 ∓ s`, Eqs. `5.24`–`5.25`) is
equivalent to the coupled hodograph equations (Eqs. `5.26`–`5.27`, corrected `-i σ` sign) for
`ρ = s^2 ≠ 0` and `cauchyContourTerm`. -/
theorem dwSing_vanish_iff_hodograph_intervalIntegral
    {x t v s σ : ℂ} (hs : s ≠ 0) (m' R₂ : ℝ → ℂ) (S : List (ℝ × ℝ))
    (hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2,
      Complex.I * v / 2 + s - (μ : ℂ) ≠ 0 ∧ Complex.I * v / 2 - s - (μ : ℂ) ≠ 0)
    (hint₁ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 + s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2)
    (hint₂ : ∀ p ∈ S, IntervalIntegrable
      (fun μ : ℝ ↦ (m' μ * R₂ μ / ((Complex.I * v / 2 - s) - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2) :
    (dwSingCoeff x t v (s ^ 2) σ (cauchyContourTerm m' R₂ S) (Complex.I * v / 2 + s) = 0 ∧
      dwSingCoeff x t v (s ^ 2) σ (cauchyContourTerm m' R₂ S) (Complex.I * v / 2 - s) = 0) ↔
      (x - v * (t - 1) =
          σ * (S.map fun p ↦ ∫ μ in p.1..p.2,
            (m' μ * R₂ μ / (((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2)) /
              (2 * (Real.pi : ℂ) * Complex.I)).sum ∧
        s ^ 2 * (t - 1) =
          -Complex.I * σ * (S.map fun p ↦ ∫ μ in p.1..p.2,
            (((μ : ℂ) - Complex.I * v / 2) * m' μ * R₂ μ /
              (((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2)) /
              (2 * (Real.pi : ℂ) * Complex.I)).sum) := by
  refine dwSing_vanish_iff_hodograph hs (cauchyContourTerm_sub_eq _ _ _ _ _ hne hint₁ hint₂) ?_
  rw [← one_mul (cauchyContourTerm m' R₂ S (Complex.I * v / 2 - s))]
  refine cauchyContourTerm_comb_eq m' R₂ S v s 1 (-2) _ hint₁ hint₂ fun p hp μ hμ ↦ ?_
  rw [one_mul, inv_add_inv (hne p hp μ hμ).1 (hne p hp μ hμ).2,
    show (Complex.I * v / 2 + s - (μ : ℂ)) * (Complex.I * v / 2 - s - (μ : ℂ)) =
      ((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2 by ring]
  simp only [div_eq_mul_inv]; ring

/-- Non-vacuity witness for `dwSing_vanish_iff_hodograph_intervalIntegral` on `S = [(-1, 1)]`. -/
theorem dwSing_intervalIntegral_witness :
    let m' : ℝ → ℂ := fun _ ↦ 1; let R₂ : ℝ → ℂ := fun _ ↦ 1
    let S : List (ℝ × ℝ) := [(-1, 1)]; let v : ℂ := 2; let s : ℂ := 1; let σ : ℂ := 1
    let int₁ : ℂ := (S.map fun p ↦ ∫ μ in p.1..p.2,
      (m' μ * R₂ μ / (((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2)) /
        (2 * (Real.pi : ℂ) * Complex.I)).sum
    let int₂ : ℂ := (S.map fun p ↦ ∫ μ in p.1..p.2,
      (((μ : ℂ) - Complex.I * v / 2) * m' μ * R₂ μ /
        (((μ : ℂ) - Complex.I * v / 2) ^ 2 - s ^ 2)) /
        (2 * (Real.pi : ℂ) * Complex.I)).sum
    let t : ℂ := 1 - Complex.I * σ * int₂ / s ^ 2; let x : ℂ := v * (t - 1) + σ * int₁
    dwSingCoeff x t v (s ^ 2) σ (cauchyContourTerm m' R₂ S) (Complex.I * v / 2 + s) = 0 ∧
      dwSingCoeff x t v (s ^ 2) σ (cauchyContourTerm m' R₂ S) (Complex.I * v / 2 - s) = 0 := by
  intro m' R₂ S v s σ int₁ int₂ t x
  have hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, Complex.I * v / 2 + s - (μ : ℂ) ≠ 0 ∧
      Complex.I * v / 2 - s - (μ : ℂ) ≠ 0 := fun _ _ μ _ ↦
    ⟨fun h ↦ by have him := congrArg Complex.im h; simp [v, s] at him,
     fun h ↦ by have him := congrArg Complex.im h; simp [v, s] at him⟩
  have hint (k : ℂ) (hk : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, k - (μ : ℂ) ≠ 0) (p) (hp : p ∈ S) :
      IntervalIntegrable (fun μ : ℝ ↦ (m' μ * R₂ μ / (k - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) MeasureTheory.volume p.1 p.2 :=
    ContinuousOn.intervalIntegrable ((ContinuousOn.div (continuousOn_const.mul continuousOn_const)
      (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) (hk p hp)).div_const _)
  exact (dwSing_vanish_iff_hodograph_intervalIntegral one_ne_zero m' R₂ S hne
    (hint _ fun p hp μ hμ ↦ (hne p hp μ hμ).1)
    (hint _ fun p hp μ hμ ↦ (hne p hp μ hμ).2)).mpr ⟨by dsimp [x]; ring, by dsimp [t, s]; ring⟩

/-- Small-`ρ` `t = 1` hodograph integral `∫_S m(μ) / (μ - i v / 2)^2 dμ / (2π i)` from
Eq. `(5.28)`. -/
noncomputable def t1HodographIntegral (m : ℝ → ℂ) (S : List (ℝ × ℝ)) (v : ℝ) : ℂ :=
  (S.map fun p ↦ ∫ μ in p.1..p.2,
    (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) /
      (2 * (Real.pi : ℂ) * Complex.I)).sum

/-- Unfolding identity for `t1HodographIntegral`. -/
theorem t1HodographIntegral_def (m : ℝ → ℂ) (S : List (ℝ × ℝ)) (v : ℝ) :
    t1HodographIntegral m S v =
      (S.map fun p ↦ ∫ μ in p.1..p.2,
        (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) /
          (2 * (Real.pi : ℂ) * Complex.I)).sum := (rfl)

/-- Cubic integral `∫_S m(μ) / (μ - i v / 2)^3 dμ / (2π i)` appearing in the `t = 1`
zero-density criterion (Eq. `5.29`) and its spatial derivative (Eq. `5.30`). -/
noncomputable def t1RhoIntegral (m : ℝ → ℂ) (S : List (ℝ × ℝ)) (v : ℝ) : ℂ :=
  (S.map fun p ↦ ∫ μ in p.1..p.2,
    (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 3) /
      (2 * (Real.pi : ℂ) * Complex.I)).sum

/-- Unfolding identity for `t1RhoIntegral`. -/
theorem t1RhoIntegral_def (m : ℝ → ℂ) (S : List (ℝ × ℝ)) (v : ℝ) :
    t1RhoIntegral m S v =
      (S.map fun p ↦ ∫ μ in p.1..p.2,
        (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 3) /
          (2 * (Real.pi : ℂ) * Complex.I)).sum := (rfl)

/-- For any real `μ` and nonzero real `v`, `μ - i v / 2 ≠ 0`. -/
lemma ofReal_sub_half_I_mul_ne_zero (μ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    (μ : ℂ) - Complex.I * (v : ℂ) / 2 ≠ 0 := fun h ↦
  hv (by have him := congrArg Complex.im h; simp at him; linarith)

private lemma hasDerivAt_t1Hodograph_interval (m : ℝ → ℂ) (a b w₀ : ℝ)
    (hm : ContinuousOn m (Set.uIcc a b))
    (hne : ∀ μ ∈ Set.uIcc a b, (μ : ℂ) - Complex.I * (w₀ : ℂ) / 2 ≠ 0) :
    HasDerivAt
      (fun w : ℝ ↦ ∫ μ in a..b,
        (m μ / ((μ : ℂ) - Complex.I * (w : ℂ) / 2) ^ 2) / (2 * (Real.pi : ℂ) * Complex.I))
      (Complex.I * ∫ μ in a..b,
        (m μ / ((μ : ℂ) - Complex.I * (w₀ : ℂ) / 2) ^ 3) / (2 * (Real.pi : ℂ) * Complex.I))
      w₀ := by
  obtain ⟨μmin, hμmin_mem, hμmin⟩ := isCompact_uIcc.exists_isMinOn Set.nonempty_uIcc
    (Complex.continuous_ofReal.sub
      (continuous_const (y := Complex.I * (w₀ : ℂ) / 2))).norm.continuousOn
  set δ : ℝ := ‖(μmin : ℂ) - Complex.I * (w₀ : ℂ) / 2‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hne μmin hμmin_mem)
  have hdenom_lb (μ : ℝ) (hμ : μ ∈ Set.uIcc a b) (w : ℝ) (hw : w ∈ Metric.ball w₀ δ) :
      δ / 2 ≤ ‖(μ : ℂ) - Complex.I * (w : ℂ) / 2‖ := by
    have hdiff : ‖((μ : ℂ) - Complex.I * (w₀ : ℂ) / 2) -
        ((μ : ℂ) - Complex.I * (w : ℂ) / 2)‖ = |w - w₀| / 2 := by
      rw [show ((μ : ℂ) - Complex.I * (w₀ : ℂ) / 2) - ((μ : ℂ) - Complex.I * (w : ℂ) / 2) =
        Complex.I * ((w - w₀ : ℝ) : ℂ) / 2 by push_cast; ring, norm_div, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith [show δ ≤ ‖(μ : ℂ) - Complex.I * (w₀ : ℂ) / 2‖ from hμmin hμ,
      (norm_sub_norm_le _ _).trans_eq hdiff, show |w - w₀| < δ by simpa [Real.dist_eq] using hw]
  have hdenom_ne (μ : ℝ) (hμ : μ ∈ Set.uIcc a b) (w : ℝ) (hw : w ∈ Metric.ball w₀ δ) :
      (μ : ℂ) - Complex.I * (w : ℂ) / 2 ≠ 0 := fun h0 ↦ by
    have := hdenom_lb μ hμ w hw; rw [h0, norm_zero] at this; linarith
  obtain ⟨μmax, _, hμmax⟩ := isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hm.norm
  let F : ℝ → ℝ → ℂ := fun w μ ↦
    (m μ / ((μ : ℂ) - Complex.I * (w : ℂ) / 2) ^ 2) / (2 * (Real.pi : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun w μ ↦ Complex.I *
    ((m μ / ((μ : ℂ) - Complex.I * (w : ℂ) / 2) ^ 3) / (2 * (Real.pi : ℂ) * Complex.I))
  have hF_cont (w : ℝ) (hw : w ∈ Metric.ball w₀ δ) : ContinuousOn (F w) (Set.uIcc a b) :=
    (ContinuousOn.div hm ((Complex.continuous_ofReal.continuousOn.sub continuousOn_const).pow 2)
      fun μ hμ ↦ pow_ne_zero 2 (hdenom_ne μ hμ w hw)).div_const _
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := a)
    (b := b) (μ := MeasureTheory.volume) (F := F) (F' := F')
    (bound := fun _ ↦ ‖m μmax‖ / ((δ / 2) ^ 3 * (2 * Real.pi))) (Metric.ball_mem_nhds w₀ hδ_pos)
    (by filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with w hw
        exact ((hF_cont w hw).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hF_cont w₀ (Metric.mem_ball_self hδ_pos)).intervalIntegrable
    (((continuousOn_const.mul ((ContinuousOn.div hm ((Complex.continuous_ofReal.continuousOn.sub
      continuousOn_const).pow 3) fun μ hμ ↦ pow_ne_zero 3 (hne μ hμ)).div_const _)).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun μ hμ w hw ↦ by
      rw [show ‖F' w μ‖ = ‖m μ‖ / (‖(μ : ℂ) - Complex.I * (w : ℂ) / 2‖ ^ 3 * (2 * Real.pi)) by
        dsimp [F']; rw [norm_mul, Complex.norm_I, one_mul, norm_div, norm_div, norm_pow,
          norm_two_pi_I, div_div]]
      exact div_le_div₀ (norm_nonneg _) (hμmax (Set.uIoc_subset_uIcc hμ))
        (mul_pos (pow_pos (by linarith) 3) (mul_pos two_pos Real.pi_pos))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
          (hdenom_lb μ (Set.uIoc_subset_uIcc hμ) w hw) 3) (by positivity)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun μ hμ w hw ↦ by
      have hg0 := hdenom_ne μ (Set.uIoc_subset_uIcc hμ) w hw
      have hg : HasDerivAt (fun u : ℝ ↦ (μ : ℂ) - Complex.I * (u : ℂ) / 2) (-Complex.I / 2) w :=
        ((((hasDerivAt_ofReal_ℂ w).const_mul Complex.I).div_const 2).const_sub _).congr_deriv
          (by ring)
      have hinv := ((hg.pow 2).inv (pow_ne_zero 2 hg0)).congr_deriv (by
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hg0] : _ = Complex.I / ((μ : ℂ) - Complex.I * (w : ℂ) / 2) ^ 3)
      exact (((hinv.const_mul (m μ)).div_const
        (2 * (Real.pi : ℂ) * Complex.I)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by dsimp [F]; ring)).congr_deriv
        (by dsimp [F']; ring))).2
  simpa [F, F', intervalIntegral.integral_const_mul] using hderiv

private lemma hasDerivAt_t1HodographIntegral_param (m : ℝ → ℂ) (S : List (ℝ × ℝ)) (w₀ : ℝ)
    (hm : ∀ p ∈ S, ContinuousOn m (Set.uIcc p.1 p.2))
    (hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, (μ : ℂ) - Complex.I * (w₀ : ℂ) / 2 ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ t1HodographIntegral m S w)
      (Complex.I * t1RhoIntegral m S w₀) w₀ := by
  induction S with
  | nil => simpa [t1HodographIntegral, t1RhoIntegral] using hasDerivAt_const w₀ (0 : ℂ)
  | cons p ps ih =>
    convert (hasDerivAt_t1Hodograph_interval m p.1 p.2 w₀ (hm p (by simp))
      (hne p (by simp))).add (ih (fun q hq ↦ hm q (by simp [hq]))
      (fun q hq ↦ hne q (by simp [hq]))) using 1
    · ext w; simp [t1HodographIntegral_def]
    · simp only [t1RhoIntegral_def, List.map_cons, List.sum_cons]; ring

/-- Exact derivative of the `t = 1` hodograph integral `y ↦ t1HodographIntegral m S (v y)` with
respect to `y` (Eq. `5.30`, with the corrected factor `σ` applied in
`t1_hodograph_deriv_nonzero_forces_rho_zero`): differentiating under the integral sign gives
`i v'(x) * t1RhoIntegral m S (v x)`. -/
theorem hasDerivAt_t1HodographIntegral
    {m : ℝ → ℂ} {S : List (ℝ × ℝ)} {v : ℝ → ℝ} {v' x : ℝ}
    (hm : ∀ p ∈ S, ContinuousOn m (Set.uIcc p.1 p.2))
    (hv : HasDerivAt v v' x)
    (hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2,
      (μ : ℂ) - Complex.I * (v x : ℂ) / 2 ≠ 0) :
    HasDerivAt (fun y ↦ t1HodographIntegral m S (v y))
      (Complex.I * (v' : ℂ) * t1RhoIntegral m S (v x)) x := by
  have hcomp := (hasDerivAt_t1HodographIntegral_param m S (v x) hm hne).scomp x hv
  dsimp only [Function.comp_def] at hcomp; rw [Complex.real_smul] at hcomp
  simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp

/-- `t = 1` zero-density theorem (Eqs. `5.28`–`5.30`, lines 484–492, with the corrected factor
`σ` on line 490): if `y = σ * t1HodographIntegral m S (v y)` on a neighborhood of `x` and `v` is
differentiable at `x`, then `1 = σ * i * v'(x) * t1RhoIntegral m S (v x)`, so the cubic
integral is nonzero and `(ρ = 0 ∨ t1RhoIntegral m S (v x) = 0)` forces `ρ = 0`. -/
theorem t1_hodograph_deriv_nonzero_forces_rho_zero
    {m : ℝ → ℂ} {S : List (ℝ × ℝ)} {v : ℝ → ℝ} {x : ℝ} {σ ρ : ℂ}
    (hm : ∀ p ∈ S, ContinuousOn m (Set.uIcc p.1 p.2))
    (hv : DifferentiableAt ℝ v x)
    (hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2,
      (μ : ℂ) - Complex.I * (v x : ℂ) / 2 ≠ 0)
    (hhodo : ∀ᶠ (y : ℝ) in nhds x, (y : ℂ) = σ * t1HodographIntegral m S (v y))
    (hρ_or : ρ = 0 ∨ t1RhoIntegral m S (v x) = 0) :
    (1 : ℂ) = σ * Complex.I * ((deriv v x : ℝ) : ℂ) * t1RhoIntegral m S (v x) ∧
      t1RhoIntegral m S (v x) ≠ 0 ∧ ρ = 0 := by
  have heq : (1 : ℂ) = σ * Complex.I * ((deriv v x : ℝ) : ℂ) * t1RhoIntegral m S (v x) := by
    linear_combination (hasDerivAt_ofReal_ℂ x).unique
      (((hasDerivAt_t1HodographIntegral hm hv.hasDerivAt hne).const_mul σ).congr_of_eventuallyEq
        hhodo)
  have ht1_ne : t1RhoIntegral m S (v x) ≠ 0 := fun h0 ↦ one_ne_zero (by rwa [h0, mul_zero] at heq)
  exact ⟨heq, ht1_ne, hρ_or.resolve_right ht1_ne⟩

private lemma ofReal_sub_half_I_add_slit {v : ℝ} (hv : v ≠ 0) (μ r : ℝ) :
    (μ : ℂ) - Complex.I * (v : ℂ) / 2 + (r : ℂ) ∈ Complex.slitPlane ∧
      |v| / 2 ≤ ‖(μ : ℂ) - Complex.I * (v : ℂ) / 2 + (r : ℂ)‖ := by
  have him : ((μ : ℂ) - Complex.I * (v : ℂ) / 2 + (r : ℂ)).im = -v / 2 := by simp [neg_div]
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inr <| by
      simpa [him] using div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero),
    by simpa [him, abs_div, abs_neg] using
      Complex.abs_im_le_norm ((μ : ℂ) - Complex.I * (v : ℂ) / 2 + (r : ℂ))⟩

private lemma spectralR2_ofReal_sq_ne {v : ℝ} (hv : v ≠ 0) (s μ : ℝ) :
    spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
        (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ ^ 2 =
      ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2 ∧
    spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
        (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ ≠ 0 := by
  have hz1 : (μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ)) ∈ Complex.slitPlane := by
    convert (ofReal_sub_half_I_add_slit hv μ s).1 using 1; ring
  have hz2 : (μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ)) ∈ Complex.slitPlane := by
    convert (ofReal_sub_half_I_add_slit hv μ (-s)).1 using 1; push_cast; ring
  exact ⟨by rw [spectralR2_sq_of_slitPlane hz1 hz2]; ring, spectralR2_ne_zero_of_slitPlane hz1 hz2⟩

private lemma spectralR2_div_norm_le {v : ℝ} (hv : v ≠ 0) (μ s : ℝ) :
    ‖spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ)) (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ /
      (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)‖ ≤ 2 / |v| := by
  rcases spectralR2_ofReal_sq_ne hv s μ with ⟨hRsq, hRne⟩
  have hz (c : ℝ) : |v| / 2 ≤ ‖(μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (c : ℂ))‖ := by
    convert (ofReal_sub_half_I_add_slit hv μ c).2 using 2; ring
  have hR_lb : |v| / 2 ≤ ‖spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
      (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ‖ := (abs_le_of_sq_le_sq' (by
    rw [← norm_pow, hRsq, show ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2 =
      ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 - (s : ℂ))) *
        ((μ : ℂ) - (Complex.I * (v : ℂ) / 2 + (s : ℂ))) by ring, norm_mul, sq]
    exact mul_le_mul (hz s) (by simpa using hz (-s)) (by positivity) (norm_nonneg _))
    (norm_nonneg _)).2
  rw [← hRsq, norm_div, norm_pow, sq, div_mul_eq_div_div, div_self (norm_ne_zero_iff.mpr hRne)]
  exact (one_div_le_one_div_of_le (by positivity) hR_lb).trans_eq
    (by ring : 1 / (|v| / 2) = 2 / |v|)

private lemma continuous_spectralR2_2d {v : ℝ} (hv : v ≠ 0) :
    Continuous fun q : ℝ × ℝ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (q.1 : ℂ))
      (Complex.I * (v : ℂ) / 2 + (q.1 : ℂ)) (q.2 : ℂ) := by
  have hc (c : ℝ) : Continuous fun q : ℝ × ℝ ↦
      Complex.sqrt ((q.2 : ℂ) - Complex.I * (v : ℂ) / 2 + (c : ℂ) * (q.1 : ℂ)) :=
    continuous_iff_continuousAt.mpr fun q ↦ (Complex.continuousAt_sqrt (Or.inr <| by
      simpa [neg_div] using div_ne_zero (neg_ne_zero.mpr hv) two_ne_zero)).comp
      (((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousAt
  refine ((hc 1).mul (hc (-1))).congr fun q ↦ ?_
  simp only [spectralR2, Pi.mul_apply]; congr 2 <;> push_cast <;> ring

private lemma tendsto_spectralR2_ofReal_zero {v : ℝ} (hv : v ≠ 0) (μ : ℝ) :
    Filter.Tendsto (fun s : ℝ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
        (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ))
      (𝓝 (0 : ℝ)) (𝓝 ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) := by
  rw [← show spectralR2 (Complex.I * (v : ℂ) / 2 - (0 : ℝ)) (Complex.I * (v : ℂ) / 2 + (0 : ℝ))
      (μ : ℂ) = (μ : ℂ) - Complex.I * (v : ℂ) / 2 by
    simpa [spectralR2, ← sq] using complex_sqrt_sq_of_ne_zero (ofReal_sub_half_I_mul_ne_zero μ hv)]
  exact ((continuous_spectralR2_2d hv).comp
    (continuous_id.prodMk (continuous_const (y := μ)))).continuousAt.tendsto

private lemma cauchy_branch_hne_and_int {v : ℝ} (hv : v ≠ 0) (m' : ℝ → ℂ) (S : List (ℝ × ℝ))
    (hm'_cont : ∀ p ∈ S, ContinuousOn m' (Set.uIcc p.1 p.2)) (s : ℝ) :
    let R₂ : ℝ → ℂ := fun μ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
      (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ)
    (∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, Complex.I * (v : ℂ) / 2 + (s : ℂ) - (μ : ℂ) ≠ 0 ∧
      Complex.I * (v : ℂ) / 2 - (s : ℂ) - (μ : ℂ) ≠ 0) ∧
    (∀ p ∈ S, IntervalIntegrable (fun μ : ℝ ↦ (m' μ * R₂ μ /
      ((Complex.I * (v : ℂ) / 2 + (s : ℂ)) - (μ : ℂ))) / (2 * (Real.pi : ℂ) * Complex.I))
      MeasureTheory.volume p.1 p.2) ∧
    (∀ p ∈ S, IntervalIntegrable (fun μ : ℝ ↦ (m' μ * R₂ μ /
      ((Complex.I * (v : ℂ) / 2 - (s : ℂ)) - (μ : ℂ))) / (2 * (Real.pi : ℂ) * Complex.I))
      MeasureTheory.volume p.1 p.2) := by
  intro R₂
  have hne : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, Complex.I * (v : ℂ) / 2 + (s : ℂ) - (μ : ℂ) ≠ 0 ∧
      Complex.I * (v : ℂ) / 2 - (s : ℂ) - (μ : ℂ) ≠ 0 := fun _ _ μ _ ↦
    ⟨fun h ↦ Complex.slitPlane_ne_zero (ofReal_sub_half_I_add_slit hv μ (-s)).1
      (by push_cast; linear_combination -h),
     fun h ↦ Complex.slitPlane_ne_zero (ofReal_sub_half_I_add_slit hv μ s).1
      (by linear_combination -h)⟩
  have hR₂ : Continuous R₂ :=
    (continuous_spectralR2_2d hv).comp ((continuous_const (y := s)).prodMk continuous_id)
  refine ⟨hne, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;> exact ContinuousOn.intervalIntegrable
    ((ContinuousOn.div ((hm'_cont p hp).mul hR₂.continuousOn)
      (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) fun μ hμ ↦ by
        first | exact (hne p hp μ hμ).1 | exact (hne p hp μ hμ).2).div_const _)

private lemma tendsto_hodograph_integral_interval {v : ℝ} (hv : v ≠ 0)
    {m m' : ℝ → ℂ} {a b : ℝ} (hm_deriv : ∀ μ ∈ Set.uIcc a b, HasDerivAt m (m' μ) μ)
    (hm'_cont : ContinuousOn m' (Set.uIcc a b)) (hm_bdry : m a = 0 ∧ m b = 0) :
    Filter.Tendsto
      (fun s : ℝ ↦ ∫ μ in a..b,
        (m' μ * spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
            (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ) /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I))
      (𝓝 (0 : ℝ))
      (𝓝 (∫ μ in a..b, (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) /
        (2 * (Real.pi : ℂ) * Complex.I))) := by
  let F : ℝ → ℝ → ℂ := fun s μ ↦ (m' μ * spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
    (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ) / (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 -
      (s : ℂ) ^ 2)) / (2 * (Real.pi : ℂ) * Complex.I)
  let f : ℝ → ℂ := fun μ ↦ (m' μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2)) /
    (2 * (Real.pi : ℂ) * Complex.I)
  have hden_ne (μ s : ℝ) : ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2 ≠ 0 :=
    (spectralR2_ofReal_sq_ne hv s μ).1 ▸ pow_ne_zero 2 (spectralR2_ofReal_sq_ne hv s μ).2
  obtain ⟨μmax, _, hμmax⟩ := isCompact_uIcc.exists_isMaxOn Set.nonempty_uIcc hm'_cont.norm
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (F := F) (f := f)
    (fun _ ↦ (‖m' μmax‖ * (2 / |v|)) / (2 * Real.pi))
    (Filter.Eventually.of_forall fun s ↦ ((ContinuousOn.div (hm'_cont.mul
      (((continuous_spectralR2_2d hv).comp ((continuous_const (y := s)).prodMk
        continuous_id)).continuousOn.mono (Set.subset_univ _)))
      (((Complex.continuous_ofReal.sub continuous_const).pow 2).sub continuous_const).continuousOn
      fun μ _ ↦ hden_ne μ s).div_const _ |>.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun μ hμ ↦ by
      rw [show ‖F s μ‖ = ‖m' μ‖ * ‖spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
          (Complex.I * (v : ℂ) / 2 + (s : ℂ)) μ /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)‖ / (2 * Real.pi) by
        dsimp [F]; rw [norm_div, mul_div_assoc, norm_mul, norm_two_pi_I]]
      exact div_le_div_of_nonneg_right (mul_le_mul (hμmax (Set.uIoc_subset_uIcc hμ))
        (spectralR2_div_norm_le hv μ s) (norm_nonneg _) (norm_nonneg _)) (by positivity))
    intervalIntegrable_const (Filter.Eventually.of_forall fun μ _ ↦ by
      set w := (μ : ℂ) - Complex.I * (v : ℂ) / 2; have hw_ne := ofReal_sub_half_I_mul_ne_zero μ hv
      have hF_t := (((tendsto_const_nhds (x := m' μ)).mul
        (tendsto_spectralR2_ofReal_zero hv μ)).div (by
          simpa using (tendsto_const_nhds (x := w ^ 2)).sub
            ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.pow 2))
        (pow_ne_zero 2 hw_ne)).div_const (2 * (Real.pi : ℂ) * Complex.I)
      rwa [show (m' μ * w / w ^ 2) / (2 * (Real.pi : ℂ) * Complex.I) = f μ by
        dsimp [f, w]; field_simp [hw_ne]] at hF_t)
  have hibp : ∫ μ in a..b, f μ = ∫ μ in a..b, (m μ / ((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2) /
      (2 * (Real.pi : ℂ) * Complex.I) := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hm_deriv
      (fun μ _ ↦ (((hasDerivAt_ofReal_ℂ μ).sub_const _).inv
        (ofReal_sub_half_I_mul_ne_zero μ hv)).congr_deriv (by simp [div_eq_mul_inv]))
      hm'_cont.intervalIntegrable (ContinuousOn.intervalIntegrable
        ((((Complex.continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
          fun μ ↦ pow_ne_zero 2 (ofReal_sub_half_I_mul_ne_zero μ hv)).neg).continuousOn))
    simp only [hm_bdry.1, hm_bdry.2, zero_mul, sub_self, zero_sub, Pi.neg_apply, Pi.inv_apply,
      Pi.pow_apply, Pi.sub_apply] at hparts
    rw [show ∫ μ in a..b, f μ = (∫ μ in a..b, m' μ * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)⁻¹) /
        (2 * (Real.pi : ℂ) * Complex.I) by rw [← intervalIntegral.integral_div]; rfl,
      show ∫ μ in a..b, m' μ * ((μ : ℂ) - Complex.I * (v : ℂ) / 2)⁻¹ =
        -(∫ μ in a..b, m μ * -(((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2)⁻¹) by rw [hparts, neg_neg],
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun μ _ ↦ by simp [div_eq_mul_inv]
  rwa [hibp] at hdct

/-- Convergence of the first hodograph Cauchy integral as `s → 0` (`ρ = s^2 → 0`): for `v ≠ 0` and
smooth `m` vanishing at the endpoints of each interval in `S`, the `ρ > 0` first hodograph
integral converges to `t1HodographIntegral m S v` (`Eq. 5.26 → Eq. 5.31`). -/
theorem tendsto_hodograph_integral_rho_zero {v : ℝ} (hv : v ≠ 0)
    {m m' : ℝ → ℂ} {S : List (ℝ × ℝ)}
    (hm_deriv : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, HasDerivAt m (m' μ) μ)
    (hm'_cont : ∀ p ∈ S, ContinuousOn m' (Set.uIcc p.1 p.2))
    (hm_bdry : ∀ p ∈ S, m p.1 = 0 ∧ m p.2 = 0) :
    Filter.Tendsto
      (fun s : ℝ ↦ (S.map fun p ↦ ∫ μ in p.1..p.2,
        (m' μ * spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
            (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ) /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I)).sum)
      (𝓝 (0 : ℝ)) (𝓝 (t1HodographIntegral m S v)) := by
  induction S with
  | nil => simp [t1HodographIntegral]
  | cons p ps ih =>
    simpa [t1HodographIntegral, List.map_cons, List.sum_cons] using
      (tendsto_hodograph_integral_interval hv (hm_deriv p (by simp)) (hm'_cont p (by simp))
        (hm_bdry p (by simp))).add (ih (fun q hq ↦ hm_deriv q (by simp [hq]))
        (fun q hq ↦ hm'_cont q (by simp [hq])) (fun q hq ↦ hm_bdry q (by simp [hq])))

/-- Divided-difference limit of `cauchyContourTerm` at the branch points `i v / 2 ± s` as
`s → 0` along `𝓝[≠] 0`: `(cauchy(i v / 2 + s) - cauchy(i v / 2 - s)) / (-2 s) →
t1HodographIntegral m S v`. -/
theorem tendsto_cauchyContourTerm_div_diff_rho_zero {v : ℝ} (hv : v ≠ 0)
    {m m' : ℝ → ℂ} {S : List (ℝ × ℝ)}
    (hm_deriv : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, HasDerivAt m (m' μ) μ)
    (hm'_cont : ∀ p ∈ S, ContinuousOn m' (Set.uIcc p.1 p.2))
    (hm_bdry : ∀ p ∈ S, m p.1 = 0 ∧ m p.2 = 0) :
    Filter.Tendsto
      (fun s : ℝ ↦
        let R₂ : ℝ → ℂ := fun μ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
          (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ)
        (cauchyContourTerm m' R₂ S (Complex.I * (v : ℂ) / 2 + (s : ℂ)) -
          cauchyContourTerm m' R₂ S (Complex.I * (v : ℂ) / 2 - (s : ℂ))) /
          (-2 * (s : ℂ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (t1HodographIntegral m S v)) := by
  refine ((tendsto_hodograph_integral_rho_zero hv hm_deriv hm'_cont hm_bdry).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rcases cauchy_branch_hne_and_int hv m' S hm'_cont s with ⟨hne, hint₁, hint₂⟩
  dsimp only; rw [cauchyContourTerm_sub_eq m' _ S (v : ℂ) (s : ℂ) hne hint₁ hint₂]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs))).symm

/-- Genuine `ρ → 0` (`s → 0`) limit reduction of the first hodograph equation
(`Eq. 5.26 → Eq. 5.31`, correcting the printed LHS `x + (i v / 2)(t - 1)` of Eq. `5.31` to
`x - v(t - 1)`): if branch-point regularity `dw_sing(i v / 2 ± s) = 0` holds near `s = 0` (`s ≠ 0`)
for `(x s, t s) → (x₀, t₀)`, then `x₀ - v (t₀ - 1) = σ * t1HodographIntegral m S v`. -/
theorem hodograph_rho_zero_limit {x t : ℝ → ℂ} {x₀ t₀ σ : ℂ} {v : ℝ} (hv : v ≠ 0)
    {m m' : ℝ → ℂ} {S : List (ℝ × ℝ)}
    (hm_deriv : ∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, HasDerivAt m (m' μ) μ)
    (hm'_cont : ∀ p ∈ S, ContinuousOn m' (Set.uIcc p.1 p.2))
    (hm_bdry : ∀ p ∈ S, m p.1 = 0 ∧ m p.2 = 0)
    (hx_lim : Filter.Tendsto x (𝓝[≠] (0 : ℝ)) (𝓝 x₀))
    (ht_lim : Filter.Tendsto t (𝓝[≠] (0 : ℝ)) (𝓝 t₀))
    (hdw : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
      let R₂ : ℝ → ℂ := fun μ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
        (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ)
      dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
        (cauchyContourTerm m' R₂ S) (Complex.I * (v : ℂ) / 2 + (s : ℂ)) = 0 ∧
      dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
        (cauchyContourTerm m' R₂ S) (Complex.I * (v : ℂ) / 2 - (s : ℂ)) = 0) :
    x₀ - (v : ℂ) * (t₀ - 1) = σ * t1HodographIntegral m S v := by
  have heq : (fun s : ℝ ↦ x s - (v : ℂ) * (t s - 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun s : ℝ ↦ σ * (S.map fun p ↦ ∫ μ in p.1..p.2,
        (m' μ * spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
            (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ) /
          (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I)).sum) := by
    filter_upwards [eventually_mem_nhdsWithin, hdw] with s hs hdw_s
    rcases cauchy_branch_hne_and_int hv m' S hm'_cont s with ⟨hne, hint₁, hint₂⟩
    exact ((dwSing_vanish_iff_hodograph_intervalIntegral (Complex.ofReal_ne_zero.mpr hs)
      m' _ S hne hint₁ hint₂).mp hdw_s).1
  exact tendsto_nhds_unique (hx_lim.sub ((ht_lim.sub tendsto_const_nhds).const_mul (v : ℂ)))
    (((tendsto_hodograph_integral_rho_zero hv hm_deriv hm'_cont hm_bdry).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))) |>.const_mul σ).congr' heq.symm)

/-- Non-vacuity witness for `hodograph_rho_zero_limit` on `S = [(-1, 1)]`,
`m μ = 2 (1 - μ^2)`, `m' μ = -4 μ`, `v = 2`, `σ = i`, with `(x s, t s)` solving both
branch-point equations `dw_sing(i v / 2 ± s) = 0` for `s ≠ 0` and converging as `s → 0`. -/
theorem hodograph_rho_zero_limit_witness :
    let v : ℝ := 2
    let σ : ℂ := Complex.I
    let m : ℝ → ℂ := fun μ ↦ 2 * (1 - (μ : ℂ) ^ 2)
    let m' : ℝ → ℂ := fun μ ↦ -4 * (μ : ℂ)
    let S : List (ℝ × ℝ) := [(-1, 1)]
    let R₂ : ℝ → ℝ → ℂ := fun s μ ↦ spectralR2 (Complex.I * (v : ℂ) / 2 - (s : ℂ))
      (Complex.I * (v : ℂ) / 2 + (s : ℂ)) (μ : ℂ)
    let int₁ : ℝ → ℂ := fun s ↦ (S.map fun p ↦ ∫ μ in p.1..p.2, (m' μ * R₂ s μ /
      (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
        (2 * (Real.pi : ℂ) * Complex.I)).sum
    let int₂ : ℝ → ℂ := fun s ↦ (S.map fun p ↦ ∫ μ in p.1..p.2,
      (((μ : ℂ) - Complex.I * (v : ℂ) / 2) * m' μ * R₂ s μ /
        (((μ : ℂ) - Complex.I * (v : ℂ) / 2) ^ 2 - (s : ℂ) ^ 2)) /
        (2 * (Real.pi : ℂ) * Complex.I)).sum
    let t : ℝ → ℂ := fun s ↦ 1 - Complex.I * σ * int₂ s / (s : ℂ) ^ 2
    let x : ℝ → ℂ := fun s ↦ (v : ℂ) * (t s - 1) + σ * int₁ s
    ∃ x₀ t₀ : ℂ,
      (∀ p ∈ S, ∀ μ ∈ Set.uIcc p.1 p.2, HasDerivAt m (m' μ) μ) ∧
      (∀ p ∈ S, ContinuousOn m' (Set.uIcc p.1 p.2)) ∧
      (∀ p ∈ S, m p.1 = 0 ∧ m p.2 = 0) ∧
      Filter.Tendsto x (𝓝[≠] (0 : ℝ)) (𝓝 x₀) ∧ Filter.Tendsto t (𝓝[≠] (0 : ℝ)) (𝓝 t₀) ∧
      (∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
        dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
          (cauchyContourTerm m' (R₂ s) S) (Complex.I * (v : ℂ) / 2 + (s : ℂ)) = 0 ∧
        dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
          (cauchyContourTerm m' (R₂ s) S) (Complex.I * (v : ℂ) / 2 - (s : ℂ)) = 0) ∧
      x₀ - (v : ℂ) * (t₀ - 1) = σ * t1HodographIntegral m S v := by
  intro v σ m m' S R₂ int₁ int₂ t x
  have hv : v ≠ 0 := two_ne_zero
  have hm_d (p : ℝ × ℝ) (_ : p ∈ S) (μ : ℝ) (_ : μ ∈ Set.uIcc p.1 p.2) :
      HasDerivAt m (m' μ) μ :=
    (((hasDerivAt_const μ 1).sub ((hasDerivAt_ofReal_ℂ μ).pow 2)).const_mul 2).congr_deriv
      (by simp [m']; ring)
  have hm'_all : Continuous m' := continuous_const.mul Complex.continuous_ofReal
  have hm'_c (p : ℝ × ℝ) (_ : p ∈ S) : ContinuousOn m' (Set.uIcc p.1 p.2) := hm'_all.continuousOn
  have hm_b : ∀ p ∈ S, m p.1 = 0 ∧ m p.2 = 0 := by simp [S, m]
  let w : ℝ → ℂ := fun μ ↦ (μ : ℂ) - Complex.I * (v : ℂ) / 2
  let D : ℝ → ℝ → ℂ := fun s μ ↦ w μ * R₂ s μ + (w μ ^ 2 - (s : ℂ) ^ 2)
  have hD_ne (s μ : ℝ) : D s μ ≠ 0 := fun h0 ↦ by
    rcases spectralR2_ofReal_sq_ne hv s μ with ⟨hRsq, hRne⟩
    have hwr : w μ + R₂ s μ = 0 := (mul_eq_zero.mp (by
      rw [mul_add, mul_comm (R₂ s μ) (w μ), ← sq, hRsq]; exact h0)).resolve_left hRne
    have hsq : w μ ^ 2 - (s : ℂ) ^ 2 = w μ ^ 2 := by
      rw [← show R₂ s μ ^ 2 = _ from hRsq, eq_neg_of_add_eq_zero_right hwr]; ring
    obtain rfl : s = 0 :=
      Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination -hsq))
    have hw_ne := ofReal_sub_half_I_mul_ne_zero μ hv
    rw [show R₂ 0 μ = w μ by dsimp [R₂, w]; simpa [spectralR2, ← sq] using
      complex_sqrt_sq_of_ne_zero hw_ne] at hwr; exact hw_ne (by linear_combination hwr / 2)
  have hD_cont : Continuous fun q : ℝ × ℝ ↦ D q.1 q.2 :=
    (((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).mul
      (continuous_spectralR2_2d hv)).add
      ((((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).pow 2).sub
        ((Complex.continuous_ofReal.comp continuous_fst).pow 2))
  obtain ⟨qmin, _, hqmin⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_isMinOn
    (Set.Nonempty.prod ⟨0, by norm_num⟩ ⟨0, by norm_num⟩) hD_cont.norm.continuousOn
  set δ : ℝ := ‖D qmin.1 qmin.2‖; have hδ_pos : 0 < δ := norm_pos_iff.mpr (hD_ne qmin.1 qmin.2)
  obtain ⟨μmax, _, hμmax⟩ := isCompact_uIcc.exists_isMaxOn (Set.nonempty_uIcc (a := -1) (b := 1))
    (hm'_c (-1, 1) (List.mem_singleton.mpr rfl)).norm
  let L₂ : ℂ := ∫ μ in (-1 : ℝ)..1, (m' μ / (2 * w μ ^ 2)) / (2 * (Real.pi : ℂ) * Complex.I)
  have hint_t : Filter.Tendsto (fun s : ℝ ↦ int₂ s / (s : ℂ) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 L₂) := by
    let G : ℝ → ℝ → ℂ := fun s μ ↦ (m' μ / D s μ) / (2 * (Real.pi : ℂ) * Complex.I)
    have hm'_zero : ∫ μ in (-1 : ℝ)..1, m' μ / (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (hm_d _ (List.mem_singleton.mpr rfl)) hm'_all.continuousOn.intervalIntegrable]; simp [m]
    have h_eq : (fun s : ℝ ↦ int₂ s / (s : ℂ) ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun s : ℝ ↦ ∫ μ in (-1 : ℝ)..1, G s μ) := by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hden (μ : ℝ) : w μ ^ 2 - (s : ℂ) ^ 2 ≠ 0 :=
        (spectralR2_ofReal_sq_ne hv s μ).1 ▸ pow_ne_zero 2 (spectralR2_ofReal_sq_ne hv s μ).2
      have hc1 : Continuous fun μ : ℝ ↦ (w μ * m' μ * R₂ s μ / (w μ ^ 2 - (s : ℂ) ^ 2)) /
          (2 * (Real.pi : ℂ) * Complex.I) :=
        ((((Complex.continuous_ofReal.sub continuous_const).mul hm'_all).mul
          ((continuous_spectralR2_2d hv).comp ((continuous_const (y := s)).prodMk
            continuous_id))).div (((Complex.continuous_ofReal.sub continuous_const).pow 2).sub
            continuous_const) hden).div_const _
      have hsub_int : int₂ s = (s : ℂ) ^ 2 * ∫ μ in (-1 : ℝ)..1, G s μ := by
        rw [← sub_zero (int₂ s), ← hm'_zero]
        dsimp [int₂, S]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (-1) 1)
          ((hm'_all.div_const _).intervalIntegrable (-1) 1), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun μ _ ↦ ?_
        have halg : w μ * R₂ s μ / (w μ ^ 2 - (s : ℂ) ^ 2) - 1 = (s : ℂ) ^ 2 / D s μ := by
          rw [div_sub_one (hden μ), div_eq_div_iff (hden μ) (hD_ne s μ)]
          dsimp [D]; linear_combination w μ ^ 2 * (spectralR2_ofReal_sq_ne hv s μ).1
        dsimp [G]; linear_combination (m' μ / (2 * (Real.pi : ℂ) * Complex.I)) * halg
      rw [hsub_int, mul_div_cancel_left₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs))]
    refine Filter.Tendsto.congr' h_eq.symm
      ((intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := G)
        (f := fun μ ↦ (m' μ / (2 * w μ ^ 2)) / (2 * (Real.pi : ℂ) * Complex.I))
        (fun _ ↦ (‖m' μmax‖ / δ) / (2 * Real.pi))
        (Filter.Eventually.of_forall fun s ↦ ((ContinuousOn.div hm'_all.continuousOn
          (hD_cont.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousOn
          fun μ _ ↦ hD_ne s μ).div_const _ |>.mono Set.uIoc_subset_uIcc).aestronglyMeasurable
          measurableSet_uIoc)
        (by filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
              with s hs
            exact Filter.Eventually.of_forall fun μ hμ ↦ by
              rw [show ‖G s μ‖ = ‖m' μ‖ / ‖D s μ‖ / (2 * Real.pi) by
                dsimp [G]; rw [norm_div, norm_div, norm_two_pi_I]]
              exact div_le_div_of_nonneg_right (div_le_div₀ (norm_nonneg _)
                (hμmax (Set.uIoc_subset_uIcc hμ)) hδ_pos (hqmin (Set.mk_mem_prod hs (by
                  simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
                    Set.uIoc_subset_uIcc hμ)))) (by positivity))
        intervalIntegrable_const (Filter.Eventually.of_forall fun μ _ ↦ by
          have hDt : Filter.Tendsto (fun s : ℝ ↦ D s μ) (𝓝 (0 : ℝ)) (𝓝 (2 * w μ ^ 2)) := by
            have h0 := ((tendsto_const_nhds (x := w μ)).mul
              (tendsto_spectralR2_ofReal_zero hv μ)).add ((tendsto_const_nhds (x := w μ ^ 2)).sub
              ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.pow 2))
            rwa [show w μ * ((μ : ℂ) - Complex.I * (v : ℂ) / 2) + (w μ ^ 2 - ((0 : ℝ) : ℂ) ^ 2) =
              2 * w μ ^ 2 by dsimp [w]; simp; ring] at h0
          exact ((tendsto_const_nhds (x := m' μ)).div hDt (mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (ofReal_sub_half_I_mul_ne_zero μ hv)))).div_const _)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
  let t₀ : ℂ := 1 - Complex.I * σ * L₂
  let x₀ : ℂ := (v : ℂ) * (t₀ - 1) + σ * t1HodographIntegral m S v
  have ht_lim : Filter.Tendsto t (𝓝[≠] (0 : ℝ)) (𝓝 t₀) :=
    (tendsto_const_nhds.sub (hint_t.const_mul (Complex.I * σ))).congr fun s ↦ by dsimp [t]; ring
  have hx_lim : Filter.Tendsto x (𝓝[≠] (0 : ℝ)) (𝓝 x₀) :=
    ((ht_lim.sub tendsto_const_nhds).const_mul (v : ℂ)).add
      (((tendsto_hodograph_integral_rho_zero hv hm_d hm'_c hm_b).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).const_mul σ)
  have hdw : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ),
      dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
        (cauchyContourTerm m' (R₂ s) S) (Complex.I * (v : ℂ) / 2 + (s : ℂ)) = 0 ∧
      dwSingCoeff (x s) (t s) (v : ℂ) ((s : ℂ) ^ 2) σ
        (cauchyContourTerm m' (R₂ s) S) (Complex.I * (v : ℂ) / 2 - (s : ℂ)) = 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    rcases cauchy_branch_hne_and_int hv m' S hm'_c s with ⟨hne, hint₁, hint₂⟩
    exact (dwSing_vanish_iff_hodograph_intervalIntegral hsC m' (R₂ s) S hne hint₁ hint₂).mpr
      ⟨by dsimp [x]; ring, by
        dsimp [t]; rw [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ (pow_ne_zero 2 hsC)]; ring⟩
  exact ⟨x₀, t₀, hm_d, hm'_c, hm_b, hx_lim, ht_lim, hdw,
    hodograph_rho_zero_limit hv hm_d hm'_c hm_b hx_lim ht_lim hdw⟩

end HodographEquations

/-! ### Genus-0 Meromorphic Differentials and Compatibility Derivation of Whitham PDEs -/

section DifferentialCompatibility

/-- Coefficient of the normalized spatial meromorphic differential
`dΩ_x / dk = (k - (λ₁ + λ₂) / 2) / R₂(k)` from Eq. `(5.34)`. -/
noncomputable def dOmegaXCoeff (lam₁ lam₂ k : ℂ) : ℂ :=
  (k - (lam₁ + lam₂) / 2) / spectralR2 lam₁ lam₂ k

/-- Coefficient of the normalized temporal meromorphic differential
`dΩ_t / dk = (k(k - (λ₁ + λ₂) / 2) - (λ₂ - λ₁)^2 / 8) / R₂(k)` from Eq. `(5.34)`. -/
noncomputable def dOmegaTCoeff (lam₁ lam₂ k : ℂ) : ℂ :=
  (k * (k - (lam₁ + lam₂) / 2) - (lam₂ - lam₁) ^ 2 / 8) / spectralR2 lam₁ lam₂ k

/-- Exact rational identity underlying `∂_t dΩ_x - 2 i ∂_x dΩ_t = 0` (Eqs. `5.33`–`5.35`):
if `R₂(k) ≠ 0`, `k ≠ λ₁`, and `k ≠ λ₂`, then `∂_t dΩ_x(k) - 2 i ∂_x dΩ_t(k)` factors into
`((λ₁ - λ₂) / (4 (k - λ₁)(k - λ₂) R₂(k)))` times the linear combination
`(k - λ₂) (∂_t λ₁ - ((3/2)λ₁ + (1/2)λ₂) i ∂_x λ₁) -`
`(k - λ₁) (∂_t λ₂ - ((3/2)λ₂ + (1/2)λ₁) i ∂_x λ₂)`. -/
theorem dOmega_compatibility_residual_identity {lam₁ lam₂ dt₁ dt₂ dx₁ dx₂ k R : ℂ}
    (hk₁ : k - lam₁ ≠ 0) (hk₂ : k - lam₂ ≠ 0) (hR : R ≠ 0) :
    ((-(dt₁ + dt₂) / 2) * (k - lam₁) * (k - lam₂) +
        (k - (lam₁ + lam₂) / 2) * ((dt₁ * (k - lam₂) + dt₂ * (k - lam₁)) / 2)) /
        ((k - lam₁) * (k - lam₂) * R) -
      2 * Complex.I *
        (((-k * (dx₁ + dx₂) / 2 - (lam₂ - lam₁) * (dx₂ - dx₁) / 4) *
            (k - lam₁) * (k - lam₂) +
          (k * (k - (lam₁ + lam₂) / 2) - (lam₂ - lam₁) ^ 2 / 8) *
            ((dx₁ * (k - lam₂) + dx₂ * (k - lam₁)) / 2)) /
          ((k - lam₁) * (k - lam₂) * R)) =
      (((lam₁ - lam₂) / 4) *
        ((k - lam₂) * (dt₁ - ((3 / 2 : ℂ) * lam₁ + (1 / 2 : ℂ) * lam₂) * Complex.I * dx₁) -
          (k - lam₁) * (dt₂ - ((3 / 2 : ℂ) * lam₂ + (1 / 2 : ℂ) * lam₁) * Complex.I * dx₂))) /
        ((k - lam₁) * (k - lam₂) * R) := by
  field_simp [hk₁, hk₂, hR]; ring

/-- Equivalence between the differential compatibility condition `∂_t dΩ_x = 2 i ∂_x dΩ_t`
(Eq. `5.33`, corrected) on `k ∉ {λ₁, λ₂}` and the two-wave Whitham Riemann-invariant PDEs
(Eq. `5.36`). -/
theorem dOmega_compatibility_iff_whithamTwoWave {lam₁ lam₂ dt₁ dt₂ dx₁ dx₂ : ℂ}
    (hne : lam₁ ≠ lam₂) :
    (∀ k : ℂ, k ≠ lam₁ → k ≠ lam₂ →
      (k - lam₂) * (dt₁ - ((3 / 2 : ℂ) * lam₁ + (1 / 2 : ℂ) * lam₂) * Complex.I * dx₁) -
        (k - lam₁) * (dt₂ - ((3 / 2 : ℂ) * lam₂ + (1 / 2 : ℂ) * lam₁) * Complex.I * dx₂) = 0) ↔
      (dt₁ = ((3 / 2 : ℂ) * lam₁ + (1 / 2 : ℂ) * lam₂) * Complex.I * dx₁ ∧
        dt₂ = ((3 / 2 : ℂ) * lam₂ + (1 / 2 : ℂ) * lam₁) * Complex.I * dx₂) := by
  have hdiff : (3 : ℂ) * (lam₁ - lam₂) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  refine ⟨fun hcomp ↦ ?_, fun ⟨h1, h2⟩ k _ _ ↦ by rw [h1, h2]; ring⟩
  have hA := hcomp (2 * lam₁ - lam₂) (fun h ↦ hne (by linear_combination h))
    (fun h ↦ hne (by linear_combination h / 2))
  have hB := hcomp (2 * lam₂ - lam₁) (fun h ↦ hne (by linear_combination -h / 2))
    (fun h ↦ hne (by linear_combination -h))
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination 2 * hA + hB :
      3 * (lam₁ - lam₂) * (dt₁ - ((3 / 2 : ℂ) * lam₁ + (1 / 2 : ℂ) * lam₂) * Complex.I *
        dx₁) = 0)).resolve_left hdiff),
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hA + 2 * hB :
      3 * (lam₁ - lam₂) * (dt₂ - ((3 / 2 : ℂ) * lam₂ + (1 / 2 : ℂ) * lam₁) * Complex.I *
        dx₂) = 0)).resolve_left hdiff)⟩

private lemma hasDerivAt_spectralR2_1d {f₁ f₂ : ℝ → ℂ} {u : ℝ} {d₁ d₂ k : ℂ}
    (h1 : HasDerivAt f₁ d₁ u) (h2 : HasDerivAt f₂ d₂ u)
    (hk₁ : k - f₁ u ∈ Complex.slitPlane) (hk₂ : k - f₂ u ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ spectralR2 (f₁ s) (f₂ s) k)
      (-((d₁ * (k - f₂ u) + d₂ * (k - f₁ u)) / (2 * spectralR2 (f₁ u) (f₂ u) k))) u := by
  have hne₁ := Complex.slitPlane_ne_zero hk₁; have hne₂ := Complex.slitPlane_ne_zero hk₂
  refine (((hasDerivAt_complex_sqrt hk₁).scomp u (h1.const_sub k)).mul
    ((hasDerivAt_complex_sqrt hk₂).scomp u (h2.const_sub k))).congr_deriv ?_
  rw [spectralR2, smul_eq_mul, smul_eq_mul]; dsimp only [Function.comp_def]
  field_simp [complex_sqrt_ne_zero_of_ne_zero hne₁, complex_sqrt_ne_zero_of_ne_zero hne₂]
  rw [complex_sqrt_sq_of_ne_zero hne₁, complex_sqrt_sq_of_ne_zero hne₂]; ring

/-- Time derivative of `dOmegaXCoeff` away from the branch cuts
`k - λ₁ ∈ slitPlane`, `k - λ₂ ∈ slitPlane` (Eqs. `5.33`–`5.35`). -/
theorem hasDerivAt_dOmegaXCoeff_time {lam₁ lam₂ : ℝ → ℝ → ℂ} {x t : ℝ} {dt₁ dt₂ k : ℂ}
    (h1 : HasDerivAt (fun s ↦ lam₁ x s) dt₁ t)
    (h2 : HasDerivAt (fun s ↦ lam₂ x s) dt₂ t)
    (hk₁ : k - lam₁ x t ∈ Complex.slitPlane)
    (hk₂ : k - lam₂ x t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ dOmegaXCoeff (lam₁ x s) (lam₂ x s) k)
      (((-(dt₁ + dt₂) / 2) * (k - lam₁ x t) * (k - lam₂ x t) +
          (k - (lam₁ x t + lam₂ x t) / 2) *
            ((dt₁ * (k - lam₂ x t) + dt₂ * (k - lam₁ x t)) / 2)) /
        ((k - lam₁ x t) * (k - lam₂ x t) * spectralR2 (lam₁ x t) (lam₂ x t) k)) t := by
  have hnum : HasDerivAt (fun s ↦ k - (lam₁ x s + lam₂ x s) / 2) (-(dt₁ + dt₂) / 2) t :=
    (((h1.add h2).div_const (2 : ℂ)).const_sub k).congr_deriv (by ring)
  have hR_ne := spectralR2_ne_zero_of_slitPlane hk₁ hk₂
  have hR_sq := spectralR2_sq_of_slitPlane hk₁ hk₂
  refine (hnum.div (hasDerivAt_spectralR2_1d h1 h2 hk₁ hk₂) hR_ne).congr_deriv ?_; rw [← hR_sq]
  field_simp [Complex.slitPlane_ne_zero hk₁, Complex.slitPlane_ne_zero hk₂, hR_ne]
  rw [hR_sq]; ring

/-- Spatial derivative of `dOmegaTCoeff` away from the branch cuts
`k - λ₁ ∈ slitPlane`, `k - λ₂ ∈ slitPlane` (Eqs. `5.33`–`5.35`). -/
theorem hasDerivAt_dOmegaTCoeff_space {lam₁ lam₂ : ℝ → ℝ → ℂ} {x t : ℝ} {dx₁ dx₂ k : ℂ}
    (h1 : HasDerivAt (fun y ↦ lam₁ y t) dx₁ x)
    (h2 : HasDerivAt (fun y ↦ lam₂ y t) dx₂ x)
    (hk₁ : k - lam₁ x t ∈ Complex.slitPlane)
    (hk₂ : k - lam₂ x t ∈ Complex.slitPlane) :
    HasDerivAt (fun y ↦ dOmegaTCoeff (lam₁ y t) (lam₂ y t) k)
      (((-k * (dx₁ + dx₂) / 2 - (lam₂ x t - lam₁ x t) * (dx₂ - dx₁) / 4) *
            (k - lam₁ x t) * (k - lam₂ x t) +
          (k * (k - (lam₁ x t + lam₂ x t) / 2) - (lam₂ x t - lam₁ x t) ^ 2 / 8) *
            ((dx₁ * (k - lam₂ x t) + dx₂ * (k - lam₁ x t)) / 2)) /
        ((k - lam₁ x t) * (k - lam₂ x t) * spectralR2 (lam₁ x t) (lam₂ x t) k)) x := by
  have hnum1 : HasDerivAt (fun y ↦ k * (k - (lam₁ y t + lam₂ y t) / 2)) (-k * (dx₁ + dx₂) / 2) x :=
    ((((h1.add h2).div_const (2 : ℂ)).const_sub k).const_mul k).congr_deriv (by ring)
  have hnum2 : HasDerivAt (fun y ↦ (lam₂ y t - lam₁ y t) ^ 2 / 8)
      ((lam₂ x t - lam₁ x t) * (dx₂ - dx₁) / 4) x :=
    (((h2.sub h1).pow 2).div_const (8 : ℂ)).congr_deriv
      (by simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hR_ne := spectralR2_ne_zero_of_slitPlane hk₁ hk₂
  have hR_sq := spectralR2_sq_of_slitPlane hk₁ hk₂
  refine ((hnum1.sub hnum2).div (hasDerivAt_spectralR2_1d h1 h2 hk₁ hk₂) hR_ne).congr_deriv ?_
  dsimp; rw [← hR_sq]
  field_simp [Complex.slitPlane_ne_zero hk₁, Complex.slitPlane_ne_zero hk₂, hR_ne]
  rw [hR_sq]; ring

/-- Full analytic compatibility equivalence (Eqs. `5.33`–`5.36`, with corrected compatibility
`∂_t dΩ_x = 2 i ∂_x dΩ_t` and `dΩ_t` coefficient `(λ₂ - λ₁)^2 / 8`): for `C^1` distinct
Riemann invariants `λ₁ ≠ λ₂` on `Ω × I`, the `deriv` compatibility condition on the cut-plane
locus `k - λ₁, k - λ₂ ∈ Complex.slitPlane` is equivalent to `IsWhithamTwoWaveOn lam₁ lam₂ Ω I`. -/
theorem dOmega_deriv_compatibility_iff_whithamTwoWave {lam₁ lam₂ : ℝ → ℝ → ℂ} {Ω I : Set ℝ}
    (h1x : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ lam₁ y t) x)
    (h1t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ lam₁ x s) t)
    (h2x : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ lam₂ y t) x)
    (h2t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ lam₂ x s) t)
    (hne : ∀ x ∈ Ω, ∀ t ∈ I, lam₁ x t ≠ lam₂ x t) :
    (∀ x ∈ Ω, ∀ t ∈ I, ∀ k : ℂ,
      k - lam₁ x t ∈ Complex.slitPlane → k - lam₂ x t ∈ Complex.slitPlane →
      deriv (fun s ↦ dOmegaXCoeff (lam₁ x s) (lam₂ x s) k) t =
        2 * Complex.I * deriv (fun y ↦ dOmegaTCoeff (lam₁ y t) (lam₂ y t) k) x) ↔
      IsWhithamTwoWaveOn lam₁ lam₂ Ω I := by
  have hres {x t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) {k : ℂ}
      (hk₁ : k - lam₁ x t ∈ Complex.slitPlane) (hk₂ : k - lam₂ x t ∈ Complex.slitPlane) :
      deriv (fun s ↦ dOmegaXCoeff (lam₁ x s) (lam₂ x s) k) t -
        2 * Complex.I * deriv (fun y ↦ dOmegaTCoeff (lam₁ y t) (lam₂ y t) k) x =
      (((lam₁ x t - lam₂ x t) / 4) *
        ((k - lam₂ x t) * (deriv (fun s ↦ lam₁ x s) t -
            ((3 / 2 : ℂ) * lam₁ x t + (1 / 2 : ℂ) * lam₂ x t) * Complex.I *
              deriv (fun y ↦ lam₁ y t) x) -
          (k - lam₁ x t) * (deriv (fun s ↦ lam₂ x s) t -
            ((3 / 2 : ℂ) * lam₂ x t + (1 / 2 : ℂ) * lam₁ x t) * Complex.I *
              deriv (fun y ↦ lam₂ y t) x))) /
        ((k - lam₁ x t) * (k - lam₂ x t) * spectralR2 (lam₁ x t) (lam₂ x t) k) := by
    rw [(hasDerivAt_dOmegaXCoeff_time (h1t x hx t ht).hasDerivAt
        (h2t x hx t ht).hasDerivAt hk₁ hk₂).deriv,
      (hasDerivAt_dOmegaTCoeff_space (h1x x hx t ht).hasDerivAt
        (h2x x hx t ht).hasDerivAt hk₁ hk₂).deriv]
    exact dOmega_compatibility_residual_identity (Complex.slitPlane_ne_zero hk₁)
      (Complex.slitPlane_ne_zero hk₂) (spectralR2_ne_zero_of_slitPlane hk₁ hk₂)
  rw [isWhithamTwoWaveOn_def]
  refine ⟨fun hcomp x hx t ht ↦ ⟨h1x x hx t ht, h1t x hx t ht, h2x x hx t ht, h2t x hx t ht, ?_⟩,
    fun hwh x hx t ht k hk₁ hk₂ ↦ ?_⟩
  · set R₁ := deriv (fun s ↦ lam₁ x s) t -
      ((3 / 2 : ℂ) * lam₁ x t + (1 / 2 : ℂ) * lam₂ x t) * Complex.I * deriv (fun y ↦ lam₁ y t) x
    set R₂ := deriv (fun s ↦ lam₂ x s) t -
      ((3 / 2 : ℂ) * lam₂ x t + (1 / 2 : ℂ) * lam₁ x t) * Complex.I * deriv (fun y ↦ lam₂ y t) x
    have hdiff : lam₁ x t - lam₂ x t ≠ 0 := sub_ne_zero.mpr (hne x hx t ht)
    have hlin : ∀ k : ℂ, k - lam₁ x t ∈ Complex.slitPlane → k - lam₂ x t ∈ Complex.slitPlane →
        (k - lam₂ x t) * R₁ - (k - lam₁ x t) * R₂ = 0 := fun k hk₁ hk₂ ↦ by
      have h0 := sub_eq_zero.mpr (hcomp x hx t ht k hk₁ hk₂); rw [hres hx ht hk₁ hk₂] at h0
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (mul_ne_zero
        (mul_ne_zero (Complex.slitPlane_ne_zero hk₁) (Complex.slitPlane_ne_zero hk₂))
        (spectralR2_ne_zero_of_slitPlane hk₁ hk₂)))).resolve_left (div_ne_zero hdiff (by norm_num))
    let m : ℝ := max (lam₁ x t).re (lam₂ x t).re
    have hslit (n : ℝ) (hn : 0 < n) (z : ℂ) (hz : z.re ≤ m) :
        ((m + n : ℝ) : ℂ) - z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr <| Or.inl <| by simp; linarith
    have hA := hlin ((m + 1 : ℝ) : ℂ) (hslit 1 one_pos _ (le_max_left _ _))
      (hslit 1 one_pos _ (le_max_right _ _))
    have hB := hlin ((m + 2 : ℝ) : ℂ) (hslit 2 two_pos _ (le_max_left _ _))
      (hslit 2 two_pos _ (le_max_right _ _))
    push_cast at hA hB
    have hR_eq : R₁ = R₂ := by linear_combination hB - hA
    have hR₁_0 : R₁ = 0 := (mul_eq_zero.mp (by linear_combination hA -
      (((m : ℂ) + 1) - lam₁ x t) * hR_eq : (lam₁ x t - lam₂ x t) * R₁ = 0)).resolve_left hdiff
    exact ⟨sub_eq_zero.mp hR₁_0, sub_eq_zero.mp (hR_eq.symm.trans hR₁_0)⟩
  · rcases hwh x hx t ht with ⟨_, _, _, _, h1_eq, h2_eq⟩
    rw [← sub_eq_zero, hres hx ht hk₁ hk₂, h1_eq, h2_eq]; simp

end DifferentialCompatibility

/-! ### Concrete Counterexamples to Printed Section 5 Discrepancies -/

section Section5ErrataCounterexamples

/-- Counterexample to printed Eq. `(5.1)` (line 312), which writes `a_±(k)` instead of
`log a_±(k)` on the left-hand side: at `b ≡ 0`, the Cauchy integral vanishes (`= 0`), so
taking `a_+ = a_- = 0` violates unimodularity `a_+ a_- - b b̃ = 1`, whereas `log a_± = 0` yields
`a_± = exp 0 = 1` with `1 * 1 - 0 * b̃ = 1`. -/
theorem printed_eq5_1_missing_log_counterexample :
    (∫ μ in (-1 : ℝ)..1,
      (Complex.log (1 + 1 * 0) / (Complex.I - (μ : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I)) = 0 ∧
      (0 : ℂ) * 0 - 0 * 1 ≠ 1 ∧
      Complex.exp 0 * Complex.exp 0 - 0 * 1 = (1 : ℂ) ∧ Complex.exp 0 ≠ 0 :=
  ⟨by simp, by norm_num, by simp, Complex.exp_ne_zero 0⟩

/-- Counterexample to the printed sign `x = -i (log a)'(k^*(x))` in Eq. `(5.5)`
(`\label{teq1GeneralEq}`, line 332): for `logA z = i z^2 / 2` and `k^*(x) = x`, printed Eq. `(5.5)`
holds identically on `ℝ`, yet `Φ'(1) = 3 ≠ 1 = k^*(1)`, contradicting `Φ'(x) = k^*(x)` (which holds
under `x = +i (log a)'` in `t1_legendre_deriv`). -/
theorem printed_eq5_4_sign_counterexample :
    let logA : ℂ → ℂ := fun z ↦ Complex.I * z ^ 2 / 2
    let kStar : ℝ → ℂ := fun x ↦ (x : ℂ)
    (∀ x : ℝ, (x : ℂ) = -Complex.I * deriv logA (kStar x)) ∧
      HasDerivAt (saddleLegendrePhase logA kStar) (3 : ℂ) 1 ∧
      deriv (saddleLegendrePhase logA kStar) 1 ≠ kStar 1 := by
  intro logA kStar
  have hlog : ∀ z : ℂ, HasDerivAt logA (Complex.I * z) z := fun z ↦
    (((hasDerivAt_id z).pow 2).const_mul Complex.I |>.div_const (2 : ℂ)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring)
  have hphase : saddleLegendrePhase logA kStar = fun x : ℝ ↦ (3 / 2 : ℂ) * (x : ℂ) ^ 2 := by
    ext x; rw [saddleLegendrePhase_def]; dsimp [logA, kStar]
    linear_combination -(1 / 2 : ℂ) * (x : ℂ) ^ 2 * Complex.I_sq
  have hd : HasDerivAt (saddleLegendrePhase logA kStar) (3 : ℂ) 1 := by
    rw [hphase]; exact (((hasDerivAt_ofReal_ℂ 1).pow 2).const_mul (3 / 2 : ℂ)).congr_deriv
      (by norm_num)
  refine ⟨fun x ↦ ?_, hd, by rw [hd.deriv]; dsimp [kStar]; norm_num⟩
  rw [(hlog (kStar x)).deriv]; dsimp [kStar]; linear_combination (x : ℂ) * Complex.I_sq

/-- Counterexample to the printed `-log(a_-(k))` sign in Eq. `(5.11)` (line 376): at
`Λ = 1, a_- = 2, a_+ = 1, k = 0, x = 0, g_+ = g_- = 0`, the `(1,2)` entry of `conjugateRHJump`
(Eqs. `5.7` & `5.9`) equals `1 / 2`, whereas printed Eq. `(5.11)` gives
`exp(-i h_printed) = 2 ≠ 1 / 2` (while the corrected `+log a_-` sign gives `1 / 2`). -/
theorem printed_eq5_9_sign_counterexample :
    let G := Matrix.matrixTwo 1 (1 * Complex.exp (-Complex.I * 0 * 0) / 2)
      (-(Complex.exp (Complex.I * 0 * 0) * 2 / 1) * (1 - 1 / (1 * 2))) (1 / (1 * 2))
    let ihPrinted : ℂ := Complex.I * 0 * 0 - Complex.log 2 - 0 - 0 - Complex.log 1
    let ihCorrected : ℂ := Complex.I * 0 * 0 + Complex.log 2 - 0 - 0 - Complex.log 1
    (conjugateRHJump 0 0 G) 0 1 = 1 / 2 ∧ Complex.exp (-ihPrinted) = 2 ∧
      (conjugateRHJump 0 0 G) 0 1 ≠ Complex.exp (-ihPrinted) ∧
      (conjugateRHJump 0 0 G) 0 1 = Complex.exp (-ihCorrected) := by
  intro G ihPrinted ihCorrected
  have h12 : (conjugateRHJump 0 0 G) 0 1 = 1 / 2 := by
    rw [conjugateRHJump_entries, Matrix.matrixTwo_zero_one]; simp
  have hpr : Complex.exp (-ihPrinted) = 2 := by
    dsimp [ihPrinted]; simp [Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)]
  have hcor : Complex.exp (-ihCorrected) = 1 / 2 := by
    dsimp [ihCorrected]; simp [Complex.exp_neg, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)]
  exact ⟨h12, hpr, by rw [h12, hpr]; norm_num, by rw [h12, hcor]⟩

/-- Counterexample to the printed `+i σ` sign in Eq. `(5.27)` (`\label{GeneralSaddlePoint2}`,
line 480): for `s = 1, t = 2, σ = 1, x = 0, v = 0` and `cauchyTerm := fun _ ↦ -i` (satisfying
`int₁ = 0, int₂ = i`), `dwSingCoeff` vanishes at both branch points `±1` and corrected Eq. `(5.27)`
holds (`1^2 * (2 - 1) = -i * 1 * i`), whereas printed Eq. `(5.27)` (`+i * 1 * i = -1 ≠ 1`) fails
(just as `-i * 1 * 1 ≠ +i * 1 * 1` at `σ = 1, int₂ = 1`). -/
theorem printed_eq5_25_sign_counterexample :
    let cauchyTerm : ℂ → ℂ := fun _ ↦ -Complex.I
    dwSingCoeff 0 2 0 (1 ^ 2) 1 cauchyTerm (Complex.I * 0 / 2 + 1) = 0 ∧
      dwSingCoeff 0 2 0 (1 ^ 2) 1 cauchyTerm (Complex.I * 0 / 2 - 1) = 0 ∧
      (1 : ℂ) ^ 2 * (2 - 1) = -Complex.I * 1 * Complex.I ∧
      (1 : ℂ) ^ 2 * (2 - 1) ≠ Complex.I * 1 * Complex.I ∧
      (-Complex.I : ℂ) * 1 * 1 ≠ Complex.I * 1 * 1 :=
  ⟨by simp [dwSingCoeff]; ring, by simp [dwSingCoeff]; ring, by linear_combination Complex.I_sq,
   fun h ↦ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h + Complex.I_sq),
   fun h ↦ mul_ne_zero two_ne_zero Complex.I_ne_zero (by linear_combination -h)⟩

/-- Counterexample to the printed left-hand side `x + (i v / 2)(t - 1)` of Eq. `(5.31)`
(`\label{simplehodo}`, line 496): at `x = 1, v = 1, t = 2, s = 1, σ = 1, int₀ = 0`, the
corrected `ρ → 0` hodograph equation from Eq. `(5.26)` gives `x - v(t - 1) = 0 = σ * int₀`,
whereas the printed LHS of Eq. `(5.31)` evaluates to `x + (i v / 2)(t - 1) = 1 + i / 2 ≠ 0`. -/
theorem printed_eq5_29_typo_counterexample :
    (1 : ℂ) * ((1 : ℂ) - 1 * (2 - 1)) + 1 * 0 = 0 ∧
      (1 : ℂ) - 1 * (2 - 1) = 1 * 0 ∧
      (1 : ℂ) + (Complex.I * 1 / 2) * (2 - 1) ≠ 1 * 0 :=
  ⟨by norm_num, by norm_num, fun h ↦ by simpa using congrArg Complex.re h⟩

/-- Counterexample to the omitted contour factor `σ` in printed Eq. `(5.30)`
(`WhithamArxiv2.tex:490–491`, `1 = i ∂_x v ∫_S m(μ)/(μ - i v/2)^3 dμ/(2π i)`): for
`S = [(-1, 1)]`, `m μ = -2 π i`, `v y = 2 √(-2 / y - 1)`, and `σ = -1`, the `t = 1` hodograph
equation `y = σ * t1HodographIntegral m S (v y)` holds on a neighborhood of `x = -1`, so
`t1_hodograph_deriv_nonzero_forces_rho_zero` gives `1 = σ i v'(-1) t1RhoIntegral m S (v (-1))`,
whereas printed Eq. `(5.30)` evaluates to `i v'(-1) t1RhoIntegral m S (v (-1)) = -1 ≠ 1`. -/
theorem printed_eq5_30_missing_sigma_counterexample :
    let S : List (ℝ × ℝ) := [(-1, 1)]
    let m : ℝ → ℂ := fun _ ↦ -2 * (Real.pi : ℂ) * Complex.I
    let v : ℝ → ℝ := fun y ↦ 2 * Real.sqrt (-2 / y - 1)
    (∀ᶠ y : ℝ in nhds (-1 : ℝ), (y : ℂ) = (-1 : ℂ) * t1HodographIntegral m S (v y)) ∧
      (1 : ℂ) = (-1 : ℂ) * Complex.I * ((deriv v (-1) : ℝ) : ℂ) * t1RhoIntegral m S (v (-1)) ∧
      t1RhoIntegral m S (v (-1)) ≠ 0 ∧
      Complex.I * ((deriv v (-1) : ℝ) : ℂ) * t1RhoIntegral m S (v (-1)) = -1 ∧
      Complex.I * ((deriv v (-1) : ℝ) : ℂ) * t1RhoIntegral m S (v (-1)) ≠ 1 := by
  intro S m v
  have hint_eq (w : ℝ) (hw : w ≠ 0) :
      t1HodographIntegral m S w = 2 / (1 + (w : ℂ) ^ 2 / 4) := by
    let F : ℝ → ℂ := fun μ ↦ ((μ : ℂ) - Complex.I * (w : ℂ) / 2)⁻¹
    let F' : ℝ → ℂ := fun μ ↦ -(((μ : ℂ) - Complex.I * (w : ℂ) / 2) ^ 2)⁻¹
    have hF : ∀ μ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (F' μ) μ := fun μ _ ↦
      (((hasDerivAt_ofReal_ℂ μ).sub_const _).inv
        (ofReal_sub_half_I_mul_ne_zero μ hw)).congr_deriv (by simp [F', div_eq_mul_inv])
    have hF'_cont : Continuous F' := ((Complex.continuous_ofReal.sub continuous_const).pow 2
      |>.inv₀ fun μ ↦ pow_ne_zero 2 (ofReal_sub_half_I_mul_ne_zero μ hw)).neg
    have hint : t1HodographIntegral m S w = F 1 - F (-1) := by
      rw [t1HodographIntegral_def]; dsimp [S]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        hF'_cont.continuousOn.intervalIntegrable]
      refine intervalIntegral.integral_congr fun μ _ ↦ ?_; dsimp [m, F']
      field_simp [Real.pi_ne_zero, pow_ne_zero 2 (ofReal_sub_half_I_mul_ne_zero μ hw)]
    have hden : (1 : ℂ) + (w : ℂ) ^ 2 / 4 ≠ 0 := fun h ↦ absurd (Complex.ofReal_eq_zero.mp
      (show ((1 + w ^ 2 / 4 : ℝ) : ℂ) = 0 by push_cast; exact h)) (by positivity)
    have h1 : (1 : ℂ) - Complex.I * (w : ℂ) / 2 ≠ 0 := by
      simpa using ofReal_sub_half_I_mul_ne_zero 1 hw
    have hm1 : (-1 : ℂ) - Complex.I * (w : ℂ) / 2 ≠ 0 := by
      simpa using ofReal_sub_half_I_mul_ne_zero (-1) hw
    rw [hint]; dsimp [F]; push_cast
    rw [inv_sub_inv h1 hm1, div_eq_div_iff (mul_ne_zero h1 hm1) hden]
    linear_combination -((w : ℂ) ^ 2 / 2) * Complex.I_sq
  have hhodo : ∀ᶠ y : ℝ in nhds (-1 : ℝ),
      (y : ℂ) = (-1 : ℂ) * t1HodographIntegral m S (v y) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 0)]
      with y hy
    have hpos : 0 < -2 / y - 1 := by rw [sub_pos, lt_div_iff_of_neg hy.2]; linarith [hy.1]
    have hvy_sq : 1 + (v y : ℂ) ^ 2 / 4 = (-2 : ℂ) / (y : ℂ) := by
      exact_mod_cast (show (1 : ℝ) + v y ^ 2 / 4 = -2 / y by
        dsimp [v]; rw [mul_pow, Real.sq_sqrt hpos.le]; ring)
    rw [hint_eq (v y) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne'), hvy_sq]
    field_simp [Complex.ofReal_ne_zero.mpr hy.2.ne]
  have hv_ne1 : v (-1) ≠ 0 := by
    dsimp [v]; rw [show (-2 : ℝ) / (-1 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]; norm_num
  have hinner : HasDerivAt (fun y : ℝ ↦ -2 / y - 1) (2 : ℝ) (-1) :=
    (((hasDerivAt_const (-1 : ℝ) (-2 : ℝ)).div (hasDerivAt_id (-1 : ℝ))
      (by norm_num)).sub_const 1).congr_deriv (by norm_num)
  have hv_deriv : HasDerivAt v (2 : ℝ) (-1) :=
    ((hinner.sqrt (by norm_num)).const_mul 2).congr_deriv
      (by norm_num [show (-2 : ℝ) / (-1 : ℝ) - 1 = 1 by norm_num])
  rcases t1_hodograph_deriv_nonzero_forces_rho_zero (ρ := (0 : ℂ))
      (fun _ _ ↦ continuousOn_const) hv_deriv.differentiableAt
      (fun _ _ μ _ ↦ ofReal_sub_half_I_mul_ne_zero μ hv_ne1) hhodo (Or.inl rfl) with
    ⟨heq, ht1_ne, _⟩
  have hpr : Complex.I * ((deriv v (-1) : ℝ) : ℂ) * t1RhoIntegral m S (v (-1)) = -1 := by
    dsimp [m]; linear_combination heq
  exact ⟨hhodo, heq, ht1_ne, hpr, fun h ↦ by rw [hpr] at h; norm_num at h⟩

/-- Counterexample to the printed extra `i` in Eq. `(5.33)` (`\label{Compatibility}`, line 509)
and the printed `(λ₂ - λ₁)^2 / 2` numerator in Eq. `(5.34)` (`\label{dOmegaxt}`, line 513):
the explicit Riemann invariants `lam₁, lam₂` solve `IsWhithamTwoWaveOn` on `(-1, 1) × ℝ`, pass
through `(λ₁, λ₂) = (0, 2)` at `(x, t) = (0, 0)`, satisfy the corrected compatibility
`∂_t dΩ_x = 2 i ∂_x dΩ_t` at `k = 3`, and fail both printed Eq. `(5.33)`
(`i ∂_t dΩ_x = 2 i ∂_x dΩ_t`) and printed Eq. `(5.34)` (matching line 520, Eq. `5.35`). -/
theorem printed_eq5_32_33_counterexample :
    let lam₁ : ℝ → ℝ → ℂ := fun x t ↦
      (2 / 3 : ℂ) * (((x : ℂ) + 1) / (1 - Complex.I * (t : ℂ)) - 1)
    let lam₂ : ℝ → ℝ → ℂ := fun _ _ ↦ 2
    let dOmegaTPrinted : ℂ → ℂ → ℂ → ℂ := fun l₁ l₂ k ↦
      (k * (k - (l₁ + l₂) / 2) - (l₂ - l₁) ^ 2 / 2) / spectralR2 l₁ l₂ k
    IsWhithamTwoWaveOn lam₁ lam₂ (Set.Ioo (-1 : ℝ) 1) Set.univ ∧
      lam₁ 0 0 = 0 ∧ lam₂ 0 0 = 2 ∧
      deriv (fun s ↦ dOmegaXCoeff (lam₁ 0 s) (lam₂ 0 s) 3) 0 =
        2 * Complex.I * deriv (fun y ↦ dOmegaTCoeff (lam₁ y 0) (lam₂ y 0) 3) 0 ∧
      Complex.I * deriv (fun s ↦ dOmegaXCoeff (lam₁ 0 s) (lam₂ 0 s) 3) 0 ≠
        2 * Complex.I * deriv (fun y ↦ dOmegaTCoeff (lam₁ y 0) (lam₂ y 0) 3) 0 ∧
      dOmegaTPrinted (lam₁ 0 0) (lam₂ 0 0) 3 ≠
        dOmegaTCoeff (lam₁ 0 0) (lam₂ 0 0) 3 ∧
      Complex.I * deriv (fun s ↦ dOmegaXCoeff (lam₁ 0 s) (lam₂ 0 s) 3) 0 ≠
        2 * Complex.I * deriv (fun y ↦ dOmegaTPrinted (lam₁ y 0) (lam₂ y 0) 3) 0 := by
  intro lam₁ lam₂ dOmegaTPrinted
  have hden_ne (t : ℝ) : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 :=
    fun h ↦ by simpa using congrArg Complex.re h
  have hx_der (x t : ℝ) :
      HasDerivAt (fun y ↦ lam₁ y t) ((2 / 3 : ℂ) / (1 - Complex.I * (t : ℂ))) x :=
    (((((hasDerivAt_ofReal_ℂ x).add_const 1).div_const
      (1 - Complex.I * (t : ℂ))).sub_const 1).const_mul (2 / 3 : ℂ)).congr_deriv (by ring)
  have ht_der (x t : ℝ) : HasDerivAt (fun s ↦ lam₁ x s)
      ((2 / 3 : ℂ) * (Complex.I * ((x : ℂ) + 1) / (1 - Complex.I * (t : ℂ)) ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.I * (s : ℂ)) (-Complex.I) t :=
      (((hasDerivAt_ofReal_ℂ t).const_mul Complex.I).const_sub 1).congr_deriv (by ring)
    exact (((((hden.inv (hden_ne t)).const_mul ((x : ℂ) + 1)).sub_const 1).const_mul
      (2 / 3 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [lam₁]; ring)).congr_deriv (by ring)
  have hwh : IsWhithamTwoWaveOn lam₁ lam₂ (Set.Ioo (-1 : ℝ) 1) Set.univ := by
    rw [isWhithamTwoWaveOn_def]
    refine fun x _ t _ ↦ ⟨(hx_der x t).differentiableAt, (ht_der x t).differentiableAt,
      differentiableAt_const _, differentiableAt_const _, ?_, by dsimp [lam₂]; simp⟩
    rw [(ht_der x t).deriv, (hx_der x t).deriv]; dsimp [lam₁, lam₂]; field_simp [hden_ne t]; ring
  have h00_1 : lam₁ 0 0 = 0 := by dsimp [lam₁]; simp
  have h00_2 : lam₂ 0 0 = 2 := rfl
  have hk₁ : (3 : ℂ) - lam₁ 0 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [h00_1]; norm_num))
  have hk₂ : (3 : ℂ) - lam₂ 0 0 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [h00_2]; norm_num))
  have hR_ne := spectralR2_ne_zero_of_slitPlane hk₁ hk₂
  have h9R_ne := mul_ne_zero (by norm_num : (9 : ℂ) ≠ 0) hR_ne
  have hdx_deriv : deriv (fun s ↦ dOmegaXCoeff (lam₁ 0 s) (lam₂ 0 s) 3) 0 =
      -Complex.I / (9 * spectralR2 (lam₁ 0 0) (lam₂ 0 0) 3) := by
    rw [(hasDerivAt_dOmegaXCoeff_time (ht_der 0 0) (hasDerivAt_const 0 (2 : ℂ)) hk₁ hk₂).deriv,
      h00_1, h00_2]; simp only [Complex.ofReal_zero]; field_simp [hR_ne]; ring
  have hcorr : deriv (fun s ↦ dOmegaXCoeff (lam₁ 0 s) (lam₂ 0 s) 3) 0 =
      2 * Complex.I * deriv (fun y ↦ dOmegaTCoeff (lam₁ y 0) (lam₂ y 0) 3) 0 :=
    ((dOmega_deriv_compatibility_iff_whithamTwoWave (fun x _ t _ ↦ (hx_der x t).differentiableAt)
      (fun x _ t _ ↦ (ht_der x t).differentiableAt) (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ _ ↦ differentiableAt_const _) fun x hx t _ heq ↦ by
        have hre := congrArg Complex.re (show (x : ℂ) + 1 = 4 * (1 - Complex.I * (t : ℂ)) by
          dsimp [lam₁, lam₂] at heq; field_simp [hden_ne t] at heq; linear_combination heq)
        simp at hre; linarith [hx.2]).mpr hwh) 0 (by simp) 0 (Set.mem_univ 0) 3 hk₁ hk₂
  have hpr_deriv : HasDerivAt (fun y ↦ dOmegaTPrinted (lam₁ y 0) (lam₂ y 0) 3)
      (7 / (9 * spectralR2 (lam₁ 0 0) (lam₂ 0 0) 3)) 0 := by
    have h1 : HasDerivAt (fun y ↦ lam₁ y 0) (2 / 3 : ℂ) 0 := (hx_der 0 0).congr_deriv (by simp)
    refine ((((((h1.add (hasDerivAt_const 0 (2 : ℂ))).div_const 2).const_sub 3).const_mul 3).sub
      ((((hasDerivAt_const 0 (2 : ℂ)).sub h1).pow 2).div_const 2)).div
      (hasDerivAt_spectralR2_1d h1 (hasDerivAt_const 0 (2 : ℂ)) hk₁ hk₂) hR_ne).congr_deriv ?_
    dsimp; have hR_sq := spectralR2_sq_of_slitPlane hk₁ hk₂; simp only [pow_one, h00_1, h00_2] at *
    field_simp [show spectralR2 0 2 3 ≠ 0 by simpa [h00_1, h00_2] using hR_ne]; rw [hR_sq]; ring
  refine ⟨hwh, h00_1, h00_2, hcorr, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hcorr, hdx_deriv] at h
    have h1 := (div_eq_zero_iff.mp (by linear_combination h : (Complex.I * (-Complex.I) -
      (-Complex.I)) / (9 * spectralR2 (lam₁ 0 0) (lam₂ 0 0) 3) = 0)).resolve_right h9R_ne
    simpa using congrArg Complex.im (by linear_combination h1 + Complex.I_sq : (1 : ℂ) = -Complex.I)
  · rw [h00_1, h00_2] at h; dsimp [dOmegaTPrinted, dOmegaTCoeff] at h; norm_num at h
    have hne : spectralR2 0 2 3 ≠ 0 := by simpa [h00_1, h00_2] using hR_ne
    have h1 := congrArg (· * spectralR2 0 2 3) h
    rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at h1; norm_num at h1
  · rw [hdx_deriv, hpr_deriv.deriv] at h
    have h1 := (div_eq_zero_iff.mp (by linear_combination h : (Complex.I * (-Complex.I) -
      14 * Complex.I) / (9 * spectralR2 (lam₁ 0 0) (lam₂ 0 0) 3) = 0)).resolve_right h9R_ne
    have hre := congrArg Complex.re
      (by linear_combination h1 + Complex.I_sq : (1 : ℂ) = 14 * Complex.I); simp at hre

end Section5ErrataCounterexamples

end Papers.arxiv_2307_09030
