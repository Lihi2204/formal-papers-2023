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

public import Papers.arxiv_2302_09580.Defs

/-!
# Linear-Dispersion LDHO and Ornstein–Uhlenbeck Spatiotemporal Kernel Definitions

Definitions and evaluation APIs for spatiotemporal linear damped harmonic oscillator (LDHO)
covariance kernels with linear wavenumber dispersion `B(k) = 1 + ξ k` and exponential modal
variance decay `A(k) = exp(-ε k) (1 + ξ k)` across underdamped, overdamped, and critically damped
regimes, together with Ornstein–Uhlenbeck hybrid spectral covariance kernels under both quadratic
and linear dispersion laws.

## Main declarations

* `Papers.arxiv_2302_09580.linDispersionB`, `Papers.arxiv_2302_09580.linDispersionA`,
  `Papers.arxiv_2302_09580.ldhoLinSpectralRadial`.
* `Papers.arxiv_2302_09580.ldhoLinARe`, `Papers.arxiv_2302_09580.ldhoLinAIm`,
  `Papers.arxiv_2302_09580.ldhoLinPhi`, `Papers.arxiv_2302_09580.ldhoLinGamma`,
  `Papers.arxiv_2302_09580.ldhoLinG0`, `Papers.arxiv_2302_09580.ldhoLinGre`,
  `Papers.arxiv_2302_09580.ldhoLinGim`, `Papers.arxiv_2302_09580.ldhoLinUnder`,
  `Papers.arxiv_2302_09580.ldhoLinUnderPaper`.
* `Papers.arxiv_2302_09580.ldhoLinC0Star`, `Papers.arxiv_2302_09580.ldhoLinOver`,
  `Papers.arxiv_2302_09580.ldhoLinOverPaper`, `Papers.arxiv_2302_09580.ldhoLinCritC1`,
  `Papers.arxiv_2302_09580.ldhoLinCritC2`, `Papers.arxiv_2302_09580.ldhoLinCrit`,
  `Papers.arxiv_2302_09580.ldhoLinCritPaper`.
* `Papers.arxiv_2302_09580.ouTemporalKernel`, `Papers.arxiv_2302_09580.ouTemporalMode`,
  `Papers.arxiv_2302_09580.ouQuadKernel`, `Papers.arxiv_2302_09580.ouLinKernel`.

## Source correspondence

* `IEEE-IT-22-0886-Final_Eprint.tex` (`arXiv:2302.09580`):
  - Section VII.A & Supplement S3: `linDispersionB`,
    `linDispersionA`, `ldhoLinSpectralRadial`,
    `ldhoLinARe`, `ldhoLinAIm`, `ldhoLinGamma`, `ldhoLinPhi`, `ldhoLinG0`,
    `ldhoLinGre`, `ldhoLinGim`,
    `ldhoLinUnder`, `ldhoLinOver`, `ldhoLinCrit`.
  - Section VII.B & Supplement S4:
    `ouTemporalKernel`, `ouTemporalMode`, `ouQuadKernel`, `ouLinKernel`.

## Formalization Notes

Both the Fourier-exact expressions (`ldhoLinUnder`, `ldhoLinOver`, `ldhoLinCrit`) and the literal
printed formulas (`ldhoLinUnderPaper`, `ldhoLinOverPaper`, `ldhoLinCritPaper`) are defined here;
see `Papers/arxiv_2302_09580/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09580

open scoped Real

/-! ### 1. Linear-Dispersion LDHO Kernels -/

/-- Linear radial frequency dispersion function `B(k) = 1 + ξ k`. -/
def linDispersionB (ξ k : ℝ) : ℝ := 1 + ξ * k

@[simp] theorem linDispersionB_apply (ξ k : ℝ) : linDispersionB ξ k = 1 + ξ * k := by rfl

/-- Linear radial variance dispersion function `A(k) = exp(-ε k) (1 + ξ k)`. -/
def linDispersionA (ξ ε k : ℝ) : ℝ := Real.exp (-ε * k) * linDispersionB ξ k

@[simp]
theorem linDispersionA_apply (ξ ε k : ℝ) :
    linDispersionA ξ ε k = Real.exp (-ε * k) * (1 + ξ * k) := by rfl

/-- Radial LDHO space-time spectral density under linear dispersion `B(k) = 1 + ξ k`,
`A(k) = exp(-ε k) B(k)`. -/
def ldhoLinSpectralRadial (σ₀ ω₀ τc ξ ε k ω : ℝ) : ℝ :=
  σ₀ ^ 2 * (1 + ξ * k) * Real.exp (-ε * k) /
    (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * (1 + ξ * k) ^ 2) ^ 2 * (τc ^ 2 / (1 + ξ * k) ^ 2))

@[simp]
theorem ldhoLinSpectralRadial_apply (σ₀ ω₀ τc ξ ε k ω : ℝ) :
    ldhoLinSpectralRadial σ₀ ω₀ τc ξ ε k ω =
      σ₀ ^ 2 * (1 + ξ * k) * Real.exp (-ε * k) /
        (ω ^ 2 + (ω ^ 2 - ω₀ ^ 2 * (1 + ξ * k) ^ 2) ^ 2 * (τc ^ 2 / (1 + ξ * k) ^ 2)) := by rfl

/-- Real decay parameter `a_Re(τ) = ξ |τ| / (2 τ̃_c) + ε` in linear-dispersion LDHO kernels. -/
def ldhoLinARe (τc ξ ε τ : ℝ) : ℝ := ξ * |τ| / (2 * τc) + ε

theorem ldhoLinARe_def (τc ξ ε τ : ℝ) : ldhoLinARe τc ξ ε τ = ξ * |τ| / (2 * τc) + ε := by rfl

/-- Imaginary oscillation parameter `a_Im(τ) = ξ |τ| ω̃_d` in the linear-dispersion underdamped LDHO
kernel. -/
def ldhoLinAIm (ωd ξ τ : ℝ) : ℝ := ξ * |τ| * ωd

theorem ldhoLinAIm_def (ωd ξ τ : ℝ) : ldhoLinAIm ωd ξ τ = ξ * |τ| * ωd := by rfl

/-- Temporal phase `φ(τ) = arctan(a_Im / a_Re)` in the linear-dispersion underdamped LDHO
kernel. -/
def ldhoLinPhi (τc ωd ξ ε τ : ℝ) : ℝ :=
  Real.arctan (ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ)

theorem ldhoLinPhi_def (τc ωd ξ ε τ : ℝ) :
    ldhoLinPhi τc ωd ξ ε τ = Real.arctan (ldhoLinAIm ωd ξ τ / ldhoLinARe τc ξ ε τ) := by rfl

/-- Principal space-time phase `γ(r, τ) = arg((a_Re + i a_Im)² + r²) ∈ [0, π)` satisfying
`tan γ(r, τ) = 2 a_Im a_Re / (a_Re² - a_Im² + r²)`. -/
def ldhoLinGamma (τc ωd ξ ε r τ : ℝ) : ℝ :=
  Complex.arg (((ldhoLinARe τc ξ ε τ : ℂ) + Complex.I * (ldhoLinAIm ωd ξ τ : ℂ)) ^ 2 + (r : ℂ) ^ 2)

theorem ldhoLinGamma_def (τc ωd ξ ε r τ : ℝ) :
    ldhoLinGamma τc ωd ξ ε r τ =
      Complex.arg
        (((ldhoLinARe τc ξ ε τ : ℂ) + Complex.I * (ldhoLinAIm ωd ξ τ : ℂ)) ^ 2 + (r : ℂ) ^ 2) :=
  by rfl

/-- Non-oscillatory envelope `g₀(r, τ)` for the linear-dispersion underdamped LDHO kernel. -/
def ldhoLinG0 (d : ℕ) (τc ωd ξ ε r τ : ℝ) : ℝ :=
  let aRe := ldhoLinARe τc ξ ε τ
  let aIm := ldhoLinAIm ωd ξ τ
  (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
    √(aRe ^ 2 + aIm ^ 2) /
    ((aRe ^ 2 + aIm ^ 2 + r ^ 2) ^ 2 - 4 * aIm ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4)

theorem ldhoLinG0_def (d : ℕ) (τc ωd ξ ε r τ : ℝ) :
    ldhoLinG0 d τc ωd ξ ε r τ =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        √(ldhoLinARe τc ξ ε τ ^ 2 + ldhoLinAIm ωd ξ τ ^ 2) /
        ((ldhoLinARe τc ξ ε τ ^ 2 + ldhoLinAIm ωd ξ τ ^ 2 + r ^ 2) ^ 2 -
          4 * ldhoLinAIm ωd ξ τ ^ 2 * r ^ 2) ^ (((d : ℝ) + 1) / 4) := by rfl

/-- Real auxiliary factor `g_re(r, τ)` for the linear-dispersion underdamped LDHO kernel. -/
def ldhoLinGre (d : ℕ) (τc ωd ξ ε r τ : ℝ) : ℝ :=
  ldhoLinG0 d τc ωd ξ ε r τ *
    Real.cos (((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ)

theorem ldhoLinGre_def (d : ℕ) (τc ωd ξ ε r τ : ℝ) :
    ldhoLinGre d τc ωd ξ ε r τ =
      ldhoLinG0 d τc ωd ξ ε r τ *
        Real.cos (((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ) := by
  rfl

/-- Imaginary auxiliary factor `g_im(r, τ)` for the linear-dispersion underdamped LDHO kernel. -/
def ldhoLinGim (d : ℕ) (τc ωd ξ ε r τ : ℝ) : ℝ :=
  ldhoLinG0 d τc ωd ξ ε r τ *
    Real.sin (((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ)

theorem ldhoLinGim_def (d : ℕ) (τc ωd ξ ε r τ : ℝ) :
    ldhoLinGim d τc ωd ξ ε r τ =
      ldhoLinG0 d τc ωd ξ ε r τ *
        Real.sin (((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ) := by
  rfl

/-- Exact linear-dispersion underdamped LDHO spatiotemporal covariance kernel (`ω̃₀ τ̃_c > 1 / 2`),
agreeing identically with the `(g_re, g_im)` decomposition and using `ω̃_d |τ|` in the combined
trigonometric phase. -/
def ldhoLinUnder (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) : ℝ :=
  let ψ := ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ
  c₀ * Real.exp (-|τ| / (2 * τc)) * ldhoLinG0 d τc ωd ξ ε r τ *
    (Real.cos ψ + Real.sin ψ / (2 * ωd * τc))

theorem ldhoLinUnder_def (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) :
    ldhoLinUnder d c₀ τc ωd ξ ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) * ldhoLinG0 d τc ωd ξ ε r τ *
        (Real.cos (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) +
          Real.sin (ωd * |τ| + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) / (2 * ωd * τc)) := by rfl

/-- Literal printed combined-phase expression for the linear-dispersion underdamped LDHO kernel
(using signed `ω̃_d τ` instead of `ω̃_d |τ|`). -/
def ldhoLinUnderPaper (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) : ℝ :=
  let ψ := ωd * τ + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 - ldhoLinPhi τc ωd ξ ε τ
  c₀ * Real.exp (-|τ| / (2 * τc)) * ldhoLinG0 d τc ωd ξ ε r τ *
    (Real.cos ψ + Real.sin ψ / (2 * ωd * τc))

theorem ldhoLinUnderPaper_def (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) :
    ldhoLinUnderPaper d c₀ τc ωd ξ ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) * ldhoLinG0 d τc ωd ξ ε r τ *
        (Real.cos (ωd * τ + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) +
          Real.sin (ωd * τ + ((d : ℝ) + 1) * ldhoLinGamma τc ωd ξ ε r τ / 2 -
            ldhoLinPhi τc ωd ξ ε τ) / (2 * ωd * τc)) := by rfl

/-- Overdamped prefactor `c₀* = c₀ Γ((d+1)/2) / (4 ω̃_d τ̃_c π^{(d+1)/2})` in linear-dispersion
LDHO kernels. -/
def ldhoLinC0Star (d : ℕ) (c₀ τc ωd : ℝ) : ℝ :=
  c₀ * Real.Gamma (((d : ℝ) + 1) / 2) / (4 * ωd * τc * Real.pi ^ (((d : ℝ) + 1) / 2))

@[simp]
theorem ldhoLinC0Star_apply (d : ℕ) (c₀ τc ωd : ℝ) :
    ldhoLinC0Star d c₀ τc ωd =
      c₀ * Real.Gamma (((d : ℝ) + 1) / 2) / (4 * ωd * τc * Real.pi ^ (((d : ℝ) + 1) / 2)) := by
  rfl

/-- Exact linear-dispersion overdamped LDHO spatiotemporal covariance kernel (`ω̃₀ τ̃_c < 1 / 2`)
retaining the Poisson numerator factors `a_s` and `a_f`. -/
def ldhoLinOver (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) : ℝ :=
  let βs := ldhoBetaSlow τc ωd
  let βf := ldhoBetaFast τc ωd
  let as := ξ * βs * |τ| / (2 * τc) + ε
  let af := ξ * βf * |τ| / (2 * τc) + ε
  ldhoLinC0Star d c₀ τc ωd * βf * as * Real.exp (-βs * |τ| / (2 * τc)) /
      (as ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) -
    ldhoLinC0Star d c₀ τc ωd * βs * af * Real.exp (-βf * |τ| / (2 * τc)) /
      (af ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2)

theorem ldhoLinOver_def (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) :
    ldhoLinOver d c₀ τc ωd ξ ε r τ =
      ldhoLinC0Star d c₀ τc ωd * ldhoBetaFast τc ωd *
          (ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε) *
          Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
          ((ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) -
        ldhoLinC0Star d c₀ τc ωd * ldhoBetaSlow τc ωd *
          (ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε) *
          Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) /
          ((ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  rfl

/-- Literal printed expression for the linear-dispersion overdamped LDHO kernel (omitting `a_s` and
`a_f` in the Poisson numerators). -/
def ldhoLinOverPaper (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) : ℝ :=
  let βs := ldhoBetaSlow τc ωd
  let βf := ldhoBetaFast τc ωd
  ldhoLinC0Star d c₀ τc ωd * βf * Real.exp (-βs * |τ| / (2 * τc)) /
      ((ξ * βs * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) -
    ldhoLinC0Star d c₀ τc ωd * βs * Real.exp (-βf * |τ| / (2 * τc)) /
      ((ξ * βf * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2)

theorem ldhoLinOverPaper_def (d : ℕ) (c₀ τc ωd ξ ε r τ : ℝ) :
    ldhoLinOverPaper d c₀ τc ωd ξ ε r τ =
      ldhoLinC0Star d c₀ τc ωd * ldhoBetaFast τc ωd *
          Real.exp (-ldhoBetaSlow τc ωd * |τ| / (2 * τc)) /
          ((ξ * ldhoBetaSlow τc ωd * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) -
        ldhoLinC0Star d c₀ τc ωd * ldhoBetaSlow τc ωd *
          Real.exp (-ldhoBetaFast τc ωd * |τ| / (2 * τc)) /
          ((ξ * ldhoBetaFast τc ωd * |τ| / (2 * τc) + ε) ^ 2 + r ^ 2) ^ (((d : ℝ) + 1) / 2) := by
  rfl

/-- First radial Poisson component `C₁(r, τ) = IFT_k[exp(-a_Re ‖k‖)]` for the critically damped
linear-dispersion LDHO kernel. -/
def ldhoLinCritC1 (d : ℕ) (τc ξ ε r τ : ℝ) : ℝ :=
  let aRe := ldhoLinARe τc ξ ε τ
  (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
    aRe / (r ^ 2 + aRe ^ 2) ^ (((d : ℝ) + 1) / 2)

theorem ldhoLinCritC1_def (d : ℕ) (τc ξ ε r τ : ℝ) :
    ldhoLinCritC1 d τc ξ ε r τ =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ldhoLinARe τc ξ ε τ / (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 1) / 2) := by rfl

/-- Second radial Poisson component `C₂(r, τ) = IFT_k[‖k‖ exp(-a_Re ‖k‖)]` for the critically
damped linear-dispersion LDHO kernel. -/
def ldhoLinCritC2 (d : ℕ) (τc ξ ε r τ : ℝ) : ℝ :=
  let aRe := ldhoLinARe τc ξ ε τ
  (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
    ((d : ℝ) * aRe ^ 2 - r ^ 2) / (r ^ 2 + aRe ^ 2) ^ (((d : ℝ) + 3) / 2)

theorem ldhoLinCritC2_def (d : ℕ) (τc ξ ε r τ : ℝ) :
    ldhoLinCritC2 d τc ξ ε r τ =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ((d : ℝ) * ldhoLinARe τc ξ ε τ ^ 2 - r ^ 2) /
        (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2) := by rfl

/-- Exact linear-dispersion critically damped LDHO spatiotemporal covariance kernel
(`ω̃₀ τ̃_c = 1 / 2`). -/
def ldhoLinCrit (d : ℕ) (c₀ τc ξ ε r τ : ℝ) : ℝ :=
  c₀ * Real.exp (-|τ| / (2 * τc)) *
    ((1 + |τ| / (2 * τc)) * ldhoLinCritC1 d τc ξ ε r τ +
      (ξ * |τ| / (2 * τc)) * ldhoLinCritC2 d τc ξ ε r τ)

theorem ldhoLinCrit_def (d : ℕ) (c₀ τc ξ ε r τ : ℝ) :
    ldhoLinCrit d c₀ τc ξ ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        ((1 + |τ| / (2 * τc)) * ldhoLinCritC1 d τc ξ ε r τ +
          (ξ * |τ| / (2 * τc)) * ldhoLinCritC2 d τc ξ ε r τ) := by rfl

/-- Literal printed expression for the critically damped linear-dispersion LDHO kernel (computed
from the `a_Re`-omitted `C₁` expression). -/
def ldhoLinCritPaper (d : ℕ) (c₀ τc ξ ε r τ : ℝ) : ℝ :=
  let aRe := ldhoLinARe τc ξ ε τ
  let pref := Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)
  c₀ * Real.exp (-|τ| / (2 * τc)) *
    ((1 + |τ| / (2 * τc)) * (pref / (r ^ 2 + aRe ^ 2) ^ (((d : ℝ) + 1) / 2)) +
      (ξ * |τ| / (2 * τc)) *
        (((d : ℝ) + 1) * pref * aRe / (r ^ 2 + aRe ^ 2) ^ (((d : ℝ) + 3) / 2)))

theorem ldhoLinCritPaper_def (d : ℕ) (c₀ τc ξ ε r τ : ℝ) :
    ldhoLinCritPaper d c₀ τc ξ ε r τ =
      c₀ * Real.exp (-|τ| / (2 * τc)) *
        ((1 + |τ| / (2 * τc)) *
            ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) /
              (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 1) / 2)) +
          (ξ * |τ| / (2 * τc)) *
            (((d : ℝ) + 1) *
              (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
              ldhoLinARe τc ξ ε τ /
              (r ^ 2 + ldhoLinARe τc ξ ε τ ^ 2) ^ (((d : ℝ) + 3) / 2))) := by rfl

/-! ### 2. Ornstein–Uhlenbeck Hybrid Spectral Kernels -/

/-- Temporal Ornstein–Uhlenbeck covariance kernel `C(τ) = σ² exp(-|τ| / τ_c)`. -/
def ouTemporalKernel (σ τc τ : ℝ) : ℝ := σ ^ 2 * Real.exp (-|τ| / τc)

@[simp]
theorem ouTemporalKernel_apply (σ τc τ : ℝ) :
    ouTemporalKernel σ τc τ = σ ^ 2 * Real.exp (-|τ| / τc) := by rfl

/-- Radial temporal Fourier modes `C̃_{-ω}(k, τ) = σ₀² A(k) exp(-|τ| B(k) / τ̃_c)` of the
Ornstein–Uhlenbeck hybrid spectral model. -/
def ouTemporalMode (σ₀ τc : ℝ) (A B : ℝ → ℝ) (k τ : ℝ) : ℝ :=
  σ₀ ^ 2 * A k * Real.exp (-|τ| * B k / τc)

@[simp]
theorem ouTemporalMode_apply (σ₀ τc : ℝ) (A B : ℝ → ℝ) (k τ : ℝ) :
    ouTemporalMode σ₀ τc A B k τ = σ₀ ^ 2 * A k * Real.exp (-|τ| * B k / τc) := by rfl

/-- Spatiotemporal Ornstein–Uhlenbeck covariance kernel with quadratic dispersion
`A(k) = exp(-β k²)`, `B(k) = a + b k²`. -/
def ouQuadKernel (d : ℕ) (σ₀ τc a b β r τ : ℝ) : ℝ :=
  (σ₀ ^ 2 * Real.exp (-a * |τ| / τc) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
    (Real.exp (-r ^ 2 / (4 * (β + b * |τ| / τc))) /
      (2 * b * |τ| / τc + 2 * β) ^ ((d : ℝ) / 2))

theorem ouQuadKernel_def (d : ℕ) (σ₀ τc a b β r τ : ℝ) :
    ouQuadKernel d σ₀ τc a b β r τ =
      (σ₀ ^ 2 * Real.exp (-a * |τ| / τc) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
        (Real.exp (-r ^ 2 / (4 * (β + b * |τ| / τc))) /
          (2 * b * |τ| / τc + 2 * β) ^ ((d : ℝ) / 2)) := by rfl

/-- Spatiotemporal Ornstein–Uhlenbeck covariance kernel with linear dispersion
`A(k) = exp(-β k)`, `B(k) = a + ξ k`. -/
def ouLinKernel (d : ℕ) (σ₀ τc a ξ β r τ : ℝ) : ℝ :=
  (σ₀ ^ 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
    ((β * τc + ξ * |τ|) * Real.exp (-a * |τ| / τc) /
      (τc * (r ^ 2 + (β + ξ * |τ| / τc) ^ 2) ^ (((d : ℝ) + 1) / 2)))

theorem ouLinKernel_def (d : ℕ) (σ₀ τc a ξ β r τ : ℝ) :
    ouLinKernel d σ₀ τc a ξ β r τ =
      (σ₀ ^ 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2)) *
        ((β * τc + ξ * |τ|) * Real.exp (-a * |τ| / τc) /
          (τc * (r ^ 2 + (β + ξ * |τ| / τc) ^ 2) ^ (((d : ℝ) + 1) / 2))) := by rfl

end Papers.arxiv_2302_09580

end
