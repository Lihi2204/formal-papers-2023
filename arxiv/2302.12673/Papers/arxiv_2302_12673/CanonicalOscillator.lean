module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Nagiyev, A. M. Jafarova, E. I.
   Jafarov, "The Wigner function of a semiconfined harmonic oscillator model with a
   position-dependent effective mass", arXiv:2302.12673, https://arxiv.org/abs/2302.12673v5, DOI:
   https://doi.org/10.1063/5.0160514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PolynomialDiffOp
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Papers.arxiv_2302_12673.WignerGaussian

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HermitePairIntegral
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-!
# Canonical Quantum Harmonic Oscillator in Phase Space

This module formalizes the one-dimensional nonrelativistic canonical quantum harmonic oscillator
with and without an external homogeneous field `V_ext(x) = g x` from Section 2 and Section 4 of
S. M. Nagiyev, A. M. Jafarova, and E. I. Jafarov, *The Wigner function of a semiconfined harmonic
oscillator model with a position-dependent effective mass*, J. Math. Phys. **65** (2024),
`arXiv:2302.12673v5`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.oscillatorScale`, `fieldShift`, `canonicalGroundNorm`,
  `canonicalNorm`, `canonicalEnergy`, `canonicalPhaseEnergy`, `canonicalPhaseEnergy_eq_shifted`,
  `canonicalPhaseEnergy_nonneg`: scale `λ₀`, shift `x₀`, normalizations, and phase-space energy.
* `Papers.arxiv_2302_12673.canonicalWavefun`, `canonicalWavefun_zero_field`,
  `canonicalWavefun_eq_harmonicOscillatorEigenfun`, `canonicalWavefun_schrodinger_ode`,
  `integral_canonicalWavefun_mul`, `integral_canonicalWavefun_sq`, `canonicalSchwartz`,
  `canonicalSchwartz_apply`, `memLp_canonicalWavefun`: stationary wavefunctions, Schrödinger ODE,
  `L²(ℝ)` orthonormality, and Schwartz packaging.
* `Papers.arxiv_2302_12673.integral_re_wignerFunction_canonicalWavefun_p`,
  `integral_integral_re_wignerFunction_canonicalWavefun`: configuration marginal and unit integral.
* `Papers.arxiv_2302_12673.wignerFunction_canonicalWavefun`,
  `wignerFunction_canonicalWavefun_zero_field`, `wignerFunction_canonicalGroundState`,
  `wignerFunction_canonicalGroundState_re_pos`, `wignerFunction_canonicalGroundState_zero_field`,
  `wignerFunction_canonicalGroundState_zero_field_re_pos`: Laguerre Wigner formulas and ground
  states.
* `Papers.arxiv_2302_12673.canonicalDiffPolyPlus`, `canonicalDiffPolyMinus`,
  `contDiff_wignerFunction_canonicalGroundState_p`,
  `wignerFunction_canonicalWavefun_eq_evalDiffOp`: differential-operator identity and witnesses.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Section 2 lines 95–139 and Section 4 line 458):
  * Line 105 — `oscillatorScale` through `canonicalPhaseEnergy_nonneg`.
  * `\label{wf-gh}` (line 98), `\label{wf-h}` (line 127) — `canonicalWavefun` through
    `integral_integral_re_wignerFunction_canonicalWavefun`.
  * `\label{wif-gh}` (line 111), `\label{wif-h}` (line 120), `\label{wif0-gh}` (line 134),
    `\label{wif0-h}` (line 136) — `wignerFunction_canonicalWavefun` through
    `wignerFunction_canonicalGroundState_zero_field_re_pos`.
  * `\label{wfn-fd}` (line 458) — `canonicalDiffPolyPlus` through
    `wignerFunction_canonicalWavefun_eq_evalDiffOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory PaperLib.Polynomial Polynomial
open scoped FourierTransform Nat RealInnerProductSpace SchwartzMap

/-! ### 1. Physical Parameters and Normalization -/

/-- Characteristic inverse-length scale `λ₀ = √(m₀ ω / ħ)` of the canonical harmonic oscillator. -/
def oscillatorScale (m₀ ω ħ : ℝ) : ℝ := Real.sqrt (m₀ * ω / ħ)

/-- Unfolding formula for `oscillatorScale`. -/
theorem oscillatorScale_def (m₀ ω ħ : ℝ) :
    oscillatorScale m₀ ω ħ = Real.sqrt (m₀ * ω / ħ) := by rfl

/-- Positivity of `oscillatorScale m₀ ω ħ` when `0 < m₀`, `0 < ω`, and `0 < ħ`. -/
theorem oscillatorScale_pos {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) :
    0 < oscillatorScale m₀ ω ħ := by
  rw [oscillatorScale_def]; exact Real.sqrt_pos.2 (div_pos (mul_pos hm₀ hω) hħ)

/-- Square of the characteristic scale: `(oscillatorScale m₀ ω ħ) ^ 2 = m₀ * ω / ħ`. -/
theorem sq_oscillatorScale {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) :
    oscillatorScale m₀ ω ħ ^ 2 = m₀ * ω / ħ := by
  rw [oscillatorScale_def]; exact Real.sq_sqrt (div_pos (mul_pos hm₀ hω) hħ).le

/-- Equilibrium position shift `x₀ = g / (m₀ ω²)` induced by `V_ext(x) = g x`. -/
def fieldShift (m₀ ω g : ℝ) : ℝ := g / (m₀ * ω ^ 2)

/-- Unfolding formula for `fieldShift`. -/
theorem fieldShift_def (m₀ ω g : ℝ) : fieldShift m₀ ω g = g / (m₀ * ω ^ 2) := by rfl

/-- Zero external field yields zero equilibrium shift. -/
@[simp]
theorem fieldShift_zero (m₀ ω : ℝ) : fieldShift m₀ ω 0 = 0 := by rw [fieldShift_def, zero_div]

/-- Ground-state normalization constant `C_{N0} = (λ₀² / π)^{1/4}`. -/
def canonicalGroundNorm (m₀ ω ħ : ℝ) : ℝ := (oscillatorScale m₀ ω ħ ^ 2 / Real.pi) ^ (1 / 4 : ℝ)

/-- Unfolding formula for `canonicalGroundNorm`. -/
theorem canonicalGroundNorm_def (m₀ ω ħ : ℝ) :
    canonicalGroundNorm m₀ ω ħ = (oscillatorScale m₀ ω ħ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) := by rfl

/-- Positivity of `canonicalGroundNorm m₀ ω ħ` when `0 < m₀`, `0 < ω`, and `0 < ħ`. -/
theorem canonicalGroundNorm_pos {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) :
    0 < canonicalGroundNorm m₀ ω ħ := by
  rw [canonicalGroundNorm_def]
  exact Real.rpow_pos_of_pos
    (div_pos (sq_pos_of_pos (oscillatorScale_pos hm₀ hω hħ)) Real.pi_pos) _

/-- `n`-th stationary-state normalization constant `C_{Nn} = C_{N0} / √(2ⁿ n!)`. -/
def canonicalNorm (m₀ ω ħ : ℝ) (n : ℕ) : ℝ :=
  canonicalGroundNorm m₀ ω ħ / Real.sqrt (2 ^ n * (n.factorial : ℝ))

/-- Unfolding formula for `canonicalNorm`. -/
theorem canonicalNorm_def (m₀ ω ħ : ℝ) (n : ℕ) :
    canonicalNorm m₀ ω ħ n =
      canonicalGroundNorm m₀ ω ħ / Real.sqrt (2 ^ n * (n.factorial : ℝ)) := by rfl

/-- Positivity of `canonicalNorm m₀ ω ħ n` when `0 < m₀`, `0 < ω`, and `0 < ħ`. -/
theorem canonicalNorm_pos {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) (n : ℕ) :
    0 < canonicalNorm m₀ ω ħ n := by
  rw [canonicalNorm_def]
  exact div_pos (canonicalGroundNorm_pos hm₀ hω hħ) (Real.sqrt_pos.2 (by positivity))

/-- Energy eigenvalue `Eₙ = ħ ω (n + 1/2) - g² / (2 m₀ ω²)` under `V_ext(x) = g x`. -/
def canonicalEnergy (m₀ ω ħ g : ℝ) (n : ℕ) : ℝ :=
  ħ * ω * ((n : ℝ) + 1 / 2) - g ^ 2 / (2 * m₀ * ω ^ 2)

/-- Unfolding formula for `canonicalEnergy`. -/
theorem canonicalEnergy_def (m₀ ω ħ g : ℝ) (n : ℕ) :
    canonicalEnergy m₀ ω ħ g n = ħ * ω * ((n : ℝ) + 1 / 2) - g ^ 2 / (2 * m₀ * ω ^ 2) := by rfl

/-- Shifted classical phase-space energy `p² / (2 m₀) + (m₀ ω² / 2) x² + g x + g² / (2 m₀ ω²)`. -/
def canonicalPhaseEnergy (m₀ ω g p x : ℝ) : ℝ :=
  p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2 + g * x + g ^ 2 / (2 * m₀ * ω ^ 2)

/-- Unfolding formula for `canonicalPhaseEnergy`. -/
theorem canonicalPhaseEnergy_def (m₀ ω g p x : ℝ) :
    canonicalPhaseEnergy m₀ ω g p x =
      p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2 + g * x + g ^ 2 / (2 * m₀ * ω ^ 2) := by rfl

/-- Completing the square expresses `canonicalPhaseEnergy` via `fieldShift` for `m₀, ω ≠ 0`. -/
theorem canonicalPhaseEnergy_eq_shifted {m₀ ω : ℝ} (hm₀ : m₀ ≠ 0) (hω : ω ≠ 0) (g p x : ℝ) :
    canonicalPhaseEnergy m₀ ω g p x =
      p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * (x + fieldShift m₀ ω g) ^ 2 := by
  rw [canonicalPhaseEnergy_def, fieldShift_def]; field_simp; ring

/-- Nonnegativity of `canonicalPhaseEnergy m₀ ω g p x` for `0 < m₀` and `0 < ω`. -/
theorem canonicalPhaseEnergy_nonneg {m₀ ω : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (g p x : ℝ) :
    0 ≤ canonicalPhaseEnergy m₀ ω g p x := by
  rw [canonicalPhaseEnergy_eq_shifted hm₀.ne' hω.ne']; positivity

/-! ### 2. Canonical Wavefunctions, Schrödinger Equation, and Orthonormality -/

/-- The `n`-th orthonormalized stationary wavefunction of the canonical harmonic oscillator under
`V_ext(x) = g x`: `ψ_{Nn}^g(x) = C_{Nn} exp(-(λ₀² / 2)(x + x₀)²) Hₙ(λ₀(x + x₀))`. -/
def canonicalWavefun (m₀ ω ħ g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  canonicalNorm m₀ ω ħ n *
    Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x + fieldShift m₀ ω g) ^ 2) *
    Polynomial.aeval (oscillatorScale m₀ ω ħ * (x + fieldShift m₀ ω g))
      (physicistsHermite n)

/-- Unfolding formula for `canonicalWavefun`. -/
theorem canonicalWavefun_def (m₀ ω ħ g : ℝ) (n : ℕ) (x : ℝ) :
    canonicalWavefun m₀ ω ħ g n x =
      canonicalNorm m₀ ω ħ n *
        Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x + fieldShift m₀ ω g) ^ 2) *
        Polynomial.aeval (oscillatorScale m₀ ω ħ * (x + fieldShift m₀ ω g))
          (physicistsHermite n) := by rfl

/-- Zero-field specialization (`g = 0`) of the canonical harmonic oscillator wavefunction. -/
theorem canonicalWavefun_zero_field (m₀ ω ħ : ℝ) (n : ℕ) (x : ℝ) :
    canonicalWavefun m₀ ω ħ 0 n x =
      1 / Real.sqrt (2 ^ n * (n.factorial : ℝ)) *
        (oscillatorScale m₀ ω ħ ^ 2 / Real.pi) ^ (1 / 4 : ℝ) *
        Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * x ^ 2) *
        Polynomial.aeval (oscillatorScale m₀ ω ħ * x) (physicistsHermite n) := by
  rw [canonicalWavefun_def, canonicalNorm_def, canonicalGroundNorm_def, fieldShift_zero, add_zero]
  ring

/-- Bridge between `canonicalWavefun` and `Real.harmonicOscillatorEigenfun` at stiffness
`κ = oscillatorScale m₀ ω ħ ^ 4`. -/
theorem canonicalWavefun_eq_harmonicOscillatorEigenfun {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g : ℝ) (n : ℕ) (x : ℝ) :
    canonicalWavefun m₀ ω ħ g n x =
      Real.harmonicOscillatorEigenfun (oscillatorScale m₀ ω ħ ^ 4) n (x + fieldShift m₀ ω g) := by
  set lam := oscillatorScale m₀ ω ħ; set κ := lam ^ 4
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  have hrpow (p : ℝ) : κ ^ p = lam ^ ((4 : ℝ) * p) := by
    rw [show κ = lam ^ (4 : ℕ) from rfl, ← Real.rpow_natCast lam 4, ← Real.rpow_mul hlam.le]; simp
  have hpi : (Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) = (Real.pi ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * (-1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le]
  have hfac : (2 ^ n * (n.factorial : ℝ)) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (2 ^ n * (n.factorial : ℝ)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity)]
  have hnorm : canonicalNorm m₀ ω ħ n =
      (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) * κ ^ (1 / 8 : ℝ) := by
    rw [canonicalNorm_def, canonicalGroundNorm_def, hrpow,
      show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num, Real.div_rpow (sq_nonneg lam) Real.pi_pos.le,
      ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), hpi, hfac, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [Real.harmonicOscillatorEigenfun_eq_physicistsHermite (pow_pos hlam 4), canonicalWavefun_def,
    ← hnorm, show κ ^ (1 / 4 : ℝ) = lam by rw [hrpow]; norm_num,
    show κ ^ (1 / 2 : ℝ) = lam ^ 2 by
      rw [hrpow, show (4 : ℝ) * (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    show -(lam ^ 2 * (x + fieldShift m₀ ω g) ^ 2 / 2) =
      -(lam ^ 2 / 2) * (x + fieldShift m₀ ω g) ^ 2 by ring, mul_assoc]

private theorem canonicalWavefun_eq_hermiteFunction {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g : ℝ) (n : ℕ) (x : ℝ) :
    canonicalWavefun m₀ ω ħ g n x =
      Real.sqrt (oscillatorScale m₀ ω ħ) *
        TauCeti.hermiteFunction n (oscillatorScale m₀ ω ħ * (x + fieldShift m₀ ω g)) := by
  set lam := oscillatorScale m₀ ω ħ; have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  rw [canonicalWavefun_eq_harmonicOscillatorEigenfun hm₀ hω hħ, Real.harmonicOscillatorEigenfun_def,
    show (lam ^ 4) ^ (1 / 8 : ℝ) = Real.sqrt lam by
      rw [← Real.rpow_natCast lam 4, ← Real.rpow_mul hlam.le,
        show ((4 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow],
    show (lam ^ 4) ^ (1 / 4 : ℝ) = lam by
      rw [← Real.rpow_natCast lam 4, ← Real.rpow_mul hlam.le,
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]]

/-- Stationary Schrödinger eigenvalue equation: for `0 < m₀`, `0 < ω`, and `0 < ħ`,
`canonicalWavefun m₀ ω ħ g n` satisfies the time-independent Schrödinger ODE with potential
`m₀ ω² / 2 * x² + g x` and eigenvalue `canonicalEnergy m₀ ω ħ g n`. -/
theorem canonicalWavefun_schrodinger_ode {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g : ℝ) (n : ℕ) (x : ℝ) :
    -(ħ ^ 2 / (2 * m₀)) * deriv (deriv (canonicalWavefun m₀ ω ħ g n)) x +
        (m₀ * ω ^ 2 / 2 * x ^ 2 + g * x) * canonicalWavefun m₀ ω ħ g n x =
      canonicalEnergy m₀ ω ħ g n * canonicalWavefun m₀ ω ħ g n x := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g; set κ := lam ^ 4
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  have hfun : canonicalWavefun m₀ ω ħ g n = fun y ↦ Real.harmonicOscillatorEigenfun κ n (y + x₀) :=
    funext (canonicalWavefun_eq_harmonicOscillatorEigenfun hm₀ hω hħ g n)
  have hd2 : deriv (deriv (canonicalWavefun m₀ ω ħ g n)) x =
      deriv (deriv (Real.harmonicOscillatorEigenfun κ n)) (x + x₀) := by
    rw [show deriv (canonicalWavefun m₀ ω ħ g n) =
        fun y ↦ deriv (Real.harmonicOscillatorEigenfun κ n) (y + x₀)
      from funext fun y ↦ by rw [hfun, deriv_comp_add_const], deriv_comp_add_const]
  have hode := Real.harmonicOscillatorEigenfun_ode (pow_pos hlam 4) n (x + x₀)
  have hκ_half : κ ^ (1 / 2 : ℝ) = m₀ * ω / ħ := by
    rw [show κ = lam ^ (4 : ℕ) from rfl, ← Real.rpow_natCast lam 4, ← Real.rpow_mul hlam.le,
      show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact sq_oscillatorScale hm₀ hω hħ
  rw [← canonicalWavefun_eq_harmonicOscillatorEigenfun hm₀ hω hħ g n x] at hode
  have hmul := congrArg ((ħ ^ 2 / (2 * m₀)) * ·) hode
  rw [Real.harmonicOscillatorEigenvalue_def, hκ_half] at hmul
  have hpot : ħ ^ 2 / (2 * m₀) * (κ * (x + x₀) ^ 2) =
      m₀ * ω ^ 2 / 2 * x ^ 2 + g * x + g ^ 2 / (2 * m₀ * ω ^ 2) := by
    rw [show κ = (lam ^ 2) ^ 2 by ring, sq_oscillatorScale hm₀ hω hħ]
    dsimp only [x₀]; rw [fieldShift_def]; field_simp [hm₀.ne', hω.ne', hħ.ne']; ring
  have heig : ħ ^ 2 / (2 * m₀) * (m₀ * ω / ħ * (2 * (n : ℝ) + 1)) =
      ħ * ω * ((n : ℝ) + 1 / 2) := by field_simp [hm₀.ne', hħ.ne']
  rw [hd2, canonicalEnergy_def]
  linear_combination hmul - canonicalWavefun m₀ ω ħ g n x * hpot +
    canonicalWavefun m₀ ω ħ g n x * heig

/-- `L²(ℝ)`-orthonormality: for `0 < m₀`, `0 < ω`, and `0 < ħ`, the canonical wavefunctions
satisfy `∫ x, ψ_m(x) * ψ_n(x) = if m = n then 1 else 0`. -/
theorem integral_canonicalWavefun_mul {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (g : ℝ) (m n : ℕ) :
    ∫ x : ℝ, canonicalWavefun m₀ ω ħ g m x * canonicalWavefun m₀ ω ħ g n x =
      if m = n then 1 else 0 := by
  rw [show (fun x : ℝ ↦ canonicalWavefun m₀ ω ħ g m x * canonicalWavefun m₀ ω ħ g n x) =
      fun x : ℝ ↦ Real.harmonicOscillatorEigenfun (oscillatorScale m₀ ω ħ ^ 4) m
        (x + fieldShift m₀ ω g) * Real.harmonicOscillatorEigenfun (oscillatorScale m₀ ω ħ ^ 4) n
        (x + fieldShift m₀ ω g) from funext fun x ↦ by
      simp only [canonicalWavefun_eq_harmonicOscillatorEigenfun hm₀ hω hħ],
    integral_add_right_eq_self (fun ζ : ℝ ↦ Real.harmonicOscillatorEigenfun
      (oscillatorScale m₀ ω ħ ^ 4) m ζ * Real.harmonicOscillatorEigenfun
      (oscillatorScale m₀ ω ħ ^ 4) n ζ),
    Real.integral_harmonicOscillatorEigenfun_mul (pow_pos (oscillatorScale_pos hm₀ hω hħ) 4) m n]

/-- Every canonical harmonic oscillator wavefunction (`0 < m₀`, `0 < ω`, `0 < ħ`) has unit
`L²(ℝ)` norm: `∫ x, (canonicalWavefun m₀ ω ħ g n x) ^ 2 = 1`. -/
theorem integral_canonicalWavefun_sq {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (g : ℝ) (n : ℕ) :
    ∫ x : ℝ, (canonicalWavefun m₀ ω ħ g n x) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_canonicalWavefun_mul hm₀ hω hħ g n n

private def mulLeftCLE {c : ℝ} (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ c * y, invFun := fun y ↦ c⁻¹ * y
      map_add' := fun x y ↦ mul_add c x y, map_smul' := fun _ _ ↦ by dsimp; ring
      left_inv := fun y ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := fun y ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }

/-- The `n`-th canonical harmonic oscillator wavefunction packaged as `𝓢(ℝ, ℂ)`. -/
def canonicalSchwartz (m₀ ω ħ g : ℝ) (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (n : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (Real.sqrt (oscillatorScale m₀ ω ħ) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
          (mulLeftCLE (oscillatorScale_pos hm₀ hω hħ).ne')
          (TauCeti.hermiteSchwartzMap n)).compSubConstCLM ℝ (-fieldShift m₀ ω g))

/-- Evaluation of `canonicalSchwartz` recovers `(canonicalWavefun m₀ ω ħ g n x : ℂ)`. -/
@[simp]
theorem canonicalSchwartz_apply (m₀ ω ħ g : ℝ) (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (n : ℕ) (x : ℝ) :
    canonicalSchwartz m₀ ω ħ g hm₀ hω hħ n x = (canonicalWavefun m₀ ω ħ g n x : ℂ) := by
  rw [canonicalSchwartz, SchwartzMap.postcompCLM_apply, smul_apply,
    SchwartzMap.compSubConstCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change ((Real.sqrt (oscillatorScale m₀ ω ħ) *
    (TauCeti.hermiteSchwartzMap n)
      (oscillatorScale m₀ ω ħ * (x - -fieldShift m₀ ω g)) : ℝ) : ℂ) = _
  rw [TauCeti.hermiteSchwartzMap_apply, sub_neg_eq_add,
    ← canonicalWavefun_eq_hermiteFunction hm₀ hω hħ]

/-- Every canonical harmonic oscillator wavefunction lies in `L²(ℝ; ℂ)`. -/
theorem memLp_canonicalWavefun {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (g : ℝ) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (canonicalWavefun m₀ ω ħ g n x : ℂ)) 2 volume := by
  have hfun : (fun x : ℝ ↦ (canonicalWavefun m₀ ω ħ g n x : ℂ)) =
      ⇑(canonicalSchwartz m₀ ω ħ g hm₀ hω hħ n) :=
    funext fun x ↦ (canonicalSchwartz_apply m₀ ω ħ g hm₀ hω hħ n x).symm
  rw [hfun]; exact (canonicalSchwartz m₀ ω ħ g hm₀ hω hħ n).memLp 2 volume

/-! ### 3. Phase-Space Marginals of the Canonical Harmonic Oscillator -/

/-- Configuration-space marginal of the canonical harmonic oscillator Wigner distribution:
integrating `W(p, x).re` over momentum `p` recovers `ψ_n(x)²`. -/
theorem integral_re_wignerFunction_canonicalWavefun_p {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g : ℝ) (n : ℕ) (x : ℝ) :
    ∫ p : ℝ, (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) p x).re =
      canonicalWavefun m₀ ω ħ g n x ^ 2 := by
  let ψ := canonicalSchwartz m₀ ω ħ g hm₀ hω hħ n
  have hfun : (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) = ⇑ψ :=
    funext fun y ↦ (canonicalSchwartz_apply m₀ ω ħ g hm₀ hω hħ n y).symm
  rw [hfun, show (fun p : ℝ ↦ (wignerFunction ħ (⇑ψ) p x).re) =
      fun p : ℝ ↦ Complex.reCLM (wignerFunction ħ (⇑ψ) p x) from rfl,
    Complex.reCLM.integral_comp_comm (integrable_wignerFunction_schwartz_p hħ ψ x),
    integral_wignerFunction_schwartz_p hħ ψ x, Complex.reCLM_apply, Complex.ofReal_re,
    canonicalSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Phase-space normalization of the canonical harmonic oscillator Wigner distribution:
`∫ p, ∫ x, W(p, x).re = 1`. -/
theorem integral_integral_re_wignerFunction_canonicalWavefun {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (g : ℝ) (n : ℕ) :
    ∫ p : ℝ, ∫ x : ℝ,
        (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) p x).re = 1 := by
  let ψ := canonicalSchwartz m₀ ω ħ g hm₀ hω hħ n
  have hfun : (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) = ⇑ψ :=
    funext fun y ↦ (canonicalSchwartz_apply m₀ ω ħ g hm₀ hω hħ n y).symm
  rw [hfun, integral_integral_swap
    (Complex.reCLM.integrable_comp (integrable_uncurry_wignerFunction_schwartz hħ ψ))]
  have hinner (x : ℝ) :
      ∫ p : ℝ, (wignerFunction ħ (⇑ψ) p x).re = canonicalWavefun m₀ ω ħ g n x ^ 2 := by
    simpa only [← hfun] using integral_re_wignerFunction_canonicalWavefun_p hm₀ hω hħ g n x
  simp_rw [hinner, integral_canonicalWavefun_sq hm₀ hω hħ g n]

/-! ### 4. Exact Closed-Form Canonical Wigner Distributions -/

private theorem canonicalWavefun_zero_pair (m₀ ω ħ g x x' : ℝ) :
    canonicalWavefun m₀ ω ħ g 0 (x - x' / 2) * canonicalWavefun m₀ ω ħ g 0 (x + x' / 2) =
      canonicalGroundNorm m₀ ω ħ ^ 2 *
        Real.exp (-oscillatorScale m₀ ω ħ ^ 2 * (x + fieldShift m₀ ω g) ^ 2) *
        Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 4) * x' ^ 2) := by
  rw [canonicalWavefun_def, canonicalWavefun_def, canonicalNorm_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, div_one,
    physicistsHermite_zero, map_one]
  have hexp : Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x - x' / 2 + fieldShift m₀ ω g) ^ 2) *
      Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x + x' / 2 + fieldShift m₀ ω g) ^ 2) =
      Real.exp (-oscillatorScale m₀ ω ħ ^ 2 * (x + fieldShift m₀ ω g) ^ 2) *
        Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 4) * x' ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination canonicalGroundNorm m₀ ω ħ ^ 2 * hexp

private theorem canonicalWavefun_pair_factor (m₀ ω ħ g : ℝ) (n : ℕ) (x x' : ℝ) :
    canonicalWavefun m₀ ω ħ g n (x - x' / 2) * canonicalWavefun m₀ ω ħ g n (x + x' / 2) =
      (2 ^ n * (n.factorial : ℝ))⁻¹ *
        ((Polynomial.aeval (oscillatorScale m₀ ω ħ * (x - x' / 2 + fieldShift m₀ ω g))
            (physicistsHermite n) *
          Polynomial.aeval (oscillatorScale m₀ ω ħ * (x + x' / 2 + fieldShift m₀ ω g))
            (physicistsHermite n)) *
          (canonicalWavefun m₀ ω ħ g 0 (x - x' / 2) *
            canonicalWavefun m₀ ω ħ g 0 (x + x' / 2))) := by
  rw [canonicalWavefun_def, canonicalWavefun_def, canonicalWavefun_def, canonicalWavefun_def,
    canonicalNorm_def, canonicalNorm_def]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.sqrt_one, div_one,
    physicistsHermite_zero, map_one]
  have hnf : (canonicalGroundNorm m₀ ω ħ / Real.sqrt (2 ^ n * (n.factorial : ℝ))) *
      (canonicalGroundNorm m₀ ω ħ / Real.sqrt (2 ^ n * (n.factorial : ℝ))) =
      (2 ^ n * (n.factorial : ℝ))⁻¹ * canonicalGroundNorm m₀ ω ħ ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), inv_mul_eq_div]; ring
  set e₁ := Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x - x' / 2 + fieldShift m₀ ω g) ^ 2)
  set e₂ := Real.exp (-(oscillatorScale m₀ ω ħ ^ 2 / 2) * (x + x' / 2 + fieldShift m₀ ω g) ^ 2)
  set h₁ := Polynomial.aeval (oscillatorScale m₀ ω ħ * (x - x' / 2 + fieldShift m₀ ω g))
    (physicistsHermite n)
  set h₂ := Polynomial.aeval (oscillatorScale m₀ ω ħ * (x + x' / 2 + fieldShift m₀ ω g))
    (physicistsHermite n)
  linear_combination (e₁ * e₂ * (h₁ * h₂)) * hnf

/-- Exact closed-form Wigner distribution for the canonical quantum harmonic oscillator in an
external homogeneous field `V_ext(x) = g x`:
`W_{Nn}^g(p, x) = ((-1)ⁿ / (π ħ)) exp(-(2 / (ħ ω)) E(p, x)) L_n((4 / (ħ ω)) E(p, x))`. -/
theorem wignerFunction_canonicalWavefun {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (g : ℝ) (n : ℕ) (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) p x =
      (((-1 : ℝ) ^ n / (Real.pi * ħ) *
          Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x) *
          (Polynomial.genLaguerre ℝ 0 n).eval
            (4 / (ħ * ω) * canonicalPhaseEnergy m₀ ω g p x) : ℝ) : ℂ) := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  set u := lam * (x + x₀); set v := p / (ħ * lam)
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  have huv : u ^ 2 + v ^ 2 = 2 / (ħ * ω) * canonicalPhaseEnergy m₀ ω g p x := by
    rw [canonicalPhaseEnergy_eq_shifted hm₀.ne' hω.ne']; dsimp only [u, v, x₀]
    rw [mul_pow, div_pow, mul_pow, sq_oscillatorScale hm₀ hω hħ]
    field_simp [hm₀.ne', hω.ne', hħ.ne']; ring
  rw [wignerFunction_def]
  have h2lam : 0 < 2 / lam := div_pos zero_lt_two hlam
  have hcov := Measure.integral_comp_mul_left (fun x' : ℝ ↦
    starRingEnd ℂ ((canonicalWavefun m₀ ω ħ g n (x - x' / 2) : ℂ)) *
      (canonicalWavefun m₀ ω ħ g n (x + x' / 2) : ℂ) *
      Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)))) (2 / lam)
  rw [abs_of_pos (inv_pos.2 h2lam), Complex.real_smul] at hcov
  have hcov' := congrArg (fun z : ℂ ↦ ((2 / lam : ℝ) : ℂ) * z) hcov
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h2lam.ne', Complex.ofReal_one,
    one_mul] at hcov'
  have hint_eq (s : ℝ) :
      starRingEnd ℂ ((canonicalWavefun m₀ ω ħ g n (x - (2 / lam * s) / 2) : ℂ)) *
        (canonicalWavefun m₀ ω ħ g n (x + (2 / lam * s) / 2) : ℂ) *
        Complex.exp (-Complex.I * ((p : ℂ) * ((2 / lam * s : ℝ) : ℂ) / (ħ : ℂ))) =
      (((canonicalNorm m₀ ω ħ n) ^ 2 : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) *
        (Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) *
          (Polynomial.aeval (u - s) (physicistsHermite n) : ℂ) *
          (Polynomial.aeval (u + s) (physicistsHermite n) : ℂ)) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, canonicalWavefun_pair_factor,
      canonicalWavefun_zero_pair]
    have hm : lam * (x - 2 / lam * s / 2 + x₀) = u - s := by
      dsimp only [u, x₀]; field_simp [hlam.ne']; ring
    have hp : lam * (x + 2 / lam * s / 2 + x₀) = u + s := by
      dsimp only [u, x₀]; field_simp [hlam.ne']; ring
    have hnorm_s : (2 ^ n * (n.factorial : ℝ))⁻¹ * canonicalGroundNorm m₀ ω ħ ^ 2 =
        canonicalNorm m₀ ω ħ n ^ 2 := by
      rw [canonicalNorm_def, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp_c : ((Real.exp (-lam ^ 2 * (x + x₀) ^ 2) *
          Real.exp (-(lam ^ 2 / 4) * (2 / lam * s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((p : ℂ) * ((2 / lam * s : ℝ) : ℂ) / (ħ : ℂ))) =
        Complex.exp (-((u : ℂ) ^ 2)) *
          Complex.exp (-(s : ℂ) ^ 2 - 2 * Complex.I * (v : ℂ) * (s : ℂ)) := by
      rw [← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [show -lam ^ 2 * (x + x₀) ^ 2 + -(lam ^ 2 / 4) * (2 / lam * s) ^ 2 = -u ^ 2 - s ^ 2 by
          dsimp only [u, x₀]; field_simp [hlam.ne']; ring,
        show -Complex.I * ((p : ℂ) * ((2 / lam * s : ℝ) : ℂ) / (ħ : ℂ)) =
          -2 * Complex.I * (v : ℂ) * (s : ℂ) by
          dsimp only [v]; push_cast; field_simp [hlam.ne', hħ.ne']]; push_cast; ring
    rw [show oscillatorScale m₀ ω ħ = lam from rfl, show fieldShift m₀ ω g = x₀ from rfl, hm, hp]
    set P := Polynomial.aeval (u - s) (physicistsHermite n) *
      Polynomial.aeval (u + s) (physicistsHermite n)
    set E₁ := Real.exp (-lam ^ 2 * (x + x₀) ^ 2)
    set E₂ := Real.exp (-(lam ^ 2 / 4) * (2 / lam * s) ^ 2)
    rw [show (2 ^ n * (n.factorial : ℝ))⁻¹ * (P * (canonicalGroundNorm m₀ ω ħ ^ 2 * E₁ * E₂)) =
        (canonicalNorm m₀ ω ħ n ^ 2 * P) * (E₁ * E₂) by rw [← hnorm_s]; ring,
      Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc _ ((E₁ * E₂ : ℝ) : ℂ), hexp_c]
    dsimp only [P]; push_cast; ring
  rw [← hcov']; simp_rw [hint_eq]
  rw [integral_const_mul, Polynomial.integral_cexp_neg_sq_mul_physicistsHermite n u v]
  have hc0_sq : (canonicalGroundNorm m₀ ω ħ) ^ 2 = lam / Real.sqrt Real.pi := by
    rw [canonicalGroundNorm_def, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (div_nonneg (sq_nonneg lam) Real.pi_pos.le),
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hcn_c : (((canonicalNorm m₀ ω ħ n) ^ 2 : ℝ) : ℂ) =
      (lam : ℂ) / ((Real.sqrt Real.pi : ℂ) * ((2 : ℂ) ^ n * (n ! : ℂ))) := by
    rw [canonicalNorm_def, div_pow, hc0_sq, Real.sq_sqrt (by positivity), div_div]; push_cast; rfl
  have hexp_uv : Complex.exp (-(u : ℂ) ^ 2) * Complex.exp (-(v : ℂ) ^ 2) =
      (Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1
    rw [show -(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x = -(u ^ 2 + v ^ 2) by
      rw [huv]; ring]; push_cast; ring
  rw [hcn_c, show 2 * (u ^ 2 + v ^ 2) = 4 / (ħ * ω) * canonicalPhaseEnergy m₀ ω g p x by
    rw [huv]; ring]
  set L : ℂ := (((Polynomial.genLaguerre ℝ 0 n).eval
    (4 / (ħ * ω) * canonicalPhaseEnergy m₀ ω g p x) : ℝ) : ℂ)
  rw [show ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * (((2 / lam : ℝ) : ℂ) *
      ((lam : ℂ) / ((Real.sqrt Real.pi : ℂ) * ((2 : ℂ) ^ n * (n ! : ℂ))) *
        Complex.exp (-(u : ℂ) ^ 2) * ((-1 : ℂ) ^ n * (2 : ℂ) ^ n * (n ! : ℂ) *
          (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v : ℂ) ^ 2) * L))) =
      ((-1 : ℂ) ^ n / ((Real.pi : ℂ) * (ħ : ℂ))) *
        (Complex.exp (-(u : ℂ) ^ 2) * Complex.exp (-(v : ℂ) ^ 2)) * L by
    push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero,
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne',
      Complex.ofReal_ne_zero.2 hlam.ne', Complex.ofReal_ne_zero.2 hħ.ne',
      Nat.cast_ne_zero.2 n.factorial_ne_zero, pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0)], hexp_uv]
  dsimp only [L]; push_cast; rfl

/-- Exact closed-form Wigner distribution for the zero-field (`g = 0`) canonical oscillator. -/
theorem wignerFunction_canonicalWavefun_zero_field {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (n : ℕ) (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ 0 n y : ℂ)) p x =
      (((-1 : ℝ) ^ n / (Real.pi * ħ) *
          Real.exp (-(2 / (ħ * ω)) * (p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2)) *
          (Polynomial.genLaguerre ℝ 0 n).eval
            (4 / (ħ * ω) * (p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2)) : ℝ) : ℂ) := by
  rw [wignerFunction_canonicalWavefun hm₀ hω hħ 0 n p x,
    show canonicalPhaseEnergy m₀ ω 0 p x = p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2 by
      rw [canonicalPhaseEnergy_def]; ring]

/-- Exact Gaussian Wigner distribution of the canonical ground state (`n = 0`) in a field `g`. -/
theorem wignerFunction_canonicalGroundState {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) p x =
      ((1 / (Real.pi * ħ) *
        Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g p x) : ℝ) : ℂ) := by
  rw [wignerFunction_canonicalWavefun hm₀ hω hħ g 0 p x]; simp

/-- Strict positivity of the canonical ground-state Wigner distribution on phase space. -/
theorem wignerFunction_canonicalGroundState_re_pos {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g p x : ℝ) :
    0 < (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) p x).re := by
  rw [wignerFunction_canonicalGroundState hm₀ hω hħ g p x, Complex.ofReal_re]; positivity

/-- Exact Gaussian Wigner distribution of the zero-field (`g = 0`) canonical ground state. -/
theorem wignerFunction_canonicalGroundState_zero_field {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ 0 0 y : ℂ)) p x =
      ((1 / (Real.pi * ħ) *
        Real.exp (-(2 / (ħ * ω)) * (p ^ 2 / (2 * m₀) + m₀ * ω ^ 2 / 2 * x ^ 2)) : ℝ) : ℂ) := by
  rw [wignerFunction_canonicalWavefun_zero_field hm₀ hω hħ 0 p x]; simp

/-- Strict positivity of the zero-field canonical ground-state Wigner distribution. -/
theorem wignerFunction_canonicalGroundState_zero_field_re_pos {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀)
    (hω : 0 < ω) (hħ : 0 < ħ) (p x : ℝ) :
    0 < (wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ 0 0 y : ℂ)) p x).re := by
  rw [wignerFunction_canonicalGroundState_zero_field hm₀ hω hħ p x, Complex.ofReal_re]; positivity

/-! ### 5. Momentum Differential-Operator Representation and Concrete Witnesses -/

/-- Complex polynomial symbol encoding `Hₙ(λ₀(x + x₀ + (i ħ / 2) ∂_p))`. -/
def canonicalDiffPolyPlus (m₀ ω ħ g x : ℝ) (n : ℕ) : ℂ[X] :=
  ((physicistsHermite n).map (Int.castRingHom ℂ)).comp (C (oscillatorScale m₀ ω ħ : ℂ) *
    (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) + C (Complex.I * (ħ : ℂ) / 2) * X))

/-- Unfolding formula for `canonicalDiffPolyPlus`. -/
theorem canonicalDiffPolyPlus_def (m₀ ω ħ g x : ℝ) (n : ℕ) :
    canonicalDiffPolyPlus m₀ ω ħ g x n =
      ((physicistsHermite n).map (Int.castRingHom ℂ)).comp (C (oscillatorScale m₀ ω ħ : ℂ) *
        (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) + C (Complex.I * (ħ : ℂ) / 2) * X)) := by rfl

/-- Complex polynomial symbol encoding `Hₙ(λ₀(x + x₀ - (i ħ / 2) ∂_p))`. -/
def canonicalDiffPolyMinus (m₀ ω ħ g x : ℝ) (n : ℕ) : ℂ[X] :=
  ((physicistsHermite n).map (Int.castRingHom ℂ)).comp (C (oscillatorScale m₀ ω ħ : ℂ) *
    (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) - C (Complex.I * (ħ : ℂ) / 2) * X))

/-- Unfolding formula for `canonicalDiffPolyMinus`. -/
theorem canonicalDiffPolyMinus_def (m₀ ω ħ g x : ℝ) (n : ℕ) :
    canonicalDiffPolyMinus m₀ ω ħ g x n =
      ((physicistsHermite n).map (Int.castRingHom ℂ)).comp (C (oscillatorScale m₀ ω ħ : ℂ) *
        (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) - C (Complex.I * (ħ : ℂ) / 2) * X)) := by rfl

/-- Smoothness (`C^∞`) of the canonical ground-state Wigner distribution in momentum `p`. -/
theorem contDiff_wignerFunction_canonicalGroundState_p {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g x : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) := by
  rw [show (fun t : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) = fun t : ℝ ↦
      ((1 / (Real.pi * ħ) * Real.exp (-(2 / (ħ * ω)) * canonicalPhaseEnergy m₀ ω g t x) : ℝ) : ℂ)
    from funext fun t ↦ wignerFunction_canonicalGroundState hm₀ hω hħ g t x]
  have hphase : ContDiff ℝ ⊤ (fun t : ℝ ↦ canonicalPhaseEnergy m₀ ω g t x) := by
    simp only [canonicalPhaseEnergy_def]; fun_prop
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul hphase)))

private theorem I_mul_hbar_div_two_mul_neg_I_div_hbar {ħ : ℝ} (hħ : ħ ≠ 0) (x' : ℝ) :
    Complex.I * (ħ : ℂ) / 2 * (-Complex.I / (ħ : ℂ) * (x' : ℂ)) = (x' : ℂ) / 2 := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  calc Complex.I * (ħ : ℂ) / 2 * (-Complex.I / (ħ : ℂ) * (x' : ℂ))
      = (-(Complex.I ^ 2)) * ((ħ : ℂ) / (ħ : ℂ)) * ((x' : ℂ) / 2) := by ring
    _ = (x' : ℂ) / 2 := by rw [Complex.I_sq, div_self hħc]; ring

private theorem eval_canonicalDiffPolyPlus {m₀ ω ħ : ℝ} (hħ : ħ ≠ 0) (g x : ℝ) (n : ℕ) (x' : ℝ) :
    (canonicalDiffPolyPlus m₀ ω ħ g x n).eval ((-Complex.I / (ħ : ℂ)) * (x' : ℂ)) =
      (Polynomial.aeval (oscillatorScale m₀ ω ħ * (x + x' / 2 + fieldShift m₀ ω g))
        (physicistsHermite n) : ℂ) := by
  rw [canonicalDiffPolyPlus_def, Polynomial.eval_comp, Polynomial.eval_map,
    ← algebraMap_int_eq, ← Polynomial.aeval_def]
  have harg : (C (oscillatorScale m₀ ω ħ : ℂ) * (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) +
      C (Complex.I * (ħ : ℂ) / 2) * X)).eval ((-Complex.I / (ħ : ℂ)) * (x' : ℂ)) =
      ((oscillatorScale m₀ ω ħ * (x + x' / 2 + fieldShift m₀ ω g) : ℝ) : ℂ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [I_mul_hbar_div_two_mul_neg_I_div_hbar hħ x']; push_cast; ring
  rw [harg]; simpa using Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ)
    (oscillatorScale m₀ ω ħ * (x + x' / 2 + fieldShift m₀ ω g)) (physicistsHermite n)

private theorem eval_canonicalDiffPolyMinus {m₀ ω ħ : ℝ} (hħ : ħ ≠ 0) (g x : ℝ) (n : ℕ) (x' : ℝ) :
    (canonicalDiffPolyMinus m₀ ω ħ g x n).eval ((-Complex.I / (ħ : ℂ)) * (x' : ℂ)) =
      (Polynomial.aeval (oscillatorScale m₀ ω ħ * (x - x' / 2 + fieldShift m₀ ω g))
        (physicistsHermite n) : ℂ) := by
  rw [canonicalDiffPolyMinus_def, Polynomial.eval_comp, Polynomial.eval_map,
    ← algebraMap_int_eq, ← Polynomial.aeval_def]
  have harg : (C (oscillatorScale m₀ ω ħ : ℂ) * (C ((x + fieldShift m₀ ω g : ℝ) : ℂ) -
      C (Complex.I * (ħ : ℂ) / 2) * X)).eval ((-Complex.I / (ħ : ℂ)) * (x' : ℂ)) =
      ((oscillatorScale m₀ ω ħ * (x - x' / 2 + fieldShift m₀ ω g) : ℝ) : ℂ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [I_mul_hbar_div_two_mul_neg_I_div_hbar hħ x']; push_cast; ring
  rw [harg]; simpa using Polynomial.aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℤ)
    (oscillatorScale m₀ ω ħ * (x - x' / 2 + fieldShift m₀ ω g)) (physicistsHermite n)

/-- Momentum differential-operator representation expressing the `n`-th excited canonical Wigner
distribution via `Polynomial.evalDiffOp` acting on the Gaussian ground-state Wigner distribution
in momentum `p`. -/
theorem wignerFunction_canonicalWavefun_eq_evalDiffOp {m₀ ω ħ : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (g : ℝ) (n : ℕ) (p x : ℝ) :
    wignerFunction ħ (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g n y : ℂ)) p x =
      (((2 ^ n * (n.factorial : ℝ) : ℝ) : ℂ)⁻¹) *
        Polynomial.evalDiffOp (canonicalDiffPolyMinus m₀ ω ħ g x n)
          (Polynomial.evalDiffOp (canonicalDiffPolyPlus m₀ ω ħ g x n)
            (fun t : ℝ ↦ wignerFunction ħ
              (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x)) p := by
  set lam := oscillatorScale m₀ ω ħ; set x₀ := fieldShift m₀ ω g
  have hlam : 0 < lam := oscillatorScale_pos hm₀ hω hħ
  rw [← Polynomial.evalDiffOp_mul (contDiff_wignerFunction_canonicalGroundState_p hm₀ hω hħ g x)
    (canonicalDiffPolyMinus m₀ ω ħ g x n) (canonicalDiffPolyPlus m₀ ω ħ g x n) p]
  let g_ker : ℝ → ℂ := fun x' : ℝ ↦
    ((canonicalWavefun m₀ ω ħ g 0 (x - x' / 2) * canonicalWavefun m₀ ω ħ g 0 (x + x' / 2) : ℝ) : ℂ)
  let c : ℂ := -Complex.I / (ħ : ℂ)
  have hc_re : c.re = 0 := by
    rw [show c = ((-ħ⁻¹ : ℝ) : ℂ) * Complex.I by dsimp only [c]; push_cast; ring]; simp
  have hker_eq (x' : ℝ) : g_ker x' =
      (((canonicalGroundNorm m₀ ω ħ) ^ 2 * Real.exp (-lam ^ 2 * (x + x₀) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-((lam ^ 2 / 4 : ℝ) : ℂ) * (x' : ℂ) ^ 2) := by
    dsimp only [g_ker]; rw [canonicalWavefun_zero_pair, show oscillatorScale m₀ ω ħ = lam from rfl,
      show fieldShift m₀ ω g = x₀ from rfl, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1; push_cast; rfl
  have hker_cont : Continuous g_ker := by
    rw [funext hker_eq]; fun_prop
  have hker_mom (k : ℕ) : Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * ‖g_ker x'‖) := by
    let g_sch : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian
      (by rw [Complex.ofReal_re]; positivity : (0 : ℝ) < ((lam ^ 2 / 4 : ℝ) : ℂ).re)
    refine ((g_sch.integrable_pow_mul volume k).const_mul ‖(((canonicalGroundNorm m₀ ω ħ) ^ 2 *
      Real.exp (-lam ^ 2 * (x + x₀) ^ 2) : ℝ) : ℂ)‖).mono'
      ((continuous_norm.pow k).mul hker_cont.norm).aestronglyMeasurable (.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), hker_eq x', norm_mul,
      show ‖Complex.exp (-((lam ^ 2 / 4 : ℝ) : ℂ) * (x' : ℂ) ^ 2)‖ = ‖g_sch x'‖ by
        simp only [g_sch, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow,
          sq_abs]]; exact le_of_eq (by ring)
  set Q := canonicalDiffPolyMinus m₀ ω ħ g x n * canonicalDiffPolyPlus m₀ ω ħ g x n
  rw [show (fun t : ℝ ↦ wignerFunction ħ
      (fun y : ℝ ↦ (canonicalWavefun m₀ ω ħ g 0 y : ℂ)) t x) = fun t : ℝ ↦
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g_ker x'
    from funext fun t ↦ by
      rw [wignerFunction_def]; congr 1
      refine integral_congr_ae (.of_forall fun x' ↦ ?_); dsimp only [g_ker, c]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, show -Complex.I * ((t : ℂ) * (x' : ℂ) /
        (ħ : ℂ)) = -Complex.I / (ħ : ℂ) * (x' : ℂ) * (t : ℂ) by ring, mul_comm],
    Polynomial.evalDiffOp_const_mul,
    Polynomial.evalDiffOp_integral_cexp Q hc_re hker_cont.aestronglyMeasurable hker_mom p,
    show (((2 ^ n * (n.factorial : ℝ) : ℝ) : ℂ)⁻¹) * (((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ x' : ℝ, Q.eval (c * (x' : ℂ)) * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g_ker x') =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ x' : ℝ, (((2 ^ n * (n.factorial : ℝ) : ℝ) : ℂ)⁻¹) *
        (Q.eval (c * (x' : ℂ)) * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g_ker x')
      by rw [integral_const_mul]; ring, wignerFunction_def]
  congr 1; refine integral_congr_ae (.of_forall fun x' ↦ ?_); dsimp only [g_ker, c, Q]
  rw [Polynomial.eval_mul, eval_canonicalDiffPolyMinus hħ.ne' g x n x',
    eval_canonicalDiffPolyPlus hħ.ne' g x n x', Complex.conj_ofReal,
    show -Complex.I / (ħ : ℂ) * (x' : ℂ) * (p : ℂ) =
      -Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ)) by ring]
  have hcast := congrArg
    (fun r : ℝ ↦ (r : ℂ) * Complex.exp (-Complex.I * ((p : ℂ) * (x' : ℂ) / (ħ : ℂ))))
    (canonicalWavefun_pair_factor m₀ ω ħ g n x x')
  rw [← Complex.ofReal_mul, hcast]; push_cast; ring

/-! ### 6. Concrete Unit-Parameter Witnesses (`m₀ = 1, ω = 1, ħ = 1, g = 0, n = 0, 1`) -/

/-- Non-vacuity witness at `m₀ = 1, ω = 1, ħ = 1, g = 0, n = 0`: the canonical ground-state
wavefunction reduces to `π^(-1/4) exp(-x² / 2)`. -/
theorem canonicalWavefun_unit_zero (x : ℝ) :
    canonicalWavefun 1 1 1 0 0 x = Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(x ^ 2 / 2)) := by
  rw [canonicalWavefun_zero_field, oscillatorScale_def]
  simp only [mul_one, div_one, Real.sqrt_one, one_pow, pow_zero, Nat.factorial_zero, Nat.cast_one,
    physicistsHermite_zero, map_one, one_div]
  rw [Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]; ring_nf

/-- Non-vacuity witness at `m₀ = 1, ω = 1, ħ = 1, g = 0, n = 1`: the first excited canonical
wavefunction reduces to `√2 π^(-1/4) x exp(-x² / 2)` and vanishes at `0`. -/
theorem canonicalWavefun_unit_one (x : ℝ) :
    canonicalWavefun 1 1 1 0 1 x =
      Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * x * Real.exp (-(x ^ 2 / 2)) ∧
      canonicalWavefun 1 1 1 0 1 0 = 0 := by
  refine ⟨?_, by rw [canonicalWavefun_zero_field]; simp [physicistsHermite_one]⟩
  rw [canonicalWavefun_zero_field, oscillatorScale_def]
  simp only [mul_one, div_one, Real.sqrt_one, one_pow, pow_one, Nat.factorial_one, Nat.cast_one,
    physicistsHermite_one, map_mul, map_ofNat, Polynomial.aeval_X]
  rw [one_div (Real.sqrt 2), one_div Real.pi, Real.inv_rpow Real.pi_pos.le,
    ← Real.rpow_neg Real.pi_pos.le]
  have h2 : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    field_simp; exact (Real.sq_sqrt zero_le_two).symm
  rw [show Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.exp (-(x ^ 2 / 2)) by congr 1; ring]
  linear_combination Real.pi ^ (-(1 / 4 : ℝ)) * x * Real.exp (-(x ^ 2 / 2)) * h2

/-- Non-vacuity witness at `m₀ = 1, ω = 1, ħ = 1, g = 0, n = 0`: the ground-state Wigner
distribution equals `π⁻¹ exp(-(x² + p²))` and is strictly positive at `(0, 0)`. -/
theorem wignerFunction_canonicalGroundState_unit (p x : ℝ) :
    wignerFunction 1 (fun y : ℝ ↦ (canonicalWavefun 1 1 1 0 0 y : ℂ)) p x =
      ((Real.pi⁻¹ * Real.exp (-(x ^ 2 + p ^ 2)) : ℝ) : ℂ) ∧
      0 < (wignerFunction 1 (fun y : ℝ ↦ (canonicalWavefun 1 1 1 0 0 y : ℂ)) 0 0).re := by
  refine ⟨?_, wignerFunction_canonicalGroundState_zero_field_re_pos one_pos one_pos one_pos 0 0⟩
  rw [wignerFunction_canonicalGroundState_zero_field one_pos one_pos one_pos p x]; congr 1; ring_nf

/-- Non-vacuity and quasiprobability sign witness at `m₀ = 1, ω = 1, ħ = 1, g = 0, n = 1`: the
first excited Wigner distribution equals `-π⁻¹ exp(-(x² + p²)) (1 - 2(x² + p²))` and takes
strictly negative real value `-π⁻¹` at `(0, 0)`. -/
theorem wignerFunction_canonicalWavefun_unit_one (p x : ℝ) :
    wignerFunction 1 (fun y : ℝ ↦ (canonicalWavefun 1 1 1 0 1 y : ℂ)) p x =
      ((-Real.pi⁻¹ * Real.exp (-(x ^ 2 + p ^ 2)) * (1 - 2 * (x ^ 2 + p ^ 2)) : ℝ) : ℂ) ∧
      (wignerFunction 1 (fun y : ℝ ↦ (canonicalWavefun 1 1 1 0 1 y : ℂ)) 0 0).re < 0 := by
  refine ⟨?_, ?_⟩
  · rw [wignerFunction_canonicalWavefun_zero_field one_pos one_pos one_pos 1 p x,
      Polynomial.genLaguerre_one]
    simp only [pow_one, mul_one, one_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    congr 1; ring_nf
  · have h0 : wignerFunction 1 (fun y : ℝ ↦ (canonicalWavefun 1 1 1 0 1 y : ℂ)) 0 0 =
        ((-Real.pi⁻¹ : ℝ) : ℂ) := by
      rw [wignerFunction_canonicalWavefun_zero_field one_pos one_pos one_pos 1 0 0,
        Polynomial.genLaguerre_one]
      simp [neg_div, one_div]
    rw [h0, Complex.ofReal_re, neg_lt_zero, inv_pos]; exact Real.pi_pos

end Papers.arxiv_2302_12673

end
