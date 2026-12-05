module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2309_11364.OscillatorPDM
public import Papers.arxiv_2309_11364.X2ScarfIExtension

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# `X₂`-Jacobi Rational Extensions of the Oscillator-Shaped PDM Quantum Well (`arXiv:2309.11364`)

Formalizes the three families (Types I, II, III) of rationally extended oscillator-shaped
position-dependent mass (PDM) quantum well potentials on `(a, b)` (`0 < a < b`) associated with
`X₂`-Jacobi exceptional orthogonal polynomials from Section 3, eqs. (3.15)–(3.19), of C. Quesne,
*Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
background* (`arXiv:2309.11364`, `rat-ext-PDM-1-copie.tex`), under
standard Lean axioms.

## Main declarations

* Rational potential numerators, denominators, corrections, and extended potentials:
  `oscX2Num1*`, `oscX2Num2*`, `oscX2Denom*`, `oscX2Rat*`, `oscX2Potential*` (`* ∈ {I, II, III}`).
* Parameter-regime equivalences, PCT rational-correction identities, and denominator positivity:
  `oscPct_scarfIX2I_params_iff`, `oscPct_scarfIX2II_params_iff`, `oscX2Denom*_eq_pct`,
  `oscX2Rat*_eq_pct`, `oscX2DenomI_pos` on `[a, b]`, `oscX2DenomII_pos`, `oscX2DenomIII_pos` on
  all of `ℝ`.
* PCT potential identities, integer-indexed spectrum, and eigenfunctions:
  `pctPotential_oscX2*_eq`, `oscEnergyZ`, `oscEnergyZ_natCast`, `oscEnergyZ_neg_two`,
  `oscPctABar_sq_mul_scarfIEnergyZ_add_cBar_eq`, `oscX2Wave*`, `contDiffAt_oscX2Wave*`.
* BenDaniel–Duke PDM Schrödinger eigenvalue equations, infinite-wall singularities, Dirichlet
  boundary vanishing, and `L²(a, b)` orthonormality: `pdmSchrodingerOp_oscX2Wave*`,
  `tendsto_oscX2Potential*_atTop_right`, `tendsto_oscX2Potential*_atTop_left`,
  `tendsto_oscX2Wave*_right`, `tendsto_oscX2Wave*_left`, `integrableOn_oscX2Wave*_mul`,
  `integral_oscX2Wave*_mul_Ioo`, `intervalIntegral_oscX2Wave*_mul`.
* Concrete benchmark witness (`ω = a = 1, b = 3`): `oscX2_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 3, eqs. (3.15)–(3.19):
  - Eq. (3.15): `oscX2RatI`, `oscX2RatII`, `oscX2RatIII`, `oscX2Potential*`,
    `tendsto_oscX2Potential*_atTop_right`, `tendsto_oscX2Potential*_atTop_left`.
  - Eq. (3.16) (Type I, `ω a b > max(2, (b - a) / (2 a))`): `oscX2Num1I`, `oscX2Num2I`,
    `oscX2DenomI`, `oscX2RatI`, `oscX2PotentialI`, `oscPct_scarfIX2I_params_iff`,
    `oscX2DenomI_pos`, `pctPotential_oscX2I_eq`, `oscX2WaveI`, `pdmSchrodingerOp_oscX2WaveI`,
    `tendsto_oscX2WaveI_right`, `tendsto_oscX2WaveI_left`, and `L²(a, b)` orthonormality.
  - Eq. (3.17) (Type II, `ω a b > (b - a) / a`): `oscX2Num1II`, `oscX2Num2II`, `oscX2DenomII`,
    `oscX2RatII`, `oscX2PotentialII`, `oscPct_scarfIX2II_params_iff`, `oscX2DenomII_pos`,
    `pctPotential_oscX2II_eq`, `oscX2WaveII`, `pdmSchrodingerOp_oscX2WaveII`,
    `tendsto_oscX2WaveII_right`, `tendsto_oscX2WaveII_left`, and `L²(a, b)` orthonormality.
  - Eq. (3.18) (Type III, `ω a b > (b - a) / a`, `n = -2, 1, 2, …`): `oscX2Num1III`,
    `oscX2Num2III`, `oscX2DenomIII`, `oscX2RatIII`, `oscX2PotentialIII`, `oscX2DenomIII_pos`,
    `pctPotential_oscX2III_eq`, `oscEnergyZ`, `oscX2WaveIII`, `pdmSchrodingerOp_oscX2WaveIII`,
    `tendsto_oscX2WaveIII_right`, `tendsto_oscX2WaveIII_left`, and `L²(a, b)` orthonormality.
  - Eq. (3.19) (`ω = a = 1, b = 3` examples): `oscX2_benchmark_witness`.

## Formalization Notes

None.
-/

public section

open ODE Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2309_11364

/-! ### 1. Types I, II, and III Rational Corrections and Potentials -/

/-- Type I `X₂`-oscillator PDM numerator `\mathcal{N}_1(x)`. -/
noncomputable def oscX2Num1I (ω a b x : ℝ) : ℝ := 8 / (a * b * (b - a) ^ 2) *
  (ω * a * b * (ω * a * b - 1) * (ω * a * b - 2) * ((a + b) * x - 2 * a * b) -
    ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 - (ω * a * b - 2) * (b - a) ^ 2)
/-- Definitional formula for `oscX2Num1I`. -/
theorem oscX2Num1I_def (ω a b : ℝ) : oscX2Num1I ω a b = fun x ↦ 8 / (a * b * (b - a) ^ 2) *
    (ω * a * b * (ω * a * b - 1) * (ω * a * b - 2) * ((a + b) * x - 2 * a * b) -
      ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 - (ω * a * b - 2) * (b - a) ^ 2) := by rfl
/-- Pointwise formula for `oscX2Num1I`. -/
@[simp, grind =] theorem oscX2Num1I_apply (ω a b x : ℝ) : oscX2Num1I ω a b x =
    8 / (a * b * (b - a) ^ 2) * (ω * a * b * (ω * a * b - 1) * (ω * a * b - 2) *
      ((a + b) * x - 2 * a * b) - ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 -
      (ω * a * b - 2) * (b - a) ^ 2) := by rfl

/-- Type I `X₂`-oscillator PDM numerator `\mathcal{N}_2(x)`. -/
noncomputable def oscX2Num2I (ω a b x : ℝ) : ℝ := 128 * ω / (b - a) ^ 4 * (ω * a * b - 2) *
  (ω ^ 2 * a ^ 3 * b ^ 3 + (ω * a * b - 1) * (b - a) ^ 2) *
  ((a + b) * (ω * a * b - 1) * x - a * b * (ω * a * b - 2))
/-- Definitional formula for `oscX2Num2I`. -/
theorem oscX2Num2I_def (ω a b : ℝ) : oscX2Num2I ω a b = fun x ↦ 128 * ω / (b - a) ^ 4 *
    (ω * a * b - 2) * (ω ^ 2 * a ^ 3 * b ^ 3 + (ω * a * b - 1) * (b - a) ^ 2) *
    ((a + b) * (ω * a * b - 1) * x - a * b * (ω * a * b - 2)) := by rfl
/-- Pointwise formula for `oscX2Num2I`. -/
@[simp, grind =] theorem oscX2Num2I_apply (ω a b x : ℝ) : oscX2Num2I ω a b x =
    128 * ω / (b - a) ^ 4 * (ω * a * b - 2) * (ω ^ 2 * a ^ 3 * b ^ 3 +
      (ω * a * b - 1) * (b - a) ^ 2) *
      ((a + b) * (ω * a * b - 1) * x - a * b * (ω * a * b - 2)) := by rfl

/-- Type I `X₂`-oscillator PDM denominator `\mathcal{D}(x)`. -/
noncomputable def oscX2DenomI (ω a b x : ℝ) : ℝ := 4 / (b - a) ^ 2 *
  ((ω * a * b - 1) * ((ω * a * b - 2) * x + 2 * a) * ((ω * a * b - 2) * x + 2 * b) -
    ω ^ 2 * a ^ 3 * b ^ 3)
/-- Definitional formula for `oscX2DenomI`. -/
theorem oscX2DenomI_def (ω a b : ℝ) : oscX2DenomI ω a b = fun x ↦ 4 / (b - a) ^ 2 *
    ((ω * a * b - 1) * ((ω * a * b - 2) * x + 2 * a) * ((ω * a * b - 2) * x + 2 * b) -
      ω ^ 2 * a ^ 3 * b ^ 3) := by rfl
/-- Pointwise formula for `oscX2DenomI`. -/
@[simp, grind =] theorem oscX2DenomI_apply (ω a b x : ℝ) : oscX2DenomI ω a b x = 4 / (b - a) ^ 2 *
    ((ω * a * b - 1) * ((ω * a * b - 2) * x + 2 * a) * ((ω * a * b - 2) * x + 2 * b) -
      ω ^ 2 * a ^ 3 * b ^ 3) := by rfl

/-- Type I `X₂`-oscillator PDM rational correction `V_{\rm eff,rat}(x)`. -/
noncomputable def oscX2RatI (ω a b x : ℝ) : ℝ :=
  oscX2Num1I ω a b x / oscX2DenomI ω a b x + oscX2Num2I ω a b x / oscX2DenomI ω a b x ^ 2
/-- Definitional formula for `oscX2RatI`. -/
theorem oscX2RatI_def (ω a b : ℝ) : oscX2RatI ω a b = fun x ↦
    oscX2Num1I ω a b x / oscX2DenomI ω a b x + oscX2Num2I ω a b x / oscX2DenomI ω a b x ^ 2 := by
  rfl
/-- Pointwise formula for `oscX2RatI`. -/
@[simp, grind =] theorem oscX2RatI_apply (ω a b x : ℝ) : oscX2RatI ω a b x =
    oscX2Num1I ω a b x / oscX2DenomI ω a b x + oscX2Num2I ω a b x / oscX2DenomI ω a b x ^ 2 := by
  rfl

/-- Type I `X₂`-oscillator PDM extended potential `V_{\rm eff,ext}(x)`. -/
noncomputable def oscX2PotentialI (ω a b x : ℝ) : ℝ := oscPotential ω a b x + oscX2RatI ω a b x
/-- Definitional formula for `oscX2PotentialI`. -/
theorem oscX2PotentialI_def (ω a b : ℝ) :
    oscX2PotentialI ω a b = fun x ↦ oscPotential ω a b x + oscX2RatI ω a b x := by rfl
/-- Pointwise formula for `oscX2PotentialI`. -/
@[simp, grind =] theorem oscX2PotentialI_apply (ω a b x : ℝ) :
    oscX2PotentialI ω a b x = oscPotential ω a b x + oscX2RatI ω a b x := by rfl

/-- Type II `X₂`-oscillator PDM numerator `\mathcal{N}_1(x)`. -/
noncomputable def oscX2Num1II (ω a b x : ℝ) : ℝ := 8 / (a * b * (b - a) ^ 2) *
  (ω * a * b * (ω * a * b + 1) * (ω * a * b + 2) * ((a + b) * x - 2 * a * b) +
    ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 - (b - a) ^ 2 * (ω * a * b + 2))
/-- Definitional formula for `oscX2Num1II`. -/
theorem oscX2Num1II_def (ω a b : ℝ) : oscX2Num1II ω a b = fun x ↦ 8 / (a * b * (b - a) ^ 2) *
    (ω * a * b * (ω * a * b + 1) * (ω * a * b + 2) * ((a + b) * x - 2 * a * b) +
      ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 - (b - a) ^ 2 * (ω * a * b + 2)) := by rfl
/-- Pointwise formula for `oscX2Num1II`. -/
@[simp, grind =] theorem oscX2Num1II_apply (ω a b x : ℝ) : oscX2Num1II ω a b x =
    8 / (a * b * (b - a) ^ 2) * (ω * a * b * (ω * a * b + 1) * (ω * a * b + 2) *
      ((a + b) * x - 2 * a * b) + ω ^ 2 * a ^ 2 * b ^ 2 * (a + b) ^ 2 -
      (b - a) ^ 2 * (ω * a * b + 2)) := by rfl

/-- Type II `X₂`-oscillator PDM numerator `\mathcal{N}_2(x)`. -/
noncomputable def oscX2Num2II (ω a b x : ℝ) : ℝ := 128 * ω / (b - a) ^ 4 * (ω * a * b + 2) *
  (ω ^ 2 * a ^ 3 * b ^ 3 - (ω * a * b + 1) * (b - a) ^ 2) *
  (-(a + b) * (ω * a * b + 1) * x + a * b * (ω * a * b + 2))
/-- Definitional formula for `oscX2Num2II`. -/
theorem oscX2Num2II_def (ω a b : ℝ) : oscX2Num2II ω a b = fun x ↦ 128 * ω / (b - a) ^ 4 *
    (ω * a * b + 2) * (ω ^ 2 * a ^ 3 * b ^ 3 - (ω * a * b + 1) * (b - a) ^ 2) *
    (-(a + b) * (ω * a * b + 1) * x + a * b * (ω * a * b + 2)) := by rfl
/-- Pointwise formula for `oscX2Num2II`. -/
@[simp, grind =] theorem oscX2Num2II_apply (ω a b x : ℝ) : oscX2Num2II ω a b x =
    128 * ω / (b - a) ^ 4 * (ω * a * b + 2) * (ω ^ 2 * a ^ 3 * b ^ 3 -
      (ω * a * b + 1) * (b - a) ^ 2) *
      (-(a + b) * (ω * a * b + 1) * x + a * b * (ω * a * b + 2)) := by rfl

/-- Type II `X₂`-oscillator PDM denominator `\mathcal{D}(x)`. -/
noncomputable def oscX2DenomII (ω a b x : ℝ) : ℝ := 4 / (b - a) ^ 2 *
  ((ω * a * b + 1) * ((ω * a * b + 2) * x - 2 * a) * ((ω * a * b + 2) * x - 2 * b) +
    ω ^ 2 * a ^ 3 * b ^ 3)
/-- Definitional formula for `oscX2DenomII`. -/
theorem oscX2DenomII_def (ω a b : ℝ) : oscX2DenomII ω a b = fun x ↦ 4 / (b - a) ^ 2 *
    ((ω * a * b + 1) * ((ω * a * b + 2) * x - 2 * a) * ((ω * a * b + 2) * x - 2 * b) +
      ω ^ 2 * a ^ 3 * b ^ 3) := by rfl
/-- Pointwise formula for `oscX2DenomII`. -/
@[simp, grind =] theorem oscX2DenomII_apply (ω a b x : ℝ) : oscX2DenomII ω a b x =
    4 / (b - a) ^ 2 * ((ω * a * b + 1) * ((ω * a * b + 2) * x - 2 * a) *
      ((ω * a * b + 2) * x - 2 * b) + ω ^ 2 * a ^ 3 * b ^ 3) := by rfl

/-- Type II `X₂`-oscillator PDM rational correction `V_{\rm eff,rat}(x)`. -/
noncomputable def oscX2RatII (ω a b x : ℝ) : ℝ :=
  oscX2Num1II ω a b x / oscX2DenomII ω a b x + oscX2Num2II ω a b x / oscX2DenomII ω a b x ^ 2
/-- Definitional formula for `oscX2RatII`. -/
theorem oscX2RatII_def (ω a b : ℝ) : oscX2RatII ω a b = fun x ↦
    oscX2Num1II ω a b x / oscX2DenomII ω a b x + oscX2Num2II ω a b x / oscX2DenomII ω a b x ^ 2 :=
  by rfl
/-- Pointwise formula for `oscX2RatII`. -/
@[simp, grind =] theorem oscX2RatII_apply (ω a b x : ℝ) : oscX2RatII ω a b x =
    oscX2Num1II ω a b x / oscX2DenomII ω a b x + oscX2Num2II ω a b x / oscX2DenomII ω a b x ^ 2 :=
  by rfl

/-- Type II `X₂`-oscillator PDM extended potential `V_{\rm eff,ext}(x)`. -/
noncomputable def oscX2PotentialII (ω a b x : ℝ) : ℝ := oscPotential ω a b x + oscX2RatII ω a b x
/-- Definitional formula for `oscX2PotentialII`. -/
theorem oscX2PotentialII_def (ω a b : ℝ) :
    oscX2PotentialII ω a b = fun x ↦ oscPotential ω a b x + oscX2RatII ω a b x := by rfl
/-- Pointwise formula for `oscX2PotentialII`. -/
@[simp, grind =] theorem oscX2PotentialII_apply (ω a b x : ℝ) :
    oscX2PotentialII ω a b x = oscPotential ω a b x + oscX2RatII ω a b x := by rfl

/-- Type III `X₂`-oscillator PDM numerator `\mathcal{N}_1(x)`. -/
noncomputable def oscX2Num1III (ω a b x : ℝ) : ℝ := -(8 / (a * b * (b - a) ^ 3)) *
  (-ω * a * b * (ω * a * b * (a + b) - (b - a)) * (ω * a * b * (a + b) - 2 * (b - a)) * x +
    (ω * a * b * (a + b) - 2 * (b - a)) * (b - a) ^ 2 + ω ^ 2 * a ^ 2 * b ^ 2 * (b - a) ^ 3)
/-- Definitional formula for `oscX2Num1III`. -/
theorem oscX2Num1III_def (ω a b : ℝ) : oscX2Num1III ω a b = fun x ↦ -(8 / (a * b * (b - a) ^ 3)) *
    (-ω * a * b * (ω * a * b * (a + b) - (b - a)) * (ω * a * b * (a + b) - 2 * (b - a)) * x +
      (ω * a * b * (a + b) - 2 * (b - a)) * (b - a) ^ 2 +
      ω ^ 2 * a ^ 2 * b ^ 2 * (b - a) ^ 3) := by rfl
/-- Pointwise formula for `oscX2Num1III`. -/
@[simp, grind =] theorem oscX2Num1III_apply (ω a b x : ℝ) : oscX2Num1III ω a b x =
    -(8 / (a * b * (b - a) ^ 3)) * (-ω * a * b * (ω * a * b * (a + b) - (b - a)) *
      (ω * a * b * (a + b) - 2 * (b - a)) * x +
      (ω * a * b * (a + b) - 2 * (b - a)) * (b - a) ^ 2 +
      ω ^ 2 * a ^ 2 * b ^ 2 * (b - a) ^ 3) := by rfl

/-- Type III `X₂`-oscillator PDM numerator `\mathcal{N}_2(x)`. -/
noncomputable def oscX2Num2III (ω a b x : ℝ) : ℝ := 128 * ω / (b - a) ^ 5 *
  (ω * a * b * (a + b) - 2 * (b - a)) *
  (ω ^ 2 * a ^ 3 * b ^ 3 - (b - a) * (ω * a * b * (a + b) - (b - a))) *
  (-(ω * a * b * (a + b) - (b - a)) * x + ω * a ^ 2 * b ^ 2)
/-- Definitional formula for `oscX2Num2III`. -/
theorem oscX2Num2III_def (ω a b : ℝ) : oscX2Num2III ω a b = fun x ↦ 128 * ω / (b - a) ^ 5 *
    (ω * a * b * (a + b) - 2 * (b - a)) *
    (ω ^ 2 * a ^ 3 * b ^ 3 - (b - a) * (ω * a * b * (a + b) - (b - a))) *
    (-(ω * a * b * (a + b) - (b - a)) * x + ω * a ^ 2 * b ^ 2) := by rfl
/-- Pointwise formula for `oscX2Num2III`. -/
@[simp, grind =] theorem oscX2Num2III_apply (ω a b x : ℝ) : oscX2Num2III ω a b x =
    128 * ω / (b - a) ^ 5 * (ω * a * b * (a + b) - 2 * (b - a)) *
      (ω ^ 2 * a ^ 3 * b ^ 3 - (b - a) * (ω * a * b * (a + b) - (b - a))) *
      (-(ω * a * b * (a + b) - (b - a)) * x + ω * a ^ 2 * b ^ 2) := by rfl

/-- Type III `X₂`-oscillator PDM denominator `\mathcal{D}(x)`. -/
noncomputable def oscX2DenomIII (ω a b x : ℝ) : ℝ := 4 / (b - a) ^ 5 *
  ((ω * a * b * (a + b) - (b - a)) *
    ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * a * (b - a)) *
    ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * b * (b - a)) +
    ω ^ 2 * a ^ 3 * b ^ 3 * (b - a) ^ 3)
/-- Definitional formula for `oscX2DenomIII`. -/
theorem oscX2DenomIII_def (ω a b : ℝ) : oscX2DenomIII ω a b = fun x ↦ 4 / (b - a) ^ 5 *
    ((ω * a * b * (a + b) - (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * a * (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * b * (b - a)) +
      ω ^ 2 * a ^ 3 * b ^ 3 * (b - a) ^ 3) := by rfl
/-- Pointwise formula for `oscX2DenomIII`. -/
@[simp, grind =] theorem oscX2DenomIII_apply (ω a b x : ℝ) : oscX2DenomIII ω a b x =
    4 / (b - a) ^ 5 * ((ω * a * b * (a + b) - (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * a * (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * b * (b - a)) +
      ω ^ 2 * a ^ 3 * b ^ 3 * (b - a) ^ 3) := by rfl

/-- Type III `X₂`-oscillator PDM rational correction `V_{\rm eff,rat}(x)`. -/
noncomputable def oscX2RatIII (ω a b x : ℝ) : ℝ :=
  oscX2Num1III ω a b x / oscX2DenomIII ω a b x +
    oscX2Num2III ω a b x / oscX2DenomIII ω a b x ^ 2
/-- Definitional formula for `oscX2RatIII`. -/
theorem oscX2RatIII_def (ω a b : ℝ) : oscX2RatIII ω a b = fun x ↦
    oscX2Num1III ω a b x / oscX2DenomIII ω a b x +
      oscX2Num2III ω a b x / oscX2DenomIII ω a b x ^ 2 := by rfl
/-- Pointwise formula for `oscX2RatIII`. -/
@[simp, grind =] theorem oscX2RatIII_apply (ω a b x : ℝ) : oscX2RatIII ω a b x =
    oscX2Num1III ω a b x / oscX2DenomIII ω a b x +
      oscX2Num2III ω a b x / oscX2DenomIII ω a b x ^ 2 := by rfl

/-- Type III `X₂`-oscillator PDM extended potential `V_{\rm eff,ext}(x)`. -/
noncomputable def oscX2PotentialIII (ω a b x : ℝ) : ℝ := oscPotential ω a b x + oscX2RatIII ω a b x
/-- Definitional formula for `oscX2PotentialIII`. -/
theorem oscX2PotentialIII_def (ω a b : ℝ) :
    oscX2PotentialIII ω a b = fun x ↦ oscPotential ω a b x + oscX2RatIII ω a b x := by rfl
/-- Pointwise formula for `oscX2PotentialIII`. -/
@[simp, grind =] theorem oscX2PotentialIII_apply (ω a b x : ℝ) :
    oscX2PotentialIII ω a b x = oscPotential ω a b x + oscX2RatIII ω a b x := by rfl

/-! ### 2. Parameter Equivalences, Denominator Positivity, and PCT Potential Identities -/

/-- Equivalence between the Type I `X₂`-Scarf I parameter regime `1 < B < A - 1` and the PDM
condition `max 2 ((b - a) / (2 * a)) < ω * a * b`. -/
theorem oscPct_scarfIX2I_params_iff {ω a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (1 < oscPctB ω a b ∧ oscPctB ω a b < oscPctA ω a b - 1) ↔
      max 2 ((b - a) / (2 * a)) < ω * a * b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctA_def, oscPctB_def, max_lt_iff]
  have halg : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - 1 - ω * a * b / 2 =
      (2 * a * (ω * a * b) - (b - a)) / (2 * (b - a)) := by
    field_simp [hba.ne']; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hgt2 : 2 < ω * a * b := by linarith
    have hpos : 0 < (2 * a * (ω * a * b) - (b - a)) / (2 * (b - a)) :=
      halg ▸ sub_pos.mpr h2
    have hnum : 0 < 2 * a * (ω * a * b) - (b - a) :=
      (div_pos_iff_of_pos_right (by positivity)).mp hpos
    exact ⟨hgt2, (div_lt_iff₀' (by positivity : 0 < 2 * a)).mpr (sub_pos.mp hnum)⟩
  · rintro ⟨hgt2, hgt⟩
    have h1 : 1 < ω * a * b / 2 := by linarith
    have hnum : 0 < 2 * a * (ω * a * b) - (b - a) :=
      sub_pos.mpr ((div_lt_iff₀' (by positivity : 0 < 2 * a)).mp hgt)
    have hpos : 0 < (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - 1 - ω * a * b / 2 :=
      halg.symm ▸ div_pos hnum (by positivity)
    exact ⟨h1, sub_pos.mp hpos⟩

/-- Equivalence between the Type II/III `X₂`-Scarf I parameter regime `0 < B < A - 3 / 2` and the
PDM condition `0 < ω ∧ (b - a) / a < ω * a * b`. -/
theorem oscPct_scarfIX2II_params_iff {ω a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (0 < oscPctB ω a b ∧ oscPctB ω a b < oscPctA ω a b - 3 / 2) ↔
      (0 < ω ∧ (b - a) / a < ω * a * b) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctA_def, oscPctB_def]
  have halg : (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - 3 / 2 - ω * a * b / 2 =
      (a * (ω * a * b) - (b - a)) / (b - a) := by
    field_simp [hba.ne']; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hω : 0 < ω := pos_of_mul_pos_left (by linarith : 0 < ω * (a * b / 2)) (by positivity)
    have hpos : 0 < (a * (ω * a * b) - (b - a)) / (b - a) := halg ▸ sub_pos.mpr h2
    have hnum : 0 < a * (ω * a * b) - (b - a) := (div_pos_iff_of_pos_right hba).mp hpos
    exact ⟨hω, (div_lt_iff₀' ha).mpr (sub_pos.mp hnum)⟩
  · rintro ⟨hω, hgt⟩
    have hnum : 0 < a * (ω * a * b) - (b - a) := sub_pos.mpr ((div_lt_iff₀' ha).mp hgt)
    have hpos : 0 < (ω * (a * b / (b - a)) * (a + b) + 1) / 2 - 3 / 2 - ω * a * b / 2 :=
      halg.symm ▸ div_pos hnum hba
    exact ⟨by positivity, sub_pos.mp hpos⟩

private lemma omega_pos_of_typeI {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) : 0 < ω :=
  pos_of_mul_pos_left (pos_of_mul_pos_left (lt_trans two_pos (max_lt_iff.mp hpar).1)
    (ha.trans hab).le) ha.le

private lemma omega_pos_of_typeII {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) : 0 < ω :=
  pos_of_mul_pos_left (pos_of_mul_pos_left (lt_trans (div_pos (sub_pos.mpr hab) ha) hpar)
    (ha.trans hab).le) ha.le

private lemma scarfIX2II_params_of_par {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) :
    0 < oscPctB ω a b ∧ oscPctB ω a b < oscPctA ω a b - 3 / 2 :=
  (oscPct_scarfIX2II_params_iff ha hab).mpr ⟨omega_pos_of_typeII ha hab hpar, hpar⟩

/-- Exact PCT identity equating `oscX2DenomI` on `[a, b]` with `scarfIX2DenomI`. -/
theorem oscX2DenomI_eq_pct {ω a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2DenomI ω a b x = scarfIX2DenomI (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  rw [oscX2DenomI_apply, scarfIX2DenomI_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
  field_simp [(sub_pos.mpr hab).ne']; ring

/-- Exact PCT identity equating `oscX2DenomII` on `[a, b]` with `scarfIX2DenomII`. -/
theorem oscX2DenomII_eq_pct {ω a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2DenomII ω a b x = scarfIX2DenomII (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  rw [oscX2DenomII_apply, scarfIX2DenomII_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
  field_simp [(sub_pos.mpr hab).ne']; ring

/-- Exact PCT identity equating `oscX2DenomIII` on `[a, b]` with `scarfIX2DenomIII`. -/
theorem oscX2DenomIII_eq_pct {ω a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2DenomIII ω a b x =
      scarfIX2DenomIII (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  rw [oscX2DenomIII_apply, scarfIX2DenomIII_apply, oscPctCoord_sin hab hx, oscPctA_def,
    oscPctB_def]
  field_simp [(sub_pos.mpr hab).ne']; ring

private lemma oscPctABar_sq_eq_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscPctABar a b ^ 2 = 1 / (a * b) := by
  rw [oscPctABar_def, div_pow, neg_one_sq, Real.sq_sqrt (mul_pos ha hb).le]

private lemma oscX2Rat_eq_pct_of_parts {a b N1 N2 D sN1 sN2 sD : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : N1 = (1 / (a * b)) * sN1) (h2 : N2 = (1 / (a * b)) * sN2) (hD : D = sD) :
    N1 / D + N2 / D ^ 2 = oscPctABar a b ^ 2 * (sN1 / sD + sN2 / sD ^ 2) := by
  rw [h1, h2, hD, oscPctABar_sq_eq_inv ha hb]; ring

/-- Exact PCT identity relating `oscX2RatI` on `[a, b]` to `scarfIX2RatI`. -/
theorem oscX2RatI_eq_pct {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2RatI ω a b x =
      oscPctABar a b ^ 2 * scarfIX2RatI (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  have hb := ha.trans hab; have hba := (sub_pos.mpr hab).ne'
  rw [oscX2RatI_apply, scarfIX2RatI_apply]
  refine oscX2Rat_eq_pct_of_parts ha hb ?_ ?_ (oscX2DenomI_eq_pct hab hx)
  · rw [oscX2Num1I_apply, scarfIX2Num1I_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring
  · rw [oscX2Num2I_apply, scarfIX2Num2I_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring

/-- Exact PCT identity relating `oscX2RatII` on `[a, b]` to `scarfIX2RatII`. -/
theorem oscX2RatII_eq_pct {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2RatII ω a b x =
      oscPctABar a b ^ 2 * scarfIX2RatII (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  have hb := ha.trans hab; have hba := (sub_pos.mpr hab).ne'
  rw [oscX2RatII_apply, scarfIX2RatII_apply]
  refine oscX2Rat_eq_pct_of_parts ha hb ?_ ?_ (oscX2DenomII_eq_pct hab hx)
  · rw [oscX2Num1II_apply, scarfIX2Num1II_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring
  · rw [oscX2Num2II_apply, scarfIX2Num2II_apply, oscPctCoord_sin hab hx, oscPctA_def, oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring

/-- Exact PCT identity relating `oscX2RatIII` on `[a, b]` to `scarfIX2RatIII`. -/
theorem oscX2RatIII_eq_pct {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Icc a b) :
    oscX2RatIII ω a b x =
      oscPctABar a b ^ 2 *
        scarfIX2RatIII (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) := by
  have hb := ha.trans hab; have hba := (sub_pos.mpr hab).ne'
  rw [oscX2RatIII_apply, scarfIX2RatIII_apply]
  refine oscX2Rat_eq_pct_of_parts ha hb ?_ ?_ (oscX2DenomIII_eq_pct hab hx)
  · rw [oscX2Num1III_apply, scarfIX2Num1III_apply, oscPctCoord_sin hab hx, oscPctA_def,
      oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring
  · rw [oscX2Num2III_apply, scarfIX2Num2III_apply, oscPctCoord_sin hab hx, oscPctA_def,
      oscPctB_def]
    field_simp [ha.ne', hb.ne', hba]; ring

/-- Strict positivity of `oscX2DenomI ω a b x` on `[a, b]` under `max 2 ((b - a) / (2 * a)) <
ω * a * b`. -/
theorem oscX2DenomI_pos {ω a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (hx : x ∈ Icc a b) :
    0 < oscX2DenomI ω a b x := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  rw [oscX2DenomI_eq_pct hab hx]; exact scarfIX2DenomI_pos hB hBA (oscPctCoord a b x)

/-- Strict positivity of `oscX2DenomII ω a b x` for all `x : ℝ` under `(b - a) / a < ω * a * b`. -/
theorem oscX2DenomII_pos {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (x : ℝ) : 0 < oscX2DenomII ω a b x := by
  have hb := ha.trans hab; have hba := sub_pos.mpr hab
  have hω := omega_pos_of_typeII ha hab hpar
  have h1 : 0 < ω * a ^ 2 * b - (b - a) := by
    have := (div_lt_iff₀ ha).mp hpar; linarith [show ω * a * b * a = ω * a ^ 2 * b by ring]
  rw [oscX2DenomII_apply, show (ω * a * b + 1) * ((ω * a * b + 2) * x - 2 * a) *
      ((ω * a * b + 2) * x - 2 * b) + ω ^ 2 * a ^ 3 * b ^ 3 =
    (ω * a * b + 1) * ((ω * a * b + 2) * x - (a + b)) ^ 2 +
      (ω * a ^ 2 * b - (b - a)) * (ω * a * b ^ 2 + (b - a)) by ring]
  exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (sq_nonneg _)) (mul_pos h1 (by positivity)))

/-- Strict positivity of `oscX2DenomIII ω a b x` for all `x : ℝ` under `(b - a) / a < ω * a * b`. -/
theorem oscX2DenomIII_pos {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (x : ℝ) : 0 < oscX2DenomIII ω a b x := by
  have hb := ha.trans hab; have hba := sub_pos.mpr hab
  have hω := omega_pos_of_typeII ha hab hpar
  have h1 : 0 < ω * a ^ 2 * b - (b - a) := by
    have := (div_lt_iff₀ ha).mp hpar; linarith [show ω * a * b * a = ω * a ^ 2 * b by ring]
  have h2 : 0 < ω * a * b ^ 2 - (b - a) := by
    have : ω * a ^ 2 * b < ω * a * b ^ 2 := by nlinarith [mul_pos hω (mul_pos ha hb)]
    linarith
  have h3 : 0 < ω * a * b * (a + b) - (b - a) := by
    linarith [show ω * a * b * (a + b) - (b - a) = ω * a ^ 2 * b + (ω * a * b ^ 2 - (b - a)) by
      ring]
  rw [oscX2DenomIII_apply, show (ω * a * b * (a + b) - (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * a * (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + 2 * b * (b - a)) +
      ω ^ 2 * a ^ 3 * b ^ 3 * (b - a) ^ 3 =
    (ω * a * b * (a + b) - (b - a)) *
      ((ω * a * b * (a + b) - 2 * (b - a)) * x - 2 * ω * a ^ 2 * b ^ 2 + (a + b) * (b - a)) ^ 2 +
      (b - a) ^ 3 * ((ω * a ^ 2 * b - (b - a)) * (ω * a * b ^ 2 - (b - a))) by ring]
  exact mul_pos (by positivity)
    (add_pos_of_nonneg_of_pos (mul_nonneg h3.le (sq_nonneg _))
      (mul_pos (pow_pos hba 3) (mul_pos h1 h2)))

private lemma pctPotential_oscX2_aux {ω a b x : ℝ} {U_ext U R_ext R : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b)
    (hU : U_ext (oscPctCoord a b x) =
      scarfIPotential (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) + U (oscPctCoord a b x))
    (hR_ext : R_ext x = oscPotential ω a b x + R x)
    (hR : R x = oscPctABar a b ^ 2 * U (oscPctCoord a b x)) :
    pctPotential (oscMass a b) U_ext (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x =
      R_ext x := by
  rw [pctPotential_apply, hU, hR_ext, ← pctPotential_osc_eq ha hab hx, pctPotential_apply, hR]
  ring

/-- Exact PCT potential matching for Type I on `(a, b)`. -/
theorem pctPotential_oscX2I_eq {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    pctPotential (oscMass a b) (scarfIX2PotentialI (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x = oscX2PotentialI ω a b x :=
  pctPotential_oscX2_aux ha hab hx (scarfIX2PotentialI_apply _ _ _) (oscX2PotentialI_apply _ _ _ _)
    (oscX2RatI_eq_pct ha hab (Ioo_subset_Icc_self hx))

/-- Exact PCT potential matching for Type II on `(a, b)`. -/
theorem pctPotential_oscX2II_eq {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    pctPotential (oscMass a b) (scarfIX2PotentialII (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x = oscX2PotentialII ω a b x :=
  pctPotential_oscX2_aux ha hab hx (scarfIX2PotentialII_apply _ _ _)
    (oscX2PotentialII_apply _ _ _ _) (oscX2RatII_eq_pct ha hab (Ioo_subset_Icc_self hx))

/-- Exact PCT potential matching for Type III on `(a, b)`. -/
theorem pctPotential_oscX2III_eq {ω a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    pctPotential (oscMass a b) (scarfIX2PotentialIII (oscPctA ω a b) (oscPctB ω a b))
        (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) x = oscX2PotentialIII ω a b x :=
  pctPotential_oscX2_aux ha hab hx (scarfIX2PotentialIII_apply _ _ _)
    (oscX2PotentialIII_apply _ _ _ _) (oscX2RatIII_eq_pct ha hab (Ioo_subset_Icc_self hx))

/-! ### 3. Spectrum `oscEnergyZ` and Normalized Eigenfunctions `oscX2Wave*` -/

/-- Integer-indexed energy spectrum `E_n`, agreeing with `oscEnergy ω a b k` at `n = k` and
giving the Type III ground-state energy `E_{-2}` at `n = -2`. -/
noncomputable def oscEnergyZ (ω a b : ℝ) (n : ℤ) : ℝ :=
  (b + a) / (b - a) * ω * ((n : ℝ) + 1 / 2) + (n : ℝ) * ((n : ℝ) + 1) / (a * b) +
    ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2
/-- Definitional formula for `oscEnergyZ`. -/
theorem oscEnergyZ_def (ω a b : ℝ) (n : ℤ) : oscEnergyZ ω a b n =
    (b + a) / (b - a) * ω * ((n : ℝ) + 1 / 2) + (n : ℝ) * ((n : ℝ) + 1) / (a * b) +
      ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2 := by rfl
/-- Pointwise formula for `oscEnergyZ`. -/
@[simp, grind =] theorem oscEnergyZ_apply (ω a b : ℝ) (n : ℤ) : oscEnergyZ ω a b n =
    (b + a) / (b - a) * ω * ((n : ℝ) + 1 / 2) + (n : ℝ) * ((n : ℝ) + 1) / (a * b) +
      ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2 := by rfl

/-- Coincidence of `oscEnergyZ` with `oscEnergy` on nonnegative integers. -/
theorem oscEnergyZ_natCast (ω a b : ℝ) (n : ℕ) :
    oscEnergyZ ω a b (n : ℤ) = oscEnergy ω a b n := by simp [oscEnergy_def]

/-- Type III ground-state energy `E_{-2}` evaluated at `n = -2`. -/
theorem oscEnergyZ_neg_two (ω a b : ℝ) : oscEnergyZ ω a b (-2) =
    (b + a) / (b - a) * ω * (-3 / 2) + 2 / (a * b) + ω ^ 2 * (a ^ 2 * b ^ 2) / (b - a) ^ 2 := by
  rw [oscEnergyZ_def]; norm_num

/-- Exact integer-indexed PCT energy matching `aBar^2 * ε_n + cBar = E_n`. -/
theorem oscPctABar_sq_mul_scarfIEnergyZ_add_cBar_eq (ω : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (n : ℤ) :
    oscPctABar a b ^ 2 * scarfIEnergyZ (oscPctA ω a b) n + oscPctCBar ω a b =
      oscEnergyZ ω a b n := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  rw [oscPctABar_sq_eq_inv ha hb, scarfIEnergyZ_apply, oscPctA_def, oscPctCBar_def,
    oscEnergyZ_def]
  field_simp [ha.ne', hb.ne', hba.ne']; ring

/-- Normalized `n`-th Type I `X₂`-oscillator PDM eigenfunction `ψ_n^I(x)` (`n : ℕ`). -/
noncomputable def oscX2WaveI (ω a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  pctWave (oscMass a b) (scarfIX2WaveI (oscPctA ω a b) (oscPctB ω a b) n)
    (oscPctCoord a b) (oscPctLam a b) x
/-- Definitional formula for `oscX2WaveI`. -/
theorem oscX2WaveI_def (ω a b : ℝ) (n : ℕ) : oscX2WaveI ω a b n =
    pctWave (oscMass a b) (scarfIX2WaveI (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) := by rfl
/-- Pointwise formula for `oscX2WaveI`. -/
@[simp, grind =] theorem oscX2WaveI_apply (ω a b : ℝ) (n : ℕ) (x : ℝ) : oscX2WaveI ω a b n x =
    pctWave (oscMass a b) (scarfIX2WaveI (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) x := by rfl

/-- Normalized `n`-th Type II `X₂`-oscillator PDM eigenfunction `ψ_n^{II}(x)` (`n : ℕ`). -/
noncomputable def oscX2WaveII (ω a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  pctWave (oscMass a b) (scarfIX2WaveII (oscPctA ω a b) (oscPctB ω a b) n)
    (oscPctCoord a b) (oscPctLam a b) x
/-- Definitional formula for `oscX2WaveII`. -/
theorem oscX2WaveII_def (ω a b : ℝ) (n : ℕ) : oscX2WaveII ω a b n =
    pctWave (oscMass a b) (scarfIX2WaveII (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) := by rfl
/-- Pointwise formula for `oscX2WaveII`. -/
@[simp, grind =] theorem oscX2WaveII_apply (ω a b : ℝ) (n : ℕ) (x : ℝ) : oscX2WaveII ω a b n x =
    pctWave (oscMass a b) (scarfIX2WaveII (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) x := by rfl

/-- Normalized `n`-th Type III `X₂`-oscillator PDM eigenfunction `ψ_n^{III}(x)` (`n : ℤ`). -/
noncomputable def oscX2WaveIII (ω a b : ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  pctWave (oscMass a b) (scarfIX2WaveIII (oscPctA ω a b) (oscPctB ω a b) n)
    (oscPctCoord a b) (oscPctLam a b) x
/-- Definitional formula for `oscX2WaveIII`. -/
theorem oscX2WaveIII_def (ω a b : ℝ) (n : ℤ) : oscX2WaveIII ω a b n =
    pctWave (oscMass a b) (scarfIX2WaveIII (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) := by rfl
/-- Pointwise formula for `oscX2WaveIII`. -/
@[simp, grind =] theorem oscX2WaveIII_apply (ω a b : ℝ) (n : ℤ) (x : ℝ) : oscX2WaveIII ω a b n x =
    pctWave (oscMass a b) (scarfIX2WaveIII (oscPctA ω a b) (oscPctB ω a b) n)
      (oscPctCoord a b) (oscPctLam a b) x := by rfl

private lemma contDiffAt_pctWave_osc {a b x : ℝ} {φ : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) (hφ : ContDiffAt ℝ 2 φ (oscPctCoord a b x)) :
    ContDiffAt ℝ 2 (pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b)) x := by
  have hfn : pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b) = fun t ↦
      oscPctLam a b * oscMass a b t ^ (1 / 4 : ℝ) * φ (oscPctCoord a b t) :=
    funext fun t ↦ pctWave_apply _ _ _ _ t
  rw [hfn]
  exact (contDiffAt_const.mul
      ((contDiffAt_oscMass a b (k := 2) hx).rpow_const_of_ne (oscMass_pos ha hab hx).ne')).mul
    (hφ.comp x (contDiffAt_oscPctCoord a b hx))

/-- Smoothness (`C^2`) of `oscX2WaveI` on `(a, b)`. -/
theorem contDiffAt_oscX2WaveI {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (oscX2WaveI ω a b n) x := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  exact contDiffAt_pctWave_osc ha hab hx
    (contDiffAt_scarfIX2WaveI hB hBA n (oscPctCoord_mem_Ioo hx))

/-- Smoothness (`C^2`) of `oscX2WaveII` on `(a, b)`. -/
theorem contDiffAt_oscX2WaveII {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (oscX2WaveII ω a b n) x := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  exact contDiffAt_pctWave_osc ha hab hx
    (contDiffAt_scarfIX2WaveII hB hBA n (oscPctCoord_mem_Ioo hx))

/-- Smoothness (`C^2`) of `oscX2WaveIII` on `(a, b)` for `n = -2` or `1 ≤ n`. -/
theorem contDiffAt_oscX2WaveIII {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) {x : ℝ} (hx : x ∈ Ioo a b) :
    ContDiffAt ℝ 2 (oscX2WaveIII ω a b n) x := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  exact contDiffAt_pctWave_osc ha hab hx
    (contDiffAt_scarfIX2WaveIII hB hBA hn (oscPctCoord_mem_Ioo hx))

/-! ### 4. PDM Schrödinger Equations, Boundary Vanishing, and `L²(a, b)` Orthonormality -/

private lemma pdmSchrodingerOp_oscX2_aux {ω a b ε E x : ℝ} {U V φ : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b)
    (hφ_cd : ContDiffAt ℝ 2 φ (oscPctCoord a b x))
    (heig : schrodingerOp U φ (oscPctCoord a b x) = ε * φ (oscPctCoord a b x))
    (hE : oscPctABar a b ^ 2 * ε + oscPctCBar ω a b = E)
    (hV : ∀ t ∈ Ioo a b,
      pctPotential (oscMass a b) U (oscPctCoord a b) (oscPctABar a b) (oscPctCBar ω a b) t =
        V t) :
    pdmSchrodingerOp (oscMass a b) V
        (pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b)) x =
      E * pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b) x := by
  have hdu : deriv (oscPctCoord a b) =ᶠ[𝓝 x]
      fun t ↦ oscPctABar a b * Real.sqrt (oscMass a b t) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ (hasDerivAt_oscPctCoord ha hab ht).deriv
  have hpct := pdmSchrodingerOp_pctWave_eigen (contDiffAt_oscMass a b hx) (oscMass_pos ha hab hx)
    (contDiffAt_oscPctCoord a b hx) hdu hφ_cd heig
    (cBar := oscPctCBar ω a b) (lam := oscPctLam a b)
  rw [hE, pdmSchrodingerOp_congr EventuallyEq.rfl
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hV) EventuallyEq.rfl] at hpct
  exact hpct

/-- **Type I PDM Schrödinger Eigenvalue Theorem**: `oscX2WaveI ω a b n` solves the
BenDaniel–Duke PDM Schrödinger equation with potential `oscX2PotentialI ω a b` and eigenvalue
`oscEnergy ω a b n`. -/
theorem pdmSchrodingerOp_oscX2WaveI {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pdmSchrodingerOp (oscMass a b) (oscX2PotentialI ω a b) (oscX2WaveI ω a b n) x =
      oscEnergy ω a b n * oscX2WaveI ω a b n x := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  have hu := oscPctCoord_mem_Ioo hx
  exact pdmSchrodingerOp_oscX2_aux ha hab hx (contDiffAt_scarfIX2WaveI hB hBA n hu)
    (schrodingerOp_scarfIX2WaveI hB hBA n hu)
    (oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq ω ha hab n)
    (fun _ ht ↦ pctPotential_oscX2I_eq ha hab ht)

/-- **Type II PDM Schrödinger Eigenvalue Theorem**: `oscX2WaveII ω a b n` solves the
BenDaniel–Duke PDM Schrödinger equation with potential `oscX2PotentialII ω a b` and eigenvalue
`oscEnergy ω a b n`. -/
theorem pdmSchrodingerOp_oscX2WaveII {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    pdmSchrodingerOp (oscMass a b) (oscX2PotentialII ω a b) (oscX2WaveII ω a b n) x =
      oscEnergy ω a b n * oscX2WaveII ω a b n x := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  have hu := oscPctCoord_mem_Ioo hx
  exact pdmSchrodingerOp_oscX2_aux ha hab hx (contDiffAt_scarfIX2WaveII hB hBA n hu)
    (schrodingerOp_scarfIX2WaveII hB hBA n hu)
    (oscPctABar_sq_mul_scarfIEnergy_add_cBar_eq ω ha hab n)
    (fun _ ht ↦ pctPotential_oscX2II_eq ha hab ht)

/-- **Type III PDM Schrödinger Eigenvalue Theorem**: `oscX2WaveIII ω a b n` solves
the BenDaniel–Duke PDM Schrödinger equation with potential `oscX2PotentialIII ω a b` and
eigenvalue `oscEnergyZ ω a b n` for `n = -2` or `1 ≤ n`. -/
theorem pdmSchrodingerOp_oscX2WaveIII {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) {x : ℝ} (hx : x ∈ Ioo a b) :
    pdmSchrodingerOp (oscMass a b) (oscX2PotentialIII ω a b) (oscX2WaveIII ω a b n) x =
      oscEnergyZ ω a b n * oscX2WaveIII ω a b n x := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  have hu := oscPctCoord_mem_Ioo hx
  exact pdmSchrodingerOp_oscX2_aux ha hab hx (contDiffAt_scarfIX2WaveIII hB hBA hn hu)
    (schrodingerOp_scarfIX2WaveIII hB hBA hn hu)
    (oscPctABar_sq_mul_scarfIEnergyZ_add_cBar_eq ω ha hab n)
    (fun _ ht ↦ pctPotential_oscX2III_eq ha hab ht)

/-! #### Private Boundary-Vanishing Helpers -/

private lemma sin_mem_Ioo_pi {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin u ∈ Ioo (-1 : ℝ) 1 := Real.sinPartialHomeomorph.map_source' hu
private lemma one_sub_sin_pos_pi {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 - Real.sin u := sub_pos.mpr (sin_mem_Ioo_pi hu).2
private lemma one_add_sin_pos_pi {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 + Real.sin u := by linarith [(sin_mem_Ioo_pi hu).1]

private lemma cos_eq_rpow_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos u = (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (1 / 2 : ℝ) := by
  have hc := Real.cos_pos_of_mem_Ioo hu
  have h1 := one_sub_sin_pos_pi hu; have h2 := one_add_sin_pos_pi hu
  have hsq : Real.cos u ^ 2 = (1 - Real.sin u) * (1 + Real.sin u) := by
    linarith [Real.sin_sq_add_cos_sq u]
  calc Real.cos u = (Real.cos u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hc.le]; norm_num
    _ = ((1 - Real.sin u) * (1 + Real.sin u)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_two, hsq]
    _ = _ := Real.mul_rpow h1.le h2.le

private lemma scarfIGround_shift_rpow {A B p q : ℝ} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    scarfIGround (A + p) (B + q) u = scarfIGround A B u *
      ((1 - Real.sin u) ^ ((p - q) / 2) * (1 + Real.sin u) ^ ((p + q) / 2)) := by
  have h1 := one_sub_sin_pos_pi hu; have h2 := one_add_sin_pos_pi hu
  rw [scarfIGround_def, scarfIGround_def,
    show (A + p - (B + q)) / 2 = (A - B) / 2 + (p - q) / 2 by ring,
    show (A + p + (B + q)) / 2 = (A + B) / 2 + (p + q) / 2 by ring,
    Real.rpow_add h1, Real.rpow_add h2]; ring

private lemma rpow_cancel_half {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) :
    a * (b ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) * (d * b / (b ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ))) =
      a * d := by
  have hb1 : b ^ (-(1 / 2 : ℝ)) * b = b ^ (1 / 2 : ℝ) := by
    calc b ^ (-(1 / 2 : ℝ)) * b = b ^ (-(1 / 2 : ℝ)) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = b ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hb]; norm_num
  have hb0 : b ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hc0 : c ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  calc _ = a * d * ((b ^ (-(1 / 2 : ℝ)) * b) / b ^ (1 / 2 : ℝ)) *
          (c ^ (1 / 2 : ℝ) / c ^ (1 / 2 : ℝ)) := by ring
    _ = a * d := by rw [hb1, div_self hb0, div_self hc0]; ring

private lemma rpow_mul_cos_half {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    a * (b ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) * (b ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) = a * c := by
  have hb1 : b ^ (-(1 / 2 : ℝ)) * b ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hb]; norm_num
  have hc1 : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by rw [← Real.rpow_add hc]; norm_num
  calc _ = a * (b ^ (-(1 / 2 : ℝ)) * b ^ (1 / 2 : ℝ)) *
          (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) := by ring
    _ = a * c := by rw [hb1, hc1, mul_one]

private lemma hasDerivAt_scarfIGround' (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (scarfIGround A B) ((B - A * Real.sin u) / Real.cos u * scarfIGround A B u) u := by
  have h1 := one_sub_sin_pos_pi hu; have h2 := one_add_sin_pos_pi hu
  have hc := Real.cos_pos_of_mem_Ioo hu
  rw [show scarfIGround A B = fun t ↦ (1 - Real.sin t) ^ ((A - B) / 2) *
    (1 + Real.sin t) ^ ((A + B) / 2) from funext (scarfIGround_def A B)]
  refine ((((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_sin u)).rpow_const
    (Or.inl h1.ne')).fun_mul (((hasDerivAt_const u (1 : ℝ)).fun_add
    (Real.hasDerivAt_sin u)).rpow_const (Or.inl h2.ne'))).congr_deriv ?_
  dsimp only; rw [Real.rpow_sub h1, Real.rpow_one, Real.rpow_sub h2, Real.rpow_one]
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  field_simp [h1.ne', h2.ne', hc.ne']; linear_combination (2 * (B - A * Real.sin u)) * hcs

private noncomputable def quadSin (c₂ c₁ c₀ c₃ u : ℝ) : ℝ := c₂ * (c₁ * Real.sin u - c₀) ^ 2 + c₃
private noncomputable def quadDeriv (c₂ c₁ c₀ z : ℝ) : ℝ := 2 * c₂ * c₁ * (c₁ * z - c₀)

private lemma hasDerivAt_quadSin (c₂ c₁ c₀ c₃ u : ℝ) :
    HasDerivAt (quadSin c₂ c₁ c₀ c₃) (Real.cos u * quadDeriv c₂ c₁ c₀ (Real.sin u)) u :=
  ((((((Real.hasDerivAt_sin u).const_mul c₁).sub_const c₀).pow 2).const_mul c₂).add_const
    c₃).congr_deriv (by simp only [quadDeriv]; ring)

private lemma darbouxTransform_scarfIGround_mul_quad_bound
    {A B A1 B1 A2 B2 c₂ c₁ c₀ c₃ : ℝ} {K L : ℝ → ℝ} (n : ℕ)
    (hDpos : ∀ t : ℝ, 0 < quadSin c₂ c₁ c₀ c₃ t)
    (hK_cont : Continuous K) (hL_cont : Continuous L)
    (hK_eq : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      scarfIGround A2 B2 u * (((B2 - B1) - (A2 - A1) * Real.sin u) / Real.cos u) =
        scarfIGround A B u * K u)
    (hL_eq : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      scarfIGround A2 B2 u * Real.cos u = scarfIGround A B u * L u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |darbouxTransform (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t)
          (scarfIWave A2 B2 n) u| ≤ C * scarfIGround A B u := by
  let P := jacobiPoly ℝ (A2 - B2 - 1 / 2) (A2 + B2 - 1 / 2) n; let N := scarfINorm A2 B2 n
  let R : ℝ → ℝ := fun u ↦ N * (K u * P.eval (Real.sin u) + L u *
    (P.derivative.eval (Real.sin u) -
      quadDeriv c₂ c₁ c₀ (Real.sin u) / quadSin c₂ c₁ c₀ c₃ u * P.eval (Real.sin u)))
  have hD_cont : Continuous (quadSin c₂ c₁ c₀ c₃) := (continuous_const.mul
    (((continuous_const.mul Real.continuous_sin).sub continuous_const).pow 2)).add continuous_const
  have hD'_cont : Continuous (fun u ↦ quadDeriv c₂ c₁ c₀ (Real.sin u)) :=
    continuous_const.mul ((continuous_const.mul Real.continuous_sin).sub continuous_const)
  have hR_cont : Continuous R := continuous_const.mul
    ((hK_cont.mul (P.continuous.comp Real.continuous_sin)).add
      (hL_cont.mul ((P.derivative.continuous.comp Real.continuous_sin).sub
        ((hD'_cont.div hD_cont fun t ↦ (hDpos t).ne').mul
          (P.continuous.comp Real.continuous_sin)))))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hR_cont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  have hc := Real.cos_pos_of_mem_Ioo hu
  have hφ1_ne : scarfIGround A1 B1 u ≠ 0 := (scarfIGround_pos A1 B1 hu).ne'
  have hDne : quadSin c₂ c₁ c₀ c₃ u ≠ 0 := (hDpos u).ne'
  have hχ_ne : (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t) u ≠ 0 :=
    mul_ne_zero hφ1_ne hDne
  have hd_χ := (hasDerivAt_scarfIGround' A1 B1 hu).fun_mul (hasDerivAt_quadSin c₂ c₁ c₀ c₃ u)
  have hd_ψ : HasDerivAt (scarfIWave A2 B2 n)
      ((N * ((B2 - A2 * Real.sin u) / Real.cos u * scarfIGround A2 B2 u)) * P.eval (Real.sin u) +
        (N * scarfIGround A2 B2 u) * (P.derivative.eval (Real.sin u) * Real.cos u)) u := by
    rw [show scarfIWave A2 B2 n = fun t ↦ (N * scarfIGround A2 B2 t) * P.eval (Real.sin t) from
      funext (scarfIWave_def A2 B2 n)]
    exact ((hasDerivAt_scarfIGround' A2 B2 hu).const_mul N).fun_mul
      ((P.hasDerivAt (Real.sin u)).comp u (Real.hasDerivAt_sin u))
  have hKL : scarfIGround A2 B2 u * (((B2 - B1) - (A2 - A1) * Real.sin u) / Real.cos u) -
      scarfIGround A2 B2 u * Real.cos u *
        (quadDeriv c₂ c₁ c₀ (Real.sin u) / quadSin c₂ c₁ c₀ c₃ u) =
      scarfIGround A B u * (K u - L u * (quadDeriv c₂ c₁ c₀ (Real.sin u) /
        quadSin c₂ c₁ c₀ c₃ u)) := by rw [mul_sub, ← mul_assoc, hK_eq u hu, hL_eq u hu]
  have h1 : (B2 - A2 * Real.sin u) / Real.cos u * scarfIGround A2 B2 u -
      ((B1 - A1 * Real.sin u) / Real.cos u * scarfIGround A1 B1 u * quadSin c₂ c₁ c₀ c₃ u +
        scarfIGround A1 B1 u * (Real.cos u * quadDeriv c₂ c₁ c₀ (Real.sin u))) /
      (scarfIGround A1 B1 u * quadSin c₂ c₁ c₀ c₃ u) * scarfIGround A2 B2 u =
      scarfIGround A B u * (K u - L u * (quadDeriv c₂ c₁ c₀ (Real.sin u) /
        quadSin c₂ c₁ c₀ c₃ u)) := by rw [← hKL]; field_simp [hc.ne', hφ1_ne, hDne]; ring
  have hdt : darbouxTransform (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t)
      (scarfIWave A2 B2 n) u = scarfIGround A B u * R u := by
    rw [@darbouxTransform_eq_sub (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t)
      (scarfIWave A2 B2 n) u hχ_ne, hd_ψ.deriv, hd_χ.deriv, scarfIWave_def]
    dsimp only [R]; linear_combination P.eval (Real.sin u) * N * h1 +
      P.derivative.eval (Real.sin u) * N * hL_eq u hu
  rw [hdt, abs_mul, abs_of_pos (scarfIGround_pos A B hu)]
  exact ((mul_le_mul_of_nonneg_left ((hC₀ u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _))
    (scarfIGround_pos A B hu).le)).trans_eq (mul_comm _ _)

private lemma abs_const_mul_bound {A B c C₀ : ℝ} {f g : ℝ → ℝ} (hC₀ : 0 ≤ C₀)
    (hfg : ∀ u, f u = c * g u)
    (hbd : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), |g u| ≤ C₀ * scarfIGround A B u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), |f u| ≤ C * scarfIGround A B u :=
  ⟨|c| * C₀, mul_nonneg (abs_nonneg _) hC₀, fun u hu ↦ by
    rw [hfg u, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbd u hu) (abs_nonneg _)).trans_eq (by ring)⟩

private lemma scarfIX2WaveI_bound {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |scarfIX2WaveI A B n u| ≤ C * scarfIGround A B u := by
  have hseed : scarfIX2SeedI A B = fun t ↦ scarfIGround (-B - 1 / 2) (1 / 2 - A) t *
      quadSin (2 * B - 1) (2 * B - 2) (2 * A - 1)
        (-((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3))) t := by
    ext t; rw [scarfIX2SeedI_apply, scarfIGround_def, quadSin, scarfIX2DenomI_apply,
      show (-B - 1 / 2 - (1 / 2 - A)) / 2 = (A - B - 1) / 2 by ring,
      show (-B - 1 / 2 + (1 / 2 - A)) / 2 = -(A + B) / 2 by ring]; ring
  have hDpos : ∀ t : ℝ, 0 < quadSin (2 * B - 1) (2 * B - 2) (2 * A - 1)
      (-((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3))) t := fun t ↦ by
    simpa only [quadSin, scarfIX2DenomI_apply, sub_eq_add_neg] using scarfIX2DenomI_pos hB hBA t
  have hsh : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIGround A (B + 1) u =
      scarfIGround A B u * ((1 - Real.sin u) ^ (-(1 / 2 : ℝ)) *
        (1 + Real.sin u) ^ (1 / 2 : ℝ)) := fun u hu ↦ by
    have h := scarfIGround_shift_rpow (A := A) (B := B) (p := 0) (q := 1) hu
    norm_num at h ⊢; exact h
  obtain ⟨C₀, hC₀, hbd⟩ := darbouxTransform_scarfIGround_mul_quad_bound
    (A := A) (B := B) (A1 := -B - 1 / 2) (B1 := 1 / 2 - A) (A2 := A) (B2 := B + 1)
    (K := fun _ ↦ A + B + 1 / 2) (L := fun u ↦ 1 + Real.sin u) n hDpos
    continuous_const (continuous_const.add Real.continuous_sin)
    (fun u hu ↦ by
      rw [hsh u hu, show (B + 1 - (1 / 2 - A)) - (A - (-B - 1 / 2)) * Real.sin u =
          (A + B + 1 / 2) * (1 - Real.sin u) by ring, cos_eq_rpow_of_mem_Ioo hu]
      exact rpow_cancel_half (one_sub_sin_pos_pi hu) (one_add_sin_pos_pi hu))
    (fun u hu ↦ by
      rw [hsh u hu, cos_eq_rpow_of_mem_Ioo hu]
      exact rpow_mul_cos_half (one_sub_sin_pos_pi hu) (one_add_sin_pos_pi hu))
  exact abs_const_mul_bound hC₀ (fun u ↦ by rw [scarfIX2WaveI_apply, hseed]) hbd

private lemma scarfIX2WaveII_bound {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |scarfIX2WaveII A B n u| ≤ C * scarfIGround A B u := by
  have hseed : scarfIX2SeedII A B = fun t ↦ scarfIGround (B - 1 / 2) (A - 1 / 2) t *
      quadSin (2 * B + 1) (2 * B + 2) (2 * A - 1)
        ((2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)) t := by
    ext t; rw [scarfIX2SeedII_apply, scarfIGround_def, quadSin, scarfIX2DenomII_apply,
      show (B - 1 / 2 - (A - 1 / 2)) / 2 = -(A - B) / 2 by ring,
      show (B - 1 / 2 + (A - 1 / 2)) / 2 = (A + B - 1) / 2 by ring]
  have hDpos : ∀ t : ℝ, 0 < quadSin (2 * B + 1) (2 * B + 2) (2 * A - 1)
      ((2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)) t := fun t ↦ by
    simpa only [quadSin, scarfIX2DenomII_apply] using scarfIX2DenomII_pos hB hBA t
  have hsh : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIGround A (B - 1) u =
      scarfIGround A B u * ((1 + Real.sin u) ^ (-(1 / 2 : ℝ)) *
        (1 - Real.sin u) ^ (1 / 2 : ℝ)) := fun u hu ↦ by
    have h := scarfIGround_shift_rpow (A := A) (B := B) (p := 0) (q := -1) hu
    rw [zero_add, ← sub_eq_add_neg, mul_comm ((1 - Real.sin u) ^ _)] at h; norm_num at h ⊢; exact h
  obtain ⟨C₀, hC₀, hbd⟩ := darbouxTransform_scarfIGround_mul_quad_bound
    (A := A) (B := B) (A1 := B - 1 / 2) (B1 := A - 1 / 2) (A2 := A) (B2 := B - 1)
    (K := fun _ ↦ -(A - B + 1 / 2)) (L := fun u ↦ 1 - Real.sin u) n hDpos
    continuous_const (continuous_const.sub Real.continuous_sin)
    (fun u hu ↦ by
      rw [hsh u hu, show (B - 1 - (A - 1 / 2)) - (A - (B - 1 / 2)) * Real.sin u =
          -(A - B + 1 / 2) * (1 + Real.sin u) by ring, cos_eq_rpow_of_mem_Ioo hu,
        mul_comm ((1 - Real.sin u) ^ _)]
      exact rpow_cancel_half (one_add_sin_pos_pi hu) (one_sub_sin_pos_pi hu))
    (fun u hu ↦ by
      rw [hsh u hu, cos_eq_rpow_of_mem_Ioo hu, mul_comm ((1 - Real.sin u) ^ _)]
      exact rpow_mul_cos_half (one_add_sin_pos_pi hu) (one_sub_sin_pos_pi hu))
  exact abs_const_mul_bound hC₀ (fun u ↦ by rw [scarfIX2WaveII_apply, hseed]) hbd

private lemma scarfIX2WaveIII_bound {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {n : ℤ}
    (hn : n = -2 ∨ 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |scarfIX2WaveIII A B n u| ≤ C * scarfIGround A B u := by
  rcases hn with rfl | h1
  · have hD_cont : Continuous (scarfIX2DenomIII A B) := by
      rw [show scarfIX2DenomIII A B = fun u ↦ (2 * A - 2) *
          ((2 * A - 3) * Real.sin u - 2 * B) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3) from
        funext (scarfIX2DenomIII_apply A B)]
      exact (continuous_const.mul (((continuous_const.mul Real.continuous_sin).sub
        continuous_const).pow 2)).add continuous_const
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_const.div hD_cont fun u ↦ (scarfIX2DenomIII_pos hB hBA u).ne').continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
    rw [scarfIX2WaveIII_neg_two, scarfIX2GroundUnnormIII_eq_div,
      show scarfIX2GroundNormIII A B * (scarfIGround A B u / scarfIX2DenomIII A B u) =
        scarfIGround A B u * (scarfIX2GroundNormIII A B / scarfIX2DenomIII A B u) by ring,
      abs_mul, abs_of_pos (scarfIGround_pos A B hu)]
    exact ((mul_le_mul_of_nonneg_left ((hC₀ u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _))
      (scarfIGround_pos A B hu).le)).trans_eq (mul_comm _ _)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have hseed : scarfIX2SeedIII A B = fun t ↦ scarfIGround (-A) (-B) t *
        quadSin (2 * A - 2) (2 * A - 3) (2 * B)
          ((2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)) t := by
      ext t; rw [scarfIX2SeedIII_apply, scarfIGround_def, quadSin, scarfIX2DenomIII_apply,
        show (-A - (-B)) / 2 = -(A - B) / 2 by ring, show (-A + (-B)) / 2 = -(A + B) / 2 by ring]
    have hDpos : ∀ t : ℝ, 0 < quadSin (2 * A - 2) (2 * A - 3) (2 * B)
        ((2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)) t := fun t ↦ by
      simpa only [quadSin, scarfIX2DenomIII_apply] using scarfIX2DenomIII_pos hB hBA t
    have hsh : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        scarfIGround (A + 1) B u = scarfIGround A B u * Real.cos u := fun u hu ↦ by
      simpa [cos_eq_rpow_of_mem_Ioo hu] using
        scarfIGround_shift_rpow (A := A) (B := B) (p := 1) (q := 0) hu
    obtain ⟨C₀, hC₀, hbd⟩ := darbouxTransform_scarfIGround_mul_quad_bound
      (A := A) (B := B) (A1 := -A) (B1 := -B) (A2 := A + 1) (B2 := B)
      (K := fun u ↦ 2 * B - (2 * A + 1) * Real.sin u) (L := fun u ↦ Real.cos u ^ 2) m hDpos
      (continuous_const.sub (continuous_const.mul Real.continuous_sin))
      (Real.continuous_cos.pow 2)
      (fun u hu ↦ by
        rw [hsh u hu, show (B - (-B)) - (A + 1 - (-A)) * Real.sin u =
          2 * B - (2 * A + 1) * Real.sin u by ring, mul_assoc,
          mul_div_cancel₀ _ (Real.cos_pos_of_mem_Ioo hu).ne'])
      (fun u hu ↦ by rw [hsh u hu]; ring)
    exact abs_const_mul_bound hC₀ (fun u ↦ by rw [scarfIX2WaveIII_succ, hseed]) hbd

private lemma oscPctLam_mul_mass_rpow_mul_scarfIGround {ω a b x : ℝ}
    (ha : 0 < a) (hab : a < b) (hx : x ∈ Ioo a b) :
    oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) *
        scarfIGround (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x) =
      (2 / (b - a)) ^ oscPctA ω a b *
        (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) * (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  have hx1 : 0 < x - a := sub_pos.mpr hx.1; have hx2 : 0 < b - x := sub_pos.mpr hx.2
  have hlam : oscPctLam a b * (a * b) ^ (1 / 4 : ℝ) = 1 := by
    rw [oscPctLam_def, ← Real.rpow_add (mul_pos ha hb), neg_add_cancel, Real.rpow_zero]
  have hM : oscMass a b x ^ (1 / 4 : ℝ) =
      (a * b) ^ (1 / 4 : ℝ) * (x - a) ^ (-(1 / 4 : ℝ)) * (b - x) ^ (-(1 / 4 : ℝ)) := by
    rw [oscMass_def, Real.div_rpow (mul_pos ha hb).le (mul_pos hx1 hx2).le,
      Real.mul_rpow hx1.le hx2.le, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hx1.le,
      ← Real.rpow_neg hx2.le, mul_assoc]
  have hs_sub : 1 - Real.sin (oscPctCoord a b x) = (2 / (b - a)) * (x - a) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]; field_simp [hba.ne']; ring
  have hs_add : 1 + Real.sin (oscPctCoord a b x) = (2 / (b - a)) * (b - x) := by
    rw [oscPctCoord_sin hab (Ioo_subset_Icc_self hx)]; field_simp [hba.ne']; ring
  have hp2ba : (2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
      (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) = (2 / (b - a)) ^ oscPctA ω a b := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hxa : (x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) =
      (x - a) ^ (ω / 2 * (a ^ 2 * b / (b - a))) := by
    rw [← Real.rpow_add hx1]; congr 1; rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  have hbx : (b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2) =
      (b - x) ^ (ω / 2 * (a * b ^ 2 / (b - a))) := by
    rw [← Real.rpow_add hx2]; congr 1; rw [oscPctA_def, oscPctB_def]; field_simp [hba.ne']; ring
  rw [scarfIGround_def, hM, hs_sub, hs_add, Real.mul_rpow (by positivity) hx1.le,
    Real.mul_rpow (by positivity) hx2.le]
  calc _ = (oscPctLam a b * (a * b) ^ (1 / 4 : ℝ)) *
          ((2 / (b - a)) ^ ((oscPctA ω a b - oscPctB ω a b) / 2) *
            (2 / (b - a)) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) *
          ((x - a) ^ (-(1 / 4 : ℝ)) * (x - a) ^ ((oscPctA ω a b - oscPctB ω a b) / 2)) *
          ((b - x) ^ (-(1 / 4 : ℝ)) * (b - x) ^ ((oscPctA ω a b + oscPctB ω a b) / 2)) := by ring
    _ = _ := by rw [hlam, one_mul, hp2ba, hxa, hbx]

private lemma tendsto_pctWave_endpoints {ω a b C : ℝ} {φ : ℝ → ℝ}
    (hω : 0 < ω) (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C)
    (hφ_pos : φ (Real.pi / 2) = 0) (hφ_neg : φ (-(Real.pi / 2)) = 0)
    (hφ_bound : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |φ u| ≤ C * scarfIGround (oscPctA ω a b) (oscPctB ω a b) u) :
    Tendsto (pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b)) (𝓝 a) (𝓝 0) ∧
      Tendsto (pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b)) (𝓝 b) (𝓝 0) := by
  have hb : 0 < b := ha.trans hab; have hba : 0 < b - a := sub_pos.mpr hab
  let p : ℝ := ω / 2 * (a ^ 2 * b / (b - a)); let q : ℝ := ω / 2 * (a * b ^ 2 / (b - a))
  have hp : 0 < p := by dsimp only [p]; positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  let C' : ℝ := C * (2 / (b - a)) ^ oscPctA ω a b
  have hC' : 0 ≤ C' := mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  let B : ℝ → ℝ := fun x ↦ C' * max (x - a) 0 ^ p * max (b - x) 0 ^ q
  have hB_cont : Continuous B :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const
        |>.rpow_const fun _ ↦ Or.inr hp.le)).mul
      ((continuous_const.sub continuous_id).max continuous_const
        |>.rpow_const fun _ ↦ Or.inr hq.le))
  have hBa : B a = 0 := by simp [B, Real.zero_rpow hp.ne']
  have hBb : B b = 0 := by simp [B, Real.zero_rpow hq.ne']
  have hnorm : ∀ x : ℝ, ‖pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b) x‖ ≤ B x := by
    intro x; rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Ioo a b
    · have hpref : 0 < oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) :=
        mul_pos (by rw [oscPctLam_def]; exact Real.rpow_pos_of_pos (mul_pos ha hb) _)
          (Real.rpow_pos_of_pos (oscMass_pos ha hab hx) _)
      rw [pctWave_apply, abs_mul, abs_of_pos hpref]
      calc _ ≤ oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) *
              (C * scarfIGround (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x)) :=
            mul_le_mul_of_nonneg_left (hφ_bound _ (oscPctCoord_mem_Ioo hx)) hpref.le
        _ = C * (oscPctLam a b * oscMass a b x ^ (1 / 4 : ℝ) *
              scarfIGround (oscPctA ω a b) (oscPctB ω a b) (oscPctCoord a b x)) := by ring
        _ = C' * (x - a) ^ p * (b - x) ^ q := by
            rw [oscPctLam_mul_mass_rpow_mul_scarfIGround ha hab hx]; dsimp only [C', p, q]; ring
        _ = B x := by
            dsimp only [B]
            rw [max_eq_left (sub_nonneg.mpr hx.1.le), max_eq_left (sub_nonneg.mpr hx.2.le)]
    · have hzero : pctWave (oscMass a b) φ (oscPctCoord a b) (oscPctLam a b) x = 0 := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
        rcases hx with hxa | hbx
        · rw [pctWave_apply, show oscPctCoord a b x = Real.pi / 2 by
            rw [oscPctCoord_def, Real.arcsin_of_le_neg_one ((div_le_iff₀ hba).mpr (by linarith)),
              neg_neg], hφ_pos, mul_zero]
        · rw [pctWave_apply, show oscPctCoord a b x = -(Real.pi / 2) by
            rw [oscPctCoord_def, Real.arcsin_of_one_le ((le_div_iff₀ hba).mpr (by linarith))],
            hφ_neg, mul_zero]
      rw [hzero, abs_zero]
      exact mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg (le_max_right _ _) _))
        (Real.rpow_nonneg (le_max_right _ _) _)
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hBa ▸ (hB_cont.continuousAt (x := a)).tendsto)
      (fun _ ↦ norm_nonneg _) hnorm),
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hBb ▸ (hB_cont.continuousAt (x := b)).tendsto)
      (fun _ ↦ norm_nonneg _) hnorm)⟩

private lemma rpow_sub_sin_pi_div_two {p q : ℝ} (hp : p ≠ 0) :
    (1 - Real.sin (Real.pi / 2)) ^ p * (1 + Real.sin (Real.pi / 2)) ^ q = 0 := by
  rw [Real.sin_pi_div_two, sub_self, Real.zero_rpow hp, zero_mul]

private lemma rpow_add_sin_neg_pi_div_two {p q : ℝ} (hq : q ≠ 0) :
    (1 - Real.sin (-(Real.pi / 2))) ^ p * (1 + Real.sin (-(Real.pi / 2))) ^ q = 0 := by
  rw [Real.sin_neg, Real.sin_pi_div_two, add_neg_cancel, Real.zero_rpow hq, mul_zero]

private lemma tendsto_oscX2WaveI_both {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveI ω a b n) (𝓝 a) (𝓝 0) ∧ Tendsto (oscX2WaveI ω a b n) (𝓝 b) (𝓝 0) := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  obtain ⟨C, hC, hbd⟩ := scarfIX2WaveI_bound hB hBA n
  have h1 : scarfIX2SeedI (oscPctA ω a b) (oscPctB ω a b) (Real.pi / 2) = 0 := by
    rw [scarfIX2SeedI_apply, rpow_sub_sin_pi_div_two (by linarith), zero_mul]
  have h2 : scarfIX2SeedI (oscPctA ω a b) (oscPctB ω a b) (-(Real.pi / 2)) = 0 := by
    rw [scarfIX2SeedI_apply, rpow_add_sin_neg_pi_div_two (by linarith), zero_mul]
  exact tendsto_pctWave_endpoints (omega_pos_of_typeI ha hab hpar) ha hab hC
    (by rw [scarfIX2WaveI_apply, darbouxTransform_def, h1, div_zero, mul_zero])
    (by rw [scarfIX2WaveI_apply, darbouxTransform_def, h2, div_zero, mul_zero]) hbd

private lemma tendsto_oscX2WaveII_both {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveII ω a b n) (𝓝 a) (𝓝 0) ∧ Tendsto (oscX2WaveII ω a b n) (𝓝 b) (𝓝 0) := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  obtain ⟨C, hC, hbd⟩ := scarfIX2WaveII_bound hB hBA n
  have h1 : scarfIX2SeedII (oscPctA ω a b) (oscPctB ω a b) (Real.pi / 2) = 0 := by
    rw [scarfIX2SeedII_apply, rpow_sub_sin_pi_div_two (by linarith), zero_mul]
  have h2 : scarfIX2SeedII (oscPctA ω a b) (oscPctB ω a b) (-(Real.pi / 2)) = 0 := by
    rw [scarfIX2SeedII_apply, rpow_add_sin_neg_pi_div_two (by linarith), zero_mul]
  exact tendsto_pctWave_endpoints (omega_pos_of_typeII ha hab hpar) ha hab hC
    (by rw [scarfIX2WaveII_apply, darbouxTransform_def, h1, div_zero, mul_zero])
    (by rw [scarfIX2WaveII_apply, darbouxTransform_def, h2, div_zero, mul_zero]) hbd

private lemma tendsto_oscX2WaveIII_both {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) :
    Tendsto (oscX2WaveIII ω a b n) (𝓝 a) (𝓝 0) ∧ Tendsto (oscX2WaveIII ω a b n) (𝓝 b) (𝓝 0) := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  obtain ⟨C, hC, hbd⟩ := scarfIX2WaveIII_bound hB hBA hn
  have h1 : scarfIX2SeedIII (oscPctA ω a b) (oscPctB ω a b) (Real.pi / 2) = 0 := by
    rw [scarfIX2SeedIII_apply, rpow_sub_sin_pi_div_two (by linarith), zero_mul]
  have h2 : scarfIX2SeedIII (oscPctA ω a b) (oscPctB ω a b) (-(Real.pi / 2)) = 0 := by
    rw [scarfIX2SeedIII_apply, rpow_add_sin_neg_pi_div_two (by linarith), zero_mul]
  rcases hn with rfl | hge
  · exact tendsto_pctWave_endpoints (omega_pos_of_typeII ha hab hpar) ha hab hC
      (by rw [scarfIX2WaveIII_neg_two, scarfIX2GroundUnnormIII_apply, h1, inv_zero, mul_zero])
      (by rw [scarfIX2WaveIII_neg_two, scarfIX2GroundUnnormIII_apply, h2, inv_zero, mul_zero]) hbd
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    exact tendsto_pctWave_endpoints (omega_pos_of_typeII ha hab hpar) ha hab hC
      (by rw [scarfIX2WaveIII_succ, darbouxTransform_def, h1, div_zero, mul_zero])
      (by rw [scarfIX2WaveIII_succ, darbouxTransform_def, h2, div_zero, mul_zero]) hbd

/-! #### Infinite-Wall Singularities of Extended Potentials -/

private lemma continuous_oscX2DenomI (ω a b : ℝ) : Continuous (oscX2DenomI ω a b) := by
  rw [oscX2DenomI_def]
  exact continuous_const.mul (((continuous_const.mul
    ((continuous_const.mul continuous_id).add continuous_const)).mul
    ((continuous_const.mul continuous_id).add continuous_const)).sub continuous_const)

private lemma continuous_oscX2RatI (ω a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousAt (oscX2RatI ω a b) x := by
  have hN1 : Continuous (oscX2Num1I ω a b) := by
    rw [oscX2Num1I_def]
    exact continuous_const.mul (((continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const)).sub continuous_const).sub
      continuous_const)
  have hN2 : Continuous (oscX2Num2I ω a b) := by
    rw [oscX2Num2I_def]
    exact continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  have hD := continuous_oscX2DenomI ω a b
  have hD0 := (oscX2DenomI_pos ha hab hpar hx).ne'
  rw [oscX2RatI_def]
  exact (hN1.continuousAt.div hD.continuousAt hD0).add
    (hN2.continuousAt.div (hD.pow 2).continuousAt (pow_ne_zero 2 hD0))

private lemma continuous_oscX2RatII (ω a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (x : ℝ) : ContinuousAt (oscX2RatII ω a b) x := by
  have hN1 : Continuous (oscX2Num1II ω a b) := by
    rw [oscX2Num1II_def]
    exact continuous_const.mul (((continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const).sub
      continuous_const)
  have hN2 : Continuous (oscX2Num2II ω a b) := by
    rw [oscX2Num2II_def]
    exact continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)
  have hD : Continuous (oscX2DenomII ω a b) := by
    rw [oscX2DenomII_def]
    exact continuous_const.mul (((continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const)).mul
      ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const)
  have hD0 := (oscX2DenomII_pos ha hab hpar x).ne'
  rw [oscX2RatII_def]
  exact (hN1.continuousAt.div hD.continuousAt hD0).add
    (hN2.continuousAt.div (hD.pow 2).continuousAt (pow_ne_zero 2 hD0))

private lemma continuous_oscX2RatIII (ω a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (x : ℝ) : ContinuousAt (oscX2RatIII ω a b) x := by
  have hN1 : Continuous (oscX2Num1III ω a b) := by
    rw [oscX2Num1III_def]
    exact continuous_const.mul
      (((continuous_const.mul continuous_id).add continuous_const).add continuous_const)
  have hN2 : Continuous (oscX2Num2III ω a b) := by
    rw [oscX2Num2III_def]
    exact continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)
  have hD : Continuous (oscX2DenomIII ω a b) := by
    rw [oscX2DenomIII_def]
    exact continuous_const.mul (((continuous_const.mul
      (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)).mul
      (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)).add
      continuous_const)
  have hD0 := (oscX2DenomIII_pos ha hab hpar x).ne'
  rw [oscX2RatIII_def]
  exact (hN1.continuousAt.div hD.continuousAt hD0).add
    (hN2.continuousAt.div (hD.pow 2).continuousAt (pow_ne_zero 2 hD0))

/-- Infinite-wall singularity of `oscX2PotentialI ω a b` at the left wall `x → a⁺`. -/
theorem tendsto_oscX2PotentialI_atTop_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) :
    Tendsto (oscX2PotentialI ω a b) (𝓝[>] a) atTop := by
  rw [oscX2PotentialI_def]
  exact (tendsto_oscPotential_atTop_right (omega_pos_of_typeI ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatI ω a b ha hab hpar ⟨le_rfl, hab.le⟩).tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Infinite-wall singularity of `oscX2PotentialI ω a b` at the right wall `x → b⁻`. -/
theorem tendsto_oscX2PotentialI_atTop_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) :
    Tendsto (oscX2PotentialI ω a b) (𝓝[<] b) atTop := by
  rw [oscX2PotentialI_def]
  exact (tendsto_oscPotential_atTop_left (omega_pos_of_typeI ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatI ω a b ha hab hpar ⟨hab.le, le_rfl⟩).tendsto.mono_left
      nhdsWithin_le_nhds)

/-- Infinite-wall singularity of `oscX2PotentialII ω a b` at the left wall `x → a⁺`. -/
theorem tendsto_oscX2PotentialII_atTop_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) :
    Tendsto (oscX2PotentialII ω a b) (𝓝[>] a) atTop := by
  rw [oscX2PotentialII_def]
  exact (tendsto_oscPotential_atTop_right (omega_pos_of_typeII ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatII ω a b ha hab hpar a).tendsto.mono_left nhdsWithin_le_nhds)

/-- Infinite-wall singularity of `oscX2PotentialII ω a b` at the right wall `x → b⁻`. -/
theorem tendsto_oscX2PotentialII_atTop_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) :
    Tendsto (oscX2PotentialII ω a b) (𝓝[<] b) atTop := by
  rw [oscX2PotentialII_def]
  exact (tendsto_oscPotential_atTop_left (omega_pos_of_typeII ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatII ω a b ha hab hpar b).tendsto.mono_left nhdsWithin_le_nhds)

/-- Infinite-wall singularity of `oscX2PotentialIII ω a b` at the left wall `x → a⁺`. -/
theorem tendsto_oscX2PotentialIII_atTop_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) :
    Tendsto (oscX2PotentialIII ω a b) (𝓝[>] a) atTop := by
  rw [oscX2PotentialIII_def]
  exact (tendsto_oscPotential_atTop_right (omega_pos_of_typeII ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatIII ω a b ha hab hpar a).tendsto.mono_left nhdsWithin_le_nhds)

/-- Infinite-wall singularity of `oscX2PotentialIII ω a b` at the right wall `x → b⁻`. -/
theorem tendsto_oscX2PotentialIII_atTop_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) :
    Tendsto (oscX2PotentialIII ω a b) (𝓝[<] b) atTop := by
  rw [oscX2PotentialIII_def]
  exact (tendsto_oscPotential_atTop_left (omega_pos_of_typeII ha hab hpar).ne' ha hab).atTop_add
    ((continuous_oscX2RatIII ω a b ha hab hpar b).tendsto.mono_left nhdsWithin_le_nhds)

/-! #### Dirichlet Boundary Vanishing Theorems -/

/-- Dirichlet boundary vanishing `ψ_n^I(x) → 0` as `x → a` (in particular as `x → a⁺`). -/
theorem tendsto_oscX2WaveI_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveI ω a b n) (𝓝 a) (𝓝 0) := (tendsto_oscX2WaveI_both ha hab hpar n).1

/-- Dirichlet boundary vanishing `ψ_n^I(x) → 0` as `x → b` (in particular as `x → b⁻`). -/
theorem tendsto_oscX2WaveI_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveI ω a b n) (𝓝 b) (𝓝 0) := (tendsto_oscX2WaveI_both ha hab hpar n).2

/-- Dirichlet boundary vanishing `ψ_n^{II}(x) → 0` as `x → a` (in particular as `x → a⁺`). -/
theorem tendsto_oscX2WaveII_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveII ω a b n) (𝓝 a) (𝓝 0) := (tendsto_oscX2WaveII_both ha hab hpar n).1

/-- Dirichlet boundary vanishing `ψ_n^{II}(x) → 0` as `x → b` (in particular as `x → b⁻`). -/
theorem tendsto_oscX2WaveII_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (n : ℕ) :
    Tendsto (oscX2WaveII ω a b n) (𝓝 b) (𝓝 0) := (tendsto_oscX2WaveII_both ha hab hpar n).2

/-- Dirichlet boundary vanishing `ψ_n^{III}(x) → 0` as `x → a` (in particular as `x → a⁺`) for
`n = -2` or `1 ≤ n`. -/
theorem tendsto_oscX2WaveIII_right {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) :
    Tendsto (oscX2WaveIII ω a b n) (𝓝 a) (𝓝 0) := (tendsto_oscX2WaveIII_both ha hab hpar hn).1

/-- Dirichlet boundary vanishing `ψ_n^{III}(x) → 0` as `x → b` (in particular as `x → b⁻`) for
`n = -2` or `1 ≤ n`. -/
theorem tendsto_oscX2WaveIII_left {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) :
    Tendsto (oscX2WaveIII ω a b n) (𝓝 b) (𝓝 0) := (tendsto_oscX2WaveIII_both ha hab hpar hn).2

/-! #### `L²(a, b)` Integrability and Orthonormality -/

private lemma oscPctABar_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : oscPctABar a b ≠ 0 := by
  rw [oscPctABar_def]; exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'

private lemma oscPctLam_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : oscPctLam a b ≠ 0 := by
  rw [oscPctLam_def]; exact (Real.rpow_pos_of_pos (mul_pos ha hb) _).ne'

private lemma oscPctLam_sq_eq_abs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    oscPctLam a b ^ 2 = |oscPctABar a b| := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [oscPctLam_def, oscPctABar_def, abs_div, abs_neg, abs_one,
    abs_of_pos (Real.sqrt_pos.mpr hab), Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hab.le, show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg hab.le, (one_div _).symm]

private lemma integrableOn_oscX2_aux {a b : ℝ} {φ₁ φ₂ : ℝ → ℝ} (ha : 0 < a) (hab : a < b)
    (h : IntegrableOn (fun u ↦ φ₁ u * φ₂ u) (Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    IntegrableOn (fun x ↦ pctWave (oscMass a b) φ₁ (oscPctCoord a b) (oscPctLam a b) x *
      pctWave (oscMass a b) φ₂ (oscPctCoord a b) (oscPctLam a b) x) (Ioo a b) := by
  have hb : 0 < b := ha.trans hab
  rwa [integrableOn_pctWave_mul_iff (oscPctABar_ne_zero ha hb) (oscPctLam_ne_zero ha hb)
    (fun _ hx ↦ oscMass_pos ha hab hx)
    (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
    (oscPctCoord_injOn a b hab), oscPctCoord_image_Ioo hab]

private lemma integral_oscX2_aux {a b : ℝ} {φ₁ φ₂ : ℝ → ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in Ioo a b, pctWave (oscMass a b) φ₁ (oscPctCoord a b) (oscPctLam a b) x *
      pctWave (oscMass a b) φ₂ (oscPctCoord a b) (oscPctLam a b) x) =
      ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), φ₁ u * φ₂ u := by
  have hb : 0 < b := ha.trans hab
  exact pct_orthonormal_transfer (oscPctABar_ne_zero ha hb) (fun _ hx ↦ oscMass_pos ha hab hx)
    (fun _ hx ↦ (hasDerivAt_oscPctCoord ha hab hx).hasDerivWithinAt)
    (oscPctCoord_injOn a b hab) (oscPctCoord_image_Ioo hab) (oscPctLam_sq_eq_abs ha hb)

/-- Integrability of `x ↦ oscX2WaveI ω a b m x * oscX2WaveI ω a b n x` on `(a, b)`. -/
theorem integrableOn_oscX2WaveI_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (m n : ℕ) :
    IntegrableOn (fun x ↦ oscX2WaveI ω a b m x * oscX2WaveI ω a b n x) (Ioo a b) := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  exact integrableOn_oscX2_aux ha hab (integrableOn_scarfIX2WaveI_mul hB hBA m n)

/-- **Exact `L²(a, b)` orthonormality** of `oscX2WaveI`:
`∫ x in Ioo a b, ψ_m^I(x) ψ_n^I(x) = δ_{mn}`. -/
theorem integral_oscX2WaveI_mul_Ioo {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (m n : ℕ) :
    ∫ x in Ioo a b, oscX2WaveI ω a b m x * oscX2WaveI ω a b n x = if m = n then 1 else 0 := by
  obtain ⟨hB, hBA⟩ := (oscPct_scarfIX2I_params_iff ha hab).mpr hpar
  rw [oscX2WaveI_def, oscX2WaveI_def, integral_oscX2_aux ha hab,
    integral_scarfIX2WaveI_mul_Ioo hB hBA m n]

/-- Interval-integral form of `L²(a, b)` orthonormality of `oscX2WaveI`. -/
theorem intervalIntegral_oscX2WaveI_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : max 2 ((b - a) / (2 * a)) < ω * a * b) (m n : ℕ) :
    ∫ x in a..b, oscX2WaveI ω a b m x * oscX2WaveI ω a b n x = if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_oscX2WaveI_mul_Ioo ha hab hpar m n]

/-- Integrability of `x ↦ oscX2WaveII ω a b m x * oscX2WaveII ω a b n x` on `(a, b)`. -/
theorem integrableOn_oscX2WaveII_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (m n : ℕ) :
    IntegrableOn (fun x ↦ oscX2WaveII ω a b m x * oscX2WaveII ω a b n x) (Ioo a b) := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  exact integrableOn_oscX2_aux ha hab (integrableOn_scarfIX2WaveII_mul hB hBA m n)

/-- **Exact `L²(a, b)` orthonormality** of `oscX2WaveII`:
`∫ x in Ioo a b, ψ_m^{II}(x) ψ_n^{II}(x) = δ_{mn}`. -/
theorem integral_oscX2WaveII_mul_Ioo {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (m n : ℕ) :
    ∫ x in Ioo a b, oscX2WaveII ω a b m x * oscX2WaveII ω a b n x = if m = n then 1 else 0 := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  rw [oscX2WaveII_def, oscX2WaveII_def, integral_oscX2_aux ha hab,
    integral_scarfIX2WaveII_mul_Ioo hB hBA m n]

/-- Interval-integral form of `L²(a, b)` orthonormality of `oscX2WaveII`. -/
theorem intervalIntegral_oscX2WaveII_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) (m n : ℕ) :
    ∫ x in a..b, oscX2WaveII ω a b m x * oscX2WaveII ω a b n x = if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_oscX2WaveII_mul_Ioo ha hab hpar m n]

/-- Integrability of `x ↦ oscX2WaveIII ω a b m x * oscX2WaveIII ω a b n x` on `(a, b)` for
`m, n ∈ {-2} ∪ {k : ℤ | 1 ≤ k}`. -/
theorem integrableOn_oscX2WaveIII_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {m n : ℤ} (hm : m = -2 ∨ 1 ≤ m) (hn : n = -2 ∨ 1 ≤ n) :
    IntegrableOn (fun x ↦ oscX2WaveIII ω a b m x * oscX2WaveIII ω a b n x) (Ioo a b) := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  exact integrableOn_oscX2_aux ha hab (integrableOn_scarfIX2WaveIII_mul hB hBA hm hn)

/-- **Exact `L²(a, b)` orthonormality** of `oscX2WaveIII` for `m, n ∈ {-2} ∪ {k : ℤ | 1 ≤ k}`:
`∫ x in Ioo a b, ψ_m^{III}(x) ψ_n^{III}(x) = δ_{mn}`. -/
theorem integral_oscX2WaveIII_mul_Ioo {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {m n : ℤ} (hm : m = -2 ∨ 1 ≤ m) (hn : n = -2 ∨ 1 ≤ n) :
    ∫ x in Ioo a b, oscX2WaveIII ω a b m x * oscX2WaveIII ω a b n x = if m = n then 1 else 0 := by
  obtain ⟨hB, hBA⟩ := scarfIX2II_params_of_par ha hab hpar
  rw [oscX2WaveIII_def, oscX2WaveIII_def, integral_oscX2_aux ha hab,
    integral_scarfIX2WaveIII_mul_Ioo hB hBA hm hn]

/-- Interval-integral form of `L²(a, b)` orthonormality of `oscX2WaveIII` for
`m, n ∈ {-2} ∪ {k : ℤ | 1 ≤ k}`. -/
theorem intervalIntegral_oscX2WaveIII_mul {ω a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hpar : (b - a) / a < ω * a * b) {m n : ℤ} (hm : m = -2 ∨ 1 ≤ m) (hn : n = -2 ∨ 1 ≤ n) :
    ∫ x in a..b, oscX2WaveIII ω a b m x * oscX2WaveIII ω a b n x = if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    integral_oscX2WaveIII_mul_Ioo ha hab hpar hm hn]

/-! ### 5. Concrete Benchmark Examples (`ω = a = 1`, `b = 3`) -/

/-- **Concrete benchmark witness (`ω = a = 1`, `b = 3`)**:
verifies the parameter regime conditions, strict denominator positivity (`[1, 3]` for Type I,
all `x : ℝ` for Types II and III), all three explicit extended potential formulas, the Type III
ground-state energy `oscEnergyZ 1 1 3 (-2) = -1 / 12`, exact BenDaniel–Duke PDM Schrödinger
eigenvalue equations on `(1, 3)`, and `L²(1, 3)` orthonormality (including unit norms) for all
three `X₂`-oscillator PDM families. -/
theorem oscX2_benchmark_witness :
    max 2 (((3 : ℝ) - 1) / (2 * 1)) < 1 * 1 * 3 ∧
      ((3 : ℝ) - 1) / 1 < 1 * 1 * 3 ∧
      (∀ x ∈ Icc (1 : ℝ) 3, 0 < oscX2DenomI 1 1 3 x) ∧
      (∀ x : ℝ, 0 < oscX2DenomII 1 1 3 x ∧ 0 < oscX2DenomIII 1 1 3 x) ∧
      (∀ x : ℝ,
        oscX2PotentialI 1 1 3 x =
          3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
            16 * (3 * x - 23) / (3 * (2 * x ^ 2 + 16 * x - 3)) +
            280 * (8 * x - 3) / (2 * x ^ 2 + 16 * x - 3) ^ 2) ∧
      (∀ x : ℝ,
        oscX2PotentialII 1 1 3 x =
          3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
            8 * (60 * x - 59) / (15 * (20 * x ^ 2 - 32 * x + 15)) -
            88 * (16 * x - 15) / (5 * (20 * x ^ 2 - 32 * x + 15) ^ 2)) ∧
      (∀ x : ℝ,
        oscX2PotentialIII 1 1 3 x =
          3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
            2 * (30 * x - 13) / (3 * (20 * x ^ 2 - 50 * x + 33)) -
            14 * (10 * x - 9) / (20 * x ^ 2 - 50 * x + 33) ^ 2) ∧
      oscEnergyZ 1 1 3 (-2) = -1 / 12 ∧
      (∀ n : ℕ, ∀ x ∈ Ioo (1 : ℝ) 3,
        pdmSchrodingerOp (oscMass 1 3) (oscX2PotentialI 1 1 3) (oscX2WaveI 1 1 3 n) x =
          oscEnergy 1 1 3 n * oscX2WaveI 1 1 3 n x ∧
        pdmSchrodingerOp (oscMass 1 3) (oscX2PotentialII 1 1 3) (oscX2WaveII 1 1 3 n) x =
          oscEnergy 1 1 3 n * oscX2WaveII 1 1 3 n x) ∧
      (∀ n : ℤ, (n = -2 ∨ 1 ≤ n) → ∀ x ∈ Ioo (1 : ℝ) 3,
        pdmSchrodingerOp (oscMass 1 3) (oscX2PotentialIII 1 1 3) (oscX2WaveIII 1 1 3 n) x =
          oscEnergyZ 1 1 3 n * oscX2WaveIII 1 1 3 n x) ∧
      (∀ m n : ℕ,
        (∫ x in Ioo (1 : ℝ) 3, oscX2WaveI 1 1 3 m x * oscX2WaveI 1 1 3 n x =
          if m = n then 1 else 0) ∧
        (∫ x in Ioo (1 : ℝ) 3, oscX2WaveII 1 1 3 m x * oscX2WaveII 1 1 3 n x =
          if m = n then 1 else 0)) ∧
      (∀ m n : ℤ, (m = -2 ∨ 1 ≤ m) → (n = -2 ∨ 1 ≤ n) →
        ∫ x in Ioo (1 : ℝ) 3, oscX2WaveIII 1 1 3 m x * oscX2WaveIII 1 1 3 n x =
          if m = n then 1 else 0) := by
  have hp1 : max 2 (((3 : ℝ) - 1) / (2 * 1)) < 1 * 1 * 3 := by norm_num
  have hp2 : ((3 : ℝ) - 1) / 1 < 1 * 1 * 3 := by norm_num
  have hpot_base : ∀ x : ℝ, oscPotential 1 1 3 x = 3 * x ^ 2 / (4 * (x - 1) * (3 - x)) := fun x ↦ by
    rw [oscPotential_def]; ring
  have hpotI : ∀ x : ℝ,
      oscX2PotentialI 1 1 3 x =
        3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
          16 * (3 * x - 23) / (3 * (2 * x ^ 2 + 16 * x - 3)) +
          280 * (8 * x - 3) / (2 * x ^ 2 + 16 * x - 3) ^ 2 := fun x ↦ by
    have hD : oscX2DenomI 1 1 3 x = 2 * x ^ 2 + 16 * x - 3 := by rw [oscX2DenomI_apply]; ring
    have hN1 : oscX2Num1I 1 1 3 x = 16 * (3 * x - 23) / 3 := by rw [oscX2Num1I_apply]; ring
    have hN2 : oscX2Num2I 1 1 3 x = 280 * (8 * x - 3) := by rw [oscX2Num2I_apply]; ring
    rw [oscX2PotentialI_apply, oscX2RatI_apply, hpot_base, hD, hN1, hN2, div_div, add_assoc]
  have hpotII : ∀ x : ℝ,
      oscX2PotentialII 1 1 3 x =
        3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
          8 * (60 * x - 59) / (15 * (20 * x ^ 2 - 32 * x + 15)) -
          88 * (16 * x - 15) / (5 * (20 * x ^ 2 - 32 * x + 15) ^ 2) := fun x ↦ by
    have hD : oscX2DenomII 1 1 3 x = 5 * (20 * x ^ 2 - 32 * x + 15) := by
      rw [oscX2DenomII_apply]; ring
    have hQ : 20 * x ^ 2 - 32 * x + 15 ≠ 0 := by
      have := hD ▸ oscX2DenomII_pos (by norm_num) (by norm_num) hp2 x; linarith
    have hN1 : oscX2Num1II 1 1 3 x = 8 * (60 * x - 59) / 3 := by rw [oscX2Num1II_apply]; ring
    have hN2 : oscX2Num2II 1 1 3 x = -440 * (16 * x - 15) := by rw [oscX2Num2II_apply]; ring
    rw [oscX2PotentialII_apply, oscX2RatII_apply, hpot_base, hD, hN1, hN2, add_sub_assoc]
    congr 1; field_simp [hQ]; ring
  have hpotIII : ∀ x : ℝ,
      oscX2PotentialIII 1 1 3 x =
        3 * x ^ 2 / (4 * (x - 1) * (3 - x)) +
          2 * (30 * x - 13) / (3 * (20 * x ^ 2 - 50 * x + 33)) -
          14 * (10 * x - 9) / (20 * x ^ 2 - 50 * x + 33) ^ 2 := fun x ↦ by
    have hD : oscX2DenomIII 1 1 3 x = 4 * (20 * x ^ 2 - 50 * x + 33) := by
      rw [oscX2DenomIII_apply]; ring
    have hQ : 20 * x ^ 2 - 50 * x + 33 ≠ 0 := by
      have := hD ▸ oscX2DenomIII_pos (by norm_num) (by norm_num) hp2 x; linarith
    have hN1 : oscX2Num1III 1 1 3 x = 8 * (30 * x - 13) / 3 := by rw [oscX2Num1III_apply]; ring
    have hN2 : oscX2Num2III 1 1 3 x = -224 * (10 * x - 9) := by rw [oscX2Num2III_apply]; ring
    rw [oscX2PotentialIII_apply, oscX2RatIII_apply, hpot_base, hD, hN1, hN2, add_sub_assoc]
    congr 1; field_simp [hQ]; ring
  exact ⟨hp1, hp2, fun _ hx ↦ oscX2DenomI_pos (by norm_num) (by norm_num) hp1 hx,
    fun x ↦ ⟨oscX2DenomII_pos (by norm_num) (by norm_num) hp2 x,
      oscX2DenomIII_pos (by norm_num) (by norm_num) hp2 x⟩,
    hpotI, hpotII, hpotIII, by rw [oscEnergyZ_neg_two]; norm_num,
    fun n x hx ↦ ⟨pdmSchrodingerOp_oscX2WaveI (by norm_num) (by norm_num) hp1 n hx,
      pdmSchrodingerOp_oscX2WaveII (by norm_num) (by norm_num) hp2 n hx⟩,
    fun n hn x hx ↦ pdmSchrodingerOp_oscX2WaveIII (by norm_num) (by norm_num) hp2 hn hx,
    fun m n ↦ ⟨integral_oscX2WaveI_mul_Ioo (by norm_num) (by norm_num) hp1 m n,
      integral_oscX2WaveII_mul_Ioo (by norm_num) (by norm_num) hp2 m n⟩,
    fun m n hm hn ↦ integral_oscX2WaveIII_mul_Ioo (by norm_num) (by norm_num) hp2 hm hn⟩

end Papers.arxiv_2309_11364
