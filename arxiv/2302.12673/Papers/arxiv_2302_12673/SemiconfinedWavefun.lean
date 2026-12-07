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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial

/-!
# Semiconfined Harmonic Oscillator Wavefunctions and BenDaniel–Duke Eigenvalue Equation

This module formalizes the position-dependent effective mass profile, stationary generalized
Laguerre wavefunctions (with and without an external homogeneous field), global continuity,
BenDaniel–Duke stationary Schrödinger eigenvalue equation, zero-field harmonic-oscillator
isospectrality, and `L²` orthonormality from Section 3 of S. M. Nagiyev, A. M. Jafarova, and E. I.
Jafarov, *The Wigner function of a semiconfined harmonic oscillator model with a
position-dependent effective mass*, J. Math. Phys. **65** (2024), `arXiv:2302.12673v5`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_12673.effectiveMass` (`_def`, `_of_gt`, `_of_le`, `_zero`, `_tendsto`),
  `semiconfinedNu` (`_def`, `_pos`), `semiconfinedScale` (`_def`, `_pos`),
  `semiconfinedFieldFactor` (`_def`, `_zero`, `_pos`, `sq_semiconfinedFieldFactor`):
  position-dependent mass `M(x)` and dimensionless/scale/field parameters.
* `Papers.arxiv_2302_12673.semiconfinedNorm` (`_def`, `sq_semiconfinedNorm`),
  `semiconfinedFieldNorm` (`_def`, `_zero_field`, `sq_semiconfinedFieldNorm`),
  `semiconfinedWavefun` (`_def`, `_of_gt`, `_of_le`, `_zero_field`),
  `continuous_semiconfinedWavefun`: normalization constants, stationary wavefunctions, and
  continuity across the impenetrable barrier `x = -a`.
* `Papers.arxiv_2302_12673.semiconfinedEnergy` (`_def`, `_zero_field`),
  `semiconfinedWavefun_benDanielDuke_ode`: stationary energy eigenvalues, zero-field harmonic
  oscillator isospectrality `E_n = ħ ω (n + 1/2)`, and exact BenDaniel–Duke stationary
  Schrödinger equation on `(-a, ∞)`.
* `Papers.arxiv_2302_12673.integral_Ioi_semiconfinedWavefun_mul`,
  `integral_semiconfinedWavefun_mul`, `memLp_semiconfinedWavefun`,
  `integral_norm_sq_semiconfinedWavefun`, `integral_Ioi_semiconfinedWavefun_zero_field_mul`,
  `integral_semiconfinedWavefun_zero_field_mul`,
  `integral_norm_sq_semiconfinedWavefun_zero_field`, `semiconfinedWavefun_witness_norm_sq`,
  `semiconfinedWavefun_witness_benDanielDuke_ode`: half-line and full-line `L²` orthonormality,
  square-integrability, normalization, and concrete parameter witnesses.

## Source correspondence

* `smn_amj_eij_wigner_jmp_v2.tex` (`arXiv:2302.12673v5`,
  Section 3, lines 145–190):
  * `\label{mx}` (line 146) — `effectiveMass`, `effectiveMass_def`, `effectiveMass_of_gt`,
    `effectiveMass_of_le`, `effectiveMass_zero`, `effectiveMass_tendsto`.
  * Section 3 BenDaniel–Duke kinetic operator & isospectrality prose (line 154) —
    `semiconfinedEnergy`, `semiconfinedEnergy_def`, `semiconfinedEnergy_zero_field`,
    `semiconfinedWavefun_benDanielDuke_ode`, `semiconfinedWavefun_witness_benDanielDuke_ode`.
  * `\label{wf-sc-0}` (line 157), `\label{c-n}` (line 163), `\label{wf-gsc}` (line 170),
    `\label{c-ng}` (line 176), and parameter $g_0$ (line 182) — `semiconfinedNu`,
    `semiconfinedScale`, `semiconfinedFieldFactor`, `semiconfinedNorm`, `semiconfinedFieldNorm`,
    `semiconfinedWavefun`, and `continuous_semiconfinedWavefun`.
  * Orthonormality relation (line 188) — `integral_Ioi_semiconfinedWavefun_mul`,
    `integral_semiconfinedWavefun_mul`, `memLp_semiconfinedWavefun`,
    `integral_norm_sq_semiconfinedWavefun`, `integral_Ioi_semiconfinedWavefun_zero_field_mul`,
    `integral_semiconfinedWavefun_zero_field_mul`,
    `integral_norm_sq_semiconfinedWavefun_zero_field`, `semiconfinedWavefun_witness_norm_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12673

open MeasureTheory Complex Real Set Filter
open scoped Nat Topology ENNReal

/-! ### Position-Dependent Effective Mass and Parameters -/

/-- Position-dependent effective mass `M(x)`: `a * m₀ / (a + x)` for `-a < x` and `⊤` for
`x ≤ -a`. -/
def effectiveMass (m₀ a x : ℝ) : ℝ≥0∞ :=
  if -a < x then ENNReal.ofReal (a * m₀ / (a + x)) else ⊤

/-- Unfolding formula for `effectiveMass`. -/
theorem effectiveMass_def (m₀ a x : ℝ) :
    effectiveMass m₀ a x = if -a < x then ENNReal.ofReal (a * m₀ / (a + x)) else ⊤ := by rfl

/-- On `-a < x`, `effectiveMass m₀ a x` equals `ENNReal.ofReal (a * m₀ / (a + x))`. -/
theorem effectiveMass_of_gt {m₀ a x : ℝ} (hx : -a < x) :
    effectiveMass m₀ a x = ENNReal.ofReal (a * m₀ / (a + x)) := by
  rw [effectiveMass_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On the wall region `x ≤ -a`, `effectiveMass m₀ a x` equals `⊤`. -/
theorem effectiveMass_of_le {m₀ a x : ℝ} (hx : x ≤ -a) : effectiveMass m₀ a x = ⊤ := by
  rw [effectiveMass_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- At `x = 0` with `0 < a`, `effectiveMass m₀ a 0 = ENNReal.ofReal m₀`. -/
theorem effectiveMass_zero (m₀ : ℝ) {a : ℝ} (ha : 0 < a) :
    effectiveMass m₀ a 0 = ENNReal.ofReal m₀ := by
  rw [effectiveMass_of_gt (by linarith), add_zero, mul_div_cancel_left₀ m₀ ha.ne']

/-- As `a → ∞`, `effectiveMass m₀ a x` converges to `ENNReal.ofReal m₀` for every `m₀` and `x`
(in particular for `0 ≤ m₀`). -/
theorem effectiveMass_tendsto (m₀ x : ℝ) :
    Tendsto (fun a : ℝ ↦ effectiveMass m₀ a x) atTop (𝓝 (ENNReal.ofReal m₀)) := by
  have hdiv := (tendsto_const_nhds (x := m₀)).div (tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop tendsto_id) : Tendsto (fun a ↦ 1 + x / a) atTop (𝓝 (1 + 0)))
    (by norm_num)
  rw [add_zero, div_one] at hdiv
  have hval : Tendsto (fun a : ℝ ↦ a * m₀ / (a + x)) atTop (𝓝 m₀) := hdiv.congr' <| by
    filter_upwards [eventually_gt_atTop (max (-x) 0)] with a ha
    have ha0 : a ≠ 0 := (lt_of_le_of_lt (le_max_right _ _) ha).ne'
    have hax : a + x ≠ 0 := by linarith [le_max_left (-x) 0]
    dsimp only [Pi.div_apply]; field_simp
  refine ((ENNReal.continuous_ofReal.tendsto m₀).comp hval).congr' ?_
  filter_upwards [eventually_gt_atTop (-x)] with a ha
  exact (effectiveMass_of_gt (by linarith)).symm

/-- Dimensionless semiconfinement exponent `ν = λ₀² a² = m₀ ω / ħ * a²`. -/
def semiconfinedNu (m₀ ω ħ a : ℝ) : ℝ := m₀ * ω / ħ * a ^ 2

/-- Unfolding formula for `semiconfinedNu`. -/
theorem semiconfinedNu_def (m₀ ω ħ a : ℝ) :
    semiconfinedNu m₀ ω ħ a = m₀ * ω / ħ * a ^ 2 := by rfl

/-- Positivity of `semiconfinedNu m₀ ω ħ a` when `m₀, ω, ħ, a > 0`. -/
theorem semiconfinedNu_pos {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (ha : 0 < a) : 0 < semiconfinedNu m₀ ω ħ a := by rw [semiconfinedNu_def]; positivity

/-- Inverse-length scale parameter `λ₀² a = m₀ ω / ħ * a`. -/
def semiconfinedScale (m₀ ω ħ a : ℝ) : ℝ := m₀ * ω / ħ * a

/-- Unfolding formula for `semiconfinedScale`. -/
theorem semiconfinedScale_def (m₀ ω ħ a : ℝ) :
    semiconfinedScale m₀ ω ħ a = m₀ * ω / ħ * a := by rfl

/-- Positivity of `semiconfinedScale m₀ ω ħ a` when `m₀, ω, ħ, a > 0`. -/
theorem semiconfinedScale_pos {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (ha : 0 < a) : 0 < semiconfinedScale m₀ ω ħ a := by rw [semiconfinedScale_def]; positivity

/-- External homogeneous field coupling factor `g₀ = √(1 + 2 * (g / (m₀ * ω²)) / a)`. -/
def semiconfinedFieldFactor (m₀ ω a g : ℝ) : ℝ := Real.sqrt (1 + 2 * (g / (m₀ * ω ^ 2)) / a)

/-- Unfolding formula for `semiconfinedFieldFactor`. -/
theorem semiconfinedFieldFactor_def (m₀ ω a g : ℝ) :
    semiconfinedFieldFactor m₀ ω a g = Real.sqrt (1 + 2 * (g / (m₀ * ω ^ 2)) / a) := by rfl

/-- At zero external field `g = 0`, the field factor `g₀` equals `1`. -/
@[simp] theorem semiconfinedFieldFactor_zero (m₀ ω a : ℝ) :
    semiconfinedFieldFactor m₀ ω a 0 = 1 := by simp [semiconfinedFieldFactor_def]

/-- Positivity of `semiconfinedFieldFactor m₀ ω a g` when `0 < 1 + 2 * (g / (m₀ * ω²)) / a`. -/
theorem semiconfinedFieldFactor_pos {m₀ ω a g : ℝ} (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) :
    0 < semiconfinedFieldFactor m₀ ω a g := by
  rw [semiconfinedFieldFactor_def]; exact Real.sqrt_pos.mpr hg

/-- Squared field factor `g₀² = 1 + 2 * (g / (m₀ * ω²)) / a` when the radicand is nonnegative. -/
theorem sq_semiconfinedFieldFactor {m₀ ω a g : ℝ} (hg : 0 ≤ 1 + 2 * (g / (m₀ * ω ^ 2)) / a) :
    semiconfinedFieldFactor m₀ ω a g ^ 2 = 1 + 2 * (g / (m₀ * ω ^ 2)) / a := by
  rw [semiconfinedFieldFactor_def, Real.sq_sqrt hg]

/-! ### Normalization Constants, Wavefunctions, and Global Continuity -/

/-- Normalization factor `C_n^{SC}` of the zero-field semiconfined harmonic oscillator. -/
def semiconfinedNorm (m₀ ω ħ a : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (2 * semiconfinedScale m₀ ω ħ a) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
    Real.sqrt ((n.factorial : ℝ) / Real.Gamma (n + 2 * semiconfinedNu m₀ ω ħ a + 1))

/-- Unfolding formula for `semiconfinedNorm`. -/
theorem semiconfinedNorm_def (m₀ ω ħ a : ℝ) (n : ℕ) :
    semiconfinedNorm m₀ ω ħ a n =
      (-1 : ℝ) ^ n * (2 * semiconfinedScale m₀ ω ħ a) ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
        Real.sqrt ((n.factorial : ℝ) / Real.Gamma (n + 2 * semiconfinedNu m₀ ω ħ a + 1)) := by rfl

/-- Squared zero-field normalization factor `(C_n^{SC})²` for `m₀, ω, ħ, a > 0`. -/
theorem sq_semiconfinedNorm {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (ha : 0 < a) (n : ℕ) :
    semiconfinedNorm m₀ ω ħ a n ^ 2 =
      (2 * semiconfinedScale m₀ ω ħ a) ^ (2 * semiconfinedNu m₀ ω ħ a + 1) *
        ((n.factorial : ℝ) / Real.Gamma (n + 2 * semiconfinedNu m₀ ω ħ a + 1)) := by
  have hs := semiconfinedScale_pos hm₀ hω hħ ha; have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hΓ : 0 < Real.Gamma (n + 2 * semiconfinedNu m₀ ω ħ a + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [semiconfinedNorm_def, mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq,
    one_pow, one_mul, Real.sq_sqrt (by positivity), ← Real.rpow_two,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * semiconfinedScale m₀ ω ħ a),
    show (semiconfinedNu m₀ ω ħ a + 1 / 2) * 2 = 2 * semiconfinedNu m₀ ω ħ a + 1 by ring]

/-- Normalization factor `C_n^{gSC} = g₀^{ν + 1/2} C_n^{SC}` with external homogeneous field. -/
def semiconfinedFieldNorm (m₀ ω ħ a g : ℝ) (n : ℕ) : ℝ :=
  semiconfinedFieldFactor m₀ ω a g ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
    semiconfinedNorm m₀ ω ħ a n

/-- Unfolding formula for `semiconfinedFieldNorm`. -/
theorem semiconfinedFieldNorm_def (m₀ ω ħ a g : ℝ) (n : ℕ) :
    semiconfinedFieldNorm m₀ ω ħ a g n =
      semiconfinedFieldFactor m₀ ω a g ^ (semiconfinedNu m₀ ω ħ a + 1 / 2) *
        semiconfinedNorm m₀ ω ħ a n := by rfl

/-- At `g = 0`, `semiconfinedFieldNorm` reduces to `semiconfinedNorm`. -/
@[simp] theorem semiconfinedFieldNorm_zero_field (m₀ ω ħ a : ℝ) (n : ℕ) :
    semiconfinedFieldNorm m₀ ω ħ a 0 n = semiconfinedNorm m₀ ω ħ a n := by
  rw [semiconfinedFieldNorm_def, semiconfinedFieldFactor_zero, Real.one_rpow, one_mul]

/-- Squared field-dependent normalization factor `(C_n^{gSC})²` for `m₀, ω, ħ, a > 0`. -/
theorem sq_semiconfinedFieldNorm {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (ha : 0 < a) (g : ℝ) (n : ℕ) :
    semiconfinedFieldNorm m₀ ω ħ a g n ^ 2 =
      (2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g) ^
          (2 * semiconfinedNu m₀ ω ħ a + 1) *
        ((n.factorial : ℝ) / Real.Gamma (n + 2 * semiconfinedNu m₀ ω ħ a + 1)) := by
  have hs := semiconfinedScale_pos hm₀ hω hħ ha
  have hg₀ : 0 ≤ semiconfinedFieldFactor m₀ ω a g := Real.sqrt_nonneg _
  rw [semiconfinedFieldNorm_def, mul_pow, sq_semiconfinedNorm hm₀ hω hħ ha n, ← Real.rpow_two,
    ← Real.rpow_mul hg₀,
    show (semiconfinedNu m₀ ω ħ a + 1 / 2) * 2 = 2 * semiconfinedNu m₀ ω ħ a + 1 by ring,
    ← mul_assoc, ← Real.mul_rpow hg₀ (by positivity : 0 ≤ 2 * semiconfinedScale m₀ ω ħ a),
    mul_comm (semiconfinedFieldFactor m₀ ω a g)]

/-- Stationary wavefunction `ψ_n^{gSC}(x)` of the semiconfined harmonic oscillator under an
external homogeneous field, extended by `0` on the barrier region `x ≤ -a`. -/
def semiconfinedWavefun (m₀ ω ħ a g : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if -a < x then
    semiconfinedFieldNorm m₀ ω ħ a g n * (x + a) ^ semiconfinedNu m₀ ω ħ a *
      Real.exp (-semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) *
      (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
        (2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a))
  else 0

/-- Unfolding formula for `semiconfinedWavefun`. -/
theorem semiconfinedWavefun_def (m₀ ω ħ a g : ℝ) (n : ℕ) (x : ℝ) :
    semiconfinedWavefun m₀ ω ħ a g n x =
      if -a < x then
        semiconfinedFieldNorm m₀ ω ħ a g n * (x + a) ^ semiconfinedNu m₀ ω ħ a *
          Real.exp (-semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) *
          (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
            (2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a))
      else 0 := by rfl

/-- Evaluation of `semiconfinedWavefun` on the open half-line `-a < x`. -/
theorem semiconfinedWavefun_of_gt {m₀ ω ħ a g : ℝ} (n : ℕ) {x : ℝ} (hx : -a < x) :
    semiconfinedWavefun m₀ ω ħ a g n x =
      semiconfinedFieldNorm m₀ ω ħ a g n * (x + a) ^ semiconfinedNu m₀ ω ħ a *
        Real.exp (-semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) *
        (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
          (2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) := by
  rw [semiconfinedWavefun_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Vanishing of `semiconfinedWavefun` on the wall region `x ≤ -a`. -/
theorem semiconfinedWavefun_of_le (m₀ ω ħ a g : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ -a) :
    semiconfinedWavefun m₀ ω ħ a g n x = 0 := by
  rw [semiconfinedWavefun_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- At `g = 0`, `semiconfinedWavefun` reduces to the zero-field stationary wavefunction. -/
theorem semiconfinedWavefun_zero_field (m₀ ω ħ a : ℝ) (n : ℕ) (x : ℝ) :
    semiconfinedWavefun m₀ ω ħ a 0 n x =
      if -a < x then
        semiconfinedNorm m₀ ω ħ a n * (x + a) ^ semiconfinedNu m₀ ω ħ a *
          Real.exp (-semiconfinedScale m₀ ω ħ a * (x + a)) *
          (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
            (2 * semiconfinedScale m₀ ω ħ a * (x + a))
      else 0 := by
  rw [semiconfinedWavefun_def]
  simp only [semiconfinedFieldNorm_zero_field, semiconfinedFieldFactor_zero, mul_one]

/-- Continuity of `semiconfinedWavefun m₀ ω ħ a g n` on all of `ℝ` whenever `m₀, ω, ħ, a > 0`. -/
theorem continuous_semiconfinedWavefun {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ)
    (ha : 0 < a) (g : ℝ) (n : ℕ) : Continuous (semiconfinedWavefun m₀ ω ħ a g n) := by
  have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rw [show semiconfinedWavefun m₀ ω ħ a g n = fun x : ℝ ↦
      semiconfinedFieldNorm m₀ ω ħ a g n * (max (x + a) 0) ^ semiconfinedNu m₀ ω ħ a *
        Real.exp (-semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) *
        (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval
          (2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (x + a)) from by
    ext x; by_cases hx : -a < x
    · rw [semiconfinedWavefun_of_gt n hx, max_eq_left (by linarith : 0 ≤ x + a)]
    · rw [semiconfinedWavefun_of_le m₀ ω ħ a g n (not_lt.mp hx),
        max_eq_right (by linarith [not_lt.mp hx] : x + a ≤ 0), Real.zero_rpow hν.ne']; simp]
  exact ((continuous_const.mul (((continuous_id.add continuous_const).max
    continuous_const).rpow_const fun _ ↦ Or.inr hν.le)).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).mul
    ((by simp_rw [Polynomial.eval_eq_sum_range]; fun_prop : Continuous fun y : ℝ ↦
      (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval y).comp
        (continuous_const.mul (continuous_id.add continuous_const)))

/-! ### BenDaniel–Duke Stationary Schrödinger Equation and Zero-Field Isospectrality -/

/-- Stationary energy eigenvalue `E_n` of the semiconfined harmonic oscillator with external
homogeneous field `g` under the BenDaniel–Duke kinetic energy operator. -/
def semiconfinedEnergy (m₀ ω ħ a g : ℝ) (n : ℕ) : ℝ :=
  ħ * ω * semiconfinedFieldFactor m₀ ω a g *
    ((n : ℝ) + semiconfinedNu m₀ ω ħ a + 1 / 2) - m₀ * ω ^ 2 * a ^ 2 - g * a

/-- Unfolding formula for `semiconfinedEnergy`. -/
theorem semiconfinedEnergy_def (m₀ ω ħ a g : ℝ) (n : ℕ) :
    semiconfinedEnergy m₀ ω ħ a g n =
      ħ * ω * semiconfinedFieldFactor m₀ ω a g *
        ((n : ℝ) + semiconfinedNu m₀ ω ħ a + 1 / 2) - m₀ * ω ^ 2 * a ^ 2 - g * a := by rfl

/-- At zero external field `g = 0` (`ħ ≠ 0`), the stationary energy spectrum `semiconfinedEnergy`
coincides identically with the canonical harmonic oscillator spectrum `ħ * ω * (n + 1 / 2)`. -/
theorem semiconfinedEnergy_zero_field {m₀ ω ħ a : ℝ} (hħ : ħ ≠ 0) (n : ℕ) :
    semiconfinedEnergy m₀ ω ħ a 0 n = ħ * ω * ((n : ℝ) + 1 / 2) := by
  rw [semiconfinedEnergy_def, semiconfinedFieldFactor_zero, semiconfinedNu_def, zero_mul, sub_zero]
  field_simp [hħ]
  ring

private def laguerreDiffOp (ν : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  (Polynomial.C ν - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) * Q + Polynomial.X * Q.derivative

private lemma hasDerivAt_rpow_exp_eval {ν β a c : ℝ} (Q : Polynomial ℝ) {y : ℝ} (hy : 0 < y + a) :
    HasDerivAt
      (fun z : ℝ ↦ c * (z + a) ^ ν * Real.exp (-β * (z + a)) * Q.eval (2 * β * (z + a)))
      (c * (y + a) ^ (ν - 1) * Real.exp (-β * (y + a)) *
        (laguerreDiffOp ν Q).eval (2 * β * (y + a)))
      y := by
  have hsh : HasDerivAt (fun z : ℝ ↦ z + a) 1 y := (hasDerivAt_id y).add_const a
  have h1 : HasDerivAt (fun z : ℝ ↦ c * (z + a) ^ ν) (c * (1 * ν * (y + a) ^ (ν - 1))) y :=
    (hsh.rpow_const (Or.inl hy.ne')).const_mul c
  have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-β * (z + a)))
      (Real.exp (-β * (y + a)) * (-β * 1)) y := (hsh.const_mul (-β)).exp
  have h3 : HasDerivAt (fun z : ℝ ↦ Q.eval (2 * β * (z + a)))
      (Q.derivative.eval (2 * β * (y + a)) * (2 * β * 1)) y :=
    HasDerivAt.comp (h₂ := fun u ↦ Q.eval u) y
      (Q.hasDerivAt (2 * β * (y + a))) (hsh.const_mul (2 * β))
  have h12 : HasDerivAt (fun z : ℝ ↦ c * (z + a) ^ ν * Real.exp (-β * (z + a)))
      (c * (1 * ν * (y + a) ^ (ν - 1)) * Real.exp (-β * (y + a)) +
        c * (y + a) ^ ν * (Real.exp (-β * (y + a)) * (-β * 1))) y := h1.mul h2
  refine (h12.mul h3).congr_deriv ?_
  have hrpow : (y + a) ^ ν = (y + a) ^ (ν - 1) * (y + a) := by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  simp only [laguerreDiffOp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, hrpow]
  ring

private lemma laguerreDiffOp_iter_genLaguerre (ν : ℝ) (n : ℕ) :
    laguerreDiffOp ν (laguerreDiffOp ν (Polynomial.genLaguerre ℝ (2 * ν) n)) =
      ((Polynomial.C ν - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) ^ 2 -
          Polynomial.C ((n : ℝ) + 1 / 2) * Polynomial.X) *
        Polynomial.genLaguerre ℝ (2 * ν) n := by
  have hode := Polynomial.genLaguerre_ode (K := ℝ) (2 * ν) n
  have hhalf : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
  dsimp only [laguerreDiffOp]
  simp only [map_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, mul_one, one_mul, map_mul,
    Polynomial.C_ofNat, Polynomial.C_1] at hode ⊢
  linear_combination Polynomial.X * hode -
    Polynomial.X ^ 2 * (Polynomial.genLaguerre ℝ (2 * ν) n).derivative * hhalf

/-- On the open half-line `-a < x`, `semiconfinedWavefun m₀ ω ħ a g n` satisfies the stationary
BenDaniel–Duke Schrödinger equation with effective mass `a * m₀ / (a + x)`, confining harmonic
oscillator plus homogeneous field potential `1 / 2 * (a * m₀ / (a + x)) * ω ^ 2 * x ^ 2 + g * x`,
and energy eigenvalue `semiconfinedEnergy m₀ ω ħ a g n`. -/
theorem semiconfinedWavefun_benDanielDuke_ode {m₀ ω ħ a g : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω)
    (hħ : 0 < ħ) (ha : 0 < a) (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) (n : ℕ) {x : ℝ}
    (hx : -a < x) :
    -(ħ ^ 2 / 2) *
        deriv (fun y : ℝ ↦ ((a + y) / (a * m₀)) *
          deriv (semiconfinedWavefun m₀ ω ħ a g n) y) x +
      (1 / 2 * (a * m₀ / (a + x)) * ω ^ 2 * x ^ 2 + g * x) *
        semiconfinedWavefun m₀ ω ħ a g n x =
      semiconfinedEnergy m₀ ω ħ a g n * semiconfinedWavefun m₀ ω ħ a g n x := by
  set ν := semiconfinedNu m₀ ω ħ a
  set s := semiconfinedScale m₀ ω ħ a
  set g₀ := semiconfinedFieldFactor m₀ ω a g
  set C := semiconfinedFieldNorm m₀ ω ħ a g n
  set P := Polynomial.genLaguerre ℝ (2 * ν) n
  let β := s * g₀
  let wf : ℝ → ℝ := fun y ↦ C * (y + a) ^ ν * Real.exp (-β * (y + a)) * P.eval (2 * β * (y + a))
  have hflux_eq :
      (fun y : ℝ ↦ ((a + y) / (a * m₀)) * deriv (semiconfinedWavefun m₀ ω ħ a g n) y) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (C / (a * m₀)) * (y + a) ^ ν * Real.exp (-β * (y + a)) *
          (laguerreDiffOp ν P).eval (2 * β * (y + a)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hya : 0 < y + a := by linarith [mem_Ioi.mp hy]
    have hev : semiconfinedWavefun m₀ ω ħ a g n =ᶠ[𝓝 y] wf := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      rw [semiconfinedWavefun_of_gt n hz]
      dsimp only [wf, β, C, ν, s, g₀, P]
      rw [show -s * g₀ * (z + a) = -(s * g₀) * (z + a) by ring,
        show 2 * s * g₀ * (z + a) = 2 * (s * g₀) * (z + a) by ring]
    rw [hev.deriv_eq, (hasDerivAt_rpow_exp_eval P hya).deriv]
    have hrpow : (a + y) * (y + a) ^ (ν - 1) = (y + a) ^ ν := by
      rw [add_comm a y, ← Real.rpow_one_add' hya.le (by linarith [semiconfinedNu_pos hm₀ hω hħ ha]),
        add_sub_cancel]
    calc ((a + y) / (a * m₀)) * (C * (y + a) ^ (ν - 1) * Real.exp (-β * (y + a)) *
            (laguerreDiffOp ν P).eval (2 * β * (y + a)))
        = (C / (a * m₀)) * ((a + y) * (y + a) ^ (ν - 1)) * Real.exp (-β * (y + a)) *
            (laguerreDiffOp ν P).eval (2 * β * (y + a)) := by ring
      _ = (C / (a * m₀)) * (y + a) ^ ν * Real.exp (-β * (y + a)) *
            (laguerreDiffOp ν P).eval (2 * β * (y + a)) := by rw [hrpow]
  have hxa : 0 < x + a := by linarith
  have hax : a + x ≠ 0 := by linarith
  rw [hflux_eq.deriv_eq, (hasDerivAt_rpow_exp_eval (laguerreDiffOp ν P) hxa).deriv,
    laguerreDiffOp_iter_genLaguerre, semiconfinedWavefun_of_gt n hx, semiconfinedEnergy_def]
  have hrpow_div : (x + a) ^ (ν - 1) = (x + a) ^ ν / (x + a) := by
    rw [← Real.rpow_sub_one hxa.ne']
  have hg₀_sq : g₀ ^ 2 = 1 + 2 * (g / (m₀ * ω ^ 2)) / a := sq_semiconfinedFieldFactor hg.le
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, hrpow_div]
  dsimp only [β, P]
  rw [show -s * g₀ * (x + a) = -(s * g₀) * (x + a) by ring,
    show 2 * s * g₀ * (x + a) = 2 * (s * g₀) * (x + a) by ring]
  set E_exp := Real.exp (-(s * g₀) * (x + a))
  set L_val := (Polynomial.genLaguerre ℝ (2 * ν) n).eval (2 * (s * g₀) * (x + a))
  have hscalar :
      -(ħ ^ 2 / 2) * (((ν - s * g₀ * (x + a)) ^ 2 -
          (2 * (n : ℝ) + 1) * (s * g₀ * (x + a))) / (a * m₀ * (x + a))) +
        (1 / 2 * (a * m₀ / (a + x)) * ω ^ 2 * x ^ 2 + g * x) =
      ħ * ω * g₀ * ((n : ℝ) + ν + 1 / 2) - m₀ * ω ^ 2 * a ^ 2 - g * a := by
    have h1 : (ν - s * g₀ * (x + a)) ^ 2 =
        ν ^ 2 - 2 * ν * s * g₀ * (x + a) + s ^ 2 * g₀ ^ 2 * (x + a) ^ 2 := by ring
    rw [h1, hg₀_sq]
    dsimp only [ν, s]
    rw [semiconfinedNu_def, semiconfinedScale_def]
    field_simp [hm₀.ne', hω.ne', hħ.ne', ha.ne', hxa.ne', hax]
    ring
  calc -(ħ ^ 2 / 2) * ((C / (a * m₀)) * ((x + a) ^ ν / (x + a)) * E_exp *
          (((ν - 1 / 2 * (2 * (s * g₀) * (x + a))) ^ 2 -
            ((n : ℝ) + 1 / 2) * (2 * (s * g₀) * (x + a))) * L_val)) +
        (1 / 2 * (a * m₀ / (a + x)) * ω ^ 2 * x ^ 2 + g * x) * (C * (x + a) ^ ν * E_exp * L_val)
      = (-(ħ ^ 2 / 2) * (((ν - s * g₀ * (x + a)) ^ 2 -
            (2 * (n : ℝ) + 1) * (s * g₀ * (x + a))) / (a * m₀ * (x + a))) +
          (1 / 2 * (a * m₀ / (a + x)) * ω ^ 2 * x ^ 2 + g * x)) *
          (C * (x + a) ^ ν * E_exp * L_val) := by
        field_simp [ha.ne', hm₀.ne', hxa.ne', hax]
    _ = (ħ * ω * g₀ * ((n : ℝ) + ν + 1 / 2) - m₀ * ω ^ 2 * a ^ 2 - g * a) *
          (C * (x + a) ^ ν * E_exp * L_val) := by rw [hscalar]

/-! ### Half-Line and Full-Line Orthonormality -/

private lemma semiconfinedWavefun_mul_eq_on_Ioi {m₀ ω ħ a g : ℝ} (m n : ℕ)
    (hg₀ : 0 < semiconfinedFieldFactor m₀ ω a g) (hs : 0 < semiconfinedScale m₀ ω ħ a)
    {u : ℝ} (hu : 0 < u) :
    let κ := 2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g
    semiconfinedWavefun m₀ ω ħ a g m (u / κ - a) *
        semiconfinedWavefun m₀ ω ħ a g n (u / κ - a) =
      semiconfinedFieldNorm m₀ ω ħ a g m * semiconfinedFieldNorm m₀ ω ħ a g n *
        κ ^ (-(2 * semiconfinedNu m₀ ω ħ a)) *
        ((Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) m).eval u *
          (Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n).eval u *
          (u ^ (2 * semiconfinedNu m₀ ω ħ a) * Real.exp (-u))) := by
  intro κ; set ν := semiconfinedNu m₀ ω ħ a; have hκ : 0 < κ := by positivity
  have hgt : -a < u / κ - a := by linarith [div_pos hu hκ]
  have hexp_arg : -semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (u / κ) =
      -u / 2 := by dsimp only [κ]; field_simp [hκ.ne']
  have hlag_arg : 2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g * (u / κ) =
      u := by dsimp only [κ]; field_simp [hκ.ne']
  have hrpow : (u / κ) ^ ν * (u / κ) ^ ν = κ ^ (-(2 * ν)) * u ^ (2 * ν) := by
    rw [← Real.rpow_add (div_pos hu hκ), Real.div_rpow hu.le hκ.le, div_eq_mul_inv,
      ← Real.rpow_neg hκ.le, show ν + ν = 2 * ν by ring, mul_comm (u ^ _)]
  rw [semiconfinedWavefun_of_gt m hgt, semiconfinedWavefun_of_gt n hgt, sub_add_cancel,
    hexp_arg, hlag_arg]
  calc _ = semiconfinedFieldNorm m₀ ω ħ a g m * semiconfinedFieldNorm m₀ ω ħ a g n *
          ((u / κ) ^ ν * (u / κ) ^ ν) * (Real.exp (-u / 2) * Real.exp (-u / 2)) *
          ((Polynomial.genLaguerre ℝ (2 * ν) m).eval u *
            (Polynomial.genLaguerre ℝ (2 * ν) n).eval u) := by ring
    _ = _ := by rw [hrpow, ← Real.exp_add, show -u / 2 + -u / 2 = -u by ring]; ring

private lemma image_div_sub_Ioi {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    (fun u : ℝ ↦ u / κ - a) '' Ioi 0 = Ioi (-a) := by
  ext x; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ by linarith [div_pos hu hκ],
    fun hx ↦ ⟨κ * (x + a), mul_pos hκ (by linarith),
      by rw [mul_div_cancel_left₀ _ hκ.ne', add_sub_cancel_right]⟩⟩

private lemma injOn_div_sub_Ioi {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    InjOn (fun u : ℝ ↦ u / κ - a) (Ioi 0) := fun _ _ _ _ huv ↦
  (div_left_inj₀ hκ.ne').mp (by linarith)

section PosWavefun

variable {m₀ ω ħ a : ℝ} (hm₀ : 0 < m₀) (hω : 0 < ω) (hħ : 0 < ħ) (ha : 0 < a)
include hm₀ hω hħ ha

private lemma integrable_semiconfinedWavefun_mul (g : ℝ) (m n : ℕ) :
    Integrable (fun x : ℝ ↦ semiconfinedWavefun m₀ ω ħ a g m x *
      semiconfinedWavefun m₀ ω ħ a g n x) volume := by
  have hs := semiconfinedScale_pos hm₀ hω hħ ha; have hν := semiconfinedNu_pos hm₀ hω hħ ha
  rcases le_or_gt (1 + 2 * (g / (m₀ * ω ^ 2)) / a) 0 with hg_le | hg_pos
  · have hg₀ : semiconfinedFieldFactor m₀ ω a g = 0 := Real.sqrt_eq_zero'.mpr hg_le
    refine (integrable_zero ℝ ℝ volume).congr (.of_forall fun x ↦ ?_); dsimp only; symm
    by_cases hx : -a < x
    · rw [semiconfinedWavefun_of_gt m hx, semiconfinedFieldNorm_def, hg₀,
        Real.zero_rpow (by linarith : semiconfinedNu m₀ ω ħ a + 1 / 2 ≠ 0)]; simp
    · simp [semiconfinedWavefun_of_le m₀ ω ħ a g m (not_lt.mp hx)]
  · have hg₀ := semiconfinedFieldFactor_pos hg_pos
    let κ := 2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g
    have hκ : 0 < κ := by positivity
    let P := Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) m *
      Polynomial.genLaguerre ℝ (2 * semiconfinedNu m₀ ω ħ a) n
    have hpoly : IntegrableOn (fun u : ℝ ↦ (|1 / κ| * (semiconfinedFieldNorm m₀ ω ħ a g m *
        semiconfinedFieldNorm m₀ ω ħ a g n * κ ^ (-(2 * semiconfinedNu m₀ ω ħ a)))) *
        (P.eval u * (u ^ (2 * semiconfinedNu m₀ ω ħ a) * Real.exp (-u)))) (Ioi 0) :=
      (Polynomial.integrableOn_poly_mul_laguerreWeight (by linarith) P).const_mul _
    have hIoi : IntegrableOn (fun x : ℝ ↦ semiconfinedWavefun m₀ ω ħ a g m x *
        semiconfinedWavefun m₀ ω ħ a g n x) (Ioi (-a)) := by
      rw [← image_div_sub_Ioi hκ a]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun u _ ↦ (((hasDerivAt_id' u).div_const κ).sub_const a).hasDerivWithinAt)
        (injOn_div_sub_Ioi hκ a) (fun x ↦ semiconfinedWavefun m₀ ω ħ a g m x *
          semiconfinedWavefun m₀ ω ħ a g n x)).mpr (hpoly.congr_fun (fun u hu ↦ by
        dsimp only; rw [smul_eq_mul, semiconfinedWavefun_mul_eq_on_Ioi m n hg₀ hs hu]
        simp only [P, Polynomial.eval_mul]; ring) measurableSet_Ioi)
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hIoi).congr (.of_forall fun x ↦ ?_)
    dsimp only; by_cases hx : x ∈ Ioi (-a)
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx, semiconfinedWavefun_of_le m₀ ω ħ a g m (not_lt.mp hx),
        zero_mul]

/-- Orthonormality on `(-a, ∞)` of the field-dependent semiconfined harmonic oscillator
wavefunctions. -/
theorem integral_Ioi_semiconfinedWavefun_mul {g : ℝ}
    (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) (m n : ℕ) :
    ∫ x in Set.Ioi (-a), semiconfinedWavefun m₀ ω ħ a g m x *
        semiconfinedWavefun m₀ ω ħ a g n x = if m = n then 1 else 0 := by
  have hs := semiconfinedScale_pos hm₀ hω hħ ha; have hν := semiconfinedNu_pos hm₀ hω hħ ha
  have hg₀ := semiconfinedFieldFactor_pos hg; set ν := semiconfinedNu m₀ ω ħ a
  let κ := 2 * semiconfinedScale m₀ ω ħ a * semiconfinedFieldFactor m₀ ω a g
  have hκ : 0 < κ := by positivity
  rw [← image_div_sub_Ioi hκ a, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (((hasDerivAt_id' u).div_const κ).sub_const a).hasDerivWithinAt)
    (injOn_div_sub_Ioi hκ a), show ∫ u in Ioi (0 : ℝ), |1 / κ| • (semiconfinedWavefun m₀ ω ħ a g m
      (u / κ - a) * semiconfinedWavefun m₀ ω ħ a g n (u / κ - a)) = (semiconfinedFieldNorm m₀ ω ħ a
        g m * semiconfinedFieldNorm m₀ ω ħ a g n * κ ^ (-(2 * ν + 1))) * ∫ u in Ioi (0 : ℝ),
        (Polynomial.genLaguerre ℝ (2 * ν) m).eval u * (Polynomial.genLaguerre ℝ (2 * ν) n).eval u *
          (u ^ (2 * ν) * Real.exp (-u)) by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [smul_eq_mul, one_div, abs_of_pos (inv_pos.mpr hκ),
      semiconfinedWavefun_mul_eq_on_Ioi m n hg₀ hs hu, ← show κ⁻¹ * κ ^ (-(2 * ν)) =
        κ ^ (-(2 * ν + 1)) by rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; congr 1; ring]
    ring, Polynomial.integral_genLaguerre_mul (by linarith) m n]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hsq := sq_semiconfinedFieldNorm hm₀ hω hħ ha g m; rw [sq] at hsq; rw [hsq]
    have hΓ : Real.Gamma (2 * ν + m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [show (m : ℝ) + 2 * ν + 1 = 2 * ν + m + 1 by ring,
      show κ ^ (2 * ν + 1) * ((m.factorial : ℝ) / Real.Gamma (2 * ν + m + 1)) *
        κ ^ (-(2 * ν + 1)) * (Real.Gamma (2 * ν + m + 1) / (m.factorial : ℝ)) =
      (κ ^ (2 * ν + 1) * κ ^ (-(2 * ν + 1))) * (((m.factorial : ℝ) / Real.Gamma (2 * ν + m + 1)) *
        (Real.Gamma (2 * ν + m + 1) / (m.factorial : ℝ))) by ring,
      ← Real.rpow_add hκ, add_neg_cancel, Real.rpow_zero, one_mul]
    field_simp [hΓ, hfac]
  · simp [hmn]

/-- Full-line orthonormality of the semiconfined oscillator wavefunctions `ψ_n^{gSC}`. -/
theorem integral_semiconfinedWavefun_mul {g : ℝ}
    (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) (m n : ℕ) :
    ∫ x : ℝ, semiconfinedWavefun m₀ ω ħ a g m x * semiconfinedWavefun m₀ ω ħ a g n x =
      if m = n then 1 else 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [mem_Ioi, not_lt] at hx; rw [semiconfinedWavefun_of_le m₀ ω ħ a g m hx, zero_mul]]
  exact integral_Ioi_semiconfinedWavefun_mul hm₀ hω hħ ha hg m n

/-- Square-integrability (`MemLp ... 2 volume`) of `(semiconfinedWavefun m₀ ω ħ a g n · : ℝ → ℂ)`
for `m₀, ω, ħ, a > 0`. -/
theorem memLp_semiconfinedWavefun (g : ℝ) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (semiconfinedWavefun m₀ ω ħ a g n x : ℂ)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (semiconfinedWavefun m₀ ω ħ a g n x : ℂ))
      volume := (Complex.continuous_ofReal.comp
    (continuous_semiconfinedWavefun hm₀ hω hħ ha g n)).aestronglyMeasurable
  rw [← memLp_norm_rpow_iff hmeas (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top,
    ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top, memLp_one_iff_integrable]
  refine (integrable_semiconfinedWavefun_mul hm₀ hω hħ ha g n n).congr (.of_forall fun x ↦ ?_)
  simp [Complex.norm_real, Real.norm_eq_abs, sq]

/-- `L²` normalization `∫ x, ‖ψ_n^{gSC}(x)‖² = 1`. -/
theorem integral_norm_sq_semiconfinedWavefun {g : ℝ}
    (hg : 0 < 1 + 2 * (g / (m₀ * ω ^ 2)) / a) (n : ℕ) :
    ∫ x : ℝ, ‖(semiconfinedWavefun m₀ ω ħ a g n x : ℂ)‖ ^ 2 = 1 := by
  have heq : (fun x : ℝ ↦ ‖(semiconfinedWavefun m₀ ω ħ a g n x : ℂ)‖ ^ 2) =
      fun x : ℝ ↦ semiconfinedWavefun m₀ ω ħ a g n x * semiconfinedWavefun m₀ ω ħ a g n x := by
    ext x; simp [Complex.norm_real, Real.norm_eq_abs, sq]
  rw [heq, integral_semiconfinedWavefun_mul hm₀ hω hħ ha hg n n, ite_eq_left_iff.mpr (fun h ↦
    absurd rfl h)]

/-- Zero-field (`g = 0`) orthonormality on `(-a, ∞)`. -/
theorem integral_Ioi_semiconfinedWavefun_zero_field_mul (m n : ℕ) :
    ∫ x in Set.Ioi (-a), semiconfinedWavefun m₀ ω ħ a 0 m x *
        semiconfinedWavefun m₀ ω ħ a 0 n x = if m = n then 1 else 0 :=
  integral_Ioi_semiconfinedWavefun_mul hm₀ hω hħ ha (by norm_num) m n

/-- Zero-field (`g = 0`) full-line orthonormality. -/
theorem integral_semiconfinedWavefun_zero_field_mul (m n : ℕ) :
    ∫ x : ℝ, semiconfinedWavefun m₀ ω ħ a 0 m x * semiconfinedWavefun m₀ ω ħ a 0 n x =
      if m = n then 1 else 0 :=
  integral_semiconfinedWavefun_mul hm₀ hω hħ ha (by norm_num) m n

/-- Zero-field (`g = 0`) `L²` normalization `∫ x, ‖ψ_n^{SC}(x)‖² = 1`. -/
theorem integral_norm_sq_semiconfinedWavefun_zero_field (n : ℕ) :
    ∫ x : ℝ, ‖(semiconfinedWavefun m₀ ω ħ a 0 n x : ℂ)‖ ^ 2 = 1 :=
  integral_norm_sq_semiconfinedWavefun hm₀ hω hħ ha (by norm_num) n

end PosWavefun

/-! ### Non-Vacuity Witnesses (`m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`) -/

/-- Non-vacuity witness: at `m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`, every stationary state `n`
satisfies `∫ x, ‖ψ_n^{SC}(x)‖² = 1`. -/
theorem semiconfinedWavefun_witness_norm_sq (n : ℕ) :
    ∫ x : ℝ, ‖(semiconfinedWavefun 1 1 1 2 0 n x : ℂ)‖ ^ 2 = 1 :=
  integral_norm_sq_semiconfinedWavefun_zero_field one_pos one_pos one_pos two_pos n

/-- Non-vacuity witness: at `m₀ = 1, ω = 1, ħ = 1, a = 2, g = 0`, every stationary state `n` on
`-2 < x` satisfies the BenDaniel–Duke Schrödinger equation with eigenvalue `(n : ℝ) + 1 / 2`. -/
theorem semiconfinedWavefun_witness_benDanielDuke_ode (n : ℕ) {x : ℝ} (hx : -2 < x) :
    -(1 / 2 : ℝ) *
        deriv (fun y : ℝ ↦ ((2 + y) / 2) * deriv (semiconfinedWavefun 1 1 1 2 0 n) y) x +
      (1 / 2 * (2 / (2 + x)) * x ^ 2) * semiconfinedWavefun 1 1 1 2 0 n x =
      ((n : ℝ) + 1 / 2) * semiconfinedWavefun 1 1 1 2 0 n x := by
  have hode := semiconfinedWavefun_benDanielDuke_ode (g := 0) one_pos one_pos one_pos two_pos
    (by norm_num) n hx
  rw [semiconfinedEnergy_zero_field one_ne_zero] at hode
  simpa using hode

end Papers.arxiv_2302_12673

end
