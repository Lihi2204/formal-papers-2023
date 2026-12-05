module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ruschel, Benoit Huard, "Sounding the
   metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory
   response to on-off glucose infusion", arXiv:2310.02697, https://arxiv.org/abs/2310.02697.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_02697.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-`β₁` Hopf Perturbation Asymptotics and Constant-Infusion Equilibrium Variation

This module formalizes the small-`β₁` regular perturbation analysis of the Hopf bifurcation curve
and the dependence of the constant-infusion glucose-insulin steady state on the exogenous glucose
infusion rate `G_in` studied by Ruschel and Huard under standard Lean axioms.

Specifically, we formalize:
1. The zeroth-order Hopf frequency `ω₀`, its positivity and unique positive quartic root
   characterization `(ω² - α₀)² + α₁² ω² = β₂²`, the zeroth-order total delay `τ₂(ω₀)` (in both
   `arccos` and `arctan` forms), the exact `β₁ = 0` root property of the zeroth-order critical
   line `τ_I ↦ τ₂(ω₀) - τ_I`, and its constant derivative `-1`.
2. Local existence, global uniqueness on `(0, ∞)` for small `|β₁|`, exact two-delay characteristic
   equation satisfaction, and `β₁ → 0` convergence of both the exact implicit Hopf frequency
   `ω(β₁) → ω₀` and the critical glucose delay `τ_G(β₁) → τ₂(ω₀) - τ_I`.
3. The printed first-order coefficient `printedOmega1` and its arithmetic-geometric mean upper
   bound `(2 √(α₁ - α₀))⁻¹ τ_I`, the exact implicit first-order perturbation derivative
   `exactOmega1` proved via `HasDerivAt` along any small-`β₁` Hopf frequency branch, the
   closed-form verification at `τ_I = 0`, the `β₁ → 0` limit of the first-order parametric curve
   approximation, and concrete counterexamples at the physiological fasting equilibrium (`τ_I = 0`
   and `τ_I = 5`) showing `exactOmega1 ≠ printedOmega1`.
4. Strict monotonicity of both steady-state components `G*(G_in)` and `I*(G_in)` with respect to
   constant glucose infusion `G_in ≥ 0`, linear enclosures for `G*(G_in)`, divergence
   `G*(G_in) → +∞`, and insulin saturation `I*(G_in) → R_m / d` as `G_in → +∞`.

## Main declarations

- `Papers.«arxiv-2310.02697».omega0`, `Papers.«arxiv-2310.02697».tau2Zero`,
  `Papers.«arxiv-2310.02697».zeroOrderHopfTauG`: zeroth-order Hopf frequency, total delay, and
  slope-`-1` critical delay line.
- `Papers.«arxiv-2310.02697».IsSmallBeta1HopfFreq`, `Papers.«arxiv-2310.02697».perturbedTau2`,
  `Papers.«arxiv-2310.02697».existsUnique_isSmallBeta1HopfFreq`,
  `Papers.«arxiv-2310.02697».tendsto_perturbedTauG_zeroOrderHopfTauG`: exact implicit small-`β₁`
  Hopf branch existence, uniqueness, characteristic root property, and `β₁ → 0` convergence.
- `Papers.«arxiv-2310.02697».printedOmega1`, `Papers.«arxiv-2310.02697».printedOmega1_le`,
  `Papers.«arxiv-2310.02697».exactOmega1`,
  `Papers.«arxiv-2310.02697».hasDerivAt_isSmallBeta1HopfFreq`,
  `Papers.«arxiv-2310.02697».firstOrderApproxHopfTauG`: printed vs. exact first-order `β₁`
  frequency perturbation coefficient, AM-GM bound, and first-order curve approximation.
- `Papers.«arxiv-2310.02697».fastingOmega0`, `Papers.«arxiv-2310.02697».fastingTau2Zero`,
  `Papers.«arxiv-2310.02697».fastingPrintedOmega1`, `Papers.«arxiv-2310.02697».fastingExactOmega1`,
  `Papers.«arxiv-2310.02697».fastingExactOmega1_zero_ne_fastingPrintedOmega1_zero`,
  `Papers.«arxiv-2310.02697».fastingExactOmega1_five_ne_fastingPrintedOmega1_five`: physiological
  fasting specializations and statement-discrepancy counterexamples.
- `Papers.«arxiv-2310.02697».constInfusionEquilibrium_fst_lt`,
  `Papers.«arxiv-2310.02697».constInfusionEquilibrium_snd_lt`,
  `Papers.«arxiv-2310.02697».tendsto_constInfusionEquilibrium_fst_atTop`,
  `Papers.«arxiv-2310.02697».tendsto_constInfusionEquilibrium_snd_atTop`: strict monotonicity and
  large-infusion asymptotics of the constant-infusion steady state.

## Source correspondence

- `main.tex` (`arXiv:2310.02697v1`):
  - Results, lines 185–193: response of the constant-infusion steady state and oscillation
    regime to increasing constant glucose infusion `G_in`.
  - Methods, Subsection 2, lines 417–431: small-`β₁` regular perturbation expansion `ω₀`
    (line 419), `ω₁` and its AM-GM inequality (line 421), first-order approximation of `H`
    (line 427), and zeroth-order slope-`-1` limit `τ_I ↦ τ₂(ω₀) - τ_I` as `β₁ → 0` (line 430).
-/

public section

namespace Papers.arxiv_2310_02697

open Real Set Filter Topology

/-! ### 1. Zeroth-Order Hopf Frequency `ω₀` and Slope-`-1` Critical Line -/

/-- Zeroth-order (`β₁ = 0`) Hopf frequency
`ω₀ = √(α₀ - α₁² / 2 + √((α₀ - α₁² / 2)² + β₂² - α₀²))`. -/
noncomputable def omega0 (a1 a0 b2 : ℝ) : ℝ :=
  Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2))

theorem omega0_def (a1 a0 b2 : ℝ) :
    omega0 a1 a0 b2 =
      Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2)) := by
  rfl

/-- Nonnegativity of `omega0 a1 a0 b2` for all real arguments. -/
theorem omega0_nonneg (a1 a0 b2 : ℝ) : 0 ≤ omega0 a1 a0 b2 :=
  Real.sqrt_nonneg _

private lemma omega0_radicand_nonneg {a1 a0 b2 : ℝ} (hab : |a0| ≤ b2) :
    0 ≤ a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by
  have hb2 : 0 ≤ b2 := le_trans (abs_nonneg a0) hab
  have hsq : a0 ^ 2 ≤ b2 ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hb2]
    exact hab
  set u := a0 - a1 ^ 2 / 2
  have hle : |u| ≤ Real.sqrt (u ^ 2 + b2 ^ 2 - a0 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith [neg_abs_le u]

private lemma omega0_radicand_pos {a1 a0 b2 : ℝ} (hab : |a0| < b2) :
    0 < a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hsq : a0 ^ 2 < b2 ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hb2]
    exact hab
  set u := a0 - a1 ^ 2 / 2
  have hlt : |u| < Real.sqrt (u ^ 2 + b2 ^ 2 - a0 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  linarith [neg_abs_le u]

/-- Strict positivity of the zeroth-order Hopf frequency `omega0 a1 a0 b2` whenever `|a0| < b2`. -/
theorem omega0_pos {a1 a0 b2 : ℝ} (hab : |a0| < b2) : 0 < omega0 a1 a0 b2 := by
  rw [omega0_def]
  exact Real.sqrt_pos.mpr (omega0_radicand_pos hab)

/-- Explicit formula for `omega0 a1 a0 b2 ^ 2` when `|a0| ≤ b2`. -/
theorem omega0_sq {a1 a0 b2 : ℝ} (hab : |a0| ≤ b2) :
    omega0 a1 a0 b2 ^ 2 =
      a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by
  rw [omega0_def]
  exact Real.sq_sqrt (omega0_radicand_nonneg hab)

/-- Algebraic simplification of `2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2` when `|a0| ≤ b2`. -/
theorem two_mul_omega0_sq_sub_add_sq {a1 a0 b2 : ℝ} (hab : |a0| ≤ b2) :
    2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2 =
      2 * Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by
  rw [omega0_sq hab]
  ring

/-- Strict positivity of the Jacobian factor `2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2` whenever
`|a0| < b2`. -/
theorem two_mul_omega0_sq_sub_add_sq_pos {a1 a0 b2 : ℝ} (hab : |a0| < b2) :
    0 < 2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2 := by
  rw [two_mul_omega0_sq_sub_add_sq hab.le]
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hsq : a0 ^ 2 < b2 ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hb2]
    exact hab
  have hrad : 0 < (a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2 := by
    nlinarith [sq_nonneg (a0 - a1 ^ 2 / 2)]
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr hrad)

/-- `omega0 a1 a0 b2` satisfies `(ω₀² - α₀)² + α₁² ω₀² = β₂²` whenever `|a0| ≤ b2`. -/
theorem omega0_quartic_eq {a1 a0 b2 : ℝ} (hab : |a0| ≤ b2) :
    (omega0 a1 a0 b2 ^ 2 - a0) ^ 2 + a1 ^ 2 * omega0 a1 a0 b2 ^ 2 = b2 ^ 2 := by
  have hb2 : 0 ≤ b2 := le_trans (abs_nonneg a0) hab
  have hsq : a0 ^ 2 ≤ b2 ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hb2]
    exact hab
  set S := Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2)
  have hS_sq : S ^ 2 = (a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (a0 - a1 ^ 2 / 2)])
  have hω_sq : omega0 a1 a0 b2 ^ 2 = a0 - a1 ^ 2 / 2 + S := omega0_sq hab
  calc (omega0 a1 a0 b2 ^ 2 - a0) ^ 2 + a1 ^ 2 * omega0 a1 a0 b2 ^ 2
      = (S - a1 ^ 2 / 2) ^ 2 + a1 ^ 2 * (a0 - a1 ^ 2 / 2 + S) := by
          rw [hω_sq]; ring
    _ = S ^ 2 + a1 ^ 2 * a0 - a1 ^ 4 / 4 := by ring
    _ = b2 ^ 2 := by rw [hS_sq]; ring

/-- Unique positive root characterization of `omega0 a1 a0 b2` for the `β₁ = 0` Hopf modulus
equation `(ω² - α₀)² + α₁² ω² = β₂²` under `|a0| < b2`. -/
theorem quartic_eq_iff_omega0 {a1 a0 b2 ω : ℝ} (hab : |a0| < b2) (hω : 0 < ω) :
    (ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2 = b2 ^ 2 ↔ ω = omega0 a1 a0 b2 := by
  constructor
  · intro heq
    have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
    have hsq : a0 ^ 2 < b2 ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hb2]
      exact hab
    set u := a0 - a1 ^ 2 / 2
    have hcomp : (ω ^ 2 - u) ^ 2 = u ^ 2 + b2 ^ 2 - a0 ^ 2 := by
      calc (ω ^ 2 - u) ^ 2
          = (ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2 + u ^ 2 - a0 ^ 2 := by
              simp only [u]; ring
        _ = u ^ 2 + b2 ^ 2 - a0 ^ 2 := by rw [heq]; ring
    have hpos_sub : 0 < ω ^ 2 - u := by
      by_contra hle
      push Not at hle
      have hω2 : 0 < ω ^ 2 := sq_pos_of_pos hω
      nlinarith
    have hsub_eq : ω ^ 2 - u = Real.sqrt (u ^ 2 + b2 ^ 2 - a0 ^ 2) := by
      rw [← hcomp, Real.sqrt_sq hpos_sub.le]
    have hω_sq : ω ^ 2 = u + Real.sqrt (u ^ 2 + b2 ^ 2 - a0 ^ 2) := by linarith
    rw [omega0_def, ← hω_sq, Real.sqrt_sq hω.le]
  · rintro rfl
    exact omega0_quartic_eq hab.le

/-- Criterion `a0 < omega0 a1 a0 b2 ^ 2 ↔ a0 * a1 ^ 2 < b2 ^ 2` when `|a0| < b2`. -/
theorem lt_omega0_sq_iff {a1 a0 b2 : ℝ} (hab : |a0| < b2) :
    a0 < omega0 a1 a0 b2 ^ 2 ↔ a0 * a1 ^ 2 < b2 ^ 2 := by
  rw [omega0_sq hab.le]
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hsq : a0 ^ 2 < b2 ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hb2]
    exact hab
  have hrad : 0 ≤ (a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2 := by
    nlinarith [sq_nonneg (a0 - a1 ^ 2 / 2)]
  constructor
  · intro hlt
    have hhalf : a1 ^ 2 / 2 < Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by linarith
    have hsq_lt : (a1 ^ 2 / 2) ^ 2 < (a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2 := by
      nlinarith [Real.sq_sqrt hrad, sq_nonneg a1]
    nlinarith
  · intro hlt
    have hsq_lt : (a1 ^ 2 / 2) ^ 2 < (a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2 := by nlinarith
    have hhalf : a1 ^ 2 / 2 < Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - a0 ^ 2) := by
      have hlt_s := Real.sqrt_lt_sqrt (by positivity) hsq_lt
      rwa [Real.sqrt_sq (by positivity : 0 ≤ a1 ^ 2 / 2)] at hlt_s
    linarith

/-- Zeroth-order total delay `τ₂(ω₀) = arccos((ω₀² - α₀) / β₂) / ω₀` at `β₁ = 0`. -/
noncomputable def tau2Zero (a1 a0 b2 : ℝ) : ℝ :=
  Real.arccos ((omega0 a1 a0 b2 ^ 2 - a0) / b2) / omega0 a1 a0 b2

theorem tau2Zero_def (a1 a0 b2 : ℝ) :
    tau2Zero a1 a0 b2 = Real.arccos ((omega0 a1 a0 b2 ^ 2 - a0) / b2) / omega0 a1 a0 b2 := by
  rfl

/-- Strict positivity of `tau2Zero a1 a0 b2` when `0 < a1` and `|a0| < b2`. -/
theorem tau2Zero_pos {a1 a0 b2 : ℝ} (ha1 : 0 < a1) (hab : |a0| < b2) :
    0 < tau2Zero a1 a0 b2 := by
  rw [tau2Zero_def]
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hω0 : 0 < omega0 a1 a0 b2 := omega0_pos hab
  have hq := omega0_quartic_eq (a1 := a1) hab.le
  have hlt1 : (omega0 a1 a0 b2 ^ 2 - a0) / b2 < 1 := by
    rw [div_lt_one hb2]
    have hpos : 0 < a1 ^ 2 * omega0 a1 a0 b2 ^ 2 := by positivity
    have hsq : (omega0 a1 a0 b2 ^ 2 - a0) ^ 2 < b2 ^ 2 := by linarith
    exact lt_of_abs_lt ((sq_lt_sq.mp hsq).trans_eq (abs_of_pos hb2))
  exact div_pos (Real.arccos_pos.mpr hlt1) hω0

/-- Agreement of `tau2Zero a1 a0 b2` with the `arctan` formula
`arctan(α₁ ω₀ / (ω₀² - α₀)) / ω₀` when `0 < a1`, `|a0| < b2`, and `a0 < ω₀²`. -/
theorem tau2Zero_eq_arctan {a1 a0 b2 : ℝ} (ha1 : 0 < a1) (hab : |a0| < b2)
    (hω : a0 < omega0 a1 a0 b2 ^ 2) :
    tau2Zero a1 a0 b2 =
      Real.arctan (a1 * omega0 a1 a0 b2 / (omega0 a1 a0 b2 ^ 2 - a0)) / omega0 a1 a0 b2 := by
  rw [tau2Zero_def]
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hω0 : 0 < omega0 a1 a0 b2 := omega0_pos hab
  have hsub : 0 < omega0 a1 a0 b2 ^ 2 - a0 := sub_pos.mpr hω
  have hq := omega0_quartic_eq (a1 := a1) hab.le
  set t := a1 * omega0 a1 a0 b2 / (omega0 a1 a0 b2 ^ 2 - a0)
  have ht_pos : 0 < t := div_pos (mul_pos ha1 hω0) hsub
  have hθ_nonneg : 0 ≤ Real.arctan t := (Real.arctan_pos.mpr ht_pos).le
  have hθ_le_pi : Real.arctan t ≤ Real.pi :=
    le_trans (Real.arctan_lt_pi_div_two t).le (by linarith [Real.pi_pos])
  have h1t : 1 + t ^ 2 = (b2 / (omega0 a1 a0 b2 ^ 2 - a0)) ^ 2 := by
    simp only [t]
    field_simp [hsub.ne']
    linarith [hq]
  have hcos : Real.cos (Real.arctan t) = (omega0 a1 a0 b2 ^ 2 - a0) / b2 := by
    rw [Real.cos_arctan, h1t, Real.sqrt_sq (div_pos hb2 hsub).le, one_div_div]
  rw [← hcos, Real.arccos_cos hθ_nonneg hθ_le_pi]

/-- Zeroth-order critical glucose delay line `τ_G^(0)(τ_I) = τ₂(ω₀) - τ_I` as `β₁ → 0`. -/
noncomputable def zeroOrderHopfTauG (a1 a0 b2 tauI : ℝ) : ℝ :=
  tau2Zero a1 a0 b2 - tauI

theorem zeroOrderHopfTauG_def (a1 a0 b2 : ℝ) :
    zeroOrderHopfTauG a1 a0 b2 = fun tauI ↦ tau2Zero a1 a0 b2 - tauI := by
  rfl

@[simp]
theorem zeroOrderHopfTauG_apply (a1 a0 b2 tauI : ℝ) :
    zeroOrderHopfTauG a1 a0 b2 tauI = tau2Zero a1 a0 b2 - tauI := by
  rfl

private lemma cexp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have hexp : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma cexp_neg_I_arccos_div {U V b2 : ℝ} (hb2 : 0 < b2)
    (hUV : U ^ 2 + V ^ 2 = b2 ^ 2) (hV : 0 ≤ V) :
    (b2 : ℂ) * Complex.exp (-(Complex.I * (Real.arccos (U / b2) : ℂ))) =
      (U : ℂ) - (V : ℂ) * Complex.I := by
  have hxy : (U / b2) ^ 2 + (V / b2) ^ 2 = 1 := by field_simp [hb2.ne']; linarith
  have hx1 : -1 ≤ U / b2 ∧ U / b2 ≤ 1 := by
    have : (U / b2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (V / b2)]
    exact abs_le.mp (by simpa using Real.sqrt_le_sqrt this)
  have hsin : Real.sin (Real.arccos (U / b2)) = V / b2 := by
    rw [Real.sin_arccos, show 1 - (U / b2) ^ 2 = (V / b2) ^ 2 by linarith,
      Real.sqrt_sq (div_nonneg hV hb2.le)]
  rw [cexp_neg_I_mul_real, Real.cos_arccos hx1.1 hx1.2, hsin]
  have hbU : (b2 : ℂ) * ((U / b2 : ℝ) : ℂ) = (U : ℂ) := by exact_mod_cast mul_div_cancel₀ U hb2.ne'
  have hbV : (b2 : ℂ) * ((V / b2 : ℝ) : ℂ) = (V : ℂ) := by exact_mod_cast mul_div_cancel₀ V hb2.ne'
  linear_combination hbU - Complex.I * hbV

/-- Along the zeroth-order line `τ_G = zeroOrderHopfTauG a1 a0 b2 τ_I`, `λ = i ω₀` is an exact
root of the `β₁ = 0` characteristic equation `-ω₀² + α₁ (i ω₀) + α₀ + β₂ e^{-i ω₀ (τ_I + τ_G)} = 0`
whenever `0 ≤ a1` and `|a0| < b2`. -/
theorem zeroOrderHopfTauG_charEq_zero {a1 a0 b2 : ℝ} (ha1 : 0 ≤ a1) (hab : |a0| < b2)
    (tauI : ℝ) :
    -(omega0 a1 a0 b2 : ℂ) ^ 2 + (a1 : ℂ) * (Complex.I * (omega0 a1 a0 b2 : ℂ)) + (a0 : ℂ) +
      (b2 : ℂ) * Complex.exp (-(Complex.I * (omega0 a1 a0 b2 : ℂ)) *
        ((tauI : ℂ) + (zeroOrderHopfTauG a1 a0 b2 tauI : ℂ))) = 0 := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  set ω0 := omega0 a1 a0 b2
  have hω0 : 0 < ω0 := omega0_pos hab
  set θ := Real.arccos ((ω0 ^ 2 - a0) / b2)
  have harg : -(Complex.I * (ω0 : ℂ)) * ((tauI : ℂ) + (zeroOrderHopfTauG a1 a0 b2 tauI : ℂ)) =
      -(Complex.I * (θ : ℂ)) := by
    rw [zeroOrderHopfTauG_apply, tau2Zero_def]
    have hmul : ω0 * (tauI + (θ / ω0 - tauI)) = θ := by field_simp [hω0.ne']; ring
    calc -(Complex.I * (ω0 : ℂ)) * ((tauI : ℂ) + ((θ / ω0 - tauI : ℝ) : ℂ))
        = -(Complex.I * ((ω0 * (tauI + (θ / ω0 - tauI)) : ℝ) : ℂ)) := by push_cast; ring
      _ = -(Complex.I * (θ : ℂ)) := by rw [hmul]
  have hq : (ω0 ^ 2 - a0) ^ 2 + (a1 * ω0) ^ 2 = b2 ^ 2 := by
    linear_combination omega0_quartic_eq (a1 := a1) hab.le
  rw [harg, cexp_neg_I_arccos_div hb2 hq (mul_nonneg ha1 hω0.le)]
  push_cast; ring

/-- Exact derivative `-1` of `zeroOrderHopfTauG a1 a0 b2` with respect to `τ_I`. -/
theorem hasDerivAt_zeroOrderHopfTauG (a1 a0 b2 tauI : ℝ) :
    HasDerivAt (zeroOrderHopfTauG a1 a0 b2) (-1) tauI := by
  rw [zeroOrderHopfTauG_def]
  exact (hasDerivAt_id tauI).const_sub (tau2Zero a1 a0 b2)

/-- Constant slope `deriv (zeroOrderHopfTauG a1 a0 b2) τ_I = -1` of the zeroth-order critical
delay line. -/
theorem deriv_zeroOrderHopfTauG (a1 a0 b2 tauI : ℝ) :
    deriv (zeroOrderHopfTauG a1 a0 b2) tauI = -1 :=
  (hasDerivAt_zeroOrderHopfTauG a1 a0 b2 tauI).deriv

/-! ### 2. Convergence of Exact Hopf Frequency and Delay Curve as `β₁ → 0` -/

/-- Exact implicit Hopf modulus relation at insulin delay `τ_I` and coupling `β₁`:
`0 < ω` and `(ω² - α₀ - β₁ cos(ω τ_I))² + (α₁ ω - β₁ sin(ω τ_I))² = β₂²`. -/
def IsSmallBeta1HopfFreq (a1 a0 b2 tauI b1 ω : ℝ) : Prop :=
  0 < ω ∧
    (ω ^ 2 - a0 - b1 * Real.cos (ω * tauI)) ^ 2 +
      (a1 * ω - b1 * Real.sin (ω * tauI)) ^ 2 = b2 ^ 2

@[simp]
theorem isSmallBeta1HopfFreq_iff (a1 a0 b2 tauI b1 ω : ℝ) :
    IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω ↔
      0 < ω ∧
        (ω ^ 2 - a0 - b1 * Real.cos (ω * tauI)) ^ 2 +
          (a1 * ω - b1 * Real.sin (ω * tauI)) ^ 2 = b2 ^ 2 := by
  rfl

/-- At `β₁ = 0`, `IsSmallBeta1HopfFreq a1 a0 b2 tauI 0 ω` holds if and only if
`ω = omega0 a1 a0 b2` whenever `|a0| < b2`. -/
theorem isSmallBeta1HopfFreq_zero_iff {a1 a0 b2 tauI ω : ℝ} (hab : |a0| < b2) :
    IsSmallBeta1HopfFreq a1 a0 b2 tauI 0 ω ↔ ω = omega0 a1 a0 b2 := by
  rw [isSmallBeta1HopfFreq_iff]
  simp only [zero_mul, sub_zero]
  constructor
  · rintro ⟨hω, heq⟩
    exact (quartic_eq_iff_omega0 hab hω).mp (by nlinarith)
  · rintro rfl
    exact ⟨omega0_pos hab, by linear_combination omega0_quartic_eq hab.le⟩

/-- Total delay `τ₂ = arccos((ω² - α₀ - β₁ cos(ω τ_I)) / β₂) / ω` associated with an exact
small-`β₁` Hopf frequency `ω`. -/
noncomputable def perturbedTau2 (a0 tauI b1 b2 ω : ℝ) : ℝ :=
  Real.arccos ((ω ^ 2 - a0 - b1 * Real.cos (ω * tauI)) / b2) / ω

theorem perturbedTau2_def (a0 tauI b1 b2 ω : ℝ) :
    perturbedTau2 a0 tauI b1 b2 ω =
      Real.arccos ((ω ^ 2 - a0 - b1 * Real.cos (ω * tauI)) / b2) / ω := by
  rfl

/-- At `β₁ = 0` and `ω = omega0 a1 a0 b2`, `perturbedTau2` coincides with `tau2Zero`. -/
theorem perturbedTau2_zero (a1 a0 b2 tauI : ℝ) :
    perturbedTau2 a0 tauI 0 b2 (omega0 a1 a0 b2) = tau2Zero a1 a0 b2 := by
  simp [perturbedTau2_def, tau2Zero_def]

private lemma norm_modulus_sub_b2_le_abs {a1 a0 b2 tauI b1 ω : ℝ} (hb2 : 0 ≤ b2)
    (hfreq : IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω) :
    |Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2) - b2| ≤ |b1| := by
  obtain ⟨_hω, heq⟩ := hfreq
  set A := ω ^ 2 - a0
  set B := a1 * ω
  set C := b1 * Real.cos (ω * tauI)
  set D := b1 * Real.sin (ω * tauI)
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hCD_sq : C ^ 2 + D ^ 2 = b1 ^ 2 := by
    simp only [C, D]
    calc (b1 * Real.cos (ω * tauI)) ^ 2 + (b1 * Real.sin (ω * tauI)) ^ 2
        = b1 ^ 2 * (Real.cos (ω * tauI) ^ 2 + Real.sin (ω * tauI) ^ 2) := by ring
      _ = b1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hcs_sq : (A * C + B * D) ^ 2 ≤ (R * |b1|) ^ 2 := by
    rw [mul_pow, hR_sq, sq_abs, ← hCD_sq]
    nlinarith [sq_nonneg (A * D - B * C)]
  have hcs : |A * C + B * D| ≤ R * |b1| := by
    have := Real.sqrt_le_sqrt hcs_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  have hcs_bounds := abs_le.mp hcs
  have hb2_eq : b2 ^ 2 = R ^ 2 - 2 * (A * C + B * D) + |b1| ^ 2 := by
    rw [sq_abs, ← hCD_sq, hR_sq]
    have : (A - C) ^ 2 + (B - D) ^ 2 = b2 ^ 2 := by
      simpa only [A, B, C, D, mul_pow] using heq
    linarith
  have hlow : (R - |b1|) ^ 2 ≤ b2 ^ 2 := by nlinarith
  have hhigh : b2 ^ 2 ≤ (R + |b1|) ^ 2 := by nlinarith
  have h1 : R - |b1| ≤ b2 := by
    have := Real.sqrt_le_sqrt hlow
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hb2] at this
    exact le_trans (le_abs_self _) this
  have h2 : b2 ≤ R + |b1| := by
    have := Real.sqrt_le_sqrt hhigh
    rw [Real.sqrt_sq hb2, Real.sqrt_sq (by positivity)] at this
    exact this
  have hR_eq : Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2) = R := by
    simp only [R, A, B]; ring_nf
  rw [hR_eq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma eq_omega0_of_modulus_of_isSmallBeta1HopfFreq {a1 a0 b2 tauI b1 ω : ℝ}
    (hab : |a0| < b2) (hb1 : |b1| < b2 - |a0|)
    (hfreq : IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω) :
    ω = omega0 a1 a0 (Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2)) := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  set R := Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2)
  have hdist := norm_modulus_sub_b2_le_abs hb2.le hfreq
  have hR_gt : |a0| < R := by linarith [(abs_le.mp hdist).1]
  exact (quartic_eq_iff_omega0 hR_gt hfreq.1).mp (Real.sq_sqrt (by positivity)).symm

/-- Convergence `ω(β₁) → omega0 a1 a0 b2` as `β₁ → 0` for any family satisfying
`IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)` near `β₁ = 0`, under `|a0| < b2`. -/
theorem tendsto_omega0_of_isSmallBeta1HopfFreq {a1 a0 b2 tauI : ℝ} {ω : ℝ → ℝ}
    (hab : |a0| < b2)
    (hfreq : ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)) :
    Tendsto ω (nhds 0) (nhds (omega0 a1 a0 b2)) := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  let R : ℝ → ℝ := fun b1 ↦ Real.sqrt (((ω b1) ^ 2 - a0) ^ 2 + a1 ^ 2 * (ω b1) ^ 2)
  have hR_lim : Tendsto R (nhds 0) (nhds b2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using continuous_norm.tendsto (0 : ℝ))
    filter_upwards [hfreq] with b1 hb1
    simpa [Real.norm_eq_abs] using norm_modulus_sub_b2_le_abs hb2.le hb1
  have hcont : Continuous (fun r : ℝ ↦ omega0 a1 a0 r) := by
    have : (fun r : ℝ ↦ omega0 a1 a0 r) =
        fun r ↦ Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + r ^ 2 - a0 ^ 2)) :=
      funext (omega0_def a1 a0)
    rw [this]
    fun_prop
  have hcomp : Tendsto (fun b1 ↦ omega0 a1 a0 (R b1)) (nhds 0) (nhds (omega0 a1 a0 b2)) :=
    hcont.continuousAt.tendsto.comp hR_lim
  refine hcomp.congr' ?_
  have hball : ∀ᶠ b1 in nhds (0 : ℝ), |b1| < b2 - |a0| := by
    have h0 : ContinuousAt (fun b1 : ℝ ↦ |b1|) 0 := continuous_abs.continuousAt
    exact h0.eventually (gt_mem_nhds (by simp; linarith))
  filter_upwards [hfreq, hball] with b1 hb1 hlt
  exact (eq_omega0_of_modulus_of_isSmallBeta1HopfFreq hab hlt hb1).symm

/-- Existence and global uniqueness on `(0, ∞)` of the small-`β₁` Hopf frequency `ω` solving
`IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω` for all sufficiently small `|b1|`, whenever
`|a0| < b2`. -/
theorem existsUnique_isSmallBeta1HopfFreq {a1 a0 b2 : ℝ} (hab : |a0| < b2) (tauI : ℝ) :
    ∃ r > 0, ∀ b1 : ℝ, |b1| < r → ∃! ω : ℝ, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  set ω0 := omega0 a1 a0 b2
  have hω0_pos : 0 < ω0 := omega0_pos hab
  let Φ : ℝ → ℝ → ℝ := fun b1 w ↦
    (w ^ 2 - a0 - b1 * Real.cos (w * tauI)) ^ 2 +
      (a1 * w - b1 * Real.sin (w * tauI)) ^ 2 - b2 ^ 2
  let Φ' : ℝ × ℝ → ℝ := fun p ↦
    2 * (p.2 ^ 2 - a0 - p.1 * Real.cos (p.2 * tauI)) *
      (2 * p.2 + p.1 * tauI * Real.sin (p.2 * tauI)) +
    2 * (a1 * p.2 - p.1 * Real.sin (p.2 * tauI)) *
      (a1 - p.1 * tauI * Real.cos (p.2 * tauI))
  have hsq_deriv : ∀ (g : ℝ → ℝ) (g' w : ℝ), HasDerivAt g g' w →
      HasDerivAt (fun u : ℝ ↦ (g u) ^ 2) (2 * g w * g') w := by
    intro g g' w hg
    have hmul : HasDerivAt (fun u : ℝ ↦ g u * g u) (g' * g w + g w * g') w := hg.mul hg
    simpa only [sq, show g' * g w + g w * g' = 2 * g w * g' by ring] using hmul
  have hΦ_deriv : ∀ b1 w : ℝ, HasDerivAt (Φ b1) (Φ' (b1, w)) w := by
    intro b1 w
    have hlin : HasDerivAt (fun u : ℝ ↦ u * tauI) tauI w := by
      simpa [one_mul] using (hasDerivAt_id w).mul_const tauI
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (u * tauI))
        (-Real.sin (w * tauI) * tauI) w := hlin.cos
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (u * tauI))
        (Real.cos (w * tauI) * tauI) w := hlin.sin
    have hu1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - a0 - b1 * Real.cos (u * tauI))
        (2 * w + b1 * tauI * Real.sin (w * tauI)) w := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * w) w := by
        simpa [mul_one] using hsq_deriv id 1 w (hasDerivAt_id w)
      convert (hsq.sub_const a0).sub (hcos.const_mul b1) using 1
      ring
    have hu2 : HasDerivAt (fun u : ℝ ↦ a1 * u - b1 * Real.sin (u * tauI))
        (a1 - b1 * tauI * Real.cos (w * tauI)) w := by
      have ha1u : HasDerivAt (fun u : ℝ ↦ a1 * u) a1 w := by
        simpa [mul_one] using (hasDerivAt_id w).const_mul a1
      convert ha1u.sub (hsin.const_mul b1) using 1
      ring
    exact ((hsq_deriv _ _ w hu1).add (hsq_deriv _ _ w hu2)).sub_const (b2 ^ 2)
  have hΦ'0 : 0 < Φ' (0, ω0) := by
    have hjac := two_mul_omega0_sq_sub_add_sq_pos (a1 := a1) hab
    have heq : Φ' (0, ω0) = 2 * ω0 * (2 * (ω0 ^ 2 - a0) + a1 ^ 2) := by
      simp only [Φ']; ring
    rw [heq]
    exact mul_pos (mul_pos zero_lt_two hω0_pos) hjac
  have hΦ'_cont : Continuous Φ' := by fun_prop
  have hnhds : {p : ℝ × ℝ | 0 < Φ' p} ∈ nhds (0, ω0) :=
    hΦ'_cont.continuousAt.eventually (lt_mem_nhds hΦ'0)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε0, hε0, hball0⟩ := hnhds
  let δ := min (ε0 / 2) (ω0 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε0) (half_pos hω0_pos)
  have hδ_lt_ε0 : δ < ε0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε0)
  have hδ_le_half : δ ≤ ω0 / 2 := min_le_right _ _
  have hΦ'_pos_box : ∀ b1 w, |b1| ≤ δ → w ∈ Icc (ω0 - δ) (ω0 + δ) → 0 < Φ' (b1, w) := by
    intro b1 w hb1 hw
    apply hball0
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (lt_of_le_of_lt hb1 hδ_lt_ε0)
      (lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩) hδ_lt_ε0)
  have hmono : ∀ b1, |b1| ≤ δ → StrictMonoOn (Φ b1) (Icc (ω0 - δ) (ω0 + δ)) := by
    intro b1 hb1
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun w _ ↦ (hΦ_deriv b1 w).continuousAt.continuousWithinAt)
      (fun w _ ↦ (hΦ_deriv b1 w).hasDerivWithinAt) ?_
    intro w hw
    rw [interior_Icc] at hw
    exact hΦ'_pos_box b1 w hb1 ⟨hw.1.le, hw.2.le⟩
  have hΦ0_zero : Φ 0 ω0 = 0 := by
    simp only [Φ, zero_mul, sub_zero]
    linarith [omega0_quartic_eq (a1 := a1) hab.le]
  have hlow0 : Φ 0 (ω0 - δ) < 0 :=
    calc Φ 0 (ω0 - δ)
        < Φ 0 ω0 := hmono 0 (by simp [hδ_pos.le]) ⟨le_rfl, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
      _ = 0 := hΦ0_zero
  have hhigh0 : 0 < Φ 0 (ω0 + δ) :=
    calc 0 = Φ 0 ω0 := hΦ0_zero.symm
      _ < Φ 0 (ω0 + δ) := hmono 0 (by simp [hδ_pos.le]) ⟨by linarith, by linarith⟩
          ⟨by linarith, le_rfl⟩ (by linarith)
  have hc_low : Continuous (fun b1 : ℝ ↦ Φ b1 (ω0 - δ)) := by fun_prop
  have hc_high : Continuous (fun b1 : ℝ ↦ Φ b1 (ω0 + δ)) := by fun_prop
  have hc_om : Continuous (fun r : ℝ ↦ omega0 a1 a0 r) := by
    have : (fun r : ℝ ↦ omega0 a1 a0 r) =
        fun r ↦ Real.sqrt (a0 - a1 ^ 2 / 2 + Real.sqrt ((a0 - a1 ^ 2 / 2) ^ 2 + r ^ 2 - a0 ^ 2)) :=
      funext (omega0_def a1 a0)
    rw [this]; fun_prop
  have hev_om : ∀ᶠ r in nhds b2, |omega0 a1 a0 r - ω0| < δ := by
    have hlim := hc_om.continuousAt (x := b2)
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
      (by simpa using gt_mem_nhds hδ_pos)
  rw [Metric.eventually_nhds_iff] at hev_om
  obtain ⟨r_om, hr_om_pos, hr_om⟩ := hev_om
  have hev_signs : ∀ᶠ b1 in nhds (0 : ℝ), Φ b1 (ω0 - δ) < 0 ∧ 0 < Φ b1 (ω0 + δ) :=
    (hc_low.continuousAt.eventually (gt_mem_nhds hlow0)).and
      (hc_high.continuousAt.eventually (lt_mem_nhds hhigh0))
  rw [Metric.eventually_nhds_iff] at hev_signs
  obtain ⟨r_sg, hr_sg_pos, hr_sg⟩ := hev_signs
  let r := min (min δ r_sg) (min r_om (b2 - |a0|))
  have hr_pos : 0 < r :=
    lt_min (lt_min hδ_pos hr_sg_pos) (lt_min hr_om_pos (sub_pos.mpr hab))
  refine ⟨r, hr_pos, ?_⟩
  intro b1 hb1
  have hb1_δ : |b1| ≤ δ := le_trans hb1.le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hb1_sg : dist b1 0 < r_sg := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hb1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hb1_om : |b1| < r_om :=
    lt_of_lt_of_le hb1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hb1_ab : |b1| < b2 - |a0| :=
    lt_of_lt_of_le hb1 (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hneg, hpos⟩ := hr_sg hb1_sg
  have hcont_b1 : ContinuousOn (Φ b1) (Icc (ω0 - δ) (ω0 + δ)) :=
    fun w _ ↦ (hΦ_deriv b1 w).continuousAt.continuousWithinAt
  obtain ⟨wStar, hwStar_mem, hwStar_zero⟩ :=
    intermediate_value_Icc (by linarith : ω0 - δ ≤ ω0 + δ) hcont_b1 ⟨hneg.le, hpos.le⟩
  have hwStar_pos : 0 < wStar := by linarith [hwStar_mem.1, hδ_le_half, hω0_pos]
  refine ⟨wStar, ⟨hwStar_pos, by linarith [hwStar_zero]⟩, ?_⟩
  intro w hw
  have hw_eq := eq_omega0_of_modulus_of_isSmallBeta1HopfFreq hab hb1_ab hw
  set Rw := Real.sqrt ((w ^ 2 - a0) ^ 2 + a1 ^ 2 * w ^ 2)
  have hdist_Rw : dist Rw b2 < r_om := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (norm_modulus_sub_b2_le_abs hb2.le hw) hb1_om
  have hw_in : w ∈ Icc (ω0 - δ) (ω0 + δ) := by
    have hlt_δ : |w - ω0| < δ := by
      rw [hw_eq]
      exact hr_om hdist_Rw
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt_δ
    exact ⟨by linarith, by linarith⟩
  have hΦw : Φ b1 w = 0 := by
    simp only [Φ]
    linarith [hw.2]
  exact (hmono b1 hb1_δ).injOn hw_in hwStar_mem (hΦw.trans hwStar_zero.symm)

/-- Whenever `(b1, ω)` satisfies `IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω` with `0 < b2` and
`0 ≤ a1 * ω - b1 * sin(ω * tauI)`, the delay pair `(τ₁ = τ_I, τ₂ = perturbedTau2 a0 tauI b1 b2 ω)`
satisfies the exact two-delay characteristic equation
`(i ω)² + α₁ (i ω) + α₀ + β₁ e^{-i ω τ_I} + β₂ e^{-i ω τ₂} = 0`. -/
theorem perturbedTau2_charEq_zero {a1 a0 b2 tauI b1 ω : ℝ} (hb2 : 0 < b2)
    (hfreq : IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 ω)
    (him : 0 ≤ a1 * ω - b1 * Real.sin (ω * tauI)) :
    (Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a0 : ℂ) +
      (b1 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (tauI : ℂ)) +
      (b2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (perturbedTau2 a0 tauI b1 b2 ω : ℂ)) =
      0 := by
  obtain ⟨hω, heq⟩ := hfreq
  set θ := Real.arccos ((ω ^ 2 - a0 - b1 * Real.cos (ω * tauI)) / b2)
  have harg1 : -(Complex.I * (ω : ℂ)) * (tauI : ℂ) = -(Complex.I * ((ω * tauI : ℝ) : ℂ)) := by
    push_cast; ring
  have harg2 : -(Complex.I * (ω : ℂ)) * (perturbedTau2 a0 tauI b1 b2 ω : ℂ) =
      -(Complex.I * (θ : ℂ)) := by
    rw [perturbedTau2_def]
    have hmul : ω * (θ / ω) = θ := mul_div_cancel₀ θ hω.ne'
    calc -(Complex.I * (ω : ℂ)) * ((θ / ω : ℝ) : ℂ)
        = -(Complex.I * ((ω * (θ / ω) : ℝ) : ℂ)) := by push_cast; ring
      _ = -(Complex.I * (θ : ℂ)) := by rw [hmul]
  rw [harg1, harg2, cexp_neg_I_mul_real, cexp_neg_I_arccos_div hb2 heq him]
  have hI2 : (Complex.I * (ω : ℂ)) ^ 2 = -(ω : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI2]; push_cast; ring

/-- Along any small-`β₁` Hopf frequency family `ω(b1)` when `0 < a1` and `|a0| < b2`, the delay
pair `(τ_I, perturbedTau2 a0 tauI b1 b2 (ω b1))` solves the exact two-delay characteristic
equation for all sufficiently small `|b1|`. -/
theorem eventually_perturbedTau2_charEq_zero {a1 a0 b2 tauI : ℝ} {ω : ℝ → ℝ}
    (ha1 : 0 < a1) (hab : |a0| < b2)
    (hfreq : ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)) :
    ∀ᶠ b1 in nhds 0,
      (Complex.I * (ω b1 : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω b1 : ℂ)) + (a0 : ℂ) +
        (b1 : ℂ) * Complex.exp (-(Complex.I * (ω b1 : ℂ)) * (tauI : ℂ)) +
        (b2 : ℂ) * Complex.exp (-(Complex.I * (ω b1 : ℂ)) *
          (perturbedTau2 a0 tauI b1 b2 (ω b1) : ℂ)) = 0 := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  have hlim : Tendsto ω (nhds 0) (nhds (omega0 a1 a0 b2)) :=
    tendsto_omega0_of_isSmallBeta1HopfFreq hab hfreq
  have him_lim : Tendsto (fun b1 ↦ a1 * ω b1 - b1 * Real.sin (ω b1 * tauI)) (nhds 0)
      (nhds (a1 * omega0 a1 a0 b2 - 0 * Real.sin (omega0 a1 a0 b2 * tauI))) :=
    (tendsto_const_nhds.mul hlim).sub
      (tendsto_id.mul ((Real.continuous_sin.continuousAt.tendsto).comp
        (hlim.mul tendsto_const_nhds)))
  simp only [ zero_mul, sub_zero] at him_lim
  have him_pos : ∀ᶠ b1 in nhds 0, 0 < a1 * ω b1 - b1 * Real.sin (ω b1 * tauI) :=
    him_lim.eventually (lt_mem_nhds (mul_pos ha1 (omega0_pos hab)))
  filter_upwards [hfreq, him_pos] with b1 hb1 him
  exact perturbedTau2_charEq_zero hb2 hb1 him.le

/-- Exact `β₁ → 0` limit of the critical glucose delay: along any small-`β₁` Hopf frequency
family `ω(b1)` with `|a0| < b2`, `perturbedTau2 a0 tauI b1 b2 (ω b1) - tauI` converges to
`zeroOrderHopfTauG a1 a0 b2 tauI`. -/
theorem tendsto_perturbedTauG_zeroOrderHopfTauG {a1 a0 b2 tauI : ℝ} {ω : ℝ → ℝ}
    (hab : |a0| < b2)
    (hfreq : ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)) :
    Tendsto (fun b1 ↦ perturbedTau2 a0 tauI b1 b2 (ω b1) - tauI) (nhds 0)
      (nhds (zeroOrderHopfTauG a1 a0 b2 tauI)) := by
  have hω0 : 0 < omega0 a1 a0 b2 := omega0_pos hab
  have hlim : Tendsto ω (nhds 0) (nhds (omega0 a1 a0 b2)) :=
    tendsto_omega0_of_isSmallBeta1HopfFreq hab hfreq
  have harg : Tendsto (fun b1 ↦ ((ω b1) ^ 2 - a0 - b1 * Real.cos (ω b1 * tauI)) / b2)
      (nhds 0) (nhds (((omega0 a1 a0 b2) ^ 2 - a0 - 0 * Real.cos (omega0 a1 a0 b2 * tauI)) / b2)) :=
    (((hlim.pow 2).sub tendsto_const_nhds).sub
      (tendsto_id.mul ((Real.continuous_cos.continuousAt.tendsto).comp
        (hlim.mul tendsto_const_nhds)))).div_const b2
  simp only [zero_mul, sub_zero] at harg
  have htau2 : Tendsto (fun b1 ↦ perturbedTau2 a0 tauI b1 b2 (ω b1))
      (nhds 0) (nhds (tau2Zero a1 a0 b2)) := by
    simp only [perturbedTau2_def, tau2Zero_def]
    exact harg.arccos.div hlim hω0.ne'
  rw [zeroOrderHopfTauG_apply]
  exact htau2.sub tendsto_const_nhds

/-! ### 3. First-Order Perturbation Coefficient `ω₁`, AM-GM Bound, and Erratum 3 -/

/-- Formal printed first-order perturbation coefficient
`printedOmega1 = ω₀ / (α₁ - α₀ + ω₀²) * τ_I`. -/
noncomputable def printedOmega1 (a1 a0 b2 tauI : ℝ) : ℝ :=
  omega0 a1 a0 b2 / (a1 - a0 + omega0 a1 a0 b2 ^ 2) * tauI

theorem printedOmega1_def (a1 a0 b2 tauI : ℝ) :
    printedOmega1 a1 a0 b2 tauI =
      omega0 a1 a0 b2 / (a1 - a0 + omega0 a1 a0 b2 ^ 2) * tauI := by
  rfl

/-- Arithmetic-geometric mean upper bound
`printedOmega1 a1 a0 b2 tauI ≤ 1 / (2 * √(a1 - a0)) * tauI` for `a0 < a1` and `0 ≤ tauI`. -/
theorem printedOmega1_le {a1 a0 b2 tauI : ℝ} (ha : a0 < a1) (htauI : 0 ≤ tauI) :
    printedOmega1 a1 a0 b2 tauI ≤ 1 / (2 * Real.sqrt (a1 - a0)) * tauI := by
  rw [printedOmega1_def]
  set c := Real.sqrt (a1 - a0)
  set ω0 := omega0 a1 a0 b2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have hc_sq : c ^ 2 = a1 - a0 := Real.sq_sqrt (sub_pos.mpr ha).le
  have hden : 0 < a1 - a0 + ω0 ^ 2 := by nlinarith [sq_nonneg ω0]
  refine mul_le_mul_of_nonneg_right ?_ htauI
  rw [div_le_div_iff₀ hden (mul_pos zero_lt_two hc_pos)]
  nlinarith [sq_nonneg (ω0 - c), hc_sq]

/-- Exact implicit first-order perturbation coefficient
`exactOmega1 = ((ω₀² - α₀) cos(ω₀ τ_I) + α₁ ω₀ sin(ω₀ τ_I)) / (ω₀ (2(ω₀² - α₀) + α₁²))`
obtained by differentiating
`(ω(β₁)² - α₀ - β₁ cos(ω(β₁) τ_I))² + (α₁ ω(β₁) - β₁ sin(ω(β₁) τ_I))² = β₂²` at `β₁ = 0`. -/
noncomputable def exactOmega1 (a1 a0 b2 tauI : ℝ) : ℝ :=
  ((omega0 a1 a0 b2 ^ 2 - a0) * Real.cos (omega0 a1 a0 b2 * tauI) +
    a1 * omega0 a1 a0 b2 * Real.sin (omega0 a1 a0 b2 * tauI)) /
  (omega0 a1 a0 b2 * (2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2))

theorem exactOmega1_def (a1 a0 b2 tauI : ℝ) :
    exactOmega1 a1 a0 b2 tauI =
      ((omega0 a1 a0 b2 ^ 2 - a0) * Real.cos (omega0 a1 a0 b2 * tauI) +
        a1 * omega0 a1 a0 b2 * Real.sin (omega0 a1 a0 b2 * tauI)) /
      (omega0 a1 a0 b2 * (2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2)) := by
  rfl

/-- Exact first-order differentiability along any small-`β₁` Hopf frequency branch: if `|a0| < b2`,
`ω 0 = omega0 a1 a0 b2`, and `IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)` holds near `b1 = 0`,
then `HasDerivAt ω (exactOmega1 a1 a0 b2 tauI) 0`. -/
theorem hasDerivAt_isSmallBeta1HopfFreq {a1 a0 b2 tauI : ℝ} {ω : ℝ → ℝ}
    (hab : |a0| < b2) (h0 : ω 0 = omega0 a1 a0 b2)
    (hfreq : ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)) :
    HasDerivAt ω (exactOmega1 a1 a0 b2 tauI) 0 := by
  set ω0 := omega0 a1 a0 b2
  have hω0_pos : 0 < ω0 := omega0_pos hab
  have hjac_pos : 0 < 2 * (ω0 ^ 2 - a0) + a1 ^ 2 := two_mul_omega0_sq_sub_add_sq_pos hab
  have hlim : Tendsto ω (nhds 0) (nhds ω0) :=
    tendsto_omega0_of_isSmallBeta1HopfFreq hab hfreq
  let X : ℝ → ℝ := fun b1 ↦ (ω b1) ^ 2 - a0 - b1 * Real.cos (ω b1 * tauI)
  let Y : ℝ → ℝ := fun b1 ↦ a1 * ω b1 - b1 * Real.sin (ω b1 * tauI)
  let X0 : ℝ := ω0 ^ 2 - a0
  let Y0 : ℝ := a1 * ω0
  let P : ℝ → ℝ := fun b1 ↦ (X b1 + X0) * (ω b1 + ω0) + (Y b1 + Y0) * a1
  let Q : ℝ → ℝ := fun b1 ↦
    (X b1 + X0) * Real.cos (ω b1 * tauI) + (Y b1 + Y0) * Real.sin (ω b1 * tauI)
  have hcos_lim : Tendsto (fun b1 ↦ Real.cos (ω b1 * tauI)) (nhds 0)
      (nhds (Real.cos (ω0 * tauI))) :=
    (Real.continuous_cos.tendsto (ω0 * tauI)).comp (hlim.mul_const tauI)
  have hsin_lim : Tendsto (fun b1 ↦ Real.sin (ω b1 * tauI)) (nhds 0)
      (nhds (Real.sin (ω0 * tauI))) :=
    (Real.continuous_sin.tendsto (ω0 * tauI)).comp (hlim.mul_const tauI)
  have hX_lim : Tendsto X (nhds 0) (nhds X0) := by
    have h : Tendsto X (nhds 0) (nhds ((ω0 ^ 2 - a0) - 0 * Real.cos (ω0 * tauI))) :=
      ((hlim.pow 2).sub_const a0).sub (tendsto_id.mul hcos_lim)
    simpa only [X0, zero_mul, sub_zero] using h
  have hY_lim : Tendsto Y (nhds 0) (nhds Y0) := by
    have h : Tendsto Y (nhds 0) (nhds (a1 * ω0 - 0 * Real.sin (ω0 * tauI))) :=
      (hlim.const_mul a1).sub (tendsto_id.mul hsin_lim)
    simpa only [Y0, zero_mul, sub_zero] using h
  have hP_lim : Tendsto P (nhds 0) (nhds (2 * ω0 * (2 * (ω0 ^ 2 - a0) + a1 ^ 2))) := by
    have h : Tendsto P (nhds 0) (nhds ((X0 + X0) * (ω0 + ω0) + (Y0 + Y0) * a1)) :=
      ((hX_lim.add_const X0).mul (hlim.add_const ω0)).add ((hY_lim.add_const Y0).mul_const a1)
    have heq : (X0 + X0) * (ω0 + ω0) + (Y0 + Y0) * a1 =
        2 * ω0 * (2 * (ω0 ^ 2 - a0) + a1 ^ 2) := by
      simp only [X0, Y0]; ring
    rwa [heq] at h
  have hQ_lim : Tendsto Q (nhds 0)
      (nhds (2 * ((ω0 ^ 2 - a0) * Real.cos (ω0 * tauI) +
        a1 * ω0 * Real.sin (ω0 * tauI)))) := by
    have h : Tendsto Q (nhds 0)
        (nhds ((X0 + X0) * Real.cos (ω0 * tauI) + (Y0 + Y0) * Real.sin (ω0 * tauI))) :=
      ((hX_lim.add_const X0).mul hcos_lim).add ((hY_lim.add_const Y0).mul hsin_lim)
    have heq : (X0 + X0) * Real.cos (ω0 * tauI) + (Y0 + Y0) * Real.sin (ω0 * tauI) =
        2 * ((ω0 ^ 2 - a0) * Real.cos (ω0 * tauI) + a1 * ω0 * Real.sin (ω0 * tauI)) := by
      simp only [X0, Y0]; ring
    rwa [heq] at h
  have hP0_pos : 0 < 2 * ω0 * (2 * (ω0 ^ 2 - a0) + a1 ^ 2) :=
    mul_pos (mul_pos zero_lt_two hω0_pos) hjac_pos
  have hQP_lim : Tendsto (fun b1 ↦ Q b1 / P b1) (nhds 0) (nhds (exactOmega1 a1 a0 b2 tauI)) := by
    have h := hQ_lim.div hP_lim hP0_pos.ne'
    have heq : 2 * ((ω0 ^ 2 - a0) * Real.cos (ω0 * tauI) + a1 * ω0 * Real.sin (ω0 * tauI)) /
        (2 * ω0 * (2 * (ω0 ^ 2 - a0) + a1 ^ 2)) = exactOmega1 a1 a0 b2 tauI := by
      rw [exactOmega1_def]
      dsimp only [ω0]
      have hne : omega0 a1 a0 b2 * (2 * (omega0 a1 a0 b2 ^ 2 - a0) + a1 ^ 2) ≠ 0 :=
        mul_ne_zero hω0_pos.ne' hjac_pos.ne'
      field_simp [hne]
    rw [← heq]
    exact h
  have hP_pos : ∀ᶠ b1 in nhds 0, 0 < P b1 :=
    hP_lim.eventually (lt_mem_nhds hP0_pos)
  have hq0 : X0 ^ 2 + Y0 ^ 2 = b2 ^ 2 := by
    simp only [X0, Y0]
    linear_combination omega0_quartic_eq (a1 := a1) hab.le
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds hQP_lim).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hfreq.and hP_pos), self_mem_nhdsWithin] with b1
    ⟨hb1, hPb1_pos⟩ hb1_ne
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hb1_ne
  simp only [zero_add, smul_eq_mul, h0]
  have hPb1 : P b1 ≠ 0 := hPb1_pos.ne'
  have hrel : P b1 * (ω b1 - ω0) = b1 * Q b1 := by
    have hq1 : (X b1) ^ 2 + (Y b1) ^ 2 = b2 ^ 2 := hb1.2
    have hdiff : (X b1) ^ 2 + (Y b1) ^ 2 - (X0 ^ 2 + Y0 ^ 2) = 0 := by linarith
    calc P b1 * (ω b1 - ω0)
        = (X b1) ^ 2 + (Y b1) ^ 2 - (X0 ^ 2 + Y0 ^ 2) + b1 * Q b1 := by
            simp only [P, Q, X, Y, X0, Y0]; ring
      _ = b1 * Q b1 := by rw [hdiff, zero_add]
  rw [eq_comm, inv_mul_eq_div]
  rw [div_eq_div_iff hb1_ne hPb1]
  linarith

/-- Complete existence and asymptotic package for the exact small-`β₁` Hopf branch at fixed
`τ_I : ℝ` whenever `0 < a1` and `|a0| < b2`. -/
theorem exists_smallBeta1HopfBranch {a1 a0 b2 : ℝ} (ha1 : 0 < a1) (hab : |a0| < b2)
    (tauI : ℝ) :
    ∃ ω : ℝ → ℝ,
      ω 0 = omega0 a1 a0 b2 ∧
      (∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1)) ∧
      HasDerivAt ω (exactOmega1 a1 a0 b2 tauI) 0 ∧
      (∀ᶠ b1 in nhds 0,
        (Complex.I * (ω b1 : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω b1 : ℂ)) + (a0 : ℂ) +
          (b1 : ℂ) * Complex.exp (-(Complex.I * (ω b1 : ℂ)) * (tauI : ℂ)) +
          (b2 : ℂ) * Complex.exp (-(Complex.I * (ω b1 : ℂ)) *
            (perturbedTau2 a0 tauI b1 b2 (ω b1) : ℂ)) = 0) ∧
      Tendsto (fun b1 ↦ perturbedTau2 a0 tauI b1 b2 (ω b1) - tauI) (nhds 0)
        (nhds (zeroOrderHopfTauG a1 a0 b2 tauI)) := by
  classical
  obtain ⟨r, hr_pos, hex⟩ := existsUnique_isSmallBeta1HopfFreq (a1 := a1) hab tauI
  let ω : ℝ → ℝ := fun b1 ↦
    if h : |b1| < r then Classical.choose (hex b1 h).exists else omega0 a1 a0 b2
  have hω0 : ω 0 = omega0 a1 a0 b2 := by
    have h0r : |(0 : ℝ)| < r := by simpa using hr_pos
    have hspec : IsSmallBeta1HopfFreq a1 a0 b2 tauI 0 (ω 0) := by
      dsimp only [ω]
      rw [dite_eq_left_of_eq_true (eq_true h0r)]
      exact Classical.choose_spec (hex 0 h0r).exists
    exact (isSmallBeta1HopfFreq_zero_iff hab).mp hspec
  have hfreq : ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 tauI b1 (ω b1) := by
    have hball : ∀ᶠ b1 in nhds (0 : ℝ), |b1| < r :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr_pos))
    filter_upwards [hball] with b1 hb1
    dsimp only [ω]
    rw [dite_eq_left_of_eq_true (eq_true hb1)]
    exact Classical.choose_spec (hex b1 hb1).exists
  exact ⟨ω, hω0, hfreq, hasDerivAt_isSmallBeta1HopfFreq hab hω0 hfreq,
    eventually_perturbedTau2_charEq_zero ha1 hab hfreq,
    tendsto_perturbedTauG_zeroOrderHopfTauG hab hfreq⟩

/-- First-order perturbative approximation `τ₂(ω₀ + β₁ ω₁) - τ_I` of the critical glucose delay
obtained by substituting the linear frequency ansatz `ω = ω₀ + β₁ ω₁` into the parametric second
delay `τ₂(ω)`. -/
noncomputable def firstOrderApproxHopfTauG (a1 a0 b1 b2 ω1 tauI : ℝ) : ℝ :=
  let ω := omega0 a1 a0 b2 + b1 * ω1
  let M := Real.sqrt ((ω ^ 2 - a0) ^ 2 + a1 ^ 2 * ω ^ 2)
  (Real.arccos ((ω ^ 2 - a0) / M) + Real.arccos ((b2 ^ 2 + M ^ 2 - b1 ^ 2) / (2 * b2 * M))) / ω -
    tauI

theorem firstOrderApproxHopfTauG_def (a1 a0 b1 b2 ω1 tauI : ℝ) :
    firstOrderApproxHopfTauG a1 a0 b1 b2 ω1 tauI =
      (Real.arccos (((omega0 a1 a0 b2 + b1 * ω1) ^ 2 - a0) /
          Real.sqrt (((omega0 a1 a0 b2 + b1 * ω1) ^ 2 - a0) ^ 2 +
            a1 ^ 2 * (omega0 a1 a0 b2 + b1 * ω1) ^ 2)) +
        Real.arccos ((b2 ^ 2 +
          Real.sqrt (((omega0 a1 a0 b2 + b1 * ω1) ^ 2 - a0) ^ 2 +
            a1 ^ 2 * (omega0 a1 a0 b2 + b1 * ω1) ^ 2) ^ 2 - b1 ^ 2) /
          (2 * b2 * Real.sqrt (((omega0 a1 a0 b2 + b1 * ω1) ^ 2 - a0) ^ 2 +
            a1 ^ 2 * (omega0 a1 a0 b2 + b1 * ω1) ^ 2)))) /
        (omega0 a1 a0 b2 + b1 * ω1) - tauI := by
  rfl

/-- As `β₁ → 0`, for any first-order coefficient `ω₁`, `firstOrderApproxHopfTauG a1 a0 b1 b2 ω₁ τ_I`
converges to the zeroth-order slope-`-1` critical delay `zeroOrderHopfTauG a1 a0 b2 τ_I` whenever
`|a0| < b2`. -/
theorem tendsto_firstOrderApproxHopfTauG_zeroOrderHopfTauG {a1 a0 b2 : ℝ} (hab : |a0| < b2)
    (ω1 tauI : ℝ) :
    Tendsto (fun b1 ↦ firstOrderApproxHopfTauG a1 a0 b1 b2 ω1 tauI) (nhds 0)
      (nhds (zeroOrderHopfTauG a1 a0 b2 tauI)) := by
  have hb2 : 0 < b2 := lt_of_le_of_lt (abs_nonneg a0) hab
  set ω0 := omega0 a1 a0 b2
  have hω0 : 0 < ω0 := omega0_pos hab
  let ωfn : ℝ → ℝ := fun b1 ↦ ω0 + b1 * ω1
  let Mfn : ℝ → ℝ := fun b1 ↦ Real.sqrt (((ωfn b1) ^ 2 - a0) ^ 2 + a1 ^ 2 * (ωfn b1) ^ 2)
  have hω_cont : Continuous ωfn := by fun_prop
  have hM_cont : Continuous Mfn := by fun_prop
  have hω_at0 : ωfn 0 = ω0 := by simp [ωfn]
  have hM_at0 : Mfn 0 = b2 := by
    simp only [Mfn, hω_at0]
    have hq : (ω0 ^ 2 - a0) ^ 2 + a1 ^ 2 * ω0 ^ 2 = b2 ^ 2 := omega0_quartic_eq hab.le
    rw [hq, Real.sqrt_sq hb2.le]
  have hc1 : ContinuousAt (fun b1 ↦ Real.arccos (((ωfn b1) ^ 2 - a0) / Mfn b1)) 0 :=
    (((hω_cont.pow 2).sub continuous_const).continuousAt.div hM_cont.continuousAt
      (by rw [hM_at0]; exact hb2.ne')).arccos
  have hc2 : ContinuousAt
      (fun b1 ↦ Real.arccos ((b2 ^ 2 + (Mfn b1) ^ 2 - b1 ^ 2) / (2 * b2 * Mfn b1))) 0 :=
    (((continuous_const.add (hM_cont.pow 2)).sub (continuous_id.pow 2)).continuousAt.div
      (continuousAt_const.mul hM_cont.continuousAt)
      (mul_ne_zero (mul_ne_zero two_ne_zero hb2.ne') (by rw [hM_at0]; exact hb2.ne'))).arccos
  have hcont : ContinuousAt (fun b1 ↦ firstOrderApproxHopfTauG a1 a0 b1 b2 ω1 tauI) 0 := by
    have hfn : (fun b1 ↦ firstOrderApproxHopfTauG a1 a0 b1 b2 ω1 tauI) =
        fun b1 ↦ (Real.arccos (((ωfn b1) ^ 2 - a0) / Mfn b1) +
          Real.arccos ((b2 ^ 2 + (Mfn b1) ^ 2 - b1 ^ 2) / (2 * b2 * Mfn b1))) / ωfn b1 - tauI :=
      funext fun b1 ↦ firstOrderApproxHopfTauG_def a1 a0 b1 b2 ω1 tauI
    rw [hfn]
    exact ((hc1.add hc2).div hω_cont.continuousAt (by rw [hω_at0]; exact hω0.ne')).sub
      continuousAt_const
  have hat0 : firstOrderApproxHopfTauG a1 a0 0 b2 ω1 tauI = zeroOrderHopfTauG a1 a0 b2 tauI := by
    rw [firstOrderApproxHopfTauG_def, zeroOrderHopfTauG_apply, tau2Zero_def]
    change (Real.arccos (((ωfn 0) ^ 2 - a0) / Mfn 0) +
        Real.arccos ((b2 ^ 2 + (Mfn 0) ^ 2 - 0 ^ 2) / (2 * b2 * Mfn 0))) / ωfn 0 - tauI =
      Real.arccos ((ω0 ^ 2 - a0) / b2) / ω0 - tauI
    rw [hω_at0, hM_at0]
    have h1 : (b2 ^ 2 + b2 ^ 2 - 0 ^ 2) / (2 * b2 * b2) = 1 := by
      field_simp [hb2.ne']; ring
    rw [h1, Real.arccos_one, add_zero]
  rw [← hat0]
  exact hcont.tendsto

/-- Closed-form Hopf frequency `ω(β₁) = omega0 a1 (a0 + b1) b2` at zero insulin delay `τ_I = 0`. -/
noncomputable def zeroDelayOmega (a1 a0 b2 b1 : ℝ) : ℝ :=
  omega0 a1 (a0 + b1) b2

theorem zeroDelayOmega_def (a1 a0 b2 b1 : ℝ) :
    zeroDelayOmega a1 a0 b2 b1 = omega0 a1 (a0 + b1) b2 := by rfl

/-- Explicit nested-radical expression for `zeroDelayOmega a1 a0 b2 b1`. -/
theorem zeroDelayOmega_eq_sqrt (a1 a0 b2 b1 : ℝ) :
    zeroDelayOmega a1 a0 b2 b1 =
      Real.sqrt (a0 + b1 - a1 ^ 2 / 2 +
        Real.sqrt ((a0 + b1 - a1 ^ 2 / 2) ^ 2 + b2 ^ 2 - (a0 + b1) ^ 2)) := by rfl

/-- For `|a0| < b2`, the closed-form expression `zeroDelayOmega a1 a0 b2 b1` solves
`IsSmallBeta1HopfFreq a1 a0 b2 0 b1` for all `b1` near `0`. -/
theorem eventually_isSmallBeta1HopfFreq_zeroDelayOmega {a1 a0 b2 : ℝ} (hab : |a0| < b2) :
    ∀ᶠ b1 in nhds 0, IsSmallBeta1HopfFreq a1 a0 b2 0 b1 (zeroDelayOmega a1 a0 b2 b1) := by
  have hc : Continuous (fun b1 : ℝ ↦ |a0 + b1|) := by fun_prop
  have hev : ∀ᶠ b1 in nhds (0 : ℝ), |a0 + b1| < b2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hab))
  filter_upwards [hev] with b1 hb1
  rw [isSmallBeta1HopfFreq_iff, zeroDelayOmega_def]
  refine ⟨omega0_pos hb1, ?_⟩
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
  have hq := omega0_quartic_eq (a1 := a1) hb1.le
  linarith [show (omega0 a1 (a0 + b1) b2 ^ 2 - a0 - b1) ^ 2 =
    (omega0 a1 (a0 + b1) b2 ^ 2 - (a0 + b1)) ^ 2 by ring]

/-- Closed-form verification at `τ_I = 0`: `zeroDelayOmega a1 a0 b2` has exact derivative
`exactOmega1 a1 a0 b2 0` at `β₁ = 0` whenever `|a0| < b2`. -/
theorem hasDerivAt_zeroDelayOmega {a1 a0 b2 : ℝ} (hab : |a0| < b2) :
    HasDerivAt (zeroDelayOmega a1 a0 b2) (exactOmega1 a1 a0 b2 0) 0 :=
  hasDerivAt_isSmallBeta1HopfFreq hab (by simp [zeroDelayOmega_def])
    (eventually_isSmallBeta1HopfFreq_zeroDelayOmega hab)

/-- General `τ_I = 0` discrepancy: whenever `|a0| < b2` and `a0 < omega0 a1 a0 b2 ^ 2`,
`printedOmega1 a1 a0 b2 0 = 0`, whereas `0 < exactOmega1 a1 a0 b2 0`. -/
theorem exactOmega1_zero_ne_printedOmega1_zero {a1 a0 b2 : ℝ} (hab : |a0| < b2)
    (hω : a0 < omega0 a1 a0 b2 ^ 2) :
    printedOmega1 a1 a0 b2 0 = 0 ∧
      0 < exactOmega1 a1 a0 b2 0 ∧
      exactOmega1 a1 a0 b2 0 ≠ printedOmega1 a1 a0 b2 0 := by
  have hp : printedOmega1 a1 a0 b2 0 = 0 := by simp [printedOmega1_def]
  have he : 0 < exactOmega1 a1 a0 b2 0 := by
    rw [exactOmega1_def]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
    exact div_pos (sub_pos.mpr hω)
      (mul_pos (omega0_pos hab) (two_mul_omega0_sq_sub_add_sq_pos hab))
  exact ⟨hp, he, by linarith⟩

/-! ### 4. Physiological Fasting Specialization and Counterexamples for `ω₁` -/

private noncomputable def a1F : ℝ :=
  deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD

private noncomputable def a0F : ℝ :=
  stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar)

private noncomputable def b2F : ℝ := -deriv stdF1 fastingGStar * deriv stdF5 fastingIStar

/-- Zeroth-order Hopf frequency `ω₀` evaluated at the physiological fasting equilibrium
`(fastingGStar, fastingIStar)`. -/
noncomputable def fastingOmega0 : ℝ :=
  omega0 (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
    (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
    (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar)

theorem fastingOmega0_def :
    fastingOmega0 =
      omega0 (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
        (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
        (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) := by rfl

/-- Zeroth-order total delay `τ₂(ω₀)` evaluated at the physiological fasting equilibrium. -/
noncomputable def fastingTau2Zero : ℝ :=
  tau2Zero (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
    (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
    (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar)

theorem fastingTau2Zero_def :
    fastingTau2Zero =
      tau2Zero (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
        (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
        (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) := by rfl

/-- Printed first-order perturbation coefficient `printedOmega1` evaluated at the physiological
fasting equilibrium as a function of `τ_I`. -/
noncomputable def fastingPrintedOmega1 (tauI : ℝ) : ℝ :=
  printedOmega1 (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
    (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
    (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) tauI

theorem fastingPrintedOmega1_def (tauI : ℝ) :
    fastingPrintedOmega1 tauI =
      printedOmega1
        (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
        (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
        (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) tauI := by rfl

/-- Exact implicit first-order perturbation coefficient `exactOmega1` evaluated at the
physiological fasting equilibrium as a function of `τ_I`. -/
noncomputable def fastingExactOmega1 (tauI : ℝ) : ℝ :=
  exactOmega1 (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
    (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
    (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) tauI

theorem fastingExactOmega1_def (tauI : ℝ) :
    fastingExactOmega1 tauI =
      exactOmega1
        (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD)
        (stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar))
        (-deriv stdF1 fastingGStar * deriv stdF5 fastingIStar) tauI := by rfl

private lemma fasting_a1F_a0F_bounds :
    (3 / 12500 : ℝ) < a0F ∧ a0F < 27 / 50000 ∧
      (16 / 250 : ℝ) < a1F ∧ a1F < 69 / 1000 := by
  have hG_gt : 8400 < fastingGStar := fastingGStar_gt
  have hG_lt : fastingGStar < 8800 := fastingGStar_lt
  have hG_pos : 0 < fastingGStar := fastingGStar_pos
  have hI_pos : 0 < fastingIStar := fastingIStar_pos
  have hI_lt : fastingIStar < 74 := fastingIStar_lt
  have hdf2_pos : 0 < deriv stdF2 fastingGStar := deriv_stdF2_pos hG_pos
  have hdf2_lt : deriv stdF2 fastingGStar < 1 / 2000 := by
    rw [deriv_stdF2_eq_hillFn, deriv_hillFn_eq_rpow_div (by norm_num) hG_pos]
    set u := (fastingGStar / 1035) ^ (-(9 / 5 : ℝ))
    have hdiv_gt : (8 : ℝ) < fastingGStar / 1035 := by linarith
    have hp0 : (8 : ℝ) ^ (5 / 3 : ℝ) = 32 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hp1 : (32 : ℝ) < (fastingGStar / 1035) ^ (9 / 5 : ℝ) := by
      calc (32 : ℝ) = (8 : ℝ) ^ (5 / 3 : ℝ) := hp0.symm
        _ < (8 : ℝ) ^ (9 / 5 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ < (fastingGStar / 1035) ^ (9 / 5 : ℝ) :=
            Real.rpow_lt_rpow (by norm_num) hdiv_gt (by norm_num)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hu_lt : u < 1 / 32 := by
      simp only [u]
      rw [Real.rpow_neg (by positivity), inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have hden_gt : 8400 < fastingGStar * (1 + u) ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hf4_gt : 40 < stdF4 fastingIStar := stdF4_gt hI_pos
  have hf4_lt : stdF4 fastingIStar < 84 := by
    rw [stdF4_eq_add_hillFn, hillFn_apply, stdK4Eff_def]
    have hIh : 0 < fastingIStar ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hI_pos _
    have hKh : 0 < (17600 / 31 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hle : 900 * fastingIStar ^ (3 / 2 : ℝ) /
        (fastingIStar ^ (3 / 2 : ℝ) + (17600 / 31 : ℝ) ^ (3 / 2 : ℝ)) <
        900 * (fastingIStar / (17600 / 31)) ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow hI_pos.le (by norm_num), mul_div_assoc',
        div_lt_div_iff₀ (by linarith) hKh]
      nlinarith
    have hrat : fastingIStar / (17600 / 31) < (4 / 11 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; linarith
    have hpow : (fastingIStar / (17600 / 31)) ^ (3 / 2 : ℝ) < 64 / 1331 := by
      calc (fastingIStar / (17600 / 31)) ^ (3 / 2 : ℝ)
          < ((4 / 11 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hrat (by norm_num)
        _ = 64 / 1331 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hdf3 : deriv stdF3 fastingGStar = 1 / 10000 := deriv_stdF3 fastingGStar
  have ha_gt : (1 / 250 : ℝ) <
      deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar := by
    rw [hdf3]; linarith
  have ha_lt :
      deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar < 9 / 1000 := by
    rw [hdf3]; linarith
  simp only [a0F, a1F, stdD_def]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma fasting_b2F_bounds : (6 / 2500 : ℝ) < b2F ∧ b2F < 23 / 4000 := by
  have hG_gt : 8400 < fastingGStar := fastingGStar_gt
  have hG_lt : fastingGStar < 8800 := fastingGStar_lt
  have hG_pos : 0 < fastingGStar := fastingGStar_pos
  have hI_pos : 0 < fastingIStar := fastingIStar_pos
  have hI_gt : 336 / 5 < fastingIStar := fastingIStar_gt_rat
  have hI_lt : fastingIStar < 74 := fastingIStar_lt
  have hdf1_gt : (9 / 10000 : ℝ) < deriv stdF1 fastingGStar := by
    rw [deriv_stdF1 hG_pos]
    have hden_lt : (fastingGStar ^ 2 + 60000 ^ 2) ^ 2 < (3680000000 : ℝ) ^ 2 := by
      have h1 : fastingGStar ^ 2 < 8800 ^ 2 := by nlinarith
      have h2 : 0 < fastingGStar ^ 2 + 60000 ^ 2 := by positivity
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hdf1_lt : deriv stdF1 fastingGStar < 1 / 1000 := by
    rw [deriv_stdF1 hG_pos]
    have hden_gt : (3670560000 : ℝ) ^ 2 < (fastingGStar ^ 2 + 60000 ^ 2) ^ 2 := by
      have h1 : (8400 : ℝ) ^ 2 < fastingGStar ^ 2 := by nlinarith
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hdf5_bounds : (11 / 4 : ℝ) < -deriv stdF5 fastingIStar ∧
      -deriv stdF5 fastingIStar < 23 / 4 := by
    rw [deriv_stdF5_eq_hillFn, deriv_hillFn_eq_rpow_div (by norm_num) hI_pos]
    have hexp : -(-427 / 50 : ℝ) = 427 / 50 := by norm_num
    rw [hexp]
    set u5 := (fastingIStar / (801 / 10)) ^ (427 / 50 : ℝ)
    have hu5_pos : 0 < u5 := Real.rpow_pos_of_pos (by positivity) _
    have hu5_lt1 : u5 < 1 := by
      simp only [u5]
      exact Real.rpow_lt_one (by positivity) (by linarith) (by norm_num)
    have hu5_gt : 19 / 100 < u5 := by
      have hrat : (5 / 6 : ℝ) < fastingIStar / (801 / 10) := by linarith
      have hp1 : (5 / 6 : ℝ) ^ (9 : ℝ) < (5 / 6 : ℝ) ^ (427 / 50 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
      have hp2 : (5 / 6 : ℝ) ^ (427 / 50 : ℝ) < u5 :=
        Real.rpow_lt_rpow (by norm_num) hrat (by norm_num)
      have hp0 : (19 / 100 : ℝ) < (5 / 6 : ℝ) ^ (9 : ℝ) := by norm_num
      linarith
    have hfrac_gt : 2 / 15 < u5 / (1 + u5) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have : 0 < (1 - (19 / 100) * u5) * (u5 - 19 / 100) := by nlinarith
      nlinarith
    have hfrac_le : u5 / (1 + u5) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - u5)]
    have hrew : -(180 * (-427 / 50) * u5 / (fastingIStar * (1 + u5) ^ 2)) =
        (7686 / 5) * (u5 / (1 + u5) ^ 2) / fastingIStar := by
      field_simp [hI_pos.ne', (by positivity : (1 + u5) ^ 2 ≠ 0)]
      ring
    rw [hrew]
    constructor
    · rw [lt_div_iff₀ hI_pos]
      nlinarith
    · rw [div_lt_iff₀ hI_pos]
      nlinarith
  simp only [b2F]
  have heq : -deriv stdF1 fastingGStar * deriv stdF5 fastingIStar =
      deriv stdF1 fastingGStar * (-deriv stdF5 fastingIStar) := by ring
  rw [heq]
  exact ⟨by nlinarith [hdf5_bounds.1], by nlinarith [hdf5_bounds.2]⟩

/-- Rigorous physiological parameter inequalities `0 < α₀`, `α₀ < α₁`, `α₀ < β₂`, and
`α₀ < fastingOmega0 ^ 2` at the fasting equilibrium `(fastingGStar, fastingIStar)`. -/
theorem fastingOmega0_param_bounds :
    0 < stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar) ∧
    stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar) <
      deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar + stdD ∧
    stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar) <
      -deriv stdF1 fastingGStar * deriv stdF5 fastingIStar ∧
    stdD * (deriv stdF2 fastingGStar + deriv stdF3 fastingGStar * stdF4 fastingIStar) <
      fastingOmega0 ^ 2 := by
  obtain ⟨ha0_gt, ha0_lt, ha1_gt, ha1_lt⟩ := fasting_a1F_a0F_bounds
  obtain ⟨hb2_gt, _hb2_lt⟩ := fasting_b2F_bounds
  have hab : |a0F| < b2F := by
    rw [abs_of_pos (by linarith)]; linarith
  have hω_sq : a0F < omega0 a1F a0F b2F ^ 2 := by
    rw [lt_omega0_sq_iff hab]
    have ha1_pos : 0 < a1F := by linarith
    have ha0_pos : 0 < a0F := by linarith
    have ha1_sq : a1F ^ 2 < (69 / 1000) ^ 2 := by nlinarith
    have hb2_sq : (6 / 2500 : ℝ) ^ 2 < b2F ^ 2 := by nlinarith
    nlinarith
  exact ⟨by simpa [a0F] using lt_trans (by norm_num) ha0_gt,
    by change a0F < a1F; linarith,
    by change a0F < b2F; linarith,
    by simpa [fastingOmega0_def, a1F, a0F, b2F] using hω_sq⟩

/-- At `τ_I = 0` on the physiological fasting equilibrium, `fastingPrintedOmega1 0 = 0` whereas
`0 < fastingExactOmega1 0`, so `fastingExactOmega1 0 ≠ fastingPrintedOmega1 0`. -/
theorem fastingExactOmega1_zero_ne_fastingPrintedOmega1_zero :
    fastingPrintedOmega1 0 = 0 ∧
      0 < fastingExactOmega1 0 ∧
      fastingExactOmega1 0 ≠ fastingPrintedOmega1 0 := by
  obtain ⟨hpos, _, hab_raw, hω⟩ := fastingOmega0_param_bounds
  change 0 < a0F at hpos
  change a0F < b2F at hab_raw
  change a0F < omega0 a1F a0F b2F ^ 2 at hω
  have hab : |a0F| < b2F := by
    rw [abs_of_pos hpos]; exact hab_raw
  exact exactOmega1_zero_ne_printedOmega1_zero (a1 := a1F) hab hω

private lemma printedOmega1_five_lt_exactOmega1_five_of_bounds {a1 a0 b2 : ℝ}
    (ha0_gt : 3 / 12500 < a0) (ha0_lt : a0 < 27 / 50000)
    (ha1_gt : 16 / 250 < a1) (ha1_lt : a1 < 69 / 1000)
    (hb2_gt : 6 / 2500 < b2) (hb2_lt : b2 < 23 / 4000) :
    printedOmega1 a1 a0 b2 5 < exactOmega1 a1 a0 b2 5 := by
  have ha0_pos : 0 < a0 := by linarith
  have ha1_pos : 0 < a1 := by linarith
  have hab : |a0| < b2 := by rw [abs_of_pos ha0_pos]; linarith
  have hω_pos : 0 < omega0 a1 a0 b2 := omega0_pos hab
  have hq : (omega0 a1 a0 b2 ^ 2 - a0) ^ 2 + a1 ^ 2 * omega0 a1 a0 b2 ^ 2 = b2 ^ 2 :=
    omega0_quartic_eq hab.le
  have hlt_sq : a0 < omega0 a1 a0 b2 ^ 2 := by
    rw [lt_omega0_sq_iff hab]
    have ha1_sq : a1 ^ 2 < (69 / 1000) ^ 2 := by nlinarith
    have hb2_sq : (6 / 2500 : ℝ) ^ 2 < b2 ^ 2 := by nlinarith
    nlinarith
  rw [printedOmega1_def, exactOmega1_def]
  generalize omega0 a1 a0 b2 = ω at hω_pos hq hlt_sq ⊢
  have hD_pos : 0 < ω ^ 2 - a0 := sub_pos.mpr hlt_sq
  have hrew_sub : a1 - a0 + ω ^ 2 = a1 + (ω ^ 2 - a0) := by ring
  rw [hrew_sub]
  generalize hD_eq : ω ^ 2 - a0 = D at hq hD_pos ⊢
  have hω_sq_eq : ω ^ 2 = D + a0 := by linarith
  have hD_gt : (1 / 2500 : ℝ) < D := by
    by_contra hle
    push Not at hle
    have hD_sq : D ^ 2 ≤ (1 / 2500) ^ 2 := by nlinarith
    have ha1_sq : a1 ^ 2 < (69 / 1000) ^ 2 := by nlinarith
    have hb2_sq_gt : (6 / 2500 : ℝ) ^ 2 < b2 ^ 2 := by nlinarith
    nlinarith
  have hD_lt : D < 41 / 10000 := by
    by_contra hge
    push Not at hge
    have hD_sq : (41 / 10000 : ℝ) ^ 2 ≤ D ^ 2 := by nlinarith
    have ha1_sq : (16 / 250 : ℝ) ^ 2 < a1 ^ 2 := by nlinarith
    have hb2_sq_lt : b2 ^ 2 < (23 / 4000) ^ 2 := by nlinarith
    nlinarith
  have hω_lt : ω < 7 / 100 := by
    have hω_sq_lt : ω ^ 2 < (7 / 100) ^ 2 := by linarith
    have hlt_s := Real.sqrt_lt_sqrt (sq_nonneg ω) hω_sq_lt
    rwa [Real.sqrt_sq hω_pos.le, Real.sqrt_sq (by norm_num)] at hlt_s
  have hcos : 9 / 10 < Real.cos (5 * ω) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 5 * ω)
    have h2 : (5 * ω) ^ 2 < (7 / 20) ^ 2 := by nlinarith
    linarith
  have hsin : (39 / 8) * ω < Real.sin (5 * ω) := by
    have h1 := Real.sin_gt_sub_cube (by positivity : 0 < 5 * ω)
    have h2 : (5 * ω) ^ 2 < (7 / 20) ^ 2 := by nlinarith
    have h3 : (5 * ω) ^ 3 < (5 * ω) * (7 / 20) ^ 2 := by nlinarith
    linarith
  have hden2 : 0 < ω * (2 * D + a1 ^ 2) := by positivity
  rw [show ω * 5 = 5 * ω by ring, div_mul_eq_mul_div, mul_comm ω 5,
    div_lt_div_iff₀ (by linarith : 0 < a1 + D) hden2]
  have ht1 : (9 / 10) * D < D * Real.cos (5 * ω) := by
    linarith [mul_lt_mul_of_pos_left hcos hD_pos]
  have ht2 : (39 / 8) * a1 * ω ^ 2 < a1 * ω * Real.sin (5 * ω) := by
    have hm := mul_lt_mul_of_pos_left hsin (mul_pos ha1_pos hω_pos)
    linarith [show a1 * ω * ((39 / 8) * ω) = (39 / 8) * a1 * ω ^ 2 by ring]
  have hnum_gt : (9 / 10) * D + (39 / 8) * a1 * ω ^ 2 <
      D * Real.cos (5 * ω) + a1 * ω * Real.sin (5 * ω) := by linarith
  have hcross : (5 * ω) * (ω * (2 * D + a1 ^ 2)) <
      ((9 / 10) * D + (39 / 8) * a1 * ω ^ 2) * (a1 + D) := by
    have ha1_sq : a1 ^ 2 < (69 / 1000) ^ 2 := by nlinarith
    have hlin_coef : (1 / 100 : ℝ) <
        (9 / 10) * a1 - 10 * a0 - (1 / 8) * a1 ^ 2 - (91 / 10) * D := by linarith
    have hprod_pos : 0 < a1 * D * (D + a0) := by positivity
    have hid : ((9 / 10) * D + (39 / 8) * a1 * (D + a0)) * (a1 + D) -
        5 * (D + a0) * (2 * D + a1 ^ 2) =
        D * ((9 / 10) * a1 - 10 * a0 - (1 / 8) * a1 ^ 2 - (91 / 10) * D) +
          (39 / 8) * (a1 * D * (D + a0)) - (1 / 8) * a1 ^ 2 * a0 := by ring
    have h1 : (1 / 2500 : ℝ) * (1 / 100) <
        D * ((9 / 10) * a1 - 10 * a0 - (1 / 8) * a1 ^ 2 - (91 / 10) * D) :=
      mul_lt_mul'' hD_gt hlin_coef (by norm_num) (by norm_num)
    have h2 : a1 ^ 2 * a0 < (69 / 1000) ^ 2 * (27 / 50000) :=
      mul_lt_mul'' ha1_sq ha0_lt (sq_nonneg a1) ha0_pos.le
    have hrew_lhs : (5 * ω) * (ω * (2 * D + a1 ^ 2)) = 5 * (D + a0) * (2 * D + a1 ^ 2) := by
      linear_combination 5 * (2 * D + a1 ^ 2) * hω_sq_eq
    rw [hrew_lhs, hω_sq_eq]
    linarith
  exact lt_trans hcross (mul_lt_mul_of_pos_right hnum_gt (by linarith : 0 < a1 + D))

/-- At the physiological insulin delay `τ_I = 5` on the fasting equilibrium, the printed
first-order coefficient is strictly smaller than the exact implicit derivative:
`fastingPrintedOmega1 5 < fastingExactOmega1 5`. -/
theorem fastingPrintedOmega1_five_lt_fastingExactOmega1_five :
    fastingPrintedOmega1 5 < fastingExactOmega1 5 := by
  obtain ⟨ha0_gt, ha0_lt, ha1_gt, ha1_lt⟩ := fasting_a1F_a0F_bounds
  obtain ⟨hb2_gt, hb2_lt⟩ := fasting_b2F_bounds
  exact printedOmega1_five_lt_exactOmega1_five_of_bounds
    ha0_gt ha0_lt ha1_gt ha1_lt hb2_gt hb2_lt

/-- Non-equality `fastingExactOmega1 5 ≠ fastingPrintedOmega1 5` at the physiological insulin delay
`τ_I = 5` on the fasting equilibrium. -/
theorem fastingExactOmega1_five_ne_fastingPrintedOmega1_five :
    fastingExactOmega1 5 ≠ fastingPrintedOmega1 5 :=
  (ne_of_lt fastingPrintedOmega1_five_lt_fastingExactOmega1_five).symm

/-! ### 5. Variation of Constant-Infusion Equilibrium with `G_in` -/

/-- Strict monotonicity of the steady-state glucose concentration `G*(G_in)` with respect to
constant glucose infusion `0 ≤ Gin1 < Gin2`. -/
theorem constInfusionEquilibrium_fst_lt {Gin1 Gin2 : ℝ}
    (hGin1 : 0 ≤ Gin1) (hGin2 : 0 ≤ Gin2) (hlt : Gin1 < Gin2) :
    (constInfusionEquilibrium Gin1 hGin1).1 < (constInfusionEquilibrium Gin2 hGin2).1 := by
  set G1 := (constInfusionEquilibrium Gin1 hGin1).1
  set G2 := (constInfusionEquilibrium Gin2 hGin2).1
  have hG1_pos : 0 < G1 := constInfusionEquilibrium_fst_pos hGin1
  have hG2_pos : 0 < G2 := constInfusionEquilibrium_fst_pos hGin2
  have hr1 : stdEquilibriumResidual Gin1 G1 = 0 :=
    stdEquilibriumResidual_constInfusionEquilibrium hGin1
  have hr2 : stdEquilibriumResidual Gin2 G2 = 0 :=
    stdEquilibriumResidual_constInfusionEquilibrium hGin2
  have hr2_G1 : 0 < stdEquilibriumResidual Gin2 G1 := by
    have hdiff : stdEquilibriumResidual Gin2 G1 - stdEquilibriumResidual Gin1 G1 =
        Gin2 - Gin1 := by
      rw [stdEquilibriumResidual_def, stdEquilibriumResidual_def]; ring
    linarith
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hEq | hgt
  · rw [hEq] at hr2; linarith
  · linarith [strictAntiOn_stdEquilibriumResidual Gin2 hG2_pos hG1_pos hgt]

/-- Strict monotonicity of the steady-state insulin concentration `I*(G_in)` with respect to
constant glucose infusion `0 ≤ Gin1 < Gin2`. -/
theorem constInfusionEquilibrium_snd_lt {Gin1 Gin2 : ℝ}
    (hGin1 : 0 ≤ Gin1) (hGin2 : 0 ≤ Gin2) (hlt : Gin1 < Gin2) :
    (constInfusionEquilibrium Gin1 hGin1).2 < (constInfusionEquilibrium Gin2 hGin2).2 := by
  rw [constInfusionEquilibrium_snd_eq hGin1, constInfusionEquilibrium_snd_eq hGin2]
  exact div_lt_div_of_pos_right
    (strictMonoOn_stdF1 (constInfusionEquilibrium_fst_pos hGin1)
      (constInfusionEquilibrium_fst_pos hGin2)
      (constInfusionEquilibrium_fst_lt hGin1 hGin2 hlt))
    (by rw [stdD_def]; norm_num)

/-- Bundled `StrictMono` statement on `[0, ∞)` for the steady-state glucose map
`G_in ↦ G*(G_in)`. -/
theorem strictMono_constInfusionEquilibrium_fst :
    StrictMono (fun x : Ici (0 : ℝ) ↦ (constInfusionEquilibrium x.1 x.2).1) :=
  fun x y hxy ↦ constInfusionEquilibrium_fst_lt x.2 y.2 hxy

/-- Bundled `StrictMono` statement on `[0, ∞)` for the steady-state insulin map
`G_in ↦ I*(G_in)`. -/
theorem strictMono_constInfusionEquilibrium_snd :
    StrictMono (fun x : Ici (0 : ℝ) ↦ (constInfusionEquilibrium x.1 x.2).2) :=
  fun x y hxy ↦ constInfusionEquilibrium_snd_lt x.2 y.2 hxy

/-- Global linear lower and upper bounds on the steady-state glucose concentration `G*(G_in)` for
every nonnegative constant infusion rate `G_in ≥ 0`. -/
theorem constInfusionEquilibrium_fst_bounds {Gin : ℝ} (hGin : 0 ≤ Gin) :
    (Gin - 72) * (500 / 47) < (constInfusionEquilibrium Gin hGin).1 ∧
      (constInfusionEquilibrium Gin hGin).1 < 250 * (Gin + 180) := by
  set G := (constInfusionEquilibrium Gin hGin).1
  set I := (constInfusionEquilibrium Gin hGin).2
  obtain ⟨hG_pos, hI_pos, hbal, _⟩ :=
    (isConstantInfusionEquilibrium_iff _ _ _ _ _ _ _ _ _ _).mp (constInfusionEquilibrium_spec hGin)
  have hf2_pos : 0 < stdF2 G := stdF2_pos hG_pos
  have hf2_lt : stdF2 G < 72 := stdF2_lt hG_pos
  have hf4_gt : 40 < stdF4 I := stdF4_gt hI_pos
  have hf4_lt : stdF4 I < 940 := stdF4_lt hI_pos
  have hf5_pos : 0 < stdF5 I := stdF5_pos hI_pos
  have hf5_lt : stdF5 I < 180 := stdF5_lt hI_pos
  rw [stdF3_def G] at hbal
  constructor <;> nlinarith

/-- As constant glucose infusion `G_in → +∞` on `[0, ∞)`, the steady-state glucose concentration
`G*(G_in)` diverges to `+∞`. -/
theorem tendsto_constInfusionEquilibrium_fst_atTop :
    Tendsto (fun x : Ici (0 : ℝ) ↦ (constInfusionEquilibrium x.1 x.2).1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  let g0 : ℝ := max 0 (72 + (47 / 500) * max b 0)
  refine ⟨⟨g0, le_max_left _ _⟩, ?_⟩
  rintro ⟨Gin, hGin⟩ hle
  have hGin_ge : g0 ≤ Gin := hle
  have hlow := (constInfusionEquilibrium_fst_bounds hGin).1
  have hg0_ge : 72 + (47 / 500) * max b 0 ≤ Gin := le_trans (le_max_right _ _) hGin_ge
  linarith [le_max_left b 0]

/-- As constant glucose infusion `G_in → +∞` on `[0, ∞)`, the steady-state insulin concentration
`I*(G_in)` saturates at the maximal physiological ratio `stdRm / stdD = 3500`. -/
theorem tendsto_constInfusionEquilibrium_snd_atTop :
    Tendsto (fun x : Ici (0 : ℝ) ↦ (constInfusionEquilibrium x.1 x.2).2)
      atTop (nhds (stdRm / stdD)) := by
  have hf1_lim : Tendsto stdF1 atTop (nhds stdRm) := by
    have hcongr : stdF1 =ᶠ[atTop] fun G : ℝ ↦ 210 / (1 + 60000 ^ 2 / G ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with G hG
      rw [stdF1_eq_sq]
      field_simp [hG.ne', (by positivity : G ^ 2 + 60000 ^ 2 ≠ 0)]
    rw [tendsto_congr' hcongr, stdRm_def]
    have hsq : Tendsto (fun G : ℝ ↦ G ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hden : Tendsto (fun G : ℝ ↦ 1 + (60000 : ℝ) ^ 2 / G ^ 2) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsq)
    have hlim := tendsto_const_nhds (x := (210 : ℝ)).div hden (by norm_num)
    rw [Pi.div_def] at hlim
    simpa using hlim
  have hcomp : Tendsto (fun x : Ici (0 : ℝ) ↦ stdF1 (constInfusionEquilibrium x.1 x.2).1 / stdD)
      atTop (nhds (stdRm / stdD)) :=
    (hf1_lim.comp tendsto_constInfusionEquilibrium_fst_atTop).div_const stdD
  exact hcomp.congr fun x ↦ (constInfusionEquilibrium_snd_eq x.2).symm

end Papers.arxiv_2310_02697
