module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the solution of the
   Kolmogorov-Feller equation arising in the model of biological evolution", arXiv:2305.16010
   (v2), https://arxiv.org/abs/2305.16010v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16010.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit `n = 1, 2` Examples, Jump-Kernel Mixtures, and Hyperbolic Reduction

This module formalizes Sections 3 and 4 of Olga S. Rozanova, *"On the solution of the
Kolmogorov-Feller equation arising in the model of biological evolution"*, `arXiv:2305.16010v2`
(`Vestnik_eng.tex`, lines 222–272), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Explicit evaluation of `innerLaguerreSum` at `i = 1, 2`, closed-form expressions for
  `greenRegKernel` at `α = 1, 2`, mass conservation, and mode comparison of `stationaryDensity`
  (`x = 0` for `α = 1` versus `x = 1 / k` for `α = 2`).
* Normalized Gamma (`gammaDensity`, identified with `gammaPDFReal` and Laplace-transformed) and
  stretched-Gaussian (`stretchedGaussianDensity`) initial probability densities, regularity and
  unit mass of `exampleInitPhi(x) = x e^{-x}`, closed-form evaluation of `cauchySol` for `α = 1`
  and `α = 2`, instantiation at `fig1Rates_n1`, `fig1Rates_n2`, and pointwise `t → ∞` convergence
  to `stationaryDensity`.
* Mixture-of-exponentials jump densities `expMixtureJump`, their rational Laplace transforms, and
  annihilation on `(0, ∞)` by the constant-coefficient linear differential operator
  `constCoeffDiffOp (List.ofFn ks)`.
* Equivalence of `expConvTransform` and `expJumpIntegral`, the resolvent identity
  `∂_x Y + k Y = P`, reduction of smooth Kolmogorov–Feller solutions to a second-order hyperbolic
  PDE, strict hyperbolicity of its principal symbol, and transport along `charCurve`.

## Main declarations

* `Papers.arxiv_2305_16010.innerLaguerreSum_one`,
  `Papers.arxiv_2305_16010.innerLaguerreSum_two`
* `Papers.arxiv_2305_16010.greenRegKernel_alpha_one`,
  `Papers.arxiv_2305_16010.paper_G1_formula_mass_ne_one`,
  `Papers.arxiv_2305_16010.greenRegKernel_alpha_two`
* `Papers.arxiv_2305_16010.stationaryDensity_alpha_one_max_at_zero`,
  `Papers.arxiv_2305_16010.stationaryDensity_alpha_two_max_at_inv_k`
* `Papers.arxiv_2305_16010.gammaDensity`,
  `Papers.arxiv_2305_16010.gammaDensity_eq_gammaPDFReal`,
  `Papers.arxiv_2305_16010.laplaceTransform_gammaDensity`,
  `Papers.arxiv_2305_16010.stretchedGaussianDensity`,
  `Papers.arxiv_2305_16010.exampleInitPhi`,
  `Papers.arxiv_2305_16010.cauchySol_exampleInitPhi_alpha_one`,
  `Papers.arxiv_2305_16010.cauchySol_exampleInitPhi_alpha_two`,
  `Papers.arxiv_2305_16010.fig1Rates_n1`, `Papers.arxiv_2305_16010.fig1Rates_n2`,
  `Papers.arxiv_2305_16010.cauchySol_fig1Rates_n1_exampleInitPhi`,
  `Papers.arxiv_2305_16010.cauchySol_fig1Rates_n2_exampleInitPhi`,
  `Papers.arxiv_2305_16010.tendsto_cauchySol_fig1Rates_n1_exampleInitPhi`,
  `Papers.arxiv_2305_16010.tendsto_cauchySol_fig1Rates_n2_exampleInitPhi`
* `Papers.arxiv_2305_16010.expMixtureJump`,
  `Papers.arxiv_2305_16010.laplaceTransform_expMixtureJump`,
  `Papers.arxiv_2305_16010.laplaceTransform_expMixtureJump_div_prod`,
  `Papers.arxiv_2305_16010.constCoeffDiffOp`,
  `Papers.arxiv_2305_16010.constCoeffDiffOp_expMixtureJump_eq_zero`
* `Papers.arxiv_2305_16010.expConvTransform_eq_expJumpIntegral`,
  `Papers.arxiv_2305_16010.hasDerivAt_expJumpIntegral`,
  `Papers.arxiv_2305_16010.hyperbolic_pde_of_solvesKF`,
  `Papers.arxiv_2305_16010.paper_hyperbolic_plus_sign_counterexample`,
  `Papers.arxiv_2305_16010.charCurve`

## Source correspondence

* `Vestnik_eng.tex`, lines 223–225: `gammaDensity`, `gammaDensity_nonneg`,
  `integral_gammaDensity_eq_one`, `gammaDensity_eq_gammaPDFReal`, `laplaceTransform_gammaDensity`,
  `stretchedGaussianDensity`, `stretchedGaussianDensity_nonneg`,
  `integral_stretchedGaussianDensity_eq_one`.
* `Vestnik_eng.tex`, lines 229–236: `innerLaguerreSum_one`, `innerLaguerreSum_two`,
  `greenRegKernel_alpha_one`, `greenRegKernel_alpha_two`,
  `stationaryDensity_alpha_one_max_at_zero`, `stationaryDensity_alpha_two_max_at_inv_k`.
* `Vestnik_eng.tex`, lines 238–256: `exampleInitPhi`,
  `contDiffOn_exampleInitPhi`, `integral_exampleInitPhi_eq_one`,
  `cauchySol_exampleInitPhi_alpha_one`, `cauchySol_exampleInitPhi_alpha_two`, `fig1Rates_n1`,
  `fig1Rates_n2`, `cauchySol_fig1Rates_n1_exampleInitPhi`, `cauchySol_fig1Rates_n2_exampleInitPhi`,
  `cauchySol_fig1Rates_n1_exampleInitPhi_zero`, `cauchySol_fig1Rates_n2_exampleInitPhi_zero`,
  `tendsto_cauchySol_fig1Rates_n1_exampleInitPhi`,
  `tendsto_cauchySol_fig1Rates_n2_exampleInitPhi`.
* `Vestnik_eng.tex`, lines 262–264: `expMixtureJump`, `expMixtureJump_nonneg`,
  `integral_expMixtureJump_eq_one`, `laplaceTransform_expMixtureJump`,
  `laplaceTransform_expMixtureJump_div_prod`, `constCoeffDiffOp`,
  `constCoeffDiffOp_expMixtureJump_eq_zero`.
* `Vestnik_eng.tex`, lines 266–271: `expConvTransform_eq_expJumpIntegral`,
  `hasDerivAt_expJumpIntegral`, `hyperbolic_pde_of_solvesKF`, `hyperbolicPrincipalSymbol`,
  `hyperbolicDiscriminant_pos`, `charCurve`, `hasDerivAt_charCurve`, `shiftedCoord_charCurve`,
  `cauchySolSing_charCurve`.

## Formalization Notes

Two statement discrepancies in Sections 3 and 4 of `arXiv:2305.16010v2` are documented with
compiling counterexamples (see `README.md#formalization-notes`):

1. In Section 3 (`Vestnik_eng.tex`, line 232), `\mathcal{G}_1(t, \bar x)` omits the prefactor `k`
   on `(1 - e^{-\beta t}) e^{-k \bar x}`. Theorem `greenRegKernel_alpha_one` derives the factor
   `p.k * (1 - e^{-\beta t}) * e^{-k u}`, and `paper_G1_formula_mass_ne_one` proves that without
   `p.k` total mass equals `(1 - e^{-\beta t}) / k + e^{-\beta t} ≠ 1` for `k ≠ 1` and `t > 0`.
2. In Section 4 (`Vestnik_eng.tex`, line 269), the zero-order term in the hyperbolic PDE for
   `Y(t, x)` is printed as `+ k \beta Y` rather than `- k \beta Y`. Theorem
   `hyperbolic_pde_of_solvesKF` establishes `- p.k * p.β * Y t x = 0`, and
   `paper_hyperbolic_plus_sign_counterexample` evaluates the `+ k \beta Y` expression on the
   stationary solution `P(t, x) = e^{-x}` (`β = λ = k = 1`) at `(t, x) = (1, 1)` to
   `2 e^{-1} ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_16010

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped Real ENNReal Interval ContDiff

private lemma hasDerivAt_exp_neg_mul (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(c * u))) (-c * Real.exp (-(c * x))) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -(c * u)) (-c) x := by
    simpa [neg_mul] using (hasDerivAt_id x).const_mul (-c)
  simpa [mul_comm] using hlin.exp

/-! ### Section 3.1: Explicit `n = 1` and `n = 2` Green's kernels and stationary modes -/

/-- At index `i = 1`, the inner Laguerre polynomial sum reduces to the constant `-k`. -/
@[simp]
theorem innerLaguerreSum_one (k u : ℝ) : innerLaguerreSum k 1 u = -k := by
  rw [innerLaguerreSum_def, show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton]
  norm_num

/-- At index `i = 2`, the inner Laguerre polynomial sum evaluates to `-2 k + k ^ 2 u`. -/
theorem innerLaguerreSum_two (k u : ℝ) : innerLaguerreSum k 2 u = -2 * k + k ^ 2 * u := by
  rw [innerLaguerreSum_def, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  norm_num

private lemma greenRegTerm_eq_zero_of_nat_lt {p : KFRates} {n : ℕ} (hα : p.α = (n : ℝ))
    (t u : ℝ) {i : ℕ} (hi : n < i) : greenRegTerm p t u i = 0 := by
  rw [greenRegTerm_def]
  split_ifs with h0
  · rfl
  · rw [hα, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul, zero_mul]

/-- Explicit closed-form regular Green's kernel when `α = 1`: for `u ≥ 0`,
`𝒢_reg(t, u) = k (1 - e^{-β t}) e^{-k u}` (including the normalization factor `k`). -/
theorem greenRegKernel_alpha_one {p : KFRates} (hα : p.α = 1) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    greenRegKernel p t u = p.k * (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * u)) := by
  rw [greenRegKernel_of_nonneg p t hu]
  have htsum : (∑' i : ℕ, greenRegTerm p t u i) = greenRegTerm p t u 1 := by
    refine tsum_eq_single 1 fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · exact greenRegTerm_zero p t u
    · exact greenRegTerm_eq_zero_of_nat_lt (n := 1) (by simpa using hα) t u (by omega)
  rw [htsum, greenRegTerm_succ, hα, Ring.choose_one_right, pow_one, innerLaguerreSum_one]
  ring

/-- Conservation of total probability mass for the `α = 1` Green's function: the integral of
`greenRegKernel` on `(0, ∞)` plus the singular Dirac weight `greenSingAmp` equals `1`. -/
theorem integral_greenRegKernel_alpha_one_add_sing {p : KFRates} (hα : p.α = 1) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), greenRegKernel p t u) + greenSingAmp p t = 1 := by
  have hcongr : EqOn (greenRegKernel p t)
      (fun u ↦ p.k * (1 - Real.exp (-(p.β * t))) * Real.exp (-p.k * u)) (Ioi 0) := by
    intro u hu; dsimp only; rw [greenRegKernel_alpha_one hα t hu.le, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr p.k_pos) 0, mul_zero, Real.exp_zero,
    greenSingAmp_def, hα, one_mul]
  have hk : p.k ≠ 0 := p.k_pos.ne'
  field_simp [hk]; ring

/-- Disproof of probability conservation for the unscaled `n = 1` regular term
`(1 - e^{-β t}) e^{-k u}`: whenever `α = 1`, `k ≠ 1`, and `t > 0`, its integral over `(0, ∞)` is
`(1 - e^{-β t}) / k`, so adding the singular weight `e^{-β t}` does not yield total mass `1`. -/
theorem paper_G1_formula_mass_ne_one {p : KFRates} (hα : p.α = 1) (hk : p.k ≠ 1) {t : ℝ}
    (ht : 0 < t) :
    (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * u)) =
        (1 - Real.exp (-(p.β * t))) / p.k) ∧
      (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * u))) +
        greenSingAmp p t ≠ 1 := by
  have hint : ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * u)) =
      (1 - Real.exp (-(p.β * t))) / p.k := by
    have hrew : (fun u : ℝ ↦ (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * u))) =
        fun u ↦ (1 - Real.exp (-(p.β * t))) * Real.exp (-p.k * u) := funext fun _ ↦ by rw [neg_mul]
    rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr p.k_pos) 0,
      mul_zero, Real.exp_zero]
    have hk0 : p.k ≠ 0 := p.k_pos.ne'
    field_simp [hk0]
  refine ⟨hint, fun hmass ↦ ?_⟩
  rw [hint, greenSingAmp_def, hα, one_mul] at hmass
  have h1_pos : 0 < 1 - Real.exp (-(p.β * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos p.β_pos ht)))
  have hdiv : (1 - Real.exp (-(p.β * t))) / p.k = 1 - Real.exp (-(p.β * t)) := by linarith
  have hmul := congrArg (· * p.k) hdiv
  rw [div_mul_cancel₀ _ p.k_pos.ne'] at hmul
  exact hk (mul_left_cancel₀ h1_pos.ne' (by linarith))

/-- Explicit closed-form regular Green's kernel when `α = 2`: for `u ≥ 0`,
`𝒢_reg(t, u) = (2 k e^{-β t} (1 - e^{-β t}) + k^2 (1 - e^{-β t})^2 u) e^{-k u}`. -/
theorem greenRegKernel_alpha_two {p : KFRates} (hα : p.α = 2) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    greenRegKernel p t u =
      (2 * p.k * Real.exp (-(p.β * t)) * (1 - Real.exp (-(p.β * t))) +
        p.k ^ 2 * (1 - Real.exp (-(p.β * t))) ^ 2 * u) * Real.exp (-(p.k * u)) := by
  rw [greenRegKernel_of_nonneg p t hu]
  have htsum : (∑' i : ℕ, greenRegTerm p t u i) =
      greenRegTerm p t u 1 + greenRegTerm p t u 2 := by
    rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ)), Finset.sum_pair (by decide)]
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases eq_or_ne i 0 with rfl | hi0
    · exact greenRegTerm_zero p t u
    · exact greenRegTerm_eq_zero_of_nat_lt (n := 2) (by simpa using hα) t u (by omega)
  have hchoose21 : Ring.choose (2 : ℝ) 1 = 2 := by simp
  have hchoose22 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  rw [htsum, greenRegTerm_succ, greenRegTerm_succ, hα, hchoose21, hchoose22,
    innerLaguerreSum_one, innerLaguerreSum_two]
  ring

/-- Explicit formula for the stationary Gamma density when `α = 1`:
`𝒢_st(x) = k e^{-k x}` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
theorem stationaryDensity_alpha_one {p : KFRates} (hα : p.α = 1) (x : ℝ) :
    stationaryDensity p x = if 0 ≤ x then p.k * Real.exp (-(p.k * x)) else 0 := by
  rw [stationaryDensity_def]; dsimp only [ProbabilityTheory.gammaPDFReal]
  split_ifs with hx
  · rw [hα, Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero]; ring
  · rfl

/-- When `α = 1`, the stationary density achieves its strict global maximum on `ℝ` at `x = 0`. -/
theorem stationaryDensity_alpha_one_max_at_zero {p : KFRates} (hα : p.α = 1) :
    (∀ x : ℝ, stationaryDensity p x ≤ stationaryDensity p 0) ∧
      ∀ x : ℝ, x ≠ 0 → stationaryDensity p x < stationaryDensity p 0 := by
  have h0 : stationaryDensity p 0 = p.k := by
    rw [stationaryDensity_alpha_one hα 0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; simp
  have hlt : ∀ x : ℝ, x ≠ 0 → stationaryDensity p x < stationaryDensity p 0 := by
    intro x hx
    rw [h0, stationaryDensity_alpha_one hα x]
    split_ifs with hnonneg
    · have hexp : Real.exp (-(p.k * x)) < 1 := Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (mul_pos p.k_pos (lt_of_le_of_ne hnonneg hx.symm)))
      nlinarith [p.k_pos]
    · exact p.k_pos
  exact ⟨fun x ↦ if hx : x = 0 then hx ▸ le_rfl else (hlt x hx).le, hlt⟩

/-- Explicit formula for the stationary Gamma density when `α = 2`:
`𝒢_st(x) = k^2 x e^{-k x}` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
theorem stationaryDensity_alpha_two {p : KFRates} (hα : p.α = 2) (x : ℝ) :
    stationaryDensity p x = if 0 ≤ x then p.k ^ 2 * x * Real.exp (-(p.k * x)) else 0 := by
  rw [stationaryDensity_def]; dsimp only [ProbabilityTheory.gammaPDFReal]
  split_ifs with hx
  · have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        one_mul]
    rw [hα, Real.rpow_two, hG2, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
  · rfl

private lemma mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ≠ 1) :
    u * Real.exp (-u) < Real.exp (-1) := by
  have h1 : (u - 1) + 1 < Real.exp (u - 1) := Real.add_one_lt_exp (sub_ne_zero.mpr hu)
  have h2 : u < Real.exp (-1) * Real.exp u := by
    rw [← Real.exp_add, show -1 + u = u - 1 by ring]; linarith
  have hmul := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-u))
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

/-- When `α = 2`, the stationary density achieves its strict global maximum on `ℝ` at the interior
point `x = 1 / k > 0`. -/
theorem stationaryDensity_alpha_two_max_at_inv_k {p : KFRates} (hα : p.α = 2) :
    (∀ x : ℝ, stationaryDensity p x ≤ stationaryDensity p (1 / p.k)) ∧
      ∀ x : ℝ, x ≠ 1 / p.k → stationaryDensity p x < stationaryDensity p (1 / p.k) := by
  have hinv_pos : 0 < 1 / p.k := one_div_pos.mpr p.k_pos
  have hk0 : p.k ≠ 0 := p.k_pos.ne'
  have hmode : stationaryDensity p (1 / p.k) = p.k * Real.exp (-1) := by
    rw [stationaryDensity_alpha_two hα (1 / p.k),
      ite_eq_left_iff.mpr fun h ↦ absurd hinv_pos.le h, mul_one_div_cancel hk0]
    field_simp [hk0]
  have hlt : ∀ x : ℝ, x ≠ 1 / p.k → stationaryDensity p x < stationaryDensity p (1 / p.k) := by
    intro x hx
    rw [hmode, stationaryDensity_alpha_two hα x]
    split_ifs with hnonneg
    · have hu_ne : p.k * x ≠ 1 := fun hu ↦ hx (by field_simp [hk0]; linarith)
      have hbound := mul_lt_mul_of_pos_left (mul_exp_neg_lt_exp_neg_one hu_ne) p.k_pos
      linarith [show p.k ^ 2 * x * Real.exp (-(p.k * x)) =
        p.k * ((p.k * x) * Real.exp (-(p.k * x))) by ring]
    · exact mul_pos p.k_pos (Real.exp_pos (-1))
  exact ⟨fun x ↦ if hx : x = 1 / p.k then hx ▸ le_rfl else (hlt x hx).le, hlt⟩

/-! ### Section 3.2: Admissible initial-data classes and explicit Cauchy solution -/

/-- Normalized Gamma-family initial probability density
`φ₁(x) = (b₁ ^ (a₁ + 1) / Γ(a₁ + 1)) x ^ a₁ e^{-b₁ x}` on `[0, ∞)` (and `0` on `(-∞, 0)`). -/
def gammaDensity (a₁ b₁ x : ℝ) : ℝ :=
  if 0 ≤ x then b₁ ^ (a₁ + 1) / Real.Gamma (a₁ + 1) * x ^ a₁ * Real.exp (-(b₁ * x)) else 0

theorem gammaDensity_def (a₁ b₁ x : ℝ) :
    gammaDensity a₁ b₁ x =
      if 0 ≤ x then b₁ ^ (a₁ + 1) / Real.Gamma (a₁ + 1) * x ^ a₁ * Real.exp (-(b₁ * x)) else 0 := by
  rw [gammaDensity]

/-- Pointwise nonnegativity of `gammaDensity a₁ b₁` for `a₁ > 0` and `b₁ > 0`. -/
theorem gammaDensity_nonneg {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (x : ℝ) :
    0 ≤ gammaDensity a₁ b₁ x := by
  rw [gammaDensity_def]
  split_ifs with hx
  · have ha₁' : 0 < a₁ + 1 := by linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hb₁ _).le
      (Real.Gamma_pos_of_pos ha₁').le) (Real.rpow_nonneg hx a₁)) (Real.exp_pos _).le
  · exact le_rfl

/-- Unit normalization of `gammaDensity a₁ b₁` over `(0, ∞)` for `a₁ > 0` and `b₁ > 0`. -/
theorem integral_gammaDensity_eq_one {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) :
    ∫ x in Ioi (0 : ℝ), gammaDensity a₁ b₁ x = 1 := by
  have ha₁' : 0 < a₁ + 1 := by linarith
  have hcongr : EqOn (gammaDensity a₁ b₁)
      (fun x ↦ (b₁ ^ (a₁ + 1) / Real.Gamma (a₁ + 1)) *
        (x ^ ((a₁ + 1) - 1) * Real.exp (-(b₁ * x)))) (Ioi 0) := by
    intro x hx; dsimp only
    rw [gammaDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, add_sub_cancel_right]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha₁' hb₁, Real.div_rpow zero_le_one hb₁.le,
    Real.one_rpow]
  have hG : Real.Gamma (a₁ + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha₁').ne'
  have hb_pow : b₁ ^ (a₁ + 1) ≠ 0 := (Real.rpow_pos_of_pos hb₁ (a₁ + 1)).ne'
  field_simp [hG, hb_pow]

/-- Identification of `gammaDensity a₁ b₁` with the canonical Mathlib Gamma probability density
`ProbabilityTheory.gammaPDFReal (a₁ + 1) b₁`. -/
theorem gammaDensity_eq_gammaPDFReal (a₁ b₁ : ℝ) :
    gammaDensity a₁ b₁ = gammaPDFReal (a₁ + 1) b₁ := by
  ext x
  rw [gammaDensity_def]
  dsimp only [ProbabilityTheory.gammaPDFReal]
  split_ifs with hx
  · rw [add_sub_cancel_right]
  · rfl

/-- Explicit one-sided Laplace transform of `gammaDensity a₁ b₁`:
`ℒ{gammaDensity a₁ b₁}(w) = (b₁ / (w + b₁)) ^ (a₁ + 1)` for `w > -b₁`. -/
theorem laplaceTransform_gammaDensity {a₁ b₁ w : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hw : -b₁ < w) :
    laplaceTransform (gammaDensity a₁ b₁) w = (b₁ / (w + b₁)) ^ (a₁ + 1) := by
  rw [gammaDensity_eq_gammaPDFReal a₁ b₁]
  exact laplaceTransform_gammaPDFReal (by linarith) hb₁ hw

/-- Normalized stretched-Gaussian initial probability density
`φ₂(x) = (2 b₂ ^ ((a₂ + 1) / 2) / Γ((a₂ + 1) / 2)) x ^ a₂ e^{-b₂ x^2}` on `[0, ∞)` (and `0` on
`(-∞, 0)`). -/
def stretchedGaussianDensity (a₂ b₂ x : ℝ) : ℝ :=
  if 0 ≤ x then
    2 * b₂ ^ ((a₂ + 1) / 2) / Real.Gamma ((a₂ + 1) / 2) * x ^ a₂ * Real.exp (-(b₂ * x ^ 2))
  else 0

theorem stretchedGaussianDensity_def (a₂ b₂ x : ℝ) :
    stretchedGaussianDensity a₂ b₂ x =
      if 0 ≤ x then
        2 * b₂ ^ ((a₂ + 1) / 2) / Real.Gamma ((a₂ + 1) / 2) * x ^ a₂ * Real.exp (-(b₂ * x ^ 2))
      else 0 := by rw [stretchedGaussianDensity]

/-- Pointwise nonnegativity of `stretchedGaussianDensity a₂ b₂` for `a₂ > 0` and `b₂ > 0`. -/
theorem stretchedGaussianDensity_nonneg {a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (x : ℝ) :
    0 ≤ stretchedGaussianDensity a₂ b₂ x := by
  rw [stretchedGaussianDensity_def]
  split_ifs with hx
  · have hs : 0 < (a₂ + 1) / 2 := by linarith
    have hcoef : 0 ≤ 2 * b₂ ^ ((a₂ + 1) / 2) / Real.Gamma ((a₂ + 1) / 2) :=
      div_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hb₂ _).le)
        (Real.Gamma_pos_of_pos hs).le
    exact mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hx a₂)) (Real.exp_pos _).le
  · exact le_rfl

/-- Unit normalization of `stretchedGaussianDensity a₂ b₂` over `(0, ∞)` for `a₂ > 0` and
`b₂ > 0`, proved via the quadratic substitution `y = x ^ 2`. -/
theorem integral_stretchedGaussianDensity_eq_one {a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ∫ x in Ioi (0 : ℝ), stretchedGaussianDensity a₂ b₂ x = 1 := by
  set s : ℝ := (a₂ + 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  let g : ℝ → ℝ := fun y ↦ y ^ (s - 1) * Real.exp (-(b₂ * y))
  have hcongr : EqOn (stretchedGaussianDensity a₂ b₂)
      (fun x ↦ (b₂ ^ s / Real.Gamma s) * ((2 * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)))) (Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only [g, smul_eq_mul]
    rw [stretchedGaussianDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hx_pos.le h,
      ← Real.rpow_mul hx_pos.le, Real.rpow_two]
    have hpow_mul : x ^ ((2 : ℝ) - 1) * x ^ ((2 : ℝ) * (s - 1)) = x ^ a₂ := by
      rw [← Real.rpow_add hx_pos]; congr 1; dsimp [s]; ring
    rw [← hpow_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_rpow_Ioi_of_pos zero_lt_two]
  dsimp only [g]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hb₂, Real.div_rpow zero_le_one hb₂.le,
    Real.one_rpow]
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hb_pow : b₂ ^ s ≠ 0 := (Real.rpow_pos_of_pos hb₂ s).ne'
  field_simp [hG, hb_pow]

/-- Benchmark initial probability density `φ(x) = x e^{-x}` on `[0, ∞)` (and `0` on `(-∞, 0)`). -/
def exampleInitPhi (x : ℝ) : ℝ :=
  if 0 ≤ x then x * Real.exp (-x) else 0

theorem exampleInitPhi_def (x : ℝ) :
    exampleInitPhi x = if 0 ≤ x then x * Real.exp (-x) else 0 := by rw [exampleInitPhi]

@[simp]
lemma exampleInitPhi_zero : exampleInitPhi 0 = 0 := by simp [exampleInitPhi_def]

lemma exampleInitPhi_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exampleInitPhi x = x * Real.exp (-x) := by
  rw [exampleInitPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

lemma exampleInitPhi_of_neg {x : ℝ} (hx : x < 0) : exampleInitPhi x = 0 := by
  rw [exampleInitPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- Identification of `exampleInitPhi` with the `(a₁, b₁) = (1, 1)` member of `gammaDensity`. -/
theorem exampleInitPhi_eq_gammaDensity : exampleInitPhi = gammaDensity 1 1 := by
  ext x; rw [exampleInitPhi_def, gammaDensity_def]
  split_ifs with hx
  · have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
    rw [Real.one_rpow, hG2, Real.rpow_one, one_mul]; ring
  · rfl

/-- Pointwise nonnegativity of `exampleInitPhi` on `ℝ`. -/
theorem exampleInitPhi_nonneg (x : ℝ) : 0 ≤ exampleInitPhi x := by
  rw [exampleInitPhi_eq_gammaDensity]; exact gammaDensity_nonneg zero_lt_one zero_lt_one x

/-- Continuous differentiability (`C^1`) of `exampleInitPhi` on `[0, ∞)`. -/
theorem contDiffOn_exampleInitPhi : ContDiffOn ℝ 1 exampleInitPhi (Ici 0) :=
  (by fun_prop : ContDiff ℝ 1 (fun x : ℝ ↦ x * Real.exp (-x))).contDiffOn.congr
    fun _ hx ↦ exampleInitPhi_of_nonneg hx

/-- Unit normalization of `exampleInitPhi` on `(0, ∞)`. -/
theorem integral_exampleInitPhi_eq_one : ∫ x in Ioi (0 : ℝ), exampleInitPhi x = 1 := by
  rw [exampleInitPhi_eq_gammaDensity]; exact integral_gammaDensity_eq_one zero_lt_one zero_lt_one

private lemma integral_Ioc_mul_exp_neg_mul {μ Y : ℝ} (hY : 0 ≤ Y) (hμ : μ ≠ 0) :
    ∫ y in Ioc (0 : ℝ) Y, y * Real.exp (-(μ * y)) =
      (1 - (1 + μ * Y) * Real.exp (-(μ * Y))) / μ ^ 2 := by
  rw [← intervalIntegral.integral_of_le hY]
  let F : ℝ → ℝ := fun y ↦ -(1 + μ * y) * Real.exp (-(μ * y)) / μ ^ 2
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) Y, HasDerivAt F (y * Real.exp (-(μ * y))) y := by
    intro y _
    have h1 : HasDerivAt (fun z : ℝ ↦ -(1 + μ * z)) (-μ) y := by
      simpa using (((hasDerivAt_id y).const_mul μ).const_add 1).fun_neg
    convert (h1.mul (hasDerivAt_exp_neg_mul μ y)).div_const (μ ^ 2) using 1
    field_simp [hμ]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 Y)]
  dsimp only [F]
  simp only [mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one]; ring

private lemma integral_Ioc_sq_exp_neg_mul {μ Y : ℝ} (hY : 0 ≤ Y) (hμ : μ ≠ 0) :
    ∫ y in Ioc (0 : ℝ) Y, y ^ 2 * Real.exp (-(μ * y)) =
      (2 - (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) * Real.exp (-(μ * Y))) / μ ^ 3 := by
  rw [← intervalIntegral.integral_of_le hY]
  let F : ℝ → ℝ := fun y ↦ -(2 + 2 * μ * y + μ ^ 2 * y ^ 2) * Real.exp (-(μ * y)) / μ ^ 3
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) Y, HasDerivAt F (y ^ 2 * Real.exp (-(μ * y))) y := by
    intro y _
    have hpoly : HasDerivAt (fun z : ℝ ↦ -(2 + 2 * μ * z + μ ^ 2 * z ^ 2))
        (-(2 * μ + 2 * μ ^ 2 * y)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 2 + 2 * μ * z) (2 * μ) y := by
        simpa using (((hasDerivAt_id y).const_mul (2 * μ)).const_add 2)
      have h2 : HasDerivAt (fun z : ℝ ↦ μ ^ 2 * z ^ 2) (2 * μ ^ 2 * y) y := by
        convert ((hasDerivAt_pow 2 y).const_mul (μ ^ 2)) using 1; ring
      simpa using (h1.add h2).fun_neg
    convert (hpoly.mul (hasDerivAt_exp_neg_mul μ y)).div_const (μ ^ 3) using 1
    field_simp [hμ]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 Y)]
  dsimp only [F]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, Real.exp_zero, mul_one]
  ring

/-- Elementary closed-form solution of the Cauchy problem for `exampleInitPhi(x) = x e^{-x}` when
`α = 1` and `1 - k e^{-β t} ≠ 0`: for `x ≥ 0`,
`P(t, x) = x e^{β t} e^{-x e^{β t}} + (k (1 - e^{-β t}) / (1 - k e^{-β t})^2) *
  (e^{-k x} - (1 + x (e^{β t} - k)) e^{-x e^{β t}})`. -/
theorem cauchySol_exampleInitPhi_alpha_one {p : KFRates} (hα : p.α = 1) {t : ℝ}
    (hμ : 1 - p.k * Real.exp (-(p.β * t)) ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    cauchySol p exampleInitPhi t x =
      x * Real.exp (p.β * t) * Real.exp (-(x * Real.exp (p.β * t))) +
        p.k * (1 - Real.exp (-(p.β * t))) / (1 - p.k * Real.exp (-(p.β * t))) ^ 2 *
          (Real.exp (-(p.k * x)) -
            (1 + x * (Real.exp (p.β * t) - p.k)) * Real.exp (-(x * Real.exp (p.β * t)))) := by
  set Y : ℝ := x * Real.exp (p.β * t)
  set μ : ℝ := 1 - p.k * Real.exp (-(p.β * t))
  have hY : 0 ≤ Y := mul_nonneg hx (Real.exp_pos _).le
  have hsing : cauchySolSing p exampleInitPhi t x = Y * Real.exp (-Y) := by
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hα, sub_self, zero_mul,
      zero_mul, Real.exp_zero, one_mul, exampleInitPhi_of_nonneg hY]
  have hcongr : EqOn (fun y ↦ greenReg p t x y * exampleInitPhi y)
      (fun y ↦ (p.k * (1 - Real.exp (-(p.β * t))) * Real.exp (-(p.k * x))) *
        (y * Real.exp (-(μ * y)))) (Ioc 0 Y) := by
    intro y hy
    have hshift : 0 ≤ shiftedCoord p.β t x y := by
      rw [shiftedCoord_apply]
      have hle := mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos (-(p.β * t))).le
      have hYexp : Y * Real.exp (-(p.β * t)) = x := by
        dsimp [Y]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    dsimp only
    rw [greenReg_def, greenRegKernel_alpha_one hα t hshift, shiftedCoord_apply,
      exampleInitPhi_of_nonneg hy.1.le]
    have hexp : Real.exp (-(p.k * (x - y * Real.exp (-(p.β * t))))) * Real.exp (-y) =
        Real.exp (-(p.k * x)) * Real.exp (-(μ * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [μ]; ring
    linear_combination p.k * (1 - Real.exp (-(p.β * t))) * y * hexp
  have hreg : cauchySolReg p exampleInitPhi t x =
      p.k * (1 - Real.exp (-(p.β * t))) / μ ^ 2 *
        (Real.exp (-(p.k * x)) - (1 + x * (Real.exp (p.β * t) - p.k)) * Real.exp (-Y)) := by
    rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    change ∫ y in Ioc (0 : ℝ) Y, greenReg p t x y * exampleInitPhi y = _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      integral_Ioc_mul_exp_neg_mul hY hμ]
    have hexp_cancel : Real.exp (-(p.β * t)) * Real.exp (p.β * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hμY : μ * Y = x * (Real.exp (p.β * t) - p.k) := by
      dsimp [μ, Y]; linear_combination -p.k * x * hexp_cancel
    have hexp_prod : Real.exp (-(p.k * x)) * Real.exp (-(μ * Y)) = Real.exp (-Y) := by
      rw [← Real.exp_add]; congr 1; rw [hμY]; dsimp [Y]; ring
    rw [← hμY]
    linear_combination
      -(p.k * (1 - Real.exp (-(p.β * t))) * (1 + μ * Y) / μ ^ 2) * hexp_prod
  rw [cauchySol_def, hsing, hreg]

/-- Elementary closed-form solution of the Cauchy problem for `exampleInitPhi(x) = x e^{-x}` when
`α = 2` and `1 - k e^{-β t} ≠ 0`: for `x ≥ 0`, expressing `P(t, x)` as a linear combination of
`e^{-k x}` and `e^{-x e^{β t}}` with rational-in-`e^{-β t}` polynomial-in-`x` coefficients. -/
theorem cauchySol_exampleInitPhi_alpha_two {p : KFRates} (hα : p.α = 2) {t : ℝ}
    (hμ : 1 - p.k * Real.exp (-(p.β * t)) ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    let e := Real.exp (-(p.β * t))
    let μ := 1 - p.k * e
    cauchySol p exampleInitPhi t x =
      (p.k ^ 2 * (1 - e) ^ 2 * μ * x + 2 * p.k * (1 - p.k) * e * (1 - e)) / μ ^ 3 *
          Real.exp (-(p.k * x)) +
        ((1 - p.k) ^ 2 * μ * x - 2 * p.k * (1 - p.k) * e * (1 - e)) / μ ^ 3 *
          Real.exp (-(x * Real.exp (p.β * t))) := by
  intro e μ
  set Y : ℝ := x * Real.exp (p.β * t)
  set A : ℝ := 2 * p.k * e * (1 - e)
  set B : ℝ := p.k ^ 2 * (1 - e) ^ 2
  have hY : 0 ≤ Y := mul_nonneg hx (Real.exp_pos _).le
  have hexp_cancel : e * Real.exp (p.β * t) = 1 := by
    dsimp [e]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heY : e * Y = x := by
    dsimp [Y]; linear_combination x * hexp_cancel
  have hsing : cauchySolSing p exampleInitPhi t x = x * Real.exp (-Y) := by
    rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h, hα,
      show (1 - (2 : ℝ)) * p.β * t = -(p.β * t) by ring, exampleInitPhi_of_nonneg hY]
    change e * (Y * Real.exp (-Y)) = x * Real.exp (-Y)
    rw [← mul_assoc, heY]
  have hcongr : EqOn (fun y ↦ greenReg p t x y * exampleInitPhi y)
      (fun y ↦ Real.exp (-(p.k * x)) *
        ((A + B * x) * (y * Real.exp (-(μ * y))) -
          (B * e) * (y ^ 2 * Real.exp (-(μ * y))))) (Ioc 0 Y) := by
    intro y hy
    have hshift : 0 ≤ shiftedCoord p.β t x y := by
      rw [shiftedCoord_apply]
      have hle := mul_le_mul_of_nonneg_right hy.2 (Real.exp_pos (-(p.β * t))).le
      change y * e ≤ Y * e at hle
      have hYe : Y * e = x := by rw [mul_comm, heY]
      linarith
    dsimp only
    rw [greenReg_def, greenRegKernel_alpha_two hα t hshift, shiftedCoord_apply,
      exampleInitPhi_of_nonneg hy.1.le]
    have hexp : Real.exp (-(p.k * (x - y * e))) * Real.exp (-y) =
        Real.exp (-(p.k * x)) * Real.exp (-(μ * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [μ]; ring
    change (A + B * (x - y * e)) * Real.exp (-(p.k * (x - y * e))) * (y * Real.exp (-y)) = _
    linear_combination (A + B * (x - y * e)) * y * hexp
  have hint1 : IntegrableOn (fun y : ℝ ↦ (A + B * x) * (y * Real.exp (-(μ * y)))) (Ioc 0 Y) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hint2 : IntegrableOn (fun y : ℝ ↦ (B * e) * (y ^ 2 * Real.exp (-(μ * y)))) (Ioc 0 Y) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hreg : cauchySolReg p exampleInitPhi t x =
      Real.exp (-(p.k * x)) *
        ((A + B * x) * ((1 - (1 + μ * Y) * Real.exp (-(μ * Y))) / μ ^ 2) -
          (B * e) * ((2 - (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) * Real.exp (-(μ * Y))) / μ ^ 3)) := by
    rw [cauchySolReg_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    change ∫ y in Ioc (0 : ℝ) Y, greenReg p t x y * exampleInitPhi y = _
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_Ioc_mul_exp_neg_mul hY hμ, integral_Ioc_sq_exp_neg_mul hY hμ]
  have hexp_prod : Real.exp (-(p.k * x)) * Real.exp (-(μ * Y)) = Real.exp (-Y) := by
    rw [← Real.exp_add]; congr 1
    have hμY : μ * Y = Y - p.k * x := by
      dsimp [μ]; linear_combination -p.k * heY
    linarith
  rw [cauchySol_def, hsing, hreg]
  have hA : A = 2 * p.k * e * (1 - e) := rfl
  have hB : B = p.k ^ 2 * (1 - e) ^ 2 := rfl
  have hμ_def : μ = 1 - p.k * e := rfl
  have hEkx : Real.exp (-(p.k * x)) *
      ((A + B * x) / μ ^ 2 - B * e * 2 / μ ^ 3) =
      (p.k ^ 2 * (1 - e) ^ 2 * μ * x + 2 * p.k * (1 - p.k) * e * (1 - e)) / μ ^ 3 *
        Real.exp (-(p.k * x)) := by
    rw [mul_comm (Real.exp (-(p.k * x)))]
    congr 1
    field_simp [hμ]
    dsimp [A, B, μ]
    ring
  have hEY : -((A + B * x) * (1 + μ * Y) / μ ^ 2 -
      B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) / μ ^ 3) + x =
      ((1 - p.k) ^ 2 * μ * x - 2 * p.k * (1 - p.k) * e * (1 - e)) / μ ^ 3 := by
    have hnum : -(A + B * x) * μ * (1 + μ * Y) +
        B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) + x * μ ^ 3 =
        (1 - p.k) ^ 2 * μ * x - 2 * p.k * (1 - p.k) * e * (1 - e) := by
      have h1 : B * e * μ ^ 2 * Y ^ 2 - B * x * μ ^ 2 * Y = 0 := by
        calc
          B * e * μ ^ 2 * Y ^ 2 - B * x * μ ^ 2 * Y
              = B * μ ^ 2 * Y * (e * Y - x) := by ring
          _ = 0 := by rw [heY, sub_self, mul_zero]
      have h2 : (2 * B * e - A * μ) * μ * Y =
          (2 * p.k ^ 2 * (1 - e) ^ 2 - 2 * p.k * (1 - e) * μ) * μ * x := by
        calc
          (2 * B * e - A * μ) * μ * Y
              = (2 * p.k ^ 2 * (1 - e) ^ 2 - 2 * p.k * (1 - e) * μ) * μ * (e * Y) := by
            dsimp [A, B]; ring
          _ = (2 * p.k ^ 2 * (1 - e) ^ 2 - 2 * p.k * (1 - e) * μ) * μ * x := by rw [heY]
      dsimp [A, B, μ] at h1 h2 ⊢
      linear_combination h1 + h2
    rw [eq_div_iff (pow_ne_zero 3 hμ)]
    have hmul : (-((A + B * x) * (1 + μ * Y) / μ ^ 2 -
        B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) / μ ^ 3) + x) * μ ^ 3 =
        -(A + B * x) * μ * (1 + μ * Y) + B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) + x * μ ^ 3 := by
      rw [add_mul, neg_mul, sub_mul]
      have h1 : (A + B * x) * (1 + μ * Y) / μ ^ 2 * μ ^ 3 = (A + B * x) * μ * (1 + μ * Y) := by
        rw [show μ ^ 3 = μ ^ 2 * μ by ring, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hμ)]
        ring
      have h2 : B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) / μ ^ 3 * μ ^ 3 =
          B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) :=
        div_mul_cancel₀ _ (pow_ne_zero 3 hμ)
      rw [h1, h2]
      ring
    exact hmul.trans hnum
  have hsplit : Real.exp (-(p.k * x)) *
      ((A + B * x) * ((1 - (1 + μ * Y) * Real.exp (-(μ * Y))) / μ ^ 2) -
        (B * e) * ((2 - (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) * Real.exp (-(μ * Y))) / μ ^ 3)) =
      Real.exp (-(p.k * x)) * ((A + B * x) / μ ^ 2 - B * e * 2 / μ ^ 3) -
        ((A + B * x) * (1 + μ * Y) / μ ^ 2 -
          B * e * (2 + 2 * μ * Y + μ ^ 2 * Y ^ 2) / μ ^ 3) *
          (Real.exp (-(p.k * x)) * Real.exp (-(μ * Y))) := by ring
  rw [hsplit, hexp_prod, hEkx, ← hEY]
  ring

/-- Concrete parameter set `(β, λ, k) = (1, 1, 1 / 5)` with burst ratio `α = 1`. -/
def fig1Rates_n1 : KFRates :=
  { β := 1, rate := 1, k := 1 / 5,
    β_pos := by norm_num, rate_pos := by norm_num, k_pos := by norm_num }

/-- Concrete parameter set `(β, λ, k) = (1, 2, 1 / 5)` with burst ratio `α = 2`. -/
def fig1Rates_n2 : KFRates :=
  { β := 1, rate := 2, k := 1 / 5,
    β_pos := by norm_num, rate_pos := by norm_num, k_pos := by norm_num }

@[simp] lemma fig1Rates_n1_β : fig1Rates_n1.β = 1 := by rfl
@[simp] lemma fig1Rates_n1_rate : fig1Rates_n1.rate = 1 := by rfl
@[simp] lemma fig1Rates_n1_k : fig1Rates_n1.k = 1 / 5 := by rfl

@[simp]
lemma fig1Rates_n1_α : fig1Rates_n1.α = 1 := by
  rw [KFRates.α_def]; norm_num [fig1Rates_n1]

@[simp] lemma fig1Rates_n2_β : fig1Rates_n2.β = 1 := by rfl
@[simp] lemma fig1Rates_n2_rate : fig1Rates_n2.rate = 2 := by rfl
@[simp] lemma fig1Rates_n2_k : fig1Rates_n2.k = 1 / 5 := by rfl

@[simp]
lemma fig1Rates_n2_α : fig1Rates_n2.α = 2 := by
  rw [KFRates.α_def]; norm_num [fig1Rates_n2]

/-- Closed-form Cauchy solution at the `(β, λ, k) = (1, 1, 1 / 5)` parameter set for all `t ≥ 0`
and `x ≥ 0` (the denominator `1 - (1 / 5) e^{-t}` is strictly positive for every `t ≥ 0`). -/
theorem cauchySol_fig1Rates_n1_exampleInitPhi {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    cauchySol fig1Rates_n1 exampleInitPhi t x =
      x * Real.exp t * Real.exp (-(x * Real.exp t)) +
        (1 / 5) * (1 - Real.exp (-t)) / (1 - (1 / 5) * Real.exp (-t)) ^ 2 *
          (Real.exp (-(x / 5)) -
            (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t))) := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hμ_pos : 0 < 1 - fig1Rates_n1.k * Real.exp (-(fig1Rates_n1.β * t)) := by
    simp only [fig1Rates_n1_k, fig1Rates_n1_β, one_mul]; linarith [Real.exp_pos (-t)]
  have h := cauchySol_exampleInitPhi_alpha_one fig1Rates_n1_α hμ_pos.ne' hx
  simp only [fig1Rates_n1_β, fig1Rates_n1_k, one_mul] at h
  rwa [show -(1 / 5 * x) = -(x / 5) by ring] at h

/-- Closed-form Cauchy solution at the `(β, λ, k) = (1, 2, 1 / 5)` parameter set for all `t ≥ 0`
and `x ≥ 0`. -/
theorem cauchySol_fig1Rates_n2_exampleInitPhi {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    let e := Real.exp (-t)
    let μ := 1 - (1 / 5 : ℝ) * e
    cauchySol fig1Rates_n2 exampleInitPhi t x =
      ((1 / 25 : ℝ) * (1 - e) ^ 2 * μ * x + (8 / 25 : ℝ) * e * (1 - e)) / μ ^ 3 *
          Real.exp (-(x / 5)) +
        ((16 / 25 : ℝ) * μ * x - (8 / 25 : ℝ) * e * (1 - e)) / μ ^ 3 *
          Real.exp (-(x * Real.exp t)) := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hμ_pos : 0 < 1 - fig1Rates_n2.k * Real.exp (-(fig1Rates_n2.β * t)) := by
    simp only [fig1Rates_n2_k, fig1Rates_n2_β, one_mul]; linarith [Real.exp_pos (-t)]
  have h := cauchySol_exampleInitPhi_alpha_two fig1Rates_n2_α hμ_pos.ne' hx
  dsimp only at h
  simp only [fig1Rates_n2_β, fig1Rates_n2_k, one_mul] at h
  rw [h, show -(1 / 5 * x) = -(x / 5) by ring]
  norm_num

/-- Vanishing of `cauchySol` at the boundary `x = 0` whenever the initial density satisfies
`φ 0 = 0`. -/
theorem cauchySol_zero_of_apply_zero (p : KFRates) {φ : ℝ → ℝ} (hφ : φ 0 = 0) (t : ℝ) :
    cauchySol p φ t 0 = 0 := by
  rw [cauchySol_def, cauchySolSing_def, cauchySolReg_def]; simp [hφ]

/-- Vanishing of the `α = 1` benchmark Cauchy solution at `x = 0` for all `t : ℝ`. -/
@[simp]
theorem cauchySol_fig1Rates_n1_exampleInitPhi_zero (t : ℝ) :
    cauchySol fig1Rates_n1 exampleInitPhi t 0 = 0 :=
  cauchySol_zero_of_apply_zero fig1Rates_n1 exampleInitPhi_zero t

/-- Vanishing of the `α = 2` benchmark Cauchy solution at `x = 0` for all `t : ℝ`. -/
@[simp]
theorem cauchySol_fig1Rates_n2_exampleInitPhi_zero (t : ℝ) :
    cauchySol fig1Rates_n2 exampleInitPhi t 0 = 0 :=
  cauchySol_zero_of_apply_zero fig1Rates_n2 exampleInitPhi_zero t

private lemma tendsto_x_mul_exp_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ x * Real.exp t) atTop atTop :=
  Real.tendsto_exp_atTop.const_mul_atTop hx

private lemma tendsto_exp_neg_x_mul_exp_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(x * Real.exp t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_x_mul_exp_atTop hx)

private lemma tendsto_x_mul_exp_mul_exp_neg_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ x * Real.exp t * Real.exp (-(x * Real.exp t))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_x_mul_exp_atTop hx)
  simpa [Function.comp_def, pow_one] using h1

/-- Pointwise convergence as `t → ∞` of the `n = 1` benchmark Cauchy solution to the stationary
exponential density `stationaryDensity fig1Rates_n1 x` for every `x > 0`. -/
theorem tendsto_cauchySol_fig1Rates_n1_exampleInitPhi {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ cauchySol fig1Rates_n1 exampleInitPhi t x)
      atTop (𝓝 (stationaryDensity fig1Rates_n1 x)) := by
  have hst : stationaryDensity fig1Rates_n1 x = (1 / 5 : ℝ) * Real.exp (-(x / 5)) := by
    rw [stationaryDensity_alpha_one fig1Rates_n1_α x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, fig1Rates_n1_k]
    ring_nf
  rw [hst]
  have hev : (fun t ↦ cauchySol fig1Rates_n1 exampleInitPhi t x) =ᶠ[atTop]
      fun t ↦ x * Real.exp t * Real.exp (-(x * Real.exp t)) +
        (1 / 5) * (1 - Real.exp (-t)) / (1 - (1 / 5) * Real.exp (-t)) ^ 2 *
          (Real.exp (-(x / 5)) -
            (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact cauchySol_fig1Rates_n1_exampleInitPhi ht hx.le
  refine Tendsto.congr' hev.symm ?_
  have he_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hcoef : Tendsto
      (fun t : ℝ ↦ (1 / 5 : ℝ) * (1 - Real.exp (-t)) / (1 - (1 / 5) * Real.exp (-t)) ^ 2)
      atTop (𝓝 (1 / 5 : ℝ)) := by
    have hnum : Tendsto (fun t : ℝ ↦ (1 / 5 : ℝ) * (1 - Real.exp (-t))) atTop (𝓝 (1 / 5)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub he_lim
      simpa using (tendsto_const_nhds (x := (1 / 5 : ℝ))).mul h1
    have hden : Tendsto (fun t : ℝ ↦ (1 - (1 / 5 : ℝ) * Real.exp (-t)) ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - (1 / 5 : ℝ) * Real.exp (-t)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 / 5 : ℝ))).mul he_lim)
      simpa using h1.pow 2
    have hdiv := hnum.div hden one_ne_zero
    simpa [Pi.div_def] using hdiv
  have htail : Tendsto
      (fun t : ℝ ↦ (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t)))
      atTop (𝓝 0) := by
    have hrew : (fun t : ℝ ↦ (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t))) =
        fun t ↦ (1 - x / 5) * Real.exp (-(x * Real.exp t)) +
          x * Real.exp t * Real.exp (-(x * Real.exp t)) := by
      ext t; ring
    rw [hrew]
    simpa using ((tendsto_const_nhds.mul (tendsto_exp_neg_x_mul_exp_atTop hx)).add
      (tendsto_x_mul_exp_mul_exp_neg_atTop hx))
  have hpar : Tendsto
      (fun t : ℝ ↦ Real.exp (-(x / 5)) -
        (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t)))
      atTop (𝓝 (Real.exp (-(x / 5)))) := by
    simpa using tendsto_const_nhds.sub htail
  have hreg_lim : Tendsto
      (fun t : ℝ ↦ (1 / 5 : ℝ) * (1 - Real.exp (-t)) / (1 - (1 / 5) * Real.exp (-t)) ^ 2 *
        (Real.exp (-(x / 5)) -
          (1 + x * (Real.exp t - 1 / 5)) * Real.exp (-(x * Real.exp t))))
      atTop (𝓝 ((1 / 5 : ℝ) * Real.exp (-(x / 5)))) := hcoef.mul hpar
  simpa using (tendsto_x_mul_exp_mul_exp_neg_atTop hx).add hreg_lim

/-- Pointwise convergence as `t → ∞` of the `n = 2` benchmark Cauchy solution to the stationary
Gamma density `stationaryDensity fig1Rates_n2 x` for every `x > 0`. -/
theorem tendsto_cauchySol_fig1Rates_n2_exampleInitPhi {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ cauchySol fig1Rates_n2 exampleInitPhi t x)
      atTop (𝓝 (stationaryDensity fig1Rates_n2 x)) := by
  have hst : stationaryDensity fig1Rates_n2 x = (1 / 25 : ℝ) * x * Real.exp (-(x / 5)) := by
    rw [stationaryDensity_alpha_two fig1Rates_n2_α x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, fig1Rates_n2_k]
    ring_nf
  rw [hst]
  have hev : (fun t ↦ cauchySol fig1Rates_n2 exampleInitPhi t x) =ᶠ[atTop]
      fun t ↦
        let e := Real.exp (-t)
        let μ := 1 - (1 / 5 : ℝ) * e
        ((1 / 25 : ℝ) * (1 - e) ^ 2 * μ * x + (8 / 25 : ℝ) * e * (1 - e)) / μ ^ 3 *
            Real.exp (-(x / 5)) +
          ((16 / 25 : ℝ) * μ * x - (8 / 25 : ℝ) * e * (1 - e)) / μ ^ 3 *
            Real.exp (-(x * Real.exp t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact cauchySol_fig1Rates_n2_exampleInitPhi ht hx.le
  refine Tendsto.congr' hev.symm ?_
  have he_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1e_lim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he_lim
  have hμ_lim : Tendsto (fun t : ℝ ↦ (1 : ℝ) - (1 / 5 : ℝ) * Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 / 5 : ℝ))).mul he_lim)
  have hμ3_lim : Tendsto (fun t : ℝ ↦ (1 - (1 / 5 : ℝ) * Real.exp (-t)) ^ 3) atTop (𝓝 1) := by
    simpa using hμ_lim.pow 3
  have hB : Tendsto (fun t : ℝ ↦ (8 / 25 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (8 / 25 : ℝ))).mul he_lim).mul h1e_lim
  have hc1_num : Tendsto
      (fun t : ℝ ↦ (1 / 25 : ℝ) * (1 - Real.exp (-t)) ^ 2 * (1 - (1 / 5) * Real.exp (-t)) * x +
        (8 / 25 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t)))
      atTop (𝓝 ((1 / 25 : ℝ) * x)) := by
    have hA : Tendsto
        (fun t : ℝ ↦ (1 / 25 : ℝ) * (1 - Real.exp (-t)) ^ 2 *
          (1 - (1 / 5) * Real.exp (-t)) * x)
        atTop (𝓝 ((1 / 25 : ℝ) * x)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ 2) atTop (𝓝 1) := by
        simpa using h1e_lim.pow 2
      simpa using (((tendsto_const_nhds (x := (1 / 25 : ℝ))).mul h1).mul hμ_lim).mul
        tendsto_const_nhds
    simpa using hA.add hB
  have hc1 : Tendsto
      (fun t : ℝ ↦
        ((1 / 25 : ℝ) * (1 - Real.exp (-t)) ^ 2 * (1 - (1 / 5) * Real.exp (-t)) * x +
          (8 / 25 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t))) /
        (1 - (1 / 5 : ℝ) * Real.exp (-t)) ^ 3 * Real.exp (-(x / 5)))
      atTop (𝓝 ((1 / 25 : ℝ) * x * Real.exp (-(x / 5)))) := by
    have hdiv := hc1_num.div hμ3_lim one_ne_zero
    have hmul := hdiv.mul (tendsto_const_nhds (x := Real.exp (-(x / 5))))
    simpa [Pi.div_def] using hmul
  have hc2_num : Tendsto
      (fun t : ℝ ↦ (16 / 25 : ℝ) * (1 - (1 / 5 : ℝ) * Real.exp (-t)) * x -
        (8 / 25 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t)))
      atTop (𝓝 ((16 / 25 : ℝ) * x)) := by
    have hA : Tendsto (fun t : ℝ ↦ (16 / 25 : ℝ) * (1 - (1 / 5 : ℝ) * Real.exp (-t)) * x)
        atTop (𝓝 ((16 / 25 : ℝ) * x)) := by
      simpa using ((tendsto_const_nhds (x := (16 / 25 : ℝ))).mul hμ_lim).mul tendsto_const_nhds
    simpa using hA.sub hB
  have hc2 : Tendsto
      (fun t : ℝ ↦
        ((16 / 25 : ℝ) * (1 - (1 / 5 : ℝ) * Real.exp (-t)) * x -
          (8 / 25 : ℝ) * Real.exp (-t) * (1 - Real.exp (-t))) /
        (1 - (1 / 5 : ℝ) * Real.exp (-t)) ^ 3 * Real.exp (-(x * Real.exp t)))
      atTop (𝓝 0) := by
    have hdiv := hc2_num.div hμ3_lim one_ne_zero
    have hmul := hdiv.mul (tendsto_exp_neg_x_mul_exp_atTop hx)
    simpa [Pi.div_def] using hmul
  simpa using hc1.add hc2

/-! ### Section 4.1: Mixture-of-exponentials jump kernels -/

/-- Equal-weight finite mixture of exponential jump densities
`p(x) = (1 / j) ∑_{i = 1}^j k_i e^{-k_i x}` on `[0, ∞)` (and `0` on `(-∞, 0)`). -/
def expMixtureJump (j : ℕ) (ks : Fin j → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (1 / (j : ℝ)) * ∑ i : Fin j, ks i * Real.exp (-(ks i * x)) else 0

theorem expMixtureJump_def (j : ℕ) (ks : Fin j → ℝ) (x : ℝ) :
    expMixtureJump j ks x =
      if 0 ≤ x then (1 / (j : ℝ)) * ∑ i : Fin j, ks i * Real.exp (-(ks i * x)) else 0 := by
  rw [expMixtureJump]

/-- Pointwise nonnegativity of `expMixtureJump j ks` when all jump rates `ks i` are positive. -/
theorem expMixtureJump_nonneg {j : ℕ} {ks : Fin j → ℝ} (hks : ∀ i, 0 < ks i) (x : ℝ) :
    0 ≤ expMixtureJump j ks x := by
  rw [expMixtureJump_def]
  split_ifs with hx
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hks i).le (Real.exp_pos _).le)
  · exact le_rfl

/-- Unit normalization of the mixture jump density `expMixtureJump j ks` over `(0, ∞)` for `j > 0`
and `ks i > 0`. -/
theorem integral_expMixtureJump_eq_one {j : ℕ} (hj : 0 < j) {ks : Fin j → ℝ}
    (hks : ∀ i, 0 < ks i) :
    ∫ x in Ioi (0 : ℝ), expMixtureJump j ks x = 1 := by
  have hcongr : EqOn (expMixtureJump j ks)
      (fun x ↦ (1 / (j : ℝ)) * ∑ i : Fin j, ks i * Real.exp (-ks i * x)) (Ioi 0) := by
    intro x hx; dsimp only
    rw [expMixtureJump_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [neg_mul])
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin j)),
      IntegrableOn (fun x : ℝ ↦ ks i * Real.exp (-ks i * x)) (Ioi 0) :=
    fun i _ ↦ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hks i)) 0).const_mul (ks i)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_finsetSum Finset.univ hint_term]
  have hterm_eq : ∀ i : Fin j, ∫ x in Ioi (0 : ℝ), ks i * Real.exp (-ks i * x) = 1 := by
    intro i
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hks i)) 0,
      mul_zero, Real.exp_zero]
    have hki : ks i ≠ 0 := (hks i).ne'
    field_simp [hki]
  simp only [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact one_div_mul_cancel (Nat.cast_pos.mpr hj).ne'

/-- Explicit rational one-sided Laplace transform of `expMixtureJump j ks`: for `w > -ks i`,
`ℒ{expMixtureJump j ks}(w) = (1 / j) ∑_i ks_i / (w + ks_i)`. -/
theorem laplaceTransform_expMixtureJump (j : ℕ) {ks : Fin j → ℝ} {w : ℝ}
    (hw : ∀ i, -ks i < w) :
    laplaceTransform (expMixtureJump j ks) w =
      (1 / (j : ℝ)) * ∑ i : Fin j, ks i / (w + ks i) := by
  rw [laplaceTransform_def]
  have hcongr : EqOn (fun x ↦ Real.exp (-(w * x)) • expMixtureJump j ks x)
      (fun x ↦ (1 / (j : ℝ)) * ∑ i : Fin j, ks i * Real.exp (-(w + ks i) * x)) (Ioi 0) := by
    intro x hx; dsimp only [smul_eq_mul]
    rw [expMixtureJump_def, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, ← mul_assoc,
      mul_comm (Real.exp (-(w * x))), mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hexp : Real.exp (-(w * x)) * Real.exp (-(ks i * x)) = Real.exp (-(w + ks i) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ks i * hexp
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin j)),
      IntegrableOn (fun x : ℝ ↦ ks i * Real.exp (-(w + ks i) * x)) (Ioi 0) :=
    fun i _ ↦ (integrableOn_exp_mul_Ioi (by linarith [hw i]) 0).const_mul (ks i)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_finsetSum Finset.univ hint_term]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hpos : w + ks i ≠ 0 := by linarith [hw i]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [hw i]) 0, mul_zero, Real.exp_zero]
  field_simp [hpos]

/-- Rational clearing-denominators identity for `laplaceTransform (expMixtureJump j ks) w`:
multiplying by the characteristic polynomial `∏ i : Fin j, (w + ks i)` yields
`(1 / j) ∑ i, ks i * ∏ l ∈ Finset.univ.erase i, (w + ks l)`. -/
theorem laplaceTransform_expMixtureJump_div_prod {j : ℕ} {ks : Fin j → ℝ} {w : ℝ}
    (hw : ∀ i, -ks i < w) :
    laplaceTransform (expMixtureJump j ks) w * ∏ i : Fin j, (w + ks i) =
      (1 / (j : ℝ)) * ∑ i : Fin j, ks i * ∏ l ∈ Finset.univ.erase i, (w + ks l) := by
  rw [laplaceTransform_expMixtureJump j hw, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : w + ks i ≠ 0 := by linarith [hw i]
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ w + ks l) (Finset.mem_univ i),
    div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Constant-coefficient linear differential operator `∏_{c ∈ cs} (d / dx + c)` generated by
iterating first-order factors `f ↦ (x ↦ deriv f x + c * f x)`. -/
def constCoeffDiffOp : List ℝ → (ℝ → ℝ) → (ℝ → ℝ)
  | [], f => f
  | c :: cs, f => fun x ↦ deriv (constCoeffDiffOp cs f) x + c * constCoeffDiffOp cs f x

/-- Base case of `constCoeffDiffOp` on the empty list of decay rates. -/
@[simp]
theorem constCoeffDiffOp_nil (f : ℝ → ℝ) : constCoeffDiffOp [] f = f := by
  rw [constCoeffDiffOp]

/-- Inductive step of `constCoeffDiffOp`: prepending `c` applies `d / dx + c`. -/
@[simp]
theorem constCoeffDiffOp_cons (c : ℝ) (cs : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    constCoeffDiffOp (c :: cs) f x =
      deriv (constCoeffDiffOp cs f) x + c * constCoeffDiffOp cs f x := by
  rw [constCoeffDiffOp]

private lemma constCoeffDiffOp_cons_fun (c : ℝ) (cs : List ℝ) (f : ℝ → ℝ) :
    constCoeffDiffOp (c :: cs) f =
      fun x ↦ deriv (constCoeffDiffOp cs f) x + c * constCoeffDiffOp cs f x := by
  ext x; exact constCoeffDiffOp_cons c cs f x

private lemma contDiff_constCoeffDiffOp (cs : List ℝ) :
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (constCoeffDiffOp cs f) := by
  induction cs with
  | nil => intro f hf; rw [constCoeffDiffOp_nil]; exact hf
  | cons c cs ih =>
    intro f hf
    have hcs : ContDiff ℝ ∞ (constCoeffDiffOp cs f) := ih hf
    have hd : ContDiff ℝ ∞ (deriv (constCoeffDiffOp cs f)) :=
      (contDiff_infty_iff_deriv.mp hcs).2
    rw [constCoeffDiffOp_cons_fun]
    exact hd.add (contDiff_const.mul hcs)

/-- Additivity of `constCoeffDiffOp cs` on smooth (`ContDiff ℝ ∞`) functions. -/
theorem constCoeffDiffOp_add (cs : List ℝ) :
    ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      constCoeffDiffOp cs (fun x ↦ f x + g x) =
        fun x ↦ constCoeffDiffOp cs f x + constCoeffDiffOp cs g x := by
  induction cs with
  | nil => intro f g _ _; simp [constCoeffDiffOp_nil]
  | cons c cs ih =>
    intro f g hf hg
    have hcs_f : ContDiff ℝ ∞ (constCoeffDiffOp cs f) := contDiff_constCoeffDiffOp cs hf
    have hcs_g : ContDiff ℝ ∞ (constCoeffDiffOp cs g) := contDiff_constCoeffDiffOp cs hg
    have hd_f : Differentiable ℝ (constCoeffDiffOp cs f) :=
      (contDiff_infty_iff_deriv.mp hcs_f).1
    have hd_g : Differentiable ℝ (constCoeffDiffOp cs g) :=
      (contDiff_infty_iff_deriv.mp hcs_g).1
    ext x
    rw [constCoeffDiffOp_cons, ih hf hg,
      show (fun z ↦ constCoeffDiffOp cs f z + constCoeffDiffOp cs g z) =
        constCoeffDiffOp cs f + constCoeffDiffOp cs g by rfl,
      deriv_add (hd_f x) (hd_g x)]
    simp [constCoeffDiffOp_cons]
    ring

/-- Scalar homogeneity of `constCoeffDiffOp cs` on smooth (`ContDiff ℝ ∞`) functions. -/
theorem constCoeffDiffOp_smul (cs : List ℝ) (a : ℝ) :
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      constCoeffDiffOp cs (fun x ↦ a * f x) = fun x ↦ a * constCoeffDiffOp cs f x := by
  induction cs with
  | nil => intro f _; simp [constCoeffDiffOp_nil]
  | cons c cs ih =>
    intro f hf
    have hcs_f : ContDiff ℝ ∞ (constCoeffDiffOp cs f) := contDiff_constCoeffDiffOp cs hf
    have hd_f : Differentiable ℝ (constCoeffDiffOp cs f) :=
      (contDiff_infty_iff_deriv.mp hcs_f).1
    ext x
    rw [constCoeffDiffOp_cons, ih hf, deriv_const_mul a (hd_f x)]
    simp [constCoeffDiffOp_cons]
    ring

private lemma constCoeffDiffOp_congr_open (cs : List ℝ) {U : Set ℝ} (hU : IsOpen U) :
    ∀ {f g : ℝ → ℝ}, EqOn f g U → EqOn (constCoeffDiffOp cs f) (constCoeffDiffOp cs g) U := by
  induction cs with
  | nil => intro f g hfg; simpa [constCoeffDiffOp_nil] using hfg
  | cons c cs ih =>
    intro f g hfg x hx
    have hcs : EqOn (constCoeffDiffOp cs f) (constCoeffDiffOp cs g) U := ih hfg
    have hev : constCoeffDiffOp cs f =ᶠ[𝓝 x] constCoeffDiffOp cs g := by
      filter_upwards [hU.mem_nhds hx] with y hy using hcs hy
    simp only [constCoeffDiffOp_cons, hev.deriv_eq, hcs hx]

private lemma constCoeffDiffOp_exp_neg_head (c : ℝ) (cs : List ℝ) (a : ℝ) :
    constCoeffDiffOp (c :: cs) (fun x ↦ a * Real.exp (-(c * x))) = fun _ ↦ 0 := by
  induction cs with
  | nil =>
    ext x
    have hd : HasDerivAt (fun z : ℝ ↦ a * Real.exp (-(c * z)))
        (a * (-c * Real.exp (-(c * x)))) x :=
      (hasDerivAt_exp_neg_mul c x).const_mul a
    simp only [constCoeffDiffOp_cons, constCoeffDiffOp_nil, hd.deriv]
    ring
  | cons c' cs' ih =>
    have hcomm : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
        constCoeffDiffOp (c :: c' :: cs') f =
          fun x ↦ deriv (constCoeffDiffOp (c :: cs') f) x +
            c' * constCoeffDiffOp (c :: cs') f x := by
      intro f hf
      have hcs : ContDiff ℝ ∞ (constCoeffDiffOp cs' f) := contDiff_constCoeffDiffOp cs' hf
      have hd0 : Differentiable ℝ (constCoeffDiffOp cs' f) :=
        (contDiff_infty_iff_deriv.mp hcs).1
      have hd1 : Differentiable ℝ (deriv (constCoeffDiffOp cs' f)) :=
        (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hcs).2).1
      ext x
      have hadd : deriv (constCoeffDiffOp (c' :: cs') f) x =
          deriv (deriv (constCoeffDiffOp cs' f)) x +
            c' * deriv (constCoeffDiffOp cs' f) x := by
        rw [constCoeffDiffOp_cons_fun]
        change deriv (deriv (constCoeffDiffOp cs' f) +
          fun z ↦ c' * constCoeffDiffOp cs' f z) x = _
        rw [deriv_add (hd1 x) ((hd0 x).const_mul c'), deriv_const_mul c' (hd0 x)]
      have hadd' : deriv (constCoeffDiffOp (c :: cs') f) x =
          deriv (deriv (constCoeffDiffOp cs' f)) x +
            c * deriv (constCoeffDiffOp cs' f) x := by
        rw [constCoeffDiffOp_cons_fun]
        change deriv (deriv (constCoeffDiffOp cs' f) +
          fun z ↦ c * constCoeffDiffOp cs' f z) x = _
        rw [deriv_add (hd1 x) ((hd0 x).const_mul c), deriv_const_mul c (hd0 x)]
      simp only [constCoeffDiffOp_cons]
      rw [hadd, hadd']
      ring
    have hf_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ a * Real.exp (-(c * x))) := by fun_prop
    rw [hcomm hf_cd, ih]
    ext x
    simp

private lemma constCoeffDiffOp_exp_neg_of_mem (cs : List ℝ) {c : ℝ} (hc : c ∈ cs) (a : ℝ) :
    constCoeffDiffOp cs (fun x ↦ a * Real.exp (-(c * x))) = fun _ ↦ 0 := by
  induction cs with
  | nil => simp at hc
  | cons c' cs' ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact constCoeffDiffOp_exp_neg_head c cs' a
    · ext x
      simp only [constCoeffDiffOp_cons, ih hc', deriv_const', mul_zero, add_zero]

private lemma constCoeffDiffOp_finset_sum {ι : Type*} (s : Finset ι) (cs : List ℝ)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    constCoeffDiffOp cs (fun x ↦ ∑ i ∈ s, F i x) =
      fun x ↦ ∑ i ∈ s, constCoeffDiffOp cs (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.sum_empty]
    clear hF
    induction cs with
    | nil => simp [constCoeffDiffOp_nil]
    | cons c cs ih =>
      have hfun : constCoeffDiffOp cs (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        clear ih
        induction cs with
        | nil => simp [constCoeffDiffOp_nil]
        | cons d ds ihd =>
          ext y
          simp only [constCoeffDiffOp_cons, ihd, deriv_const', mul_zero, add_zero]
      simp only [constCoeffDiffOp_cons, hfun, deriv_const', mul_zero, add_zero]
  | insert a s ha ih =>
    have ha_cd : ContDiff ℝ ∞ (F a) := hF a (Finset.mem_insert_self a s)
    have hs_cd : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, F i x) := by
      refine ContDiff.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, F i x) =
        fun x ↦ F a x + ∑ i ∈ s, F i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum, constCoeffDiffOp_add cs ha_cd hs_cd,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
    ext x
    rw [Finset.sum_insert ha]

/-- Annihilation of the mixture jump kernel `expMixtureJump j ks` on `(0, ∞)` by the
constant-coefficient linear differential operator `constCoeffDiffOp (List.ofFn ks)` of order
`j`. -/
theorem constCoeffDiffOp_expMixtureJump_eq_zero {j : ℕ} (ks : Fin j → ℝ) {x : ℝ} (hx : 0 < x) :
    constCoeffDiffOp (List.ofFn ks) (expMixtureJump j ks) x = 0 := by
  let g : ℝ → ℝ := fun y ↦ (1 / (j : ℝ)) * ∑ i : Fin j, ks i * Real.exp (-(ks i * y))
  have hEq : EqOn (expMixtureJump j ks) g (Ioi 0) := by
    intro y hy
    rw [expMixtureJump_def, ite_eq_left_iff.mpr fun h ↦ absurd hy.le h]
  have hcongr := constCoeffDiffOp_congr_open (List.ofFn ks) isOpen_Ioi hEq hx
  rw [hcongr]
  have hterm_cd : ∀ i ∈ (Finset.univ : Finset (Fin j)),
      ContDiff ℝ ∞ (fun y : ℝ ↦ ks i * Real.exp (-(ks i * y))) := fun i _ ↦ by fun_prop
  have hsum_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ ∑ i : Fin j, ks i * Real.exp (-(ks i * y))) :=
    ContDiff.sum hterm_cd
  have hsmul := constCoeffDiffOp_smul (List.ofFn ks) (1 / (j : ℝ)) hsum_cd
  have hadd := constCoeffDiffOp_finset_sum Finset.univ (List.ofFn ks)
    (fun i y ↦ ks i * Real.exp (-(ks i * y))) hterm_cd
  dsimp only [g]
  rw [hsmul, hadd]
  have hzero : ∀ i : Fin j,
      constCoeffDiffOp (List.ofFn ks) (fun y ↦ ks i * Real.exp (-(ks i * y))) = fun _ ↦ 0 :=
    fun i ↦ constCoeffDiffOp_exp_neg_of_mem (List.ofFn ks) (List.mem_ofFn.mpr ⟨i, rfl⟩) (ks i)
  simp [hzero]

/-! ### Section 4.2: Second-order hyperbolic PDE reduction and characteristics -/

/-- Equivalence of `expConvTransform k P t x = ∫_0^x P(t, x - z) e^{-k z} dz` and
`expJumpIntegral k (P t) x = ∫_0^x P(t, z) e^{-k(x - z)} dz` via `z ↦ x - z`. -/
theorem expConvTransform_eq_expJumpIntegral (k : ℝ) (P : ℝ → ℝ → ℝ) (t x : ℝ) :
    expConvTransform k P t x = expJumpIntegral k (P t) x := by
  rw [expConvTransform_def, expJumpIntegral_def]
  rcases le_or_gt x 0 with hx | hx
  · simp [Ioc_eq_empty (not_lt.mpr hx)]
  · rw [← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_of_le hx.le]
    let g : ℝ → ℝ := fun z ↦ P t z * Real.exp (-(k * (x - z)))
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x) g x
    rw [sub_self, sub_zero] at hcomp
    exact (intervalIntegral.integral_congr fun z _ ↦ by dsimp [g]; rw [sub_sub_cancel]).trans hcomp

/-- First-order resolvent identity for `expJumpIntegral`: if `f` is continuous on `[0, ∞)` and
`x > 0`, then `expJumpIntegral k f` is differentiable at `x` with derivative
`f x - k * expJumpIntegral k f x` (so `∂_x Y + k Y = f`). -/
theorem hasDerivAt_expJumpIntegral (k : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (expJumpIntegral k f) (f x - k * expJumpIntegral k f x) x := by
  let gExt : ℝ → ℝ := fun z ↦ f (max 0 z) * Real.exp (k * z)
  have hgExt_cont : Continuous gExt :=
    (hf.comp_continuous (by fun_prop) fun z ↦ le_max_left 0 z).mul (by fun_prop)
  let G : ℝ → ℝ := fun u ↦ Real.exp (-(k * u)) * ∫ z in (0 : ℝ)..u, gExt z
  have hG_eq : G =ᶠ[𝓝 x] expJumpIntegral k f := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
    dsimp only [G, gExt]
    rw [expJumpIntegral_def, ← intervalIntegral.integral_of_le hu.le,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le hu.le] at hz
    rw [max_eq_right hz.1]
    have hexp : Real.exp (-(k * u)) * Real.exp (k * z) = Real.exp (-(k * (u - z))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination f z * hexp
  have hd_G : HasDerivAt G (f x - k * expJumpIntegral k f x) x := by
    have hprod := (hasDerivAt_exp_neg_mul k x).mul
      (hgExt_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    convert hprod using 1
    have hGx : G x = expJumpIntegral k f x := hG_eq.eq_of_nhds
    have hgExt_x : gExt x = f x * Real.exp (k * x) := by dsimp [gExt]; rw [max_eq_right hx.le]
    rw [← hGx, hgExt_x]; dsimp only [G]
    have hexp_cancel : Real.exp (-(k * x)) * Real.exp (k * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -f x * hexp_cancel
  exact hd_G.congr_of_eventuallyEq hG_eq.symm

/-- Exact second-order hyperbolic PDE satisfied by `Y = expConvTransform p.k P` for any `C^2`
classical solution `P` of the Kolmogorov–Feller equation on `(0, ∞) × [0, ∞)` (with the negative
zero-order term `- p.k * p.β * Y t x`). -/
theorem hyperbolic_pde_of_solvesKF {p : KFRates} {P : ℝ → ℝ → ℝ} (hP : solvesKF p P)
    (hP_smooth : ContDiffOn ℝ 2 (Function.uncurry P) (Ioi 0 ×ˢ Ici 0)) {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) :
    let Y := expConvTransform p.k P
    deriv (fun s ↦ deriv (Y s) x) t - p.β * x * deriv (deriv (Y t)) x +
      p.k * deriv (fun s ↦ Y s x) t +
      (p.rate - p.β * (p.k * x + 1)) * deriv (Y t) x -
      p.k * p.β * Y t x = 0 := by
  intro Y
  have hY_eq : ∀ s u, Y s u = expJumpIntegral p.k (P s) u :=
    fun s u ↦ expConvTransform_eq_expJumpIntegral p.k P s u
  have hP_cont : ∀ s > 0, ContinuousOn (P s) (Ici 0) := fun s hs ↦
    hP_smooth.continuousOn.comp
      (by fun_prop : Continuous fun u : ℝ ↦ (s, u)).continuousOn fun _ hu ↦ ⟨hs, hu⟩
  have hY_hasDeriv_x : ∀ s > 0, ∀ u > 0, HasDerivAt (Y s) (P s u - p.k * Y s u) u := by
    intro s hs u hu
    have hd := hasDerivAt_expJumpIntegral p.k (hP_cont s hs) hu
    have heq : Y s = expJumpIntegral p.k (P s) := funext (hY_eq s)
    rwa [← hY_eq s u, ← heq] at hd
  have hY_deriv_x : ∀ s > 0, ∀ u > 0, deriv (Y s) u = P s u - p.k * Y s u :=
    fun s hs u hu ↦ (hY_hasDeriv_x s hs u hu).deriv
  have hPt_diff : DifferentiableAt ℝ (P t) x := by
    have hsub : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
      prod_mono Subset.rfl Ioi_subset_Ici_self
    have hcd : ContDiffAt ℝ 2 (Function.uncurry P) (t, x) :=
      (hP_smooth.mono hsub).contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ht, hx⟩)
    exact (hcd.comp x (by fun_prop : ContDiffAt ℝ 2 (fun u : ℝ ↦ (t, u)) x)).differentiableAt
      (by norm_num)
  have hY_xx : deriv (deriv (Y t)) x = deriv (P t) x - p.k * deriv (Y t) x := by
    have hev : deriv (Y t) =ᶠ[𝓝 x] fun u ↦ P t u - p.k * Y t u := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu using hY_deriv_x t ht u hu
    have hd := hPt_diff.hasDerivAt.sub
      ((hY_hasDeriv_x t ht x hx).differentiableAt.hasDerivAt.const_mul p.k)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hflux_x : deriv (fun u ↦ p.β * u * P t u) x = p.β * P t x + p.β * x * deriv (P t) x := by
    have hd_lin : HasDerivAt (fun u : ℝ ↦ p.β * u) p.β x := by
      simpa using (hasDerivAt_id x).const_mul p.β
    exact (hd_lin.mul hPt_diff.hasDerivAt).deriv
  have hYt_diff : DifferentiableAt ℝ (fun s ↦ Y s x) t := by
    let F : ℝ → ℝ → ℝ := fun s z ↦ P s z * Real.exp (-(p.k * (x - z)))
    have hF_cd : ContDiffOn ℝ 1 F.uncurry (Ioi (0 : ℝ) ×ˢ uIcc (0 : ℝ) x) := by
      have hsub : Ioi (0 : ℝ) ×ˢ uIcc (0 : ℝ) x ⊆ Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
        rw [uIcc_of_le hx.le]; exact prod_mono Subset.rfl Icc_subset_Ici_self
      exact ((hP_smooth.of_le (by norm_num)).mono hsub).mul
        (by fun_prop : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp (-(p.k * (x - q.2))))).contDiffOn
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (isOpen_Ioi.mem_nhds ht) hF_cd
    have hfun : (fun s ↦ Y s x) = fun s ↦ ∫ z in (0 : ℝ)..x, F s z :=
      funext fun s ↦ by rw [hY_eq s x, expJumpIntegral_def, intervalIntegral.integral_of_le hx.le]
    rw [hfun]; exact hfderiv.differentiableAt
  have hY_tx : deriv (fun s ↦ deriv (Y s) x) t =
      deriv (fun s ↦ P s x) t - p.k * deriv (fun s ↦ Y s x) t := by
    have hev : (fun s ↦ deriv (Y s) x) =ᶠ[𝓝 t] fun s ↦ P s x - p.k * Y s x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using hY_deriv_x s hs x hx
    have hd := (hP.diff_time t ht x hx).hasDerivAt.sub (hYt_diff.hasDerivAt.const_mul p.k)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hkf := hP.eq_kf t ht x hx
  rw [kfOperator_def, ← hY_eq t x, hflux_x] at hkf
  have hPtx : P t x = deriv (Y t) x + p.k * Y t x := by linarith [hY_deriv_x t ht x hx]
  rw [hY_tx, hY_xx, hkf, hPtx]; ring

private lemma stationaryDensity_jump_integrand_eqOn {p : KFRates} (hα : p.α = 1) (x : ℝ) :
    EqOn (fun z : ℝ ↦ stationaryDensity p z * Real.exp (-(p.k * (x - z))))
      (fun _ ↦ p.k * Real.exp (-(p.k * x))) (Ioc 0 x) := by
  intro z hz; dsimp only
  rw [stationaryDensity_alpha_one hα z, ite_eq_left_iff.mpr fun h ↦ absurd hz.1.le h]
  have hexp : Real.exp (-(p.k * z)) * Real.exp (-(p.k * (x - z))) = Real.exp (-(p.k * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination p.k * hexp

private lemma expJumpIntegral_stationaryDensity_alpha_one {p : KFRates} (hα : p.α = 1) {x : ℝ}
    (hx : 0 < x) :
    expJumpIntegral p.k (stationaryDensity p) x = p.k * x * Real.exp (-(p.k * x)) := by
  rw [expJumpIntegral_def,
    setIntegral_congr_fun measurableSet_Ioc (stationaryDensity_jump_integrand_eqOn hα x),
    setIntegral_const, Real.volume_real_Ioc_of_le hx.le, sub_zero, smul_eq_mul]
  ring

/-- Time-independent stationary density `P(t, x) = stationaryDensity p x` solves `solvesKF p`
classically when `α = 1`. -/
theorem solvesKF_stationaryDensity_alpha_one {p : KFRates} (hα : p.α = 1) :
    solvesKF p (fun _ x ↦ stationaryDensity p x) where
  diff_time _ _ _ _ := differentiableAt_const _
  diff_flux := by
    intro _ _ x hx
    have hev : (fun u : ℝ ↦ p.β * u * stationaryDensity p u) =ᶠ[𝓝 x]
        fun u ↦ p.β * u * (p.k * Real.exp (-(p.k * u))) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      rw [stationaryDensity_alpha_one hα u, ite_eq_left_iff.mpr fun h ↦ absurd hu.le h]
    exact (by fun_prop : DifferentiableAt ℝ (fun u ↦ p.β * u * (p.k * Real.exp (-(p.k * u)))) x)
      |>.congr_of_eventuallyEq hev
  integrable_jump := fun _ _ x _ ↦
    (integrableOn_const isCompact_Icc.measure_ne_top |>.mono_set Ioc_subset_Icc_self)
      |>.congr_fun (stationaryDensity_jump_integrand_eqOn hα x).symm measurableSet_Ioc
  boundary_zero := by
    intro _ _
    have hcont : Continuous (fun x : ℝ ↦ x * (p.k * Real.exp (-(p.k * x)))) := by fun_prop
    have htend : Tendsto (fun x : ℝ ↦ x * (p.k * Real.exp (-(p.k * x)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [stationaryDensity_alpha_one hα x, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
  eq_kf := by
    intro _ _ x hx
    rw [deriv_const, kfOperator_def]
    have hev_flux : (fun u : ℝ ↦ p.β * u * stationaryDensity p u) =ᶠ[𝓝 x]
        fun u ↦ p.β * p.k * u * Real.exp (-(p.k * u)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u hu
      rw [stationaryDensity_alpha_one hα u, ite_eq_left_iff.mpr fun h ↦ absurd hu.le h]; ring
    have hd_flux : HasDerivAt (fun u : ℝ ↦ p.β * p.k * u * Real.exp (-(p.k * u)))
        (p.β * p.k * (1 - p.k * x) * Real.exp (-(p.k * x))) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ p.β * p.k * u) (p.β * p.k) x := by
        simpa using (hasDerivAt_id x).const_mul (p.β * p.k)
      convert h1.mul (hasDerivAt_exp_neg_mul p.k x) using 1; ring
    have hrate : p.rate = p.β := by have h := p.α_mul_β; rw [hα, one_mul] at h; exact h.symm
    have hPx : stationaryDensity p x = p.k * Real.exp (-(p.k * x)) := by
      rw [stationaryDensity_alpha_one hα x, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    rw [(hd_flux.congr_of_eventuallyEq hev_flux).deriv,
      expJumpIntegral_stationaryDensity_alpha_one hα hx, hPx, hrate]; ring

/-- Counterexample to the `+ k β Y` sign in the second-order hyperbolic equation: for the unit
parameter set `(β, λ, k) = (1, 1, 1)`, the smooth stationary solution `P(t, x) = e^{-x}` satisfies
`solvesKF p P` and has transform `Y(t, x) = x e^{-x}` on `x > 0`, yet the expression with
`+ k β Y` evaluates at `(t, x) = (1, 1)` to `2 e^{-1} ≠ 0`. -/
theorem paper_hyperbolic_plus_sign_counterexample :
    ∃ p : KFRates, p.β = 1 ∧ p.rate = 1 ∧ p.k = 1 ∧
      let P : ℝ → ℝ → ℝ := fun _ x ↦ stationaryDensity p x
      let Y : ℝ → ℝ → ℝ := expConvTransform p.k P
      solvesKF p P ∧
        ContDiffOn ℝ 2 (Function.uncurry P) (Ioi 0 ×ˢ Ici 0) ∧
        (∀ t : ℝ, ∀ x > 0, Y t x = x * Real.exp (-x)) ∧
        deriv (fun s ↦ deriv (Y s) 1) 1 - p.β * 1 * deriv (deriv (Y 1)) 1 +
          p.k * deriv (fun s ↦ Y s 1) 1 +
          (p.rate - p.β * (p.k * 1 + 1)) * deriv (Y 1) 1 +
          p.k * p.β * Y 1 1 = 2 * Real.exp (-1) ∧
        deriv (fun s ↦ deriv (Y s) 1) 1 - p.β * 1 * deriv (deriv (Y 1)) 1 +
          p.k * deriv (fun s ↦ Y s 1) 1 +
          (p.rate - p.β * (p.k * 1 + 1)) * deriv (Y 1) 1 +
          p.k * p.β * Y 1 1 ≠ 0 := by
  let p : KFRates :=
    { β := 1, rate := 1, k := 1, β_pos := one_pos, rate_pos := one_pos, k_pos := one_pos }
  have hα : p.α = 1 := by simp [KFRates.α_def, p]
  refine ⟨p, rfl, rfl, rfl, ?_⟩
  dsimp only
  let P : ℝ → ℝ → ℝ := fun _ x ↦ stationaryDensity p x
  let Y : ℝ → ℝ → ℝ := expConvTransform p.k P
  have hsol : solvesKF p P := solvesKF_stationaryDensity_alpha_one hα
  have hsmooth : ContDiffOn ℝ 2 (Function.uncurry P) (Ioi 0 ×ˢ Ici 0) := by
    refine (by fun_prop : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.exp (-q.2))).contDiffOn.congr ?_
    intro q hq; have hq2 : 0 ≤ q.2 := hq.2; dsimp only [Function.uncurry, P]
    rw [stationaryDensity_alpha_one hα q.2, ite_eq_left_iff.mpr fun h ↦ absurd hq2 h]; simp [p]
  have hY_val : ∀ t : ℝ, ∀ x > 0, Y t x = x * Real.exp (-x) := fun _ x hx ↦ by
    dsimp only [Y, P]
    rw [expConvTransform_eq_expJumpIntegral, expJumpIntegral_stationaryDensity_alpha_one hα hx]
    simp [p]
  have hpde := hyperbolic_pde_of_solvesKF hsol hsmooth one_pos one_pos
  have hY11 : Y 1 1 = Real.exp (-1) := by rw [hY_val 1 1 one_pos, one_mul]
  have hplus_eq : deriv (fun s ↦ deriv (Y s) 1) 1 - p.β * 1 * deriv (deriv (Y 1)) 1 +
      p.k * deriv (fun s ↦ Y s 1) 1 + (p.rate - p.β * (p.k * 1 + 1)) * deriv (Y 1) 1 +
      p.k * p.β * Y 1 1 = 2 * Real.exp (-1) := by
    have hk1 : p.k = 1 := rfl
    have hb1 : p.β = 1 := rfl
    rw [hk1, hb1] at hpde ⊢
    linarith [hpde, hY11]
  exact ⟨hsol, hsmooth, hY_val, hplus_eq, hplus_eq ▸ by positivity⟩

/-- Principal symbol `σ(x; τ, ξ) = τ ξ - β x ξ^2` of the second-order hyperbolic operator
`∂_{tx} - β x ∂_{xx}`. -/
def hyperbolicPrincipalSymbol (p : KFRates) (x τ ξ : ℝ) : ℝ :=
  τ * ξ - p.β * x * ξ ^ 2

theorem hyperbolicPrincipalSymbol_def (p : KFRates) (x τ ξ : ℝ) :
    hyperbolicPrincipalSymbol p x τ ξ = τ * ξ - p.β * x * ξ ^ 2 := by rw [hyperbolicPrincipalSymbol]

/-- Factorization of the principal symbol into the two distinct characteristic directions `ξ = 0`
(`t = const`) and `τ = β x ξ` (`dx / dt = -β x`). -/
theorem hyperbolicPrincipalSymbol_eq_zero_iff (p : KFRates) (x τ ξ : ℝ) :
    hyperbolicPrincipalSymbol p x τ ξ = 0 ↔ ξ = 0 ∨ τ = p.β * x * ξ := by
  rw [hyperbolicPrincipalSymbol_def, show τ * ξ - p.β * x * ξ ^ 2 = ξ * (τ - p.β * x * ξ) by ring,
    mul_eq_zero, sub_eq_zero]

/-- Principal-symbol discriminant `a_{tx}^2 - 4 a_{tt} a_{xx} = 1^2 - 4 · 0 · (-β x)` of
`∂_{tx} Y - β x ∂_{xx} Y + ⋯ = 0`. -/
def hyperbolicDiscriminant (p : KFRates) (x : ℝ) : ℝ :=
  (1 : ℝ) ^ 2 - 4 * (0 : ℝ) * (-p.β * x)

@[simp]
theorem hyperbolicDiscriminant_eq_one (p : KFRates) (x : ℝ) :
    hyperbolicDiscriminant p x = 1 := by rw [hyperbolicDiscriminant]; ring

/-- Strict hyperbolicity: the discriminant of the second-order PDE is strictly positive (`= 1 > 0`)
everywhere. -/
theorem hyperbolicDiscriminant_pos (p : KFRates) (x : ℝ) :
    0 < hyperbolicDiscriminant p x := by rw [hyperbolicDiscriminant_eq_one]; exact one_pos

/-- Characteristic trajectory `x(t) = x₀ e^{-β t}` of the drift / hyperbolic operator starting at
`x₀`. -/
def charCurve (p : KFRates) (x₀ t : ℝ) : ℝ :=
  x₀ * Real.exp (-(p.β * t))

theorem charCurve_def (p : KFRates) (x₀ t : ℝ) :
    charCurve p x₀ t = x₀ * Real.exp (-(p.β * t)) := by rw [charCurve]

@[simp]
lemma charCurve_zero (p : KFRates) (x₀ : ℝ) : charCurve p x₀ 0 = x₀ := by simp [charCurve_def]

/-- Characteristic ODE `dx / dt = -β x(t)` satisfied by `charCurve p x₀`. -/
theorem hasDerivAt_charCurve (p : KFRates) (x₀ t : ℝ) :
    HasDerivAt (charCurve p x₀) (-(p.β * charCurve p x₀ t)) t := by
  have hmul := (hasDerivAt_exp_neg_mul p.β t).const_mul x₀
  have hfun : (fun s : ℝ ↦ x₀ * Real.exp (-(p.β * s))) = charCurve p x₀ :=
    funext fun s ↦ (charCurve_def p x₀ s).symm
  rw [hfun] at hmul
  convert hmul using 1; rw [charCurve_def]; ring

/-- Invariance of the characteristic coordinate `shiftedCoord` along `charCurve p x₀`:
`x(t) - x₀ e^{-β t} = 0` for all `t : ℝ`. -/
theorem shiftedCoord_charCurve (p : KFRates) (x₀ t : ℝ) :
    shiftedCoord p.β t (charCurve p x₀ t) x₀ = 0 := by
  rw [shiftedCoord_apply, charCurve_def, sub_self]

/-- Propagation of initial values (and any initial discontinuity) along characteristics in the
singular Cauchy component: for `x₀ ≥ 0`,
`cauchySolSing p φ t (charCurve p x₀ t) = e^{(1 - α) β t} φ(x₀)`. -/
theorem cauchySolSing_charCurve (p : KFRates) (φ : ℝ → ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (t : ℝ) :
    cauchySolSing p φ t (charCurve p x₀ t) = Real.exp ((1 - p.α) * p.β * t) * φ x₀ := by
  have hc_nonneg : 0 ≤ charCurve p x₀ t := by
    rw [charCurve_def]; exact mul_nonneg hx₀ (Real.exp_pos _).le
  have hx_cancel : x₀ * Real.exp (-(p.β * t)) * Real.exp (p.β * t) = x₀ := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [cauchySolSing_def, ite_eq_left_iff.mpr fun h ↦ absurd hc_nonneg h, charCurve_def, hx_cancel]

end Papers.arxiv_2305_16010
