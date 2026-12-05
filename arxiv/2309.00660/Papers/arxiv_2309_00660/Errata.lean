module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_00660.PlanarGeometry
public import Papers.arxiv_2309_00660.SpreadingKernel
public import Papers.arxiv_2309_00660.SpottingKernel
public import Papers.arxiv_2309_00660.MemoryOperators
public import Papers.arxiv_2309_00660.GlobalMemorylessExistence
public import Papers.arxiv_2309_00660.GlobalMemorylessUniqueness
public import Papers.arxiv_2309_00660.BenchmarkWitness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Formal Discrepancy Witnesses and Counterexamples (`arXiv:2309.00660v1`)

Formalization in Lean 4 (under standard Lean axioms) of six concrete statement and proof-step
discrepancy witnesses on genuine domain carriers for Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`), accompanying `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2309_00660.printedAngularCondition`,
  `Papers.arxiv_2309_00660.printedAngularFactorLiteral`,
  `Papers.arxiv_2309_00660.printedAngularFactorLiteral_table1_discrepancy`: under the benchmark
  wind direction $\bar\varphi = \pi$, the literal condition $-\pi/2 < \varphi < \pi/2$ vanishes
  along the leeward wind axis while exceeding $1$ in the upwind direction.
- `Papers.arxiv_2309_00660.table1_spottingKernelPrinted_unbounded`: under the benchmark
  coefficients, the linear-transverse ignition profile exceeds $1$ at $(-1, 1)$ and diverges to
  $+\infty$ along the leeward curve $(-r, r^3)$ as $r \to +\infty$.
- `Papers.arxiv_2309_00660.windEffectModulusPrinted`,
  `Papers.arxiv_2309_00660.windEffectModulusPrinted_ne_windEffectModulus`: comparison between
  $\beta / \beta_{\mathrm{op}}^{-E}$ and $(\beta / \beta_{\mathrm{op}})^{-E}$ at positive fuel
  parameters, including non-unit evaluation at $\beta = \beta_{\mathrm{op}}$.
- `Papers.arxiv_2309_00660.exists_admissible_pair_violating_outer_abs_bound`: two admissible
  pairs in $S$ on the 2D planar wildland `planarWildlandMeasure 1` with normalized initial
  probability $\int_\Sigma (\psi^G_0 + \psi^F_0)\,d\mu = 1$ and $\eta \equiv 1$ on $[0, 1]$ whose
  unweighted integral difference vanishes while
  $|\widetilde{\psi}^F_2(1, \mathbf{x}) - \widetilde{\psi}^F_1(1, \mathbf{x})| > 0$.
- `Papers.arxiv_2309_00660.exists_antitone_nonneg_tendsto_not_deriv_tendsto_zero`: a
  differentiable nonincreasing positive function on $\mathbb{R}$ with a finite nonnegative limit
  at $+\infty$ whose derivative does not converge to $0$.
- `Papers.arxiv_2309_00660.exists_memorylessGlobalSol_not_tendsto_zero_of_integrable_alpha`:
  under all standing assumptions of `MemorylessGlobalAssumptions` on `planarWildlandMeasure 1`
  with `table1PlanarKernel`, normalized initial probability $\int_\Sigma (f + g)\,d\mu = 1$, and
  strictly positive integrable burning rate $\alpha(t, \mathbf{x}) = \frac{1}{4}\exp(-\max(t, 0))$,
  the unique global solution $\psi^F(t, \mathbf{x})$ converges to a strictly positive limit rather
  than $0$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex` (`arXiv:2309.00660v1`): Section 3, line 491, lines
  510–511, line 522; Appendix, lines 1306–1309, lines 1345–1346, and lines
  1352–1354.

## Formalization Notes

See `README.md#formalization-notes` for context on each item in `arXiv:2309.00660v1`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval RealInnerProductSpace

namespace Papers.arxiv_2309_00660

/-! ### 1. Angular Domain Condition in the Firebrand Spotting Kernel -/

/-- Literal angular condition $-\frac{\pi}{2} < \varphi < \frac{\pi}{2}$ written without
subtracting the wind direction $\bar\varphi$. -/
def printedAngularCondition (φ : ℝ) : Prop := -(Real.pi / 2) < φ ∧ φ < Real.pi / 2

/-- Definitional unfolding of `printedAngularCondition`. -/
theorem printedAngularCondition_def (φ : ℝ) :
    printedAngularCondition φ = (-(Real.pi / 2) < φ ∧ φ < Real.pi / 2) := by rfl

@[simp, grind =]
theorem printedAngularCondition_iff (φ : ℝ) :
    printedAngularCondition φ ↔ -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 := by rfl

/-- Literal angular wind factor gated by $-\frac{\pi}{2} < \varphi < \frac{\pi}{2}$ rather than
$-\frac{\pi}{2} < \varphi - \bar\varphi < \frac{\pi}{2}$. -/
noncomputable def printedAngularFactorLiteral (φ φBar : ℝ) : ℝ :=
  if -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 then Real.exp (-1 / Real.cos (φ - φBar)) else 0

/-- Definitional unfolding of `printedAngularFactorLiteral`. -/
theorem printedAngularFactorLiteral_def (φ φBar : ℝ) :
    printedAngularFactorLiteral φ φBar =
      if -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 then
        Real.exp (-1 / Real.cos (φ - φBar))
      else 0 := by rfl

/-- Under the benchmark wind angle $\bar\varphi = \pi$ (wind pointing along the negative
$x$-axis), at any distance $r > 0$ from the origin, `printedAngularFactorLiteral` vanishes in the
leeward direction $(-r, 0)$ (where `firebrandAngularFactor` equals $\exp(-1)$) and equals
$\exp(1) > 1$ in the upwind direction $(r, 0)$ (where `firebrandAngularFactor` vanishes). -/
theorem printedAngularFactorLiteral_table1_discrepancy {r : ℝ} (hr : 0 < r) :
    let xLee : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, 0]
    let xUp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    printedAngularFactorLiteral (displacementAngle xLee 0) table1KernelCoefficients.φBar = 0 ∧
      firebrandAngularFactor (displacementAngle xLee 0) table1KernelCoefficients.φBar =
        Real.exp (-1) ∧
      printedAngularFactorLiteral (displacementAngle xUp 0) table1KernelCoefficients.φBar =
        Real.exp 1 ∧
      1 < printedAngularFactorLiteral (displacementAngle xUp 0) table1KernelCoefficients.φBar ∧
      firebrandAngularFactor (displacementAngle xUp 0) table1KernelCoefficients.φBar = 0 := by
  intro xLee xUp
  have hLee : displacementAngle xLee 0 = Real.pi := by
    rw [displacementAngle_def, sub_zero]; exact planarAngle_neg_xaxis hr
  have hUp : displacementAngle xUp 0 = 0 := by
    rw [displacementAngle_def, sub_zero, planarAngle_def]
    exact Complex.arg_ofReal_of_nonneg hr.le
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : printedAngularFactorLiteral (displacementAngle xLee 0)
      table1KernelCoefficients.φBar = 0 := by
    rw [hLee, table1KernelCoefficients_φBar, printedAngularFactorLiteral_def]
    split_ifs with h
    · linarith [h.2]
    · rfl
  have h3 : printedAngularFactorLiteral (displacementAngle xUp 0)
      table1KernelCoefficients.φBar = Real.exp 1 := by
    rw [hUp, table1KernelCoefficients_φBar, printedAngularFactorLiteral_def]
    split_ifs with h
    · simp
    · exact absurd ⟨by linarith, by linarith⟩ h
  refine ⟨h1, by rw [hLee, table1KernelCoefficients_φBar, firebrandAngularFactor_self], h3,
    by rw [h3]; exact Real.one_lt_exp_iff.mpr one_pos, ?_⟩
  rw [hUp, table1KernelCoefficients_φBar]
  exact firebrandAngularFactor_of_cos_nonpos (by simp)

/-! ### 2. Unboundedness of the Linear-Transverse Spotting Kernel on $\mathbb{R}^2$ -/

private lemma cos_displacementAngle_cubic_curve {r : ℝ} (hr : 0 < r) :
    Real.cos (displacementAngle (WithLp.toLp 2 ![-r, r ^ 3]) 0 - Real.pi) =
      r / ‖(WithLp.toLp 2 ![-r, r ^ 3] : EuclideanSpace ℝ (Fin 2))‖ := by
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, r ^ 3]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hu0 : u 0 = 0 := by simp [h0]
    linarith [show u 0 = -r from rfl]
  rw [displacementAngle_def, sub_zero, Real.cos_sub, Real.cos_pi, Real.sin_pi, mul_zero, add_zero,
    cos_planarAngle hu_ne, show u 0 = -r from rfl]
  ring

/-- Under `table1KernelCoefficients`, the linear-transverse ignition factor exceeds $1$ at
$(-1, 1)$, and `table1KernelCoefficients.spottingKernelPrinted` is unbounded above on the leeward
half-plane, diverging to $+\infty$ along the leeward curve $r \mapsto (-r, r^3)$ as
$r \to +\infty$. -/
theorem table1_spottingKernelPrinted_unbounded :
    1 < firebrandIgnitionPrinted table1KernelCoefficients.σ1 table1KernelCoefficients.σ2
        table1KernelCoefficients.windUnitVector table1KernelCoefficients.windOrthogonalUnit
        (WithLp.toLp 2 ![-1, 1]) 0 ∧
      Tendsto (fun r : ℝ ↦
        table1KernelCoefficients.spottingKernelPrinted (WithLp.toLp 2 ![-r, r ^ 3]) 0)
        atTop atTop := by
  have hvw : ∀ a b : ℝ, ⟪(WithLp.toLp 2 ![-a, b] : EuclideanSpace ℝ (Fin 2)) - 0,
      table1KernelCoefficients.windUnitVector⟫ = a := fun a b ↦ by
    rw [sub_zero, SpreadingKernelCoefficients.windUnitVector_def, table1KernelCoefficients_φBar,
      planarUnitVector_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hnw : ∀ a b : ℝ, ⟪(WithLp.toLp 2 ![-a, b] : EuclideanSpace ℝ (Fin 2)) - 0,
      table1KernelCoefficients.windOrthogonalUnit⟫ = -b := fun a b ↦ by
    rw [sub_zero, SpreadingKernelCoefficients.windOrthogonalUnit_def,
      table1KernelCoefficients_φBar, planarOrthogonalUnit_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  refine ⟨by rw [firebrandIgnitionPrinted_def, hvw 1 1, hnw 1 1, table1KernelCoefficients_σ1,
      table1KernelCoefficients_σ2, Real.one_lt_exp_iff]; norm_num, ?_⟩
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 10 (max B 0 + 1), fun r hr ↦ ?_⟩
  have hr10 : 10 ≤ r := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := by linarith
  have hrB : max B 0 + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := by linarith
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-r, r ^ 3]
  have hρ_def : fireDistance x 0 = ‖x‖ := by rw [fireDistance_def, sub_zero]
  have hnorm_sq : ‖x‖ ^ 2 = r ^ 2 + r ^ 6 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, x]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hρ_ge_r3 : r ^ 3 ≤ ‖x‖ := by nlinarith [norm_nonneg x, pow_pos hr_pos 3]
  have hρ_le_2r3 : ‖x‖ ≤ 2 * r ^ 3 := by
    have hr2_le : r ^ 2 ≤ r ^ 6 := by simpa using pow_le_pow_right₀ hr1 (by decide : 2 ≤ 6)
    nlinarith [norm_nonneg x, pow_pos hr_pos 3]
  have hρ_ge1 : 1 ≤ fireDistance x 0 := by
    rw [hρ_def]; nlinarith [pow_le_pow_left₀ zero_le_one hr1 3]
  have hρ_pos : 0 < fireDistance x 0 := zero_lt_one.trans_le hρ_ge1
  have hcos_eq :
      Real.cos (displacementAngle x 0 - table1KernelCoefficients.φBar) = r / ‖x‖ := by
    rw [table1KernelCoefficients_φBar]; exact cos_displacementAngle_cubic_curve hr_pos
  have hcos_pos : 0 < Real.cos (displacementAngle x 0 - table1KernelCoefficients.φBar) := by
    rw [hcos_eq]; exact div_pos hr_pos (hρ_def ▸ hρ_pos)
  rw [SpreadingKernelCoefficients.spottingKernelPrinted_def, spottingKernelPrinted_def,
    firebrandLandingRadial_of_pos _ _ _ hρ_pos, firebrandAngularFactor_of_cos_pos hcos_pos,
    firebrandIgnitionPrinted_def, hvw r (r ^ 3), hnw r (r ^ 3), hcos_eq,
    table1KernelCoefficients_cw2, table1KernelCoefficients_ρ0, table1KernelCoefficients_μ,
    table1KernelCoefficients_σw2, table1KernelCoefficients_σ1, table1KernelCoefficients_σ2]
  have h1_over_ρ : 1 / fireDistance x 0 = Real.exp (-Real.log (fireDistance x 0)) := by
    rw [Real.exp_neg, Real.exp_log hρ_pos, one_div]
  have hlog_ρ_le : Real.log (fireDistance x 0) ≤ 2 * r ^ 3 := by
    linarith [Real.log_le_sub_one_of_pos hρ_pos, hρ_def]
  have hdiv_ge1 : 1 ≤ fireDistance x 0 / (2.38e-4 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hlog_div_nn : 0 ≤ Real.log (fireDistance x 0 / (2.38e-4 : ℝ)) := Real.log_nonneg hdiv_ge1
  have hlog_div_le : Real.log (fireDistance x 0 / (2.38e-4 : ℝ)) ≤ 100 * r := by
    have hd_pos : 0 < fireDistance x 0 / (2.38e-4 : ℝ) := zero_lt_one.trans_le hdiv_ge1
    have hrpow := Real.log_le_rpow_div hd_pos.le (show (0 : ℝ) < 1 / 3 by norm_num)
    have hd_le : fireDistance x 0 / (2.38e-4 : ℝ) ≤ (100 / 3 * r) ^ 3 := by
      rw [hρ_def, div_le_iff₀ (by norm_num)]; nlinarith [pow_pos hr_pos 3]
    have hrpow_le : (fireDistance x 0 / (2.38e-4 : ℝ)) ^ (1 / 3 : ℝ) ≤ 100 / 3 * r := by
      calc (fireDistance x 0 / (2.38e-4 : ℝ)) ^ (1 / 3 : ℝ)
          ≤ ((100 / 3 * r) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hd_pos.le hd_le (by positivity)
        _ = ((100 / 3 * r) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by norm_cast
        _ = 100 / 3 * r := by rw [← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hcos_inv : -2 * r ^ 2 ≤ -1 / (r / ‖x‖) := by
    have hnorm_ne : ‖x‖ ≠ 0 := (hρ_def ▸ hρ_pos).ne'
    have hdiv_eq : -1 / (r / ‖x‖) = -(‖x‖ / r) := by field_simp [hr_pos.ne', hnorm_ne]
    rw [hdiv_eq]
    have hle : ‖x‖ / r ≤ 2 * r ^ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    linarith
  have hlog_sq_le : (Real.log (fireDistance x 0 / 2.38e-4) - 25) ^ 2 ≤ 10000 * r ^ 2 + 625 := by
    nlinarith
  have hprod_eq :
      (1000 : ℝ) * (1 / fireDistance x 0 *
          Real.exp (-(Real.log (fireDistance x 0 / 2.38e-4) - 25) ^ 2 / (2 * 5 ^ 2))) *
        Real.exp (-1 / (r / ‖x‖)) *
        Real.exp (-(r ^ 2 / (2 * 0.391 ^ 2) + -(r ^ 3) / (2 * (4.86e-2) ^ 2))) =
      1000 * Real.exp (-Real.log (fireDistance x 0) +
        (-(Real.log (fireDistance x 0 / 2.38e-4) - 25) ^ 2 / 50) + (-1 / (r / ‖x‖)) +
        (-(r ^ 2 / (2 * 0.391 ^ 2) + -(r ^ 3) / (2 * (4.86e-2) ^ 2)))) := by
    rw [h1_over_ρ]; simp only [Real.exp_add]; ring_nf
  rw [hprod_eq]
  have hexp_ge : r ≤ -Real.log (fireDistance x 0) +
      (-(Real.log (fireDistance x 0 / 2.38e-4) - 25) ^ 2 / 50) + (-1 / (r / ‖x‖)) +
      (-(r ^ 2 / (2 * 0.391 ^ 2) + -(r ^ 3) / (2 * (4.86e-2) ^ 2))) := by
    have hq1 : r ^ 2 / (2 * 0.391 ^ 2) ≤ 4 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show (1 / (2 * 0.391 ^ 2) : ℝ) ≤ 4 by norm_num)
        (sq_nonneg r)
      linarith [show r ^ 2 / (2 * 0.391 ^ 2) = r ^ 2 * (1 / (2 * 0.391 ^ 2)) by ring]
    have hq2 : 100 * r ^ 3 ≤ r ^ 3 / (2 * (4.86e-2) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ 1 / (2 * (4.86e-2) ^ 2) by norm_num)
        (pow_nonneg hr_pos.le 3)
      linarith [show r ^ 3 / (2 * (4.86e-2) ^ 2) = r ^ 3 * (1 / (2 * (4.86e-2) ^ 2)) by ring]
    have hneg_div : -(r ^ 3) / (2 * (4.86e-2) ^ 2) = -(r ^ 3 / (2 * (4.86e-2) ^ 2)) := neg_div _ _
    have h10r2 : 10 * r ^ 2 ≤ r ^ 3 := by nlinarith
    have hr1_r2 : r ≤ r ^ 2 := by nlinarith
    have h1_r2 : 1 ≤ r ^ 2 := by nlinarith
    linarith
  have hexp_mono := Real.exp_le_exp.mpr hexp_ge
  have hB_le : B ≤ r := le_trans (le_max_left B 0) (by linarith)
  nlinarith [Real.add_one_le_exp r, Real.exp_pos r]

/-! ### 3. Rothermel Wind-Effect Packing-Ratio Exponent Placement -/

/-- Literal wind-effect formula $C (3.281\,\nu)^B (\beta / \beta_{\mathrm{op}}^{-E})$ with $-E$
inside the parentheses on $\beta_{\mathrm{op}}$. -/
noncomputable def windEffectModulusPrinted (C B E ν β βop : ℝ) : ℝ :=
  C * (3.281 * ν) ^ B * (β / βop ^ (-E))

/-- Definitional unfolding of `windEffectModulusPrinted`. -/
theorem windEffectModulusPrinted_def (C B E ν β βop : ℝ) :
    windEffectModulusPrinted C B E ν β βop = C * (3.281 * ν) ^ B * (β / βop ^ (-E)) := by rfl

/-- At positive fuel-bed parameters $(C, B, E, \nu, \beta, \beta_{\mathrm{op}}) =
(1, 1, 1, 1, 2, 1)$, `windEffectModulusPrinted` disagrees with `windEffectModulus`, and at equal
packing ratios $\beta = \beta_{\mathrm{op}} = 2$ ($E = 1$) the factor
$\beta / \beta_{\mathrm{op}}^{-E}$ evaluates to $4$ whereas
$(\beta / \beta_{\mathrm{op}})^{-E} = 1$. -/
theorem windEffectModulusPrinted_ne_windEffectModulus :
    windEffectModulusPrinted 1 1 1 1 2 1 ≠ windEffectModulus 1 1 1 1 2 1 ∧
      windEffectModulusPrinted 1 0 1 1 2 2 = 4 ∧
      windEffectModulus 1 0 1 1 2 2 = 1 := by
  refine ⟨by rw [windEffectModulusPrinted_def, windEffectModulus_def]; norm_num,
    by rw [windEffectModulusPrinted_def]; norm_num, by rw [windEffectModulus_def]; norm_num⟩

/-! ### 4. Outer-Modulus Intermediate Step in the Memory Contraction Display -/

/-- On the two-dimensional planar wildland `planarWildlandMeasure 1` (`Fin 2 → ℝ`), with
probability-normalized initial sub-probability densities
$\psi^F_0 = \psi^G_0 = \mathrm{planarUniformSubprob}\,1$ satisfying
$\int_\Sigma (\psi^G_0 + \psi^F_0)\,d\mu = 1$, capacity $M = \psi^F_0 + \psi^G_0$, constant
bounded positive kernel $W \equiv \frac{1}{4}$, and exponential survival $\pi(s) = e^{-s}$, there
exist two globally admissible pairs $(\psi^F_1, \psi^G_1), (\psi^F_2, \psi^G_2) \in S$ with
$\eta \equiv 1$ on $[0, 1]$ whose signed unweighted integral difference vanishes at every point
$\mathbf{x}$ while $|\widetilde{\psi}^F_2(1, \mathbf{x}) - \widetilde{\psi}^F_1(1, \mathbf{x})|
> 0$. -/
theorem exists_admissible_pair_violating_outer_abs_bound :
    let μ : Measure (Fin 2 → ℝ) := planarWildlandMeasure 1
    let W : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun _ _ _ ↦ 1 / 4
    let pi : ℝ → ℝ := fun s ↦ Real.exp (-s)
    let psiF0 : (Fin 2 → ℝ) → ℝ := planarUniformSubprob 1
    let psiG0 : (Fin 2 → ℝ) → ℝ := planarUniformSubprob 1
    let M : (Fin 2 → ℝ) → ℝ := fun x ↦ psiF0 x + psiG0 x
    (∫ x, (psiG0 x + psiF0 x) ∂μ = 1) ∧
    ∃ psiF₁ psiG₁ psiF₂ psiG₂ : ℝ → (Fin 2 → ℝ) → ℝ,
      IsMemoryAdmissible M psiF0 psiG0 psiF₁ psiG₁ ∧
      IsMemoryAdmissible M psiF0 psiG0 psiF₂ psiG₂ ∧
      (∀ tau ∈ Icc (0 : ℝ) 1, ∀ x,
        memoryCutoffIndicator μ psiG₁ W psiF₁ tau x = 1 ∧
          memoryCutoffIndicator μ psiG₂ W psiF₂ tau x = 1) ∧
      (∀ x,
        |∫ tau in (0 : ℝ)..1,
            ∫ y, W tau x y * (psiG₂ tau x * psiF₂ tau y - psiG₁ tau x * psiF₁ tau y) ∂μ| = 0 ∧
        0 < |memoryOperatorTF μ W pi psiF₂ psiG₂ 1 x -
            memoryOperatorTF μ W pi psiF₁ psiG₁ 1 x|) := by
  intro μ W pi psiF0 psiG0 M
  refine ⟨integral_planarUniformSubprob_add_self zero_lt_one, ?_⟩
  set A : ℝ := μ.real Set.univ
  have hA_pos : 0 < A := planarWildlandMeasure_real_univ_pos zero_lt_one
  set c : ℝ := 1 / (2 * A)
  have hc_pos : 0 < c := by positivity
  have hAc : A * c = 1 / 2 := by dsimp [c]; field_simp [hA_pos.ne']
  have hf0_eq : ∀ x, psiF0 x = c := fun x ↦ planarUniformSubprob_def 1 x
  have hg0_eq : ∀ x, psiG0 x = c := fun x ↦ planarUniformSubprob_def 1 x
  have hM_eq : ∀ x, M x = 2 * c := fun x ↦ by dsimp [M]; rw [hf0_eq, hg0_eq]; ring
  let δ : ℝ → ℝ := fun t ↦ if t ≤ 1 then t - (3 / 2 : ℝ) * t ^ 2 else -(1 / 2 : ℝ)
  let psiF₁ : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ c
  let psiG₁ : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ c
  let psiF₂ : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ c * (1 + δ t)
  let psiG₂ : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ c
  have hδ_cont : Continuous δ :=
    Continuous.if_le (continuous_id.sub (continuous_const.mul (continuous_pow 2)))
      continuous_const continuous_id continuous_const (fun t ht ↦ by subst ht; norm_num)
  have hδ_zero : δ 0 = 0 := by simp [δ]
  have hδ_bounds : ∀ t ≥ 0, -(1 / 2 : ℝ) ≤ δ t ∧ δ t ≤ 1 / 6 := fun t ht ↦ by
    dsimp only [δ]; split_ifs with hle
    · exact ⟨by nlinarith, by linarith [sq_nonneg (t - 1 / 3)]⟩
    · norm_num
  have hAdm₁ : IsMemoryAdmissible M psiF0 psiG0 psiF₁ psiG₁ :=
    ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ _ ↦ measurable_const,
      fun _ _ ↦ measurable_const, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ x ↦ ⟨hc_pos.le, by rw [hM_eq x]; dsimp [psiF₁]; linarith⟩,
      fun _ _ x ↦ ⟨hc_pos.le, by rw [hM_eq x]; dsimp [psiG₁]; linarith⟩,
      fun x ↦ (hf0_eq x).symm, fun x ↦ (hg0_eq x).symm,
      fun x ↦ by rw [hM_eq x]; dsimp [psiF₁, psiG₁]; ring⟩
  have hAdm₂ : IsMemoryAdmissible M psiF0 psiG0 psiF₂ psiG₂ := by
    refine ⟨fun _ ↦ (continuous_const.mul (continuous_const.add hδ_cont)).continuousOn,
      fun _ ↦ continuousOn_const, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
      fun _ _ _ _ _ _ ↦ le_rfl, fun t ht x ↦ ?_,
      fun _ _ x ↦ ⟨hc_pos.le, by rw [hM_eq x]; dsimp [psiG₂]; linarith⟩,
      fun x ↦ by dsimp [psiF₂]; rw [hδ_zero, add_zero, mul_one, hf0_eq x],
      fun x ↦ (hg0_eq x).symm,
      fun x ↦ by dsimp [psiF₂, psiG₂]; rw [hδ_zero, hM_eq x]; ring⟩
    obtain ⟨hl, hu⟩ := hδ_bounds t ht
    exact ⟨by dsimp [psiF₂]; nlinarith, by rw [hM_eq x]; dsimp [psiF₂]; nlinarith⟩
  have hflux₁ : ∀ s x, fireSpreadingFlux μ psiG₁ W psiF₁ s x = (1 / 8) * c := fun s x ↦ by
    rw [fireSpreadingFlux_def]; dsimp [psiG₁, W, psiF₁]
    rw [integral_const, smul_eq_mul]
    change A * (c * (1 / 4) * c) = (1 / 8) * c
    linear_combination (1 / 4) * c * hAc
  have hflux₂ : ∀ s x,
      fireSpreadingFlux μ psiG₂ W psiF₂ s x = (1 / 8) * c * (1 + δ s) := fun s x ↦ by
    rw [fireSpreadingFlux_def]; dsimp [psiG₂, W, psiF₂]
    rw [integral_const, smul_eq_mul]
    change A * (c * (1 / 4) * (c * (1 + δ s))) = (1 / 8) * c * (1 + δ s)
    linear_combination (1 / 4) * c * (1 + δ s) * hAc
  have hM_le : ∀ y, M y ≤ 2 * c := fun y ↦ (hM_eq y).le
  have hshort : (2 * c) * (μ univ).toReal * (1 / 4) * 1 < 1 := by
    have htoReal : (μ univ).toReal = A := rfl
    rw [htoReal]; nlinarith [hAc]
  have hW_b : ∀ x, ∀ s ≥ 0, ∀ y, 0 ≤ W s x y ∧ W s x y ≤ 1 / 4 :=
    fun _ _ _ _ ↦ ⟨by norm_num [W], le_rfl⟩
  have hi₁ : ∀ x, ∀ s ≥ 0, IntervalIntegrable
      (fun u ↦ fireSpreadingFlux μ psiG₁ W psiF₁ u x) volume 0 s := fun x s _ ↦ by
    simp_rw [hflux₁ _ x]; exact intervalIntegrable_const
  have hi₂ : ∀ x, ∀ s ≥ 0, IntervalIntegrable
      (fun u ↦ fireSpreadingFlux μ psiG₂ W psiF₂ u x) volume 0 s := fun x s _ ↦ by
    simp_rw [hflux₂ _ x]
    exact (continuous_const.mul (continuous_const.add hδ_cont)).intervalIntegrable 0 s
  have heta : ∀ tau ∈ Icc (0 : ℝ) 1, ∀ x,
      memoryCutoffIndicator μ psiG₁ W psiF₁ tau x = 1 ∧
        memoryCutoffIndicator μ psiG₂ W psiF₂ tau x = 1 := fun tau htau x ↦ by
    have hm₁ := memoryCutoffIndicator_mul_psiG_eq hAdm₁ hM_le (hW_b x) (hi₁ x) hshort htau
    have hm₂ := memoryCutoffIndicator_mul_psiG_eq hAdm₂ hM_le (hW_b x) (hi₂ x) hshort htau
    dsimp [psiG₁, psiG₂] at hm₁ hm₂
    exact ⟨mul_left_cancel₀ hc_pos.ne' (hm₁.trans (mul_one c).symm),
      mul_left_cancel₀ hc_pos.ne' (hm₂.trans (mul_one c).symm)⟩
  refine ⟨psiF₁, psiG₁, psiF₂, psiG₂, hAdm₁, hAdm₂, heta, fun x ↦ ⟨?_, ?_⟩⟩
  · have hcongr : EqOn
        (fun tau ↦ ∫ y, W tau x y * (psiG₂ tau x * psiF₂ tau y - psiG₁ tau x * psiF₁ tau y) ∂μ)
        (fun tau ↦ ((1 / 8) * c) * (tau - (3 / 2) * tau ^ 2)) (uIcc 0 1) := fun tau htau ↦ by
      rw [uIcc_of_le zero_le_one] at htau
      dsimp [W, psiG₁, psiG₂, psiF₁, psiF₂, δ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd htau.2 h), integral_const, smul_eq_mul]
      change A * ((1 / 4) * (c * (c * (1 + (tau - 3 / 2 * tau ^ 2))) - c * c)) =
        (1 / 8) * c * (tau - 3 / 2 * tau ^ 2)
      linear_combination (1 / 4) * c * (tau - 3 / 2 * tau ^ 2) * hAc
    rw [intervalIntegral.integral_congr hcongr]
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ ((1 / 16) * c) * s ^ 2 - ((1 / 16) * c) * s ^ 3)
        (((1 / 8) * c) * (t - (3 / 2) * t ^ 2)) t := fun t _ ↦ by
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / 16) * c)).sub
        ((hasDerivAt_pow 3 t).const_mul ((1 / 16) * c)) using 1; ring
    have hint_poly : IntervalIntegrable
        (fun s : ℝ ↦ ((1 / 8) * c) * (s - (3 / 2) * s ^ 2)) volume 0 1 :=
      (continuous_const.mul (continuous_id.sub
        (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_poly]
    have hzero : ((1 / 16) * c) * 1 ^ 2 - ((1 / 16) * c) * 1 ^ 3 -
        (((1 / 16) * c) * 0 ^ 2 - ((1 / 16) * c) * 0 ^ 3) = 0 := by ring
    rw [hzero, abs_zero]
  · have hpi_cont : Continuous pi := Real.continuous_exp.comp continuous_neg
    have hTF₁ := (memoryOperatorT_eq_uncut_of_short_time hAdm₁ hM_le (hW_b x) (hi₁ x)
      hpi_cont hshort.le ⟨zero_le_one, le_rfl⟩).2.2.1
    have hTF₂ := (memoryOperatorT_eq_uncut_of_short_time hAdm₂ hM_le (hW_b x) (hi₂ x)
      hpi_cont hshort.le ⟨zero_le_one, le_rfl⟩).2.2.1
    rw [hTF₁, hTF₂, show psiF₂ 0 x = psiF₁ 0 x by simp [psiF₂, psiF₁, hδ_zero],
      add_sub_add_left_eq_sub, memorySurvivingIgnited_def, memorySurvivingIgnited_def]
    have hint₁ : IntervalIntegrable
        (fun tau ↦ fireSpreadingFlux μ psiG₁ W psiF₁ tau x * pi (1 - tau)) volume 0 1 := by
      simp_rw [hflux₁ _ x]
      exact (continuous_const.mul
        (hpi_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    have hint₂ : IntervalIntegrable
        (fun tau ↦ fireSpreadingFlux μ psiG₂ W psiF₂ tau x * pi (1 - tau)) volume 0 1 := by
      simp_rw [hflux₂ _ x]
      exact ((continuous_const.mul (continuous_const.add hδ_cont)).mul
        (hpi_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hint₂ hint₁]
    have hcongr2 : EqOn
        (fun tau ↦ fireSpreadingFlux μ psiG₂ W psiF₂ tau x * pi (1 - tau) -
          fireSpreadingFlux μ psiG₁ W psiF₁ tau x * pi (1 - tau))
        (fun tau ↦ ((1 / 8) * c) * (tau - (3 / 2) * tau ^ 2) * Real.exp (tau - 1))
        (uIcc 0 1) := fun tau htau ↦ by
      rw [uIcc_of_le zero_le_one] at htau; dsimp only; rw [hflux₁ _ x, hflux₂ _ x]; dsimp [pi, δ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd htau.2 h),
        show Real.exp (-(1 - tau)) = Real.exp (tau - 1) by ring_nf]; ring
    rw [intervalIntegral.integral_congr hcongr2]
    let F : ℝ → ℝ := fun s ↦ ((1 / 2) * c) * (-1 + s - (3 / 8 : ℝ) * s ^ 2) * Real.exp (s - 1)
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F
        (((1 / 8) * c) * (t - (3 / 2) * t ^ 2) * Real.exp (t - 1)) t := fun t _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ ((1 / 2) * c) * (-1 + s - (3 / 8 : ℝ) * s ^ 2))
          (((1 / 2) * c) * (1 - (3 / 4 : ℝ) * t)) t := by
        convert (((hasDerivAt_const t (-1 : ℝ)).add (hasDerivAt_id' t)).sub
          ((hasDerivAt_pow 2 t).const_mul (3 / 8 : ℝ))).const_mul ((1 / 2) * c) using 1; ring
      convert hp.mul (((hasDerivAt_id' t).sub_const 1).exp) using 1; ring
    have hint_F : IntervalIntegrable
        (fun s : ℝ ↦ ((1 / 8) * c) * (s - (3 / 2) * s ^ 2) * Real.exp (s - 1)) volume 0 1 :=
      ((continuous_const.mul (continuous_id.sub (continuous_const.mul (continuous_pow 2)))).mul
        (Real.continuous_exp.comp (continuous_id.sub continuous_const))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_F]
    dsimp [F]
    rw [sub_self, Real.exp_zero, zero_sub, Real.exp_neg]
    have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hscalar_neg : (-1 + 1 - 3 / 8 * 1 ^ 2) * 1 -
        (-1 + 0 - 3 / 8 * 0 ^ 2) * (Real.exp 1)⁻¹ < 0 := by
      rw [sub_lt_zero, show (-1 + 1 - (3 / 8 : ℝ) * 1 ^ 2) * 1 = -(3 / 8) by norm_num,
        show (-1 + 0 - (3 / 8 : ℝ) * 0 ^ 2) * (Real.exp 1)⁻¹ = -(Real.exp 1)⁻¹ by ring,
        neg_lt_neg_iff, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hneg : 1 / 2 * c * (-1 + 1 - 3 / 8 * 1 ^ 2) * 1 -
        1 / 2 * c * (-1 + 0 - 3 / 8 * 0 ^ 2) * (Real.exp 1)⁻¹ < 0 := by
      nlinarith [hc_pos, hscalar_neg]
    exact abs_pos.mpr hneg.ne

/-! ### 5. Asymptotic Derivative Counterexample for Nonincreasing Positive Functions -/

private noncomputable def unitPulse (u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ 1 then 16 * u ^ 2 * (1 - u) ^ 2 else 0

private lemma unitPulse_bounds (u : ℝ) : 0 ≤ unitPulse u ∧ unitPulse u ≤ 1 := by
  dsimp [unitPulse]; split_ifs with h
  · refine ⟨by positivity, ?_⟩
    have hu : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hunn : 0 ≤ u * (1 - u) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
    nlinarith
  · norm_num

private lemma unitPulse_cont : Continuous unitPulse := by
  have heq : unitPulse = fun u ↦
      if u ≤ 1 then (if u ≤ 0 then 0 else 16 * u ^ 2 * (1 - u) ^ 2) else 0 := by
    ext u; dsimp [unitPulse]
    by_cases h1 : u ≤ 1
    · by_cases h0 : u ≤ 0
      · rcases lt_or_eq_of_le h0 with hlt | rfl
        · simp [h1, hlt.le, not_le.mpr hlt]
        · simp
      · push Not at h0; simp [h1, h0.le, not_le.mpr h0]
    · simp [h1]
  rw [heq]
  have hinner : Continuous (fun u : ℝ ↦ if u ≤ 0 then 0 else 16 * u ^ 2 * (1 - u) ^ 2) :=
    Continuous.if_le continuous_const ((continuous_const.mul (continuous_pow 2)).mul
      ((continuous_const.sub continuous_id).pow 2)) continuous_id continuous_const
      (fun u hu ↦ by subst hu; norm_num)
  exact Continuous.if_le hinner continuous_const continuous_id continuous_const
    (fun u hu ↦ by subst hu; simp)

private noncomputable def spikeTrain (t : ℝ) : ℝ :=
  if 1 ≤ t then unitPulse ((2 : ℝ) ^ ⌊t⌋₊ * (t - ⌊t⌋₊)) else 0

private lemma spikeTrain_bounds (t : ℝ) : 0 ≤ spikeTrain t ∧ spikeTrain t ≤ 1 := by
  dsimp [spikeTrain]
  split_ifs
  · exact unitPulse_bounds _
  · norm_num

private lemma spikeTrain_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : spikeTrain t = 0 := by
  simp [spikeTrain, not_le.mpr ht]

private lemma spikeTrain_eq_on_unit_collar (n : ℕ) {t : ℝ}
    (h1 : (n : ℝ) - 1 / 4 < t) (h2 : t < (n : ℝ)) : spikeTrain t = 0 := by
  by_cases hn1 : n ≤ 1
  · exact spikeTrain_eq_zero_of_lt_one (by linarith [show (n : ℝ) ≤ 1 by exact_mod_cast hn1])
  · push Not at hn1
    have ht_ge1 : 1 ≤ t := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn1]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hfloor : ⌊t⌋₊ = n - 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
    dsimp [spikeTrain]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht_ge1 h), hfloor]
    dsimp [unitPulse]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n - 2)
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; linarith
    nlinarith [h.2]

private lemma spikeTrain_cont : Continuous spikeTrain := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht_lt1 : t < 1
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_lt1] with s hs using spikeTrain_eq_zero_of_lt_one hs
  · push Not at ht_lt1
    set n : ℕ := ⌊t⌋₊
    have hn_ge1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ht_lt1).ne'
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn_ge1
    by_cases ht_int : t = (n : ℝ)
    · let loc : ℝ → ℝ := fun s ↦ if s ≤ (n : ℝ) then 0 else unitPulse ((2 : ℝ) ^ n * (s - n))
      have hloc : Continuous loc := Continuous.if_le continuous_const
        (unitPulse_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        continuous_id continuous_const (fun s hs ↦ by subst hs; simp [unitPulse])
      refine hloc.continuousAt.congr_of_eventuallyEq ?_
      have hmem : Ioo ((n : ℝ) - 1 / 4) ((n : ℝ) + 1) ∈ 𝓝 t := by
        rw [ht_int]; exact Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hmem] with s hs
      rcases lt_or_ge s (n : ℝ) with hlt | hns
      · rw [spikeTrain_eq_on_unit_collar n hs.1 hlt]; simp [loc, hlt.le]
      · rcases eq_or_lt_of_le hns with heq | hgt
        · subst heq; simp [spikeTrain, loc, hn_real, Nat.floor_natCast n, unitPulse]
        · have hs1 : 1 ≤ s := by linarith
          have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (by linarith)).mpr ⟨hns, hs.2⟩
          simp [spikeTrain, loc, hs1, not_le.mpr hgt, hfl]
    · have ht_gt : (n : ℝ) < t := lt_of_le_of_ne (Nat.floor_le (by linarith)) (Ne.symm ht_int)
      have hpiece : Continuous (fun s : ℝ ↦ unitPulse ((2 : ℝ) ^ n * (s - n))) :=
        unitPulse_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
      refine hpiece.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_gt (Nat.lt_floor_add_one t)] with s hs
      have hs1 : 1 ≤ s := by linarith [hs.1]
      have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (by linarith)).mpr ⟨hs.1.le, hs.2⟩
      simp [spikeTrain, hs1, hfl]

private lemma integral_spikeTrain_unit_le (k : ℕ) :
    ∫ s in (k : ℝ)..((k : ℝ) + 1), spikeTrain s ≤ (1 / 2 : ℝ) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_add, pow_zero]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hzero : EqOn spikeTrain (fun _ ↦ (0 : ℝ)) (Ioc 0 1) := fun s hs ↦ by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact spikeTrain_eq_zero_of_lt_one hlt
      · simp [spikeTrain, unitPulse]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]; exact zero_le_one
  · have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    set w : ℝ := (1 / 2 : ℝ) ^ k
    have hw_pos : 0 < w := by positivity
    have hw_le1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := (k : ℝ)) (b := (k : ℝ) + w) (c := (k : ℝ) + 1)
      (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)
      (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)]
    have h1_le : ∫ s in (k : ℝ)..((k : ℝ) + w), spikeTrain s ≤ w := by
      have hmono := intervalIntegral.integral_mono_on (a := (k : ℝ)) (b := (k : ℝ) + w)
        (by linarith) (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)
        intervalIntegrable_const (fun s _ ↦ (spikeTrain_bounds s).2)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono; linarith
    have h2_zero : ∫ s in ((k : ℝ) + w)..((k : ℝ) + 1), spikeTrain s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hcongr : EqOn spikeTrain (fun _ ↦ (0 : ℝ)) (Ioc ((k : ℝ) + w) ((k : ℝ) + 1)) := by
        intro s hs
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · have hs1 : 1 ≤ s := by linarith [hs.1, show (1 : ℝ) ≤ k by exact_mod_cast hk_ge1]
          have hfl : ⌊s⌋₊ = k := (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith [hs.1], hlt⟩
          dsimp [spikeTrain]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs1 h), hfl]
          dsimp [unitPulse]; refine ite_eq_right_iff.mpr fun h ↦ ?_
          have hw_inv : (2 : ℝ) ^ k * w = 1 := by dsimp [w]; rw [← mul_pow]; norm_num
          nlinarith [hs.1, pow_pos (two_pos : (0 : ℝ) < 2) k, h.2]
        · have hs1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
          simp [spikeTrain, hs1, hfl, unitPulse]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
    linarith

private lemma integral_spikeTrain_le_two (t : ℝ) : ∫ s in (0 : ℝ)..t, spikeTrain s ≤ 2 := by
  by_cases ht : t ≤ 0
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
    have hcongr : EqOn spikeTrain (fun _ ↦ (0 : ℝ)) (Ioc t 0) := fun s hs ↦
      spikeTrain_eq_zero_of_lt_one (by linarith [hs.2])
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]; norm_num
  · push Not at ht
    set N : ℕ := ⌊t⌋₊ + 1
    have ht_le_N : t ≤ (N : ℝ) := by dsimp [N]; push_cast; exact (Nat.lt_floor_add_one t).le
    have hmono : ∫ s in (0 : ℝ)..t, spikeTrain s ≤ ∫ s in (0 : ℝ)..(N : ℝ), spikeTrain s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := t) (c := (N : ℝ))
        (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)
        (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)]
      have hrem : 0 ≤ ∫ s in t..(N : ℝ), spikeTrain s :=
        intervalIntegral.integral_nonneg ht_le_N fun s _ ↦ (spikeTrain_bounds s).1
      linarith
    have hsum : ∀ m : ℕ, ∫ s in (0 : ℝ)..(m : ℝ), spikeTrain s ≤ 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (m : ℝ)) (c := ((m + 1 : ℕ) : ℝ))
          (spikeTrain_cont.intervalIntegrable (μ := volume) _ _)
          (spikeTrain_cont.intervalIntegrable (μ := volume) _ _),
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        have hstep :
            2 - 2 * (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; ring
        linarith [integral_spikeTrain_unit_le m]
    have hpow_nn : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith [hsum N]

/-- There exists a differentiable nonincreasing function $h : \mathbb{R} \to \mathbb{R}$ with
$h(t) > 0$ and $h'(t) \le 0$ for all $t \in \mathbb{R}$ that converges to a finite nonnegative
limit as $t \to +\infty$, while $h'(t)$ does not converge to $0$ as $t \to +\infty$. -/
theorem exists_antitone_nonneg_tendsto_not_deriv_tendsto_zero :
    ∃ h : ℝ → ℝ,
      Differentiable ℝ h ∧
      Antitone h ∧
      (∀ t : ℝ, 0 < h t) ∧
      (∀ t : ℝ, deriv h t ≤ 0) ∧
      (∃ L ≥ 0, Tendsto h atTop (𝓝 L)) ∧
      ¬ Tendsto (deriv h) atTop (𝓝 0) := by
  let h : ℝ → ℝ := fun t ↦ 3 - ∫ s in (0 : ℝ)..t, spikeTrain s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (-spikeTrain t) t := fun t ↦ by
    convert (hasDerivAt_const t (3 : ℝ)).sub (intervalIntegral.integral_hasDerivAt_right
      (spikeTrain_cont.intervalIntegrable 0 t)
      (spikeTrain_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      spikeTrain_cont.continuousAt) using 1; ring
  have hh_diff : Differentiable ℝ h := fun t ↦ (hh_deriv t).differentiableAt
  have hh_deriv_eq : ∀ t : ℝ, deriv h t = -spikeTrain t := fun t ↦ (hh_deriv t).deriv
  have hh_deriv_nonpos : ∀ t : ℝ, deriv h t ≤ 0 := fun t ↦ by
    rw [hh_deriv_eq t]; linarith [(spikeTrain_bounds t).1]
  have hh_anti : Antitone h := antitone_of_deriv_nonpos hh_diff hh_deriv_nonpos
  have hh_pos : ∀ t : ℝ, 0 < h t := fun t ↦ by dsimp [h]; linarith [integral_spikeTrain_le_two t]
  have hh_bdd : BddBelow (range h) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hh_pos t).le⟩
  refine ⟨h, hh_diff, hh_anti, hh_pos, hh_deriv_nonpos,
    ⟨⨅ t : ℝ, h t, le_ciInf fun t ↦ (hh_pos t).le, tendsto_atTop_ciInf hh_anti hh_bdd⟩, ?_⟩
  intro h_tendsto
  rw [Metric.tendsto_atTop] at h_tendsto
  obtain ⟨T, hT⟩ := h_tendsto (1 / 2) (by norm_num)
  set k : ℕ := max 1 (⌈T⌉₊ + 1)
  have hk1 : 1 ≤ k := le_max_left _ _
  let tk : ℝ := (k : ℝ) + (1 / 2 : ℝ) ^ (k + 1)
  have htk_ge_T : T ≤ tk := by
    have h2 : (⌈T⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 (⌈T⌉₊ + 1)
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    dsimp [tk]; linarith [Nat.le_ceil T]
  have hspike_tk : spikeTrain tk = 1 := by
    have hw_lt1 : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hw_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have htk1 : 1 ≤ tk := by dsimp [tk]; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have hfl : ⌊tk⌋₊ = k :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by dsimp [tk]; linarith, by dsimp [tk]; linarith⟩
    dsimp [spikeTrain]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd htk1 h), hfl]
    have harg : (2 : ℝ) ^ k * (tk - k) = 1 / 2 := by
      dsimp [tk]; rw [add_sub_cancel_left, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    rw [harg]; dsimp [unitPulse]; norm_num
  have hdist := hT tk htk_ge_T
  rw [hh_deriv_eq tk, hspike_tk, Real.dist_eq] at hdist
  norm_num at hdist

/-! ### 6. Non-Extinction in the Memoryless System Under an Integrable Positive Burning Rate -/

/-- On the two-dimensional planar wildland `planarWildlandMeasure 1` equipped with
`table1PlanarKernel`, normalized initial sub-probability densities $f(\mathbf{x}) = M$,
$g(\mathbf{x}) = 0$ satisfying $\int_\Sigma (g + f)\,d\mu = 1$, and strictly positive smooth
integrable burning rate $\alpha(t, \mathbf{x}) = \frac{1}{4}\exp(-\max(t, 0)) > 0$, all standing
assumptions of `MemorylessGlobalAssumptions` hold, yet the unique global solution
`memorylessGlobalSolF hg` converges at $+\infty$ to $M \exp(-1/4) > 0$ rather than $0$. -/
theorem exists_memorylessGlobalSol_not_tendsto_zero_of_integrable_alpha :
    let μ : Measure (Fin 2 → ℝ) := planarWildlandMeasure 1
    let alpha : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦ (1 / 4) * Real.exp (-max t 0)
    let M : ℝ := table1PlanarDensityCap
    let f : (Fin 2 → ℝ) → ℝ := fun _ ↦ M
    let g : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    (∀ t x, 0 < alpha t x) ∧
    (∫ x, (g x + f x) ∂μ = 1) ∧
    ∃ hg : MemorylessGlobalAssumptions μ alpha table1PlanarKernel
        table1MemorylessStep M table1KernelCoefficients.totalUpperBound f g,
      0 < M * Real.exp (-(1 / 4 : ℝ)) ∧
      (∀ x, Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop
        (𝓝 (M * Real.exp (-(1 / 4 : ℝ))))) ∧
      (∀ x, ¬ Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop (𝓝 0)) := by
  intro μ alpha M f g
  have hM_pos : 0 < M := table1PlanarDensityCap_pos
  have hA_pos : 0 < μ.real Set.univ := planarWildlandMeasure_real_univ_pos zero_lt_one
  have halpha_pos : ∀ t x, 0 < alpha t x := fun t _ ↦ by
    dsimp [alpha]; exact mul_pos (by norm_num) (Real.exp_pos _)
  have halpha_le : ∀ t ≥ 0, ∀ x, alpha t x ≤ 1 / 4 := fun t ht _ ↦ by
    dsimp [alpha]
    have hexp : Real.exp (-max t 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])
    linarith
  have hnorm : ∫ x, (g x + f x) ∂μ = 1 := by
    dsimp [g, f, M]; simp_rw [zero_add, table1PlanarDensityCap_def]
    rw [integral_const, smul_eq_mul]
    exact mul_one_div_cancel hA_pos.ne'
  have hW_pos := table1KernelCoefficients_totalUpperBound_pos
  have hden : 0 < 8 * M * μ.real Set.univ * table1KernelCoefficients.totalUpperBound := by
    positivity
  have hstep : 2 * M * μ.real Set.univ *
      table1KernelCoefficients.totalUpperBound * table1MemorylessStep ≤ 1 / 4 := by
    have hle : table1MemorylessStep ≤
        1 / (8 * M * μ.real Set.univ * table1KernelCoefficients.totalUpperBound) := by
      rw [table1MemorylessStep_def]; exact min_le_right (1 / 2) _
    linarith [(mul_le_mul_of_nonneg_left hle hden.le).trans_eq (mul_one_div_cancel hden.ne')]
  have halpha_step : (1 / 4 : ℝ) * table1MemorylessStep ≤ 1 / 2 := by
    have hle : table1MemorylessStep ≤ 1 / 2 := by
      rw [table1MemorylessStep_def]; exact min_le_left _ _
    linarith
  have halpha_meas : Measurable (Function.uncurry alpha) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.max continuous_const).neg)).measurable).comp measurable_fst
  let hg : MemorylessGlobalAssumptions μ alpha table1PlanarKernel
      table1MemorylessStep M table1KernelCoefficients.totalUpperBound f g :=
    MemorylessGlobalAssumptions.of_alpha_le (alpha_bar := 1 / 4) table1MemorylessStep_pos hM_pos
      hW_pos.le (planarWildlandMeasure_univ_ne_top 1) (fun _ ↦ hM_pos.le) (fun _ ↦ le_rfl)
      (fun _ ↦ by dsimp [f, g]; linarith) measurable_const measurable_const
      (fun t _ x y ↦ (table1PlanarKernel_bounds t x y).1)
      (fun t _ x y ↦ (table1PlanarKernel_bounds t x y).2) measurable_table1PlanarKernel
      (fun t _ x ↦ (halpha_pos t x).le) halpha_le halpha_meas halpha_step hstep
  let phiF : ℝ → (Fin 2 → ℝ) → ℝ := fun t _ ↦
    M * Real.exp (-(1 / 4 : ℝ) * (1 - Real.exp (-max t 0)))
  let phiG : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  have hphiF_cont : ∀ x, ContinuousOn (fun t ↦ phiF t x) (Ici 0) := fun _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_id.max continuous_const).neg))))).continuousOn
  have hphiF_bounds : ∀ t ≥ 0, ∀ x, 0 ≤ phiF t x ∧ phiF t x ≤ 2 * M := fun t ht _ ↦ by
    dsimp [phiF]
    have hexp_le1 : Real.exp (-max t 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])
    have hexp_outer : Real.exp (-(1 / 4 : ℝ) * (1 - Real.exp (-max t 0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by positivity, by nlinarith⟩
  have hsol : ∀ t ≥ 0, ∀ x,
      phiF t x = f x - burntDensity alpha phiF t x +
        cumulativeIgnitedDensity μ phiG table1PlanarKernel phiF t x ∧
      phiG t x = g x - cumulativeIgnitedDensity μ phiG table1PlanarKernel phiF t x := by
    intro t ht x
    have hI0 : cumulativeIgnitedDensity μ phiG table1PlanarKernel phiF t x = 0 := by
      rw [cumulativeIgnitedDensity_def]
      have h0 : ∀ tau, fireSpreadingFlux μ phiG table1PlanarKernel phiF tau x = 0 := fun tau ↦ by
        rw [fireSpreadingFlux_def]; dsimp [phiG]; simp
      simp_rw [h0]; simp
    refine ⟨?_, by dsimp [phiG, g]; linarith⟩
    rw [hI0, add_zero, burntDensity_def]
    let H : ℝ → ℝ := fun s ↦ M * Real.exp (-(1 / 4 : ℝ) * (1 - Real.exp (-s)))
    have hcongr : EqOn (fun s ↦ alpha s x * phiF s x)
        (fun s ↦ ((1 / 4 : ℝ) * Real.exp (-s)) * H s) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; dsimp [alpha, phiF, H]; rw [max_eq_left hs.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hH_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt H (-(((1 / 4 : ℝ) * Real.exp (-s)) * H s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(1 / 4 : ℝ) * (1 - Real.exp (-u)))
          (-(1 / 4 : ℝ) * Real.exp (-s)) s := by
        convert (((hasDerivAt_const s (1 : ℝ)).sub
          (hasDerivAt_neg s).exp).const_mul (-(1 / 4 : ℝ))) using 1; ring
      convert (h1.exp.const_mul M) using 1; dsimp [H]; ring
    have hint_H : IntervalIntegrable
        (fun s ↦ ((1 / 4 : ℝ) * Real.exp (-s)) * H s) volume 0 t :=
      (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub
            (Real.continuous_exp.comp continuous_neg)))))).intervalIntegrable 0 t)
    have hneg_eq : (∫ s in (0 : ℝ)..t, ((1 / 4 : ℝ) * Real.exp (-s)) * H s) = H 0 - H t := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint_H.neg
      rw [intervalIntegral.integral_neg] at hftc; linarith
    have hH0 : H 0 = f x := by dsimp [H, f]; simp
    have hHt : H t = phiF t x := by dsimp [H, phiF]; rw [max_eq_left ht]
    linarith
  have huniq := memorylessGlobalSol_unique_signed hg hphiF_cont (fun _ ↦ continuousOn_const)
    (fun t ht x ↦ (hphiF_bounds t ht x).1) (fun t ht x ↦ (hphiF_bounds t ht x).2)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ hM_pos.le) (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ measurable_const) hsol
  have hlim_pos : 0 < M * Real.exp (-(1 / 4 : ℝ)) := mul_pos hM_pos (Real.exp_pos _)
  have hlim : ∀ x, Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop
      (𝓝 (M * Real.exp (-(1 / 4 : ℝ)))) := fun x ↦ by
    have hbase : Tendsto (fun t : ℝ ↦ M * Real.exp (-(1 / 4 : ℝ) * (1 - Real.exp (-t))))
        atTop (𝓝 (M * Real.exp (-(1 / 4 : ℝ)))) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hinner : Tendsto (fun t : ℝ ↦ -(1 / 4 : ℝ) * (1 - Real.exp (-t)))
          atTop (𝓝 (-(1 / 4 : ℝ))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (-(1 / 4 : ℝ))
      exact (Real.continuous_exp.tendsto _).comp hinner |>.const_mul M
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← (huniq t ht x).1]; dsimp [phiF]; rw [max_eq_left ht]
  exact ⟨halpha_pos, hnorm, hg, hlim_pos, hlim, fun x h0 ↦
    hlim_pos.ne' (tendsto_nhds_unique (hlim x) h0)⟩

end Papers.arxiv_2309_00660

end
