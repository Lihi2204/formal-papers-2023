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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_00660.PlanarGeometry
public import Papers.arxiv_2309_00660.SpreadingKernel

/-!
# Firebrand Spotting Kernel, Total Spreading Kernel, and Benchmark Coefficients

Formalization in Lean 4 (under standard Lean axioms) of the anisotropic firebrand ignition
factors, the full spotting transition rate kernel $W_2$, the total spreading kernel
$W = W_1 + W_2$, uniform kernel bounds, benchmark constants, and river-jumping spotting positivity
from Sections 3–4 of Roberto Beneduci and Giovanni Mascali, *Forest fire
spreading: a nonlinear stochastic model continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

- `Papers.arxiv_2309_00660.firebrandIgnitionPrinted`,
  `Papers.arxiv_2309_00660.firebrandIgnitionGaussian`: printed linear-transverse and quadratic
  Gaussian anisotropic firebrand ignition factors, bounds, and wind-axis coincidence.
- `Papers.arxiv_2309_00660.spottingKernel`, `Papers.arxiv_2309_00660.spottingKernelPrinted`,
  `Papers.arxiv_2309_00660.totalSpreadingKernel`,
  `Papers.arxiv_2309_00660.totalSpreadingKernelPrinted`: full spotting kernels $W_2$, total
  spreading kernels $W = W_1 + W_2$, uniform bounds, and leeward spotting positivity
  (`spottingTransitionRate_pos`, `spottingTransitionRatePrinted_pos`).
- `Papers.arxiv_2309_00660.SpreadingKernelCoefficients`,
  `Papers.arxiv_2309_00660.SpreadingKernelCoefficients.IsRegular`,
  `Papers.arxiv_2309_00660.table1KernelCoefficients`,
  `Papers.arxiv_2309_00660.table1KernelCoefficients_totalKernel_bounds`,
  `Papers.arxiv_2309_00660.spottingTransitionRate_pos_across_river`: coefficient bundle,
  benchmark regularity, uniform bounds $0 \le W \le \overline{W}$, and river-jumping spotting.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Section 3 (`\label{numsim}`, lines 504–575, Eq.
  `\label{W2}`, Table `\label{tab:1}`) and Section 4 (line 714): ignition factor, spotting kernel
  $W_2$, total kernel $W = W_1 + W_2$, benchmark coefficients, and river-jumping spotting.

## Formalization Notes

- In Eq. `\label{W2}` (line 532), the transverse exponent is printed with power $1$ rather than
  $2$, `(\mathbf{x} - \mathbf{y}) \cdot \mathbf{n}_w / (2\sigma_2^2)`; both profiles are
  formalized and proved equal along the wind axis (`README.md#formalization-notes`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2309_00660

/-! ### Anisotropic Firebrand Ignition Factors -/

/-- Anisotropic exponential firebrand ignition factor in the exact printed form
$\exp(-(\langle \mathbf{x} - \mathbf{y}, \hat{\mathbf{v}}_w \rangle^2 / (2 \sigma_1^2)
  + \langle \mathbf{x} - \mathbf{y}, \mathbf{n}_w \rangle / (2 \sigma_2^2)))$. -/
noncomputable def firebrandIgnitionPrinted (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ / (2 * σ2 ^ 2)))

/-- Definitional unfolding of `firebrandIgnitionPrinted`. -/
theorem firebrandIgnitionPrinted_def (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x y =
      Real.exp (-(⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ / (2 * σ2 ^ 2))) := by rfl

/-- On the diagonal $\mathbf{x} = \mathbf{y}$, `firebrandIgnitionPrinted` evaluates to $1$. -/
@[simp, grind =]
theorem firebrandIgnitionPrinted_self (σ1 σ2 : ℝ)
    (vwHat nw x : EuclideanSpace ℝ (Fin 2)) :
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x x = 1 := by
  simp [firebrandIgnitionPrinted_def]

/-- Strict positivity of `firebrandIgnitionPrinted`. -/
theorem firebrandIgnitionPrinted_pos (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 < firebrandIgnitionPrinted σ1 σ2 vwHat nw x y := by
  rw [firebrandIgnitionPrinted_def]
  exact Real.exp_pos _

/-- Non-negativity of `firebrandIgnitionPrinted`. -/
theorem firebrandIgnitionPrinted_nonneg (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ firebrandIgnitionPrinted σ1 σ2 vwHat nw x y := by
  exact (firebrandIgnitionPrinted_pos σ1 σ2 vwHat nw x y).le

/-- `firebrandIgnitionPrinted` is at most $1$ whenever its quadratic-linear exponent sum is
non-negative (in particular whenever
$\langle \mathbf{x} - \mathbf{y}, \mathbf{n}_w \rangle \ge 0$). -/
theorem firebrandIgnitionPrinted_le_one_of_nonneg {σ1 σ2 : ℝ}
    {vwHat nw x y : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ ⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ / (2 * σ2 ^ 2)) :
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x y ≤ 1 := by
  rw [firebrandIgnitionPrinted_def]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)

/-- Uniform upper bound on `firebrandIgnitionPrinted` when
$\|\mathbf{x} - \mathbf{y}\| \le D$. -/
theorem firebrandIgnitionPrinted_le_of_fireDistance_le {σ1 σ2 D : ℝ}
    {vwHat nw x y : EuclideanSpace ℝ (Fin 2)} (hdist : fireDistance x y ≤ D) :
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x y ≤ Real.exp (D * ‖nw‖ / (2 * σ2 ^ 2)) := by
  rw [fireDistance_def] at hdist
  rw [firebrandIgnitionPrinted_def]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ ⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) := by positivity
  have hcs : -⟪x - y, nw⟫ ≤ ‖x - y‖ * ‖nw‖ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm (x - y) nw)).1]
  have hdn : ‖x - y‖ * ‖nw‖ ≤ D * ‖nw‖ :=
    mul_le_mul_of_nonneg_right hdist (norm_nonneg nw)
  have h2 : -(⟪x - y, nw⟫ / (2 * σ2 ^ 2)) ≤ D * ‖nw‖ / (2 * σ2 ^ 2) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (hcs.trans hdn) (by positivity)
  linarith

/-- Quadratic Gaussian anisotropic firebrand ignition factor
$\exp(-(\langle \mathbf{x} - \mathbf{y}, \hat{\mathbf{v}}_w \rangle^2 / (2 \sigma_1^2)
  + \langle \mathbf{x} - \mathbf{y}, \mathbf{n}_w \rangle^2 / (2 \sigma_2^2)))$
with longitudinal and transverse standard deviations $\sigma_1, \sigma_2$. -/
noncomputable def firebrandIgnitionGaussian (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ ^ 2 / (2 * σ2 ^ 2)))

/-- Definitional unfolding of `firebrandIgnitionGaussian`. -/
theorem firebrandIgnitionGaussian_def (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    firebrandIgnitionGaussian σ1 σ2 vwHat nw x y =
      Real.exp (-(⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ ^ 2 / (2 * σ2 ^ 2))) := by rfl

/-- On the diagonal $\mathbf{x} = \mathbf{y}$, `firebrandIgnitionGaussian` evaluates to $1$. -/
@[simp, grind =]
theorem firebrandIgnitionGaussian_self (σ1 σ2 : ℝ)
    (vwHat nw x : EuclideanSpace ℝ (Fin 2)) :
    firebrandIgnitionGaussian σ1 σ2 vwHat nw x x = 1 := by
  simp [firebrandIgnitionGaussian_def]

/-- Strict positivity of `firebrandIgnitionGaussian`. -/
theorem firebrandIgnitionGaussian_pos (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 < firebrandIgnitionGaussian σ1 σ2 vwHat nw x y := by
  rw [firebrandIgnitionGaussian_def]
  exact Real.exp_pos _

/-- Non-negativity of `firebrandIgnitionGaussian`. -/
theorem firebrandIgnitionGaussian_nonneg (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ firebrandIgnitionGaussian σ1 σ2 vwHat nw x y := by
  exact (firebrandIgnitionGaussian_pos σ1 σ2 vwHat nw x y).le

/-- Unconditional upper bound `firebrandIgnitionGaussian σ1 σ2 vwHat nw x y ≤ 1`. -/
theorem firebrandIgnitionGaussian_le_one (σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    firebrandIgnitionGaussian σ1 σ2 vwHat nw x y ≤ 1 := by
  rw [firebrandIgnitionGaussian_def]
  apply Real.exp_le_one_iff.mpr
  have hsum : 0 ≤ ⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ ^ 2 / (2 * σ2 ^ 2) := by
    positivity
  linarith

/-- Along any displacement orthogonal to $\mathbf{n}_w$ ($\langle \mathbf{x} - \mathbf{y},
\mathbf{n}_w \rangle = 0$), `firebrandIgnitionPrinted` and `firebrandIgnitionGaussian`
coincide. -/
theorem firebrandIgnitionPrinted_eq_gaussian_of_inner_eq_zero (σ1 σ2 : ℝ)
    {vwHat nw x y : EuclideanSpace ℝ (Fin 2)} (horth : ⟪x - y, nw⟫ = 0) :
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x y =
      firebrandIgnitionGaussian σ1 σ2 vwHat nw x y := by
  simp [firebrandIgnitionPrinted_def, firebrandIgnitionGaussian_def, horth]

/-! ### Spotting Kernel $W_2$ and Total Spreading Kernel $W = W_1 + W_2$ -/

/-- Full planar firebrand spotting transition rate kernel $W_2$ (with Gaussian ignition profile)
on $\mathbf{x}, \mathbf{y} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$. -/
noncomputable def spottingKernel (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
    firebrandAngularFactor (displacementAngle x y) φBar *
    firebrandIgnitionGaussian σ1 σ2 vwHat nw x y

/-- Definitional unfolding of `spottingKernel`. -/
theorem spottingKernel_def (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y =
      cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
        firebrandAngularFactor (displacementAngle x y) φBar *
        firebrandIgnitionGaussian σ1 σ2 vwHat nw x y := by rfl

/-- On the diagonal $\mathbf{x} = \mathbf{y}$, `spottingKernel` vanishes. -/
@[simp, grind =]
theorem spottingKernel_self (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x : EuclideanSpace ℝ (Fin 2)) :
    spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x x = 0 := by
  simp [spottingKernel_def]

/-- Explicit single-product expansion of `spottingKernel` on the active leeward cone
$\|\mathbf{x} - \mathbf{y}\| > 0$ and $\cos(\varphi - \bar\varphi) > 0$. -/
theorem spottingKernel_of_pos_cos_pos (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw : EuclideanSpace ℝ (Fin 2)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < fireDistance x y) (hcos : 0 < Real.cos (displacementAngle x y - φBar)) :
    spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y =
      (cw2 / fireDistance x y) *
        Real.exp (-(Real.log (fireDistance x y / ρ0) - μ) ^ 2 / (2 * σw2 ^ 2)) *
        Real.exp (-1 / Real.cos (displacementAngle x y - φBar)) *
        Real.exp (-(⟪x - y, vwHat⟫ ^ 2 / (2 * σ1 ^ 2) + ⟪x - y, nw⟫ ^ 2 / (2 * σ2 ^ 2))) := by
  rw [spottingKernel_def, firebrandLandingRadial_of_pos ρ0 μ σw2 hρ,
    firebrandAngularFactor_of_cos_pos hcos, firebrandIgnitionGaussian_def]
  ring

/-- Non-negativity of `spottingKernel` whenever $c_{w_2} \ge 0$. -/
theorem spottingKernel_nonneg {cw2 : ℝ} (hc : 0 ≤ cw2)
    (ρ0 μ σw2 φBar σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by
  rw [spottingKernel_def]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg hc (firebrandLandingRadial_nonneg _ _ _ _))
      (firebrandAngularFactor_nonneg _ _))
    (firebrandIgnitionGaussian_nonneg _ _ _ _ _ _)

/-- Strict positivity of `spottingKernel` on the active leeward cone when $c_{w_2} > 0$,
$\|\mathbf{x} - \mathbf{y}\| > 0$, and $\cos(\varphi - \bar\varphi) > 0$. -/
theorem spottingKernel_pos_of_cos_pos {cw2 : ℝ} (hc : 0 < cw2)
    (ρ0 μ σw2 φBar σ1 σ2 : ℝ) (vwHat nw : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < fireDistance x y) (hcos : 0 < Real.cos (displacementAngle x y - φBar)) :
    0 < spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by
  rw [spottingKernel_def]
  exact mul_pos
    (mul_pos (mul_pos hc (firebrandLandingRadial_pos ρ0 μ σw2 hρ))
      (firebrandAngularFactor_pos_of_cos_pos hcos))
    (firebrandIgnitionGaussian_pos _ _ _ _ _ _)

/-- Global uniform upper bound on `spottingKernel` across all $\mathbf{x}, \mathbf{y} \in
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ for $c_{w_2} \ge 0$, $\rho_0 > 0$, and
$\sigma_{w_2} > 0$:
$$W_2(\mathbf{x}, \mathbf{y}) \le
  \frac{c_{w_2}}{\rho_0} \exp\left(\frac{\sigma_{w_2}^2}{2} - \mu - 1\right).$$ -/
theorem spottingKernel_le {cw2 ρ0 σw2 : ℝ}
    (hc : 0 ≤ cw2) (hρ0 : 0 < ρ0) (μ : ℝ) (hσ : 0 < σw2)
    (φBar σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y ≤
      (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1) := by
  rw [spottingKernel_def]
  have h1 := firebrandLandingRadial_le hρ0 μ hσ (fireDistance x y)
  have h2 := firebrandAngularFactor_le_exp_neg_one (displacementAngle x y) φBar
  have h3 := firebrandIgnitionGaussian_le_one σ1 σ2 vwHat nw x y
  have h12 := mul_le_mul h1 h2 (firebrandAngularFactor_nonneg _ _) (by positivity)
  have hprod1 := mul_le_mul h12 h3 (firebrandIgnitionGaussian_nonneg _ _ _ _ _ _) (by positivity)
  have hmul :
      cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
          firebrandAngularFactor (displacementAngle x y) φBar *
          firebrandIgnitionGaussian σ1 σ2 vwHat nw x y ≤
        cw2 * (((1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ)) * Real.exp (-1) * 1) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod1 hc
  have hrhs :
      cw2 * (((1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ)) * Real.exp (-1) * 1) =
        (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1) := by
    have hexp : Real.exp (σw2 ^ 2 / 2 - μ - 1) = Real.exp (σw2 ^ 2 / 2 - μ) * Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  exact hmul.trans_eq hrhs

/-- Full planar firebrand spotting transition rate kernel $W_2$ using the printed
linear-transverse ignition factor `firebrandIgnitionPrinted`. -/
noncomputable def spottingKernelPrinted (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
    firebrandAngularFactor (displacementAngle x y) φBar *
    firebrandIgnitionPrinted σ1 σ2 vwHat nw x y

/-- Definitional unfolding of `spottingKernelPrinted`. -/
theorem spottingKernelPrinted_def (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y =
      cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
        firebrandAngularFactor (displacementAngle x y) φBar *
        firebrandIgnitionPrinted σ1 σ2 vwHat nw x y := by rfl

/-- On the diagonal $\mathbf{x} = \mathbf{y}$, `spottingKernelPrinted` vanishes. -/
@[simp, grind =]
theorem spottingKernelPrinted_self (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    (vwHat nw x : EuclideanSpace ℝ (Fin 2)) :
    spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x x = 0 := by
  simp [spottingKernelPrinted_def]

/-- Non-negativity of `spottingKernelPrinted` whenever $c_{w_2} \ge 0$. -/
theorem spottingKernelPrinted_nonneg {cw2 : ℝ} (hc : 0 ≤ cw2)
    (ρ0 μ σw2 φBar σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by
  rw [spottingKernelPrinted_def]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg hc (firebrandLandingRadial_nonneg _ _ _ _))
      (firebrandAngularFactor_nonneg _ _))
    (firebrandIgnitionPrinted_nonneg _ _ _ _ _ _)

/-- Along any displacement orthogonal to $\mathbf{n}_w$, `spottingKernelPrinted` coincides with
`spottingKernel`. -/
theorem spottingKernelPrinted_eq_of_inner_eq_zero (cw2 ρ0 μ σw2 φBar σ1 σ2 : ℝ)
    {vwHat nw x y : EuclideanSpace ℝ (Fin 2)} (horth : ⟪x - y, nw⟫ = 0) :
    spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y =
      spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by
  rw [spottingKernelPrinted_def, spottingKernel_def,
    firebrandIgnitionPrinted_eq_gaussian_of_inner_eq_zero σ1 σ2 horth]

/-- Uniform upper bound on `spottingKernelPrinted` over any bounded domain with
$\|\mathbf{x} - \mathbf{y}\| \le D$. -/
theorem spottingKernelPrinted_le_of_fireDistance_le {cw2 ρ0 σw2 D : ℝ}
    (hc : 0 ≤ cw2) (hρ0 : 0 < ρ0) (μ : ℝ) (hσ : 0 < σw2)
    (φBar σ1 σ2 : ℝ) {vwHat nw x y : EuclideanSpace ℝ (Fin 2)}
    (hdist : fireDistance x y ≤ D) :
    spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y ≤
      (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1 + D * ‖nw‖ / (2 * σ2 ^ 2)) := by
  rw [spottingKernelPrinted_def]
  have h1 := firebrandLandingRadial_le hρ0 μ hσ (fireDistance x y)
  have h2 := firebrandAngularFactor_le_exp_neg_one (displacementAngle x y) φBar
  have h3 := firebrandIgnitionPrinted_le_of_fireDistance_le (σ1 := σ1) (σ2 := σ2)
    (vwHat := vwHat) (nw := nw) hdist
  have h12 := mul_le_mul h1 h2 (firebrandAngularFactor_nonneg _ _) (by positivity)
  have hprod := mul_le_mul h12 h3 (firebrandIgnitionPrinted_nonneg _ _ _ _ _ _) (by positivity)
  have hmul :
      cw2 * firebrandLandingRadial ρ0 μ σw2 (fireDistance x y) *
          firebrandAngularFactor (displacementAngle x y) φBar *
          firebrandIgnitionPrinted σ1 σ2 vwHat nw x y ≤
        cw2 * (((1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ)) * Real.exp (-1) *
          Real.exp (D * ‖nw‖ / (2 * σ2 ^ 2))) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hc
  have hrhs :
      cw2 * (((1 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ)) * Real.exp (-1) *
          Real.exp (D * ‖nw‖ / (2 * σ2 ^ 2))) =
        (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1 + D * ‖nw‖ / (2 * σ2 ^ 2)) := by
    have hexp : Real.exp (σw2 ^ 2 / 2 - μ - 1 + D * ‖nw‖ / (2 * σ2 ^ 2)) =
        Real.exp (σw2 ^ 2 / 2 - μ) * Real.exp (-1) * Real.exp (D * ‖nw‖ / (2 * σ2 ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hexp]; ring
  exact hmul.trans_eq hrhs

/-- Total forest fire spreading transition probability rate kernel $W = W_1 + W_2$ combining
radiation/convection (`radiationKernel`) and firebrand spotting (`spottingKernel`). -/
noncomputable def totalSpreadingKernel
    (cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radiationKernel cw1 σw1 e φBar x y + spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y

/-- Definitional unfolding of `totalSpreadingKernel`. -/
theorem totalSpreadingKernel_def
    (cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    totalSpreadingKernel cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y =
      radiationKernel cw1 σw1 e φBar x y +
        spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by rfl

/-- Non-negativity $0 \le W_1 + W_2$ of `totalSpreadingKernel` for $c_{w_1} \ge 0$ and
$c_{w_2} \ge 0$. -/
theorem totalSpreadingKernel_nonneg {cw1 cw2 : ℝ} (hc1 : 0 ≤ cw1) (hc2 : 0 ≤ cw2)
    (σw1 e φBar ρ0 μ σw2 σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ totalSpreadingKernel cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y := by
  exact add_nonneg (radiationKernel_nonneg hc1 _ _ _ _ _)
    (spottingKernel_nonneg hc2 _ _ _ _ _ _ _ _ _ _)

/-- Explicit global uniform upper bound $W_1(\mathbf{x}, \mathbf{y}) + W_2(\mathbf{x}, \mathbf{y})
\le c_{w_1} + \frac{c_{w_2}}{\rho_0} \exp(\sigma_{w_2}^2 / 2 - \mu - 1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem totalSpreadingKernel_le {cw1 σw1 e cw2 ρ0 σw2 : ℝ}
    (hc1 : 0 ≤ cw1) (hσ1 : σw1 ≠ 0) (he : |e| < 1)
    (hc2 : 0 ≤ cw2) (hρ0 : 0 < ρ0) (μ : ℝ) (hσ2 : 0 < σw2)
    (φBar σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    totalSpreadingKernel cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y ≤
      cw1 + (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1) := by
  exact add_le_add (radiationKernel_le hc1 hσ1 he φBar x y)
    (spottingKernel_le hc2 hρ0 μ hσ2 φBar σ1 σ2 vwHat nw x y)

/-- Total forest fire spreading transition probability rate kernel
$W = W_1 + W_2^{\mathrm{printed}}$ using `spottingKernelPrinted`. -/
noncomputable def totalSpreadingKernelPrinted
    (cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radiationKernel cw1 σw1 e φBar x y + spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y

/-- Definitional unfolding of `totalSpreadingKernelPrinted`. -/
theorem totalSpreadingKernelPrinted_def
    (cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 : ℝ)
    (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    totalSpreadingKernelPrinted cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y =
      radiationKernel cw1 σw1 e φBar x y +
        spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by rfl

/-- Non-negativity of `totalSpreadingKernelPrinted` for $c_{w_1} \ge 0$ and $c_{w_2} \ge 0$. -/
theorem totalSpreadingKernelPrinted_nonneg {cw1 cw2 : ℝ} (hc1 : 0 ≤ cw1) (hc2 : 0 ≤ cw2)
    (σw1 e φBar ρ0 μ σw2 σ1 σ2 : ℝ) (vwHat nw x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ totalSpreadingKernelPrinted cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y := by
  exact add_nonneg (radiationKernel_nonneg hc1 _ _ _ _ _)
    (spottingKernelPrinted_nonneg hc2 _ _ _ _ _ _ _ _ _ _)

/-- Uniform upper bound on `totalSpreadingKernelPrinted` over any bounded domain with
$\|\mathbf{x} - \mathbf{y}\| \le D$. -/
theorem totalSpreadingKernelPrinted_le_of_fireDistance_le
    {cw1 σw1 e cw2 ρ0 σw2 D : ℝ}
    (hc1 : 0 ≤ cw1) (hσ1 : σw1 ≠ 0) (he : |e| < 1)
    (hc2 : 0 ≤ cw2) (hρ0 : 0 < ρ0) (μ : ℝ) (hσ2 : 0 < σw2)
    (φBar σ1 σ2 : ℝ) {vwHat nw x y : EuclideanSpace ℝ (Fin 2)}
    (hdist : fireDistance x y ≤ D) :
    totalSpreadingKernelPrinted cw1 σw1 e φBar cw2 ρ0 μ σw2 σ1 σ2 vwHat nw x y ≤
      cw1 + (cw2 / ρ0) * Real.exp (σw2 ^ 2 / 2 - μ - 1 + D * ‖nw‖ / (2 * σ2 ^ 2)) := by
  exact add_le_add (radiationKernel_le hc1 hσ1 he φBar x y)
    (spottingKernelPrinted_le_of_fireDistance_le hc2 hρ0 μ hσ2 φBar σ1 σ2 hdist)

/-- Obstacle/river-jumping spotting positivity: whenever $\mathbf{x}$ lies at positive distance
$\rho = \|\mathbf{x} - \mathbf{y}\| > 0$ from $\mathbf{y}$ along the wind direction
($\varphi(\mathbf{x}, \mathbf{y}) = \bar\varphi$), with green trees at $\mathbf{x}$
($\psi^G(t, \mathbf{x}) > 0$) and firing trees at $\mathbf{y}$ ($\psi^F(t, \mathbf{y}) > 0$),
the spotting transition rate
$\psi^G(t, \mathbf{x})\,W_2(\mathbf{x}, \mathbf{y})\,\psi^F(t, \mathbf{y})$ is strictly positive
when $c_{w_2} > 0$, regardless of intermediate obstacles. -/
theorem spottingTransitionRate_pos
    {ψG ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t cw2 : ℝ} (hcw2 : 0 < cw2)
    (ρ0 μ σw2 φBar σ1 σ2 : ℝ) (vwHat nw : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < fireDistance x y) (hdir : displacementAngle x y = φBar)
    (hG : 0 < ψG t x) (hF : 0 < ψF t y) :
    0 < ψG t x * spottingKernel cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y * ψF t y := by
  have hcos : 0 < Real.cos (displacementAngle x y - φBar) := by simp [hdir]
  have hW2 := spottingKernel_pos_of_cos_pos hcw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw hρ hcos
  exact mul_pos (mul_pos hG hW2) hF

/-- Printed-ignition counterpart of `spottingTransitionRate_pos`: strictly positive spotting
transition rate along the wind direction $\varphi(\mathbf{x}, \mathbf{y}) = \bar\varphi$. -/
theorem spottingTransitionRatePrinted_pos
    {ψG ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t cw2 : ℝ} (hcw2 : 0 < cw2)
    (ρ0 μ σw2 φBar σ1 σ2 : ℝ) (vwHat nw : EuclideanSpace ℝ (Fin 2))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < fireDistance x y) (hdir : displacementAngle x y = φBar)
    (hG : 0 < ψG t x) (hF : 0 < ψF t y) :
    0 < ψG t x * spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y * ψF t y := by
  have hcos : 0 < Real.cos (displacementAngle x y - φBar) := by simp [hdir]
  have hW2 : 0 < spottingKernelPrinted cw2 ρ0 μ σw2 φBar σ1 σ2 vwHat nw x y := by
    rw [spottingKernelPrinted_def]
    exact mul_pos
      (mul_pos (mul_pos hcw2 (firebrandLandingRadial_pos ρ0 μ σw2 hρ))
        (firebrandAngularFactor_pos_of_cos_pos hcos))
      (firebrandIgnitionPrinted_pos _ _ _ _ _ _)
  exact mul_pos (mul_pos hG hW2) hF

/-! ### Bundled Spreading Kernel Coefficients and Benchmark Verification -/

/-- Bundled constant coefficients $(c_{w_1}, \sigma_{w_1}, e, \bar\varphi, c_{w_2}, \rho_0, \mu,
\sigma_{w_2}, \sigma_1, \sigma_2)$ for the radiation/convection and firebrand spotting kernels
$W_1$ and $W_2$. -/
@[ext]
structure SpreadingKernelCoefficients where
  /-- Radiation/convection rate amplitude $c_{w_1}$. -/
  cw1 : ℝ
  /-- Radiation/convection spatial standard deviation $\sigma_{w_1}$. -/
  σw1 : ℝ
  /-- Directional eccentricity $e$ with $|e| < 1$. -/
  e : ℝ
  /-- Angle $\bar\varphi$ (in radians) of the resultant wind-slope vector with the $x$-axis. -/
  φBar : ℝ
  /-- Firebrand spotting rate amplitude $c_{w_2}$. -/
  cw2 : ℝ
  /-- Reference landing length $\rho_0$. -/
  ρ0 : ℝ
  /-- Mean $\mu$ of $\log(\rho / \rho_0)$. -/
  μ : ℝ
  /-- Standard deviation $\sigma_{w_2}$ of $\log(\rho / \rho_0)$. -/
  σw2 : ℝ
  /-- Longitudinal ignition standard deviation $\sigma_1$ along the wind direction. -/
  σ1 : ℝ
  /-- Transverse ignition standard deviation $\sigma_2$ orthogonal to the wind direction. -/
  σ2 : ℝ

/-- Physical regularity conditions on `SpreadingKernelCoefficients`: positive amplitudes, standard
deviations, and reference length, together with sub-unity eccentricity $|e| < 1$. -/
structure SpreadingKernelCoefficients.IsRegular (p : SpreadingKernelCoefficients) : Prop where
  /-- Positive radiation/convection rate amplitude $c_{w_1} > 0$. -/
  cw1_pos : 0 < p.cw1
  /-- Positive radiation/convection width $\sigma_{w_1} > 0$. -/
  σw1_pos : 0 < p.σw1
  /-- Sub-unity eccentricity $|e| < 1$. -/
  abs_e_lt_one : |p.e| < 1
  /-- Positive spotting rate amplitude $c_{w_2} > 0$. -/
  cw2_pos : 0 < p.cw2
  /-- Positive reference landing length $\rho_0 > 0$. -/
  ρ0_pos : 0 < p.ρ0
  /-- Positive lognormal landing standard deviation $\sigma_{w_2} > 0$. -/
  σw2_pos : 0 < p.σw2
  /-- Positive longitudinal ignition standard deviation $\sigma_1 > 0$. -/
  σ1_pos : 0 < p.σ1
  /-- Positive transverse ignition standard deviation $\sigma_2 > 0$. -/
  σ2_pos : 0 < p.σ2

@[simp, grind =]
theorem SpreadingKernelCoefficients.isRegular_iff (p : SpreadingKernelCoefficients) :
    p.IsRegular ↔
      0 < p.cw1 ∧ 0 < p.σw1 ∧ |p.e| < 1 ∧ 0 < p.cw2 ∧ 0 < p.ρ0 ∧
        0 < p.σw2 ∧ 0 < p.σ1 ∧ 0 < p.σ2 := by
  exact ⟨fun h ↦ ⟨h.cw1_pos, h.σw1_pos, h.abs_e_lt_one, h.cw2_pos, h.ρ0_pos,
      h.σw2_pos, h.σ1_pos, h.σ2_pos⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Unit wind-direction vector $(\cos \bar\varphi, \sin \bar\varphi)$ associated with `p`. -/
noncomputable def SpreadingKernelCoefficients.windUnitVector (p : SpreadingKernelCoefficients) :
    EuclideanSpace ℝ (Fin 2) :=
  planarUnitVector p.φBar

/-- Definitional unfolding of `SpreadingKernelCoefficients.windUnitVector`. -/
theorem SpreadingKernelCoefficients.windUnitVector_def (p : SpreadingKernelCoefficients) :
    p.windUnitVector = planarUnitVector p.φBar := by rfl

/-- Unit normal vector $(-\sin \bar\varphi, \cos \bar\varphi)$ orthogonal to the wind direction of
`p`. -/
noncomputable def SpreadingKernelCoefficients.windOrthogonalUnit
    (p : SpreadingKernelCoefficients) : EuclideanSpace ℝ (Fin 2) :=
  planarOrthogonalUnit p.φBar

/-- Definitional unfolding of `SpreadingKernelCoefficients.windOrthogonalUnit`. -/
theorem SpreadingKernelCoefficients.windOrthogonalUnit_def (p : SpreadingKernelCoefficients) :
    p.windOrthogonalUnit = planarOrthogonalUnit p.φBar := by rfl

/-- Planar radiation and convection kernel $W_1$ evaluated at coefficient bundle `p`. -/
noncomputable def SpreadingKernelCoefficients.radiationKernel (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Papers.arxiv_2309_00660.radiationKernel p.cw1 p.σw1 p.e p.φBar x y

/-- Definitional unfolding of `SpreadingKernelCoefficients.radiationKernel`. -/
theorem SpreadingKernelCoefficients.radiationKernel_def (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    p.radiationKernel x y =
      Papers.arxiv_2309_00660.radiationKernel p.cw1 p.σw1 p.e p.φBar x y := by rfl

/-- Planar firebrand spotting kernel $W_2$ (with Gaussian ignition profile) evaluated at
coefficient bundle `p`. -/
noncomputable def SpreadingKernelCoefficients.spottingKernel (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Papers.arxiv_2309_00660.spottingKernel p.cw2 p.ρ0 p.μ p.σw2 p.φBar p.σ1 p.σ2
    p.windUnitVector p.windOrthogonalUnit x y

/-- Definitional unfolding of `SpreadingKernelCoefficients.spottingKernel`. -/
theorem SpreadingKernelCoefficients.spottingKernel_def (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    p.spottingKernel x y =
      Papers.arxiv_2309_00660.spottingKernel p.cw2 p.ρ0 p.μ p.σw2 p.φBar p.σ1 p.σ2
        p.windUnitVector p.windOrthogonalUnit x y := by rfl

/-- Planar firebrand spotting kernel $W_2$ (with printed ignition profile) evaluated at
coefficient bundle `p`. -/
noncomputable def SpreadingKernelCoefficients.spottingKernelPrinted
    (p : SpreadingKernelCoefficients) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Papers.arxiv_2309_00660.spottingKernelPrinted p.cw2 p.ρ0 p.μ p.σw2 p.φBar p.σ1 p.σ2
    p.windUnitVector p.windOrthogonalUnit x y

/-- Definitional unfolding of `SpreadingKernelCoefficients.spottingKernelPrinted`. -/
theorem SpreadingKernelCoefficients.spottingKernelPrinted_def (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    p.spottingKernelPrinted x y =
      Papers.arxiv_2309_00660.spottingKernelPrinted p.cw2 p.ρ0 p.μ p.σw2 p.φBar p.σ1 p.σ2
        p.windUnitVector p.windOrthogonalUnit x y := by rfl

/-- Total transition probability rate kernel $W = W_1 + W_2$ evaluated at coefficient bundle
`p`. -/
noncomputable def SpreadingKernelCoefficients.totalKernel (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  totalSpreadingKernel p.cw1 p.σw1 p.e p.φBar p.cw2 p.ρ0 p.μ p.σw2 p.σ1 p.σ2
    p.windUnitVector p.windOrthogonalUnit x y

@[simp, grind =]
theorem SpreadingKernelCoefficients.totalKernel_apply (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    p.totalKernel x y = p.radiationKernel x y + p.spottingKernel x y := by rfl

/-- Total transition probability rate kernel $W = W_1 + W_2^{\mathrm{printed}}$ evaluated at
coefficient bundle `p`. -/
noncomputable def SpreadingKernelCoefficients.totalKernelPrinted (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  totalSpreadingKernelPrinted p.cw1 p.σw1 p.e p.φBar p.cw2 p.ρ0 p.μ p.σw2 p.σ1 p.σ2
    p.windUnitVector p.windOrthogonalUnit x y

@[simp, grind =]
theorem SpreadingKernelCoefficients.totalKernelPrinted_apply (p : SpreadingKernelCoefficients)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    p.totalKernelPrinted x y = p.radiationKernel x y + p.spottingKernelPrinted x y := by rfl

/-- Uniform global upper bound $\frac{c_{w_2}}{\rho_0} \exp(\sigma_{w_2}^2 / 2 - \mu - 1)$ on
`p.spottingKernel`. -/
noncomputable def SpreadingKernelCoefficients.spottingUpperBound
    (p : SpreadingKernelCoefficients) : ℝ :=
  (p.cw2 / p.ρ0) * Real.exp (p.σw2 ^ 2 / 2 - p.μ - 1)

/-- Definitional unfolding of `SpreadingKernelCoefficients.spottingUpperBound`. -/
theorem SpreadingKernelCoefficients.spottingUpperBound_def (p : SpreadingKernelCoefficients) :
    p.spottingUpperBound = (p.cw2 / p.ρ0) * Real.exp (p.σw2 ^ 2 / 2 - p.μ - 1) := by rfl

/-- Uniform global upper bound $\overline{W} = c_{w_1} + \frac{c_{w_2}}{\rho_0}
\exp(\sigma_{w_2}^2 / 2 - \mu - 1)$ on `p.totalKernel`. -/
noncomputable def SpreadingKernelCoefficients.totalUpperBound
    (p : SpreadingKernelCoefficients) : ℝ :=
  p.cw1 + p.spottingUpperBound

/-- Definitional unfolding of `SpreadingKernelCoefficients.totalUpperBound`. -/
theorem SpreadingKernelCoefficients.totalUpperBound_def (p : SpreadingKernelCoefficients) :
    p.totalUpperBound = p.cw1 + p.spottingUpperBound := by rfl

/-- Strict positivity of $\overline{W} = \mathrm{totalUpperBound}(p)$ for any regular coefficient
bundle `p`. -/
theorem SpreadingKernelCoefficients.IsRegular.totalUpperBound_pos
    {p : SpreadingKernelCoefficients} (hp : p.IsRegular) : 0 < p.totalUpperBound := by
  exact add_pos hp.cw1_pos (mul_pos (div_pos hp.cw2_pos hp.ρ0_pos) (Real.exp_pos _))

/-- Uniform bounds $0 \le W_1(\mathbf{x}, \mathbf{y}) \le c_{w_1}$ for any regular coefficient
bundle `p`. -/
theorem SpreadingKernelCoefficients.IsRegular.radiationKernel_bounds
    {p : SpreadingKernelCoefficients} (hp : p.IsRegular) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ p.radiationKernel x y ∧ p.radiationKernel x y ≤ p.cw1 := by
  exact ⟨radiationKernel_nonneg hp.cw1_pos.le _ _ _ x y,
    radiationKernel_le hp.cw1_pos.le hp.σw1_pos.ne' hp.abs_e_lt_one p.φBar x y⟩

/-- Uniform bounds $0 \le W_2(\mathbf{x}, \mathbf{y}) \le \mathrm{spottingUpperBound}(p)$ for any
regular coefficient bundle `p`. -/
theorem SpreadingKernelCoefficients.IsRegular.spottingKernel_bounds
    {p : SpreadingKernelCoefficients} (hp : p.IsRegular) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ p.spottingKernel x y ∧ p.spottingKernel x y ≤ p.spottingUpperBound := by
  exact ⟨spottingKernel_nonneg hp.cw2_pos.le _ _ _ _ _ _ _ _ x y,
    spottingKernel_le hp.cw2_pos.le hp.ρ0_pos p.μ hp.σw2_pos _ _ _ _ _ x y⟩

/-- Uniform bounds $0 \le W(\mathbf{x}, \mathbf{y}) \le \overline{W}$ on the total spreading
kernel for any regular coefficient bundle `p`. -/
theorem SpreadingKernelCoefficients.IsRegular.totalKernel_bounds
    {p : SpreadingKernelCoefficients} (hp : p.IsRegular) (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ p.totalKernel x y ∧ p.totalKernel x y ≤ p.totalUpperBound := by
  exact ⟨totalSpreadingKernel_nonneg hp.cw1_pos.le hp.cw2_pos.le _ _ _ _ _ _ _ _ _ _ x y,
    totalSpreadingKernel_le hp.cw1_pos.le hp.σw1_pos.ne' hp.abs_e_lt_one
      hp.cw2_pos.le hp.ρ0_pos p.μ hp.σw2_pos _ _ _ _ _ x y⟩

/-- Benchmark spreading-kernel coefficients for flat terrain with constant wind along the negative
$x$-axis: $c_{w_1} = 1000$, $\sigma_{w_1} = 1.41 \times 10^{-2}$, $e = 0.9$, $\bar\varphi = \pi$,
$c_{w_2} = 1000$, $\rho_0 = 2.38 \times 10^{-4}$, $\mu = 25$, $\sigma_{w_2} = 5$,
$\sigma_1 = 0.391$, $\sigma_2 = 4.86 \times 10^{-2}$. -/
noncomputable def table1KernelCoefficients : SpreadingKernelCoefficients where
  cw1 := 1000
  σw1 := 1.41e-2
  e := 0.9
  φBar := Real.pi
  cw2 := 1000
  ρ0 := 2.38e-4
  μ := 25
  σw2 := 5
  σ1 := 0.391
  σ2 := 4.86e-2

@[simp, grind =] theorem table1KernelCoefficients_cw1 :
    table1KernelCoefficients.cw1 = 1000 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_σw1 :
    table1KernelCoefficients.σw1 = 1.41e-2 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_e : table1KernelCoefficients.e = 0.9 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_φBar :
    table1KernelCoefficients.φBar = Real.pi := by rfl
@[simp, grind =] theorem table1KernelCoefficients_cw2 :
    table1KernelCoefficients.cw2 = 1000 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_ρ0 : table1KernelCoefficients.ρ0 = 2.38e-4 := by
  rfl
@[simp, grind =] theorem table1KernelCoefficients_μ : table1KernelCoefficients.μ = 25 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_σw2 : table1KernelCoefficients.σw2 = 5 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_σ1 :
    table1KernelCoefficients.σ1 = 0.391 := by rfl
@[simp, grind =] theorem table1KernelCoefficients_σ2 : table1KernelCoefficients.σ2 = 4.86e-2 := by
  rfl

/-- `table1KernelCoefficients` satisfies all physical regularity conditions (`cw1 > 0`, `σw1 > 0`,
`|e| < 1`, `cw2 > 0`, `ρ0 > 0`, `σw2 > 0`, `σ1 > 0`, `σ2 > 0`). -/
theorem table1KernelCoefficients_isRegular : table1KernelCoefficients.IsRegular := by
  rw [SpreadingKernelCoefficients.isRegular_iff]
  norm_num [table1KernelCoefficients]

/-- Unconditional strict positivity of $\overline{W}$ for `table1KernelCoefficients`. -/
theorem table1KernelCoefficients_totalUpperBound_pos :
    0 < table1KernelCoefficients.totalUpperBound :=
  table1KernelCoefficients_isRegular.totalUpperBound_pos

/-- Unconditional uniform bounds $0 \le W_1(\mathbf{x}, \mathbf{y}) \le 1000$ for
`table1KernelCoefficients`. -/
theorem table1KernelCoefficients_radiationKernel_bounds (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ table1KernelCoefficients.radiationKernel x y ∧
      table1KernelCoefficients.radiationKernel x y ≤ 1000 :=
  table1KernelCoefficients_isRegular.radiationKernel_bounds x y

/-- Unconditional uniform bounds $0 \le W_2(\mathbf{x}, \mathbf{y}) \le
\mathrm{spottingUpperBound}(\mathrm{table1KernelCoefficients})$ for
`table1KernelCoefficients`. -/
theorem table1KernelCoefficients_spottingKernel_bounds (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ table1KernelCoefficients.spottingKernel x y ∧
      table1KernelCoefficients.spottingKernel x y ≤
        table1KernelCoefficients.spottingUpperBound :=
  table1KernelCoefficients_isRegular.spottingKernel_bounds x y

/-- Unconditional uniform bounds $0 \le W(\mathbf{x}, \mathbf{y}) \le \overline{W}$ on the total
spreading kernel $W = W_1 + W_2$ for `table1KernelCoefficients`. -/
theorem table1KernelCoefficients_totalKernel_bounds (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ table1KernelCoefficients.totalKernel x y ∧
      table1KernelCoefficients.totalKernel x y ≤ table1KernelCoefficients.totalUpperBound :=
  table1KernelCoefficients_isRegular.totalKernel_bounds x y

/-- Unconditional uniform bounds on `table1KernelCoefficients.totalKernelPrinted` across any
bounded planar wildland domain satisfying $\|\mathbf{x} - \mathbf{y}\| \le D$. -/
theorem table1KernelCoefficients_totalKernelPrinted_bounds {D : ℝ}
    {x y : EuclideanSpace ℝ (Fin 2)} (hdist : fireDistance x y ≤ D) :
    0 ≤ table1KernelCoefficients.totalKernelPrinted x y ∧
      table1KernelCoefficients.totalKernelPrinted x y ≤
        table1KernelCoefficients.cw1 +
          (table1KernelCoefficients.cw2 / table1KernelCoefficients.ρ0) *
            Real.exp (table1KernelCoefficients.σw2 ^ 2 / 2 - table1KernelCoefficients.μ - 1 +
              D / (2 * table1KernelCoefficients.σ2 ^ 2)) := by
  have hp := table1KernelCoefficients_isRegular
  refine ⟨totalSpreadingKernelPrinted_nonneg hp.cw1_pos.le hp.cw2_pos.le
      _ _ _ _ _ _ _ _ _ _ x y, ?_⟩
  have hnorm : ‖table1KernelCoefficients.windOrthogonalUnit‖ = 1 := by
    rw [SpreadingKernelCoefficients.windOrthogonalUnit_def]
    exact norm_planarOrthogonalUnit table1KernelCoefficients.φBar
  have hbound := totalSpreadingKernelPrinted_le_of_fireDistance_le
    hp.cw1_pos.le hp.σw1_pos.ne' hp.abs_e_lt_one
    hp.cw2_pos.le hp.ρ0_pos table1KernelCoefficients.μ hp.σw2_pos
    table1KernelCoefficients.φBar table1KernelCoefficients.σ1 table1KernelCoefficients.σ2
    (vwHat := table1KernelCoefficients.windUnitVector)
    (nw := table1KernelCoefficients.windOrthogonalUnit) hdist
  simpa [SpreadingKernelCoefficients.totalKernelPrinted,
    SpreadingKernelCoefficients.radiationKernel_def,
    SpreadingKernelCoefficients.spottingKernelPrinted_def,
    totalSpreadingKernelPrinted_def, hnorm] using hbound

/-- River-jumping spotting theorem in the benchmark geometry ($\bar\varphi = \pi$, wind along the
negative $x$-axis): if a non-inflammable vertical strip $\{z : a \le z_0 \le b\}$ ($a < b$)
separates a firing location $\mathbf{y}$ on the right bank ($b < y_0$,
$\psi^F(t, \mathbf{y}) > 0$) from a green-tree location $\mathbf{x}$ on the left bank ($x_0 < a$,
$x_1 = y_1$, $\psi^G(t, \mathbf{x}) > 0$) while $\psi^G(t, z) = 0$ on the strip, then ignition
vanishes on the river strip itself while both spotting transition rates across the river are
strictly positive and equal. -/
theorem spottingTransitionRate_pos_across_river
    {ψG ψF : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t a b : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hab : a < b)
    (hriver : ∀ z : EuclideanSpace ℝ (Fin 2), a ≤ z 0 → z 0 ≤ b → ψG t z = 0)
    (hx : x 0 < a) (hy : b < y 0) (hxy1 : x 1 = y 1)
    (hG : 0 < ψG t x) (hF : 0 < ψF t y) :
    (∀ z : EuclideanSpace ℝ (Fin 2), a ≤ z 0 → z 0 ≤ b →
        ψG t z * table1KernelCoefficients.totalKernel z y * ψF t y = 0) ∧
      0 < ψG t x * table1KernelCoefficients.spottingKernel x y * ψF t y ∧
      ψG t x * table1KernelCoefficients.spottingKernelPrinted x y * ψF t y =
        ψG t x * table1KernelCoefficients.spottingKernel x y * ψF t y := by
  have hriv0 : ∀ z : EuclideanSpace ℝ (Fin 2), a ≤ z 0 → z 0 ≤ b →
      ψG t z * table1KernelCoefficients.totalKernel z y * ψF t y = 0 := fun z hza hzb ↦ by
    simp [hriver z hza hzb]
  have hdx : 0 < y 0 - x 0 := by linarith
  have hsub : x - y = WithLp.toLp 2 ![-(y 0 - x 0), 0] := by
    ext i
    fin_cases i
    · simp
    · simp [hxy1]
  have hρ : 0 < fireDistance x y := by
    rw [fireDistance_pos_iff]
    intro heq
    have hx0 : x 0 = y 0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    linarith
  have hdir : displacementAngle x y = table1KernelCoefficients.φBar := by
    rw [displacementAngle_def, hsub, planarAngle_neg_xaxis hdx, table1KernelCoefficients_φBar]
  have horth : ⟪x - y, table1KernelCoefficients.windOrthogonalUnit⟫ = 0 := by
    rw [hsub, SpreadingKernelCoefficients.windOrthogonalUnit_def,
      table1KernelCoefficients_φBar, planarOrthogonalUnit_def, PiLp.inner_apply]
    simp [Fin.sum_univ_two]
  have hpos : 0 < ψG t x * table1KernelCoefficients.spottingKernel x y * ψF t y :=
    spottingTransitionRate_pos table1KernelCoefficients_isRegular.cw2_pos
      table1KernelCoefficients.ρ0 table1KernelCoefficients.μ table1KernelCoefficients.σw2
      table1KernelCoefficients.φBar table1KernelCoefficients.σ1 table1KernelCoefficients.σ2
      table1KernelCoefficients.windUnitVector table1KernelCoefficients.windOrthogonalUnit
      hρ hdir hG hF
  have heq_w2 :
      table1KernelCoefficients.spottingKernelPrinted x y =
        table1KernelCoefficients.spottingKernel x y :=
    spottingKernelPrinted_eq_of_inner_eq_zero _ _ _ _ _ _ _ horth
  exact ⟨hriv0, hpos, by rw [heq_w2]⟩

end Papers.arxiv_2309_00660

end
