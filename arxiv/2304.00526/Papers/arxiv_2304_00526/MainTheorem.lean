module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import Papers.arxiv_2304_00526.GammaMixture

import Mathlib.Analysis.Complex.CauchyIntegral
import Papers.arxiv_2304_00526.LaplaceUniqueness
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Four-Parameter Prabhakar Mixture Theorem and Unrestricted Laplace Transforms

This module formalizes the Section 2.2/2.3 special-function and convolution identities together
with Theorem 1 (Gamma-scale mixture representation of the four-parameter Prabhakar kernel) and the
unrestricted real and complex Laplace transforms of the Prabhakar and Mittag-Leffler kernels in
Nomvelo Karabo Sibisi, *Stable Densities, Fractional Integrals and the Mittag-Leffler Function*
(`arXiv:2304.00526v3`), under standard Lean axioms.

## Main declarations

- **Mittag-Leffler, Prabhakar, and Riemann–Liouville convolution supplements**:
  `mittagLefflerOne_eq_tsum`, `prabhakar_one_one_eq_mittagLefflerOne`,
  `prabhakar_one_eq_gamma_inv_mul_exp`, and `rlIntegral_eq_halfLineConv`.
- **Gamma-mixture representation of the four-parameter Prabhakar kernel** (Theorem 1):
  `rlMixture_fourParam_eq_prabhakarKernelNeg`,
  `rlMixture_fourParam_eq_prabhakarKernelNeg_of_one_lt`,
  `prabhakarKernelNeg_fourParam_eq_rlMixture`,
  `prabhakarKernelNeg_fourParam_eq_integral_gammaMeasure`,
  `prabhakarKernelNeg_fourParam_eq_integral_explicit`,
  `prabhakarKernelNeg_fourParam_eq_integral_unitScale`,
  `prabhakarKernelNeg_fourParam_eq_of_sub_eq_zero`,
  `prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_zero`,
  `prabhakarKernelNeg_fourParam_eq_of_sub_eq_one_sub`,
  `prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_one_sub`, and
  `prabhakarKernelNeg_one_eq_unnormGammaDensity`.
- **Unrestricted real and complex Laplace transforms**:
  `integrableOn_exp_neg_mul_prabhakarKernelNeg`, `laplace_prabhakarKernelNeg`,
  `integrableOn_exp_neg_mul_mittagLefflerOneNeg`, `laplace_mittagLefflerOneNeg`,
  `integrableOn_cexp_neg_mul_mittagLefflerOneNeg`, and `laplace_cexp_mittagLefflerOneNeg`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{eq:ML}`, `\label{eq:ML3parseries}`: `mittagLefflerOne_eq_tsum`,
    `prabhakar_one_one_eq_mittagLefflerOne`, `prabhakar_one_eq_gamma_inv_mul_exp`.
  - `\label{eq:RL}`: `rlIntegral_eq_halfLineConv`.
  - `\label{thm:ML4par}`, `\label{eq:closure}`–`\label{eq:RLMLmixture2b}`:
    `rlMixture_fourParam_eq_prabhakarKernelNeg`,
    `rlMixture_fourParam_eq_prabhakarKernelNeg_of_one_lt`,
    `prabhakarKernelNeg_fourParam_eq_rlMixture`,
    `prabhakarKernelNeg_fourParam_eq_integral_gammaMeasure`,
    `prabhakarKernelNeg_fourParam_eq_integral_explicit`,
    `prabhakarKernelNeg_fourParam_eq_integral_unitScale`,
    `prabhakarKernelNeg_fourParam_eq_of_sub_eq_zero`,
    `prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_zero`,
    `prabhakarKernelNeg_fourParam_eq_of_sub_eq_one_sub`,
    `prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_one_sub`,
    `prabhakarKernelNeg_one_eq_unnormGammaDensity`.
  - `\label{eq:LaplaceML3par}`, `\label{eq:LaplaceML}`:
    `integrableOn_exp_neg_mul_prabhakarKernelNeg`, `laplace_prabhakarKernelNeg`,
    `integrableOn_exp_neg_mul_mittagLefflerOneNeg`, `laplace_mittagLefflerOneNeg`,
    `integrableOn_cexp_neg_mul_mittagLefflerOneNeg`, `laplace_cexp_mittagLefflerOneNeg`.

## Formalization Notes

* **Boundary value at $x = 0$ in `\label{thm:ML4par}` (`arXiv:2304.00526v3`)**:
  The statement of Theorem 1 writes $(x \ge 0)$ for the pointwise identity
  $M_{\alpha, \gamma + \theta/\alpha}^{\beta - \alpha \gamma}(x \mid \lambda) =
  x^{\beta + \theta - 1} E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda x^\alpha)$.
  Because $\{I_+^\nu f_\alpha(\cdot \mid t)\}(0) = 0$ for every $t > 0$, the mixture side vanishes
  at $x = 0$ for all admissible parameters (`rlMixture_zero`). On the Prabhakar side, when
  $\beta + \theta > 1$ the factor $x^{\beta + \theta - 1}$ also vanishes at $x = 0$, so equality
  holds on all of $[0, \infty)$ (`rlMixture_fourParam_eq_prabhakarKernelNeg_of_one_lt`). When
  $\beta + \theta = 1$ (for instance $\beta = \gamma = 1$, $\theta = 0$), the right-hand side
  evaluates to $0^0 E_{\alpha, 1}^{1}(0) = 1/\Gamma(1) = 1 \ne 0$ at $x = 0$ (and has right-hand
  limit $1$ as $x \to 0^+$), while for $0 < \beta + \theta < 1$ the kernel $x^{\beta + \theta - 1}$
  diverges to $+\infty$ as $x \to 0^+$. Accordingly, Theorem 1 is proved in full parameter
  generality on $(0, \infty)$ (`rlMixture_fourParam_eq_prabhakarKernelNeg`) and extended to
  $[0, \infty)$ whenever $1 < \beta + \theta$.
* **Boundary $\mathrm{Re}(s) = 0$ in `\label{eq:LaplaceML}` (`arXiv:2304.00526v3`)**:
  Equation `\label{eq:LaplaceML}` writes $\mathrm{Re}(s) \ge 0$ for the unilateral Laplace
  transform of $E_\alpha(-\lambda x^\alpha)$; at $\lambda = 0$ and $s = 0$ the integral
  $\int_0^\infty 1\,dx$ diverges and $0^{\alpha - 1} / 0^\alpha$ is indeterminate. The identity
  holds across the open right half-plane $\mathrm{Re}(s) > 0$ (`laplace_cexp_mittagLefflerOneNeg`).
-/

public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Mittag-Leffler, Prabhakar, and Fractional Convolution Supplements -/

/-- Power-series representation of the one-parameter Mittag-Leffler function for $\alpha > 0$ and
$x \in \mathbb{R}$: $E_\alpha(x) = \sum_{k=0}^\infty x^k / \Gamma(\alpha k + 1)$. -/
theorem mittagLefflerOne_eq_tsum {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Real.mittagLefflerOne α x = ∑' k : ℕ, x ^ k / Real.Gamma (α * k + 1) := by
  rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 x).tsum_eq]

/-- Specialization of the three-parameter Prabhakar function at $\beta = \gamma = 1$ to the
one-parameter Mittag-Leffler function: $E_{\alpha, 1}^1(x) = E_\alpha(x)$. -/
@[grind =]
theorem prabhakar_one_one_eq_mittagLefflerOne (α x : ℝ) :
    Real.prabhakar α 1 1 x = Real.mittagLefflerOne α x := by
  rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]

/-- Exponential reduction of the three-parameter Prabhakar function when $\alpha = 1$ and
$\beta = \gamma = \mu > 0$: $E_{1, \mu}^\mu(x) = \Gamma(\mu)^{-1} e^x$ for all $x \in \mathbb{R}$.
-/
theorem prabhakar_one_eq_gamma_inv_mul_exp {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    Real.prabhakar 1 μ μ x = (Real.Gamma μ)⁻¹ * Real.exp x := by
  rw [prabhakar_eq_gamma_div_tsum one_pos hμ μ x, Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum_div]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hk : 0 < μ + (k : ℝ) := by positivity
  have hGk : Real.Gamma (μ + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have h1 : (1 : ℝ) * (k : ℝ) + μ = μ + (k : ℝ) := by ring
  rw [h1]
  field_simp [hGk]

/-- Equivalence of the Riemann–Liouville fractional integral for $\nu > 0$ with causal half-line
convolution against `rlKernel ν`: $(I_+^\nu f)(x) = (h_\nu \star f)(x)$ for all
$f : \mathbb{R} \to \mathbb{R}$ and $x \in \mathbb{R}$. -/
theorem rlIntegral_eq_halfLineConv {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ) (x : ℝ) :
    rlIntegral ν f x = MeasureTheory.halfLineConv (rlKernel ν) f x := by
  rw [rlIntegral_of_pos hν, riemannLiouvilleIntegral_def,
    MeasureTheory.halfLineConv_comm, MeasureTheory.halfLineConv_apply,
    integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [rlKernel_of_pos (sub_pos.mpr hu.2), smul_eq_mul, mul_comm]

/-! ### 2. Gamma-Mixture Representation of the Four-Parameter Prabhakar Kernel -/

private lemma beta_add_theta_pos {α β γ θ : ℝ} (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    0 < β + θ := by
  linarith

private lemma gamma_add_theta_div_pos {α γ θ : ℝ} (hα0 : 0 < α) (hθ : -(α * γ) < θ) :
    0 < γ + θ / α := by
  have hnum : 0 < α * γ + θ := by linarith
  have heq : γ + θ / α = (α * γ + θ) / α := by field_simp [hα0.ne']
  rw [heq]
  exact div_pos hnum hα0

private lemma laplace_abscissa_bounds {α lam s : ℝ} (hα0 : 0 < α) (hlam : 0 ≤ lam)
    (hs : (lam + 1) ^ (1 / α) + 1 ≤ s) : 0 < s ∧ lam < s ^ α := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hpow_pos : 0 < (lam + 1) ^ (1 / α) := Real.rpow_pos_of_pos hlam1 (1 / α)
  have hs_pos : 0 < s := by linarith
  have hle_base : (lam + 1) ^ (1 / α) ≤ s := by linarith
  have hpow_le : ((lam + 1) ^ (1 / α)) ^ α ≤ s ^ α :=
    Real.rpow_le_rpow hpow_pos.le hle_base hα0.le
  rw [← Real.rpow_mul hlam1.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hpow_le
  exact ⟨hs_pos, by linarith⟩

/-- Pointwise identification of the Gamma-scale mixture of fractional integrals of the conditional
one-sided stable density with the four-parameter Prabhakar kernel on $(0, \infty)$: for
$0 < \alpha \le 1$, $\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $-\alpha \gamma < \theta$,
$\lambda \ge 0$, and $x > 0$,
$M_{\alpha, \gamma + \theta/\alpha}^{\beta - \alpha \gamma}(x \mid \lambda) =
\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(x \mid \lambda)$. -/
theorem rlMixture_fourParam_eq_prabhakarKernelNeg {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    rlMixture α (β - α * γ) (γ + θ / α) lam x =
      prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x := by
  have hν : 0 ≤ β - α * γ := sub_nonneg.mpr hβ
  have hαν : α = 1 → 0 < β - α * γ := fun h ↦ sub_pos.mpr (hαβ h)
  have hμ : 0 < γ + θ / α := gamma_add_theta_div_pos hα0 hθ
  have hβθ : 0 < β + θ := beta_add_theta_pos hβ hθ
  set s₀ : ℝ := (lam + 1) ^ (1 / α) + 1
  obtain ⟨hs₀_pos, hs₀_lt⟩ := laplace_abscissa_bounds hα0 hlam (le_refl s₀)
  refine eqOn_Ioi_of_laplace_eq hs₀_pos
    (continuousOn_rlMixture_Ioi hα0 hα1 hν hαν hμ hlam)
    (continuousOn_prabhakarKernelNeg_Ioi hα0 (β + θ) (γ + θ / α) lam)
    (integrableOn_exp_neg_mul_rlMixture hα0 hα1 hν hαν hμ hlam hs₀_pos)
    (integrableOn_exp_neg_mul_prabhakarKernelNeg_of_lt hα0 hβθ hμ hlam hs₀_pos hs₀_lt)
    (fun s hs ↦ ?_) hx
  obtain ⟨hs_pos, hs_lt⟩ := laplace_abscissa_bounds hα0 hlam hs
  rw [laplace_rlMixture hα0 hα1 hν hαν hμ hlam hs_pos,
    laplace_prabhakarKernelNeg_of_lt hα0 hβθ hμ hlam hs_pos hs_lt]
  congr 2
  field_simp [hα0.ne']
  ring

/-- Extension of `rlMixture_fourParam_eq_prabhakarKernelNeg` to $x \ge 0$ when
$1 < \beta + \theta$, where both sides vanish at $x = 0$. -/
theorem rlMixture_fourParam_eq_prabhakarKernelNeg_of_one_lt {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hβθ1 : 1 < β + θ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    rlMixture α (β - α * γ) (γ + θ / α) lam x =
      prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [rlMixture_zero hα0 hα1 (sub_nonneg.mpr hβ), prabhakarKernelNeg_def,
      Real.prabhakarKernel_zero_of_one_lt hβθ1]
  · exact rlMixture_fourParam_eq_prabhakarKernelNeg hα0 hα1 hβ hαβ hθ hlam hx_pos

/-- Prabhakar-to-mixture orientation of the four-parameter mixture identity on $(0, \infty)$:
$\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(x \mid \lambda) =
M_{\alpha, \gamma + \theta/\alpha}^{\beta - \alpha \gamma}(x \mid \lambda)$. -/
theorem prabhakarKernelNeg_fourParam_eq_rlMixture {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      rlMixture α (β - α * γ) (γ + θ / α) lam x :=
  (rlMixture_fourParam_eq_prabhakarKernelNeg hα0 hα1 hβ hαβ hθ hlam hx).symm

/-- Representation of
$\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(x \mid \lambda)$ as an integral
against `unnormGammaMeasure (γ + θ / α) lam` on $(0, \infty)$. -/
theorem prabhakarKernelNeg_fourParam_eq_integral_gammaMeasure {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      ∫ t, rlStable α (β - α * γ) t x ∂(unnormGammaMeasure (γ + θ / α) lam) := by
  rw [prabhakarKernelNeg_fourParam_eq_rlMixture hα0 hα1 hβ hαβ hθ hlam hx,
    rlMixture_eq_integral_gammaMeasure (gamma_add_theta_div_pos hα0 hθ)]

/-- Explicit Gamma-mixture integral representation of
$\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(x \mid \lambda)$ on $(0, \infty)$:
$\Gamma(\gamma + \theta/\alpha)^{-1} \int_0^\infty \{I_+^{\beta - \alpha \gamma}
f_\alpha(\cdot \mid t)\}(x)\,t^{\gamma + \theta/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_fourParam_eq_integral_explicit {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          rlStable α (β - α * γ) t x * t ^ (γ + θ / α - 1) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_rlMixture hα0 hα1 hβ hαβ hθ hlam hx,
    rlMixture_eq_integral_explicit (gamma_add_theta_div_pos hα0 hθ) hlam]

/-- Unit-scale Gamma-mixture integral representation of
$\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(x \mid \lambda)$ on $(0, \infty)$:
$\Gamma(\gamma + \theta/\alpha)^{-1} \int_0^\infty \{I_+^{\beta - \alpha \gamma}
f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})\,t^{(\beta + \theta - 1)/\alpha - 1}
e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_fourParam_eq_integral_unitScale {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β)
    (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) *
            t ^ ((β + θ - 1) / α - 1) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_rlMixture hα0 hα1 hβ hαβ hθ hlam hx,
    rlMixture_eq_integral_unitScale hα0 hα1 (sub_nonneg.mpr hβ)
      (fun h ↦ sub_pos.mpr (hαβ h)) (gamma_add_theta_div_pos hα0 hθ) hlam hx.le]
  have hexp : γ + θ / α + (β - α * γ - 1) / α - 1 = (β + θ - 1) / α - 1 := by
    field_simp [hα0.ne']
    ring
  rw [hexp]

/-- Specialization of the unit-scale mixture integral when $\beta - \alpha \gamma = 0$ and
$0 < \alpha < 1$, expressing $\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(x \mid \lambda)$ directly in terms of the unit-scale stable density $f_\alpha(x t^{-1/\alpha})$. -/
theorem prabhakarKernelNeg_fourParam_eq_of_sub_eq_zero {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : β - α * γ = 0) (hθ : -(α * γ) < θ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) *
            t ^ ((β + θ - 1) / α - 1) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_integral_unitScale hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) hθ hlam hx]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [hβ0, rlStable_zero_order hα1]

/-- Conditional-scale variant when $\beta - \alpha \gamma = 0$ and $0 < \alpha < 1$, integrating
$f_\alpha(x \mid t) t^{\gamma + \theta/\alpha - 1} e^{-\lambda t}$ over $(0, \infty)$. -/
theorem prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_zero {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : β - α * γ = 0) (hθ : -(α * γ) < θ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α t x * t ^ (γ + θ / α - 1) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_integral_explicit hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) hθ hlam hx]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [hβ0, rlStable_zero_order hα1]

/-- Specialization of the unit-scale mixture integral when $\beta - \alpha \gamma = 1 - \alpha$ and
$0 < \alpha < 1$, expressing $\mathcal{E}_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(x \mid \lambda)$ as $\Gamma(\gamma + \theta/\alpha)^{-1} (x/\alpha) \int_0^\infty
f_\alpha(x t^{-1/\alpha}) t^{(\beta + \theta - 2)/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_fourParam_eq_of_sub_eq_one_sub {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β - α * γ = 1 - α) (hθ : -(α * γ) < θ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ * (x / α) *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) *
            t ^ ((β + θ - 2) / α - 1) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_integral_unitScale hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) hθ hlam hx]
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
        rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) *
          t ^ ((β + θ - 1) / α - 1) * Real.exp (-(lam * t)) =
      (x / α) * ∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) *
          t ^ ((β + θ - 2) / α - 1) * Real.exp (-(lam * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    obtain ⟨h1, h2⟩ := mul_oneSidedStableDensity_eq_rlStable hα0 hα1 ht hx.le
    have hrl : rlStable α (1 - α) 1 (x * t ^ (-(1 / α))) =
        (x / α) * oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
      have heq : α * rlStable α (1 - α) 1 (x * t ^ (-(1 / α))) =
          x * (oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α))) := by
        rw [← h2, ← h1, oneSidedStableDensity_eq_scale hα0 hα1 ht x]
      calc rlStable α (1 - α) 1 (x * t ^ (-(1 / α)))
          = α⁻¹ * (α * rlStable α (1 - α) 1 (x * t ^ (-(1 / α)))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
        _ = (x / α) * oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
              rw [heq, div_eq_mul_inv]
              ring
    have hpow : t ^ (-(1 / α)) * t ^ ((β + θ - 1) / α - 1) = t ^ ((β + θ - 2) / α - 1) := by
      rw [← Real.rpow_add ht]
      congr 1
      field_simp [hα0.ne']
      ring
    rw [hβ1, hrl]
    calc (x / α) * oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α)) *
            t ^ ((β + θ - 1) / α - 1) * Real.exp (-(lam * t))
        = (x / α) * (oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) *
            (t ^ (-(1 / α)) * t ^ ((β + θ - 1) / α - 1)) * Real.exp (-(lam * t))) := by ring
      _ = (x / α) * (oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) *
            t ^ ((β + θ - 2) / α - 1) * Real.exp (-(lam * t))) := by rw [hpow]
  rw [hcongr, ← mul_assoc]

/-- Conditional-scale variant when $\beta - \alpha \gamma = 1 - \alpha$ and $0 < \alpha < 1$,
integrating $f_\alpha(x \mid t) t^{\gamma + \theta/\alpha - 2} e^{-\lambda t}$ over $(0, \infty)$.
-/
theorem prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_one_sub {α β γ θ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β - α * γ = 1 - α) (hθ : -(α * γ) < θ)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (β + θ) (γ + θ / α) lam x =
      (Real.Gamma (γ + θ / α))⁻¹ * (x / α) *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α t x * t ^ (γ + θ / α - 2) * Real.exp (-(lam * t)) := by
  rw [prabhakarKernelNeg_fourParam_eq_integral_explicit hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) hθ hlam hx]
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
        rlStable α (β - α * γ) t x * t ^ (γ + θ / α - 1) * Real.exp (-(lam * t)) =
      (x / α) * ∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity α t x * t ^ (γ + θ / α - 2) * Real.exp (-(lam * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1 := (mul_oneSidedStableDensity_eq_rlStable hα0 hα1 ht hx.le).1
    have hrl : rlStable α (1 - α) t x = (x / α) * oneSidedStableDensity α t x * t⁻¹ := by
      have hnz : α * t ≠ 0 := mul_ne_zero hα0.ne' ht.ne'
      calc rlStable α (1 - α) t x
          = (α * t)⁻¹ * (α * t * rlStable α (1 - α) t x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
        _ = (x / α) * oneSidedStableDensity α t x * t⁻¹ := by
              rw [← h1, mul_inv, div_eq_mul_inv]
              ring
    have hpow : t⁻¹ * t ^ (γ + θ / α - 1) = t ^ (γ + θ / α - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1
      ring
    rw [hβ1, hrl]
    calc (x / α) * oneSidedStableDensity α t x * t⁻¹ * t ^ (γ + θ / α - 1) * Real.exp (-(lam * t))
        = (x / α) * (oneSidedStableDensity α t x * (t⁻¹ * t ^ (γ + θ / α - 1)) *
            Real.exp (-(lam * t))) := by ring
      _ = (x / α) * (oneSidedStableDensity α t x * t ^ (γ + θ / α - 2) *
            Real.exp (-(lam * t))) := by rw [hpow]
  rw [hcongr, ← mul_assoc]

/-- Degenerate Dirac boundary of the four-parameter Prabhakar kernel at $\alpha = 1$ and
$\beta = \gamma$ ($\nu = 0$): for $0 < \gamma + \theta$ and $x > 0$,
$\mathcal{E}_{1, \gamma + \theta}^{\gamma + \theta/1}(x \mid \lambda) =
g(x \mid \gamma + \theta, \lambda) =
\int g(t \mid \gamma + \theta, \lambda)\,dF_1(t \mid x)$. -/
theorem prabhakarKernelNeg_one_eq_unnormGammaDensity {γ θ lam x : ℝ}
    (hγθ : 0 < γ + θ) (hx : 0 < x) :
    prabhakarKernelNeg 1 (γ + θ) (γ + θ / 1) lam x = unnormGammaDensity (γ + θ) lam x ∧
      unnormGammaDensity (γ + θ) lam x =
        ∫ t, unnormGammaDensity (γ + θ) lam t ∂(oneSidedStableMeasure 1 x) := by
  refine ⟨?_, ?_⟩
  · rw [prabhakarKernelNeg_apply, div_one, Real.rpow_one,
      prabhakar_one_eq_gamma_inv_mul_exp hγθ, unnormGammaDensity_of_pos hx, neg_mul]
    ring
  · rw [oneSidedStableMeasure_one, integral_dirac]

/-! ### 3. Unrestricted Real and Complex Laplace Transforms -/

/-- Exponential integrability of `prabhakarKernelNeg α β γ lam` on $(0, \infty)$ across the entire
parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $\gamma > 0$, $\lambda \ge 0$, and
$s > 0$, without any radius restriction $\lambda < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_prabhakarKernelNeg {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * prabhakarKernelNeg α β γ lam x)
      (Ioi (0 : ℝ)) volume := by
  by_cases hdirac : α = 1 ∧ α * γ = β
  · rcases hdirac with ⟨rfl, hβ_eq⟩
    rw [one_mul] at hβ_eq
    subst hβ_eq
    refine (integrableOn_exp_neg_mul_unnormGammaDensity hγ hlam hs).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have h1 := (prabhakarKernelNeg_one_eq_unnormGammaDensity (γ := γ) (θ := 0) (lam := lam)
      (by simpa using hγ) hx).1
    simp only [add_zero, zero_div] at h1
    dsimp only
    rw [h1]
  · have hαβ : α = 1 → α * γ < β := fun h1 ↦ lt_of_le_of_ne hβ fun heq ↦ hdirac ⟨h1, heq⟩
    have hθ0 : -(α * γ) < (0 : ℝ) := neg_lt_zero.mpr (mul_pos hα0 hγ)
    refine (integrableOn_exp_neg_mul_rlMixture hα0 hα1 (sub_nonneg.mpr hβ)
      (fun h ↦ sub_pos.mpr (hαβ h)) hγ hlam hs).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have h1 := prabhakarKernelNeg_fourParam_eq_rlMixture (θ := 0) hα0 hα1 hβ hαβ hθ0 hlam hx
    simp only [add_zero, zero_div] at h1
    dsimp only
    rw [h1]

/-- Exact unilateral Laplace transform of `prabhakarKernelNeg α β γ lam` across the entire
parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $\gamma > 0$, $\lambda \ge 0$, and
$s > 0$:
$\int_0^\infty e^{-sx} \mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda)\,dx =
s^{\alpha \gamma - \beta} / (\lambda + s^\alpha)^\gamma$. -/
theorem laplace_prabhakarKernelNeg {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * prabhakarKernelNeg α β γ lam x =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  by_cases hdirac : α = 1 ∧ α * γ = β
  · rcases hdirac with ⟨rfl, hβ_eq⟩
    rw [one_mul] at hβ_eq
    subst hβ_eq
    have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * prabhakarKernelNeg 1 γ γ lam x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * unnormGammaDensity γ lam x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have h1 := (prabhakarKernelNeg_one_eq_unnormGammaDensity (γ := γ) (θ := 0) (lam := lam)
        (by simpa using hγ) hx).1
      simp only [add_zero, zero_div] at h1
      rw [h1]
    rw [hcongr, integral_exp_neg_mul_unnormGammaDensity hγ hlam hs, one_mul, sub_self,
      Real.rpow_zero, Real.rpow_one, Real.rpow_neg (by linarith), one_div]
  · have hαβ : α = 1 → α * γ < β := fun h1 ↦ lt_of_le_of_ne hβ fun heq ↦ hdirac ⟨h1, heq⟩
    have hθ0 : -(α * γ) < (0 : ℝ) := neg_lt_zero.mpr (mul_pos hα0 hγ)
    have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * prabhakarKernelNeg α β γ lam x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlMixture α (β - α * γ) γ lam x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have h1 := prabhakarKernelNeg_fourParam_eq_rlMixture (θ := 0) hα0 hα1 hβ hαβ hθ0 hlam hx
      simp only [add_zero, zero_div] at h1
      rw [h1]
    rw [hcongr, laplace_rlMixture hα0 hα1 (sub_nonneg.mpr hβ) (fun h ↦ sub_pos.mpr (hαβ h))
      hγ hlam hs, neg_sub]

/-- Exponential integrability of $x \mapsto e^{-sx} E_\alpha(-\lambda x^\alpha)$ on $(0, \infty)$
for all $0 < \alpha \le 1$, $\lambda \ge 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_mittagLefflerOneNeg {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-lam * x ^ α))
      (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_mul_prabhakarKernelNeg (β := 1) (γ := 1) hα0 hα1
    (by linarith) one_pos hlam hs).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [prabhakarKernelNeg_one_one]

/-- Exact real unilateral Laplace transform of $E_\alpha(-\lambda x^\alpha)$ for all
$0 < \alpha \le 1$, $\lambda \ge 0$, and $s > 0$:
$\int_0^\infty e^{-sx} E_\alpha(-\lambda x^\alpha)\,dx = s^{\alpha - 1} / (\lambda + s^\alpha)$. -/
theorem laplace_mittagLefflerOneNeg {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * Real.mittagLefflerOne α (-lam * x ^ α) =
      s ^ (α - 1) / (lam + s ^ α) := by
  have h := laplace_prabhakarKernelNeg (β := 1) (γ := 1) hα0 hα1 (by linarith) one_pos hlam hs
  simp only [mul_one, Real.rpow_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [prabhakarKernelNeg_one_one]

private lemma mittagLefflerOne_neg_mem_Icc {α u : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : 0 ≤ u) :
    0 ≤ Real.mittagLefflerOne α (-u) ∧ Real.mittagLefflerOne α (-u) ≤ 1 := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [Real.mittagLefflerOne_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  · have h1 : Real.mittagLefflerOne α (-u) = rlMixture α (1 - α) 1 u 1 := by
      have h := prabhakarKernelNeg_fourParam_eq_rlMixture (α := α) (β := 1) (γ := 1) (θ := 0)
        hα0 hlt.le (by linarith) (fun h ↦ absurd h hlt.ne) (by linarith) hu one_pos
      simpa only [add_zero, zero_div, mul_one, prabhakarKernelNeg_at_one,
        prabhakar_one_one_eq_mittagLefflerOne] using h
    have h0 : rlMixture α (1 - α) 1 0 1 = 1 := by
      have h := prabhakarKernelNeg_fourParam_eq_rlMixture (α := α) (β := 1) (γ := 1) (θ := 0)
        hα0 hlt.le (by linarith) (fun h ↦ absurd h hlt.ne) (by linarith) le_rfl one_pos
      simpa only [add_zero, zero_div, mul_one, prabhakarKernelNeg_at_one,
        prabhakar_one_one_eq_mittagLefflerOne, neg_zero, Real.mittagLefflerOne_zero] using h.symm
    rw [h1]
    refine ⟨rlMixture_nonneg hlt.le (by linarith) (fun h ↦ absurd h hlt.ne) one_pos u 1, ?_⟩
    refine le_of_le_of_eq ?_ h0
    rw [rlMixture_def, rlMixture_def]
    refine setIntegral_mono_on
      (integrableOn_rlStable_mul_unnormGammaDensity hα0 hlt.le (by linarith)
        (fun h ↦ absurd h hlt.ne) one_pos hu one_pos)
      (integrableOn_rlStable_mul_unnormGammaDensity hα0 hlt.le (by linarith)
        (fun h ↦ absurd h hlt.ne) one_pos le_rfl one_pos)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (rlStable_nonneg hlt.le (by linarith) (fun h ↦ absurd h hlt.ne) ht 1)
    rw [unnormGammaDensity_of_pos ht, unnormGammaDensity_of_pos ht, zero_mul, neg_zero,
      Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma cpow_re_pos_of_re_pos {α : ℝ} {z : ℂ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hz : 0 < z.re) :
    0 < (z ^ (α : ℂ)).re := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
  have him : (Complex.log z * (α : ℂ)).im = z.arg * α := by
    simp [Complex.mul_im, Complex.log_im]
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have harg_mul : |z.arg * α| < Real.pi / 2 := by
    calc |z.arg * α| = |z.arg| * α := by rw [abs_mul, abs_of_pos hα0]
      _ ≤ |z.arg| * 1 := mul_le_mul_of_nonneg_left hα1 (abs_nonneg _)
      _ < Real.pi / 2 := by linarith
  have hcos : 0 < Real.cos (z.arg * α) :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp harg_mul).1, (abs_lt.mp harg_mul).2⟩
  rw [him]
  exact mul_pos (Real.exp_pos _) hcos

/-- Complex exponential integrability of $x \mapsto e^{-sx} E_\alpha(-\lambda x^\alpha)$ on
$(0, \infty)$ for $0 < \alpha \le 1$, $\lambda \ge 0$, and $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 0$. -/
theorem integrableOn_cexp_neg_mul_mittagLefflerOneNeg {α lam : ℝ} {s : ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hs : 0 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * (Real.mittagLefflerOne α (-lam * x ^ α) : ℂ))
      (Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)) * (Real.mittagLefflerOne α (-lam * x ^ α) : ℂ))
      (Ioi (0 : ℝ)) := by
    refine (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * (x : ℂ))).continuousOn.mul ?_
    refine Complex.continuous_ofReal.continuousOn.comp
      ((Real.contDiff_mittagLefflerOne hα0).continuous.continuousOn.comp ?_ (mapsTo_univ _ _))
      (mapsTo_univ _ _)
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hs).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hu : 0 ≤ lam * x ^ α := mul_nonneg hlam (Real.rpow_nonneg hx.le α)
  obtain ⟨hml0, hml1⟩ := mittagLefflerOne_neg_mem_Icc hα0 hα1 (u := lam * x ^ α) hu
  have hneg : -lam * x ^ α = -(lam * x ^ α) := by ring
  rw [hneg, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hml0, sub_self,
    Real.rpow_zero, one_mul]
  have hre : (-s * (x : ℂ)).re = -(s.re * x) := by simp
  rw [hre]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hml1

/-- Complex open-right-half-plane Laplace transform of $E_\alpha(-\lambda x^\alpha)$ for
$0 < \alpha \le 1$, $\lambda \ge 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$:
$\int_0^\infty e^{-sx} E_\alpha(-\lambda x^\alpha)\,dx = s^{\alpha - 1} / (\lambda + s^\alpha)$. -/
theorem laplace_cexp_mittagLefflerOneNeg {α lam : ℝ} {s : ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hs : 0 < s.re) :
    ∫ x in Ioi (0 : ℝ),
      Complex.exp (-s * (x : ℂ)) * (Real.mittagLefflerOne α (-lam * x ^ α) : ℂ) =
      s ^ ((α : ℂ) - 1) / ((lam : ℂ) + s ^ (α : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun x ↦ Real.mittagLefflerOne α (-lam * x ^ α)
  let K : ℂ → ℝ → ℂ := fun z x ↦ Complex.exp (-z * (x : ℂ)) * (f x : ℂ)
  let F : ℂ → ℂ := fun z ↦ ∫ x : ℝ, K z x ∂μ
  let G : ℂ → ℂ := fun z ↦ z ^ ((α : ℂ) - 1) / ((lam : ℂ) + z ^ (α : ℂ))
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf_cont : ContinuousOn (fun x : ℝ ↦ (f x : ℂ)) (Ioi (0 : ℝ)) := by
    refine Complex.continuous_ofReal.continuousOn.comp
      ((Real.contDiff_mittagLefflerOne hα0).continuous.continuousOn.comp ?_ (mapsTo_univ _ _))
      (mapsTo_univ _ _)
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')
  have hmeas_K : ∀ z : ℂ, AEStronglyMeasurable (K z) μ := fun z ↦
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).continuousOn.mul
      hf_cont).aestronglyMeasurable measurableSet_Ioi
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let S : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
    have hS_nhds : S ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀_pos)
    let bound : ℝ → ℝ := fun x ↦ x ^ ((2 : ℝ) - 1) * Real.exp (-(z₀.re / 2 * x))
    have hbound_int : Integrable bound μ :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_two (half_pos hz₀_pos)
    have hint₀ : Integrable (K z₀) μ :=
      integrableOn_cexp_neg_mul_mittagLefflerOneNeg hα0 hα1 hlam hz₀_pos
    let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) * (Complex.exp (-z * (x : ℂ)) * (f x : ℂ))
    have hmeas' : AEStronglyMeasurable (F' z₀) μ :=
      (((by fun_prop : Continuous fun x : ℝ ↦
          -(x : ℂ) * Complex.exp (-z₀ * (x : ℂ))).continuousOn.mul
        hf_cont).aestronglyMeasurable measurableSet_Ioi).congr
        (ae_of_all _ fun x ↦ by dsimp only [F', Pi.mul_apply]; ring)
    have hderiv_le : ∀ᵐ x ∂μ, ∀ z ∈ S, ‖F' z x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z
        (hz : z₀.re / 2 < z.re)
      have hu : 0 ≤ lam * x ^ α := mul_nonneg hlam (Real.rpow_nonneg hx.le α)
      obtain ⟨hml0, hml1⟩ := mittagLefflerOne_neg_mem_Icc hα0 hα1 hu
      have hfx : f x = Real.mittagLefflerOne α (-(lam * x ^ α)) := by
        dsimp only [f]
        ring_nf
      dsimp only [F', bound]
      rw [hfx, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_mul,
        Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hml0]
      have hre : (-z * (x : ℂ)).re = -(z.re * x) := by simp
      have hx1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
      rw [hre, hx1]
      calc x * (Real.exp (-(z.re * x)) * Real.mittagLefflerOne α (-(lam * x ^ α)))
          ≤ x * (Real.exp (-(z.re * x)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hml1 (Real.exp_pos _).le) hx.le
        _ ≤ x * Real.exp (-(z₀.re / 2 * x)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx.le
    have hderiv : ∀ᵐ x ∂μ, ∀ z ∈ S, HasDerivAt (fun z : ℂ ↦ K z x) (F' z x) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ z _
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (x : ℂ)) (-(x : ℂ)) z :=
        (((hasDerivAt_id z).neg).mul_const (x : ℂ)).congr_deriv (by ring)
      refine (hlin.cexp.mul_const (f x : ℂ)).congr_deriv ?_
      dsimp only [F']
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F') hS_nhds
      (Eventually.of_forall hmeas_K) hint₀ hmeas' hderiv_le hbound_int
      hderiv).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
    intro z hz
    have hden_re : 0 < ((lam : ℂ) + z ^ (α : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [cpow_re_pos_of_re_pos hα0 hα1 hz]
    have hden_ne : (lam : ℂ) + z ^ (α : ℂ) ≠ 0 := fun h ↦ by simp [h] at hden_re
    exact ((differentiableAt_id.cpow_const (Or.inl hz)).div
      ((differentiableAt_const (lam : ℂ)).add (differentiableAt_id.cpow_const (Or.inl hz)))
      hden_ne).differentiableWithinAt
  have hF_anal : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := hF_diff.analyticOnNhd hU_open
  have hG_anal : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hU_open
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1_mem : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := by
    intro r hr
    dsimp only [F, G, K, μ]
    have hcongr : ∫ x : ℝ in Ioi 0, Complex.exp (-(r : ℂ) * (x : ℂ)) * (f x : ℂ) =
        ((∫ x : ℝ in Ioi 0, Real.exp (-(r * x)) * f x : ℝ) : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioi
        (g := fun x : ℝ ↦ ((Real.exp (-(r * x)) * f x : ℝ) : ℂ)) fun x _ ↦ ?_).trans
        integral_ofReal
      simp [Complex.ofReal_exp, neg_mul]
    rw [hcongr, laplace_mittagLefflerOneNeg hα0 hα1 hlam hr, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_cpow hr.le, Complex.ofReal_cpow hr.le, Complex.ofReal_sub,
      Complex.ofReal_one]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact hF_anal.eqOn_of_preconnected_of_frequently_eq hG_anal hpre h1_mem hfreq hs

end Papers.arxiv_2304_00526
