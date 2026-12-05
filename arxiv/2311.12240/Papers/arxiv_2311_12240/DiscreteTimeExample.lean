module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Dahlenburg, G. Pagnini, "Sturm-Liouville
   systems for the survival probability in first-passage time problems", arXiv:2311.12240 (v1),
   https://arxiv.org/abs/2311.12240v1, DOI: https://doi.org/10.1098/rspa.2023.0485. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.SturmLiouville.SchrodingerKernel
public import Papers.arxiv_2311_12240.SturmLiouville

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Discrete-Time Random Walk Example with Exponential Jump Kernel

Formalization of Section 3 of Dahlenburg & Pagnini (`arXiv:2311.12240v1`):
- The normalized two-sided exponential (Laplace) jump kernel `k(x) = \frac{1}{2} e^{-|x|}`, its
  normalization, diagonal derivative jump (`p(z) = 1`), and Sturm--Liouville potential
  (`q(z) = -1`).
- The survival probability generating function `\overline{\phi}(\xi, u) = \sum_{n=0}^\infty
  u^n \phi_n(\xi)` (`\eqref{genfun}`) and its Fredholm/Wiener--Hopf equation (`\eqref{WHgenfun}`).
- Direct Wiener--Hopf / residue solution (`\eqref{lambda_d_not_uni}`–`\eqref{bound_infty}`),
  boundedness selection of the unknown boundary constant (`\eqref{eq:C}`), explicit generating
  function `\overline{\phi}_+(\xi, u)` (`\eqref{lambda_d_uni}`), boundary conditions
  (`\eqref{SA_bound}`–`\eqref{bound_infty}`), and direct integral verification.
- Sturm--Liouville differential equation (`\eqref{eq:exp}`, `\eqref{SLS_exp4a}`) and Laplace
  transform solution (`\eqref{SLS_exp4b}`–`\eqref{SLS_exp4c}`).

## Main declarations

- `Papers.arxiv_2311_12240.expKernel`: exponential jump density `k(x) = \frac{1}{2} e^{-|x|}`.
- `Papers.arxiv_2311_12240.expKernel_hasKernelDerivJump` and
  `Papers.arxiv_2311_12240.expKernel_sturmLiouvilleOp_eq_zero`: Sturm--Liouville parameters
  `p(z) = 1` and `q(z) = -1`.
- `Papers.arxiv_2311_12240.dtrwGenFun`: survival probability generating function
  `\overline{\phi}(\xi, u)`.
- `Papers.arxiv_2311_12240.dtrwGenFunSol`: unique bounded generating function
  `\overline{\phi}_+(\xi, u) = \frac{\sqrt{1-u}-1}{1-u} e^{-\sqrt{1-u}\xi} + \frac{1}{1-u}`
  (`\eqref{lambda_d_uni}`).
- `Papers.arxiv_2311_12240.dtrwGenFunSol_solves_wienerHopf`: direct verification of
  `\eqref{WHgenfun}`.
- `Papers.arxiv_2311_12240.dtrwGenFunSol_ode`, `Papers.arxiv_2311_12240.laplace_dtrw_ode_eq`,
  and `Papers.arxiv_2311_12240.laplace_dtrwGenFunSol_eq`: Sturm--Liouville and Laplace
  transform derivation (`\eqref{SLS_exp4a}`–`\eqref{SLS_exp4c}`).

## Source correspondence

`manuscript.tex`:
- `\eqref{genfun}`, `\eqref{WHgenfun}`: `dtrwGenFun`, `dtrwGenFun_eq_one_add`,
  `dtrwGenFun_satisfies_wienerHopf`.
- `\eqref{lambda_d_not_uni}`, `\eqref{bounded}`, `\eqref{eq:C}`, `\eqref{lambda_d_uni}`:
  `dtrwResIntegrand`, `tendsto_mul_dtrwResIntegrand_zero`,
  `tendsto_mul_dtrwResIntegrand_posPole`, `tendsto_mul_dtrwResIntegrand_negPole`,
  `dtrw_residue_sum_eq`, `dtrw_bounded_determines_const`, `dtrwGenFunSol`.
- `\eqref{SA_bound}`, `\eqref{bound_infty}`: `dtrwGenFunSol_zero`, `deriv_dtrwGenFunSol_zero`,
  `tendsto_dtrwGenFunSol_atTop`, `tsum_centralBinomProb_eq_dtrwGenFunSol_zero`.
- `\eqref{eq:exp}`, `\eqref{SLS_exp4a}`, `\eqref{SLS_exp4b}`, `\eqref{SLS_exp4bb}`,
  `\eqref{SLS_exp4c}`: `expKernel_sturmLiouville_step`, `dtrwGenFun_ode_of_step`,
  `dtrwGenFunSol_ode`, `laplace_dtrw_ode_eq`, `laplace_dtrw_ode_eq_of_boundaryCond`,
  `laplace_dtrwGenFunSol_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter LaplaceTransform MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2311_12240

section ExponentialKernel

/-- Normalized two-sided exponential jump distribution `k(x) = \frac{1}{2} e^{-|x|}`
(`MeasureTheory.helmholtzKernel1D 1 x`). -/
noncomputable def expKernel (x : ℝ) : ℝ :=
  MeasureTheory.helmholtzKernel1D 1 x

/-- Explicit formula `expKernel x = \frac{1}{2} e^{-|x|}`. -/
theorem expKernel_def (x : ℝ) :
    expKernel x = Real.exp (-|x|) / 2 := by
  rw [expKernel, helmholtzKernel1D_def, neg_one_mul, div_eq_mul_inv, mul_comm]
  norm_num

theorem expKernel_nonneg (x : ℝ) : 0 ≤ expKernel x :=
  helmholtzKernel1D_nonneg zero_le_one x

theorem expKernel_pos (x : ℝ) : 0 < expKernel x :=
  helmholtzKernel1D_pos zero_lt_one x

theorem expKernel_neg (x : ℝ) : expKernel (-x) = expKernel x :=
  helmholtzKernel1D_neg 1 x

theorem continuous_expKernel : Continuous expKernel :=
  continuous_helmholtzKernel1D 1

theorem integrable_expKernel : Integrable expKernel volume :=
  memLp_one_iff_integrable.mp (memLp_helmholtzKernel1D zero_lt_one le_rfl)

/-- Normalization `\int_{\mathbb{R}} k(x) \, dx = 1` for `k(x) = \frac{1}{2} e^{-|x|}`. -/
theorem integral_expKernel : ∫ x : ℝ, expKernel x = 1 := by
  have hdef : expKernel = fun x : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp (-1 * |x|) := by
    ext x; rw [expKernel, helmholtzKernel1D_def]; norm_num
  rw [hdef, integral_const_mul, integral_exp_neg_mul_abs zero_lt_one]
  norm_num

/-- `expKernel (z - \xi)` coincides with `symmKernel (fun r ↦ \frac{1}{2} e^{-r}) z \xi`. -/
theorem expKernel_sub_eq_symmKernel (z ξ : ℝ) :
    expKernel (z - ξ) = symmKernel (fun r ↦ Real.exp (-r) / 2) z ξ := by
  rw [expKernel_def, symmKernel_def]

/-- Right-hand derivative limit at `0` for `\kappa(r) = \frac{1}{2} e^{-r}`. -/
theorem expKernel_tendsto_right_zero :
    Tendsto (fun r : ℝ ↦ -Real.exp (-r) / 2) (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2)) := by
  have hc : Continuous (fun r : ℝ ↦ -Real.exp (-r) / 2) :=
    ((Real.continuous_exp.comp continuous_neg).neg).div_const 2
  have ht : Tendsto (fun r : ℝ ↦ -Real.exp (-r) / 2) (𝓝 (0 : ℝ)) (𝓝 (-1 / 2)) := by
    have h0 : (-Real.exp (-(0 : ℝ)) / 2 : ℝ) = -1 / 2 := by norm_num
    exact h0 ▸ hc.continuousAt
  exact ht.mono_left nhdsWithin_le_nhds

/-- Diagonal derivative jump discontinuity (`\eqref{discontinuity}`) for the exponential kernel
`k(z, \xi) = \frac{1}{2} e^{-|z - \xi|}`, yielding `p(z) = 1`. -/
noncomputable def expKernel_hasKernelDerivJump (ξ : ℝ) :
    HasKernelDerivJump (symmKernel (fun r ↦ Real.exp (-r) / 2)) (fun _ ↦ 1) ξ where
  k'_ξ z := Real.sign (z - ξ) * (-Real.exp (-|z - ξ|) / 2)
  k'_right := -1 / 2
  k'_left := -(-1 / 2)
  cont_k :=
    (symmKernel_hasKernelDerivJump
      (κ := fun r ↦ Real.exp (-r) / 2) (κ' := fun r ↦ -Real.exp (-r) / 2) (κ'₀ := -1 / 2)
      ((Real.continuous_exp.comp continuous_neg).div_const 2).continuousOn
      (((Real.continuous_exp.comp continuous_neg).neg).div_const 2).continuousOn
      (fun r _ ↦ ((hasDerivAt_neg r).exp.div_const (2 : ℝ)).congr_deriv (by ring))
      expKernel_tendsto_right_zero (by norm_num) ξ).cont_k
  cont_k' :=
    (symmKernel_hasKernelDerivJump
      (κ := fun r ↦ Real.exp (-r) / 2) (κ' := fun r ↦ -Real.exp (-r) / 2) (κ'₀ := -1 / 2)
      ((Real.continuous_exp.comp continuous_neg).div_const 2).continuousOn
      (((Real.continuous_exp.comp continuous_neg).neg).div_const 2).continuousOn
      (fun r _ ↦ ((hasDerivAt_neg r).exp.div_const (2 : ℝ)).congr_deriv (by ring))
      expKernel_tendsto_right_zero (by norm_num) ξ).cont_k'
  hasDeriv_k :=
    (symmKernel_hasKernelDerivJump
      (κ := fun r ↦ Real.exp (-r) / 2) (κ' := fun r ↦ -Real.exp (-r) / 2) (κ'₀ := -1 / 2)
      ((Real.continuous_exp.comp continuous_neg).div_const 2).continuousOn
      (((Real.continuous_exp.comp continuous_neg).neg).div_const 2).continuousOn
      (fun r _ ↦ ((hasDerivAt_neg r).exp.div_const (2 : ℝ)).congr_deriv (by ring))
      expKernel_tendsto_right_zero (by norm_num) ξ).hasDeriv_k
  tendsto_right :=
    (symmKernel_hasKernelDerivJump
      (κ := fun r ↦ Real.exp (-r) / 2) (κ' := fun r ↦ -Real.exp (-r) / 2) (κ'₀ := -1 / 2)
      ((Real.continuous_exp.comp continuous_neg).div_const 2).continuousOn
      (((Real.continuous_exp.comp continuous_neg).neg).div_const 2).continuousOn
      (fun r _ ↦ ((hasDerivAt_neg r).exp.div_const (2 : ℝ)).congr_deriv (by ring))
      expKernel_tendsto_right_zero (by norm_num) ξ).tendsto_right
  tendsto_left :=
    (symmKernel_hasKernelDerivJump
      (κ := fun r ↦ Real.exp (-r) / 2) (κ' := fun r ↦ -Real.exp (-r) / 2) (κ'₀ := -1 / 2)
      ((Real.continuous_exp.comp continuous_neg).div_const 2).continuousOn
      (((Real.continuous_exp.comp continuous_neg).neg).div_const 2).continuousOn
      (fun r _ ↦ ((hasDerivAt_neg r).exp.div_const (2 : ℝ)).congr_deriv (by ring))
      expKernel_tendsto_right_zero (by norm_num) ξ).tendsto_left
  p_ne_zero := by norm_num
  jump_eq := by norm_num

@[simp]
theorem expKernel_hasKernelDerivJump_k'_ξ (ξ z : ℝ) :
    (expKernel_hasKernelDerivJump ξ).k'_ξ z =
      Real.sign (z - ξ) * (-Real.exp (-|z - ξ|) / 2) :=
  rfl

/-- Off-diagonal Sturm--Liouville equation (`\eqref{Lk}`) for
`k(z, \xi) = \frac{1}{2} e^{-|z - \xi|}` with `p(z) = 1` and `q(z) = -1`:
`\mathcal{L}[k(\cdot, \xi)](z) = 0` for `z \ne \xi`. -/
theorem expKernel_sturmLiouvilleOp_eq_zero {z ξ : ℝ} (hne : z ≠ ξ) :
    sturmLiouvilleOp (fun _ ↦ 1) (fun _ ↦ -1)
      (fun x ↦ symmKernel (fun r ↦ Real.exp (-r) / 2) x ξ) z = 0 := by
  rw [sturmLiouvilleOp_def]
  simp only [one_mul]
  let k_ξ : ℝ → ℝ := fun x ↦ symmKernel (fun r ↦ Real.exp (-r) / 2) x ξ
  let k'_ξ : ℝ → ℝ := fun x ↦ Real.sign (x - ξ) * (-Real.exp (-|x - ξ|) / 2)
  have hderiv_near : ∀ᶠ x in 𝓝 z, deriv k_ξ x = k'_ξ x := by
    filter_upwards [eventually_ne_nhds hne] with x hx
    have hd : HasDerivAt k_ξ (k'_ξ x) x := by
      refine hasDerivAt_symmKernel_of_ne (κ := fun r ↦ Real.exp (-r) / 2)
        (κ' := fun r ↦ -Real.exp (-r) / 2) hx ?_
      refine (((hasDerivAt_neg |x - ξ|).exp).div_const (2 : ℝ)).congr_deriv ?_
      ring
    exact hd.deriv
  have hd2 : HasDerivAt (deriv k_ξ) (k_ξ z) z := by
    have hd_k' : HasDerivAt k'_ξ (k_ξ z) z := by
      rcases lt_trichotomy z ξ with hlt | rfl | hgt
      · have hev : k'_ξ =ᶠ[𝓝 z] fun x ↦ Real.exp (x - ξ) / 2 := by
          filter_upwards [eventually_lt_nhds hlt] with x hx
          have hneg : x - ξ < 0 := sub_neg.mpr hx
          simp [k'_ξ, Real.sign_of_neg hneg, abs_of_neg hneg]
          ring
        have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (x - ξ) / 2)
            (Real.exp (z - ξ) / 2) z := by
          simpa using (((hasDerivAt_id' z).sub_const ξ).exp).div_const (2 : ℝ)
        have hval : Real.exp (z - ξ) / 2 = k_ξ z := by
          have hneg : z - ξ < 0 := sub_neg.mpr hlt
          simp [k_ξ, symmKernel_def, abs_of_neg hneg]
        rw [hval] at hd_exp
        exact hd_exp.congr_of_eventuallyEq hev
      · exact (hne rfl).elim
      · have hev : k'_ξ =ᶠ[𝓝 z] fun x ↦ -Real.exp (-(x - ξ)) / 2 := by
          filter_upwards [eventually_gt_nhds hgt] with x hx
          have hpos : 0 < x - ξ := sub_pos.mpr hx
          simp [k'_ξ, Real.sign_of_pos hpos, abs_of_pos hpos]
        have hd_exp : HasDerivAt (fun x : ℝ ↦ -Real.exp (-(x - ξ)) / 2)
            (Real.exp (-(z - ξ)) / 2) z := by
          have h1 : HasDerivAt (fun x : ℝ ↦ -(x - ξ)) (-1) z :=
            ((hasDerivAt_id' z).sub_const ξ).neg
          convert (h1.exp.neg).div_const (2 : ℝ) using 1
          ring
        have hval : Real.exp (-(z - ξ)) / 2 = k_ξ z := by
          have hpos : 0 < z - ξ := sub_pos.mpr hgt
          simp [k_ξ, symmKernel_def, abs_of_pos hpos]
        rw [hval] at hd_exp
        exact hd_exp.congr_of_eventuallyEq hev
    exact hd_k'.congr_of_eventuallyEq hderiv_near
  rw [hd2.deriv]
  ring

/-- Sturm--Liouville step ODE (`\eqref{eq:exp}`) for the exponential jump kernel:
`\phi''_{n+1}(z) - \phi_{n+1}(z) = -\phi_n(z)`. -/
theorem expKernel_sturmLiouville_step {ϕ_next ϕ_curr : ℝ → ℝ} {z : ℝ}
    (hL : sturmLiouvilleOp (fun _ ↦ 1) (fun _ ↦ -1) ϕ_next z = -ϕ_curr z) :
    deriv (deriv ϕ_next) z - ϕ_next z = -ϕ_curr z := by
  rw [sturmLiouvilleOp_def] at hL
  simp only [one_mul] at hL
  linarith

end ExponentialKernel

/-! ### 1. Generating function and Fredholm/Wiener--Hopf equation
(`\eqref{genfun}`–`\eqref{WHgenfun}`) -/

section GeneratingFunction

/-- Discrete-time survival probability generating function
`\overline{\phi}(\xi, u) = \sum_{n=0}^\infty u^n \phi_n(\xi)` (`\eqref{genfun}`). -/
noncomputable def dtrwGenFun (ϕ : ℕ → ℝ → ℝ) (ξ u : ℝ) : ℝ :=
  ∑' n : ℕ, u ^ n * ϕ n ξ

/-- Definitional expansion of `dtrwGenFun`. -/
theorem dtrwGenFun_def (ϕ : ℕ → ℝ → ℝ) (ξ u : ℝ) :
    dtrwGenFun ϕ ξ u = ∑' n : ℕ, u ^ n * ϕ n ξ :=
  rfl

/-- Splitting off the `n = 0` term `\overline{\phi}(\xi, u) = 1 + \sum_{n=1}^\infty u^n \phi_n(\xi)`
(`\eqref{genfun}`). -/
theorem dtrwGenFun_eq_one_add {ϕ : ℕ → ℝ → ℝ} {ξ u : ℝ} (h0 : ϕ 0 ξ = 1)
    (hsum : Summable (fun n : ℕ ↦ u ^ n * ϕ n ξ)) :
    dtrwGenFun ϕ ξ u = 1 + ∑' n : ℕ, u ^ (n + 1) * ϕ (n + 1) ξ := by
  rw [dtrwGenFun_def, hsum.tsum_eq_zero_add]
  simp [h0]

/-- Integral equation (`\eqref{WHgenfun}`) satisfied by the generating function:
`\overline{\phi}(\xi, u) = 1 + u \int_0^\infty k(z - \xi) \overline{\phi}(z, u) \, dz`. -/
theorem dtrwGenFun_satisfies_wienerHopf {k : ℝ → ℝ} {ϕ : ℕ → ℝ → ℝ} {ξ u : ℝ}
    (hξ : ξ ∈ Ioi (0 : ℝ))
    (hwh : IsWienerHopfSurvivalSeq k ϕ)
    (hsum_ξ : Summable (fun n : ℕ ↦ u ^ n * ϕ n ξ))
    (hint_n : ∀ n : ℕ, IntegrableOn (fun z ↦ u ^ n * (k (z - ξ) * ϕ n z)) (Ioi 0) volume)
    (hsum_int : Summable (fun n : ℕ ↦ ∫ z in Ioi (0 : ℝ), ‖u ^ n * (k (z - ξ) * ϕ n z)‖)) :
    dtrwGenFun ϕ ξ u = 1 + u * ∫ z in Ioi (0 : ℝ), k (z - ξ) * dtrwGenFun ϕ z u := by
  rw [dtrwGenFun_eq_one_add (hwh.1 ξ hξ) hsum_ξ]
  congr 1
  have hstep : ∑' n : ℕ, u ^ (n + 1) * ϕ (n + 1) ξ =
      u * ∑' n : ℕ, ∫ z in Ioi (0 : ℝ), u ^ n * (k (z - ξ) * ϕ n z) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hwh.2 n ξ hξ, wienerHopfStep_def, pow_succ, mul_comm (u ^ n) u, mul_assoc,
      ← integral_const_mul]
  rw [hstep]
  congr 1
  have hne_top :
      (∑' n : ℕ, ∫⁻ z in Ioi (0 : ℝ), ‖u ^ n * (k (z - ξ) * ϕ n z)‖ₑ) ≠ ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_n _)]
    exact hsum_int.tsum_ofReal_lt_top.ne
  rw [← integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) hne_top]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [dtrwGenFun_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

end GeneratingFunction

/-! ### 2. Residue expansion, boundedness selection, and closed-form solution -/

section DirectSolution

/-- Complex integrand in the Fourier inversion formula (`\eqref{lambda_d_not_uni}`) for the
discrete-time exponential walk, with `c0` representing `C \, \overline{\phi}_-(0, u)`. -/
noncomputable def dtrwResIntegrand (c0 u ξ ω : ℂ) : ℂ :=
  c0 * (Complex.I + ω) * Complex.exp (-Complex.I * ω * ξ) / (1 + ω ^ 2 - u) -
    (1 + ω ^ 2) * Complex.exp (-Complex.I * ω * ξ) / (ω * (1 + ω ^ 2 - u))

/-- Simple-pole residue at `\omega = 0` of `dtrwResIntegrand`. -/
noncomputable def dtrwResZero (u : ℝ) : ℝ :=
  -1 / (1 - u)

/-- Simple-pole residue at `\omega = +i\sqrt{1 - u}` of `dtrwResIntegrand`. -/
noncomputable def dtrwResPosPole (c0 u ξ : ℝ) : ℝ :=
  (c0 / 2) * ((1 + √(1 - u)) * Real.exp (√(1 - u) * ξ) / √(1 - u)) -
    u * Real.exp (√(1 - u) * ξ) / (2 * (u - 1))

/-- Simple-pole residue at `\omega = -i\sqrt{1 - u}` of `dtrwResIntegrand`. -/
noncomputable def dtrwResNegPole (c0 u ξ : ℝ) : ℝ :=
  (c0 / 2) * ((√(1 - u) - 1) * Real.exp (-√(1 - u) * ξ) / √(1 - u)) -
    u * Real.exp (-√(1 - u) * ξ) / (2 * (u - 1))

/-- Residue limit at the simple pole `\omega = 0`:
`\lim_{\omega \to 0} \omega \, F(\omega) = -\frac{1}{1 - u}`. -/
theorem tendsto_mul_dtrwResIntegrand_zero {c0 u ξ : ℝ} (hu : u ≠ 1) :
    Tendsto (fun ω : ℂ ↦ ω * dtrwResIntegrand (c0 : ℂ) (u : ℂ) (ξ : ℂ) ω)
      (𝓝[≠] 0) (𝓝 ((dtrwResZero u : ℝ) : ℂ)) := by
  have h1u : (1 : ℂ) - (u : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.symm)
  let g : ℂ → ℂ := fun ω ↦
    (c0 : ℂ) * (Complex.I + ω) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) * ω /
      (1 + ω ^ 2 - (u : ℂ)) -
      (1 + ω ^ 2) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) / (1 + ω ^ 2 - (u : ℂ))
  have hg_cont : ContinuousAt g 0 := by
    dsimp only [g]
    have hden0 : (1 : ℂ) + 0 ^ 2 - (u : ℂ) ≠ 0 := by simpa using h1u
    fun_prop (disch := assumption)
  have hg0 : g 0 = ((dtrwResZero u : ℝ) : ℂ) := by
    simp [g, dtrwResZero]
    ring
  rw [← hg0]
  refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  dsimp only [g, dtrwResIntegrand]
  have hω' : ω ≠ 0 := hω
  field_simp [hω']

/-- Residue limit at the simple pole `\omega = +i\sqrt{1 - u}` (`\eqref{lambda_d_not_uni}`):
`\lim_{\omega \to i\sqrt{1-u}} (\omega - i\sqrt{1-u}) \, F(\omega) = \mathrm{dtrwResPosPole}`. -/
theorem tendsto_mul_dtrwResIntegrand_posPole {c0 u ξ : ℝ} (hu : u < 1) :
    let ω₀ : ℂ := Complex.I * (√(1 - u) : ℂ)
    Tendsto (fun ω : ℂ ↦ (ω - ω₀) * dtrwResIntegrand (c0 : ℂ) (u : ℂ) (ξ : ℂ) ω)
      (𝓝[≠] ω₀) (𝓝 ((dtrwResPosPole c0 u ξ : ℝ) : ℂ)) := by
  intro ω₀
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hω₀_ne : ω₀ ≠ 0 := mul_ne_zero Complex.I_ne_zero hα_ne
  have hden0 : ω₀ + ω₀ ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hω₀_ne
  let g : ℂ → ℂ := fun ω ↦
    ((c0 : ℂ) * (Complex.I + ω) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) -
      (1 + ω ^ 2) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) / ω) / (ω + ω₀)
  have hg_cont : ContinuousAt g ω₀ := by
    dsimp only [g]
    fun_prop (disch := assumption)
  have hfac : ∀ ω : ℂ, 1 + ω ^ 2 - (u : ℂ) = (ω - ω₀) * (ω + ω₀) := fun ω ↦ by
    have hα_sq_c : (α : ℂ) ^ 2 = 1 - (u : ℂ) := by exact_mod_cast hα_sq
    have hω₀_sq : ω₀ ^ 2 = -((α : ℂ) ^ 2) := by
      dsimp only [ω₀]; rw [mul_pow, Complex.I_sq]; ring
    calc 1 + ω ^ 2 - (u : ℂ) = ω ^ 2 + (1 - (u : ℂ)) := by ring
      _ = ω ^ 2 - ω₀ ^ 2 := by rw [← hα_sq_c, hω₀_sq]; ring
      _ = (ω - ω₀) * (ω + ω₀) := by ring
  have hg0 : g ω₀ = ((dtrwResPosPole c0 u ξ : ℝ) : ℂ) := by
    have hexp_eq : Complex.exp (-Complex.I * ω₀ * (ξ : ℂ)) = (Real.exp (α * ξ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      dsimp only [ω₀]; calc -Complex.I * (Complex.I * (α : ℂ)) * (ξ : ℂ)
          = -(Complex.I ^ 2) * (α : ℂ) * (ξ : ℂ) := by ring
        _ = ((α * ξ : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hω₀_sq : ω₀ ^ 2 = -((α : ℂ) ^ 2) := by
      dsimp only [ω₀]; rw [mul_pow, Complex.I_sq]; ring
    have hu_c : (u : ℂ) = 1 - (α : ℂ) ^ 2 := by
      have : (α : ℂ) ^ 2 = 1 - (u : ℂ) := by exact_mod_cast hα_sq
      linear_combination this
    have hu1_c : (u : ℂ) - 1 = -((α : ℂ) ^ 2) := by rw [hu_c]; ring
    dsimp only [g, dtrwResPosPole]
    rw [hexp_eq, hω₀_sq]
    dsimp only [ω₀]
    push_cast
    rw [show √(1 - u) = α from rfl, hu1_c, hu_c]
    field_simp [hα_ne, Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  rw [← hg0]
  refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hsub_ne : ω - ω₀ ≠ 0 := sub_ne_zero.mpr hω
  dsimp only [g, dtrwResIntegrand]
  rw [hfac ω]
  field_simp [hsub_ne]

/-- Residue limit at the simple pole `\omega = -i\sqrt{1 - u}` (`\eqref{lambda_d_not_uni}`):
`\lim_{\omega \to -i\sqrt{1-u}} (\omega + i\sqrt{1-u}) \, F(\omega) = \mathrm{dtrwResNegPole}`. -/
theorem tendsto_mul_dtrwResIntegrand_negPole {c0 u ξ : ℝ} (hu : u < 1) :
    let ω₁ : ℂ := -Complex.I * (√(1 - u) : ℂ)
    Tendsto (fun ω : ℂ ↦ (ω - ω₁) * dtrwResIntegrand (c0 : ℂ) (u : ℂ) (ξ : ℂ) ω)
      (𝓝[≠] ω₁) (𝓝 ((dtrwResNegPole c0 u ξ : ℝ) : ℂ)) := by
  intro ω₁
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hω₁_ne : ω₁ ≠ 0 := by
    dsimp only [ω₁]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hα_ne
  have hden0 : ω₁ + ω₁ ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hω₁_ne
  let g : ℂ → ℂ := fun ω ↦
    ((c0 : ℂ) * (Complex.I + ω) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) -
      (1 + ω ^ 2) * Complex.exp (-Complex.I * ω * (ξ : ℂ)) / ω) / (ω + ω₁)
  have hg_cont : ContinuousAt g ω₁ := by
    dsimp only [g]
    fun_prop (disch := assumption)
  have hfac : ∀ ω : ℂ, 1 + ω ^ 2 - (u : ℂ) = (ω - ω₁) * (ω + ω₁) := fun ω ↦ by
    have hα_sq_c : (α : ℂ) ^ 2 = 1 - (u : ℂ) := by exact_mod_cast hα_sq
    have hω₁_sq : ω₁ ^ 2 = -((α : ℂ) ^ 2) := by
      dsimp only [ω₁]; rw [mul_pow, neg_sq, Complex.I_sq]; ring
    calc 1 + ω ^ 2 - (u : ℂ) = ω ^ 2 + (1 - (u : ℂ)) := by ring
      _ = ω ^ 2 - ω₁ ^ 2 := by rw [← hα_sq_c, hω₁_sq]; ring
      _ = (ω - ω₁) * (ω + ω₁) := by ring
  have hg0 : g ω₁ = ((dtrwResNegPole c0 u ξ : ℝ) : ℂ) := by
    have hexp_eq : Complex.exp (-Complex.I * ω₁ * (ξ : ℂ)) = (Real.exp (-α * ξ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      dsimp only [ω₁]; calc -Complex.I * (-Complex.I * (α : ℂ)) * (ξ : ℂ)
          = (Complex.I ^ 2) * (α : ℂ) * (ξ : ℂ) := by ring
        _ = ((-α * ξ : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hω₁_sq : ω₁ ^ 2 = -((α : ℂ) ^ 2) := by
      dsimp only [ω₁]; rw [mul_pow, neg_sq, Complex.I_sq]; ring
    have hu_c : (u : ℂ) = 1 - (α : ℂ) ^ 2 := by
      have : (α : ℂ) ^ 2 = 1 - (u : ℂ) := by exact_mod_cast hα_sq
      linear_combination this
    have hu1_c : (u : ℂ) - 1 = -((α : ℂ) ^ 2) := by rw [hu_c]; ring
    dsimp only [g, dtrwResNegPole]
    rw [hexp_eq, hω₁_sq]
    dsimp only [ω₁]
    push_cast
    rw [show √(1 - u) = α from rfl, hu1_c, hu_c]
    field_simp [hα_ne, Complex.I_ne_zero]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  rw [← hg0]
  refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hsub_ne : ω - ω₁ ≠ 0 := sub_ne_zero.mpr hω
  dsimp only [g, dtrwResIntegrand]
  rw [hfac ω]
  field_simp [hsub_ne]

/-- Algebraic sum of the three simple-pole residues (`\eqref{lambda_d_not_uni}`). -/
theorem dtrw_residue_sum_eq (c0 u ξ : ℝ) :
    -(dtrwResZero u + dtrwResPosPole c0 u ξ + dtrwResNegPole c0 u ξ) =
      (-c0 / 2) *
        (((√(1 - u) - 1) * Real.exp (-√(1 - u) * ξ)) / √(1 - u) +
          ((1 + √(1 - u)) * Real.exp (√(1 - u) * ξ)) / √(1 - u)) +
      1 / (1 - u) + u * Real.exp (-√(1 - u) * ξ) / (2 * (u - 1)) +
      u * Real.exp (√(1 - u) * ξ) / (2 * (u - 1)) := by
  dsimp only [dtrwResZero, dtrwResPosPole, dtrwResNegPole]
  ring

/-- Boundedness at infinity (`\eqref{bounded}`) uniquely fixes
`C \, \overline{\phi}_-(0, u) = \frac{\sqrt{1 - u} - 1}{\sqrt{1 - u}}` (`\eqref{eq:C}`). -/
theorem dtrw_bounded_determines_const {c0 u L : ℝ} (hu : u < 1)
    (hbdd : Tendsto (fun ξ : ℝ ↦
      -(dtrwResZero u + dtrwResPosPole c0 u ξ + dtrwResNegPole c0 u ξ)) atTop (𝓝 L)) :
    c0 = (√(1 - u) - 1) / √(1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hu1_ne : u - 1 ≠ 0 := by linarith
  let A : ℝ := -(c0 / 2) * ((1 + α) / α) + u / (2 * (u - 1))
  let B : ℝ := -(c0 / 2) * ((α - 1) / α) + u / (2 * (u - 1))
  have hexpr : ∀ ξ : ℝ,
      -(dtrwResZero u + dtrwResPosPole c0 u ξ + dtrwResNegPole c0 u ξ) =
        A * Real.exp (α * ξ) + B * Real.exp (-α * ξ) + 1 / (1 - u) := fun ξ ↦ by
    dsimp only [A, B, dtrwResZero, dtrwResPosPole, dtrwResNegPole]
    ring
  have hA0 : A = 0 := by
    by_contra hAne
    have hmul_lim : Tendsto (fun ξ : ℝ ↦
        (-(dtrwResZero u + dtrwResPosPole c0 u ξ + dtrwResNegPole c0 u ξ)) *
          Real.exp (-α * ξ)) atTop (𝓝 0) := by
      have hneg_exp : Tendsto (fun ξ : ℝ ↦ Real.exp (-α * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos))
      simpa using hbdd.mul hneg_exp
    have hlim_A : Tendsto (fun ξ : ℝ ↦
        (-(dtrwResZero u + dtrwResPosPole c0 u ξ + dtrwResNegPole c0 u ξ)) *
          Real.exp (-α * ξ)) atTop (𝓝 A) := by
      have h1 : Tendsto (fun ξ : ℝ ↦ Real.exp (-2 * α * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have h2 : Tendsto (fun ξ : ℝ ↦ Real.exp (-α * ξ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos))
      have hcomb : Tendsto (fun ξ : ℝ ↦
          A + B * Real.exp (-2 * α * ξ) + (1 / (1 - u)) * Real.exp (-α * ξ))
          atTop (𝓝 A) := by
        simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul h1)).add
          (tendsto_const_nhds.mul h2)
      refine hcomb.congr fun ξ ↦ ?_
      rw [hexpr ξ]
      have he1 : Real.exp (α * ξ) * Real.exp (-α * ξ) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have he2 : Real.exp (-α * ξ) * Real.exp (-α * ξ) = Real.exp (-2 * α * ξ) := by
        rw [← Real.exp_add]; ring_nf
      calc A + B * Real.exp (-2 * α * ξ) + (1 / (1 - u)) * Real.exp (-α * ξ)
          = A * (Real.exp (α * ξ) * Real.exp (-α * ξ)) +
              B * (Real.exp (-α * ξ) * Real.exp (-α * ξ)) +
              (1 / (1 - u)) * Real.exp (-α * ξ) := by rw [he1, mul_one, he2]
        _ = (A * Real.exp (α * ξ) + B * Real.exp (-α * ξ) + 1 / (1 - u)) *
              Real.exp (-α * ξ) := by ring
    exact hAne (tendsto_nhds_unique hlim_A hmul_lim)
  dsimp only [A] at hA0
  have h1α : 1 + α ≠ 0 := by linarith
  have hc0 : c0 = u * α / ((u - 1) * (1 + α)) := by
    field_simp [hα_pos.ne', hu1_ne, h1α] at hA0 ⊢
    linarith
  rw [hc0]
  have hu_eq : u = (1 - α) * (1 + α) := by
    have : u = 1 - α ^ 2 := by linarith
    rw [this]; ring
  have hu1_eq : (1 - α) * (1 + α) - 1 = -α ^ 2 := by ring
  rw [hu_eq, hu1_eq]
  field_simp [hα_pos.ne', h1α]
  ring

/-- Unique bounded generating function of the survival probability for the discrete-time
random walk with exponential jump kernel (`\eqref{lambda_d_uni}`):
`\overline{\phi}_+(\xi, u) = \frac{\sqrt{1-u} - 1}{1 - u} e^{-\sqrt{1-u}\,\xi} + \frac{1}{1 - u}`.
-/
noncomputable def dtrwGenFunSol (u ξ : ℝ) : ℝ :=
  ((√(1 - u) - 1) / (1 - u)) * Real.exp (-√(1 - u) * ξ) + 1 / (1 - u)

/-- Definitional expansion of `dtrwGenFunSol`. -/
theorem dtrwGenFunSol_def (u ξ : ℝ) :
    dtrwGenFunSol u ξ =
      ((√(1 - u) - 1) / (1 - u)) * Real.exp (-√(1 - u) * ξ) + 1 / (1 - u) :=
  rfl

/-- Substituting `\eqref{eq:C}` into `\eqref{lambda_d_not_uni}` yields `dtrwGenFunSol`
(`\eqref{lambda_d_uni}`). -/
theorem dtrw_eq_dtrwGenFunSol_of_const {u : ℝ} (hu : u < 1) (ξ : ℝ) :
    -(dtrwResZero u + dtrwResPosPole ((√(1 - u) - 1) / √(1 - u)) u ξ +
        dtrwResNegPole ((√(1 - u) - 1) / √(1 - u)) u ξ) = dtrwGenFunSol u ξ := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hu1_ne : u - 1 ≠ 0 := by linarith
  dsimp only [dtrwResZero, dtrwResPosPole, dtrwResNegPole, dtrwGenFunSol]
  rw [show √(1 - u) = α from rfl]
  have hu_eq : u = 1 - α ^ 2 := by linarith
  have hu1_eq : u - 1 = -α ^ 2 := by linarith
  rw [hu1_eq, hu_eq]
  have hsub : 1 - (1 - α ^ 2) = α ^ 2 := by ring
  rw [hsub]
  field_simp [hα_pos.ne']
  ring

/-- Boundary value at `\xi = 0` (`\eqref{SA_bound}`):
`\overline{\phi}_+(0, u) = 1 / \sqrt{1 - u}`. -/
@[simp, grind =]
theorem dtrwGenFunSol_zero {u : ℝ} (hu : u < 1) :
    dtrwGenFunSol u 0 = (√(1 - u))⁻¹ := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hsq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hne : α ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
  rw [dtrwGenFunSol_def, mul_zero, Real.exp_zero, mul_one, show √(1 - u) = α from rfl, ← hsq]
  field_simp [hne]
  ring

/-- Derivative of `dtrwGenFunSol u` with respect to `\xi`. -/
theorem hasDerivAt_dtrwGenFunSol (u ξ : ℝ) :
    HasDerivAt (dtrwGenFunSol u)
      (-√(1 - u) * ((√(1 - u) - 1) / (1 - u)) * Real.exp (-√(1 - u) * ξ)) ξ := by
  have hd : HasDerivAt (fun x : ℝ ↦ -√(1 - u) * x) (-√(1 - u)) ξ := by
    simpa using (hasDerivAt_id' ξ).const_mul (-√(1 - u))
  have hcomp := (hd.exp.const_mul ((√(1 - u) - 1) / (1 - u))).add_const (1 / (1 - u))
  refine hcomp.congr_deriv ?_
  ring

/-- Boundary derivative at `\xi = 0` (`\eqref{SA_bound}`):
`\overline{\phi}'_+(0, u) = \frac{1 - \sqrt{1 - u}}{\sqrt{1 - u}}`. -/
theorem deriv_dtrwGenFunSol_zero {u : ℝ} (hu : u < 1) :
    deriv (dtrwGenFunSol u) 0 = (1 - √(1 - u)) / √(1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hsq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hne : α ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
  rw [(hasDerivAt_dtrwGenFunSol u 0).deriv, mul_zero, Real.exp_zero, mul_one,
    show √(1 - u) = α from rfl, ← hsq]
  field_simp [hne]
  ring

/-- Asymptotic limit at infinity (`\eqref{bound_infty}`):
`\lim_{\xi \to \infty} \overline{\phi}_+(\xi, u) = \frac{1}{1 - u}`. -/
theorem tendsto_dtrwGenFunSol_atTop {u : ℝ} (hu : u < 1) :
    Tendsto (dtrwGenFunSol u) atTop (𝓝 (1 / (1 - u))) := by
  have hα : 0 < √(1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (-√(1 - u) * ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
  have hlim := ((tendsto_const_nhds (x := ((√(1 - u) - 1) / (1 - u)))).mul hexp).add
    (tendsto_const_nhds (x := (1 / (1 - u))))
  simp only [mul_zero, zero_add] at hlim
  exact hlim.congr fun ξ ↦ (dtrwGenFunSol_def u ξ).symm

/-- Agreement with the Sparre Andersen theorem at `\xi = 0` (`\eqref{SA_bound}`):
`\sum_{n=0}^\infty u^n \phi_n(0) = \overline{\phi}_+(0, u)` for `u \in (-1, 1)`. -/
theorem tsum_centralBinomProb_eq_dtrwGenFunSol_zero {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∑' n : ℕ, u ^ n * centralBinomProb n = dtrwGenFunSol u 0 := by
  have hswap : (∑' n : ℕ, u ^ n * centralBinomProb n) =
      ∑' n : ℕ, centralBinomProb n * u ^ n := tsum_congr fun n ↦ mul_comm _ _
  rw [hswap, tsum_centralBinomProb_mul_pow_eq_inv_sqrt hu, dtrwGenFunSol_zero hu.2]

/-- Exact evaluation of `\int_0^\infty \frac{1}{2} e^{-|z - \xi|} (A e^{-\alpha z} + B) \, dz`
for `\alpha > 0`, `\alpha \ne 1`, and `\xi \ge 0`. -/
theorem integral_expKernel_mul_exp_add_const {α A B ξ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hξ : 0 ≤ ξ) :
    (∫ z in Ioi (0 : ℝ), expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) =
      (A / (1 - α ^ 2)) * Real.exp (-α * ξ) + B -
        (A / (2 * (1 - α)) + B / 2) * Real.exp (-ξ) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have h1pα : 0 < 1 + α := by linarith
  have h_int_exp_Ioi : ∀ c a : ℝ, 0 < c →
      ∫ z in Ioi a, Real.exp (-c * z) = Real.exp (-c * a) / c := fun c a hc ↦ by
    have hval := integral_exp_mul_Ioi (a := -c) (neg_lt_zero.mpr hc) a
    rw [hval]
    field_simp [hc.ne']
  have h_int_exp_Ioc : ∀ c : ℝ, c ≠ 0 →
      ∫ z in Ioc (0 : ℝ) ξ, Real.exp (c * z) = (Real.exp (c * ξ) - 1) / c := fun c hc ↦ by
    rw [← intervalIntegral.integral_of_le hξ]
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) ξ, HasDerivAt (fun x : ℝ ↦ Real.exp (c * x) / c)
        (Real.exp (c * z)) z := fun z _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ c * x) c z := by
        simpa using (hasDerivAt_id' z).const_mul c
      have hd2 := hd1.exp.div_const c
      refine hd2.congr_deriv ?_
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 ξ)]
    simp [sub_div]
  have hint_Ioc : IntegrableOn (fun z : ℝ ↦ expKernel (z - ξ) * (A * Real.exp (-α * z) + B))
      (Ioc 0 ξ) volume := by
    have hcont : Continuous (fun z : ℝ ↦ expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) :=
      (continuous_expKernel.comp (continuous_id.sub continuous_const)).mul
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
          continuous_const)
    exact hcont.integrableOn_Ioc
  have hint_Ioi : IntegrableOn (fun z : ℝ ↦ expKernel (z - ξ) * (A * Real.exp (-α * z) + B))
      (Ioi ξ) volume := by
    have h1 : IntegrableOn (fun z : ℝ ↦ (A / 2 * Real.exp ξ) * Real.exp (-(1 + α) * z))
        (Ioi ξ) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h1pα) ξ).const_mul _
    have h2 : IntegrableOn (fun z : ℝ ↦ (B / 2 * Real.exp ξ) * Real.exp (-1 * z))
        (Ioi ξ) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) ξ).const_mul _
    refine (h1.add h2).congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    have hpos : 0 < z - ξ := sub_pos.mpr hz
    rw [expKernel_def, abs_of_pos hpos]
    have he1 : Real.exp (-(z - ξ)) * Real.exp (-α * z) =
        Real.exp ξ * Real.exp (-(1 + α) * z) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(z - ξ)) = Real.exp ξ * Real.exp (-1 * z) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [Pi.add_apply]
    calc (A / 2 * Real.exp ξ) * Real.exp (-(1 + α) * z) +
          (B / 2 * Real.exp ξ) * Real.exp (-1 * z)
        = (A / 2) * (Real.exp ξ * Real.exp (-(1 + α) * z)) +
            (B / 2) * (Real.exp ξ * Real.exp (-1 * z)) := by ring
      _ = (A / 2) * (Real.exp (-(z - ξ)) * Real.exp (-α * z)) +
            (B / 2) * Real.exp (-(z - ξ)) := by rw [← he1, ← he2]
      _ = Real.exp (-(z - ξ)) / 2 * (A * Real.exp (-α * z) + B) := by ring
  have hunion : Ioi (0 : ℝ) = Ioc 0 ξ ∪ Ioi ξ := (Ioc_union_Ioi_eq_Ioi hξ).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have heval_left : (∫ z in Ioc (0 : ℝ) ξ, expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) =
      (A / (2 * (1 - α))) * (Real.exp (-α * ξ) - Real.exp (-ξ)) +
        (B / 2) * (1 - Real.exp (-ξ)) := by
    have hcongr : (∫ z in Ioc (0 : ℝ) ξ, expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) =
        ∫ z in Ioc (0 : ℝ) ξ,
          ((A / 2 * Real.exp (-ξ)) * Real.exp ((1 - α) * z) +
            (B / 2 * Real.exp (-ξ)) * Real.exp (1 * z)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      have hneg : z - ξ ≤ 0 := sub_nonpos.mpr hz.2
      rw [expKernel_def, abs_of_nonpos hneg]
      have he1 : Real.exp (-( -(z - ξ))) * Real.exp (-α * z) =
          Real.exp (-ξ) * Real.exp ((1 - α) * z) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(-(z - ξ))) = Real.exp (-ξ) * Real.exp (1 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(-(z - ξ))) / 2 * (A * Real.exp (-α * z) + B)
          = (A / 2) * (Real.exp (-(-(z - ξ))) * Real.exp (-α * z)) +
              (B / 2) * Real.exp (-(-(z - ξ))) := by ring
        _ = (A / 2 * Real.exp (-ξ)) * Real.exp ((1 - α) * z) +
              (B / 2 * Real.exp (-ξ)) * Real.exp (1 * z) := by rw [he1, he2]; ring
    have hi1 : IntegrableOn (fun z : ℝ ↦ (A / 2 * Real.exp (-ξ)) * Real.exp ((1 - α) * z))
        (Ioc 0 ξ) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).integrableOn_Ioc
    have hi2 : IntegrableOn (fun z : ℝ ↦ (B / 2 * Real.exp (-ξ)) * Real.exp (1 * z))
        (Ioc 0 ξ) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).integrableOn_Ioc
    rw [hcongr, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      h_int_exp_Ioc (1 - α) h1α, h_int_exp_Ioc 1 one_ne_zero]
    have he_exp1 : Real.exp (-ξ) * (Real.exp ((1 - α) * ξ) - 1) =
        Real.exp (-α * ξ) - Real.exp (-ξ) := by
      have hm : Real.exp (-ξ) * Real.exp ((1 - α) * ξ) = Real.exp (-α * ξ) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have he_exp2 : Real.exp (-ξ) * (Real.exp (1 * ξ) - 1) = 1 - Real.exp (-ξ) := by
      have hm : Real.exp (-ξ) * Real.exp (1 * ξ) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith
    calc (A / 2 * Real.exp (-ξ)) * ((Real.exp ((1 - α) * ξ) - 1) / (1 - α)) +
          (B / 2 * Real.exp (-ξ)) * ((Real.exp (1 * ξ) - 1) / 1)
        = (A / (2 * (1 - α))) * (Real.exp (-ξ) * (Real.exp ((1 - α) * ξ) - 1)) +
            (B / 2) * (Real.exp (-ξ) * (Real.exp (1 * ξ) - 1)) := by
          field_simp [h1α]
      _ = (A / (2 * (1 - α))) * (Real.exp (-α * ξ) - Real.exp (-ξ)) +
            (B / 2) * (1 - Real.exp (-ξ)) := by rw [he_exp1, he_exp2]
  have heval_right : (∫ z in Ioi ξ, expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) =
      (A / (2 * (1 + α))) * Real.exp (-α * ξ) + B / 2 := by
    have hcongr : (∫ z in Ioi ξ, expKernel (z - ξ) * (A * Real.exp (-α * z) + B)) =
        ∫ z in Ioi ξ,
          ((A / 2 * Real.exp ξ) * Real.exp (-(1 + α) * z) +
            (B / 2 * Real.exp ξ) * Real.exp (-1 * z)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hpos : 0 < z - ξ := sub_pos.mpr hz
      rw [expKernel_def, abs_of_pos hpos]
      have he1 : Real.exp (-(z - ξ)) * Real.exp (-α * z) =
          Real.exp ξ * Real.exp (-(1 + α) * z) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(z - ξ)) = Real.exp ξ * Real.exp (-1 * z) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(z - ξ)) / 2 * (A * Real.exp (-α * z) + B)
          = (A / 2) * (Real.exp (-(z - ξ)) * Real.exp (-α * z)) +
              (B / 2) * Real.exp (-(z - ξ)) := by ring
        _ = (A / 2 * Real.exp ξ) * Real.exp (-(1 + α) * z) +
              (B / 2 * Real.exp ξ) * Real.exp (-1 * z) := by rw [he1, he2]; ring
    have hi1 : IntegrableOn (fun z : ℝ ↦ (A / 2 * Real.exp ξ) * Real.exp (-(1 + α) * z))
        (Ioi ξ) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h1pα) ξ).const_mul _
    have hi2 : IntegrableOn (fun z : ℝ ↦ (B / 2 * Real.exp ξ) * Real.exp (-1 * z))
        (Ioi ξ) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) ξ).const_mul _
    rw [hcongr, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      h_int_exp_Ioi (1 + α) ξ h1pα, h_int_exp_Ioi 1 ξ zero_lt_one]
    have he1 : Real.exp ξ * Real.exp (-(1 + α) * ξ) = Real.exp (-α * ξ) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp ξ * Real.exp (-1 * ξ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (A / 2 * Real.exp ξ) * (Real.exp (-(1 + α) * ξ) / (1 + α)) +
          (B / 2 * Real.exp ξ) * (Real.exp (-1 * ξ) / 1)
        = (A / (2 * (1 + α))) * (Real.exp ξ * Real.exp (-(1 + α) * ξ)) +
            (B / 2) * (Real.exp ξ * Real.exp (-1 * ξ)) := by
          field_simp [h1pα.ne']
      _ = (A / (2 * (1 + α))) * Real.exp (-α * ξ) + B / 2 := by rw [he1, he2]; ring
  rw [heval_left, heval_right]
  have h1a2 : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  rw [h1a2]
  field_simp [h1α, h1pα.ne']
  ring

/-- Direct verification that `dtrwGenFunSol` solves the Fredholm/Wiener--Hopf equation
(`\eqref{WHgenfun}`) for the exponential jump kernel `k(x) = \frac{1}{2} e^{-|x|}`:
`\overline{\phi}_+(\xi, u) = 1 + u \int_0^\infty k(z - \xi) \overline{\phi}_+(z, u) \, dz`
for every `u < 1` and `\xi \ge 0`. -/
theorem dtrwGenFunSol_solves_wienerHopf {u ξ : ℝ} (hu : u < 1) (hξ : 0 ≤ ξ) :
    dtrwGenFunSol u ξ =
      1 + u * ∫ z in Ioi (0 : ℝ), expKernel (z - ξ) * dtrwGenFunSol u z := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [dtrwGenFunSol]
  · have h1u : 0 < 1 - u := sub_pos.mpr hu
    set α : ℝ := √(1 - u)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
    have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
    have hα1 : α ≠ 1 := by
      intro h1
      have : 1 - u = 1 := by rw [← hα_sq, h1, one_pow]
      exact hu0 (by linarith)
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have h1a2 : 1 - α ^ 2 = u := by linarith
    have hint := integral_expKernel_mul_exp_add_const
      (A := (α - 1) / (1 - u)) (B := 1 / (1 - u)) hα_pos hα1 hξ
    have hcongr : (∫ z in Ioi (0 : ℝ), expKernel (z - ξ) * dtrwGenFunSol u z) =
        ∫ z in Ioi (0 : ℝ), expKernel (z - ξ) *
          (((α - 1) / (1 - u)) * Real.exp (-α * z) + 1 / (1 - u)) := rfl
    rw [hcongr, hint, h1a2]
    have hcancel : ((α - 1) / (1 - u)) / (2 * (1 - α)) + (1 / (1 - u)) / 2 = 0 := by
      have : α - 1 = -(1 - α) := by ring
      rw [this]
      field_simp [h1u.ne', h1α]
      ring
    rw [hcancel, zero_mul, sub_zero]
    dsimp only [dtrwGenFunSol]
    rw [show √(1 - u) = α from rfl]
    field_simp [hu0, h1u.ne']
    ring

end DirectSolution

/-! ### 3. Sturm--Liouville differential equation and Laplace transform solution -/

section SturmLiouvilleLaplace

/-- Deriving the generating-function ODE (`\eqref{SLS_exp4a}`) from the termwise
Sturm--Liouville step equations (`\eqref{eq:exp}`): under uniform summable derivative majorants on
an open interval `(a, b)` containing `z`,
`\frac{d^2 \overline{\phi}(z, u)}{dz^2} - \overline{\phi}(z, u) + 1 = -u \, \overline{\phi}(z, u)`.
-/
theorem dtrwGenFun_ode_of_step {ϕ ϕ' ϕ'' : ℕ → ℝ → ℝ} {M₁ M₂ : ℕ → ℝ} {a b z u : ℝ}
    (hz : z ∈ Ioo a b)
    (h0 : ∀ x : ℝ, ϕ 0 x = 1)
    (hϕ_deriv : ∀ n : ℕ, ∀ x ∈ Ioo a b, HasDerivAt (ϕ n) (ϕ' n x) x)
    (hϕ'_deriv : ∀ n : ℕ, ∀ x ∈ Ioo a b, HasDerivAt (ϕ' n) (ϕ'' n x) x)
    (hstep : ∀ n : ℕ, ϕ'' (n + 1) z - ϕ (n + 1) z = -ϕ n z)
    (hsum0 : Summable (fun n : ℕ ↦ u ^ n * ϕ n z))
    (hsum1 : Summable (fun n : ℕ ↦ u ^ n * ϕ' n z))
    (hM₁ : Summable M₁) (hbd₁ : ∀ n : ℕ, ∀ x ∈ Ioo a b, ‖u ^ n * ϕ' n x‖ ≤ M₁ n)
    (hM₂ : Summable M₂) (hbd₂ : ∀ n : ℕ, ∀ x ∈ Ioo a b, ‖u ^ n * ϕ'' n x‖ ≤ M₂ n) :
    deriv (deriv (fun x ↦ dtrwGenFun ϕ x u)) z - dtrwGenFun ϕ z u + 1 =
      -u * dtrwGenFun ϕ z u := by
  have hd1 : ∀ x ∈ Ioo a b,
      HasDerivAt (fun y ↦ dtrwGenFun ϕ y u) (∑' n : ℕ, u ^ n * ϕ' n x) x := fun x hx ↦ by
    simpa only [dtrwGenFun_def] using hasDerivAt_tsum_of_isPreconnected hM₁ isOpen_Ioo
      (convex_Ioo a b).isPreconnected
      (fun n y hy ↦ ((hϕ_deriv n y hy).const_mul (u ^ n)))
      hbd₁ hz hsum0 hx
  have hd2 : HasDerivAt (fun x ↦ ∑' n : ℕ, u ^ n * ϕ' n x) (∑' n : ℕ, u ^ n * ϕ'' n z) z :=
    hasDerivAt_tsum_of_isPreconnected hM₂ isOpen_Ioo (convex_Ioo a b).isPreconnected
      (fun n y hy ↦ ((hϕ'_deriv n y hy).const_mul (u ^ n))) hbd₂ hz hsum1 hz
  have hev : deriv (fun x ↦ dtrwGenFun ϕ x u) =ᶠ[𝓝 z] fun x ↦ ∑' n : ℕ, u ^ n * ϕ' n x := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
    exact (hd1 x hx).deriv
  have hd2_gen : HasDerivAt (deriv (fun x ↦ dtrwGenFun ϕ x u)) (∑' n : ℕ, u ^ n * ϕ'' n z) z :=
    hd2.congr_of_eventuallyEq hev
  have hϕ'0 : ∀ x ∈ Ioo a b, ϕ' 0 x = 0 := fun x hx ↦ by
    have hconst : HasDerivAt (ϕ 0) 0 x := by
      have h : (ϕ 0) = fun _ : ℝ ↦ (1 : ℝ) := funext h0
      rw [h]; exact hasDerivAt_const x (1 : ℝ)
    exact (hϕ_deriv 0 x hx).unique hconst
  have hϕ''0 : ϕ'' 0 z = 0 := by
    have hconst : HasDerivAt (ϕ' 0) 0 z := by
      have hev0 : ϕ' 0 =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
        exact hϕ'0 x hx
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev0
    exact (hϕ'_deriv 0 z hz).unique hconst
  have hsum2 : Summable (fun n : ℕ ↦ u ^ n * ϕ'' n z) :=
    Summable.of_norm_bounded hM₂ fun n ↦ hbd₂ n z hz
  rw [hd2_gen.deriv, hsum2.tsum_eq_zero_add, dtrwGenFun_def, hsum0.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, h0 z, hϕ''0, mul_zero, zero_add]
  have hdiff_sum : (∑' n : ℕ, u ^ (n + 1) * ϕ'' (n + 1) z) -
      (∑' n : ℕ, u ^ (n + 1) * ϕ (n + 1) z) =
      ∑' n : ℕ, u ^ (n + 1) * (ϕ'' (n + 1) z - ϕ (n + 1) z) := by
    rw [← ((summable_nat_add_iff 1).mpr hsum2).tsum_sub ((summable_nat_add_iff 1).mpr hsum0)]
    exact tsum_congr fun n ↦ by ring
  have hstep_sum : (∑' n : ℕ, u ^ (n + 1) * (ϕ'' (n + 1) z - ϕ (n + 1) z)) =
      -u * (1 + ∑' n : ℕ, u ^ (n + 1) * ϕ (n + 1) z) := by
    calc (∑' n : ℕ, u ^ (n + 1) * (ϕ'' (n + 1) z - ϕ (n + 1) z))
        = ∑' n : ℕ, (-u) * (u ^ n * ϕ n z) := by
          refine tsum_congr fun n ↦ ?_
          rw [hstep n, pow_succ']; ring
      _ = -u * ∑' n : ℕ, u ^ n * ϕ n z := tsum_mul_left
      _ = -u * (1 + ∑' n : ℕ, u ^ (n + 1) * ϕ (n + 1) z) := by
          rw [hsum0.tsum_eq_zero_add]; simp [h0 z]
  linarith

/-- Generating function ODE (`\eqref{SLS_exp4a}`) for the exponential jump kernel:
`\frac{d^2 \overline{\phi}(z, u)}{dz^2} - \overline{\phi}(z, u) + 1 = -u \, \overline{\phi}(z, u)`.
-/
theorem dtrwGenFunSol_ode {u : ℝ} (hu : u < 1) (z : ℝ) :
    deriv (deriv (dtrwGenFunSol u)) z - dtrwGenFunSol u z + 1 = -u * dtrwGenFunSol u z := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hd1 : deriv (dtrwGenFunSol u) =
      fun x : ℝ ↦ -α * ((α - 1) / (1 - u)) * Real.exp (-α * x) := by
    ext x; exact (hasDerivAt_dtrwGenFunSol u x).deriv
  have hd2 : HasDerivAt (deriv (dtrwGenFunSol u))
      (α ^ 2 * ((α - 1) / (1 - u)) * Real.exp (-α * z)) z := by
    rw [hd1]
    have hlin : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) z := by
      simpa using (hasDerivAt_id' z).const_mul (-α)
    refine (hlin.exp.const_mul (-α * ((α - 1) / (1 - u)))).congr_deriv ?_
    ring
  rw [hd2.deriv, hα_sq]
  dsimp only [dtrwGenFunSol]
  rw [show √(1 - u) = α from rfl]
  field_simp [h1u.ne']
  ring

/-- Laplace transform of the constant `1` on `(0, \infty)` equals `1 / s` for `0 < s.re`. -/
theorem complexLaplace_one {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun _ : ℝ ↦ (1 : ℂ)) s = 1 / s := by
  rw [complexLaplace_def]
  simp only [mul_one]
  have hs_ne : s ≠ 0 := by intro h; simp [h] at hs
  have hre : (-s).re < 0 := by simp; linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hs_ne]

/-- Laplace transform of the exponential `z \mapsto e^{-a z}` (`a > 0`) on `(0, \infty)` equals
`1 / (s + a)` for `0 < s.re`. -/
theorem complexLaplace_exp_neg_mul {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun z : ℝ ↦ (Real.exp (-a * z) : ℂ)) s = 1 / (s + (a : ℂ)) := by
  rw [complexLaplace_def]
  have hsa_re : (-(s + (a : ℂ))).re < 0 := by simp; linarith
  have hsa_ne : s + (a : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hcongr : (∫ z in Ioi (0 : ℝ), Complex.exp (-s * (z : ℂ)) * (Real.exp (-a * z) : ℂ)) =
      ∫ z in Ioi (0 : ℝ), Complex.exp (-(s + (a : ℂ)) * (z : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcongr, integral_exp_mul_complex_Ioi hsa_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hsa_ne]

/-- Laplace transform of the Sturm--Liouville generating-function ODE (`\eqref{SLS_exp4b}`–
`\eqref{SLS_exp4bb}`): any twice-differentiable solution `f` of `f''(z) - f(z) + 1 = -u f(z)`
has Laplace transform `\widetilde{f}(s) = \frac{s^2 f(0) + s f'(0) - 1}{s(s^2 + u - 1)}`. -/
theorem laplace_dtrw_ode_eq {f : ℝ → ℝ} {u : ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hcont : ContinuousOn f (Ici 0))
    (hcont' : ContinuousOn (deriv f) (Ici 0))
    (hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f z) z)
    (hderiv' : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hf_int : IntegrableOn (fun z : ℝ ↦ Complex.exp (-s * z) * (f z : ℂ)) (Ioi 0) volume)
    (hf'_int : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-s * z) * ((deriv f z : ℝ) : ℂ)) (Ioi 0) volume)
    (hf''_int : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-s * z) * ((deriv (deriv f) z : ℝ) : ℂ)) (Ioi 0) volume)
    (hode : ∀ z ∈ Ioi (0 : ℝ), deriv (deriv f) z - f z + 1 = -u * f z)
    (hden : s * (s ^ 2 + (u : ℂ) - 1) ≠ 0) :
    complexLaplace (fun z : ℝ ↦ (f z : ℂ)) s =
      (s ^ 2 * (f 0 : ℂ) + s * ((deriv f 0 : ℝ) : ℂ) - 1) / (s * (s ^ 2 + (u : ℂ) - 1)) := by
  have hs_ne : s ≠ 0 := left_ne_zero_of_mul hden
  have h1_int : IntegrableOn (fun z : ℝ ↦ Complex.exp (-s * z) * (1 : ℂ)) (Ioi 0) volume := by
    simpa only [mul_one] using integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0
  have h2 := complexLaplace_second_deriv_eq
    (f := fun z : ℝ ↦ (f z : ℂ)) (f' := fun z : ℝ ↦ ((deriv f z : ℝ) : ℂ))
    (f'' := fun z : ℝ ↦ ((deriv (deriv f) z : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hcont)
    (Complex.continuous_ofReal.comp_continuousOn hcont')
    (fun z hz ↦ (hderiv z hz).ofReal_comp)
    (fun z hz ↦ (hderiv' z hz).ofReal_comp)
    hf_int hf'_int hf''_int
  have hf''_sub_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) *
        ((fun z ↦ ((deriv (deriv f) z : ℝ) : ℂ)) - fun z ↦ (f z : ℂ)) t)
      (Ioi 0) volume :=
    (hf''_int.sub hf_int).congr_fun (fun t _ ↦ by simp [mul_sub]) measurableSet_Ioi
  have hode_int : complexLaplace (fun z : ℝ ↦ ((deriv (deriv f) z : ℝ) : ℂ)) s -
      complexLaplace (fun z : ℝ ↦ (f z : ℂ)) s +
      complexLaplace (fun _ : ℝ ↦ (1 : ℂ)) s =
      -(u : ℂ) * complexLaplace (fun z : ℝ ↦ (f z : ℂ)) s := by
    rw [← complexLaplace_sub hf''_int hf_int,
      ← complexLaplace_add hf''_sub_int h1_int, ← complexLaplace_const_mul]
    refine complexLaplace_congr_Ioi fun z hz ↦ ?_
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (hode z hz)
    simpa [Pi.sub_apply, Pi.add_apply] using h
  rw [h2, complexLaplace_one hs] at hode_int
  have halg : (s * (s ^ 2 + (u : ℂ) - 1)) * complexLaplace (fun z : ℝ ↦ (f z : ℂ)) s =
      s ^ 2 * (f 0 : ℂ) + s * ((deriv f 0 : ℝ) : ℂ) - 1 := by
    have hmul := congrArg (fun w : ℂ ↦ s * w) hode_int
    field_simp [hs_ne] at hmul
    linear_combination hmul
  rw [eq_div_iff hden, mul_comm]
  exact halg

/-- Inserting the Sparre Andersen boundary conditions (`\eqref{SA_bound}`) into the ODE
Laplace transform (`\eqref{SLS_exp4bb}`) recovers the factored rational Laplace transform
`\frac{s + 1}{s \sqrt{1 - u} (s + \sqrt{1 - u})}` (`\eqref{SLS_exp4c}`). -/
theorem laplace_dtrw_ode_eq_of_boundaryCond {f : ℝ → ℝ} {u : ℝ} {s : ℂ}
    (hu : u < 1) (hs : 0 < s.re)
    (hcont : ContinuousOn f (Ici 0))
    (hcont' : ContinuousOn (deriv f) (Ici 0))
    (hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f z) z)
    (hderiv' : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) z) z)
    (hf_int : IntegrableOn (fun z : ℝ ↦ Complex.exp (-s * z) * (f z : ℂ)) (Ioi 0) volume)
    (hf'_int : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-s * z) * ((deriv f z : ℝ) : ℂ)) (Ioi 0) volume)
    (hf''_int : IntegrableOn
      (fun z : ℝ ↦ Complex.exp (-s * z) * ((deriv (deriv f) z : ℝ) : ℂ)) (Ioi 0) volume)
    (hode : ∀ z ∈ Ioi (0 : ℝ), deriv (deriv f) z - f z + 1 = -u * f z)
    (hf0 : f 0 = (√(1 - u))⁻¹)
    (hf'0 : deriv f 0 = (1 - √(1 - u)) / √(1 - u))
    (hden : s * (s ^ 2 + (u : ℂ) - 1) ≠ 0) :
    complexLaplace (fun z : ℝ ↦ (f z : ℂ)) s =
      (s + 1) / (s * (√(1 - u) : ℂ) * (s + (√(1 - u) : ℂ))) := by
  rw [laplace_dtrw_ode_eq hs hcont hcont' hderiv hderiv' hf_int hf'_int hf''_int hode hden,
    hf0, hf'0]
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hs_ne : s ≠ 0 := left_ne_zero_of_mul hden
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hsα_ne : s + (α : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hfac : s ^ 2 + (u : ℂ) - 1 = (s + (α : ℂ)) * (s - (α : ℂ)) := by
    have hα_sq_c : (α : ℂ) ^ 2 = 1 - (u : ℂ) := by exact_mod_cast hα_sq
    rw [show s ^ 2 + (u : ℂ) - 1 = s ^ 2 - (1 - (u : ℂ)) by ring, ← hα_sq_c]
    ring
  have hs_sub_ne : s - (α : ℂ) ≠ 0 := by
    intro h; apply hden; rw [hfac, h, mul_zero, mul_zero]
  rw [hfac]
  push_cast
  field_simp [hs_ne, hα_ne, hsα_ne, hs_sub_ne]
  ring

/-- Closed-form Laplace transform of `dtrwGenFunSol` (`\eqref{SLS_exp4c}`):
`\widetilde{\overline{\phi}}(s, u) = \frac{s + 1}{s \sqrt{1 - u} (s + \sqrt{1 - u})}`, matching
`\eqref{SLS_exp4bb}` upon inserting the Sparre Andersen boundary values `\eqref{SA_bound}`. -/
theorem laplace_dtrwGenFunSol_eq {u : ℝ} (hu : u < 1) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun z : ℝ ↦ (dtrwGenFunSol u z : ℂ)) s =
      (s + 1) / (s * (√(1 - u) : ℂ) * (s + (√(1 - u) : ℂ))) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu
  set α : ℝ := √(1 - u)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr h1u
  have hα_sq : α ^ 2 = 1 - u := Real.sq_sqrt h1u.le
  have hs_ne : s ≠ 0 := by intro h; simp [h] at hs
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hsα_ne : s + (α : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hrew : (fun z : ℝ ↦ (dtrwGenFunSol u z : ℂ)) =
      (fun z : ℝ ↦ (((α - 1) / (1 - u) : ℝ) : ℂ) * (Real.exp (-α * z) : ℂ)) +
      (fun z : ℝ ↦ ((1 / (1 - u) : ℝ) : ℂ) * (1 : ℂ)) := by
    ext z
    dsimp only [dtrwGenFunSol, Pi.add_apply]
    rw [show √(1 - u) = α from rfl]
    push_cast
    ring
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) *
        ((((α - 1) / (1 - u) : ℝ) : ℂ) * (Real.exp (-α * t) : ℂ))) (Ioi 0) volume := by
    have hsa_re : -(s + (α : ℂ)).re < 0 := by simp; linarith
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ |((α - 1) / (1 - u))| * Real.exp (-(s + (α : ℂ)).re * t))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi hsa_re 0).const_mul _
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    congr 1; ring
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) * (((1 / (1 - u) : ℝ) : ℂ) * (1 : ℂ)))
      (Ioi 0) volume := by
    have hnorm : IntegrableOn (fun t : ℝ ↦ |1 / (1 - u)| * Real.exp (-s.re * t))
        (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_exp, Complex.norm_real, mul_comm]
    simp
  rw [hrew, complexLaplace_add hint1 hint2, complexLaplace_const_mul, complexLaplace_const_mul,
    complexLaplace_exp_neg_mul hα_pos hs, complexLaplace_one hs]
  have h1u_c : (1 : ℂ) - (u : ℂ) = (α : ℂ) ^ 2 := by exact_mod_cast hα_sq.symm
  push_cast
  rw [h1u_c]
  field_simp [hs_ne, hα_ne, hsα_ne]
  ring

/-- Joint non-vacuity witness for `wienerHopf_iff_boundaryCond`: for the exponential jump kernel
`k(z, \xi) = \frac{1}{2} e^{-|z - \xi|}` (`p = 1`, `q = -1`), `\phi_0(z) = 1`, and
`\phi_1(z) = 1 - \frac{1}{2} e^{-z}`, all regularity, ODE, and boundary hypotheses of
`wienerHopf_iff_boundaryCond` hold simultaneously for every `\xi > 0`, and
`W_\infty - W(0) = 0` matches `\int_0^\infty k(z - \xi) \phi_0(z) \, dz = \phi_1(\xi)`. -/
theorem expKernel_wienerHopf_boundaryCond_witness {ξ : ℝ} (hξ : 0 < ξ) :
    let k := symmKernel (fun r ↦ Real.exp (-r) / 2)
    let ϕ₁ : ℝ → ℝ := fun z ↦ 1 - Real.exp (-z) / 2
    (∫ z in Ioi (0 : ℝ), k z ξ * (1 : ℝ)) = ϕ₁ ξ ∧
      0 - lagrangeBoundaryForm (fun _ ↦ 1) (fun z ↦ k z ξ)
        (expKernel_hasKernelDerivJump ξ).k'_ξ ϕ₁ (deriv ϕ₁) 0 = 0 := by
  intro k ϕ₁
  let hjump := expKernel_hasKernelDerivJump ξ
  have hϕ₁_deriv : ∀ z : ℝ, HasDerivAt ϕ₁ (Real.exp (-z) / 2) z := fun z ↦ by
    refine ((((hasDerivAt_neg z).exp).div_const (2 : ℝ)).const_sub 1).congr_deriv ?_
    ring
  have hϕ₁'_eq : deriv ϕ₁ = fun z ↦ Real.exp (-z) / 2 := by
    ext z; exact (hϕ₁_deriv z).deriv
  have hLϕ₁ : ∀ z ∈ Ioi (0 : ℝ),
      sturmLiouvilleOp (fun _ ↦ 1) (fun _ ↦ -1) ϕ₁ z = -(1 : ℝ) := fun z _ ↦ by
    rw [sturmLiouvilleOp_def, hϕ₁'_eq]
    simp only [one_mul]
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) / 2) (-Real.exp (-z) / 2) z := by
      refine (((hasDerivAt_neg z).exp).div_const (2 : ℝ)).congr_deriv ?_
      ring
    rw [hd2.deriv]
    dsimp only [ϕ₁]
    ring
  have hW_inf : Tendsto (lagrangeBoundaryForm (fun _ ↦ 1) (fun z ↦ k z ξ) hjump.k'_ξ ϕ₁
      (deriv ϕ₁)) atTop (𝓝 0) := by
    have hk_lim : Tendsto (fun z : ℝ ↦ k z ξ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-(z + -ξ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_right atTop (-ξ) tendsto_id))
      have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-(z - ξ)) / 2) atTop (𝓝 0) := by
        simpa using (h0.div_const 2).congr fun z ↦ by congr 2; ring
      refine hexp.congr' (eventually_gt_atTop ξ |>.mono fun z hz ↦ ?_)
      simp [k, symmKernel_def, abs_of_pos (sub_pos.mpr hz)]
    have hk'_lim : Tendsto hjump.k'_ξ atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-(z + -ξ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_right atTop (-ξ) tendsto_id))
      have hexp : Tendsto (fun z : ℝ ↦ -Real.exp (-(z - ξ)) / 2) atTop (𝓝 0) := by
        simpa using (h0.neg.div_const 2).congr fun z ↦ by ring_nf
      refine hexp.congr' (eventually_gt_atTop ξ |>.mono fun z hz ↦ ?_)
      have hpos : 0 < z - ξ := sub_pos.mpr hz
      simp [hjump, expKernel_hasKernelDerivJump_k'_ξ, Real.sign_of_pos hpos, abs_of_pos hpos]
    have hϕ₁_lim : Tendsto ϕ₁ atTop (𝓝 1) := by
      have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-z) / 2) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 2
      simpa [ϕ₁] using tendsto_const_nhds.sub h0
    have hϕ₁'_lim : Tendsto (deriv ϕ₁) atTop (𝓝 0) := by
      rw [hϕ₁'_eq]
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 2
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ))).mul
      ((hk_lim.mul hϕ₁'_lim).sub (hϕ₁_lim.mul hk'_lim))
    rw [mul_zero, mul_zero, sub_zero, mul_zero] at hcomb
    refine hcomb.congr fun z ↦ ?_
    rw [lagrangeBoundaryForm_def]
  have hW0 : lagrangeBoundaryForm (fun _ ↦ 1) (fun z ↦ k z ξ) hjump.k'_ξ ϕ₁ (deriv ϕ₁) 0 = 0 := by
    have hk0 : k 0 ξ = Real.exp (-ξ) / 2 := by
      simp [k, symmKernel_def, abs_neg, abs_of_pos hξ]
    have hk'0 : hjump.k'_ξ 0 = Real.exp (-ξ) / 2 := by
      simp [hjump, expKernel_hasKernelDerivJump_k'_ξ, Real.sign_of_neg (neg_lt_zero.mpr hξ),
        abs_neg, abs_of_pos hξ]
      ring
    have hϕ0 : ϕ₁ 0 = 1 / 2 := by norm_num [ϕ₁]
    have hϕ'0 : deriv ϕ₁ 0 = 1 / 2 := by norm_num [hϕ₁'_eq]
    rw [lagrangeBoundaryForm_def, hk0, hk'0, hϕ0, hϕ'0]
    ring
  have hint : IntegrableOn (fun z : ℝ ↦ k z ξ * (1 : ℝ)) (Ioi 0) volume := by
    have heq : (fun z : ℝ ↦ k z ξ * (1 : ℝ)) = fun z : ℝ ↦ expKernel (z - ξ) := by
      ext z; rw [mul_one, expKernel_sub_eq_symmKernel]
    rw [heq]
    exact (integrable_expKernel.comp_sub_right ξ).integrableOn
  have hequiv := wienerHopf_iff_boundaryCond hξ hjump continuousOn_const
    (fun z _ hne ↦ by
      have hd : DifferentiableAt ℝ (fun x : ℝ ↦
          (1 : ℝ) * (Real.sign (x - ξ) * (-Real.exp (-|x - ξ|) / 2))) z := by
        rcases lt_trichotomy z ξ with hlt | rfl | hgt
        · refine DifferentiableAt.congr_of_eventuallyEq (f := fun x : ℝ ↦ Real.exp (x - ξ) / 2)
            (by fun_prop) ?_
          filter_upwards [eventually_lt_nhds hlt] with x hx
          have hneg : x - ξ < 0 := sub_neg.mpr hx
          simp [Real.sign_of_neg hneg, abs_of_neg hneg]
          ring
        · exact (hne rfl).elim
        · refine DifferentiableAt.congr_of_eventuallyEq (f := fun x : ℝ ↦ -Real.exp (-(x - ξ)) / 2)
            (by fun_prop) ?_
          filter_upwards [eventually_gt_nhds hgt] with x hx
          have hpos : 0 < x - ξ := sub_pos.mpr hx
          simp [Real.sign_of_pos hpos, abs_of_pos hpos]
      simpa [hjump, expKernel_hasKernelDerivJump_k'_ξ] using hd)
    (fun z _ hne ↦ by
      have hSL := expKernel_sturmLiouvilleOp_eq_zero hne
      rw [sturmLiouvilleOp_def] at hSL
      have hderiv_eq : (fun x : ℝ ↦ (1 : ℝ) * hjump.k'_ξ x) =ᶠ[𝓝 z]
          fun x : ℝ ↦ (1 : ℝ) * deriv (fun y ↦ k y ξ) x := by
        filter_upwards [eventually_ne_nhds hne] with x hx
        have hd : HasDerivAt (fun y ↦ k y ξ) (hjump.k'_ξ x) x := by
          have hk_ne := hasDerivAt_symmKernel_of_ne (κ := fun r ↦ Real.exp (-r) / 2)
            (κ' := fun r ↦ -Real.exp (-r) / 2) hx
            (by
              refine (((hasDerivAt_neg |x - ξ|).exp).div_const (2 : ℝ)).congr_deriv ?_
              ring)
          simpa [k, hjump, expKernel_hasKernelDerivJump_k'_ξ] using hk_ne
        rw [hd.deriv]
      rw [hderiv_eq.deriv_eq]
      simpa [k, add_comm] using hSL)
    hLϕ₁
    (by fun_prop : Continuous ϕ₁).continuousOn
    (by rw [hϕ₁'_eq]; fun_prop : Continuous (deriv ϕ₁)).continuousOn
    (fun z _ ↦ (hϕ₁_deriv z).differentiableAt)
    (fun z _ ↦ by rw [hϕ₁'_eq]; fun_prop)
    hint hW_inf
  have hbc : (0 : ℝ) - lagrangeBoundaryForm (fun _ ↦ 1) (fun z ↦ k z ξ) hjump.k'_ξ ϕ₁
      (deriv ϕ₁) 0 = 0 := by rw [hW0, sub_zero]
  exact ⟨hequiv.mpr hbc, hbc⟩

end SturmLiouvilleLaplace

end Papers.arxiv_2311_12240
