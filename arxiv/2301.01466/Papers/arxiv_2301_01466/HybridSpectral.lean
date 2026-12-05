module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v1,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01466.BromwichInversion

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Laplace Representation of $s_{\alpha,\beta}^\gamma$ and Hybrid Derivation on $0 < \alpha < 1$

This module completes Section 6 of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v1`), establishing the Laplace transform identity for
$s_{\alpha, \beta}^\gamma(\cdot \mid t)$ (`eq:LaplaceSabg`) and the hybrid Gamma-mixture
derivation (`lines 1319–1330`) across the entire subordinator parameter range $0 < \alpha < 1$.

Combining the vertical Bromwich line integral representation at $x = 1$ from
`Papers.arxiv_2301_01466.BromwichInversion` with upper and lower slit-rectangle
Cauchy--Goursat contour deformation around the negative real branch cut yields
$$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)
  = \int_0^\infty e^{-x u}\,s_{\alpha, \beta}^\gamma(u \mid t)\,du$$
for all $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta < \alpha \gamma + 1$, $t > 0$,
and $x > 0$. Integrating against $t^{\gamma - 1} e^{-\lambda t}$ directly reproduces
$\Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ and the Laplace
transform of $r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ without requiring Fubini exchange on
$s_{\alpha, \beta}^\gamma$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS`: Laplace representation of
  $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)$ in terms of
  $s_{\alpha, \beta}^\gamma(\cdot \mid t)$ (`eq:LaplaceSabg`) for all $0 < \alpha < 1$.
* `hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar`,
  `hybrid_integral_spectralDensityS_eq_spectralDensityR`: hybrid Gamma-mixture integral identities
  recovering $\Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ and
  $\Gamma(\gamma) \int_0^\infty e^{-x u} r_{\alpha, \beta}^\gamma(u \mid \lambda)\,du$ for all
  $0 < \alpha < 1$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 6):
* `\label{eq:LaplaceSabg}`:
  `causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS` (together with
  `integrableOn_exp_neg_mul_spectralDensityS` from `Papers.arxiv_2301_01466.BromwichInversion`).
* Lines 1319–1330 (hybrid derivation):
  `hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar`,
  `hybrid_integral_spectralDensityS_eq_spectralDensityR`.

## Formalization Notes

In lines 1323–1328 of the source, the author formally swaps the $(t, u)$ integrals in
$\int_0^\infty t^{\gamma - 1} e^{-\lambda t} (\int_0^\infty e^{-x u}
s_{\alpha, \beta}^\gamma(u \mid t)\,du)\,dt$; that Fubini exchange is valid for
$0 < \alpha \le 1 / 2$ (and fails for $1 / 2 < \alpha < 1$ because the inner $t$-integral has
negative real part for large $u$, recorded in `MainTheorem.lean`). Here we obtain the un-swapped
hybrid identity on the full regime $0 < \alpha < 1$ directly from `eq:LaplaceSabg` and `eq:ML3par`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2301_01466

/-! ### Bromwich--Hankel Contour Deformation and Scaling to All $x > 0$ -/

private noncomputable def hankelKernel (α r t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z * z ^ (-(r : ℂ)) * Complex.exp (-(t : ℂ) * z ^ (α : ℂ))

private lemma differentiableAt_hankelKernel {α r t : ℝ} {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (hankelKernel α r t) z := by
  unfold hankelKernel
  exact ((Complex.differentiable_exp.differentiableAt.mul (differentiableAt_id.cpow_const hz)).mul
    (Complex.differentiable_exp.differentiableAt.comp z
      ((differentiableAt_const _).mul (differentiableAt_id.cpow_const hz))))

private lemma hankelKernel_conj_diff {α r t x δ : ℝ} (hδ : 0 < δ) :
    hankelKernel α r t ((x : ℂ) - (δ : ℂ) * Complex.I) -
      hankelKernel α r t ((x : ℂ) + (δ : ℂ) * Complex.I) =
    2 * Complex.I * ((hankelKernel α r t ((x : ℂ) - (δ : ℂ) * Complex.I)).im : ℂ) := by
  set z : ℂ := (x : ℂ) - (δ : ℂ) * Complex.I
  have harg : z.arg ≠ Real.pi := by
    intro hpi
    have hnonneg := Complex.arg_eq_pi_iff.mp hpi
    simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub] at hnonneg
    linarith [hnonneg.2]
  have hconj_z : starRingEnd ℂ z = (x : ℂ) + (δ : ℂ) * Complex.I := by
    simp [z, Complex.conj_ofReal, sub_eq_add_neg]
  have hconj_val : hankelKernel α r t ((x : ℂ) + (δ : ℂ) * Complex.I) =
      starRingEnd ℂ (hankelKernel α r t z) := by
    rw [← hconj_z]
    dsimp [hankelKernel]
    rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_ofReal]
    congr 1
    · congr 1
      have h1 := Complex.cpow_conj z (-(r : ℂ)) harg
      simp only [map_neg, Complex.conj_ofReal] at h1
      calc (starRingEnd ℂ z) ^ (-(r : ℂ))
          = starRingEnd ℂ (starRingEnd ℂ ((starRingEnd ℂ z) ^ (-(r : ℂ)))) :=
            (Complex.conj_conj _).symm
        _ = starRingEnd ℂ (z ^ (-(r : ℂ))) := by rw [← h1]
    · congr 2
      have h2 := Complex.cpow_conj z (α : ℂ) harg
      simp only [Complex.conj_ofReal] at h2
      calc (starRingEnd ℂ z) ^ (α : ℂ)
          = starRingEnd ℂ (starRingEnd ℂ ((starRingEnd ℂ z) ^ (α : ℂ))) :=
            (Complex.conj_conj _).symm
        _ = starRingEnd ℂ (z ^ (α : ℂ)) := by rw [← h2]
  rw [hconj_val, Complex.sub_conj]
  push_cast; ring

private lemma tendsto_hankelKernel_branch_im_pos {α r t x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      (hankelKernel α r t ((x : ℂ) - (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)).im)
      atTop (𝓝 0) := by
  have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hcont : ContinuousAt (fun z : ℂ ↦ (hankelKernel α r t z).im) (x : ℂ) :=
    Complex.continuous_im.continuousAt.comp (differentiableAt_hankelKernel hx_slit).continuousAt
  have hlim_z : Tendsto (fun n : ℕ ↦ (x : ℂ) - (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 (x : ℂ)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have ht1 : Tendsto (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 0) := by
      have h := ((Complex.continuous_ofReal.tendsto 0).comp ht0).mul
        (tendsto_const_nhds (x := Complex.I))
      simpa using h
    simpa using (tendsto_const_nhds (x := (x : ℂ))).sub ht1
  have him0 : (hankelKernel α r t (x : ℂ)).im = 0 := by
    have hval : hankelKernel α r t (x : ℂ) =
        ((Real.exp x * x ^ (-r) * Real.exp (-t * x ^ α) : ℝ) : ℂ) := by
      dsimp [hankelKernel]
      push_cast
      rw [Complex.ofReal_cpow hx.le, Complex.ofReal_cpow hx.le]
      push_cast; rfl
    rw [hval, Complex.ofReal_im]
  have hcomp : Tendsto (fun n : ℕ ↦
      (hankelKernel α r t ((x : ℂ) - (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)).im)
      atTop (𝓝 ((hankelKernel α r t (x : ℂ)).im)) := hcont.tendsto.comp hlim_z
  rwa [him0] at hcomp

private lemma tendsto_hankelKernel_branch_im_neg {α β γ t u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦
      (hankelKernel α (β - α * γ) t
        ((-u : ℝ) - (((1 : ℝ) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)).im)
      atTop (𝓝 (Real.pi * (Real.exp (-u) * spectralDensityS α β γ t u))) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let z : ℕ → ℂ := fun n ↦ ((-u : ℝ) : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I
  have hz_ne : ∀ n : ℕ, z n ≠ 0 := fun n h ↦ by
    have := congrArg Complex.re h; simp [z] at this; linarith
  have hz_lim : Tendsto z atTop (𝓝 ((-u : ℝ) : ℂ)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ ((δ n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
      have h := ((Complex.continuous_ofReal.tendsto 0).comp hδ_lim).mul
        (tendsto_const_nhds (x := Complex.I))
      simpa using h
    simpa [z] using (tendsto_const_nhds (x := ((-u : ℝ) : ℂ))).sub ht1
  have hz_within : Tendsto z atTop (𝓝[{w : ℂ | w.im < 0}] ((-u : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall fun n ↦ by
      simp [z, hδ_pos n]⟩
  have harg_lim : Tendsto (fun n : ℕ ↦ (z n).arg) atTop (𝓝 (-Real.pi)) :=
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by simp [hu]) (by simp)).comp
      hz_within
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (𝓝 u) := by
    have h1 : Tendsto (fun n : ℕ ↦ ‖z n‖) atTop (𝓝 ‖((-u : ℝ) : ℂ)‖) :=
      continuous_norm.continuousAt.tendsto.comp hz_lim
    rwa [Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr hu.le), neg_neg] at h1
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log ‖z n‖) atTop (𝓝 (Real.log u)) :=
    (Real.continuousAt_log hu.ne').tendsto.comp hnorm_lim
  have hcpow_lim : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ (z n) ^ (c : ℂ)) atTop
        (𝓝 (((u ^ c : ℝ) : ℂ) * Complex.exp (-((Real.pi * c : ℝ) : ℂ) * Complex.I))) := fun c ↦ by
    have hlog_z : Tendsto (fun n : ℕ ↦ Complex.log (z n)) atTop
        (𝓝 ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) := by
      have hre : Tendsto (fun n : ℕ ↦ (((Complex.log (z n)).re : ℝ) : ℂ)) atTop
          (𝓝 (Real.log u : ℂ)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((Real.log ‖z n‖ : ℝ) : ℂ)) atTop (𝓝 (Real.log u : ℂ)) :=
          (Complex.continuous_ofReal.tendsto (Real.log u)).comp hlog_lim
        refine h1.congr fun n ↦ ?_
        rw [Complex.log_re]
      have him : Tendsto (fun n : ℕ ↦ (((Complex.log (z n)).im : ℝ) : ℂ) * Complex.I) atTop
          (𝓝 ((-Real.pi : ℝ) * Complex.I)) := by
        have h := ((Complex.continuous_ofReal.tendsto (-Real.pi)).comp harg_lim).mul
          (tendsto_const_nhds (x := Complex.I))
        simpa [Complex.log_im] using h
      have hlog_eq : (fun n : ℕ ↦ Complex.log (z n)) =
          fun n ↦ (((Complex.log (z n)).re : ℝ) : ℂ) +
            (((Complex.log (z n)).im : ℝ) : ℂ) * Complex.I :=
        funext fun n ↦ (Complex.re_add_im _).symm
      rw [hlog_eq]
      exact hre.add him
    have hexp_z := (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := (c : ℂ))).mul hlog_z)
    have h_eq : (fun n : ℕ ↦ (z n) ^ (c : ℂ)) =
        fun n : ℕ ↦ Complex.exp ((c : ℂ) * Complex.log (z n)) := by
      ext n; rw [Complex.cpow_def_of_ne_zero (hz_ne n), mul_comm]
    rw [h_eq]
    have hlim_eq : Complex.exp ((c : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
        ((u ^ c : ℝ) : ℂ) * Complex.exp (-((Real.pi * c : ℝ) : ℂ) * Complex.I) := by
      have harg : (c : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I) =
          (((Real.log u * c : ℝ) : ℂ)) + (-((Real.pi * c : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hu]
    rwa [hlim_eq] at hexp_z
  have hprod_lim : Tendsto (fun n : ℕ ↦ hankelKernel α (β - α * γ) t (z n)) atTop
      (𝓝 ((Real.exp (-u) : ℂ) *
        (((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))))) := by
    have h1 : Tendsto (fun n : ℕ ↦ Complex.exp (z n)) atTop (𝓝 ((Real.exp (-u) : ℝ) : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_exp] using
        (Complex.continuous_exp.tendsto _).comp hz_lim
    have h2 : Tendsto (fun n : ℕ ↦ (z n) ^ (-((β - α * γ : ℝ) : ℂ))) atTop
        (𝓝 (((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I))) := by
      simpa [neg_sub] using hcpow_lim (-(β - α * γ))
    have h3 := (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds (x := -(t : ℂ))).mul (hcpow_lim α))
    exact (h1.mul h2).mul h3
  have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hprod_lim
  have him_val : ((Real.exp (-u) : ℂ) *
      (((u ^ (α * γ - β) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im =
      Real.pi * (Real.exp (-u) * spectralDensityS α β γ t u) := by
    rw [spectralDensityS_of_pos α β γ t hu]
    have hmul : ((Real.exp (-u) : ℂ) *
        (((u ^ (α * γ - β) : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im =
        Real.exp (-u) *
          (((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im := by
      rw [mul_assoc (Real.exp (-u) : ℂ), Complex.im_ofReal_mul]
    rw [hmul]
    field_simp [Real.pi_ne_zero]
  rwa [him_val] at him_lim

private lemma hankelKernel_cone_bound {α r t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    (ht : 0 < t) :
    ∃ (Cα cα : ℝ), 0 < Cα ∧ 0 < cα ∧
      ∀ {x y : ℝ}, Cα * |x| ≤ |y| → 1 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ →
        ‖hankelKernel α r t ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          Real.exp x * Real.exp (-(t * cα) * |y| ^ α) := by
  let θ : ℝ := min (3 * Real.pi / 4) (Real.pi / 2 * ((1 + α) / (2 * α)))
  have hθ_gt : Real.pi / 2 < θ := by
    refine lt_min (by nlinarith [Real.pi_pos]) ?_
    have h1 : 1 < (1 + α) / (2 * α) := by rw [one_lt_div (by positivity)]; linarith
    nlinarith [Real.pi_pos]
  have hθ_lt : θ < Real.pi :=
    (min_le_left _ _).trans_lt (by nlinarith [Real.pi_pos])
  have hαθ_lt : α * θ < Real.pi / 2 := by
    have hle : θ ≤ Real.pi / 2 * ((1 + α) / (2 * α)) := min_le_right _ _
    have hmul : α * θ ≤ α * (Real.pi / 2 * ((1 + α) / (2 * α))) :=
      mul_le_mul_of_nonneg_left hle hα0.le
    have heq : α * (Real.pi / 2 * ((1 + α) / (2 * α))) = Real.pi / 2 * ((1 + α) / 2) := by
      field_simp [hα0.ne']
    rw [heq] at hmul
    nlinarith [Real.pi_pos]
  let cα : ℝ := Real.cos (α * θ)
  have hcα : 0 < cα := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαθ_lt⟩
  let sα : ℝ := Real.sin (Real.pi - θ)
  have hsα_pos : 0 < sα := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsα_lt : sα < 1 := by
    have hcos_pos : 0 < Real.cos (Real.pi - θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsq1 := Real.sin_sq_add_cos_sq (Real.pi - θ)
    have hsq_lt : sα ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcos_pos]
    nlinarith
  let Cα : ℝ := 1 / Real.sqrt (1 - sα ^ 2) + 1
  have hCα : 0 < Cα := by
    have : 0 < 1 - sα ^ 2 := by nlinarith
    positivity
  refine ⟨Cα, cα, hCα, hcα, fun {x y} hcone hnorm1 ↦ ?_⟩
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hnorm1)
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hx0 : x = 0 := by
      have : Cα * |x| ≤ 0 := by simpa [hy0] using hcone
      have : |x| ≤ 0 := nonpos_of_mul_nonpos_right this hCα
      exact abs_nonpos_iff.mp this
    have : ‖z‖ = 0 := by simp [z, hx0, hy0]
    linarith
  have harg_le : |z.arg| ≤ θ := by
    rcases le_or_gt 0 x with hx_nn | hx_neg
    · exact (Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [hz_re, hx_nn])).trans hθ_gt.le
    · have hy_pos : 0 < |y| := abs_pos.mpr hy_ne
      have hx_le_y : |x| ≤ |y| / Cα := (le_div_iff₀' hCα).mpr hcone
      have hnorm_sq : ‖z‖ ^ 2 ≤ (1 + 1 / Cα ^ 2) * |y| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
        have hx2 : x ^ 2 ≤ (|y| / Cα) ^ 2 := by
          rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx_le_y
        calc x * x + y * y = x ^ 2 + |y| ^ 2 := by rw [← sq, ← sq, ← sq_abs y]
          _ ≤ (|y| / Cα) ^ 2 + |y| ^ 2 := add_le_add_left hx2 (|y| ^ 2)
          _ = (1 + 1 / Cα ^ 2) * |y| ^ 2 := by field_simp [hCα.ne']; ring
      have hsin_ge : sα ≤ |y| / ‖z‖ := by
        have h1 : 1 / Real.sqrt (1 - sα ^ 2) < Cα := by dsimp [Cα]; linarith
        have h2 : sα ^ 2 * (1 + 1 / Cα ^ 2) ≤ 1 := by
          have hsub_pos : 0 < 1 - sα ^ 2 := by nlinarith
          have hC_ge : 1 / (1 - sα ^ 2) ≤ Cα ^ 2 := by
            have hsq : (1 / Real.sqrt (1 - sα ^ 2)) ^ 2 ≤ Cα ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1.le 2
            rwa [div_pow, one_pow, Real.sq_sqrt hsub_pos.le] at hsq
          have hinv : 1 / Cα ^ 2 ≤ 1 - sα ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hCα)]
            rw [div_le_iff₀ hsub_pos] at hC_ge
            linarith
          nlinarith [sq_nonneg sα]
        have hsq_le : sα ^ 2 ≤ (|y| / ‖z‖) ^ 2 := by
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hnorm1))]
          nlinarith [sq_nonneg sα]
        exact (abs_le_of_sq_le_sq' hsq_le (div_nonneg (abs_nonneg y) (norm_nonneg z))).2
      have harcsin : Real.pi - θ ≤ Real.arcsin (|y| / ‖z‖) := by
        have h := Real.arcsin_le_arcsin hsin_ge
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h
      rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos'
      · rw [Complex.arg_of_re_neg_of_im_neg (by simp [hz_re, hx_neg]) (by simp [hz_im, hy_neg]),
          abs_of_nonpos (by linarith [Real.arcsin_le_pi_div_two ((-z).im / ‖z‖), Real.pi_pos])]
        have him_neg : (-z).im = |y| := by simp [z, abs_of_neg hy_neg]
        rw [him_neg]; linarith
      · rw [Complex.arg_of_re_neg_of_im_nonneg (by simp [hz_re, hx_neg])
            (by simp [hz_im, hy_pos'.le]),
          abs_of_nonneg (by linarith [Real.neg_pi_div_two_le_arcsin ((-z).im / ‖z‖), Real.pi_pos])]
        have him_neg : (-z).im = -|y| := by simp [z, abs_of_pos hy_pos']
        rw [him_neg, neg_div, Real.arcsin_neg]; linarith
  have hcos_ge : cα ≤ Real.cos (α * z.arg) := by
    have habs_le : |α * z.arg| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hα0]
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs (α * z.arg)]
    refine Real.antitoneOn_cos ⟨abs_nonneg _, habs_le⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ?_
    rw [abs_mul, abs_of_pos hα0]
    exact mul_le_mul_of_nonneg_left harg_le hα0.le
  have hcpow_r : ‖z ^ (-(r : ℂ))‖ ≤ 1 := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
    have hre : (Complex.log z * -(r : ℂ)).re = Real.log ‖z‖ * (-r) := by
      simp [Complex.log_re]
    rw [hre, ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hnorm1)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hnorm1 (by linarith)
  have hy_norm : |y| ≤ ‖z‖ := by simpa [hz_im] using Complex.abs_im_le_norm z
  have hre_alpha : t * cα * |y| ^ α ≤ t * (z ^ (α : ℂ)).re := by
    have h1 : (z ^ (α : ℂ)).re = ‖z‖ ^ α * Real.cos (α * z.arg) := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
      simp [Complex.log_re, Complex.log_im,
        ← Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hnorm1), mul_comm z.arg α]
    rw [h1]
    calc t * cα * |y| ^ α
        ≤ t * cα * ‖z‖ ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg y) hy_norm hα0.le)
            (mul_nonneg ht.le hcα.le)
      _ = t * (‖z‖ ^ α * cα) := by ring
      _ ≤ t * (‖z‖ ^ α * Real.cos (α * z.arg)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg (norm_nonneg z) α)) ht.le
  dsimp [hankelKernel]
  rw [norm_mul, norm_mul, Complex.norm_exp, hz_re, Complex.norm_exp]
  have hre_neg : (-(t : ℂ) * z ^ (α : ℂ)).re = -(t * (z ^ (α : ℂ)).re) := by simp
  rw [hre_neg]
  calc Real.exp x * ‖z ^ (-(r : ℂ))‖ * Real.exp (-(t * (z ^ (α : ℂ)).re))
      ≤ Real.exp x * 1 * Real.exp (-(t * cα) * |y| ^ α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcpow_r (Real.exp_pos x).le)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = Real.exp x * Real.exp (-(t * cα) * |y| ^ α) := by ring

private lemma bromwich_eq_laplace_spectralDensityS_one {α β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ_low : α * γ < β)
    (hβ_high : β < α * γ + 1) (ht : 0 < t) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
        Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
          ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
          Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ) := by
  have hr : 0 < β - α * γ := sub_pos.mpr hβ_low
  obtain ⟨Cα, cα, hCα, hcα, hcone⟩ := hankelKernel_cone_bound hα0 hα1 hr ht
  let G : ℂ → ℂ := hankelKernel α (β - α * γ) t
  have hae0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  have hG_rect : ∀ (R δ Y : ℝ), 1 < R → 0 < δ → δ < Y →
      Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((1 : ℂ) + (y : ℂ) * Complex.I)) +
                   (∫ y : ℝ in δ..Y, G ((1 : ℂ) + (y : ℂ) * Complex.I))) =
        (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                              G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
        ((∫ x : ℝ in (-R)..1, G ((x : ℂ) + (Y : ℂ) * Complex.I)) -
         (∫ x : ℝ in (-R)..1, G ((x : ℂ) - (Y : ℂ) * Complex.I))) +
        Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((-R : ℝ) + (y : ℂ) * Complex.I)) +
                     (∫ y : ℝ in δ..Y, G ((-R : ℝ) + (y : ℂ) * Complex.I))) := by
    intro R δ Y hR hδ hδY
    have hupper := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      G ⟨-R, δ⟩ ⟨1, Y⟩
      (fun w hw ↦ by
        rw [Complex.mem_reProdIm, uIcc_of_le (by linarith : -R ≤ 1),
          uIcc_of_le hδY.le] at hw
        have hw_s : w ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith [hw.2.1]))
        exact (differentiableAt_hankelKernel hw_s).continuousAt.continuousWithinAt)
      (fun w hw ↦ by
        rw [Complex.mem_reProdIm, min_eq_left (by linarith : -R ≤ 1),
          min_eq_left hδY.le] at hw
        exact (differentiableAt_hankelKernel
          (Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith [hw.2.1])))).differentiableWithinAt)
    have hlower := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      G ⟨-R, -Y⟩ ⟨1, -δ⟩
      (fun w hw ↦ by
        rw [Complex.mem_reProdIm, uIcc_of_le (by linarith : -R ≤ 1),
          uIcc_of_le (by linarith : -Y ≤ -δ)] at hw
        have hw_s : w ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith [hw.2.2]))
        exact (differentiableAt_hankelKernel hw_s).continuousAt.continuousWithinAt)
      (fun w hw ↦ by
        rw [Complex.mem_reProdIm, min_eq_left (by linarith : -R ≤ 1),
          max_eq_right (by linarith : -Y ≤ -δ)] at hw
        exact (differentiableAt_hankelKernel
          (Complex.mem_slitPlane_iff.mpr (Or.inr (by linarith [hw.2.2])))).differentiableWithinAt)
    simp only [sub_eq_add_neg, smul_eq_mul, Complex.ofReal_neg, neg_mul] at hupper hlower
    have h1_int : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) - (δ : ℂ) * Complex.I))
        volume (-R) 1 := ContinuousOn.intervalIntegrable fun x _ ↦ by
      have hs : (x : ℂ) - (δ : ℂ) * Complex.I ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hδ.ne']))
      have hc : Continuous fun x : ℝ ↦ (x : ℂ) - (δ : ℂ) * Complex.I := by fun_prop
      exact (ContinuousAt.comp (g := G) (f := fun x : ℝ ↦ (x : ℂ) - (δ : ℂ) * Complex.I)
        (differentiableAt_hankelKernel hs).continuousAt
        (hc.continuousAt (x := x))).continuousWithinAt
    have h2_int : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (δ : ℂ) * Complex.I))
        volume (-R) 1 := ContinuousOn.intervalIntegrable fun x _ ↦ by
      have hs : (x : ℂ) + (δ : ℂ) * Complex.I ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hδ.ne']))
      have hc : Continuous fun x : ℝ ↦ (x : ℂ) + (δ : ℂ) * Complex.I := by fun_prop
      exact (ContinuousAt.comp (g := G) (f := fun x : ℝ ↦ (x : ℂ) + (δ : ℂ) * Complex.I)
        (differentiableAt_hankelKernel hs).continuousAt
        (hc.continuousAt (x := x))).continuousWithinAt
    have hdiff_eq := (intervalIntegral.integral_sub h1_int h2_int).symm
    simp only [sub_eq_add_neg, Complex.ofReal_neg] at hdiff_eq ⊢
    linear_combination hupper + hlower + hdiff_eq
  -- Pointwise norm bound on `y ↦ G (-R + y * I)` for `R > 1` and all `y : ℝ`.
  have hleft_norm_bound : ∀ (R y : ℝ), 1 < R →
      ‖G ((-R : ℝ) + (y : ℂ) * Complex.I)‖ ≤
        Real.exp (-R) * Real.exp (t * (R + |y|) ^ α) := by
    intro R y hR
    set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hR0 : 0 < R := by linarith
    have hz_norm_ge : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) ≤ R := hR.le
        _ = |-R| := by rw [abs_of_neg (neg_lt_zero.mpr hR0), neg_neg]
        _ = |z.re| := by simp [z]
        _ ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz_norm_ge
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hz_norm_le : ‖z‖ ≤ R + |y| := by
      calc ‖z‖ ≤ ‖((-R : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |-R| + |y| := by simp
        _ = R + |y| := by rw [abs_of_neg (neg_lt_zero.mpr hR0), neg_neg]
    dsimp [G, hankelKernel]
    rw [norm_mul, norm_mul, Complex.norm_exp, show z.re = -R by simp [z], Complex.norm_exp]
    have hr_norm : ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
      have hre : (Complex.log z * -((β - α * γ : ℝ) : ℂ)).re =
          Real.log ‖z‖ * (-(β - α * γ)) := by simp [Complex.log_re]
      rw [hre, ← Real.rpow_def_of_pos hz_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hz_norm_ge (by linarith)
    have ha_norm : Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re ≤ Real.exp (t * (R + |y|) ^ α) := by
      apply Real.exp_le_exp.mpr
      have hre : (-(t : ℂ) * z ^ (α : ℂ)).re = -t * (z ^ (α : ℂ)).re := by simp
      rw [hre]
      have hza : |(z ^ (α : ℂ)).re| ≤ (R + |y|) ^ α := by
        calc |(z ^ (α : ℂ)).re| ≤ ‖z ^ (α : ℂ)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ ^ α := by
              rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
              have hre2 : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
                simp [Complex.log_re]
              rw [hre2, ← Real.rpow_def_of_pos hz_pos]
          _ ≤ (R + |y|) ^ α := Real.rpow_le_rpow (norm_nonneg z) hz_norm_le hα0.le
      have h1 := (abs_le.mp hza).1
      nlinarith
    calc Real.exp (-R) * ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ * Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re
        ≤ Real.exp (-R) * 1 * Real.exp (t * (R + |y|) ^ α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_norm (Real.exp_pos _).le) ha_norm
            (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-R) * Real.exp (t * (R + |y|) ^ α) := by ring
  have hleft_aesm : ∀ (R : ℝ),
      AEStronglyMeasurable (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) volume := by
    intro R
    have hcont_line : Continuous fun y : ℝ ↦ ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    have hcont_pos : ContinuousOn (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) (Ioi 0) := by
      intro y hy
      have hs : ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [(mem_Ioi.mp hy).ne']))
      exact (ContinuousAt.comp (g := G) (f := fun y : ℝ ↦ ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_hankelKernel hs).continuousAt
        (hcont_line.continuousAt (x := y))).continuousWithinAt
    have hcont_neg : ContinuousOn (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) (Iio 0) := by
      intro y hy
      have hs : ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [(mem_Iio.mp hy).ne]))
      exact (ContinuousAt.comp (g := G) (f := fun y : ℝ ↦ ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (differentiableAt_hankelKernel hs).continuousAt
        (hcont_line.continuousAt (x := y))).continuousWithinAt
    have h1 : AEStronglyMeasurable (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I))
        (volume.restrict (Iic 0)) := by
      rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
      exact hcont_neg.aestronglyMeasurable measurableSet_Iio
    have h2 : AEStronglyMeasurable (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I))
        (volume.restrict (Ioi 0)) := hcont_pos.aestronglyMeasurable measurableSet_Ioi
    have hu := h1.add_measure h2
    rwa [← compl_Iic, Measure.restrict_add_restrict_compl measurableSet_Iic] at hu
  have hleft_int : ∀ (R : ℝ), 1 < R →
      Integrable (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) volume := by
    intro R hR
    have hR0 : 0 < R := by linarith
    set Y₀ : ℝ := max 1 (Cα * R)
    have hY₀ : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmid : IntegrableOn (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) (Icc (-Y₀) Y₀) := by
      refine (integrableOn_const (C := Real.exp (-R) * Real.exp (t * (R + Y₀) ^ α))
        (hs := measure_Icc_lt_top.ne)).mono' (hleft_aesm R).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      refine (hleft_norm_bound R y hR).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht.le))
        (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (by linarith [abs_le.mpr hy]) hα0.le
    have htail_pos : IntegrableOn (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) (Ioi Y₀) := by
      have hdom : IntegrableOn
          (fun y : ℝ ↦ Real.exp (-R) * Real.exp (-(t * cα) * y ^ α)) (Ioi 0) := by
        have h : IntegrableOn
            (fun y : ℝ ↦ Real.exp (-R) * (y ^ (0 : ℝ) * Real.exp (-(t * cα) * y ^ α)))
            (Ioi 0) volume :=
          (integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := t * cα)
            (by norm_num : (-1 : ℝ) < 0) hα0 (mul_pos ht hcα)).const_mul (Real.exp (-R))
        refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
        simp [Real.rpow_zero]
      refine (hdom.mono_set (Ioi_subset_Ioi hY₀.le)).mono' (hleft_aesm R).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hyY : Y₀ < y := mem_Ioi.mp hy
      have hy0 : 0 < y := lt_trans hY₀ hyY
      have hcone_y : Cα * |-R| ≤ |y| := by
        rw [abs_neg, abs_of_pos hR0, abs_of_pos hy0]
        exact le_trans (le_max_right _ _) hyY.le
      have hnorm_y : 1 ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
        calc (1 : ℝ) ≤ R := hR.le
          _ = |-R| := by rw [abs_of_neg (neg_lt_zero.mpr hR0), neg_neg]
          _ = |(((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := by simp
          _ ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      simpa [G, abs_of_pos hy0] using hcone hcone_y hnorm_y
    have htail_neg : IntegrableOn (fun y : ℝ ↦ G ((-R : ℝ) + (y : ℂ) * Complex.I)) (Iio (-Y₀)) := by
      have hdom : IntegrableOn
          (fun y : ℝ ↦ Real.exp (-R) * Real.exp (-(t * cα) * |y| ^ α)) (Iio (-Y₀)) := by
        have hpos : IntegrableOn
            (fun y : ℝ ↦ Real.exp (-R) * Real.exp (-(t * cα) * y ^ α)) (Ioi Y₀) := by
          have h : IntegrableOn
              (fun y : ℝ ↦ Real.exp (-R) * (y ^ (0 : ℝ) * Real.exp (-(t * cα) * y ^ α)))
              (Ioi 0) volume :=
            (integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := t * cα)
              (by norm_num : (-1 : ℝ) < 0) hα0 (mul_pos ht hcα)).const_mul (Real.exp (-R))
          exact (h.congr_fun (fun y _ ↦ by simp [Real.rpow_zero])
            measurableSet_Ioi).mono_set (Ioi_subset_Ioi hY₀.le)
        have hneg := hpos.comp_neg
        rw [Set.neg_Ioi] at hneg
        refine hneg.congr_fun (fun y hy ↦ ?_) measurableSet_Iio
        have hy_neg : y < 0 := lt_trans (mem_Iio.mp hy) (neg_lt_zero.mpr hY₀)
        simp [abs_of_neg hy_neg]
      refine hdom.mono' (hleft_aesm R).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      have hyY : y < -Y₀ := mem_Iio.mp hy
      have hy_neg : y < 0 := lt_trans hyY (neg_lt_zero.mpr hY₀)
      have hcone_y : Cα * |-R| ≤ |y| := by
        rw [abs_neg, abs_of_pos hR0, abs_of_neg hy_neg]
        exact le_trans (le_max_right _ _) (by linarith : Y₀ ≤ -y)
      have hnorm_y : 1 ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
        calc (1 : ℝ) ≤ R := hR.le
          _ = |-R| := by rw [abs_of_neg (neg_lt_zero.mpr hR0), neg_neg]
          _ = |(((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := by simp
          _ ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      simpa [G] using hcone hcone_y hnorm_y
    have huniv : (univ : Set ℝ) = Iio (-Y₀) ∪ (Icc (-Y₀) Y₀ ∪ Ioi Y₀) := by
      ext y
      simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      rcases lt_trichotomy y (-Y₀) with h1 | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨le_rfl, by linarith⟩)
      · rcases le_or_gt y Y₀ with h3 | h4
        · exact Or.inr (Or.inl ⟨h2.le, h3⟩)
        · exact Or.inr (Or.inr h4)
    rw [← integrableOn_univ, huniv]
    exact htail_neg.union (hmid.union htail_pos)
  -- Helper splitting `∫_{Iic (-δ)} + ∫_{Ioi δ} = ∫ - ∫_{-δ..δ}` for integrable functions.
  have h_lint_split : ∀ (h : ℝ → ℂ) (δ : ℝ), 0 < δ → Integrable h volume →
      (∫ y in Iic (-δ), h y) + (∫ y in Ioi δ, h y) =
        (∫ y : ℝ, h y) - ∫ y : ℝ in (-δ)..δ, h y := by
    intro h δ hδ hh
    rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
    have hd1 : Disjoint (Iic (-δ)) (Ioc (-δ) δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) h2.1
    have hd2 : Disjoint (Iic δ) (Ioi δ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) (mem_Ioi.mp h2)
    have hu1 := setIntegral_union hd1 measurableSet_Ioc hh.integrableOn hh.integrableOn
    rw [Iic_union_Ioc_eq_Iic (by linarith : -δ ≤ δ)] at hu1
    have hu2 := setIntegral_union hd2 measurableSet_Ioi hh.integrableOn hh.integrableOn
    rw [Iic_union_Ioi, setIntegral_univ] at hu2
    linear_combination -hu1 - hu2
  -- Step A: take `Y → ∞` for fixed `R > 1` and `δ > 0`.
  have hlim_Y : ∀ (R δ : ℝ), 1 < R → 0 < δ →
      Complex.I * ((∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) -
        ∫ y : ℝ in (-δ)..δ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                              G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
        Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ in (-δ)..δ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) := by
    intro R δ hR hδ
    have hK_int : Integrable (fun v : ℝ ↦ G ((1 : ℂ) + (v : ℂ) * Complex.I)) volume :=
      integrable_bromwichKernel_re_one hα0 hα1 hr ht
    have hL_int := hleft_int R hR
    have hRHS_lim : Tendsto (fun Y : ℝ ↦
        (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                              G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
        ((∫ x : ℝ in (-R)..1, G ((x : ℂ) + (Y : ℂ) * Complex.I)) -
         (∫ x : ℝ in (-R)..1, G ((x : ℂ) - (Y : ℂ) * Complex.I))) +
        Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((-R : ℝ) + (y : ℂ) * Complex.I)) +
                     (∫ y : ℝ in δ..Y, G ((-R : ℝ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 (
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                                G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
          Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ)..δ, G ((-R : ℝ) + (y : ℂ) * Complex.I)))) := by
      have htop_lim : Tendsto (fun Y : ℝ ↦ ∫ x : ℝ in (-R)..1, G ((x : ℂ) + (Y : ℂ) * Complex.I))
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun Y : ℝ ↦
            (Real.exp 1 * Real.exp (-(t * cα) * Y ^ α)) * (1 + R)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun Y : ℝ ↦ -(t * cα) * Y ^ α) atTop atBot :=
            (tendsto_rpow_atTop hα0).const_mul_atTop_of_neg
              (neg_lt_zero.mpr (mul_pos ht hcα))
          simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp 1)).mul_const (1 + R)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop (max 1 (Cα * R))] with Y hY
        have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
        have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x : ℝ ↦ G ((x : ℂ) + (Y : ℂ) * Complex.I)) (a := -R) (b := 1)
          (C := Real.exp 1 * Real.exp (-(t * cα) * Y ^ α)) fun x hx ↦ ?_
        · rw [abs_of_pos (by linarith : 0 < 1 - -R), show 1 - -R = 1 + R by ring] at hle
          exact hle
        · rw [uIoc_of_le (by linarith : -R ≤ 1)] at hx
          have hx_abs : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hcone_x : Cα * |x| ≤ |Y| := by
            rw [abs_of_pos hY0]
            exact (mul_le_mul_of_nonneg_left hx_abs hCα.le).trans (le_trans (le_max_right _ _) hY)
          have hnorm_x : 1 ≤ ‖(x : ℂ) + (Y : ℂ) * Complex.I‖ := by
            calc (1 : ℝ) ≤ Y := hY1
              _ = |((x : ℂ) + (Y : ℂ) * Complex.I).im| := by simp [abs_of_pos hY0]
              _ ≤ ‖(x : ℂ) + (Y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
          calc ‖G ((x : ℂ) + (Y : ℂ) * Complex.I)‖
              ≤ Real.exp x * Real.exp (-(t * cα) * |Y| ^ α) := hcone hcone_x hnorm_x
            _ ≤ Real.exp 1 * Real.exp (-(t * cα) * Y ^ α) := by
                rw [abs_of_pos hY0]
                exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (Real.exp_pos _).le
      have hbot_lim : Tendsto (fun Y : ℝ ↦ ∫ x : ℝ in (-R)..1, G ((x : ℂ) - (Y : ℂ) * Complex.I))
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun Y : ℝ ↦
            (Real.exp 1 * Real.exp (-(t * cα) * Y ^ α)) * (1 + R)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun Y : ℝ ↦ -(t * cα) * Y ^ α) atTop atBot :=
            (tendsto_rpow_atTop hα0).const_mul_atTop_of_neg
              (neg_lt_zero.mpr (mul_pos ht hcα))
          simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp 1)).mul_const (1 + R)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop (max 1 (Cα * R))] with Y hY
        have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
        have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x : ℝ ↦ G ((x : ℂ) - (Y : ℂ) * Complex.I)) (a := -R) (b := 1)
          (C := Real.exp 1 * Real.exp (-(t * cα) * Y ^ α)) fun x hx ↦ ?_
        · rw [abs_of_pos (by linarith : 0 < 1 - -R), show 1 - -R = 1 + R by ring] at hle
          exact hle
        · rw [uIoc_of_le (by linarith : -R ≤ 1)] at hx
          have hx_abs : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hsub_eq : (x : ℂ) - (Y : ℂ) * Complex.I = (x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hsub_eq]
          have hcone_x : Cα * |x| ≤ |-Y| := by
            rw [abs_neg, abs_of_pos hY0]
            exact (mul_le_mul_of_nonneg_left hx_abs hCα.le).trans (le_trans (le_max_right _ _) hY)
          have hnorm_x : 1 ≤ ‖(x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I‖ := by
            calc (1 : ℝ) ≤ Y := hY1
              _ = |((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I).im| := by
                  simp [abs_of_neg (neg_lt_zero.mpr hY0)]
              _ ≤ ‖(x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
          calc ‖G ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)‖
              ≤ Real.exp x * Real.exp (-(t * cα) * |-Y| ^ α) := hcone hcone_x hnorm_x
            _ ≤ Real.exp 1 * Real.exp (-(t * cα) * Y ^ α) := by
                rw [abs_neg, abs_of_pos hY0]
                exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (Real.exp_pos _).le
      have hleft_lim : Tendsto (fun Y : ℝ ↦
          (∫ y : ℝ in (-Y)..(-δ), G ((-R : ℝ) + (y : ℂ) * Complex.I)) +
          (∫ y : ℝ in δ..Y, G ((-R : ℝ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ)..δ, G ((-R : ℝ) + (y : ℂ) * Complex.I))) := by
        have hneg_lim := intervalIntegral_tendsto_integral_Iic (-δ) hL_int.integrableOn
          tendsto_neg_atTop_atBot
        have hpos_lim := intervalIntegral_tendsto_integral_Ioi δ hL_int.integrableOn tendsto_id
        rw [← h_lint_split _ δ hδ hL_int]
        exact hneg_lim.add hpos_lim
      have hcomb := (((tendsto_const_nhds (x :=
          ∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
            G ((x : ℂ) + (δ : ℂ) * Complex.I)))).add (htop_lim.sub hbot_lim)).add
        ((tendsto_const_nhds (x := Complex.I)).mul hleft_lim))
      have hlim_eq :
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                                G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
          ((0 : ℂ) - 0) +
          Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ)..δ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) =
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                                G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
          Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ)..δ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) := by ring
      rwa [hlim_eq] at hcomb
    have hLHS_lim : Tendsto (fun Y : ℝ ↦
        Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((1 : ℂ) + (y : ℂ) * Complex.I)) +
                     (∫ y : ℝ in δ..Y, G ((1 : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 (Complex.I * ((∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ in (-δ)..δ, G ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
      have hneg_lim := intervalIntegral_tendsto_integral_Iic (-δ) hK_int.integrableOn
        tendsto_neg_atTop_atBot
      have hpos_lim := intervalIntegral_tendsto_integral_Ioi δ hK_int.integrableOn tendsto_id
      refine tendsto_const_nhds.mul ?_
      rw [← h_lint_split _ δ hδ hK_int]
      exact hneg_lim.add hpos_lim
    have hev : (fun Y : ℝ ↦
        Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((1 : ℂ) + (y : ℂ) * Complex.I)) +
                     (∫ y : ℝ in δ..Y, G ((1 : ℂ) + (y : ℂ) * Complex.I)))) =ᶠ[atTop]
        (fun Y : ℝ ↦
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - (δ : ℂ) * Complex.I) -
                                G ((x : ℂ) + (δ : ℂ) * Complex.I))) +
          ((∫ x : ℝ in (-R)..1, G ((x : ℂ) + (Y : ℂ) * Complex.I)) -
           (∫ x : ℝ in (-R)..1, G ((x : ℂ) - (Y : ℂ) * Complex.I))) +
          Complex.I * ((∫ y : ℝ in (-Y)..(-δ), G ((-R : ℝ) + (y : ℂ) * Complex.I)) +
                       (∫ y : ℝ in δ..Y, G ((-R : ℝ) + (y : ℂ) * Complex.I)))) := by
      filter_upwards [eventually_gt_atTop δ] with Y hY
      exact hG_rect R δ Y hR hδ hY
    exact tendsto_nhds_unique (hLHS_lim.congr' hev) hRHS_lim
  -- Step B: take `δ_n = 1 / (n + 2) → 0⁺` for fixed `R > 1`.
  have hlim_δ : ∀ (R : ℝ), 1 < R →
      Complex.I * (∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) =
        2 * (Real.pi : ℂ) * Complex.I *
          ((∫ u in Ioc (0 : ℝ) R, Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ) +
        Complex.I * (∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun _ ↦ by dsimp [δ]; positivity
    have hδ_le_one : ∀ n : ℕ, δ n ≤ 1 := fun n ↦ by
      dsimp [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hsmall : ∀ (h : ℝ → ℂ) (M : ℝ), 0 ≤ M →
        (∀ y ∈ Icc (-1 : ℝ) 1, ‖h y‖ ≤ M) →
        Tendsto (fun n : ℕ ↦ ∫ y : ℝ in (-δ n)..(δ n), h y) atTop (𝓝 0) := by
      intro h M hM_nn hbound
      have hdom : Tendsto (fun n : ℕ ↦ M * (2 * δ n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M)).mul (hδ_lim.const_mul 2)
      refine squeeze_zero_norm' ?_ hdom
      refine Eventually.of_forall fun n ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith [hδ_pos n])]
      have hsub : Ioc (-δ n) (δ n) ⊆ Icc (-1 : ℝ) 1 := fun y hy ↦
        ⟨by linarith [hy.1, hδ_le_one n], by linarith [hy.2, hδ_le_one n]⟩
      have hmeas_lt : volume (Ioc (-δ n) (δ n)) < ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      have hle := norm_setIntegral_le_of_norm_le_const hmeas_lt fun y hy ↦ hbound y (hsub hy)
      rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hδ_pos n])] at hle
      have hlen : δ n - -δ n = 2 * δ n := by ring
      rwa [hlen] at hle
    have hcont_right : Continuous (fun y : ℝ ↦ G ((1 : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (differentiableAt_hankelKernel
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp
          (by fun_prop : Continuous fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I).continuousAt
    have hsmall_right : Tendsto (fun n : ℕ ↦
        ∫ y : ℝ in (-δ n)..(δ n), G ((1 : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_right.continuousOn
      exact hsmall _ M (le_trans (norm_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩))
        (fun y hy ↦ hM y hy)
    have hsmall_left : Tendsto (fun n : ℕ ↦
        ∫ y : ℝ in (-δ n)..(δ n), G ((-R : ℝ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      refine hsmall _ (Real.exp (-R) * Real.exp (t * (R + 1) ^ α)) (by positivity) ?_
      intro y hy
      refine (hleft_norm_bound R y hR).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht.le))
        (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (by linarith [abs_le.mpr hy]) hα0.le
    let g_cut : ℝ → ℝ := fun x ↦
      if x < 0 then Real.pi * (Real.exp x * spectralDensityS α β γ t (-x)) else 0
    have hcut_lim : Tendsto (fun n : ℕ ↦
        ∫ x : ℝ in (-R)..1, (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I) -
                              G ((x : ℂ) + ((δ n : ℝ) : ℂ) * Complex.I)))
        atTop (𝓝 (2 * Complex.I * ((∫ x : ℝ in (-R)..1, g_cut x : ℝ) : ℂ))) := by
      have hrew : ∀ n : ℕ,
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I) -
                                G ((x : ℂ) + ((δ n : ℝ) : ℂ) * Complex.I))) =
            2 * Complex.I *
              ((∫ x : ℝ in Ioc (-R) 1,
                (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I)).im : ℝ) : ℂ) := by
        intro n
        rw [intervalIntegral.integral_of_le (by linarith : -R ≤ 1),
          ← integral_complex_ofReal, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        exact hankelKernel_conj_diff (hδ_pos n)
      simp_rw [hrew]
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ 1)]
      refine tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      let dom : ℝ → ℝ := fun x ↦ Real.exp 1 * Real.exp (t * (R + 1) ^ α) * |x| ^ (-(β - α * γ))
      have hdom_int : IntegrableOn dom (Ioc (-R) 1) := by
        have h_rpow_pos : IntegrableOn (fun x : ℝ ↦ x ^ (-(β - α * γ))) (Ioc 0 1) :=
          ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(β - α * γ)) zero_lt_one).mpr
            (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
        have h_rpow_neg : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-(β - α * γ))) (Ioc (-R) 0) := by
          have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(β - α * γ))) (Ioo 0 R) :=
            (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(β - α * γ)) hR0).mpr (by linarith)
          have h2 := h1.comp_neg
          rw [Set.neg_Ioo, neg_zero] at h2
          exact h2.congr_set_ae Ioo_ae_eq_Ioc.symm
        have h_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(β - α * γ))) (Ioc (-R) 1) := by
          rw [← Ioc_union_Ioc_eq_Ioc (by linarith : -R ≤ 0) zero_le_one]
          refine (h_rpow_neg.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc).union
            (h_rpow_pos.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc)
          · simp [abs_of_nonpos hx.2]
          · simp [abs_of_pos hx.1]
        exact h_abs.const_mul (Real.exp 1 * Real.exp (t * (R + 1) ^ α))
      refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        have hcont_n : Continuous (fun x : ℝ ↦
            (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I)).im) :=
          Complex.continuous_im.comp (continuous_iff_continuousAt.mpr fun x ↦
            (differentiableAt_hankelKernel
              (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [(hδ_pos n).ne'])))).continuousAt.comp
              (by fun_prop : Continuous fun x : ℝ ↦
                (x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I).continuousAt)
        exact hcont_n.aestronglyMeasurable
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae0] with x hx hx0
        rw [Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans ?_
        set z : ℂ := (x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I
        have hz_pos : 0 < ‖z‖ := by
          have : 0 < |x| := abs_pos.mpr hx0
          have hge : |x| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
          linarith
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        have hz_norm_ge : |x| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
        have hz_norm_le : ‖z‖ ≤ R + 1 := by
          calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖((δ n : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
            _ = |x| + δ n := by simp [abs_of_pos (hδ_pos n)]
            _ ≤ R + 1 := by
                have hxa : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
                linarith [hδ_le_one n]
        dsimp [G, hankelKernel, dom]
        rw [norm_mul, norm_mul, Complex.norm_exp, show z.re = x by simp [z], Complex.norm_exp]
        have hr_norm : ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ ≤ |x| ^ (-(β - α * γ)) := by
          rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
          have hre : (Complex.log z * -((β - α * γ : ℝ) : ℂ)).re =
              Real.log ‖z‖ * (-(β - α * γ)) := by simp [Complex.log_re]
          rw [hre, ← Real.rpow_def_of_pos hz_pos]
          exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx0) hz_norm_ge (by linarith)
        have ha_norm : Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re ≤ Real.exp (t * (R + 1) ^ α) := by
          apply Real.exp_le_exp.mpr
          have hre : (-(t : ℂ) * z ^ (α : ℂ)).re = -t * (z ^ (α : ℂ)).re := by simp
          rw [hre]
          have hza : |(z ^ (α : ℂ)).re| ≤ (R + 1) ^ α := by
            calc |(z ^ (α : ℂ)).re| ≤ ‖z ^ (α : ℂ)‖ := Complex.abs_re_le_norm _
              _ = ‖z‖ ^ α := by
                  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
                  have hre2 : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
                    simp [Complex.log_re]
                  rw [hre2, ← Real.rpow_def_of_pos hz_pos]
              _ ≤ (R + 1) ^ α := Real.rpow_le_rpow (norm_nonneg z) hz_norm_le hα0.le
          have h1 := (abs_le.mp hza).1
          nlinarith
        calc Real.exp x * ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ * Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re
            ≤ Real.exp 1 * |x| ^ (-(β - α * γ)) * Real.exp (t * (R + 1) ^ α) :=
              mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hx.2) hr_norm (norm_nonneg _)
                (Real.exp_pos 1).le) ha_norm (Real.exp_pos _).le (by positivity)
          _ = dom x := by dsimp [dom]; ring
      · filter_upwards [ae_restrict_of_ae hae0] with x hx0
        rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
        · simp only [g_cut, ite_eq_left hx_neg]
          have h : Tendsto (fun n : ℕ ↦
              (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I)).im)
              atTop (𝓝 (Real.pi * (Real.exp (-(-x)) * spectralDensityS α β γ t (-x)))) := by
            simpa [G, δ, neg_neg] using
              tendsto_hankelKernel_branch_im_neg (α := α) (β := β) (γ := γ) (t := t)
                (u := -x) (neg_pos.mpr hx_neg)
          simpa [neg_neg] using h
        · simp only [g_cut, ite_eq_right (not_lt.mpr hx_pos.le)]
          exact tendsto_hankelKernel_branch_im_pos hx_pos
    have hcut_val : (∫ x : ℝ in (-R)..1, g_cut x) =
        Real.pi * ∫ u in Ioc (0 : ℝ) R, Real.exp (-u) * spectralDensityS α β γ t u := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ 1),
        ← Ioc_union_Ioc_eq_Ioc (by linarith : -R ≤ 0) zero_le_one]
      have hdisj : Disjoint (Ioc (-R) 0) (Ioc 0 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1.2) h2.1
      have hg_int : IntegrableOn g_cut (Ioc (-R) 1) := by
        have h1 : IntegrableOn (fun x : ℝ ↦ Real.pi * (Real.exp x * spectralDensityS α β γ t (-x)))
            (Ioc (-R) 0) := by
          have hpos0' : IntegrableOn
              (fun u : ℝ ↦ Real.pi * (Real.exp (-(1 * u)) * spectralDensityS α β γ t u))
              (Ioc 0 R) :=
            ((integrableOn_exp_neg_mul_spectralDensityS hα0 hα1 hβ_high ht one_pos).mono_set
              (@Ioc_subset_Ioi_self ℝ _ R 0)).const_mul Real.pi
          have hpos0 : IntegrableOn
              (fun u : ℝ ↦ Real.pi * (Real.exp (-u) * spectralDensityS α β γ t u)) (Ioc 0 R) :=
            hpos0'.congr_fun (fun u _ ↦ by simp [one_mul]) measurableSet_Ioc
          have hpos : IntegrableOn
              (fun u : ℝ ↦ Real.pi * (Real.exp (-u) * spectralDensityS α β γ t u)) (Ioo 0 R) :=
            hpos0.congr_set_ae Ioo_ae_eq_Ioc
          have hneg := hpos.comp_neg
          rw [Set.neg_Ioo, neg_zero] at hneg
          refine (hneg.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
          simp
        have h2 : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc 0 1) := integrableOn_zero
        rw [← Ioc_union_Ioc_eq_Ioc (by linarith : -R ≤ 0) zero_le_one]
        exact (h1.congr_fun (fun x hx ↦ by
          by_cases hx0 : x = 0
          · subst hx0; simp [g_cut, spectralDensityS_of_nonpos _ _ _ _ le_rfl]
          · have hlt : x < 0 := lt_of_le_of_ne hx.2 hx0
            simp [g_cut, ite_eq_left hlt]) measurableSet_Ioc).union
          (h2.congr_fun (fun x hx ↦ by simp [g_cut, not_lt.mpr hx.1.le]) measurableSet_Ioc)
      have hzero_right : ∀ x ∈ Ioc (0 : ℝ) 1, g_cut x = 0 := fun x hx ↦
        ite_eq_right (not_lt.mpr hx.1.le)
      rw [setIntegral_union hdisj measurableSet_Ioc
          (hg_int.mono_set (Ioc_subset_Ioc_right zero_le_one))
          (hg_int.mono_set (Ioc_subset_Ioc_left (by linarith : -R ≤ 0))),
        setIntegral_eq_zero_of_forall_eq_zero hzero_right, add_zero]
      have hneg_eq : ∫ x in Ioc (-R) 0, g_cut x =
          ∫ x in Ioc (-R) 0, Real.pi * (Real.exp x * spectralDensityS α β γ t (-x)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        by_cases hx0 : x = 0
        · subst hx0; simp [g_cut, spectralDensityS_of_nonpos _ _ _ _ le_rfl]
        · have hlt : x < 0 := lt_of_le_of_ne hx.2 hx0
          simp [g_cut, ite_eq_left hlt]
      rw [hneg_eq, integral_const_mul]
      congr 1
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have hpre : Ioo (-R) 0 = Neg.neg ⁻¹' Ioo 0 R := by
        ext x; simp only [mem_Ioo, mem_preimage]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hmeas_int : AEStronglyMeasurable
          (fun u : ℝ ↦ Real.exp (-u) * spectralDensityS α β γ t u)
          (Measure.map Neg.neg volume) := by
        rw [Measure.map_neg_eq_self]
        exact (((Real.continuous_exp.comp continuous_neg).measurable).mul
          (measurable_spectralDensityS α β γ t)).aestronglyMeasurable
      have hmap := setIntegral_map (s := Ioo (0 : ℝ) R) (g := Neg.neg) (f := fun u : ℝ ↦
        Real.exp (-u) * spectralDensityS α β γ t u) measurableSet_Ioo hmeas_int
        measurable_neg.aemeasurable
      rw [Measure.map_neg_eq_self, ← hpre] at hmap
      rw [hmap]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp [neg_neg]
    have hLHS_δ : Tendsto (fun n : ℕ ↦
        Complex.I * ((∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ in (-δ n)..(δ n), G ((1 : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (Complex.I * (∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)))) := by
      simpa using (tendsto_const_nhds (x := Complex.I)).mul
        (tendsto_const_nhds.sub hsmall_right)
    have hRHS_δ : Tendsto (fun n : ℕ ↦
        (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I) -
                              G ((x : ℂ) + ((δ n : ℝ) : ℂ) * Complex.I))) +
        Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ in (-δ n)..(δ n), G ((-R : ℝ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          ((∫ u in Ioc (0 : ℝ) R, Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ) +
          Complex.I * (∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)))) := by
      rw [hcut_val, Complex.ofReal_mul] at hcut_lim
      have hcut_lim' : Tendsto (fun n : ℕ ↦
          ∫ x : ℝ in (-R)..1, (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I) -
                                G ((x : ℂ) + ((δ n : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
            ((∫ u in Ioc (0 : ℝ) R, Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ))) := by
        convert hcut_lim using 2; ring
      have hleft_δ : Tendsto (fun n : ℕ ↦
          Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ n)..(δ n), G ((-R : ℝ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 (Complex.I * (∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)))) := by
        simpa using (tendsto_const_nhds (x := Complex.I)).mul
          (tendsto_const_nhds.sub hsmall_left)
      exact hcut_lim'.add hleft_δ
    have hev_δ : (fun n : ℕ ↦
        Complex.I * ((∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)) -
          ∫ y : ℝ in (-δ n)..(δ n), G ((1 : ℂ) + (y : ℂ) * Complex.I))) =
        (fun n : ℕ ↦
          (∫ x : ℝ in (-R)..1, (G ((x : ℂ) - ((δ n : ℝ) : ℂ) * Complex.I) -
                                G ((x : ℂ) + ((δ n : ℝ) : ℂ) * Complex.I))) +
          Complex.I * ((∫ y : ℝ, G ((-R : ℝ) + (y : ℂ) * Complex.I)) -
            ∫ y : ℝ in (-δ n)..(δ n), G ((-R : ℝ) + (y : ℂ) * Complex.I))) :=
      funext fun n ↦ hlim_Y R (δ n) hR (hδ_pos n)
    rw [hev_δ] at hLHS_δ
    exact tendsto_nhds_unique hLHS_δ hRHS_δ
  -- Step C: take `R_n = n + 2 → ∞`.
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hR_gt_one : ∀ n : ℕ, 1 < R n := fun n ↦ by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_lim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hspec_lim : Tendsto (fun n : ℕ ↦
      2 * (Real.pi : ℂ) * Complex.I *
        ((∫ u in Ioc (0 : ℝ) (R n), Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ))
      atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
        ((∫ u in Ioi (0 : ℝ), Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ))) := by
    have hint_S :
        IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * spectralDensityS α β γ t u) (Ioi 0) := by
      simpa only [one_mul] using
        integrableOn_exp_neg_mul_spectralDensityS hα0 hα1 hβ_high ht one_pos
    have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_S hR_lim
    have h2 : Tendsto (fun n : ℕ ↦
        ∫ u in Ioc (0 : ℝ) (R n), Real.exp (-u) * spectralDensityS α β γ t u)
        atTop (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-u) * spectralDensityS α β γ t u)) := by
      refine h1.congr fun n ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith [hR_gt_one n])]
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h2)
  have hleft_R_zero : Tendsto (fun n : ℕ ↦
      Complex.I * (∫ y : ℝ, G ((-R n : ℝ) + (y : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = Complex.I * (0 : ℂ) by simp]
    refine tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have htail_int : Integrable (fun y : ℝ ↦ Real.exp (-(t * cα) * |y| ^ α)) volume := by
      have hpos : IntegrableOn (fun y : ℝ ↦ Real.exp (-(t * cα) * y ^ α)) (Ioi 0) := by
        have h : IntegrableOn (fun y : ℝ ↦ y ^ (0 : ℝ) * Real.exp (-(t * cα) * y ^ α))
            (Ioi 0) volume :=
          integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := t * cα)
            (by norm_num : (-1 : ℝ) < 0) hα0 (mul_pos ht hcα)
        refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
        simp [Real.rpow_zero]
      have hneg : IntegrableOn (fun y : ℝ ↦ Real.exp (-(t * cα) * |y| ^ α)) (Iic 0) := by
        have h1 := hpos.comp_neg
        rw [Set.neg_Ioi, neg_zero] at h1
        refine (h1.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun y hv ↦ ?_) measurableSet_Iic
        simp [abs_of_nonpos (mem_Iic.mp hv)]
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union (hpos.congr_fun (fun y hy ↦ by rw [abs_of_pos (mem_Ioi.mp hy)])
        measurableSet_Ioi)
    set M_tail : ℝ := ∫ y : ℝ, Real.exp (-(t * cα) * |y| ^ α)
    have hM_tail_nn : 0 ≤ M_tail := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hdom_R : Tendsto (fun n : ℕ ↦
        (2 * Cα * R n) * Real.exp (-R n + t * ((1 + Cα) * R n) ^ α) +
          Real.exp (-R n) * M_tail) atTop (𝓝 0) := by
      have hterm2 : Tendsto (fun n : ℕ ↦ Real.exp (-R n) * M_tail) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hR_lim).mul_const
          M_tail
      have hterm1 : Tendsto (fun n : ℕ ↦
          (2 * Cα * R n) * Real.exp (-R n + t * ((1 + Cα) * R n) ^ α)) atTop (𝓝 0) := by
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        let K : ℝ := t * (1 + Cα) ^ α
        have hK : 0 ≤ K := by positivity
        have hev_le : ∀ᶠ n : ℕ in atTop,
            ‖(2 * Cα * R n) * Real.exp (-R n + t * ((1 + Cα) * R n) ^ α)‖ ≤
              (2 * Cα) * (R n * Real.exp (-(1 / 2 * R n))) := by
          filter_upwards [hR_lim.eventually_gt_atTop ((2 * K) ^ (1 / (1 - α)) + 1)] with n hn
          have hRn_pos : 0 < R n := by linarith [hR_gt_one n]
          have hpow : 2 * K ≤ (R n) ^ (1 - α) := by
            have h1 : (2 * K) ^ (1 / (1 - α)) ≤ R n := by linarith
            have h2 := Real.rpow_le_rpow (by positivity) h1 h1α.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at h2
          have hKr : t * ((1 + Cα) * R n) ^ α ≤ 1 / 2 * R n := by
            rw [Real.mul_rpow (by positivity) hRn_pos.le, ← mul_assoc]
            have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hRn_pos.le α)
            rw [← Real.rpow_add hRn_pos, sub_add_cancel, Real.rpow_one] at hmul
            dsimp [K] at hmul; linarith
          rw [Real.norm_of_nonneg (by positivity)]
          calc (2 * Cα * R n) * Real.exp (-R n + t * ((1 + Cα) * R n) ^ α)
              ≤ (2 * Cα * R n) * Real.exp (-(1 / 2 * R n)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
            _ = (2 * Cα) * (R n * Real.exp (-(1 / 2 * R n))) := by ring
        have hlim_half : Tendsto (fun n : ℕ ↦ (2 * Cα) * (R n * Real.exp (-(1 / 2 * R n))))
            atTop (𝓝 0) := by
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
          have h2 : Tendsto (fun r : ℝ ↦ (2 * Cα) * (r * Real.exp (-(1 / 2 * r)))) atTop (𝓝 0) := by
            have h3 := h.const_mul (4 * Cα)
            refine (by simpa using h3 : Tendsto (fun r : ℝ ↦
              (4 * Cα) * ((1 / 2 * r) ^ 1 * Real.exp (-(1 / 2 * r)))) atTop (𝓝 0)).congr fun r ↦ ?_
            simp only [pow_one]; ring
          exact h2.comp hR_lim
        exact squeeze_zero_norm' hev_le hlim_half
      simpa using hterm1.add hterm2
    refine squeeze_zero_norm' ?_ hdom_R
    refine Eventually.of_forall fun n ↦ ?_
    have hRn0 : 0 < R n := by linarith [hR_gt_one n]
    have hL_int := hleft_int (R n) (hR_gt_one n)
    set B : ℝ := Cα * R n
    have hB : 0 < B := mul_pos hCα hRn0
    have hsplit : (∫ y : ℝ, G ((-R n : ℝ) + (y : ℂ) * Complex.I)) =
        (∫ y in Icc (-B) B, G ((-R n : ℝ) + (y : ℂ) * Complex.I)) +
        ((∫ y in Iio (-B), G ((-R n : ℝ) + (y : ℂ) * Complex.I)) +
         (∫ y in Ioi B, G ((-R n : ℝ) + (y : ℂ) * Complex.I))) := by
      have hd1 : Disjoint (Iio (-B)) (Icc (-B) B) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_le.mpr (mem_Iio.mp h1)) (mem_Icc.mp h2).1
      have hd2 : Disjoint (Iic B) (Ioi B) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr (mem_Iic.mp h1)) (mem_Ioi.mp h2)
      have hu1 := setIntegral_union hd1 measurableSet_Icc
        hL_int.integrableOn hL_int.integrableOn
      rw [Iio_union_Icc_eq_Iic (by linarith : -B ≤ B)] at hu1
      have hu2 := setIntegral_union hd2 measurableSet_Ioi
        hL_int.integrableOn hL_int.integrableOn
      rw [Iic_union_Ioi, setIntegral_univ] at hu2
      linear_combination hu2 + hu1
    rw [norm_norm, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ G ((-R n : ℝ) + (y : ℂ) * Complex.I)) (a := -B) (b := B)
        (C := Real.exp (-R n + t * ((1 + Cα) * R n) ^ α)) fun y hy ↦ ?_
      · have hlen : |B - -B| = 2 * Cα * R n := by
          rw [abs_of_pos (by linarith)]; dsimp [B]; ring
        rw [hlen] at hle; linarith
      · rw [uIoc_of_le (by linarith : -B ≤ B)] at hy
        set z : ℂ := ((-R n : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz_norm_ge : 1 ≤ ‖z‖ := by
          calc (1 : ℝ) ≤ R n := (hR_gt_one n).le
            _ = |-R n| := by rw [abs_of_neg (neg_lt_zero.mpr hRn0), neg_neg]
            _ = |z.re| := by simp [z]
            _ ≤ ‖z‖ := Complex.abs_re_le_norm z
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz_norm_ge
        have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
        have hz_norm_le : ‖z‖ ≤ (1 + Cα) * R n := by
          calc ‖z‖ ≤ ‖((-R n : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |-R n| + |y| := by simp
            _ = R n + |y| := by rw [abs_of_neg (neg_lt_zero.mpr hRn0), neg_neg]
            _ ≤ R n + B := add_le_add_right (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) (R n)
            _ = (1 + Cα) * R n := by dsimp [B]; ring
        dsimp [G, hankelKernel]
        rw [norm_mul, norm_mul, Complex.norm_exp, show z.re = -R n by simp [z], Complex.norm_exp]
        have hr_norm : ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ ≤ 1 := by
          rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
          have hre : (Complex.log z * -((β - α * γ : ℝ) : ℂ)).re =
              Real.log ‖z‖ * (-(β - α * γ)) := by simp [Complex.log_re]
          rw [hre, ← Real.rpow_def_of_pos hz_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hz_norm_ge (by linarith)
        have ha_norm : Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re ≤
            Real.exp (t * ((1 + Cα) * R n) ^ α) := by
          apply Real.exp_le_exp.mpr
          have hre : (-(t : ℂ) * z ^ (α : ℂ)).re = -t * (z ^ (α : ℂ)).re := by simp
          rw [hre]
          have hza : |(z ^ (α : ℂ)).re| ≤ ((1 + Cα) * R n) ^ α := by
            calc |(z ^ (α : ℂ)).re| ≤ ‖z ^ (α : ℂ)‖ := Complex.abs_re_le_norm _
              _ = ‖z‖ ^ α := by
                  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp]
                  have hre2 : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
                    simp [Complex.log_re]
                  rw [hre2, ← Real.rpow_def_of_pos hz_pos]
              _ ≤ ((1 + Cα) * R n) ^ α :=
                  Real.rpow_le_rpow (norm_nonneg z) hz_norm_le hα0.le
          have h1 := (abs_le.mp hza).1
          nlinarith
        calc Real.exp (-R n) * ‖z ^ (-((β - α * γ : ℝ) : ℂ))‖ *
              Real.exp (-(t : ℂ) * z ^ (α : ℂ)).re
            ≤ Real.exp (-R n) * 1 * Real.exp (t * ((1 + Cα) * R n) ^ α) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_norm (Real.exp_pos _).le) ha_norm
                (Real.exp_pos _).le (by positivity)
          _ = Real.exp (-R n + t * ((1 + Cα) * R n) ^ α) := by
              rw [mul_one, ← Real.exp_add]
    · have hcone_tail : ∀ y : ℝ, B < |y| →
          ‖G ((-R n : ℝ) + (y : ℂ) * Complex.I)‖ ≤
            Real.exp (-R n) * Real.exp (-(t * cα) * |y| ^ α) := by
        intro y hyB
        have hcone_y : Cα * |-R n| ≤ |y| := by
          rw [abs_neg, abs_of_pos hRn0]; exact hyB.le
        have hnorm_y : 1 ≤ ‖((-R n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
          calc (1 : ℝ) ≤ R n := (hR_gt_one n).le
            _ = |-R n| := by rw [abs_of_neg (neg_lt_zero.mpr hRn0), neg_neg]
            _ = |(((-R n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| := by simp
            _ ≤ ‖((-R n : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
        exact hcone hcone_y hnorm_y
      have h_neg_le : ‖∫ y in Iio (-B), G ((-R n : ℝ) + (y : ℂ) * Complex.I)‖ ≤
          ∫ y in Iio (-B), Real.exp (-R n) * Real.exp (-(t * cα) * |y| ^ α) := by
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          hL_int.integrableOn.norm (htail_int.const_mul _).integrableOn measurableSet_Iio ?_)
        intro y hy
        have hlt : y < -B := mem_Iio.mp hy
        have hy_neg : y < 0 := lt_trans hlt (neg_lt_zero.mpr hB)
        exact hcone_tail y (by rw [abs_of_neg hy_neg]; linarith)
      have h_pos_le : ‖∫ y in Ioi B, G ((-R n : ℝ) + (y : ℂ) * Complex.I)‖ ≤
          ∫ y in Ioi B, Real.exp (-R n) * Real.exp (-(t * cα) * |y| ^ α) := by
        refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
          hL_int.integrableOn.norm (htail_int.const_mul _).integrableOn measurableSet_Ioi ?_)
        intro y hy
        exact hcone_tail y (by rw [abs_of_pos (lt_trans hB (mem_Ioi.mp hy))]; exact mem_Ioi.mp hy)
      have hsum_tail :
          (∫ y in Iio (-B), Real.exp (-R n) * Real.exp (-(t * cα) * |y| ^ α)) +
            (∫ y in Ioi B, Real.exp (-R n) * Real.exp (-(t * cα) * |y| ^ α)) ≤
          Real.exp (-R n) * M_tail := by
        rw [← integral_const_mul]
        have hd_tail : Disjoint (Iio (-B)) (Ioi B) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦
            (not_lt.mpr (le_trans (mem_Iio.mp h1).le (by linarith))) (mem_Ioi.mp h2)
        have hu := setIntegral_union hd_tail measurableSet_Ioi
          (htail_int.const_mul (Real.exp (-R n))).integrableOn
          (htail_int.const_mul (Real.exp (-R n))).integrableOn
        rw [← hu]
        exact setIntegral_le_integral (htail_int.const_mul (Real.exp (-R n)))
          (ae_of_all _ fun _ ↦ by positivity)
      exact (norm_add_le _ _).trans ((add_le_add h_neg_le h_pos_le).trans hsum_tail)
  have hconst_R : Tendsto (fun _ : ℕ ↦
      Complex.I * (∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (Complex.I * (∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I)))) :=
    tendsto_const_nhds
  have hev_R : (fun _ : ℕ ↦ Complex.I * (∫ y : ℝ, G ((1 : ℂ) + (y : ℂ) * Complex.I))) =
      (fun n : ℕ ↦
        2 * (Real.pi : ℂ) * Complex.I *
          ((∫ u in Ioc (0 : ℝ) (R n), Real.exp (-u) * spectralDensityS α β γ t u : ℝ) : ℂ) +
        Complex.I * (∫ y : ℝ, G ((-R n : ℝ) + (y : ℂ) * Complex.I))) :=
    funext fun n ↦ hlim_δ (R n) (hR_gt_one n)
  rw [hev_R] at hconst_R
  have hfinal := tendsto_nhds_unique hconst_R (by simpa using hspec_lim.add hleft_R_zero)
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, G ((1 : ℂ) + (v : ℂ) * Complex.I) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.I * ∫ v : ℝ, G ((1 : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [← mul_assoc, one_div_mul_eq_div, one_div_mul_eq_div, div_mul_eq_mul_div,
      mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]
  change (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, G ((1 : ℂ) + (v : ℂ) * Complex.I) = _
  rw [hdiv, hfinal, ← mul_assoc, one_div_mul_eq_div, div_self h2piI, one_mul]

/-- Laplace transform representation of the causal convolution $\{\rho_{\alpha, \beta}^\gamma \star
f_\alpha(\cdot \mid t)\}(x)$ (`eq:LaplaceSabg`): for all $0 < \alpha < 1$,
$\alpha \gamma < \beta < \alpha \gamma + 1$, $t > 0$, and $x > 0$,
$$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)
  = \int_0^\infty e^{-x u}\,s_{\alpha, \beta}^\gamma(u \mid t)\,du.$$ -/
theorem causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS {α β γ t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ_low : α * γ < β)
    (hβ_high : β < α * γ + 1) (ht : 0 < t) (hx : 0 < x) :
    causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityS α β γ t u := by
  have hone : ∀ (t' : ℝ), 0 < t' →
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t') 1 =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * spectralDensityS α β γ t' u := by
    intro t' ht'
    have hc := (bromwich_integral_causalConv_rhoThree_one hα0 hα1 hβ_low ht').trans
      (bromwich_eq_laplace_spectralDensityS_one hα0 hα1 hβ_low hβ_high ht')
    exact Complex.ofReal_injective hc
  set t' : ℝ := t * x ^ (-α)
  have ht' : 0 < t' := mul_pos ht (Real.rpow_pos_of_pos hx _)
  have hlhs_scale : causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x =
      x ^ (β - α * γ - 1) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t') 1 := by
    rw [causalConv_rhoThree_stableSubDensity_eq hα0 hα1 ht hx,
      causalConv_rhoThree_stableSubDensity_eq hα0 hα1 ht' zero_lt_one, one_mul]
    have ht'_pow : t' ^ (-1 / α) = t ^ (-1 / α) * x := by
      dsimp [t']
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        show -α * (-1 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one]
    have ht'_pre : (t') ^ ((β - 1) / α - γ) = t ^ ((β - 1) / α - γ) * x ^ (1 - β + α * γ) := by
      dsimp [t']
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      congr 2; field_simp [hα0.ne']; ring
    rw [ht'_pow, ht'_pre]
    calc t ^ ((β - 1) / α - γ) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
            (x * t ^ (-1 / α)) =
          (t ^ ((β - 1) / α - γ) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
            (t ^ (-1 / α) * x)) * (x ^ (β - α * γ - 1) * x ^ (1 - β + α * γ)) := by
          rw [← Real.rpow_add hx, show β - α * γ - 1 + (1 - β + α * γ) = 0 by ring,
            Real.rpow_zero, mul_one, mul_comm (t ^ (-1 / α)) x]
      _ = x ^ (β - α * γ - 1) * (t ^ ((β - 1) / α - γ) * x ^ (1 - β + α * γ) *
            causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (t ^ (-1 / α) * x)) := by
          ring
  have hrhs_scale : (∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityS α β γ t u) =
      x ^ (β - α * γ - 1) *
        ∫ w in Ioi (0 : ℝ), Real.exp (-w) * spectralDensityS α β γ t' w := by
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun w : ℝ ↦ Real.exp (-w) * spectralDensityS α β γ t' w) 0 hx
    simp only [mul_zero, smul_eq_mul] at hchg
    have hx_split : x ^ (β - α * γ - 1) = (x ^ (β - α * γ - 1) * x) * x⁻¹ := by
      rw [mul_inv_cancel_right₀ hx.ne']
    rw [hx_split, mul_assoc (x ^ (β - α * γ - 1) * x), ← hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [spectralDensityS_of_pos α β γ t hu0, spectralDensityS_of_pos α β γ t' (mul_pos hx hu0)]
    have hpow_u : (x * u) ^ (α * γ - β) = x ^ (α * γ - β) * u ^ (α * γ - β) :=
      Real.mul_rpow hx.le hu0.le
    have hpow_t' : t' * (x * u) ^ α = t * u ^ α := by
      calc t' * (x * u) ^ α
          = t * x ^ (-α) * (x ^ α * u ^ α) := by dsimp [t']; rw [Real.mul_rpow hx.le hu0.le]
        _ = t * (x ^ (-α) * x ^ α) * u ^ α := by ring
        _ = t * u ^ α := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]
    have hcexp_t' :
        Complex.exp (-(t' : ℂ) * ((((x * u) ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))) := by
      congr 1
      calc -(t' : ℂ) * ((((x * u) ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I))
          = -((t' * (x * u) ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = -((t * u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by rw [hpow_t']
        _ = -(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
    have hxp : x ^ (β - α * γ - 1) * x ^ (α * γ - β) = x⁻¹ := by
      rw [← Real.rpow_add hx, show β - α * γ - 1 + (α * γ - β) = -1 by ring, Real.rpow_neg_one]
    rw [hpow_u, hcexp_t']
    calc Real.exp (-(x * u)) * (Real.pi⁻¹ *
          (((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im)
      _ = (x * x⁻¹) * (Real.exp (-(x * u)) * (Real.pi⁻¹ *
            (((u ^ (α * γ - β) : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
                Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im)) := by
          rw [mul_inv_cancel₀ hx.ne', one_mul]
      _ = (x * (x ^ (β - α * γ - 1) * x ^ (α * γ - β))) *
            (Real.exp (-(x * u)) * (Real.pi⁻¹ *
              (((u ^ (α * γ - β) : ℝ) : ℂ) *
                Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
                  Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im)) := by rw [hxp]
      _ = (x ^ (β - α * γ - 1) * x) * (Real.exp (-(x * u)) *
            (Real.pi⁻¹ * (((x ^ (α * γ - β) * u ^ (α * γ - β) : ℝ) : ℂ) *
              Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(t : ℂ) * (((u ^ α : ℝ) : ℂ) *
                Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I)))).im)) := by
          simp only [Complex.ofReal_mul, mul_assoc, Complex.im_ofReal_mul]
          ring
  rw [hlhs_scale, hone t' ht', hrhs_scale]

/-! ### Hybrid Gamma-Mixture Integral Identities on $0 < \alpha < 1$ -/

/-- Hybrid Gamma-mixture integral identity reproducing
$\Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ across the entire
parameter range $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta < \alpha \gamma + 1$,
$\lambda > 0$, and $x > 0$ (Section 6, lines 1319–1330):
$$\int_0^\infty t^{\gamma - 1} e^{-\lambda t}
    \left(\int_0^\infty e^{-x u}\,s_{\alpha, \beta}^\gamma(u \mid t)\,du\right) dt
  = \Gamma(\gamma)\,x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha).$$ -/
theorem hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ_low : α * γ < β)
    (hβ_high : β < α * γ + 1) (hlam : 0 < lam) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * Real.exp (-(lam * t)) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityS α β γ t u) =
      Real.Gamma γ * (x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) := by
  rw [gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ_low hlam hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [← causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS
      hα0 hα1 hβ_low hβ_high ht0 hx, wThree_def]
  have hpow : t ^ γ * t⁻¹ = t ^ (γ - 1) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← sub_eq_add_neg]
  calc t ^ (γ - 1) * Real.exp (-(lam * t)) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x
      = (t ^ γ * t⁻¹) * Real.exp (-(lam * t)) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x := by rw [hpow]
    _ = t ^ γ * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x * t⁻¹ *
          Real.exp (-(lam * t)) := by ring

/-- Combined hybrid integral identity equating the Gamma-weighted Laplace transform of
$s_{\alpha, \beta}^\gamma(\cdot \mid t)$ to $\Gamma(\gamma)$ times the Laplace transform of
$r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ across the entire range $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma < \beta < \alpha \gamma + 1$, $\lambda > 0$, and $x > 0$
(Section 6, lines 1319–1330):
$$\int_0^\infty t^{\gamma - 1} e^{-\lambda t}
    \left(\int_0^\infty e^{-x u}\,s_{\alpha, \beta}^\gamma(u \mid t)\,du\right) dt
  = \Gamma(\gamma) \int_0^\infty e^{-x u}\,r_{\alpha, \beta}^\gamma(u \mid \lambda)\,du.$$ -/
theorem hybrid_integral_spectralDensityS_eq_spectralDensityR {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ_low : α * γ < β)
    (hβ_high : β < α * γ + 1) (hlam : 0 < lam) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * Real.exp (-(lam * t)) *
        ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityS α β γ t u) =
      Real.Gamma γ * ∫ u in Ioi (0 : ℝ),
        Real.exp (-(x * u)) * spectralDensityR α β γ lam u := by
  have hβ0 : 0 < β := lt_trans (mul_pos hα0 hγ) hβ_low
  rw [hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar
      hα0 hα1 hγ hβ_low hβ_high hlam hx,
    rpow_mul_prabhakar_eq_laplace_spectralDensityR hα0 hα1 hγ hβ0 hβ_high hlam hx]

end Papers.arxiv_2301_01466
