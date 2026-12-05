module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Samuel C. Crew, S.
   Jonathan Chapman, "Exponential Asymptotics using Numerical Rational Approximation in Linear
   Differential Equations", arXiv:2312.07773, https://arxiv.org/abs/2312.07773, DOI:
   https://doi.org/10.1017/S1446181124000038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07773.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Comparison of Exponential Contributions and Nonlinear Extension

Formalization of Sections 4 and 5 of Lustri, Crew, and Chapman (`arXiv:2312.07773`), together with
intended-domain joint non-vacuity and compiled-source discrepancy disproofs.

## Main declarations

* `Papers.arxiv_2312_07773.exactExpAmplitude`,
  `Papers.arxiv_2312_07773.rationalExpAmplitudeBound`,
  `Papers.arxiv_2312_07773.amplitudeRelativeError`: amplitude envelope of the exact exponentially
  small oscillation, upper-half-plane rational amplitude sum, and relative amplitude error.
* `Papers.arxiv_2312_07773.abs_exactExpOscillation_le`: positivity of `exactExpAmplitude` and
  pointwise oscillation bound
  $|u_{\mathrm{exp}}(x)| \le 2\sqrt{\pi/\epsilon}\,\mathrm{e}^{-1/\epsilon}$.
* `Papers.arxiv_2312_07773.tendsto_rational_div_exact_amplitude_zero`,
  `Papers.arxiv_2312_07773.tendsto_amplitudeRelativeError_one`,
  `Papers.arxiv_2312_07773.tendsto_rationalExpContribution_div_exact_amplitude_zero`: asymptotic
  breakdown as $\epsilon \to 0^+$ when all upper-half-plane rational poles satisfy
  $\mathrm{Im}(p_r) > 1$.
* `Papers.arxiv_2312_07773.single_pole_pair_approx_bound`: quantitative error bound for a
  single upper-half-plane pole pair near $z = \mathrm{i}$ in terms of
  $\|p_1 - \mathrm{i}\| / \epsilon$ and residue deviation from
  $\sqrt{\epsilon/\pi}\,\mathrm{e}^{-\mathrm{i}\pi/4}$.
* `Papers.arxiv_2312_07773.nonlinLeadingOrder_sq_eq`,
  `Papers.arxiv_2312_07773.isNonlinearODE_zero_nonlinLeadingOrder`,
  `Papers.arxiv_2312_07773.nonlinLeadingOrder_sq_real_decomp`,
  `Papers.arxiv_2312_07773.nonlinMappedLeadingOrder_sq`: algebraic identities for the nonlinear
  leading-order solution $u_0$, its $\epsilon = 0$ ODE balance, its real-axis square
  decomposition, and the square-root mapped AAA approximation.
* `Papers.arxiv_2312_07773.intended_domain_nonvacuity_witness`: explicit simultaneous witness
  for the intended real-axis oscillatory and upper-half-plane pole regimes.
* `Papers.arxiv_2312_07773.erratum_integral_not_integrable`,
  `Papers.arxiv_2312_07773.erratum_exact_stokes_jump_sign_and_factor`,
  `Papers.arxiv_2312_07773.erratum_rational_series_alternating_sign`,
  `Papers.arxiv_2312_07773.erratum_rational_jump_and_lhp_blowup`: disproofs documenting
  compiled discrepancies in `README.md#formalization-notes`.

## Source correspondence

`main.tex` (`arXiv:2312.07773`):
* Section 4 (`main.tex:584-736`), Eq. `(4.1)` (`main.tex:708`): `exactExpAmplitude`,
  `rationalExpAmplitudeBound`, `amplitudeRelativeError`, `abs_exactExpOscillation_le`,
  `tendsto_rational_div_exact_amplitude_zero`, `tendsto_amplitudeRelativeError_one`,
  `tendsto_rationalExpContribution_div_exact_amplitude_zero`, `single_pole_pair_approx_bound`.
* Section 5 (`main.tex:738-832`), Eqs. `\eqref{e.nonlinode}`–`\eqref{e.nonlinAAALO}`
  (`main.tex:749-763`): `nonlinLeadingOrder_sq_eq`, `isNonlinearODE_zero_nonlinLeadingOrder`,
  `nonlinLeadingOrder_sq_real_decomp`, `nonlinMappedLeadingOrder_sq`.
* Errata (`main.tex:130`, `main.tex:295,299,332,357-374`, `main.tex:472`, `main.tex:574-578`):
  `erratum_integral_not_integrable`, `erratum_exact_stokes_jump_sign_and_factor`,
  `erratum_rational_series_alternating_sign`, `erratum_rational_jump_and_lhp_blowup`.
-/

public section

open Complex Filter Topology MeasureTheory

namespace Papers.arxiv_2312_07773

/-! ### 1. Section 4: Amplitude comparison and small-$\epsilon$ breakdown -/

/-- Exact exponentially small oscillation amplitude
$2 \sqrt{\pi / \epsilon}\, \mathrm{e}^{-1 / \epsilon}$ (matching `|exactExpOscillation ε x|`). -/
@[expose] noncomputable def exactExpAmplitude (ε : ℝ) : ℝ :=
  2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)

theorem exactExpAmplitude_def (ε : ℝ) :
    exactExpAmplitude ε = 2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) := rfl

/-- Upper-half-plane rational Stokes amplitude bound
$\sum_{\mathrm{Im}(p_r) > 0} \frac{2 \pi \|a_r\|}{\epsilon}
\mathrm{e}^{-\mathrm{Im}(p_r) / \epsilon}$. -/
@[expose] noncomputable def rationalExpAmplitudeBound {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (ε : ℝ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im),
    (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε)

theorem rationalExpAmplitudeBound_def {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (ε : ℝ) :
    rationalExpAmplitudeBound a p ε =
      ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im),
        (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := rfl

/-- Relative amplitude approximation error $1 - \mathrm{ApproxAmp} / \mathrm{TrueAmp}$. -/
@[expose] noncomputable def amplitudeRelativeError (approxAmp trueAmp : ℝ) : ℝ :=
  1 - approxAmp / trueAmp

theorem amplitudeRelativeError_def (approxAmp trueAmp : ℝ) :
    amplitudeRelativeError approxAmp trueAmp = 1 - approxAmp / trueAmp := rfl

/-- For $\epsilon > 0$ and $x \in \mathbb{R}$, the exact Stokes oscillation is bounded in modulus
by the strictly positive envelope `exactExpAmplitude ε`. -/
theorem abs_exactExpOscillation_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |exactExpOscillation ε x| ≤ exactExpAmplitude ε ∧ 0 < exactExpAmplitude ε := by
  have hsqrt : 0 < Real.sqrt (Real.pi / ε) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hε)
  have hamp : 0 < exactExpAmplitude ε := by
    rw [exactExpAmplitude_def]
    positivity
  refine ⟨?_, hamp⟩
  rw [exactExpOscillation_def, abs_mul, abs_mul, abs_mul,
    show |(-2 : ℝ)| = 2 by norm_num,
    abs_of_pos hsqrt, abs_of_pos (Real.exp_pos _), ← exactExpAmplitude_def]
  exact mul_le_of_le_one_right hamp.le (Real.abs_cos_le_one _)

private lemma norm_rationalPoleJump_eq (a p : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖rationalPoleJump a p ε x‖ = (Real.pi * ‖a‖ / ε) * Real.exp (-p.im / ε) := by
  rw [rationalPoleJump_def, norm_mul, norm_neg, norm_div, norm_mul]
  have hre : (-I * ((x : ℂ) - p) / (ε : ℂ)).re = -p.im / ε := by
    have hnum : (-I * ((x : ℂ) - p)).re = -p.im := by
      simp [sub_eq_add_neg, mul_add]
    rw [Complex.div_ofReal_re, hnum]
  rw [Complex.norm_exp, hre, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hε.le]

private lemma tendsto_inv_sqrt_mul_exp_neg_div_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ (Real.sqrt ε)⁻¹ * Real.exp (-δ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun ε : ℝ ↦ δ * ε⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsum : Tendsto (fun ε : ℝ ↦ (Real.sqrt δ)⁻¹ * ((δ * ε⁻¹) * Real.exp (-(δ * ε⁻¹)) +
      Real.exp (-(δ * ε⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((h1.add h2).comp hu).const_mul (Real.sqrt δ)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε0 : 0 ≤ ε := hε.le
    have hu_nn : 0 ≤ δ * ε⁻¹ := by positivity
    have hsqrt_le : Real.sqrt (δ * ε⁻¹) ≤ δ * ε⁻¹ + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hsqrt_eq : (Real.sqrt ε)⁻¹ = (Real.sqrt δ)⁻¹ * Real.sqrt (δ * ε⁻¹) := by
      rw [Real.sqrt_mul hδ.le, Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hδ).ne']
    have hexp_eq : -δ / ε = -(δ * ε⁻¹) := by ring
    rw [hsqrt_eq, hexp_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg δ))
    calc
      Real.sqrt (δ * ε⁻¹) * Real.exp (-(δ * ε⁻¹))
        ≤ (δ * ε⁻¹ + 1) * Real.exp (-(δ * ε⁻¹)) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
      _ = δ * ε⁻¹ * Real.exp (-(δ * ε⁻¹)) + Real.exp (-(δ * ε⁻¹)) := by ring

private lemma single_pole_ratio_eq (a p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ((2 * Real.pi * ‖a‖ / ε) * Real.exp (-p.im / ε)) / exactExpAmplitude ε =
      Real.sqrt Real.pi * ‖a‖ * ((Real.sqrt ε)⁻¹ * Real.exp (-(p.im - 1) / ε)) := by
  rw [exactExpAmplitude_def, Real.sqrt_div Real.pi_pos.le]
  have hpi : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := Real.div_sqrt
  have hεs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hexp : Real.exp (-p.im / ε) / Real.exp (-1 / ε) = Real.exp (-(p.im - 1) / ε) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    ((2 * Real.pi * ‖a‖ / ε) * Real.exp (-p.im / ε)) /
        (2 * (Real.sqrt Real.pi / Real.sqrt ε) * Real.exp (-1 / ε))
      = ((2 * Real.pi * ‖a‖ / ε) / (2 * (Real.sqrt Real.pi / Real.sqrt ε))) *
          (Real.exp (-p.im / ε) / Real.exp (-1 / ε)) := by ring
    _ = ((Real.pi / Real.sqrt Real.pi) * ‖a‖ * (Real.sqrt ε / ε)) *
          Real.exp (-(p.im - 1) / ε) := by
        rw [hexp, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          mul_inv, mul_inv, inv_inv]
        ring
    _ = Real.sqrt Real.pi * ‖a‖ * ((Real.sqrt ε)⁻¹ * Real.exp (-(p.im - 1) / ε)) := by
        rw [hpi]
        have hinv : Real.sqrt ε / ε = (Real.sqrt ε)⁻¹ := by
          calc
            Real.sqrt ε / ε = Real.sqrt ε / (Real.sqrt ε ^ 2) := by rw [hεs]
            _ = (Real.sqrt ε)⁻¹ := by rw [sq, div_self_mul_self']
        rw [hinv]
        ring

private lemma tendsto_finset_sum_zero {α : Type*} (S : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ r ∈ S, Tendsto (f r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∑ r ∈ S, f r ε) (𝓝[>] 0) (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : Tendsto (f a) (𝓝[>] 0) (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun ε : ℝ ↦ ∑ r ∈ s, f r ε) (𝓝[>] 0) (𝓝 0) :=
      ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-- Breakdown of the rational approximation in the $\epsilon \to 0^+$ limit: whenever every
upper-half-plane rational pole has imaginary part strictly greater than $1$, the ratio of the
rational Stokes amplitude bound to the exact oscillation amplitude converges to $0$. -/
theorem tendsto_rational_div_exact_amplitude_zero {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (hp : ∀ r : ι, 0 < (p r).im → 1 < (p r).im) :
    Tendsto (fun ε : ℝ ↦ rationalExpAmplitudeBound a p ε / exactExpAmplitude ε)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  let S := Finset.univ.filter (fun r ↦ 0 < (p r).im)
  have hterm : ∀ r ∈ S,
      Tendsto (fun ε : ℝ ↦ ((2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε)) /
        exactExpAmplitude ε) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hpos : 0 < (p r).im := (Finset.mem_filter.mp hr).2
    have hδ : 0 < (p r).im - 1 := sub_pos.mpr (hp r hpos)
    have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt Real.pi * ‖a r‖ *
        ((Real.sqrt ε)⁻¹ * Real.exp (-((p r).im - 1) / ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_inv_sqrt_mul_exp_neg_div_zero hδ).const_mul
        (Real.sqrt Real.pi * ‖a r‖)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (single_pole_ratio_eq (a r) (p r) hε).symm
  have hsum : Tendsto (fun ε : ℝ ↦ ∑ r ∈ S,
      ((2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε)) / exactExpAmplitude ε)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_finset_sum_zero S _ hterm
  refine hsum.congr ?_
  intro ε
  rw [rationalExpAmplitudeBound_def, Finset.sum_div]

/-- Consequently, when all upper-half-plane poles satisfy $\mathrm{Im}(p_r) > 1$, the
relative amplitude error tends to $1$ as $\epsilon \to 0^+$. -/
theorem tendsto_amplitudeRelativeError_one {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (hp : ∀ r : ι, 0 < (p r).im → 1 < (p r).im) :
    Tendsto (fun ε : ℝ ↦
        amplitudeRelativeError (rationalExpAmplitudeBound a p ε) (exactExpAmplitude ε))
      (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_rational_div_exact_amplitude_zero a p hp)
  simpa [amplitudeRelativeError_def] using h

/-- Likewise, for every $x \in \mathbb{R}$, the normalized modulus of the rational Stokes
contribution $\hat{u}_{\mathrm{exp}}(x)$ vanishes as $\epsilon \to 0^+$. -/
theorem tendsto_rationalExpContribution_div_exact_amplitude_zero {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (hp : ∀ r : ι, 0 < (p r).im → 1 < (p r).im) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ |rationalExpContribution a p ε x| / exactExpAmplitude ε)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rational_div_exact_amplitude_zero a p hp) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg (abs_nonneg _) (abs_exactExpOscillation_le hε x).2.le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hamp : 0 < exactExpAmplitude ε := (abs_exactExpOscillation_le hε x).2
    refine div_le_div_of_nonneg_right ?_ hamp.le
    rw [rationalExpContribution_def, rationalExpAmplitudeBound_def]
    calc
      |∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
          2 * (rationalPoleJump (a r) (p r) ε x).re|
        ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
            |2 * (rationalPoleJump (a r) (p r) ε x).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
            (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc
            2 * |(rationalPoleJump (a r) (p r) ε x).re|
              ≤ 2 * ‖rationalPoleJump (a r) (p r) ε x‖ := by
                gcongr
                exact Complex.abs_re_le_norm _
            _ = (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := by
                rw [norm_rationalPoleJump_eq (a r) (p r) hε x]
                ring
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im),
            (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact hr.1
          · intro r _ _
            positivity

private noncomputable def exactTargetResidue (ε : ℝ) : ℂ :=
  (Real.sqrt (ε / Real.pi) : ℂ) * Complex.exp (-I * Real.pi / 4)

private lemma norm_exactTargetResidue (ε : ℝ) :
    ‖exactTargetResidue ε‖ = Real.sqrt (ε / Real.pi) := by
  rw [exactTargetResidue, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  have hre : (-I * (Real.pi : ℂ) / 4).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]

private lemma two_re_rationalPoleJump_exactTarget {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    2 * (rationalPoleJump (exactTargetResidue ε) I ε x).re = exactExpOscillation ε x := by
  rw [rationalPoleJump_def, exactTargetResidue, exactExpOscillation_def]
  have hpref :
      (-((Real.pi : ℂ) * ((Real.sqrt (ε / Real.pi) : ℂ) * Complex.exp (-I * Real.pi / 4)) /
        (ε : ℂ))) * Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ)) =
      ((-Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
        Complex.exp (-I * Real.pi / 4 + -I * ((x : ℂ) - I) / (ε : ℂ)) := by
    rw [Complex.exp_add]
    have hscalar :
        Real.pi * Real.sqrt (ε / Real.pi) / ε = Real.sqrt (Real.pi / ε) := by
      rw [Real.sqrt_div hε.le, Real.sqrt_div Real.pi_pos.le]
      have hpi : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := Real.div_sqrt
      have hεs : Real.sqrt ε / ε = (Real.sqrt ε)⁻¹ := by
        calc
          Real.sqrt ε / ε = Real.sqrt ε / (Real.sqrt ε ^ 2) := by rw [Real.sq_sqrt hε.le]
          _ = (Real.sqrt ε)⁻¹ := by rw [sq, div_self_mul_self']
      calc
        Real.pi * (Real.sqrt ε / Real.sqrt Real.pi) / ε
          = (Real.pi / Real.sqrt Real.pi) * (Real.sqrt ε / ε) := by ring
        _ = Real.sqrt Real.pi * (Real.sqrt ε)⁻¹ := by rw [hpi, hεs]
        _ = Real.sqrt Real.pi / Real.sqrt ε := by rw [div_eq_mul_inv]
    have hcast :
        (Real.pi : ℂ) * (Real.sqrt (ε / Real.pi) : ℂ) / (ε : ℂ) =
          ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
      exact_mod_cast hscalar
    calc
      (-((Real.pi : ℂ) * ((Real.sqrt (ε / Real.pi) : ℂ) * Complex.exp (-I * Real.pi / 4)) /
          (ε : ℂ))) * Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ))
        = -((Real.pi : ℂ) * (Real.sqrt (ε / Real.pi) : ℂ) / (ε : ℂ)) *
            (Complex.exp (-I * Real.pi / 4) * Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ))) := by
          ring
      _ = ((-Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
            (Complex.exp (-I * Real.pi / 4) * Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ))) := by
          rw [hcast]; push_cast; ring
  rw [hpref, Complex.re_ofReal_mul, Complex.exp_re]
  have hre : (-I * (Real.pi : ℂ) / 4 + -I * ((x : ℂ) - I) / (ε : ℂ)).re = -1 / ε := by
    have h1 : (-I * (Real.pi : ℂ) / 4).re = 0 := by simp
    have h2 : (-I * ((x : ℂ) - I) / (ε : ℂ)).re = -1 / ε := by
      rw [Complex.div_ofReal_re]
      simp [sub_eq_add_neg, mul_add]
    rw [Complex.add_re, h1, h2, zero_add]
  have him : (-I * (Real.pi : ℂ) / 4 + -I * ((x : ℂ) - I) / (ε : ℂ)).im =
      -(x / ε + Real.pi / 4) := by
    have h1 : (-I * (Real.pi : ℂ) / 4).im = -Real.pi / 4 := by simp [div_eq_mul_inv]
    have h2 : (-I * ((x : ℂ) - I) / (ε : ℂ)).im = -x / ε := by
      rw [Complex.div_ofReal_im]
      simp [sub_eq_add_neg, mul_add]
    rw [Complex.add_im, h1, h2]
    ring
  rw [hre, him, Real.cos_neg]
  ring

private lemma norm_exp_sub_one_le_norm_mul_exp (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h1 : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  have h2 : -‖w‖ + 1 ≤ Real.exp (-‖w‖) := Real.add_one_le_exp (-‖w‖)
  have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos ‖w‖).le
  rw [add_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos ‖w‖).ne'] at hmul
  linarith

/-- Quantitative single-pole-pair approximation bound: for $\epsilon > 0$ and
$\mathrm{Im}(p_1) > 0$, the error between
$2 \mathrm{Re}(\text{pole jump at } (a_1, p_1))$ and the exact Stokes oscillation is
explicitly controlled by the residue deviation from
$\sqrt{\epsilon/\pi}\,\mathrm{e}^{-\mathrm{i}\pi/4}$ and the dimensionless pole offset
$\|p_1 - \mathrm{i}\| / \epsilon$. -/
theorem single_pole_pair_approx_bound (a₁ p₁ : ℂ) {ε : ℝ} (hε : 0 < ε) (hp₁ : 0 < p₁.im)
    (x : ℝ) :
    |2 * (rationalPoleJump a₁ p₁ ε x).re - exactExpOscillation ε x| ≤
      (2 * Real.pi / ε) *
          ‖a₁ - (Real.sqrt (ε / Real.pi) : ℂ) * Complex.exp (-I * Real.pi / 4)‖ +
        exactExpAmplitude ε * (‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε) := by
  let a₀ := exactTargetResidue ε
  rw [← two_re_rationalPoleJump_exactTarget hε x]
  have hdiff_re :
      |2 * (rationalPoleJump a₁ p₁ ε x).re - 2 * (rationalPoleJump a₀ I ε x).re| ≤
        2 * ‖rationalPoleJump a₁ p₁ ε x - rationalPoleJump a₀ I ε x‖ := by
    have hrew : 2 * (rationalPoleJump a₁ p₁ ε x).re - 2 * (rationalPoleJump a₀ I ε x).re =
        2 * (rationalPoleJump a₁ p₁ ε x - rationalPoleJump a₀ I ε x).re := by simp [mul_sub]
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact Complex.abs_re_le_norm _
  have hdecomp :
      rationalPoleJump a₁ p₁ ε x - rationalPoleJump a₀ I ε x =
        rationalPoleJump (a₁ - a₀) p₁ ε x +
          rationalPoleJump a₀ I ε x * (Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1) := by
    rw [rationalPoleJump_def, rationalPoleJump_def, rationalPoleJump_def]
    have hexp_split :
        Complex.exp (-I * ((x : ℂ) - p₁) / (ε : ℂ)) =
          Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ)) *
            Complex.exp (I * (p₁ - I) / (ε : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_split]
    ring
  have hterm1 : 2 * ‖rationalPoleJump (a₁ - a₀) p₁ ε x‖ ≤ (2 * Real.pi / ε) * ‖a₁ - a₀‖ := by
    rw [norm_rationalPoleJump_eq (a₁ - a₀) p₁ hε x]
    have hexp_le : Real.exp (-p₁.im / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp₁.le) hε.le)
    calc
      2 * ((Real.pi * ‖a₁ - a₀‖ / ε) * Real.exp (-p₁.im / ε))
        ≤ 2 * ((Real.pi * ‖a₁ - a₀‖ / ε) * 1) := by gcongr
      _ = (2 * Real.pi / ε) * ‖a₁ - a₀‖ := by ring
  have hterm2 :
      2 * ‖rationalPoleJump a₀ I ε x * (Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1)‖ ≤
        exactExpAmplitude ε * (‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε) := by
    rw [norm_mul, norm_rationalPoleJump_eq a₀ I hε x, norm_exactTargetResidue ε]
    have hw_norm : ‖I * (p₁ - I) / (ε : ℂ)‖ = ‖p₁ - I‖ / ε := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
    have hexp_bound :
        ‖Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1‖ ≤
          (‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε) := by
      rw [← hw_norm]
      exact norm_exp_sub_one_le_norm_mul_exp _
    have hpref :
        2 * ((Real.pi * Real.sqrt (ε / Real.pi) / ε) * Real.exp (-I.im / ε)) =
          exactExpAmplitude ε := by
      rw [exactExpAmplitude_def, Complex.I_im, Real.sqrt_div hε.le, Real.sqrt_div Real.pi_pos.le]
      have hpi : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := Real.div_sqrt
      have hεs : Real.sqrt ε / ε = (Real.sqrt ε)⁻¹ := by
        calc
          Real.sqrt ε / ε = Real.sqrt ε / (Real.sqrt ε ^ 2) := by rw [Real.sq_sqrt hε.le]
          _ = (Real.sqrt ε)⁻¹ := by rw [sq, div_self_mul_self']
      calc
        2 * ((Real.pi * (Real.sqrt ε / Real.sqrt Real.pi) / ε) * Real.exp (-1 / ε))
          = 2 * (Real.pi / Real.sqrt Real.pi) * (Real.sqrt ε / ε) * Real.exp (-1 / ε) := by ring
        _ = 2 * Real.sqrt Real.pi * (Real.sqrt ε)⁻¹ * Real.exp (-1 / ε) := by rw [hpi, hεs]
        _ = 2 * (Real.sqrt Real.pi / Real.sqrt ε) * Real.exp (-1 / ε) := by
          rw [div_eq_mul_inv]
          ring
    calc
      2 * ((Real.pi * Real.sqrt (ε / Real.pi) / ε) * Real.exp (-I.im / ε) *
          ‖Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1‖)
        = (2 * ((Real.pi * Real.sqrt (ε / Real.pi) / ε) * Real.exp (-I.im / ε))) *
            ‖Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1‖ := by ring
      _ = exactExpAmplitude ε * ‖Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1‖ := by rw [hpref]
      _ ≤ exactExpAmplitude ε * ((‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε)) := by
          gcongr
          exact (abs_exactExpOscillation_le hε x).2.le
      _ = exactExpAmplitude ε * (‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε) := by ring
  calc
    |2 * (rationalPoleJump a₁ p₁ ε x).re - 2 * (rationalPoleJump a₀ I ε x).re|
      ≤ 2 * ‖rationalPoleJump a₁ p₁ ε x - rationalPoleJump a₀ I ε x‖ := hdiff_re
    _ ≤ 2 * (‖rationalPoleJump (a₁ - a₀) p₁ ε x‖ +
          ‖rationalPoleJump a₀ I ε x * (Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1)‖) := by
        rw [hdecomp]
        gcongr
        exact norm_add_le _ _
    _ = 2 * ‖rationalPoleJump (a₁ - a₀) p₁ ε x‖ +
          2 * ‖rationalPoleJump a₀ I ε x * (Complex.exp (I * (p₁ - I) / (ε : ℂ)) - 1)‖ := by ring
    _ ≤ (2 * Real.pi / ε) * ‖a₁ - a₀‖ +
          exactExpAmplitude ε * (‖p₁ - I‖ / ε) * Real.exp (‖p₁ - I‖ / ε) := add_le_add hterm1 hterm2

/-! ### 2. Section 5: Nonlinear differential equation identities -/

/-- Exact square of the nonlinear leading-order profile $u_0(z)$, verifying the $\epsilon = 0$
balance in `\eqref{e.nonlinode}`. -/
theorem nonlinLeadingOrder_sq_eq (z : ℂ) :
    (nonlinLeadingOrder z) ^ 2 =
      (81 / 1024 : ℂ) * ((z - I) ^ (-(1 / 2 : ℂ)) + (z + I) ^ (-(1 / 2 : ℂ))) ^ 2 := by
  rw [nonlinLeadingOrder_def]
  ring

/-- `nonlinLeadingOrder` is an exact solution of the $\epsilon = 0$ nonlinear balance
`IsNonlinearODE 0 nonlinLeadingOrder z` (`\eqref{e.nonlinode}`, `main.tex:749`). -/
theorem isNonlinearODE_zero_nonlinLeadingOrder (z : ℂ) :
    IsNonlinearODE 0 nonlinLeadingOrder z := by
  rw [isNonlinearODE_iff]
  simp [nonlinLeadingOrder_sq_eq z]

/-- Along the real axis $x \in \mathbb{R}$, $(x - \mathrm{i})^{-1/2}$ and
$(x + \mathrm{i})^{-1/2}$ are complex conjugates, yielding the partial-fraction and inverse
square-root decomposition `\eqref{e.u02}` of $u_0(x)^2$. -/
theorem nonlinLeadingOrder_sq_real_decomp (x : ℝ) :
    (nonlinLeadingOrder x) ^ 2 =
      (81 / 1024 : ℂ) *
        (1 / ((x : ℂ) - I) + 1 / ((x : ℂ) + I) + 2 / (Real.sqrt (x ^ 2 + 1) : ℂ)) := by
  rw [nonlinLeadingOrder_sq_eq]
  congr 1
  set w : ℂ := (x : ℂ) - I
  have hw_im : w.im = -1 := by simp [w]
  have hw_arg : w.arg ≠ Real.pi := by
    intro hpi
    have him0 : w.im = 0 := (Complex.arg_eq_pi_iff.mp hpi).2
    linarith
  have hw_conj : starRingEnd ℂ w = (x : ℂ) + I := by
    apply Complex.ext <;> simp [w]
  have hA2 : w ^ (-(1 / 2 : ℂ)) * w ^ (-(1 / 2 : ℂ)) = 1 / w := by
    rw [Complex.cpow_neg_half_mul_self, one_div]
  have hB2 : (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) =
      1 / starRingEnd ℂ w := by
    rw [Complex.cpow_neg_half_mul_self, one_div]
  have hB_conj :
      (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ (w ^ (-(1 / 2 : ℂ))) := by
    rw [Complex.conj_cpow w (-(1 / 2 : ℂ)) hw_arg]
    have hstar_exp : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
      rw [map_neg, map_div₀, map_one, map_ofNat]
    rw [hstar_exp]
  have hnorm_w : ‖w‖ = Real.sqrt (x ^ 2 + 1) := by
    have hsq : ‖w‖ ^ 2 = x ^ 2 + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [w, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
  have hnorm_A : ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
    simpa using Complex.norm_cpow_real w (-(1 / 2 : ℝ))
  have hAB :
      w ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) =
        1 / (Real.sqrt (x ^ 2 + 1) : ℂ) := by
    rw [hB_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hnorm_A, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]
    norm_num
    rw [Real.rpow_neg_one, hnorm_w, Complex.ofReal_inv]
  rw [← hw_conj, sq (w ^ (-(1 / 2 : ℂ)) + (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)))]
  calc
    (w ^ (-(1 / 2 : ℂ)) + (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ))) *
        (w ^ (-(1 / 2 : ℂ)) + (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)))
      = w ^ (-(1 / 2 : ℂ)) * w ^ (-(1 / 2 : ℂ)) +
          (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ)) +
          2 * (w ^ (-(1 / 2 : ℂ)) * (starRingEnd ℂ w) ^ (-(1 / 2 : ℂ))) := by ring
    _ = 1 / w + 1 / starRingEnd ℂ w + 2 / (Real.sqrt (x ^ 2 + 1) : ℂ) := by
        rw [hA2, hB2, hAB]
        ring

/-- Squaring the square-root mapped AAA rational approximation `\eqref{e.nonlinAAALO}` recovers
the underlying partial-fraction rational function on the slit plane. -/
theorem nonlinMappedLeadingOrder_sq {ι : Type*} [Fintype ι] (a p : ι → ℂ) (z : ℂ)
    (hz : rationalPartialFraction a p z ∈ Complex.slitPlane) :
    (nonlinMappedLeadingOrder a p z) ^ 2 = rationalPartialFraction a p z := by
  have hne : rationalPartialFraction a p z ≠ 0 := by
    intro h0
    simp [h0, Complex.mem_slitPlane_iff] at hz
  rw [nonlinMappedLeadingOrder_def, sq, ← Complex.cpow_add _ _ hne]
  norm_num

/-! ### 3. Intended-domain joint non-vacuity and compiled-source discrepancy disproofs -/

/-- Explicit witness simultaneously satisfying all domain hypotheses of `exactExpContribution`,
`rationalExpContribution`, `tendsto_rational_div_exact_amplitude_zero`,
`nonlinLeadingOrder_sq_real_decomp`, and `nonlinMappedLeadingOrder_sq`. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (x ε : ℝ) (a p : Fin 1 → ℂ),
      0 < ε ∧
      0 < x ∧
      (∀ r : Fin 1, 0 < (p r).im ∧ 1 < (p r).im ∧ (p r).re < x ∧ a r ≠ 0) ∧
      rationalPartialFraction a p (x : ℂ) ∈ Complex.slitPlane ∧
      exactExpContribution ε x = exactExpOscillation ε x ∧
      rationalExpContribution a p ε x = 2 * (rationalPoleJump (a 0) (p 0) ε x).re := by
  refine ⟨1, 1 / 5, fun _ ↦ 1 / 5, fun _ ↦ (1 / 10 : ℂ) + (11 / 10 : ℂ) * I, ?_⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro r
    fin_cases r
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.mul_re]
    norm_num
  · rw [rationalPartialFraction_def, Finset.univ_unique, Finset.sum_singleton]
    rw [Complex.mem_slitPlane_iff]
    left
    have hden : ((1 : ℝ) : ℂ) - ((1 / 10 : ℂ) + (11 / 10 : ℂ) * I) =
        (9 / 10 : ℂ) - (11 / 10 : ℂ) * I := by norm_num; ring
    rw [hden, Complex.div_re]
    norm_num [Complex.normSq_apply]
  · exact exactExpContribution_of_pos (by norm_num)
  · rw [rationalExpContribution_def, Finset.univ_unique]
    have hcond : 0 < ((1 / 10 : ℂ) + (11 / 10 : ℂ) * I).im ∧
        ((1 / 10 : ℂ) + (11 / 10 : ℂ) * I).re < (1 : ℝ) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.mul_re]
      norm_num
    rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)),
      Finset.sum_singleton]

/-- Erratum 1 (`main.tex:130`): in the closed-form integral formula `\eqref{eq.ode}`, the second
integrand has exponent $+(1 - \mathrm{i}x)t/\epsilon$ instead of $-(1 - \mathrm{i}x)t/\epsilon$.
For every $\epsilon > 0$ and $x \in \mathbb{R}$, the integrand grows like
$\mathrm{e}^{t/\epsilon}/\sqrt{t}$ and fails to be integrable on $(1, \infty)$. -/
theorem erratum_integral_not_integrable {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ¬ IntegrableOn
        (fun t : ℝ ↦ Complex.exp ((1 - I * (x : ℂ)) * (t : ℂ) / (ε : ℂ)) / (Real.sqrt t : ℂ))
        (Set.Ioi (1 : ℝ)) := by
  intro hint
  have hnorm_int : IntegrableOn
      (fun t : ℝ ↦ ‖Complex.exp ((1 - I * (x : ℂ)) * (t : ℂ) / (ε : ℂ)) / (Real.sqrt t : ℂ)‖)
      (Set.Ioi (1 : ℝ)) := hint.norm
  have hmeas :
      AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-1 : ℝ)) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : t ≠ 0 := by
      have : (1 : ℝ) < t := ht
      linarith
    exact ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const _ _ (Or.inl ht0))
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    refine hnorm_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := by linarith
    have hre : ((1 - I * (x : ℂ)) * (t : ℂ) / (ε : ℂ)).re = t / ε := by
      rw [Complex.div_ofReal_re]
      simp [sub_eq_add_neg, add_mul]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg_one, norm_div,
      Complex.norm_exp, hre, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    have hexp1 : 1 ≤ Real.exp (t / ε) := Real.one_le_exp (div_nonneg ht0.le hε.le)
    have hsqrt_le : Real.sqrt t ≤ t := by
      rw [Real.sqrt_le_iff]
      exact ⟨ht0.le, by nlinarith⟩
    calc
      t⁻¹ ≤ (Real.sqrt t)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr ht0) hsqrt_le
      _ = 1 / Real.sqrt t := (one_div _).symm
      _ ≤ Real.exp (t / ε) / Real.sqrt t := div_le_div_of_nonneg_right hexp1 (Real.sqrt_nonneg t)
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1)) hrpow_int

/-- Erratum 2 (`main.tex:295, 299, 332, 357-374`): the true Stokes-multiplier jump for
`\eqref{eq.ode}` has prefactor $-2\sqrt{\pi/\epsilon}$, whereas `\eqref{e.uexp}` (`main.tex:374`)
states $+4\sqrt{\pi/\epsilon}$ (off by $-2$) and Figure 2 (`main.tex:332`) states
$+\sqrt{4\pi/\epsilon} = +2\sqrt{\pi/\epsilon}$ (off by $-1$). -/
theorem erratum_exact_stokes_jump_sign_and_factor {ε : ℝ} (hε : 0 < ε) (x : ℝ)
    (hcos : Real.cos (x / ε + Real.pi / 4) ≠ 0) :
    4 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) * Real.cos (x / ε + Real.pi / 4) ≠
      exactExpOscillation ε x ∧
    Real.sqrt (4 * Real.pi / ε) * Real.exp (-1 / ε) * Real.cos (x / ε + Real.pi / 4) ≠
      exactExpOscillation ε x := by
  rw [exactExpOscillation_def]
  have hsqrt4 : Real.sqrt (4 * Real.pi / ε) = 2 * Real.sqrt (Real.pi / ε) := by
    have h4 : 4 * Real.pi / ε = 2 ^ 2 * (Real.pi / ε) := by ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hnz : Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) * Real.cos (x / ε + Real.pi / 4) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Real.exp_pos _).ne') hcos
    exact (Real.sqrt_pos.mpr (div_pos Real.pi_pos hε)).ne'
  refine ⟨?_, ?_⟩
  · intro h_eq; apply hnz; linarith
  · rw [hsqrt4]; intro h_eq; apply hnz; linarith

/-- Erratum 3 (`main.tex:472`): the recurrence $\hat{u}_n = -\hat{u}_{n-1}''$
(`\eqref{e.AAAu0}`) introduces an alternating sign $(-1)^n$ omitted in `\eqref{e.uhatn}`; for a
single unit-residue pole at $p_0 = 1$ and $n = 1$, $\hat{u}_1(0) = 2 \ne -2$. -/
theorem erratum_rational_series_alternating_sign :
    let a : Fin 1 → ℂ := fun _ ↦ 1
    let p : Fin 1 → ℂ := fun _ ↦ 1
    rationalSeriesTerm a p 1 0 ≠ rationalSeriesFormula a p 1 0 := by
  dsimp only
  have h0 : rationalSeriesTerm (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (1 : ℂ)) 0 =
      fun z : ℂ ↦ (z - 1)⁻¹ := by
    ext z
    simp [rationalSeriesTerm_zero, rationalPartialFraction_def, one_div]
  have hd1_near : deriv (fun z : ℂ ↦ (z - 1)⁻¹) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ -((z - 1) ^ 2)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hzne : z ≠ 1 := by
      intro h1
      rw [h1, Metric.mem_ball, dist_zero_right, norm_one] at hz
      norm_num at hz
    have hd : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-((z - 1) ^ 2)⁻¹ * 1) z :=
      (hasDerivAt_inv (sub_ne_zero.mpr hzne)).comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
    rw [hd.deriv, mul_one]
  have hd2 : deriv (deriv (fun z : ℂ ↦ (z - 1)⁻¹)) 0 = -2 := by
    rw [hd1_near.deriv_eq]
    have hd0 : HasDerivAt (fun w : ℂ ↦ (w - 1)⁻¹) (-1) 0 := by
      convert (hasDerivAt_inv (by norm_num : (0 : ℂ) - 1 ≠ 0)).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).sub_const (1 : ℂ)) using 1
      · ext w; rfl
      · norm_num
    have hsq : HasDerivAt (fun w : ℂ ↦ ((w - 1) ^ 2)⁻¹) 2 0 := by
      convert (hd0.mul hd0) using 1
      · ext w; simp [sq]
      · norm_num
    have hneg : HasDerivAt (fun w : ℂ ↦ -((w - 1) ^ 2)⁻¹) (-2) 0 := hsq.neg
    rw [hneg.deriv]
  rw [rationalSeriesTerm_succ, h0, hd2, rationalSeriesFormula_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
  norm_num

/-- Erratum 4 (`main.tex:574-578`): the true simple-pole Stokes jump for `\eqref{eq.AAAode}` is
$-\frac{\pi a_r}{\epsilon}\mathrm{e}^{-\mathrm{i}(x - p_r)/\epsilon}$, whereas
`\eqref{eq.RNapp}` and `\eqref{e.AAAuexp}` write $+\frac{2\pi a_r}{\epsilon}$ (off by $-2$) and
sum over all poles without conjugating lower-half-plane poles $\mathrm{Im}(p_r) < 0$, which blow
up exponentially as $\epsilon \to 0^+$. -/
theorem erratum_rational_jump_and_lhp_blowup {a p : ℂ} (ha : a ≠ 0) (x : ℝ) :
    (∀ {ε : ℝ}, 0 < ε →
      (2 * ↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)) ≠
        rationalPoleJump a p ε x) ∧
    (p.im < 0 → Tendsto (fun ε : ℝ ↦ ‖rationalPoleJump a p ε x‖) (𝓝[>] 0) atTop) := by
  refine ⟨fun {ε} hε h_eq ↦ ?_, fun hp ↦ ?_⟩
  · rw [rationalPoleJump_def] at h_eq
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hnz : (↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)) ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hpi ha) hεc) (Complex.exp_ne_zero _)
    apply hnz
    calc
      (↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ))
        = ((2 * ↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)) -
            (-(↑Real.pi * a / (ε : ℂ)) * Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)))) / 3 := by
          ring
      _ = 0 := by rw [h_eq]; ring
  · have hc : 0 < -p.im := neg_pos.mpr hp
    have hcoeff : 0 < Real.pi * ‖a‖ := mul_pos Real.pi_pos (norm_pos_iff.mpr ha)
    have hlow : Tendsto (fun ε : ℝ ↦ (Real.pi * ‖a‖) * ε⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hcoeff tendsto_inv_nhdsGT_zero
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [norm_rationalPoleJump_eq a p hε x]
    have hexp1 : 1 ≤ Real.exp (-p.im / ε) := Real.one_le_exp (div_nonneg hc.le hε.le)
    calc
      (Real.pi * ‖a‖) * ε⁻¹ = (Real.pi * ‖a‖ / ε) * 1 := by ring
      _ ≤ (Real.pi * ‖a‖ / ε) * Real.exp (-p.im / ε) := by gcongr

end Papers.arxiv_2312_07773
