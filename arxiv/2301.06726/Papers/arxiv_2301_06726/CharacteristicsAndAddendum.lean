module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_06726.TimeRescalingSampling

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.LogarithmicSeries.Transforms

/-!
# Numerical Caption Benchmarks, Method of Characteristics, and Mark-Moment Addendum

This module formalizes the remaining components of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726`, `20230501.v2.2.tex`):

1. **Section 4.a--d caption power-law exponent evaluations** (Figures 2--5, lines 853--1003):
   exact rational evaluations and decimal caption checks across the `(ν₀, ω)` parameter grids for
   `K = 1`, `K = 2`, `K = 3`, and `K = 100` (`γ = 11`).
2. **Appendix A: Method of characteristics** (`\label{sec:characteristics}`, `\tag{A.1}`, lines
   1027--1055): the Ornstein--Uhlenbeck characteristic function PDE, equivalence with the
   Lagrange--Charpit ODE system, first integrals `charInvariantU` and `charInvariantV`, explicit
   and implicit (`f(u, v) = 0`) general solutions, and verification on `ouTransitionMeasure`
   (`ProbabilityTheory.gaussianReal`).
3. **Appendix B: Addendum and source discrepancy repair** (lines 1057--1080): exact first and
   second moments `ω / log (ω + 1)` and `ω * (ω + 1) / log (ω + 1)` of `nbdMarkPMF ω`, the
   Kanazawa--Sornette moment-ratio exponent `2 * τ * ν₀ / (ω + 1)` and unit-mean rescaling
   identity, compiling counterexamples to the `-1 - a` sign typo in lines 1067 and 1077, and the
   repaired steady-state Gamma density with exponent `-1 + a`.

## Main declarations

- **Figure 2--5 caption exponents**:
  `HawkesNBD.fig2_singleExp_caption_exponents`, `HawkesNBD.fig3_doubleExp_caption_exponents`,
  `HawkesNBD.fig4_tripleExp_caption_exponents`, `HawkesNBD.fig5_powerLaw_caption_exponents`.
- **Appendix A (Method of characteristics)**:
  `HawkesNBD.lagrangeCharpit_invariant_ratio`, `HawkesNBD.lagrangeCharpit_charFunPDE`,
  `HawkesNBD.charInvariantU`, `HawkesNBD.charInvariantV`,
  `HawkesNBD.hasDerivAt_charInvariantU_zero`, `HawkesNBD.hasDerivAt_charInvariantV_zero`,
  `HawkesNBD.charInvariantU_const_on_characteristic`,
  `HawkesNBD.charInvariantV_const_on_characteristic`, `HawkesNBD.charGeneralSolution`,
  `HawkesNBD.charGeneralSolution_pde`, `HawkesNBD.lagrangeCharpit_implicit_charFunPDE`,
  `HawkesNBD.ouTransitionMeasure`, `HawkesNBD.ouTransitionMeasure_zero`,
  `HawkesNBD.isProbabilityMeasure_ouTransitionMeasure`, `HawkesNBD.ouCharFun`,
  `HawkesNBD.charFun_ouTransitionMeasure`, `HawkesNBD.ouCharFun_eq_charGeneralSolution`,
  `HawkesNBD.ouCharFun_pde`, `HawkesNBD.ouCharFun_implicit_charFunPDE_witness`.
- **Appendix B (Mark moments, Kanazawa--Sornette correspondence, source discrepancy repair)**:
  `HawkesNBD.integrable_nbdMarkPMF`, `HawkesNBD.integrable_sq_nbdMarkPMF`,
  `HawkesNBD.integral_nbdMarkPMF`, `HawkesNBD.integral_sq_nbdMarkPMF`,
  `HawkesNBD.momentRatio_nbdMarkPMF`, `HawkesNBD.kanazawaSornetteExponent_nbdMarkPMF`,
  `HawkesNBD.kanazawaSornette_normalized_mark_correspondence`,
  `HawkesNBD.not_integrableOn_appendixB_literal_density`,
  `HawkesNBD.appendixB_fig2h_counterexample`, `HawkesNBD.appendixB_repaired_steadyState_density`.

## Source correspondence

- `20230501.v2.2.tex`:
  - Section 4.a--d figure captions (lines 853--1003): `fig2_singleExp_caption_exponents`,
    `fig3_doubleExp_caption_exponents`, `fig4_tripleExp_caption_exponents`,
    `fig5_powerLaw_caption_exponents`.
  - Appendix A (`\label{sec:characteristics}`, `\tag{A.1}`, lines 1027--1055):
    `lagrangeCharpit_invariant_ratio`, `lagrangeCharpit_charFunPDE`, `charInvariantU`,
    `charInvariantV`, `hasDerivAt_charInvariantU_zero`, `hasDerivAt_charInvariantV_zero`,
    `charGeneralSolution`, `charGeneralSolution_pde`, `lagrangeCharpit_implicit_charFunPDE`,
    `ouTransitionMeasure`, `ouCharFun`, `charFun_ouTransitionMeasure`,
    `ouCharFun_eq_charGeneralSolution`, `ouCharFun_pde`,
    `ouCharFun_implicit_charFunPDE_witness`.
  - Appendix B (lines 1057--1080): `integrable_nbdMarkPMF`, `integrable_sq_nbdMarkPMF`,
    `integral_nbdMarkPMF`, `integral_sq_nbdMarkPMF`, `momentRatio_nbdMarkPMF`,
    `kanazawaSornetteExponent_nbdMarkPMF`, `kanazawaSornette_normalized_mark_correspondence`,
    `not_integrableOn_appendixB_literal_density`, `appendixB_fig2h_counterexample`,
    `appendixB_repaired_steadyState_density`.

## Formalization Notes

Appendix B (`20230501.v2.2.tex`, lines 1067 and 1077) prints `P_{SS}(\nu) \propto \nu^{-1 - a}` with
a minus sign before `a > 0`, whereas the normalized steady-state Gamma density of Section 3.A has
power-law exponent `-1 + a`; see `Papers/arxiv-2301.06726/README.md` (`## Formalization Notes`),
`not_integrableOn_appendixB_literal_density`, `appendixB_fig2h_counterexample`, and
`appendixB_repaired_steadyState_density`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

/-! ### 1. Section 4.a--d caption power-law exponent benchmarks (Figures 2--5) -/

section CaptionBenchmarks

/-- **Figure 2 caption exponent benchmark** (`K = 1`, `τ = 1`, `n ∈ {0.9, 0.99, 0.999}`):
exact rational values of `singleExpExcessExponent ν₀ 1 ω` and agreement within `10⁻⁴` with all
nine reported caption exponents (`20230501.v2.2.tex`, lines 853--857). -/
theorem fig2_singleExp_caption_exponents :
    singleExpExcessExponent (1 / 100) 1 (1 / 100) = 99 / 101 ∧
    |singleExpExcessExponent (1 / 100) 1 (1 / 100) - 9802 / 10000| < 1 / 10000 ∧
    singleExpExcessExponent (1 / 100) 1 1 = 99 / 100 ∧
    singleExpExcessExponent (1 / 100) 1 10 = 549 / 550 ∧
    |singleExpExcessExponent (1 / 100) 1 10 - 9982 / 10000| < 1 / 10000 ∧
    singleExpExcessExponent (1 / 5) 1 (1 / 100) = 61 / 101 ∧
    |singleExpExcessExponent (1 / 5) 1 (1 / 100) - 6039 / 10000| < 1 / 10000 ∧
    singleExpExcessExponent (1 / 5) 1 1 = 4 / 5 ∧
    singleExpExcessExponent (1 / 5) 1 10 = 53 / 55 ∧
    |singleExpExcessExponent (1 / 5) 1 10 - 9636 / 10000| < 1 / 10000 ∧
    singleExpExcessExponent 1 1 (1 / 100) = -99 / 101 ∧
    |singleExpExcessExponent 1 1 (1 / 100) - (-9802 / 10000)| < 1 / 10000 ∧
    singleExpExcessExponent 1 1 1 = 0 ∧
    singleExpExcessExponent 1 1 10 = 9 / 11 ∧
    |singleExpExcessExponent 1 1 10 - 8182 / 10000| < 1 / 10000 := by
  have h := section4a_singleExp_benchmarks (s := 0) le_rfl
  refine ⟨h.1, ?_, h.2.1, h.2.2.1, ?_, h.2.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_,
    h.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, ?_⟩ <;>
    simp only [singleExpExcessExponent_def] <;> norm_num

/-- **Figure 3 caption exponent benchmark** (`K = 2`, `(τ₁, τ₂) = (1, 3)`, critical limit
`(n₁, n₂) = (1/2, 1/2)`): exact rational values of `1 - 2 * ν₀ * doubleExpAlpha / (ω + 1)`,
agreement with all nine reported caption exponents, and subcritical branching-ratio sums
`n₁ + n₂ ∈ {9/10, 99/100, 999/1000}` (`20230501.v2.2.tex`, lines 878--912). -/
theorem fig3_doubleExp_caption_exponents :
    let α := doubleExpAlpha (1 / 2) (1 / 2) 1 3
    (1 / 2 : ℝ) + 2 / 5 = 9 / 10 ∧ (1 / 2 : ℝ) + 49 / 100 = 99 / 100 ∧
    (1 / 2 : ℝ) + 499 / 1000 = 999 / 1000 ∧ α = 2 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) = 97 / 101 ∧
    |1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) - 9604 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 + 1) = 98 / 100 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (10 + 1) = 274 / 275 ∧
    |1 - 2 * (1 / 100 : ℝ) * α / (10 + 1) - 9964 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) = 21 / 101 ∧
    |1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) - 2079 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 + 1) = 3 / 5 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (10 + 1) = 51 / 55 ∧
    |1 - 2 * (1 / 5 : ℝ) * α / (10 + 1) - 9273 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) = -299 / 101 ∧
    |1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) - (-296 / 100)| < 1 / 2000 ∧
    1 - 2 * (1 : ℝ) * α / (1 + 1) = -1 ∧
    1 - 2 * (1 : ℝ) * α / (10 + 1) = 7 / 11 ∧
    |1 - 2 * (1 : ℝ) * α / (10 + 1) - 6363 / 10000| < 1 / 10000 := by
  intro α
  have hα : α = 2 := (section4b_critical_witness 1 1 1 1 one_pos zero_le_one one_pos one_pos).1
  rw [hα]
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Figure 4 caption exponent benchmark** (`K = 3`, `(τ₁, τ₂, τ₃) = (1, 2, 3)`, critical limit
`nVec = ![3/10, 1/5, 1/2]`): exact rational values of `1 - 2 * ν₀ * expKernelAlpha / (ω + 1)`,
agreement within `5 * 10⁻⁴` with all nine reported caption exponents, and subcritical
branching-ratio sums `n₁ + n₂ + n₃ ∈ {9/10, 99/100, 999/1000}` (`20230501.v2.2.tex`,
lines 922--956). -/
theorem fig4_tripleExp_caption_exponents :
    let nVec : Fin 3 → ℝ := ![3 / 10, 1 / 5, 1 / 2]
    let τVec : Fin 3 → ℝ := ![1, 2, 3]
    let α := expKernelAlpha nVec τVec
    (3 / 10 : ℝ) + 1 / 5 + 2 / 5 = 9 / 10 ∧
    (3 / 10 : ℝ) + 1 / 5 + 49 / 100 = 99 / 100 ∧
    (3 / 10 : ℝ) + 1 / 5 + 499 / 1000 = 999 / 1000 ∧ α = 11 / 5 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) = 483 / 505 ∧
    |1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) - 956 / 1000| < 5 / 10000 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 + 1) = 978 / 1000 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (10 + 1) = 996 / 1000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) = 13 / 101 ∧
    |1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) - 129 / 1000| < 5 / 10000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 + 1) = 14 / 25 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (10 + 1) = 23 / 25 ∧
    1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) = -339 / 101 ∧
    |1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) - (-3356 / 1000)| < 5 / 10000 ∧
    1 - 2 * (1 : ℝ) * α / (1 + 1) = -6 / 5 ∧
    1 - 2 * (1 : ℝ) * α / (10 + 1) = 3 / 5 := by
  intro nVec τVec α
  have hα : α = 11 / 5 := by
    simp only [α, expKernelAlpha_def, nVec, τVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hα]
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- **Figure 5 caption exponent benchmark** (`K = 100`, `γ = 11`, `α(11) = 1/10`): exact rational
values of `1 - 2 * ν₀ * powerLawAlpha 11 / (ω + 1)`, agreement with all nine reported caption
exponents, and uniform branching-weight sums `n ∈ {9/10, 99/100, 999/1000}` (`20230501.v2.2.tex`,
lines 963--1003). -/
theorem fig5_powerLaw_caption_exponents :
    let α := powerLawAlpha 11
    ∑ k : Fin 100, uniformBranchingWeights (9 / 10) 100 k = 9 / 10 ∧
    ∑ k : Fin 100, uniformBranchingWeights (99 / 100) 100 k = 99 / 100 ∧
    ∑ k : Fin 100, uniformBranchingWeights (999 / 1000) 100 k = 999 / 1000 ∧
    α = 1 / 10 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) = 504 / 505 ∧
    |1 - 2 * (1 / 100 : ℝ) * α / (1 / 100 + 1) - 99802 / 100000| < 1 / 100000 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (1 + 1) = 999 / 1000 ∧
    1 - 2 * (1 / 100 : ℝ) * α / (10 + 1) = 5499 / 5500 ∧
    |1 - 2 * (1 / 100 : ℝ) * α / (10 + 1) - 99982 / 100000| < 1 / 100000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) = 97 / 101 ∧
    |1 - 2 * (1 / 5 : ℝ) * α / (1 / 100 + 1) - 9604 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (1 + 1) = 49 / 50 ∧
    1 - 2 * (1 / 5 : ℝ) * α / (10 + 1) = 274 / 275 ∧
    |1 - 2 * (1 / 5 : ℝ) * α / (10 + 1) - 9964 / 10000| < 1 / 10000 ∧
    1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) = 81 / 101 ∧
    |1 - 2 * (1 : ℝ) * α / (1 / 100 + 1) - 802 / 1000| < 2 / 10000 ∧
    1 - 2 * (1 : ℝ) * α / (1 + 1) = 9 / 10 ∧
    1 - 2 * (1 : ℝ) * α / (10 + 1) = 54 / 55 ∧
    |1 - 2 * (1 : ℝ) * α / (10 + 1) - 982 / 1000| < 2 / 10000 := by
  intro α
  have hα : α = 1 / 10 := powerLawAlpha_eq (by norm_num) |>.trans (by norm_num)
  rw [hα]
  refine ⟨sum_uniformBranchingWeights (9 / 10) (by norm_num),
    sum_uniformBranchingWeights (99 / 100) (by norm_num),
    sum_uniformBranchingWeights (999 / 1000) (by norm_num), rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end CaptionBenchmarks

/-! ### 2. Appendix A: Method of characteristics for the Ornstein--Uhlenbeck characteristic PDE -/

section MethodOfCharacteristics

private lemma isConst_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_fderiv_eq_zero (fun z ↦ (hf z).differentiableAt)
    (fun z ↦ ContinuousLinearMap.ext_ring (by
      simpa using ContinuousLinearMap.ext_iff.mp (hf z).hasFDerivAt.fderiv 1)) x y

/-- **Invariant-ratio equivalence** for Appendix A (`\label{sec:characteristics}`, lines
1038--1046): along any nondegenerate point `(s, φ)` with `k ≠ 0`, `s ≠ 0`, `D ≠ 0`, `φ ≠ 0`, the
Lagrange--Charpit system `(dt/dl, ds/dl, dφ/dl) = (-1, -k s, (D/2) s² φ)` is equivalent to the
symmetric invariant proportions `dt / 1 = ds / (k s) = -dφ / ((D/2) s² φ)`. -/
theorem lagrangeCharpit_invariant_ratio {k D s : ℝ} (hk : k ≠ 0) (hD : D ≠ 0) (hs : s ≠ 0)
    {φ : ℂ} (hφ : φ ≠ 0) (dt dl ds : ℝ) (dφ : ℂ) (hdl : dl ≠ 0) :
    (dt / dl = -1 ∧ ds / dl = -k * s ∧
        dφ / (dl : ℂ) = (((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ) ↔
      (dt / 1 = ds / (k * s) ∧
        (ds / (k * s) : ℂ) = -dφ / ((((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ) ∧
        dt / dl = -1) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hdlC : (dl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdl
  have hks : k * s ≠ 0 := mul_ne_zero hk hs
  have hD2 : D / 2 ≠ 0 := div_ne_zero hD two_ne_zero
  have hdenC : (((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hD2) (pow_ne_zero 2 hsC)) hφ
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hdt : dt = -dl := by
      have := congrArg (· * dl) h1
      simpa [div_mul_cancel₀ _ hdl] using this
    have hds : ds = (-k * s) * dl := by
      have := congrArg (· * dl) h2
      simpa [div_mul_cancel₀ _ hdl] using this
    have hdφ : dφ = ((((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ) * (dl : ℂ) := by
      have := congrArg (· * (dl : ℂ)) h3
      simpa [div_mul_cancel₀ _ hdlC] using this
    refine ⟨?_, ?_, h1⟩
    · rw [hdt, hds, div_one]; field_simp [hks]
    · rw [hds, hdφ]; push_cast; field_simp [hkC, hDC, hsC, hφ]
  · rintro ⟨h1, h2, h3⟩
    have hdt : dt = -dl := by
      have := congrArg (· * dl) h3
      simpa [div_mul_cancel₀ _ hdl] using this
    have hds_eq : ds = (-k * s) * dl := by
      have := congrArg (· * (k * s)) h1
      rw [div_one, div_mul_cancel₀ _ hks] at this
      rw [← this, hdt]; ring
    have hdφ_eq : dφ = ((((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ) * (dl : ℂ) := by
      have := congrArg (· * ((((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ)) h2
      rw [div_mul_cancel₀ _ hdenC] at this
      have hneg := congrArg Neg.neg this
      rw [neg_neg] at hneg
      rw [← hneg, hds_eq]; push_cast; field_simp [hkC, hsC]
    exact ⟨h3, by rw [hds_eq, mul_div_cancel_right₀ _ hdl],
      by rw [hdφ_eq, mul_div_cancel_right₀ _ hdlC]⟩

/-- **Characteristic pullback of `\tag{A.1}`**: if `φ : ℝ × ℝ → ℂ` is ℝ-differentiable at
`(s l, t l)` and satisfies the Appendix A PDE `\partial_t φ + k s \partial_s φ = -(D/2) s² φ`,
then along any curve `(t, s)` solving `dt/dl = -1` and `ds/dl = -k s`, the pullback
`l' ↦ φ (s l', t l')` satisfies the Lagrange--Charpit equation
`dφ/dl = (D/2) s² φ` (`20230501.v2.2.tex`, lines 1035--1041). -/
theorem lagrangeCharpit_charFunPDE {k D : ℝ} {φ : ℝ × ℝ → ℂ} {Dφ : ℝ × ℝ →L[ℝ] ℂ}
    {t s : ℝ → ℝ} {l : ℝ} (hφ : HasFDerivAt φ Dφ (s l, t l))
    (ht : HasDerivAt t (-1) l) (hs : HasDerivAt s (-k * s l) l)
    (hpde : Dφ (0, 1) + ((k * s l : ℝ) : ℂ) * Dφ (1, 0) =
      -(((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2 * φ (s l, t l))) :
    HasDerivAt (fun l' ↦ φ (s l', t l'))
      ((((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2) * φ (s l, t l)) l := by
  have hcomp := (hφ.comp l (hs.hasFDerivAt.prodMk ht.hasFDerivAt)).hasDerivAt
  refine hcomp.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, one_smul]
  have hsplit : (-k * s l, (-1 : ℝ)) = (-k * s l) • (1, (0 : ℝ)) + (-1 : ℝ) • (0, 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  calc ((-k * s l : ℝ) : ℂ) * Dφ (1, 0) + ((-1 : ℝ) : ℂ) * Dφ (0, 1)
      = -(Dφ (0, 1) + ((k * s l : ℝ) : ℂ) * Dφ (1, 0)) := by push_cast; ring
    _ = - -(((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2 * φ (s l, t l)) := by rw [hpde]
    _ = (((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2) * φ (s l, t l) := by ring

/-- First characteristic invariant `u(s, t) = s * exp (-k * t)` (`20230501.v2.2.tex`, line 1049).
-/
def charInvariantU (k s t : ℝ) : ℝ := s * Real.exp (-k * t)

/-- Definitional unfolding of `HawkesNBD.charInvariantU`. -/
theorem charInvariantU_def (k s t : ℝ) : charInvariantU k s t = s * Real.exp (-k * t) := rfl

@[simp, grind =]
theorem charInvariantU_zero (k s : ℝ) : charInvariantU k s 0 = s := by
  simp [charInvariantU_def]

/-- Second characteristic invariant `v(s, φ) = φ * exp ((D / (4 k)) * s²)` (`20230501.v2.2.tex`,
line 1049). -/
def charInvariantV (k D s : ℝ) (φ : ℂ) : ℂ :=
  φ * Complex.exp (((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2)

/-- Definitional unfolding of `HawkesNBD.charInvariantV`. -/
theorem charInvariantV_def (k D s : ℝ) (φ : ℂ) :
    charInvariantV k D s φ = φ * Complex.exp (((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2) := rfl

@[simp, grind =]
theorem charInvariantV_zero (k D : ℝ) (φ : ℂ) : charInvariantV k D 0 φ = φ := by
  simp [charInvariantV_def]

/-- Along any Lagrange--Charpit curve `dt/dl = -1`, `ds/dl = -k s`, the first invariant
`charInvariantU k (s l) (t l)` has zero derivative with respect to `l`. -/
theorem hasDerivAt_charInvariantU_zero {k : ℝ} {t s : ℝ → ℝ} {l : ℝ}
    (ht : HasDerivAt t (-1) l) (hs : HasDerivAt s (-k * s l) l) :
    HasDerivAt (fun l' ↦ charInvariantU k (s l') (t l')) 0 l := by
  have hexp : HasDerivAt (fun l' ↦ Real.exp (-k * t l'))
      (Real.exp (-k * t l) * (-k * -1)) l := (ht.const_mul (-k)).exp
  exact (hs.mul hexp).congr_deriv (by ring)

/-- Constancy of `charInvariantU` along any global Lagrange--Charpit curve. -/
theorem charInvariantU_const_on_characteristic {k : ℝ} {t s : ℝ → ℝ}
    (ht : ∀ l, HasDerivAt t (-1) l) (hs : ∀ l, HasDerivAt s (-k * s l) l) (l : ℝ) :
    charInvariantU k (s l) (t l) = charInvariantU k (s 0) (t 0) :=
  isConst_of_hasDerivAt_zero (fun l' ↦ hasDerivAt_charInvariantU_zero (ht l') (hs l')) l 0

/-- Along any Lagrange--Charpit curve `ds/dl = -k s`, `dφ/dl = (D/2) s² φ` (`k ≠ 0`), the second
invariant `charInvariantV k D (s l) (φ l)` has zero derivative with respect to `l`. -/
theorem hasDerivAt_charInvariantV_zero {k : ℝ} (hk : k ≠ 0) (D : ℝ) {s : ℝ → ℝ} {φ : ℝ → ℂ}
    {l : ℝ} (hs : HasDerivAt s (-k * s l) l)
    (hφ : HasDerivAt φ ((((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2) * φ l) l) :
    HasDerivAt (fun l' ↦ charInvariantV k D (s l') (φ l')) 0 l := by
  have hsC : HasDerivAt (fun l' ↦ (s l' : ℂ)) ((-k * s l : ℝ) : ℂ) l := hs.ofReal_comp
  have hpow : HasDerivAt (fun l' ↦ (s l' : ℂ) ^ 2)
      (2 * (s l : ℂ) * ((-k * s l : ℝ) : ℂ)) l := by
    simp_rw [sq]
    exact (hsC.mul hsC).congr_deriv (by ring)
  have harg := hpow.const_mul ((D / (4 * k) : ℝ) : ℂ)
  refine (hφ.mul harg.cexp).congr_deriv ?_
  push_cast; field_simp [hk]; ring

/-- Constancy of `charInvariantV` along any global Lagrange--Charpit curve (`k ≠ 0`). -/
theorem charInvariantV_const_on_characteristic {k : ℝ} (hk : k ≠ 0) (D : ℝ) {s : ℝ → ℝ}
    {φ : ℝ → ℂ} (hs : ∀ l, HasDerivAt s (-k * s l) l)
    (hφ : ∀ l, HasDerivAt φ ((((D / 2 : ℝ) : ℂ) * (s l : ℂ) ^ 2) * φ l) l) (l : ℝ) :
    charInvariantV k D (s l) (φ l) = charInvariantV k D (s 0) (φ 0) :=
  isConst_of_hasDerivAt_zero (fun l' ↦ hasDerivAt_charInvariantV_zero hk D (hs l') (hφ l')) l 0

/-- General characteristic-invariant solution of `\tag{A.1}` determined by `v = G(u)`:
$\phi(s, t) = G(s \mathrm{e}^{-k t}) \mathrm{e}^{-(D/(4 k)) s^2}$. -/
def charGeneralSolution (k D : ℝ) (G : ℝ → ℂ) (s t : ℝ) : ℂ :=
  G (charInvariantU k s t) * Complex.exp (-(((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2))

/-- Definitional unfolding of `HawkesNBD.charGeneralSolution`. -/
theorem charGeneralSolution_def (k D : ℝ) (G : ℝ → ℂ) (s t : ℝ) :
    charGeneralSolution k D G s t =
      G (charInvariantU k s t) * Complex.exp (-(((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2)) := rfl

@[simp, grind =]
theorem charGeneralSolution_zero (k D : ℝ) (G : ℝ → ℂ) (s : ℝ) :
    charGeneralSolution k D G s 0 =
      G s * Complex.exp (-(((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
  simp [charGeneralSolution_def]

/-- **General solution theorem for `\tag{A.1}`**: for any `k ≠ 0`, `D : ℝ`, and any
differentiable profile `G : ℝ → ℂ`, `charGeneralSolution k D G` solves the Appendix A PDE
`\partial_t \phi + k s \partial_s \phi = -\frac{1}{2} D s^2 \phi`. -/
theorem charGeneralSolution_pde {k : ℝ} (hk : k ≠ 0) (D : ℝ) {G : ℝ → ℂ} {G' : ℂ} {s t : ℝ}
    (hG : HasDerivAt G G' (charInvariantU k s t)) :
    ∃ φt φs : ℂ,
      HasDerivAt (fun t' ↦ charGeneralSolution k D G s t') φt t ∧
      HasDerivAt (fun s' ↦ charGeneralSolution k D G s' t) φs s ∧
      φt + ((k * s : ℝ) : ℂ) * φs =
        -(((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * charGeneralSolution k D G s t) := by
  let E : ℂ := Complex.exp (-(((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2))
  let u := charInvariantU k s t
  have hu_t : HasDerivAt (fun t' ↦ charInvariantU k s t') (-k * u) t := by
    have h1 : HasDerivAt (fun t' ↦ Real.exp (-k * t')) (Real.exp (-k * t) * (-k)) t :=
      ((hasDerivAt_id t).const_mul (-k)).exp.congr_deriv (by simp)
    refine (h1.const_mul s).congr_deriv ?_
    dsimp only [u]; rw [charInvariantU_def]; ring
  have hu_s : HasDerivAt (fun s' ↦ charInvariantU k s' t) (Real.exp (-k * t)) s := by
    simpa [charInvariantU_def] using (hasDerivAt_id s).mul_const (Real.exp (-k * t))
  have hGt : HasDerivAt (fun t' ↦ G (charInvariantU k s t')) (G' * (-k * u : ℝ)) t :=
    (hG.scomp t hu_t).congr_deriv (by rw [Complex.real_smul]; ring)
  have hGs : HasDerivAt (fun s' ↦ G (charInvariantU k s' t)) (G' * (Real.exp (-k * t) : ℝ)) s :=
    (hG.scomp s hu_s).congr_deriv (by rw [Complex.real_smul]; ring)
  have ht_full : HasDerivAt (fun t' ↦ charGeneralSolution k D G s t')
      ((G' * (-k * u : ℝ)) * E) t := by
    simpa [charGeneralSolution_def, E] using hGt.mul_const E
  have hE_s : HasDerivAt (fun s' : ℝ ↦ Complex.exp (-(((D / (4 * k) : ℝ) : ℂ) * (s' : ℂ) ^ 2)))
      ((-(((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1))) * E) s := by
    have hsC := (hasDerivAt_id s).ofReal_comp
    have hpow : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ) ^ 2) (2 * (s : ℂ) * 1) s := by
      simp_rw [sq]
      exact (hsC.mul hsC).congr_deriv (by simp; ring)
    have harg := (hpow.const_mul ((D / (4 * k) : ℝ) : ℂ)).neg
    simpa [E, mul_comm] using harg.cexp
  have hs_full : HasDerivAt (fun s' ↦ charGeneralSolution k D G s' t)
      ((G' * (Real.exp (-k * t) : ℝ)) * E +
        G u * ((-(((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1))) * E)) s :=
    hGs.mul hE_s
  refine ⟨_, _, ht_full, hs_full, ?_⟩
  simp only [charGeneralSolution_def, u, E, charInvariantU_def]
  push_cast; field_simp [hk]; ring

/-- **Implicit general solution `f(u, v) = 0` for `\tag{A.1}`** (`20230501.v2.2.tex`, lines
1047--1054): if `f : ℝ × ℂ → ℂ` satisfies `f(u(s', t'), v(s', φ(s', t'))) = 0` identically near
`(s, t)` and its `v`-differential `w ↦ Df (0, w)` is injective at `(u(s, t), v(s, φ(s, t)))`,
then any `s`- and `t`-differentiable `φ` solving the implicit relation satisfies `\tag{A.1}`. -/
theorem lagrangeCharpit_implicit_charFunPDE {k D : ℝ} (hk : k ≠ 0) {f : ℝ × ℂ → ℂ}
    {Df : ℝ × ℂ →L[ℝ] ℂ} {φ : ℝ → ℝ → ℂ} {φt φs : ℂ} {s t : ℝ}
    (hf : HasFDerivAt f Df (charInvariantU k s t, charInvariantV k D s (φ s t)))
    (hφ_t : HasDerivAt (fun t' ↦ φ s t') φt t)
    (hφ_s : HasDerivAt (fun s' ↦ φ s' t) φs s)
    (hf_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
      f (charInvariantU k q.1 q.2, charInvariantV k D q.1 (φ q.1 q.2)) = 0)
    (hv_inj : Function.Injective fun w : ℂ ↦ Df (0, w)) :
    φt + ((k * s : ℝ) : ℂ) * φs = -(((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * φ s t) := by
  let E : ℂ := Complex.exp (((D / (4 * k) : ℝ) : ℂ) * (s : ℂ) ^ 2)
  let u₀ := charInvariantU k s t
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hu_t : HasDerivAt (fun t' ↦ charInvariantU k s t') (-k * u₀) t := by
    have h1 : HasDerivAt (fun t' ↦ Real.exp (-k * t')) (Real.exp (-k * t) * (-k)) t :=
      ((hasDerivAt_id t).const_mul (-k)).exp.congr_deriv (by simp)
    refine (h1.const_mul s).congr_deriv ?_
    dsimp only [u₀]; rw [charInvariantU_def]; ring
  have hu_s : HasDerivAt (fun s' ↦ charInvariantU k s' t) (Real.exp (-k * t)) s := by
    simpa [charInvariantU_def] using (hasDerivAt_id s).mul_const (Real.exp (-k * t))
  have hv_t : HasDerivAt (fun t' ↦ charInvariantV k D s (φ s t')) (φt * E) t := by
    simpa [charInvariantV_def, E] using hφ_t.mul_const E
  have hE_s : HasDerivAt (fun s' : ℝ ↦ Complex.exp (((D / (4 * k) : ℝ) : ℂ) * (s' : ℂ) ^ 2))
      (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E) s := by
    have hsC := (hasDerivAt_id s).ofReal_comp
    have hpow : HasDerivAt (fun s' : ℝ ↦ (s' : ℂ) ^ 2) (2 * (s : ℂ) * 1) s := by
      simp_rw [sq]
      exact (hsC.mul hsC).congr_deriv (by simp; ring)
    simpa [E, mul_comm] using (hpow.const_mul ((D / (4 * k) : ℝ) : ℂ)).cexp
  have hv_s : HasDerivAt (fun s' ↦ charInvariantV k D s' (φ s' t))
      (φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E)) s :=
    hφ_s.mul hE_s
  have hft_ev : (fun t' ↦ f (charInvariantU k s t', charInvariantV k D s (φ s t'))) =ᶠ[𝓝 t] 0 := by
    have hprod : Tendsto (fun t' : ℝ ↦ (s, t')) (𝓝 t) (𝓝 (s, t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hprod.eventually hf_eq
  have hfs_ev : (fun s' ↦ f (charInvariantU k s' t, charInvariantV k D s' (φ s' t))) =ᶠ[𝓝 s] 0 := by
    have hprod : Tendsto (fun s' : ℝ ↦ (s', t)) (𝓝 s) (𝓝 (s, t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hprod.eventually hf_eq
  have hft_comp : HasDerivAt (fun t' ↦ f (charInvariantU k s t', charInvariantV k D s (φ s t')))
      (Df (-k * u₀, φt * E)) t := by
    refine (hf.comp t (hu_t.hasFDerivAt.prodMk hv_t.hasFDerivAt)).hasDerivAt.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, one_smul]
  have hfs_comp : HasDerivAt (fun s' ↦ f (charInvariantU k s' t, charInvariantV k D s' (φ s' t)))
      (Df (Real.exp (-k * t),
        φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E))) s := by
    refine (hf.comp s (hu_s.hasFDerivAt.prodMk hv_s.hasFDerivAt)).hasDerivAt.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, one_smul]
  have hft0 : Df (-k * u₀, φt * E) = 0 :=
    hft_comp.deriv.symm.trans (hft_ev.deriv_eq ▸ deriv_const t 0)
  have hfs0 : Df (Real.exp (-k * t),
      φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E)) = 0 :=
    hfs_comp.deriv.symm.trans (hfs_ev.deriv_eq ▸ deriv_const s 0)
  have hcomb : Df (0, φt * E + (k * s) •
      (φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E))) = 0 := by
    have harg : (0, φt * E + (k * s) •
        (φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E))) =
        (-k * u₀, φt * E) + (k * s) • (Real.exp (-k * t),
          φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E)) := by
      ext
      · simp [u₀, charInvariantU_def]; ring
      · simp
    rw [harg, map_add, map_smul, hft0, hfs0, smul_zero, add_zero]
  have hzero : φt * E + (k * s) •
      (φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E)) = 0 :=
    hv_inj (hcomb.trans (map_zero Df).symm)
  rw [Complex.real_smul] at hzero
  have hfac : (φt + ((k * s : ℝ) : ℂ) * φs +
      (((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * φ s t)) * E = 0 := by
    calc (φt + ((k * s : ℝ) : ℂ) * φs + (((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * φ s t)) * E
        = φt * E + ((k * s : ℝ) : ℂ) *
            (φs * E + φ s t * (((D / (4 * k) : ℝ) : ℂ) * (2 * (s : ℂ) * 1) * E)) := by
          push_cast; field_simp [hk]; ring
      _ = 0 := hzero
  have hsum0 := (mul_eq_zero.mp hfac).resolve_right hE_ne
  exact eq_neg_of_add_eq_zero_left hsum0

/-- Exact Ornstein--Uhlenbeck transition probability distribution `p(·, t | x₀, 0)` as a canonical
`ProbabilityTheory.gaussianReal` measure with mean `x₀ * exp (-k * t)` and variance
`(D / (2 * k)) * (1 - exp (-2 * k * t))`. -/
def ouTransitionMeasure (k D x₀ t : ℝ) : Measure ℝ :=
  gaussianReal (x₀ * Real.exp (-k * t))
    ((D / (2 * k) * (1 - Real.exp (-2 * k * t))).toNNReal)

/-- Definitional unfolding of `HawkesNBD.ouTransitionMeasure`. -/
theorem ouTransitionMeasure_def (k D x₀ t : ℝ) :
    ouTransitionMeasure k D x₀ t =
      gaussianReal (x₀ * Real.exp (-k * t))
        ((D / (2 * k) * (1 - Real.exp (-2 * k * t))).toNNReal) := rfl

@[simp, grind =]
theorem ouTransitionMeasure_zero (k D x₀ : ℝ) :
    ouTransitionMeasure k D x₀ 0 = Measure.dirac x₀ := by
  simp [ouTransitionMeasure_def, gaussianReal_zero_var]

/-- For every parameter tuple `(k, D, x₀, t)`, `ouTransitionMeasure k D x₀ t` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_ouTransitionMeasure (k D x₀ t : ℝ) :
    IsProbabilityMeasure (ouTransitionMeasure k D x₀ t) := by
  rw [ouTransitionMeasure_def]
  infer_instance

/-- Exact characteristic function `φ(s, t) = ∫ exp (i s x) d(ouTransitionMeasure k D x₀ t)(x)`. -/
def ouCharFun (k D x₀ s t : ℝ) : ℂ := charFun (ouTransitionMeasure k D x₀ t) s

/-- Definitional unfolding of `HawkesNBD.ouCharFun`. -/
theorem ouCharFun_def (k D x₀ s t : ℝ) :
    ouCharFun k D x₀ s t = charFun (ouTransitionMeasure k D x₀ t) s := rfl

/-- Closed-form Ornstein--Uhlenbeck characteristic function for `k > 0`, `D ≥ 0`, `t ≥ 0`. -/
theorem charFun_ouTransitionMeasure {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) (x₀ s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ouCharFun k D x₀ s t =
      Complex.exp (Complex.I * (s : ℂ) * ((x₀ * Real.exp (-k * t) : ℝ) : ℂ) -
        (((D / (4 * k) * (1 - Real.exp (-2 * k * t)) : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
  have hvar_nn : 0 ≤ D / (2 * k) * (1 - Real.exp (-2 * k * t)) := by
    have hexp : Real.exp (-2 * k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg (div_nonneg hD (by positivity)) (sub_nonneg.mpr hexp)
  rw [ouCharFun_def, ouTransitionMeasure_def, charFun_gaussianReal]
  simp only [Real.coe_toNNReal _ hvar_nn]
  congr 1; push_cast; ring

/-- `ouCharFun` is the exact specialization of `charGeneralSolution` matching the point-mass
initial condition `p(x, 0 | x₀, 0) = δ(x - x₀)` (`G(u) = exp (i x₀ u + (D / (4 k)) u²)`). -/
theorem ouCharFun_eq_charGeneralSolution {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) (x₀ s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ouCharFun k D x₀ s t = charGeneralSolution k D
      (fun u ↦ Complex.exp (Complex.I * (x₀ : ℂ) * (u : ℂ) +
        ((D / (4 * k) : ℝ) : ℂ) * (u : ℂ) ^ 2)) s t := by
  have hexp : Real.exp (-2 * k * t) = (Real.exp (-k * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [charFun_ouTransitionMeasure hk hD x₀ s ht, charGeneralSolution_def, charInvariantU_def,
    ← Complex.exp_add, hexp]
  congr 1; push_cast; ring

/-- Direct verification that the Ornstein--Uhlenbeck characteristic function `ouCharFun` solves
`\tag{A.1}` (`\partial_t \phi + k s \partial_s \phi = -\frac{1}{2} D s^2 \phi`) for `k > 0`,
`D ≥ 0`, and `t > 0`. -/
theorem ouCharFun_pde {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) (x₀ s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ φt φs : ℂ,
      HasDerivAt (fun t' ↦ ouCharFun k D x₀ s t') φt t ∧
      HasDerivAt (fun s' ↦ ouCharFun k D x₀ s' t) φs s ∧
      φt + ((k * s : ℝ) : ℂ) * φs =
        -(((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * ouCharFun k D x₀ s t) := by
  let G : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (x₀ : ℂ) * (u : ℂ) +
    ((D / (4 * k) : ℝ) : ℂ) * (u : ℂ) ^ 2)
  let u := charInvariantU k s t
  let G' : ℂ := (Complex.I * (x₀ : ℂ) +
    ((D / (4 * k) : ℝ) : ℂ) * (2 * (u : ℂ) * 1)) * G u
  have hG : HasDerivAt G G' u := by
    have huC := (hasDerivAt_id u).ofReal_comp
    have hpow : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ 2) (2 * (u : ℂ) * 1) u := by
      simp_rw [sq]
      exact (huC.mul huC).congr_deriv (by simp; ring)
    have harg : HasDerivAt
        (fun v : ℝ ↦ Complex.I * (x₀ : ℂ) * (v : ℂ) + ((D / (4 * k) : ℝ) : ℂ) * (v : ℂ) ^ 2)
        (Complex.I * (x₀ : ℂ) * 1 + ((D / (4 * k) : ℝ) : ℂ) * (2 * (u : ℂ) * 1)) u :=
      (huC.const_mul (Complex.I * (x₀ : ℂ))).add (hpow.const_mul ((D / (4 * k) : ℝ) : ℂ))
    convert harg.cexp using 1
    dsimp only [G, G']; ring
  obtain ⟨φt, φs, hφt, hφs, hpde⟩ := charGeneralSolution_pde hk.ne' D hG
  have h_ev_t :
      (fun t' ↦ charGeneralSolution k D G s t') =ᶠ[𝓝 t] (fun t' ↦ ouCharFun k D x₀ s t') := by
    filter_upwards [eventually_gt_nhds ht] with t' ht'
    exact (ouCharFun_eq_charGeneralSolution hk hD x₀ s ht'.le).symm
  have h_eq_s : (fun s' ↦ charGeneralSolution k D G s' t) = (fun s' ↦ ouCharFun k D x₀ s' t) :=
    funext fun s' ↦ (ouCharFun_eq_charGeneralSolution hk hD x₀ s' ht.le).symm
  refine ⟨φt, φs, hφt.congr_of_eventuallyEq h_ev_t.symm, h_eq_s ▸ hφs, ?_⟩
  rw [hpde, ouCharFun_eq_charGeneralSolution hk hD x₀ s ht.le]

/-- Non-vacuous witness instantiating `lagrangeCharpit_implicit_charFunPDE` on the implicit
relation `f(u, v) = v - exp (i x₀ u + (D / (4 k)) u²) = 0` and `φ s t = ouCharFun k D x₀ s t`
for `0 < k`, `0 ≤ D`, `0 < t`, proving all hypotheses and recovering `\tag{A.1}`. -/
theorem ouCharFun_implicit_charFunPDE_witness {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D) (x₀ s : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let f : ℝ × ℂ → ℂ := fun p ↦ p.2 -
      Complex.exp (Complex.I * (x₀ : ℂ) * (p.1 : ℂ) + ((D / (4 * k) : ℝ) : ℂ) * (p.1 : ℂ) ^ 2)
    let φ : ℝ → ℝ → ℂ := fun s' t' ↦ ouCharFun k D x₀ s' t'
    ∃ (Df : ℝ × ℂ →L[ℝ] ℂ) (φt φs : ℂ),
      HasFDerivAt f Df (charInvariantU k s t, charInvariantV k D s (φ s t)) ∧
      HasDerivAt (fun t' ↦ φ s t') φt t ∧
      HasDerivAt (fun s' ↦ φ s' t) φs s ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
        f (charInvariantU k q.1 q.2, charInvariantV k D q.1 (φ q.1 q.2)) = 0) ∧
      Function.Injective (fun w : ℂ ↦ Df (0, w)) ∧
      φt + ((k * s : ℝ) : ℂ) * φs = -(((D / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * φ s t) := by
  intro f φ
  let G : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (x₀ : ℂ) * (u : ℂ) + ((D / (4 * k) : ℝ) : ℂ) * (u : ℂ) ^ 2)
  let u₀ : ℝ := charInvariantU k s t
  let G' : ℂ :=
    (Complex.I * (x₀ : ℂ) + ((D / (4 * k) : ℝ) : ℂ) * (2 * (u₀ : ℂ) * 1)) * G u₀
  have hG : HasDerivAt G G' u₀ := by
    have huC := (hasDerivAt_id u₀).ofReal_comp
    have hpow : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ 2) (2 * (u₀ : ℂ) * 1) u₀ := by
      simp_rw [sq]
      exact (huC.mul huC).congr_deriv (by simp; ring)
    have harg : HasDerivAt
        (fun v : ℝ ↦ Complex.I * (x₀ : ℂ) * (v : ℂ) + ((D / (4 * k) : ℝ) : ℂ) * (v : ℂ) ^ 2)
        (Complex.I * (x₀ : ℂ) * 1 + ((D / (4 * k) : ℝ) : ℂ) * (2 * (u₀ : ℂ) * 1)) u₀ :=
      (huC.const_mul (Complex.I * (x₀ : ℂ))).add (hpow.const_mul ((D / (4 * k) : ℝ) : ℂ))
    convert harg.cexp using 1
    dsimp only [G, G']; ring
  let Df : ℝ × ℂ →L[ℝ] ℂ :=
    ContinuousLinearMap.snd ℝ ℝ ℂ -
      (ContinuousLinearMap.toSpanSingleton ℝ G').comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
  have hG1 : HasFDerivAt (fun p : ℝ × ℂ ↦ G p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ G').comp (ContinuousLinearMap.fst ℝ ℝ ℂ))
      (charInvariantU k s t, charInvariantV k D s (φ s t)) :=
    HasFDerivAt.comp (charInvariantU k s t, charInvariantV k D s (φ s t))
      (g := G) (f := Prod.fst) hG.hasFDerivAt hasFDerivAt_fst
  have hDf : HasFDerivAt f Df (charInvariantU k s t, charInvariantV k D s (φ s t)) :=
    hasFDerivAt_snd.sub hG1
  obtain ⟨φt, φs, hφt, hφs, _⟩ := ouCharFun_pde hk hD x₀ s ht
  have hf_eq : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
      f (charInvariantU k q.1 q.2, charInvariantV k D q.1 (φ q.1 q.2)) = 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds ht)] with q hq
    have hφq : φ q.1 q.2 = charGeneralSolution k D G q.1 q.2 :=
      ouCharFun_eq_charGeneralSolution hk hD x₀ q.1 hq.le
    dsimp only [f]
    rw [hφq, charGeneralSolution_def, charInvariantV_def, mul_assoc, ← Complex.exp_add]
    simp [G]
  have hv_inj : Function.Injective (fun w : ℂ ↦ Df (0, w)) := by
    intro w₁ w₂ hw
    simpa [Df] using hw
  exact ⟨Df, φt, φs, hDf, hφt, hφs, hf_eq, hv_inj,
    lagrangeCharpit_implicit_charFunPDE hk.ne' hDf hφt hφs hf_eq hv_inj⟩

end MethodOfCharacteristics

/-! ### 3. Appendix B: Mark moments,
  Kanazawa--Sornette correspondence, and source discrepancy repair -/

section Addendum

private lemma memLp_two_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    MemLp id 2 ((nbdMarkPMF ω).map (Nat.cast : ℕ → ℝ)) := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [nbdMarkPMF_def]
  refine memLp_of_mem_interior_integrableExpSet ?_ 2
  rw [integrableExpSet_id_map_cast_logarithmicSeriesMeasure hq0 hq1, interior_Iio]
  exact neg_pos.mpr (Real.log_neg hq0 hq1)

/-- Integrability of the mark size `m ↦ (m : ℝ)` under `nbdMarkPMF ω` for `0 < ω`. -/
theorem integrable_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (nbdMarkPMF ω) := by
  have _ := isProbabilityMeasure_nbdMarkPMF hω
  have h1 := (memLp_two_nbdMarkPMF hω).integrable one_le_two
  exact (integrable_map_measure h1.1 measurable_from_top.aemeasurable).mp h1

/-- Integrability of the squared mark size `m ↦ (m : ℝ) ^ 2` under `nbdMarkPMF ω` for `0 < ω`. -/
theorem integrable_sq_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    Integrable (fun m : ℕ ↦ (m : ℝ) ^ 2) (nbdMarkPMF ω) := by
  have _ := isProbabilityMeasure_nbdMarkPMF hω
  have hsq := (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mp
    (memLp_two_nbdMarkPMF hω)
  exact (integrable_map_measure hsq.1 measurable_from_top.aemeasurable).mp hsq

/-- First moment of the mark distribution (`20230501.v2.2.tex`, line 1075):
$\mathrm{E}[m] = \frac{\omega}{\ln(\omega + 1)}$ for `0 < ω`. -/
theorem integral_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    ∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF ω = ω / Real.log (ω + 1) := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have _ := isProbabilityMeasure_nbdMarkPMF hω
  have hmap := integral_map (f := fun x : ℝ ↦ x) measurable_from_top.aemeasurable
    continuous_id.aestronglyMeasurable (μ := nbdMarkPMF ω) (φ := (Nat.cast : ℕ → ℝ))
  rw [← hmap, nbdMarkPMF_def,
    TauCeti.Probability.integral_id_map_cast_logarithmicSeriesMeasure hq0 hq1]
  have h1q : 1 - ω / (ω + 1) = (ω + 1)⁻¹ := by field_simp; ring
  rw [h1q, Real.log_inv]
  field_simp

/-- Second moment of the mark distribution (`20230501.v2.2.tex`, line 1075):
$\mathrm{E}[m^2] = \frac{\omega(\omega + 1)}{\ln(\omega + 1)}$ for `0 < ω`. -/
theorem integral_sq_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    ∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF ω = ω * (ω + 1) / Real.log (ω + 1) := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have _ := isProbabilityMeasure_nbdMarkPMF hω
  let P_real := (nbdMarkPMF ω).map (Nat.cast : ℕ → ℝ)
  have hvar := TauCeti.Probability.variance_id_map_cast_logarithmicSeriesMeasure hq0 hq1
  rw [← nbdMarkPMF_def] at hvar
  have hvar_sub := variance_eq_sub (memLp_two_nbdMarkPMF hω)
  have h1q : 1 - ω / (ω + 1) = (ω + 1)⁻¹ := by field_simp; ring
  have hm1 : ∫ x : ℝ, x ∂P_real = ω / Real.log (ω + 1) := by
    rw [← integral_nbdMarkPMF hω]
    exact integral_map (f := fun x : ℝ ↦ x) measurable_from_top.aemeasurable
      continuous_id.aestronglyMeasurable
  have hm2 : (∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF ω) = ∫ x : ℝ, x ^ 2 ∂P_real :=
    (integral_map (f := fun x : ℝ ↦ x ^ 2) measurable_from_top.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable).symm
  have hsq : ∫ x : ℝ, x ^ 2 ∂P_real = variance id P_real + (∫ x : ℝ, x ∂P_real) ^ 2 := by
    simp only [Pi.pow_apply, id_eq] at hvar_sub
    linarith
  rw [hm2, hsq, hvar, hm1, h1q, Real.log_inv]
  field_simp [hlog]
  ring

/-- Moment ratio identity $\mathrm{E}[m^2] / \mathrm{E}[m] = \omega + 1$ (`20230501.v2.2.tex`,
line 1077). -/
theorem momentRatio_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    (∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF ω) / (∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF ω) = ω + 1 := by
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [integral_sq_nbdMarkPMF hω, integral_nbdMarkPMF hω]
  field_simp [hω.ne', hlog]

/-- Kanazawa--Sornette exponent matching (`20230501.v2.2.tex`, lines 1072--1077):
$2 \tau \nu_0 / (\mathrm{E}[m^2] / \mathrm{E}[m]) = 2 \tau \nu_0 / (\omega + 1)$. -/
theorem kanazawaSornetteExponent_nbdMarkPMF (τ ν₀ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    2 * τ * ν₀ /
        ((∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF ω) / (∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF ω)) =
      2 * τ * ν₀ / (ω + 1) := by
  rw [momentRatio_nbdMarkPMF hω]

/-- Unit-mean mark normalization correspondence (`20230501.v2.2.tex`, lines 1067--1077): rescaling
marks by $\tilde{m} = m / \mathrm{E}[m]$ and baseline intensity to the Poisson arrival rate
$\hat{\nu}_0 = \nu_0 / \mathrm{E}[m] = \mathrm{nbdArrivalRate}\,\omega\,\nu_0$ produces a unit-mean
law `P_norm` whose Kanazawa--Sornette formula $2 \tau \hat{\nu}_0 / \mathrm{E}[\tilde{m}^2]$
equals $2 \tau \nu_0 / (\omega + 1)$. -/
theorem kanazawaSornette_normalized_mark_correspondence (τ ν₀ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    let meanM := ∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF ω
    let P_norm : Measure ℝ := (nbdMarkPMF ω).map (fun m : ℕ ↦ (m : ℝ) / meanM)
    let ν₀_tilde := nbdArrivalRate ω ν₀
    (∫ x : ℝ, x ∂P_norm) = 1 ∧
      (∫ x : ℝ, x ^ 2 ∂P_norm) = (ω + 1) * Real.log (ω + 1) / ω ∧
      2 * τ * ν₀_tilde / (∫ x : ℝ, x ^ 2 ∂P_norm) = 2 * τ * ν₀ / (ω + 1) := by
  intro meanM P_norm ν₀_tilde
  have hlog_pos : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  have hm_eq : meanM = ω / Real.log (ω + 1) := integral_nbdMarkPMF hω
  have hm_ne : meanM ≠ 0 := hm_eq ▸ (div_pos hω hlog_pos).ne'
  have h1 : ∫ x : ℝ, x ∂P_norm = 1 := by
    rw [integral_map (f := fun x : ℝ ↦ x) measurable_from_top.aemeasurable
        continuous_id.aestronglyMeasurable]
    simp_rw [div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hm_ne
  have h2 : ∫ x : ℝ, x ^ 2 ∂P_norm = (ω + 1) * Real.log (ω + 1) / ω := by
    rw [integral_map (f := fun x : ℝ ↦ x ^ 2) measurable_from_top.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable]
    have hpow : (fun m : ℕ ↦ ((m : ℝ) / meanM) ^ 2) = fun m : ℕ ↦ (m : ℝ) ^ 2 * (meanM ^ 2)⁻¹ := by
      ext m; ring
    rw [hpow, integral_mul_const, integral_sq_nbdMarkPMF hω, hm_eq]
    field_simp [hω.ne', hlog_pos.ne']
  have h3 : 2 * τ * ν₀_tilde / (∫ x : ℝ, x ^ 2 ∂P_norm) = 2 * τ * ν₀ / (ω + 1) := by
    rw [h2]
    dsimp only [ν₀_tilde]; rw [nbdArrivalRate_def]
    field_simp [hω.ne', hlog_pos.ne', (by linarith : ω + 1 ≠ 0)]
  exact ⟨h1, h2, h3⟩

/-- **Source discrepancy counterexample (non-integrability of Appendix B's literal `-1 - a` form)**:
for every nonzero prefactor `c ≠ 0`, positive exponent `a > 0`, and arbitrary decay rate `r : ℝ`
(including both the pure power law `r = 0` and any exponential cutoff `r > 0`), the literal
Appendix B tail `ν ↦ c * ν ^ (-1 - a) * Real.exp (-r * ν)` fails integrability near `0` on
`Ioi 0`. -/
theorem not_integrableOn_appendixB_literal_density {c a : ℝ} (hc : c ≠ 0) (ha : 0 < a) (r : ℝ) :
    ¬ IntegrableOn (fun ν : ℝ ↦ c * ν ^ (-1 - a) * Real.exp (-r * ν)) (Ioi 0) := by
  intro hint
  have hIoo : IntegrableOn (fun ν : ℝ ↦ c * ν ^ (-1 - a) * Real.exp (-r * ν)) (Ioo 0 1) :=
    hint.mono Ioo_subset_Ioi_self le_rfl
  have hrpow : IntegrableOn (fun ν : ℝ ↦ ν ^ (-1 - a)) (Ioo 0 1) := by
    have hm : AEStronglyMeasurable (fun ν : ℝ ↦ ν ^ (-1 - a)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (measurable_id.pow_const (-1 - a)).aestronglyMeasurable
    refine (hIoo.norm.const_mul (|c|⁻¹ * Real.exp |r|)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
    have hν0 : 0 ≤ ν := hν.1.le
    have hpow_nn : 0 ≤ ν ^ (-1 - a) := Real.rpow_nonneg hν0 _
    have hexp_le : Real.exp (r * ν) ≤ Real.exp |r| := by
      refine Real.exp_le_exp.mpr ?_
      calc r * ν ≤ |r * ν| := le_abs_self _
        _ = |r| * ν := by rw [abs_mul, abs_of_nonneg hν0]
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hν.2.le (abs_nonneg r)
        _ = |r| := mul_one _
    have hexp_mul : Real.exp (r * ν) * Real.exp (-r * ν) = 1 := by
      rw [← Real.exp_add]; simp
    have hnorm_eq : ‖c * ν ^ (-1 - a) * Real.exp (-r * ν)‖ =
        |c| * ν ^ (-1 - a) * Real.exp (-r * ν) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpow_nn, abs_of_pos (Real.exp_pos _)]
    have hbd_le : |c|⁻¹ * Real.exp (r * ν) * (|c| * ν ^ (-1 - a) * Real.exp (-r * ν)) ≤
        |c|⁻¹ * Real.exp |r| * (|c| * ν ^ (-1 - a) * Real.exp (-r * ν)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (abs_nonneg c)))
        (by positivity)
    have hid : |c|⁻¹ * Real.exp (r * ν) * (|c| * ν ^ (-1 - a) * Real.exp (-r * ν)) =
        ν ^ (-1 - a) := by
      calc |c|⁻¹ * Real.exp (r * ν) * (|c| * ν ^ (-1 - a) * Real.exp (-r * ν))
          = (|c|⁻¹ * |c|) * (Real.exp (r * ν) * Real.exp (-r * ν)) * ν ^ (-1 - a) := by ring
        _ = 1 * 1 * ν ^ (-1 - a) := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hc), hexp_mul]
        _ = ν ^ (-1 - a) := by ring
    have hmain : ν ^ (-1 - a) ≤ |c|⁻¹ * Real.exp |r| * ‖c * ν ^ (-1 - a) * Real.exp (-r * ν)‖ := by
      rw [hnorm_eq]; exact le_trans (le_of_eq hid.symm) hbd_le
    rw [Real.norm_of_nonneg hpow_nn]
    simpa [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg c)) (Real.exp_pos |r|).le),
      Real.norm_of_nonneg (norm_nonneg _)] using hmain
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  linarith

/-- **Concrete Figure 2(h) source discrepancy counterexample**: at the paper's benchmark parameters
`(ν₀, τ, ω, n) = (1, 1, 1, 9/10)`, `a = 2 * τ * ν₀ / (ω + 1) = 1 > 0`; Appendix B's literal
`c * ν ^ (-1 - a) * exp (-r * ν)` fails integrability on `Ioi 0`, its literal exponent `-1 - a = -2`
disagrees with the Section 3.A / Figure 2(h) exponent `-1 + a = 0`, whereas the actual steady-state
density of `singleExpGammaLaplace` has exponent `0`. -/
theorem appendixB_fig2h_counterexample {c : ℝ} (hc : c ≠ 0) (r s : ℝ) (hs : 0 ≤ s) :
    let a : ℝ := 2 * (1 : ℝ) * 1 /
      ((∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF 1) / (∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF 1))
    a = 1 ∧
      ¬ IntegrableOn (fun ν : ℝ ↦ c * ν ^ (-1 - a) * Real.exp (-r * ν)) (Ioi 0) ∧
      -1 - a = (-2 : ℝ) ∧
      -1 + a = (0 : ℝ) ∧
      singleExpExcessExponent 1 1 1 = 0 ∧
      singleExpGammaLaplace 1 1 (9 / 10) 1 s = intensityLaplace (gammaMeasure 1 (1 / 10)) s := by
  intro a
  have ha : a = 1 := by
    dsimp only [a]
    rw [kanazawaSornetteExponent_nbdMarkPMF 1 1 one_pos]
    norm_num
  have hnot := not_integrableOn_appendixB_literal_density hc (a := 1) one_pos r
  have hgam := singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure
    (ν₀ := 1) (τ := 1) (n := 9 / 10) (ω := 1) (s := s)
    one_pos one_pos zero_le_one (by norm_num) hs
  norm_num only [show (2 : ℝ) * 1 * 1 / (1 + 1) = 1 by norm_num,
    show (2 : ℝ) * 1 * (1 - 9 / 10) / (1 + 1) = 1 / 10 by norm_num] at hgam
  refine ⟨ha, ?_, by rw [ha]; norm_num, by rw [ha]; norm_num,
    by rw [singleExpExcessExponent_def]; norm_num, hgam⟩
  simpa [ha] using hnot

/-- **Repaired Appendix B steady-state density**: for every `ν₀ > 0`, `τ > 0`, `ω > 0`, and `n < 1`,
letting `a = 2 * τ * ν₀ / (ω + 1)` and `r = 2 * τ * (1 - n) / (ω + 1)`, the steady-state Gamma
density `gammaPDFReal a r` has exponent `-1 + a` (repaired from `-1 - a`), integrates to `1` on
`Ioi 0`, and reproduces `singleExpGammaLaplace ν₀ τ n ω s`. -/
theorem appendixB_repaired_steadyState_density {ν₀ τ n ω : ℝ}
    (hν₀ : 0 < ν₀) (hτ : 0 < τ) (hω : 0 < ω) (hn : n < 1) :
    let a : ℝ := 2 * τ * ν₀ /
      ((∫ m : ℕ, (m : ℝ) ^ 2 ∂nbdMarkPMF ω) / (∫ m : ℕ, (m : ℝ) ∂nbdMarkPMF ω))
    let r : ℝ := 2 * τ * (1 - n) / (ω + 1)
    0 < a ∧ 0 < r ∧
      IntegrableOn (gammaPDFReal a r) (Ioi 0) ∧
      (∫ ν in Ioi (0 : ℝ), gammaPDFReal a r ν) = 1 ∧
      (∀ ν : ℝ, 0 < ν → gammaPDFReal a r ν =
        (r ^ a / Real.Gamma a) * ν ^ (-1 + a) * Real.exp (-r * ν)) ∧
      (∀ s : ℝ, 0 ≤ s → singleExpGammaLaplace ν₀ τ n ω s =
        ∫ ν in Ioi (0 : ℝ), Real.exp (-s * ν) * gammaPDFReal a r ν) := by
  intro a r
  have ha_eq : a = 2 * τ * ν₀ / (ω + 1) := kanazawaSornetteExponent_nbdMarkPMF τ ν₀ hω
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hω1 : 0 < ω + 1 := by linarith
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha_pos hr_pos
  have hint_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gammaMeasure a r) := integrable_const 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff ha_pos hr_pos] at hint_const
  have hint_Ioi : IntegrableOn (gammaPDFReal a r) (Ioi 0) := by
    simpa [smul_eq_mul] using hint_const.integrableOn (s := Ioi 0)
  have hint_eq_one : (∫ ν in Ioi (0 : ℝ), gammaPDFReal a r ν) = 1 := by
    have htr := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha_pos hr_pos
      (fun _ : ℝ ↦ (1 : ℝ))
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) • (1 : ℝ) =
        ∫ ν in Ioi (0 : ℝ), gammaPDFReal a r ν :=
      setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ by
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hν.le, smul_eq_mul, mul_one]
    rw [hcongr, integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
      ENNReal.toReal_one] at htr
    exact htr.symm
  refine ⟨ha_pos, hr_pos, hint_Ioi, hint_eq_one, fun ν hν ↦ ?_, fun s hs ↦ ?_⟩
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hν.le,
      show a - 1 = -1 + a by ring, neg_mul]
  · rw [ha_eq, show 2 * τ * ν₀ / (ω + 1) = 2 * ν₀ * τ / (ω + 1) by ring]
    exact singleExpGammaLaplace_eq_integral_gammaPDFReal hν₀ hτ hω.le hn hs

end Addendum

end HawkesNBD
end Papers.arxiv_2301_06726
