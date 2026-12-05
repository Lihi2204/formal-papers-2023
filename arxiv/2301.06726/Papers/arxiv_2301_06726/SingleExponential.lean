module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2301_06726.MasterEquation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Single Exponential Kernel Steady-State Intensity Distribution (`K = 1`)

This module formalizes Section 3.A and Section 4.a of Sakuraba, Kurebayashi, Hisakado, and Mori
(`arXiv:2301.06726`, `20230501.v2.2.tex`), covering the `K = 1` Laplace master ODE, its exact
first-order solution and mean intensity, non-vacuous `K`-dimensional and `K = 2` steady-state
Laplace PDE witnesses on `orthantPos`, the second-order near-critical Gamma approximation and
closed-form Gamma PDF `\eqref{power-law_exponent:1}`, the power-law exponent and exponential
cutoff length scale with their `ω → 0⁺`, `ω → ∞`, and `n → 1⁻` limits, and the Section 4.a
benchmark exponent evaluations.

## Main declarations

- **Exact `K = 1` steady-state Laplace master ODE and PDE witnesses**:
  `HawkesNBD.singleExp_laplaceMaster_iff`, `HawkesNBD.singleExp_steadyState_laplace_of_generator`,
  `HawkesNBD.singleExp_laplaceMaster_operator_order_counterexample`,
  `HawkesNBD.nbdSeriesSum_gt_neg`, `HawkesNBD.singleExpLogDeriv`,
  `HawkesNBD.singleExpExactLaplace`, `HawkesNBD.hasDerivAt_singleExpExactLaplace`,
  `HawkesNBD.singleExpExactLaplace_ode`, `HawkesNBD.singleExpExactLaplace_mean_eq`,
  `HawkesNBD.kDimLaplacePDE_exact_witness`, `HawkesNBD.lagrangeCharpit_steadyState_exact_witness`.
- **Second-order Gamma approximation and PDF (`\eqref{power-law_exponent:1}`)**:
  `HawkesNBD.singleExpGammaLaplace`, `HawkesNBD.hasDerivAt_singleExpGammaLaplace`,
  `HawkesNBD.singleExpGammaLaplace_ode`, `HawkesNBD.singleExpSecondOrderLaplace`,
  `HawkesNBD.singleExpSecondOrderLaplace_ode`,
  `HawkesNBD.singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure`,
  `HawkesNBD.singleExpGammaPDF_eq`, `HawkesNBD.singleExpGammaLaplace_eq_integral_gammaPDFReal`.
- **Power-law exponent, cutoff scale, asymptotic limits, and Section 4.a benchmarks**:
  `HawkesNBD.singleExpExcessExponent`, `HawkesNBD.singleExpCutoffScale`,
  `HawkesNBD.strictMonoOn_singleExpExcessExponent`,
  `HawkesNBD.tendsto_singleExpExcessExponent_zero`,
  `HawkesNBD.tendsto_singleExpExcessExponent_atTop`,
  `HawkesNBD.strictMonoOn_singleExpCutoffScale`,
  `HawkesNBD.tendsto_singleExpCutoffScale_critical`, `HawkesNBD.section4a_singleExp_benchmarks`.

## Source correspondence

- `20230501.v2.2.tex` (Section 3.A, lines 498--515, and
  Section 4.a, lines 824--871):
  - `\eqref{power-law_exponent:1}` and Section 3.A:
    `singleExp_laplaceMaster_iff`, `singleExp_steadyState_laplace_of_generator`,
    `singleExp_laplaceMaster_operator_order_counterexample`, `singleExpExactLaplace`,
    `singleExpExactLaplace_ode`, `singleExpExactLaplace_mean_eq`,
    `kDimLaplacePDE_exact_witness`, `lagrangeCharpit_steadyState_exact_witness`,
    `singleExpGammaLaplace`, `singleExpGammaLaplace_ode`, `singleExpSecondOrderLaplace`,
    `singleExpSecondOrderLaplace_ode`, `singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure`,
    `singleExpGammaPDF_eq`, `singleExpGammaLaplace_eq_integral_gammaPDFReal`,
    `singleExpExcessExponent`, `singleExpCutoffScale`, `strictMonoOn_singleExpExcessExponent`,
    `tendsto_singleExpExcessExponent_zero`, `tendsto_singleExpExcessExponent_atTop`,
    `strictMonoOn_singleExpCutoffScale`, `tendsto_singleExpCutoffScale_critical`,
    `section4a_singleExp_benchmarks`.

## Formalization Notes

- Section 3.A (`20230501.v2.2.tex`, line 504) prints
  $(\lambda_0 - d/ds)((e^{-(nk/\tau)s} - 1)\tilde{P}_t(s))$ instead of the commuted operator
  order $(e^{-(nm/\tau)s} - 1)(\nu_0 - d/ds)\tilde{P}_t(s)$ (together with the notation slips
  $\lambda_0$ for $\nu_0$ and $nk$ for $nm$, matching $h_1 = n_1 m / \tau_1$ at line 474).
  Formalized in the commuted order in `singleExp_laplaceMaster_iff` and
  `singleExp_steadyState_laplace_of_generator`, and disproved in the literal order by
  `singleExp_laplaceMaster_operator_order_counterexample`; see
  `Papers/arxiv-2301.06726/README.md`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Section 3.A: Single exponential kernel (`K = 1`) -/

section SingleExponential

/-- Algebraic equivalence for the `K = 1` steady-state Laplace master equation (in the repaired
commuted factor order `(e^{-(nm/\tau)s} - 1)(\nu_0 - d/ds)\tilde{P}(s)`; see
`Papers/arxiv-2301.06726/README.md`). -/
theorem singleExp_laplaceMaster_iff (ν₀ τ n ω s P P' : ℝ) :
    -(s / τ) * P' + nbdSeriesSum ω (n * s / τ) * (ν₀ * P - P') = 0 ↔
      ((s / τ) + nbdSeriesSum ω (n * s / τ)) * P' =
        nbdSeriesSum ω (n * s / τ) * ν₀ * P := by
  constructor <;> intro h <;> linarith

/-- Specialization of `integral_hawkesGenerator_exp_neg_dotProduct` to `K = 1`. -/
theorem singleExp_steadyState_laplace_of_generator (ν₀ τ n ω : ℝ)
    {μ : Measure (Fin 1 → ℝ)} [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ orthantNonneg 1)
    {s : ℝ} (hs : 0 < s)
    (hstat : ∫ z, hawkesGenerator ν₀ ω (fun _ ↦ n) (fun _ ↦ τ)
        (fun y ↦ Real.exp (-((fun _ : Fin 1 ↦ s) ⬝ᵥ y)))
        (fun y _ ↦ -s * Real.exp (-((fun _ : Fin 1 ↦ s) ⬝ᵥ y))) z ∂μ = 0) :
    ((s / τ) + nbdSeriesSum ω (n * s / τ)) *
        deriv (fun x ↦ multiLaplace μ (fun _ : Fin 1 ↦ x)) s =
      nbdSeriesSum ω (n * s / τ) * ν₀ * multiLaplace μ (fun _ : Fin 1 ↦ s) := by
  have hgen := integral_hawkesGenerator_exp_neg_dotProduct ν₀ ω (fun _ : Fin 1 ↦ n)
    (fun _ : Fin 1 ↦ τ) hμ (s := fun _ : Fin 1 ↦ s) (fun _ ↦ hs)
  have hfun : (fun x : ℝ ↦ multiLaplace μ (Function.update (fun _ : Fin 1 ↦ s) 0 x)) =
      fun x : ℝ ↦ multiLaplace μ (fun _ : Fin 1 ↦ x) := by
    ext x; congr 1; ext j; rw [Fin.eq_zero j]; simp
  simp only [Fin.sum_univ_one, hfun, show n / τ * s = n * s / τ by ring] at hgen
  rw [hstat, show -(s / τ * deriv (fun x ↦ multiLaplace μ fun _ ↦ x) s) =
    -(s / τ) * deriv (fun x ↦ multiLaplace μ fun _ ↦ x) s by ring] at hgen
  exact (singleExp_laplaceMaster_iff ν₀ τ n ω s _ _).mp hgen.symm

/-- **Source discrepancy counterexample (Section 3.A, `20230501.v2.2.tex`, line 504)**:
specializes `hawkesLaplaceMasterLiteral_eq` and
`laplaceMaster_literal_operator_order_counterexample` to `K = 1`. Applying $(\nu_0 - d/ds)$
literally to $(e^{-(nm/\tau)s} - 1)\tilde{P}(s)$ adds the strictly positive discrepancy
$((n/\tau) / ((\omega + 1)\exp(ns/\tau) - \omega))\tilde{P}(s)$ to the true commuted Laplace
operator; on the normalized exponential density $P_0(z) = e^{-z_0}\mathbf{1}_{z_0 \ge 0}$, the
literal line-504 RHS evaluates to $n/\tau > 0$ at $s = 0$ (violating
$\partial_t \tilde{P}_t(0) = 0$) and strictly exceeds the true Laplace transform of
`hawkesMasterOp` for all $s > 0$. -/
theorem singleExp_laplaceMaster_operator_order_counterexample (ν₀ : ℝ) {ω n τ : ℝ}
    (hω : 0 < ω) (hn : 0 < n) (hτ : 0 < τ) :
    (∀ {P_tilde : ℝ → ℝ} {s : ℝ}, 0 ≤ s → DifferentiableAt ℝ P_tilde s →
      hawkesLaplaceMasterLiteral ν₀ ω (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ τ)
          (fun w ↦ P_tilde (w 0)) (fun _ ↦ s) =
        (-(s / τ) * deriv P_tilde s +
          nbdSeriesSum ω (n * s / τ) * (ν₀ * P_tilde s - deriv P_tilde s)) +
          ((n / τ) / ((ω + 1) * Real.exp (n * s / τ) - ω)) * P_tilde s) ∧
    (let P₀ : (Fin 1 → ℝ) → ℝ := fun z ↦
        if (∀ k, 0 ≤ z k) then ∏ k : Fin 1, Real.exp (-z k) else 0;
      IntegrableOn P₀ (orthantPos 1) ∧ densityLaplace P₀ 0 = 1 ∧
      hawkesLaplaceMasterLiteral ν₀ ω (fun _ ↦ n) (fun _ ↦ τ) (densityLaplace P₀) 0 = n / τ ∧
      0 < hawkesLaplaceMasterLiteral ν₀ ω (fun _ ↦ n) (fun _ ↦ τ) (densityLaplace P₀) 0 ∧
      ∀ {s : ℝ}, 0 < s →
        (∫ z in orthantPos 1, Real.exp (-((fun _ : Fin 1 ↦ s) ⬝ᵥ z)) *
          hawkesMasterOp ν₀ ω (fun _ ↦ n) (fun _ ↦ τ) P₀ z) <
        hawkesLaplaceMasterLiteral ν₀ ω (fun _ ↦ n) (fun _ ↦ τ) (densityLaplace P₀)
          (fun _ ↦ s)) := by
  refine ⟨fun {P_tilde s} hs hdiff ↦ ?_, ?_⟩
  · have hfun (k : Fin 1) :
        (fun x ↦ P_tilde (Function.update (fun _ : Fin 1 ↦ s) k x 0)) = P_tilde :=
      funext fun x ↦ by rw [Fin.eq_zero k, Function.update_self]
    have hlit := hawkesLaplaceMasterLiteral_eq ν₀ hω (nVec := fun _ : Fin 1 ↦ n)
      (τVec := fun _ : Fin 1 ↦ τ) (fun _ ↦ hn.le) (fun _ ↦ hτ)
      (P_tilde := fun w : Fin 1 → ℝ ↦ P_tilde (w 0)) (s := fun _ : Fin 1 ↦ s) (fun _ ↦ hs)
      fun k ↦ by rw [hfun k]; exact hdiff
    simpa only [Fin.sum_univ_one, hfun, show n / τ * s = n * s / τ by ring, neg_mul] using hlit
  · intro P₀
    obtain ⟨_, _, _, hP₀_int, hP₀_lap, hlit0, hlit0_pos, hs_all⟩ :=
      (laplaceMaster_literal_operator_order_counterexample ν₀ hω
        (nVec := fun _ : Fin 1 ↦ n) (τVec := fun _ : Fin 1 ↦ τ)
        (fun _ ↦ hn.le) ⟨0, hn⟩ (fun _ ↦ hτ)).2
    simp only [Fin.sum_univ_one] at hlit0
    exact ⟨hP₀_int, hP₀_lap, hlit0, hlit0_pos, fun {s} hs ↦ (hs_all (fun _ ↦ s) fun _ ↦ hs).2⟩

/-- Lower bound `-u < nbdSeriesSum ω u` for `ω > 0` and `u > 0`. -/
theorem nbdSeriesSum_gt_neg {ω u : ℝ} (hω : 0 < ω) (hu : 0 < u) :
    -u < nbdSeriesSum ω u := by
  rw [nbdSeriesSum_eq_neg_div_log hω hu.le]
  have hexp_gt : 1 - u < Real.exp (-u) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')]
  have harg_pos : 0 < 1 + ω * (1 - Real.exp (-u)) := by
    have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    positivity
  have hlog_le : Real.log (1 + ω * (1 - Real.exp (-u))) ≤ ω * (1 - Real.exp (-u)) :=
    (Real.log_le_sub_one_of_pos harg_pos).trans_eq (by ring)
  have hlog_lt : Real.log (1 + ω * (1 - Real.exp (-u))) < ω * u :=
    lt_of_le_of_lt hlog_le (mul_lt_mul_of_pos_left (by linarith) hω)
  rw [show -(1 / ω) * Real.log (1 + ω * (1 - Real.exp (-u))) =
    -(Real.log (1 + ω * (1 - Real.exp (-u))) / ω) by ring, neg_lt_neg_iff, div_lt_iff₀ hω]
  linarith

/-- Logarithmic derivative of the exact `K = 1` steady-state Laplace transform. -/
def singleExpLogDeriv (ν₀ τ n ω x : ℝ) : ℝ :=
  if x = 0 then -(ν₀ * n / (1 - n))
  else ν₀ * nbdSeriesSum ω (n * x / τ) / (x / τ + nbdSeriesSum ω (n * x / τ))

/-- Definitional unfolding of `HawkesNBD.singleExpLogDeriv`. -/
theorem singleExpLogDeriv_def (ν₀ τ n ω x : ℝ) :
    singleExpLogDeriv ν₀ τ n ω x = if x = 0 then -(ν₀ * n / (1 - n))
      else ν₀ * nbdSeriesSum ω (n * x / τ) / (x / τ + nbdSeriesSum ω (n * x / τ)) := rfl

/-- Exact `K = 1` steady-state Laplace transform solving
`((s / τ) + nbdSeriesSum ω (n * s / τ)) * P'(s) = nbdSeriesSum ω (n * s / τ) * ν₀ * P(s)`. -/
def singleExpExactLaplace (ν₀ τ n ω s : ℝ) : ℝ :=
  Real.exp (∫ x in (0 : ℝ)..s, singleExpLogDeriv ν₀ τ n ω x)

/-- Definitional unfolding of `HawkesNBD.singleExpExactLaplace`. -/
theorem singleExpExactLaplace_def (ν₀ τ n ω s : ℝ) :
    singleExpExactLaplace ν₀ τ n ω s =
      Real.exp (∫ x in (0 : ℝ)..s, singleExpLogDeriv ν₀ τ n ω x) := rfl

/-- Normalization `singleExpExactLaplace ν₀ τ n ω 0 = 1`. -/
@[simp, grind =]
theorem singleExpExactLaplace_zero (ν₀ τ n ω : ℝ) :
    singleExpExactLaplace ν₀ τ n ω 0 = 1 := by simp [singleExpExactLaplace_def]

/-- Positivity of `singleExpExactLaplace`. -/
theorem singleExpExactLaplace_pos (ν₀ τ n ω s : ℝ) :
    0 < singleExpExactLaplace ν₀ τ n ω s := by
  rw [singleExpExactLaplace_def]; exact Real.exp_pos _

private lemma singleExpDenom_pos {τ n ω x : ℝ} (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1)
    (hω : 0 < ω) (hx : 0 < x) : 0 < x / τ + nbdSeriesSum ω (n * x / τ) := by
  have hgt := nbdSeriesSum_gt_neg hω (by positivity : 0 < n * x / τ)
  have h1n : 0 < (1 - n) * x / τ := mul_pos (mul_pos (sub_pos.mpr hn1) hx) (inv_pos.mpr hτ)
  linarith [show x / τ - n * x / τ = (1 - n) * x / τ by ring]

private lemma continuous_singleExpLogDeriv_on_ball_union (ν₀ : ℝ) {τ n ω : ℝ}
    (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1) (hω : 0 < ω) :
    ∃ δ > 0, ContinuousOn (singleExpLogDeriv ν₀ τ n ω) (Metric.ball 0 δ ∪ Set.Ioi 0) := by
  have hlog_pos : 0 < Real.log (1 + 1 / ω) := Real.log_pos (by linarith [div_pos one_pos hω])
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ nbdSeriesSum ω (n * t / τ)) (-n / τ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ n * t / τ) (n / τ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul n).div_const τ
    have hcomp := (hasDerivAt_nbdSeriesSum hω (u := 0) (by linarith)).comp_of_eq 0 hlin (by ring)
    simp only [neg_zero, Real.exp_zero, sub_self] at hcomp
    exact hcomp.congr_deriv (by ring)
  have h0 : Tendsto (fun t : ℝ ↦ nbdSeriesSum ω (n * t / τ) / t) (𝓝[≠] 0) (𝓝 (-n / τ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field])
  have hslope : Tendsto (fun t : ℝ ↦ 1 / τ + nbdSeriesSum ω (n * t / τ) / t)
      (𝓝[≠] 0) (𝓝 ((1 - n) / τ)) := by
    rw [show (1 - n) / τ = 1 / τ + -n / τ by ring]
    exact (tendsto_const_nhds (x := 1 / τ)).add h0
  have hev : ∀ᶠ t in 𝓝[≠] 0, 0 < 1 / τ + nbdSeriesSum ω (n * t / τ) / t :=
    hslope.eventually (Ioi_mem_nhds (div_pos (sub_pos.mpr hn1) hτ))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ₀, hδ₀, hball⟩
  set δ := min δ₀ ((τ / n) * Real.log (1 + 1 / ω))
  refine ⟨δ, lt_min hδ₀ (by positivity), fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · have h1n : 1 / τ + (-n / τ) ≠ 0 := by
      rw [show 1 / τ + (-n / τ) = (1 - n) / τ by ring]
      exact div_ne_zero (sub_pos.mpr hn1).ne' hτ.ne'
    have hquot : Tendsto (fun t : ℝ ↦
        ν₀ * (nbdSeriesSum ω (n * t / τ) / t) / (1 / τ + nbdSeriesSum ω (n * t / τ) / t))
        (𝓝[≠] 0) (𝓝 (-(ν₀ * n / (1 - n)))) := by
      have h1 := (tendsto_const_nhds (x := ν₀).mul h0).div
        ((tendsto_const_nhds (x := 1 / τ)).add h0) h1n
      have heq : ν₀ * (-n / τ) / (1 / τ + -n / τ) = -(ν₀ * n / (1 - n)) := by
        rw [show 1 / τ + -n / τ = (1 - n) / τ by ring]
        field_simp [hτ.ne', (sub_pos.mpr hn1).ne']
      rwa [heq] at h1
    have hcont0 : ContinuousAt (singleExpLogDeriv ν₀ τ n ω) 0 := by
      rw [ContinuousAt, show singleExpLogDeriv ν₀ τ n ω 0 = -(ν₀ * n / (1 - n)) by
        simp [singleExpLogDeriv_def], Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hquot ε hε
      refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδ₁) fun t ht ↦ ?_
      rcases eq_or_ne t 0 with rfl | ht_ne
      · simpa [singleExpLogDeriv_def] using hε
      · rw [show singleExpLogDeriv ν₀ τ n ω t = ν₀ * (nbdSeriesSum ω (n * t / τ) / t) /
            (1 / τ + nbdSeriesSum ω (n * t / τ) / t) by
          rw [singleExpLogDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_ne)]
          field_simp [ht_ne]]
        exact hδ₁_lt ht_ne (Metric.mem_ball.mp ht)
    exact hcont0.continuousWithinAt
  · have hden_ne : x / τ + nbdSeriesSum ω (n * x / τ) ≠ 0 := by
      rcases hx with hx_ball | hx_pos
      · have hpos_q : 0 < 1 / τ + nbdSeriesSum ω (n * x / τ) / x :=
          hball ⟨Metric.ball_subset_ball (min_le_left _ _) hx_ball, hne⟩
        intro hzero
        have hzero' : 1 / τ + nbdSeriesSum ω (n * x / τ) / x = 0 := by
          calc 1 / τ + nbdSeriesSum ω (n * x / τ) / x
              = (x / τ + nbdSeriesSum ω (n * x / τ)) / x := by field_simp [hne, hτ.ne']
            _ = 0 := by rw [hzero, zero_div]
        linarith
      · exact (singleExpDenom_pos hτ hn0 hn1 hω hx_pos).ne'
    have hu_gt : -Real.log (1 + 1 / ω) < n * x / τ := by
      rcases hx with hx_ball | hx_pos
      · have hx_dist : -(τ / n) * Real.log (1 + 1 / ω) < x := by
          have := (mem_ball_zero_iff.mp hx_ball).trans_le (min_le_right _ _)
          linarith [(abs_lt.mp this).1]
        have hmul := mul_lt_mul_of_pos_left hx_dist (div_pos hn0 hτ)
        rwa [show (n / τ) * (-(τ / n) * Real.log (1 + 1 / ω)) = -Real.log (1 + 1 / ω) by
          field_simp [hn0.ne', hτ.ne'], show (n / τ) * x = n * x / τ by ring] at hmul
      · have hx_pos' : 0 < x := hx_pos
        linarith [show 0 < n * x / τ by positivity]
    have hcont_nbd : ContinuousAt (fun t : ℝ ↦ nbdSeriesSum ω (n * t / τ)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ n * t / τ) (n / τ) x := by
        simpa using ((hasDerivAt_id x).const_mul n).div_const τ
      exact ((hasDerivAt_nbdSeriesSum hω hu_gt).comp x hlin).continuousAt
    have hcont_quot : ContinuousAt (fun t : ℝ ↦
        ν₀ * nbdSeriesSum ω (n * t / τ) / (t / τ + nbdSeriesSum ω (n * t / τ))) x :=
      (continuousAt_const.mul hcont_nbd).div ((continuousAt_id.div_const τ).add hcont_nbd) hden_ne
    refine (hcont_quot.congr (Filter.Eventually.mono (isOpen_compl_singleton.mem_nhds hne)
      fun t ht ↦ ?_)).continuousWithinAt
    exact (ite_eq_right_iff.mpr (fun h ↦ absurd h ht)).symm

/-- Exact derivative of `singleExpExactLaplace` on `[0, ∞)` when `0 < τ, 0 < n < 1, 0 < ω`. -/
theorem hasDerivAt_singleExpExactLaplace {ν₀ τ n ω s : ℝ} (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1)
    (hω : 0 < ω) (hs : 0 ≤ s) :
    HasDerivAt (singleExpExactLaplace ν₀ τ n ω)
      (singleExpLogDeriv ν₀ τ n ω s * singleExpExactLaplace ν₀ τ n ω s) s := by
  obtain ⟨δ, hδ, hcont_U⟩ := continuous_singleExpLogDeriv_on_ball_union ν₀ hτ hn0 hn1 hω
  let U : Set ℝ := Metric.ball (0 : ℝ) δ ∪ Set.Ioi 0
  have hU_open : IsOpen U := Metric.isOpen_ball.union isOpen_Ioi
  have hmem_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ∈ U := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact Or.inl (Metric.mem_ball_self hδ)
    · exact Or.inr hx_pos
  have hs_mem : s ∈ U := hmem_of_nonneg hs
  have hint : IntervalIntegrable (singleExpLogDeriv ν₀ τ n ω) volume 0 s :=
    (hcont_U.mono fun x hx ↦
      hmem_of_nonneg ((Set.uIcc_of_le hs).symm ▸ hx).1).intervalIntegrable
  have hsaf : StronglyMeasurableAtFilter (singleExpLogDeriv ν₀ τ n ω) (𝓝 s) :=
    ⟨U, hU_open.mem_nhds hs_mem, hcont_U.aestronglyMeasurable hU_open.measurableSet⟩
  have hderiv_int := intervalIntegral.integral_hasDerivAt_right hint hsaf
    (hcont_U.continuousAt (hU_open.mem_nhds hs_mem))
  exact (hderiv_int.exp).congr_deriv (by rw [singleExpExactLaplace_def]; ring)

/-- Exact 1D steady-state Laplace master ODE solved by `singleExpExactLaplace` on `(0, ∞)`. -/
theorem singleExpExactLaplace_ode {ν₀ τ n ω s : ℝ} (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1)
    (hω : 0 < ω) (hs : 0 < s) :
    ((s / τ) + nbdSeriesSum ω (n * s / τ)) * deriv (singleExpExactLaplace ν₀ τ n ω) s =
      nbdSeriesSum ω (n * s / τ) * ν₀ * singleExpExactLaplace ν₀ τ n ω s := by
  have hd := (hasDerivAt_singleExpExactLaplace (ν₀ := ν₀) hτ hn0 hn1 hω hs.le).deriv
  have hden := (singleExpDenom_pos hτ hn0 hn1 hω hs).ne'
  rw [hd, singleExpLogDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne'),
    show (s / τ + nbdSeriesSum ω (n * s / τ)) *
        (ν₀ * nbdSeriesSum ω (n * s / τ) / (s / τ + nbdSeriesSum ω (n * s / τ)) *
          singleExpExactLaplace ν₀ τ n ω s) =
      ((s / τ + nbdSeriesSum ω (n * s / τ)) *
        (ν₀ * nbdSeriesSum ω (n * s / τ) / (s / τ + nbdSeriesSum ω (n * s / τ)))) *
          singleExpExactLaplace ν₀ τ n ω s by ring,
    mul_div_cancel₀ _ hden]
  ring

/-- Exact mean total intensity `ν₀ - P'(0) = ν₀ / (1 - n)` from `singleExpExactLaplace`. -/
theorem singleExpExactLaplace_mean_eq {ν₀ τ n ω : ℝ} (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1)
    (hω : 0 < ω) :
    ν₀ - deriv (singleExpExactLaplace ν₀ τ n ω) 0 = ν₀ / (1 - n) := by
  rw [(hasDerivAt_singleExpExactLaplace (ν₀ := ν₀) hτ hn0 hn1 hω le_rfl).deriv,
    singleExpExactLaplace_zero, mul_one, singleExpLogDeriv_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  field_simp [(sub_pos.mpr hn1).ne']; ring

private lemma continuousOn_singleExpLogDeriv_Ioi (ν₀ : ℝ) {τ n ω : ℝ}
    (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1) (hω : 0 < ω) :
    ContinuousOn (singleExpLogDeriv ν₀ τ n ω) (Set.Ioi 0) := by
  obtain ⟨_, _, hcont⟩ := continuous_singleExpLogDeriv_on_ball_union ν₀ hτ hn0 hn1 hω
  exact hcont.mono Set.subset_union_right

private lemma contDiffOn_singleExpExactLaplace_Ioi (ν₀ : ℝ) {τ n ω : ℝ}
    (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1) (hω : 0 < ω) :
    ContDiffOn ℝ 1 (singleExpExactLaplace ν₀ τ n ω) (Set.Ioi 0) := by
  have hd : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (singleExpExactLaplace ν₀ τ n ω)
      (singleExpLogDeriv ν₀ τ n ω u * singleExpExactLaplace ν₀ τ n ω u) u :=
    fun u hu ↦ hasDerivAt_singleExpExactLaplace (ν₀ := ν₀) hτ hn0 hn1 hω hu.le
  have hdiff : DifferentiableOn ℝ (singleExpExactLaplace ν₀ τ n ω) (Set.Ioi 0) :=
    fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt
  have hcont_deriv : ContinuousOn (deriv (singleExpExactLaplace ν₀ τ n ω)) (Set.Ioi 0) := by
    have hmul : ContinuousOn
        (fun u ↦ singleExpLogDeriv ν₀ τ n ω u * singleExpExactLaplace ν₀ τ n ω u)
        (Set.Ioi 0) :=
      (continuousOn_singleExpLogDeriv_Ioi ν₀ hτ hn0 hn1 hω).mul hdiff.continuousOn
    exact hmul.congr fun u hu ↦ (hd u hu).deriv
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff, by simp, contDiffOn_zero.mpr hcont_deriv⟩

/-- Non-vacuous exact solution witness for the `K`-dimensional steady-state Laplace master PDE on
`orthantPos K` (with uniform relaxation rate `τVec := fun _ ↦ τ`): for any `ν₀, ω, τ > 0` and
subcritical nonnegative weights `nVec` with `0 < n := ∑ k, nVec k < 1`, the pulled-back exact 1D
solution `P_tilde x = singleExpExactLaplace ν₀ τ n ω ((∑ k, nVec k * x k) / n)` is `C¹` and
strictly positive on `orthantPos K` and satisfies the steady-state `K`-dimensional Laplace PDE
identically on `orthantPos K`. -/
theorem kDimLaplacePDE_exact_witness {K : ℕ} {ν₀ ω τ : ℝ} (_hν₀ : 0 < ν₀) (hω : 0 < ω)
    (hτ : 0 < τ) {nVec : Fin K → ℝ} (hn_nn : ∀ k, 0 ≤ nVec k) (hn_pos : 0 < ∑ k, nVec k)
    (hn_lt : ∑ k, nVec k < 1) :
    let n : ℝ := ∑ k, nVec k
    let P_tilde : (Fin K → ℝ) → ℝ := fun x ↦
      singleExpExactLaplace ν₀ τ n ω ((∑ k, nVec k * x k) / n)
    ContDiffOn ℝ 1 P_tilde (orthantPos K) ∧
      (∀ x ∈ orthantPos K, 0 < P_tilde x) ∧
      ∀ x ∈ orthantPos K,
        -(∑ k : Fin K, (x k / τ) * fderiv ℝ P_tilde x (Pi.single k 1)) +
          nbdSeriesSum ω (∑ k : Fin K, (nVec k / τ) * x k) *
            (ν₀ * P_tilde x - ∑ k : Fin K, fderiv ℝ P_tilde x (Pi.single k 1)) = 0 := by
  intro n P_tilde
  let L : (Fin K → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin K, (nVec k / n) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k
  have hL_apply (x : Fin K → ℝ) : L x = (∑ k, nVec k * x k) / n := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hP_val (x : Fin K → ℝ) : P_tilde x = singleExpExactLaplace ν₀ τ n ω (L x) := by
    simp only [P_tilde, hL_apply]
  have hP_eq : P_tilde = singleExpExactLaplace ν₀ τ n ω ∘ L := funext hP_val
  have hL_single (k : Fin K) : L (Pi.single k 1) = nVec k / n := by
    rw [hL_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hk₀ : ∃ k₀ : Fin K, 0 < nVec k₀ := by
    by_contra! hle
    have hzero : ∑ k : Fin K, nVec k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hle k) (hn_nn k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hL_maps : Set.MapsTo L (orthantPos K) (Set.Ioi 0) := by
    intro x hx
    rw [Set.mem_Ioi, hL_apply]
    have hnum : 0 < ∑ k : Fin K, nVec k * x k :=
      lt_of_lt_of_le (mul_pos hk₀ (hx k₀))
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hn_nn k) (hx k).le) (Finset.mem_univ k₀))
    exact div_pos hnum hn_pos
  have hC1 : ContDiffOn ℝ 1 P_tilde (orthantPos K) := by
    rw [hP_eq]
    exact (contDiffOn_singleExpExactLaplace_Ioi ν₀ hτ hn_pos hn_lt hω).comp
      L.contDiff.contDiffOn hL_maps
  refine ⟨hC1, fun x _ ↦ singleExpExactLaplace_pos ν₀ τ n ω _, fun x hx ↦ ?_⟩
  have hu_pos : 0 < L x := hL_maps hx
  have hd_u := (hasDerivAt_singleExpExactLaplace (ν₀ := ν₀) hτ hn_pos hn_lt hω
    hu_pos.le).differentiableAt.hasDerivAt
  have hfderiv_eq : fderiv ℝ P_tilde x =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv (singleExpExactLaplace ν₀ τ n ω) (L x))).comp L := by
    rw [hP_eq]
    exact (hd_u.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  have hpart (k : Fin K) : fderiv ℝ P_tilde x (Pi.single k 1) =
      (nVec k / n) * deriv (singleExpExactLaplace ν₀ τ n ω) (L x) := by
    rw [hfderiv_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul, hL_single]
  simp_rw [hpart]
  set P' : ℝ := deriv (singleExpExactLaplace ν₀ τ n ω) (L x)
  have hsum1 : ∑ k : Fin K, (x k / τ) * ((nVec k / n) * P') = (L x / τ) * P' := by
    rw [hL_apply, Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum2 : ∑ k : Fin K, (nVec k / n) * P' = P' := by
    rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ k : Fin K, nVec k = n from rfl,
      div_self hn_pos.ne', one_mul]
  have harg : ∑ k : Fin K, (nVec k / τ) * x k = n * L x / τ := by
    have hn_ne : n ≠ 0 := hn_pos.ne'
    rw [hL_apply, mul_div_cancel₀ _ hn_ne, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum1, hsum2, harg, hP_val x]
  have hode := singleExpExactLaplace_ode (ν₀ := ν₀) hτ hn_pos hn_lt hω hu_pos
  simpa [neg_mul] using
    (singleExp_laplaceMaster_iff ν₀ τ n ω (L x)
      (singleExpExactLaplace ν₀ τ n ω (L x)) P').mpr hode

/-- Non-vacuous `K = 2` steady-state Lagrange--Charpit witness instantiating
`lagrangeCharpit_steadyState` on `U = orthantPos 2` with the exact Laplace solution
`P_tilde x = singleExpExactLaplace ν₀ τ (n₁ + n₂) ω ((n₁ * x 0 + n₂ * x 1) / (n₁ + n₂))` and
the linear characteristic curve `s t k = s₀ k + t * (-nbdSeriesSum ω (n₁ / τ * s₀ 0 +
n₂ / τ * s₀ 1) - s₀ k / τ)` at `l = 0` for any basepoint `s₀ ∈ orthantPos 2`. -/
theorem lagrangeCharpit_steadyState_exact_witness {ν₀ ω τ n₁ n₂ : ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hτ : 0 < τ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ < 1) {s₀ : Fin 2 → ℝ} (hs₀ : s₀ ∈ orthantPos 2) :
    let P_tilde : (Fin 2 → ℝ) → ℝ := fun x ↦
      singleExpExactLaplace ν₀ τ (n₁ + n₂) ω ((n₁ * x 0 + n₂ * x 1) / (n₁ + n₂))
    let s : ℝ → Fin 2 → ℝ := fun t k ↦
      s₀ k + t * (-nbdSeriesSum ω (n₁ / τ * s₀ 0 + n₂ / τ * s₀ 1) - s₀ k / τ)
    ContDiffOn ℝ 1 P_tilde (orthantPos 2) ∧
      (∀ x ∈ orthantPos 2, 0 < P_tilde x) ∧
      (∀ x ∈ orthantPos 2,
        -(∑ k : Fin 2, (x k / ![τ, τ] k) * fderiv ℝ P_tilde x (Pi.single k 1)) +
          nbdSeriesSum ω (n₁ / τ * x 0 + n₂ / τ * x 1) *
            (ν₀ * P_tilde x - ∑ k : Fin 2, fderiv ℝ P_tilde x (Pi.single k 1)) = 0) ∧
      HasDerivAt (fun t ↦ Real.log (P_tilde (s t)))
        (-ν₀ * nbdSeriesSum ω (n₁ / τ * s₀ 0 + n₂ / τ * s₀ 1)) 0 := by
  intro P_tilde s
  let nVec : Fin 2 → ℝ := ![n₁, n₂]
  have hn_nn : ∀ k, 0 ≤ nVec k := Fin.forall_fin_two.mpr ⟨hn₁.le, hn₂.le⟩
  have hn_sum : ∑ k : Fin 2, nVec k = n₁ + n₂ := by
    simp only [nVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hn_pos : 0 < ∑ k : Fin 2, nVec k := by rw [hn_sum]; exact add_pos hn₁ hn₂
  have hn_lt : ∑ k : Fin 2, nVec k < 1 := by rw [hn_sum]; exact hn
  obtain ⟨hP_diff, hP_pos, hPDE_k⟩ :=
    kDimLaplacePDE_exact_witness hν₀ hω hτ hn_nn hn_pos hn_lt
  have hP_eq :
      (fun x : Fin 2 → ℝ ↦
        singleExpExactLaplace ν₀ τ (∑ k, nVec k) ω ((∑ k, nVec k * x k) / ∑ k, nVec k)) =
      P_tilde := by
    ext x
    simp only [P_tilde, nVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hP_eq] at hP_diff hP_pos hPDE_k
  have hPDE : ∀ x ∈ orthantPos 2,
      -(∑ k : Fin 2, (x k / ![τ, τ] k) * fderiv ℝ P_tilde x (Pi.single k 1)) +
        nbdSeriesSum ω (n₁ / τ * x 0 + n₂ / τ * x 1) *
          (ν₀ * P_tilde x - ∑ k : Fin 2, fderiv ℝ P_tilde x (Pi.single k 1)) = 0 := by
    intro x hx
    have hx_pde := hPDE_k x hx
    have htau_sum :
        ∑ k : Fin 2, (x k / ![τ, τ] k) * fderiv ℝ P_tilde x (Pi.single k 1) =
          ∑ k : Fin 2, (x k / τ) * fderiv ℝ P_tilde x (Pi.single k 1) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have harg_sum : ∑ k : Fin 2, (nVec k / τ) * x k = n₁ / τ * x 0 + n₂ / τ * x 1 := by
      simp only [nVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rwa [htau_sum, ← harg_sum]
  have hs0 : s 0 = s₀ := funext fun k ↦ by simp only [s, zero_mul, add_zero]
  have hs_mem : s 0 ∈ orthantPos 2 := hs0 ▸ hs₀
  have hs_a : HasDerivAt (fun t ↦ s t 0)
      (-nbdSeriesSum ω (n₁ / τ * s 0 0 + n₂ / τ * s 0 1) - s 0 0 / τ) 0 := by
    rw [hs0]
    simpa only [s, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const
      (-nbdSeriesSum ω (n₁ / τ * s₀ 0 + n₂ / τ * s₀ 1) - s₀ 0 / τ)).const_add (s₀ 0)
  have hs_b : HasDerivAt (fun t ↦ s t 1)
      (-nbdSeriesSum ω (n₁ / τ * s 0 0 + n₂ / τ * s 0 1) - s 0 1 / τ) 0 := by
    rw [hs0]
    simpa only [s, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const
      (-nbdSeriesSum ω (n₁ / τ * s₀ 0 + n₂ / τ * s₀ 1) - s₀ 1 / τ)).const_add (s₀ 1)
  have hLC := lagrangeCharpit_steadyState (isOpen_orthantPos 2) hP_diff hP_pos hPDE hs_mem
    hs_a hs_b
  rw [hs0] at hLC
  exact ⟨hP_diff, hP_pos, hPDE, hLC⟩

/-- Second-order Gamma Laplace transform for the single exponential kernel (`K = 1`). -/
def singleExpGammaLaplace (ν₀ τ n ω s : ℝ) : ℝ :=
  (1 + ((ω + 1) / (2 * τ * (1 - n))) * s) ^ (-(2 * ν₀ * τ / (ω + 1)))

/-- Definitional unfolding of `HawkesNBD.singleExpGammaLaplace`. -/
theorem singleExpGammaLaplace_def (ν₀ τ n ω s : ℝ) :
    singleExpGammaLaplace ν₀ τ n ω s =
      (1 + ((ω + 1) / (2 * τ * (1 - n))) * s) ^ (-(2 * ν₀ * τ / (ω + 1))) := rfl

/-- Normalization `singleExpGammaLaplace ν₀ τ n ω 0 = 1`. -/
@[simp, grind =]
theorem singleExpGammaLaplace_zero (ν₀ τ n ω : ℝ) :
    singleExpGammaLaplace ν₀ τ n ω 0 = 1 := by simp [singleExpGammaLaplace_def]

private lemma hasDerivAt_rpow_linear (c a : ℝ) {s : ℝ} (hbase : 0 < 1 + c * s) :
    HasDerivAt (fun x : ℝ ↦ (1 + c * x) ^ (-a)) (-a * c * (1 + c * s) ^ (-a - 1)) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + c * x) c s :=
    (((hasDerivAt_id s).const_mul c).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp) |>.congr_deriv (by ring)
  exact (hlin.rpow_const (p := -a) (Or.inl hbase.ne')).congr_deriv (by ring)

private lemma rpow_linear_gamma_ode (c a : ℝ) {s : ℝ} (hbase : 0 < 1 + c * s) :
    (1 + c * s) * deriv (fun x : ℝ ↦ (1 + c * x) ^ (-a)) s = -(a * c) * (1 + c * s) ^ (-a) := by
  have hpow : (1 + c * s) ^ (-a - 1) * (1 + c * s) = (1 + c * s) ^ (-a) := by
    nth_rw 2 [← Real.rpow_one (1 + c * s)]; rw [← Real.rpow_add hbase]; congr 1; ring
  rw [(hasDerivAt_rpow_linear c a hbase).deriv]
  calc (1 + c * s) * (-a * c * (1 + c * s) ^ (-a - 1))
      = -(a * c) * ((1 + c * s) ^ (-a - 1) * (1 + c * s)) := by ring
    _ = -(a * c) * (1 + c * s) ^ (-a) := by rw [hpow]

/-- Exact derivative of `singleExpGammaLaplace` for `0 < τ`, `n < 1`, `0 ≤ ω`, `0 ≤ s`. -/
theorem hasDerivAt_singleExpGammaLaplace {ν₀ τ n ω s : ℝ} (hτ : 0 < τ) (hn : n < 1)
    (hω : 0 ≤ ω) (hs : 0 ≤ s) :
    HasDerivAt (singleExpGammaLaplace ν₀ τ n ω)
      (-(ν₀ / (1 - n)) *
        (1 + ((ω + 1) / (2 * τ * (1 - n))) * s) ^ (-(2 * ν₀ * τ / (ω + 1)) - 1)) s := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hω1 : 0 < ω + 1 := by linarith
  have hbase : 0 < 1 + ((ω + 1) / (2 * τ * (1 - n))) * s := by positivity
  refine (hasDerivAt_rpow_linear ((ω + 1) / (2 * τ * (1 - n)))
    (2 * ν₀ * τ / (ω + 1)) hbase).congr_deriv ?_
  field_simp [hτ.ne', h1n.ne', hω1.ne']

/-- Second-order (Fokker--Planck / near-critical) Gamma Laplace ODE solved by
`singleExpGammaLaplace`. -/
theorem singleExpGammaLaplace_ode {ν₀ τ n ω s : ℝ} (hτ : 0 < τ) (hn : n < 1)
    (hω : 0 ≤ ω) (hs : 0 ≤ s) :
    ((1 - n) / τ * s + (ω + 1) / (2 * τ ^ 2) * s ^ 2) *
        deriv (singleExpGammaLaplace ν₀ τ n ω) s =
      -(ν₀ / τ) * s * singleExpGammaLaplace ν₀ τ n ω s := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hω1 : 0 < ω + 1 := by linarith
  have hbase : 0 < 1 + ((ω + 1) / (2 * τ * (1 - n))) * s := by positivity
  have hode := rpow_linear_gamma_ode ((ω + 1) / (2 * τ * (1 - n))) (2 * ν₀ * τ / (ω + 1)) hbase
  have hfactor : (1 - n) / τ * s + (ω + 1) / (2 * τ ^ 2) * s ^ 2 =
      ((1 - n) / τ * s) * (1 + ((ω + 1) / (2 * τ * (1 - n))) * s) := by
    field_simp [hτ.ne', h1n.ne']
  rw [hfactor, mul_assoc]
  change ((1 - n) / τ * s) * ((1 + ((ω + 1) / (2 * τ * (1 - n))) * s) *
      deriv (fun x ↦ (1 + ((ω + 1) / (2 * τ * (1 - n))) * x) ^ (-(2 * ν₀ * τ / (ω + 1)))) s) =
    -(ν₀ / τ) * s * singleExpGammaLaplace ν₀ τ n ω s
  rw [hode, singleExpGammaLaplace_def]; field_simp [hτ.ne', h1n.ne', hω1.ne']

/-- Exact-`n` second-order Gamma Laplace transform. -/
def singleExpSecondOrderLaplace (ν₀ τ n ω s : ℝ) : ℝ :=
  (1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * s) ^ (-(2 * ν₀ * τ / ((ω + 1) * n)))

/-- Definitional unfolding of `HawkesNBD.singleExpSecondOrderLaplace`. -/
theorem singleExpSecondOrderLaplace_def (ν₀ τ n ω s : ℝ) :
    singleExpSecondOrderLaplace ν₀ τ n ω s =
      (1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * s) ^ (-(2 * ν₀ * τ / ((ω + 1) * n))) := rfl

/-- Normalization `singleExpSecondOrderLaplace ν₀ τ n ω 0 = 1`. -/
@[simp, grind =]
theorem singleExpSecondOrderLaplace_zero (ν₀ τ n ω : ℝ) :
    singleExpSecondOrderLaplace ν₀ τ n ω 0 = 1 := by simp [singleExpSecondOrderLaplace_def]

/-- Exact-`n` second-order Gamma Laplace ODE solved by `singleExpSecondOrderLaplace`. -/
theorem singleExpSecondOrderLaplace_ode {ν₀ τ n ω s : ℝ} (hτ : 0 < τ) (hn0 : 0 < n) (hn1 : n < 1)
    (hω : 0 ≤ ω) (hs : 0 ≤ s) :
    ((1 - n) / τ * s + (ω + 1) * n ^ 2 / (2 * τ ^ 2) * s ^ 2) *
        deriv (singleExpSecondOrderLaplace ν₀ τ n ω) s =
      -(ν₀ * n / τ) * s * singleExpSecondOrderLaplace ν₀ τ n ω s := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn1
  have hω1 : 0 < ω + 1 := by linarith
  have hbase : 0 < 1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * s := by positivity
  have hode := rpow_linear_gamma_ode ((ω + 1) * n ^ 2 / (2 * τ * (1 - n)))
    (2 * ν₀ * τ / ((ω + 1) * n)) hbase
  have hfactor : (1 - n) / τ * s + (ω + 1) * n ^ 2 / (2 * τ ^ 2) * s ^ 2 =
      ((1 - n) / τ * s) * (1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * s) := by
    field_simp [hτ.ne', h1n.ne']
  rw [hfactor, mul_assoc]
  change ((1 - n) / τ * s) * ((1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * s) *
      deriv (fun x ↦ (1 + ((ω + 1) * n ^ 2 / (2 * τ * (1 - n))) * x) ^
        (-(2 * ν₀ * τ / ((ω + 1) * n)))) s) =
    -(ν₀ * n / τ) * s * singleExpSecondOrderLaplace ν₀ τ n ω s
  rw [hode, singleExpSecondOrderLaplace_def]; field_simp [hτ.ne', hn0.ne', h1n.ne', hω1.ne']

/-- Exact Gamma measure identification for `singleExpGammaLaplace`. -/
theorem singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure {ν₀ τ n ω s : ℝ}
    (hν₀ : 0 < ν₀) (hτ : 0 < τ) (hω : 0 ≤ ω) (hn : n < 1) (hs : 0 ≤ s) :
    singleExpGammaLaplace ν₀ τ n ω s =
      intensityLaplace
        (gammaMeasure (2 * ν₀ * τ / (ω + 1)) (2 * τ * (1 - n) / (ω + 1))) s := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hω1 : 0 < ω + 1 := by linarith
  set a : ℝ := 2 * ν₀ * τ / (ω + 1)
  set r : ℝ := 2 * τ * (1 - n) / (ω + 1)
  have hr : 0 < r := by positivity
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure (by positivity : 0 < a) hr
    (t := -s) (by linarith)
  rw [mgf] at hmgf; simp only [id_eq] at hmgf
  rw [intensityLaplace_def, hmgf, singleExpGammaLaplace_def]
  congr 1; dsimp only [r]; field_simp [hτ.ne', h1n.ne', hω1.ne']; ring

/-- Closed-form steady-state Gamma PDF `\eqref{power-law_exponent:1}` on `0 ≤ lam`. -/
theorem singleExpGammaPDF_eq {ν₀ τ n ω lam : ℝ} (hlam : 0 ≤ lam) :
    let a := 2 * ν₀ * τ / (ω + 1)
    let r := 2 * τ * (1 - n) / (ω + 1)
    gammaPDFReal a r lam =
      (r ^ a / Real.Gamma a) * lam ^ (-1 + a) * Real.exp (-(r * lam)) := by
  intro a r; rw [TauCeti.Probability.gammaPDFReal_of_nonneg hlam]; ring_nf

/-- Integral representation of `singleExpGammaLaplace` against `gammaPDFReal` on `(0, ∞)`. -/
theorem singleExpGammaLaplace_eq_integral_gammaPDFReal {ν₀ τ n ω s : ℝ}
    (hν₀ : 0 < ν₀) (hτ : 0 < τ) (hω : 0 ≤ ω) (hn : n < 1) (hs : 0 ≤ s) :
    let a := 2 * ν₀ * τ / (ω + 1)
    let r := 2 * τ * (1 - n) / (ω + 1)
    singleExpGammaLaplace ν₀ τ n ω s =
      ∫ lam in Set.Ioi (0 : ℝ), Real.exp (-s * lam) * gammaPDFReal a r lam := by
  intro a r
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hω1 : 0 < ω + 1 := by linarith
  rw [singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure hν₀ hτ hω hn hs,
    intensityLaplace_def, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
      (by positivity : 0 < a) (by positivity : 0 < r)]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [smul_eq_mul, TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le]; ring

/-- Power-law exponent `1 - 2 * ν₀ * τ / (ω + 1)` (`\eqref{power-law_exponent:1}`). -/
def singleExpExcessExponent (ν₀ τ ω : ℝ) : ℝ := 1 - 2 * ν₀ * τ / (ω + 1)

/-- Definitional unfolding of `HawkesNBD.singleExpExcessExponent`. -/
theorem singleExpExcessExponent_def (ν₀ τ ω : ℝ) :
    singleExpExcessExponent ν₀ τ ω = 1 - 2 * ν₀ * τ / (ω + 1) := rfl

/-- Characteristic exponential cutoff length scale `(ω + 1) / (2 * τ * (1 - n))`. -/
def singleExpCutoffScale (τ n ω : ℝ) : ℝ := (ω + 1) / (2 * τ * (1 - n))

/-- Definitional unfolding of `HawkesNBD.singleExpCutoffScale`. -/
theorem singleExpCutoffScale_def (τ n ω : ℝ) :
    singleExpCutoffScale τ n ω = (ω + 1) / (2 * τ * (1 - n)) := rfl

/-- Strict monotonicity of `singleExpExcessExponent ν₀ τ` in `ω` on `[0, ∞)`. -/
theorem strictMonoOn_singleExpExcessExponent {ν₀ τ : ℝ} (hν₀ : 0 < ν₀) (hτ : 0 < τ) :
    StrictMonoOn (singleExpExcessExponent ν₀ τ) (Set.Ici 0) := by
  intro ω₁ hω₁ ω₂ _ hlt
  rw [singleExpExcessExponent_def, singleExpExcessExponent_def]
  have h1 : 0 < ω₁ + 1 := by linarith [Set.mem_Ici.mp hω₁]
  have hdiv : 2 * ν₀ * τ / (ω₂ + 1) < 2 * ν₀ * τ / (ω₁ + 1) :=
    div_lt_div_of_pos_left (by positivity) h1 (by linarith)
  linarith

/-- Pure Hawkes limit (`ω → 0⁺`) of `singleExpExcessExponent`: `1 - 2 * ν₀ * τ`. -/
theorem tendsto_singleExpExcessExponent_zero (ν₀ τ : ℝ) :
    Tendsto (singleExpExcessExponent ν₀ τ) (𝓝[>] 0) (𝓝 (1 - 2 * ν₀ * τ)) := by
  have hcont : ContinuousAt (singleExpExcessExponent ν₀ τ) 0 := by
    rw [show singleExpExcessExponent ν₀ τ = fun ω ↦ 1 - 2 * ν₀ * τ / (ω + 1) from
      funext (singleExpExcessExponent_def ν₀ τ)]
    exact continuousAt_const.sub (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by norm_num))
  simpa [singleExpExcessExponent_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Universal overdispersed limit (`ω → ∞`) of `singleExpExcessExponent`: `1`. -/
theorem tendsto_singleExpExcessExponent_atTop (ν₀ τ : ℝ) :
    Tendsto (singleExpExcessExponent ν₀ τ) atTop (𝓝 1) := by
  rw [show singleExpExcessExponent ν₀ τ = fun ω ↦ 1 - 2 * ν₀ * τ / (ω + 1) from
    funext (singleExpExcessExponent_def ν₀ τ)]
  have hdiv : Tendsto (fun ω : ℝ ↦ 2 * ν₀ * τ / (ω + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-- Strict monotonicity of `singleExpCutoffScale τ n` in `ω` on `[0, ∞)`. -/
theorem strictMonoOn_singleExpCutoffScale {τ n : ℝ} (hτ : 0 < τ) (hn : n < 1) :
    StrictMonoOn (singleExpCutoffScale τ n) (Set.Ici 0) := by
  intro _ _ _ _ hlt
  rw [singleExpCutoffScale_def, singleExpCutoffScale_def]
  exact div_lt_div_of_pos_right (by linarith) (mul_pos (by positivity) (sub_pos.mpr hn))

/-- Divergence of `singleExpCutoffScale` as `n → 1⁻`. -/
theorem tendsto_singleExpCutoffScale_critical {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω) :
    Tendsto (fun n ↦ singleExpCutoffScale τ n ω) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun n : ℝ ↦ 1 - n) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hcont : Tendsto (fun n : ℝ ↦ 1 - n) (𝓝 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub tendsto_id :
          Tendsto (fun n : ℝ ↦ 1 - n) (𝓝 1) (𝓝 ((1 : ℝ) - 1)))
      exact hcont.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ hn ↦ sub_pos.mpr hn⟩
  have hden : Tendsto (fun n : ℝ ↦ 2 * τ * (1 - n)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (hsub.mono_right nhdsWithin_le_nhds).const_mul (2 * τ),
      (hsub.eventually self_mem_nhdsWithin).mono fun _ hn ↦ mul_pos (by positivity) hn⟩
  refine (tendsto_const_nhds.pos_mul_atTop (by linarith : 0 < ω + 1)
    (tendsto_inv_nhdsGT_zero.comp hden)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [singleExpCutoffScale_def, div_eq_mul_inv]

/-- Concrete Section 4.a benchmark checks (`τ = 1`, `ν₀ ∈ {1/100, 1/5, 1}`,
`ω ∈ {1/100, 1, 10}`), together with the Gamma Laplace ODE and measure witness at
`(ν₀, τ, ω, n) = (1/5, 1, 1, 9/10)`. -/
theorem section4a_singleExp_benchmarks {s : ℝ} (hs : 0 ≤ s) :
    singleExpExcessExponent (1 / 100) 1 (1 / 100) = 99 / 101 ∧
    singleExpExcessExponent (1 / 100) 1 1 = 99 / 100 ∧
    singleExpExcessExponent (1 / 100) 1 10 = 549 / 550 ∧
    singleExpExcessExponent (1 / 5) 1 (1 / 100) = 61 / 101 ∧
    singleExpExcessExponent (1 / 5) 1 1 = 4 / 5 ∧
    singleExpExcessExponent (1 / 5) 1 10 = 53 / 55 ∧
    singleExpExcessExponent 1 1 (1 / 100) = -99 / 101 ∧
    singleExpExcessExponent 1 1 1 = 0 ∧
    singleExpExcessExponent 1 1 10 = 9 / 11 ∧
    singleExpCutoffScale 1 (9 / 10) 1 = 10 ∧
    singleExpGammaLaplace (1 / 5) 1 (9 / 10) 1 s =
      intensityLaplace (gammaMeasure (1 / 5) (1 / 10)) s ∧
    ((1 / 10 : ℝ) * s + s ^ 2) * deriv (singleExpGammaLaplace (1 / 5) 1 (9 / 10) 1) s =
      -(1 / 5 : ℝ) * s * singleExpGammaLaplace (1 / 5) 1 (9 / 10) 1 s := by
  have hgam := singleExpGammaLaplace_eq_intensityLaplace_gammaMeasure
    (ν₀ := 1 / 5) (τ := 1) (n := 9 / 10) (ω := 1) (s := s)
    (by norm_num) one_pos zero_le_one (by norm_num) hs
  norm_num only [show (2 : ℝ) * (1 / 5) * 1 / (1 + 1) = 1 / 5 by norm_num,
    show (2 : ℝ) * 1 * (1 - 9 / 10) / (1 + 1) = 1 / 10 by norm_num] at hgam
  have hode := singleExpGammaLaplace_ode (ν₀ := 1 / 5) (τ := 1) (n := 9 / 10) (ω := 1) (s := s)
    one_pos (by norm_num) zero_le_one hs
  norm_num only [show (1 - (9 / 10 : ℝ)) / 1 = 1 / 10 by norm_num,
    show (1 + 1 : ℝ) / (2 * 1 ^ 2) = 1 by norm_num, one_mul,
    show -((1 / 5 : ℝ) / 1) = -(1 / 5) by norm_num] at hode
  simp only [singleExpExcessExponent_def, singleExpCutoffScale_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hgam, hode⟩

end SingleExponential

end HawkesNBD
end Papers.arxiv_2301_06726
