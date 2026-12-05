module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2308_04684.FluidLimit
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Moments.Mixture
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Linear-Noise Waiting-Time Approximations and Exact Overlap Variance Decomposition

Formalizes the first-order Taylor / linear-noise moment identities and digamma/trigamma waiting-time
approximations (`\eqref{linear_noise}`, `\eqref{mean_wait_digamma2}`, `\eqref{var_wait_trigamma2}`,
`mainArxiv0809.tex:583-602, 645, 663-665, 718-719`) together with the general exact six-term
decomposition of $\mathrm{Var}[O(t)]$ (`mainArxiv0809.tex:690-706`) of `arXiv:2308.04684v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_04684.linear_noise_moments`
- `Papers.arxiv_2308_04684.digammaWaitFn`, `digammaWaitApprox`, `trigammaWaitVarFn`,
  `trigammaWaitVarApprox`, `digammaWaitCovFn`
- `Papers.arxiv_2308_04684.hasDerivAt_digammaWaitFn_of_gt`, `deriv_digammaWaitFn_linear_noise`,
  `abs_digammaWaitApprox_sub_log_le`
- `Papers.arxiv_2308_04684.covariance_servArrivals_waitArrivals_add_queue_eq_zero`,
  `integral_overlap_eq`, `variance_overlap_eq`

## Source correspondence

- First-order Taylor / linear-noise moment expansion `\eqref{linear_noise}`
  (`mainArxiv0809.tex:583-602`)
- Digamma and trigamma approximations `\eqref{mean_wait_digamma2}`, `\eqref{var_wait_trigamma2}`,
  and linear-noise covariance derivative (`mainArxiv0809.tex:645, 663-665, 718-719`)
- Exact overlap variance decomposition (`mainArxiv0809.tex:690-706`)

## Formalization Notes

In `mainArxiv0809.tex:718-719`, the linear-noise approximation for $\mathrm{Cov}[W(t), Q(t)]$
drops the factor `1 / theta` from the derivative of `digammaWaitFn` for `q > c`;
`deriv_digammaWaitFn_linear_noise` and `digammaWaitCovFn` include the exact `1 / theta` factor.
-/

public section

namespace Papers.arxiv_2308_04684

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 3. First-order Taylor / linear-noise and digamma/trigamma approximations -/

section LinearNoiseAndDigammaApprox

/-- Exact expectation, variance, and covariance identities for the first-order Taylor /
linear-noise expansion `a + b * (Q - ∫ Q)` of a square-integrable observable `Q`. -/
theorem linear_noise_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ : MemLp Q 2 P) (a b : ℝ) :
    (∫ ω, (a + b * (Q ω - ∫ ω', Q ω' ∂P)) ∂P = a) ∧
      (Var[fun ω ↦ a + b * (Q ω - ∫ ω', Q ω' ∂P); P] = b ^ 2 * Var[Q; P]) ∧
      (cov[fun ω ↦ a + b * (Q ω - ∫ ω', Q ω' ∂P), Q; P] = b * Var[Q; P]) := by
  have hQ1 : Integrable Q P := hQ.integrable one_le_two
  have hsub1 : Integrable (fun ω ↦ Q ω - ∫ ω', Q ω' ∂P) P := hQ1.sub (integrable_const _)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_add (integrable_const a) (hsub1.const_mul b), integral_const_mul,
      integral_sub hQ1 (integrable_const _)]; simp
  · rw [variance_const_add (hsub1.const_mul b).aestronglyMeasurable a, variance_const_mul,
      variance_sub_const hQ.aestronglyMeasurable]
  · rw [covariance_const_add_left (hsub1.const_mul b) a, covariance_const_mul_left,
      covariance_sub_const_left hQ1, covariance_self hQ.aestronglyMeasurable.aemeasurable]

/-- Point-level digamma mean waiting-time function `(digamma (mu * c / theta + max (x - c) 0) -
digamma (mu * c / theta)) / theta`. -/
noncomputable def digammaWaitFn (mu theta c x : ℝ) : ℝ :=
  (Real.digamma (mu * c / theta + max (x - c) 0) - Real.digamma (mu * c / theta)) / theta
/-- Unapplied definitional equality for `digammaWaitFn`. -/
theorem digammaWaitFn_def (mu theta c : ℝ) : digammaWaitFn mu theta c = fun x ↦
    (Real.digamma (mu * c / theta + max (x - c) 0) - Real.digamma (mu * c / theta)) / theta := by
  rfl
/-- Evaluation formula for `digammaWaitFn`. -/
@[simp] theorem digammaWaitFn_apply (mu theta c x : ℝ) : digammaWaitFn mu theta c x =
    (Real.digamma (mu * c / theta + max (x - c) 0) - Real.digamma (mu * c / theta)) / theta := by
  rfl

/-- First-order digamma approximation to the transient mean virtual waiting time evaluated along
the fluid queue length `fluidQueueLength q₀ lam mu theta c t`. -/
noncomputable def digammaWaitApprox (q₀ lam mu theta c t : ℝ) : ℝ :=
  digammaWaitFn mu theta c (fluidQueueLength q₀ lam mu theta c t)
/-- Unapplied definitional equality for `digammaWaitApprox`. -/
theorem digammaWaitApprox_def (q₀ lam mu theta c : ℝ) :
    digammaWaitApprox q₀ lam mu theta c = fun t ↦
      digammaWaitFn mu theta c (fluidQueueLength q₀ lam mu theta c t) := by rfl
/-- Evaluation formula for `digammaWaitApprox`. -/
@[simp] theorem digammaWaitApprox_apply (q₀ lam mu theta c t : ℝ) :
    digammaWaitApprox q₀ lam mu theta c t =
      (Real.digamma (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0) -
        Real.digamma (mu * c / theta)) / theta := by rfl
/-- Bridge expressing `digammaWaitApprox` as `digammaWaitFn` composed with `fluidQueueLength`. -/
theorem digammaWaitApprox_eq_digammaWaitFn (q₀ lam mu theta c t : ℝ) :
    digammaWaitApprox q₀ lam mu theta c t =
      digammaWaitFn mu theta c (fluidQueueLength q₀ lam mu theta c t) := by rfl

/-- Point-level trigamma first-order approximation to the waiting-time variance at queue mean
`qVal` and queue variance `vVal`. -/
noncomputable def trigammaWaitVarFn (mu theta c qVal vVal : ℝ) : ℝ :=
  (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (mu * c / theta + max (qVal - c) 0)) /
      theta ^ 2 +
    if c < qVal then
      Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) ^ 2 * vVal / theta ^ 2
    else 0
/-- Unapplied definitional equality for `trigammaWaitVarFn`. -/
theorem trigammaWaitVarFn_def (mu theta c : ℝ) :
    trigammaWaitVarFn mu theta c = fun qVal vVal ↦
      (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (mu * c / theta + max (qVal - c) 0)) /
          theta ^ 2 +
        if c < qVal then
          Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) ^ 2 * vVal / theta ^ 2
        else 0 := by rfl
/-- Evaluation formula for `trigammaWaitVarFn`. -/
@[simp] theorem trigammaWaitVarFn_apply (mu theta c qVal vVal : ℝ) :
    trigammaWaitVarFn mu theta c qVal vVal =
      (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (mu * c / theta + max (qVal - c) 0)) /
          theta ^ 2 +
        if c < qVal then
          Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) ^ 2 * vVal / theta ^ 2
        else 0 := by rfl

/-- Trajectory-level trigamma waiting-time variance approximation evaluated along
`fluidQueueLength q₀ lam mu theta c t` and variance value `vVal`. -/
noncomputable def trigammaWaitVarApprox (q₀ lam mu theta c vVal t : ℝ) : ℝ :=
  trigammaWaitVarFn mu theta c (fluidQueueLength q₀ lam mu theta c t) vVal
/-- Unapplied definitional equality for `trigammaWaitVarApprox`. -/
theorem trigammaWaitVarApprox_def (q₀ lam mu theta c vVal : ℝ) :
    trigammaWaitVarApprox q₀ lam mu theta c vVal = fun t ↦
      trigammaWaitVarFn mu theta c (fluidQueueLength q₀ lam mu theta c t) vVal := by rfl
/-- Evaluation formula for `trigammaWaitVarApprox`. -/
@[simp] theorem trigammaWaitVarApprox_apply (q₀ lam mu theta c vVal t : ℝ) :
    trigammaWaitVarApprox q₀ lam mu theta c vVal t =
      (Real.polygamma 1 (mu * c / theta) -
          Real.polygamma 1
            (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0)) / theta ^ 2 +
        if c < fluidQueueLength q₀ lam mu theta c t then
          Real.polygamma 1
            (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0) ^ 2 *
              vVal / theta ^ 2
        else 0 := by rfl
/-- Bridge expressing `trigammaWaitVarApprox` via `trigammaWaitVarFn`. -/
theorem trigammaWaitVarApprox_eq_trigammaWaitVarFn (q₀ lam mu theta c vVal t : ℝ) :
    trigammaWaitVarApprox q₀ lam mu theta c vVal t =
      trigammaWaitVarFn mu theta c (fluidQueueLength q₀ lam mu theta c t) vVal := by rfl

/-- First-order linear-noise covariance approximation `deriv (digammaWaitFn mu theta c) qVal *
vVal` between virtual waiting time and queue length (including the `1 / theta` factor). -/
noncomputable def digammaWaitCovFn (mu theta c qVal vVal : ℝ) : ℝ :=
  if c < qVal then Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) * vVal / theta else 0
/-- Unapplied definitional equality for `digammaWaitCovFn`. -/
theorem digammaWaitCovFn_def (mu theta c : ℝ) : digammaWaitCovFn mu theta c = fun qVal vVal ↦
    if c < qVal then Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) * vVal / theta
    else 0 := by rfl
/-- Evaluation formula for `digammaWaitCovFn`. -/
@[simp] theorem digammaWaitCovFn_apply (mu theta c qVal vVal : ℝ) :
    digammaWaitCovFn mu theta c qVal vVal =
      if c < qVal then Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) * vVal / theta
      else 0 := by rfl

/-- Derivative of `digammaWaitFn mu theta c` in the overloaded region `c < x`. -/
theorem hasDerivAt_digammaWaitFn_of_gt {mu theta c x : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) (hx : c < x) :
    HasDerivAt (digammaWaitFn mu theta c)
      (Real.polygamma 1 (mu * c / theta + (x - c)) / theta) x := by
  set z : ℝ := mu * c / theta + (x - c)
  have hz_pos : 0 < z := add_pos (div_pos (mul_pos hmu hc) hθ) (sub_pos.mpr hx)
  have hp0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
  have hdiff : DifferentiableAt ℝ Real.digamma z :=
    hp0 ▸ Real.differentiableAt_polygamma 0 (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hd_dig : HasDerivAt Real.digamma (Real.polygamma 1 z) z := by
    rw [Real.polygamma_one]; exact hdiff.hasDerivAt
  have hd_inner : HasDerivAt (fun y : ℝ ↦ mu * c / theta + (y - c)) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_add (mu * c / theta)
  have hd_comp : HasDerivAt
      (fun y : ℝ ↦ (Real.digamma (mu * c / theta + (y - c)) -
        Real.digamma (mu * c / theta)) / theta)
      (Real.polygamma 1 z / theta) x := by
    simpa [mul_one] using ((hd_dig.comp x hd_inner).sub_const
      (Real.digamma (mu * c / theta))).div_const theta
  refine hd_comp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [digammaWaitFn_apply, max_eq_left (sub_pos.mpr hy).le]

/-- Derivative of `digammaWaitFn mu theta c` in the underloaded region `x < c`. -/
theorem hasDerivAt_digammaWaitFn_of_lt (mu theta : ℝ) {c x : ℝ} (hx : x < c) :
    HasDerivAt (digammaWaitFn mu theta c) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [digammaWaitFn_apply, max_eq_right (sub_lt_zero.mpr hy).le]

/-- Identification of the linear-noise variance and covariance terms `(f'(qVal))^2 * vVal` and
`f'(qVal) * vVal` for `f = digammaWaitFn mu theta c` at every non-threshold point `qVal ≠ c`. -/
theorem deriv_digammaWaitFn_linear_noise {mu theta c qVal : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) (hne : qVal ≠ c) (vVal : ℝ) :
    (deriv (digammaWaitFn mu theta c) qVal ^ 2 * vVal =
        if c < qVal then
          Real.polygamma 1 (mu * c / theta + max (qVal - c) 0) ^ 2 * vVal / theta ^ 2
        else 0) ∧
      (deriv (digammaWaitFn mu theta c) qVal * vVal =
        digammaWaitCovFn mu theta c qVal vVal) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd := (hasDerivAt_digammaWaitFn_of_lt mu theta hlt).deriv; simp [hd, hlt.not_gt]
  · have hd := (hasDerivAt_digammaWaitFn_of_gt hmu hθ hc hgt).deriv
    simp only [hd, hgt, ↓reduceIte, digammaWaitCovFn_apply, max_eq_left (sub_pos.mpr hgt).le]
    constructor <;> ring

/-- Uniform analytical bound `|digammaWaitFn mu theta c x - log (1 + theta * max (x - c) 0 /
(mu * c)) / theta| ≤ 1 / (mu * c)` comparing the digamma mean formula with the fluid logarithm. -/
theorem abs_digammaWaitFn_sub_log_le {mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) (x : ℝ) :
    |digammaWaitFn mu theta c x -
        Real.log (1 + theta * max (x - c) 0 / (mu * c)) / theta| ≤ 1 / (mu * c) := by
  set a : ℝ := mu * c / theta
  set u : ℝ := max (x - c) 0
  have ha : 0 < a := div_pos (mul_pos hmu hc) hθ
  have hu : 0 ≤ u := le_max_right _ _
  have hau : 0 < a + u := by linarith
  have hlog_eq : Real.log (1 + theta * u / (mu * c)) = Real.log (a + u) - Real.log a := by
    have harg : 1 + theta * u / (mu * c) = (a + u) / a := by
      simp only [a]; field_simp [(mul_pos hmu hc).ne', hθ.ne']
    rw [harg, Real.log_div hau.ne' ha.ne']
  have h1 := Real.digamma_le_log_le ha
  have h2 := Real.digamma_le_log_le hau
  have hd_a := Real.digamma_apply_add_one (x := a)
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hd_au := Real.digamma_apply_add_one (x := a + u)
    (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hinv_le : 1 / (a + u) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
  have hdiff_abs : |(Real.digamma (a + u) - Real.digamma a) -
      (Real.log (a + u) - Real.log a)| ≤ 1 / a :=
    abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  rw [digammaWaitFn_apply, hlog_eq, ← sub_div, abs_div, abs_of_pos hθ]
  calc |(Real.digamma (a + u) - Real.digamma a) - (Real.log (a + u) - Real.log a)| / theta
      ≤ (1 / a) / theta := div_le_div_of_nonneg_right hdiff_abs hθ.le
    _ = 1 / (mu * c) := by simp only [a]; field_simp [(mul_pos hmu hc).ne', hθ.ne']

/-- Trajectory specialization of `abs_digammaWaitFn_sub_log_le` along `fluidQueueLength`:
`|digammaWaitApprox q₀ lam mu theta c t - log(...) / theta| ≤ 1 / (mu * c)`. -/
theorem abs_digammaWaitApprox_sub_log_le {mu theta c : ℝ} (q₀ lam : ℝ) (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) (t : ℝ) :
    |digammaWaitApprox q₀ lam mu theta c t -
        Real.log (1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c)) /
          theta| ≤ 1 / (mu * c) :=
  abs_digammaWaitFn_sub_log_le hmu hθ hc (fluidQueueLength q₀ lam mu theta c t)

end LinearNoiseAndDigammaApprox

/-! ### 4. Exact `Var[O(t)]` overlap variance decomposition (`mainArxiv0809.tex:690-706`) -/

section OverlapVarianceDecomposition

private noncomputable def truncIocKernel (m : ℕ) :
    ProbabilityTheory.Kernel (Measure ℝ≥0 × ℝ≥0 × ℝ≥0) ℝ≥0 where
  toFun p :=
    if p.1 (Iic (m : ℝ≥0)) < ∞ then p.1.restrict (Iic (m : ℝ≥0)) else 0
  measurable' := by
    have hset : MeasurableSet {p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0 | p.1 (Iic (m : ℝ≥0)) < ∞} :=
      measurableSet_lt ((Measure.measurable_coe measurableSet_Iic).comp measurable_fst)
        measurable_const
    have hrest : Measurable fun p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ p.1.restrict (Iic (m : ℝ≥0)) :=
      (Measure.measurable_of_measurable_coe (fun ν : Measure ℝ≥0 ↦ ν.restrict (Iic (m : ℝ≥0)))
        fun s hs ↦ by
          have heq : (fun ν : Measure ℝ≥0 ↦ (ν.restrict (Iic (m : ℝ≥0))) s) =
              fun ν : Measure ℝ≥0 ↦ ν (s ∩ Iic (m : ℝ≥0)) :=
            funext fun ν ↦ Measure.restrict_apply hs
          rw [heq]; exact Measure.measurable_coe (hs.inter measurableSet_Iic)).comp measurable_fst
    exact Measurable.ite hset hrest measurable_const

private lemma isFiniteMeasure_truncIocKernel (m : ℕ) (p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0) :
    IsFiniteMeasure (truncIocKernel m p) := by
  refine ⟨?_⟩
  change (if p.1 (Iic (m : ℝ≥0)) < ∞ then p.1.restrict (Iic (m : ℝ≥0)) else 0) univ < ∞
  split_ifs with h
  · simpa [Measure.restrict_apply_univ] using h
  · simp

private noncomputable def truncIocReal (m : ℕ) (p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ :=
  (truncIocKernel m p).real (Ioc p.2.1 p.2.2)

private noncomputable def cleanMeasureRealIoc (p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0) : ℝ :=
  truncIocReal ⌈p.2.2⌉₊ p

private lemma measurable_truncIocReal (m : ℕ) : Measurable (truncIocReal m) := by
  let S : Set ((Measure ℝ≥0 × ℝ≥0 × ℝ≥0) × ℝ≥0) := {q | q.1.2.1 < q.2 ∧ q.2 ≤ q.1.2.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_snd)
      |>.inter (measurableSet_le measurable_snd
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hpre (p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0) : Prod.mk p ⁻¹' S = Ioc p.2.1 p.2.2 := by
    ext x; simp [S]
  have hker := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := truncIocKernel m) hS (isFiniteMeasure_truncIocKernel m)
  exact ENNReal.measurable_toReal.comp (by simpa only [hpre] using hker)

private lemma measurable_cleanMeasureRealIoc : Measurable cleanMeasureRealIoc := by
  intro s hs
  have hceil : Measurable (fun p : Measure ℝ≥0 × ℝ≥0 × ℝ≥0 ↦ ⌈p.2.2⌉₊) :=
    (Nat.measurable_ceil (R := ℝ≥0)).comp (measurable_snd.comp measurable_snd)
  have heq : cleanMeasureRealIoc ⁻¹' s =
      ⋃ m : ℕ, {p | ⌈p.2.2⌉₊ = m} ∩ truncIocReal m ⁻¹' s := by
    ext p; simp [cleanMeasureRealIoc]
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    (hceil (measurableSet_singleton m)).inter (measurable_truncIocReal m hs)

private lemma cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure {ν : Measure ℝ≥0}
    [IsLocallyFiniteMeasure ν] (a b : ℝ≥0) : cleanMeasureRealIoc (ν, a, b) = ν.real (Ioc a b) := by
  have hfin : ν (Iic (⌈b⌉₊ : ℝ≥0)) < ∞ := measure_Iic_lt_top
  have hsub : Ioc a b ⊆ Iic (⌈b⌉₊ : ℝ≥0) :=
    Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (Nat.le_ceil b))
  change ((if ν (Iic (⌈b⌉₊ : ℝ≥0)) < ∞ then ν.restrict (Iic (⌈b⌉₊ : ℝ≥0))
    else 0) (Ioc a b)).toReal = (ν (Ioc a b)).toReal
  rw [ite_eq_left_iff.mpr fun h ↦ (h hfin).elim, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr hsub]

private lemma poisson_unit_Ioc_moments {PN : Measure (Measure ℝ≥0)}
    (hPN : TauCeti.Probability.IsPoissonRandomMeasure PN
      (id : Measure ℝ≥0 → Measure ℝ≥0) ((1 : ℝ≥0∞) • TauCeti.nnvolume)) (a b : ℝ≥0) :
    let X : Measure ℝ≥0 → ℝ := fun ν ↦ ν.real (Ioc a b)
    HasLaw X ((poissonMeasure (b - a)).map (Nat.cast : ℕ → ℝ)) PN ∧ MemLp X 2 PN ∧
      (∫ ν, X ν ∂PN = ((b - a : ℝ≥0) : ℝ)) ∧
      (∫ ν, X ν ^ 2 ∂PN = ((b - a : ℝ≥0) : ℝ) ^ 2 + ((b - a : ℝ≥0) : ℝ)) ∧
      (Var[X; PN] = ((b - a : ℝ≥0) : ℝ)) := by
  intro X
  have := hPN.isProbabilityMeasure
  have : IsLocallyFiniteMeasure ((1 : ℝ≥0∞) • TauCeti.nnvolume) := by rw [one_smul]; infer_instance
  have hcount : HasLaw (fun ν : Measure ℝ≥0 ↦ ⌊(ν (Ioc a b)).toNNReal⌋₊)
      (poissonMeasure (b - a)) PN := by simpa using hPN.hasLaw_nat_count_Ioc_smul_nnvolume a b
  have hlaw : HasLaw X ((poissonMeasure (b - a)).map (Nat.cast : ℕ → ℝ)) PN := by
    refine ((hasLaw_map (P := poissonMeasure (b - a)) (X := (Nat.cast : ℕ → ℝ))
      (measurable_of_countable _).aemeasurable).fun_comp hcount).congr ?_
    filter_upwards [hPN.ae_exists_eq_natCast (A := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top]
      with ν ⟨k, hk⟩
    have hk' : ν (Ioc a b) = k := hk
    simp [X, measureReal_def, hk']
  have hm : MemLp X 2 PN :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hlaw.aemeasurable).mp
      (hlaw.map_eq ▸ TauCeti.Probability.memLp_id_map_cast_poissonMeasure (b - a) 2)
  exact ⟨hlaw, hm, TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw,
    (hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)).trans
      (TauCeti.Probability.integral_sq_map_cast_poissonMeasure (b - a)),
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw⟩

private lemma slice_Ioc_moments {PN : Measure (Measure ℝ≥0)}
    (hPN : TauCeti.Probability.IsPoissonRandomMeasure PN
      (id : Measure ℝ≥0 → Measure ℝ≥0) ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hPN_lf : ∀ᵐ ν ∂PN, IsLocallyFiniteMeasure ν) {α : Type*} [MeasurableSpace α]
    (a b : α → ℝ≥0) (ha : Measurable a) (hb : Measurable b) (u : α) :
    let F : α × Measure ℝ≥0 → ℝ := fun z ↦ cleanMeasureRealIoc (z.2, a z.1, b z.1)
    let Ku : Measure (α × Measure ℝ≥0) := PN.map (Prod.mk u)
    MemLp F 2 Ku ∧ (∫ z, F z ∂Ku = ((b u - a u : ℝ≥0) : ℝ)) ∧
      (∫ z, ‖F z‖ ^ 2 ∂Ku = ((b u - a u : ℝ≥0) : ℝ) ^ 2 + ((b u - a u : ℝ≥0) : ℝ)) ∧
      (Var[F; Ku] = ((b u - a u : ℝ≥0) : ℝ)) := by
  intro F Ku
  have hF_meas : Measurable F := measurable_cleanMeasureRealIoc.comp
    (measurable_snd.prodMk ((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)))
  have hmoms := poisson_unit_Ioc_moments hPN (a u) (b u)
  have hae : (F ∘ Prod.mk u) =ᵐ[PN] fun ν ↦ ν.real (Ioc (a u) (b u)) :=
    hPN_lf.mono fun ν _ ↦ cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure (a u) (b u)
  refine ⟨(memLp_map_measure_iff hF_meas.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr (hmoms.2.1.ae_eq hae.symm), ?_, ?_, ?_⟩
  · rw [integral_map measurable_prodMk_left.aemeasurable hF_meas.aestronglyMeasurable]
    exact (integral_congr_ae hae).trans hmoms.2.2.1
  · simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_map measurable_prodMk_left.aemeasurable
      (hF_meas.pow_const 2).aestronglyMeasurable]
    exact (integral_congr_ae (hae.mono fun _ hν ↦ congrArg (· ^ 2) hν)).trans hmoms.2.2.2.1
  · rw [variance_map hF_meas.aemeasurable measurable_prodMk_left.aemeasurable,
      variance_congr hae, hmoms.2.2.2.2]

private lemma overlap_moments_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0} {S Q : Ω → ℝ} {W : Ω → ℝ≥0}
    {mu : ℝ} (lam : ℝ≥0) (hmu : 0 < mu)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hS : HasLaw S (expMeasure mu) P) (hW : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) (hQ : MemLp Q 2 P)
    (hN_indep : IndepFun N (fun ω ↦ (S ω, W ω, Q ω)) P)
    (hS_indep : IndepFun S (fun ω ↦ (W ω, Q ω)) P) :
    let A_serv : Ω → ℝ := fun ω ↦ (N ω).real (Ioc 0 (lam * (S ω).toNNReal))
    let A_wait : Ω → ℝ := fun ω ↦
      (N ω).real (Ioc (lam * (S ω).toNNReal) (lam * ((S ω).toNNReal + W ω)))
    let O : Ω → ℝ := fun ω ↦ (N ω).real (Ioc 0 (lam * ((S ω).toNNReal + W ω))) + Q ω
    MemLp O 2 P ∧ cov[A_serv, fun ω ↦ A_wait ω + Q ω; P] = 0 ∧
      Var[O; P] = Var[A_serv; P] + Var[fun ω ↦ A_wait ω + Q ω; P] ∧
      (∫ ω, O ω ∂P = (lam : ℝ) / mu + (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) + ∫ ω, Q ω ∂P) ∧
      (Var[O; P] = (lam : ℝ) / mu + (lam : ℝ) ^ 2 / mu ^ 2 + (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) +
        (lam : ℝ) ^ 2 * Var[fun ω ↦ (W ω : ℝ); P] + Var[Q; P] +
        2 * (lam : ℝ) * cov[fun ω ↦ (W ω : ℝ), Q; P]) := by
  intro A_serv A_wait O
  let PN : Measure (Measure ℝ≥0) := P.map N
  have _ : IsProbabilityMeasure PN :=
    (Measure.isProbabilityMeasure_map_iff hN.measurable.aemeasurable).mpr inferInstance
  have hPN : TauCeti.Probability.IsPoissonRandomMeasure PN
      (id : Measure ℝ≥0 → Measure ℝ≥0) ((1 : ℝ≥0∞) • TauCeti.nnvolume) :=
    hN.of_identDistrib measurable_id
      ⟨hN.measurable.aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  have hW_ae : AEMeasurable W P := by
    rw [show W = fun ω ↦ Real.toNNReal (W ω : ℝ) by ext ω; simp]
    exact measurable_real_toNNReal.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable
  let U : Ω → ℝ≥0 × ℝ≥0 × ℝ := fun ω ↦ ((S ω).toNNReal, W ω, Q ω)
  have hU_ae : AEMeasurable U P :=
    (measurable_real_toNNReal.comp_aemeasurable hS.aemeasurable).prodMk
      (hW_ae.prodMk hQ.aestronglyMeasurable.aemeasurable)
  let PU : Measure (ℝ≥0 × ℝ≥0 × ℝ) := P.map U
  have _ : IsProbabilityMeasure PU := (Measure.isProbabilityMeasure_map_iff hU_ae).mpr inferInstance
  let Ψ : Ω → (ℝ≥0 × ℝ≥0 × ℝ) × Measure ℝ≥0 := fun ω ↦ (U ω, N ω)
  have hΨ_ae : AEMeasurable Ψ P := hU_ae.prodMk hN.measurable.aemeasurable
  have hΨ_map : P.map Ψ = PU.prod PN := by
    have hg : Measurable fun z : ℝ × ℝ≥0 × ℝ ↦ (z.1.toNNReal, z.2.1, z.2.2) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    exact (indepFun_iff_map_prod_eq_prod_map_map hU_ae hN.measurable.aemeasurable).mp
      (hN_indep.comp measurable_id hg).symm
  let K : (ℝ≥0 × ℝ≥0 × ℝ) → Measure ((ℝ≥0 × ℝ≥0 × ℝ) × Measure ℝ≥0) := fun u ↦ PN.map (Prod.mk u)
  have hK_meas : Measurable K := Measurable.map_prodMk_left
  have hK_prob : ∀ᵐ u ∂PU, IsProbabilityMeasure (K u) := Eventually.of_forall fun _ ↦ inferInstance
  have hbind : PU.bind K = PU.prod PN := (Measure.prod_eq_of_sfinite PU PN).symm
  have _ : IsProbabilityMeasure (PU.bind K) := hbind.symm ▸ inferInstance
  let F_serv : ((ℝ≥0 × ℝ≥0 × ℝ) × Measure ℝ≥0) → ℝ :=
    fun z ↦ cleanMeasureRealIoc (z.2, 0, lam * z.1.1)
  let F_wait : ((ℝ≥0 × ℝ≥0 × ℝ) × Measure ℝ≥0) → ℝ :=
    fun z ↦ cleanMeasureRealIoc (z.2, lam * z.1.1, lam * (z.1.1 + z.1.2.1))
  let F_wq : ((ℝ≥0 × ℝ≥0 × ℝ) × Measure ℝ≥0) → ℝ := fun z ↦ F_wait z + z.1.2.2
  have hF_serv_meas : Measurable F_serv := measurable_cleanMeasureRealIoc.comp
    (measurable_snd.prodMk (measurable_const.prodMk
      (measurable_const.mul (measurable_fst.comp measurable_fst))))
  have hF_wait_meas : Measurable F_wait := measurable_cleanMeasureRealIoc.comp
    (measurable_snd.prodMk ((measurable_const.mul (measurable_fst.comp measurable_fst)).prodMk
      (measurable_const.mul ((measurable_fst.comp measurable_fst).add
        (measurable_fst.comp (measurable_snd.comp measurable_fst))))))
  have hF_wq_meas : Measurable F_wq :=
    hF_wait_meas.add (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hN_lf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) :=
    (show TauCeti.Probability.IsPoissonRandomMeasure P N TauCeti.nnvolume by
      simpa using hN).ae_isLocallyFiniteMeasure
  have hPN_lf : ∀ᵐ ν ∂PN, IsLocallyFiniteMeasure ν :=
    (show TauCeti.Probability.IsPoissonRandomMeasure PN (id : Measure ℝ≥0 → Measure ℝ≥0)
      TauCeti.nnvolume by simpa using hPN).ae_isLocallyFiniteMeasure
  have hA_serv_ae : A_serv =ᵐ[P] (F_serv ∘ Ψ) := hN_lf.mono fun ω _ ↦
    (cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure (ν := N ω) 0 (lam * (S ω).toNNReal)).symm
  have hA_wait_ae : A_wait =ᵐ[P] (F_wait ∘ Ψ) := hN_lf.mono fun ω _ ↦
    (cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure (ν := N ω)
      (lam * (S ω).toNNReal) (lam * ((S ω).toNNReal + W ω))).symm
  have hS_nnreal_ae : (fun ω ↦ ((S ω).toNNReal : ℝ)) =ᵐ[P] S :=
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hS).mono fun ω hω ↦
      Real.coe_toNNReal (S ω) hω.le
  have hS_nnreal_memLp : MemLp (fun ω ↦ ((S ω).toNNReal : ℝ)) 2 P :=
    ((memLp_map_measure_iff measurable_id.aestronglyMeasurable hS.aemeasurable).mp
      (hS.map_eq ▸ TauCeti.Probability.memLp_id_expMeasure hmu)).ae_eq hS_nnreal_ae.symm
  have hU1_memLp : MemLp (fun u : ℝ≥0 × ℝ≥0 × ℝ ↦ (u.1 : ℝ)) 2 PU :=
    (memLp_map_measure_iff (by fun_prop) hU_ae).mpr hS_nnreal_memLp
  have hU2_memLp : MemLp (fun u : ℝ≥0 × ℝ≥0 × ℝ ↦ (u.2.1 : ℝ)) 2 PU :=
    (memLp_map_measure_iff (by fun_prop) hU_ae).mpr hW
  have hU3_memLp : MemLp (fun u : ℝ≥0 × ℝ≥0 × ℝ ↦ u.2.2) 2 PU :=
    (memLp_map_measure_iff (by fun_prop) hU_ae).mpr hQ
  have hslice_serv (u : ℝ≥0 × ℝ≥0 × ℝ) : MemLp F_serv 2 (K u) ∧
      (∫ z, F_serv z ∂K u = (lam : ℝ) * (u.1 : ℝ)) ∧
      (∫ z, ‖F_serv z‖ ^ 2 ∂K u = ((lam : ℝ) * (u.1 : ℝ)) ^ 2 + (lam : ℝ) * (u.1 : ℝ)) ∧
      (Var[F_serv; K u] = (lam : ℝ) * (u.1 : ℝ)) := by
    have hs := slice_Ioc_moments hPN hPN_lf (fun _ : ℝ≥0 × ℝ≥0 × ℝ ↦ (0 : ℝ≥0))
      (fun v ↦ lam * v.1) measurable_const (measurable_const.mul measurable_fst) u
    have hd : ((lam * u.1 - 0 : ℝ≥0) : ℝ) = (lam : ℝ) * (u.1 : ℝ) := by
      rw [tsub_zero, NNReal.coe_mul]
    exact ⟨hs.1, hs.2.1.trans hd, by rw [hs.2.2.1, hd], hs.2.2.2.trans hd⟩
  have hslice_wait (u : ℝ≥0 × ℝ≥0 × ℝ) : MemLp F_wait 2 (K u) ∧
      (∫ z, F_wait z ∂K u = (lam : ℝ) * (u.2.1 : ℝ)) ∧
      (∫ z, ‖F_wait z‖ ^ 2 ∂K u = ((lam : ℝ) * (u.2.1 : ℝ)) ^ 2 + (lam : ℝ) * (u.2.1 : ℝ)) ∧
      (Var[F_wait; K u] = (lam : ℝ) * (u.2.1 : ℝ)) := by
    have hs := slice_Ioc_moments hPN hPN_lf (fun v : ℝ≥0 × ℝ≥0 × ℝ ↦ lam * v.1)
      (fun v ↦ lam * (v.1 + v.2.1)) (measurable_const.mul measurable_fst)
      (measurable_const.mul (measurable_fst.add (measurable_fst.comp measurable_snd))) u
    have hd : ((lam * (u.1 + u.2.1) - lam * u.1 : ℝ≥0) : ℝ) = (lam : ℝ) * (u.2.1 : ℝ) := by
      rw [mul_add, add_tsub_cancel_left, NNReal.coe_mul]
    exact ⟨hs.1, hs.2.1.trans hd, by rw [hs.2.2.1, hd], hs.2.2.2.trans hd⟩
  have hF_serv_memLp : MemLp F_serv 2 (PU.bind K) :=
    (Measure.memLp_two_bind_iff hK_meas hF_serv_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun u ↦ (hslice_serv u).1, by
        simp_rw [fun u ↦ (hslice_serv u).2.2.1]
        exact ((hU1_memLp.const_mul (lam : ℝ)).integrable_sq).add
          ((hU1_memLp.const_mul (lam : ℝ)).integrable one_le_two)⟩
  have hF_wait_memLp : MemLp F_wait 2 (PU.bind K) :=
    (Measure.memLp_two_bind_iff hK_meas hF_wait_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun u ↦ (hslice_wait u).1, by
        simp_rw [fun u ↦ (hslice_wait u).2.2.1]
        exact ((hU2_memLp.const_mul (lam : ℝ)).integrable_sq).add
          ((hU2_memLp.const_mul (lam : ℝ)).integrable one_le_two)⟩
  have hF_wq_memLp : MemLp F_wq 2 (PU.bind K) := hF_wait_memLp.add (by
    rw [hbind]
    have hfst_map : (PU.prod PN).map Prod.fst = PU := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).mp
      (hfst_map.symm ▸ hU3_memLp))
  have hA_serv_memLp : MemLp A_serv 2 P :=
    ((memLp_map_measure_iff hF_serv_meas.aestronglyMeasurable hΨ_ae).mp
      (hΨ_map.symm ▸ hbind ▸ hF_serv_memLp)).ae_eq hA_serv_ae.symm
  have hA_wait_memLp : MemLp A_wait 2 P :=
    ((memLp_map_measure_iff hF_wait_meas.aestronglyMeasurable hΨ_ae).mp
      (hΨ_map.symm ▸ hbind ▸ hF_wait_memLp)).ae_eq hA_wait_ae.symm
  have hO_ae : O =ᵐ[P] fun ω ↦ A_serv ω + (A_wait ω + Q ω) := by
    filter_upwards [hN_lf] with ω _
    have hunion : Ioc (0 : ℝ≥0) (lam * (S ω).toNNReal) ∪
        Ioc (lam * (S ω).toNNReal) (lam * ((S ω).toNNReal + W ω)) =
        Ioc 0 (lam * ((S ω).toNNReal + W ω)) :=
      Ioc_union_Ioc_eq_Ioc bot_le (mul_le_mul_of_nonneg_left le_self_add bot_le)
    have hsplit : (N ω).real (Ioc 0 (lam * ((S ω).toNNReal + W ω))) = A_serv ω + A_wait ω := by
      rw [← hunion, measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
    simp only [O]; linarith
  have hO_memLp : MemLp O 2 P := (hA_serv_memLp.add (hA_wait_memLp.add hQ)).ae_eq hO_ae.symm
  have hmean_wq (u : ℝ≥0 × ℝ≥0 × ℝ) : ∫ z, F_wq z ∂K u = (lam : ℝ) * (u.2.1 : ℝ) + u.2.2 := by
    rw [integral_map measurable_prodMk_left.aemeasurable hF_wq_meas.aestronglyMeasurable]
    have hfw_pn : Integrable (fun ν ↦ F_wait (u, ν)) PN :=
      (integrable_map_measure hF_wait_meas.aestronglyMeasurable
        measurable_prodMk_left.aemeasurable).mp ((hslice_wait u).1.integrable one_le_two)
    change ∫ ν, (F_wait (u, ν) + u.2.2) ∂PN = (lam : ℝ) * (u.2.1 : ℝ) + u.2.2
    rw [integral_add hfw_pn (integrable_const u.2.2),
      ← integral_map measurable_prodMk_left.aemeasurable hF_wait_meas.aestronglyMeasurable,
      (hslice_wait u).2.1, integral_const]; simp
  have hvar_wq_slice (u : ℝ≥0 × ℝ≥0 × ℝ) : Var[F_wq; K u] = (lam : ℝ) * (u.2.1 : ℝ) := by
    rw [variance_map hF_wq_meas.aemeasurable measurable_prodMk_left.aemeasurable]
    change Var[fun ν ↦ (F_wait ∘ Prod.mk u) ν + u.2.2; PN] = (lam : ℝ) * (u.2.1 : ℝ)
    rw [variance_add_const (hF_wait_meas.comp measurable_prodMk_left).aestronglyMeasurable u.2.2,
      ← variance_map hF_wait_meas.aemeasurable measurable_prodMk_left.aemeasurable,
      (hslice_wait u).2.2.2]
  have hcov_zero : cov[A_serv, fun ω ↦ A_wait ω + Q ω; P] = 0 := by
    have hcov_ae : cov[A_serv, fun ω ↦ A_wait ω + Q ω; P] = cov[F_serv ∘ Ψ, F_wq ∘ Ψ; P] :=
      TauCeti.covariance_congr_ae hA_serv_ae
        (hA_wait_ae.mono fun ω hω ↦ by simp [F_wq, Ψ, U, hω])
    rw [hcov_ae, ← covariance_map hF_serv_meas.aestronglyMeasurable
      hF_wq_meas.aestronglyMeasurable hΨ_ae, hΨ_map, ← hbind,
      TauCeti.Probability.covariance_bind hK_meas hK_prob hF_serv_memLp hF_wq_memLp]
    have hslice_cov (u : ℝ≥0 × ℝ≥0 × ℝ) : cov[F_serv, F_wq; K u] = 0 := by
      rw [covariance_map hF_serv_meas.aestronglyMeasurable hF_wq_meas.aestronglyMeasurable
        measurable_prodMk_left.aemeasurable]
      have hae1 : (F_serv ∘ Prod.mk u) =ᵐ[PN] fun ν ↦ ν.real (Ioc 0 (lam * u.1)) :=
        hPN_lf.mono fun ν _ ↦ cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure 0 (lam * u.1)
      have hae2 : (F_wq ∘ Prod.mk u) =ᵐ[PN]
          fun ν ↦ ν.real (Ioc (lam * u.1) (lam * (u.1 + u.2.1))) + u.2.2 :=
        hPN_lf.mono fun ν _ ↦ by
          simp [F_wq, F_wait,
            cleanMeasureRealIoc_eq_of_isLocallyFiniteMeasure (lam * u.1) (lam * (u.1 + u.2.1))]
      rw [TauCeti.covariance_congr_ae hae1 hae2]
      have hm1 := (poisson_unit_Ioc_moments hPN 0 (lam * u.1)).2.1
      have hm2 := (poisson_unit_Ioc_moments hPN (lam * u.1) (lam * (u.1 + u.2.1))).2.1
      rw [covariance_add_const_right (hm2.integrable one_le_two) u.2.2]
      let A_set : Bool → Set ℝ≥0 := fun b ↦
        if b then Ioc 0 (lam * u.1) else Ioc (lam * u.1) (lam * (u.1 + u.2.1))
      have hdisj : Pairwise (Disjoint on A_set) := by
        intro i j hij; cases i <;> cases j
        · exact (hij rfl).elim
        · exact (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm
        · exact Set.Ioc_disjoint_Ioc_of_le le_rfl
        · exact (hij rfl).elim
      have hindep_enn : IndepFun (fun ν : Measure ℝ≥0 ↦ ν (Ioc 0 (lam * u.1)))
          (fun ν : Measure ℝ≥0 ↦ ν (Ioc (lam * u.1) (lam * (u.1 + u.2.1)))) PN :=
        (hPN.iIndepFun_eval (fun b ↦ by cases b <;> exact measurableSet_Ioc) hdisj).indepFun
          (i := true) (j := false) (by decide)
      have hindep_real : IndepFun (fun ν : Measure ℝ≥0 ↦ ν.real (Ioc 0 (lam * u.1)))
          (fun ν : Measure ℝ≥0 ↦ ν.real (Ioc (lam * u.1) (lam * (u.1 + u.2.1)))) PN := by
        simp only [measureReal_def]
        exact hindep_enn.comp ENNReal.measurable_toReal ENNReal.measurable_toReal
      exact hindep_real.covariance_eq_zero hm1 hm2
    simp_rw [hslice_cov, integral_zero, zero_add, fun u ↦ (hslice_serv u).2.1, hmean_wq]
    rw [covariance_map_fun (by fun_prop) (by fun_prop) hU_ae]; simp only [U]
    have hφ₁ : Measurable fun s : ℝ ↦ (lam : ℝ) * (s.toNNReal : ℝ) :=
      measurable_const.mul (measurable_subtype_coe.comp measurable_real_toNNReal)
    have hφ₂ : Measurable fun p : ℝ≥0 × ℝ ↦ (lam : ℝ) * (p.1 : ℝ) + p.2 :=
      (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).add measurable_snd
    exact (hS_indep.comp hφ₁ hφ₂).covariance_eq_zero
      (hS_nnreal_memLp.const_mul (lam : ℝ)) ((hW.const_mul (lam : ℝ)).add hQ)
  have hvar_split : Var[O; P] = Var[A_serv; P] + Var[fun ω ↦ A_wait ω + Q ω; P] := by
    rw [variance_congr hO_ae,
      variance_fun_add (Y := fun ω ↦ A_wait ω + Q ω) hA_serv_memLp (hA_wait_memLp.add hQ),
      hcov_zero]; ring
  have hS_int_eq : ∫ ω, S ω ∂P = mu⁻¹ :=
    (hS.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
      (TauCeti.Probability.integral_id_expMeasure hmu)
  have hS_var_eq : Var[S; P] = (mu ^ 2)⁻¹ := by
    rw [← variance_id_map hS.aemeasurable, hS.map_eq,
      TauCeti.Probability.variance_id_expMeasure hmu]
  have hm_u1 : ∫ u : ℝ≥0 × ℝ≥0 × ℝ, (lam : ℝ) * (u.1 : ℝ) ∂PU = (lam : ℝ) / mu := by
    rw [integral_map hU_ae (by fun_prop)]; simp only [U]
    rw [integral_const_mul, integral_congr_ae hS_nnreal_ae, hS_int_eq, div_eq_mul_inv]
  have hm_u2 : ∫ u : ℝ≥0 × ℝ≥0 × ℝ, (lam : ℝ) * (u.2.1 : ℝ) ∂PU =
      (lam : ℝ) * ∫ ω, (W ω : ℝ) ∂P := by
    rw [integral_map hU_ae (by fun_prop)]; simp [U, integral_const_mul]
  have hO_int : ∫ ω, O ω ∂P = (lam : ℝ) / mu + (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) + ∫ ω, Q ω ∂P := by
    have hA_serv_int : ∫ ω, A_serv ω ∂P = (lam : ℝ) / mu := by
      rw [integral_congr_ae hA_serv_ae]
      change ∫ ω, F_serv (Ψ ω) ∂P = (lam : ℝ) / mu
      rw [← integral_map hΨ_ae hF_serv_meas.aestronglyMeasurable, hΨ_map, ← hbind,
        Measure.integral_bind hK_meas.aemeasurable (hF_serv_memLp.integrable one_le_two)]
      simp_rw [fun u ↦ (hslice_serv u).2.1]; exact hm_u1
    have hA_wait_int : ∫ ω, A_wait ω ∂P = (lam : ℝ) * ∫ ω, (W ω : ℝ) ∂P := by
      rw [integral_congr_ae hA_wait_ae]
      change ∫ ω, F_wait (Ψ ω) ∂P = (lam : ℝ) * ∫ ω, (W ω : ℝ) ∂P
      rw [← integral_map hΨ_ae hF_wait_meas.aestronglyMeasurable, hΨ_map, ← hbind,
        Measure.integral_bind hK_meas.aemeasurable (hF_wait_memLp.integrable one_le_two)]
      simp_rw [fun u ↦ (hslice_wait u).2.1]; exact hm_u2
    rw [integral_congr_ae hO_ae,
      integral_add (g := fun ω ↦ A_wait ω + Q ω) (hA_serv_memLp.integrable one_le_two)
        ((hA_wait_memLp.add hQ).integrable one_le_two),
      integral_add (hA_wait_memLp.integrable one_le_two) (hQ.integrable one_le_two),
      hA_serv_int, hA_wait_int, add_assoc]
  have hA_serv_var : Var[A_serv; P] = (lam : ℝ) / mu + (lam : ℝ) ^ 2 / mu ^ 2 := by
    rw [variance_congr hA_serv_ae, ← variance_map hF_serv_meas.aemeasurable hΨ_ae, hΨ_map,
      ← hbind, TauCeti.Probability.variance_bind hK_meas hK_prob hF_serv_memLp]
    simp_rw [fun u ↦ (hslice_serv u).2.2.2, fun u ↦ (hslice_serv u).2.1]
    rw [hm_u1, variance_map (by fun_prop) hU_ae]
    change (lam : ℝ) / mu + Var[fun ω ↦ (lam : ℝ) * ((S ω).toNNReal : ℝ); P] = _
    rw [variance_const_mul, variance_congr hS_nnreal_ae, hS_var_eq]; ring
  have hA_wq_var : Var[fun ω ↦ A_wait ω + Q ω; P] = (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) +
      (lam : ℝ) ^ 2 * Var[fun ω ↦ (W ω : ℝ); P] + Var[Q; P] +
      2 * (lam : ℝ) * cov[fun ω ↦ (W ω : ℝ), Q; P] := by
    have hwq_ae : (fun ω ↦ A_wait ω + Q ω) =ᵐ[P] (F_wq ∘ Ψ) :=
      hA_wait_ae.mono fun ω hω ↦ by simp [F_wq, Ψ, U, hω]
    rw [variance_congr hwq_ae, ← variance_map hF_wq_meas.aemeasurable hΨ_ae, hΨ_map, ← hbind,
      TauCeti.Probability.variance_bind hK_meas hK_prob hF_wq_memLp]
    simp_rw [hvar_wq_slice, hmean_wq]
    rw [hm_u2, variance_map (by fun_prop) hU_ae]
    change (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) + Var[fun ω ↦ (lam : ℝ) * (W ω : ℝ) + Q ω; P] = _
    rw [variance_fun_add (hW.const_mul (lam : ℝ)) hQ, variance_const_mul, covariance_const_mul_left]
    ring
  exact ⟨hO_memLp, hcov_zero, hvar_split, hO_int, by rw [hvar_split, hA_serv_var, hA_wq_var]; ring⟩

/-- Uncorrelatedness of arrivals during service `(N ω).real (Ioc 0 (lam * (S ω).toNNReal))` and
post-service arrivals plus queue length `(N ω).real (Ioc (lam * (S ω).toNNReal)
(lam * ((S ω).toNNReal + W ω))) + Q ω`, together with the resulting additive variance split. -/
theorem covariance_servArrivals_waitArrivals_add_queue_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0} {S Q : Ω → ℝ} {W : Ω → ℝ≥0}
    {mu : ℝ} (lam : ℝ≥0) (hmu : 0 < mu)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hS : HasLaw S (expMeasure mu) P) (hW : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) (hQ : MemLp Q 2 P)
    (hN_indep : IndepFun N (fun ω ↦ (S ω, W ω, Q ω)) P)
    (hS_indep : IndepFun S (fun ω ↦ (W ω, Q ω)) P) :
    let A_serv : Ω → ℝ := fun ω ↦ (N ω).real (Ioc 0 (lam * (S ω).toNNReal))
    let A_wait : Ω → ℝ := fun ω ↦
      (N ω).real (Ioc (lam * (S ω).toNNReal) (lam * ((S ω).toNNReal + W ω)))
    let O : Ω → ℝ := fun ω ↦
      (N ω).real (Ioc 0 (lam * ((S ω).toNNReal + W ω))) + Q ω
    cov[A_serv, fun ω ↦ A_wait ω + Q ω; P] = 0 ∧
      Var[O; P] = Var[A_serv; P] + Var[fun ω ↦ A_wait ω + Q ω; P] := by
  have hc := overlap_moments_core lam hmu hN hS hW hQ hN_indep hS_indep
  exact ⟨hc.2.1, hc.2.2.1⟩

/-- Exact expectation `𝔼[O] = lam / mu + lam * 𝔼[W] + 𝔼[Q]` of the virtual overlap count `O`. -/
theorem integral_overlap_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0} {S Q : Ω → ℝ} {W : Ω → ℝ≥0}
    {mu : ℝ} (lam : ℝ≥0) (hmu : 0 < mu)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hS : HasLaw S (expMeasure mu) P) (hW : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) (hQ : MemLp Q 2 P)
    (hN_indep : IndepFun N (fun ω ↦ (S ω, W ω, Q ω)) P)
    (hS_indep : IndepFun S (fun ω ↦ (W ω, Q ω)) P) :
    ∫ ω, ((N ω).real (Ioc 0 (lam * ((S ω).toNNReal + W ω))) + Q ω) ∂P =
      (lam : ℝ) / mu + (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) + ∫ ω, Q ω ∂P :=
  (overlap_moments_core lam hmu hN hS hW hQ hN_indep hS_indep).2.2.2.1

/-- Exact six-term decomposition of `Var[O]` (`MemLp O 2 P` and `Var[O; P] = lam / mu +
lam^2 / mu^2 + lam * 𝔼[W] + lam^2 * Var[W] + Var[Q] + 2 * lam * cov[W, Q]`) for any arrival
Poisson random measure `N` independent of `(S, W, Q)` with `S ~ Exp(mu)` independent of `(W, Q)`. -/
theorem variance_overlap_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0} {S Q : Ω → ℝ} {W : Ω → ℝ≥0}
    {mu : ℝ} (lam : ℝ≥0) (hmu : 0 < mu)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hS : HasLaw S (expMeasure mu) P) (hW : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) (hQ : MemLp Q 2 P)
    (hN_indep : IndepFun N (fun ω ↦ (S ω, W ω, Q ω)) P)
    (hS_indep : IndepFun S (fun ω ↦ (W ω, Q ω)) P) :
    let O : Ω → ℝ := fun ω ↦
      (N ω).real (Ioc 0 (lam * ((S ω).toNNReal + W ω))) + Q ω
    MemLp O 2 P ∧
      Var[O; P] =
        (lam : ℝ) / mu + (lam : ℝ) ^ 2 / mu ^ 2 +
          (lam : ℝ) * (∫ ω, (W ω : ℝ) ∂P) +
          (lam : ℝ) ^ 2 * Var[fun ω ↦ (W ω : ℝ); P] +
          Var[Q; P] + 2 * (lam : ℝ) * cov[fun ω ↦ (W ω : ℝ), Q; P] := by
  have hc := overlap_moments_core lam hmu hN hS hW hQ hN_indep hS_indep
  exact ⟨hc.1, hc.2.2.2.2⟩

end OverlapVarianceDecomposition

end Papers.arxiv_2308_04684
