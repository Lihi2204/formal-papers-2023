module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.Model
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.StrongLaw

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sample-Path Calculus for the Stochastic SIR Model with Media Effects

This module derives the shared stochastic and sample-path differential equations used across
Sections 2.1–2.3 of Li and Xiao (`arXiv:2309.08126v1`):
1. Exact deterministic evolution of the total population `N(t) = S(t) + I(t) + R(t)` via
   cancellation of the stochastic diffusion terms and forward invariance of
   the simplex `Γ` for positive solutions (Corollary 2.2).
2. Application of the one-dimensional `C²` Itô formula on `(0, ∞)` to `ln I(t)`.
3. Strong law of large numbers `lim_{t → ∞} (1 / t) ∫₀ᵗ σ e^{-α I(s)} S(s) dB(s) = 0` `P`-a.s.
   for positive solutions.
4. Exact integrating-factor identity for the recovered compartment `dR(t) = (γ I(t) - μ R(t)) dt`.

## Main declarations

* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_totalPopulation_eq`,
  `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_totalPopulation_le`,
  `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_mem_invariantSimplex_of_ae_pos`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_ito_log_I`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_tendsto_martingale_log_I_zero`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.ae_recovered_ode_eq`.

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`):
  * Equation `\label{thm3.1-N}` and Corollary 2.2: `ae_totalPopulation_eq`, `ae_totalPopulation_le`,
    and `ae_mem_invariantSimplex_of_ae_pos`.
  * Equation `\label{ito-extinction1}` and martingale strong law: `ae_ito_log_I` and
    `ae_tendsto_martingale_log_I_zero`.
  * Linear recovered ODE comparison setup: `ae_recovered_ode_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Interval

namespace Papers.arxiv_2309_08126

section LinearODESolvers

private lemma linear_ode_carrying_solution {a μ : ℝ} (hμ : μ ≠ 0) {y : ℝ → ℝ}
    (hy_cont : Continuous y)
    (hy_int : ∀ t : ℝ, 0 ≤ t → y t = y 0 + ∫ s in (0 : ℝ)..t, (a - μ * y s)) :
    ∀ t : ℝ, 0 ≤ t → y t = a / μ + (y 0 - a / μ) * Real.exp (-μ * t) := by
  let g : ℝ → ℝ :=
    fun t ↦ Real.exp (μ * t) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ)
  have hint_deriv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, (a - μ * y s)) (a - μ * y t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.sub (continuous_const.mul hy_cont)).intervalIntegrable 0 t)
      ((continuous_const.sub (continuous_const.mul hy_cont)).stronglyMeasurableAtFilter _ _)
      (continuous_const.sub (continuous_const.mul hy_cont)).continuousAt
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * t) * μ) t := by
      simpa using (HasDerivAt.const_mul μ (hasDerivAt_id t)).exp
    have hsub : HasDerivAt (fun u ↦ y 0 + (∫ s in (0 : ℝ)..u, (a - μ * y s)) - a / μ)
        (a - μ * y t) t := ((hint_deriv t).const_add (y 0)).sub_const (a / μ)
    have hprod := hexp.mul hsub
    have hval : (Real.exp (μ * t) * μ) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ) +
        Real.exp (μ * t) * (a - μ * y t) = 0 := by
      rw [← hy_int t ht]
      calc
        Real.exp (μ * t) * μ * (y t - a / μ) + Real.exp (μ * t) * (a - μ * y t)
          = Real.exp (μ * t) * (a - μ * (a / μ)) := by ring
        _ = 0 := by rw [mul_div_cancel₀ a hμ, sub_self, mul_zero]
    rwa [hval] at hprod
  intro t ht
  have hint0 : ∫ s in (0 : ℝ)..t, (0 : ℝ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg_deriv x (Set.uIcc_of_le ht ▸ hx).1) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, one_mul, add_zero] at hint0
  have hgt : Real.exp (μ * t) * (y t - a / μ) = y 0 - a / μ := by
    have : Real.exp (μ * t) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ) = y 0 - a / μ := by
      linarith
    rwa [← hy_int t ht] at this
  calc
    y t = a / μ + Real.exp (-μ * t) * (Real.exp (μ * t) * (y t - a / μ)) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -μ * t + μ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]; ring
    _ = a / μ + (y 0 - a / μ) * Real.exp (-μ * t) := by rw [hgt]; ring

private lemma linear_ode_integrating_factor {μ γ : ℝ} {i r : ℝ → ℝ}
    (hi_cont : Continuous i) (hr_cont : Continuous r)
    (hr_int : ∀ t : ℝ, 0 ≤ t → r t = r 0 + ∫ s in (0 : ℝ)..t, (γ * i s - μ * r s)) :
    ∀ t : ℝ, 0 ≤ t →
      Real.exp (μ * t) * r t = r 0 + γ * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * i s := by
  let g : ℝ → ℝ := fun t ↦
    Real.exp (μ * t) * (r 0 + ∫ s in (0 : ℝ)..t, (γ * i s - μ * r s)) -
      γ * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * i s
  have h1_deriv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, (γ * i s - μ * r s)) (γ * i t - μ * r t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right
      (((continuous_const.mul hi_cont).sub (continuous_const.mul hr_cont)).intervalIntegrable 0 t)
      (((continuous_const.mul hi_cont).sub
        (continuous_const.mul hr_cont)).stronglyMeasurableAtFilter _ _)
      ((continuous_const.mul hi_cont).sub (continuous_const.mul hr_cont)).continuousAt
  have h2_deriv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (μ * s) * i s)
        (Real.exp (μ * t) * i t) t := by
    intro t
    have hcont : Continuous (fun s ↦ Real.exp (μ * s) * i s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hi_cont
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * t) * μ) t := by
      simpa using (HasDerivAt.const_mul μ (hasDerivAt_id t)).exp
    have hprod := hexp.mul ((h1_deriv t).const_add (r 0))
    have hsub := hprod.sub ((h2_deriv t).const_mul γ)
    have hval : (Real.exp (μ * t) * μ) * (r 0 + ∫ s in (0 : ℝ)..t, (γ * i s - μ * r s)) +
        Real.exp (μ * t) * (γ * i t - μ * r t) - γ * (Real.exp (μ * t) * i t) = 0 := by
      rw [← hr_int t ht]; ring
    rwa [hval] at hsub
  intro t ht
  have hint0 : ∫ s in (0 : ℝ)..t, (0 : ℝ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg_deriv x (Set.uIcc_of_le ht ▸ hx).1) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, one_mul, add_zero, sub_zero] at hint0
  have : Real.exp (μ * t) * (r 0 + ∫ s in (0 : ℝ)..t, (γ * i s - μ * r s)) -
      γ * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * i s = r 0 := by linarith
  rw [← hr_int t ht] at this
  linarith

private lemma setIntegral_nnvolume_Ioc_eq {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s.toNNReal := by
  rw [← integral_timeMeasure_eq_setIntegral t f, timeMeasure_def, nnvolume_def]

private lemma locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hH_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ H t ω)) :
    LocallyBrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, ?_⟩
  filter_upwards [hH_cont] with ω hc T
  let μT : Measure ℝ≥0 := (volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)
  have hmeas_emb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hfin : IsFiniteMeasure μT := by
    refine ⟨?_⟩
    rw [Measure.comap_apply ((↑) : ℝ≥0 → ℝ) hmeas_emb.injective
      (fun s hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Measure.restrict_apply (hmeas_emb.measurableSet_image.mpr MeasurableSet.univ)]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_right)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable (max C 0) ?_
  have hnull : μT {s : ℝ≥0 | ¬s ≤ T} = 0 := by
    have heq_ioi : {s : ℝ≥0 | ¬s ≤ T} = Set.Ioi T := by ext s; simp
    rw [heq_ioi, Measure.comap_apply ((↑) : ℝ≥0 → ℝ) hmeas_emb.injective
      (fun s hs ↦ hmeas_emb.measurableSet_image.mpr hs) _ measurableSet_Ioi,
      Measure.restrict_apply (hmeas_emb.measurableSet_image.mpr measurableSet_Ioi)]
    have hdisj : Disjoint (((↑) : ℝ≥0 → ℝ) '' Set.Ioi T) (Set.Ioc 0 (T : ℝ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨_, hle⟩
      exact not_lt_of_ge hle hs
    rw [hdisj.inter_eq, measure_empty]
  filter_upwards [ae_iff.mpr hnull] with s hs
  exact (hC s ⟨zero_le (a := s), hs⟩).trans (le_max_left _ _)

private lemma continuous_eq_zero_of_forall_rat_toNNReal {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (hq : ∀ q : ℚ, f (q : ℝ).toNNReal = 0) (t : ℝ≥0) : f t = 0 := by
  have hclosure : t ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal)) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
    refine ⟨(q : ℝ).toNNReal, hball ?_, ⟨q, rfl⟩⟩
    rw [Metric.mem_ball, NNReal.dist_eq]
    have hq0 : 0 ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
    rw [Real.coe_toNNReal q hq0, abs_of_nonneg (sub_nonneg.mpr hq1.le)]
    linarith
  have hclosed : IsClosed {u : ℝ≥0 | f u = 0} := isClosed_eq hf continuous_const
  exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq q) hclosure

private lemma ae_localItoIntegral_eq_of_ae_forall_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H G : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G)
    (heq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, H s ω = G s ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, hW.localItoIntegral H t ω = hW.localItoIntegral G t ω := by
  filter_upwards [heq, hW.ae_continuous_localItoIntegral hcW (hH.sub hG),
    ae_all_iff.mpr fun q : ℚ ↦
      hW.localItoIntegral_eq_zero_on_event_ae hcW (hH.sub hG) (q : ℝ).toNNReal,
    hW.localItoIntegral_sub_indist hcW hH hG]
    with ω hω hc_diff hzero_q hsub t
  have hdiff0 : hW.localItoIntegral (H - G) t ω = 0 :=
    continuous_eq_zero_of_forall_rat_toNNReal hc_diff
      (fun q ↦ hzero_q q fun s _ ↦ sub_eq_zero.mpr (hω s)) t
  have hsub_t := hsub t
  simp only [Pi.sub_apply] at hsub_t
  linarith

private lemma deriv_deriv_log_eq_neg_inv_sq {x : ℝ} (hx : 0 < x) :
    deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
  have hfun : EqOn (deriv Real.log) Inv.inv (Set.Ioi (0 : ℝ)) :=
    fun y _ ↦ Real.deriv_log y
  rw [hfun.deriv isOpen_Ioi hx]
  exact (hasDerivAt_inv hx.ne').deriv

end LinearODESolvers

namespace IsStochasticSIRSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {p : StochasticSIRParams}
  {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → Ω → ℝ}

/-- Exact deterministic evolution of the total population `N(t) = S(t) + I(t) + R(t)`: `N(t) = Λ
/ μ + (S₀ + I₀ + R₀ - Λ / μ) e^{-μ t}` for all `t ≥ 0` `P`-a.s. -/
theorem ae_totalPopulation_eq (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      S t ω + I t ω + R t ω =
        p.Λ / p.μ + (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) := by
  obtain ⟨hinit, hS, hI, hR⟩ := sol
  have hB := hS.isFilteredPreBrownian
  have hcB := hS.ae_continuous_W
  have hN_proc : IsItoProcess ℱ B P (fun t ω ↦ S t ω + I t ω + R t ω)
      (fun t ω ↦ p.Λ - p.μ * (S t ω + I t ω + R t ω)) 0 := by
    have hSI := hS.add hI
    have hSIR := hSI.add hR
    refine ⟨hB, hcB, hSIR.isStronglyPredictable_X, hSIR.ae_continuous_X,
      stronglyMeasurable_const.sub (stronglyMeasurable_const.mul hSIR.isStronglyPredictable_X),
      ?_, (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    · filter_upwards [hSIR.ae_continuous_X] with ω hcN T
      have hcontN : Continuous (fun s ↦ p.Λ - p.μ * (S s ω + I s ω + R s ω)) :=
        continuous_const.sub (continuous_const.mul hcN)
      exact (hcontN.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [hSIR.eq_indist, hB.localItoIntegral_zero_indist hcB] with ω hN0 hloc0 t
      have h1 := hN0 t
      dsimp only [Pi.add_apply] at h1
      have hdrift_eq : (∫ s in Set.Ioc 0 t,
          ((p.Λ - p.β * Real.exp (-p.α * I s ω) * S s ω * I s ω - p.μ * S s ω +
            (p.β * Real.exp (-p.α * I s ω) * S s ω * I s ω - (p.μ + p.γ) * I s ω)) +
            (p.γ * I s ω - p.μ * R s ω)) ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, (p.Λ - p.μ * (S s ω + I s ω + R s ω)) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
      have hdiff_eq : hB.localItoIntegral
          ((fun t' ω' ↦ -p.σ * Real.exp (-p.α * I t' ω') * S t' ω' * I t' ω') +
            (fun t' ω' ↦ p.σ * Real.exp (-p.α * I t' ω') * S t' ω' * I t' ω') + 0) t ω = 0 := by
        have hzero_fn : ((fun t' ω' ↦ -p.σ * Real.exp (-p.α * I t' ω') * S t' ω' * I t' ω') +
            (fun t' ω' ↦ p.σ * Real.exp (-p.α * I t' ω') * S t' ω' * I t' ω') +
            (0 : ℝ≥0 → Ω → ℝ)) = 0 := by
          ext t' ω'; simp
        rw [hzero_fn]; exact hloc0 t
      rw [h1, hdrift_eq, hdiff_eq, hloc0 t]
      dsimp only [Pi.zero_apply]
  filter_upwards [hinit, hN_proc.ae_continuous_X, hN_proc.eq_indist,
    hB.localItoIntegral_zero_indist hcB] with ω ⟨hS0, hI0, hR0⟩ hcN hNeq hloc0 t
  let y : ℝ → ℝ := fun u ↦ S u.toNNReal ω + I u.toNNReal ω + R u.toNNReal ω
  have hy_cont : Continuous y := hcN.comp continuous_real_toNNReal
  have hy0 : y 0 = S₀ + I₀ + R₀ := by simp [y, hS0, hI0, hR0]
  have hy_int : ∀ u : ℝ, 0 ≤ u → y u = y 0 + ∫ s in (0 : ℝ)..u, (p.Λ - p.μ * y s) := by
    intro u hu
    have h1 := hNeq u.toNNReal
    rw [hloc0 u.toNNReal] at h1
    dsimp only [Pi.zero_apply] at h1
    rw [add_zero, setIntegral_nnvolume_Ioc_eq,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg u.toNNReal),
      Real.coe_toNNReal u hu] at h1
    simpa [y, Real.toNNReal_zero] using h1
  have hsol_u := linear_ode_carrying_solution p.hμ.ne' hy_cont hy_int (t : ℝ) t.coe_nonneg
  simpa [y, hy0, Real.toNNReal_coe] using hsol_u

/-- Uniform upper bound `N(t) ≤ max (S₀ + I₀ + R₀) (Λ / μ)` for all `t ≥ 0` `P`-a.s. -/
theorem ae_totalPopulation_le (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      S t ω + I t ω + R t ω ≤ max (S₀ + I₀ + R₀) (p.Λ / p.μ) := by
  filter_upwards [sol.ae_totalPopulation_eq] with ω hN t
  rw [hN t]
  have hexp_nn : 0 ≤ Real.exp (-p.μ * (t : ℝ)) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-p.μ * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [p.hμ, t.coe_nonneg])
  by_cases hle : S₀ + I₀ + R₀ ≤ p.Λ / p.μ
  · have h1 : (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hexp_nn
    linarith [le_max_right (S₀ + I₀ + R₀) (p.Λ / p.μ)]
  · push Not at hle
    have h1 : (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) ≤
        (S₀ + I₀ + R₀ - p.Λ / p.μ) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr hle.le)
    linarith [le_max_left (S₀ + I₀ + R₀) (p.Λ / p.μ)]

/-- Forward invariance of `Γ`: any positive solution starting in `Γ` stays in `Γ` for all `t ≥ 0`
`P`-a.s. (Corollary 2.2). -/
theorem ae_mem_invariantSimplex_of_ae_pos
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (h0 : (S₀, I₀, R₀) ∈ p.invariantSimplex)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ p.invariantSimplex := by
  rw [p.mem_invariantSimplex_iff] at h0
  filter_upwards [hpos, sol.ae_totalPopulation_eq] with ω hposω hN t
  refine ⟨hposω t, ?_⟩
  rw [hN t]
  have hexp_pos : 0 < Real.exp (-p.μ * (t : ℝ)) := Real.exp_pos _
  have hneg : (S₀ + I₀ + R₀ - p.Λ / p.μ) * Real.exp (-p.μ * (t : ℝ)) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr h0.2) hexp_pos
  linarith

/-- **Itô's formula for `ln I(t)`**: for a positive solution,
`ln I(t) = ln I₀ + ∫_{(0, t]} f(S(s), I(s)) ds + ∫_0^t σ e^{-α I(s)} S(s) dB(s)` for all `t ≥ 0`
`P`-a.s. -/
theorem ae_ito_log_I (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (hI_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < I t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (I t ω) = Real.log I₀ +
        (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω)) +
        sol.2.1.isFilteredPreBrownian.localItoIntegral
          (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t ω := by
  obtain ⟨hinit, hS, hI, _⟩ := sol
  have hB := hS.isFilteredPreBrownian
  have hcB := hS.ae_continuous_W
  have hlog_c2 : ContDiffOn ℝ 2 Real.log (Set.Ioi (0 : ℝ)) :=
    (Real.contDiffOn_log (n := 2)).mono fun x hx ↦ ne_of_gt hx
  have hito_log := hI.comp_contDiffOn_indist isOpen_Ioi hlog_c2 hI_pos
  have hσ_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv Real.log (I s ω) *
        (p.σ * Real.exp (-p.α * I s ω) * S s ω * I s ω)) :=
    (hI.comp_contDiffOn isOpen_Ioi hlog_c2 Real.measurable_log
      hI_pos).locallyBrownianIntegrable_diff
  have hσ_target_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ p.σ * Real.exp (-p.α * I s ω) * S s ω) :=
    ((stronglyMeasurable_const.mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul hI.isStronglyPredictable_X))).mul
      hS.isStronglyPredictable_X)
  have hσ_target_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ p.σ * Real.exp (-p.α * I s ω) * S s ω) :=
    locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous hσ_target_pred
      ((hI.ae_continuous_X.and hS.ae_continuous_X).mono fun _ ⟨hcI, hcS⟩ ↦ by fun_prop)
  have hloc_eq := ae_localItoIntegral_eq_of_ae_forall_eq hB hcB hσ_loc hσ_target_loc
    (hI_pos.mono fun ω hIω s ↦ by
      rw [Real.deriv_log (I s ω)]
      field_simp [(hIω s).ne'])
  filter_upwards [hinit, hI_pos, hito_log, hloc_eq] with ω ⟨_, hI0, _⟩ hIposω hlogω hdiffω t
  have hlog_t := hlogω t
  have hdrift_eq :
      (∫ s in Set.Ioc 0 t,
        (deriv Real.log (I s ω) *
            (p.β * Real.exp (-p.α * I s ω) * S s ω * I s ω - (p.μ + p.γ) * I s ω) +
          (1 / 2) * deriv (deriv Real.log) (I s ω) *
            (p.σ * Real.exp (-p.α * I s ω) * S s ω * I s ω) ^ 2) ∂nnvolume) =
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), p.driftLogI (S s.toNNReal ω) (I s.toNNReal ω) := by
    rw [setIntegral_nnvolume_Ioc_eq]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hIs : 0 < I s.toNNReal ω := hIposω s.toNNReal
    have hIne : I s.toNNReal ω ≠ 0 := hIs.ne'
    have hexp :
        Real.exp (-2 * p.α * I s.toNNReal ω) = (Real.exp (-p.α * I s.toNNReal ω)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [Real.deriv_log (I s.toNNReal ω), deriv_deriv_log_eq_neg_inv_sq hIs, p.driftLogI_apply, hexp]
    field_simp
    ring
  rw [hlog_t, hI0, hdrift_eq, hdiffω t]

/-- Strong law of large numbers for the martingale term in `ln I(t)`:
`lim_{t → ∞} (1 / t) ∫_0^t σ e^{-α I(s)} S(s) dB(s) = 0` `P`-a.s. for positive solutions. -/
theorem ae_tendsto_martingale_log_I_zero
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ ↦ (1 / t) * sol.2.1.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t.toNNReal ω)
      atTop (𝓝 0) := by
  have hpop_le := sol.ae_totalPopulation_le
  obtain ⟨_, hS, hI, _⟩ := sol
  have hB := hS.isFilteredPreBrownian
  have hcB := hS.ae_continuous_W
  let Bnd : ℝ := max (max (S₀ + I₀ + R₀) (p.Λ / p.μ)) 0
  have hBnd_nn : 0 ≤ Bnd := le_max_right _ _
  let H_bdd : ℝ≥0 → Ω → ℝ := fun s ω ↦
    p.σ * Real.exp (-p.α * max 0 (min Bnd (I s ω))) * max 0 (min Bnd (S s ω))
  have hclamp_cont : Continuous (fun x : ℝ ↦ max 0 (min Bnd x)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hH_pred : IsStronglyPredictable ℱ H_bdd :=
    (stronglyMeasurable_const.mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul
          (hclamp_cont.comp_stronglyMeasurable hI.isStronglyPredictable_X)))).mul
      (hclamp_cont.comp_stronglyMeasurable hS.isStronglyPredictable_X)
  have hH_le : ∀ s ω, |H_bdd s ω| ≤ p.σ * Bnd := by
    intro s ω
    dsimp [H_bdd]
    have h1 : 0 ≤ max 0 (min Bnd (I s ω)) := le_max_left _ _
    have h2 : 0 ≤ max 0 (min Bnd (S s ω)) := le_max_left _ _
    have h3 : max 0 (min Bnd (S s ω)) ≤ Bnd := max_le hBnd_nn (min_le_left _ _)
    have hexp : Real.exp (-p.α * max 0 (min Bnd (I s ω))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [p.hα, h1])
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg p.hσ.le (Real.exp_pos _).le) h2)]
    calc
      p.σ * Real.exp (-p.α * max 0 (min Bnd (I s ω))) * max 0 (min Bnd (S s ω))
        ≤ p.σ * 1 * max 0 (min Bnd (S s ω)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp p.hσ.le) h2
      _ ≤ p.σ * 1 * Bnd := mul_le_mul_of_nonneg_left h3 (mul_nonneg p.hσ.le zero_le_one)
      _ = p.σ * Bnd := by ring
  have hH_target_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ p.σ * Real.exp (-p.α * I s ω) * S s ω) :=
    ((stronglyMeasurable_const.mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul hI.isStronglyPredictable_X))).mul
      hS.isStronglyPredictable_X)
  have hH_target_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ p.σ * Real.exp (-p.α * I s ω) * S s ω) :=
    locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous hH_target_pred
      ((hI.ae_continuous_X.and hS.ae_continuous_X).mono fun _ ⟨hcI, hcS⟩ ↦ by fun_prop)
  have hH_bdd_loc : LocallyBrownianIntegrable ℱ P H_bdd :=
    locallyBrownianIntegrable_of_isStronglyPredictable_ae_continuous hH_pred
      ((hI.ae_continuous_X.and hS.ae_continuous_X).mono fun _ ⟨hcI, hcS⟩ ↦ by fun_prop)
  have heq_integrand : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (p.σ * Real.exp (-p.α * I s ω) * S s ω) = H_bdd s ω := by
    filter_upwards [hpos, hpop_le] with ω hposω hNω s
    have ⟨hSs, hIs, hRs⟩ := hposω s
    have hNs := hNω s
    have hS_le : S s ω ≤ Bnd := (by linarith : S s ω ≤ max (S₀ + I₀ + R₀) (p.Λ / p.μ)).trans
      (le_max_left _ _)
    have hI_le : I s ω ≤ Bnd := (by linarith : I s ω ≤ max (S₀ + I₀ + R₀) (p.Λ / p.μ)).trans
      (le_max_left _ _)
    dsimp [H_bdd]
    rw [min_eq_right hI_le, max_eq_right hIs.le, min_eq_right hS_le, max_eq_right hSs.le]
  have hslln := hB.ae_tendsto_inv_mul_localItoIntegral_zero_of_bdd hcB hH_pred (p.σ * Bnd) hH_le
  filter_upwards [hslln,
    ae_localItoIntegral_eq_of_ae_forall_eq hB hcB hH_target_loc hH_bdd_loc heq_integrand]
    with ω hlim hloc
  have hfun_eq : (fun t : ℝ ↦ (1 / t) * hB.localItoIntegral
      (fun s ω' ↦ p.σ * Real.exp (-p.α * I s ω') * S s ω') t.toNNReal ω) =
      (fun t : ℝ ↦ hB.localItoIntegral H_bdd t.toNNReal ω / t) := by
    ext t
    rw [hloc t.toNNReal, one_div, inv_mul_eq_div]
  rw [hfun_eq]
  exact hlim

/-- Exact integrating-factor identity for `R(t)`:
`e^{μ t} R(t) = R₀ + γ ∫_{(0, t]} e^{μ s} I(s) ds` for all `t ≥ 0` `P`-a.s. -/
theorem ae_recovered_ode_eq (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.exp (p.μ * (t : ℝ)) * R t ω =
        R₀ + p.γ * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (p.μ * s) * I s.toNNReal ω := by
  obtain ⟨hinit, _, hI, hR⟩ := sol
  have hB := hR.isFilteredPreBrownian
  have hcB := hR.ae_continuous_W
  filter_upwards [hinit, hI.ae_continuous_X, hR.ae_continuous_X, hR.eq_indist,
    hB.localItoIntegral_zero_indist hcB] with ω ⟨_, _, hR0⟩ hcI hcR hReq hloc0 t
  let i : ℝ → ℝ := fun u ↦ I u.toNNReal ω
  let r : ℝ → ℝ := fun u ↦ R u.toNNReal ω
  have hi_cont : Continuous i := hcI.comp continuous_real_toNNReal
  have hr_cont : Continuous r := hcR.comp continuous_real_toNNReal
  have hr0 : r 0 = R₀ := by simp [r, hR0]
  have hr_int : ∀ u : ℝ, 0 ≤ u → r u = r 0 + ∫ s in (0 : ℝ)..u, (p.γ * i s - p.μ * r s) := by
    intro u hu
    have h1 := hReq u.toNNReal
    rw [hloc0 u.toNNReal] at h1
    dsimp only [Pi.zero_apply] at h1
    rw [add_zero, setIntegral_nnvolume_Ioc_eq,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg u.toNNReal),
      Real.coe_toNNReal u hu] at h1
    simpa [i, r, Real.toNNReal_zero] using h1
  have hsol_u := linear_ode_integrating_factor hi_cont hr_cont hr_int (t : ℝ) t.coe_nonneg
  rw [intervalIntegral.integral_of_le t.coe_nonneg] at hsol_u
  simpa [i, r, hr0, Real.toNNReal_coe] using hsol_u

end IsStochasticSIRSolution

end Papers.arxiv_2309_08126

end
