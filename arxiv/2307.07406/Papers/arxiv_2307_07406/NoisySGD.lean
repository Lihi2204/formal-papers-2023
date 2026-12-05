module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.SamplingMoments

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Noisy-SGD` Convergence Under Uplink and Downlink Channel Noise

This module formalizes the `Noisy-SGD` system model and smooth non-convex convergence analysis from
Upadhyay and Hashemi (`arXiv:2307.07406v1`, Section III-A) in a real Hilbert space `H` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.NoisySGDSystem`: stochastic gradient and bidirectional channel-noise
  model (`w_{t+1} = w_t - η • (e_t + gStoch (w_t + ν_t) batch_t)`).
* `Papers.arxiv_2307_07406.NoisySGDSystem.iterate`: `Noisy-SGD` iterate sequence `w_t`.
* `Papers.arxiv_2307_07406.NoisySGDSystem.iterate_memLp_two`,
  `Papers.arxiv_2307_07406.NoisySGDSystem.f_iterate_integrable`: inductive `L²` and objective
  integrability guarantees for all iterates `w_t`.
* `Papers.arxiv_2307_07406.noisySGD_oneStep_bound`: per-step descent inequality.
* `Papers.arxiv_2307_07406.noisySGD_convergence`,
  `Papers.arxiv_2307_07406.noisySGD_convergence_sInf`: non-convex convergence rate for
  `Noisy-SGD` with constant step size `0 < η ≤ L⁻¹` relative to `sys.fStar` and to the canonical
  greatest lower bound `sInf (Set.range sys.f)`.
* `Papers.arxiv_2307_07406.noisySGD_snr_control_rate`,
  `Papers.arxiv_2307_07406.noisySGD_snr_dominant_rate`,
  `Papers.arxiv_2307_07406.noisySGD_snr_isBigO`,
  `Papers.arxiv_2307_07406.noisySGD_snr_noise_ratio_tendsto_zero`: `O(1 / √T)` convergence rate
  and asymptotic noise-suppression guarantees under SNR control.

## Source correspondence

* Section III-A, `\label{eq:noisy-SGD}`: `NoisySGDSystem.iterate`.
* Section III-A, `\label{thm-noisy-SGD}` and `\label{eq: noisy-SGD-smooth}`–
  `\label{eq: noisy-SGD-smooth+expec+nu-final}`: `noisySGD_oneStep_bound`,
  `noisySGD_convergence`, and `noisySGD_convergence_sInf`.
* Section III-A, unlabelled corollary (`root_one_column.tex`, lines 454–456):
  `noisySGD_snr_control_rate`, `noisySGD_snr_dominant_rate`, `noisySGD_snr_isBigO`, and
  `noisySGD_snr_noise_ratio_tendsto_zero`.

## Formalization Notes

None.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

/-- Stochastic gradient system with independent zero-mean downlink channel noise `ν_t` and
uplink channel noise `e_t` for `Noisy-SGD` on a real Hilbert space `H`. -/
structure NoisySGDSystem (Ω Ξ H : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Objective function `f : H → ℝ`. -/
  f : H → ℝ
  /-- Gradient map `∇f : H → H`. -/
  gradF : H → H
  /-- Smoothness constant `L > 0`. -/
  L : ℝ
  hL : 0 < L
  /-- `L`-smoothness of `f` with gradient `gradF`. -/
  hSmooth : TauCeti.HasLipschitzGrad L f gradF
  /-- Global lower bound `f* ≤ f w`. -/
  fStar : ℝ
  hfStar : ∀ w, fStar ≤ f w
  /-- Stochastic gradient oracle `gStoch w ξ`. -/
  gStoch : H → Ξ → H
  hgStoch_meas : StronglyMeasurable (Function.uncurry gStoch)
  /-- Stochastic gradient variance bound parameter `σ ≥ 0`. -/
  σ : ℝ
  hσ : 0 ≤ σ
  /-- Random mini-batch sequence `batch_t`. -/
  batch : ℕ → Ω → Ξ
  hBatch_meas : ∀ t, Measurable (batch t)
  hgStoch_L2 : ∀ t w, MemLp (gStoch w) 2 (μ.map (batch t))
  hgStoch_unbiased : ∀ t w, ∫ ξ, gStoch w ξ ∂(μ.map (batch t)) = gradF w
  hgStoch_var : ∀ t w, ∫ ξ, ‖gStoch w ξ - gradF w‖ ^ 2 ∂(μ.map (batch t)) ≤ σ ^ 2
  /-- Downlink channel noise sequence `ν_t`. -/
  ν : ℕ → Ω → H
  hν_meas : ∀ t, Measurable (ν t)
  hν_L2 : ∀ t, MemLp (ν t) 2 μ
  hν_mean : ∀ t, ∫ ω, ν t ω ∂μ = 0
  /-- Downlink noise variance upper bounds `N_t²`. -/
  N_sq : ℕ → ℝ
  hN_sq : ∀ t, 0 ≤ N_sq t
  hν_var : ∀ t, ∫ ω, ‖ν t ω‖ ^ 2 ∂μ ≤ N_sq t
  /-- Uplink channel noise sequence `e_t`. -/
  e : ℕ → Ω → H
  he_meas : ∀ t, Measurable (e t)
  he_L2 : ∀ t, MemLp (e t) 2 μ
  he_mean : ∀ t, ∫ ω, e t ω ∂μ = 0
  /-- Uplink noise variance upper bounds `U_t²`. -/
  U_sq : ℕ → ℝ
  hU_sq : ∀ t, 0 ≤ U_sq t
  he_var : ∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ U_sq t
  /-- Deterministic initial iterate `w_0`. -/
  w0 : H
  /-- Independence of `e_t` from prior history, `ν_t`, and `batch_t`. -/
  he_indep : ∀ t, IndepFun (e t)
    (fun ω ↦ ((fun s : Fin t ↦ (batch s.1 ω, ν s.1 ω, e s.1 ω)), ν t ω, batch t ω)) μ
  /-- Independence of `batch_t` from prior history and `ν_t`. -/
  hBatch_indep : ∀ t, IndepFun (batch t)
    (fun ω ↦ ((fun s : Fin t ↦ (batch s.1 ω, ν s.1 ω, e s.1 ω)), ν t ω)) μ
  /-- Independence of `ν_t` from prior history. -/
  hν_indep : ∀ t, IndepFun (ν t) (fun ω (s : Fin t) ↦ (batch s.1 ω, ν s.1 ω, e s.1 ω)) μ

namespace NoisySGDSystem

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- History tuple `(batch_s, ν_s, e_s)_{s < t}` up to step `t`. -/
def hist (sys : NoisySGDSystem Ω Ξ H μ) (t : ℕ) (ω : Ω) : Fin t → Ξ × H × H :=
  fun s ↦ (sys.batch s.1 ω, sys.ν s.1 ω, sys.e s.1 ω)

/-- `Noisy-SGD` iterate sequence `w_{t+1} = w_t - η • (e_t + gStoch (w_t + ν_t) batch_t)`. -/
@[expose] noncomputable def iterate (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) : ℕ → Ω → H
  | 0, _ => sys.w0
  | t + 1, ω => sys.iterate η t ω -
      η • (sys.e t ω + sys.gStoch (sys.iterate η t ω + sys.ν t ω) (sys.batch t ω))

/-- Definitional recurrence for `NoisySGDSystem.iterate`. -/
theorem iterate_succ (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) (ω : Ω) :
    sys.iterate η (t + 1) ω = sys.iterate η t ω -
      η • (sys.e t ω + sys.gStoch (sys.iterate η t ω + sys.ν t ω) (sys.batch t ω)) := rfl

/-- Deterministic measurable map realizing `sys.iterate η t` as a function of `sys.hist t`. -/
private noncomputable def iterateMap (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) :
    ∀ t : ℕ, (Fin t → Ξ × H × H) → H
  | 0, _ => sys.w0
  | t + 1, h =>
      let prev := iterateMap sys η t (fun s : Fin t ↦ h s.castSucc)
      let cur := h ⟨t, Nat.lt_succ_self t⟩
      prev - η • (cur.2.2 + sys.gStoch (prev + cur.2.1) cur.1)

private lemma iterate_eq_iterateMap (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) :
    ∀ t, sys.iterate η t = fun ω ↦ iterateMap sys η t (sys.hist t ω)
  | 0 => rfl
  | t + 1 => by
    ext ω
    dsimp only [iterate, iterateMap, hist]
    rw [iterate_eq_iterateMap sys η t]
    rfl

private lemma measurable_iterateMap (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) :
    ∀ t, Measurable (iterateMap sys η t)
  | 0 => measurable_const
  | t + 1 => by
    let idx : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
    have hprev : Measurable (fun h : Fin (t + 1) → Ξ × H × H ↦
        iterateMap sys η t (fun s : Fin t ↦ h s.castSucc)) :=
      (measurable_iterateMap sys η t).comp
        (Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.castSucc s))
    have hcur : Measurable (fun h : Fin (t + 1) → Ξ × H × H ↦ h idx) :=
      measurable_pi_apply idx
    have h1 : Measurable (fun h : Fin (t + 1) → Ξ × H × H ↦ (h idx).1) :=
      measurable_fst.comp hcur
    have h21 : Measurable (fun h : Fin (t + 1) → Ξ × H × H ↦ (h idx).2.1) :=
      (measurable_fst.comp measurable_snd).comp hcur
    have h22 : Measurable (fun h : Fin (t + 1) → Ξ × H × H ↦ (h idx).2.2) :=
      (measurable_snd.comp measurable_snd).comp hcur
    have hg : Measurable (Function.uncurry sys.gStoch) := sys.hgStoch_meas.measurable
    exact hprev.sub ((h22.add (hg.comp ((hprev.add h21).prodMk h1))).const_smul η)

/-- Measurability of `sys.iterate η t` for every `t : ℕ`. -/
theorem iterate_meas (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    Measurable (sys.iterate η t) := by
  have hhist : Measurable (sys.hist t) :=
    Measurable.of_eval fun s ↦
      (sys.hBatch_meas s.1).prodMk ((sys.hν_meas s.1).prodMk (sys.he_meas s.1))
  rw [iterate_eq_iterateMap]
  exact (measurable_iterateMap sys η t).comp hhist

/-- Independence of `ν_t` from `w_t`. -/
theorem indepFun_ν_iterate (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    IndepFun (sys.ν t) (sys.iterate η t) μ := by
  rw [iterate_eq_iterateMap]
  exact (sys.hν_indep t).comp measurable_id (measurable_iterateMap sys η t)

/-- Independence of `batch_t` from `(w_t, ν_t)`. -/
theorem indepFun_batch_iterate_ν (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    IndepFun (sys.batch t) (fun ω ↦ (sys.iterate η t ω, sys.ν t ω)) μ := by
  rw [iterate_eq_iterateMap]
  exact (sys.hBatch_indep t).comp measurable_id
    (((measurable_iterateMap sys η t).comp measurable_fst).prodMk measurable_snd)

/-- Independence of `e_t` from `(w_t, ν_t, batch_t)`. -/
theorem indepFun_e_iterate_ν_batch (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    IndepFun (sys.e t) (fun ω ↦ (sys.iterate η t ω, sys.ν t ω, sys.batch t ω)) μ := by
  rw [iterate_eq_iterateMap]
  exact (sys.he_indep t).comp measurable_id
    (((measurable_iterateMap sys η t).comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd))

/-- Second-moment upper bound for `gStoch y` under `μ.map (batch t)`:
`∫ ξ, ‖gStoch y ξ‖ ^ 2 ∂(μ.map (batch t)) ≤ (2 * σ² + 4 * ‖gradF 0‖²) + 4 * L² * ‖y‖ ^ 2`. -/
private lemma integral_gStoch_norm_sq_le (sys : NoisySGDSystem Ω Ξ H μ) (t : ℕ) (y : H) :
    ∫ ξ, ‖sys.gStoch y ξ‖ ^ 2 ∂(μ.map (sys.batch t)) ≤
      (2 * sys.σ ^ 2 + 4 * ‖sys.gradF 0‖ ^ 2) + 4 * sys.L ^ 2 * ‖y‖ ^ 2 := by
  have hg_L2 := sys.hgStoch_L2 t y
  have hg_sq : Integrable (fun ξ ↦ ‖sys.gStoch y ξ‖ ^ 2) (μ.map (sys.batch t)) :=
    hg_L2.integrable_norm_pow (by norm_num)
  have hdiff_L2 : MemLp (fun ξ ↦ sys.gStoch y ξ - sys.gradF y) 2 (μ.map (sys.batch t)) :=
    hg_L2.sub (memLp_const (sys.gradF y))
  have hdiff_sq : Integrable (fun ξ ↦ ‖sys.gStoch y ξ - sys.gradF y‖ ^ 2)
      (μ.map (sys.batch t)) :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ξ, ‖sys.gStoch y ξ‖ ^ 2 ≤
      2 * ‖sys.gStoch y ξ - sys.gradF y‖ ^ 2 + 2 * ‖sys.gradF y‖ ^ 2 := fun ξ ↦ by
    have h1 : ‖sys.gStoch y ξ‖ ≤ ‖sys.gStoch y ξ - sys.gradF y‖ + ‖sys.gradF y‖ := by
      simpa [sub_add_cancel] using norm_add_le (sys.gStoch y ξ - sys.gradF y) (sys.gradF y)
    nlinarith [sq_nonneg (‖sys.gStoch y ξ - sys.gradF y‖ - ‖sys.gradF y‖),
      norm_nonneg (sys.gStoch y ξ)]
  have hint_rhs : Integrable (fun ξ ↦
      2 * ‖sys.gStoch y ξ - sys.gradF y‖ ^ 2 + 2 * ‖sys.gradF y‖ ^ 2)
      (μ.map (sys.batch t)) :=
    (hdiff_sq.const_mul 2).add (integrable_const _)
  have hint_le : ∫ ξ, ‖sys.gStoch y ξ‖ ^ 2 ∂(μ.map (sys.batch t)) ≤
      2 * sys.σ ^ 2 + 2 * ‖sys.gradF y‖ ^ 2 := by
    calc ∫ ξ, ‖sys.gStoch y ξ‖ ^ 2 ∂(μ.map (sys.batch t))
        ≤ ∫ ξ, (2 * ‖sys.gStoch y ξ - sys.gradF y‖ ^ 2 + 2 * ‖sys.gradF y‖ ^ 2)
            ∂(μ.map (sys.batch t)) :=
          integral_mono hg_sq hint_rhs hpt
      _ = 2 * ∫ ξ, ‖sys.gStoch y ξ - sys.gradF y‖ ^ 2 ∂(μ.map (sys.batch t)) +
            2 * ‖sys.gradF y‖ ^ 2 := by
          rw [integral_add (hdiff_sq.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * sys.σ ^ 2 + 2 * ‖sys.gradF y‖ ^ 2 := by
          linarith [sys.hgStoch_var t y]
  have hgrad_bd : ‖sys.gradF y‖ ^ 2 ≤ 2 * ‖sys.gradF 0‖ ^ 2 + 2 * sys.L ^ 2 * ‖y‖ ^ 2 := by
    have hlip := sys.hSmooth.lipschitz y 0
    rw [sub_zero] at hlip
    have htri : ‖sys.gradF y‖ ≤ ‖sys.gradF 0‖ + sys.L * ‖y‖ := by
      linarith [norm_le_insert' (sys.gradF y) (sys.gradF 0)]
    have hsq : ‖sys.gradF y‖ ^ 2 ≤ (‖sys.gradF 0‖ + sys.L * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖sys.gradF 0‖ - sys.L * ‖y‖)]
  linarith

/-- Inductive `L²(μ)` membership for `sys.iterate η t` for all `t : ℕ`. -/
theorem iterate_memLp_two (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) :
    ∀ t : ℕ, MemLp (sys.iterate η t) 2 μ
  | 0 => memLp_const sys.w0
  | t + 1 => by
    have ht := sys.iterate_memLp_two η t
    have hy_meas : Measurable (fun ω ↦ sys.iterate η t ω + sys.ν t ω) :=
      (sys.iterate_meas η t).add (sys.hν_meas t)
    have hy_L2 : MemLp (fun ω ↦ sys.iterate η t ω + sys.ν t ω) 2 μ := ht.add (sys.hν_L2 t)
    have hXY : IndepFun (fun ω ↦ sys.iterate η t ω + sys.ν t ω) (sys.batch t) μ := by
      have h1 := (sys.indepFun_batch_iterate_ν η t).symm
      exact h1.comp (measurable_fst.add measurable_snd) measurable_id
    have hA : 0 ≤ 2 * sys.σ ^ 2 + 4 * ‖sys.gradF 0‖ ^ 2 := by positivity
    have hB : 0 ≤ 4 * sys.L ^ 2 := by positivity
    have hg_L2 : MemLp (fun ω ↦ sys.gStoch (sys.iterate η t ω + sys.ν t ω) (sys.batch t ω)) 2 μ :=
      memLp_two_comp_indepFun_of_quad hXY hy_meas (sys.hBatch_meas t) sys.hgStoch_meas
        (sys.hgStoch_L2 t) stronglyMeasurable_id hy_L2 hA hB
        (sys.integral_gStoch_norm_sq_le t)
    exact ht.sub (((sys.he_L2 t).add hg_L2).const_smul η)

/-- `L²(μ)` membership of `ω ↦ sys.gradF (sys.iterate η t ω)` for every `t : ℕ`. -/
theorem gradF_iterate_memLp_two (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    MemLp (fun ω ↦ sys.gradF (sys.iterate η t ω)) 2 μ := by
  have hbd : MemLp (fun ω ↦ ‖sys.gradF 0‖ + sys.L * ‖sys.iterate η t ω‖) 2 μ :=
    (memLp_const ‖sys.gradF 0‖).add ((sys.iterate_memLp_two η t).norm.const_mul sys.L)
  refine hbd.mono' (sys.hSmooth.continuous_grad.comp_aestronglyMeasurable
    (sys.iterate_meas η t).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  have hlip := sys.hSmooth.lipschitz (sys.iterate η t ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (sys.gradF (sys.iterate η t ω)) (sys.gradF 0)]

/-- Integrability of `ω ↦ sys.f (sys.iterate η t ω)` for every `t : ℕ`. -/
theorem f_iterate_integrable (sys : NoisySGDSystem Ω Ξ H μ) (η : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ sys.f (sys.iterate η t ω)) μ := by
  have hwt := sys.iterate_memLp_two η t
  have hdom : Integrable (fun ω ↦
      |sys.f 0| + ‖sys.gradF 0‖ * ‖sys.iterate η t ω‖ +
        (sys.L / 2) * ‖sys.iterate η t ω‖ ^ 2) μ :=
    ((integrable_const |sys.f 0|).add
      ((hwt.integrable one_le_two).norm.const_mul ‖sys.gradF 0‖)).add
      ((hwt.integrable_norm_pow (by norm_num)).const_mul (sys.L / 2))
  refine hdom.mono' (sys.hSmooth.continuous.comp_aestronglyMeasurable
    (sys.iterate_meas η t).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  have hsand := abs_sub_le_iff.mp (sys.hSmooth.abs_sub_sub_inner_le 0 (sys.iterate η t ω))
  rw [sub_zero] at hsand
  have hcs : |⟪sys.gradF 0, sys.iterate η t ω⟫| ≤ ‖sys.gradF 0‖ * ‖sys.iterate η t ω‖ :=
    abs_real_inner_le_norm _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hsand.2, le_abs_self (⟪sys.gradF 0, sys.iterate η t ω⟫),
      neg_le_abs (⟪sys.gradF 0, sys.iterate η t ω⟫), le_abs_self (sys.f 0), neg_abs_le (sys.f 0)]
  · linarith [hsand.1, le_abs_self (⟪sys.gradF 0, sys.iterate η t ω⟫), le_abs_self (sys.f 0)]

end NoisySGDSystem

/-- Per-step expected objective progress bound for `Noisy-SGD`: when `0 < η ≤ L⁻¹`,
`∫ ω, f (w_{t+1} ω) ∂μ ≤ ∫ ω, f (w_t ω) ∂μ - (η / 2) * ∫ ω, ‖gradF (w_t ω)‖ ^ 2 ∂μ +
  (η ^ 2 * L / 2) * (σ ^ 2 + U_sq t) + (η * L ^ 2 / 2) * N_sq t`. -/
theorem noisySGD_oneStep_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ sys.L⁻¹) (t : ℕ) :
    ∫ ω, sys.f (sys.iterate η (t + 1) ω) ∂μ ≤
      ∫ ω, sys.f (sys.iterate η t ω) ∂μ -
        (η / 2) * ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ +
        (η ^ 2 * sys.L / 2) * (sys.σ ^ 2 + sys.U_sq t) +
        (η * sys.L ^ 2 / 2) * sys.N_sq t := by
  let w : Ω → H := sys.iterate η t
  let ν : Ω → H := sys.ν t
  let e : Ω → H := sys.e t
  let y : Ω → H := fun ω ↦ w ω + ν ω
  let gHat : Ω → H := fun ω ↦ sys.gStoch (y ω) (sys.batch t ω)
  let gTrue : Ω → H := fun ω ↦ sys.gradF (y ω)
  have hw_meas : Measurable w := sys.iterate_meas η t
  have hy_meas : Measurable y := hw_meas.add (sys.hν_meas t)
  have hw_L2 : MemLp w 2 μ := sys.iterate_memLp_two η t
  have hy_L2 : MemLp y 2 μ := hw_L2.add (sys.hν_L2 t)
  have hgw_L2 : MemLp (fun ω ↦ sys.gradF (w ω)) 2 μ := sys.gradF_iterate_memLp_two η t
  have hgTrue_L2 : MemLp gTrue 2 μ := by
    have hbd : MemLp (fun ω ↦ ‖sys.gradF 0‖ + sys.L * ‖y ω‖) 2 μ :=
      (memLp_const ‖sys.gradF 0‖).add (hy_L2.norm.const_mul sys.L)
    refine hbd.mono' (sys.hSmooth.continuous_grad.comp_aestronglyMeasurable
      hy_meas.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    have hlip := sys.hSmooth.lipschitz (y ω) 0
    rw [sub_zero] at hlip
    linarith [norm_le_insert' (sys.gradF (y ω)) (sys.gradF 0)]
  have hy_batch_indep : IndepFun y (sys.batch t) μ :=
    (sys.indepFun_batch_iterate_ν η t).symm.comp (measurable_fst.add measurable_snd) measurable_id
  have hgHat_L2 : MemLp gHat 2 μ :=
    memLp_two_comp_indepFun_of_quad hy_batch_indep hy_meas (sys.hBatch_meas t) sys.hgStoch_meas
      (sys.hgStoch_L2 t) stronglyMeasurable_id hy_L2 (by positivity) (by positivity)
      (sys.integral_gStoch_norm_sq_le t)
  have he_indep_all : IndepFun e (fun ω ↦ (w ω, ν ω, sys.batch t ω)) μ :=
    sys.indepFun_e_iterate_ν_batch η t
  have he_indep_w : IndepFun e w μ :=
    he_indep_all.comp measurable_id measurable_fst
  have he_indep_gHat : IndepFun e gHat μ := by
    let φ : H × H × Ξ → H := fun p ↦ sys.gStoch (p.1 + p.2.1) p.2.2
    have hφ : Measurable φ :=
      sys.hgStoch_meas.measurable.comp
        ((measurable_fst.add measurable_snd.fst).prodMk measurable_snd.snd)
    exact he_indep_all.comp measurable_id hφ
  -- 1. Orthogonality of `gradF (w ω)` and `e ω`
  have hinner_e : ∫ ω, ⟪sys.gradF (w ω), e ω⟫ ∂μ = 0 :=
    integral_inner_eq_zero_of_indepFun
      (he_indep_w.symm.comp sys.hSmooth.continuous_grad.measurable measurable_id)
      (sys.hSmooth.continuous_grad.measurable.comp hw_meas) (sys.he_meas t)
      hgw_L2 (sys.he_L2 t) (sys.he_mean t)
  -- 2. Conditional expectation of `⟪gradF (w ω), gHat ω⟫` equals `∫ ω, ⟪gradF (w ω), gTrue ω⟫ ∂μ`
  have hinner_gHat : ∫ ω, ⟪sys.gradF (w ω), gHat ω⟫ ∂μ =
      ∫ ω, ⟪sys.gradF (w ω), gTrue ω⟫ ∂μ := by
    let X : Ω → H × H := fun ω ↦ (w ω, ν ω)
    have hX_meas : Measurable X := hw_meas.prodMk (sys.hν_meas t)
    have hXY : IndepFun X (sys.batch t) μ := (sys.indepFun_batch_iterate_ν η t).symm
    let φ : H × H → Ξ → ℝ := fun p ξ ↦ ⟪sys.gradF p.1, sys.gStoch (p.1 + p.2) ξ⟫
    have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
      have h1 : StronglyMeasurable (fun q : (H × H) × Ξ ↦ sys.gradF q.1.1) :=
        sys.hSmooth.continuous_grad.stronglyMeasurable.comp_measurable
          (measurable_fst.comp measurable_fst)
      have h2 : StronglyMeasurable (fun q : (H × H) × Ξ ↦ sys.gStoch (q.1.1 + q.1.2) q.2) :=
        sys.hgStoch_meas.comp_measurable
          (((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd)
      exact h1.inner h2
    have hint_φ : Integrable (fun ω ↦ ⟪sys.gradF (w ω), gHat ω⟫) μ :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 hgHat_L2)
    rw [integral_comp_indepFun hXY hX_meas (sys.hBatch_meas t) hφ_sm hint_φ]
    have hinner_eq : ∀ p : H × H,
        ∫ ξ, φ p ξ ∂(μ.map (sys.batch t)) = ⟪sys.gradF p.1, sys.gradF (p.1 + p.2)⟫ := by
      intro p
      have hcomm := (innerSL ℝ (sys.gradF p.1)).integral_comp_comm
        ((sys.hgStoch_L2 t (p.1 + p.2)).integrable one_le_two)
      change ∫ ξ, ⟪sys.gradF p.1, sys.gStoch (p.1 + p.2) ξ⟫ ∂(μ.map (sys.batch t)) =
        ⟪sys.gradF p.1, ∫ ξ, sys.gStoch (p.1 + p.2) ξ ∂(μ.map (sys.batch t))⟫ at hcomm
      rw [hcomm, sys.hgStoch_unbiased t (p.1 + p.2)]
    simp_rw [hinner_eq]
    have hsm2 : StronglyMeasurable (fun p : H × H ↦ ⟪sys.gradF p.1, sys.gradF (p.1 + p.2)⟫) := by
      have hcont : Continuous (fun p : H × H ↦ ⟪sys.gradF p.1, sys.gradF (p.1 + p.2)⟫) :=
        Continuous.inner (sys.hSmooth.continuous_grad.comp continuous_fst)
          (sys.hSmooth.continuous_grad.comp (continuous_fst.add continuous_snd))
      exact hcont.stronglyMeasurable
    exact integral_map hX_meas.aemeasurable hsm2.aestronglyMeasurable
  -- 3. Negated polarization and smoothness bound on `-η * ∫ ω, ⟪gradF (w ω), gTrue ω⟫ ∂μ`
  have hgw_sq_int : Integrable (fun ω ↦ ‖sys.gradF (w ω)‖ ^ 2) μ :=
    hgw_L2.integrable_norm_pow (by norm_num)
  have hgTrue_sq_int : Integrable (fun ω ↦ ‖gTrue ω‖ ^ 2) μ :=
    hgTrue_L2.integrable_norm_pow (by norm_num)
  have hdiff_sq_int : Integrable (fun ω ↦ ‖sys.gradF (w ω) - gTrue ω‖ ^ 2) μ :=
    (hgw_L2.sub hgTrue_L2).integrable_norm_pow (by norm_num)
  have hν_sq_int : Integrable (fun ω ↦ ‖ν ω‖ ^ 2) μ :=
    (sys.hν_L2 t).integrable_norm_pow (by norm_num)
  have hpol_pt : (fun ω ↦ -⟪sys.gradF (w ω), gTrue ω⟫) =
      fun ω ↦ (1 / 2 : ℝ) * (‖sys.gradF (w ω) - gTrue ω‖ ^ 2 -
        ‖sys.gradF (w ω)‖ ^ 2 - ‖gTrue ω‖ ^ 2) := by
    ext ω
    exact neg_inner_eq_half_norm_sub_sq _ _
  have hpol_int : -∫ ω, ⟪sys.gradF (w ω), gTrue ω⟫ ∂μ =
      (1 / 2 : ℝ) * (∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ -
        ∫ ω, ‖sys.gradF (w ω)‖ ^ 2 ∂μ - ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ) := by
    have hsub12 : Integrable (fun ω ↦ ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 -
        ‖sys.gradF (w ω)‖ ^ 2) μ := hdiff_sq_int.sub hgw_sq_int
    rw [← integral_neg, hpol_pt, integral_const_mul,
      integral_sub hsub12 hgTrue_sq_int, integral_sub hdiff_sq_int hgw_sq_int]
  have hdiff_le_ν : ∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ ≤ sys.L ^ 2 * sys.N_sq t := by
    have hpt : ∀ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ≤ sys.L ^ 2 * ‖ν ω‖ ^ 2 := by
      intro ω
      have hlip := sys.hSmooth.lipschitz (w ω) (y ω)
      have hsub : w ω - y ω = -ν ω := by simp [y]
      rw [hsub, norm_neg] at hlip
      calc ‖sys.gradF (w ω) - gTrue ω‖ ^ 2
          ≤ (sys.L * ‖ν ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = sys.L ^ 2 * ‖ν ω‖ ^ 2 := by ring
    calc ∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ
        ≤ ∫ ω, sys.L ^ 2 * ‖ν ω‖ ^ 2 ∂μ :=
          integral_mono hdiff_sq_int (hν_sq_int.const_mul _) hpt
      _ = sys.L ^ 2 * ∫ ω, ‖ν ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ sys.L ^ 2 * sys.N_sq t :=
          mul_le_mul_of_nonneg_left (sys.hν_var t) (sq_nonneg sys.L)
  -- 4. Second-moment bound on `‖e ω + gHat ω‖ ^ 2`
  have hgHat_meas : Measurable gHat :=
    sys.hgStoch_meas.measurable.comp (hy_meas.prodMk (sys.hBatch_meas t))
  have he_gHat_sq_le : ∫ ω, ‖e ω + gHat ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ + sys.σ ^ 2 + sys.U_sq t := by
    have h1 : ∫ ω, ‖gHat ω + e ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖gHat ω‖ ^ 2 ∂μ + sys.U_sq t := by
      have hbd : ∀ _x : H, ∫ z : H, ‖z‖ ^ 2 ∂(μ.map (sys.e t)) ≤ sys.U_sq t := fun _ ↦ by
        have him : ∫ z : H, ‖z‖ ^ 2 ∂(μ.map (sys.e t)) = ∫ ω, ‖sys.e t ω‖ ^ 2 ∂μ :=
          integral_map (sys.he_meas t).aemeasurable
            (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable
        exact him.le.trans (sys.he_var t)
      have he_map_L2 : ∀ _x : H, MemLp (fun z : H ↦ z) 2 (μ.map (sys.e t)) := fun _ ↦
        (memLp_map_measure_iff aestronglyMeasurable_id (sys.he_meas t).aemeasurable).mpr
          (sys.he_L2 t)
      have he_map_mean : ∀ _x : H, ∫ z : H, z ∂(μ.map (sys.e t)) = 0 := fun _ ↦
        (integral_map (sys.he_meas t).aemeasurable aestronglyMeasurable_id).trans (sys.he_mean t)
      exact integral_norm_add_sq_comp_indepFun_le he_indep_gHat.symm
        hgHat_meas (sys.he_meas t) stronglyMeasurable_id hgHat_L2
        continuous_snd.stronglyMeasurable he_map_L2 he_map_mean hbd
    have h2 : ∫ ω, ‖gHat ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ + sys.σ ^ 2 := by
      let ψ : H → Ξ → H := fun z ξ ↦ sys.gStoch z ξ - sys.gradF z
      have hψ_sm : StronglyMeasurable (Function.uncurry ψ) :=
        sys.hgStoch_meas.sub
          (sys.hSmooth.continuous_grad.stronglyMeasurable.comp_measurable measurable_fst)
      have hψ_L2 : ∀ z, MemLp (ψ z) 2 (μ.map (sys.batch t)) :=
        fun z ↦ (sys.hgStoch_L2 t z).sub (memLp_const (sys.gradF z))
      have hψ_mean : ∀ z, ∫ ξ, ψ z ξ ∂(μ.map (sys.batch t)) = 0 := by
        intro z
        rw [integral_sub ((sys.hgStoch_L2 t z).integrable one_le_two) (integrable_const _),
          integral_const, probReal_univ, one_smul, sys.hgStoch_unbiased t z, sub_self]
      have hpt_gHat : (fun ω ↦ ‖gTrue ω + ψ (y ω) (sys.batch t ω)‖ ^ 2) =
          fun ω ↦ ‖gHat ω‖ ^ 2 := by
        ext ω
        simp [ψ, gHat, gTrue]
      have hpy := integral_norm_add_sq_comp_indepFun_le hy_batch_indep hy_meas (sys.hBatch_meas t)
        sys.hSmooth.continuous_grad.stronglyMeasurable hgTrue_L2 hψ_sm hψ_L2 hψ_mean
        (sys.hgStoch_var t)
      rwa [hpt_gHat] at hpy
    have hcomm : (fun ω ↦ ‖e ω + gHat ω‖ ^ 2) = fun ω ↦ ‖gHat ω + e ω‖ ^ 2 := by
      ext ω
      rw [add_comm]
    rw [hcomm]
    linarith
  -- 5. Combine via `L`-smoothness quadratic upper bound
  have hwt_int : Integrable (fun ω ↦ sys.f (w ω)) μ := sys.f_iterate_integrable η t
  have hinner_e_int : Integrable (fun ω ↦ ⟪sys.gradF (w ω), e ω⟫) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 (sys.he_L2 t))
  have hinner_gHat_int : Integrable (fun ω ↦ ⟪sys.gradF (w ω), gHat ω⟫) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 hgHat_L2)
  have he_gHat_sq_int : Integrable (fun ω ↦ ‖e ω + gHat ω‖ ^ 2) μ :=
    ((sys.he_L2 t).add hgHat_L2).integrable_norm_pow (by norm_num)
  have hη_sq_L_nn : 0 ≤ η ^ 2 * sys.L / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg η) sys.hL.le) zero_le_two
  have hrhs_pt : ∀ ω, sys.f (sys.iterate η (t + 1) ω) ≤
      sys.f (w ω) + (-η) * ⟪sys.gradF (w ω), e ω⟫ + (-η) * ⟪sys.gradF (w ω), gHat ω⟫ +
        (η ^ 2 * sys.L / 2) * ‖e ω + gHat ω‖ ^ 2 := by
    intro ω
    have hup := (abs_sub_le_iff.mp
      (sys.hSmooth.abs_sub_sub_inner_le (w ω) (sys.iterate η (t + 1) ω))).1
    have hdiff : sys.iterate η (t + 1) ω - w ω = (-η) • (e ω + gHat ω) := by
      dsimp only [NoisySGDSystem.iterate, w, e, gHat, y]
      rw [sub_eq_add_neg, add_comm, sub_eq_add_neg, neg_add_cancel_left, neg_smul]
    rw [hdiff, inner_smul_right, inner_add_right, norm_smul, norm_neg,
      Real.norm_of_nonneg hη_pos.le, mul_pow] at hup
    linarith
  have hint_12 : Integrable (fun ω ↦ sys.f (w ω) + (-η) * ⟪sys.gradF (w ω), e ω⟫) μ :=
    hwt_int.add (hinner_e_int.const_mul (-η))
  have hint_123 : Integrable (fun ω ↦
      sys.f (w ω) + (-η) * ⟪sys.gradF (w ω), e ω⟫ + (-η) * ⟪sys.gradF (w ω), gHat ω⟫) μ :=
    hint_12.add (hinner_gHat_int.const_mul (-η))
  have hrhs_int : Integrable (fun ω ↦
      sys.f (w ω) + (-η) * ⟪sys.gradF (w ω), e ω⟫ + (-η) * ⟪sys.gradF (w ω), gHat ω⟫ +
        (η ^ 2 * sys.L / 2) * ‖e ω + gHat ω‖ ^ 2) μ :=
    hint_123.add (he_gHat_sq_int.const_mul _)
  have hint_mono := integral_mono (sys.f_iterate_integrable η (t + 1)) hrhs_int hrhs_pt
  rw [integral_add hint_123 (he_gHat_sq_int.const_mul _),
    integral_add hint_12 (hinner_gHat_int.const_mul _),
    integral_add hwt_int (hinner_e_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hinner_e, mul_zero, add_zero, hinner_gHat] at hint_mono
  have hneg_inner : (-η) * ∫ ω, ⟪sys.gradF (w ω), gTrue ω⟫ ∂μ =
      (η / 2) * (∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ -
        ∫ ω, ‖sys.gradF (w ω)‖ ^ 2 ∂μ - ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ) := by
    have h1 : (-η) * ∫ ω, ⟪sys.gradF (w ω), gTrue ω⟫ ∂μ =
        η * (-∫ ω, ⟪sys.gradF (w ω), gTrue ω⟫ ∂μ) := by ring
    rw [h1, hpol_int]
    ring
  rw [hneg_inner] at hint_mono
  have hgTrue_nonneg : 0 ≤ ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hdrop : (η ^ 2 * sys.L / 2 - η / 2) * ∫ ω, ‖gTrue ω‖ ^ 2 ∂μ ≤ 0 := by
    have hηL : η * sys.L ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hη_le sys.hL.le
      rwa [inv_mul_cancel₀ sys.hL.ne'] at h1
    have hcoef : η ^ 2 * sys.L / 2 - η / 2 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoef hgTrue_nonneg
  have h1 : (η / 2) * ∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ ≤
      (η * sys.L ^ 2 / 2) * sys.N_sq t := by
    calc (η / 2) * ∫ ω, ‖sys.gradF (w ω) - gTrue ω‖ ^ 2 ∂μ
        ≤ (η / 2) * (sys.L ^ 2 * sys.N_sq t) :=
          mul_le_mul_of_nonneg_left hdiff_le_ν (by positivity)
      _ = (η * sys.L ^ 2 / 2) * sys.N_sq t := by ring
  have h2 : (η ^ 2 * sys.L / 2) * ∫ ω, ‖e ω + gHat ω‖ ^ 2 ∂μ ≤
      (η ^ 2 * sys.L / 2) * (∫ ω, ‖gTrue ω‖ ^ 2 ∂μ + sys.σ ^ 2 + sys.U_sq t) :=
    mul_le_mul_of_nonneg_left he_gHat_sq_le hη_sq_L_nn
  linarith

/-- Non-convex convergence rate for `Noisy-SGD`: for any `0 < η ≤ L⁻¹` and `1 ≤ T`,
`T⁻¹ * ∑ t ∈ range T, ∫ ω, ‖gradF (w_t ω)‖ ^ 2 ∂μ ≤
  2 * (f w_0 - f*) / (T * η) + η * L * σ ^ 2 +
  (L ^ 2 / T) * ∑ t ∈ range T, N_sq t + (η * L / T) * ∑ t ∈ range T, U_sq t`. -/
theorem noisySGD_convergence {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ sys.L⁻¹)
    {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ ≤
      2 * (sys.f sys.w0 - sys.fStar) / ((T : ℝ) * η) +
        η * sys.L * sys.σ ^ 2 +
        (sys.L ^ 2 / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.N_sq t +
        (η * sys.L / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.U_sq t := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hstep : ∀ t, (η / 2) * ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ ≤
      (∫ ω, sys.f (sys.iterate η t ω) ∂μ - ∫ ω, sys.f (sys.iterate η (t + 1) ω) ∂μ) +
        (η ^ 2 * sys.L / 2) * (sys.σ ^ 2 + sys.U_sq t) +
        (η * sys.L ^ 2 / 2) * sys.N_sq t := fun t ↦ by
    linarith [noisySGD_oneStep_bound sys hη_pos hη_le t]
  have hsum_le : ∑ t ∈ Finset.range T,
        (η / 2) * ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ ≤
      ∑ t ∈ Finset.range T,
        ((∫ ω, sys.f (sys.iterate η t ω) ∂μ - ∫ ω, sys.f (sys.iterate η (t + 1) ω) ∂μ) +
          (η ^ 2 * sys.L / 2) * (sys.σ ^ 2 + sys.U_sq t) +
          (η * sys.L ^ 2 / 2) * sys.N_sq t) :=
    Finset.sum_le_sum fun t _ ↦ hstep t
  have htele : ∑ t ∈ Finset.range T,
        (∫ ω, sys.f (sys.iterate η t ω) ∂μ - ∫ ω, sys.f (sys.iterate η (t + 1) ω) ∂μ) =
      sys.f sys.w0 - ∫ ω, sys.f (sys.iterate η T ω) ∂μ := by
    rw [Finset.sum_range_sub' (fun t ↦ ∫ ω, sys.f (sys.iterate η t ω) ∂μ) T]
    simp [NoisySGDSystem.iterate]
  have hfT_ge : sys.fStar ≤ ∫ ω, sys.f (sys.iterate η T ω) ∂μ := by
    calc sys.fStar
        = ∫ _ω, sys.fStar ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, sys.f (sys.iterate η T ω) ∂μ :=
          integral_mono (integrable_const sys.fStar) (sys.f_iterate_integrable η T)
            (fun ω ↦ sys.hfStar (sys.iterate η T ω))
  have hdecomp : ∑ t ∈ Finset.range T,
        ((∫ ω, sys.f (sys.iterate η t ω) ∂μ - ∫ ω, sys.f (sys.iterate η (t + 1) ω) ∂μ) +
          (η ^ 2 * sys.L / 2) * (sys.σ ^ 2 + sys.U_sq t) +
          (η * sys.L ^ 2 / 2) * sys.N_sq t) =
      (sys.f sys.w0 - ∫ ω, sys.f (sys.iterate η T ω) ∂μ) +
        (T : ℝ) * (η ^ 2 * sys.L / 2) * sys.σ ^ 2 +
        (η ^ 2 * sys.L / 2) * ∑ t ∈ Finset.range T, sys.U_sq t +
        (η * sys.L ^ 2 / 2) * ∑ t ∈ Finset.range T, sys.N_sq t := by
    simp only [Finset.sum_add_distrib, htele, mul_add, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [← Finset.mul_sum, hdecomp] at hsum_le
  have hmain : (η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ ≤
      (sys.f sys.w0 - sys.fStar) +
        (T : ℝ) * (η ^ 2 * sys.L / 2) * sys.σ ^ 2 +
        (η ^ 2 * sys.L / 2) * ∑ t ∈ Finset.range T, sys.U_sq t +
        (η * sys.L ^ 2 / 2) * ∑ t ∈ Finset.range T, sys.N_sq t := by
    linarith
  have hdiv_pos : (0 : ℝ) < (T : ℝ) * (η / 2) := mul_pos hT_pos (by positivity)
  have hmul_le := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hdiv_pos.le)
  have hlhs_eq : ((T : ℝ) * (η / 2))⁻¹ *
        ((η / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ := by
    field_simp [hT_pos.ne', hη_pos.ne']
  have hrhs_eq : ((T : ℝ) * (η / 2))⁻¹ *
        ((sys.f sys.w0 - sys.fStar) +
          (T : ℝ) * (η ^ 2 * sys.L / 2) * sys.σ ^ 2 +
          (η ^ 2 * sys.L / 2) * ∑ t ∈ Finset.range T, sys.U_sq t +
          (η * sys.L ^ 2 / 2) * ∑ t ∈ Finset.range T, sys.N_sq t) =
      2 * (sys.f sys.w0 - sys.fStar) / ((T : ℝ) * η) +
        η * sys.L * sys.σ ^ 2 +
        (sys.L ^ 2 / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.N_sq t +
        (η * sys.L / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.U_sq t := by
    field_simp [hT_pos.ne', hη_pos.ne']
    ring
  rwa [hlhs_eq, hrhs_eq] at hmul_le

/-- Non-asymptotic `Noisy-SGD` convergence bound under SNR control: when
`η = c_η / Real.sqrt T ≤ L⁻¹` with `0 < c_η`, and SNR control ensures
`T⁻¹ ∑ t ∈ range T, U_sq t ≤ C_U * (T : ℝ) ^ (-δ₁)` and
`T⁻¹ ∑ t ∈ range T, N_sq t ≤ C_N * (T : ℝ) ^ (-(1 / 2 + δ₂))` for `0 ≤ C_U, C_N`,
the ergodic squared gradient norm is bounded by
`(2 * (f w_0 - f*) / c_η + c_η * L * σ²) / Real.sqrt T` plus
`(L² * C_N + c_η * L * C_U) * T ^ (-(1 / 2 + min δ₁ δ₂))`. -/
theorem noisySGD_snr_control_rate {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {c_η C_U C_N δ₁ δ₂ : ℝ}
    (hc_η : 0 < c_η) (hCU : 0 ≤ C_U) (hCN : 0 ≤ C_N)
    {T : ℕ} (hT : 1 ≤ T) (hη_le : c_η / Real.sqrt (T : ℝ) ≤ sys.L⁻¹)
    (hU_ctrl : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.U_sq t ≤ C_U * (T : ℝ) ^ (-δ₁))
    (hN_ctrl : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.N_sq t ≤ C_N * (T : ℝ) ^ (-(1 / 2 + δ₂))) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖sys.gradF (sys.iterate (c_η / Real.sqrt (T : ℝ)) t ω)‖ ^ 2 ∂μ ≤
      (2 * (sys.f sys.w0 - sys.fStar) / c_η + c_η * sys.L * sys.σ ^ 2) / Real.sqrt (T : ℝ) +
        (sys.L ^ 2 * C_N + c_η * sys.L * C_U) *
          (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge_one : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < c_η / Real.sqrt (T : ℝ) := div_pos hc_η hsqrtT_pos
  have hconv := noisySGD_convergence sys hη_pos hη_le hT
  have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) :=
    Real.mul_self_sqrt hT_pos.le
  have hterm1 : 2 * (sys.f sys.w0 - sys.fStar) / ((T : ℝ) * (c_η / Real.sqrt (T : ℝ))) =
      (2 * (sys.f sys.w0 - sys.fStar) / c_η) / Real.sqrt (T : ℝ) := by
    calc 2 * (sys.f sys.w0 - sys.fStar) / ((T : ℝ) * (c_η / Real.sqrt (T : ℝ)))
        = 2 * (sys.f sys.w0 - sys.fStar) /
            ((Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) * (c_η / Real.sqrt (T : ℝ))) := by rw [hsqT]
      _ = (2 * (sys.f sys.w0 - sys.fStar) / c_η) / Real.sqrt (T : ℝ) := by
          field_simp [hc_η.ne', hsqrtT_pos.ne']
  have hterm2 : (c_η / Real.sqrt (T : ℝ)) * sys.L * sys.σ ^ 2 =
      (c_η * sys.L * sys.σ ^ 2) / Real.sqrt (T : ℝ) := by ring
  have hrpow_half : (T : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (T : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le]
  have hN_rpow : (T : ℝ) ^ (-(1 / 2 + δ₂)) ≤ (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge_one (by linarith [min_le_right δ₁ δ₂])
  have hU_rpow : (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ) ^ (-δ₁) ≤
      (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by
    rw [← hrpow_half, ← Real.rpow_add hT_pos]
    exact Real.rpow_le_rpow_of_exponent_le hT_ge_one (by linarith [min_le_left δ₁ δ₂])
  have hterm3 : (sys.L ^ 2 / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.N_sq t ≤
      (sys.L ^ 2 * C_N) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by
    calc (sys.L ^ 2 / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.N_sq t
        = sys.L ^ 2 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.N_sq t) := by ring
      _ ≤ sys.L ^ 2 * (C_N * (T : ℝ) ^ (-(1 / 2 + δ₂))) :=
          mul_le_mul_of_nonneg_left hN_ctrl (sq_nonneg sys.L)
      _ ≤ sys.L ^ 2 * (C_N * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_rpow hCN) (sq_nonneg sys.L)
      _ = (sys.L ^ 2 * C_N) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by ring
  have hcoef_nn : 0 ≤ c_η * sys.L := mul_nonneg hc_η.le sys.hL.le
  have hterm4 : ((c_η / Real.sqrt (T : ℝ)) * sys.L / (T : ℝ)) *
        ∑ t ∈ Finset.range T, sys.U_sq t ≤
      (c_η * sys.L * C_U) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by
    calc ((c_η / Real.sqrt (T : ℝ)) * sys.L / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.U_sq t
        = (c_η * sys.L) * ((Real.sqrt (T : ℝ))⁻¹ *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.U_sq t)) := by ring
      _ ≤ (c_η * sys.L) * ((Real.sqrt (T : ℝ))⁻¹ * (C_U * (T : ℝ) ^ (-δ₁))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hU_ctrl (inv_nonneg.mpr hsqrtT_pos.le)) hcoef_nn
      _ = (c_η * sys.L * C_U) * ((Real.sqrt (T : ℝ))⁻¹ * (T : ℝ) ^ (-δ₁)) := by ring
      _ ≤ (c_η * sys.L * C_U) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) :=
          mul_le_mul_of_nonneg_left hU_rpow (mul_nonneg hcoef_nn hCU)
  rw [hterm1, hterm2] at hconv
  have hsum_eq : (2 * (sys.f sys.w0 - sys.fStar) / c_η + c_η * sys.L * sys.σ ^ 2) /
          Real.sqrt (T : ℝ) +
        (sys.L ^ 2 * C_N + c_η * sys.L * C_U) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) =
      (2 * (sys.f sys.w0 - sys.fStar) / c_η) / Real.sqrt (T : ℝ) +
        (c_η * sys.L * sys.σ ^ 2) / Real.sqrt (T : ℝ) +
        (sys.L ^ 2 * C_N) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) +
        (c_η * sys.L * C_U) * (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by ring
  linarith

/-- The higher-order noise decay factor `T ^ (-(1 / 2 + min δ₁ δ₂))` in
`noisySGD_snr_control_rate` is strictly `o(T ^ (-1 / 2))` whenever `0 < δ₁` and `0 < δ₂`. -/
theorem noisySGD_snr_noise_ratio_tendsto_zero {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) / (Real.sqrt (T : ℝ))⁻¹)
      atTop (nhds 0) := by
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have h_eq : ∀ᶠ T : ℕ in atTop,
      (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) / (Real.sqrt (T : ℝ))⁻¹ =
        (T : ℝ) ^ (-(min δ₁ δ₂)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hrpow_half : (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT_pos.le]
    rw [hrpow_half, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le, neg_neg, ← Real.rpow_add hT_pos]
    congr 1
    ring
  rw [tendsto_congr' h_eq]
  exact (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop

/-- Dominant noise-free `O(1 / √T)` convergence of `Noisy-SGD` under positive SNR decay exponents
`0 < δ₁` and `0 < δ₂`: for every `ε > 0`, eventually for large `T`, whenever
`c_η / √T ≤ L⁻¹`, `T⁻¹ ∑_{t < T} U_t² ≤ C_U T^{-δ₁}`, and
`T⁻¹ ∑_{t < T} N_t² ≤ C_N T^{-(1 / 2 + δ₂)}`, the ergodic squared gradient norm is at most
`((2 * (f w_0 - f*) / c_η + c_η * L * σ²) + ε) / √T`. -/
theorem noisySGD_snr_dominant_rate {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {c_η C_U C_N δ₁ δ₂ ε : ℝ}
    (hc_η : 0 < c_η) (hCU : 0 ≤ C_U) (hCN : 0 ≤ C_N)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      1 ≤ T →
      c_η / Real.sqrt (T : ℝ) ≤ sys.L⁻¹ →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.U_sq t ≤ C_U * (T : ℝ) ^ (-δ₁) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.N_sq t ≤ C_N * (T : ℝ) ^ (-(1 / 2 + δ₂)) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖sys.gradF (sys.iterate (c_η / Real.sqrt (T : ℝ)) t ω)‖ ^ 2 ∂μ ≤
        ((2 * (sys.f sys.w0 - sys.fStar) / c_η + c_η * sys.L * sys.σ ^ 2) + ε) /
          Real.sqrt (T : ℝ) := by
  have hlim : Tendsto (fun T : ℕ ↦
      (sys.L ^ 2 * C_N + c_η * sys.L * C_U) *
        ((T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) / (Real.sqrt (T : ℝ))⁻¹))
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (noisySGD_snr_noise_ratio_tendsto_zero hδ₁ hδ₂).const_mul
        (sys.L ^ 2 * C_N + c_η * sys.L * C_U)
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with T hT_lt hT hη_le hU_ctrl hN_ctrl
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hrate := noisySGD_snr_control_rate sys hc_η hCU hCN hT hη_le hU_ctrl hN_ctrl
  have hnoise_lt : (sys.L ^ 2 * C_N + c_η * sys.L * C_U) *
        (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) ≤ ε / Real.sqrt (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hT_lt.le (inv_nonneg.mpr hsqrt_pos.le)
    have hrew : (sys.L ^ 2 * C_N + c_η * sys.L * C_U) *
          ((T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) / (Real.sqrt (T : ℝ))⁻¹) *
          (Real.sqrt (T : ℝ))⁻¹ =
        (sys.L ^ 2 * C_N + c_η * sys.L * C_U) *
          (T : ℝ) ^ (-((1 / 2 : ℝ) + min δ₁ δ₂)) := by
      field_simp [hsqrt_pos.ne']
    rw [hrew, ← div_eq_mul_inv] at hmul
    exact hmul
  rw [add_div]
  linarith

/-- Non-convex `Noisy-SGD` convergence bound stated directly against the canonical greatest lower
bound `sInf (Set.range sys.f)` of the objective `sys.f`. -/
theorem noisySGD_convergence_sInf {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ sys.L⁻¹)
    {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖sys.gradF (sys.iterate η t ω)‖ ^ 2 ∂μ ≤
      2 * (sys.f sys.w0 - sInf (Set.range sys.f)) / ((T : ℝ) * η) +
        η * sys.L * sys.σ ^ 2 +
        (sys.L ^ 2 / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.N_sq t +
        (η * sys.L / (T : ℝ)) * ∑ t ∈ Finset.range T, sys.U_sq t := by
  have hbdd : BddBelow (Set.range sys.f) := ⟨sys.fStar, by rintro _ ⟨w, rfl⟩; exact sys.hfStar w⟩
  let sys' : NoisySGDSystem Ω Ξ H μ :=
    { sys with
      fStar := sInf (Set.range sys.f)
      hfStar := fun w ↦ csInf_le hbdd ⟨w, rfl⟩ }
  have hit : ∀ t, sys'.iterate η t = sys.iterate η t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => ext ω; simp [NoisySGDSystem.iterate_succ, sys', ih]
  simpa only [sys', hit] using noisySGD_convergence sys' hη_pos hη_le hT

/-- Asymptotic `O(1 / √T)` convergence of `Noisy-SGD` via `Asymptotics.IsBigO` under positive SNR
decay exponents `0 < δ₁` and `0 < δ₂`. -/
theorem noisySGD_snr_isBigO {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (sys : NoisySGDSystem Ω Ξ H μ) {c_η C_U C_N δ₁ δ₂ : ℝ}
    (hc_η : 0 < c_η) (hCU : 0 ≤ C_U) (hCN : 0 ≤ C_N)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hU_ctrl : ∀ᶠ T : ℕ in atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.U_sq t ≤ C_U * (T : ℝ) ^ (-δ₁))
    (hN_ctrl : ∀ᶠ T : ℕ in atTop,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, sys.N_sq t ≤ C_N * (T : ℝ) ^ (-(1 / 2 + δ₂))) :
    Asymptotics.IsBigO atTop
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖sys.gradF (sys.iterate (c_η / Real.sqrt (T : ℝ)) t ω)‖ ^ 2 ∂μ)
      (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹) := by
  let C₀ : ℝ := 2 * (sys.f sys.w0 - sys.fStar) / c_η + c_η * sys.L * sys.σ ^ 2 + 1
  have hη_lim : Tendsto (fun T : ℕ ↦ c_η / Real.sqrt (T : ℝ)) atTop (nhds 0) := by
    have hsqrt_atTop : Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul c_η
  have hη_ev : ∀ᶠ T : ℕ in atTop, c_η / Real.sqrt (T : ℝ) ≤ sys.L⁻¹ :=
    (tendsto_order.mp hη_lim).2 sys.L⁻¹ (inv_pos.mpr sys.hL) |>.mono fun _ h ↦ h.le
  have hdom := noisySGD_snr_dominant_rate sys hc_η hCU hCN hδ₁ hδ₂ zero_lt_one
  refine Asymptotics.IsBigO.of_bound C₀ ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hη_ev, hU_ctrl, hN_ctrl, hdom]
    with T hT hη hU hN hd
  have hnn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ∫ ω, ‖sys.gradF (sys.iterate (c_η / Real.sqrt (T : ℝ)) t ω)‖ ^ 2 ∂μ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hbd := hd hT hη hU hN
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← div_eq_mul_inv]
  exact hbd

end

end Papers.arxiv_2307_07406
