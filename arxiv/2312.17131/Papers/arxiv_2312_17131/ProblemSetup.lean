module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Problem Formulation and HJB/NLPDS Equivalence for Periodic Dividends with Proportional Reinsurance

This module formalizes Section 2 (including Subsection 2.1 up to Proposition `p1` and the
stochastic model setup for Subsection 2.1.1) of Kelbert, Moreno-Franco, and Pogorelov,
*Optimal Risk Policies and Periodic Dividend Strategies for an Insurance Company*
(`arXiv:2312.17131v2`), under standard Lean axioms.

## Main declarations

* `hjbOperator`, `isHjbSolution`, `isHjbSolution_iff_sSup`: diffusion-limit
  Hamilton--Jacobi--Bellman generator `\mathcal{L}^u v(x)` and variational HJB equation.
* `maxRetentionThreshold`, `dividendBarrierThreshold`, `optimalRetentionFeedback`,
  `isNlpdsSolution`: free-boundary thresholds `x_\gamma`, `b_\gamma`, feedback control `u^*(x)`,
  and nonlinear partial differential system (NLPDS).
* `max_dividend_payout_eq`, `max_generator_eq`, `p1`, `nonneg_and_linear_growth_of_concave`:
  pointwise optimization of the impulse and diffusion terms, equivalence between the HJB equation
  and the NLPDS, and nonnegativity with linear growth for concave monotone value candidates.
* `IsBrownianPoissonSetup`, `dividendProcess`, `surplusLeftLimit`,
  `surplusLeftLimit_eq_sub_integral_Iio`, `tendsto_surplus_nhdsLT`,
  `continuousWithinAt_Iio_surplusLeftLimit`, `continuousWithinAt_Ioi_dividendProcess`,
  `ae_nnvolume_surplusLeftLimit_eq`: filtered Brownian--Poisson probability space, cumulative
  periodic dividend process, and pre-dividend left-limit surplus `X_{t-}`.
* `IsControlledSurplus`, `IsAdmissibleStrategy`, `ruinTime`, `expectedNpv`, `valueFunction`,
  `exists_isAdmissibleStrategy`, `valueFunction_nonneg`, `IsPeriodicBarrierStrategy`: controlled
  surplus dynamics, admissible periodic-classical strategies, bankruptcy time `\tau^\pi`, expected
  discounted dividend functional `V^\pi(x)`, value function `V(x)`, and periodic-classical barrier
  strategies.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Section `\ref{S2}` and
  Subsection `\ref{S2.1}` (lines 181–321), equations `\eqref{SDE1}`–`\eqref{opt1.1}` and
  Proposition `\ref{p1}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

/-! ### Part 1: HJB & NLPDS Analytic Formulation -/

section AnalyticFormulation

/-- Diffusion-limit generator `\mathcal{L}^u v(x)` for proportional retention `u` at surplus
level `x` with normalized claim intensity product `a \lambda = 1`. -/
def hjbOperator (δ σ μ η : ℝ) (v : ℝ → ℝ) (u x : ℝ) : ℝ :=
  (1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (η - (1 - u) * μ) * deriv v x - δ * v x

/-- Definitional unfolding lemma for `hjbOperator`. -/
theorem hjbOperator_def (δ σ μ η : ℝ) (v : ℝ → ℝ) (u x : ℝ) :
    hjbOperator δ σ μ η v u x =
      (1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (η - (1 - u) * μ) * deriv v x - δ * v x := rfl

/-- Hamilton--Jacobi--Bellman variational equation on `(0, \infty)` with zero boundary condition
at `0`. -/
def isHjbSolution (δ σ μ η γ : ℝ) (v : ℝ → ℝ) : Prop :=
  v 0 = 0 ∧ ∀ x > 0,
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ Set.Icc (0 : ℝ) x,
      hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) ≤ 0) ∧
    (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
      hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) = 0)

/-- Definitional unfolding lemma for `isHjbSolution`. -/
theorem isHjbSolution_def (δ σ μ η γ : ℝ) (v : ℝ → ℝ) :
    isHjbSolution δ σ μ η γ v ↔
      v 0 = 0 ∧ ∀ x > 0,
        (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ Set.Icc (0 : ℝ) x,
          hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) ≤ 0) ∧
        (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
          hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) = 0) := Iff.rfl

/-- Equivalence between `isHjbSolution` and vanishing pointwise supremum over `(u, \xi)` on
`[0, 1] \times [0, x]` for functions continuous on `[0, \infty)`. -/
theorem isHjbSolution_iff_sSup {δ σ μ η γ : ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Ici 0)) :
    isHjbSolution δ σ μ η γ v ↔
      v 0 = 0 ∧ ∀ x > 0,
        sSup {y : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
          y = hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x)} = 0 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  let f : ℝ × ℝ → ℝ := fun p ↦
    hjbOperator δ σ μ η v p.1 x + γ * (p.2 + v (x - p.2) - v x)
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) x
  have hS_eq : {y : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
      y = hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x)} = f '' K := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Set.mem_prod, f, K]
    tauto
  rw [hS_eq]
  constructor
  · rintro ⟨hle, u₀, hu₀, ξ₀, hξ₀, heq⟩
    have hmem0 : (0 : ℝ) ∈ f '' K := ⟨(u₀, ξ₀), ⟨hu₀, hξ₀⟩, heq⟩
    have hub : ∀ y ∈ f '' K, y ≤ 0 := by
      rintro y ⟨⟨u, ξ⟩, ⟨hu, hξ⟩, rfl⟩
      exact hle u hu ξ hξ
    exact le_antisymm (csSup_le ⟨0, hmem0⟩ hub) (le_csSup ⟨0, hub⟩ hmem0)
  · intro hsup
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hx.le⟩⟩⟩
    have hf_cont : ContinuousOn f K := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ hjbOperator δ σ μ η v p.1 x) K := by
        refine Continuous.continuousOn ?_
        unfold hjbOperator
        fun_prop
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ x - p.2) K :=
        (continuous_const.sub continuous_snd).continuousOn
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ v (x - p.2)) K :=
        hv_cont.comp h2 fun p hp ↦ sub_nonneg.mpr hp.2.2
      exact h1.add (continuous_const.continuousOn.mul
        ((continuous_snd.continuousOn.add h3).sub continuous_const.continuousOn))
    obtain ⟨p₀, hp₀K, hp₀Max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
    have hmax_val : f p₀ = 0 := by
      have hub : ∀ y ∈ f '' K, y ≤ f p₀ := by
        rintro y ⟨p, hpK, rfl⟩
        exact hp₀Max hpK
      have hmem : f p₀ ∈ f '' K := ⟨p₀, hp₀K, rfl⟩
      rw [← hsup]
      exact (le_antisymm (csSup_le ⟨f p₀, hmem⟩ hub) (le_csSup ⟨f p₀, hub⟩ hmem)).symm
    refine ⟨fun u hu ξ hξ ↦ ?_, p₀.1, hp₀K.1, p₀.2, hp₀K.2, hmax_val⟩
    exact (hp₀Max (show (u, ξ) ∈ K from ⟨hu, hξ⟩)).trans hmax_val.le

/-- Maximum risk-retention threshold `x_\gamma` above which full retention `u^*(x) = 1`
is optimal. -/
def maxRetentionThreshold (σ μ : ℝ) (v : ℝ → ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}

/-- Definitional unfolding lemma for `maxRetentionThreshold`. -/
theorem maxRetentionThreshold_def (σ μ : ℝ) (v : ℝ → ℝ) :
    maxRetentionThreshold σ μ v =
      sInf {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)} := rfl

/-- Periodic dividend barrier threshold `b_\gamma` above which excess surplus is paid out as
dividends at Poisson arrival times. -/
def dividendBarrierThreshold (v : ℝ → ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ deriv v x < 1}

/-- Definitional unfolding lemma for `dividendBarrierThreshold`. -/
theorem dividendBarrierThreshold_def (v : ℝ → ℝ) :
    dividendBarrierThreshold v = sInf {x : ℝ | 0 < x ∧ deriv v x < 1} := rfl

/-- Candidate optimal feedback retention policy `u^*(x)` given threshold `x_\gamma`. -/
def optimalRetentionFeedback (σ μ : ℝ) (v : ℝ → ℝ) (xγ x : ℝ) : ℝ :=
  if x < xγ then -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) else 1

/-- Definitional unfolding lemma for `optimalRetentionFeedback`. -/
theorem optimalRetentionFeedback_def (σ μ : ℝ) (v : ℝ → ℝ) (xγ x : ℝ) :
    optimalRetentionFeedback σ μ v xγ x =
      if x < xγ then -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) else 1 := rfl

/-- Coupled free-boundary nonlinear partial differential system (NLPDS) on `(0, x_\gamma)` and
`(x_\gamma, \infty)` with `v(0) = 0`. -/
def isNlpdsSolution (δ σ μ η γ : ℝ) (v : ℝ → ℝ) (xγ bγ : ℝ) : Prop :=
  v 0 = 0 ∧
    (∀ x ∈ Set.Ioo 0 xγ,
      -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
        (η - μ) * deriv v x - δ * v x +
        (if bγ < x then γ * (x - bγ + v bγ - v x) else 0) = 0) ∧
    (∀ x ∈ Set.Ioi xγ,
      (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x +
        (if bγ < x then γ * (x - bγ + v bγ - v x) else 0) = 0)

/-- Definitional unfolding lemma for `isNlpdsSolution`. -/
theorem isNlpdsSolution_def (δ σ μ η γ : ℝ) (v : ℝ → ℝ) (xγ bγ : ℝ) :
    isNlpdsSolution δ σ μ η γ v xγ bγ ↔
      v 0 = 0 ∧
        (∀ x ∈ Set.Ioo 0 xγ,
          -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
            (η - μ) * deriv v x - δ * v x +
            (if bγ < x then γ * (x - bγ + v bγ - v x) else 0) = 0) ∧
        (∀ x ∈ Set.Ioi xγ,
          (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x +
            (if bγ < x then γ * (x - bγ + v bγ - v x) else 0) = 0) := Iff.rfl

/-! #### Private Calculus Helpers on `(0, \infty)` -/

private lemma tendsto_one_div_add_two_atTop_nhds_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h_eq : (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) =
      (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) := by
    ext n
    push_cast
    ring
  rwa [← h_eq]

private lemma contDiffOn_deriv_Ioi {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    ContDiffOn ℝ 1 (deriv v) (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (derivWithin v (Set.Ioi 0)) (Set.Ioi 0) :=
    hv.derivWithin (uniqueDiffOn_Ioi 0) (by decide)
  refine h1.congr fun x hx ↦ ?_
  exact (derivWithin_of_isOpen isOpen_Ioi hx).symm

private lemma differentiableOn_Ioi_of_c2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    DifferentiableOn ℝ v (Set.Ioi 0) :=
  hv.differentiableOn (by decide)

private lemma continuousOn_deriv_Ioi_of_c2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    ContinuousOn (deriv v) (Set.Ioi 0) :=
  (contDiffOn_deriv_Ioi hv).continuousOn

private lemma continuousOn_deriv2_Ioi_of_c2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    ContinuousOn (deriv (deriv v)) (Set.Ioi 0) := by
  have h1 := contDiffOn_deriv_Ioi hv
  have h2 : ContDiffOn ℝ 0 (derivWithin (deriv v) (Set.Ioi 0)) (Set.Ioi 0) :=
    h1.derivWithin (uniqueDiffOn_Ioi 0) (by decide)
  exact h2.continuousOn.congr fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioi hx).symm

private lemma strictAntiOn_deriv_Ioi {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) :
    StrictAntiOn (deriv v) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_deriv_Ioi_of_c2 hv_c2)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact hv_conc2 x hx

private lemma deriv_nonneg_Ioi {v : ℝ → ℝ} (hv_mono : MonotoneOn v (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    0 ≤ deriv v x := by
  have hdw : 0 ≤ derivWithin v (Set.Ioi 0) x := hv_mono.derivWithin_nonneg
  rwa [derivWithin_of_isOpen isOpen_Ioi hx] at hdw

/-! #### Dividend Barrier Threshold and Impulse Optimization -/

/-- The dividend barrier threshold `b_\gamma` is nonnegative whenever the defining set is
nonempty. -/
theorem dividendBarrierThreshold_nonneg {v : ℝ → ℝ}
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) :
    0 ≤ dividendBarrierThreshold v :=
  le_csInf hbγ_ne fun _ hx ↦ hx.1.le

/-- Below `b_\gamma`, the marginal value of surplus satisfies `v'(x) \ge 1`. -/
theorem le_deriv_of_lt_dividendBarrierThreshold {v : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (dividendBarrierThreshold v)) :
    1 ≤ deriv v x := by
  by_contra hlt
  push Not at hlt
  have hbdd : BddBelow {y : ℝ | 0 < y ∧ deriv v y < 1} := ⟨0, fun _ hy ↦ hy.1.le⟩
  exact (notMem_of_lt_csInf hx.2 hbdd) ⟨hx.1, hlt⟩

/-- Strictly above `b_\gamma`, the marginal value of surplus satisfies `v'(x) < 1`. -/
theorem deriv_lt_one_of_dividendBarrierThreshold_lt {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    {x : ℝ} (hx : dividendBarrierThreshold v < x) :
    deriv v x < 1 := by
  have hbdd : BddBelow {y : ℝ | 0 < y ∧ deriv v y < 1} := ⟨0, fun _ hz ↦ hz.1.le⟩
  obtain ⟨y, ⟨hy0, hy1⟩, hyx⟩ := (csInf_lt_iff hbdd hbγ_ne).mp hx
  have hx0 : 0 < x := hy0.trans hyx
  exact (strictAntiOn_deriv_Ioi hv_c2 hv_conc2 hy0 hx0 hyx).trans hy1

/-- When `b_\gamma > 0`, smooth fit `v'(b_\gamma) = 1` holds at the barrier. -/
theorem deriv_dividendBarrierThreshold_eq_one {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    (hbγ_pos : 0 < dividendBarrierThreshold v) :
    deriv v (dividendBarrierThreshold v) = 1 := by
  set bγ := dividendBarrierThreshold v
  have hcont : ContinuousAt (deriv v) bγ :=
    (continuousOn_deriv_Ioi_of_c2 hv_c2).continuousAt (isOpen_Ioi.mem_nhds hbγ_pos)
  have hle : deriv v bγ ≤ 1 := by
    have htend : Tendsto (fun n : ℕ ↦ bγ + 1 / ((n : ℝ) + 1)) atTop (𝓝 bγ) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto (hcont.tendsto.comp htend) (.of_forall fun n ↦ ?_)
    have hgt : bγ < bγ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right bγ (by positivity)
    exact (deriv_lt_one_of_dividendBarrierThreshold_lt hv_c2 hv_conc2 hbγ_ne hgt).le
  have hge : 1 ≤ deriv v bγ := by
    have htend : Tendsto (fun n : ℕ ↦ bγ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 bγ) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub tendsto_one_div_add_two_atTop_nhds_zero
      simpa using tendsto_const_nhds.mul h1
    refine ge_of_tendsto' (show Tendsto (fun n : ℕ ↦ deriv v (bγ * (1 - 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (deriv v bγ)) from hcont.tendsto.comp htend) fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn_gt : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    have hmem : bγ * (1 - 1 / ((n : ℝ) + 2)) ∈ Set.Ioo 0 bγ := by
      constructor
      · refine mul_pos hbγ_pos ?_
        rw [sub_pos, div_lt_one hn_pos]
        exact hn_gt
      · exact mul_lt_of_lt_one_right hbγ_pos (sub_lt_self 1 (by positivity))
    exact le_deriv_of_lt_dividendBarrierThreshold hmem
  exact le_antisymm hle hge

/-- Pointwise maximization of the periodic dividend impulse `\xi + v(x - \xi) - v(x)` over
`\xi \in [0, x]`, attained at `\xi = \max(x - b_\gamma, 0)`. -/
theorem max_dividend_payout_eq {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) {x : ℝ} (hx : 0 < x) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) x,
      ξ + v (x - ξ) - v x ≤
        if dividendBarrierThreshold v < x
        then x - dividendBarrierThreshold v + v (dividendBarrierThreshold v) - v x
        else 0) ∧
    (∃ ξ ∈ Set.Icc (0 : ℝ) x,
      ξ + v (x - ξ) - v x =
        if dividendBarrierThreshold v < x
        then x - dividendBarrierThreshold v + v (dividendBarrierThreshold v) - v x
        else 0) := by
  set bγ := dividendBarrierThreshold v
  have hbγ_nonneg : 0 ≤ bγ := dividendBarrierThreshold_nonneg hbγ_ne
  let g : ℝ → ℝ := fun ξ ↦ ξ + v (x - ξ) - v x
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
    have hsub : ContinuousOn (fun ξ : ℝ ↦ x - ξ) (Set.Icc 0 x) :=
      (continuous_const.sub continuous_id).continuousOn
    have hvcomp : ContinuousOn (fun ξ : ℝ ↦ v (x - ξ)) (Set.Icc 0 x) :=
      hv_cont.comp hsub fun ξ hξ ↦ sub_nonneg.mpr hξ.2
    exact (continuous_id.continuousOn.add hvcomp).sub continuous_const.continuousOn
  have hg_deriv : ∀ ξ ∈ Set.Ioo 0 x, HasDerivAt g (1 - deriv v (x - ξ)) ξ := by
    intro ξ hξ
    have hxξ : 0 < x - ξ := sub_pos.mpr hξ.2
    have hdv : HasDerivAt v (deriv v (x - ξ)) (x - ξ) :=
      ((differentiableOn_Ioi_of_c2 hv_c2).differentiableAt
        (isOpen_Ioi.mem_nhds hxξ)).hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) ξ := by
      simpa using (hasDerivAt_id ξ).const_sub x
    have hcomp : HasDerivAt (fun t : ℝ ↦ v (x - t)) (deriv v (x - ξ) * (-1)) ξ :=
      hdv.comp ξ hsub
    simpa [g, sub_eq_add_neg, mul_comm] using ((hasDerivAt_id ξ).add hcomp).sub_const (v x)
  by_cases hxb : bγ < x
  · rw [ite_eq_left hxb]
    have hξstar_mem : x - bγ ∈ Set.Icc (0 : ℝ) x :=
      ⟨sub_nonneg.mpr hxb.le, sub_le_self x hbγ_nonneg⟩
    have hξstar_val : g (x - bγ) = x - bγ + v bγ - v x := by
      simp [g, sub_sub_cancel]
    refine ⟨fun ξ hξ ↦ ?_, x - bγ, hξstar_mem, hξstar_val⟩
    rw [← hξstar_val]
    rcases le_total ξ (x - bγ) with hle | hge
    · have hmono : MonotoneOn g (Set.Icc 0 (x - bγ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (x - bγ))
          (hg_cont.mono (Set.Icc_subset_Icc_right (sub_le_self x hbγ_nonneg)))
          (fun t ht ↦ ?_) fun t ht ↦ ?_
        · rw [interior_Icc] at ht
          exact (hg_deriv t ⟨ht.1, ht.2.trans_le
            (sub_le_self x hbγ_nonneg)⟩).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at ht
          have hmem : t ∈ Set.Ioo 0 x := ⟨ht.1, ht.2.trans_le (sub_le_self x hbγ_nonneg)⟩
          rw [(hg_deriv t hmem).deriv, sub_nonneg]
          have hxt : bγ < x - t := lt_sub_comm.mp ht.2
          exact (deriv_lt_one_of_dividendBarrierThreshold_lt hv_c2 hv_conc2 hbγ_ne hxt).le
      exact hmono ⟨hξ.1, hle⟩ ⟨sub_nonneg.mpr hxb.le, le_rfl⟩ hle
    · by_cases hb0 : bγ = 0
      · have hξeq : ξ = x - bγ := by linarith [hξ.2]
        rw [hξeq]
      · have hanti : AntitoneOn g (Set.Icc (x - bγ) x) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (x - bγ) x)
            (hg_cont.mono (Set.Icc_subset_Icc_left (sub_nonneg.mpr hxb.le)))
            (fun t ht ↦ ?_) fun t ht ↦ ?_
          · rw [interior_Icc] at ht
            exact (hg_deriv t ⟨(sub_nonneg.mpr hxb.le).trans_lt ht.1,
              ht.2⟩).differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at ht
            have hmem : t ∈ Set.Ioo 0 x := ⟨(sub_nonneg.mpr hxb.le).trans_lt ht.1, ht.2⟩
            rw [(hg_deriv t hmem).deriv, sub_nonpos]
            have hxt : x - t ∈ Set.Ioo 0 bγ := ⟨sub_pos.mpr ht.2, sub_lt_comm.mp ht.1⟩
            exact le_deriv_of_lt_dividendBarrierThreshold hxt
        exact hanti ⟨le_rfl, sub_le_self x hbγ_nonneg⟩ ⟨hge, hξ.2⟩ hge
  · rw [ite_eq_right hxb]
    have hxb_le : x ≤ bγ := le_of_not_gt hxb
    have hg0 : g 0 = 0 := by simp [g]
    refine ⟨fun ξ hξ ↦ ?_, 0, ⟨le_rfl, hx.le⟩, hg0⟩
    rw [← hg0]
    have hanti : AntitoneOn g (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) hg_cont
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht
        exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv, sub_nonpos]
        have hxt : x - t ∈ Set.Ioo 0 bγ := ⟨sub_pos.mpr ht.2, (sub_lt_self x ht.1).trans_le hxb_le⟩
        exact le_deriv_of_lt_dividendBarrierThreshold hxt
    exact hanti ⟨le_rfl, hx.le⟩ hξ hξ.1

/-! #### Retention Threshold and Generator Optimization -/

private noncomputable def retentionRatio (σ μ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)

private lemma retentionRatio_eq_mul (σ μ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    retentionRatio σ μ v x = (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) := by
  simp only [retentionRatio]
  ring

private lemma monotoneOn_retentionRatio (σ : ℝ) {μ : ℝ} (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0)) :
    MonotoneOn (retentionRatio σ μ v) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [retentionRatio_eq_mul, retentionRatio_eq_mul]
  have hneg : -μ / σ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ)
  exact mul_le_mul_of_nonpos_left (hv_ratio hx hy hxy) hneg

private lemma continuousOn_retentionRatio {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) :
    ContinuousOn (retentionRatio σ μ v) (Set.Ioi 0) := by
  unfold retentionRatio
  refine (continuous_const.continuousOn.mul (continuousOn_deriv_Ioi_of_c2 hv_c2)).div
    (continuous_const.continuousOn.mul (continuousOn_deriv2_Ioi_of_c2 hv_c2)) fun x hx ↦ ?_
  exact mul_ne_zero (pow_ne_zero 2 hσ.ne') (hv_conc2 x hx).ne

/-- The maximum risk-retention threshold `x_\gamma` is nonnegative whenever the defining set
is nonempty. -/
theorem maxRetentionThreshold_nonneg {σ μ : ℝ} {v : ℝ → ℝ}
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty) :
    0 ≤ maxRetentionThreshold σ μ v :=
  le_csInf hxγ_ne fun _ hx ↦ hx.1.le

/-- Strictly below `x_\gamma`, the unconstrained retention ratio is strictly less than `1`. -/
theorem optimalRetentionFeedback_lt_one_of_lt {σ μ : ℝ} {v : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (maxRetentionThreshold σ μ v)) :
    optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x < 1 := by
  rw [optimalRetentionFeedback, ite_eq_left hx.2]
  by_contra hle
  push Not at hle
  have hbdd : BddBelow {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)} :=
    ⟨0, fun _ hy ↦ hy.1.le⟩
  exact (notMem_of_lt_csInf hx.2 hbdd) ⟨hx.1, hle⟩

/-- On `(0, \infty)`, `optimalRetentionFeedback` is nonnegative. -/
theorem optimalRetentionFeedback_nonneg {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    {x : ℝ} (hx : 0 < x) :
    0 ≤ optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x := by
  rw [optimalRetentionFeedback]
  split_ifs
  · have hnum : -μ * deriv v x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (deriv_nonneg_Ioi hv_mono hx)
    have hden : σ ^ 2 * deriv (deriv v) x < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hσ) (hv_conc2 x hx)
    exact div_nonneg_of_nonpos hnum hden.le
  · exact zero_le_one

/-- On `(0, \infty)`, `optimalRetentionFeedback` takes values in `[0, 1]`. -/
theorem optimalRetentionFeedback_mem_Icc {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    {x : ℝ} (hx : 0 < x) :
    optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨optimalRetentionFeedback_nonneg hσ hμ hv_mono hv_conc2 hx, ?_⟩
  by_cases hlt : x < maxRetentionThreshold σ μ v
  · exact (optimalRetentionFeedback_lt_one_of_lt ⟨hx, hlt⟩).le
  · rw [optimalRetentionFeedback, ite_eq_right hlt]

/-- On `(0, \infty)`, `|optimalRetentionFeedback ... x| \le 1`. -/
theorem abs_optimalRetentionFeedback_le_one {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    {x : ℝ} (hx : 0 < x) :
    |optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x| ≤ 1 := by
  have hmem := optimalRetentionFeedback_mem_Icc hσ hμ hv_mono hv_conc2 hx
  exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩

/-- On `(0, x_\gamma)`, `optimalRetentionFeedback` is monotone increasing. -/
theorem monotoneOn_optimalRetentionFeedback {σ μ : ℝ} (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0)) :
    MonotoneOn (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v))
      (Set.Ioo 0 (maxRetentionThreshold σ μ v)) := by
  intro x hx y hy hxy
  rw [optimalRetentionFeedback, ite_eq_left hx.2, optimalRetentionFeedback, ite_eq_left hy.2]
  exact monotoneOn_retentionRatio σ hμ hv_ratio hx.1 hy.1 hxy

/-- Strictly above `x_\gamma`, the unconstrained retention ratio is at least `1`. -/
theorem one_le_ratio_of_maxRetentionThreshold_lt {σ μ : ℝ} (hμ : 0 < μ)
    {v : ℝ → ℝ}
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    {x : ℝ} (hx : maxRetentionThreshold σ μ v < x) :
    1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
  have hbdd : BddBelow {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)} :=
    ⟨0, fun _ hz ↦ hz.1.le⟩
  obtain ⟨y, ⟨hy0, hy1⟩, hyx⟩ := (csInf_lt_iff hbdd hxγ_ne).mp hx
  have hx0 : 0 < x := hy0.trans hyx
  exact hy1.trans (monotoneOn_retentionRatio σ hμ hv_ratio hy0 hx0 hyx.le)

/-- When `x_\gamma > 0`, the unconstrained retention ratio equals `1` at `x_\gamma`. -/
theorem ratio_maxRetentionThreshold_eq_one {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hxγ_pos : 0 < maxRetentionThreshold σ μ v) :
    -μ * deriv v (maxRetentionThreshold σ μ v) /
      (σ ^ 2 * deriv (deriv v) (maxRetentionThreshold σ μ v)) = 1 := by
  set xγ := maxRetentionThreshold σ μ v
  have hcont : ContinuousAt (retentionRatio σ μ v) xγ :=
    (continuousOn_retentionRatio hσ μ hv_c2 hv_conc2).continuousAt (isOpen_Ioi.mem_nhds hxγ_pos)
  have hge : 1 ≤ retentionRatio σ μ v xγ := by
    have htend : Tendsto (fun n : ℕ ↦ xγ + 1 / ((n : ℝ) + 1)) atTop (𝓝 xγ) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine ge_of_tendsto' (show Tendsto (fun n : ℕ ↦ retentionRatio σ μ v (xγ + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (retentionRatio σ μ v xγ)) from hcont.tendsto.comp htend) fun n ↦ ?_
    have hgt : xγ < xγ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right xγ (by positivity)
    exact one_le_ratio_of_maxRetentionThreshold_lt hμ hv_ratio hxγ_ne hgt
  have hle : retentionRatio σ μ v xγ ≤ 1 := by
    have htend : Tendsto (fun n : ℕ ↦ xγ * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 xγ) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub tendsto_one_div_add_two_atTop_nhds_zero
      simpa using tendsto_const_nhds.mul h1
    refine le_of_tendsto (hcont.tendsto.comp htend) (.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn_gt : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    have hmem : xγ * (1 - 1 / ((n : ℝ) + 2)) ∈ Set.Ioo 0 xγ := by
      constructor
      · refine mul_pos hxγ_pos ?_
        rw [sub_pos, div_lt_one hn_pos]
        exact hn_gt
      · exact mul_lt_of_lt_one_right hxγ_pos (sub_lt_self 1 (by positivity))
    have hlt := optimalRetentionFeedback_lt_one_of_lt hmem
    rw [optimalRetentionFeedback, ite_eq_left hmem.2] at hlt
    exact hlt.le
  exact le_antisymm hle hge

/-- When `x_\gamma > 0`, the two differential branches of the NLPDS agree at `x = x_\gamma`. -/
theorem nlpds_branches_eq_at_maxRetentionThreshold {δ σ μ η : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hxγ_pos : 0 < maxRetentionThreshold σ μ v) :
    -μ ^ 2 * (deriv v (maxRetentionThreshold σ μ v)) ^ 2 /
        (2 * σ ^ 2 * deriv (deriv v) (maxRetentionThreshold σ μ v)) +
      (η - μ) * deriv v (maxRetentionThreshold σ μ v) -
      δ * v (maxRetentionThreshold σ μ v) =
    (1 / 2) * σ ^ 2 * deriv (deriv v) (maxRetentionThreshold σ μ v) +
      η * deriv v (maxRetentionThreshold σ μ v) -
      δ * v (maxRetentionThreshold σ μ v) := by
  set xγ := maxRetentionThreshold σ μ v
  have hrat := ratio_maxRetentionThreshold_eq_one hσ hμ hv_c2 hv_conc2 hv_ratio hxγ_ne hxγ_pos
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hd2_ne : deriv (deriv v) xγ ≠ 0 := (hv_conc2 xγ hxγ_pos).ne
  have hden_ne : σ ^ 2 * deriv (deriv v) xγ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hσ_ne) hd2_ne
  have hdv_eq : deriv v xγ = -(σ ^ 2 * deriv (deriv v) xγ) / μ := by
    rw [eq_div_iff hμ.ne']
    rw [div_eq_iff hden_ne] at hrat
    linarith
  rw [hdv_eq]
  field_simp [hσ_ne, hd2_ne, hμ.ne']
  ring

/-- On `(0, \infty)`, `optimalRetentionFeedback` is continuous. -/
theorem continuousOn_optimalRetentionFeedback {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty) :
    ContinuousOn (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)) (Set.Ioi 0) := by
  set xγ := maxRetentionThreshold σ μ v
  by_cases hxγ_pos : 0 < xγ
  · have hrat_eq := ratio_maxRetentionThreshold_eq_one hσ hμ hv_c2 hv_conc2 hv_ratio hxγ_ne hxγ_pos
    have hcont_rat := continuousOn_retentionRatio hσ μ hv_c2 hv_conc2
    have h1 : ContinuousOn (fun x ↦ if x ≤ xγ then retentionRatio σ μ v x else 1) (Set.Ioi 0) := by
      refine ContinuousOn.if ?_ (hcont_rat.mono Set.inter_subset_left)
        continuous_const.continuousOn
      intro x hx
      rw [show {a : ℝ | a ≤ xγ} = Set.Iic xγ from rfl, frontier_Iic] at hx
      have hxeq : x = xγ := by simpa using hx.2
      rw [hxeq]
      exact hrat_eq
    refine h1.congr fun x _ ↦ ?_
    dsimp only
    rw [optimalRetentionFeedback]
    by_cases hlt : x < xγ
    · rw [ite_eq_left hlt, ite_eq_left hlt.le]
      rfl
    · rw [ite_eq_right hlt]
      by_cases hle : x ≤ xγ
      · have hxeq : x = xγ := le_antisymm hle (not_lt.mp hlt)
        rw [ite_eq_left hle, hxeq]
        exact hrat_eq.symm
      · rw [ite_eq_right hle]
  · have hxγ0 : xγ = 0 := le_antisymm (not_lt.mp hxγ_pos) (maxRetentionThreshold_nonneg hxγ_ne)
    refine (continuous_const (y := (1 : ℝ))).continuousOn.congr fun x hx ↦ ?_
    rw [optimalRetentionFeedback, hxγ0, ite_eq_right (not_lt.mpr (le_of_lt hx))]

/-- Pointwise maximization of the diffusion-limit generator `\mathcal{L}^u v(x)` over
`u \in [0, 1]`, attained at `optimalRetentionFeedback`. -/
theorem max_generator_eq {δ σ μ η : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_mono : MonotoneOn v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    {x : ℝ} (hx : 0 < x) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      hjbOperator δ σ μ η v u x ≤
        if x < maxRetentionThreshold σ μ v
        then -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
          (η - μ) * deriv v x - δ * v x
        else (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x) ∧
    optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x ∈ Set.Icc (0 : ℝ) 1 ∧
    hjbOperator δ σ μ η v (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x) x =
      if x < maxRetentionThreshold σ μ v
      then -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
        (η - μ) * deriv v x - δ * v x
      else (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x := by
  set xγ := maxRetentionThreshold σ μ v
  have hmem := optimalRetentionFeedback_mem_Icc hσ hμ hv_mono hv_conc2 hx
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hd2_ne : deriv (deriv v) x ≠ 0 := (hv_conc2 x hx).ne
  have hA_neg : σ ^ 2 * deriv (deriv v) x < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hσ) (hv_conc2 x hx)
  by_cases hlt : x < xγ
  · rw [ite_eq_left hlt]
    have hu_eq : optimalRetentionFeedback σ μ v xγ x =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
      rw [optimalRetentionFeedback, ite_eq_left hlt]
    have hval : hjbOperator δ σ μ η v (-μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) x =
        -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
          (η - μ) * deriv v x - δ * v x := by
      unfold hjbOperator
      field_simp [hσ_ne, hd2_ne]
      ring
    refine ⟨fun u _ ↦ ?_, hmem, by rw [hu_eq, hval]⟩
    rw [← hval]
    unfold hjbOperator
    have hdiff : (1 / 2) * (σ * (-μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))) ^ 2 *
          deriv (deriv v) x +
        (η - (1 - (-μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))) * μ) * deriv v x - δ * v x -
        ((1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (η - (1 - u) * μ) * deriv v x - δ * v x) =
        -(1 / 2) * (σ ^ 2 * deriv (deriv v) x) *
          (u - (-μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))) ^ 2 := by
      field_simp [hσ_ne, hd2_ne]
      ring
    have hnonneg : 0 ≤ -(1 / 2) * (σ ^ 2 * deriv (deriv v) x) *
        (u - (-μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))) ^ 2 := by
      have h1 : 0 ≤ -(1 / 2) * (σ ^ 2 * deriv (deriv v) x) := by linarith
      exact mul_nonneg h1 (sq_nonneg _)
    linarith
  · rw [ite_eq_right hlt]
    have hu_eq : optimalRetentionFeedback σ μ v xγ x = 1 := by
      rw [optimalRetentionFeedback, ite_eq_right hlt]
    have hval : hjbOperator δ σ μ η v 1 x =
        (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x := by
      unfold hjbOperator
      ring
    have hrat_ge : 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
      rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · exact (ratio_maxRetentionThreshold_eq_one hσ hμ hv_c2 hv_conc2 hv_ratio hxγ_ne hx).ge
      · exact one_le_ratio_of_maxRetentionThreshold_lt hμ hv_ratio hxγ_ne hgt
    have hAB : 0 ≤ σ ^ 2 * deriv (deriv v) x + μ * deriv v x := by
      have hnegA : 0 < -(σ ^ 2 * deriv (deriv v) x) := neg_pos.mpr hA_neg
      have hrat_eq : -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) =
          (μ * deriv v x) / (-(σ ^ 2 * deriv (deriv v) x)) := by ring
      rw [hrat_eq, one_le_div hnegA] at hrat_ge
      linarith
    refine ⟨fun u hu ↦ ?_, hmem, by rw [hu_eq, hval]⟩
    rw [← hval]
    unfold hjbOperator
    have hdiff : (1 / 2) * (σ * 1) ^ 2 * deriv (deriv v) x + (η - (1 - 1) * μ) * deriv v x -
        δ * v x -
        ((1 / 2) * (σ * u) ^ 2 * deriv (deriv v) x + (η - (1 - u) * μ) * deriv v x - δ * v x) =
        (1 - u) * ((1 / 2) * (σ ^ 2 * deriv (deriv v) x) * (1 + u) + μ * deriv v x) := by
      ring
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h2 : 0 ≤ (1 / 2) * (σ ^ 2 * deriv (deriv v) x) * (1 + u) + μ * deriv v x := by
      have hu2 : 1 + u ≤ 2 := by linarith [hu.2]
      have hle : σ ^ 2 * deriv (deriv v) x ≤ (1 / 2) * (σ ^ 2 * deriv (deriv v) x) * (1 + u) := by
        nlinarith [hA_neg, hu2]
      linarith
    linarith [mul_nonneg h1u h2]

/-! #### Proposition `p1` and Linear Growth Helper -/

/-- Equivalence between the HJB equation and the free-boundary NLPDS at thresholds `x_\gamma`
and `b_\gamma`. -/
theorem p1 {δ σ μ η γ : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    (hγ : 0 < γ) {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv_mono : MonotoneOn v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧
      1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) :
    isHjbSolution δ σ μ η γ v ↔
      isNlpdsSolution δ σ μ η γ v (maxRetentionThreshold σ μ v)
        (dividendBarrierThreshold v) := by
  have hμ : 0 < μ := hη.trans_le hημ
  set xγ := maxRetentionThreshold σ μ v
  set bγ := dividendBarrierThreshold v
  let F : ℝ → ℝ := fun x ↦
    if x < xγ
    then -μ ^ 2 * (deriv v x) ^ 2 / (2 * σ ^ 2 * deriv (deriv v) x) +
      (η - μ) * deriv v x - δ * v x
    else (1 / 2) * σ ^ 2 * deriv (deriv v) x + η * deriv v x - δ * v x
  let G : ℝ → ℝ := fun x ↦ if bγ < x then x - bγ + v bγ - v x else 0
  have hγG : ∀ x : ℝ, γ * G x = if bγ < x then γ * (x - bγ + v bγ - v x) else 0 := by
    intro x
    simp only [G]
    split_ifs <;> ring
  have hpoint : ∀ x > 0,
      ((∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ ξ ∈ Set.Icc (0 : ℝ) x,
        hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) ≤ 0) ∧
      (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ ξ ∈ Set.Icc (0 : ℝ) x,
        hjbOperator δ σ μ η v u x + γ * (ξ + v (x - ξ) - v x) = 0)) ↔
      F x + (if bγ < x then γ * (x - bγ + v bγ - v x) else 0) = 0 := by
    intro x hx
    obtain ⟨hgen_le, hu_mem, hgen_eq⟩ :=
      max_generator_eq (δ := δ) (η := η) hσ hμ hv_c2 hv_mono hv_conc2 hv_ratio hxγ_ne hx
    obtain ⟨hdiv_le, ξstar, hξstar_mem, hdiv_eq⟩ :=
      max_dividend_payout_eq hv_c2 hv_cont hv_conc2 hbγ_ne hx
    rw [← hγG x]
    constructor
    · rintro ⟨hle, u₀, hu₀, ξ₀, hξ₀, heq⟩
      have h1 : F x + γ * G x ≤ 0 := by
        dsimp only [F, G]
        rw [← hgen_eq, ← hdiv_eq]
        exact hle _ hu_mem ξstar hξstar_mem
      have h2 : 0 ≤ F x + γ * G x := by
        rw [← heq]
        exact add_le_add (hgen_le u₀ hu₀) (mul_le_mul_of_nonneg_left (hdiv_le ξ₀ hξ₀) hγ.le)
      exact le_antisymm h1 h2
    · intro hFG
      refine ⟨fun u hu ξ hξ ↦ ?_, _, hu_mem, ξstar, hξstar_mem, ?_⟩
      · rw [← hFG]
        exact add_le_add (hgen_le u hu) (mul_le_mul_of_nonneg_left (hdiv_le ξ hξ) hγ.le)
      · dsimp only [F, G] at hFG
        rw [hgen_eq, hdiv_eq, hFG]
  rw [isHjbSolution_def, isNlpdsSolution_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hp := (hpoint x hx.1).mp (h x hx.1)
      simpa only [F, ite_eq_left hx.2] using hp
    · have hx0 : 0 < x := (maxRetentionThreshold_nonneg hxγ_ne).trans_lt hx
      have hp := (hpoint x hx0).mp (h x hx0)
      simpa only [F, ite_eq_right (not_lt_of_gt hx)] using hp
  · rintro ⟨h1, h2⟩ x hx
    rw [hpoint x hx]
    rcases lt_trichotomy x xγ with hlt | heq | hgt
    · simpa only [F, ite_eq_left hlt] using h1 x ⟨hx, hlt⟩
    · rw [heq] at hx ⊢
      have hcontG : ContinuousAt G xγ := by
        have hG_if : ContinuousOn (fun y : ℝ ↦ if bγ ≤ y then y - bγ + v bγ - v y else 0)
            (Set.Ici 0) := by
          refine ContinuousOn.if ?_ ?_ continuous_const.continuousOn
          · intro y hy
            rw [show {a : ℝ | bγ ≤ a} = Set.Ici bγ from rfl, frontier_Ici] at hy
            have hyb : y = bγ := by simpa using hy.2
            rw [hyb]
            ring
          · exact ((continuous_id.continuousOn.sub continuous_const.continuousOn).add
              continuous_const.continuousOn).sub (hv_cont.mono Set.inter_subset_left)
        have hG_eq : Set.EqOn G (fun y : ℝ ↦ if bγ ≤ y then y - bγ + v bγ - v y else 0)
            (Set.Ici 0) := by
          intro y _
          dsimp only [G]
          by_cases hby : bγ < y
          · rw [ite_eq_left hby, ite_eq_left hby.le]
          · rw [ite_eq_right hby]
            by_cases hley : bγ ≤ y
            · have hyb : y = bγ := le_antisymm (not_lt.mp hby) hley
              rw [ite_eq_left hley, hyb]
              ring
            · rw [ite_eq_right hley]
        exact (hG_if.congr hG_eq).continuousAt (Ici_mem_nhds hx)
      let H2 : ℝ → ℝ := fun y ↦
        (1 / 2) * σ ^ 2 * deriv (deriv v) y + η * deriv v y - δ * v y + γ * G y
      have hcontH2 : ContinuousAt H2 xγ := by
        have hv_at : ContinuousAt v xγ := hv_cont.continuousAt (Ici_mem_nhds hx)
        have hdv_at : ContinuousAt (deriv v) xγ :=
          (continuousOn_deriv_Ioi_of_c2 hv_c2).continuousAt (isOpen_Ioi.mem_nhds hx)
        have hd2v_at : ContinuousAt (deriv (deriv v)) xγ :=
          (continuousOn_deriv2_Ioi_of_c2 hv_c2).continuousAt (isOpen_Ioi.mem_nhds hx)
        exact (((continuousAt_const.mul hd2v_at).add (continuousAt_const.mul hdv_at)).sub
          (continuousAt_const.mul hv_at)).add (continuousAt_const.mul hcontG)
      have htend : Tendsto (fun n : ℕ ↦ xγ + 1 / ((n : ℝ) + 1)) atTop (𝓝 xγ) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hH2_zero : H2 xγ = 0 := by
        refine tendsto_nhds_unique (hcontH2.tendsto.comp htend) ?_
        refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
        have hmem : xγ + 1 / ((n : ℝ) + 1) ∈ Set.Ioi xγ := lt_add_of_pos_right xγ (by positivity)
        have h2n := h2 (xγ + 1 / ((n : ℝ) + 1)) hmem
        dsimp only [Function.comp_apply, H2]
        rw [hγG]
        exact h2n.symm
      simpa only [F, lt_irrefl, ↓reduceIte, H2, hγG] using hH2_zero
    · simpa only [F, ite_eq_right (not_lt_of_gt hgt)] using h2 x hgt

/-- Nonnegativity and global linear growth bound on `[0, \infty)` for any `C^2`, monotone,
strictly concave candidate value function vanishing at `0`. -/
theorem nonneg_and_linear_growth_of_concave {v : ℝ → ℝ} (hv0 : v 0 = 0)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) :
    (∀ x ≥ 0, 0 ≤ v x) ∧ ∃ K > 0, ∀ x ≥ 0, v x ≤ K * (1 + x) := by
  have hnonneg : ∀ x ≥ 0, 0 ≤ v x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact hv0.ge
    · have htend : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul tendsto_one_div_add_two_atTop_nhds_zero
      have hcont0 : ContinuousWithinAt v (Set.Ici 0) 0 := hv_cont 0 le_rfl
      have htend_v : Tendsto (fun n : ℕ ↦ v (x / ((n : ℝ) + 2))) atTop (𝓝 (v 0)) :=
        hcont0.tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨htend, .of_forall fun n ↦ div_nonneg hx_pos.le (by positivity)⟩)
      rw [hv0] at htend_v
      refine le_of_tendsto' htend_v fun n ↦ ?_
      have h1 : 0 < x / ((n : ℝ) + 2) := by positivity
      have h2 : x / ((n : ℝ) + 2) ≤ x := div_le_self hx_pos.le (by linarith)
      exact hv_mono h1 hx_pos h2
  refine ⟨hnonneg, max (v 1) (deriv v 1) + 1, ?_, fun x hx ↦ ?_⟩
  · have hv1 : 0 ≤ v 1 := hnonneg 1 zero_le_one
    positivity
  · set K := max (v 1) (deriv v 1) + 1
    have hK_pos : 0 < K := by
      have hv1 : 0 ≤ v 1 := hnonneg 1 zero_le_one
      positivity
    have hv1_le : v 1 ≤ K := le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
    have hdv1_nonneg : 0 ≤ deriv v 1 := deriv_nonneg_Ioi hv_mono zero_lt_one
    have hdv1_le : deriv v 1 ≤ K := le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one
    rcases le_total x 1 with hx1 | hx1
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [hv0]
        positivity
      · have hle : v x ≤ v 1 := hv_mono hx_pos zero_lt_one hx1
        have h1x : 1 ≤ 1 + x := le_add_of_nonneg_right hx
        nlinarith [hK_pos, hle, hv1_le, h1x]
    · have hmv : v x - v 1 ≤ deriv v 1 * (x - 1) := by
        refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 1 x)
          ((differentiableOn_Ioi_of_c2 hv_c2).mono
            (fun t (ht : t ∈ Set.Icc 1 x) ↦ zero_lt_one.trans_le ht.1)).continuousOn
          (fun t ht ↦ ?_) (fun t ht ↦ ?_) 1 ⟨le_rfl, hx1⟩ x ⟨hx1, le_rfl⟩ hx1
        · rw [interior_Icc] at ht
          exact ((differentiableOn_Ioi_of_c2 hv_c2).differentiableAt
            (isOpen_Ioi.mem_nhds (zero_lt_one.trans ht.1))).differentiableWithinAt
        · rw [interior_Icc] at ht
          exact (strictAntiOn_deriv_Ioi hv_c2 hv_conc2 zero_lt_one
            (zero_lt_one.trans ht.1) ht.1).le
      have h1 : v x ≤ K + K * x := by nlinarith
      linarith

end AnalyticFormulation

/-! ### Part 2: Stochastic Model Definitions and Path Regularity -/

section StochasticModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Filtered Brownian--Poisson probability space carrying an `ℋ`-Brownian motion `W` and an
independent homogeneous Poisson random measure `N_\gamma` of intensity `\gamma > 0` adapted to
`ℋ`. -/
structure IsBrownianPoissonSetup (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (γ : ℝ≥0) (P : Measure Ω) : Prop where
  /-- `W` is a pre-Brownian motion relative to `ℋ` under `P`. -/
  isFilteredBrownian : TauCeti.Probability.IsFilteredPreBrownianReal ℋ W P
  /-- `W` has `P`-almost surely continuous sample paths. -/
  ae_continuous_W : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- `N_\gamma` is a Poisson random measure with intensity `\gamma \cdot \mathrm{nnvolume}`. -/
  isPoisson : TauCeti.Probability.IsPoissonRandomMeasure P Nγ ((γ : ℝ≥0∞) • TauCeti.nnvolume)
  /-- The Poisson counting process on `(0, t]` is `ℋ`-adapted. -/
  adapted_N : MeasureTheory.Adapted ℋ (fun t ω ↦ (Nγ ω).real (Set.Ioc 0 t))
  /-- Future Poisson increments on `(s, t]` are independent of `ℋ_s`. -/
  indep_N_Ioc : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (Nγ ω).restrict (Set.Ioc s t)) inferInstance) (ℋ s) P
  /-- Brownian increments `W_t - W_s` are independent of `ℋ_s \vee \sigma(N_\gamma)`. -/
  indep_W_sub_sup_N : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (W t - W s) inferInstance)
      (ℋ s ⊔ MeasurableSpace.comap Nγ inferInstance) P

/-- Cumulative periodic dividend payout process `L^\pi_t = \int_{[0, t]} \nu^\pi_s dN^\gamma_s`. -/
def dividendProcess (Nγ : Ω → Measure ℝ≥0) (ν : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Iic t, ν s ω ∂(Nγ ω)

/-- Definitional unfolding lemma for `dividendProcess`. -/
theorem dividendProcess_def (Nγ : Ω → Measure ℝ≥0) (ν : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dividendProcess Nγ ν t ω = ∫ s in Set.Iic t, ν s ω ∂(Nγ ω) := rfl

/-- Pre-dividend left-limit surplus `X_{t-} = X_t + \nu_t N_\gamma(\{t\})`. -/
def surplusLeftLimit (Nγ : Ω → Measure ℝ≥0) (X ν : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X t ω + ν t ω * ((Nγ ω) {t}).toReal

/-- Definitional unfolding lemma for `surplusLeftLimit`. -/
theorem surplusLeftLimit_def (Nγ : Ω → Measure ℝ≥0) (X ν : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    surplusLeftLimit Nγ X ν t ω = X t ω + ν t ω * ((Nγ ω) {t}).toReal := rfl

private lemma integrableOn_Iic_of_bdd {μ : Measure ℝ≥0} {t : ℝ≥0} (hμ : μ (Set.Iic t) < ∞)
    {f : ℝ≥0 → ℝ} (hf_meas : AEStronglyMeasurable f (μ.restrict (Set.Iic t)))
    (hf_bdd : ∃ M, ∀ s ∈ Set.Iic t, |f s| ≤ M) :
    IntegrableOn f (Set.Iic t) μ := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hfin : IsFiniteMeasure (μ.restrict (Set.Iic t)) :=
    isFiniteMeasure_restrict.mpr hμ.ne
  refine IntegrableOn.of_bound hμ hf_meas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  exact hM s hs

private lemma integral_Iic_eq_integral_Iio_add {μ : Measure ℝ≥0} {t : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hint : IntegrableOn f (Set.Iic t) μ) :
    (∫ s in Set.Iic t, f s ∂μ) = (∫ s in Set.Iio t, f s ∂μ) + f t * (μ {t}).toReal := by
  have hint_Iio : IntegrableOn f (Set.Iio t) μ := hint.mono_set Set.Iio_subset_Iic_self
  have hint_sing : IntegrableOn f ({t} : Set ℝ≥0) μ :=
    hint.mono_set (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
  have hunion : (∫ s in Set.Iic t, f s ∂μ) =
      (∫ s in Set.Iio t, f s ∂μ) + ∫ s in ({t} : Set ℝ≥0), f s ∂μ := by
    rw [← Set.Iio_union_right,
      Measure.restrict_union (Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl))
        (measurableSet_singleton t),
      integral_add_measure hint_Iio hint_sing]
  have hsing : (∫ s in ({t} : Set ℝ≥0), f s ∂μ) = f t * (μ {t}).toReal := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]
  rw [hunion, hsing]

/-- Decomposition of `surplusLeftLimit` into the continuous surplus component minus the strict
past dividend integral `\int_{[0, t)} \nu_s dN^\gamma_s`. -/
theorem surplusLeftLimit_eq_sub_integral_Iio {Nγ : Ω → Measure ℝ≥0} {X ν : ℝ≥0 → Ω → ℝ}
    {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}
    (hX : X t ω = Xc t - dividendProcess Nγ ν t ω)
    (hN : (Nγ ω) (Set.Iic t) < ∞)
    (hν_meas : AEStronglyMeasurable (fun s ↦ ν s ω) ((Nγ ω).restrict (Set.Iic t)))
    (hν_bdd : ∃ M, ∀ s ∈ Set.Iic t, |ν s ω| ≤ M) :
    surplusLeftLimit Nγ X ν t ω = Xc t - ∫ s in Set.Iio t, ν s ω ∂(Nγ ω) := by
  have hint : IntegrableOn (fun s ↦ ν s ω) (Set.Iic t) (Nγ ω) :=
    integrableOn_Iic_of_bdd hN hν_meas hν_bdd
  rw [surplusLeftLimit_def, hX, dividendProcess_def, integral_Iic_eq_integral_Iio_add hint]
  ring

private lemma tendsto_integral_Iio_nhdsLT {μ : Measure ℝ≥0} {t : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : IntegrableOn f (Set.Iic t) μ) :
    Tendsto (fun s ↦ ∫ r in Set.Iio s, f r ∂μ) (𝓝[<] t) (𝓝 (∫ r in Set.Iio t, f r ∂μ)) := by
  let μ' : Measure ℝ≥0 := μ.restrict (Set.Iic t)
  have h_eq : ∀ s ∈ Set.Iio t,
      (∫ r in Set.Iio s, f r ∂μ) = ∫ r, (Set.Iio s).indicator f r ∂μ' := by
    intro s hs
    have hsub : Set.Iio s ⊆ Set.Iic t :=
      Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hs.le)
    dsimp only [μ']
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_eq_left.mpr hsub]
  have ht_eq : (∫ r in Set.Iio t, f r ∂μ) = ∫ r, (Set.Iio t).indicator f r ∂μ' := by
    dsimp only [μ']
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_eq_left.mpr Set.Iio_subset_Iic_self]
  rw [ht_eq]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (h_eq s hs).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖f r‖)
    (.of_forall fun s ↦ hf.aestronglyMeasurable.indicator measurableSet_Iio)
    (.of_forall fun s ↦ .of_forall fun r ↦ norm_indicator_le_norm_self f r)
    hf.norm (.of_forall fun r ↦ ?_)
  by_cases hr : r < t
  · rw [indicator_of_mem hr]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    exact (Set.indicator_of_mem (show r ∈ Set.Iio s from hs.1) f).symm
  · rw [indicator_of_notMem hr]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Set.indicator_of_notMem
      (show r ∉ Set.Iio s from fun (hrs : r < s) ↦ hr (lt_trans hrs hs)) f).symm

private lemma finite_setOf_le_measure_singleton {μ : Measure ℝ≥0} {t : ℝ≥0}
    (hμ : μ (Set.Iic t) < ∞) {ε : ℝ} (hε : 0 < ε) :
    {s ∈ Set.Iio t | ε ≤ (μ {s}).toReal}.Finite := by
  by_contra hinf
  let f := (Set.not_finite.mp hinf).natEmbedding
  have hf_inj : Function.Injective f := f.injective
  have hle_top : ∀ k : ℕ, μ {(f k : ℝ≥0)} ≠ ∞ := fun k ↦
    ((measure_mono (Set.singleton_subset_iff.mpr (f k).2.1.le)).trans_lt hμ).ne
  have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint ({(f i : ℝ≥0)} : Set ℝ≥0) {(f j : ℝ≥0)}) := by
    intro i j hij
    rw [Set.disjoint_singleton]
    exact fun h ↦ hij (hf_inj (Subtype.ext h))
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ (Set.Iic t)).toReal / ε)
  have hsum_le : (N : ℝ) * ε ≤ (μ (Set.Iic t)).toReal := by
    have hsum_eq : (∑ k ∈ Finset.range N, μ {(f k : ℝ≥0)}) =
        μ (⋃ k ∈ Finset.range N, {(f k : ℝ≥0)}) :=
      (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
        (fun _ _ ↦ measurableSet_singleton _)).symm
    have hsub : (⋃ k ∈ Finset.range N, {(f k : ℝ≥0)}) ⊆ Set.Iic t :=
      Set.iUnion₂_subset fun k _ ↦ Set.singleton_subset_iff.mpr (f k).2.1.le
    have hmeas_le : (∑ k ∈ Finset.range N, μ {(f k : ℝ≥0)}) ≤ μ (Set.Iic t) :=
      hsum_eq ▸ measure_mono hsub
    have hreal_le := ENNReal.toReal_mono hμ.ne hmeas_le
    rw [ENNReal.toReal_sum (fun k _ ↦ hle_top k)] at hreal_le
    have hterm : ∀ k ∈ Finset.range N, ε ≤ (μ {(f k : ℝ≥0)}).toReal :=
      fun k _ ↦ (f k).2.2
    have hsum_ge : (N : ℝ) * ε ≤ ∑ k ∈ Finset.range N, (μ {(f k : ℝ≥0)}).toReal := by
      simpa using Finset.sum_le_sum hterm
    exact hsum_ge.trans hreal_le
  have hlt : (μ (Set.Iic t)).toReal < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  linarith

private lemma tendsto_measure_singleton_nhdsLT {μ : Measure ℝ≥0} {t : ℝ≥0}
    (ht : 0 < t) (hμ : μ (Set.Iic t) < ∞) :
    Tendsto (fun s ↦ (μ {s}).toReal) (𝓝[<] t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : Set ℝ≥0 := {s ∈ Set.Iio t | ε ≤ (μ {s}).toReal}
  have hS_fin : S.Finite := finite_setOf_le_measure_singleton hμ hε
  have ha : ∃ a < t, ∀ s ∈ Set.Ioo a t, (μ {s}).toReal < ε := by
    by_cases hSne : S.Nonempty
    · let F := hS_fin.toFinset
      have hFne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hSne
      refine ⟨F.max' hFne, (Finset.max'_lt_iff F hFne).mpr fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · exact ((hS_fin.mem_toFinset).mp hs).1
      · by_contra hge
        push Not at hge
        have hsF : s ∈ F := (hS_fin.mem_toFinset).mpr ⟨hs.2, hge⟩
        exact (Finset.le_max' F s hsF).not_gt hs.1
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨0, ht, fun s hs ↦ ?_⟩
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨hs.2, hge⟩
      rw [hSne] at hsS
      exact hsS
  obtain ⟨a, hat, ha_lt⟩ := ha
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ha_lt s hs

/-- Pathwise left-limit convergence of the controlled surplus `X_s \to X_{t-}` as `s \uparrow t`
whenever `N_\gamma` is finite on `[0, t]` and `\nu` is left-continuous at `t` and bounded on
`[0, t]`. -/
theorem tendsto_surplus_nhdsLT {Nγ : Ω → Measure ℝ≥0} {X ν : ℝ≥0 → Ω → ℝ}
    {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω} (ht : 0 < t)
    (hN : (Nγ ω) (Set.Iic t) < ∞)
    (hν_meas : AEStronglyMeasurable (fun s ↦ ν s ω) ((Nγ ω).restrict (Set.Iic t)))
    (hν_lc : ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    (hν_bdd : ∃ M, ∀ s ∈ Set.Icc 0 t, |ν s ω| ≤ M)
    (hXc : ContinuousWithinAt Xc (Set.Iio t) t)
    (hX : ∀ s ≤ t, X s ω = Xc s - dividendProcess Nγ ν s ω) :
    Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 (surplusLeftLimit Nγ X ν t ω)) := by
  have hν_bdd' : ∃ M, ∀ s ∈ Set.Iic t, |ν s ω| ≤ M := by
    obtain ⟨M, hM⟩ := hν_bdd
    exact ⟨M, fun s hs ↦ hM s ⟨bot_le, hs⟩⟩
  have hint : IntegrableOn (fun s ↦ ν s ω) (Set.Iic t) (Nγ ω) :=
    integrableOn_Iic_of_bdd hN hν_meas hν_bdd'
  have heq_sub : surplusLeftLimit Nγ X ν t ω = Xc t - ∫ s in Set.Iio t, ν s ω ∂(Nγ ω) :=
    surplusLeftLimit_eq_sub_integral_Iio (hX t le_rfl) hN hν_meas hν_bdd'
  rw [heq_sub]
  have h1 : Tendsto (fun s ↦ Xc s - ∫ r in Set.Iio s, ν r ω ∂(Nγ ω)) (𝓝[<] t)
      (𝓝 (Xc t - ∫ r in Set.Iio t, ν r ω ∂(Nγ ω))) :=
    hXc.tendsto.sub (tendsto_integral_Iio_nhdsLT hint)
  have h2 : Tendsto (fun s ↦ ν s ω * ((Nγ ω) {s}).toReal) (𝓝[<] t) (𝓝 0) := by
    simpa using hν_lc.tendsto.mul (tendsto_measure_singleton_nhdsLT ht hN)
  have hsub : Tendsto
      (fun s ↦ (Xc s - ∫ r in Set.Iio s, ν r ω ∂(Nγ ω)) - ν s ω * ((Nγ ω) {s}).toReal)
      (𝓝[<] t) (𝓝 ((Xc t - ∫ r in Set.Iio t, ν r ω ∂(Nγ ω)) - 0)) :=
    h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hint_s : IntegrableOn (fun r ↦ ν r ω) (Set.Iic s) (Nγ ω) :=
    hint.mono_set (Set.Iic_subset_Iic.mpr (le_of_lt hs))
  rw [hX s (le_of_lt hs), dividendProcess_def, integral_Iic_eq_integral_Iio_add hint_s]
  ring

/-- Left-continuity of the pre-dividend surplus process `t \mapsto X_{t-}` on `[0, \infty)`. -/
theorem continuousWithinAt_Iio_surplusLeftLimit {Nγ : Ω → Measure ℝ≥0} {X ν : ℝ≥0 → Ω → ℝ}
    {Xc : ℝ≥0 → ℝ} {t : ℝ≥0} {ω : Ω}
    (hN : (Nγ ω) (Set.Iic t) < ∞)
    (hν_meas : AEStronglyMeasurable (fun s ↦ ν s ω) ((Nγ ω).restrict (Set.Iic t)))
    (hν_bdd : ∃ M, ∀ s ∈ Set.Icc 0 t, |ν s ω| ≤ M)
    (hXc : ContinuousWithinAt Xc (Set.Iio t) t)
    (hX : ∀ s ≤ t, X s ω = Xc s - dividendProcess Nγ ν s ω) :
    ContinuousWithinAt (fun s ↦ surplusLeftLimit Nγ X ν s ω) (Set.Iio t) t := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with rfl | _
  · simp [ContinuousWithinAt]
  · have hν_bdd' : ∃ M, ∀ s ∈ Set.Iic t, |ν s ω| ≤ M := by
      obtain ⟨M, hM⟩ := hν_bdd
      exact ⟨M, fun s hs ↦ hM s ⟨bot_le, hs⟩⟩
    have hint : IntegrableOn (fun s ↦ ν s ω) (Set.Iic t) (Nγ ω) :=
      integrableOn_Iic_of_bdd hN hν_meas hν_bdd'
    rw [ContinuousWithinAt,
      surplusLeftLimit_eq_sub_integral_Iio (hX t le_rfl) hN hν_meas hν_bdd']
    have h1 : Tendsto (fun s ↦ Xc s - ∫ r in Set.Iio s, ν r ω ∂(Nγ ω)) (𝓝[<] t)
        (𝓝 (Xc t - ∫ r in Set.Iio t, ν r ω ∂(Nγ ω))) :=
      hXc.tendsto.sub (tendsto_integral_Iio_nhdsLT hint)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    have hNs : (Nγ ω) (Set.Iic s) < ∞ :=
      (measure_mono (Set.Iic_subset_Iic.mpr hs.le)).trans_lt hN
    have hν_meas_s : AEStronglyMeasurable (fun r ↦ ν r ω) ((Nγ ω).restrict (Set.Iic s)) :=
      hν_meas.mono_measure (Measure.restrict_mono (Set.Iic_subset_Iic.mpr hs.le) le_rfl)
    have hν_bdd_s : ∃ M, ∀ r ∈ Set.Iic s, |ν r ω| ≤ M := by
      obtain ⟨M, hM⟩ := hν_bdd'
      exact ⟨M, fun r hr ↦ hM r (hr.trans hs.le)⟩
    exact (surplusLeftLimit_eq_sub_integral_Iio (hX s hs.le) hNs hν_meas_s hν_bdd_s).symm

/-- Right-continuity of the cumulative dividend process `t \mapsto L^\pi_t`. -/
theorem continuousWithinAt_Ioi_dividendProcess {Nγ : Ω → Measure ℝ≥0} {ν : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω}
    (hN : (Nγ ω) (Set.Iic (t + 1)) < ∞)
    (hν_meas : AEStronglyMeasurable (fun s ↦ ν s ω) ((Nγ ω).restrict (Set.Iic (t + 1))))
    (hν_bdd : ∃ M, ∀ s ∈ Set.Icc 0 (t + 1), |ν s ω| ≤ M) :
    ContinuousWithinAt (fun s ↦ dividendProcess Nγ ν s ω) (Set.Ioi t) t := by
  have hν_bdd' : ∃ M, ∀ s ∈ Set.Iic (t + 1), |ν s ω| ≤ M := by
    obtain ⟨M, hM⟩ := hν_bdd
    exact ⟨M, fun s hs ↦ hM s ⟨bot_le, hs⟩⟩
  have hf : IntegrableOn (fun s ↦ ν s ω) (Set.Iic (t + 1)) (Nγ ω) :=
    integrableOn_Iic_of_bdd hN hν_meas hν_bdd'
  let μ' : Measure ℝ≥0 := (Nγ ω).restrict (Set.Iic (t + 1))
  have h_eq : ∀ s ∈ Set.Ioo t (t + 1),
      dividendProcess Nγ ν s ω = ∫ r, (Set.Iic s).indicator (fun r ↦ ν r ω) r ∂μ' := by
    intro s hs
    have hsub : Set.Iic s ⊆ Set.Iic (t + 1) := Set.Iic_subset_Iic.mpr hs.2.le
    dsimp only [μ']
    rw [dividendProcess_def, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_eq_left.mpr hsub]
  have ht_eq : dividendProcess Nγ ν t ω = ∫ r, (Set.Iic t).indicator (fun r ↦ ν r ω) r ∂μ' := by
    have hsub : Set.Iic t ⊆ Set.Iic (t + 1) :=
      Set.Iic_subset_Iic.mpr (le_add_of_nonneg_right zero_le_one)
    dsimp only [μ']
    rw [dividendProcess_def, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_eq_left.mpr hsub]
  have h_dom : Tendsto (fun s ↦ ∫ r, (Set.Iic s).indicator (fun r ↦ ν r ω) r ∂μ') (𝓝[>] t)
      (𝓝 (∫ r, (Set.Iic t).indicator (fun r ↦ ν r ω) r ∂μ')) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖ν r ω‖)
      (.of_forall fun s ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
      (.of_forall fun s ↦ .of_forall fun r ↦ norm_indicator_le_norm_self _ r)
      hf.norm (.of_forall fun r ↦ ?_)
    by_cases hr : r ≤ t
    · rw [indicator_of_mem hr]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Set.indicator_of_mem (show r ∈ Set.Iic s from hr.trans (le_of_lt hs))
        (fun x ↦ ν x ω)).symm
    · rw [indicator_of_notMem hr]
      have htr : t < r := not_le.mp hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT htr] with s hs
      exact (Set.indicator_of_notMem (show r ∉ Set.Iic s from not_le.mpr hs.2)
        (fun x ↦ ν x ω)).symm
  rw [ContinuousWithinAt, ht_eq]
  refine h_dom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with s hs
  exact (h_eq s hs).symm

/-- For any locally finite realization `N_\gamma(\omega)`, the pre-dividend left-limit
`X_{t-}(\omega)` agrees with `X_t(\omega)` for Lebesgue-almost every `t \in \mathbb{R}_{\ge 0}`. -/
theorem ae_nnvolume_surplusLeftLimit_eq {Nγ : Ω → Measure ℝ≥0} {X ν : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hN : IsLocallyFiniteMeasure (Nγ ω)) :
    ∀ᵐ t ∂TauCeti.nnvolume, surplusLeftLimit Nγ X ν t ω = X t ω := by
  have := hN
  let A : Set ℝ≥0 := {t : ℝ≥0 | (Nγ ω) {t} ≠ 0}
  have hA_count : A.Countable := by
    have hsub : A ⊆ ⋃ n : ℕ, ⋃ k : ℕ,
        {t ∈ Set.Iio ((n : ℝ≥0) + 1) | (k : ℝ≥0∞)⁻¹ ≤ (Nγ ω) {t}} := by
      intro t ht
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have ht_lt : t < (n : ℝ≥0) + 1 := lt_of_le_of_lt hn (lt_add_one (n : ℝ≥0))
      have hpos : 0 < (Nγ ω) {t} := pos_iff_ne_zero.mpr ht
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, ht_lt, hk.le⟩⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ ?_)
    have hIic_eq : Set.Iic ((n : ℝ≥0) + 1) = Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1) := by
      ext x; simp
    have hfin_Iic : (Nγ ω) (Set.Iic ((n : ℝ≥0) + 1)) < ∞ := by
      rw [hIic_eq]
      exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1))).measure_lt_top
    by_contra hcount
    have hnotfin : ¬ {t ∈ Set.Iio ((n : ℝ≥0) + 1) | (k : ℝ≥0∞)⁻¹ ≤ (Nγ ω) {t}}.Finite :=
      fun hfin ↦ hcount hfin.countable
    let f := (Set.not_finite.mp hnotfin).natEmbedding
    have hf_inj : Function.Injective f := f.injective
    have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint ({(f i : ℝ≥0)} : Set ℝ≥0) {(f j : ℝ≥0)}) := by
      intro i j hij
      rw [Set.disjoint_singleton]
      exact fun h ↦ hij (hf_inj (Subtype.ext h))
    have hsum_eq : ∀ M : ℕ, (∑ m ∈ Finset.range M, (Nγ ω) {(f m : ℝ≥0)}) =
        (Nγ ω) (⋃ m ∈ Finset.range M, {(f m : ℝ≥0)}) := fun M ↦
      (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
        (fun _ _ ↦ measurableSet_singleton _)).symm
    have hmeas_le : ∀ M : ℕ, (M : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ≤
        (Nγ ω) (Set.Iic ((n : ℝ≥0) + 1)) := fun M ↦ by
      have h1 : (M : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ ≤
          ∑ m ∈ Finset.range M, (Nγ ω) {(f m : ℝ≥0)} := by
        simpa using Finset.sum_le_sum (fun m (_ : m ∈ Finset.range M) ↦ (f m).2.2)
      have h2 : (⋃ m ∈ Finset.range M, {(f m : ℝ≥0)}) ⊆ Set.Iic ((n : ℝ≥0) + 1) :=
        Set.iUnion₂_subset fun m _ ↦ Set.singleton_subset_iff.mpr (f m).2.1.le
      exact h1.trans ((hsum_eq M).symm ▸ measure_mono h2)
    have hne_top : (k : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hne_top hfin_Iic.ne
    exact (hM.trans_le (hmeas_le M)).false
  have hA_zero : TauCeti.nnvolume A = 0 := hA_count.measure_zero TauCeti.nnvolume
  filter_upwards [compl_mem_ae_iff.mpr hA_zero] with t ht
  have ht0 : (Nγ ω) {t} = 0 := not_not.mp ht
  rw [surplusLeftLimit_def, ht0, ENNReal.toReal_zero, mul_zero, add_zero]

/-! #### Controlled Surplus, Admissible Strategies, Ruin Time, and Value Function -/

/-- Controlled surplus SDE representation `(2.2)` driven by `(W, N_\gamma)` under control
`(u, \nu)`. -/
structure IsControlledSurplus (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (P : Measure Ω) (σ μ η x : ℝ)
    (u ν X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- `W` is a filtered pre-Brownian motion relative to `ℋ`. -/
  isFilteredBrownian : TauCeti.Probability.IsFilteredPreBrownianReal ℋ W P
  /-- The controlled surplus process `X` is `ℋ`-adapted. -/
  adapted : MeasureTheory.Adapted ℋ X
  /-- Pathwise SDE representation of `X_t` for `P`-almost every `\omega`. -/
  ae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X t ω = x +
      (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ) ∂TauCeti.nnvolume) +
      σ * isFilteredBrownian.localItoIntegral u t ω - dividendProcess Nγ ν t ω

/-- Any strongly predictable process taking values in `[0, 1]` belongs to
`TauCeti.LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_of_isStronglyPredictable_mem_Icc
    (ℋ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {u : ℝ≥0 → Ω → ℝ}
    (hu_pred : MeasureTheory.IsStronglyPredictable ℋ u)
    (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.LocallyBrownianIntegrable ℋ P u := by
  refine ⟨hu_pred, .of_forall fun ω T ↦ ?_⟩
  have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.comap_volume_restrict_Ioc T, isFiniteMeasure_restrict, ← TauCeti.nnvolume_def,
      TauCeti.nnvolume_Ioc]
    exact ENNReal.coe_ne_top
  have hsm_prod : StronglyMeasurable (Function.uncurry u) := hu_pred.mono ℋ.predictable_le_prod
  have hsm_t : StronglyMeasurable (fun t : ℝ≥0 ↦ u t ω) :=
    hsm_prod.comp_measurable (measurable_id.prodMk measurable_const)
  refine MemLp.of_bound hsm_t.aestronglyMeasurable 1 (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(hu_mem t ω).1], (hu_mem t ω).2⟩

/-- First time of bankruptcy `\tau^\pi = \inf \{t > 0 : X^\pi_t < 0\}` in
`WithTop \mathbb{R}_{\ge 0}` (taking value `\top` when the surplus remains nonnegative for all
`t > 0`). -/
def ruinTime (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ (t : ℝ≥0) (_ : 0 < t ∧ X t ω < 0), (t : WithTop ℝ≥0)

/-- Definitional unfolding lemma for `ruinTime`. -/
theorem ruinTime_def (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ruinTime X ω = ⨅ (t : ℝ≥0) (_ : 0 < t ∧ X t ω < 0), (t : WithTop ℝ≥0) := rfl

/-- If `X_t(\omega) < 0` at some `t > 0`, then `\tau^\pi(\omega) \le t`. -/
theorem ruinTime_le_of_lt {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} (ht : 0 < t) (hX : X t ω < 0) :
    ruinTime X ω ≤ (t : WithTop ℝ≥0) := iInf₂_le t ⟨ht, hX⟩

/-- Strict positivity prior to ruin implies `X_t(\omega) \ge 0` for all
`0 < t < \tau^\pi(\omega)`. -/
theorem nonneg_of_lt_ruinTime {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (ht : 0 < t) (ht_ruin : (t : WithTop ℝ≥0) < ruinTime X ω) : 0 ≤ X t ω := by
  by_contra hlt; push Not at hlt
  exact (ruinTime_le_of_lt ht hlt).not_gt ht_ruin

/-- Ruin never occurs (`\tau^\pi(\omega) = \top`) if and only if `X_t(\omega) \ge 0` for all
`t > 0`. -/
theorem ruinTime_eq_top_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω} :
    ruinTime X ω = ⊤ ↔ ∀ t : ℝ≥0, 0 < t → 0 ≤ X t ω := by
  constructor
  · intro htop t ht
    by_contra hlt; push Not at hlt
    have hle := ruinTime_le_of_lt ht hlt
    rw [htop] at hle
    exact (WithTop.coe_lt_top t).not_ge hle
  · intro hnonneg
    rw [ruinTime_def, eq_top_iff]
    exact le_iInf₂ fun t ht ↦ absurd ht.2 (not_lt.mpr (hnonneg t ht.1))

/-- Admissible periodic-classical strategy `\pi = (u^\pi, L^\pi)` with associated controlled
surplus `X^\pi`: `u^\pi` is strongly predictable and `[0, 1]`-valued, `\nu^\pi` is adapted,
nonnegative, and left-continuous, `X^\pi` solves the controlled SDE, and dividend payouts do not
exceed the pre-dividend surplus `X^\pi_{t-}` up to bankruptcy. -/
structure IsAdmissibleStrategy (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (P : Measure Ω) (σ μ η x : ℝ)
    (u ν X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The proportional retention process `u` is strongly predictable. -/
  stronglyPredictable_u : MeasureTheory.IsStronglyPredictable ℋ u
  /-- The proportional retention fraction stays in `[0, 1]`. -/
  u_mem_Icc : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1
  /-- The dividend payout rate process `\nu` is `ℋ`-adapted. -/
  adapted_ν : MeasureTheory.Adapted ℋ ν
  /-- Sample paths of `\nu` are left-continuous on `[0, \infty)`. -/
  leftContinuous_ν : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t
  /-- Dividend payouts are nonnegative. -/
  nonneg_ν : ∀ t ω, 0 ≤ ν t ω
  /-- `X` evolves according to the controlled surplus SDE `(2.2)`. -/
  controlledSurplus : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X
  /-- Prior to bankruptcy, dividend payouts do not exceed pre-dividend surplus `X_{t-}`. -/
  ae_ν_le_surplusLeftLimit : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ ruinTime X ω → ν t ω ≤ surplusLeftLimit Nγ X ν t ω

/-- Unfolding equivalence for `IsAdmissibleStrategy`. -/
theorem isAdmissibleStrategy_iff (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (P : Measure Ω) (σ μ η x : ℝ)
    (u ν X : ℝ≥0 → Ω → ℝ) :
    IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X ↔
      MeasureTheory.IsStronglyPredictable ℋ u ∧
      (∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      MeasureTheory.Adapted ℋ ν ∧
      (∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) ∧
      (∀ t ω, 0 ≤ ν t ω) ∧
      IsControlledSurplus ℋ W Nγ P σ μ η x u ν X ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) ≤ ruinTime X ω → ν t ω ≤ surplusLeftLimit Nγ X ν t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Expected net present value `V^\pi(x)` of discounted periodic dividends paid up to bankruptcy. -/
def expectedNpv (δ : ℝ) (Nγ : Ω → Measure ℝ≥0) (ν X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, (∫ t in {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω},
    Real.exp (-δ * (t : ℝ)) * ν t ω ∂(Nγ ω)) ∂P

/-- Definitional unfolding lemma for `expectedNpv`. -/
theorem expectedNpv_def (δ : ℝ) (Nγ : Ω → Measure ℝ≥0) (ν X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    expectedNpv δ Nγ ν X P =
      ∫ ω, (∫ t in {t : ℝ≥0 | 0 < t ∧ (t : WithTop ℝ≥0) ≤ ruinTime X ω},
        Real.exp (-δ * (t : ℝ)) * ν t ω ∂(Nγ ω)) ∂P := rfl

/-- Expected NPV is nonnegative for any strategy with nonnegative dividend payouts. -/
theorem expectedNpv_nonneg (δ : ℝ) (Nγ : Ω → Measure ℝ≥0) {ν X : ℝ≥0 → Ω → ℝ}
    (P : Measure Ω) (hν : ∀ t ω, 0 ≤ ν t ω) : 0 ≤ expectedNpv δ Nγ ν X P := by
  rw [expectedNpv_def]
  exact integral_nonneg fun ω ↦ integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hν t ω)

/-- Optimal value function `V(x)` maximizing expected NPV over all admissible strategies. -/
def valueFunction (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (Nγ : Ω → Measure ℝ≥0)
    (P : Measure Ω) (δ σ μ η x : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ u ν X, IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X ∧
    val = expectedNpv δ Nγ ν X P}

/-- Definitional unfolding lemma for `valueFunction`. -/
theorem valueFunction_def (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (Nγ : Ω → Measure ℝ≥0)
    (P : Measure Ω) (δ σ μ η x : ℝ) :
    valueFunction ℋ W Nγ P δ σ μ η x =
      sSup {val : ℝ | ∃ u ν X, IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X ∧
        val = expectedNpv δ Nγ ν X P} := rfl

/-- Existence of an admissible zero-dividend, zero-retention strategy for every initial surplus
`x \ge 0` on a Brownian--Poisson setup. -/
theorem exists_isAdmissibleStrategy {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ u ν X, IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X := by
  let u : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let ν : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ x + (η - μ) * (t : ℝ)
  refine ⟨u, ν, X, ?_⟩
  have hIto0 : hSetup.isFilteredBrownian.localItoIntegral u ≡ᵐ[P] 0 :=
    hSetup.isFilteredBrownian.localItoIntegral_zero_indist hSetup.ae_continuous_W
  have hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X := by
    refine ⟨hSetup.isFilteredBrownian, fun _ ↦ measurable_const, ?_⟩
    filter_upwards [hIto0] with ω hω t
    have hdrift : (∫ _ in Set.Ioc (0 : ℝ≥0) t, (η - (1 - (0 : ℝ)) * μ) ∂TauCeti.nnvolume) =
        (η - μ) * (t : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero]
      simp [mul_comm]
    have hdiv : dividendProcess Nγ ν t ω = 0 := by simp [dividendProcess, ν]
    rw [hdrift, hω t]
    simp [X, hdiv]
  refine ⟨stronglyMeasurable_const, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    adapted_const ℋ _, fun _ _ ↦ continuousWithinAt_const, fun _ _ ↦ le_rfl, hCS, ?_⟩
  refine .of_forall fun ω t ht_ruin ↦ ?_
  have hsurp : surplusLeftLimit Nγ X ν t ω = x + (η - μ) * (t : ℝ) := by
    simp [surplusLeftLimit, X, ν]
  rw [hsurp]
  change (0 : ℝ) ≤ X t ω
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t) with rfl | ht_pos
  · simpa [X] using hx
  · have htend : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ≥0) + 2))) atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub tendsto_one_div_add_two_atTop_nhds_zero
      have h2 : Tendsto (fun n : ℕ ↦ (t : ℝ) * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 ((t : ℝ) * 1)) :=
        tendsto_const_nhds.mul h1
      have h_eq : (fun n : ℕ ↦ ((t * (1 - 1 / ((n : ℝ≥0) + 2)) : ℝ≥0) : ℝ)) =
          (fun n : ℕ ↦ (t : ℝ) * (1 - 1 / ((n : ℝ) + 2))) := by
        ext n
        have hle : ((n : ℝ≥0) + 2)⁻¹ ≤ (1 : ℝ≥0) :=
          inv_le_one_of_one_le₀ (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2))
        simp [NNReal.coe_sub hle]
      rw [h_eq]
      simpa using h2
    have hcontX : Continuous (fun s : ℝ≥0 ↦ X s ω) :=
      continuous_const.add (continuous_const.mul NNReal.continuous_coe)
    have hcomp : Tendsto (fun n : ℕ ↦ X (t * (1 - 1 / ((n : ℝ≥0) + 2))) ω) atTop (𝓝 (X t ω)) :=
      hcontX.continuousAt.tendsto.comp htend
    refine ge_of_tendsto' hcomp fun n ↦ ?_
    have hn_pos : (0 : ℝ≥0) < (n : ℝ≥0) + 2 := by positivity
    have hn_gt : (1 : ℝ≥0) < (n : ℝ≥0) + 2 := by
      exact_mod_cast (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have hs_pos : 0 < t * (1 - 1 / ((n : ℝ≥0) + 2)) :=
      mul_pos ht_pos (tsub_pos_of_lt ((div_lt_one hn_pos).mpr hn_gt))
    have hs_lt : t * (1 - 1 / ((n : ℝ≥0) + 2)) < t :=
      mul_lt_of_lt_one_right ht_pos (tsub_lt_self zero_lt_one (by positivity))
    exact nonneg_of_lt_ruinTime hs_pos ((WithTop.coe_lt_coe.mpr hs_lt).trans_le ht_ruin)

/-- Nonnegativity of the value function `V(x) \ge 0` for all `x \ge 0`. -/
theorem valueFunction_nonneg {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {P : Measure Ω} (δ σ μ η x : ℝ) :
    0 ≤ valueFunction ℋ W Nγ P δ σ μ η x := by
  rw [valueFunction_def]
  exact Real.sSup_nonneg
    (by rintro val ⟨u, ν, X, hAdm, rfl⟩; exact expectedNpv_nonneg δ Nγ P hAdm.nonneg_ν)

/-- Periodic-classical barrier strategy `(u^{b_\gamma}, L^{b_\gamma})` associated with a candidate
value function `v` and thresholds `x_\gamma, b_\gamma` (`(2.13)`–`(2.14)`). -/
structure IsPeriodicBarrierStrategy (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (P : Measure Ω) (σ μ η x : ℝ) (v : ℝ → ℝ) (xγ bγ : ℝ)
    (u ν X : ℝ≥0 → Ω → ℝ) : Prop where
  /-- The periodic barrier strategy is admissible. -/
  isAdmissible : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X
  /-- When the pre-dividend surplus `X_{t-}` is positive, `u_t` equals the feedback policy
  `u^*(X_{t-})`. -/
  ae_u_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < surplusLeftLimit Nγ X ν t ω →
    u t ω = optimalRetentionFeedback σ μ v xγ (surplusLeftLimit Nγ X ν t ω)
  /-- Dividend payouts at arrival times follow `\nu_t = \max(X_{t-} - b_\gamma, 0)`. -/
  ae_ν_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    ν t ω = max (surplusLeftLimit Nγ X ν t ω - bγ) 0

/-- Unfolding equivalence for `IsPeriodicBarrierStrategy`. -/
theorem isPeriodicBarrierStrategy_iff (ℋ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (Nγ : Ω → Measure ℝ≥0) (P : Measure Ω) (σ μ η x : ℝ) (v : ℝ → ℝ) (xγ bγ : ℝ)
    (u ν X : ℝ≥0 → Ω → ℝ) :
    IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u ν X ↔
      IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < surplusLeftLimit Nγ X ν t ω →
        u t ω = optimalRetentionFeedback σ μ v xγ (surplusLeftLimit Nγ X ν t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ν t ω = max (surplusLeftLimit Nγ X ν t ω - bγ) 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Composing an `ℋ`-adapted left-continuous process with a continuous function yields a strongly
predictable process. -/
theorem isStronglyPredictable_leftContinuous_comp (ℋ : Filtration ℝ≥0 mΩ)
    {Y : ℝ≥0 → Ω → ℝ} (hY_adapt : MeasureTheory.Adapted ℋ Y)
    (hY_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Iio t) t)
    {g : ℝ → ℝ} (hg : Continuous g) :
    MeasureTheory.IsStronglyPredictable ℋ (fun t ω ↦ g (Y t ω)) := by
  have had : MeasureTheory.StronglyAdapted ℋ (fun t ω ↦ g (Y t ω)) := fun t ↦
    (hg.measurable.comp (hY_adapt t)).stronglyMeasurable
  exact had.isStronglyPredictable_of_isLeftContinuous fun ω t ↦
    hg.continuousAt.comp_continuousWithinAt (hY_lc ω t)

/-- The barrier dividend payout rate `\max(Y_t - b_\gamma, 0)` of an `ℋ`-adapted left-continuous
process `Y` is strongly predictable. -/
theorem isStronglyPredictable_barrierDividend (ℋ : Filtration ℝ≥0 mΩ)
    {Y : ℝ≥0 → Ω → ℝ} (hY_adapt : MeasureTheory.Adapted ℋ Y)
    (hY_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Iio t) t) (bγ : ℝ) :
    MeasureTheory.IsStronglyPredictable ℋ (fun t ω ↦ max (Y t ω - bγ) 0) :=
  isStronglyPredictable_leftContinuous_comp ℋ hY_adapt hY_lc
    ((continuous_id.sub continuous_const).max continuous_const)

end StochasticModel

end Papers.arxiv_2312_17131
