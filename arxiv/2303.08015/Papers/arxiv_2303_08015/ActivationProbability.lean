module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuting Fang, Stuart T. Johnston, Matt
   Faria, Xinyu Huang, Andrew W. Eckford, Jamie Evans, "Molecular Communication for Quorum
   Sensing Inspired Cooperative Drug Delivery", arXiv:2303.08015 (v1),
   https://arxiv.org/abs/2303.08015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2303_08015.ChannelResponse
public import Papers.arxiv_2303_08015.SphericalCoordinates3D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Quorum-Sensing Activation Probability via Point-Process Laplace Functionals

Formalization under standard Lean axioms of the expected activation probability of a
bacterium-based nanomachine (B-NM) under quorum-sensing (QS) molecular communication in
three-dimensional Euclidean space `ℝ³`, following Section IV and Appendix C of Fang et al.
(`arXiv:2303.08015v1`).

## Main declarations

* `Papers.arxiv_2303_08015.effectiveDensity`,
  `Papers.arxiv_2303_08015.effectiveDensity_def`,
  `Papers.arxiv_2303_08015.effectiveDensity_eq`,
  `Papers.arxiv_2303_08015.effectiveDensity_nonneg`,
  `Papers.arxiv_2303_08015.effectiveDensity_mono`: effective residual B-NM spatial density
  `(λ * (4 / 3) * π * R₁ ^ 3 - 1) / ((4 / 3) * π * R₁ ^ 3)`, nonnegativity, and monotonicity.
* `Papers.arxiv_2303_08015.poissonTail`,
  `Papers.arxiv_2303_08015.poissonTail_def`,
  `Papers.arxiv_2303_08015.poissonTail_zero`,
  `Papers.arxiv_2303_08015.poissonTail_anti_left`,
  `Papers.arxiv_2303_08015.poissonTail_mono_right`,
  `Papers.arxiv_2303_08015.poissonTail_nonneg`,
  `Papers.arxiv_2303_08015.poissonTail_le_one`,
  `Papers.arxiv_2303_08015.hasLaw_poissonMeasure_prob_ge`: upper Poisson tail probability
  `1 - ∑_{n < η} e^{-μ} μ^n / n!`, its antitonicity in `η`, monotonicity in `μ` via telescoping
  derivative, unit-interval bounds, and identification with `P {ω | η ≤ Y ω}`.
* `Papers.arxiv_2303_08015.passiveOffDiagKernel`,
  `Papers.arxiv_2303_08015.passiveOffDiagKernel_def`,
  `Papers.arxiv_2303_08015.passiveOffDiagKernel_nonneg`,
  `Papers.arxiv_2303_08015.measurable_passiveOffDiagKernel`,
  `Papers.arxiv_2303_08015.integrableOn_passiveOffDiagKernel_ball`: off-diagonal passive QS
  kernel, measurability, and 3D ball integrability.
* `Papers.arxiv_2303_08015.aggMeanObs`,
  `Papers.arxiv_2303_08015.aggMeanObs_def`,
  `Papers.arxiv_2303_08015.aggMeanObs_nonneg`,
  `Papers.arxiv_2303_08015.measurable_aggMeanObs`,
  `Papers.arxiv_2303_08015.integral_aggMeanObs`: conditional mean QS molecule observation
  combining self-emission response and Poisson shot noise from surrounding B-NMs.
* `Papers.arxiv_2303_08015.aggObsLaplace`,
  `Papers.arxiv_2303_08015.aggObsLaplace_def`,
  `Papers.arxiv_2303_08015.aggObsLaplace_eq_of_norm_eq`: 3D spherical-coordinate Laplace
  functional of the conditional mean QS observation and radial invariance.
* `Papers.arxiv_2303_08015.expectedActivationProb`,
  `Papers.arxiv_2303_08015.expectedActivationProb_def`,
  `Papers.arxiv_2303_08015.expectedActivationProb_zero`,
  `Papers.arxiv_2303_08015.expectedActivationProb_eq_of_norm_eq`: expected activation
  probability expressed via iterated derivatives of the Laplace functional at `-1`.
* `Papers.arxiv_2303_08015.aggObsLaplace_eq_expectation`,
  `Papers.arxiv_2303_08015.lem_prob_expectedActivationProb`,
  `Papers.arxiv_2303_08015.expectedActivationProb_eq_poissonLaw_integral`,
  `Papers.arxiv_2303_08015.expectedActivationProb_nonneg`,
  `Papers.arxiv_2303_08015.expectedActivationProb_le_one`,
  `Papers.arxiv_2303_08015.expectedActivationProb_anti_threshold`,
  `Papers.arxiv_2303_08015.expectedActivationProb_one`,
  `Papers.arxiv_2303_08015.expectedActivationProb_lt_one_of_pos`,
  `Papers.arxiv_2303_08015.expectedActivationProb_pos_of_pos`: PGFL identity for `aggObsLaplace`,
  main expected activation probability identity via differentiation under the integral sign,
  canonical `poissonLaw` representation, `[0, 1]` bounds, and threshold antitonicity.

## Source correspondence

* `QS_drugDelivery_Final_arXiv.tex` (Section IV & Appendix C):
  - Eq. (7) and Appendix C Eqs. (21)–(24): `effectiveDensity`, `passiveOffDiagKernel`,
    `aggMeanObs`, `aggObsLaplace`, `aggObsLaplace_eq_expectation`.
  - `\label{lem:prob}`, Eq. (6), and Appendix C Eqs. (19)–(20): `poissonTail`,
    `hasLaw_poissonMeasure_prob_ge`, `expectedActivationProb`, `lem_prob_expectedActivationProb`.

## Formalization Notes

* None for the formalized identities under the Poisson-count and effective residual-density
  Poisson point process model of Section IV and Appendix C.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_08015

/-! ### Effective residual B-NM density and upper Poisson tail -/

/-- Effective residual spatial density of surrounding B-NMs in a ball of radius `R₁` after
accounting for a fixed B-NM at `x_i` under nominal density `lam`. -/
@[expose]
def effectiveDensity (lam R₁ : ℝ) : ℝ :=
  (lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) - 1) / ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3)

/-- Unfolding lemma for `effectiveDensity`. -/
theorem effectiveDensity_def (lam R₁ : ℝ) :
    effectiveDensity lam R₁ =
      (lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) - 1) / ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) :=
  rfl

/-- Equivalent difference form of `effectiveDensity` for `0 < R₁`. -/
theorem effectiveDensity_eq {lam R₁ : ℝ} (hR : 0 < R₁) :
    effectiveDensity lam R₁ = lam - 1 / ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) := by
  rw [effectiveDensity_def]
  have hvol : (4 / 3 : ℝ) * Real.pi * R₁ ^ 3 ≠ 0 := by positivity
  field_simp [hvol]

/-- Nonnegativity of `effectiveDensity` when `0 < R₁` and `1 ≤ lam * ((4 / 3) * π * R₁ ^ 3)`. -/
theorem effectiveDensity_nonneg {lam R₁ : ℝ} (hR : 0 < R₁)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3)) :
    0 ≤ effectiveDensity lam R₁ := by
  rw [effectiveDensity_def]
  exact div_nonneg (sub_nonneg.mpr hlam) (by positivity)

/-- Monotonicity of `effectiveDensity` in the nominal density `lam` for `0 < R₁`. -/
theorem effectiveDensity_mono {lam₁ lam₂ R₁ : ℝ} (hR : 0 < R₁) (hlam : lam₁ ≤ lam₂) :
    effectiveDensity lam₁ R₁ ≤ effectiveDensity lam₂ R₁ := by
  rw [effectiveDensity_eq hR, effectiveDensity_eq hR]
  exact sub_le_sub_right hlam _

/-- Strict upper bound `effectiveDensity lam R₁ < lam` for `0 < R₁`. -/
theorem effectiveDensity_lt_lam (lam : ℝ) {R₁ : ℝ} (hR : 0 < R₁) :
    effectiveDensity lam R₁ < lam := by
  rw [effectiveDensity_eq hR]
  have hpos : 0 < 1 / ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3) := by positivity
  linarith

/-- Upper tail probability `P(Y ≥ η) = 1 - ∑_{n < η} e^{-μ} μ ^ n / n!` of a Poisson distribution
with mean `μ`. -/
@[expose]
def poissonTail (η : ℕ) (μ : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * Real.exp (-μ) * μ ^ n)

/-- Unfolding lemma for `poissonTail`. -/
theorem poissonTail_def (η : ℕ) (μ : ℝ) :
    poissonTail η μ =
      1 - ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * Real.exp (-μ) * μ ^ n) :=
  rfl

/-- At threshold `η = 0`, `poissonTail 0 μ` equals `1`. -/
@[simp]
theorem poissonTail_zero (μ : ℝ) : poissonTail 0 μ = 1 := by
  simp [poissonTail_def]

/-- Antitonicity of `poissonTail` in the integer threshold `η` for `0 ≤ μ`. -/
theorem poissonTail_anti_left {η₁ η₂ : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hη : η₁ ≤ η₂) :
    poissonTail η₂ μ ≤ poissonTail η₁ μ := by
  rw [poissonTail_def, poissonTail_def]
  exact sub_le_sub_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hη) (fun _ _ _ ↦ by positivity)) 1

private lemma hasDerivAt_poissonTail_succ (k : ℕ) (μ : ℝ) :
    HasDerivAt (poissonTail (k + 1)) (Real.exp (-μ) * μ ^ k / (k.factorial : ℝ)) μ := by
  let g : ℕ → ℝ → ℝ := fun n x ↦ (n.factorial : ℝ)⁻¹ * Real.exp (-x) * x ^ n
  let h : ℕ → ℝ → ℝ := fun n x ↦ Nat.rec 0 (fun m _ ↦ g m x) n
  have hg_deriv : ∀ n : ℕ, HasDerivAt (g n) (h n μ - g n μ) μ := by
    intro n
    cases n with
    | zero =>
      have h0 : g 0 = fun x : ℝ ↦ Real.exp (-x) := by ext x; simp [g]
      rw [h0]
      refine ((hasDerivAt_neg μ).exp).congr_deriv ?_
      simp [g, h]
    | succ m =>
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-μ)) μ := by
        simpa using (hasDerivAt_neg μ).exp
      have hcmul := (hexp.mul (hasDerivAt_pow (m + 1) μ)).const_mul (((m + 1).factorial : ℝ)⁻¹)
      have hgm : HasDerivAt (g (m + 1))
          (((m + 1).factorial : ℝ)⁻¹ *
            (-Real.exp (-μ) * μ ^ (m + 1) +
              Real.exp (-μ) * (((m + 1 : ℕ) : ℝ) * μ ^ m))) μ := by
        convert hcmul using 1
        · ext y
          simp [g, mul_assoc]
        · simp
      refine hgm.congr_deriv ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      dsimp only [h, g]; rw [hfac]; field_simp [hm1]; ring
  have hsum_deriv := HasDerivAt.fun_sum (fun n (_ : n ∈ Finset.range (k + 1)) ↦ hg_deriv n)
  have htele : ∑ n ∈ Finset.range (k + 1), (h n μ - g n μ) = -g k μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ]; simp [h]
  have htail : HasDerivAt (poissonTail (k + 1)) (0 - (-g k μ)) μ := by
    have hsub := (hasDerivAt_const μ (1 : ℝ)).sub hsum_deriv
    rwa [htele] at hsub
  refine htail.congr_deriv ?_
  dsimp only [g]; ring

/-- Monotonicity of `poissonTail η` in the mean parameter `μ` on `[0, ∞)`. -/
theorem poissonTail_mono_right (η : ℕ) : MonotoneOn (poissonTail η) (Set.Ici 0) := by
  cases η with
  | zero =>
    intro x _ y _ _
    simp [poissonTail_zero]
  | succ k =>
    have hdiff : Differentiable ℝ (poissonTail (k + 1)) :=
      fun μ ↦ (hasDerivAt_poissonTail_succ k μ).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hdiff.continuous.continuousOn hdiff.differentiableOn ?_
    intro μ hμ
    rw [interior_Ici] at hμ
    rw [(hasDerivAt_poissonTail_succ k μ).deriv]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hμ.le _)) (Nat.cast_nonneg _)

/-- Nonnegativity of `poissonTail η μ` for `0 ≤ μ`. -/
theorem poissonTail_nonneg (η : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ poissonTail η μ := by
  have hzero : 0 ≤ poissonTail η 0 := by
    cases η with
    | zero => rw [poissonTail_zero]; exact zero_le_one
    | succ k =>
      rw [poissonTail_def, Finset.sum_range_succ']
      simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
        Nat.factorial_zero, Nat.cast_one, inv_one, neg_zero, Real.exp_zero, pow_zero, mul_one]
      norm_num
  exact hzero.trans (poissonTail_mono_right η (Set.mem_Ici.mpr le_rfl) hμ hμ)

/-- Upper bound `poissonTail η μ ≤ 1` for `0 ≤ μ`. -/
theorem poissonTail_le_one (η : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : poissonTail η μ ≤ 1 := by
  rw [poissonTail_def]
  exact sub_le_self 1 (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Upper tail probability of a Poisson random variable `Y` with law `poissonMeasure r`. -/
theorem hasLaw_poissonMeasure_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℕ} {r : ℝ≥0}
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.poissonMeasure r) P) (η : ℕ) :
    P.real {ω | η ≤ Y ω} = poissonTail η (r : ℝ) := by
  have hpre : {ω | η ≤ Y ω} = Y ⁻¹' Set.Ici η := rfl
  have hmIci : MeasurableSet (Set.Ici η) := MeasurableSet.of_discrete
  rw [hpre, Measure.real_def, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hmIci,
    hY.map_eq, ← Measure.real_def]
  have hcompl : (Set.Ici η : Set ℕ)ᶜ = (Finset.range η : Set ℕ) := by ext n; simp
  have hcomp_eq : (ProbabilityTheory.poissonMeasure r).real (Set.Ici η) =
      1 - (ProbabilityTheory.poissonMeasure r).real (Set.Ici η)ᶜ := by
    have hc := measureReal_compl (μ := ProbabilityTheory.poissonMeasure r) hmIci
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one] at hc ⊢
    linarith
  have huni : (Finset.range η : Set ℕ) = ⋃ n ∈ Finset.range η, ({n} : Set ℕ) := by
    ext n; simp
  have hsum_eq : (ProbabilityTheory.poissonMeasure r).real (Finset.range η : Set ℕ) =
      ∑ n ∈ Finset.range η, (ProbabilityTheory.poissonMeasure r).real {n} := by
    simp only [Measure.real_def]
    rw [huni, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rw [hcomp_eq, hcompl, hsum_eq, poissonTail_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ProbabilityTheory.poissonMeasure_real_singleton]
  ring

/-! ### Off-diagonal passive kernel and aggregate mean observation -/

/-- Off-diagonal passive QS steady-state channel kernel between receiver center `x_i` and
transmitter location `x`, vanishing at `x = x_i`. -/
@[expose]
def passiveOffDiagKernel (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if x = x_i then 0 else passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x

/-- Unfolding lemma for `passiveOffDiagKernel`. -/
theorem passiveOffDiagKernel_def (R₀ q_QS D_QS k_QS : ℝ)
    (x_i x : EuclideanSpace ℝ (Fin 3)) :
    passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x =
      if x = x_i then 0 else passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x :=
  rfl

/-- Evaluation of `passiveOffDiagKernel` on the diagonal `x = x_i`. -/
@[simp]
theorem passiveOffDiagKernel_self (R₀ q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x_i = 0 := by
  rw [passiveOffDiagKernel_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Evaluation of `passiveOffDiagKernel` off the diagonal `x ≠ x_i`. -/
theorem passiveOffDiagKernel_of_ne {R₀ q_QS D_QS k_QS : ℝ}
    {x_i x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x_i) :
    passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x =
      passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x := by
  rw [passiveOffDiagKernel_def]
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- Nonnegativity of `passiveOffDiagKernel` for nonnegative physical parameters. -/
theorem passiveOffDiagKernel_nonneg {R₀ q_QS D_QS : ℝ} (k_QS : ℝ)
    (x_i x : EuclideanSpace ℝ (Fin 3)) (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 ≤ D_QS) :
    0 ≤ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x := by
  rw [passiveOffDiagKernel_def]
  split_ifs
  · exact le_rfl
  · exact passiveContinuousKernel_nonneg k_QS x_i x hR hq hD

/-- Measurability of `passiveOffDiagKernel` in the transmitter location `x`. -/
@[fun_prop]
theorem measurable_passiveOffDiagKernel (R₀ q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    Measurable fun x ↦ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x := by
  simp only [passiveOffDiagKernel_def, passiveContinuousKernel_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

/-- Integrability of `passiveOffDiagKernel` over `Metric.ball 0 R₁` via the weakly singular
inverse-norm bound `‖x_i - x‖ ^ (-1 : ℝ)`. -/
theorem integrableOn_passiveOffDiagKernel_ball {R₀ q_QS D_QS k_QS : ℝ}
    (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 ≤ k_QS)
    (x_i : EuclideanSpace ℝ (Fin 3)) (R₁ : ℝ) :
    MeasureTheory.IntegrableOn
      (fun x ↦ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
  let _ := hk
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.ball x_i (R₁ + ‖x_i‖) := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    calc
      dist x x_i ≤ dist x 0 + dist 0 x_i := dist_triangle x 0 x_i
      _ < R₁ + ‖x_i‖ := by rw [dist_zero_left]; exact add_lt_add_of_lt_of_le hx le_rfl
  have hrpow_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x_i - x‖ ^ (-1 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball
      (by simp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < -1) x_i).mono_set hsub
  set C : ℝ := q_QS * R₀ ^ 3 / (3 * D_QS)
  have hC : 0 ≤ C := by positivity
  refine (hrpow_ball.const_mul C).mono'
    (measurable_passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (passiveOffDiagKernel_nonneg k_QS x_i x hR hq hD.le)]
  by_cases hx : x = x_i
  · rw [passiveOffDiagKernel_def]; split_ifs; positivity
  · rw [passiveOffDiagKernel_of_ne hx, passiveContinuousKernel_def, Real.rpow_neg_one]
    have hexp : Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x_i - x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (by nlinarith [Real.sqrt_nonneg (k_QS / D_QS), norm_nonneg (x_i - x)])
    calc
      Real.exp (-Real.sqrt (k_QS / D_QS) * ‖x_i - x‖) * q_QS * R₀ ^ 3 /
          (3 * D_QS * ‖x_i - x‖)
        ≤ 1 * q_QS * R₀ ^ 3 / (3 * D_QS * ‖x_i - x‖) := by gcongr
      _ = C * ‖x_i - x‖⁻¹ := by dsimp only [C]; ring

private lemma measurable_integral_of_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable fun μ : Measure X ↦ ∫ x, f x ∂μ := by
  let fp : X → ℝ := fun x ↦ max (f x) 0
  let fn : X → ℝ := fun x ↦ max (-f x) 0
  let Ip : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, ENNReal.ofReal (fp x) ∂μ
  let In : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, ENNReal.ofReal (fn x) ∂μ
  have hIp : Measurable Ip := Measure.measurable_lintegral (hf.max measurable_const).ennreal_ofReal
  have hIn : Measurable In :=
    Measure.measurable_lintegral (hf.neg.max measurable_const).ennreal_ofReal
  let S : Set (Measure X) := {μ | Ip μ < ⊤ ∧ In μ < ⊤}
  have hS : MeasurableSet S :=
    (measurableSet_lt hIp measurable_const).inter (measurableSet_lt hIn measurable_const)
  have heq : (fun μ : Measure X ↦ ∫ x, f x ∂μ) =
      S.indicator fun μ ↦ (Ip μ).toReal - (In μ).toReal := by
    ext μ
    have hnorm (x : X) : ‖f x‖ₑ = ENNReal.ofReal (fp x) + ENNReal.ofReal (fn x) := by
      rcases le_total 0 (f x) with hx | hx
      · have hfx : ‖f x‖ₑ = ENNReal.ofReal (f x) := by rw [← ofReal_norm, Real.norm_of_nonneg hx]
        simp [fp, fn, hx, hfx]
      · have hfx : ‖f x‖ₑ = ENNReal.ofReal (-f x) := by rw [← ofReal_norm, Real.norm_of_nonpos hx]
        simp [fp, fn, hx, hfx]
    have hlint_norm : ∫⁻ x, ‖f x‖ₑ ∂μ = Ip μ + In μ := by
      simp_rw [hnorm]; exact lintegral_add_left (hf.max measurable_const).ennreal_ofReal _
    by_cases hμ : μ ∈ S
    · rw [Set.indicator_of_mem hμ]
      have hfin : HasFiniteIntegral f μ := by
        rw [hasFiniteIntegral_iff_eNorm, hlint_norm]; exact ENNReal.add_lt_top.mpr hμ
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hf.aestronglyMeasurable, hfin⟩]
      have hp_eq : (∫⁻ a, ENNReal.ofReal (f a) ∂μ) = Ip μ := by
        congr 1 with x; rcases le_total 0 (f x) with h | h <;> simp [fp, h]
      have hn_eq : (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) = In μ := by
        congr 1 with x; rcases le_total 0 (f x) with h | h <;> simp [fn, h]
      rw [hp_eq, hn_eq]
    · rw [Set.indicator_of_notMem hμ]
      exact integral_undef fun hint ↦ hμ (ENNReal.add_lt_top.mp (hlint_norm ▸ hint.2))
  rw [heq]
  exact (hIp.ennreal_toReal.sub hIn.ennreal_toReal).indicator hS

/-- Conditional mean aggregate number of QS molecules observed at a B-NM centered at `x_i` for
realization `ω` of the surrounding B-NM point process `N`. -/
@[expose]
def aggMeanObs (R₀ q_QS D_QS k_QS : ℝ) {Ω : Type*}
    (N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    (x_i : EuclideanSpace ℝ (Fin 3)) (ω : Ω) : ℝ :=
  passiveSelfResponse R₀ q_QS D_QS k_QS +
    ProbabilityTheory.shotNoise N
      (fun x (_ : Unit) ↦ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x) ω ()

/-- Unfolding lemma for `aggMeanObs`. -/
theorem aggMeanObs_def (R₀ q_QS D_QS k_QS : ℝ) {Ω : Type*}
    (N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    (x_i : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    aggMeanObs R₀ q_QS D_QS k_QS N x_i ω =
      passiveSelfResponse R₀ q_QS D_QS k_QS +
        ProbabilityTheory.shotNoise N
          (fun x (_ : Unit) ↦ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x) ω () :=
  rfl

/-- Nonnegativity of `aggMeanObs` for nonnegative physical parameters. -/
theorem aggMeanObs_nonneg {R₀ q_QS D_QS k_QS : ℝ}
    (hR : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 ≤ D_QS) (hk : 0 ≤ k_QS)
    {Ω : Type*} (N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
    (x_i : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    0 ≤ aggMeanObs R₀ q_QS D_QS k_QS N x_i ω := by
  rw [aggMeanObs_def, ProbabilityTheory.shotNoise_def]
  exact add_nonneg (passiveSelfResponse_nonneg hR hq hD hk)
    (MeasureTheory.integral_nonneg fun x ↦ passiveOffDiagKernel_nonneg k_QS x_i x hR hq hD)

/-- Measurability of `aggMeanObs` in the sample point `ω` whenever `N` is measurable. -/
@[fun_prop]
theorem measurable_aggMeanObs (R₀ q_QS D_QS k_QS : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))} (hN : Measurable N)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    Measurable (aggMeanObs R₀ q_QS D_QS k_QS N x_i) := by
  have heq : aggMeanObs R₀ q_QS D_QS k_QS N x_i = fun ω ↦
      passiveSelfResponse R₀ q_QS D_QS k_QS +
        ∫ x, passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x ∂N ω := by
    ext ω; rw [aggMeanObs_def, ProbabilityTheory.shotNoise_def]
  rw [heq]
  exact measurable_const.add
    ((measurable_integral_of_measurable
      (measurable_passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i)).comp hN)

/-- Expected aggregate mean QS observation under a 3D Poisson point process `N` on
`Metric.ball 0 R₁` with intensity `effectiveDensity lam R₁`. -/
theorem integral_aggMeanObs
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))}
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, aggMeanObs R₀ q_QS D_QS k_QS N x_i ω ∂P =
      passiveSelfResponse R₀ q_QS D_QS k_QS +
        effectiveDensity lam R₁ *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁,
            passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x := by
  let := hN.isProbabilityMeasure
  set lam' : ℝ := effectiveDensity lam R₁
  have hlam' : 0 ≤ lam' := effectiveDensity_nonneg hR₁ hlam
  set Λ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal lam' • volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i
  have hg_meas : Measurable g := measurable_passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i
  have hg_int_Λ : Integrable g Λ :=
    (integrableOn_passiveOffDiagKernel_ball hR₀.le hq hD hk.le x_i R₁).smul_measure
      ENNReal.ofReal_ne_top
  simp_rw [aggMeanObs_def]
  rw [integral_add (integrable_const _) (hN.integrable_shotNoise (h := fun x (_ : Unit) ↦ g x)
      (y := ()) hg_meas hg_int_Λ),
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
    hN.integral_shotNoise (h := fun x (_ : Unit) ↦ g x) (y := ()) hg_meas hg_int_Λ,
    integral_smul_measure, ENNReal.toReal_ofReal hlam', smul_eq_mul]
  have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)),
      g x = passiveContinuousKernel R₀ q_QS D_QS k_QS x_i x := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x_i))]
      with x (hx : x ≠ x_i)
    exact passiveOffDiagKernel_of_ne hx
  rw [integral_congr_ae hae]

/-! ### Laplace functional and expected activation probability formula -/

/-- Closed-form Laplace functional of the conditional mean QS observation `aggMeanObs` at a B-NM
centered at `x_i`, evaluated at `s`. -/
@[expose]
def aggObsLaplace (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  Real.exp (-s * passiveSelfResponse R₀ q_QS D_QS k_QS -
    effectiveDensity lam R₁ * ∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ φ in (0 : ℝ)..Real.pi,
        (1 - Real.exp (-s * (Real.exp (-Real.sqrt (k_QS / D_QS) *
          sphericalDist3D ‖x_i‖ r φ θ) * q_QS * R₀ ^ 3 /
          (3 * D_QS * sphericalDist3D ‖x_i‖ r φ θ)))) *
        (r ^ 2 * Real.sin φ))

/-- Unfolding lemma for `aggObsLaplace`. -/
theorem aggObsLaplace_def (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i s =
      Real.exp (-s * passiveSelfResponse R₀ q_QS D_QS k_QS -
        effectiveDensity lam R₁ * ∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ φ in (0 : ℝ)..Real.pi,
            (1 - Real.exp (-s * (Real.exp (-Real.sqrt (k_QS / D_QS) *
              sphericalDist3D ‖x_i‖ r φ θ) * q_QS * R₀ ^ 3 /
              (3 * D_QS * sphericalDist3D ‖x_i‖ r φ θ)))) *
            (r ^ 2 * Real.sin φ)) :=
  rfl

/-- Rotational invariance of `aggObsLaplace`: it depends on `x_i` only through `‖x_i‖`. -/
theorem aggObsLaplace_eq_of_norm_eq (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    {x_i y_i : EuclideanSpace ℝ (Fin 3)} (hnorm : ‖x_i‖ = ‖y_i‖) (s : ℝ) :
    aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i s =
      aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS y_i s := by
  simp only [aggObsLaplace_def, hnorm]

/-- Expected activation probability of a B-NM centered at `x_i` with activation threshold `η`,
expressed via iterated derivatives of `ρ ↦ aggObsLaplace ... x_i (-ρ)` at `ρ = -1`. -/
@[expose]
def expectedActivationProb (R₀ R₁ lam q_QS D_QS k_QS : ℝ) (η : ℕ)
    (x_i : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ *
    iteratedDeriv n (fun ρ ↦ aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i (-ρ)) (-1))

/-- Unfolding lemma for `expectedActivationProb`. -/
theorem expectedActivationProb_def (R₀ R₁ lam q_QS D_QS k_QS : ℝ) (η : ℕ)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i =
      1 - ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (fun ρ ↦ aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i (-ρ)) (-1)) :=
  rfl

/-- At threshold `η = 0`, `expectedActivationProb` equals `1`. -/
@[simp]
theorem expectedActivationProb_zero (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS 0 x_i = 1 := by
  simp [expectedActivationProb_def]

/-- Rotational invariance of `expectedActivationProb`: it depends on `x_i` only through `‖x_i‖`. -/
theorem expectedActivationProb_eq_of_norm_eq (R₀ R₁ lam q_QS D_QS k_QS : ℝ) (η : ℕ)
    {x_i y_i : EuclideanSpace ℝ (Fin 3)} (hnorm : ‖x_i‖ = ‖y_i‖) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i =
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η y_i := by
  simp only [expectedActivationProb_def]
  have hfun : (fun ρ ↦ aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i (-ρ)) =
      fun ρ ↦ aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS y_i (-ρ) := by
    ext ρ; exact aggObsLaplace_eq_of_norm_eq R₀ R₁ lam q_QS D_QS k_QS hnorm (-ρ)
  rw [hfun]

/-! ### PGFL bridge and main expected activation probability theorem -/

private lemma ofReal_exp_neg_eq_expNeg {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.exp (-r)) = (ENNReal.expNeg (ENNReal.ofReal r) : ℝ≥0∞) := by
  have hcoe : ENNReal.ofReal r = ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe]
  simp [ENNReal.ofReal, Real.coe_toNNReal r hr]

/-- Probability generating functional (PGFL) identity for the conditional mean QS observation:
for `0 ≤ s` and a 3D Poisson point process `N` on `Metric.ball 0 R₁` with intensity
`effectiveDensity lam R₁`, the Laplace transform `E[exp (-s * aggMeanObs ...)]` equals
`aggObsLaplace`. -/
theorem aggObsLaplace_eq_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))}
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
    (x_i : EuclideanSpace ℝ (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-s * aggMeanObs R₀ q_QS D_QS k_QS N x_i ω) ∂P =
      aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i s := by
  let := hN.isProbabilityMeasure
  set lam' : ℝ := effectiveDensity lam R₁
  have hlam' : 0 ≤ lam' := effectiveDensity_nonneg hR₁ hlam
  set Λ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal lam' • volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x
  have hg_meas : Measurable g := measurable_passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i
  have hg_nonneg : ∀ x, 0 ≤ g x :=
    fun x ↦ passiveOffDiagKernel_nonneg k_QS x_i x hR₀.le hq hD.le
  have hg_int_Λ : Integrable g Λ :=
    (integrableOn_passiveOffDiagKernel_ball hR₀.le hq hD hk.le x_i R₁).smul_measure
      ENNReal.ofReal_ne_top
  let S : Ω → ℝ := fun ω ↦ ProbabilityTheory.shotNoise N (fun x (_ : Unit) ↦ g x) ω ()
  have hS_eq : S = fun ω ↦ ∫ x, g x ∂N ω := by
    ext ω; exact ProbabilityTheory.shotNoise_def N (fun x (_ : Unit) ↦ g x) ω ()
  have hS_meas : Measurable S := by
    rw [hS_eq]; exact (measurable_integral_of_measurable hg_meas).comp hN.measurable
  have hS_nonneg : ∀ ω, 0 ≤ S ω := fun ω ↦ by
    rw [hS_eq]; exact MeasureTheory.integral_nonneg hg_nonneg
  have hexp_split (ω : Ω) :
      Real.exp (-s * aggMeanObs R₀ q_QS D_QS k_QS N x_i ω) =
        Real.exp (-s * passiveSelfResponse R₀ q_QS D_QS k_QS) * Real.exp (-s * S ω) := by
    rw [aggMeanObs_def, mul_add, neg_mul, Real.exp_add]
  have hS_exp_int : Integrable (fun ω ↦ Real.exp (-s * S ω)) P := by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun ω ↦ Real.exp (-s * S ω)).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hS_nonneg ω])
  let h_en : EuclideanSpace ℝ (Fin 3) → Unit → ℝ≥0∞ := fun x _ ↦ ENNReal.ofReal (g x)
  have hae_en : (fun ω ↦ ENNReal.ofReal (Real.exp (-s * S ω))) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal s *
        ProbabilityTheory.ennrealShotNoise N h_en ω ()) : ℝ≥0∞) := by
    filter_upwards [hN.ae_integrable hg_meas hg_int_Λ] with ω hω
    have hS_en : ENNReal.ofReal (S ω) = ProbabilityTheory.ennrealShotNoise N h_en ω () := by
      rw [hS_eq, ProbabilityTheory.ennrealShotNoise_def]
      exact ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall hg_nonneg)
    rw [show -s * S ω = -(s * S ω) by ring,
      ofReal_exp_neg_eq_expNeg (mul_nonneg hs (hS_nonneg ω)), ENNReal.ofReal_mul hs, hS_en]
  have hpgfl := hN.lintegral_expNeg_ennrealShotNoise (h := h_en) (y := ())
    hg_meas.ennreal_ofReal (ENNReal.ofReal s)
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 - Real.exp (-s * g x)
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ by
    dsimp only [ψ]; linarith [Real.exp_le_one_iff.mpr (by nlinarith [hg_nonneg x] : -s * g x ≤ 0)]
  have hψ_int : IntegrableOn ψ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
    refine IntegrableOn.of_bound measure_ball_lt_top hψ_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hψ_nonneg x)]
    dsimp only [ψ]; linarith [Real.exp_pos (-s * g x)]
  have hΛ_lint : (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal s * h_en x ()) : ℝ≥0∞) ∂Λ) =
      ENNReal.ofReal (lam' * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, ψ x) := by
    have hpt : (fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal s * h_en x ()) : ℝ≥0∞)) =
        fun x ↦ ENNReal.ofReal (ψ x) := by
      ext x; dsimp only [h_en, ψ]
      rw [show -s * g x = -(s * g x) by ring, ← ENNReal.ofReal_mul hs,
        ← ofReal_exp_neg_eq_expNeg (mul_nonneg hs (hg_nonneg x)),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    rw [hpt, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hψ_int (Eventually.of_forall hψ_nonneg),
      ← ENNReal.ofReal_mul hlam']
  have hψ_int_nonneg : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, ψ x :=
    setIntegral_nonneg measurableSet_ball fun x _ ↦ hψ_nonneg x
  have hS_lap : ∫ ω, Real.exp (-s * S ω) ∂P =
      Real.exp (-(lam' * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, ψ x)) := by
    have hofReal : ENNReal.ofReal (∫ ω, Real.exp (-s * S ω) ∂P) =
        ENNReal.ofReal (Real.exp
          (-(lam' * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, ψ x))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hS_exp_int
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        lintegral_congr_ae hae_en, hpgfl, hΛ_lint,
        ofReal_exp_neg_eq_expNeg (mul_nonneg hlam' hψ_int_nonneg)]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp hofReal
  let φ_rad : ℝ → ℝ := fun d ↦
    1 - Real.exp (-s * (Real.exp (-Real.sqrt (k_QS / D_QS) * d) * q_QS * R₀ ^ 3 /
      (3 * D_QS * d)))
  have hae_rad : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)),
      ψ x = φ_rad ‖x_i - x‖ := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x_i))]
      with x (hx : x ≠ x_i)
    simp only [ψ, φ_rad, g, passiveOffDiagKernel_of_ne hx, passiveContinuousKernel_def]
  have hball_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁, ψ x =
      ∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
        φ_rad (sphericalDist3D ‖x_i‖ r φ θ) * (r ^ 2 * Real.sin φ) := by
    rw [integral_congr_ae hae_rad,
      integral_ball_radial_offset_eq_spherical hR₁.le x_i (g := φ_rad) (hψ_int.congr hae_rad)]
    refine intervalIntegral.integral_congr fun r _ ↦
      intervalIntegral.integral_congr fun θ _ ↦
        intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  simp_rw [hexp_split]
  rw [integral_const_mul, hS_lap, hball_eq, ← Real.exp_add, aggObsLaplace_def, ← sub_eq_add_neg]

private lemma pow_mul_exp_neg_le {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (n : ℕ) :
    u ^ n * Real.exp (-δ * u) ≤ (n.factorial : ℝ) / δ ^ n := by
  have hpow := Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu) n
  have hexp_pos : 0 < Real.exp (δ * u) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hδn_pos : 0 < δ ^ n := pow_pos hδ n
  rw [show -δ * u = -(δ * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ hexp_pos hδn_pos]
  rw [mul_pow, div_le_iff₀ hfac_pos] at hpow
  nlinarith

/-- **Main expected activation probability formula**: for any 3D Poisson point process `N` on
`Metric.ball 0 R₁` with intensity `effectiveDensity lam R₁`, the expected Poisson-tail
activation probability equals `expectedActivationProb`. -/
theorem lem_prob_expectedActivationProb
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {N : Ω → MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))}
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
    (x_i : EuclideanSpace ℝ (Fin 3)) (η : ℕ) :
    ∫ ω, poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS N x_i ω) ∂P =
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i := by
  let := hN.isProbabilityMeasure
  let M : Ω → ℝ := aggMeanObs R₀ q_QS D_QS k_QS N x_i
  have hM_meas : Measurable M := measurable_aggMeanObs R₀ q_QS D_QS k_QS hN.measurable x_i
  have hM_nonneg : ∀ ω, 0 ≤ M ω := fun ω ↦ aggMeanObs_nonneg hR₀.le hq hD.le hk.le N x_i ω
  let I : ℝ → ℝ := fun ρ ↦ ∫ ω, Real.exp (ρ * M ω) ∂P
  let L : ℝ → ℝ := fun ρ ↦ aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i (-ρ)
  have hIL_eq : I =ᶠ[𝓝 (-1 : ℝ)] L := by
    refine eventuallyEq_of_mem (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
      fun ρ (hρ : ρ < 0) ↦ ?_
    simpa only [I, L, neg_neg] using
      aggObsLaplace_eq_expectation hR₀ hR₁ hq hD hk hlam hN x_i (neg_nonneg.mpr hρ.le)
  have h_iter : ∀ (n : ℕ) {ρ : ℝ}, ρ < 0 →
      iteratedDeriv n I ρ = ∫ ω, M ω ^ n * Real.exp (ρ * M ω) ∂P := by
    intro n
    induction n with
    | zero => intro ρ _; simp [I]
    | succ n ih =>
      intro ρ₀ (hρ₀ : ρ₀ < 0)
      have hev : iteratedDeriv n I =ᶠ[𝓝 ρ₀] fun ρ ↦ ∫ ω, M ω ^ n * Real.exp (ρ * M ω) ∂P :=
        eventuallyEq_of_mem (Iio_mem_nhds hρ₀) fun ρ hρ ↦ ih hρ
      rw [iteratedDeriv_succ, hev.deriv_eq]
      let F : ℝ → Ω → ℝ := fun ρ ω ↦ M ω ^ n * Real.exp (ρ * M ω)
      let F' : ℝ → Ω → ℝ := fun ρ ω ↦ M ω ^ (n + 1) * Real.exp (ρ * M ω)
      set s : Set ℝ := Set.Ioo (ρ₀ - 1) (ρ₀ / 2)
      have hs : s ∈ 𝓝 ρ₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have hF_meas : ∀ᶠ ρ in 𝓝 ρ₀, AEStronglyMeasurable (F ρ) P :=
        Eventually.of_forall fun ρ ↦
          (by fun_prop : Measurable fun ω ↦ M ω ^ n * Real.exp (ρ * M ω)).aestronglyMeasurable
      have hF_int : Integrable (F ρ₀) P := by
        refine Integrable.of_bound (by fun_prop : Measurable (F ρ₀)).aestronglyMeasurable
          ((n.factorial : ℝ) / (-ρ₀) ^ n) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hM_nonneg ω) n) (Real.exp_pos _).le)]
        simpa [F, neg_mul] using pow_mul_exp_neg_le (hM_nonneg ω) (neg_pos.mpr hρ₀) n
      have hF'_meas : AEStronglyMeasurable (F' ρ₀) P :=
        (by fun_prop : Measurable (F' ρ₀)).aestronglyMeasurable
      set δ : ℝ := -(ρ₀ / 2)
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      set C : ℝ := ((n + 1).factorial : ℝ) / δ ^ (n + 1)
      have h_bound : ∀ᵐ ω ∂P, ∀ ρ ∈ s, ‖F' ρ ω‖ ≤ C := by
        refine Eventually.of_forall fun ω ρ (hρ : ρ ∈ Set.Ioo (ρ₀ - 1) (ρ₀ / 2)) ↦ ?_
        rw [Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg (hM_nonneg ω) (n + 1)) (Real.exp_pos _).le)]
        have hexp : Real.exp (ρ * M ω) ≤ Real.exp (-δ * M ω) :=
          Real.exp_le_exp.mpr (by dsimp only [δ]; nlinarith [hM_nonneg ω, hρ.2])
        exact (mul_le_mul_of_nonneg_left hexp (pow_nonneg (hM_nonneg ω) (n + 1))).trans
          (pow_mul_exp_neg_le (hM_nonneg ω) hδ (n + 1))
      have h_diff : ∀ᵐ ω ∂P, ∀ ρ ∈ s, HasDerivAt (F · ω) (F' ρ ω) ρ := by
        refine Eventually.of_forall fun ω ρ _ ↦ ?_
        have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (r * M ω))
            (Real.exp (ρ * M ω) * (1 * M ω)) ρ :=
          ((hasDerivAt_id' ρ).mul_const (M ω)).exp
        refine (hd.const_mul (M ω ^ n)).congr_deriv ?_
        dsimp only [F']; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hs hF_meas hF_int hF'_meas h_bound (integrable_const C) h_diff).2.deriv
  have h_deriv_neg_one (n : ℕ) :
      iteratedDeriv n L (-1) = ∫ ω, M ω ^ n * Real.exp (-M ω) ∂P := by
    rw [← hIL_eq.iteratedDeriv_eq n, h_iter n (by norm_num : (-1 : ℝ) < 0)]; simp
  have hterm_int (n : ℕ) :
      Integrable (fun ω ↦ (n.factorial : ℝ)⁻¹ * Real.exp (-M ω) * M ω ^ n) P := by
    refine Integrable.of_bound
      (by fun_prop : Measurable fun ω ↦
        (n.factorial : ℝ)⁻¹ * Real.exp (-M ω) * M ω ^ n).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ (n.factorial : ℝ)⁻¹ * Real.exp (-M ω) * M ω ^ n :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (pow_nonneg (hM_nonneg ω) n)
    rw [Real.norm_of_nonneg hnn]
    have hpow := Real.pow_div_factorial_le_exp (M ω) (hM_nonneg ω) n
    have hexp_pos : 0 < Real.exp (M ω) := Real.exp_pos (M ω)
    rw [Real.exp_neg]
    calc
      (n.factorial : ℝ)⁻¹ * (Real.exp (M ω))⁻¹ * M ω ^ n
        = (M ω ^ n / (n.factorial : ℝ)) * (Real.exp (M ω))⁻¹ := by ring
      _ ≤ Real.exp (M ω) * (Real.exp (M ω))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  rw [expectedActivationProb_def]
  have hsum_eq : (∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * iteratedDeriv n L (-1))) =
      ∫ ω, (∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * Real.exp (-M ω) * M ω ^ n)) ∂P := by
    rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦ hterm_int n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [h_deriv_neg_one n, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  have hone : ∫ _, (1 : ℝ) ∂P = 1 := by simp
  rw [hsum_eq, ← hone, ← integral_sub (integrable_const (1 : ℝ))
    (MeasureTheory.integrable_finsetSum _ fun n _ ↦ hterm_int n)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [poissonTail_def]

/-- Canonical Poisson-law representation of `expectedActivationProb` as the expectation of
`poissonTail η (aggMeanObs ... id x_i ω)` under the canonical Poisson random measure law
`((Real.toNNReal (effectiveDensity lam R₁)) • volume.restrict (Metric.ball 0 R₁)).poissonLaw`. -/
theorem expectedActivationProb_eq_poissonLaw_integral
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i =
      ∫ ω, poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS id x_i ω)
        ∂((Real.toNNReal (effectiveDensity lam R₁)) •
          MeasureTheory.volume.restrict
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)).poissonLaw := by
  have hsmul : (Real.toNNReal (effectiveDensity lam R₁)) •
      MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) =
      (ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁) := by
    ext s _
    simp [ENNReal.ofReal]
  have hN : TauCeti.Probability.IsPoissonRandomMeasure
      ((Real.toNNReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)).poissonLaw
      id
      ((ENNReal.ofReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)) := by
    rw [← hsmul]
    exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  exact (lem_prob_expectedActivationProb hR₀ hR₁ hq hD hk hlam hN x_i η).symm

private lemma integrable_poissonTail_aggMeanObs
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 ≤ R₀) (hq : 0 ≤ q_QS) (hD : 0 ≤ D_QS) (hk : 0 ≤ k_QS)
    (η : ℕ) (x_i : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ω ↦ poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS id x_i ω))
      ((Real.toNNReal (effectiveDensity lam R₁)) •
        MeasureTheory.volume.restrict
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)).poissonLaw := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
  · have hm : Measurable (poissonTail η) := by unfold poissonTail; fun_prop
    exact (hm.comp
      (measurable_aggMeanObs R₀ q_QS D_QS k_QS measurable_id x_i)).aestronglyMeasurable
  · have hnn := aggMeanObs_nonneg hR₀ hq hD hk id x_i ω
    rw [Real.norm_of_nonneg (poissonTail_nonneg η hnn)]
    exact poissonTail_le_one η hnn

/-- Nonnegativity of `expectedActivationProb` under physical parameter bounds. -/
theorem expectedActivationProb_nonneg
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_i : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i := by
  rw [expectedActivationProb_eq_poissonLaw_integral hR₀ hR₁ hq hD hk hlam η x_i]
  exact integral_nonneg fun ω ↦
    poissonTail_nonneg η (aggMeanObs_nonneg hR₀.le hq hD.le hk.le id x_i ω)

/-- Upper bound `expectedActivationProb ≤ 1` under physical parameter bounds. -/
theorem expectedActivationProb_le_one
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i ≤ 1 := by
  rw [expectedActivationProb_eq_poissonLaw_integral hR₀ hR₁ hq hD hk hlam η x_i]
  have hint := integrable_poissonTail_aggMeanObs (R₁ := R₁) (lam := lam)
    hR₀.le hq hD.le hk.le η x_i
  simpa using integral_mono hint (integrable_const (1 : ℝ)) fun ω ↦
    poissonTail_le_one η (aggMeanObs_nonneg hR₀.le hq hD.le hk.le id x_i ω)

/-- Antitonicity of `expectedActivationProb` in the integer activation threshold `η`. -/
theorem expectedActivationProb_anti_threshold
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    {η₁ η₂ : ℕ} (hη : η₁ ≤ η₂) (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η₂ x_i ≤
      expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η₁ x_i := by
  rw [expectedActivationProb_eq_poissonLaw_integral hR₀ hR₁ hq hD hk hlam η₂ x_i,
    expectedActivationProb_eq_poissonLaw_integral hR₀ hR₁ hq hD hk hlam η₁ x_i]
  exact integral_mono
    (integrable_poissonTail_aggMeanObs hR₀.le hq hD.le hk.le η₂ x_i)
    (integrable_poissonTail_aggMeanObs hR₀.le hq hD.le hk.le η₁ x_i)
    fun ω ↦ poissonTail_anti_left (aggMeanObs_nonneg hR₀.le hq hD.le hk.le id x_i ω) hη

/-- Closed-form evaluation of `expectedActivationProb` at threshold `η = 1` in terms of
`aggObsLaplace` at `s = 1`. -/
theorem expectedActivationProb_one (R₀ R₁ lam q_QS D_QS k_QS : ℝ)
    (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS 1 x_i =
      1 - aggObsLaplace R₀ R₁ lam q_QS D_QS k_QS x_i 1 := by
  simp [expectedActivationProb_def]

/-- Strict upper bound `expectedActivationProb < 1` whenever `0 < η`. -/
theorem expectedActivationProb_lt_one_of_pos
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 ≤ q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    {η : ℕ} (hη : 0 < η) (x_i : EuclideanSpace ℝ (Fin 3)) :
    expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i < 1 := by
  have h1 := expectedActivationProb_anti_threshold hR₀ hR₁ hq hD hk hlam hη x_i
  rw [expectedActivationProb_one, aggObsLaplace_def] at h1
  linarith [Real.exp_pos (-1 * passiveSelfResponse R₀ q_QS D_QS k_QS -
    effectiveDensity lam R₁ * ∫ r in (0 : ℝ)..R₁, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ φ in (0 : ℝ)..Real.pi,
        (1 - Real.exp (-1 * (Real.exp (-Real.sqrt (k_QS / D_QS) *
          sphericalDist3D ‖x_i‖ r φ θ) * q_QS * R₀ ^ 3 /
          (3 * D_QS * sphericalDist3D ‖x_i‖ r φ θ)))) *
        (r ^ 2 * Real.sin φ))]

/-- Strict positivity `0 < expectedActivationProb` when `0 < q_QS` along with positive geometric and
transport parameters. -/
theorem expectedActivationProb_pos_of_pos
    {R₀ R₁ lam q_QS D_QS k_QS : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hq : 0 < q_QS) (hD : 0 < D_QS) (hk : 0 < k_QS)
    (hlam : 1 ≤ lam * ((4 / 3 : ℝ) * Real.pi * R₁ ^ 3))
    (η : ℕ) (x_i : EuclideanSpace ℝ (Fin 3)) :
    0 < expectedActivationProb R₀ R₁ lam q_QS D_QS k_QS η x_i := by
  rw [expectedActivationProb_eq_poissonLaw_integral hR₀ hR₁ hq.le hD hk hlam η x_i]
  have hself : 0 < passiveSelfResponse R₀ q_QS D_QS k_QS := passiveSelfResponse_pos hR₀ hq hD hk
  have htail_pos : ∀ ω, 0 < poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS id x_i ω) := by
    intro ω
    set μ : ℝ := aggMeanObs R₀ q_QS D_QS k_QS id x_i ω
    have hμ : 0 < μ := by
      dsimp only [μ]; rw [aggMeanObs_def, ProbabilityTheory.shotNoise_def]
      have hker_nn : 0 ≤ ∫ x, passiveOffDiagKernel R₀ q_QS D_QS k_QS x_i x ∂ω :=
        MeasureTheory.integral_nonneg
          fun x ↦ passiveOffDiagKernel_nonneg k_QS x_i x hR₀.le hq.le hD.le
      dsimp only [id]
      linarith
    have hsum : (∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * Real.exp (-μ) * μ ^ n)) < 1 := by
      have hexp := Real.sum_le_exp_of_nonneg hμ.le (η + 1)
      rw [Finset.sum_range_succ] at hexp
      have hlast : 0 < μ ^ η / (η.factorial : ℝ) := by positivity
      have hsum_lt : (∑ x ∈ Finset.range η, μ ^ x / (x.factorial : ℝ)) < Real.exp μ := by linarith
      have hexp_pos : 0 < Real.exp (-μ) := Real.exp_pos (-μ)
      calc
        ∑ n ∈ Finset.range η, ((n.factorial : ℝ)⁻¹ * Real.exp (-μ) * μ ^ n)
          = Real.exp (-μ) * ∑ n ∈ Finset.range η, μ ^ n / (n.factorial : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
        _ < Real.exp (-μ) * Real.exp μ := mul_lt_mul_of_pos_left hsum_lt hexp_pos
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [poissonTail_def]; linarith
  have hint := integrable_poissonTail_aggMeanObs (R₁ := R₁) (lam := lam)
    hR₀.le hq.le hD.le hk.le η x_i
  rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (htail_pos ω).le) hint]
  have hsupp : Function.support
      (fun ω ↦ poissonTail η (aggMeanObs R₀ q_QS D_QS k_QS id x_i ω)) = Set.univ :=
    Function.support_eq_univ fun ω ↦ (htail_pos ω).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

end Papers.arxiv_2303_08015

end
